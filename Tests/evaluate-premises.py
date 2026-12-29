#!/usr/bin/env python3
"""Compare checked Vampire runs on identical named Lean premises."""

import argparse
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "Tests/testdata/fixed-premises"
MODES = ("current", "extra", "worklist")
FOCUSED_FEATURES = ("irStagedExport", "irProofSelectorProjection",
                    "irSaturationRefinement", "irFocusedSpecialization", "irPlanRetry")
FEATURES = ("irGuardedCarriers", "irGuardedSections", "irIndexedInversion",
            "irDependentTypingGuards", "irConstructorWitness", *FOCUSED_FEATURES)
TPTP_UNIT = re.compile(r"^(?:thf|tff|fof|cnf)\([^,]+,\s*([^,]+),", re.MULTILINE)

LEAN_NAME = re.compile(r"[^\W\d][\w'!?′]*(?:\.[^\W\d][\w'!?′]*)*\Z")

def configurations(modes, disabled, ablations, reference, features=FEATURES):
    for mode in dict.fromkeys(modes):
        yield mode, disabled, False
        if reference:
            yield mode, disabled, True
    if ablations:
        for feature in features:
            if feature not in disabled:
                yield "worklist", disabled | {feature}, False


def summary(problem):
    roles = TPTP_UNIT.findall(problem.read_text())
    report = {
        "input": problem.name,
        "units": len(roles),
        "assertions": sum(role not in {"type", "datatype"} for role in roles),
        "initial_clauses": None,
        "szs": None,
    }
    output = problem.with_suffix(problem.suffix + ".out")
    if output.exists():
        text = output.read_text(errors="replace")
        if match := re.search(r"SZS status (\w+)", text):
            report["szs"] = match[1]
        elif "Termination reason: Time limit" in text:
            report["szs"] = "Timeout"
        if match := re.search(r"Initial clauses\s*[:|]\s*(\d+)", text):
            report["initial_clauses"] = int(match[1])
    return report


def complete_timing_lines(timing):
    # A hard wall timeout can interrupt an event write, including its newline.
    return timing.split("\n")[:-1]


def timed_phases(timing):
    phases = []
    for line in complete_timing_lines(timing):
        fields = line.split("\t")
        if len(fields) == 4 and fields[0] == "PHASE":
            _, stage, route, elapsed = fields
            if elapsed.isascii() and elapsed.isdecimal():
                phases.append({"stage": stage, "route": route, "milliseconds": int(elapsed)})
    return phases


def active_stages(timing):
    active = {}
    for line in complete_timing_lines(timing):
        fields = line.split("\t")
        if len(fields) != 5 or fields[0] != "STAGE":
            continue
        _, event, stage, route, identifier = fields
        if not (stage and route and identifier):
            continue
        if event == "ENTER":
            active[identifier] = {"stage": stage, "route": route}
        elif event == "LEAVE":
            active.pop(identifier, None)
    return list(active.values())


def kernel_success(returncode, log, timing, timed_out=False):
    uses_sorry = re.search(r"""declaration uses [`'"]sorry[`'"]""", log)
    return (not timed_out and returncode == 0 and not uses_sorry
            and "FIXED_PREMISE_PROOF_COMPLETE" in timing.splitlines())


def translations(timing):
    results = []
    for line in timing.splitlines():
        if line.startswith("TRANSLATION\t"):
            try:
                results.append(json.loads(line.split("\t", 1)[1]))
            except json.JSONDecodeError:
                # A hard wall timeout can interrupt an event write.
                continue
    return results


def available_options(lean):
    source = """import FixedPremiseEval
open Lean
run_meta do
  let names := (← getOptionDeclsArray).map fun (name, _) => name.toString
  IO.println ("FIXED_PREMISE_OPTIONS " ++ (toJson names).compress)
"""
    output = subprocess.check_output(lean + ["--stdin"], input=source, text=True, cwd=ROOT)
    for line in output.splitlines():
        if line.startswith("FIXED_PREMISE_OPTIONS "):
            return set(json.loads(line.split(" ", 1)[1]))
    raise ValueError("Lean did not report its registered evaluator options")


def evaluate(case, directory, lean, mode, disabled, reference, deadline, search_seconds,
             available, focused_search=False):
    label = mode
    if disabled:
        label += "-without-" + "-".join(sorted(disabled))
    if reference:
        label += "-reference"
    directory = directory / case.stem / label
    directory.mkdir(parents=True, exist_ok=True)
    options = {
        "vampire.irGroundingMode": mode,
        "vampire.cache": "false",
        "vampire.directProof": "false",
        "vampire.focusedSearch": str(focused_search).lower(),
        "vampire.parallel": "false",
        "vampire.use_portfolio": "false",
        "vampire.decomposeGoals": "false",
        "vampire.timeLimit": str(search_seconds),
        "vampire.outputPath": str(directory / "problem.p"),
        "vampire.irOptions": "--statistics full",
        "fixedPremise.useReference": str(reference).lower(),
    }
    for feature in FEATURES:
        options[f"vampire.{feature}"] = str(feature not in disabled).lower()
    command = lean + [f"-D{key}={value}" for key, value in options.items() if key in available]
    command.append(str(case))
    timing_path = directory / "timing.log"
    timing_path.write_text("")
    env = dict(os.environ, TMPDIR=str(directory), VAMPIRE_TIMING_LOG=str(timing_path))
    start = time.monotonic()
    timed_out = False
    log_path = directory / "lean.log"
    with log_path.open("w") as log:
        process = subprocess.Popen(
            command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            process.wait(timeout=deadline)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
    log = log_path.read_text(errors="replace")
    timing = timing_path.read_text(errors="replace") if timing_path.exists() else ""
    count = (
        re.search(r"^REFERENCE_INSTANCES\t(\d+)$", timing, re.MULTILINE)
        or re.search(r"reference instances supplied: (\d+)", log)
    )
    phases = timed_phases(timing)
    prover_attempts = [summary(problem) for problem in sorted(directory.glob("problem*.p"))]
    setup_error = None
    if (process.returncode not in (0, None) and not timed_out and not phases
            and not prover_attempts and "SZS status" not in log):
        setup_error = next((line for line in log.splitlines() if "error:" in line or "error(" in line),
                           "Lean exited before export")
    return {
        "case": str(case),
        "mode": mode,
        "disabled_features": sorted(disabled),
        "features": {feature: feature not in disabled if f"vampire.{feature}" in available else None
                     for feature in FEATURES},
        "reference_diagnostic": reference,
        "reference_instances": int(count[1]) if count else None,
        "deadline_seconds": deadline,
        "search_seconds": search_seconds,
        "focused_search": focused_search,
        "wall_seconds": round(time.monotonic() - start, 3),
        "timed_out": timed_out,
        **({"active_stages_at_timeout": active_stages(timing)} if timed_out else {}),
        "setup_error": setup_error,
        "kernel_success": kernel_success(process.returncode, log, timing, timed_out),
        "phases": phases,
        "translations": translations(timing),
        "prover_attempts": prover_attempts,
        "log": str(log_path),
    }


def declaration_cases(manifest, directory):
    entries = json.loads(manifest.read_text())
    if not isinstance(entries, list):
        raise ValueError(f"{manifest} must contain a declaration array")
    directory.mkdir()
    cases = []
    for index, entry in enumerate(entries):
        if not isinstance(entry, dict):
            raise ValueError(f"{manifest}: declaration {index} must be an object")
        module, target = entry.get("module"), entry.get("target")
        premises, locals_ = entry.get("premises", []), entry.get("locals", [])
        if not isinstance(premises, list) or not isinstance(locals_, list):
            raise ValueError(f"{manifest}: premises and locals must be arrays")
        identifiers = [module, target, *premises, *locals_]
        if any(not isinstance(name, str) or not LEAN_NAME.fullmatch(name) for name in identifiers):
            raise ValueError(f"{manifest}: expected Lean identifiers in declaration {index}")
        case = directory / f"{index}-{target}.lean"
        names = ", ".join([*premises, *locals_])
        case.write_text(
            f"import {module}\nimport FixedPremiseEval\n\n"
            'set_option vampire.executable "Tests/testdata/scripts/local-vampire.sh"\n\n'
            f"fixed_premise_declaration {target} [{names}]\n"
        )
        cases.append((case, target))
    return cases

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path, nargs="*", help="independent files importing FixedPremiseEval")
    parser.add_argument("--declarations", type=Path, help="JSON manifest of existing Lean declarations")
    parser.add_argument("--deadline", type=float, default=15, help="hard wall seconds per invocation")
    parser.add_argument("--search-seconds", type=int,
                        help="Vampire search budget in seconds (defaults to 75%% of the wall deadline)")
    parser.add_argument("--mode", choices=MODES, action="append", help="repeat to select modes")
    parser.add_argument("--disable", choices=FEATURES, action="append", default=[],
                        help="disable this feature in every requested configuration")
    parser.add_argument("--no-ablations", action="store_true", help="skip individual feature switches")
    parser.add_argument("--focused-search", action="store_true",
                        help="include focused search and compare its export features")
    parser.add_argument("--reference", action="store_true", help="also run a reference-instance diagnostic")
    parser.add_argument("--mathlib", action="store_true", help="include the locally built Mathlib package and its dependencies")
    parser.add_argument("--core-build", type=Path, help="directory containing a frozen VampireHammer.olean")
    parser.add_argument("--output", type=Path, default=ROOT / "artifacts/fixed-premises")
    args = parser.parse_args()
    if not math.isfinite(args.deadline) or args.deadline <= 0:
        parser.error("--deadline must be a positive finite duration")
    if args.search_seconds is not None and args.search_seconds <= 0:
        parser.error("--search-seconds must be a positive integer")
    search_seconds = args.search_seconds or max(1, math.floor(args.deadline * 0.75))
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix="run-", dir=output))
    lake = ["lake", "-Kmathlib=false", "env"]
    package_paths = []
    if args.mathlib:
        packages = ROOT / ".lake/packages"
        if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
            parser.error("--mathlib requires a built Mathlib package in .lake/packages")
        package_paths = sorted(packages.glob("*/.lake/build/lib/lean"))
    core_path = subprocess.check_output(lake + ["printenv", "LEAN_PATH"], text=True, cwd=ROOT).strip()
    if args.core_build:
        snapshot = args.core_build.resolve()
        if not (snapshot / "VampireHammer.olean").is_file():
            parser.error("--core-build must contain VampireHammer.olean")
        core_path = os.pathsep.join([str(snapshot), core_path])
    lean_path = os.pathsep.join([str(directory), core_path, *map(str, package_paths)])
    lean = lake + ["env", f"LEAN_PATH={lean_path}", "lean"]
    subprocess.run(
        lean + [f"--root={FIXTURES}", "-o", str(directory / "FixedPremiseEval.olean"),
                str(FIXTURES / "FixedPremiseEval.lean")],
        check=True, cwd=ROOT,
    )
    try:
        available = available_options(lean)
    except (subprocess.CalledProcessError, ValueError) as error:
        parser.error(f"could not detect options in the selected build: {error}")
    has_grounding_modes = "vampire.irGroundingMode" in available
    modes = args.mode or (MODES if has_grounding_modes else ("current",))
    if not has_grounding_modes and any(mode != "current" for mode in modes):
        parser.error("this build provides only --mode current")
    features = {feature for feature in FEATURES if f"vampire.{feature}" in available}
    base_disabled = set(args.disable) & features
    cases = [(case, None) for case in args.cases]
    if args.declarations:
        try:
            cases.extend(declaration_cases(args.declarations, directory / "declarations"))
        except (OSError, ValueError) as error:
            parser.error(str(error))
    if not args.cases and not args.declarations:
        cases = [(FIXTURES / f"{name}.lean", None)
                 for name in ("Worklist", "Carriers", "Sections", "Inversion")]
    with (directory / "results.jsonl").open("w") as results:
        for numbered, (case, target) in enumerate(cases):
            for mode, disabled, reference in configurations(
                modes, base_disabled, not args.no_ablations, args.reference,
                tuple(feature for feature in FEATURES if feature in features
                      and (args.focused_search or feature not in FOCUSED_FEATURES)),
            ):
                result = evaluate(
                    case.resolve(), directory / str(numbered), lean, mode, disabled,
                    reference, args.deadline, search_seconds, available, args.focused_search,
                )
                if target:
                    result["declaration"] = target
                line = json.dumps(result, sort_keys=True)
                results.write(line + "\n")
                print(line, flush=True)


if __name__ == "__main__":
    main()

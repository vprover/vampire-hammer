#!/usr/bin/env python3
"""Measure structural clues in archived HAMMER-RESULT solver-stdout tarballs.

A feature counts once per theorem if seen in any complete saturation block.
first_short_clause looks only at the first complete block in archive order.
short_with_aliases includes short_clause and blocks where short goal clauses
reach additional c-tokens through ground naming axioms (alias_new_token).
alias_only counts theorems with no direct short_clause in any saved block.
Symbol identifiers are meaningful only within one rendering. A c-token is an
upper bound on a possible Lean lookup, since the archive lacks the symbol map.
The comparison TSV supplies independent labels, never features. These are
coverage statistics on saved tails, not solve rates or estimates of uplift.
"""

import argparse
from collections import Counter, defaultdict
import csv
import json
import re
import tarfile


# Vampire's printed CNF and VampireHammer.IR.TPTP.instanceName.
MARKER = re.compile(r"^% szs output (start|end) Saturation\b.*$", re.I | re.M)
CLAUSE = re.compile(r"^cnf\([^,]+,\s*(\w+),\s*(.*?)\)\.[ \t\r]*$", re.M | re.S)
TOKEN = re.compile(r"(?<![\w$])c[0-9]+_[a-zA-Z0-9_]*\b")
FLAT = re.compile(r"(?<![\w$])sF[0-9]+(?![\w$])")
PART = re.compile(r"[ct][0-9]+_[a-zA-Z0-9_]*|sF[0-9]+|[(),]")


def naming(body):
    """Recognize only positive ground naming units as in IR/Saturation.lean."""
    lhs, _, rhs = body.partition(" = ")
    if not FLAT.fullmatch(rhs) or not lhs.startswith("c") or not lhs.endswith(")"):
        return
    parts = PART.findall(lhs)
    if "".join(parts) != lhs:
        return
    depth = 0
    prev = ""
    for part in parts:
        if part == "(":
            if not prev.startswith(("c", "t")):
                return
            depth += 1
        elif part in (",", ")"):
            if not depth or prev in ("(", ","):
                return
            depth -= part == ")"
        elif prev and prev not in ("(", ","):
            return
        prev = part
    if not depth:
        return rhs, {part for part in parts if part.startswith(("c", "sF"))}


def blocks(tail):
    start = None
    for marker in MARKER.finditer(tail):
        if marker[1].lower() == "start":
            start = marker.end()
        elif start is not None:
            yield tail[start:marker.start()]
            start = None


def features(block):
    clauses = CLAUSE.findall(block)
    axioms = {s for role, body in clauses if role == "axiom" for s in TOKEN.findall(body)}
    names = []
    direct, reachable = set(), set()
    for role, body in clauses:
        short = body.count("|") < 4 and len(body.encode()) < 384
        if role == "axiom" and short and len(names) < 32 and " = sF" in body:
            pair = naming(body)
            if pair:
                names.append(pair)
        if role != "negated_conjecture":
            continue
        yield "goal_clause"
        if short:
            reachable.update(FLAT.findall(body))
        symbols = set(TOKEN.findall(body))
        if not symbols:
            continue
        yield "goal_token"
        if symbols & axioms:
            yield "shared_with_axiom"
        if symbols - axioms:
            yield "absent_from_axioms"
        if not short:
            continue
        direct.update(symbols)
        yield "short_clause"
        if "|" not in body:
            yield "short_unit"
            if "~" in body or "!=" in body:
                yield "short_negative_unit"
                if len(symbols) > 1:
                    yield "negative_unit_multiple_tokens"

    for _ in names:
        size = len(reachable)
        for key, args in names:
            if key in reachable:
                reachable.update(args)
        if len(reachable) == size:
            break
    if any(key.startswith("c") for key in reachable - direct):
        yield "alias_new_token"


def observations(archives, counts):
    for path in archives:
        with tarfile.open(path, "r|*") as archive:
            for entry in archive:
                if not entry.isfile() or not entry.name.endswith(".log"):
                    continue
                counts["logs"] += 1
                module = None
                for raw in archive.extractfile(entry):
                    if raw.startswith(b"% benchmark\tmodule\t"):
                        module = raw.decode().strip().split("\t")[-1]
                    elif raw.startswith(b"HAMMER-RESULT: "):
                        try:
                            result = json.loads(raw[len(b"HAMMER-RESULT: "):])
                        except (UnicodeDecodeError, json.JSONDecodeError):
                            counts["malformed_results"] += 1
                            continue
                        if not isinstance(result, dict) or not result.get("name") or not (
                            module or result.get("module")
                        ):
                            counts["malformed_results"] += 1
                            continue
                        counts["results"] += 1
                        for q in result.get("query_details") or []:
                            if not isinstance(q, dict):
                                continue
                            if q.get("szs_status") not in {"Satisfiable", "CounterSatisfiable"}:
                                continue
                            counts["model_queries"] += 1
                            tail = q.get("stdout_tail")
                            if not isinstance(tail, str) or not tail:
                                counts["missing_tails"] += 1
                                continue
                            for block in blocks(tail):
                                counts["complete_blocks"] += 1
                                yield result["name"], module or result["module"], block


def comparison_labels(path, column, names):
    labels = {}
    with open(path, newline="", encoding="utf-8") as file:
        reader = csv.DictReader(file, delimiter="\t")
        if not {"theorem", "eligible", column}.issubset(reader.fieldnames or []):
            raise ValueError(f"Expected theorem, eligible and {column} in {path}")
        for row in reader:
            name = row["theorem"]
            if name in names:
                if name in labels:
                    raise ValueError(f"Duplicate theorem in comparison: {name}")
                value = row[column] if row["eligible"].lower() == "true" else None
                labels[name] = value if value in ("true", "unknown") else "excluded"
    return labels


def analyze(archives, comparison=None, column="latest"):
    counts = Counter()
    modules = {}
    members = defaultdict(set)
    for name, module, block in observations(archives, counts):
        if modules.setdefault(name, module) != module:
            raise ValueError(f"Conflicting modules for {name}")
        flags = set(features(block))
        if name not in members["all"] and "short_clause" in flags:
            members["first_short_clause"].add(name)
        members["all"].add(name)
        for key in flags:
            members[key].add(name)

    if "alias_new_token" in members or "short_clause" in members:
        direct = members.get("short_clause", set())
        added = members.get("alias_new_token", set())
        members["short_with_aliases"] = added | direct
        members["alias_only"] = added - direct

    labels = comparison_labels(comparison, column, modules) if comparison else {}
    domains = {name: mod.removeprefix("Mathlib.").split(".")[0] for name, mod in modules.items()}
    totals = Counter(domains.values())
    report = {}
    for key, names in members.items():
        by_domain = Counter(domains[n] for n in names)
        rates = [(len(names) - by_domain[d]) / (len(modules) - size)
                 for d, size in totals.items() if size < len(modules)]
        row = dict(theorems=len(names), domains=len(by_domain),
                   modules=len({modules[n] for n in names}),
                   leave_one_domain_out=[min(rates), max(rates)] if rates else None)
        if comparison:
            row["comparison"] = Counter(labels.get(n, "missing") for n in names)
        report[key] = row
    return dict(coverage=counts, features=report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="+", help="Slurmy *_solver-stdout.tgz files")
    parser.add_argument("--comparison", help="optional comparison-search*.tsv")
    parser.add_argument("--column", default="latest", help="comparison column (default latest)")
    args = parser.parse_args()
    print(json.dumps(analyze(args.archives, args.comparison, args.column), indent=2, sort_keys=True))

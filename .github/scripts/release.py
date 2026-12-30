"""Pack Lake release archives and install them in a clean downstream project."""

from pathlib import Path
import os
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PARSER = ROOT / "vendor/tptp_parser"
VAMPIRE = ROOT / ".lake/vampire"
OUTPUT = ROOT / "dist"
REPO = "https://github.com/vprover/vampire-hammer"


def run(*args, cwd=ROOT):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        print(result.stdout[-5000:])
        result.check_returncode()
    return result.stdout


def pack(target):
    OUTPUT.mkdir(exist_ok=True)
    for name, folder in [("tptp_parser", PARSER), ("vampire_hammer", ROOT)]:
        path = OUTPUT / f"{name}-{target}.tar.gz"
        print(f"Packing {path}", flush=True)
        with tarfile.open(path, "w:gz", compresslevel=3) as archive:
            for item in sorted((folder / ".lake/build").iterdir()):
                archive.add(item, item.name)
            if folder == PARSER:
                archive.add(PARSER / "LICENSE", "licenses/parser.txt")
                continue
            exe = "vampire.exe" if os.name == "nt" else "vampire"
            archive.add(VAMPIRE / "build" / exe, "bin/" + exe)
            archive.add(VAMPIRE / "built-from", "bin/built-from")
            if os.name == "nt":
                for dll in (VAMPIRE / "build").glob("cyg*.dll"):
                    archive.add(dll, "bin/" + dll.name)
            archive.add(ROOT / "LICENCE", "licenses/hammer.txt")
            for file in ["LICENCE", "AUTHORS", "cadical/LICENSE", "Minisat/core/Solver.cc"]:
                archive.add(VAMPIRE / "source" / file, "licenses/vampire/" + file)


def check(work, target):
    # A local release mirror exercises Lake's real tag lookup and download
    # without publishing a tag or depending on GitHub credentials.
    tag = "v0.0.0-test"
    assets = work / "releases/download" / tag
    assets.mkdir(parents=True)
    for file in OUTPUT.glob(f"*-{target}.tar.gz"):
        shutil.copyfile(file, assets / file.name)
    dep = work / "hammer"
    for file in run("git", "ls-files", "-z").split("\0"):
        if not file:
            continue
        dest = dep / file
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / file, dest)
    for lakefile in [dep / "lakefile.lean", dep / "vendor/tptp_parser/lakefile.lean"]:
        text = lakefile.read_text(encoding="utf-8")
        lakefile.write_text(text.replace(REPO, work.as_uri()), encoding="utf-8")
    run("git", "init", "-q", cwd=dep)
    run("git", "-c", "core.autocrlf=false", "add", ".", cwd=dep)
    run("git", "-c", "user.name=CI", "-c", "user.email=ci@example.invalid",
        "commit", "-qm", "Test release", cwd=dep)
    run("git", "tag", tag, cwd=dep)
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    shutil.copyfile(ROOT / ".github/scripts/Smoke.lean", work / "Smoke.lean")
    (work / "lakefile.toml").write_text(
        'name = "consumer"\n[[require]]\nname = "vampire_hammer"\npath = "hammer"\n')
    run("lake", "update", cwd=work)
    # Block the source checkout. A missing release must fail this test.
    (dep / ".lake").mkdir(exist_ok=True)
    (dep / ".lake/vampire").touch()
    log = run("lake", "build", "VampireHammer:shared", cwd=work)
    print(log[-1500:])
    for name, folder in [("vampire_hammer", dep), ("tptp_parser", dep / "vendor/tptp_parser")]:
        if not (folder / ".lake" / f"{name}-{target}.tar.gz").is_file():
            raise RuntimeError(f"Lake did not fetch {name}")
    if "] Built " in log or "] Building " in log:
        raise RuntimeError("Lake rebuilt release artifacts")
    proof = run("lake", "lean", "Smoke.lean", cwd=work)
    print(proof)
    if "] Built " in proof or "replayed successfully" not in proof or "sorryAx" in proof or "PANIC at" in proof:
        raise RuntimeError("Installed proof replay failed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        info = work / "Platform.lean"
        info.write_text("#eval IO.println System.Platform.target\n")
        target = run("lean", info).strip()
        pack(target)
        check(work, target)

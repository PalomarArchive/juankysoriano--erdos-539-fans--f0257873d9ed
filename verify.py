"""Reproduce the finite tests and check the Lean declarations from the paper."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CLAIMS = {"GcdFans."+s for s in ["concatenate", "peak_transfer", "signed_product",
                                "weighted_step", "projection_budget"]}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd=ROOT, success=True):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if success and p.returncode != 0:
        raise SystemExit(p.stdout)
    return p


def check_lean():
    for path in (ROOT/"lean").glob("*.lean"):
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
                     path.read_text()):
            raise SystemExit(f"Review forbidden token in {path.name}")
    log = run(["lake", "env", "lean", "lean/Audit539.lean"]).stdout
    print(log.strip())
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if {t for t, _ in reports} != CLAIMS or len(reports) != len(CLAIMS):
        raise SystemExit("Unexpected audit roster")
    for decl, axioms in reports:
        if set(x.strip() for x in axioms.split(",")) - AXIOMS:
            raise SystemExit(f"Unexpected axiom in {decl}")
    print("PASS  all five declarations use standard axioms only")


def controls():
    cases = [
        ("Assembly", "b * (C.image g).card ≤", "(b+1) * (C.image g).card ≤",
         "one extra output per vertical value"),
        ("Budget", "X ≤ 46*T^2 := by", "X ≤ 1*T^2 := by", "insufficient quadratic budget"),
    ]
    with tempfile.TemporaryDirectory() as d:
        for name, old, new, label in cases:
            source = (ROOT/"lean"/f"{name}.lean").read_text()
            if source.count(old) != 1:
                raise SystemExit("Control no longer applies")
            file = Path(d)/f"{name}Check.lean"
            file.write_text(source)
            run(["lake", "env", "lean", str(file)])
            file.write_text(source.replace(old, new))
            p = run(["lake", "env", "lean", str(file)], success=False)
            if p.returncode == 0 or "error:" not in p.stdout or "unknown module" in p.stdout.lower():
                raise SystemExit(f"Control failed for {name}")
            print(f"PASS  Lean rejected {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="run leanchecker on the audit module")
    args = parser.parse_args()
    print(run([sys.executable, "-B", "review/check.py"]).stdout.strip())
    check_lean()
    controls()
    if args.fresh:
        print(run(["lake", "env", "leanchecker", "--fresh", "-v", "Audit539"]).stdout.strip())
        print("PASS  fresh kernel replay of Audit539 and its imports")


if __name__ == "__main__":
    main()

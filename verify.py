"""Reproduce the finite tests and check the Lean declarations from the paper."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ORIGINAL = {"GcdFans."+s for s in ["concatenate", "peak_transfer", "signed_product",
                                "weighted_step", "projection_budget"]}
SCALE = {"GcdFans."+s for s in ["common_mask", "parts_bounds", "avg_join",
                                "fan_estimate", "geometric_lower", "integer_scale",
                                "cofactor_scale", "threshold_scale"]}
SCALE.add("Erdos539Geometry.exists_elementary_integer_dimension_subset")
AUDITS = {"Audit539": ORIGINAL, "ScaleAudit": SCALE}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd=ROOT, success=True):
    p = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if success and p.returncode != 0:
        raise SystemExit(p.stdout)
    return p


def check_lean():
    for path in (ROOT/"lean").rglob("*.lean"):
        if path == ROOT/"lean"/"FansChallenge.lean":
            if path.read_text().count("  sorry") != 2:
                raise SystemExit("Unexpected Comparator statement file")
            continue
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b",
                     path.read_text()):
            raise SystemExit(f"Review forbidden token in {path.name}")
    for module, claims in AUDITS.items():
        log = run(["lake", "env", "lean", f"lean/{module}.lean"]).stdout
        print(log.strip())
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        if {t for t, _ in reports} != claims or len(reports) != len(claims):
            raise SystemExit("Unexpected audit roster")
        for decl, axioms in reports:
            if set(x.strip() for x in axioms.split(",")) - AXIOMS:
                raise SystemExit(f"Unexpected axiom in {decl}")
        print(f"PASS  all {len(claims)} declarations from {module} use standard axioms only")


def controls():
    cases = [
        ("Assembly", "b * (C.image g).card ≤", "(b+1) * (C.image g).card ≤",
         "one extra output per vertical value"),
        ("Budget", "X ≤ 46*T^2 := by", "X ≤ 1*T^2 := by", "insufficient quadratic budget"),
        ("Scale", "Real.log A.card / Real.log 2) / 2080", "Real.log A.card / Real.log 2) / 1",
         "unsupported strengthening in the integer statement"),
        ("Scale", "Erdos539.cofactorThreshold (n+1) := by", "Erdos539.cofactorThreshold 0 := by",
         "use of the empty set threshold for all cardinalities"),
    ]
    checked = set()
    with tempfile.TemporaryDirectory() as d:
        for name, old, new, label in cases:
            source = (ROOT/"lean"/f"{name}.lean").read_text()
            if source.count(old) != 1:
                raise SystemExit("Control no longer applies")
            file = Path(d)/f"{name}Check.lean"
            if name not in checked:
                file.write_text(source)
                run(["lake", "env", "lean", str(file)])
                checked.add(name)
            file.write_text(source.replace(old, new))
            p = run(["lake", "env", "lean", str(file)], success=False)
            if (p.returncode == 0 or "error:" not in p.stdout or
                    any(s in p.stdout.lower() for s in ("unknown module", "unknown identifier",
                                                       "timeout", "unexpected token"))):
                raise SystemExit(f"Control failed for {name}")
            print(f"PASS  Lean rejected {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="run leanchecker on the audit module")
    args = parser.parse_args()
    print(run([sys.executable, "-B", "review/check.py"]).stdout.strip())
    check_lean()
    with tempfile.TemporaryDirectory() as d:
        endpoint = Path(d)/"CheckEndpoints.lean"
        endpoint.write_text("import FansSolution\n#print axioms Palomar539.positive_lower\n"
                            "#print axioms Palomar539.including_zero\n")
        log = run(["lake", "env", "lean", str(endpoint)]).stdout
        if set(re.findall(r"'([^']+)' depends on axioms:", log)) != {
            "Palomar539.positive_lower", "Palomar539.including_zero"
        }:
            raise SystemExit("Missing comparison endpoints")
        if any(set(a.strip() for a in ax.split(",")) != AXIOMS
               for ax in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)):
            raise SystemExit("Unexpected comparator endpoint axioms")
        print(log.strip())
    controls()
    if args.fresh:
        for module in [*AUDITS, 'FansSolution']:
            print(run(["lake", "env", "leanchecker", "--fresh", "-v", module]).stdout.strip())
            print(f"PASS  fresh kernel replay of {module} and its imports")


if __name__ == "__main__":
    main()

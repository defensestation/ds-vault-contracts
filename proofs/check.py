"""Builds the Lean proofs and checks that each theorem rests only on the standard axioms."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(*cmd, stdin=None):
    proc = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, input=stdin)
    if proc.returncode:
        sys.exit(f"{' '.join(cmd)} failed\n{proc.stdout}{proc.stderr}")
    return proc.stdout


def audit():
    run("lake", "build")
    names = []
    for path in sorted((ROOT / "Vaults").glob("*.lean")):
        source = path.read_text()
        # All modules use a single namespace and top-level named theorems.
        ns = re.search(r"^namespace (Vaults\.\w+)$", source, re.M)
        local = re.findall(r"^theorem (\w+)", source, re.M)
        if not ns or not local or re.search(r"\b(sorry|admit|axiom|unsafe)\b", source):
            sys.exit(f"Inspect namespace, theorem list and proof placeholders in {path}")
        names.extend(f"{ns[1]}.{name}" for name in local)
    if not names:
        sys.exit("Missing proofs")
    query = "import Vaults\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = run("lake", "env", "lean", "--stdin", stdin=query)
    for name in names:
        match = re.search(rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
        if not match:
            sys.exit(f"Missing axiom report for {name}\n{report}")
        deps = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
        if deps - {"propext", "Classical.choice", "Quot.sound"}:
            sys.exit(f"Unexpected axioms for {name}: {deps}")
    print(f"Lean built and audited {len(names)} named theorems")


if __name__ == "__main__":
    audit()
    for name in ("Backend", "Continuity", "Unlock", "Scenario"):
        run("lake", "env", "lean", f"{name}Checks.lean")
        print(f"{name} examples passed")

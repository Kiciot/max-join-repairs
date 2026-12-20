"""Rebuild the proofs, audit their axioms, and replay the exported proof terms."""

import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def main():
    version = run("lean", "--version", text=True, stdout=subprocess.PIPE).stdout.strip()
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not re.search(r"\bversion " + re.escape(pin) + r"(?=,|\))", version):
        raise SystemExit(f"This project pins Lean {pin}. Found {version}")
    print(version, flush=True)
    prefix = Path(run("lean", "--print-prefix", text=True, stdout=subprocess.PIPE).stdout.strip())
    run("lake", "build")
    run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    run("lake", "env", "leanchecker", "--fresh", "--verbose", "JoinBounds")

    entries = [
        line.split()[-1] for line in (ROOT / "Audit.lean").read_text().splitlines()
        if line.startswith("#print axioms ")
    ]
    if not entries or len(entries) != len(set(entries)):
        raise SystemExit("The list of exported results is empty or contains duplicate names.")
    print(f"Exporting {len(entries)} named results with their complete dependencies.", flush=True)
    with tempfile.TemporaryDirectory(prefix="join-bounds-") as tmp:
        export = Path(tmp) / "proofs.ndjson"
        with export.open("wb") as output:
            run("lake", "env", str(prefix / "bin" / "leanexport"), "JoinBounds", "--",
                *entries, stdout=output)
        run("lake", "env", "leanchecker", "--from-export", str(export))
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_success_message": True,
        }))
        print("Independent proof-term replay with Nanoda.", flush=True)
        run(str(prefix / "bin" / "nanoda_bin"), str(config))


if __name__ == "__main__":
    main()

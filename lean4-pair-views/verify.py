"""Rebuild the Section 7 and 8 proof components and replay Table 3 using the standard library."""
import argparse
import gzip
import hashlib
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def call(command, env, *, stdin=None, stdout=None, reject=False):
    result = subprocess.run([str(x) for x in command], cwd=ROOT, env=env, stdin=stdin,
                            stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE)
    out = ((result.stdout or b"") + result.stderr).decode(errors="replace")
    if reject:
        require(result.returncode != 0, "a checker accepted the deliberately invalid proof")
        return out
    if result.returncode:
        raise RuntimeError(out.strip() or f"command failed: {command[0]}")
    if out.strip():
        print(out.rstrip(), flush=True)
    return out


def materialize_data(directory):
    manifest = json.loads((ROOT / "data" / "sources.json").read_text())
    for name, expected in manifest.items():
        source = ROOT / "data" / name
        raw = source.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == expected, f"wrong input SHA-256: {name}")
        (directory / source.stem).write_bytes(gzip.decompress(raw))
    print("Four original compressed inputs matched their SHA-256 digests.", flush=True)


def audit_names(output, targets):
    found = set(re.findall(r"^'([^']+)' does not depend on any axioms$", output, re.M))
    for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        used = {x.strip() for x in deps.split(",") if x.strip()}
        require(used <= ALLOWED, f"unexpected axiom for {name}: {used - ALLOWED}")
        found.add(name)
    require(found == set(targets), "the axiom report does not cover the declared targets")


def audit_export(original, invalid, targets, commit):
    names, theorems, axioms = {0: ""}, set(), set()
    zero, changed, toolchain = None, False, None
    with original.open() as inp, invalid.open("w") as out:
        for line in inp:
            record = json.loads(line)
            if "meta" in record:
                toolchain = record["meta"]["lean"]["githash"]
            if "in" in record:
                segment = record.get("str") or record["num"]
                prefix = names[segment["pre"]]
                key = segment["str"] if "str" in segment else str(segment["i"])
                names[record["in"]] = prefix + "." + key if prefix else key
            if record.get("natVal") == "0":
                zero = record["ie"]
            if "axiom" in record:
                axioms.add(names[record["axiom"]["name"]])
            if "thm" in record:
                name = names[record["thm"]["name"]]
                theorems.add(name)
                if name == "JoinAudit.joint_sharp_guarantee":
                    require(zero is not None, "missing zero literal for the negative control")
                    record["thm"]["value"] = zero
                    line = json.dumps(record, separators=(",", ":")) + "\n"
                    changed = True
            out.write(line)
    require(toolchain == commit, "unexpected export toolchain")
    require(set(targets) <= theorems and axioms == ALLOWED and changed,
            "main theorem, axiom list or negative control missing in export")
    print(f"Export contains all {len(targets)} target theorems and exactly the three configured axioms.",
          flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, help="bin directory of the pinned official Lean distribution")
    ap.add_argument("--save-export", type=Path, help="save the validated declaration stream as gzip")
    args = ap.parse_args()
    env = dict(os.environ)
    selected = args.bin
    if selected is None and sys.platform == "darwin" and platform.machine() == "arm64":
        cached = Path.home() / "Library" / "Caches" / "VLDB-Join-Bounds" / "lean-4.36.0-darwin_aarch64" / "bin"
        if (cached / "lean").is_file():
            selected = cached
    if selected:
        env["PATH"] = str(selected.resolve()) + os.pathsep + env.get("PATH", "")
    lean = shutil.which("lean", path=env.get("PATH"))
    require(lean, "Install the pinned toolchain with elan or pass --bin /path/to/lean/bin.")
    info = json.loads((ROOT / "toolchain.json").read_text())
    version = call([lean, "--version"], env)
    require("version " + info["version"] + "," in version and info["commit"] in version,
            "the executable does not match the pinned Lean release")
    prefix = subprocess.check_output([lean, "--print-prefix"], cwd=ROOT, env=env, text=True).strip()
    bin_dir = Path(prefix) / "bin"
    env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", "")
    lake = bin_dir / "lake"
    targets = re.findall(r"^#print axioms (JoinAudit(?:\.\w+)+)$", (ROOT / "Audit.lean").read_text(), re.M)
    require(len(targets) == len(set(targets)) == 19, "expected nineteen signature theorems")
    call([lake, "build"], env)
    output = call([lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"], env)
    audit_names(output, targets)
    with tempfile.TemporaryDirectory(prefix="join-proof-") as scratch:
        directory = Path(scratch)
        export, corrupt = directory / "proof.ndjson", directory / "wrong.ndjson"
        with export.open("wb") as file:
            call([lake, "env", "leanexport", "JoinAudit", "--", *targets], env, stdout=file)
        audit_export(export, corrupt, targets, info["commit"])
        standard = [lake, "env", "leanchecker", "--from-export"]
        external = [bin_dir / "nanoda_bin", ROOT / "nanoda.json"]
        call([*standard, export], env)
        with export.open("rb") as stream:
            check = call(external, env, stdin=stream)
        require(re.search(r"Checked \d+ declarations with no errors", check),
                "Nanoda did not confirm the complete export")
        bad = call([*standard, corrupt], env, reject=True)
        require("JoinAudit.joint_sharp_guarantee" in bad, "unexpected failure in the kernel control")
        with corrupt.open("rb") as stream:
            call(external, env, stdin=stream, reject=True)
        print("Both checkers rejected the replacement of the joint-guarantee proof by the numeral zero.",
              flush=True)
        if args.save_export:
            with args.save_export.open("wb") as file:
                with gzip.GzipFile(filename="", mode="wb", fileobj=file, mtime=0) as compressed:
                    compressed.write(export.read_bytes())
        materialize_data(directory)
        call([sys.executable, "-B", ROOT / "replay" / "propose.py", directory], env)
        call([lake, "env", "lean", "-DwarningAsError=true", "--run", "replay/Leipzig.lean", directory], env)
    print("Verification complete.", flush=True)


if __name__ == "__main__":
    main()

"""Build a paper's Lean project, audit all declarations and replay the entry module."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path

AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def check_axioms(names, report):
    found = {}
    for name in names:
        matches = re.findall(
            rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
            report,
            re.MULTILINE,
        )
        if len(matches) != 1:
            raise SystemExit(f"Expected one axiom report for {name}")
        used = {x.strip() for x in matches[0].split(",") if x.strip()}
        found[name] = used
        if extra := used - AXIOMS:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    print(f"Checked axiom dependencies of {len(names)} theorems.", flush=True)
    return found


def local_modules(root):
    files = {}
    for source in sorted(
        p
        for d in root.iterdir()
        if d.name not in {".lake", ".git"}
        for p in ([d] if not d.is_dir() else [d, *d.rglob("*")])
    ):
        if source.is_symlink():
            raise SystemExit(f"Unexpected symlink in project: {source}")
        if source.suffix != ".lean":
            continue
        if not source.is_relative_to(root / "checks") or not source.is_file():
            raise SystemExit(f"Unexpected Lean file: {source}")
        parts = source.relative_to(root / "checks").with_suffix("").parts
        if any(not re.fullmatch(r"[A-Za-z_]\w*", part) for part in parts):
            raise SystemExit(f"Unexpected module path: {source}")
        files[".".join(parts)] = source
    return files


def distinct(pairs):
    values = dict(pairs)
    if len(values) != len(pairs):
        raise SystemExit("Duplicate field in Lean output")
    return values


def audit(root, files, endpoints):
    request = json.dumps({"modules": list(files), "theorems": list(endpoints)})
    tool = Path(__file__).with_name("Audit.lean").resolve()
    result = subprocess.check_output(
        ["lake", "env", "lean", "--run", tool], cwd=root, input=request, text=True
    )
    report = json.loads(result, object_pairs_hook=distinct)
    if [m["module"] for m in report["modules"]] != list(files):
        raise SystemExit("Incomplete or duplicate module inventory")
    if {n: set(a) for n, a in report["endpoints"].items()} != endpoints:
        raise SystemExit("Endpoint results disagree with #print axioms")
    seen = set()
    theorems = 0
    for mod in report["modules"]:
        name = mod["module"]
        src = files[name]
        obj = (root / mod["olean"]).resolve()
        expected = (
            root / ".lake/build/lib/lean" / src.relative_to(root / "checks").with_suffix(".olean")
        )
        if (root / mod["source"]).resolve() != src or obj != expected or not obj.is_file():
            raise SystemExit(f"Wrong file for {name}: {obj}")
        rows = mod["declarations"]
        if [d["name"] for d in rows] != mod["names"]:
            raise SystemExit(f"Missing declarations in {name}")
        for row in rows:
            declaration = row["name"]
            if declaration in seen:
                raise SystemExit(f"Duplicate declaration {declaration}")
            seen.add(declaration)
            used = set(row["axioms"])
            if extra := used - AXIOMS:
                raise SystemExit(f"{declaration} uses unexpected axioms {sorted(extra)}")
            if declaration in endpoints and (not row["theorem"] or used != endpoints[declaration]):
                raise SystemExit(f"Conflicting reports for {declaration}")
            theorems += row["theorem"]
    print(
        f"Audited {len(seen)} declarations including {theorems} theorems in {len(files)} modules.",
        flush=True,
    )


def check_nanoda(root, module, names):
    exporter = shutil.which("lean4export")
    kernel = shutil.which("nanoda_bin")
    if not exporter or not kernel:
        raise SystemExit("Put lean4export and nanoda_bin on PATH. See FORMAL.md.")
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp) / "proof.ndjson"
        config = Path(tmp) / "nanoda.json"
        with data.open("wb") as f:
            subprocess.run(
                ["lake", "env", exporter, module, "--", *names], cwd=root, stdout=f, check=True
            )
        with data.open("rb") as f:
            print("Export SHA-256", hashlib.file_digest(f, "sha256").hexdigest(), flush=True)
        options = {
            "export_file_path": str(data.resolve()),
            "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "stack_size_bytes": 64 << 20,
            "num_threads": 3,
            "print_success_message": True,
            "pp_declars": names,
            "pp_to_stdout": True,
            "pp_options": {"proofs": False, "width": 105},
        }
        config.write_text(json.dumps(options))
        output = subprocess.check_output([kernel, config.resolve()], cwd=root, text=True)
        print(output.rstrip())
        if not re.search(r"^Checked [1-9]\d* declarations with no errors\s*\Z", output, re.M):
            raise SystemExit("Missing nanoda success report")
        for name in names:
            if not re.search(rf"^theorem {re.escape(name)}(?=\.\{{|\s)", output, re.M):
                raise SystemExit(f"Missing exported theorem {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path, default=Path.cwd())
    parser.add_argument("--nanoda", action="store_true", help="also check with the Rust kernel")
    args = parser.parse_args()
    root = args.project.resolve()
    files = local_modules(root)
    spec = tomllib.loads((root / "checks/formal.toml").read_text())
    module, names = spec["module"], spec["theorems"]
    if not names or len(set(names)) != len(names):
        raise SystemExit("Expected distinct theorem names in formal.toml")
    if any(not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", n) for n in [module, *names]):
        raise SystemExit("Invalid Lean name in formal.toml")
    pin = (root / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    actual = subprocess.check_output(["lean", "--short-version"], cwd=root, text=True).strip()
    if actual != pin:
        raise SystemExit(f"Expected Lean {pin}, got {actual}")
    if module not in files:
        raise SystemExit(f"{module} has no local source")
    subprocess.run(
        ["lake", "--rehash", "--wfail", "build", module, *(f"@/+{m}" for m in files)],
        cwd=root,
        check=True,
    )
    source = f"import {module}\n" + "".join(f"#print axioms {name}\n" for name in names)
    report = subprocess.check_output(
        ["lake", "env", "lean", "--stdin"], cwd=root, input=source, text=True
    )
    print(report.rstrip())
    audit(root, files, check_axioms(names, report))
    subprocess.run(["lake", "env", "leanchecker", "--fresh", module], cwd=root, check=True)
    if args.nanoda:
        check_nanoda(root, module, names)


if __name__ == "__main__":
    main()

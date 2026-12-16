#!/usr/bin/env python3
"""Check this repository's sources, and any unpacked certificate bundles, against the certificate records.

  python3 verify.py            sources in the repository
  python3 verify.py --bundles  also every generated module and fixture the final theorems import or read

Files in EDITED differ from their recorded hashes: gross/lakefile.toml adds the PauliBridge library,
and two_gross/CERTIFIED.json has its build paths made relative to the package.
"""
import csv, hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
EDITED = {"gross/lakefile.toml", "two_gross/lakefile.toml", "two_gross/CERTIFIED.json"}
BUILD_ROOTS = {"gross": ("LeanBB/", "certificates/", "source/"),
               "two_gross": ("LeanBB/", "TwoGross512/", "certificates/", "source/")}


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def records():
    out = {}
    gross = json.load(open(os.path.join(HERE, "gross/CERTIFICATION_MANIFEST.json")))
    for f in gross["source_files"]:
        out["gross/" + f["path"]] = f["sha256"]
    with open(os.path.join(HERE, "gross/PAULI_BRIDGE_MANIFEST.tsv")) as f:
        for row in csv.DictReader(f, delimiter="\t"):
            out["gross/" + row["path"]] = row["sha256"]
    two = json.load(open(os.path.join(HERE, "two_gross/PACKAGE_MANIFEST.json")))
    for f in two["files"]:
        out["two_gross/" + f["path"]] = f["sha256"]
    return out


def required(path):
    package, rel = path.split("/", 1)
    if rel.startswith(("PauliBridge/", "response_data/")):
        return True
    return rel.startswith(BUILD_ROOTS[package])


def check_receipts(want):
    bad = 0
    for package, name in [("gross", "gross"), ("gross", "pauli_bridge"), ("two_gross", "two_gross")]:
        rows = [json.loads(line) for line in open(os.path.join(HERE, package, "receipts", name + ".jsonl"))]
        for r in rows:
            path = f"{package}/{r['module'].replace('.', '/')}.lean"
            if want.get(path) != r["source_sha256"]:
                bad += 1
                print("receipt does not match the record", path)
        logged = [r for r in rows if "exit_code" in r]
        print(f"{name}: {len(rows)} module receipts, {sum(r['exit_code'] == 0 for r in logged)} of {len(logged)} logged compiles exit 0")
    return bad


def main():
    bundles = "--bundles" in sys.argv[1:]
    want = records()
    checked = missing = 0
    bad = []
    for path, digest in sorted(want.items()):
        if path in EDITED:
            continue
        full = os.path.join(HERE, path)
        if not os.path.exists(full):
            if bundles and required(path):
                missing += 1
                if missing <= 10:
                    print("missing", path)
            continue
        checked += 1
        if sha256(full) != digest:
            bad.append(path)
            print("hash mismatch", path)
    print(f"{checked} files match the records, {len(bad)} differ" + (f", {missing} required files missing" if bundles else ""))
    receipt_bad = check_receipts(want)
    sys.exit(1 if bad or missing or receipt_bad else 0)


if __name__ == "__main__":
    main()

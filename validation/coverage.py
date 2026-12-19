"""Check target coverage and declared axioms in the Lean NDJSON export (format 3.1)."""
import hashlib
import json
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    source, targets = map(Path, sys.argv[1:])
    requested = targets.read_text(encoding="utf-8").splitlines()
    required = set(requested)
    require(len(required) == len(requested) > 0, "Duplicate or empty target list")
    names = {0: ""}
    seen, axioms = set(), set()
    digest = hashlib.sha256()
    with source.open("rb") as stream:
        for i, line in enumerate(stream, 1):
            digest.update(line)
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                obj = row.get("str", row.get("num"))
                parent = names[obj["pre"]]
                part = obj.get("str", str(obj.get("i")))
                names[row["in"]] = (parent + "." if parent else "") + part
            elif line.startswith(b'{"thm":'):
                row = json.loads(line)["thm"]
                require("value" in row, "Theorem with missing proof")
                seen.add(names[row["name"]])
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif i == 1:
                metadata = json.loads(line)["meta"]
                require(metadata["format"]["version"] == "3.1.0", "Unexpected export format")
                require(metadata["lean"]["version"] == "4.34.1", "Unexpected Lean version")
    require(not required - seen, f"Missing targets {sorted(required - seen)}")
    require(axioms == {"propext", "Classical.choice", "Quot.sound"}, f"Axioms {axioms}")
    print(f"Covered {len(required)} theorems with proof bodies")
    print("Declared axioms", *sorted(axioms))
    print("Export SHA256", digest.hexdigest())


if __name__ == "__main__":
    main()


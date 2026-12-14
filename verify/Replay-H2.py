import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


TARGETS = (
    "Jacobsthal.h2",
    "Jacobsthal.superlog",
    "Jacobsthal.interval_saving",
    "Jacobsthal.jacobsthal_eq_sup",
)
AXIOMS = {("propext",), ("Classical", "choice"), ("Quot", "sound")}


def inspect_export(path, expected_hash):
    digest = hashlib.sha256()
    names = [()]
    axioms = set()
    wanted = {tuple(target.split(".")) for target in TARGETS}
    found = set()
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0 export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                if obj["in"] != len(names):
                    raise ValueError("Unexpected name index")
                part = obj.get("str", obj.get("num"))
                names.append(names[part["pre"]] + (part.get("str", part.get("i")),))
            elif "axiom" in obj:
                entry = obj["axiom"]
                name = names[entry["name"]]
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
            else:
                count += 1
                entry = obj["thm"]
                name = names[entry["name"]]
                if name in wanted:
                    if name in found or entry["levelParams"] or "value" not in entry:
                        raise ValueError(f"Unexpected declaration {name}")
                    found.add(name)
    if found != wanted or axioms != AXIOMS:
        raise ValueError(f"Missing theorems {wanted - found} or axioms {AXIOMS - axioms}")
    checksum = digest.hexdigest()
    if expected_hash and checksum != expected_hash.lower():
        raise ValueError(f"SHA256 mismatch {checksum}")
    print(f"SHA256 {checksum}")
    print(f"{count} theorem entries including {', '.join(TARGETS)}")
    print("Axioms", ", ".join(sorted(".".join(name) for name in axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    parser.add_argument("--sha256")
    parser.add_argument("--export", action="store_true")
    parser.add_argument("--inspect-only", action="store_true")
    parser.add_argument("--bin", type=Path)
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    if args.bin:
        os.environ["PATH"] = str(args.bin.resolve()) + os.pathsep + os.environ["PATH"]
    if args.export:
        with args.file.open("xb") as stream:
            subprocess.run(
                ["leanexport", "JacobsthalUnconditional", "--", *TARGETS],
                stdout=stream,
                check=True,
            )
    inspect_export(args.file, args.sha256)
    if not args.inspect_only:
        os.environ.pop("LEAN_PATH", None)
        subprocess.run(["leanchecker", "--from-export", str(args.file.resolve())], check=True)


if __name__ == "__main__":
    main()

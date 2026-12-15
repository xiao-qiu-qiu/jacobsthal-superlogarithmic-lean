"""Audit and replay the Lean 4.36 proof export without any project imports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from collections import Counter


ROOTS = (
    "Jacobsthal.h2",
    "Jacobsthal.superlog",
    "Jacobsthal.interval_saving",
    "Jacobsthal.jacobsthal_eq_sup",
    "Jacobsthal.fixed_rate_all",
    "Jacobsthal.explicit_rate",
    "Jacobsthal.all_k",
    "Jacobsthal.all_intervals",
    "Jacobsthal.numeric_bound",
    "Jacobsthal.numeric_intervals",
)
REQUIRED = (
    "Jacobsthal.Effective.kernelError_mono",
    "Jacobsthal.Effective.kernelError_bounds",
    "Jacobsthal.Effective.convolution_lower",
    "Jacobsthal.Effective.square_weight",
    "Jacobsthal.Effective.kernel_remainder",
    "Jacobsthal.Effective.series_at_one",
    "Jacobsthal.Effective.compact_lower",
    "Jacobsthal.Effective.gap_of_lower",
    "Jacobsthal.Effective.zero_gap_log",
    "Jacobsthal.Effective.zero_gap",
    "Jacobsthal.Page.Selection.explicit_gap",
    "Jacobsthal.Page.Family.separation",
    "Jacobsthal.Page.Family.fixed_layer",
    "Jacobsthal.Page.Family.fixed_end",
    "Jacobsthal.Signed.Boundary.fixed_center",
    "Jacobsthal.Effective.window_of_start",
    "Jacobsthal.Effective.fixed_parameters",
    "Jacobsthal.Effective.cutoffs_exist",
    "Jacobsthal.Effective.Cutoffs.controlled",
    "Jacobsthal.Effective.Window.fixed_scale",
    "Jacobsthal.Effective.Window.fixed_root",
    "Jacobsthal.Page.Family.separation_at",
    "Jacobsthal.fiber_sieve_at",
    "Jacobsthal.Return.Schedule.ceiling_bound",
    "Jacobsthal.Signed.Boundary.Inputs.stopped_three",
    "Jacobsthal.Signed.Boundary.Data.natural_inputs",
    "Jacobsthal.Signed.Boundary.slab_rate",
    "Jacobsthal.Signed.Boundary.Inputs.panel_additive",
    "Jacobsthal.Signed.Boundary.Inputs.route_absolute",
    "Jacobsthal.Signed.Boundary.synchronize_explicit",
    "Jacobsthal.Signed.Boundary.interior_explicit",
    "Jacobsthal.Effective.Recipe.depth_eq",
    "Jacobsthal.Page.rational_families",
    "Jacobsthal.Page.Selection.narrow",
    "Jacobsthal.Page.Family.profile_unique",
    "Jacobsthal.Page.Family.uniform_estimates",
    "Jacobsthal.effective_from_cutoffs",
    "Jacobsthal.finite_upper",
    "Jacobsthal.Effective.Recipe.denominator_bound",
    "H2ANT.DirichletLFunctions.norm_deriv_LFunction_near_one_explicit",
    "H2ANT.DirichletLFunctions.zeroFreeRegion",
    "H2ANT.DirichletLFunctions.landau_two_characters",
    "H2ANT.PrimeDistribution.nonprincipal_psi_sqrtLog_explicit",
    "H2ANT.PrimeDistribution.principal_psi_sub_linear_uniform_exp",
    "H2ANT.PrimeDistribution.abs_theta_sub_id_le_exp",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BLOCKED = {"Jacobsthal.Obstruction", "Jacobsthal.Exceptional"}
EXCLUDED = (
    "siegel", "walfisz", "sorryax", ".page_theorem", ".page_zerofree_region_primitivecharacter",
    ".page_lower_bound_of_no_zero", ".estermann_",
)
TAGS = ("in", "thm", "axiom", "def", "opaque", "inductive", "quot")
MARKERS = tuple(b'{"' + key.encode() + b'":' for key in TAGS)


def inspect_export(path, expected=None, inventory=None):
    required = set(ROOTS + REQUIRED)
    found = set()
    axioms = set()
    names = [()]
    counts = Counter()
    digest = hashlib.sha256()
    selected = []
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0, export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith(MARKERS):
                continue
            obj = json.loads(line)
            if "in" in obj:
                if obj["in"] != len(names):
                    raise ValueError("Nonconsecutive name index")
                part = obj.get("str", obj.get("num"))
                names.append(names[part["pre"]] + (part.get("str", part.get("i")),))
                continue
            tag, entry = next(iter(obj.items()))
            records = ((tag, entry),)
            if tag == "inductive":
                records = ((key, item) for key in ("types", "ctors", "recs") for item in entry[key])
            for kind, record in records:
                parts = names[record["name"]]
                name = ".".join(map(str, parts))
                counts[kind] += 1
                if name in BLOCKED or any(word in name.lower() for word in EXCLUDED):
                    raise ValueError(f"Excluded declaration: {name}")
                if record.get("isUnsafe") or record.get("safety") == "unsafe":
                    raise ValueError(f"Unsafe declaration: {name}")
                if kind == "axiom":
                    if name not in AXIOMS or name in axioms or tuple(name.split(".")) != parts:
                        raise ValueError(f"Unexpected postulate: {parts}")
                    axioms.add(name)
                if name in required:
                    if (kind != "thm" or name in found or record["levelParams"]
                            or "value" not in record or tuple(name.split(".")) != parts):
                        raise ValueError(f"Invalid theorem: {parts}")
                    found.add(name)
                if inventory and any(key in parts for key in ("Jacobsthal", "H2ANT", "AnalyticNumberTheory", "Conjectures")):
                    selected.append(f"{kind}\t{name}")
    checksum = digest.hexdigest()
    if expected and checksum != expected.lower():
        raise ValueError(f"SHA256 mismatch: {checksum}")
    if found != required or axioms != AXIOMS:
        raise ValueError(f"Missing theorems {required - found}, missing axioms {AXIOMS - axioms}")
    if inventory:
        inventory.write_text("\n".join(sorted(selected)) + "\n", encoding="utf-8")
    print(f"SHA256 {checksum}")
    print("Declarations:", sum(counts.values()), dict(counts))
    print("Roots:", ", ".join(ROOTS))
    print("Axioms:", ", ".join(sorted(axioms)))
    print(f"Required dependencies: {len(REQUIRED)}. Excluded declarations: 0.", flush=True)
    return checksum


def replay(path, checker):
    executable = shutil.which(checker)
    if not executable:
        raise FileNotFoundError(checker)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory() as empty:
        print("Replaying with --from-export in an empty directory, LEAN_PATH and LEAN_SRC_PATH unset", flush=True)
        subprocess.run([str(Path(executable).resolve()), "--from-export", str(path.resolve())],
                       cwd=empty, env=env, check=True)
    print("Independent replay passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=Path(__file__).with_name("proof.jsonl"))
    parser.add_argument("--checker", default="leanchecker")
    parser.add_argument("--inspect-only", action="store_true")
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--export", type=Path, help="Path to leanexport in a verified build environment")
    args = parser.parse_args()
    path = args.file.resolve()
    sidecar = path.with_suffix(".sha256")
    if args.export:
        with path.open("xb") as stream:
            subprocess.run([args.export, "JacobsthalAudit", "--", *ROOTS], stdout=stream, check=True)
    expected = sidecar.read_text(encoding="ascii").split()[0] if sidecar.exists() else None
    checksum = inspect_export(path, expected, args.inventory)
    if args.export:
        sidecar.write_text(f"{checksum}  {path.name}\n", encoding="ascii")
    if not args.inspect_only:
        replay(path, args.checker)


if __name__ == "__main__":
    main()

# Verification

## Lean and Comparator

Use [elan](https://github.com/leanprover/elan) with the release in [lean-toolchain](../lean-toolchain). Lake has no external package dependencies. Run in the repository root. Comparator uses bubblewrap on Linux. The exact checks use Python 3.10 or later with assertions enabled.

```sh
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

| Check | What it verifies |
| --- | --- |
| [Lake targets](../lakefile.toml) | Compile the library, Challenge and Solution. The deliberate `sorry` warnings belong to the Challenge statements. |
| [Exact checks](../scripts/check.sh) | Reconstruct the complete grids, recompute polygon and block results and compare the generated README figure with its source. |
| [Audit](../scripts/Audit.lean) | Inspect every declaration of the library and Solution, including helper declarations. Any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound` fails the check. |
| [Consistency checks](../scripts/check_sync.py) | Check the shared definitions, theorem names, audit imports, metadata alignment, manuscript labels, result map, local links and the transition table against equation (5.1). |
| [Comparator](../Palomar/comparator.json) | Compare theorem types in separate environments and check the exported proofs with Lean and NanoDa. |

A clean checkout is preferable for independent replay. The [Challenge](../Palomar/Challenge.lean) imports `Std`. Its definitions from `@[expose]` through `end Shgo` match [Shgo/Defs.lean](../Shgo/Defs.lean). The [Solution](../Palomar/Solution.lean) imports `Shgo`. Neither proof code nor the audit imports the Challenge.

To replay with con-ron using Lean 4.37.1, run the following from the same directory. The temporary configuration stays under `.lake`.

```sh
python3 - <<'PY'
import json
from pathlib import Path
config = json.loads(Path("Palomar/comparator.json").read_text())
config.pop("enable_nanoda")
config["external_kernels"] = {"con-ron": ["con-ron"]}
Path(".lake/con-ron.json").write_text(json.dumps(config))
PY
lake env lake comparator --config=.lake/con-ron.json
```

## Reproduction and scope

[Section 10](paper/sections/verification.tex) identifies the formalized arguments. The [result map](results.md) separates exact statements from the geometric interpretation, analysis, and finite tests. The [experiment guide](../scripts/README.md) specifies the Python versions, tagged sources and different refinement schedules. The [paper guide](paper/README.md) describes how to compile the manuscript.

## Palomar

The [manual workflow](../.github/workflows/palomar-preflight.yml) calls the [pinned verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663) on the selected GitHub commit. The public workflow needs a publicly readable repository and a declaration of the caller's relationship to the formalization. Its mechanical report applies to that commit. Rendering and editorial review are separate from preflight.

| Setting | Value |
| --- | --- |
| Repository | `formal-audit/lean4-scipy-shgo` |
| Project root | `.` |
| Comparator configuration | [`Palomar/comparator.json`](../Palomar/comparator.json) |
| Formalization metadata | [`Palomar/formalization.yaml`](../Palomar/formalization.yaml) |
| Challenge and Solution | `Palomar.Challenge` and `Palomar.Solution` |

[Palomar repository policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) · [CI workflow](../.github/workflows/lean.yml)

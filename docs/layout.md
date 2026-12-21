# Repository layout

Import [`Shgo`](../Shgo.lean) for the library. The [result map](results.md) follows the manuscript's numbering. The table below follows the mathematical dependencies.

| Path | Role |
| --- | --- |
| [Shgo/Defs.lean](../Shgo/Defs.lean) | Integer objectives, grids, comparison predicates, block costs and polygon coordinates shared with the Challenge |
| [Shgo/Basic.lean](../Shgo/Basic.lean) | Square estimates, remainder and gradient, direct finite pool calculations |
| [Shgo/Star.lean](../Shgo/Star.lean) | Stationarity for additive scalars and the role of membership at the origin |
| [Shgo/Independent.lean](../Shgo/Independent.lean) | Independent errors with weights $n$ and $n+1$ |
| [Shgo/Growth.lean](../Shgo/Growth.lean) | Quartic centers on a line and the diagonal slope test |
| [Shgo/Area.lean](../Shgo/Area.lean) | Corner comparisons, strip tests and signed area sums |
| [Shgo/Blocks.lean](../Shgo/Blocks.lean) | Block costs, product choices, the sharp constrained optimum and a necessary tilted strip |
| [Shgo/Mesh.lean](../Shgo/Mesh.lean) | Shifted vertices in numerator coordinates, dyadic residues, lower bound and best sample |
| [Shgo/Persistence.lean](../Shgo/Persistence.lean) | Quartic energy, feasible spoke steps, empty levels, loss barrier and retention |
| [Shgo/Certificates.lean](../Shgo/Certificates.lean) | Closed-square exclusion, equality witnesses, tied samples and quartic identities |
| [Shgo/Candidates.lean](../Shgo/Candidates.lean) | Membership in the filtered graph, uniform centered witnesses and the shifted box and pool results |

| Path | Reader's guide |
| --- | --- |
| [Palomar/](../Palomar/) | Independently compilable [Challenge](../Palomar/Challenge.lean), [Solution](../Palomar/Solution.lean), [Comparator targets](../Palomar/comparator.json) and [alignment](../Palomar/formalization.yaml) |
| [docs/paper/](paper/) | [PDF](paper/main.pdf), [source](paper/main.tex), [sections](paper/sections/) and [bibliography](paper/references.tex) |
| [docs/figures/](figures/) | [Mesh illustration](figures/mesh.svg) and [generator](figures/mesh.py) using the rational graph |
| [scripts/](../scripts/) | [Replication](../scripts/README.md), [axiom audit](../scripts/Audit.lean) and [source checks](../scripts/check_sync.py) |
| [.github/workflows/](../.github/workflows/) | CI for Lean, experiments and manuscript, plus a manually dispatched Palomar preflight |

[Prior work](prior-work.md) · [Verification](verification.md) · [Credits](CREDITS.md)

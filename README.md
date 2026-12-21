# When SHGO misses the only minimum

[Read the AMS-style manuscript](paper/shgo.pdf) · [LaTeX source](paper/shgo.tex) · [Lean proofs](Shgo) · [Replication](experiments)

A smooth bowl can have exactly one bottom, and every local search that SciPy's default SHGO starts can be confined to a region that excludes it. For one family of nearly round least-squares objectives with uniformly placed solutions, the probability of exclusion tends to one with dimension. The high-dimensional limit concerns the mathematical search boxes. The full default mesh has exponentially many vertices.

## Minimal example

~~~python
from scipy.optimize import shgo

def Q(z):
    x, y = z
    return (2*x + 3*y)**2 + 4*y*y

r = shgo(Q, [(-1, 2)]*2)
print(r.success, r.x, r.fun)
~~~

SciPy 1.17.0 reported success at approximately (0.5, −0.23076924) with loss 0.3076923076923084. The origin has loss zero. The best sampled corner induces a local lower bound of 0.5 on x. Even exact minimization in that box gives loss 4/13.

## Results and distinctions

- Sections 2–3 give counterexamples to Theorems 3 and 5 of [Endres, Sandrock and Focke (2018)](https://doi.org/10.1007/s10898-018-0645-y). Even two independent squared errors with nearly equal weights suffice. For fixed strictly convex polynomial examples, the number of apparent minima can grow without bound.
- Section 4 gives an exact planar formula. For Q the initial exclusion probability is 19/84. For almost every fixed target, 37/128 of the dyadic levels exclude it in the long run. Exclusion from an individual star and from every local box are distinct.
- Sections 5–6 give the exact loss for independent pairs, two probability transitions, and a criterion for vanishing loss per coordinate under fixed spectral bounds.
- Sections 7–8 distinguish finite exclusion from convergence in value. A quartic with tied samples keeps an old result above 31/112 under complete cumulative refinements. Retaining the best feasible evaluation restores value convergence for continuous objectives on compact boxes when fill distance vanishes.
- Sections 9–10 separate finite SciPy tests, exact arithmetic, simulations and formal verification. Earlier SciPy reports include [the role of local bounds](https://github.com/scipy/scipy/issues/18717#issuecomment-7875984154). The manuscript makes no claim of priority.

## Check the proofs

Install the Lean toolchain selected by lean-toolchain. The project uses Lean 4.19.0 and the standard library, with no external package dependencies.

~~~sh
lake build
lake env lean Audit.lean
~~~

| Module | Checked statements |
| --- | --- |
| [Basic](Shgo/Basic.lean) | Finite mesh enumeration, quadratic identities, gradients, first box |
| [Star](Shgo/Star.lean) | Uniqueness for the stationary equations over general additive scalars |
| [Independent](Shgo/Independent.lean) | Strict comparisons for both uncoupled witnesses for every positive integer parameter |
| [Mesh](Shgo/Mesh.lean) | Exclusion and loss lower bound on every dyadic level |
| [Persistence](Shgo/Persistence.lean) | Strict seed extinction on all fine levels with side count indivisible by three, and a retention recurrence |
| [Certificates](Shgo/Certificates.lean) | Concrete star inequalities, exact best sample and attainment, tied quartic samples, full quartic barrier |
| [Growth](Shgo/Growth.lean) | Arbitrarily many quartic witnesses and diagonal uniqueness |
| [Area](Shgo/Area.lean) | Planar inequalities and exact polygon area sums for Q |
| [Blocks](Shgo/Blocks.lean) | Best corner comparisons, block optimum and feasibility, tilted strip |

The formalization uses integer arithmetic with shared denominators, plus a general scalar argument for the linear stationary equations. It checks the deterministic core. Continuous geometry, real analysis, probability, asymptotics and the connection to the SciPy implementation remain human proofs or computational checks. There is no verification of floating-point SciPy itself.

## Reproduce the computations

~~~sh
cd experiments
python verify.py --exact-only
python geometry.py
python box_values.py
~~~

These commands need only Python 3.10 or newer. The [experiment instructions](experiments/README.md) cover SciPy calls, graph checks, simulations and version details.

## Build the paper

With a TeX distribution including XeLaTeX, amsart, Latin Modern, TikZ, booktabs, microtype, geometry and hyperref, run the following until cross-references stabilize.

~~~sh
cd paper
xelatex -halt-on-error shgo.tex
xelatex -halt-on-error shgo.tex
~~~

The source contains the figure and all bibliography entries.

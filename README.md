# When SHGO misses the only minimum, in Lean 4

[![Lean Action CI](https://github.com/formal-audit/lean4-scipy-shgo/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/formal-audit/lean4-scipy-shgo/actions/workflows/lean.yml?query=branch%3Amain)

The least-squares objective $Q(x,y)=(2x+3y)^2+4y^2$ has a unique minimum of zero at the origin. On $[-1,2]^2$, a default call to `scipy.optimize.shgo` returns `success=True` with a loss close to **$4/13$**.

The gap comes from the bounds SciPy passes to the local solver. SHGO starts its only local search at $(2,-1)$ and restricts it to $x\ge1/2$, leaving the origin outside the search box. The best point in that box is $(1/2,-3/13)$, where $Q=4/13$.

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/) · [Results and proof map](docs/results.md) · [Experiments](scripts/README.md)

![The coarse centered grid, its refinement with false stars, and the shifted grid with the box missing the origin.](docs/figures/mesh.svg)

*The green point is the origin. On the centered square, refinement creates strict graph minima in the shaded cells. On the shifted square, the orange corner supplies the only start. Its box touches the level curve $Q=4/13$ at the hollow point.*

```python
from scipy.optimize import shgo

def Q(z):
    x, y = z
    return (2*x + 3*y)**2 + 4*y*y

result = shgo(Q, [(-1, 2)] * 2)
print(result.success, result.x, result.fun)
```

In the [SciPy 1.17.0 run](scripts/verification.txt), the returned point was approximately $(0.5,-0.23076924)$. The gradient at the exact box solution is $(16/13,0)$, so a small decrease in $x$ improves the fit within the original bounds.

## Definitions

The square mesh $T_m$ divides each side into $m$ intervals and connects each cell center to its corners. A **strict candidate** beats every neighbor. Its **closed star** is the union of its incident closed triangles. SciPy uses neighbor coordinates to bound a local search in a **box**. A false star can coexist with another candidate whose box reaches the solution.

For a target $Z$ uniform in the unit cube and a positive definite matrix $A$, let $L_A$ be the least loss attainable in any candidate box for $(x-Z)^\top A(x-Z)$. **Exclusion** is the event $L_A>0$. [Lean definitions](Shgo/Defs.lean) · [Search model](docs/paper/sections/plane.tex)

## Results

The [Challenge](Palomar/Challenge.lean) states the deterministic certificates. The [Solution](Palomar/Solution.lean) derives them from the library. The [result map](docs/results.md) covers every numbered theorem and proposition, the limiting regimes, and the finite experiments.

| Manuscript | Mathematical result | Lean certificates |
| --- | --- | --- |
| [§3. Stars](docs/paper/sections/stars.tex) | An adequate coarse mesh gains false candidates under refinement. Even independent squared errors with nearly equal weights suffice. | [`refinement`](Shgo/Basic.lean), [`refined_centers`](Shgo/Candidates.lean), [`square_refutation`](Shgo/Certificates.lean), [`independent_stars`](Shgo/Independent.lean) |
| [§3. Growth](docs/results.md#graph-minima-and-stars) | No finite set of incident rays suffices in general. The sharp order for degree at most $p$ is $m^{1-1/(p-1)}$ under the stated convexity and uniqueness conditions. | [`one_per_diagonal` and the quartic witnesses `many_seeds`](Shgo/Growth.lean) |
| [§4. Translation](docs/results.md#translation-and-exclusion) | For $Q$, exclusion has initial probability $19/84$ and limiting dyadic frequency $37/128$ for almost every target. The sharp suprema over planar shapes are $1/2$ and $1$. False individual stars have a different criterion. | [Rational inequalities and polygon sums](Shgo/Area.lean), [`necessary_strip`](Shgo/Blocks.lean) |
| [§5. Independent pairs](docs/paper/sections/blocks.tex) | With $b$ pairs the transition scales are $b^{-1}$ and $b^{-1/4}$. At coupling $b^{-1/8}$, exclusion tends to certainty even as the condition number tends to one. | [`best_of_four`, `product_choice` and the exact block optimum](Shgo/Blocks.lean) |
| [§6. General matrices](docs/paper/sections/criterion.tex) | Under fixed positive spectral bounds, loss per coordinate vanishes exactly when the squared off-diagonal Frobenius norm is $o(d)$. | Manuscript proof |
| [§7. Complete levels](docs/paper/sections/refinement.tex) | For $Q$ the sharp box loss is $4/(13m^2)$ at every dyadic level. A tied quartic can keep the local result at or above $31/112$ while sampled values approach zero. A separate fresh-search example gives loss $80$. | [`box_lower`, `box_attained`, `empty_pool`, `retain`](Shgo/Candidates.lean), [`full_barrier`, `vanishing_samples`](Shgo/Certificates.lean). The fresh-search example has a manuscript proof. |
| [§8. Safeguards](docs/paper/sections/safeguards.tex) | Face margins can certify stationarity in a star. Retaining the best feasible evaluation gives value convergence as fill distance vanishes, with smooth grid bound $Ldh^2/8$. | Manuscript proofs |

Lean checks finite graphs, algebraic stationarity, integer identities and rational box inequalities. Continuous geometry, probability, asymptotics and the correspondence with SciPy use manuscript arguments or experiments. The proofs do not model floating-point execution.

## Proof outline

On $[-1,1]^2$ the center wins on $T_1$. On $T_4$, the center of $[1/2,1]\times[-1/2,0]$ costs $13/16$ and every corner costs at least $1$. The origin lies outside this square. The antipodal square gives another witness.

On $[-1,2]^2$ the [mesh congruences](Shgo/Mesh.lean) force every winning box to stay at least $1/(2m)$ from zero in some coordinate. The identity

$$
13Q(x,y)=(13y+6x)^2+16x^2
$$

gives the sharp bound when that coordinate is $x$. The original sum of squares handles $y$. A [best sample and attaining point](Shgo/Certificates.lean) give equality. The loss tends to zero despite exclusion at every level.

For the [quartic](Shgo/Persistence.lean), equal neighbors prevent a strict win. Only level 1 supplies a start. A procedure that keeps its local result on later empty levels can therefore miss arbitrarily good samples. The [replication guide](scripts/README.md) distinguishes cumulative runs from fresh calls.

## Prior work

[Endres, Sandrock and Focke](https://doi.org/10.1007/s10898-018-0645-y) assert stationarity in a minimizing star and invariance of the pool size after adequate sampling. The strict witnesses test Theorems 3 and 5 independently of software behavior. [Correa and Lindstrom](https://doi.org/10.1109/TVCG.2011.245) describe false graph minima on random samples. SciPy discussions identify [artificial bounds](https://github.com/scipy/scipy/issues/18717#issuecomment-7875984154) and [loss of a best evaluation](https://github.com/scipy/scipy/issues/27308). [Literature, software reports and formal precedents](docs/prior-work.md)

## Verification

Lean is pinned to `v4.37.1`. The proof library uses the standard library. Run from the repository root on Linux with bubblewrap and Python installed.

```sh
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Verification guide](docs/verification.md) · [Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
Shgo/     mesh definitions, graph proofs, area sums and loss certificates
Palomar/  Challenge, Solution, Comparator configuration and metadata
docs/     manuscript, figure, result map, prior work and verification guide
scripts/  axiom audit, consistency checks and numerical experiments
```

[Library entry point](Shgo.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).

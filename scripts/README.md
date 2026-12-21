# Reproducing the SHGO experiments

Run the commands from the repository root with Python assertions enabled. The data in [Section 9](../docs/paper/sections/experiments.tex) concern different search schedules. [Theorem 7.2](../docs/paper/sections/refinement.tex) uses cumulative complete refinements for $P$. Proposition 7.3 uses fresh complete meshes for $H$.

## Exact arithmetic

```sh
bash scripts/check.sh
python3 scripts/check_sync.py
```

These checks require only the Python standard library and Bash. The rational graph uses indices independent of the Lean enumeration. For a smaller finite test, run `python3 scripts/verify.py --exact-only --depth 3`.

| Program | Calculation | Record |
| --- | --- | --- |
| [verify.py](verify.py) | Rational meshes, strict pools, ties, quadratic equality, quartic values and fresh-search samples through level 6 by default | [verification.txt](verification.txt) |
| [geometry.py](geometry.py) | Rational half-plane clipping for the initial and fine regions, checked against the closed forms for $Q$ and the tilted family through $n=100$ | [geometry.txt](geometry.txt) |
| [box_values.py](box_values.py) | Independent errors and exact block losses by minimizing along the edges of all eligible boxes on small rational instances | [box_values.txt](box_values.txt) |
| [mesh.py](../docs/figures/mesh.py) | Exact edges and graph minima for the README illustration | [mesh.svg](../docs/figures/mesh.svg) |

## NumPy and SciPy

The recorded runtime uses NumPy 2.3.5 and SciPy 1.17.0. Use a Python version supported by those releases, such as Python 3.12.

```sh
python3 -m venv .lake/experiments
source .lake/experiments/bin/activate
python -m pip install numpy==2.3.5 scipy==1.17.0
export OPENBLAS_NUM_THREADS=1
python scripts/verify.py --audit-graph
python scripts/trials.py
python scripts/grid_rates.py
python scripts/transition.py
```

| Program | What to compare | Record |
| --- | --- | --- |
| [verify.py](verify.py) | The default $Q$ call, cumulative $P$ with `n=None, iters=k+1` and fresh $H$ with `n=m²+(m+1)²`. The graph audit compares exact mesh edges before local solves and distinct neighbors during a cumulative run. | [verification.txt](verification.txt) |
| [trials.py](trials.py) | Default calls on translated copies of $Q$. The seed is $4200+d$. Loss above $10^{-8}$ and a failure flag are recorded separately. | [trials.txt](trials.txt) |
| [grid_rates.py](grid_rates.py) | Enumerate the graph for random targets. At $m\ge4$ sample an interior cell. At $m=2$ boundary cells affect the comparison. | [grid_rates.txt](grid_rates.txt) |
| [transition.py](transition.py) | Compare the exclusion event with exhaustive small cases. The large runs simulate the independent-block reduction of (5.3). The `mean_distance` column measures the sum of the $T_j$ before the center test and the factor $1-\rho^2$. | [transition.txt](transition.txt) |

The last digits of floating-point results and the order of nearly equal local solutions can vary. The rational comparisons use exact equality. The high-dimensional simulations avoid constructing the full exponential mesh.

## Tagged SHGO source comparison

[check_overlay.py](check_overlay.py) checks Git blob identities before importing SHGO modules from [SciPy v1.18.1](https://github.com/scipy/scipy/tree/v1.18.1/scipy/optimize) into the 1.17.0 runtime. Run it against the `scipy/optimize` directory of a trusted checkout of that tag.

```sh
python scripts/check_overlay.py /path/to/scipy/scipy/optimize
```

| Relative path | Git blob |
| --- | --- |
| `_shgo.py` | `0ab9069facf77b209f2300d8bd398bedcede4952` |
| `_shgo_lib/_complex.py` | `b73b737aaf3513a637d011a1cbc3ed4a5bb2b212` |
| `_shgo_lib/_vertex.py` | `e47558ee7b9a181638841c34bb63603b5d37e221` |

The [tagged run](tagged_modules.txt) isolates the Python SHGO modules. The local optimizer, compiled extensions and other SciPy modules come from the installed runtime.

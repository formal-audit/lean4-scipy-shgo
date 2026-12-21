# When SHGO misses the only minimum

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Bibliography](references.tex) · [Result map](../results.md)

| Topic | Source |
| --- | --- |
| Problem and history | [Introduction](sections/introduction.tex), [prior work](sections/prior-work.tex) |
| Graph minima | [Stars and growth](sections/stars.tex) |
| Translation | [Planar probability and fine meshes](sections/plane.tex) |
| High dimension | [Independent pairs](sections/blocks.tex), [spectral criterion](sections/criterion.tex) |
| Returned value | [Full levels](sections/refinement.tex), [safeguards](sections/safeguards.tex) |
| Evidence and scope | [Computations](sections/experiments.tex), [Lean](sections/verification.tex), [conclusion](sections/conclusion.tex) |

Run from `docs/paper` with XeLaTeX, amsart, Latin Modern, microtype, booktabs, TikZ, geometry and hyperref. The figure is drawn by TikZ and the bibliography is part of the source.

```sh
mkdir -p ../../.lake/paper
for pass in 1 2 3; do
  xelatex -halt-on-error -interaction=nonstopmode -output-directory=../../.lake/paper main.tex
done
```

Tectonic can also compile the source with automatic reruns.

```sh
mkdir -p ../../.lake/paper
tectonic --keep-logs -o ../../.lake/paper main.tex
```

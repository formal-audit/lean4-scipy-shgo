# Results and proof map

[Manuscript](paper/main.pdf) · [Definitions](../Shgo/Defs.lean) · [Challenge](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean) · [Verification](verification.md)

Numbers refer to the manuscript. The **Lean** column identifies the exact part of each argument checked by the kernel. A **manuscript proof** uses mathematics outside these certificates. Numerical outputs appear separately below. The library uses namespace `Shgo` and the compared statements use `ShgoChallenge`.

## Graph minima and stars

On the mesh $T_m$ each square cell retains its sides and joins its center to every corner. A **candidate** is strictly cheaper than every neighbor. Its closed star is the union of its incident closed triangles. The origin is the unique stationary point of $Q(x,y)=(2x+3y)^2+4y^2$.

| [Section 3](paper/sections/stars.tex) | Result | Lean |
| --- | --- | --- |
| Theorem 3.1 | On $[-1,1]^2$, $T_1$ is adequate. For every dyadic $m\ge4$, the origin and the antipodal centers $\pm(3/m,-1/m)$ win. The off-center stars exclude zero and are interior for $m\ge8$. | [`exact_remainder`, `strong_convexity`, `refinement`, `star_vertices`](../Shgo/Basic.lean) check the quadratic identities and the $T_1,T_4$ data. [`square_refutation`](../Shgo/Certificates.lean) combines the finite data with an algebraic stationary locus and explicit square inequalities. [`refined_centers`](../Shgo/Candidates.lean) proves the wins for every even $m\ge4$. Star geometry uses the manuscript argument. |
| Theorem 3.2 | For weights $1,1+\varepsilon$ and target $(1/2+\varepsilon/16,1/4)$, $0<\varepsilon\le1$, the coarse center wins. Both indicated refined centers win but the left star misses the target. The comparisons persist under small translations, including tie-free ones. | [`independent_stars`, `sep_margin`](../Shgo/Independent.lean) check $\varepsilon=1/n$ for every positive integer $n$ in units of $1/(16n)$. The open-set and null-set arguments are in the manuscript. |
| Proposition 3.3 | If an interior vertex's closed star misses an open set, some positive definite quadratic makes the vertex win with its minimizer outside the star. | Manuscript proof. Choose a target off the incident lines and perturb squared distance to the line joining it to the vertex. |
| Theorem 3.4 | Convexity gives at most $2m+1$ candidates. For a fixed convex polynomial of even degree at most $p$ with unique interior minimum the sharp order is $O_f(m^{1-1/(p-1)})$. Strong convexity and a Lipschitz gradient give $O_f(1)$ for an interior minimum. | [`one_per_diagonal`, `many_seeds`, `witness_injective`](../Shgo/Growth.lean) prove the slope obstruction and give $n^2$ distinct strict centers at $m=4n^3$, $n\ge2$, for $(x-3y)^2+y^4$. The general exponent and its sharpness for other degrees use manuscript proofs. |

The [stationarity argument](../Shgo/Star.lean) works with addition, zero and cancellation of doubling. For $r=2x+3y$ the equations $2r=0$ and $3r+4y=0$ imply $r=y=x=0$. Taking the bounds in `square_refutation` to be $-1,1$ gives the intended squares over the reals. The Lean statement specifies the scalar laws explicitly. It does not develop real differentiation.

## Translation and exclusion

For a uniform target $Z$ on the unit cube, write $f_Z(x)=(x-Z)^\top A(x-Z)$ with $A$ symmetric positive definite. Let $L_A$ be the smallest value attainable in any proposed box. The event $L_A>0$ means that all boxes miss $Z$. A single false star does not imply this event. The probabilities use fresh meshes before cache filtering.

| [Section 4](paper/sections/plane.tex) | Result | Lean |
| --- | --- | --- |
| Theorem 4.1 | After reflecting and ordering axes, write $a\le b$ for the diagonal and $c\ge0$ for the cross entry. Initial exclusion has probability zero exactly for $c=0$ or $a=b$. Otherwise the formula below gives $p_0$, with sharp supremum $1/2$. For $Q$, $p_0=19/84$. | [`missed_region`, `same_sign_safe`, `trap_area`](../Shgo/Area.lean) check the inequalities for $Q$ and the determinant sum of the exclusion trapezoid. General matrices and integration use the manuscript proof. |
| Proposition 4.2 | For $d\ge3$ the initial probability vanishes exactly for diagonal $A$. | Manuscript proof by perturbing a target near the midpoint of a cube edge. |
| Theorem 4.3 | $p_k=p_\infty+O(2^{-k})$ and $p_\infty\ge p_0$. For almost every fixed target the dyadic exclusion frequency equals $p_\infty$, with the same zero cases as $p_0$. For $Q$ it is $37/128$. | [`simplify_center`, `simplify_grid`, `later_areas`](../Shgo/Area.lean) reduce the inequalities and evaluate the listed polygons' shoelace sums. [`necessary_strip`](../Shgo/Blocks.lean) gives the tilted spoke condition. Polygon identification, sufficiency and ergodicity use manuscript proofs. |
| Theorem 4.4 | Every strict interior candidate contains the target in its closed star for all translations and meshes exactly when $a=b$. Otherwise false center stars recur with positive density for almost every target. For diagonal $1<b/a\le3$ the density is $(b-a)^2/(8ab)$ and a correct candidate coexists. | Manuscript proof using the projected portion of the spoke parallelogram outside the cell. |

For $c>0$ and $a<b$ the length of a bad vertical slice at distance $s$ past the midplane is $(B-Ds)_+$. The opposite corners give

$$
B=\frac{b-a}{4(b-c)},\qquad D=\frac{ab-c^2}{c(b-c)},\qquad
w=\min\{1/2,B/D\},\qquad p_0=2Bw-Dw^2.
$$

On fine interior cells, the covering center and nearest corner cannot both win. For $Q$ their success areas are $5/14$ and $317/896$, giving $1-5/14-317/896=37/128$. For $F_n=(nx+(n+1)y)^2+y^2$, the initial probability is $(2n^2+3n+2)/(4(n+1)(n+2))$ and the limiting frequency is $1-2/(n+2)$. This family approaches both suprema.

## Least squares in growing dimension

[Theorem 5.1](paper/sections/blocks.tex) uses $b$ independent pairs, each with unit diagonal and off-diagonal $0\le\rho<1$. Let $E$ mean the best corner beats the center. In each pair let $x\ge y$ be twice the absolute residuals after rounding. An active pair has matching residual signs and $x+\rho y>1$. Put $T=(1-x)^2/4$ on active pairs and zero otherwise. Up to null ties, equation (5.3) gives

$$
L=\mathbf{1}_E(1-\rho^2)\sum_j T_j.
$$

[`best_of_four`](../Shgo/Blocks.lean) compares bit flips. `product_choice` relates an improvement in a sum to an improving block. `exact_block_lower` and `exact_block_attained` give the constrained lower bound and feasible equality after clearing denominators. The interpretation for the whole cube, integrals, normal approximation and limits are manuscript arguments.

With $\alpha=\rho/(1+\rho)$ and $\Phi$ the standard normal distribution function, the uniform probability approximation is

$$
\Pr(L>0)=\Phi\left(\sqrt{2b/3}\frac{\rho^2}{1+\rho}\right)
-\tfrac12(1-\alpha/2)^b+O(b^{-1/2}).
$$

| Coupling | Limiting exclusion probability |
| --- | --- |
| $b\rho\to\lambda\in[0,\infty)$ | $(1-\exp(-\lambda/2))/2$ |
| $b\rho\to\infty$ and $b^{1/4}\rho\to0$ | $1/2$ |
| $b^{1/4}\rho\to t\in(0,\infty)$ | $\Phi(\sqrt{2/3}\,t^2)$ |
| $b^{1/4}\rho\to\infty$ | $1$ |

If $b\rho\to\infty$, the loss divided by $(1-\rho^2)b\alpha^3/48$ differs from $\mathbf{1}_E$ by a term tending to zero in probability. With $\rho=b^{-1/8}$ the condition number tends to one while $48L/b^{5/8}\to1$ in probability.

[Theorem 6.1](paper/sections/criterion.tex) is a manuscript proof. Suppose $\lambda I\preceq A_d\preceq\Lambda I$ for fixed positive bounds. Then $L_{A_d}/d$ vanishes in probability exactly when its expectation vanishes, equivalently when $\lVert A_d-\operatorname{diag}(A_d)\rVert_F^2/d\to0$. A positive lower bound on this energy forces loss at least $cd$ except with exponentially small probability. When the energy vanishes, exceeding any fixed positive loss per coordinate has exponentially small probability for all sufficiently large $d$.

## Full refinement and safeguards

On $[-1,2]^2$, $m=2^k$ and a vertex has numerator $(3i-2m,3j-2m)$ over $2m$. Half-cell indices $i,j$ have matching parity. The local box has radius $3/(2m)$ in each coordinate, clipped to the domain.

| Source | Result | Lean |
| --- | --- | --- |
| [Theorem 7.1](paper/sections/refinement.tex) | Every level excludes zero for $Q$. The best box loss is $4/(13m^2)$ for the level and for the union through it. | [`default_seed`, `artificial_bounds`, `downhill`](../Shgo/Basic.lean) give the initial data. [`box_lower` and `box_attained`](../Shgo/Candidates.lean) prove the rational bound on the actual candidate lists and equality at denominator $26m$. The continuous interpretation and union argument are in the manuscript. |
| [Theorem 7.2](paper/sections/refinement.tex) | With $q=4x^2+9xy+7y^2$ and $P=q+(x+5y)^4/512$, only level 1 has a strict seed, $(5/4,-1/4)$. Its box costs at least $31/112$ although adjacent samples tie at $5/m^2+81/(512m^4)$. | [`initial_levels`](../Shgo/Persistence.lean), [`empty_pool`, `retain`](../Shgo/Candidates.lean), [`quartic_expansion`, `full_barrier`, `vanishing_samples`](../Shgo/Certificates.lean). Emptiness holds for all $m\ge4$ with $3\nmid m$. Retention assumes the state stays fixed on empty levels, starting from the local result at level 1. |
| [Proposition 7.3](paper/sections/refinement.tex) | For $H=q(81-q)$ the unique global minimum is zero. Every fresh complete mesh gives only $(2,2)$, with box optimum 80. | Manuscript proof. The finite mesh checks also test $H$. |
| [Proposition 8.1](paper/sections/safeguards.tex) | For a star with interior vertex $v$ and $L$-Lipschitz gradient, a vertex margin strictly above $L\operatorname{diam}(F)^2/4$ on each boundary face $F$ ensures a stationary point inside. | Manuscript proof by a barycentric lower bound on every boundary point. |
| [Proposition 8.2](paper/sections/safeguards.tex) | On compact boxes, retaining the best feasible evaluation gives value convergence for continuous objectives as fill distance vanishes. With $L$-Lipschitz gradient and endpoint grid of maximum step $h$, the loss is at most $Ldh^2/8$. | Manuscript proof by uniform continuity and rounding on the minimizing face. |

A second convergence argument in §8 applies on nested meshes of vanishing fill distance with uniquely best samples arbitrarily late. It requires processing new best candidates without worsening their value and keeping their results. Translated quadratics satisfy the tie condition almost surely.

## Computational evidence

[Section 9](paper/sections/experiments.tex) and [replication instructions](../scripts/README.md) specify the versions and sampling schedules. These results measure finite runs. The [formal scope](paper/sections/verification.tex) excludes the Python implementation and floating-point arithmetic.

| Check | Recorded result |
| --- | --- |
| [Default translations](../scripts/trials.txt) | At dimensions $2,4,6,8$ the fractions above loss $10^{-8}$ are $24.25\%,41.20\%,55.20\%,72.00\%$. The planar region test agrees on every draw. |
| [Complete levels](../scripts/verification.txt) and [tagged modules](../scripts/tagged_modules.txt) | From level 1 through level 6 the cumulative $P$ result is about $0.279625$ and the fresh $H$ result is $80$. At level 6 the best grid values are about $0.001221$ and $0.098875$. |
| [Rational clipping](../scripts/geometry.txt) and [full mesh comparisons](../scripts/grid_rates.txt) | The exact regions give $19/84$ and $37/128$ for $Q$. At $m=16$ the interior-cell simulation gives $2422/8192$ for $Q$ and $8023/8192$ for $F_{100}$. |
| [Rational loss](../scripts/box_values.txt) and [block simulations](../scripts/transition.txt) | Edge minimization agrees with the active-block formula. At $b=8192$, $\rho=b^{-1/4}$, observed exclusion is $0.790527$ and the main term of (5.1) is $0.769997$. |

[Prior work](prior-work.md) · [Library layout](layout.md) · [Local checks](verification.md)

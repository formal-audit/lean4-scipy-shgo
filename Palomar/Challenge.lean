module

public import Std

/-!
# Strict minima and local search on square meshes

The centered grid has coordinates (i − m, j − m)/m. On the shifted grid they are
(3i − 2m, 3j − 2m)/(2m). The box radius is 3/(2m) there. The quadratic loss
certificate uses denominator 2md and attains equality at d = 13. Quartic samples
are scaled by 512(2m)⁴. The scalar equations describe stationarity algebraically.

The planar tests use integer offsets and signed area sums. For block comparisons
the side is 2n, the larger residual is x and the correlation is c/l.
-/

@[expose] public section

namespace Shgo

/-- Square of an integer numerator. -/
def sq (x : Int) := x * x
/-- Least-squares objective multiplied by the squared coordinate denominator. -/
def Q (x y : Int) := sq (2 * x + 3 * y) + 4 * sq y
/-- Linear gradient of Q in numerator coordinates. -/
def grad (x y : Int) := (8 * x + 12 * y, 12 * x + 26 * y)

/-- A pair of integer mesh coordinates. -/
abbrev Point := Int × Int
/-- Half-cell indices on a square grid. Even indices give corners, odd indices give centers. -/
def points (m : Nat) : List Point :=
  (List.range (2 * m + 1)).flatMap fun i =>
    ((List.range (2 * m + 1)).filter fun j => i % 2 == j % 2).map fun (j : Nat) =>
      (Int.ofNat i, Int.ofNat j)
/-- A spoke or a horizontal or vertical side between grid vertices. -/
def adjacent (p r : Point) : Bool :=
  let dx := (p.1 - r.1).natAbs
  let dy := (p.2 - r.2).natAbs
  (dx == 1 && dy == 1) ||
    (p.1 % 2 == 0 && ((dx == 2 && dy == 0) || (dx == 0 && dy == 2)))
/-- Vertices whose cost is strictly lower than every neighbor’s cost. -/
def candidates (m : Nat) (cost : Point → Int) : List Point :=
  let vs := points m
  vs.filter fun p => vs.all fun r => !(adjacent p r) || cost p < cost r

/-- Cost on the square from −1 to 1, multiplied by m². -/
def centered (m : Int) (p : Point) := Q (p.1 - m) (p.2 - m)
/-- Cost on the square from −1 to 2, multiplied by (2m)². -/
def shifted (m : Int) (p : Point) := Q (3 * p.1 - 2 * m) (3 * p.2 - 2 * m)

section
variable {R : Type} [Add R] [Zero R]
/-- Doubling in the scalar system. -/
def twice (x : R) := x + x
/-- Tripling by repeated addition. -/
def three (x : R) := twice x + x
/-- The vanishing equations for half the gradient of Q, in factored form. -/
def critical (x y : R) : Prop :=
  let r := twice x + three y
  twice r = 0 ∧ three r + twice (twice y) = 0
end

/-- Weighted squared errors at target (8n + 1, 4n) in units of 1/(16n). -/
def sep (n x y : Int) := n * sq (x - (8 * n + 1)) + (n + 1) * sq (y - 4 * n)
/-- Strict comparisons of a center against the corners at offsets (±h, ±h). -/
def winsSquare (n x y h : Int) : Prop :=
  ∀ u v : Int, (u = h ∨ u = -h) → (v = h ∨ v = -h) →
    sep n x y < sep n (x + u) (y + v)
/-- Vanishing of the linear gradient of the independent errors. -/
def sepCritical (n x y : Int) : Prop :=
  n * (x - (8 * n + 1)) = 0 ∧ (n + 1) * (y - 4 * n) = 0

/-- Value of (x − 3y)² + y⁴ at (i/m, j/m), scaled by m⁴. -/
def G (m i j : Int) := sq m * sq (i - 3 * j) + sq (sq j)
/-- Interior cell center that beats each incident corner for G. -/
def StrictCenter (m i j : Int) : Prop :=
  -m < i ∧ i < m ∧ -m < j ∧ j < m ∧
  (i + m) % 2 = 1 ∧ (j + m) % 2 = 1 ∧
  ∀ u v : Int, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → G m i j < G m (i + u) (j + v)
/-- Subdivision parameter for the quartic growth witnesses. -/
def side (n : Int) := 4 * (sq n * n)
/-- Center on the line x = 3y with odd vertical numerator. -/
def witness (r : Int) : Point := (3 * (2 * r + 1), 2 * r + 1)

/-- The corner (1, 0) beats its neighbors for target (1 − u/n, v/n). -/
def cornerWins (n u v : Int) : Prop :=
  Q u (-v) < Q (u - n) (-v) ∧ Q u (-v) < Q u (n - v) ∧
  4 * Q u (-v) < Q (2 * u - n) (n - 2 * v)

/-- Oriented determinant of successive polygon vertices. -/
def cross (a b : Point) := a.1 * b.2 - a.2 * b.1
/-- Cyclic shoelace sum, twice the signed area in integer coordinates. -/
def twiceArea (vs : List Point) : Int :=
  (vs.zipWith cross (vs.drop 1 ++ vs.take 1)).sum
/-- Exclusion trapezoid at a single corner in units of 1/84. -/
def trap : List Point := [(42, 0), (84, 28), (84, 39), (42, 27)]

/-- Half-cell offsets satisfying the strict spoke tests in units of 1/n. -/
def centerRegion (n x y : Int) : Prop :=
  -n ≤ 2 * x ∧ 2 * x ≤ n ∧ -n ≤ 2 * y ∧ 2 * y ≤ n ∧
    -29 * n < 40 * x + 76 * y ∧ 40 * x + 76 * y < 29 * n ∧
    -5 * n < 8 * x + 28 * y ∧ 8 * x + 28 * y < 5 * n
/-- Half-cell offsets satisfying the spoke and axial tests. -/
def gridRegion (n x y : Int) : Prop :=
  centerRegion n x y ∧ -2 * n < 4 * x + 6 * y ∧ 4 * x + 6 * y < 2 * n ∧
    -13 * n < 12 * x + 26 * y ∧ 12 * x + 26 * y < 13 * n
/-- Polygon of the center test in units of 1/224. -/
def centerPoly : List Point := [(112, -72), (112, 8), (-112, 72), (-112, -8)]
/-- Polygon of the grid test in units of 1/224. -/
def gridPoly : List Point :=
  [(112, -72), (112, 0), (91, 14), (-112, 72), (-112, 0), (-91, -14)]

/-- Tilted least-squares form with integer parameter k. -/
def tilted (k x y : Int) := sq (k * x + (k + 1) * y) + sq y

/-- Block quadratic with diagonal l and off-diagonal c. -/
def pair (l c x y : Int) := l * (sq x + sq y) + 2 * c * x * y
/-- Cost of rounding a block and cost of its best alternative. -/
structure Costs where
  rounded : Int
  alt : Int
/-- Sum of a selected cost over independent blocks. -/
def total (f : Costs → Int) (xs : List Costs) := (xs.map f).sum

/-- Numerators with denominator 2m on the square from −1 to 2. -/
def Vertex (m x y : Int) : Prop :=
  -2 * m ≤ x ∧ x ≤ 4 * m ∧ -2 * m ≤ y ∧ y ≤ 4 * m ∧
  (x + 2 * m) % 3 = 0 ∧ (y + 2 * m) % 3 = 0 ∧ (x - y) % 6 = 0
/-- Spoke step in numerator coordinates. -/
def Diag (x y a b : Int) : Prop :=
  (a = x + 3 ∨ a = x - 3) ∧ (b = y + 3 ∨ b = y - 3)
/-- A vertex beating every spoke neighbor. A strict candidate passes this weaker test. -/
def SpokeSeed (m : Int) (f : Int → Int → Int) (x y : Int) : Prop :=
  Vertex m x y ∧ ∀ a b, Vertex m a b → Diag x y a b → f x y < f a b

/-- Scaled quartic in the diagonal coordinates u = x + y and w = x + 5y. -/
def E (m u w : Int) := 256 * sq m * (31 * sq u + sq w) + sq (sq w)
/-- Quartic at (x, y)/(2m), scaled by 512(2m)⁴. -/
def P (m x y : Int) := E m (x + y) (x + 5 * y)
/-- Scaled quartic on the translated grid in half-cell indices. -/
def gridP (m : Int) (v : Point) := P m (3 * v.1 - 2 * m) (3 * v.2 - 2 * m)
/-- Quadratic part of the persistent example. -/
def smallQ (x y : Int) := 4 * sq x + 9 * x * y + 7 * sq y

end Shgo

open Shgo

namespace ShgoChallenge

theorem exact_remainder (x y a b : Int) :
    Q (x + a) (y + b) = Q x y + ((grad x y).1 * a + (grad x y).2 * b) + Q a b := by sorry

theorem strong_convexity (x y : Int) : sq x + sq y ≤ Q x y := by sorry

theorem refinement :
    candidates 1 (centered 1) = [(1, 1)] ∧
    candidates 4 (centered 4) = [(1, 5), (4, 4), (7, 3)] := by sorry

theorem refined_centers (m : Nat) (hm : 4 ≤ m) (even : m % 2 = 0) :
    let n := (m : Int)
    let wins := candidates m (centered n)
    (n, n) ∈ wins ∧ (n + 3, n - 1) ∈ wins ∧ (n - 3, n + 1) ∈ wins := by sorry

theorem star_vertices :
    ((points 4).filter (adjacent (7, 3))) = [(6, 2), (6, 4), (8, 2), (8, 4)] := by sorry

theorem square_refutation {R : Type} [Add R] [Zero R] [LE R]
    (zero_add : ∀ z : R, 0 + z = z) (add_zero : ∀ z : R, z + 0 = z)
    (cancel : ∀ z : R, z + z = 0 → z = 0)
    (lo hi : R) (low : lo ≤ 0) (high : 0 ≤ hi) (pos : ¬hi ≤ 0) :
    candidates 1 (centered 1) = [(1, 1)] ∧
    (∃ x y, (lo ≤ x ∧ x ≤ hi ∧ lo ≤ y ∧ y ≤ hi) ∧ critical x y ∧
      ∀ a b, (lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi) →
        critical a b → a = x ∧ b = y) ∧
    (7, 3) ∈ candidates 4 (centered 4) ∧
    (¬ ∃ x y, (hi ≤ twice x ∧ x ≤ hi ∧ lo ≤ twice y ∧ y ≤ 0) ∧ critical x y) ∧
    (candidates 1 (centered 1)).length < (candidates 4 (centered 4)).length := by sorry

theorem independent_stars (n : Int) (hn : 0 < n) :
    winsSquare n 0 0 (16 * n) ∧
    winsSquare n (4 * n) (4 * n) (4 * n) ∧
    winsSquare n (12 * n) (4 * n) (4 * n) ∧
    (∀ x y, x ≤ 8 * n → ¬ sepCritical n x y) ∧
    sepCritical n (8 * n + 1) (4 * n) ∧ 8 * n + 1 < 16 * n := by sorry

theorem sep_margin (n : Int) :
    sep n (8 * n) 0 - sep n (4 * n) (4 * n) = 8 * sq n ∧
    sep n (4 * n) (4 * n) - sep n (12 * n) (4 * n) = 16 * sq n := by sorry

theorem one_per_diagonal (f : Int → Int) (a b : Int) (h : a < b)
    (slopes : ∀ i j, i ≤ j → f (i + 1) - f i ≤ f (j + 1) - f j)
    (left : f a < f (a + 1)) (right : f b < f (b - 1)) : False := by sorry

theorem many_seeds (n r : Int) (hn : 2 ≤ n) (hr : 0 ≤ r) (hr' : r < sq n) :
    StrictCenter (side n) (witness r).1 (witness r).2 ∧ 1 < (witness r).1 := by sorry

theorem witness_injective {r s : Int} (h : witness r = witness s) : r = s := by sorry

theorem missed_region (n u v : Int) (hn : 0 < n) (h : 0 ≤ u ∧ u ≤ n ∧ 0 ≤ v ∧ v ≤ n) :
    (cornerWins n u v ∧ (n < 2 * u ∨ n < 2 * v)) ↔
    (n < 2 * u ∧ 4 * u - 2 * n < 6 * v ∧ 28 * v < 5 * n + 8 * u) := by sorry

theorem same_sign_safe (n u v : Int) (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Q u v < Q (u - n) v) (hy : Q u v < Q u (v - n)) :
    2 * u < n ∧ 2 * v < n := by sorry

theorem trap_area : 84 * twiceArea trap = 19 * sq 84 := by sorry

theorem simplify_center (n x y : Int) (hn : 0 < n) :
    centerRegion n x y ↔ -n ≤ 2 * x ∧ 2 * x ≤ n ∧
      -5 * n < 8 * x + 28 * y ∧ 8 * x + 28 * y < 5 * n := by sorry

theorem simplify_grid (n x y : Int) :
    gridRegion n x y ↔ -n ≤ 2 * x ∧ 2 * x ≤ n ∧
      -5 * n < 8 * x + 28 * y ∧ 8 * x + 28 * y < 5 * n ∧
      -2 * n < 4 * x + 6 * y ∧ 4 * x + 6 * y < 2 * n := by sorry

theorem later_areas :
    14 * twiceArea centerPoly = 10 * sq 224 ∧
    896 * twiceArea gridPoly = 634 * sq 224 ∧
    128 * (2 * sq 224 - twiceArea centerPoly - twiceArea gridPoly) = 74 * sq 224 := by sorry

theorem necessary_strip (k n x y : Int) (hn : 0 < n)
    (p : 4 * tilted k x y < tilted k (2 * x + n) (2 * y - n))
    (q : 4 * tilted k x y < tilted k (2 * x - n) (2 * y + n)) :
    -n < 2 * (k * x + (k + 2) * y) ∧ 2 * (k * x + (k + 2) * y) < n := by sorry

theorem best_of_four (l c n x y : Int) (hn : 0 < n) (hc : -l < c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) :
    pair l c (x - 2 * n) y ≤ pair l c x (y - 2 * n) ∧
    pair l c x y ≤ pair l c (x - 2 * n) (y - 2 * n) ∧
    (pair l c (x - 2 * n) y < pair l c x y ↔ l * (n - x) < c * y) := by sorry

theorem product_choice (xs : List Costs) :
    total (fun t => min t.rounded t.alt) xs ≤ total Costs.rounded xs ∧
    (total (fun t => min t.rounded t.alt) xs < total Costs.rounded xs ↔
       ∃ t ∈ xs, t.alt < t.rounded) := by sorry

theorem exact_block_lower (l c u a b : Int) (hc : 0 ≤ c ∧ c < l)
    (hu : 0 ≤ u) (miss : u ≤ a ∨ u ≤ -a ∨ u ≤ b ∨ u ≤ -b) :
    (sq l - sq c) * sq u ≤ l * pair l c a b := by sorry

theorem exact_block_attained (l c n x y : Int) (hc : 0 ≤ c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) (active : l * (n - x) < c * y) :
    l * x + l * (n - x) = l * n ∧
    0 ≤ l * y - c * (n - x) ∧ l * y - c * (n - x) ≤ l * n ∧
    l * pair l c (l * (n - x)) (-(c * (n - x))) =
      (sq l - sq c) * sq (l * (n - x)) := by sorry

theorem default_seed : candidates 1 (shifted 1) = [(2, 0)] := by sorry

theorem artificial_bounds :
    ((points 1).filter (adjacent (2, 0))) = [(0, 0), (1, 1), (2, 2)] := by sorry

theorem downhill (k : Int) (hk : 0 < k) :
    0 < (grad (13 * k) (-6 * k)).1 ∧ (grad (13 * k) (-6 * k)).2 = 0 := by sorry

theorem box_lower (k : Nat) (i j a b d : Int) (hd : 0 < d)
    (seed : (i, j) ∈ candidates (2 ^ k) (shifted (2 ^ k))) :
    let x := 3 * i - 2 * (2 : Int) ^ k
    let y := 3 * j - 2 * (2 : Int) ^ k
    (x - 3) * d ≤ a → a ≤ (x + 3) * d → (y - 3) * d ≤ b → b ≤ (y + 3) * d →
      4 * sq (2 * d) ≤ 13 * Q a b := by sorry

theorem box_attained (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ i j a b : Int, (i, j) ∈ candidates (2 ^ k) (shifted m) ∧
      (3 * i - 2 * m - 3) * 13 ≤ a ∧ a ≤ (3 * i - 2 * m + 3) * 13 ∧
      (3 * j - 2 * m - 3) * 13 ≤ b ∧ b ≤ (3 * j - 2 * m + 3) * 13 ∧
      -26 * m ≤ a ∧ a ≤ 52 * m ∧ -26 * m ≤ b ∧ b ≤ 52 * m ∧
      13 * Q a b = 4 * sq 26 := by sorry

theorem quartic_expansion (m x y : Int) :
    P m x y = 512 * sq (2 * m) * smallQ x y + sq (sq (x + 5 * y)) := by sorry

theorem initial_levels :
    candidates 1 (gridP 1) = [] ∧ candidates 2 (gridP 2) = [(3, 1)] ∧
    ((points 2).filter (adjacent (3, 1))) = [(2, 0), (2, 2), (4, 0), (4, 2)] := by sorry

theorem empty_pool (m : Nat) (hm : 4 ≤ m) (hr : m % 3 ≠ 0) :
    candidates m (gridP m) = [] := by sorry

theorem full_barrier (n x y : Int) (hn : 0 < n) (hx : n ≤ 2 * x) :
    31 * 512 * sq (sq n) ≤
    112 * (512 * sq n * smallQ x y + sq (sq (x + 5 * y))) := by sorry

theorem retain {α : Type} (run : Nat → α)
    (keep : ∀ k, candidates (2 ^ (k + 2)) (gridP (2 ^ (k + 2))) = [] → run (k + 1) = run k)
    (k : Nat) : run k = run 0 := by sorry

theorem vanishing_samples (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ x y a b, Vertex m x y ∧ Vertex m a b ∧ Diag x y a b ∧
      P m x y = P m a b ∧ P m x y = 40960 * sq m + 1296 ∧
      P m x y ≤ 6 * 8192 * sq m := by sorry

end ShgoChallenge

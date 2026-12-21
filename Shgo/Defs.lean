module

public import Std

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

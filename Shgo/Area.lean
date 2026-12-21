import Shgo.Basic

namespace Shgo

/-- Target (1-u/n,v/n) relative to (1,0) on the unit square. -/
def cornerWins (n u v : Int) : Prop :=
  Q u (-v) < Q (u-n) (-v) ∧ Q u (-v) < Q u (n-v) ∧
  4*Q u (-v) < Q (2*u-n) (n-2*v)

theorem corner_comparisons (n u v : Int) (hn : 0 < n) :
    cornerWins n u v ↔ 4*u-6*v < 2*n ∧ 26*v-12*u < 13*n ∧
      -8*u+28*v < 5*n := by
  have e : ∀ (a b c : Int), b-a=n*c → (a<b ↔ 0<c) := by
    intro a b c h
    constructor
    · intro l
      exact Int.lt_of_mul_lt_mul_left (show n*0<n*c by omega) (Int.le_of_lt hn)
    · intro l
      have := Int.mul_pos hn l
      omega
  have ea := e (Q u (-v)) (Q (u-n) (-v)) (4*n-8*u+12*v)
    (by unfold Q sq; polyZ)
  have eb := e (Q u (-v)) (Q u (n-v)) (13*n-26*v+12*u)
    (by unfold Q sq; polyZ)
  have ec := e (4*Q u (-v)) (Q (2*u-n) (n-2*v)) (5*n+8*u-28*v)
    (by unfold Q sq; polyZ)
  unfold cornerWins
  rw [ea,eb,ec]
  omega

theorem missed_region (n u v : Int) (hn : 0 < n) (h : 0 ≤ u ∧ u ≤ n ∧ 0 ≤ v ∧ v ≤ n) :
    (cornerWins n u v ∧ (n < 2*u ∨ n < 2*v)) ↔
    (n < 2*u ∧ 4*u-2*n < 6*v ∧ 28*v < 5*n+8*u) := by
  rw [corner_comparisons n u v hn]
  omega

/-- The other pair of corners cannot win on the wrong side of a midplane. -/
theorem same_sign_safe (n u v : Int) (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Q u v < Q (u-n) v) (hy : Q u v < Q u (v-n)) :
    2*u < n ∧ 2*v < n := by
  have a : Q (u-n) v - Q u v = n*(4*n-8*u-12*v) := by unfold Q sq; polyZ
  have b : Q u (v-n) - Q u v = n*(13*n-12*u-26*v) := by unfold Q sq; polyZ
  have p := Int.lt_of_mul_lt_mul_left (show n*0 < n*(4*n-8*u-12*v) by omega) (Int.le_of_lt hn)
  have q := Int.lt_of_mul_lt_mul_left (show n*0 < n*(13*n-12*u-26*v) by omega) (Int.le_of_lt hn)
  omega

/-- Twice signed polygon area, without dividing by the squared coordinate scale. -/
def cross (a b : Point) := a.1*b.2 - a.2*b.1
def twiceArea (vs : List Point) : Int :=
  (vs.zipWith cross (vs.drop 1 ++ vs.take 1)).sum

/-- Scaled trapezoid for one bad corner. Denominator 84. -/
def trap : List Point := [(42,0),(84,28),(84,39),(42,27)]
theorem trap_area : 84*twiceArea trap = 19*sq 84 := by decide +kernel

/-- Strict diagonal inequalities in the half-cell square. -/
def centerRegion (n x y : Int) : Prop :=
  -n ≤ 2*x ∧ 2*x ≤ n ∧ -n ≤ 2*y ∧ 2*y ≤ n ∧
    -29*n < 40*x+76*y ∧ 40*x+76*y < 29*n ∧
    -5*n < 8*x+28*y ∧ 8*x+28*y < 5*n
def gridRegion (n x y : Int) : Prop :=
  centerRegion n x y ∧ -2*n < 4*x+6*y ∧ 4*x+6*y < 2*n ∧
    -13*n < 12*x+26*y ∧ 12*x+26*y < 13*n

theorem simplify_center (n x y : Int) (hn : 0 < n) :
    centerRegion n x y ↔ -n ≤ 2*x ∧ 2*x ≤ n ∧
      -5*n < 8*x+28*y ∧ 8*x+28*y < 5*n := by
  unfold centerRegion
  omega

theorem simplify_grid (n x y : Int)  :
    gridRegion n x y ↔ -n ≤ 2*x ∧ 2*x ≤ n ∧
      -5*n < 8*x+28*y ∧ 8*x+28*y < 5*n ∧
      -2*n < 4*x+6*y ∧ 4*x+6*y < 2*n := by
  unfold gridRegion centerRegion
  omega

/-- Vertices in units of 1/224. -/
def centerPoly : List Point := [(112,-72),(112,8),(-112,72),(-112,-8)]
def gridPoly : List Point :=
  [(112,-72),(112,0),(91,14),(-112,72),(-112,0),(-91,-14)]

theorem later_areas :
    14*twiceArea centerPoly = 10*sq 224 ∧
    896*twiceArea gridPoly = 634*sq 224 ∧
    128*(2*sq 224 - twiceArea centerPoly - twiceArea gridPoly) = 74*sq 224 := by
  decide +kernel

end Shgo

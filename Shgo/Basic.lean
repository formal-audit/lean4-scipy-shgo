import Std
set_option maxHeartbeats 5000000

/-! Integer homogeneous coordinates. A common positive denominator is implicit.
Every theorem is checked with the Lean 4.19 standard library alone. -/
namespace Shgo

/-- Expand a polynomial, canonically order its factors, then normalize the
integer coefficients with Presburger arithmetic. -/
macro "polyZ" : tactic => `(tactic| (
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul]
  try simp only [← Int.mul_assoc]
  omega))

def sq (x : Int) := x*x

theorem square_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases h : x ≥ 0
  · exact Int.mul_nonneg h h
  · have e : -x ≥ 0 := by omega
    simpa only [Int.neg_mul,Int.mul_neg, Int.neg_neg] using Int.mul_nonneg e e

theorem square_bound {a b : Int} (h₁ : 0 ≤ a) (h₂ : a ≤ b ∨ a ≤ -b) :
    sq a ≤ sq b := by
  rcases h₂ with h | h
  · exact Int.mul_self_le_mul_self h₁ h
  · unfold sq
    simpa only [Int.neg_mul,Int.mul_neg, Int.neg_neg] using Int.mul_self_le_mul_self h₁ h

theorem zero_square {x : Int} (h : sq x = 0) : x = 0 := by
  by_cases e : x = 0
  · exact e
  · have u : sq 1 ≤ sq x := square_bound (by decide) (by omega)
    have o : sq 1 = 1 := by decide
    omega

def Q (x y : Int) := sq (2*x+3*y) + 4*sq y

theorem q_expansion (x y : Int) : 13*Q x y = sq (13*y+6*x)+16*sq x := by
  unfold Q sq
  polyZ

theorem q_unique (x y : Int) : 0 ≤ Q x y ∧ (Q x y = 0 ↔ x = 0 ∧ y = 0) := by
  have h := square_nonneg (2*x+3*y)
  have j := square_nonneg y
  unfold Q
  refine ⟨by omega, ?_, ?_⟩
  · intro e
    have h₁ := zero_square (x := 2*x+3*y) (by omega)
    have h₂ := zero_square (x := y) (by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    decide

def grad (x y : Int) := (8*x+12*y,12*x+26*y)

theorem exact_remainder (x y a b : Int) :
    Q (x+a) (y+b) = Q x y + ((grad x y).1*a + (grad x y).2*b) + Q a b := by
  simp only [Q, grad, sq]
  polyZ

theorem stationary (x y : Int) : grad x y = (0,0) ↔ x = 0 ∧ y = 0 := by
  simp only [grad, Prod.mk.injEq]
  omega

theorem strong_convexity (x y : Int) : sq x + sq y ≤ Q x y := by
  have h : Q x y = sq x + sq y + 3*sq (x+2*y) := by
    unfold Q sq
    polyZ
  have p := square_nonneg (x+2*y)
  omega

/-- Inequality after clearing a positive common denominator. -/
theorem local_barrier (n x y : Int) (hn : 0 ≤ n)
    (h : n ≤ 2*x ∨ n ≤ -(2*x) ∨ n ≤ 2*y ∨ n ≤ -(2*y)) :
    4*sq n ≤ 13*Q x y := by
  have e := q_expansion x y
  have a := square_nonneg (13*y+6*x)
  have b := square_nonneg (2*x+3*y)
  have u : sq (2*x) = 4*sq x := by unfold sq; polyZ
  have v : sq (2*y) = 4*sq y := by unfold sq; polyZ
  by_cases hx : n ≤ 2*x ∨ n ≤ -(2*x)
  · have l := square_bound hn hx
    omega
  · have l := square_bound (b := y*2) hn (by rw [Int.mul_comm]; omega)
    rw [Int.mul_comm y 2] at l
    unfold Q at *
    have r := square_nonneg n
    omega

theorem attained (k : Int) : 13*Q (13*k) (-6*k) = 4*sq (26*k) := by
  unfold Q sq
  polyZ

/-- The derivative points strictly right at the minimizer of the artificial box. -/
theorem downhill (k : Int) (hk : 0 < k) :
    0 < (grad (13*k) (-6*k)).1 ∧ (grad (13*k) (-6*k)).2 = 0 := by
  simp only [grad]
  omega

abbrev Point := Int × Int

/-- The mesh after translating its lower corner to (0,0) and using
half a cell as the unit. Centers have two odd indices. -/
def points (m : Nat) : List Point :=
  (List.range (2*m+1)).flatMap fun i =>
    ((List.range (2*m+1)).filter fun j => i%2 == j%2).map fun (j : Nat) => (Int.ofNat i,Int.ofNat j)

def adjacent (p r : Point) : Bool :=
  let dx := (p.1-r.1).natAbs
  let dy := (p.2-r.2).natAbs
  (dx == 1 && dy == 1) ||
    (p.1%2 == 0 && ((dx == 2 && dy == 0) || (dx == 0 && dy == 2)))

def candidates (m : Nat) (cost : Point → Int) : List Point :=
  let vs := points m
  vs.filter fun p => vs.all fun r => !(adjacent p r) || cost p < cost r

def centered (m : Int) (p : Point) := Q (p.1-m) (p.2-m)
def shifted (m : Int) (p : Point) := Q (3*p.1-2*m) (3*p.2-2*m)

/-- Exact candidate lists for both triangulations of the same square. -/
theorem refinement :
    candidates 1 (centered 1) = [(1,1)] ∧
    candidates 4 (centered 4) = [(1,5),(4,4),(7,3)] := by
  decide +kernel

theorem default_seed : candidates 1 (shifted 1) = [(2,0)] := by decide +kernel

theorem artificial_bounds :
    ((points 1).filter (adjacent (2,0))) = [(0,0),(1,1),(2,2)] := by decide +kernel

theorem star_vertices :
    ((points 4).filter (adjacent (7,3))) = [(6,2),(6,4),(8,2),(8,4)] := by
  decide +kernel

/-- The closed square around the new seed excludes every stationary point,
even on its boundary and at arbitrary rational precision. -/
theorem bad_star (n x y : Int) (hn : 0 < n) (hx : n ≤ 2*x) :
    grad x y ≠ (0,0) := by
  rw [Ne, stationary]
  omega

theorem adequate_origin (x y : Int) (h : grad x y = (0,0)) : x = 0 ∧ y = 0 :=
  (stationary x y).mp h

end Shgo

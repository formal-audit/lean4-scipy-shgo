import Shgo.Basic

namespace Shgo

/-- The fixed polynomial G=(x-3y)^2+y^4, multiplied by m^4 at (i/m,j/m). -/
def G (m i j : Int) := sq m * sq (i-3*j) + sq (sq j)

theorem fourth_drop (j : Int) :
    sq (sq j) - sq (sq (j-1)) ≤ 4*(sq j*j) := by
  have e : sq (sq j) - sq (sq (j-1)) =
      4*(sq j*j)-sq (2*j-1)-2*sq j := by
    unfold sq
    polyZ
  have := square_nonneg (2*j-1)
  have := square_nonneg j
  omega

theorem center_beats (m j u v : Int) (hj : 1 ≤ j)
    (h : sq j*j < sq m) (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) :
    G m (3*j) j < G m (3*j+u) (j+v) := by
  have a : 4 ≤ sq (3*j+u-3*(j+v)) := by
    have c : sq 2 = 4 := by decide
    rw [← c]
    apply square_bound (by decide)
    omega
  have b := Int.mul_le_mul_of_nonneg_left a (square_nonneg m)
  have c : sq (sq (j-1)) ≤ sq (sq (j+v)) :=
    Int.mul_self_le_mul_self (square_nonneg (j-1))
      (Int.mul_self_le_mul_self (by omega) (by omega))
  have d := fourth_drop j
  unfold G
  rw [Int.sub_self, show sq 0 = 0 by decide,Int.mul_zero]
  omega

def StrictCenter (m i j : Int) : Prop :=
  -m < i ∧ i < m ∧ -m < j ∧ j < m ∧
  (i+m)%2=1 ∧ (j+m)%2=1 ∧
  ∀ u v : Int, (u=1 ∨ u= -1) → (v=1 ∨ v= -1) → G m i j < G m (i+u) (j+v)

/-- At m=4n³ the centers indexed by 0 ≤ r < n² are all strict seeds.
They are pairwise distinct, and all of their closed stars have positive x. -/
def side (n : Int) := 4*(sq n*n)
def witness (r : Int) : Point := (3*(2*r+1),2*r+1)
theorem witness_injective {r s : Int} (h : witness r = witness s) : r=s := by
  simp only [witness,Prod.mk.injEq] at h
  omega

theorem many_seeds (n r : Int) (hn : 2 ≤ n) (hr : 0 ≤ r) (hr' : r < sq n) :
    StrictCenter (side n) (witness r).1 (witness r).2 ∧ 1 < (witness r).1 := by
  let j := 2*r+1
  have hj : 1 ≤ j := by unfold j; omega
  have hs : 2*sq n ≤ sq n*n := by
    rw [Int.mul_comm (sq n) n]
    exact Int.mul_le_mul_of_nonneg_right hn (square_nonneg n)
  have hw : j ≤ 2*sq n := by unfold j; omega
  have hb := Int.mul_self_le_mul_self (show 0 ≤ j by omega) hw
  have hc := Int.mul_le_mul hb hw (show 0 ≤ j by omega) (square_nonneg (2*sq n))
  change sq j*j ≤ sq (2*sq n)*(2*sq n) at hc
  have e : sq (side n) = 2*(sq (2*sq n)*(2*sq n)) := by
    unfold side sq
    polyZ
  have pos : 0 < sq j*j :=
    Int.mul_pos (Int.mul_pos hj hj) hj
  have hd : sq j*j < sq (side n) := by omega
  change StrictCenter (side n) (3*j) j ∧ 1 < 3*j
  refine ⟨⟨?_,?_,?_,?_,?_,?_,fun u v hu hv => center_beats _ _ u v hj hd hu hv⟩,?_⟩ <;>
    unfold side j at * <;> omega

/-- Diagonal uniqueness from monotone forward slopes along a mesh line. -/
theorem one_per_diagonal (f : Int → Int) (a b : Int) (h : a < b)
    (slopes : ∀ i j, i ≤ j → f (i+1)-f i ≤ f (j+1)-f j)
    (left : f a < f (a+1)) (right : f b < f (b-1)) : False := by
  have z := slopes a (b-1) (by omega)
  rw [show b-1+1=b by omega] at z
  omega

end Shgo

import Shgo.Basic

namespace Shgo

/-- X,Y are numerators with denominator 2m on [-1,2]². -/
def Vertex (m x y : Int) : Prop :=
  -2*m ≤ x ∧ x ≤ 4*m ∧ -2*m ≤ y ∧ y ≤ 4*m ∧
  (x+2*m)%3 = 0 ∧ (y+2*m)%3 = 0 ∧ (x-y)%6 = 0

theorem vertex_index (m x y : Int) : Vertex m x y ↔
    ∃ i j : Int, 0 ≤ i ∧ i ≤ 2*m ∧ 0 ≤ j ∧ j ≤ 2*m ∧
      i%2 = j%2 ∧ x = 3*i-2*m ∧ y = 3*j-2*m := by
  unfold Vertex
  constructor
  · intro h
    refine ⟨(x+2*m)/3,(y+2*m)/3,?_⟩
    omega
  · rintro ⟨i,j,h⟩
    omega

def Diag (x y a b : Int) : Prop :=
  (a = x+3 ∨ a = x-3) ∧ (b = y+3 ∨ b = y-3)

/-- Restricting the comparisons to the spokes weakens the seed condition. -/
def SpokeSeed (m : Int) (f : Int → Int → Int) (x y : Int) : Prop :=
  Vertex m x y ∧ ∀ a b, Vertex m a b → Diag x y a b → f x y < f a b

theorem levels (k : Nat) : (2 : Int)^k ≥ 1 ∧ (2 : Int)^k%3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem excluded (m x y : Int) (hm : 1 ≤ m) (h3 : m%3 ≠ 0)
    (seed : SpokeSeed m Q x y) :
    4 ≤ x ∨ x ≤ -4 ∨ 4 ≤ y ∨ y ≤ -4 := by
  obtain ⟨v,h⟩ := seed
  unfold Vertex at v
  by_cases far : 4 ≤ x ∨ x ≤ -4 ∨ 4 ≤ y ∨ y ≤ -4
  · exact far
  have he : x = y := by by_cases h1 : m%3 = 1 <;> omega
  have cases : (x = -2 ∧ y = -2) ∨ (x = 1 ∧ y = 1) ∨
      (x = 2 ∧ y = 2) ∨ (x = -1 ∧ y = -1) := by by_cases h1 : m%3 = 1 <;> omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact False.elim ((by decide : ¬ Q (-2) (-2) < Q 1 1)
      (h 1 1 (by unfold Vertex; omega) (by unfold Diag; omega)))
  · exact False.elim ((by decide : ¬ Q 1 1 < Q 4 (-2))
      (h 4 (-2) (by unfold Vertex; omega) (by unfold Diag; omega)))
  · exact False.elim ((by decide : ¬ Q 2 2 < Q (-1) (-1))
      (h (-1) (-1) (by unfold Vertex; omega) (by unfold Diag; omega)))
  · exact False.elim ((by decide : ¬ Q (-1) (-1) < Q (-4) 2)
      (h (-4) 2 (by unfold Vertex; omega) (by unfold Diag; omega)))

/-- Any rational point of the seed box, written (a,b)/(2 m d).
The inequality is exactly Q ≥ 4/(13 m²). -/
theorem all_levels (k : Nat) (x y a b d : Int) (hd : 0 < d)
    (seed : SpokeSeed ((2 : Int)^k) Q x y)
    (box : (x-3)*d ≤ a ∧ a ≤ (x+3)*d ∧ (y-3)*d ≤ b ∧ b ≤ (y+3)*d) :
    4*sq (2*d) ≤ 13*Q a b := by
  have far := excluded _ _ _ (levels k).1 (levels k).2 seed
  apply local_barrier _ _ _ (by omega)
  have aux : ∀ u v : Int, (u-3)*d ≤ v → v ≤ (u+3)*d →
      (4 ≤ u ∨ u ≤ -4) → (2*d ≤ 2*v ∨ 2*d ≤ -(2*v)) := by
    intro u v h₁ h₂ hu
    rcases hu with h|h
    · have hh := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u-3 by omega)
        (show 0 ≤ d by omega)
      omega
    · have hh := Int.mul_le_mul_of_nonneg_right (show u+3 ≤ -1 by omega)
        (show 0 ≤ d by omega)
      omega
  have X := aux x a box.1 box.2.1
  have Y := aux y b box.2.2.1 box.2.2.2
  omega

/-- The unique best mesh sample in the positive orientation. -/
theorem best_scaled (x y : Int) (h : (x+2)%3=0 ∧ (y+2)%3=0 ∧ (x-y)%6=0)
    (low : Q x y ≤ 20) : x=4 ∧ y= -2 := by
  have a := square_nonneg (2*x+3*y)
  have b := square_nonneg y
  unfold Q at low
  have hy : -2 ≤ y ∧ y ≤ 2 := by
    by_cases s : 3 ≤ y ∨ 3 ≤ -y
    · have l := square_bound (by decide : (0:Int) ≤ 3) s
      have r : sq 3 = 9 := by decide
      omega
    · omega
  have hx : -4 ≤ 2*x+3*y ∧ 2*x+3*y ≤ 4 := by
    by_cases s : 5 ≤ 2*x+3*y ∨ 5 ≤ -(2*x+3*y)
    · have l := square_bound (by decide : (0:Int) ≤ 5) s
      have r : sq 5 = 25 := by decide
      omega
    · constructor <;> omega
  have hh : y= -2 ∨ y=1 := by omega
  rcases hh with rfl|rfl <;> omega

theorem reflected (x y : Int) : Q (-x) (-y) = Q x y := by
  unfold Q sq
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,← Int.neg_add]

theorem best_either_sign (m x y : Int) (hm : m%3 ≠ 0) (v : Vertex m x y)
    (low : Q x y ≤ 20) :
    (m%3=1 ∧ x=4 ∧ y= -2) ∨ (m%3=2 ∧ x= -4 ∧ y=2) := by
  unfold Vertex at v
  by_cases h : m%3=1
  · exact Or.inl ⟨h,best_scaled x y (by omega) low⟩
  · have hh := best_scaled (-x) (-y) (by omega) (by rw [reflected]; exact low)
    omega

end Shgo

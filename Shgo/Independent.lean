import Shgo.Basic

/-! Two uncoupled coordinates with weights n, n+1 on [-1,1]^2.
In units 1/(16n), the target is (8n+1,4n). The cell centers
(4n,4n) and (12n,4n) both win. Only the latter contains the target. -/
namespace Shgo

def sep (n x y : Int) := n*sq (x-(8*n+1)) + (n+1)*sq (y-4*n)

def winsSquare (n x y h : Int) : Prop :=
  ∀ u v : Int, (u=h ∨ u= -h) → (v=h ∨ v= -h) →
    sep n x y < sep n (x+u) (y+v)

theorem sep_zero (n x y : Int) (hn : 0<n) :
    sep n x y = 0 ↔ x=8*n+1 ∧ y=4*n := by
  constructor
  · intro e
    unfold sep at e
    have p := Int.mul_nonneg (Int.le_of_lt hn) (square_nonneg (x-(8*n+1)))
    have q := Int.mul_nonneg (show 0≤n+1 by omega) (square_nonneg (y-4*n))
    have a : n*sq (x-(8*n+1))=0 := by omega
    have b : (n+1)*sq (y-4*n)=0 := by omega
    have ha := zero_square ((Int.mul_eq_zero.mp a).resolve_left (by omega))
    have hb := zero_square ((Int.mul_eq_zero.mp b).resolve_left (by omega))
    omega
  · rintro ⟨rfl,rfl⟩
    simp [sep,sq]

def sepCritical (n x y : Int) : Prop :=
  n*(x-(8*n+1))=0 ∧ (n+1)*(y-4*n)=0

theorem sep_critical (n x y : Int) (hn : 0<n) :
    sepCritical n x y ↔ x=8*n+1 ∧ y=4*n := by
  constructor
  · rintro ⟨a,b⟩
    have ha := (Int.mul_eq_zero.mp a).resolve_left (by omega)
    have hb := (Int.mul_eq_zero.mp b).resolve_left (by omega)
    omega
  · rintro ⟨rfl,rfl⟩
    simp [sepCritical]

theorem sep_margin (n : Int) :
    sep n (8*n) 0 - sep n (4*n) (4*n) = 8*sq n ∧
    sep n (4*n) (4*n) - sep n (12*n) (4*n) = 16*sq n := by
  unfold sep sq
  constructor <;> polyZ

theorem independent_stars (n : Int) (hn : 0<n) :
    winsSquare n 0 0 (16*n) ∧
    winsSquare n (4*n) (4*n) (4*n) ∧
    winsSquare n (12*n) (4*n) (4*n) ∧
    (∀ x y, x ≤ 8*n → ¬ sepCritical n x y) ∧
    sepCritical n (8*n+1) (4*n) ∧ 8*n+1 < 16*n := by
  have h2 : 0<n*n := Int.mul_pos hn hn
  have h3 : 0<n*n*n := Int.mul_pos h2 hn
  refine ⟨?_,?_,?_,?_,(sep_critical _ _ _ hn).mpr ⟨rfl,rfl⟩,by omega⟩
  · intro u v hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> unfold sep sq <;> polyZ
  · intro u v hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> unfold sep sq <;> polyZ
  · intro u v hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> unfold sep sq <;> polyZ
  · intro x y hx crit
    have := (sep_critical _ _ _ hn).mp crit
    omega

end Shgo

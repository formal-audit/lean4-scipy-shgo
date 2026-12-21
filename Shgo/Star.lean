import Shgo.Basic

/-! Stationarity over an arbitrary additive scalar system, so a zero of the
linear gradient is excluded even at non-rational locations. Only the
identities involving zero and cancellation of doubling are needed. -/
namespace Shgo

section
variable {R : Type} [Add R] [Zero R]

def twice (x : R) := x+x
def three (x : R) := twice x+x
/-- Factor form of one half of the gradient, namely (2r,3r+4y) with r=2x+3y. -/
def critical (x y : R) : Prop :=
  let r := twice x + three y
  twice r = 0 ∧ three r + twice (twice y) = 0

theorem critical_iff (zero_add : ∀ z : R, 0+z=z)
    (add_zero : ∀ z : R, z+0=z)
    (cancel : ∀ z : R, z+z=0 → z=0)
    (x y : R) : critical x y ↔ x=0 ∧ y=0 := by
  have d : twice (0:R) = 0 := zero_add 0
  have t : three (0:R) = 0 := by unfold three; rw [d,zero_add]
  constructor
  · intro h
    have r := cancel _ h.1
    have e : three (twice x + three y) + twice (twice y) = 0 := h.2
    rw [r,t,zero_add] at e
    have hy : y=0 := cancel _ (cancel _ e)
    rw [hy,t,add_zero] at r
    exact ⟨cancel _ r,hy⟩
  · rintro ⟨rfl,rfl⟩
    simp only [critical, d,t,zero_add,and_self]

/-- A witness disallowing the two universal assertions. Star membership
is only queried at the origin, because the stationary locus is a singleton.
The caller supplies the geometric inclusions for the two closed stars. -/
theorem joint_counterexample (zero_add : ∀ z : R, 0+z=z)
    (add_zero : ∀ z : R, z+0=z)
    (cancel : ∀ z : R, z+z=0 → z=0)
    (coarse fine : R → R → Prop)
    (inside : coarse 0 0) (outside : ¬fine 0 0) :
    candidates 1 (centered 1) = [(1,1)] ∧
    (∃ x y, coarse x y ∧ critical x y ∧
      ∀ a b, coarse a b → critical a b → a=x ∧ b=y) ∧
    (7,3) ∈ candidates 4 (centered 4) ∧
    (¬ ∃ x y, fine x y ∧ critical x y) ∧
    (candidates 1 (centered 1)).length < (candidates 4 (centered 4)).length := by
  have eq := critical_iff zero_add add_zero cancel
  rw [refinement.1,refinement.2]
  refine ⟨rfl, ⟨0,0,inside,(eq 0 0).mpr ⟨rfl,rfl⟩,fun a b _ h => (eq a b).mp h⟩,
    by decide,?_,by decide⟩
  rintro ⟨x,y,mem,h⟩
  obtain ⟨rfl,rfl⟩ := (eq x y).mp h
  exact outside mem

theorem concrete_stars [LE R] (zero_add : ∀ z : R, 0+z=z)
    (add_zero : ∀ z : R, z+0=z) (cancel : ∀ z : R, z+z=0 → z=0)
    (one : R) (nz : ¬ one ≤ (0:R)) :
    ¬ ∃ x y : R, one ≤ twice x ∧ critical x y := by
  rintro ⟨x,y,hx,h⟩
  obtain ⟨rfl,rfl⟩ := (critical_iff zero_add add_zero cancel x y).mp h
  exact nz (by simpa only [twice,zero_add] using hx)
end

end Shgo

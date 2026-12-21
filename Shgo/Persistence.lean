module

public import Shgo.Mesh

@[expose] public section

namespace Shgo

theorem initial_levels :
    candidates 1 (gridP 1) = [] ∧ candidates 2 (gridP 2) = [(3, 1)] ∧
    ((points 2).filter (adjacent (3, 1))) = [(2, 0), (2, 2), (4, 0), (4, 2)] := by
  decide +kernel

theorem energy_even (m u w : Int) : E m (-u) (-w) = E m u w := by
  simp only [E, sq, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem energy_weak (m u w r : Int) (h : sq r ≤ sq w) :
    E m u r ≤ E m u w := by
  have l := Int.mul_self_le_mul_self (square_nonneg r) h
  have k := Int.mul_le_mul_of_nonneg_left (show 31 * sq u + sq r ≤ 31 * sq u + sq w by omega)
    (show 0 ≤ 256 * sq m by have := square_nonneg m; omega)
  change sq (sq r) ≤ sq (sq w) at l
  unfold E
  omega

theorem step12 (m u w : Int) (hw : w ≥ 6) : E m u (w - 12) ≤ E m u w := by
  apply energy_weak
  have h : sq (w - 12) = sq w - 24 * w + 144 := by unfold sq; polyZ
  omega

theorem step18 (m u w : Int) (hm : 4 ≤ m) (hu : 4 ≤ u) (hw : 0 ≤ w) :
    E m (u - 6) (w - 18) < E m u w := by
  have h : sq (w - 18) = sq w - 36 * w + 324 := by unfold sq; polyZ
  have j : sq (u - 6) = sq u - 12 * u + 36 := by unfold sq; polyZ
  have z : sq (sq (w - 18)) ≤ sq (sq w) + 104976 := by
    by_cases p : w ≥ 9
    · have r := Int.mul_self_le_mul_self (square_nonneg (w - 18))
        (show sq (w - 18) ≤ sq w by omega)
      change sq (sq (w - 18)) ≤ sq (sq w) at r
      omega
    · have r := Int.mul_self_le_mul_self hw (show w ≤ 8 by omega)
      change sq w ≤ 64 at r
      have k : w - 18 ≤ 0 := by omega
      have s : sq (w - 18) ≤ 324 := by
        have t := Int.mul_self_le_mul_self (show 0 ≤ -(w - 18) by omega)
          (show -(w - 18) ≤ 18 by omega)
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at t
        exact t
      have e := Int.mul_self_le_mul_self (square_nonneg (w - 18)) s
      change sq (sq (w - 18)) ≤ 104976 at e
      have := square_nonneg (sq w)
      omega
  have h₁ : 31 * sq (u - 6) + sq (w - 18) ≤ (31 * sq u + sq w) - 48 := by omega
  have h₂ : 16 ≤ sq m := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 4) hm
  have h₃ := Int.mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 256 * sq m by omega)
  rw [Int.mul_sub] at h₃
  unfold E
  omega

theorem no_fine_seed (m x y : Int) (hm : 4 ≤ m) (hr : m % 3 ≠ 0) :
    ¬ SpokeSeed m (P m) x y := by
  rintro ⟨v, h⟩
  unfold Vertex at v
  have ww : (x + 5 * y) % 6 = 0 := by omega
  have l : x + 5 * y = 0 → (4 ≤ x + y ∨ x + y ≤ -4) := by
    intro h0
    by_cases e : y = 0
    · by_cases k : m % 3 = 1 <;> omega
    · omega
  by_cases a : 6 ≤ x + 5 * y ∧ x < 4 * m ∧ -2 * m < y
  · have bad := h (x + 3) (y - 3) (by unfold Vertex; omega) (by unfold Diag; omega)
    unfold P at bad
    rw [show x + 3 + (y - 3) = x + y by omega, show x + 3 + 5 * (y - 3) = x + 5 * y - 12 by omega] at bad
    exact (Int.not_lt.mpr (step12 _ _ _ a.1)) bad
  by_cases b : x + 5 * y ≤ -6 ∧ -2 * m < x ∧ y < 4 * m
  · have bad := h (x - 3) (y + 3) (by unfold Vertex; omega) (by unfold Diag; omega)
    unfold P at bad
    rw [← energy_even m (x + y), ← energy_even m (x - 3 + (y + 3)),
      show -(x - 3 + (y + 3)) = -(x + y) by omega,
      show -(x - 3 + 5 * (y + 3)) = -(x + 5 * y) - 12 by omega] at bad
    exact (Int.not_lt.mpr (step12 _ _ _ (by omega))) bad
  have pos : (0 ≤ x + 5 * y ∧ 4 ≤ x + y) ∨ (x + 5 * y ≤ 0 ∧ x + y ≤ -4) := by omega
  rcases pos with pos | neg
  · have bad := h (x - 3) (y - 3) (by unfold Vertex; omega) (by unfold Diag; omega)
    unfold P at bad
    rw [show x - 3 + (y - 3) = x + y - 6 by omega, show x - 3 + 5 * (y - 3) = x + 5 * y - 18 by omega] at bad
    exact (Int.not_lt.mpr (Int.le_of_lt (step18 m _ _ hm pos.2 pos.1))) bad
  · have bad := h (x + 3) (y + 3) (by unfold Vertex; omega) (by unfold Diag; omega)
    unfold P at bad
    rw [← energy_even m (x + y), ← energy_even m (x + 3 + (y + 3)),
      show -(x + 3 + (y + 3)) = -(x + y) - 6 by omega,
      show -(x + 3 + 5 * (y + 3)) = -(x + 5 * y) - 18 by omega] at bad
    exact (Int.not_lt.mpr (Int.le_of_lt (step18 m _ _ hm (by omega) (by omega)))) bad

theorem no_later_seed (k : Nat) (x y : Int) :
    ¬ SpokeSeed ((2 : Int) ^ (k + 2)) (P ((2 : Int) ^ (k + 2))) x y := by
  apply no_fine_seed _ _ _ _ (levels (k + 2)).2
  have h := (levels k).1
  rw [Int.pow_succ, Int.pow_succ]
  omega

theorem identities (x y : Int) :
    8 * smallQ x y = 31 * sq (x + y) + sq (x + 5 * y) ∧
    28 * smallQ x y = 31 * sq x + sq (9 * x + 14 * y) := by
  unfold smallQ sq
  constructor <;> polyZ

theorem quartic_barrier (x y n : Int) (hn : 0 < n) (hx : n ≤ 2 * x) :
    31 * sq n ≤ 112 * smallQ x y := by
  have a := (identities x y).2
  have b := square_nonneg (9 * x + 14 * y)
  have c := Int.mul_self_le_mul_self (Int.le_of_lt hn) hx
  change sq n ≤ sq (2 * x) at c
  have d : sq (2 * x) = 4 * sq x := by unfold sq; polyZ
  omega

/-- Any cumulative process retaining the incumbent on empty stages.
    Even a routine allowed to process every spoke seed has no more launches. -/
theorem persistent {α : Type} (run : Nat → α)
    (keep : ∀ k, (∀ x y, ¬ SpokeSeed ((2 : Int) ^ (k + 2))
      (P ((2 : Int) ^ (k + 2))) x y) → run (k + 1) = run k)
    (k : Nat) : run k = run 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (keep k (no_later_seed k)).trans ih

end Shgo

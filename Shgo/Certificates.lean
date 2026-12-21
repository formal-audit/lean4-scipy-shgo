module

public import Shgo.Star
public import Shgo.Persistence

@[expose] public section

namespace Shgo

/-- A simultaneous certificate, using the actual square inequalities over
any scalar system with the indicated elementary properties. In particular
these side conditions hold for real numbers with lo = -1 and hi = 1. -/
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
    (candidates 1 (centered 1)).length < (candidates 4 (centered 4)).length := by
  apply joint_counterexample zero_add add_zero cancel
  · exact ⟨low, high, low, high⟩
  · intro bad
    exact pos (by simpa only [twice, zero_add] using bad.1)

/-- The quartic really is the sum of the quadratic and a fourth power,
with the scaling used by the mesh representation. -/
theorem quartic_expansion (m x y : Int) :
    P m x y = 512 * sq (2 * m) * smallQ x y + sq (sq (x + 5 * y)) := by
  have id := (identities x y).1
  unfold P E
  rw [← id]
  generalize smallQ x y = q
  generalize sq (sq (x + 5 * y)) = z
  unfold sq
  polyZ

/-- The fourth power only increases the lower bound, in units 512n⁴. -/
theorem full_barrier (n x y : Int) (hn : 0 < n) (hx : n ≤ 2 * x) :
    31 * 512 * sq (sq n) ≤
    112 * (512 * sq n * smallQ x y + sq (sq (x + 5 * y))) := by
  have b := Int.mul_le_mul_of_nonneg_left (quartic_barrier x y n hn hx) (square_nonneg n)
  have a := square_nonneg (sq (x + 5 * y))
  generalize sq n = t at *
  generalize sq (sq (x + 5 * y)) = u at *
  generalize smallQ x y = q at *
  unfold sq
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_add] at b ⊢
  try simp only [← Int.mul_assoc] at b ⊢
  omega

/-- A sampled best vertex (and thus a strict seed) and a point of its box
attaining the all-level lower bound. The point's denominator is 26*m. -/
theorem sharp_mesh (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ x y a b : Int, Vertex m x y ∧ Q x y = 20 ∧
      (∀ u v, Vertex m u v → Q u v ≤ Q x y → u = x ∧ v = y) ∧
      (x - 3) * 13 ≤ a ∧ a ≤ (x + 3) * 13 ∧ (y - 3) * 13 ≤ b ∧ b ≤ (y + 3) * 13 ∧
      -26 * m ≤ a ∧ a ≤ 52 * m ∧ -26 * m ≤ b ∧ b ≤ 52 * m ∧
      13 * Q a b = 4 * sq 26 := by
  obtain ⟨hm, hr⟩ := levels k
  dsimp only
  by_cases h : (2 : Int) ^ k % 3 = 1
  · refine ⟨4, -2, 13, -6, by unfold Vertex; omega, by decide, ?_, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by decide⟩
    intro u v hv hq
    have := best_either_sign _ _ _ hr hv (show Q u v ≤ 20 from hq)
    omega
  · refine ⟨-4, 2, -13, 6, by unfold Vertex; omega, by decide, ?_, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by decide⟩
    intro u v hv hq
    have := best_either_sign _ _ _ hr hv (show Q u v ≤ 20 from hq)
    omega

/-- Every level contains two adjacent samples of the quartic at a common
value 5/m² + 81/(512m⁴), at most 6/m². -/
theorem vanishing_samples (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ x y a b, Vertex m x y ∧ Vertex m a b ∧ Diag x y a b ∧
      P m x y = P m a b ∧ P m x y = 40960 * sq m + 1296 ∧
      P m x y ≤ 6 * 8192 * sq m := by
  obtain ⟨hm, hr⟩ := levels k
  have hsq : 1 ≤ sq ((2 : Int) ^ k) := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 1) hm
  dsimp only
  by_cases h : (2 : Int) ^ k % 3 = 1
  · refine ⟨4, -2, 1, 1, by unfold Vertex; omega, by unfold Vertex; omega,
      by unfold Diag; decide, by rfl, ?_, ?_⟩
    · change 256 * sq ((2 : Int) ^ k) * 160 + 1296 = _
      omega
    · change 256 * sq ((2 : Int) ^ k) * 160 + 1296 ≤ _
      omega
  · refine ⟨-4, 2, -1, -1, by unfold Vertex; omega, by unfold Vertex; omega,
      by unfold Diag; decide, by rfl, ?_, ?_⟩
    · change 256 * sq ((2 : Int) ^ k) * 160 + 1296 = _
      omega
    · change 256 * sq ((2 : Int) ^ k) * 160 + 1296 ≤ _
      omega

end Shgo

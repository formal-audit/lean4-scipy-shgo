module

public import Shgo.Basic

/-! Exact (denominator-cleared) algebra for the two transition scales.
Reflect and permute each coordinate pair so 0 ≤ y ≤ x ≤ n. In these
units flipping a bit subtracts 2n and the midplane is at n. -/

@[expose] public section

namespace Shgo

theorem pair_spectrum (l c r x y : Int) (hr : 0 ≤ r) (bound : c = r ∨ c = -r) :
    (l - r) * (sq x + sq y) ≤ pair l c x y := by
  have p := Int.mul_nonneg hr (square_nonneg (x + y))
  have q := Int.mul_nonneg hr (square_nonneg (x - y))
  rcases bound with h | h <;> rw [h]
  · have e : pair l r x y = (l - r) * (sq x + sq y) + r * sq (x + y) := by
      unfold pair sq
      polyZ
    omega
  · have e : pair l (-r) x y = (l - r) * (sq x + sq y) + r * sq (x - y) := by
      unfold pair sq
      polyZ
    omega

theorem flips (l c n x y : Int) :
    pair l c (x - 2 * n) y - pair l c x y = 4 * n * (l * (n - x) - c * y) ∧
    pair l c x (y - 2 * n) - pair l c (x - 2 * n) y = 4 * n * ((l - c) * (x - y)) ∧
    pair l c (x - 2 * n) (y - 2 * n) - pair l c x y =
      4 * n * ((l + c) * (2 * n - x - y)) := by
  unfold pair sq
  refine ⟨?_, ?_, ?_⟩ <;> polyZ

theorem best_of_four (l c n x y : Int) (hn : 0 < n) (hc : -l < c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) :
    pair l c (x - 2 * n) y ≤ pair l c x (y - 2 * n) ∧
    pair l c x y ≤ pair l c (x - 2 * n) (y - 2 * n) ∧
    (pair l c (x - 2 * n) y < pair l c x y ↔ l * (n - x) < c * y) := by
  obtain ⟨a, b, d⟩ := flips l c n x y
  have m : 0 < 4 * n := by omega
  have f := Int.mul_nonneg (Int.le_of_lt m)
    (Int.mul_nonneg (show 0 ≤ l - c by omega) (show 0 ≤ x - y by omega))
  have g := Int.mul_nonneg (Int.le_of_lt m)
    (Int.mul_nonneg (show 0 ≤ l + c by omega) (show 0 ≤ 2 * n - x - y by omega))
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hh
    have := Int.lt_of_mul_lt_mul_left
      (show 4 * n * (l * (n - x) - c * y) < 4 * n * 0 by omega) (Int.le_of_lt m)
    omega
  · intro hh
    have := Int.mul_lt_mul_of_pos_left (show l * (n - x) - c * y < 0 by omega) m
    omega

/-- On an improving block a one-bit-stable corner cannot be the rounded
corner. The losing coordinate is separated by at least n-x. -/
theorem block_barrier (l c r n x y a b : Int) (hc : c = r ∨ c = -r)
    (hr : 0 ≤ r ∧ r < l) (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n)
    (miss : n - x ≤ a ∨ n - x ≤ -a ∨ n - y ≤ b ∨ n - y ≤ -b) :
    (l - r) * sq (n - x) ≤ pair l c a b := by
  have s : sq (n - x) ≤ sq a + sq b := by
    have z := square_nonneg a
    have t := square_nonneg b
    by_cases p : n - x ≤ a ∨ n - x ≤ -a
    · have := square_bound (by omega) p
      omega
    · have := square_bound (a:= n - x) (b:=b) (by omega) (by omega)
      omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left s (by omega))
    (pair_spectrum l c r a b hr.1 hc)

theorem clip_cost (l c n x : Int) : pair l c (x - n) 0 = l * sq (n - x) := by
  unfold pair sq
  polyZ

theorem product_choice (xs : List Costs) :
    total (fun t => min t.rounded t.alt) xs ≤ total Costs.rounded xs ∧
    (total (fun t => min t.rounded t.alt) xs < total Costs.rounded xs ↔
       ∃ t ∈ xs, t.alt < t.rounded) := by
  induction xs with
  | nil => simp [total]
  | cons t xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.mem_cons] at *
    constructor
    · omega
    · constructor
      · intro h
        by_cases e : t.alt < t.rounded
        · exact ⟨t, Or.inl rfl, e⟩
        · obtain ⟨s, mem, im⟩ := ih.2.mp (by omega)
          exact ⟨s, Or.inr mem, im⟩
      · rintro ⟨s, h, e⟩
        rcases h with h | h
        · subst s; omega
        · have := ih.2.mpr ⟨s, h, e⟩
          omega

theorem necessary_strip (k n x y : Int) (hn : 0 < n)
    (p : 4 * tilted k x y < tilted k (2 * x + n) (2 * y - n))
    (q : 4 * tilted k x y < tilted k (2 * x - n) (2 * y + n)) :
    -n < 2 * (k * x + (k + 2) * y) ∧ 2 * (k * x + (k + 2) * y) < n := by
  have l : tilted k (2 * x + n) (2 * y - n) - 4 * tilted k x y =
      2 * n * (n - 2 * (k * x + (k + 2) * y)) := by
    have a : k * (2 * x + n) + (k + 1) * (2 * y - n) = 2 * (k * x + (k + 1) * y) - n := by polyZ
    unfold tilted
    rw [a]
    have f : k * x + (k + 2) * y = k * x + (k + 1) * y + y := by polyZ
    rw [f]
    generalize k * x + (k + 1) * y = u
    unfold sq
    polyZ
  have r : tilted k (2 * x - n) (2 * y + n) - 4 * tilted k x y =
      2 * n * (n + 2 * (k * x + (k + 2) * y)) := by
    have a : k * (2 * x - n) + (k + 1) * (2 * y + n) = 2 * (k * x + (k + 1) * y) + n := by polyZ
    unfold tilted
    rw [a]
    have f : k * x + (k + 2) * y = k * x + (k + 1) * y + y := by polyZ
    rw [f]
    generalize k * x + (k + 1) * y = u
    unfold sq
    polyZ
  have b := Int.lt_of_mul_lt_mul_left
    (show 2 * n * 0 < 2 * n * (n - 2 * (k * x + (k + 2) * y)) by omega) (by omega)
  have d := Int.lt_of_mul_lt_mul_left
    (show 2 * n * 0 < 2 * n * (n + 2 * (k * x + (k + 2) * y)) by omega) (by omega)
  omega

/-- Completing a square gives the exact one-block constrained optimum.
The two alternatives represent a displacement in either coordinate. -/
theorem exact_block_lower (l c u a b : Int) (hc : 0 ≤ c ∧ c < l)
    (hu : 0 ≤ u) (miss : u ≤ a ∨ u ≤ -a ∨ u ≤ b ∨ u ≤ -b) :
    (sq l - sq c) * sq u ≤ l * pair l c a b := by
  have w : 0 ≤ sq l - sq c := by
    have := Int.mul_self_le_mul_self hc.1 (Int.le_of_lt hc.2)
    unfold sq
    omega
  by_cases h : u ≤ a ∨ u ≤ -a
  · have p := Int.mul_le_mul_of_nonneg_left (square_bound hu h) w
    have e : l * pair l c a b = (sq l - sq c) * sq a + sq (l * b + c * a) := by
      unfold pair sq
      polyZ
    rw [e]
    exact Int.le_trans p (Int.le_add_of_nonneg_right (square_nonneg _))
  · have p := Int.mul_le_mul_of_nonneg_left (square_bound (b:=b) hu (by omega)) w
    have e : l * pair l c a b = (sq l - sq c) * sq b + sq (l * a + c * b) := by
      unfold pair sq
      polyZ
    rw [e]
    exact Int.le_trans p (Int.le_add_of_nonneg_right (square_nonneg _))

/-- After flipping x, the optimizer reaches the midplane in x and
adjusts y downwards. The point is feasible, with displacement
(l*(n-x), -c*(n-x)) after rescaling coordinates by l. -/
theorem exact_block_attained (l c n x y : Int) (hc : 0 ≤ c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) (active : l * (n - x) < c * y) :
    l * x + l * (n - x) = l * n ∧
    0 ≤ l * y - c * (n - x) ∧ l * y - c * (n - x) ≤ l * n ∧
    l * pair l c (l * (n - x)) (-(c * (n - x))) =
      (sq l - sq c) * sq (l * (n - x)) := by
  have a := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hc.2) (show 0 ≤ n - x by omega)
  have b := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hc.2) h.1
  have d := Int.mul_le_mul_of_nonneg_left (show y ≤ n by omega) (show 0 ≤ l by omega)
  have e := Int.mul_nonneg hc.1 (show 0 ≤ n - x by omega)
  refine ⟨by rw [Int.mul_sub]; omega, by omega, by omega, ?_⟩
  generalize n - x = u
  unfold sq pair
  simp only [sq]
  polyZ

end Shgo

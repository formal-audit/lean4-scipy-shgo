module

public import Shgo.Certificates

/-! Candidate lists on centered and shifted meshes, with an integer lattice for shifted vertices. -/

@[expose] public section

namespace Shgo

theorem mem_points (m : Nat) (i j : Int) : (i, j) ∈ points m ↔
    0 ≤ i ∧ i ≤ 2 * (m : Int) ∧ 0 ≤ j ∧ j ≤ 2 * (m : Int) ∧ i % 2 = j % 2 := by
  simp [points]
  constructor
  · rintro ⟨a, ha, b, hab, rfl, rfl⟩
    omega
  · intro h
    refine ⟨i.toNat, by omega, j.toNat, ?_⟩
    omega

theorem mem_candidates (m : Nat) (p : Point) (f : Point → Int) :
    p ∈ candidates m f ↔ p ∈ points m ∧
      ∀ q ∈ points m, adjacent p q = true → f p < f q := by
  simp [candidates]
  grind

/-- The origin and the antipodal false centers win on every even grid from m = 4. -/
theorem refined_centers (m : Nat) (hm : 4 ≤ m) (even : m % 2 = 0) :
    let n := (m : Int)
    let wins := candidates m (centered n)
    (n, n) ∈ wins ∧ (n + 3, n - 1) ∈ wins ∧ (n - 3, n + 1) ∈ wins := by
  let n := (m : Int)
  have parity : n % 2 = 0 := by omega
  have center : (n, n) ∈ candidates m (centered n) := by
    refine (mem_candidates ..).mpr ⟨(mem_points ..).mpr (by omega), ?_⟩
    rintro ⟨u, v⟩ _ edge
    simp [adjacent] at edge
    have h := q_unique (u - n) (v - n)
    change Q (n - n) (n - n) < Q (u - n) (v - n)
    rw [Int.sub_self, show Q 0 0 = 0 by decide]
    omega
  have off : ∀ i j, (i = n + 3 ∧ j = n - 1) ∨ (i = n - 3 ∧ j = n + 1) →
      (i, j) ∈ candidates m (centered n) := by
    intro i j h
    refine (mem_candidates ..).mpr ⟨(mem_points ..).mpr (by omega), ?_⟩
    rintro ⟨u, v⟩ _ edge
    simp [adjacent] at edge
    change Q (i - n) (j - n) < Q (u - n) (v - n)
    have dx : u - n = i - n + 1 ∨ u - n = i - n - 1 := by omega
    have dy : v - n = j - n + 1 ∨ v - n = j - n - 1 := by omega
    have fixed : (i - n = 3 ∧ j - n = -1) ∨ (i - n = -3 ∧ j - n = 1) := by omega
    rcases dx with dx | dx <;> rcases dy with dy | dy <;>
      rcases fixed with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [dx, dy, x, y] <;> decide
  exact ⟨center, off _ _ (.inl ⟨rfl, rfl⟩), off _ _ (.inr ⟨rfl, rfl⟩)⟩

theorem numerator_vertex (m : Nat) (i j : Int) (h : (i, j) ∈ points m) :
    Vertex m (3 * i - 2 * (m : Int)) (3 * j - 2 * (m : Int)) := by
  rw [vertex_index]
  rw [mem_points] at h
  obtain ⟨hi, hi', hj, hj', parity⟩ := h
  exact ⟨i, j, hi, hi', hj, hj', parity, rfl, rfl⟩

theorem candidate_spoke (m : Nat) (f : Int → Int → Int) (i j : Int)
    (h : (i, j) ∈ candidates m fun p => f (3 * p.1 - 2 * m) (3 * p.2 - 2 * m)) :
    SpokeSeed m f (3 * i - 2 * m) (3 * j - 2 * m) := by
  obtain ⟨mem, win⟩ := (mem_candidates ..).mp h
  refine ⟨numerator_vertex m i j mem, ?_⟩
  intro a b v diag
  obtain ⟨u, w, hu, hu', hw, hw', parity, rfl, rfl⟩ := (vertex_index ..).mp v
  apply win (u, w) ((mem_points ..).mpr ⟨hu, hu', hw, hw', parity⟩)
  unfold Diag at diag
  simp [adjacent]
  left
  omega

/-- Every point (a, b)/(2md) in a candidate box obeys the quadratic lower bound. -/
theorem box_lower (k : Nat) (i j a b d : Int) (hd : 0 < d)
    (seed : (i, j) ∈ candidates (2 ^ k) (shifted (2 ^ k))) :
    let x := 3 * i - 2 * (2 : Int) ^ k
    let y := 3 * j - 2 * (2 : Int) ^ k
    (x - 3) * d ≤ a → a ≤ (x + 3) * d → (y - 3) * d ≤ b → b ≤ (y + 3) * d →
      4 * sq (2 * d) ≤ 13 * Q a b := by
  have h := candidate_spoke (2 ^ k) Q i j (by rw [Int.natCast_pow]; exact seed)
  rw [Int.natCast_pow] at h
  exact fun h₁ h₂ h₃ h₄ => all_levels k _ _ a b d hd h ⟨h₁, h₂, h₃, h₄⟩

/-- A strict candidate whose clipped box contains an attaining point with denominator 26m. -/
theorem box_attained (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ i j a b : Int, (i, j) ∈ candidates (2 ^ k) (shifted m) ∧
      (3 * i - 2 * m - 3) * 13 ≤ a ∧ a ≤ (3 * i - 2 * m + 3) * 13 ∧
      (3 * j - 2 * m - 3) * 13 ≤ b ∧ b ≤ (3 * j - 2 * m + 3) * 13 ∧
      -26 * m ≤ a ∧ a ≤ 52 * m ∧ -26 * m ≤ b ∧ b ≤ 52 * m ∧
      13 * Q a b = 4 * sq 26 := by
  obtain ⟨x, y, a, b, v, _, unique, box⟩ := sharp_mesh k
  obtain ⟨i, j, hi, hi', hj, hj', parity, rfl, rfl⟩ := (vertex_index ..).mp v
  refine ⟨i, j, a, b, (mem_candidates ..).mpr ⟨?_, ?_⟩, box⟩
  · rw [mem_points, Int.natCast_pow]
    exact ⟨hi, hi', hj, hj', parity⟩
  · rintro ⟨u, w⟩ mem edge
    have v' := numerator_vertex _ _ _ mem
    rw [Int.natCast_pow] at v'
    apply Int.lt_of_not_ge
    intro low
    have eq := unique _ _ v' low
    simp [adjacent] at edge
    omega

/-- All complete grids with m ≥ 4 and 3 ∤ m have empty strict quartic pools. -/
theorem empty_pool (m : Nat) (hm : 4 ≤ m) (hr : m % 3 ≠ 0) :
    candidates m (gridP m) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨i, j⟩ h
  exact no_fine_seed m _ _ (by omega) (by omega) (candidate_spoke m (P m) i j h)

/-- The run begins at the first local result and retains it whenever the pool is empty. -/
theorem retain {α : Type} (run : Nat → α)
    (keep : ∀ k, candidates (2 ^ (k + 2)) (gridP (2 ^ (k + 2))) = [] → run (k + 1) = run k)
    (k : Nat) : run k = run 0 := by
  apply persistent run _ k
  intro j empty
  apply keep j
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨i, l⟩ h
  have seed := candidate_spoke (2 ^ (j + 2)) (P (2 ^ (j + 2))) i l (by rw [Int.natCast_pow]; exact h)
  rw [Int.natCast_pow] at seed
  exact empty _ _ seed

end Shgo

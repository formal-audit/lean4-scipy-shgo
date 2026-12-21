module

public import Shgo

@[expose] public section

open Shgo

namespace ShgoChallenge

theorem exact_remainder (x y a b : Int) :
    Q (x + a) (y + b) = Q x y + ((grad x y).1 * a + (grad x y).2 * b) + Q a b :=
  Shgo.exact_remainder x y a b

theorem strong_convexity (x y : Int) : sq x + sq y ≤ Q x y :=
  Shgo.strong_convexity x y

theorem refinement :
    candidates 1 (centered 1) = [(1, 1)] ∧
    candidates 4 (centered 4) = [(1, 5), (4, 4), (7, 3)] :=
  Shgo.refinement

theorem refined_centers (m : Nat) (hm : 4 ≤ m) (even : m % 2 = 0) :
    let n := (m : Int)
    let wins := candidates m (centered n)
    (n, n) ∈ wins ∧ (n + 3, n - 1) ∈ wins ∧ (n - 3, n + 1) ∈ wins :=
  Shgo.refined_centers m hm even

theorem star_vertices :
    ((points 4).filter (adjacent (7, 3))) = [(6, 2), (6, 4), (8, 2), (8, 4)] :=
  Shgo.star_vertices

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
    (candidates 1 (centered 1)).length < (candidates 4 (centered 4)).length :=
  Shgo.square_refutation zero_add add_zero cancel lo hi low high pos

theorem independent_stars (n : Int) (hn : 0 < n) :
    winsSquare n 0 0 (16 * n) ∧
    winsSquare n (4 * n) (4 * n) (4 * n) ∧
    winsSquare n (12 * n) (4 * n) (4 * n) ∧
    (∀ x y, x ≤ 8 * n → ¬ sepCritical n x y) ∧
    sepCritical n (8 * n + 1) (4 * n) ∧ 8 * n + 1 < 16 * n :=
  Shgo.independent_stars n hn

theorem sep_margin (n : Int) :
    sep n (8 * n) 0 - sep n (4 * n) (4 * n) = 8 * sq n ∧
    sep n (4 * n) (4 * n) - sep n (12 * n) (4 * n) = 16 * sq n :=
  Shgo.sep_margin n

theorem one_per_diagonal (f : Int → Int) (a b : Int) (h : a < b)
    (slopes : ∀ i j, i ≤ j → f (i + 1) - f i ≤ f (j + 1) - f j)
    (left : f a < f (a + 1)) (right : f b < f (b - 1)) : False :=
  Shgo.one_per_diagonal f a b h slopes left right

theorem many_seeds (n r : Int) (hn : 2 ≤ n) (hr : 0 ≤ r) (hr' : r < sq n) :
    StrictCenter (side n) (witness r).1 (witness r).2 ∧ 1 < (witness r).1 :=
  Shgo.many_seeds n r hn hr hr'

theorem witness_injective {r s : Int} (h : witness r = witness s) : r = s :=
  Shgo.witness_injective h

theorem missed_region (n u v : Int) (hn : 0 < n) (h : 0 ≤ u ∧ u ≤ n ∧ 0 ≤ v ∧ v ≤ n) :
    (cornerWins n u v ∧ (n < 2 * u ∨ n < 2 * v)) ↔
    (n < 2 * u ∧ 4 * u - 2 * n < 6 * v ∧ 28 * v < 5 * n + 8 * u) :=
  Shgo.missed_region n u v hn h

theorem same_sign_safe (n u v : Int) (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : Q u v < Q (u - n) v) (hy : Q u v < Q u (v - n)) :
    2 * u < n ∧ 2 * v < n :=
  Shgo.same_sign_safe n u v hn hu hv hx hy

theorem trap_area : 84 * twiceArea trap = 19 * sq 84 :=
  Shgo.trap_area

theorem simplify_center (n x y : Int) (hn : 0 < n) :
    centerRegion n x y ↔ -n ≤ 2 * x ∧ 2 * x ≤ n ∧
      -5 * n < 8 * x + 28 * y ∧ 8 * x + 28 * y < 5 * n :=
  Shgo.simplify_center n x y hn

theorem simplify_grid (n x y : Int) :
    gridRegion n x y ↔ -n ≤ 2 * x ∧ 2 * x ≤ n ∧
      -5 * n < 8 * x + 28 * y ∧ 8 * x + 28 * y < 5 * n ∧
      -2 * n < 4 * x + 6 * y ∧ 4 * x + 6 * y < 2 * n :=
  Shgo.simplify_grid n x y

theorem later_areas :
    14 * twiceArea centerPoly = 10 * sq 224 ∧
    896 * twiceArea gridPoly = 634 * sq 224 ∧
    128 * (2 * sq 224 - twiceArea centerPoly - twiceArea gridPoly) = 74 * sq 224 :=
  Shgo.later_areas

theorem necessary_strip (k n x y : Int) (hn : 0 < n)
    (p : 4 * tilted k x y < tilted k (2 * x + n) (2 * y - n))
    (q : 4 * tilted k x y < tilted k (2 * x - n) (2 * y + n)) :
    -n < 2 * (k * x + (k + 2) * y) ∧ 2 * (k * x + (k + 2) * y) < n :=
  Shgo.necessary_strip k n x y hn p q

theorem best_of_four (l c n x y : Int) (hn : 0 < n) (hc : -l < c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) :
    pair l c (x - 2 * n) y ≤ pair l c x (y - 2 * n) ∧
    pair l c x y ≤ pair l c (x - 2 * n) (y - 2 * n) ∧
    (pair l c (x - 2 * n) y < pair l c x y ↔ l * (n - x) < c * y) :=
  Shgo.best_of_four l c n x y hn hc h

theorem product_choice (xs : List Costs) :
    total (fun t => min t.rounded t.alt) xs ≤ total Costs.rounded xs ∧
    (total (fun t => min t.rounded t.alt) xs < total Costs.rounded xs ↔
       ∃ t ∈ xs, t.alt < t.rounded) :=
  Shgo.product_choice xs

theorem exact_block_lower (l c u a b : Int) (hc : 0 ≤ c ∧ c < l)
    (hu : 0 ≤ u) (miss : u ≤ a ∨ u ≤ -a ∨ u ≤ b ∨ u ≤ -b) :
    (sq l - sq c) * sq u ≤ l * pair l c a b :=
  Shgo.exact_block_lower l c u a b hc hu miss

theorem exact_block_attained (l c n x y : Int) (hc : 0 ≤ c ∧ c < l)
    (h : 0 ≤ y ∧ y ≤ x ∧ x ≤ n) (active : l * (n - x) < c * y) :
    l * x + l * (n - x) = l * n ∧
    0 ≤ l * y - c * (n - x) ∧ l * y - c * (n - x) ≤ l * n ∧
    l * pair l c (l * (n - x)) (-(c * (n - x))) =
      (sq l - sq c) * sq (l * (n - x)) :=
  Shgo.exact_block_attained l c n x y hc h active

theorem default_seed : candidates 1 (shifted 1) = [(2, 0)] :=
  Shgo.default_seed

theorem artificial_bounds :
    ((points 1).filter (adjacent (2, 0))) = [(0, 0), (1, 1), (2, 2)] :=
  Shgo.artificial_bounds

theorem downhill (k : Int) (hk : 0 < k) :
    0 < (grad (13 * k) (-6 * k)).1 ∧ (grad (13 * k) (-6 * k)).2 = 0 :=
  Shgo.downhill k hk

theorem box_lower (k : Nat) (i j a b d : Int) (hd : 0 < d)
    (seed : (i, j) ∈ candidates (2 ^ k) (shifted (2 ^ k))) :
    let x := 3 * i - 2 * (2 : Int) ^ k
    let y := 3 * j - 2 * (2 : Int) ^ k
    (x - 3) * d ≤ a → a ≤ (x + 3) * d → (y - 3) * d ≤ b → b ≤ (y + 3) * d →
      4 * sq (2 * d) ≤ 13 * Q a b :=
  Shgo.box_lower k i j a b d hd seed

theorem box_attained (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ i j a b : Int, (i, j) ∈ candidates (2 ^ k) (shifted m) ∧
      (3 * i - 2 * m - 3) * 13 ≤ a ∧ a ≤ (3 * i - 2 * m + 3) * 13 ∧
      (3 * j - 2 * m - 3) * 13 ≤ b ∧ b ≤ (3 * j - 2 * m + 3) * 13 ∧
      -26 * m ≤ a ∧ a ≤ 52 * m ∧ -26 * m ≤ b ∧ b ≤ 52 * m ∧
      13 * Q a b = 4 * sq 26 :=
  Shgo.box_attained k

theorem quartic_expansion (m x y : Int) :
    P m x y = 512 * sq (2 * m) * smallQ x y + sq (sq (x + 5 * y)) :=
  Shgo.quartic_expansion m x y

theorem initial_levels :
    candidates 1 (gridP 1) = [] ∧ candidates 2 (gridP 2) = [(3, 1)] ∧
    ((points 2).filter (adjacent (3, 1))) = [(2, 0), (2, 2), (4, 0), (4, 2)] :=
  Shgo.initial_levels

theorem empty_pool (m : Nat) (hm : 4 ≤ m) (hr : m % 3 ≠ 0) :
    candidates m (gridP m) = [] :=
  Shgo.empty_pool m hm hr

theorem full_barrier (n x y : Int) (hn : 0 < n) (hx : n ≤ 2 * x) :
    31 * 512 * sq (sq n) ≤
    112 * (512 * sq n * smallQ x y + sq (sq (x + 5 * y))) :=
  Shgo.full_barrier n x y hn hx

theorem retain {α : Type} (run : Nat → α)
    (keep : ∀ k, candidates (2 ^ (k + 2)) (gridP (2 ^ (k + 2))) = [] → run (k + 1) = run k)
    (k : Nat) : run k = run 0 :=
  Shgo.retain run keep k

theorem vanishing_samples (k : Nat) :
    let m := (2 : Int) ^ k
    ∃ x y a b, Vertex m x y ∧ Vertex m a b ∧ Diag x y a b ∧
      P m x y = P m a b ∧ P m x y = 40960 * sq m + 1296 ∧
      P m x y ≤ 6 * 8192 * sq m :=
  Shgo.vanishing_samples k

end ShgoChallenge

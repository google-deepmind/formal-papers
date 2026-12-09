module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import PaperLib.Combinatorics.PlanarDistance.Circle

/-!
# Single-Distance Pair Bounds over Arbitrary Fields

For a field `F` with `ringChar F ≠ 2`, a nonzero quadratic distance `t : F` and a finite point set
`E ⊆ F × F`, the number of ordered pairs of points of `E` at quadratic distance `t` is at most
`2 * |E| ^ (3 / 2)`. This is the Erdős unit-distance argument: two distinct circles of the same
nonzero radius meet in at most two points, so the distance-`t` graph contains no `K_{2,3}`, and a
Cauchy–Schwarz double count gives the bound. No finiteness of `F` is assumed.

This is the bound `|S_r| ≪ |A| ^ (3 / 2)` used in the arbitrary-field part of
Murphy–Petridis–Pham–Rudnev–Stevens, *On the pinned distances problem in positive
characteristic*, J. Lond. Math. Soc. **105** (2022), 469–499.

## Main declarations

- `PlanarDistance.planarDistCount_self_sq_le`: the natural-number inequality
  `S ^ 2 ≤ 2 * |E| ^ 3 + |E| * S` for `S = planarDistCount t E E`.
- `PlanarDistance.planarDistCount_self_le_two_mul_rpow`: `S ≤ 2 * |E| ^ (3 / 2)`.
-/

@[expose] public section

namespace PlanarDistance

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- The points of `E` at quadratic distance `t` from `a`. -/
private abbrev distNbhd (t : F) (E : Finset (F × F)) (a : F × F) : Finset (F × F) :=
  E.filter (fun b ↦ planarNormSq (a - b) = t)

private lemma planarDistCount_self_eq_sum (t : F) (E : Finset (F × F)) :
    planarDistCount t E E = ∑ a ∈ E, (distNbhd t E a).card := by
  rw [planarDistCount_def, planarDistPairs_def, card_filter, sum_product]
  exact sum_congr rfl fun a _ ↦ (card_filter _ _).symm

/-- For two distinct points `b ≠ b'`, at most two points of `E` are at quadratic distance `t` from
both, because two distinct circles of radius `t ≠ 0` meet in at most two points. -/
private lemma card_common_nbhd_le_two (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (F × F)) {b b' : F × F} (hb : b ≠ b') :
    (E.filter (fun a ↦ planarNormSq (a - b) = t ∧ planarNormSq (a - b') = t)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp h
  simp only [mem_filter] at hx hy hz
  rcases eq_or_eq_or_eq_of_mem_planarCircleAt hF ht hb hx.2.1 hx.2.2 hy.2.1 hy.2.2 hz.2.1
    hz.2.2 with h | h | h
  exacts [hxy h, hxz h, hyz h]

/-- Double count of "cherries": the ordered pairs of distinct neighbours, summed over all centres,
number at most `2 * |E.offDiag|`. -/
private lemma sum_card_offDiag_distNbhd_le (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (F × F)) :
    ∑ a ∈ E, ((distNbhd t E a).offDiag).card ≤ 2 * E.offDiag.card := by
  let r : F × F → (F × F) × (F × F) → Prop := fun a q ↦
    planarNormSq (a - q.1) = t ∧ planarNormSq (a - q.2) = t
  have habove : ∀ a ∈ E, E.offDiag.bipartiteAbove r a = (distNbhd t E a).offDiag := by
    intro a _
    ext q
    simp only [mem_bipartiteAbove, mem_offDiag, mem_filter, r]
    tauto
  have hbelow : ∀ q ∈ E.offDiag, (E.bipartiteBelow r q).card ≤ 2 := by
    intro q hq
    exact card_common_nbhd_le_two hF ht E (mem_offDiag.mp hq).2.2
  calc ∑ a ∈ E, ((distNbhd t E a).offDiag).card
      = ∑ a ∈ E, (E.offDiag.bipartiteAbove r a).card :=
        (sum_congr rfl fun a ha ↦ by rw [habove a ha]).symm
    _ = ∑ q ∈ E.offDiag, (E.bipartiteBelow r q).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _q ∈ E.offDiag, 2 := sum_le_sum hbelow
    _ = 2 * E.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Single-distance count, quadratic form.** For `t ≠ 0` and `ringChar F ≠ 2`, the number
`S = planarDistCount t E E` of ordered pairs of points of `E` at quadratic distance `t` satisfies
`S ^ 2 ≤ 2 * |E| ^ 3 + |E| * S`. -/
theorem planarDistCount_self_sq_le (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (F × F)) :
    planarDistCount t E E ^ 2 ≤ 2 * E.card ^ 3 + E.card * planarDistCount t E E := by
  set d : F × F → ℕ := fun a ↦ (distNbhd t E a).card with hd
  have hS : planarDistCount t E E = ∑ a ∈ E, d a := planarDistCount_self_eq_sum t E
  have hsq : ∀ a, d a ^ 2 = ((distNbhd t E a).offDiag).card + d a := by
    intro a
    rw [offDiag_card, sq]
    have : d a ≤ d a * d a := Nat.le_mul_self _
    simp only [hd] at this ⊢
    omega
  have hcherry := sum_card_offDiag_distNbhd_le hF ht E
  have hoff : E.offDiag.card ≤ E.card ^ 2 := by
    rw [offDiag_card, sq]; exact Nat.sub_le _ _
  calc planarDistCount t E E ^ 2 = (∑ a ∈ E, d a) ^ 2 := by rw [hS]
    _ ≤ E.card * ∑ a ∈ E, d a ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = E.card * (∑ a ∈ E, ((distNbhd t E a).offDiag).card + ∑ a ∈ E, d a) := by
        rw [← sum_add_distrib]; exact congrArg _ (sum_congr rfl fun a _ ↦ hsq a)
    _ ≤ E.card * (2 * E.card ^ 2 + ∑ a ∈ E, d a) := by gcongr; omega
    _ = 2 * E.card ^ 3 + E.card * planarDistCount t E E := by rw [hS]; ring

/-- **Erdős single-distance bound over arbitrary fields.** For `t ≠ 0` and `ringChar F ≠ 2`, the
number of ordered pairs of points of a finite set `E ⊆ F × F` at quadratic distance `t` is at most
`2 * |E| ^ (3 / 2)`. -/
theorem planarDistCount_self_le_two_mul_rpow (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    (E : Finset (F × F)) :
    (planarDistCount t E E : ℝ) ≤ 2 * (E.card : ℝ) ^ (3 / 2 : ℝ) := by
  have hkey : (planarDistCount t E E : ℝ) ^ 2 ≤
      2 * (E.card : ℝ) ^ 3 + (E.card : ℝ) * planarDistCount t E E := by
    exact_mod_cast planarDistCount_self_sq_le hF ht E
  set S : ℝ := (planarDistCount t E E : ℝ)
  set n : ℝ := (E.card : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hn0 with hn | hn
  · -- `E = ∅`: then `S = 0`.
    have : S ^ 2 ≤ 0 := by rw [← hn] at hkey; simpa using hkey
    have hS : S = 0 := by nlinarith
    rw [hS]; positivity
  set m : ℝ := n ^ (3 / 2 : ℝ)
  have hm0 : 0 ≤ m := by positivity
  have hm2 : m ^ 2 = n ^ 3 := by
    rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hn0]; norm_num
  -- `n ≤ m` because `1 ≤ n` (as `0 < n` is a natural-number cast).
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (E.card : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
        intro h; simp [n, h] at hn)
    exact this
  have hnm : n ≤ m := by
    calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  by_contra hlt
  push Not at hlt
  -- From `S > 2m` and `m ≥ n`: `S ^ 2 - n S = S (S - n) > 2m (2m - n) ≥ 2 m ^ 2 = 2 n ^ 3`.
  have h1 : 2 * m * (2 * m - n) ≥ 2 * m ^ 2 := by nlinarith
  have h2 : S * (S - n) > 2 * m * (2 * m - n) := by
    have hpos : 0 < 2 * m - n := by nlinarith
    nlinarith
  nlinarith [hm2]

end PlanarDistance

module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.SmoothNumbers.Basic
import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.NumberTheory.SmoothNumbers.MaxPrimeFac
import TauCeti.NumberTheory.SmoothNumbers.Rankin

/-!
# Fractional Word Powers and the Adamczewski–Bugeaud Stammering Transcendence Criterion

This module develops real-exponent fractional powers `List.fractionalPower` of finite words,
greedy base-$b$ expansions `Real.greedyDigit` of real numbers, and the Adamczewski–Bugeaud
stammering transcendence criterion (Adamczewski and Bugeaud, *Ann. of Math.* 165, 2007), proved in
standard Lean axioms from the $S$-adic Schmidt Subspace Theorem
(`NumberField.schmidt_subspace_theorem`). It also establishes eventual periodicity and bounded
subword complexity of rational base-$b$ expansions, deduces unconditional transcendence of
non-eventually-periodic stammering base-$b$ expansions, and provides concrete witnesses showing
that the rational branch is inhabited and that both hypotheses $|v_n| \to \infty$ and $t > 1$ are
sharp.

## Main declarations

- **Fractional word powers**: `List.fractionalPower`, `List.fractionalPower_def`,
  `List.fractionalPower_of_pos`, `List.fractionalPower_nil`, `List.fractionalPower_of_nonpos`,
  `List.length_fractionalPower`, `List.getElem_fractionalPower`, `List.fractionalPower_map`,
  `List.fractionalPower_one`, `List.fractionalPower_natCast`, `List.fractionalPower_two`.
- **Base-$b$ series and greedy digits**: `Real.summable_intCast_div_pow_of_abs_le`,
  `Real.greedyRem`, `Real.greedyDigit`, `Real.hasSum_greedyDigit_div_pow_succ`,
  `Real.tsum_greedyDigit_div_pow_succ`.
- **Adamczewski–Bugeaud stammering criterion**:
  `Real.exists_rat_or_transcendental_tsum_of_stammering`,
  `Real.exists_rat_or_transcendental_tsum_one_le_of_stammering`.
- **Periodicity, subword complexity, and transcendence corollaries**:
  `InfiniteWord.IsEventuallyPeriodicOneSided.exists_oneSidedComplexity_le`,
  `InfiniteWord.isEventuallyPeriodicOneSided_of_tsum_div_pow_eq_rat`,
  `InfiniteWord.exists_oneSidedComplexity_le_of_tsum_div_pow_eq_rat`,
  `Real.transcendental_tsum_of_stammering_of_not_isEventuallyPeriodic`,
  `Real.transcendental_tsum_of_stammering_of_unbounded_complexity`.
- **Base cases and sharpness counterexamples**:
  `Real.stammering_rat_witness_const_one`,
  `Real.not_rat_or_transcendental_stammering_const_length`,
  `Real.not_rat_or_transcendental_stammering_exp_one`.

## References

* Jeffrey Shallit, *Brik's sequence: a strange recursion*, arXiv:2605.07542 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open AbsoluteValue Filter Finset Height IsDedekindDomain Module NumberField
open scoped IntermediateField NumberField

/-! ### 1. Fractional Powers of Finite Words -/

namespace List

section FractionalPower

variable {α β : Type*}

/-- For a finite word `v : List α` and a real exponent `t : ℝ`, `v.fractionalPower t` is the
prefix of length `⌈t * v.length⌉₊` of the periodic repetition of `v` when `v ≠ []` and `0 < t`,
and `[]` otherwise. -/
noncomputable def fractionalPower (v : List α) (t : ℝ) : List α := by
  classical
  exact if h : v ≠ [] ∧ 0 < t then
    List.ofFn fun i : Fin ⌈t * (v.length : ℝ)⌉₊ ↦
      v[(i : ℕ) % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil h.1))
  else []

/-- Definitional unfolding of `List.fractionalPower`. -/
theorem fractionalPower_def (v : List α) (t : ℝ) :
    v.fractionalPower t = by
      classical
      exact if h : v ≠ [] ∧ 0 < t then
        List.ofFn fun i : Fin ⌈t * (v.length : ℝ)⌉₊ ↦
          v[(i : ℕ) % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil h.1))
      else [] := by
  rw [fractionalPower]

/-- Explicit `List.ofFn` representation of `v.fractionalPower t` when `v ≠ []` and `0 < t`. -/
theorem fractionalPower_of_pos {v : List α} (hv : v ≠ []) {t : ℝ} (ht : 0 < t) :
    v.fractionalPower t = List.ofFn fun i : Fin ⌈t * (v.length : ℝ)⌉₊ ↦
      v[(i : ℕ) % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hv)) := by
  classical
  rw [fractionalPower_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hv, ht⟩ h

/-- Any real fractional power of the empty word `[]` is `[]`. -/
@[simp, grind =] theorem fractionalPower_nil (t : ℝ) : ([] : List α).fractionalPower t = [] := by
  classical
  rw [fractionalPower_def]
  split_ifs with h
  · exact absurd rfl h.1
  · rfl

/-- For nonpositive exponent `t ≤ 0`, `v.fractionalPower t` is the empty word `[]`. -/
theorem fractionalPower_of_nonpos (v : List α) {t : ℝ} (ht : t ≤ 0) :
    v.fractionalPower t = [] := by
  classical
  rw [fractionalPower_def]
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- The length of `v.fractionalPower t` is `⌈t * v.length⌉₊` (zero when `v = []` or `t ≤ 0`). -/
@[simp, grind =] theorem length_fractionalPower (v : List α) (t : ℝ) :
    (v.fractionalPower t).length = ⌈t * (v.length : ℝ)⌉₊ := by
  classical
  rw [fractionalPower_def]
  split_ifs with h
  · exact List.length_ofFn
  · rw [not_and_or, not_ne_iff, not_lt] at h
    rcases h with rfl | ht
    · simp
    · simp [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg _))]

/-- The `i`-th element of `v.fractionalPower t` is `v[i % v.length]`. -/
@[simp, grind =] theorem getElem_fractionalPower (v : List α) (t : ℝ) (i : ℕ)
    (hi : i < (v.fractionalPower t).length) :
    (v.fractionalPower t)[i] = v[i % v.length]'(by
      have hv : v ≠ [] := by rintro rfl; simp at hi
      exact Nat.mod_lt _ (List.length_pos_of_ne_nil hv)) := by
  have hv : v ≠ [] := by rintro rfl; simp at hi
  have ht : 0 < t := by by_contra! hle; simp [fractionalPower_of_nonpos v hle] at hi
  simp only [fractionalPower_of_pos hv ht, List.getElem_ofFn]

/-- Letterwise mapping commutes with `List.fractionalPower`. -/
@[simp, grind =] theorem fractionalPower_map (f : α → β) (v : List α) (t : ℝ) :
    (v.map f).fractionalPower t = (v.fractionalPower t).map f := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_fractionalPower, List.getElem_map, List.getElem_map, getElem_fractionalPower]
  simp

/-- The fractional power of exponent `1` of any word `v` is `v`. -/
@[simp, grind =] theorem fractionalPower_one (v : List α) : v.fractionalPower 1 = v := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_fractionalPower]
  simp [Nat.mod_eq_of_lt hi₂]

private lemma length_flatten_replicate (v : List α) (k : ℕ) :
    (List.replicate k v).flatten.length = k * v.length := by
  simp [List.length_flatten]

private lemma getElem_flatten_replicate (v : List α) (k i : ℕ)
    (hi : i < (List.replicate k v).flatten.length) :
    (List.replicate k v).flatten[i] = v[i % v.length]'(by
      have hv : v ≠ [] := by rintro rfl; simp at hi
      exact Nat.mod_lt _ (List.length_pos_of_ne_nil hv)) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.getElem_append]
    split_ifs with hlt
    · simp [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      have hi' : i - v.length < (List.replicate k v).flatten.length := by
        rw [length_flatten_replicate] at hi ⊢
        have : (k + 1) * v.length = k * v.length + v.length := Nat.succ_mul k v.length; omega
      rw [ih (i - v.length) hi']
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlt
      simp [Nat.add_mod_left]

/-- For every integer exponent `k ≥ 1`, `v.fractionalPower (k : ℝ)` is the concatenation of `k`
copies of `v`. -/
theorem fractionalPower_natCast (v : List α) {k : ℕ} (hk : 1 ≤ k) :
    v.fractionalPower (k : ℝ) = (List.replicate k v).flatten := by
  rcases eq_or_ne v [] with rfl | hv
  · simp
  · rw [fractionalPower_of_pos hv (Nat.cast_pos.mpr (by omega))]
    refine List.ext_getElem (by rw [List.length_ofFn, length_flatten_replicate, ← Nat.cast_mul,
      Nat.ceil_natCast]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, getElem_flatten_replicate]

/-- The fractional square `v.fractionalPower 2` of any finite word `v` equals `v ++ v`. -/
@[simp, grind =] theorem fractionalPower_two (v : List α) : v.fractionalPower 2 = v ++ v := by
  simpa [List.replicate_succ] using fractionalPower_natCast v (k := 2) (by decide)

end FractionalPower

end List

/-! ### 2. Bounded Base-`b` Series and Greedy Base-`b` Expansions -/

namespace Real

/-- A series `∑' k, (a k : ℝ) / b ^ (k + 1)` with `b ≥ 2` and bounded integer numerators `a k` is
summable. -/
theorem summable_intCast_div_pow_of_abs_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ}
    (ha : ∃ M : ℕ, ∀ k : ℕ, |a k| ≤ (M : ℤ)) :
    Summable (fun k : ℕ ↦ (a k : ℝ) / (b : ℝ) ^ (k + 1)) := by
  obtain ⟨M, hM⟩ := ha
  have hb_pos : (0 : ℝ) < b := by positivity
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left ((M : ℝ) / b)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hb_pos _), pow_succ', div_mul_eq_div_div,
    div_eq_mul_inv _ ((b : ℝ) ^ k), inv_pow]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hM k) hb_pos.le) (by positivity)

section SeriesTailHelpers

private def partialDigitInt (b : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => (b : ℤ) * partialDigitInt b a m + a m

private lemma abs_partialDigitInt_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    |(partialDigitInt b a m : ℝ)| ≤ (M : ℝ) * ((b : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp [partialDigitInt]
  | succ m ih =>
    have hb_ge : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hb
    have ham : |(a m : ℝ)| ≤ M := by exact_mod_cast hM m
    simp only [partialDigitInt, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    calc |(b : ℝ) * (partialDigitInt b a m : ℝ) + (a m : ℝ)|
      _ ≤ |(b : ℝ) * (partialDigitInt b a m : ℝ)| + |(a m : ℝ)| := abs_add_le _ _
      _ = (b : ℝ) * |(partialDigitInt b a m : ℝ)| + |(a m : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (b : ℝ) * ((M : ℝ) * ((b : ℝ) ^ m - 1)) + (M : ℝ) := by gcongr
      _ = (M : ℝ) * ((b : ℝ) ^ (m + 1) - (b : ℝ) + 1) := by ring
      _ ≤ (M : ℝ) * ((b : ℝ) ^ (m + 1) - 1) := by gcongr; linarith

private noncomputable def tailTsum (b : ℕ) (a : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)

private lemma tailTsum_zero (b : ℕ) (a : ℕ → ℤ) :
    tailTsum b a 0 = ∑' k : ℕ, (a k : ℝ) / (b : ℝ) ^ (k + 1) := by simp [tailTsum]

private lemma summable_tail {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    Summable (fun k : ℕ ↦ (a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)) :=
  summable_intCast_div_pow_of_abs_le hb ⟨M, fun k ↦ hM (m + k)⟩

private lemma abs_tailTsum_le_div {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    |tailTsum b a m| ≤ (M : ℝ) / ((b : ℝ) - 1) := by
  have hb_ge : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ ((M : ℝ) / b) * ((b : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  have hnorm_le (k : ℕ) : ‖(a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)‖ ≤
      ((M : ℝ) / b) * ((b : ℝ)⁻¹) ^ k := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hb_pos _), pow_succ', div_mul_eq_div_div,
      div_eq_mul_inv _ ((b : ℝ) ^ k), inv_pow]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hM (m + k)) hb_pos.le) (by positivity)
  calc |tailTsum b a m|
    _ = ‖∑' k : ℕ, (a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_tail hb hM m).norm
    _ ≤ ∑' k : ℕ, ((M : ℝ) / b) * ((b : ℝ)⁻¹) ^ k :=
        (summable_tail hb hM m).norm.tsum_le_tsum hnorm_le hgeom
    _ = ((M : ℝ) / b) * (1 - (b : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
    _ = (M : ℝ) / ((b : ℝ) - 1) := by field_simp [hb_pos.ne']

private lemma abs_tailTsum_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    |tailTsum b a m| ≤ (M : ℝ) :=
  (abs_tailTsum_le_div hb hM m).trans
    (div_le_self (Nat.cast_nonneg M) (by have : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hb; linarith))

private lemma tailTsum_step {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    (b : ℝ) * tailTsum b a m = (a m : ℝ) + tailTsum b a (m + 1) := by
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hsum := (summable_tail hb hM m).tsum_eq_zero_add
  simp only [Nat.add_zero, zero_add, pow_one] at hsum
  have hshift : (∑' k : ℕ, (a (m + (k + 1)) : ℝ) / (b : ℝ) ^ (k + 1 + 1)) =
      (b : ℝ)⁻¹ * tailTsum b a (m + 1) := by
    rw [tailTsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show m + (k + 1) = m + 1 + k by omega, pow_succ' (b : ℝ) (k + 1)]; ring
  change (b : ℝ) * (∑' k : ℕ, (a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)) = _
  rw [hsum, hshift, mul_add, mul_div_cancel₀ _ hb_ne, ← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul]

private lemma pow_mul_tsum_sub_partialDigitInt {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m : ℕ) :
    (b : ℝ) ^ m * tailTsum b a 0 - (partialDigitInt b a m : ℝ) = tailTsum b a m := by
  induction m with
  | zero => simp [partialDigitInt]
  | succ m ih =>
    simp only [partialDigitInt, Int.cast_add, Int.cast_mul, Int.cast_natCast, pow_succ']
    linear_combination (b : ℝ) * ih + tailTsum_step hb hM m

private lemma tailTsum_split {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) (m d : ℕ) :
    tailTsum b a m = (∑ k ∈ Finset.range d, (a (m + k) : ℝ) / (b : ℝ) ^ (k + 1)) +
      ((b : ℝ) ^ d)⁻¹ * tailTsum b a (m + d) := by
  refine ((summable_tail hb hM m).sum_add_tsum_nat_add d).symm.trans ?_
  congr 1
  rw [tailTsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [show m + (k + d) = m + d + k by omega, show k + d + 1 = d + (k + 1) by omega, pow_add]; ring

private lemma abs_stammer_linear_form_le {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) {t : ℝ} (ht : 1 < t) {u v : List ℤ}
    (hv : 1 ≤ v.length)
    (hpref : u ++ v.fractionalPower t <+:
      List.infPrefix a (u.length + (v.fractionalPower t).length)) :
    |((b : ℝ) ^ (u.length + v.length) - (b : ℝ) ^ u.length) * tailTsum b a 0 -
        ((partialDigitInt b a (u.length + v.length) - partialDigitInt b a u.length : ℤ) : ℝ)| ≤
      2 * (M : ℝ) * (b : ℝ) ^ (-(t - 1) * (v.length : ℝ)) := by
  set r := u.length; set s := v.length; set L := (v.fractionalPower t).length
  have hL_eq : L = ⌈t * (s : ℝ)⌉₊ := List.length_fractionalPower v t
  have hs_le_L : s ≤ L := by
    exact_mod_cast (calc (s : ℝ) = 1 * (s : ℝ) := (one_mul _).symm
      _ ≤ t * (s : ℝ) := mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg s)
      _ ≤ ⌈t * (s : ℝ)⌉₊ := Nat.le_ceil _
      _ = (L : ℝ) := by rw [hL_eq])
  set d := L - s
  have heq_list : u ++ v.fractionalPower t = List.infPrefix a (r + L) :=
    hpref.eq_of_length (by simp [r, L])
  have ha_per (k : ℕ) (hk : k < d) : a (r + s + k) = a (r + k) := by
    have hget (j : ℕ) (hj : j < L) : a (r + j) = v[j % v.length]'(Nat.mod_lt _ (by omega)) := by
      have h1 := congrArg (fun l ↦ l[r + j]?) heq_list
      have hlen1 : r + j < (u ++ v.fractionalPower t).length := by rw [List.length_append]; omega
      have hlen2 : r + j < (List.infPrefix a (r + L)).length := by rw [List.length_infPrefix]; omega
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        List.getElem_infPrefix, List.getElem_append_right (by omega)] at h1
      have h1' := Option.some.inj h1
      rw [List.getElem_fractionalPower v t (r + j - u.length) (by omega)] at h1'
      have hsub : r + j - u.length = j := Nat.add_sub_cancel_left r j
      simpa only [hsub] using h1'.symm
    have hmod : (s + k) % v.length = k % v.length := Nat.add_mod_left v.length k
    rw [show r + s + k = r + (s + k) by omega, hget (s + k) (by omega), hget k (by omega)]
    simp only [hmod]
  have hdiff : ((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * tailTsum b a 0 -
      ((partialDigitInt b a (r + s) - partialDigitInt b a r : ℤ) : ℝ) =
      ((b : ℝ) ^ d)⁻¹ * (tailTsum b a (r + s + d) - tailTsum b a (r + d)) := by
    have h1 : ((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * tailTsum b a 0 -
        ((partialDigitInt b a (r + s) - partialDigitInt b a r : ℤ) : ℝ) =
        tailTsum b a (r + s) - tailTsum b a r := by
      rw [Int.cast_sub]
      linear_combination pow_mul_tsum_sub_partialDigitInt hb hM (r + s) -
        pow_mul_tsum_sub_partialDigitInt hb hM r
    have hsum_eq : (∑ k ∈ Finset.range d, (a (r + s + k) : ℝ) / (b : ℝ) ^ (k + 1)) =
        ∑ k ∈ Finset.range d, (a (r + k) : ℝ) / (b : ℝ) ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [ha_per k (Finset.mem_range.mp hk)]
    rw [h1, tailTsum_split hb hM (r + s) d, tailTsum_split hb hM r d, hsum_eq]; ring
  have hd_ge : (t - 1) * (s : ℝ) ≤ (d : ℝ) := by
    have hceil : t * (s : ℝ) ≤ (L : ℝ) := hL_eq ▸ Nat.le_ceil _
    have hcast : (d : ℝ) = (L : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_L
    linarith
  have hpow_le : ((b : ℝ) ^ d)⁻¹ ≤ (b : ℝ) ^ (-(t - 1) * (s : ℝ)) := by
    rw [← Real.rpow_natCast (b : ℝ) d, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b)) (by linarith)
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc ((b : ℝ) ^ d)⁻¹ * |tailTsum b a (r + s + d) - tailTsum b a (r + d)|
    _ ≤ ((b : ℝ) ^ d)⁻¹ * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans ((add_le_add (abs_tailTsum_le hb hM _)
          (abs_tailTsum_le hb hM _)).trans_eq (by ring))) (by positivity)
    _ = 2 * (M : ℝ) * ((b : ℝ) ^ d)⁻¹ := by ring
    _ ≤ 2 * (M : ℝ) * (b : ℝ) ^ (-(t - 1) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

end SeriesTailHelpers

section GreedyExpansion

/-- Remainder sequence of the greedy base-`b` expansion of `x : ℝ`, defined recursively by
`greedyRem b x 0 = x` and `greedyRem b x (k + 1) = Int.fract ((b : ℝ) * greedyRem b x k)`. -/
noncomputable def greedyRem (b : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => Int.fract ((b : ℝ) * greedyRem b x k)

/-- Initial value `greedyRem b x 0 = x`. -/
@[simp, grind =] theorem greedyRem_zero (b : ℕ) (x : ℝ) : greedyRem b x 0 = x := by
  rw [greedyRem]

/-- One-step recurrence `greedyRem b x (k + 1) = Int.fract (b * greedyRem b x k)`. -/
@[simp, grind =] theorem greedyRem_succ (b : ℕ) (x : ℝ) (k : ℕ) :
    greedyRem b x (k + 1) = Int.fract ((b : ℝ) * greedyRem b x k) := by
  rw [greedyRem]

/-- The `k`-th greedy base-`b` digit `⌊b * greedyRem b x k⌋ : ℤ` of `x : ℝ`. -/
noncomputable def greedyDigit (b : ℕ) (x : ℝ) (k : ℕ) : ℤ :=
  ⌊(b : ℝ) * greedyRem b x k⌋

/-- Definitional unfolding of `Real.greedyDigit`. -/
theorem greedyDigit_def (b : ℕ) (x : ℝ) (k : ℕ) :
    greedyDigit b x k = ⌊(b : ℝ) * greedyRem b x k⌋ := by
  rw [greedyDigit]

/-- Initial greedy base-`b` digit `greedyDigit b x 0 = ⌊b * x⌋`. -/
@[simp, grind =] theorem greedyDigit_zero (b : ℕ) (x : ℝ) :
    greedyDigit b x 0 = ⌊(b : ℝ) * x⌋ := by
  rw [greedyDigit_def, greedyRem_zero]

/-- For `x ∈ [0, 1)`, every greedy base-`b` remainder `greedyRem b x k` lies in `[0, 1)`. -/
theorem greedyRem_mem_Ico (b : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    greedyRem b x k ∈ Set.Ico (0 : ℝ) 1 := by
  cases k with
  | zero => simpa using hx
  | succ k => simp only [greedyRem_succ]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- For `x ∈ [0, 1)` and `b ≥ 1`, every greedy base-`b` digit satisfies
`0 ≤ greedyDigit b x k ∧ greedyDigit b x k < b`. -/
theorem greedyDigit_bounds {b : ℕ} (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    0 ≤ greedyDigit b x k ∧ greedyDigit b x k < (b : ℤ) := by
  obtain ⟨hr0, hr1⟩ := greedyRem_mem_Ico b hx k
  rw [greedyDigit_def]
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg b) hr0), Int.floor_lt.mpr ?_⟩
  simpa using mul_lt_mul_of_pos_left hr1 (by positivity : (0 : ℝ) < b)

/-- Every greedy binary digit of `x ∈ [0, 1)` equals `0` or `1`. -/
theorem greedyDigit_two_eq_zero_or_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    greedyDigit 2 x k = 0 ∨ greedyDigit 2 x k = 1 := by
  obtain ⟨h0, h2⟩ := greedyDigit_bounds (by decide : 1 ≤ 2) hx k
  omega

/-- For every integer base `b ≥ 2` and every real number `x : ℝ`, the greedy base-`b` series
`∑_{k=0}^∞ greedyDigit b x k / b ^ (k + 1)` converges unconditionally to `x`. -/
theorem hasSum_greedyDigit_div_pow_succ {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (greedyDigit b x k : ℝ) / (b : ℝ) ^ (k + 1)) x := by
  have hb_pos : (0 : ℝ) < b := by positivity
  have hbdd : ∃ M : ℕ, ∀ k : ℕ, |greedyDigit b x k| ≤ (M : ℤ) := by
    refine ⟨(greedyDigit b x 0).natAbs + b, fun k ↦ ?_⟩
    cases k with
    | zero => rw [Int.abs_eq_natAbs]; omega
    | succ k =>
      rw [greedyDigit_def, greedyRem_succ]
      have h0 : 0 ≤ ⌊(b : ℝ) * Int.fract ((b : ℝ) * greedyRem b x k)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hb_pos.le (Int.fract_nonneg _))
      have hlt : ⌊(b : ℝ) * Int.fract ((b : ℝ) * greedyRem b x k)⌋ < (b : ℤ) := Int.floor_lt.mpr
        (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hb_pos)
      rw [abs_of_nonneg h0]; omega
  refine (summable_intCast_div_pow_of_abs_le hb hbdd).hasSum_iff_tendsto_nat.mpr ?_
  have htel (N : ℕ) : (∑ k ∈ Finset.range N, (greedyDigit b x k : ℝ) / (b : ℝ) ^ (k + 1)) =
      x - greedyRem b x N / (b : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, greedyRem_succ, Int.fract, greedyDigit_def, pow_succ']
      field_simp [hb_pos.ne']; ring
  simp_rw [htel]
  suffices htend : Tendsto (fun N : ℕ ↦ greedyRem b x N / (b : ℝ) ^ N) atTop (nhds 0) by
    simpa using tendsto_const_nhds.sub htend
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt)
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_) ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Nat.add_comm 1 m, greedyRem_succ]
    exact div_nonneg (Int.fract_nonneg _) (by positivity)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Nat.add_comm 1 m, greedyRem_succ, div_eq_mul_inv, inv_pow]
    exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le

/-- For every integer base `b ≥ 2` and every real number `x : ℝ`,
`∑' k : ℕ, (greedyDigit b x k : ℝ) / b ^ (k + 1) = x`. -/
@[simp] theorem tsum_greedyDigit_div_pow_succ {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    (∑' k : ℕ, (greedyDigit b x k : ℝ) / (b : ℝ) ^ (k + 1)) = x :=
  (hasSum_greedyDigit_div_pow_succ hb x).tsum_eq

end GreedyExpansion

/-! ### 3. The Adamczewski–Bugeaud Stammering Transcendence Criterion -/

section StammeringProofHelpers

private lemma finitePlace_val_ne_infinitePlace_rat (v : FinitePlace ℚ) :
    v.val ≠ Rat.infinitePlace.val := fun heq ↦ by
  have h2 : v.val (2 : ℚ) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.val) (by simp) v.val.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply, Rat.infinitePlace_apply] at h2
  norm_num at h2

private lemma algebraMap_rat_intermediateField (F : IntermediateField ℚ ℝ) (q : ℚ) :
    (algebraMap F ℝ) ((algebraMap ℚ F) q) = (q : ℝ) := by
  rw [← IsScalarTower.algebraMap_apply ℚ F ℝ]; rfl

private lemma liesOver_abs_under_ratInfinitePlace (F : IntermediateField ℚ ℝ) :
    ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F).LiesOver Rat.infinitePlace.val :=
  ⟨AbsoluteValue.ext fun q ↦ by
    change |algebraMap F ℝ (algebraMap ℚ F q)| = Rat.infinitePlace q
    rw [algebraMap_rat_intermediateField, Rat.infinitePlace_apply, Rat.cast_abs]⟩

private def stammerForms {F : Type*} [Field F] (a : F) : Fin 3 → Dual F (Fin 3 → F) :=
  ![a • LinearMap.proj (R := F) (0 : Fin 3) - a • LinearMap.proj (R := F) (1 : Fin 3) -
      LinearMap.proj (R := F) (2 : Fin 3),
    LinearMap.proj (R := F) (1 : Fin 3),
    LinearMap.proj (R := F) (0 : Fin 3)]

private lemma linearIndependent_stammerForms {F : Type*} [Field F] (a : F) :
    LinearIndependent F (stammerForms a) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 : c 0 = 0 := by
      simpa [Fin.sum_univ_three, stammerForms] using LinearMap.congr_fun hc ![0, 0, -1]
    have h1 : c 1 = 0 := by
      simpa [Fin.sum_univ_three, stammerForms, h0] using LinearMap.congr_fun hc ![0, 1, 0]
    fin_cases i
    · exact h0
    · exact h1
    · simpa [Fin.sum_univ_three, stammerForms, h0, h1] using LinearMap.congr_fun hc ![1, 0, 0]

private lemma linearIndependent_proj_fin_three {F : Type*} [Field F] :
    LinearIndependent F (fun i : Fin 3 ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) i) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : F))

private noncomputable def placeOfPrimeRat (p : ℕ) (hp : p.Prime) : FinitePlace ℚ :=
  FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)

private noncomputable def ratPrimeFinitePlaces (b : ℕ) : Finset (FinitePlace ℚ) := by
  classical
  exact b.primeFactors.attach.image fun q ↦ placeOfPrimeRat q.val
      (Nat.prime_of_mem_primeFactors q.property)

private lemma mulHeight_stammerTuple_eq {b : ℕ} (hb : 2 ≤ b) (m r : ℕ) (p : ℤ) :
    let x : Fin 3 → ℚ := ![((b : ℚ) ^ m), ((b : ℚ) ^ r), (p : ℚ)]
    Height.mulHeight x =
      (⨆ j : Fin 3, Rat.infinitePlace (x j)) *
        ∏ v ∈ ratPrimeFinitePlaces b, ⨆ j : Fin 3, v (x j) := by
  classical
  intro x
  have hx_ne : x ≠ 0 := fun h ↦ pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))
    (congrFun h 0)
  have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_singleton, Subsingleton.elim v Rat.infinitePlace]
  rw [NumberField.mulHeight_eq hx_ne, huniv, Finset.prod_singleton,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  congr 1
  refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ ?_
  by_contra hvS
  set q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
  have : Fact (q : ℕ).Prime := ⟨q.property⟩
  have hndvd : ¬ (q : ℕ) ∣ b := fun hdvd ↦ hvS <| by
    have hmem : (q : ℕ) ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨q.property, hdvd, by omega⟩
    rw [ratPrimeFinitePlaces]
    refine Finset.mem_image.mpr ⟨⟨q.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
    rw [placeOfPrimeRat,
      show (⟨q.val, Nat.prime_of_mem_primeFactors hmem⟩ : Nat.Primes) = q from rfl,
      show (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q = v.maximalIdeal from
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v.maximalIdeal,
      v.mk_maximalIdeal]
  have hv0 : v (x 0) = 1 := by
    change v ((b : ℚ) ^ m) = 1
    rw [NumberField.FinitePlace.apply_eq_padicNorm,
      show ((b : ℚ) ^ m) = ((b ^ m : ℕ) : ℚ) by push_cast; rfl]
    have hpad : padicNorm q ((b ^ m : ℕ) : ℚ) = 1 := by
      rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega))),
        padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (mt q.property.dvd_of_dvd_pow hndvd)]
      simp
    simpa only [Rat.cast_one] using congrArg ((↑) : ℚ → ℝ) hpad
  exact hv <| le_antisymm
    (ciSup_le fun j ↦ by
      rw [NumberField.FinitePlace.apply_eq_padicNorm]
      fin_cases j
      · change (padicNorm q ((b : ℚ) ^ m) : ℝ) ≤ 1
        rw [show ((b : ℚ) ^ m) = ((b ^ m : ℕ) : ℚ) by push_cast; rfl]
        exact_mod_cast padicNorm.of_nat (b ^ m)
      · change (padicNorm q ((b : ℚ) ^ r) : ℝ) ≤ 1
        rw [show ((b : ℚ) ^ r) = ((b ^ r : ℕ) : ℚ) by push_cast; rfl]
        exact_mod_cast padicNorm.of_nat (b ^ r)
      · exact_mod_cast padicNorm.of_int p)
    (hv0 ▸ le_ciSup (f := fun j : Fin 3 ↦ v (x j)) (Finite.bddAbove_range _) 0)

private lemma prod_primeFactors_padicNorm_inv {b : ℕ} (hb : 2 ≤ b) :
    (∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ)) = (b : ℝ)⁻¹ := by
  have hS : ∀ q ∈ b.primeFactors, q.Prime := fun _ hq ↦ Nat.prime_of_mem_primeFactors hq
  have hb_mem : b ∈ Nat.factoredNumbers b.primeFactors :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨by omega, subset_rfl⟩
  rw [← (by exact_mod_cast TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS hb_mem :
    (∏ q ∈ b.primeFactors, ((q : ℝ) ^ padicValNat q b)) = (b : ℝ)), ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hS q hq⟩
  rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), padicValRat.of_nat,
    ← Nat.padicValNat_def, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]

private lemma mulHeight_stammerTuple_le {b : ℕ} (hb : 2 ≤ b) {r s : ℕ} (hs : 1 ≤ s) {p : ℤ}
    {M : ℕ} (hp : |(p : ℝ)| ≤ (2 * (M : ℝ) + 1) * (b : ℝ) ^ (r + s))
    {C : ℝ} (hrC : (r : ℝ) / (s : ℝ) ≤ C) :
    Height.mulHeight (![((b : ℚ) ^ (r + s)), ((b : ℚ) ^ r), (p : ℚ)] : Fin 3 → ℚ) ≤
      (2 * (M : ℝ) + 1) * (b : ℝ) ^ ((max C 0 + 1) * (s : ℝ)) := by
  set z : Fin 3 → ℤ := ![((b : ℤ) ^ (r + s)), ((b : ℤ) ^ r), p]
  have hz_ne : z ≠ 0 := fun h ↦ pow_ne_zero (r + s) (by omega : (b : ℤ) ≠ 0) (congrFun h 0)
  have hcast : (![((b : ℚ) ^ (r + s)), ((b : ℚ) ^ r), (p : ℚ)] : Fin 3 → ℚ) =
      ((↑) : ℤ → ℚ) ∘ z := by ext j; fin_cases j <;> simp [z]
  have hb0 : (0 : ℝ) < b := by positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hC1 : (1 : ℝ) ≤ 2 * (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hmax_le : ((⨆ j : Fin 3, |z j| : ℤ) : ℝ) ≤ (2 * (M : ℝ) + 1) * (b : ℝ) ^ (r + s) := by
    have hle_int (j : Fin 3) : ((|z j| : ℤ) : ℝ) ≤ (2 * (M : ℝ) + 1) * (b : ℝ) ^ (r + s) := by
      rw [Int.cast_abs]
      fin_cases j
      · change |(((b : ℤ) ^ (r + s) : ℤ) : ℝ)| ≤ _
        rw [Int.cast_pow, Int.cast_natCast, abs_of_pos (pow_pos hb0 _)]
        exact le_mul_of_one_le_left (by positivity) hC1
      · change |(((b : ℤ) ^ r : ℤ) : ℝ)| ≤ _
        rw [Int.cast_pow, Int.cast_natCast, abs_of_pos (pow_pos hb0 _)]
        exact (pow_le_pow_right₀ hb1 (Nat.le_add_right r s)).trans
          (le_mul_of_one_le_left (by positivity) hC1)
      · exact hp
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 ↦ |z j|)
      Finset.univ_nonempty
    rw [le_antisymm (ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j))
      (le_ciSup (f := fun j : Fin 3 ↦ |z j|) (Finite.bddAbove_range _) j₀)]
    exact hle_int j₀
  have hrs_le : ((r + s : ℕ) : ℝ) ≤ (max C 0 + 1) * (s : ℝ) := by
    have hr_le : (r : ℝ) ≤ max C 0 * (s : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < s)).mp (hrC.trans (le_max_left C 0))
    push_cast; linarith
  rw [hcast]
  refine (Rat.mulHeight_le_max_abs hz_ne).trans (hmax_le.trans ?_)
  rw [← Real.rpow_natCast (b : ℝ) (r + s)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 hrs_le) (by positivity)

private lemma approxProd_stammerTuple_le {F : IntermediateField ℚ ℝ} (ξF : F)
    {w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ}
    (hwInf : w Rat.infinitePlace.val = (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
    (hwFin : ∀ u : FinitePlace ℚ, (w u.val).LiesOver u.val)
    {L : AbsoluteValue ℚ ℝ → Fin 3 → Dual F (Fin 3 → F)}
    (hLInf : L Rat.infinitePlace.val = stammerForms ξF)
    (hLFin : ∀ u : FinitePlace ℚ,
      L u.val = fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) i)
    {b : ℕ} (hb : 2 ≤ b) (r s : ℕ) (p : ℤ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hlin_le : |((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * (ξF : ℝ) - (p : ℝ)| ≤ B) :
    let x : Fin 3 → ℚ := ![((b : ℚ) ^ (r + s)), ((b : ℚ) ^ r), (p : ℚ)]
    approxProd {Rat.infinitePlace} (ratPrimeFinitePlaces b) w L x ≤
      B / Height.mulHeight x ^ 3 := by
  classical
  intro x
  set Sfin := ratPrimeFinitePlaces b
  set D_inf : ℝ := ⨆ j : Fin 3, Rat.infinitePlace (x j)
  set D_fin : ℝ := ∏ v ∈ Sfin, ⨆ j : Fin 3, v (x j)
  have hHx_eq : Height.mulHeight x = D_inf * D_fin := mulHeight_stammerTuple_eq hb (r + s) r p
  have hinf_fac :
      (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
        (∏ i : Fin 3, w v.val (L v.val i fun j ↦ algebraMap ℚ F (x j)) /
          ⨆ j : Fin 3, v (x j)) ^ v.mult) =
        (|((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * (ξF : ℝ) - (p : ℝ)| *
          (b : ℝ) ^ (2 * r + s)) / D_inf ^ 3 := by
    rw [Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one, hwInf, hLInf,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    congr 1; rw [Fin.prod_univ_three]
    have hf0 : ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
        (stammerForms ξF 0 fun j ↦ algebraMap ℚ F (x j)) =
        |((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * (ξF : ℝ) - (p : ℝ)| := by
      change |(algebraMap F ℝ) (ξF * algebraMap ℚ F ((b : ℚ) ^ (r + s)) -
        ξF * algebraMap ℚ F ((b : ℚ) ^ r) - algebraMap ℚ F (p : ℚ))| = _
      simp only [map_sub, map_mul, algebraMap_rat_intermediateField, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_intCast]
      change |(ξF : ℝ) * (b : ℝ) ^ (r + s) - (ξF : ℝ) * (b : ℝ) ^ r - (p : ℝ)| = _; ring_nf
    have hf1 : ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
        (stammerForms ξF 1 fun j ↦ algebraMap ℚ F (x j)) = (b : ℝ) ^ r := by
      change |(algebraMap F ℝ) (algebraMap ℚ F ((b : ℚ) ^ r))| = _
      rw [algebraMap_rat_intermediateField, Rat.cast_pow, Rat.cast_natCast,
        abs_of_pos (pow_pos (by positivity : (0 : ℝ) < b) _)]
    have hf2 : ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
        (stammerForms ξF 2 fun j ↦ algebraMap ℚ F (x j)) = (b : ℝ) ^ (r + s) := by
      change |(algebraMap F ℝ) (algebraMap ℚ F ((b : ℚ) ^ (r + s)))| = _
      rw [algebraMap_rat_intermediateField, Rat.cast_pow, Rat.cast_natCast,
        abs_of_pos (pow_pos (by positivity : (0 : ℝ) < b) _)]
    rw [hf0, hf1, hf2, show 2 * r + s = (r + s) + r by omega, pow_add]; ring
  have hfin_fac :
      (∏ v ∈ Sfin, ∏ i : Fin 3,
        w v.val (L v.val i fun j ↦ algebraMap ℚ F (x j)) / ⨆ j : Fin 3, v (x j)) =
        (∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ) ^ (2 * r + s) *
          (padicNorm q (p : ℚ) : ℝ)) / D_fin ^ 3 := by
    have hinj : Set.InjOn
        (fun q : {q // q ∈ b.primeFactors} ↦
          placeOfPrimeRat q.val (Nat.prime_of_mem_primeFactors q.property))
        (Finset.univ : Finset {q // q ∈ b.primeFactors}) := fun ⟨q₁, _⟩ _ ⟨q₂, _⟩ _ h ↦
      Subtype.ext (congrArg (fun u : Nat.Primes ↦ (u : ℕ))
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective
          (FinitePlace.mk_eq_iff.mp h)))
    have hnum_eq : (∏ v ∈ Sfin, ∏ i : Fin 3, w v.val (L v.val i fun j ↦ algebraMap ℚ F (x j))) =
        ∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ) ^ (2 * r + s) *
          (padicNorm q (p : ℚ) : ℝ) := by
      have hSfin_eq : Sfin = Finset.univ.image
          (fun q : {q // q ∈ b.primeFactors} ↦
            placeOfPrimeRat q.val (Nat.prime_of_mem_primeFactors q.property)) := by
        simp [Sfin, ratPrimeFinitePlaces]
      rw [hSfin_eq, Finset.prod_image hinj, ← Finset.prod_attach b.primeFactors]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      set v : FinitePlace ℚ := placeOfPrimeRat q.val (Nat.prime_of_mem_primeFactors q.property)
      have : (w v.val).LiesOver v.val := hwFin v
      have hv_eq (y : ℚ) : v y = (padicNorm q.val y : ℝ) :=
        Nat.Primes.finitePlace_mk_apply ⟨q.val, Nat.prime_of_mem_primeFactors q.property⟩ y
      rw [hLFin v, Fin.prod_univ_three]
      simp only [LinearMap.proj_apply, LiesOver.apply_algebraMap v.val, ← FinitePlace.coe_apply]
      change v ((b : ℚ) ^ (r + s)) * v ((b : ℚ) ^ r) * v (p : ℚ) = _
      rw [map_pow, map_pow, hv_eq, hv_eq, show 2 * r + s = (r + s) + r by omega, pow_add]; ring
    rw [← hnum_eq, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have hpad_nn (q : ℕ) (y : ℚ) : (0 : ℝ) ≤ (padicNorm q y : ℝ) :=
    Rat.cast_nonneg.mpr (padicNorm.nonneg y)
  have hfin_num_le :
      (∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ) ^ (2 * r + s) *
        (padicNorm q (p : ℚ) : ℝ)) ≤ ((b : ℝ) ^ (2 * r + s))⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, prod_primeFactors_padicNorm_inv hb, inv_pow]
    refine mul_le_of_le_one_right (by positivity)
      (Finset.prod_le_one₀ (fun q _ ↦ hpad_nn q _) fun q hq ↦ ?_)
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    exact_mod_cast padicNorm.of_int p
  have hfin_nn : 0 ≤ ∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ) ^ (2 * r + s) *
      (padicNorm q (p : ℚ) : ℝ) := Finset.prod_nonneg fun q _ ↦
    mul_nonneg (pow_nonneg (hpad_nn q _) _) (hpad_nn q _)
  have hnum_le :
      (|((b : ℝ) ^ (r + s) - (b : ℝ) ^ r) * (ξF : ℝ) - (p : ℝ)| * (b : ℝ) ^ (2 * r + s)) *
      (∏ q ∈ b.primeFactors, (padicNorm q (b : ℚ) : ℝ) ^ (2 * r + s) *
        (padicNorm q (p : ℚ) : ℝ)) ≤ B := by
    calc _ ≤ (B * (b : ℝ) ^ (2 * r + s)) * ((b : ℝ) ^ (2 * r + s))⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlin_le (by positivity)) hfin_num_le hfin_nn
            (mul_nonneg hB_nn (by positivity))
      _ = B := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), mul_one]
  rw [approxProd_def, hinf_fac, hfin_fac, div_mul_div_comm, ← mul_pow, ← hHx_eq]
  exact div_le_div_of_nonneg_right hnum_le (pow_nonneg (Height.mulHeight_pos x).le 3)

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top_fin_three
    {W : Submodule ℚ (Fin 3 → ℚ)} (hW : W ≠ ⊤) :
    ∃ c : Fin 3 → ℚ, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : Fin 3, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : Fin 3 → ℚ, v ∉ W := by
    by_contra! hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero ℚ ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual ℚ (Fin 3 → ℚ) := ψ.comp W.mkQ
  have hdecomp (u : Fin 3 → ℚ) : u = ∑ j : Fin 3, u j • Pi.single j (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exists_rat_eq_of_infinite_subspace {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ} {M : ℕ}
    (hM : ∀ k : ℕ, |a k| ≤ (M : ℤ)) {r s : ℕ → ℕ} (hs_tend : Tendsto s atTop atTop)
    {W : Submodule ℚ (Fin 3 → ℚ)} (hW : W ≠ ⊤)
    (hI : {n : ℕ | (![((b : ℚ) ^ (r n + s n)), ((b : ℚ) ^ (r n)),
      ((partialDigitInt b a (r n + s n) -
        partialDigitInt b a (r n) : ℤ) : ℚ)] : Fin 3 → ℚ) ∈ W}.Infinite) :
    ∃ q : ℚ, tailTsum b a 0 = (q : ℝ) := by
  set ξ := tailTsum b a 0
  set p : ℕ → ℤ := fun n ↦ partialDigitInt b a (r n + s n) - partialDigitInt b a (r n)
  set I : Set ℕ :=
    {n : ℕ | (![((b : ℚ) ^ (r n + s n)), ((b : ℚ) ^ (r n)), (p n : ℚ)] : Fin 3 → ℚ) ∈ W}
  obtain ⟨c, hc_ne, hcW⟩ := exists_ne_zero_sum_mul_eq_zero_of_ne_top_fin_three hW
  have hrel (n : ℕ) (hn : n ∈ I) :
      (c 0 : ℝ) * (b : ℝ) ^ (r n + s n) + (c 1 : ℝ) * (b : ℝ) ^ (r n) +
        (c 2 : ℝ) * (p n : ℝ) = 0 := by
    have hq := hcW _ hn; rw [Fin.sum_univ_three] at hq
    change c 0 * ((b : ℚ) ^ (r n + s n)) + c 1 * ((b : ℚ) ^ (r n)) + c 2 * (p n : ℚ) = 0 at hq
    exact_mod_cast hq
  by_cases hc2 : c 2 = 0
  · exfalso
    have hrel0 (n : ℕ) (hn : n ∈ I) : (c 0 : ℝ) * (b : ℝ) ^ (s n) + (c 1 : ℝ) = 0 := by
      have h := hrel n hn; rw [hc2, Rat.cast_zero, zero_mul, add_zero, pow_add] at h
      exact mul_right_cancel₀ (pow_ne_zero (r n) (by positivity : (b : ℝ) ≠ 0))
        (by linear_combination h)
    obtain ⟨n₁, hn₁⟩ := hI.nonempty
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hs_tend.eventually_ge_atTop (s n₁ + 1))
    obtain ⟨n₂, hn₂I, hn₂N⟩ := hI.exists_gt N₂
    have hpow_lt : (b : ℝ) ^ (s n₁) < (b : ℝ) ^ (s n₂) :=
      pow_lt_pow_right₀ (by exact_mod_cast hb) (hN₂ n₂ hn₂N.le)
    have hc0R : (c 0 : ℝ) = 0 :=
      (mul_eq_zero.mp (show (c 0 : ℝ) * ((b : ℝ) ^ (s n₂) - (b : ℝ) ^ (s n₁)) = 0 by
        linear_combination hrel0 n₂ hn₂I - hrel0 n₁ hn₁)).resolve_right (by linarith)
    have hc1R : (c 1 : ℝ) = 0 := by
      have h1 := hrel0 n₁ hn₁; rw [hc0R, zero_mul, zero_add] at h1; exact h1
    have hc0 : c 0 = 0 := Rat.cast_eq_zero.mp hc0R
    have hc1 : c 1 = 0 := Rat.cast_eq_zero.mp hc1R
    exact hc_ne (funext fun j ↦ by fin_cases j <;> assumption)
  · refine ⟨-c 0 / c 2, ?_⟩
    suffices hlin : (c 0 : ℝ) + (c 2 : ℝ) * ξ = 0 by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff (Rat.cast_ne_zero.mpr hc2)]; linarith
    set K₀ : ℝ := |(c 1 : ℝ)| + |(c 2 : ℝ)| * (2 * (M : ℝ)) + 1
    have hall_pos (δ : ℝ) (hδ : 0 < δ) : |(c 0 : ℝ) + (c 2 : ℝ) * ξ| ≤ δ := by
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hs_tend.eventually_ge_atTop ⌈K₀ / δ⌉₊)
      obtain ⟨n, hnI, hnN⟩ := hI.exists_gt N₃
      have hsn_ge : K₀ / δ ≤ (s n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hN₃ n hnN.le))
      have hb_pow_gt : (s n : ℝ) < (b : ℝ) ^ (s n) := by
        exact_mod_cast Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
      have hb1_le : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      have hbr_pos : (0 : ℝ) < (b : ℝ) ^ (r n) := by positivity
      have hbs_pos : (0 : ℝ) < (b : ℝ) ^ (s n) := by positivity
      have hbrs_pos : (0 : ℝ) < (b : ℝ) ^ (r n + s n) := by positivity
      have hdiv_rel : (c 0 : ℝ) + (c 1 : ℝ) / (b : ℝ) ^ (s n) +
          (c 2 : ℝ) * ((p n : ℝ) / (b : ℝ) ^ (r n + s n)) = 0 := by
        have h := hrel n hnI; rw [pow_add] at h ⊢
        field_simp [hbr_pos.ne', hbs_pos.ne']; linear_combination h
      have hp_approx : |ξ - (p n : ℝ) / (b : ℝ) ^ (r n + s n)| ≤
          2 * (M : ℝ) / (b : ℝ) ^ (s n) := by
        have h1 : |ξ - (partialDigitInt b a (r n + s n) : ℝ) / (b : ℝ) ^ (r n + s n)| ≤
            (M : ℝ) / (b : ℝ) ^ (s n) := by
          have hid := pow_mul_tsum_sub_partialDigitInt hb hM (r n + s n)
          have hrew : ξ - (partialDigitInt b a (r n + s n) : ℝ) / (b : ℝ) ^ (r n + s n) =
              tailTsum b a (r n + s n) / (b : ℝ) ^ (r n + s n) := by
            rw [← hid]; field_simp [hbrs_pos.ne']; ring
          rw [hrew, abs_div, abs_of_pos hbrs_pos]
          exact (div_le_div_of_nonneg_right (abs_tailTsum_le hb hM _) hbrs_pos.le).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg M) hbs_pos
              (pow_le_pow_right₀ hb1_le (Nat.le_add_left _ _)))
        have h2 : |(partialDigitInt b a (r n) : ℝ) / (b : ℝ) ^ (r n + s n)| ≤
            (M : ℝ) / (b : ℝ) ^ (s n) := by
          rw [abs_div, abs_of_pos hbrs_pos, pow_add, div_mul_eq_div_div]
          refine div_le_div_of_nonneg_right ?_ hbs_pos.le
          rw [div_le_iff₀ hbr_pos]
          exact (abs_partialDigitInt_le hb hM (r n)).trans (by nlinarith)
        rw [show ξ - (p n : ℝ) / (b : ℝ) ^ (r n + s n) =
            (ξ - (partialDigitInt b a (r n + s n) : ℝ) / (b : ℝ) ^ (r n + s n)) +
              (partialDigitInt b a (r n) : ℝ) / (b : ℝ) ^ (r n + s n) by
          simp only [p, Int.cast_sub]; ring]
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have herr : |(c 0 : ℝ) + (c 2 : ℝ) * ξ| ≤ K₀ / (b : ℝ) ^ (s n) := by
        rw [show (c 0 : ℝ) + (c 2 : ℝ) * ξ = -((c 1 : ℝ) / (b : ℝ) ^ (s n)) +
            (c 2 : ℝ) * (ξ - (p n : ℝ) / (b : ℝ) ^ (r n + s n)) by linear_combination hdiv_rel]
        calc _ ≤ |-((c 1 : ℝ) / (b : ℝ) ^ (s n))| +
              |(c 2 : ℝ) * (ξ - (p n : ℝ) / (b : ℝ) ^ (r n + s n))| := abs_add_le _ _
          _ = |(c 1 : ℝ)| / (b : ℝ) ^ (s n) +
              |(c 2 : ℝ)| * |ξ - (p n : ℝ) / (b : ℝ) ^ (r n + s n)| := by
              rw [abs_neg, abs_div, abs_of_pos hbs_pos, abs_mul]
          _ ≤ |(c 1 : ℝ)| / (b : ℝ) ^ (s n) +
              |(c 2 : ℝ)| * (2 * (M : ℝ) / (b : ℝ) ^ (s n)) := by gcongr
          _ = (|(c 1 : ℝ)| + |(c 2 : ℝ)| * (2 * (M : ℝ))) / (b : ℝ) ^ (s n) := by ring
          _ ≤ K₀ / (b : ℝ) ^ (s n) := div_le_div_of_nonneg_right (by linarith) hbs_pos.le
      refine herr.trans ((div_le_iff₀ hbs_pos).mpr ?_)
      linarith [(div_le_iff₀ hδ).mp (hsn_ge.trans hb_pow_gt.le)]
    by_contra hne
    have hpos : 0 < |(c 0 : ℝ) + (c 2 : ℝ) * ξ| := abs_pos.mpr hne
    linarith [hall_pos (|(c 0 : ℝ) + (c 2 : ℝ) * ξ| / 2) (half_pos hpos)]

end StammeringProofHelpers

/-- **Adamczewski–Bugeaud stammering transcendence criterion** (Adamczewski and Bugeaud, 2007):
let `b ≥ 2` be an integer base, `a : ℕ → ℤ` be a bounded sequence of integers, `t > 1` be a real
exponent, and `u, v : ℕ → List ℤ` be sequences of finite words such that for all `n : ℕ`,
`u n ++ (v n).fractionalPower t` is a prefix of `a`, the length ratios `|u n| / |v n|` are bounded
above, and `|v n| → ∞` as `n → ∞`. Then the real number `∑' k : ℕ, (a k : ℝ) / b ^ (k + 1)` is
either rational or transcendental over `ℚ`. -/
theorem exists_rat_or_transcendental_tsum_of_stammering {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ}
    (ha : ∃ M : ℕ, ∀ k : ℕ, |a k| ≤ (M : ℤ)) {t : ℝ} (ht : 1 < t) {u v : ℕ → List ℤ}
    (hpref : ∀ n : ℕ, u n ++ (v n).fractionalPower t <+:
      List.infPrefix a ((u n).length + ((v n).fractionalPower t).length))
    (hratio : ∃ C : ℝ, ∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ C)
    (htend : Tendsto (fun n : ℕ ↦ (v n).length) atTop atTop) :
    (∃ q : ℚ, (∑' k : ℕ, (a k : ℝ) / (b : ℝ) ^ (k + 1)) = (q : ℝ)) ∨
      Transcendental ℚ (∑' k : ℕ, (a k : ℝ) / (b : ℝ) ^ (k + 1)) := by
  classical
  rw [or_iff_not_imp_right]
  intro hnot_trans
  obtain ⟨M, hM⟩ := ha; obtain ⟨C, hC⟩ := hratio
  set ξ : ℝ := tailTsum b a 0
  have hξ_alg : IsAlgebraic ℚ ξ := by
    rwa [Transcendental, not_not, ← tailTsum_zero b a] at hnot_trans
  let F : IntermediateField ℚ ℝ := ℚ⟮ξ⟯
  let ξF : F := ⟨ξ, IntermediateField.mem_adjoin_simple_self ℚ ξ⟩
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hξ_alg.isIntegral
  have : NumberField F := {}
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  have hex_fin : ∀ v : FinitePlace ℚ, ∃ wv : AbsoluteValue F ℝ, wv.LiesOver v.val := fun v ↦ by
    obtain ⟨wv, hwv⟩ := NumberField.nonempty_setOf_liesOver_finitePlace_mk F v.maximalIdeal
    exact ⟨wv, (congrArg Subtype.val v.mk_maximalIdeal) ▸ hwv⟩
  choose wFin hwFin_all using hex_fin
  let wInf : AbsoluteValue F ℝ := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun v ↦
    if h : ∃ u : FinitePlace ℚ, u.val = v then wFin h.choose else wInf
  have hwInf_eq : w Rat.infinitePlace.val = wInf := by
    simp [w, show ¬ ∃ u : FinitePlace ℚ, u.val = Rat.infinitePlace.val from
      fun ⟨u, hu⟩ ↦ finitePlace_val_ne_infinitePlace_rat u hu]
  have hwFin_eq (u : FinitePlace ℚ) : (w u.val).LiesOver u.val := by
    have hex : ∃ u' : FinitePlace ℚ, u'.val = u.val := ⟨u, rfl⟩
    simp only [w, hex, dite_true, show hex.choose = u from Subtype.ext hex.choose_spec]
    exact hwFin_all u
  let L : AbsoluteValue ℚ ℝ → Fin 3 → Dual F (Fin 3 → F) := fun v ↦
    if v = Rat.infinitePlace.val then stammerForms ξF
    else fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) i
  have hL_fin (u : FinitePlace ℚ) :
      L u.val = fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 3 ↦ F) i := by
    simp [L, finitePlace_val_ne_infinitePlace_rat u]
  set C' : ℝ := max C 0
  set ε : ℝ := (t - 1) / (2 * (C' + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := F) (ι := Fin 3) (by decide) {Rat.infinitePlace} (ratPrimeFinitePlaces b) w
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv, hwInf_eq]; exact liesOver_abs_under_ratInfinitePlace F)
    (fun v _ ↦ hwFin_eq v) L
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]; simpa [L] using linearIndependent_stammerForms ξF)
    (fun v _ ↦ by rw [hL_fin v]; exact linearIndependent_proj_fin_three) hε
  set r : ℕ → ℕ := fun n ↦ (u n).length
  set s : ℕ → ℕ := fun n ↦ (v n).length
  set p : ℕ → ℤ := fun n ↦ partialDigitInt b a (r n + s n) - partialDigitInt b a (r n)
  set x : ℕ → Fin 3 → ℚ := fun n ↦ ![((b : ℚ) ^ (r n + s n)), ((b : ℚ) ^ (r n)), (p n : ℚ)]
  set C₁ : ℝ := 2 * (M : ℝ) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  set B₀ : ℝ := max 1 (Real.log (C₁ ^ (1 + ε)) / (((t - 1) / 2) * Real.log (b : ℝ)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually_ge_atTop ⌈B₀⌉₊)
  have hcov_large (n : ℕ) (hn : n ≥ N₁) : ∃ W ∈ T, x n ∈ W := by
    have hB₀_le : B₀ ≤ (s n : ℝ) := (Nat.le_ceil B₀).trans (Nat.cast_le.mpr (hN₁ n hn))
    have hs1 : 1 ≤ s n := by exact_mod_cast ((le_max_left _ _).trans hB₀_le)
    have hx_ne : x n ≠ 0 := fun h ↦ pow_ne_zero (r n + s n)
      (Nat.cast_ne_zero.mpr (by omega : b ≠ 0)) (congrFun h 0)
    refine hT_cov (x n) hx_ne ?_
    have hp_le : |(p n : ℝ)| ≤ C₁ * (b : ℝ) ^ (r n + s n) := by
      simp only [p, Int.cast_sub]
      have hpow_le : (b : ℝ) ^ (r n) ≤ (b : ℝ) ^ (r n + s n) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (Nat.le_add_right _ _)
      have hbrs_pos : (0 : ℝ) < (b : ℝ) ^ (r n + s n) := by positivity
      exact (abs_sub _ _).trans ((add_le_add (abs_partialDigitInt_le hb hM _)
        (abs_partialDigitInt_le hb hM _)).trans (by simp only [C₁]; nlinarith))
    have hHx_pos : 0 < Height.mulHeight (x n) := Height.mulHeight_pos (x n)
    have hHx_le : Height.mulHeight (x n) ≤ C₁ * (b : ℝ) ^ ((C' + 1) * (s n : ℝ)) :=
      mulHeight_stammerTuple_le hb hs1 hp_le (hC n)
    have happr := approxProd_stammerTuple_le ξF hwInf_eq hwFin_eq (by simp [L]) hL_fin hb
      (r n) (s n) (p n) (B := C₁ * (b : ℝ) ^ (-(t - 1) * (s n : ℝ))) (by positivity)
      ((abs_stammer_linear_form_le hb hM ht hs1 (hpref n)).trans
        (mul_le_mul_of_nonneg_right (by simp only [C₁]; linarith) (by positivity)))
    have hH_eps_ge : C₁ * (b : ℝ) ^ (-(t - 1) * (s n : ℝ)) ≤ Height.mulHeight (x n) ^ (-ε) := by
      have hlog_le : Real.log (C₁ ^ (1 + ε)) ≤
          Real.log ((b : ℝ) ^ (((t - 1) / 2) * (s n : ℝ))) := by
        have hmul := (div_le_iff₀ (mul_pos (by linarith) hlogb_pos)).mp
          ((le_max_right _ _).trans hB₀_le)
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < b), Real.log_exp]; linarith
      have hC₁_pow_le : C₁ ^ (1 + ε) ≤ (b : ℝ) ^ (((t - 1) / 2) * (s n : ℝ)) := by
        have := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
      have h1 : C₁ * (b : ℝ) ^ (-(t - 1) * (s n : ℝ)) ≤
          C₁ ^ (-ε) * (b : ℝ) ^ (-((t - 1) / 2) * (s n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hC₁_pow_le
          (mul_nonneg (Real.rpow_nonneg hC₁_pos.le (-ε))
            (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ b) (-(t - 1) * (s n : ℝ))))
        have hlhs : C₁ ^ (-ε) * (b : ℝ) ^ (-(t - 1) * (s n : ℝ)) * C₁ ^ (1 + ε) =
            C₁ * (b : ℝ) ^ (-(t - 1) * (s n : ℝ)) := by
          rw [mul_right_comm, ← Real.rpow_add hC₁_pos]; simp
        have hrhs : C₁ ^ (-ε) * (b : ℝ) ^ (-(t - 1) * (s n : ℝ)) *
            (b : ℝ) ^ (((t - 1) / 2) * (s n : ℝ)) =
            C₁ ^ (-ε) * (b : ℝ) ^ (-((t - 1) / 2) * (s n : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < b)]; congr 2; ring
        rwa [hlhs, hrhs] at hmul
      have h2 : C₁ ^ (-ε) * (b : ℝ) ^ (-((t - 1) / 2) * (s n : ℝ)) =
          (C₁ * (b : ℝ) ^ ((C' + 1) * (s n : ℝ))) ^ (-ε) := by
        rw [Real.mul_rpow hC₁_pos.le (by positivity),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b)]
        congr 2; have hCp1 : C' + 1 ≠ 0 := by positivity
        simp only [ε]; field_simp [hCp1]
      exact h1.trans (h2.trans_le (Real.rpow_le_rpow_of_nonpos hHx_pos hHx_le (by linarith)))
    rw [Fintype.card_fin, Nat.cast_ofNat]
    refine (happr.trans (div_le_div_of_nonneg_right hH_eps_ge (by positivity))).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast (Height.mulHeight (x n)) 3,
      ← Real.rpow_neg hHx_pos.le, ← Real.rpow_add hHx_pos]
    exact congrArg (Height.mulHeight (x n) ^ ·) (by ring)
  have ⟨W, hWT, hW_inf⟩ : ∃ W ∈ T, {n : ℕ | x n ∈ W}.Infinite := by
    by_contra! hfin
    exact Set.Ici_infinite N₁ ((T.finite_toSet.biUnion hfin).subset fun n hn ↦ by
      obtain ⟨W, hWT, hxW⟩ := hcov_large n hn; exact Set.mem_biUnion hWT hxW)
  rw [← tailTsum_zero b a]
  exact exists_rat_eq_of_infinite_subspace hb hM htend (hT_prop W hWT) hW_inf

/-- **1-indexed Adamczewski–Bugeaud stammering transcendence criterion**: if `a : ℕ → ℤ` is bounded
for indices `i ≥ 1`, `u, v : ℕ → List ℤ` satisfy the stammering prefix condition with exponent
`t > 1` for all `n ≥ 1`, `|u n| / |v n|` is bounded above on `n ≥ 1`, and `n ↦ |v n|` is strictly
increasing on `{n | 1 ≤ n}`, then `∑' k : ℕ, (a (k + 1) : ℝ) / b ^ (k + 1)` is either rational or
transcendental over `ℚ`. -/
theorem exists_rat_or_transcendental_tsum_one_le_of_stammering {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℤ}
    (ha : ∃ M : ℕ, ∀ i ≥ 1, |a i| ≤ (M : ℤ)) {t : ℝ} (ht : 1 < t) {u v : ℕ → List ℤ}
    (hpref : ∀ n ≥ 1, u n ++ (v n).fractionalPower t <+:
      List.ofFn (fun k : Fin ((u n).length + ((v n).fractionalPower t).length) ↦ a (k + 1)))
    (hratio : ∃ C : ℝ, ∀ n ≥ 1, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ C)
    (hmono : StrictMonoOn (fun n : ℕ ↦ (v n).length) (Set.Ici 1)) :
    (∃ q : ℚ, (∑' k : ℕ, (a (k + 1) : ℝ) / (b : ℝ) ^ (k + 1)) = (q : ℝ)) ∨
      Transcendental ℚ (∑' k : ℕ, (a (k + 1) : ℝ) / (b : ℝ) ^ (k + 1)) := by
  obtain ⟨M, hM⟩ := ha; obtain ⟨C, hC⟩ := hratio
  have hsm : StrictMono (fun n : ℕ ↦ (v (n + 1)).length) := fun m n hmn ↦
    hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  refine exists_rat_or_transcendental_tsum_of_stammering hb (a := fun k ↦ a (k + 1))
    ⟨M, fun k ↦ hM (k + 1) (by omega)⟩ ht (u := fun n ↦ u (n + 1)) (v := fun n ↦ v (n + 1))
    (fun n ↦ ?_) ⟨C, fun n ↦ hC (n + 1) (by omega)⟩ hsm.tendsto_atTop
  rw [List.infPrefix_eq_ofFn]; exact hpref (n + 1) (by omega)

end Real

/-! ### 4. Eventual Periodicity of Rational Base-`b` Series and Complexity Corollaries -/

namespace InfiniteWord

/-- Every eventually periodic one-sided infinite word has bounded subword complexity. -/
theorem IsEventuallyPeriodicOneSided.exists_oneSidedComplexity_le {α : Type*} {w : ℕ → α}
    (hw : IsEventuallyPeriodicOneSided w) :
    ∃ B : ℕ, ∀ n : ℕ, oneSidedComplexity w n ≤ B := by
  rw [isEventuallyPeriodicOneSided_iff] at hw
  obtain ⟨p, hp, N, hN⟩ := hw
  refine ⟨N + p, fun n ↦ ?_⟩
  have hper (m q : ℕ) (hm : m ≥ N) : w (m + p * q) = w m := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hN (m + p * q) (by omega), ih]
  let S : Set (List α) := (fun j : Fin (N + p) ↦ infSlice w j.val n) '' Set.univ
  have hsub : oneSidedLanguageOfLength w n ⊆ S := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < N
    · exact ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩
    · push Not at hi
      set r := (i - N) % p
      have hr : r < p := Nat.mod_lt _ hp
      refine ⟨⟨N + r, by omega⟩, Set.mem_univ _, List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_⟩
      rw [getElem_infSlice, getElem_infSlice]
      have hdiv : i - N = p * ((i - N) / p) + r := (Nat.div_add_mod (i - N) p).symm
      rw [show i + k = (N + r + k) + p * ((i - N) / p) by omega,
        hper (N + r + k) ((i - N) / p) (by omega)]
  rw [oneSidedComplexity_def]
  exact ((Set.ncard_le_ncard hsub (Set.finite_univ.image _)).trans
    (Set.ncard_image_le Set.finite_univ)).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

/-- If a base-`b` digit sequence `w : ℕ → Fin b` (`b ≥ 2`) has rational sum
`∑' k : ℕ, (w k : ℝ) / b ^ (k + 1) = q`, then `w` is eventually periodic. -/
theorem isEventuallyPeriodicOneSided_of_tsum_div_pow_eq_rat {b : ℕ} (hb : 2 ≤ b)
    {w : ℕ → Fin b} {q : ℚ}
    (hq : (∑' k : ℕ, ((w k : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) = (q : ℝ)) :
    IsEventuallyPeriodicOneSided w := by
  rw [isEventuallyPeriodicOneSided_iff]
  have hb_ge : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr hb
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  let a : ℕ → ℤ := fun k ↦ ((w k : ℕ) : ℤ)
  have hM (k : ℕ) : |a k| ≤ ((b - 1 : ℕ) : ℤ) := by
    simp only [a, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    exact Int.ofNat_le.mpr (by have := (w k).isLt; omega)
  let T : ℕ → ℝ := Real.tailTsum b a
  have hT_nonneg (n : ℕ) : 0 ≤ T n :=
    tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hT_le_one (n : ℕ) : T n ≤ 1 := by
    refine (le_abs_self _).trans ((Real.abs_tailTsum_le_div hb hM n).trans_eq ?_)
    rw [hbm1, div_self (by linarith)]
  have hT_step (n : ℕ) : (b : ℝ) * T n = ((w n : ℕ) : ℝ) + T (n + 1) := by
    simpa [T, a] using Real.tailTsum_step hb hM n
  by_cases h0_ex : ∃ N : ℕ, T N = 0
  · obtain ⟨N, hTN⟩ := h0_ex
    have hall0 (d : ℕ) : T (N + d) = 0 ∧ (w (N + d) : ℕ) = 0 := by
      induction d with
      | zero =>
        have hst := hT_step N; rw [Nat.add_zero, hTN, mul_zero] at hst
        have hw0 : ((w N : ℕ) : ℝ) = 0 := by
          linarith [hT_nonneg (N + 1), Nat.cast_nonneg (α := ℝ) (w N : ℕ)]
        exact ⟨hTN, Nat.cast_eq_zero.mp hw0⟩
      | succ d ih =>
        have hTNd1 : T (N + d + 1) = 0 := by
          have hst := hT_step (N + d); rw [ih.1, ih.2, Nat.cast_zero, mul_zero, zero_add] at hst
          exact hst.symm
        have hst' := hT_step (N + d + 1); rw [hTNd1, mul_zero] at hst'
        have hw0 : ((w (N + d + 1) : ℕ) : ℝ) = 0 := by
          linarith [hT_nonneg (N + d + 2), Nat.cast_nonneg (α := ℝ) (w (N + d + 1) : ℕ)]
        exact ⟨hTNd1, Nat.cast_eq_zero.mp hw0⟩
    refine ⟨1, Nat.zero_lt_one, N, fun i hi ↦ Fin.ext ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show N + d + 1 = N + (d + 1) by omega, (hall0 (d + 1)).2, (hall0 d).2]
  · by_cases h1_ex : ∃ N : ℕ, T N = 1
    · obtain ⟨N, hTN⟩ := h1_ex
      have hw_le (m : ℕ) : ((w m : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
        have hlt : ((w m : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast (w m).isLt
        linarith
      have hall1 (d : ℕ) : T (N + d) = 1 ∧ (w (N + d) : ℕ) = b - 1 := by
        induction d with
        | zero =>
          have hst := hT_step N; rw [Nat.add_zero, hTN, mul_one] at hst
          have hw_eq : ((w N : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by
            rw [hbm1]; linarith [hw_le N, hT_le_one (N + 1)]
          exact ⟨hTN, Nat.cast_injective hw_eq⟩
        | succ d ih =>
          have hTNd1 : T (N + d + 1) = 1 := by
            have hst := hT_step (N + d); rw [ih.1, ih.2, hbm1] at hst; linarith
          have hst' := hT_step (N + d + 1); rw [hTNd1, mul_one] at hst'
          have hw_eq : ((w (N + d + 1) : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by
            rw [hbm1]; linarith [hw_le (N + d + 1), hT_le_one (N + d + 2)]
          exact ⟨hTNd1, Nat.cast_injective hw_eq⟩
      refine ⟨1, Nat.zero_lt_one, N, fun i hi ↦ Fin.ext ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show N + d + 1 = N + (d + 1) by omega, (hall1 (d + 1)).2, (hall1 d).2]
    · push Not at h0_ex h1_ex
      have hT_open (n : ℕ) : 0 < T n ∧ T n < 1 :=
        ⟨lt_of_le_of_ne (hT_nonneg n) (h0_ex n).symm, lt_of_le_of_ne (hT_le_one n) (h1_ex n)⟩
      have hstep_inj (i j : ℕ) (hTij : T i = T j) : T (i + 1) = T (j + 1) ∧ w i = w j := by
        have h1 := hT_step i; have h2 := hT_step j; rw [hTij] at h1
        have habsR : |(((w i : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℝ)| < 1 := by
          push_cast; rw [show ((w i : ℕ) : ℝ) - (w j : ℕ) = T (j + 1) - T (i + 1) by linarith,
            abs_lt]
          exact ⟨by linarith [(hT_open (j + 1)).1, (hT_open (i + 1)).2],
            by linarith [(hT_open (j + 1)).2, (hT_open (i + 1)).1]⟩
        have hsub0 : ((w i : ℕ) : ℤ) - ((w j : ℕ) : ℤ) = 0 :=
          Int.abs_lt_one_iff.mp (by exact_mod_cast habsR)
        have hweq : (w i : ℕ) = (w j : ℕ) := by omega
        exact ⟨by rw [hweq] at h1; linarith, Fin.ext hweq⟩
      set D : ℕ := q.den
      have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr q.den_pos
      have hz_ex (n : ℕ) : ∃ z : ℤ, (D : ℝ) * T n = (z : ℝ) := by
        induction n with
        | zero =>
          refine ⟨q.num, ?_⟩
          have hT0 : T 0 = (q : ℝ) := by simpa [T, a, Real.tailTsum_zero] using hq
          rw [hT0, Rat.cast_def, mul_div_cancel₀ _ hD_pos.ne']
        | succ n ih =>
          obtain ⟨zn, hzn⟩ := ih
          refine ⟨(b : ℤ) * zn - (D : ℤ) * (w n : ℕ), ?_⟩
          push_cast; linear_combination (b : ℝ) * hzn - (D : ℝ) * hT_step n
      choose z hz using hz_ex
      have hz_mem (n : ℕ) : z n ∈ Finset.Icc (0 : ℤ) (D : ℤ) := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (show (0 : ℝ) ≤ z n by
           rw [← hz n]; exact mul_nonneg hD_pos.le (hT_nonneg n)),
         by exact_mod_cast (show (z n : ℝ) ≤ (D : ℤ) by
           rw [← hz n, Int.cast_natCast]; exact mul_le_of_le_one_right hD_pos.le (hT_le_one n))⟩
      have hcard_lt : (Finset.Icc (0 : ℤ) (D : ℤ)).card <
          (Finset.univ : Finset (Fin (D + 2))).card := by simp [Int.card_Icc]
      obtain ⟨i, -, j, -, hij, hzij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (f := fun k : Fin (D + 2) ↦ z k.val) (fun k _ ↦ hz_mem k.val)
      have hTij : T i.val = T j.val :=
          mul_left_cancel₀ hD_pos.ne' (by rw [hz i.val, hz j.val, hzij])
      have ⟨m, n, hmn_lt, hTmn⟩ : ∃ m n : ℕ, m < n ∧ T m = T n := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, hTij⟩
        · exact ⟨j.val, i.val, h, hTij.symm⟩
      have hprop (d : ℕ) : T (m + d) = T (n + d) ∧ w (m + d) = w (n + d) := by
        induction d with
        | zero => simpa using ⟨hTmn, (hstep_inj m n hTmn).2⟩
        | succ d ih =>
          have hTd1 : T (m + (d + 1)) = T (n + (d + 1)) := by
            simpa [Nat.add_assoc] using (hstep_inj (m + d) (n + d) ih.1).1
          exact ⟨hTd1, (hstep_inj (m + (d + 1)) (n + (d + 1)) hTd1).2⟩
      refine ⟨n - m, by omega, m, fun i hi ↦ ?_⟩
      have heq := (hprop (i - m)).2
      rw [show m + (i - m) = i by omega, show n + (i - m) = i + (n - m) by omega] at heq
      exact heq.symm

/-- If a base-`b` digit sequence `w : ℕ → Fin b` (`b ≥ 2`) has rational sum
`∑' k : ℕ, (w k : ℝ) / b ^ (k + 1) = q`, then its one-sided subword complexity is bounded. -/
theorem exists_oneSidedComplexity_le_of_tsum_div_pow_eq_rat {b : ℕ} (hb : 2 ≤ b)
    {w : ℕ → Fin b} {q : ℚ}
    (hq : (∑' k : ℕ, ((w k : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) = (q : ℝ)) :
    ∃ B : ℕ, ∀ n : ℕ, oneSidedComplexity w n ≤ B :=
  (isEventuallyPeriodicOneSided_of_tsum_div_pow_eq_rat hb hq).exists_oneSidedComplexity_le

end InfiniteWord

namespace Real

/-- **Adamczewski–Bugeaud transcendence theorem for non-eventually-periodic base-`b` words**: if
`w : ℕ → Fin b` (`b ≥ 2`) is not eventually periodic and satisfies the stammering prefix condition
with exponent `t > 1`, bounded ratios `|u n| / |v n|`, and `|v n| → ∞`, then
`∑' k : ℕ, (w k : ℝ) / b ^ (k + 1)` is transcendental over `ℚ`. -/
theorem transcendental_tsum_of_stammering_of_not_isEventuallyPeriodic {b : ℕ} (hb : 2 ≤ b)
    {w : ℕ → Fin b} (hw : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w) {t : ℝ} (ht : 1 < t)
    {u v : ℕ → List (Fin b)}
    (hpref : ∀ n : ℕ, u n ++ (v n).fractionalPower t <+:
      List.infPrefix w ((u n).length + ((v n).fractionalPower t).length))
    (hratio : ∃ C : ℝ, ∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ C)
    (htend : Tendsto (fun n : ℕ ↦ (v n).length) atTop atTop) :
    Transcendental ℚ (∑' k : ℕ, ((w k : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) := by
  let f : Fin b → ℤ := fun d ↦ (d : ℕ)
  have hdich := exists_rat_or_transcendental_tsum_of_stammering hb (a := f ∘ w)
    ⟨b, fun k ↦ by
      simp only [Function.comp_apply, f, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
      exact_mod_cast (w k).isLt.le⟩
    ht (u := fun n ↦ (u n).map f) (v := fun n ↦ (v n).map f)
    (fun n ↦ by
      rw [List.fractionalPower_map, ← List.map_append, List.infPrefix_comp]
      simpa using (hpref n).map f)
    (by simpa using hratio) (by simpa using htend)
  simp only [Function.comp_apply, f, Int.cast_natCast] at hdich
  exact hdich.resolve_left fun ⟨q, hq⟩ ↦
    hw (InfiniteWord.isEventuallyPeriodicOneSided_of_tsum_div_pow_eq_rat hb hq)

/-- **Adamczewski–Bugeaud transcendence theorem under unbounded subword complexity**: if
`w : ℕ → Fin b` (`b ≥ 2`) has unbounded subword complexity (`∀ B, ∃ n, B < p_w(n)`) and satisfies
the stammering hypotheses with exponent `t > 1`, then `∑' k : ℕ, (w k : ℝ) / b ^ (k + 1)` is
transcendental over `ℚ`. -/
theorem transcendental_tsum_of_stammering_of_unbounded_complexity {b : ℕ} (hb : 2 ≤ b)
    {w : ℕ → Fin b} (hcomp : ∀ B : ℕ, ∃ n : ℕ, B < InfiniteWord.oneSidedComplexity w n)
    {t : ℝ} (ht : 1 < t) {u v : ℕ → List (Fin b)}
    (hpref : ∀ n : ℕ, u n ++ (v n).fractionalPower t <+:
      List.infPrefix w ((u n).length + ((v n).fractionalPower t).length))
    (hratio : ∃ C : ℝ, ∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ C)
    (htend : Tendsto (fun n : ℕ ↦ (v n).length) atTop atTop) :
    Transcendental ℚ (∑' k : ℕ, ((w k : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) :=
  transcendental_tsum_of_stammering_of_not_isEventuallyPeriodic hb
    (fun hev ↦ by
      obtain ⟨B, hB⟩ := hev.exists_oneSidedComplexity_le
      obtain ⟨n, hn⟩ := hcomp B; exact (hB n).not_gt hn)
    ht hpref hratio htend

/-! ### 5. Base Cases and Hypothesis-Sharpness Witnesses -/

/-- **Rational stammering witness**: the constant digit sequence `a k = 1` in base `b = 2` with
`u n = []`, `v n = List.replicate (n + 1) 1`, and exponent `t = 2` satisfies all hypotheses of
`Real.exists_rat_or_transcendental_tsum_of_stammering` and sums to the rational number `1 : ℚ`,
witnessing that the rational branch of the dichotomy cannot be omitted without excluding periodic
expansions. -/
theorem stammering_rat_witness_const_one :
    let a : ℕ → ℤ := fun _ ↦ 1
    let u : ℕ → List ℤ := fun _ ↦ []
    let v : ℕ → List ℤ := fun n ↦ List.replicate (n + 1) 1
    (∀ k : ℕ, |a k| ≤ (1 : ℤ)) ∧
      (∀ n : ℕ, u n ++ (v n).fractionalPower 2 <+:
        List.infPrefix a ((u n).length + ((v n).fractionalPower 2).length)) ∧
      (∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ 0) ∧
      Tendsto (fun n : ℕ ↦ (v n).length) atTop atTop ∧
      (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1)) = ((1 : ℚ) : ℝ) := by
  refine ⟨fun _ ↦ by simp, fun n ↦ ?_, fun n ↦ by simp, ?_, ?_⟩
  · simp only [List.nil_append, List.fractionalPower_two, List.length_nil, Nat.zero_add,
      List.length_replicate, ← List.replicate_add]
    suffices heq : List.replicate (n + 1 + (n + 1)) (1 : ℤ) =
        List.infPrefix (fun _ : ℕ ↦ (1 : ℤ)) (n + 1 + (n + 1)) from heq ▸ List.prefix_rfl
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  · simp only [List.length_replicate]; exact (strictMono_id.add_const 1).tendsto_atTop
  · have hrew : (fun k : ℕ ↦ ((1 : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [Int.cast_one, pow_succ', one_div_pow]; field_simp
    rw [hrew, tsum_mul_left, tsum_geometric_two, Rat.cast_one]; norm_num

private lemma sqrt_two_bounds : 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 :=
  ⟨Real.sqrt_pos.mpr (by norm_num), by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma sqrt_two_div_eight_mem_Ico : Real.sqrt 2 / 8 ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by linarith [sqrt_two_bounds.1], by linarith [sqrt_two_bounds.2]⟩

private lemma greedyDigit_two_sqrt_two_div_eight_zero :
    greedyDigit 2 (Real.sqrt 2 / 8) 0 = 0 := by
  rw [greedyDigit_zero, Int.floor_eq_iff]
  simp only [Nat.cast_ofNat, Int.cast_zero, zero_add]
  exact ⟨by linarith [sqrt_two_bounds.1], by linarith [sqrt_two_bounds.2]⟩

private lemma greedyDigit_two_sqrt_two_div_eight_one :
    greedyDigit 2 (Real.sqrt 2 / 8) 1 = 0 := by
  have hfl0 : ⌊((2 : ℕ) : ℝ) * (Real.sqrt 2 / 8)⌋ = 0 := by
    simpa only [greedyDigit_zero] using greedyDigit_two_sqrt_two_div_eight_zero
  rw [greedyDigit_def, greedyRem_succ, greedyRem_zero, Int.fract, hfl0, Int.cast_zero, sub_zero,
    Int.floor_eq_iff]
  simp only [Nat.cast_ofNat, Int.cast_zero, zero_add]
  exact ⟨by linarith [sqrt_two_bounds.1], by linarith [sqrt_two_bounds.2]⟩

private lemma irrational_sqrt_two_div_eight : Irrational (Real.sqrt 2 / 8) := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨8 * q, by push_cast; linarith [hq.symm]⟩

private lemma isAlgebraic_sqrt_two_div_eight : IsAlgebraic ℚ (Real.sqrt 2 / 8) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (1 / 32 : ℚ),
    (Polynomial.monic_X_pow_sub_C (1 / 32 : ℚ) (by decide : 2 ≠ 0)).ne_zero, ?_⟩
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Sharpness of `|v n| → ∞` (constant-length counterexample)**: the greedy binary digit sequence
`a = greedyDigit 2 (√2 / 8)` has digits in `{0, 1}` starting with `0, 0`, so choosing `b = 2`,
`t = 2 > 1`, `u n = []`, and constant-length `v n = [0]` (`|v n| = 1`) satisfies every hypothesis
of `Real.exists_rat_or_transcendental_tsum_of_stammering` except `|v n| → ∞`, yet
`∑' k : ℕ, (a k : ℝ) / 2 ^ (k + 1) = √2 / 8` is irrational and algebraic over `ℚ` (neither rational
nor transcendental). -/
theorem not_rat_or_transcendental_stammering_const_length :
    let a : ℕ → ℤ := greedyDigit 2 (Real.sqrt 2 / 8)
    let u : ℕ → List ℤ := fun _ ↦ []
    let v : ℕ → List ℤ := fun _ ↦ [0]
    (∀ k : ℕ, a k = 0 ∨ a k = 1) ∧
      (∀ k : ℕ, |a k| ≤ (1 : ℤ)) ∧
      (∀ n : ℕ, (v n).length = 1) ∧
      (∀ n : ℕ, u n ++ (v n).fractionalPower 2 <+:
        List.infPrefix a ((u n).length + ((v n).fractionalPower 2).length)) ∧
      (∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ 0) ∧
      (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1)) = Real.sqrt 2 / 8 ∧
      ¬ ((∃ q : ℚ, (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1)) = (q : ℝ)) ∨
          Transcendental ℚ (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1))) := by
  have h01 := greedyDigit_two_eq_zero_or_one sqrt_two_div_eight_mem_Ico
  have htsum : (∑' k : ℕ, (greedyDigit 2 (Real.sqrt 2 / 8) k : ℝ) / (2 : ℝ) ^ (k + 1)) =
      Real.sqrt 2 / 8 := by simpa using tsum_greedyDigit_div_pow_succ (by decide : 2 ≤ 2) _
  refine ⟨h01, fun k ↦ by rcases h01 k with h | h <;> simp [h], fun _ ↦ rfl, fun _ ↦ ?_,
    fun _ ↦ by simp, htsum, ?_⟩
  · simp only [List.nil_append, List.fractionalPower_two, List.length_nil, Nat.zero_add,
      List.cons_append, List.length_cons]
    have hp2 : List.infPrefix (greedyDigit 2 (Real.sqrt 2 / 8)) 2 = [0, 0] := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, List.infPrefix_succ, List.infPrefix_one,
        greedyDigit_two_sqrt_two_div_eight_zero, greedyDigit_two_sqrt_two_div_eight_one]
      rfl
    rw [hp2]
  · rw [htsum]
    rintro (⟨q, hq⟩ | htrans)
    · exact irrational_sqrt_two_div_eight ⟨q, hq.symm⟩
    · exact htrans isAlgebraic_sqrt_two_div_eight

/-- **Sharpness of `1 < t` (`t = 1` counterexample)**: with `a = greedyDigit 2 (√2 / 8)`, `b = 2`,
`u n = []`, `v n = List.infPrefix a (n + 1)` (`|v n| = n + 1 → ∞`), and `t = 1`, every hypothesis of
`Real.exists_rat_or_transcendental_tsum_of_stammering` except `1 < t` holds, yet the sum `√2 / 8`
is neither rational nor transcendental over `ℚ`. -/
theorem not_rat_or_transcendental_stammering_exp_one :
    let a : ℕ → ℤ := greedyDigit 2 (Real.sqrt 2 / 8)
    let u : ℕ → List ℤ := fun _ ↦ []
    let v : ℕ → List ℤ := fun n ↦ List.infPrefix a (n + 1)
    (∀ k : ℕ, |a k| ≤ (1 : ℤ)) ∧
      (∀ n : ℕ, u n ++ (v n).fractionalPower 1 <+:
        List.infPrefix a ((u n).length + ((v n).fractionalPower 1).length)) ∧
      (∀ n : ℕ, ((u n).length : ℝ) / ((v n).length : ℝ) ≤ 0) ∧
      Tendsto (fun n : ℕ ↦ (v n).length) atTop atTop ∧
      ¬ ((∃ q : ℚ, (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1)) = (q : ℝ)) ∨
          Transcendental ℚ (∑' k : ℕ, (a k : ℝ) / (2 : ℝ) ^ (k + 1))) := by
  have h01 := greedyDigit_two_eq_zero_or_one sqrt_two_div_eight_mem_Ico
  have htsum : (∑' k : ℕ, (greedyDigit 2 (Real.sqrt 2 / 8) k : ℝ) / (2 : ℝ) ^ (k + 1)) =
      Real.sqrt 2 / 8 := by simpa using tsum_greedyDigit_div_pow_succ (by decide : 2 ≤ 2) _
  refine ⟨fun k ↦ by rcases h01 k with h | h <;> simp [h],
    fun n ↦ by simp, fun n ↦ by simp, ?_, ?_⟩
  · simp only [List.length_infPrefix]; exact (strictMono_id.add_const 1).tendsto_atTop
  · rw [htsum]
    rintro (⟨q, hq⟩ | htrans)
    · exact irrational_sqrt_two_div_eight ⟨q, hq.symm⟩
    · exact htrans isAlgebraic_sqrt_two_div_eight

end Real

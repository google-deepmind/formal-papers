/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.NumberTheory.NormalNumber.Basic

/-!
# Base-`b` Disjunctive and Absolutely Disjunctive Real Numbers

This module builds on `PaperLib.Combinatorics.Words.Bifix` and
`PaperLib.NumberTheory.NormalNumber.Basic` to develop the theory of base-`b` disjunctive (also
called rich or lexicon) real numbers and absolutely disjunctive real numbers, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Predicates and characterizations (`PaperLib.Real`)**: `PaperLib.Real.IsDisjunctiveInBase`
   asserts that `2 ≤ b` and every finite base-`b` word `w : Fin n → Fin b` occurs in the
   post-radix greedy base-`b` expansion of `Int.fract x`, with equivalent formulations via
   `Real.digits`, `List.IsFactorOfInf`, and positive `Real.wordCount`;
   `PaperLib.Real.IsDisjunctive` requires base-`b` disjunctiveness in every integer base `b ≥ 2`.
2. **Translation invariance and infinitely many disjoint occurrences**: integer translation
   invariance for both predicates, arbitrarily late occurrences
   (`PaperLib.Real.IsDisjunctiveInBase.exists_ge_occurrence`), and an infinite sequence of pairwise
   disjoint occurrences (`PaperLib.Real.IsDisjunctiveInBase.exists_disjoint_occurrences`) of every
   finite word.
3. **Normality implies disjunctiveness**: every base-`b` normal real number is base-`b`
   disjunctive (`PaperLib.Real.IsNormalInBase.isDisjunctiveInBase`), and every absolutely normal
   real number is disjunctive in all bases (`PaperLib.Real.IsAbsolutelyNormal.isDisjunctive`).
4. **Full Lebesgue measure**: using the exact binomial digit-count measure formula from
   `PaperLib.NumberTheory.NormalNumber.Cylinders` and base-power block grouping, Lebesgue almost
   every real number is disjunctive in any fixed base `b ≥ 2` and indeed disjunctive in every
   integer base `b ≥ 2` (`PaperLib.Real.ae_isDisjunctiveInBase`, `PaperLib.Real.ae_isDisjunctive`).
5. **Rational obstructions and non-vacuity**: no real number with an eventually periodic
   base-`b` expansion—in particular no rational number—is disjunctive in any base
   (`PaperLib.Real.not_isDisjunctiveInBase_of_isEventuallyPeriodicDigits`,
   `PaperLib.Real.not_isDisjunctiveInBase_of_rat`, `PaperLib.Real.not_isDisjunctive_of_rat`,
   `PaperLib.Real.not_isDisjunctive_zero`), whereas absolutely disjunctive real numbers exist
   (`PaperLib.Real.exists_isDisjunctive`).

## Main definitions

* `PaperLib.Real.IsDisjunctiveInBase`: base-`b` disjunctiveness predicate for real numbers.
* `PaperLib.Real.IsDisjunctive`: absolute disjunctiveness predicate across all bases `b ≥ 2`.

## Main results

* `PaperLib.Real.isDisjunctiveInBase_def`, `PaperLib.Real.isDisjunctiveInBase_iff`,
  `PaperLib.Real.IsDisjunctiveInBase.two_le`, `PaperLib.Real.not_isDisjunctiveInBase_of_lt_two`,
  `PaperLib.Real.isDisjunctiveInBase_iff_exists_wordCount_pos`,
  `PaperLib.Real.isDisjunctiveInBase_iff_digits`,
  `PaperLib.Real.isDisjunctiveInBase_iff_isFactorOfInf`, `PaperLib.Real.isDisjunctive_def`,
  `PaperLib.Real.isDisjunctive_iff`, `PaperLib.Real.IsDisjunctive.isDisjunctiveInBase`:
  characterizations and basic structural consequences of disjunctiveness.
* `PaperLib.Real.isDisjunctiveInBase_add_intCast_iff`,
  `PaperLib.Real.isDisjunctiveInBase_intCast_add_iff`,
  `PaperLib.Real.isDisjunctive_add_intCast_iff`, `PaperLib.Real.isDisjunctive_intCast_add_iff`,
  `PaperLib.Real.IsDisjunctiveInBase.exists_ge_occurrence`,
  `PaperLib.Real.IsDisjunctiveInBase.exists_disjoint_occurrences`:
  integer translation invariance, arbitrarily late occurrences, and pairwise disjoint occurrences.
* `PaperLib.Real.IsNormalInBase.isDisjunctiveInBase`,
  `PaperLib.Real.IsAbsolutelyNormal.isDisjunctive`: normality implies disjunctiveness.
* `PaperLib.Real.volume_Ico_forall_digits_ne_eq_zero`,
  `PaperLib.Real.volume_Ico_not_isDisjunctiveInBase_eq_zero`,
  `PaperLib.Real.volume_not_isDisjunctiveInBase_eq_zero`,
  `PaperLib.Real.ae_isDisjunctiveInBase`, `PaperLib.Real.volume_not_isDisjunctive_eq_zero`,
  `PaperLib.Real.ae_isDisjunctive`: zero-measure exceptional sets and full Lebesgue measure.
* `PaperLib.Real.not_isDisjunctiveInBase_of_isEventuallyPeriodicDigits`,
  `PaperLib.Real.not_isDisjunctiveInBase_of_rat`, `PaperLib.Real.not_isDisjunctive_of_rat`,
  `PaperLib.Real.not_isDisjunctive_zero`, `PaperLib.Real.exists_isDisjunctive`:
  eventual-periodicity and rational obstructions together with existence of absolutely disjunctive
  reals.

## References

* É. Borel, *Les probabilités dénombrables et leurs applications arithmétiques*,
  Rend. Circ. Mat. Palermo **27** (1909), 247–271, doi:10.1007/bf03019651.
* D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
* A. H. Copeland and P. Erdős, *Note on normal numbers*,
  Bull. Amer. Math. Soc. **52** (1946), no. 10, 857–860, doi:10.1090/s0002-9904-1946-08657-7.
* W. Schmidt, *On normal numbers*,
  Pacific J. Math. **10** (1960), no. 2, 661–672, doi:10.2140/pjm.1960.10.661.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
* G. Harman, *Metric Number Theory*, London Math. Soc. Monogr. (N.S.) **18**,
  Oxford Univ. Press, 1998, doi:10.1093/oso/9780198500834.001.0001.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia Math. Appl. **90**,
  Cambridge Univ. Press, 2002, doi:10.1017/cbo9781107326019.
* C. Evans Hedges, *$x$ Plays Pokemon, for Almost-Every $x$*, arXiv:2512.23143 (2025) (source
  licensed under CC0 1.0).

## Tags

disjunctive number, absolutely disjunctive, normal number, base-b digits, Lebesgue measure
-/

public section

open Real

namespace PaperLib.Real

/-! ### Predicates and equivalent characterizations -/

section DisjunctivePredicates

/-- A real number `x` is *disjunctive in base `b`* if `2 ≤ b` and every finite word
`w : Fin n → Fin b` occurs consecutively in the post-radix greedy base-`b` expansion of
`Int.fract x`. -/
@[expose]
def IsDisjunctiveInBase (b : ℕ) (x : ℝ) : Prop :=
  2 ≤ b ∧
    ∀ (n : ℕ) (w : Fin n → Fin b),
      ∃ i : ℕ, ∀ t : Fin n, ⌊Int.fract x * (b : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % b = (w t : ℕ)

/-- Definitional expansion of `PaperLib.Real.IsDisjunctiveInBase`. -/
theorem isDisjunctiveInBase_def (b : ℕ) (x : ℝ) :
    IsDisjunctiveInBase b x =
      (2 ≤ b ∧
        ∀ (n : ℕ) (w : Fin n → Fin b),
          ∃ i : ℕ, ∀ t : Fin n,
            ⌊Int.fract x * (b : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % b = (w t : ℕ)) :=
  rfl

/-- Characterization of `PaperLib.Real.IsDisjunctiveInBase b x`. -/
@[grind =]
theorem isDisjunctiveInBase_iff {b : ℕ} {x : ℝ} :
    IsDisjunctiveInBase b x ↔
      2 ≤ b ∧
        ∀ (n : ℕ) (w : Fin n → Fin b),
          ∃ i : ℕ, ∀ t : Fin n,
            ⌊Int.fract x * (b : ℝ) ^ (i + (t : ℕ) + 1)⌋₊ % b = (w t : ℕ) :=
  Iff.rfl

/-- Any base in which a real number is disjunctive satisfies `2 ≤ b`. -/
theorem IsDisjunctiveInBase.two_le {b : ℕ} {x : ℝ} (h : IsDisjunctiveInBase b x) : 2 ≤ b :=
  h.1

/-- No real number is disjunctive in a base `b < 2`. -/
theorem not_isDisjunctiveInBase_of_lt_two {b : ℕ} (hb : b < 2) (x : ℝ) :
    ¬ IsDisjunctiveInBase b x :=
  fun h ↦ hb.not_ge h.two_le

/-- Characterization of `PaperLib.Real.IsDisjunctiveInBase b x` via positivity of
`Real.wordCount`. -/
theorem isDisjunctiveInBase_iff_exists_wordCount_pos {b : ℕ} {x : ℝ} :
    IsDisjunctiveInBase b x ↔
      2 ≤ b ∧ ∀ (n : ℕ) (w : Fin n → Fin b), ∃ N : ℕ, 0 < wordCount b x w N := by
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ forall_congr' fun w ↦ ?_
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [wordCount_def, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩⟩
  · rintro ⟨N, hN⟩
    rw [wordCount_def, Finset.card_pos] at hN
    obtain ⟨i, hi⟩ := hN
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Characterization of `PaperLib.Real.IsDisjunctiveInBase b x` via `Real.digits` whenever
`[NeZero b]`. -/
theorem isDisjunctiveInBase_iff_digits {b : ℕ} [NeZero b] {x : ℝ} :
    IsDisjunctiveInBase b x ↔
      2 ≤ b ∧
        ∀ (n : ℕ) (w : Fin n → Fin b),
          ∃ i : ℕ, ∀ t : Fin n, digits (Int.fract x) b (i + (t : ℕ)) = w t := by
  rw [isDisjunctiveInBase_iff_exists_wordCount_pos]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ forall_congr' fun w ↦ ?_
  constructor
  · rintro ⟨N, hN⟩
    rw [wordCount_eq_card_digits, Finset.card_pos] at hN
    obtain ⟨i, hi⟩ := hN
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [wordCount_eq_card_digits, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩⟩

/-- Characterization of `PaperLib.Real.IsDisjunctiveInBase b x` via `List.IsFactorOfInf` on
`Real.digits (Int.fract x) b`. -/
theorem isDisjunctiveInBase_iff_isFactorOfInf {b : ℕ} [NeZero b] {x : ℝ} :
    IsDisjunctiveInBase b x ↔
      2 ≤ b ∧ ∀ w : List (Fin b), List.IsFactorOfInf w (digits (Int.fract x) b) := by
  rw [isDisjunctiveInBase_iff_digits]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h n w ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h w.length (fun t : Fin w.length ↦ w[t.val])
    refine ⟨i, List.ext_getElem (List.length_infSlice _ _ _) fun j hj1 hj2 ↦ ?_⟩
    rw [List.getElem_infSlice]
    exact hi ⟨j, hj2⟩
  · obtain ⟨i, hi⟩ := h (List.ofFn w)
    refine ⟨i, fun t ↦ ?_⟩
    have hget := congrArg (fun l : List (Fin b) ↦ l[t.val]?) hi
    rw [List.length_ofFn, List.getElem?_infSlice, List.getElem?_ofFn] at hget
    simp only [t.isLt, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hget
    exact hget

/-- A real number `x` is *(absolutely) disjunctive* if it is disjunctive in every integer base
`b ≥ 2`. -/
@[expose]
def IsDisjunctive (x : ℝ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → IsDisjunctiveInBase b x

/-- Definitional expansion of `PaperLib.Real.IsDisjunctive`. -/
theorem isDisjunctive_def (x : ℝ) :
    IsDisjunctive x = ∀ b : ℕ, 2 ≤ b → IsDisjunctiveInBase b x :=
  rfl

/-- Characterization of `PaperLib.Real.IsDisjunctive x`. -/
@[grind =]
theorem isDisjunctive_iff {x : ℝ} :
    IsDisjunctive x ↔ ∀ b : ℕ, 2 ≤ b → IsDisjunctiveInBase b x :=
  Iff.rfl

/-- Extracting base-`b` disjunctiveness from `PaperLib.Real.IsDisjunctive`. -/
theorem IsDisjunctive.isDisjunctiveInBase {x : ℝ} (hx : IsDisjunctive x) {b : ℕ} (hb : 2 ≤ b) :
    IsDisjunctiveInBase b x :=
  hx b hb

end DisjunctivePredicates

/-! ### Translation invariance and infinitely many disjoint occurrences -/

section InvarianceAndOccurrences

/-- Base-`b` disjunctiveness is invariant under right translation by an integer. -/
@[simp]
theorem isDisjunctiveInBase_add_intCast_iff (b : ℕ) (x : ℝ) (z : ℤ) :
    IsDisjunctiveInBase b (x + (z : ℝ)) ↔ IsDisjunctiveInBase b x := by
  simp only [isDisjunctiveInBase_iff, Int.fract_add_intCast]

/-- Base-`b` disjunctiveness is invariant under left translation by an integer. -/
theorem isDisjunctiveInBase_intCast_add_iff (b : ℕ) (z : ℤ) (x : ℝ) :
    IsDisjunctiveInBase b ((z : ℝ) + x) ↔ IsDisjunctiveInBase b x := by
  rw [add_comm, isDisjunctiveInBase_add_intCast_iff]

/-- Absolute disjunctiveness is invariant under right translation by an integer. -/
@[simp]
theorem isDisjunctive_add_intCast_iff (x : ℝ) (z : ℤ) :
    IsDisjunctive (x + (z : ℝ)) ↔ IsDisjunctive x := by
  simp only [isDisjunctive_iff, isDisjunctiveInBase_add_intCast_iff]

/-- Absolute disjunctiveness is invariant under left translation by an integer. -/
theorem isDisjunctive_intCast_add_iff (z : ℤ) (x : ℝ) :
    IsDisjunctive ((z : ℝ) + x) ↔ IsDisjunctive x := by
  rw [add_comm, isDisjunctive_add_intCast_iff]

/-- Every finite word `w : List (Fin b)` occurs in the greedy base-`b` digits of a base-`b`
disjunctive real number at some starting index `i ≥ N`. -/
theorem IsDisjunctiveInBase.exists_ge_occurrence {b : ℕ} [NeZero b] {x : ℝ}
    (hx : IsDisjunctiveInBase b x) (w : List (Fin b)) (N : ℕ) :
    ∃ i : ℕ, N ≤ i ∧ List.infSlice (digits (Int.fract x) b) i w.length = w := by
  let d : Fin b := ⟨0, NeZero.pos b⟩
  let u : List (Fin b) := List.replicate N d ++ w
  obtain ⟨j, hj⟩ := (isDisjunctiveInBase_iff_isFactorOfInf.mp hx).2 u
  refine ⟨j + N, Nat.le_add_left N j, ?_⟩
  have hdrop := congrArg (List.drop N) hj
  rw [List.infSlice_drop] at hdrop
  have hlen : u.length - N = w.length := by
    simp only [u, List.length_append, List.length_replicate, Nat.add_sub_cancel_left]
  rw [hlen] at hdrop
  simpa only [u, List.drop_left' (List.length_replicate)] using hdrop

/-- Every finite word `w : List (Fin b)` admits an infinite sequence of pairwise non-overlapping
occurrences in the greedy base-`b` digits of a base-`b` disjunctive real number. -/
theorem IsDisjunctiveInBase.exists_disjoint_occurrences {b : ℕ} [NeZero b] {x : ℝ}
    (hx : IsDisjunctiveInBase b x) (w : List (Fin b)) :
    ∃ t : ℕ → ℕ, (∀ k : ℕ, t k + w.length ≤ t (k + 1)) ∧
      (∀ k : ℕ, List.infSlice (digits (Int.fract x) b) (t k) w.length = w) := by
  let next (N : ℕ) : ℕ := (hx.exists_ge_occurrence w N).choose
  have hnext_ge (N : ℕ) : N ≤ next N := (hx.exists_ge_occurrence w N).choose_spec.1
  have hnext_eq (N : ℕ) : List.infSlice (digits (Int.fract x) b) (next N) w.length = w :=
    (hx.exists_ge_occurrence w N).choose_spec.2
  let t : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + w.length))
  refine ⟨t, fun k ↦ hnext_ge (t k + w.length), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_eq 0
  | succ k => exact hnext_eq (t k + w.length)

end InvarianceAndOccurrences

/-! ### Normality implies disjunctiveness -/

section FromNormality

/-- Every real number normal in base `b` is disjunctive in base `b`. -/
theorem IsNormalInBase.isDisjunctiveInBase {b : ℕ} {x : ℝ} (hx : IsNormalInBase b x) :
    IsDisjunctiveInBase b x := by
  rw [isDisjunctiveInBase_iff_exists_wordCount_pos]
  have hb : 1 < b := hx.one_lt
  refine ⟨by omega, fun n w ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 / (b : ℝ) ^ n := by positivity
  obtain ⟨N, hN⟩ := ((hx.tendsto_wordCount_div w).eventually (Ioi_mem_nhds hpos)).exists
  refine ⟨N, ?_⟩
  by_contra h0
  have hzero : wordCount b x w N = 0 := by omega
  simp only [hzero, Nat.cast_zero, zero_div, lt_self_iff_false] at hN

/-- Every absolutely normal real number is disjunctive in every integer base `b ≥ 2`. -/
theorem IsAbsolutelyNormal.isDisjunctive {x : ℝ} (hx : IsAbsolutelyNormal x) :
    IsDisjunctive x :=
  fun _ hb ↦ IsNormalInBase.isDisjunctiveInBase (hx.isNormalInBase (by omega))

end FromNormality

/-! ### Full Lebesgue measure of disjunctive real numbers -/

section FullMeasure

/-- For every integer base `r > 1` and every digit `d : Fin r`, the set of reals in `[0, 1)` whose
greedy base-`r` digit sequence omits `d` completely has Lebesgue measure zero. -/
theorem volume_Ico_forall_digits_ne_eq_zero {r : ℕ} [NeZero r] (hr : 1 < r) (d : Fin r) :
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | ∀ i : ℕ, digits x r i ≠ d} = 0 := by
  let S : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ∀ i : ℕ, digits x r i ≠ d}
  let q : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hle : ∀ k : ℕ, MeasureTheory.volume S ≤ ENNReal.ofReal (q ^ k) := fun k ↦ by
    have hsub :
        S ⊆ {x ∈ Set.Ico (0 : ℝ) 1 |
          ((Finset.range k).filter (fun i ↦ digits x r i = d)).card = 0} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ ↦ hx.2 i
    have hvol := volume_Ico_digit_count_eq hr d k 0
    have hpow : (k.choose 0 : ℝ) * ((r : ℝ) - 1) ^ (k - 0) / (r : ℝ) ^ k = q ^ k := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, q, div_pow]
    rw [hpow] at hvol
    exact (MeasureTheory.measure_mono hsub).trans_eq hvol
  have htend : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (q ^ k)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt)
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle)

/-- For every integer base `b ≥ 2`, the set of non-base-`b`-disjunctive reals in `[0, 1)` has
Lebesgue measure zero. -/
theorem volume_Ico_not_isDisjunctiveInBase_eq_zero {b : ℕ} (hb : 2 ≤ b) :
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | ¬ IsDisjunctiveInBase b x} = 0 := by
  have hb1 : 1 < b := by omega
  have : NeZero b := ⟨by omega⟩
  have hsub :
      {x ∈ Set.Ico (0 : ℝ) 1 | ¬ IsDisjunctiveInBase b x} ⊆
        ⋃ (n : ℕ) (w : Fin (n + 1) → Fin b),
          {x ∈ Set.Ico (0 : ℝ) 1 |
            ∀ j : ℕ, digits x (b ^ (n + 1)) j ≠ Fin.radixBlockEquiv b (n + 1) w} := by
    intro x hx
    rcases hx with ⟨hxIco, hndisj⟩
    rw [isDisjunctiveInBase_iff_digits] at hndisj
    push Not at hndisj
    obtain ⟨m, w, hw⟩ := hndisj hb
    cases m with
    | zero =>
      obtain ⟨t, _⟩ := hw 0
      exact Fin.elim0 t
    | succ n =>
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨w, hxIco, fun j hj ↦ ?_⟩⟩
      have hfract : Int.fract x = x := Int.fract_eq_self.mpr hxIco
      have hblk := digits_fract_pow_mul_pow hb1 (Nat.succ_pos n) x 0 j
      simp only [pow_zero, one_mul, add_zero, hfract] at hblk
      rw [hblk] at hj
      have heq := (Fin.radixBlockEquiv b (n + 1)).injective hj
      obtain ⟨t, ht⟩ := hw (j * (n + 1))
      rw [hfract] at ht
      exact ht (congrFun heq t)
  refine MeasureTheory.measure_mono_null hsub ?_
  refine MeasureTheory.measure_iUnion_null fun n ↦ MeasureTheory.measure_iUnion_null fun w ↦ ?_
  have hbn : 1 < b ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hb1
  have : NeZero (b ^ (n + 1)) := ⟨by omega⟩
  exact volume_Ico_forall_digits_ne_eq_zero hbn (Fin.radixBlockEquiv b (n + 1) w)

/-- For every integer base `b ≥ 2`, the set of non-base-`b`-disjunctive real numbers has Lebesgue
measure zero. -/
theorem volume_not_isDisjunctiveInBase_eq_zero {b : ℕ} (hb : 2 ≤ b) :
    MeasureTheory.volume {x : ℝ | ¬ IsDisjunctiveInBase b x} = 0 := by
  let S : Set ℝ := {y ∈ Set.Ico (0 : ℝ) 1 | ¬ IsDisjunctiveInBase b y}
  have hsub : {x : ℝ | ¬ IsDisjunctiveInBase b x} ⊆ ⋃ z : ℤ, (fun y : ℝ ↦ y + (-z : ℝ)) ⁻¹' S := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌊x⌋, ?_⟩
    have hshift : x + (-(⌊x⌋ : ℤ) : ℝ) = Int.fract x := by
      rw [Int.fract]
      ring
    change x + (-(⌊x⌋ : ℤ) : ℝ) ∈ S
    rw [hshift]
    refine ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, fun hdisj ↦ hx ?_⟩
    have hadd := (isDisjunctiveInBase_add_intCast_iff b (Int.fract x) ⌊x⌋).mpr hdisj
    rwa [add_comm, Int.floor_add_fract] at hadd
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun z ↦ ?_)
  rw [MeasureTheory.measure_preimage_add_right]
  exact volume_Ico_not_isDisjunctiveInBase_eq_zero hb

/-- Lebesgue almost every real number is disjunctive in any fixed integer base `b ≥ 2`. -/
theorem ae_isDisjunctiveInBase {b : ℕ} (hb : 2 ≤ b) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDisjunctiveInBase b x := by
  rw [MeasureTheory.ae_iff]
  exact volume_not_isDisjunctiveInBase_eq_zero hb

/-- Lebesgue almost every real number is disjunctive in every integer base `b ≥ 2`. -/
theorem ae_isDisjunctive :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, IsDisjunctive x := by
  have h : ∀ᵐ x : ℝ ∂MeasureTheory.volume, ∀ b : ℕ, 2 ≤ b → IsDisjunctiveInBase b x := by
    refine MeasureTheory.ae_all_iff.mpr fun b ↦ ?_
    by_cases hb : 2 ≤ b
    · exact (ae_isDisjunctiveInBase hb).mono fun _ hx _ ↦ hx
    · exact Filter.Eventually.of_forall fun _ hle ↦ False.elim (hb hle)
  exact h

/-- The set of real numbers that fail to be disjunctive in at least one integer base `b ≥ 2` has
Lebesgue measure zero. -/
theorem volume_not_isDisjunctive_eq_zero :
    MeasureTheory.volume {x : ℝ | ¬ IsDisjunctive x} = 0 :=
  MeasureTheory.ae_iff.mp ae_isDisjunctive

end FullMeasure

/-! ### Rational obstructions and existence -/

section ObstructionsAndWitnesses

/-- No real number whose greedy base-`b` digit sequence is eventually periodic is disjunctive in
base `b`. -/
theorem not_isDisjunctiveInBase_of_isEventuallyPeriodicDigits {b : ℕ} [NeZero b] {x : ℝ}
    (hper : IsEventuallyPeriodicDigits (digits (Int.fract x) b)) :
    ¬ IsDisjunctiveInBase b x := by
  intro hdisj
  -- Step 1: Extract the eventual period `(N₀, p)` and shift-periodicity `a (n + q * p) = a n`.
  have hb : 2 ≤ b := hdisj.two_le
  obtain ⟨N₀, p, hp, hstep⟩ := isEventuallyPeriodicDigits_iff.mp hper
  set a : ℕ → Fin b := digits (Int.fract x) b
  have hmul : ∀ n q : ℕ, N₀ ≤ n → a (n + q * p) = a n := by
    intro n q hn
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show n + (q + 1) * p = (n + q * p) + p by ring, hstep (n + q * p) (by omega), ih]
  let d₀ : Fin b := ⟨0, by omega⟩
  let d₁ : Fin b := ⟨1, by omega⟩
  have hd_ne : d₀ ≠ d₁ := by
    intro heq
    have := congrArg Fin.val heq
    simp [d₀, d₁] at this
  -- Step 2: If the period block is all `0`, contradict a late occurrence of `[1]`.
  by_cases hall : ∀ r : ℕ, r < p → a (N₀ + r) = d₀
  · obtain ⟨i, hi_ge, hi_eq⟩ := hdisj.exists_ge_occurrence [d₁] N₀
    have hval : a i = d₁ := by
      have hget := congrArg (fun l : List (Fin b) ↦ l[0]?) hi_eq
      simpa only [List.length_singleton, List.infSlice_one, List.getElem?_cons_zero,
        Option.some.injEq] using hget
    let k : ℕ := i - N₀
    have hdiv : i = (N₀ + k % p) + (k / p) * p := by
      have hk : p * (k / p) + k % p = k := Nat.div_add_mod k p
      have hcomm : (k / p) * p = p * (k / p) := Nat.mul_comm _ _
      omega
    have hai : a i = d₀ := by
      rw [hdiv, hmul (N₀ + k % p) (k / p) (Nat.le_add_right N₀ _)]
      exact hall (k % p) (Nat.mod_lt k hp)
    exact hd_ne (hai.symm.trans hval)
  -- Step 3: Otherwise some `a (N₀ + r) ≠ 0`, which must collide with a late `0^p` block.
  · push Not at hall
    obtain ⟨r, hr_lt, hr_ne⟩ := hall
    obtain ⟨i, hi_ge, hi_eq⟩ := hdisj.exists_ge_occurrence (List.replicate p d₀) N₀
    have hslice : ∀ j : ℕ, j < p → a (i + j) = d₀ := fun j hj ↦ by
      have hget := congrArg (fun l : List (Fin b) ↦ l[j]?) hi_eq
      rw [List.length_replicate, List.getElem?_infSlice, List.getElem?_replicate] at hget
      simp only [hj, ↓reduceIte, Option.some.injEq] at hget
      exact hget
    let k : ℕ := i - N₀
    have hk_mod : k % p < p := Nat.mod_lt k hp
    have hk_div : p * (k / p) + k % p = k := Nat.div_add_mod k p
    have hcomm : (k / p) * p = p * (k / p) := Nat.mul_comm _ _
    have hcomm' : (k / p + 1) * p = p * (k / p) + p := by ring
    obtain ⟨j, q, hj_lt, hij⟩ : ∃ j q : ℕ, j < p ∧ i + j = (N₀ + r) + q * p := by
      by_cases hle : k % p ≤ r
      · exact ⟨r - k % p, k / p, by omega, by omega⟩
      · exact ⟨p + r - k % p, k / p + 1, by omega, by omega⟩
    have ha_eq : a (i + j) = a (N₀ + r) := by
      rw [hij]
      exact hmul (N₀ + r) q (Nat.le_add_right N₀ r)
    exact hr_ne (ha_eq.symm.trans (hslice j hj_lt))

/-- No rational real number is disjunctive in any base `b`. -/
theorem not_isDisjunctiveInBase_of_rat {b : ℕ} {x : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x) :
    ¬ IsDisjunctiveInBase b x := by
  intro hdisj
  have hb : 1 < b := by have := hdisj.two_le; omega
  have : NeZero b := ⟨by omega⟩
  exact not_isDisjunctiveInBase_of_isEventuallyPeriodicDigits
    ((isEventuallyPeriodicDigits_digits_fract_iff_rat hb x).mpr hx) hdisj

/-- No rational real number is disjunctive in all bases `b ≥ 2`. -/
theorem not_isDisjunctive_of_rat {x : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x) :
    ¬ IsDisjunctive x :=
  fun h ↦ not_isDisjunctiveInBase_of_rat hx (h.isDisjunctiveInBase le_rfl)

/-- The rational number `0` is not absolutely disjunctive. -/
theorem not_isDisjunctive_zero : ¬ IsDisjunctive (0 : ℝ) :=
  not_isDisjunctive_of_rat ⟨0, by norm_num⟩

/-- Existence of an absolutely disjunctive real number. -/
theorem exists_isDisjunctive : ∃ x : ℝ, IsDisjunctive x := by
  by_contra h
  push Not at h
  have hzero : MeasureTheory.volume (Set.univ : Set ℝ) = 0 := by
    have huniv : (Set.univ : Set ℝ) = {x : ℝ | ¬ IsDisjunctive x} := by
      ext x
      simp [h x]
    rw [huniv]
    exact volume_not_isDisjunctive_eq_zero
  have h1 : MeasureTheory.volume (Set.Ico (0 : ℝ) 1) = 0 :=
    MeasureTheory.measure_mono_null (Set.subset_univ _) hzero
  rw [volume_Ico] at h1
  norm_num at h1

end ObstructionsAndWitnesses

end PaperLib.Real

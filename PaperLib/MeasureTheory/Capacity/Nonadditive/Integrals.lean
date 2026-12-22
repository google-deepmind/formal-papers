module

public import PaperLib.MeasureTheory.Capacity.Nonadditive.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Discrete Order Statistics and Nonlinear Integrals for Monotone Set Measures

This module develops sorting-permutation upper tail sets, discrete order statistics, the
step-function survival representation, strong-null-set essential suprema, and the discrete
Choquet, Shilkret, and Sugeno integrals with respect to
`PaperLib.MeasureTheory.MonotoneMeasure` under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.permUpperSet`, `PaperLib.MeasureTheory.upperTailSet`: upper tail sets
  `{i : Fin n | m ≤ (σ.symm i).val + 1}` associated with a permutation `σ` or the canonical
  stable sort `Tuple.sort x`.
- `PaperLib.MeasureTheory.ordStat`, `PaperLib.MeasureTheory.extOrdStat`: discrete `1`-indexed
  order statistics on `Fin n` with `ordStat x 0 = 0` and extended boundary
  `extOrdStat x (n + 1) = ⊤`.
- `PaperLib.MeasureTheory.ordInterval`: half-open order-statistic intervals partitioning `ℝ≥0`.
- `PaperLib.MeasureTheory.MonotoneMeasure.essSup`,
  `PaperLib.MeasureTheory.MonotoneMeasure.choquetIntegral`,
  `PaperLib.MeasureTheory.MonotoneMeasure.shilkretIntegral`,
  `PaperLib.MeasureTheory.MonotoneMeasure.sugenoIntegral`: strong-null-set essential supremum and
  discrete Choquet, Shilkret, and Sugeno nonlinear integrals.

## Main results

- `PaperLib.MeasureTheory.comp_perm_eq_comp_sort`: uniqueness of monotone rearrangements `x ∘ σ`
  on `Fin n`.
- `PaperLib.MeasureTheory.setMax_compl_permUpperSet_eq_ordStat`,
  `PaperLib.MeasureTheory.setMax_compl_upperTailSet_eq_ordStat`,
  `PaperLib.MeasureTheory.permUpperSet_succ_eq_setOf_lt`,
  `PaperLib.MeasureTheory.permUpperSet_succ_eq_upperTailSet`: conditional-maximum bridge and
  permutation-independence of upper tail sets at strict order-statistic jump indices.
- `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun_eq_sum_range`,
  `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun_eq_sum_range_succ`: step-function expansion
  of `MonotoneMeasure.survivalFun` along order-statistic intervals.
- `PaperLib.MeasureTheory.MonotoneMeasure.mem_nullSets_essSup`,
  `PaperLib.MeasureTheory.MonotoneMeasure.choquetIntegral_indicator_eq_sum`,
  `PaperLib.MeasureTheory.MonotoneMeasure.choquetIntegral_eq_sum_of_monotone`,
  `PaperLib.MeasureTheory.MonotoneMeasure.choquetIntegral_mono_fun`,
  `PaperLib.MeasureTheory.MonotoneMeasure.shilkretIntegral_indicator_eq_sup`,
  `PaperLib.MeasureTheory.MonotoneMeasure.shilkretIntegral_eq_sup_of_monotone`,
  `PaperLib.MeasureTheory.MonotoneMeasure.sugenoIntegral_indicator_eq_sup`,
  `PaperLib.MeasureTheory.MonotoneMeasure.sugenoIntegral_eq_sup_of_monotone`: attainment of
  `essSup`, indicator-restriction and sorting-permutation invariance formulas, and monotonicity in
  both integrand and domain set.

## References

- G. Choquet, *Theory of capacities*, Annales de l'Institut Fourier, 1954,
  `doi:10.5802/aif.53`.
- D. Schmeidler, *Integral Representation Without Additivity*, Proceedings of the American
  Mathematical Society, 1986, `doi:10.1090/s0002-9939-1986-0835875-8`.
- D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, 1994,
  `doi:10.1007/978-94-017-2434-0`.
- J.-L. Marichal, *On Sugeno integral as an aggregation function*, Fuzzy Sets and Systems, 2000,
  `doi:10.1016/s0165-0114(98)00116-x`.
- E. P. Klement, R. Mesiar, and E. Pap, *A Universal Integral as Common Frame for Choquet and
  Sugeno Integral*, IEEE Transactions on Fuzzy Systems, 2010,
  `doi:10.1109/tfuzz.2009.2039367`.
* Stanislav Basarik, Jana Borzová, Lenka Halčinová, *Survival functions versus conditional
  aggregation-based survival functions on discrete space*, arXiv:2103.05627 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal ENNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Sorting Permutations, Upper Tail Sets, and Order Statistics on `Fin n` -/

section OrderStatistics

/-- The `m`-th (`1`-indexed) *upper tail set* `{i : Fin n | m ≤ (σ.symm i).val + 1}` associated
with a permutation `σ : Equiv.Perm (Fin n)`. -/
def permUpperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) : Set (Fin n) :=
  {i : Fin n | m ≤ (σ.symm i).val + 1}

/-- Definitional unfolding of `PaperLib.MeasureTheory.permUpperSet`. -/
lemma permUpperSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    permUpperSet σ m = {i : Fin n | m ≤ (σ.symm i).val + 1} := by rfl

@[simp, grind =] lemma mem_permUpperSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {m : ℕ} {i : Fin n} :
    i ∈ permUpperSet σ m ↔ m ≤ (σ.symm i).val + 1 := Iff.rfl

@[simp] lemma permUpperSet_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permUpperSet σ 0 = Set.univ := by
  ext i; simp

@[simp] lemma permUpperSet_one {n : ℕ} (σ : Equiv.Perm (Fin n)) : permUpperSet σ 1 = Set.univ := by
  ext i; simp

/-- For `m > n`, `permUpperSet σ m` is empty. -/
@[simp] lemma permUpperSet_of_gt {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : ℕ} (h : n < m) :
    permUpperSet σ m = ∅ := by
  ext i; simp only [mem_permUpperSet_iff, mem_empty_iff_false, iff_false]
  have hi := (σ.symm i).isLt; omega

@[simp high] lemma permUpperSet_succ_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permUpperSet σ (n + 1) = ∅ := permUpperSet_of_gt σ (Nat.lt_succ_self n)

/-- Zero-indexed characterization `permUpperSet σ (k + 1) = {i | k ≤ (σ.symm i).val}`. -/
lemma permUpperSet_succ_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    permUpperSet σ (k + 1) = {i : Fin n | k ≤ (σ.symm i).val} := by ext i; simp

/-- Membership of `σ j` in `permUpperSet σ (k + 1)` reduces to `k ≤ j.val`. -/
lemma apply_mem_permUpperSet_succ_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :
    σ j ∈ permUpperSet σ (k + 1) ↔ k ≤ j.val := by simp

/-- Complement membership characterization `i ∈ (permUpperSet σ (k + 1))ᶜ ↔ (σ.symm i).val < k`. -/
lemma mem_compl_permUpperSet_succ_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {k : ℕ} {i : Fin n} :
    i ∈ (permUpperSet σ (k + 1))ᶜ ↔ (σ.symm i).val < k := by simp [permUpperSet_succ_eq]

/-- Index antitonicity of `PaperLib.MeasureTheory.permUpperSet`. -/
lemma permUpperSet_antitone {n : ℕ} (σ : Equiv.Perm (Fin n)) : Antitone (permUpperSet σ) :=
  fun _ _ hab _ hi ↦ hab.trans hi

/-- Strict nesting `permUpperSet σ (k + 1) ⊂ permUpperSet σ (j + 1)` for `j < k ≤ n`. -/
lemma permUpperSet_ssubset_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : ℕ}
    (hjk : j < k) (hkn : k ≤ n) : permUpperSet σ (k + 1) ⊂ permUpperSet σ (j + 1) := by
  refine ssubset_iff_subset_not_subset.mpr ⟨permUpperSet_antitone σ (by omega), fun hsub ↦ ?_⟩
  let idx : Fin n := ⟨j, by omega⟩
  have hkmem := hsub (by simp [idx] : σ idx ∈ permUpperSet σ (j + 1))
  rw [apply_mem_permUpperSet_succ_iff] at hkmem
  exact absurd hkmem (by simp [idx]; omega)

/-- Cardinality of `(permUpperSet σ (k + 1))ᶜ` for `k ≤ n`. -/
lemma ncard_compl_permUpperSet_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permUpperSet σ (k + 1))ᶜ.ncard = k := by
  have heq : (permUpperSet σ (k + 1))ᶜ = (σ ∘ Fin.castLE hk) '' (Set.univ : Set (Fin k)) := by
    ext i
    simp only [mem_compl_permUpperSet_succ_iff, mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun hlt ↦ ⟨⟨(σ.symm i).val, hlt⟩, by simp⟩, fun ⟨a, ha⟩ ↦ by subst ha; simp⟩
  rw [heq, Set.ncard_image_of_injective _ (σ.injective.comp (Fin.castLE_injective hk)),
    Set.ncard_univ, Nat.card_fin]

/-- Cardinality of `permUpperSet σ (k + 1)` for `k ≤ n`. -/
lemma ncard_permUpperSet_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permUpperSet σ (k + 1)).ncard = n - k := by
  have htot := Set.ncard_add_ncard_compl (permUpperSet σ (k + 1))
  rw [ncard_compl_permUpperSet_succ σ hk, Nat.card_fin] at htot; omega

/-- Canonical `m`-th (`1`-indexed) *upper tail set* of `x : Fin n → ℝ≥0`, defined via the stable
sorting permutation `Tuple.sort x`. -/
noncomputable def upperTailSet {n : ℕ} (x : Fin n → ℝ≥0) (m : ℕ) : Set (Fin n) :=
  permUpperSet (Tuple.sort x) m

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperTailSet`. -/
lemma upperTailSet_def {n : ℕ} (x : Fin n → ℝ≥0) (m : ℕ) :
    upperTailSet x m = permUpperSet (Tuple.sort x) m := by rfl

@[simp, grind =] lemma mem_upperTailSet_iff {n : ℕ} {x : Fin n → ℝ≥0} {m : ℕ} {i : Fin n} :
    i ∈ upperTailSet x m ↔ m ≤ ((Tuple.sort x).symm i).val + 1 := Iff.rfl

@[simp] lemma upperTailSet_zero {n : ℕ} (x : Fin n → ℝ≥0) : upperTailSet x 0 = Set.univ :=
  permUpperSet_zero (Tuple.sort x)

@[simp] lemma upperTailSet_one {n : ℕ} (x : Fin n → ℝ≥0) : upperTailSet x 1 = Set.univ :=
  permUpperSet_one (Tuple.sort x)

/-- For `m > n`, `upperTailSet x m` is empty. -/
@[simp] lemma upperTailSet_of_gt {n : ℕ} (x : Fin n → ℝ≥0) {m : ℕ} (h : n < m) :
    upperTailSet x m = ∅ := permUpperSet_of_gt (Tuple.sort x) h

@[simp high] lemma upperTailSet_succ_self {n : ℕ} (x : Fin n → ℝ≥0) :
    upperTailSet x (n + 1) = ∅ := permUpperSet_succ_self (Tuple.sort x)

/-- Zero-indexed characterization of `upperTailSet x (k + 1)`. -/
lemma upperTailSet_succ_eq {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) :
    upperTailSet x (k + 1) = {i : Fin n | k ≤ ((Tuple.sort x).symm i).val} :=
  permUpperSet_succ_eq (Tuple.sort x) k

/-- Complement membership characterization for `upperTailSet x (k + 1)`. -/
lemma mem_compl_upperTailSet_succ_iff {n : ℕ} {x : Fin n → ℝ≥0} {k : ℕ} {i : Fin n} :
    i ∈ (upperTailSet x (k + 1))ᶜ ↔ ((Tuple.sort x).symm i).val < k :=
  mem_compl_permUpperSet_succ_iff

/-- Antitonicity of `PaperLib.MeasureTheory.upperTailSet`. -/
lemma upperTailSet_antitone {n : ℕ} (x : Fin n → ℝ≥0) : Antitone (upperTailSet x) :=
  permUpperSet_antitone (Tuple.sort x)

/-- Strict nesting `upperTailSet x (k + 1) ⊂ upperTailSet x (j + 1)` for `j < k ≤ n`. -/
lemma upperTailSet_ssubset_of_lt {n : ℕ} (x : Fin n → ℝ≥0) {j k : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    upperTailSet x (k + 1) ⊂ upperTailSet x (j + 1) :=
  permUpperSet_ssubset_of_lt (Tuple.sort x) hjk hkn

/-- Cardinality of `upperTailSet x (k + 1)` for `k ≤ n`. -/
lemma ncard_upperTailSet_succ {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k ≤ n) :
    (upperTailSet x (k + 1)).ncard = n - k := ncard_permUpperSet_succ (Tuple.sort x) hk

/-- Cardinality of `(upperTailSet x (k + 1))ᶜ` for `k ≤ n`. -/
lemma ncard_compl_upperTailSet_succ {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k ≤ n) :
    (upperTailSet x (k + 1))ᶜ.ncard = k := ncard_compl_permUpperSet_succ (Tuple.sort x) hk

/-- Any permutation `σ` sorting `x` into nondecreasing order yields the same sorted tuple as
`Tuple.sort x`. -/
theorem comp_perm_eq_comp_sort {n : ℕ} (x : Fin n → ℝ≥0) {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) : x ∘ σ = x ∘ Tuple.sort x :=
  Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ

/-- Pointwise form of `PaperLib.MeasureTheory.comp_perm_eq_comp_sort`. -/
lemma apply_perm_eq_apply_sort {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) (i : Fin n) : x (σ i) = x (Tuple.sort x i) :=
  congrFun (comp_perm_eq_comp_sort x hσ) i

/-- The `k`-th (`1`-indexed) discrete *order statistic* of `x : Fin n → ℝ≥0`, with boundary
convention `ordStat x 0 = 0` and out-of-range fallback `0` for `k > n`. -/
noncomputable def ordStat {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  if k = 0 then 0 else if h : k - 1 < n then x (Tuple.sort x ⟨k - 1, h⟩) else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.ordStat`. -/
lemma ordStat_def {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) :
    ordStat x k =
      if k = 0 then 0 else if h : k - 1 < n then x (Tuple.sort x ⟨k - 1, h⟩) else 0 := by rfl

@[simp, grind =] lemma ordStat_zero {n : ℕ} (x : Fin n → ℝ≥0) : ordStat x 0 = 0 := by rfl

/-- Evaluation of `ordStat x (k + 1)` for `k < n`. -/
lemma ordStat_succ_of_lt {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k < n) :
    ordStat x (k + 1) = x (Tuple.sort x ⟨k, hk⟩) := by simp [ordStat_def, hk]

/-- Evaluation of `ordStat x (i.val + 1)` along any monotone sorting permutation `σ` of `x`. -/
lemma ordStat_eq_of_monotone {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) (i : Fin n) : ordStat x (i.val + 1) = x (σ i) := by
  rw [ordStat_succ_of_lt x i.isLt, ← apply_perm_eq_apply_sort hσ i]

/-- Nondecreasing monotonicity of `ordStat x` on `{0, ..., n}`. -/
lemma ordStat_mono_on {n : ℕ} (x : Fin n → ℝ≥0) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    ordStat x i ≤ ordStat x j := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · simp
  · have hi_lt : i - 1 < n := by omega
    have hj_lt : j - 1 < n := by omega
    have hij_ne : j ≠ 0 := by omega
    simp only [ordStat_def, hi_pos.ne', hij_ne, ↓reduceIte, hi_lt, hj_lt, ↓reduceDIte]
    exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))

@[simp, grind =] lemma ordStat_zero_vec {n : ℕ} (k : ℕ) : ordStat (0 : Fin n → ℝ≥0) k = 0 := by
  rw [ordStat_def]; split_ifs <;> rfl

/-- Extended `ℝ≥0∞`-valued *order statistic* of `x : Fin n → ℝ≥0`, agreeing with `(ordStat x k)`
for `0 ≤ k ≤ n` and equal to `⊤` for `k > n`. -/
noncomputable def extOrdStat {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else if h : k - 1 < n then (x (Tuple.sort x ⟨k - 1, h⟩) : ℝ≥0∞) else ⊤

/-- Definitional unfolding of `PaperLib.MeasureTheory.extOrdStat`. -/
lemma extOrdStat_def {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) :
    extOrdStat x k =
      if k = 0 then 0 else if h : k - 1 < n then (x (Tuple.sort x ⟨k - 1, h⟩) : ℝ≥0∞) else ⊤ := by
  rfl

@[simp, grind =] lemma extOrdStat_zero {n : ℕ} (x : Fin n → ℝ≥0) : extOrdStat x 0 = 0 := by rfl

/-- For `k ≤ n`, `extOrdStat x k` is the coercion of `ordStat x k` to `ℝ≥0∞`. -/
lemma extOrdStat_of_le {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k ≤ n) :
    extOrdStat x k = (ordStat x k : ℝ≥0∞) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  · have hlt : k - 1 < n := by omega
    simp [extOrdStat_def, ordStat_def, hk_pos.ne', hlt]

/-- For `k > n`, `extOrdStat x k = ⊤`. -/
@[simp] lemma extOrdStat_of_gt {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : n < k) :
    extOrdStat x k = ⊤ := by
  have hk0 : k ≠ 0 := by omega
  have hlt : ¬ (k - 1 < n) := by omega
  simp [extOrdStat_def, hk0, hlt]

@[simp high] lemma extOrdStat_succ_self {n : ℕ} (x : Fin n → ℝ≥0) :
    extOrdStat x (n + 1) = ⊤ := extOrdStat_of_gt x (Nat.lt_succ_self n)

/-- Global monotonicity of `extOrdStat x : ℕ → ℝ≥0∞`. -/
lemma extOrdStat_mono {n : ℕ} (x : Fin n → ℝ≥0) : Monotone (extOrdStat x) := by
  intro i j hij
  rcases le_or_gt j n with hjn | hgt
  · rw [extOrdStat_of_le x (hij.trans hjn), extOrdStat_of_le x hjn]
    exact ENNReal.coe_le_coe.mpr (ordStat_mono_on x hij hjn)
  · rw [extOrdStat_of_gt x hgt]
    exact le_top

/-- Conditional-maximum bridge: for any sorting permutation `σ` of `x` and `k ≤ n`, the maximum of
`x` on `(permUpperSet σ (k + 1))ᶜ` equals `ordStat x k`. -/
theorem setMax_compl_permUpperSet_eq_ordStat {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n) :
    setMax (permUpperSet σ (k + 1))ᶜ x = ordStat x k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  · let m : Fin n := ⟨k - 1, by omega⟩
    have hm_eq : ordStat x k = x (σ m) := by
      have hk_eq : m.val + 1 = k := by simp [m]; omega
      rw [← hk_eq, ordStat_eq_of_monotone hσ m]
    rw [hm_eq]
    refine le_antisymm ?_ ?_
    · refine setMax_le_iff.mpr fun i hi ↦ ?_
      rw [mem_compl_permUpperSet_succ_iff] at hi
      have hle : σ.symm i ≤ m := Fin.le_def.mpr (by dsimp only [m]; omega)
      simpa using hσ hle
    · have hm_mem : σ m ∈ (permUpperSet σ (k + 1))ᶜ := by
        rw [mem_compl_permUpperSet_succ_iff]
        simp [m]; omega
      exact le_setMax hm_mem

/-- Canonical conditional-maximum bridge: `setMax (upperTailSet x (k + 1))ᶜ x = ordStat x k` for
`k ≤ n`. -/
theorem setMax_compl_upperTailSet_eq_ordStat {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k ≤ n) :
    setMax (upperTailSet x (k + 1))ᶜ x = ordStat x k :=
  setMax_compl_permUpperSet_eq_ordStat (Tuple.monotone_sort x) hk

/-- Jump-point characterization of `permUpperSet σ (k + 1)`: when `k ≤ n`, `Monotone (x ∘ σ)`,
and `extOrdStat x k < extOrdStat x (k + 1)`, `permUpperSet σ (k + 1)` equals the strict superlevel
set `{i | ordStat x k < x i}`. -/
theorem permUpperSet_succ_eq_setOf_lt {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n) (hlt : extOrdStat x k < extOrdStat x (k + 1)) :
    permUpperSet σ (k + 1) = {i : Fin n | ordStat x k < x i} := by
  ext i
  simp only [mem_ofPred_eq]
  refine ⟨fun hi ↦ ?_, fun hxi ↦ ?_⟩
  · rw [permUpperSet_succ_eq, mem_ofPred_eq] at hi
    have hkn : k < n := hi.trans_lt (σ.symm i).isLt
    have hlt_nn : ordStat x k < ordStat x (k + 1) := by
      rwa [extOrdStat_of_le x hk, extOrdStat_of_le x hkn, ENNReal.coe_lt_coe] at hlt
    let m : Fin n := ⟨k, hkn⟩
    have hm_le : m ≤ σ.symm i := hi
    calc ordStat x k < ordStat x (k + 1) := hlt_nn
      _ = x (σ m) := ordStat_eq_of_monotone hσ m
      _ ≤ x (σ (σ.symm i)) := hσ hm_le
      _ = x i := congrArg x (σ.apply_symm_apply i)
  · by_contra hni
    have hc : i ∈ (permUpperSet σ (k + 1))ᶜ := hni
    exact not_le_of_gt hxi ((le_setMax hc).trans_eq (setMax_compl_permUpperSet_eq_ordStat hσ hk))

/-- Jump-point characterization of `(permUpperSet σ (k + 1))ᶜ` as `{i | x i ≤ ordStat x k}`. -/
theorem compl_permUpperSet_succ_eq_setOf_le {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n) (hlt : extOrdStat x k < extOrdStat x (k + 1)) :
    (permUpperSet σ (k + 1))ᶜ = {i : Fin n | x i ≤ ordStat x k} := by
  rw [permUpperSet_succ_eq_setOf_lt hσ hk hlt]
  ext i
  simp

/-- Jump-point permutation uniqueness: at any jump index `extOrdStat x k < extOrdStat x (k + 1)`
with `k ≤ n`, every sorting permutation `σ` of `x` satisfies
`permUpperSet σ (k + 1) = upperTailSet x (k + 1)`. -/
theorem permUpperSet_succ_eq_upperTailSet {n : ℕ} {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n) (hlt : extOrdStat x k < extOrdStat x (k + 1)) :
    permUpperSet σ (k + 1) = upperTailSet x (k + 1) :=
  (permUpperSet_succ_eq_setOf_lt hσ hk hlt).trans
    (permUpperSet_succ_eq_setOf_lt (Tuple.monotone_sort x) hk hlt).symm

/-! ### 2. Order-Statistic Intervals and Step-Function Survival Representation -/

/-- The `k`-th half-open *order-statistic interval*
`{t : ℝ≥0 | extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (k + 1)}`. -/
noncomputable def ordInterval {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) : Set ℝ≥0 :=
  {t : ℝ≥0 | extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (k + 1)}

/-- Definitional unfolding of `PaperLib.MeasureTheory.ordInterval`. -/
lemma ordInterval_def {n : ℕ} (x : Fin n → ℝ≥0) (k : ℕ) :
    ordInterval x k =
      {t : ℝ≥0 | extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (k + 1)} := by rfl

@[simp, grind =] lemma mem_ordInterval_iff {n : ℕ} {x : Fin n → ℝ≥0} {k : ℕ} {t : ℝ≥0} :
    t ∈ ordInterval x k ↔ extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (k + 1) := Iff.rfl

/-- For `k < n`, `ordInterval x k = Set.Ico (ordStat x k) (ordStat x (k + 1))`. -/
lemma ordInterval_of_lt {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k < n) :
    ordInterval x k = Set.Ico (ordStat x k) (ordStat x (k + 1)) := by
  ext t; simp [ordInterval_def, extOrdStat_of_le x hk.le, extOrdStat_of_le x hk]

/-- At `k = n`, `ordInterval x n = Set.Ici (ordStat x n)`. -/
lemma ordInterval_self {n : ℕ} (x : Fin n → ℝ≥0) : ordInterval x n = Set.Ici (ordStat x n) := by
  ext t; simp [ordInterval_def, extOrdStat_of_le x le_rfl, ENNReal.coe_lt_top]

/-- For `k > n`, `ordInterval x k = ∅`. -/
@[simp] lemma ordInterval_of_gt {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : n < k) :
    ordInterval x k = ∅ := by ext t; simp [ordInterval_def, extOrdStat_of_gt x hk]

/-- For `k ≤ n`, `ordInterval x k` is nonempty iff `extOrdStat x k < extOrdStat x (k + 1)`. -/
lemma ordInterval_nonempty_iff {n : ℕ} (x : Fin n → ℝ≥0) {k : ℕ} (hk : k ≤ n) :
    (ordInterval x k).Nonempty ↔ extOrdStat x k < extOrdStat x (k + 1) := by
  refine ⟨fun ⟨t, ht₁, ht₂⟩ ↦ ht₁.trans_lt ht₂, fun hlt ↦ ⟨ordStat x k, ?_⟩⟩
  rw [mem_ordInterval_iff, extOrdStat_of_le x hk]
  exact ⟨le_rfl, by rwa [extOrdStat_of_le x hk] at hlt⟩

/-- The intervals `ordInterval x k` (`k : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_ordInterval {n : ℕ} (x : Fin n → ℝ≥0) :
    Pairwise (fun i j ↦ Disjoint (ordInterval x i) (ordInterval x j)) := by
  have haux : ∀ {i j : ℕ}, i < j → Disjoint (ordInterval x i) (ordInterval x j) := fun hij ↦
    Set.disjoint_left.mpr fun _ hti htj ↦ not_le_of_gt hti.2 ((extOrdStat_mono x hij).trans htj.1)
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact haux hlt
  · exact absurd rfl hij
  · exact (haux hgt).symm

/-- The first `n + 1` order-statistic intervals `ordInterval x k` (`0 ≤ k ≤ n`) cover `ℝ≥0`. -/
theorem biUnion_ordInterval_range {n : ℕ} (x : Fin n → ℝ≥0) :
    (⋃ k ∈ Finset.range (n + 1), ordInterval x k) = Set.univ := by
  classical
  ext t; simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ extOrdStat x k ≤ (t : ℝ≥0∞)
  have h0S : 0 ∈ S := by simp [S]
  set k := S.max' ⟨0, h0S⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩) with ⟨hkr, hkle⟩
  refine ⟨k, Finset.mem_range.mp hkr, hkle, ?_⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)) with hkeq | hklt
  · change k = n at hkeq; rw [hkeq]; simp [ENNReal.coe_lt_top]
  · by_contra hge
    exact Nat.not_succ_le_self k <| Finset.le_max' S (k + 1) <|
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.add_lt_add_right hklt 1), not_lt.mp hge⟩

/-- On `t ∈ ordInterval x k` (`k ≤ n`), `{i | t < x i}` coincides with `permUpperSet σ (k + 1)`
for every sorting permutation `σ` of `x`. -/
lemma setOf_lt_eq_permUpperSet_of_mem_ordInterval {n : ℕ} {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n) {t : ℝ≥0}
    (ht : t ∈ ordInterval x k) : {i : Fin n | t < x i} = permUpperSet σ (k + 1) := by
  have hjump : extOrdStat x k < extOrdStat x (k + 1) := ht.1.trans_lt ht.2
  have htle : ordStat x k ≤ t := by
    have h1 := ht.1; rwa [extOrdStat_of_le x hk, ENNReal.coe_le_coe] at h1
  ext i; refine ⟨fun hti ↦ ?_, fun hi ↦ ?_⟩
  · rw [permUpperSet_succ_eq_setOf_lt hσ hk hjump]; exact htle.trans_lt hti
  · rw [permUpperSet_succ_eq, mem_ofPred_eq] at hi
    have hkn : k < n := hi.trans_lt (σ.symm i).isLt
    have htlt : t < ordStat x (k + 1) := by
      have h2 := ht.2; rwa [extOrdStat_of_le x hkn, ENNReal.coe_lt_coe] at h2
    let m : Fin n := ⟨k, hkn⟩
    have hm_le : m ≤ σ.symm i := hi
    calc t < ordStat x (k + 1) := htlt
      _ = x (σ m) := ordStat_eq_of_monotone hσ m
      _ ≤ x (σ (σ.symm i)) := hσ hm_le
      _ = x i := congrArg x (σ.apply_symm_apply i)

end OrderStatistics

namespace MonotoneMeasure

section SurvivalStepSum

/-- On `t ∈ ordInterval x k` (`k ≤ n`), `μ.survivalFun x t = μ (permUpperSet σ (k + 1))`. -/
lemma survivalFun_eq_of_mem_ordInterval {n : ℕ} (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) {k : ℕ} (hk : k ≤ n)
    {t : ℝ≥0} (ht : t ∈ ordInterval x k) :
    μ.survivalFun x t = μ (permUpperSet σ (k + 1)) := by
  rw [survivalFun_apply, setOf_lt_eq_permUpperSet_of_mem_ordInterval hσ hk ht]

/-- Step-function representation of `μ.survivalFun x` over `Finset.range (n + 1)` along any
monotone sorting permutation `σ` of `x`. -/
theorem survivalFun_eq_sum_range_succ {n : ℕ} (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ Finset.range (n + 1), μ (permUpperSet σ (k + 1)) * (ordInterval x k).indicator 1 t := by
  have hcov : t ∈ ⋃ k ∈ Finset.range (n + 1), ordInterval x k :=
    biUnion_ordInterval_range x ▸ mem_univ t
  rcases mem_iUnion₂.mp hcov with ⟨k₀, hk₀r, htk₀⟩
  rw [Finset.sum_eq_single k₀]
  · rw [indicator_of_mem htk₀, Pi.one_apply, mul_one,
      μ.survivalFun_eq_of_mem_ordInterval hσ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀r)) htk₀]
  · intro k _ hne
    rw [indicator_of_notMem (Set.disjoint_left.mp (pairwise_disjoint_ordInterval x hne.symm) htk₀),
      mul_zero]
  · exact fun hk₀_not ↦ absurd hk₀r hk₀_not

/-- Step-function representation of `μ.survivalFun x` over `Finset.range n` along any monotone
sorting permutation `σ` of `x` (dropping the identically zero `k = n` tail term). -/
theorem survivalFun_eq_sum_range {n : ℕ} (μ : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ Finset.range n, μ (permUpperSet σ (k + 1)) * (ordInterval x k).indicator 1 t := by
  rw [μ.survivalFun_eq_sum_range_succ hσ t, Finset.sum_range_succ, permUpperSet_succ_self,
    μ.apply_empty, zero_mul, add_zero]

/-- Canonical step-function representation of `μ.survivalFun x` over `Finset.range (n + 1)` using
`upperTailSet x`. -/
theorem survivalFun_eq_sum_range_succ_upperTailSet {n : ℕ} (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ Finset.range (n + 1), μ (upperTailSet x (k + 1)) * (ordInterval x k).indicator 1 t :=
  μ.survivalFun_eq_sum_range_succ (Tuple.monotone_sort x) t

/-- Canonical step-function representation of `μ.survivalFun x` over `Finset.range n` using
`upperTailSet x`. -/
theorem survivalFun_eq_sum_range_upperTailSet {n : ℕ} (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ Finset.range n, μ (upperTailSet x (k + 1)) * (ordInterval x k).indicator 1 t :=
  μ.survivalFun_eq_sum_range (Tuple.monotone_sort x) t

end SurvivalStepSum

/-! ### 3. Discrete Nonlinear Integrals -/

section EssSup

/-- Essential supremum `sInf {t : ℝ≥0 | {i | t < x i} ∈ m.nullSets}` of `x : α → ℝ≥0` on a finite
type `α` with respect to the strong null sets of a monotone set measure `m`. -/
noncomputable def essSup {α : Type*} [Finite α] (m : MonotoneMeasure α) (x : α → ℝ≥0) : ℝ≥0 :=
  sInf {t : ℝ≥0 | t ≤ setMax Set.univ x ∧ {i | t < x i} ∈ m.nullSets}

variable {α : Type*} [Finite α]

private lemma setMax_univ_mem_nullSets_thresholds (m : MonotoneMeasure α) (x : α → ℝ≥0) :
    {i : α | setMax Set.univ x < x i} ∈ m.nullSets := by
  have hemp : {i : α | setMax Set.univ x < x i} = ∅ := by ext i; simp [le_setMax (mem_univ i)]
  rw [hemp]; exact m.empty_mem_nullSets

/-- Unconstrained threshold-infimum characterization of `MonotoneMeasure.essSup`. -/
lemma essSup_def (m : MonotoneMeasure α) (x : α → ℝ≥0) :
    m.essSup x = sInf {t : ℝ≥0 | {i | t < x i} ∈ m.nullSets} := by
  let S' : Set ℝ≥0 := {t | t ≤ setMax Set.univ x ∧ {i | t < x i} ∈ m.nullSets}
  let S : Set ℝ≥0 := {t | {i | t < x i} ∈ m.nullSets}
  have hmaxS' : setMax Set.univ x ∈ S' := ⟨le_rfl, setMax_univ_mem_nullSets_thresholds m x⟩
  have hmaxS : setMax Set.univ x ∈ S := setMax_univ_mem_nullSets_thresholds m x
  refine le_antisymm ?_ (csInf_le_csInf' ⟨_, hmaxS'⟩ fun _ ht ↦ ht.2)
  refine (le_csInf_iff' ⟨_, hmaxS⟩).mpr fun t ht ↦ ?_
  rcases le_or_gt t (setMax Set.univ x) with htle | htgt
  · exact csInf_le' (s := S') ⟨htle, ht⟩
  · exact (csInf_le' (s := S') hmaxS').trans htgt.le

/-- Attainment of `MonotoneMeasure.essSup`: on a finite type `α`, `{i | m.essSup x < x i}`
belongs to `m.nullSets`. -/
theorem mem_nullSets_essSup (m : MonotoneMeasure α) (x : α → ℝ≥0) :
    {i : α | m.essSup x < x i} ∈ m.nullSets := by
  let S : Set ℝ≥0 := {t | {i | t < x i} ∈ m.nullSets}
  have hS : S.Nonempty := ⟨setMax Set.univ x, setMax_univ_mem_nullSets_thresholds m x⟩
  let ι := {i : α // m.essSup x < x i}
  have hex : ∀ p : ι, ∃ t ∈ S, t < x p.val := fun p ↦ by
    have hp : sInf S < x p.val := essSup_def m x ▸ p.property
    exact (csInf_lt_iff (OrderBot.bddBelow S) hS).mp hp
  choose tVal htS htlt using hex
  have hsub : {i : α | m.essSup x < x i} ⊆ ⋃ p : ι, {j : α | tVal p < x j} := fun i hi ↦
    mem_iUnion.mpr ⟨⟨i, hi⟩, htlt ⟨i, hi⟩⟩
  exact m.mem_nullSets_of_subset hsub (m.iUnion_mem_nullSets htS)

/-- Threshold characterization `m.essSup x ≤ t ↔ {i | t < x i} ∈ m.nullSets`. -/
@[simp]
theorem essSup_le_iff {m : MonotoneMeasure α} {x : α → ℝ≥0} {t : ℝ≥0} :
    m.essSup x ≤ t ↔ {i : α | t < x i} ∈ m.nullSets :=
  ⟨fun h ↦ m.mem_nullSets_of_subset (fun _ hi ↦ h.trans_lt hi) (m.mem_nullSets_essSup x),
    fun ht ↦ by rw [essSup_def]; exact csInf_le' ht⟩

@[simp, grind =]
theorem essSup_zero (m : MonotoneMeasure α) : m.essSup (0 : α → ℝ≥0) = 0 :=
  le_antisymm (essSup_le_iff.mpr (by simp)) zero_le

/-- Function monotonicity of `MonotoneMeasure.essSup`. -/
@[gcongr]
theorem essSup_mono_fun (m : MonotoneMeasure α) {x y : α → ℝ≥0} (hxy : x ≤ y) :
    m.essSup x ≤ m.essSup y :=
  essSup_le_iff.mpr <|
    m.mem_nullSets_of_subset (fun i hi ↦ hi.trans_le (hxy i)) (m.mem_nullSets_essSup y)

/-- Domain-indicator monotonicity of `MonotoneMeasure.essSup`. -/
theorem essSup_indicator_mono_set (m : MonotoneMeasure α) {A B : Set α} (hAB : A ⊆ B)
    (x : α → ℝ≥0) : m.essSup (A.indicator x) ≤ m.essSup (B.indicator x) :=
  m.essSup_mono_fun (indicator_le_indicator_of_subset hAB fun _ ↦ zero_le)

@[simp] theorem essSup_indicator_compl_eq_zero (m : MonotoneMeasure α) (B : Set α) (y : α → ℝ≥0) :
    m.essSup (B.indicator (Bᶜ.indicator y)) = 0 := by
  have hzero : B.indicator (Bᶜ.indicator y) = 0 := by ext i; by_cases hi : i ∈ B <;> simp [hi]
  rw [hzero, m.essSup_zero]

/-- Global upper bound `m.essSup x ≤ setMax Set.univ x`. -/
theorem essSup_le_setMax_univ (m : MonotoneMeasure α) (x : α → ℝ≥0) :
    m.essSup x ≤ setMax Set.univ x :=
  essSup_le_iff.mpr (setMax_univ_mem_nullSets_thresholds m x)

end EssSup

section DiscreteIntegrals

/-- Discrete *Choquet integral* of `x : Fin n → ℝ≥0` with respect to a monotone set measure `m`,
defined via the canonical upper tail sets `upperTailSet x`. -/
noncomputable def choquetIntegral {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : ℝ≥0 :=
  ∑ i : Fin n,
    x (Tuple.sort x i) * (m (upperTailSet x (i.val + 1)) - m (upperTailSet x (i.val + 2)))

/-- Definitional unfolding of `MonotoneMeasure.choquetIntegral`. -/
lemma choquetIntegral_def {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    m.choquetIntegral x =
      ∑ i : Fin n,
        x (Tuple.sort x i) * (m (upperTailSet x (i.val + 1)) - m (upperTailSet x (i.val + 2))) := by
  rfl

/-- Discrete *Shilkret integral* of `x : Fin n → ℝ≥0` with respect to a monotone set measure `m`. -/
noncomputable def shilkretIntegral {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ x (Tuple.sort x i) * m (upperTailSet x (i.val + 1))

/-- Definitional unfolding of `MonotoneMeasure.shilkretIntegral`. -/
lemma shilkretIntegral_def {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    m.shilkretIntegral x =
      Finset.univ.sup fun i : Fin n ↦ x (Tuple.sort x i) * m (upperTailSet x (i.val + 1)) := by rfl

/-- Discrete *Sugeno integral* of `x : Fin n → ℝ≥0` with respect to a monotone set measure `m`. -/
noncomputable def sugenoIntegral {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ min (x (Tuple.sort x i)) (m (upperTailSet x (i.val + 1)))

/-- Definitional unfolding of `MonotoneMeasure.sugenoIntegral`. -/
lemma sugenoIntegral_def {n : ℕ} (m : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    m.sugenoIntegral x =
      Finset.univ.sup fun i : Fin n ↦
        min (x (Tuple.sort x i)) (m (upperTailSet x (i.val + 1))) := by
  rfl

@[simp, grind =] theorem choquetIntegral_zero {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    m.choquetIntegral 0 = 0 := by simp [choquetIntegral_def]

@[simp, grind =] theorem shilkretIntegral_zero {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    m.shilkretIntegral 0 = 0 := by simp [shilkretIntegral_def]

@[simp, grind =] theorem sugenoIntegral_zero {n : ℕ} (m : MonotoneMeasure (Fin n)) :
    m.sugenoIntegral 0 = 0 := by simp [sugenoIntegral_def]

private lemma real_sum_by_parts (n : ℕ) (a b : ℕ → ℝ) (ha0 : a 0 = 0) (hbn : b (n + 1) = 0) :
    ∑ k ∈ Finset.range n, a (k + 1) * (b (k + 1) - b (k + 2)) =
      ∑ k ∈ Finset.range n, (a (k + 1) - a k) * b (k + 1) := by
  have hgen : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, a (k + 1) * (b (k + 1) - b (k + 2))) + a m * b (m + 1) =
        (∑ k ∈ Finset.range m, (a (k + 1) - a k) * b (k + 1)) + a 0 * b 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hn := hgen n; rw [ha0, hbn, zero_mul, mul_zero, add_zero, add_zero] at hn; exact hn

private lemma real_sum_range_sum_Ico {f : ℕ → ℝ} {idx : ℕ → ℕ} {n : ℕ}
    (hmono : ∀ k < n, idx k ≤ idx (k + 1)) :
    ∑ k ∈ Finset.range n, ∑ r ∈ Finset.Ico (idx k) (idx (k + 1)), f r =
      ∑ r ∈ Finset.Ico (idx 0) (idx n), f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0n : idx 0 ≤ idx n := by
      clear ih; induction n with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm fun k hk ↦ hmono k (by omega)).trans (hmono m (by omega))
    rw [Finset.sum_range_succ, ih fun k hk ↦ hmono k (by omega),
      Finset.sum_Ico_consecutive f h0n (hmono n (Nat.lt_succ_self n))]

private lemma real_choquet_perm_eq_sum_finset {n : ℕ} (μ : MonotoneMeasure (Fin n))
    {z : Fin n → ℝ≥0} {τ : Equiv.Perm (Fin n)} (hτ : Monotone (z ∘ τ))
    {V : Finset ℝ≥0} (h0V : 0 ∈ V) (hzV : ∀ i : Fin n, z i ∈ V) :
    ((∑ i : Fin n,
        z (τ i) * (μ (permUpperSet τ (i.val + 1)) - μ (permUpperSet τ (i.val + 2))) : ℝ≥0) : ℝ) =
      ∑ r ∈ Finset.range (V.card - 1),
        ((if hr1 : r + 1 < V.card then ((V.orderIsoOfFin rfl ⟨r + 1, hr1⟩).val : ℝ) else 0) -
          (if hr : r < V.card then ((V.orderIsoOfFin rfl ⟨r, hr⟩).val : ℝ) else 0)) *
          (μ.survivalFun z
            (if hr : r < V.card then (V.orderIsoOfFin rfl ⟨r, hr⟩).val else 0) : ℝ) := by
  let p := V.card
  let c : Fin p ≃o V := V.orderIsoOfFin rfl
  let valAt : ℕ → ℝ := fun r ↦ if hr : r < p then ((c ⟨r, hr⟩).val : ℝ) else 0
  have hp_pos : 0 < p := Finset.card_pos.mpr ⟨0, h0V⟩
  have hordV : ∀ k : ℕ, ordStat z k ∈ V := by
    intro k
    rw [ordStat_def]
    split_ifs with hk0 hlt
    · exact h0V
    · exact hzV _
    · exact h0V
  let idx : ℕ → ℕ := fun k ↦ (c.symm ⟨ordStat z k, hordV k⟩).val
  have hidx_lt : ∀ k : ℕ, idx k < p := fun k ↦ (c.symm ⟨ordStat z k, hordV k⟩).isLt
  have hval_idx : ∀ k : ℕ, valAt (idx k) = (ordStat z k : ℝ) := by
    intro k
    simp only [valAt, hidx_lt k, ↓reduceDIte]
    have hc_eq : c ⟨idx k, hidx_lt k⟩ = ⟨ordStat z k, hordV k⟩ := c.apply_symm_apply _
    exact congrArg (fun u : V ↦ (u.val : ℝ)) hc_eq
  have hidx0 : idx 0 = 0 := by
    have hle : (⟨ordStat z 0, hordV 0⟩ : V) ≤ c ⟨0, hp_pos⟩ := by
      change ordStat z 0 ≤ (c ⟨0, hp_pos⟩).val
      simp
    have hsymm : c.symm ⟨ordStat z 0, hordV 0⟩ ≤ ⟨0, hp_pos⟩ :=
      (c.symm_apply_le).mpr hle
    exact Nat.eq_zero_of_le_zero hsymm
  have hidx_mono : ∀ k < n, idx k ≤ idx (k + 1) := by
    intro k hk
    have hord_le : (⟨ordStat z k, hordV k⟩ : V) ≤ ⟨ordStat z (k + 1), hordV (k + 1)⟩ :=
      ordStat_mono_on z (Nat.le_succ k) hk
    exact Fin.le_def.mp (c.symm.monotone hord_le)
  have hlhs :
      ((∑ i : Fin n,
          z (τ i) * (μ (permUpperSet τ (i.val + 1)) - μ (permUpperSet τ (i.val + 2))) : ℝ≥0) : ℝ) =
        ∑ k ∈ Finset.range n,
          ((ordStat z (k + 1) : ℝ) - (ordStat z k : ℝ)) * (μ (permUpperSet τ (k + 1)) : ℝ) := by
    push_cast
    have hsub_eq : ∀ i : Fin n,
        (z (τ i) : ℝ) *
            (((μ (permUpperSet τ (i.val + 1)) - μ (permUpperSet τ (i.val + 2)) : ℝ≥0) : ℝ)) =
          (ordStat z (i.val + 1) : ℝ) *
            ((μ (permUpperSet τ (i.val + 1)) : ℝ) - (μ (permUpperSet τ (i.val + 2)) : ℝ)) := by
      intro i
      rw [ordStat_eq_of_monotone hτ i,
        NNReal.coe_sub (μ.apply_mono (permUpperSet_antitone τ (Nat.le_succ (i.val + 1))))]
    simp_rw [hsub_eq]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (ordStat z (k + 1) : ℝ) *
        ((μ (permUpperSet τ (k + 1)) : ℝ) - (μ (permUpperSet τ (k + 2)) : ℝ))) n]
    exact real_sum_by_parts n (fun k ↦ (ordStat z k : ℝ)) (fun m ↦ (μ (permUpperSet τ m) : ℝ))
      (by simp) (by simp)
  rw [hlhs]
  let term : ℕ → ℝ := fun r ↦
    (valAt (r + 1) - valAt r) *
      (μ.survivalFun z (if hr : r < p then (c ⟨r, hr⟩).val else 0) : ℝ)
  have hstep : ∀ k ∈ Finset.range n,
      ((ordStat z (k + 1) : ℝ) - (ordStat z k : ℝ)) * (μ (permUpperSet τ (k + 1)) : ℝ) =
        ∑ r ∈ Finset.Ico (idx k) (idx (k + 1)), term r := by
    intro k hk_mem
    have hk : k < n := Finset.mem_range.mp hk_mem
    rw [← hval_idx (k + 1), ← hval_idx k, ← Finset.sum_Ico_sub valAt (hidx_mono k hk),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr_mem ↦ ?_
    rcases Finset.mem_Ico.mp hr_mem with ⟨hkr, hrk1⟩
    have hrp : r < p := hrk1.trans (hidx_lt (k + 1))
    have hlo : ordStat z k ≤ (c ⟨r, hrp⟩).val := by
      have hc_le : c ⟨idx k, hidx_lt k⟩ ≤ c ⟨r, hrp⟩ := c.monotone (Fin.mk_le_mk.mpr hkr)
      have hc_eq : (c ⟨idx k, hidx_lt k⟩).val = ordStat z k :=
        congrArg Subtype.val (c.apply_symm_apply ⟨ordStat z k, hordV k⟩)
      exact hc_eq ▸ hc_le
    have hhi : (c ⟨r, hrp⟩).val < ordStat z (k + 1) := by
      have hc_lt : c ⟨r, hrp⟩ < c ⟨idx (k + 1), hidx_lt (k + 1)⟩ :=
        c.strictMono (Fin.mk_lt_mk.mpr hrk1)
      have hc_eq : (c ⟨idx (k + 1), hidx_lt (k + 1)⟩).val = ordStat z (k + 1) :=
        congrArg Subtype.val (c.apply_symm_apply ⟨ordStat z (k + 1), hordV (k + 1)⟩)
      exact hc_eq ▸ hc_lt
    have hmem_int : (c ⟨r, hrp⟩).val ∈ ordInterval z k := by
      rw [ordInterval_of_lt z hk]
      exact ⟨hlo, hhi⟩
    simp only [term, hrp, ↓reduceDIte, μ.survivalFun_eq_of_mem_ordInterval hτ hk.le hmem_int]
  rw [Finset.sum_congr rfl hstep, real_sum_range_sum_Ico hidx_mono, hidx0]
  have hidx_le : idx n ≤ p - 1 := Nat.le_sub_one_of_lt (hidx_lt n)
  have htail : ∑ r ∈ Finset.Ico (idx n) (p - 1), term r = 0 := by
    refine Finset.sum_eq_zero fun r hr_mem ↦ ?_
    rcases Finset.mem_Ico.mp hr_mem with ⟨hnr, hrp1⟩
    have hrp : r < p := lt_of_lt_of_le hrp1 (Nat.sub_le p 1)
    have hge : setMax Set.univ z ≤ (c ⟨r, hrp⟩).val := by
      have hmax : setMax Set.univ z = ordStat z n := by
        simpa using setMax_compl_upperTailSet_eq_ordStat z le_rfl
      have hc_le : c ⟨idx n, hidx_lt n⟩ ≤ c ⟨r, hrp⟩ := c.monotone (Fin.mk_le_mk.mpr hnr)
      have hc_eq : (c ⟨idx n, hidx_lt n⟩).val = ordStat z n :=
        congrArg Subtype.val (c.apply_symm_apply ⟨ordStat z n, hordV n⟩)
      rw [hmax, ← hc_eq]
      exact hc_le
    simp [term, hrp, μ.survivalFun_eq_zero_of_setMax_univ_le hge]
  have htot := Finset.sum_Ico_consecutive term (Nat.zero_le (idx n)) hidx_le
  rw [htail, add_zero] at htot
  rw [htot, Nat.Ico_zero_eq_range]

/-- Restricted-indicator and sorting-permutation invariance formula for the discrete Choquet
integral: for any `B : Set (Fin n)` and any sorting permutation `σ` of `x`,
`m.choquetIntegral (B.indicator x)` equals
`∑ i, x (σ i) * (m (permUpperSet σ (i.val + 1) ∩ B) - m (permUpperSet σ (i.val + 2) ∩ B))`. -/
theorem choquetIntegral_indicator_eq_sum {n : ℕ} (m : MonotoneMeasure (Fin n)) (B : Set (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.choquetIntegral (B.indicator x) =
      ∑ i : Fin n,
        x (σ i) * (m (permUpperSet σ (i.val + 1) ∩ B) - m (permUpperSet σ (i.val + 2) ∩ B)) := by
  classical
  let V : Finset ℝ≥0 := insert 0 (Finset.univ.image x)
  have h0V : 0 ∈ V := Finset.mem_insert_self 0 _
  have hxV : ∀ i : Fin n, x i ∈ V := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hyV : ∀ i : Fin n, B.indicator x i ∈ V := fun i ↦ by
    by_cases hi : i ∈ B
    · rw [indicator_of_mem hi]; exact hxV i
    · rw [indicator_of_notMem hi]; exact h0V
  apply NNReal.coe_injective
  have h₁ := real_choquet_perm_eq_sum_finset m (Tuple.monotone_sort (B.indicator x)) h0V hyV
  have h₂ := real_choquet_perm_eq_sum_finset (m.restrict B) hσ h0V hxV
  simp only [survivalFun_restrict_eq_survivalFun_indicator, restrict_apply] at h₂
  rw [choquetIntegral_def]
  simp_rw [upperTailSet_def]
  exact h₁.trans h₂.symm

/-- Sorting-permutation invariance of `MonotoneMeasure.choquetIntegral`. -/
theorem choquetIntegral_eq_sum_of_monotone {n : ℕ} (m : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.choquetIntegral x =
      ∑ i : Fin n, x (σ i) * (m (permUpperSet σ (i.val + 1)) - m (permUpperSet σ (i.val + 2))) := by
  simpa using m.choquetIntegral_indicator_eq_sum Set.univ hσ

/-- Function monotonicity of `MonotoneMeasure.choquetIntegral`. -/
@[gcongr]
theorem choquetIntegral_mono_fun {n : ℕ} (m : MonotoneMeasure (Fin n)) {x y : Fin n → ℝ≥0}
    (hxy : x ≤ y) :
    m.choquetIntegral x ≤ m.choquetIntegral y := by
  classical
  let V : Finset ℝ≥0 := insert 0 (Finset.univ.image x ∪ Finset.univ.image y)
  have h0V : 0 ∈ V := Finset.mem_insert_self 0 _
  have hxV : ∀ i : Fin n, x i ∈ V := fun i ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have hyV : ∀ i : Fin n, y i ∈ V := fun i ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i)))
  rw [← NNReal.coe_le_coe, choquetIntegral_def, choquetIntegral_def]
  simp_rw [upperTailSet_def]
  rw [real_choquet_perm_eq_sum_finset m (Tuple.monotone_sort x) h0V hxV,
    real_choquet_perm_eq_sum_finset m (Tuple.monotone_sort y) h0V hyV]
  refine Finset.sum_le_sum fun r hr_mem ↦ ?_
  have hr1 : r + 1 < V.card := by
    have hr := Finset.mem_range.mp hr_mem
    omega
  have hr : r < V.card := Nat.lt_succ_self r |>.trans hr1
  simp only [hr1, hr, ↓reduceDIte]
  have hdiff_nonneg :
      0 ≤ ((V.orderIsoOfFin rfl ⟨r + 1, hr1⟩).val : ℝ) -
        ((V.orderIsoOfFin rfl ⟨r, hr⟩).val : ℝ) := by
    have hle : V.orderIsoOfFin rfl ⟨r, hr⟩ ≤ V.orderIsoOfFin rfl ⟨r + 1, hr1⟩ :=
      (V.orderIsoOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)
  exact mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr (m.survivalFun_mono_fun hxy _)) hdiff_nonneg

/-- Domain-indicator monotonicity of `MonotoneMeasure.choquetIntegral`. -/
theorem choquetIntegral_indicator_mono_set {n : ℕ} (m : MonotoneMeasure (Fin n))
    {A B : Set (Fin n)} (hAB : A ⊆ B) (x : Fin n → ℝ≥0) :
    m.choquetIntegral (A.indicator x) ≤ m.choquetIntegral (B.indicator x) :=
  m.choquetIntegral_mono_fun (indicator_le_indicator_of_subset hAB fun _ ↦ zero_le)

private lemma sup_apply_le_sup_perm {n : ℕ} (Φ : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hΦmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → Φ a₁ b₁ ≤ Φ a₂ b₂)
    (m : MonotoneMeasure (Fin n)) (y : Fin n → ℝ≥0) (τ : Equiv.Perm (Fin n))
    {t : ℝ≥0} (hex : ∃ k : Fin n, t ≤ y k) :
    Φ t (m {k : Fin n | t ≤ y k}) ≤
      Finset.univ.sup fun i : Fin n ↦ Φ (y (τ i)) (m (permUpperSet τ (i.val + 1))) := by
  classical
  rcases hex with ⟨k₀, hk₀⟩
  let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ t ≤ y (τ r)
  have hS : S.Nonempty := ⟨τ.symm k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk₀⟩⟩
  let r₀ : Fin n := S.min' hS
  have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
  have ht_le : t ≤ y (τ r₀) := (Finset.mem_filter.mp hr₀_mem).2
  have hsub : {k : Fin n | t ≤ y k} ⊆ permUpperSet τ (r₀.val + 1) := by
    intro k hk
    have hkS : τ.symm k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩
    have hr₀_le : r₀ ≤ τ.symm k := Finset.min'_le S (τ.symm k) hkS
    rw [permUpperSet_succ_eq]
    exact hr₀_le
  exact (hΦmono ht_le (m.apply_mono hsub)).trans
    (Finset.le_sup (f := fun i : Fin n ↦ Φ (y (τ i)) (m (permUpperSet τ (i.val + 1))))
      (Finset.mem_univ r₀))

private lemma sup_sort_indicator_eq {n : ℕ} (Φ : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hΦ0l : ∀ b, Φ 0 b = 0) (hΦ0r : ∀ a, Φ a 0 = 0)
    (hΦmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → Φ a₁ b₁ ≤ Φ a₂ b₂)
    (m : MonotoneMeasure (Fin n)) (B : Set (Fin n)) {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    (Finset.univ.sup fun i : Fin n ↦
        Φ (B.indicator x (Tuple.sort (B.indicator x) i))
          (m (upperTailSet (B.indicator x) (i.val + 1)))) =
      Finset.univ.sup fun i : Fin n ↦ Φ (x (σ i)) (m (permUpperSet σ (i.val + 1) ∩ B)) := by
  classical
  let y := B.indicator x
  let τ := Tuple.sort y
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun i _ ↦ ?_
    let j := τ i
    by_cases hy0 : y j = 0
    · rw [show B.indicator x (Tuple.sort (B.indicator x) i) = 0 from hy0, hΦ0l]
      exact zero_le
    · have hy_pos : 0 < y j := pos_iff_ne_zero.mpr hy0
      have hjB : j ∈ B := by
        by_contra hjB
        exact hy0 (indicator_of_notMem hjB x)
      have hyj_eq : y j = x j := indicator_of_mem hjB x
      have htail_sub : upperTailSet y (i.val + 1) ⊆ {k : Fin n | x j ≤ x k} ∩ B := by
        intro k hk
        rw [upperTailSet_succ_eq, mem_ofPred_eq] at hk
        have hle : y j ≤ y k := by
          have hik : i ≤ τ.symm k := hk
          simpa [j, τ] using Tuple.monotone_sort y hik
        have hyk_pos : 0 < y k := hy_pos.trans_le hle
        have hkB : k ∈ B := by
          by_contra hkB
          exact hyk_pos.ne' (indicator_of_notMem hkB x)
        have hyk_eq : y k = x k := indicator_of_mem hkB x
        rw [hyj_eq, hyk_eq] at hle
        exact ⟨hle, hkB⟩
      calc Φ (y j) (m (upperTailSet y (i.val + 1)))
          ≤ Φ (x j) (m ({k : Fin n | x j ≤ x k} ∩ B)) := by
            rw [hyj_eq]
            exact hΦmono le_rfl (m.apply_mono htail_sub)
        _ = Φ (x j) ((m.restrict B) {k : Fin n | x j ≤ x k}) := by rw [restrict_apply]
        _ ≤ Finset.univ.sup fun r : Fin n ↦
              Φ (x (σ r)) ((m.restrict B) (permUpperSet σ (r.val + 1))) :=
            sup_apply_le_sup_perm Φ hΦmono (m.restrict B) x σ ⟨j, le_rfl⟩
        _ = Finset.univ.sup fun r : Fin n ↦
              Φ (x (σ r)) (m (permUpperSet σ (r.val + 1) ∩ B)) := by
            simp only [restrict_apply]
  · refine Finset.sup_le fun i _ ↦ ?_
    rcases (permUpperSet σ (i.val + 1) ∩ B).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, m.apply_empty, hΦ0r]
      exact zero_le
    · let T : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ σ r ∈ B
      have hT : T.Nonempty := by
        rcases hne with ⟨k, hk_up, hkB⟩
        refine ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hkB⟩⟩
        rwa [permUpperSet_succ_eq, mem_ofPred_eq] at hk_up
      let r₀ : Fin n := T.min' hT
      rcases (Finset.mem_filter.mp (Finset.min'_mem T hT)).2 with ⟨hir₀, hr₀B⟩
      let j₀ : Fin n := σ r₀
      have hxj₀ : x (σ i) ≤ y j₀ := by
        rw [show y j₀ = x (σ r₀) from indicator_of_mem hr₀B x]
        exact hσ hir₀
      have hsub : permUpperSet σ (i.val + 1) ∩ B ⊆ {k : Fin n | y j₀ ≤ y k} := by
        intro k ⟨hk_up, hkB⟩
        have hkT : σ.symm k ∈ T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hkB⟩
          rwa [permUpperSet_succ_eq, mem_ofPred_eq] at hk_up
        have hr₀_le : r₀ ≤ σ.symm k := Finset.min'_le T (σ.symm k) hkT
        have hxk : x (σ r₀) ≤ x k := by simpa using hσ hr₀_le
        change y j₀ ≤ y k
        rw [show y j₀ = x (σ r₀) from indicator_of_mem hr₀B x,
          show y k = x k from indicator_of_mem hkB x]
        exact hxk
      exact (hΦmono hxj₀ (m.apply_mono hsub)).trans
        (sup_apply_le_sup_perm Φ hΦmono m y (Tuple.sort y) ⟨j₀, le_rfl⟩)

private lemma sup_sort_mono_fun {n : ℕ} (Φ : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (hΦmono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → Φ a₁ b₁ ≤ Φ a₂ b₂)
    (m : MonotoneMeasure (Fin n)) {x y : Fin n → ℝ≥0} (hxy : x ≤ y) :
    (Finset.univ.sup fun i : Fin n ↦
        Φ (x (Tuple.sort x i)) (m (upperTailSet x (i.val + 1)))) ≤
      Finset.univ.sup fun i : Fin n ↦
        Φ (y (Tuple.sort y i)) (m (upperTailSet y (i.val + 1))) := by
  refine Finset.sup_le fun i _ ↦ ?_
  let j := Tuple.sort x i
  have hsub : upperTailSet x (i.val + 1) ⊆ {k : Fin n | x j ≤ y k} := by
    intro k hk
    rw [upperTailSet_succ_eq, mem_ofPred_eq] at hk
    have hxk : x j ≤ x k := by
      have hik : i ≤ (Tuple.sort x).symm k := hk
      simpa [j] using Tuple.monotone_sort x hik
    exact hxk.trans (hxy k)
  exact (hΦmono le_rfl (m.apply_mono hsub)).trans
    (sup_apply_le_sup_perm Φ hΦmono m y (Tuple.sort y) ⟨j, hxy j⟩)

/-- Restricted-indicator and sorting-permutation invariance formula for the discrete Shilkret
integral: `m.shilkretIntegral (B.indicator x)` equals
`Finset.univ.sup fun i ↦ x (σ i) * m (permUpperSet σ (i.val + 1) ∩ B)`. -/
theorem shilkretIntegral_indicator_eq_sup {n : ℕ} (m : MonotoneMeasure (Fin n)) (B : Set (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.shilkretIntegral (B.indicator x) =
      Finset.univ.sup fun i : Fin n ↦ x (σ i) * m (permUpperSet σ (i.val + 1) ∩ B) :=
  sup_sort_indicator_eq (· * ·) zero_mul mul_zero (fun ha hb ↦ mul_le_mul' ha hb) m B hσ

/-- Sorting-permutation invariance of `MonotoneMeasure.shilkretIntegral`. -/
theorem shilkretIntegral_eq_sup_of_monotone {n : ℕ} (m : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.shilkretIntegral x =
      Finset.univ.sup fun i : Fin n ↦ x (σ i) * m (permUpperSet σ (i.val + 1)) := by
  simpa using m.shilkretIntegral_indicator_eq_sup Set.univ hσ

/-- Function monotonicity of `MonotoneMeasure.shilkretIntegral`. -/
@[gcongr] theorem shilkretIntegral_mono_fun {n : ℕ} (m : MonotoneMeasure (Fin n))
    {x y : Fin n → ℝ≥0} (hxy : x ≤ y) : m.shilkretIntegral x ≤ m.shilkretIntegral y :=
  sup_sort_mono_fun (· * ·) (fun ha hb ↦ mul_le_mul' ha hb) m hxy

/-- Domain-indicator monotonicity of `MonotoneMeasure.shilkretIntegral`. -/
theorem shilkretIntegral_indicator_mono_set {n : ℕ} (m : MonotoneMeasure (Fin n))
    {A B : Set (Fin n)} (hAB : A ⊆ B) (x : Fin n → ℝ≥0) :
    m.shilkretIntegral (A.indicator x) ≤ m.shilkretIntegral (B.indicator x) :=
  m.shilkretIntegral_mono_fun (indicator_le_indicator_of_subset hAB fun _ ↦ zero_le)

/-- Restricted-indicator and sorting-permutation invariance formula for the discrete Sugeno
integral: `m.sugenoIntegral (B.indicator x)` equals
`Finset.univ.sup fun i ↦ min (x (σ i)) (m (permUpperSet σ (i.val + 1) ∩ B))`. -/
theorem sugenoIntegral_indicator_eq_sup {n : ℕ} (m : MonotoneMeasure (Fin n)) (B : Set (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.sugenoIntegral (B.indicator x) =
      Finset.univ.sup fun i : Fin n ↦ min (x (σ i)) (m (permUpperSet σ (i.val + 1) ∩ B)) :=
  sup_sort_indicator_eq min (fun _ ↦ min_eq_left zero_le) (fun _ ↦ min_eq_right zero_le)
    (fun ha hb ↦ min_le_min ha hb) m B hσ

/-- Sorting-permutation invariance of `MonotoneMeasure.sugenoIntegral`. -/
theorem sugenoIntegral_eq_sup_of_monotone {n : ℕ} (m : MonotoneMeasure (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    m.sugenoIntegral x =
      Finset.univ.sup fun i : Fin n ↦ min (x (σ i)) (m (permUpperSet σ (i.val + 1))) := by
  simpa using m.sugenoIntegral_indicator_eq_sup Set.univ hσ

/-- Function monotonicity of `MonotoneMeasure.sugenoIntegral`. -/
@[gcongr] theorem sugenoIntegral_mono_fun {n : ℕ} (m : MonotoneMeasure (Fin n))
    {x y : Fin n → ℝ≥0} (hxy : x ≤ y) : m.sugenoIntegral x ≤ m.sugenoIntegral y :=
  sup_sort_mono_fun min (fun ha hb ↦ min_le_min ha hb) m hxy

/-- Domain-indicator monotonicity of `MonotoneMeasure.sugenoIntegral`. -/
theorem sugenoIntegral_indicator_mono_set {n : ℕ} (m : MonotoneMeasure (Fin n))
    {A B : Set (Fin n)} (hAB : A ⊆ B) (x : Fin n → ℝ≥0) :
    m.sugenoIntegral (A.indicator x) ≤ m.sugenoIntegral (B.indicator x) :=
  m.sugenoIntegral_mono_fun (indicator_le_indicator_of_subset hAB fun _ ↦ zero_le)

end DiscreteIntegrals

end MonotoneMeasure

end PaperLib.MeasureTheory

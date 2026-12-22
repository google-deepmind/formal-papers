module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Choquet Integrals and Monotone Tail-Block Bounds

This module defines the positive and negative Choquet tail integrals (`choquetIntegralPos` and
`choquetIntegralNeg`), the signed `EReal`-valued Choquet integral (`choquetIntegral`), and the
Choquet integrability predicate (`ChoquetIntegrable`) for arbitrary real-valued set functions
`V : Set Ω → ℝ` and observables `X : Ω → ℝ`, together with monotonicity, constant evaluations,
nonnegative reductions, and dyadic/monotone tail-block `tsum` upper and lower bounds on `(0, ∞)`.

## Main declarations

* `ProbabilityTheory.choquetIntegralPos`, `ProbabilityTheory.choquetIntegralNeg`,
  `ProbabilityTheory.choquetIntegral`, `ProbabilityTheory.ChoquetIntegrable`: upper and lower
  Choquet tail integrals, signed `EReal` Choquet integral, and Choquet integrability.
* `ProbabilityTheory.choquetIntegralPos_mono_setFun`, `ProbabilityTheory.choquetIntegralPos_mono`,
  `ProbabilityTheory.choquetIntegralNeg_anti_setFun`, `ProbabilityTheory.choquetIntegralNeg_anti`,
  `ProbabilityTheory.choquetIntegral_mono_setFun`, `ProbabilityTheory.choquetIntegral_mono`:
  monotonicity in the set function `V` and observable `X`.
* `ProbabilityTheory.choquetIntegralPos_const`,
  `ProbabilityTheory.choquetIntegralNeg_eq_zero_of_nonneg`,
  `ProbabilityTheory.choquetIntegral_eq_coe_choquetIntegralPos_of_nonneg`,
  `ProbabilityTheory.choquetIntegral_nonneg_of_nonneg`,
  `ProbabilityTheory.choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg`,
  `ProbabilityTheory.choquetIntegrable_iff_choquetIntegral_lt_top_of_nonneg`,
  `ProbabilityTheory.choquetIntegralNeg_const`,
  `ProbabilityTheory.choquetIntegral_const`: constant evaluations and nonnegative observable
  reductions.
* `ProbabilityTheory.tsum_ofReal_mul_le_choquetIntegralPos`,
  `ProbabilityTheory.tsum_ofReal_mul_lt_le_choquetIntegralPos`,
  `ProbabilityTheory.choquetIntegralPos_le_tsum_ofReal_mul`: dyadic/monotone tail-block `tsum`
  bounds on `(0, ∞)` for monotone nonnegative set functions.

## References

* Yi Wu, Xuejun Wang, *The von Bahr-Esseen type inequality under sub-linear expectations and
  applications*, arXiv:2312.08781 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Choquet integrals (`C_V`) and tail-block bounds -/

section ChoquetIntegral

/-- **Upper Choquet tail integral** `∫₀^∞ V(X ≥ t) dt` in `ℝ≥0∞`. -/
noncomputable def choquetIntegralPos {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (V {ω | t ≤ X ω})

/-- Function-level unfolding of `choquetIntegralPos V`. -/
theorem choquetIntegralPos_def {Ω : Type*} (V : Set Ω → ℝ) :
    choquetIntegralPos V =
      fun X ↦ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (V {ω | t ≤ X ω}) := by rfl

/-- Pointwise evaluation of `choquetIntegralPos V X`. -/
@[simp, grind =] theorem choquetIntegralPos_apply {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) :
    choquetIntegralPos V X =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (V {ω | t ≤ X ω}) := by rfl

/-- **Lower Choquet tail integral** `∫_{-∞}^0 (1 - V(X ≥ t)) dt` in `ℝ≥0∞`. -/
noncomputable def choquetIntegralNeg {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (1 - V {ω | t ≤ X ω})

/-- Function-level unfolding of `choquetIntegralNeg V`. -/
theorem choquetIntegralNeg_def {Ω : Type*} (V : Set Ω → ℝ) :
    choquetIntegralNeg V =
      fun X ↦ ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (1 - V {ω | t ≤ X ω}) := by rfl

/-- Pointwise evaluation of `choquetIntegralNeg V X`. -/
@[simp, grind =] theorem choquetIntegralNeg_apply {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) :
    choquetIntegralNeg V X =
      ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (1 - V {ω | t ≤ X ω}) := by rfl

/-- **Signed Choquet integral** `C_V[X] := ∫₀^∞ V(X ≥ t) dt - ∫_{-∞}^0 (1 - V(X ≥ t)) dt`. -/
noncomputable def choquetIntegral {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) : EReal :=
  (choquetIntegralPos V X : EReal) - (choquetIntegralNeg V X : EReal)

/-- Function-level unfolding of `choquetIntegral V`. -/
theorem choquetIntegral_def {Ω : Type*} (V : Set Ω → ℝ) :
    choquetIntegral V =
      fun X ↦ (choquetIntegralPos V X : EReal) - (choquetIntegralNeg V X : EReal) := by rfl

/-- Pointwise evaluation of `choquetIntegral V X`. -/
@[simp, grind =] theorem choquetIntegral_apply {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) :
    choquetIntegral V X =
      (choquetIntegralPos V X : EReal) - (choquetIntegralNeg V X : EReal) := by rfl

/-- **Choquet integrability predicate**: both positive and negative Choquet tail integrals are
finite in `ℝ≥0∞`. -/
def ChoquetIntegrable {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) : Prop :=
  choquetIntegralPos V X ≠ ⊤ ∧ choquetIntegralNeg V X ≠ ⊤

/-- Definitional unfolding of `ChoquetIntegrable V X`. -/
theorem choquetIntegrable_def {Ω : Type*} (V : Set Ω → ℝ) (X : Ω → ℝ) :
    ChoquetIntegrable V X = (choquetIntegralPos V X ≠ ⊤ ∧ choquetIntegralNeg V X ≠ ⊤) := by rfl

/-- Characterization of `ChoquetIntegrable V X`. -/
@[simp, grind =] theorem choquetIntegrable_iff {Ω : Type*} {V : Set Ω → ℝ} {X : Ω → ℝ} :
    ChoquetIntegrable V X ↔ choquetIntegralPos V X ≠ ⊤ ∧ choquetIntegralNeg V X ≠ ⊤ := by rfl

/-- Monotonicity of `choquetIntegralPos` with respect to the set function `V`. -/
theorem choquetIntegralPos_mono_setFun {Ω : Type*} {V₁ V₂ : Set Ω → ℝ}
    (hV : ∀ A, V₁ A ≤ V₂ A) (X : Ω → ℝ) :
    choquetIntegralPos V₁ X ≤ choquetIntegralPos V₂ X :=
  lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hV {ω | t ≤ X ω})

/-- Monotonicity of `choquetIntegralPos` in the observable `X ≤ Y` for monotone `V`. -/
theorem choquetIntegralPos_mono {Ω : Type*} {V : Set Ω → ℝ}
    (hV : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B) {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    choquetIntegralPos V X ≤ choquetIntegralPos V Y :=
  lintegral_mono fun _t ↦ ENNReal.ofReal_le_ofReal
    (hV (Set.ofPred_subset_ofPred.mpr fun ω ht ↦ ht.trans (hXY ω)))

/-- Antitonicity of `choquetIntegralNeg` with respect to the set function `V`. -/
theorem choquetIntegralNeg_anti_setFun {Ω : Type*} {V₁ V₂ : Set Ω → ℝ}
    (hV : ∀ A, V₁ A ≤ V₂ A) (X : Ω → ℝ) :
    choquetIntegralNeg V₂ X ≤ choquetIntegralNeg V₁ X :=
  lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left (hV {ω | t ≤ X ω}) 1)

/-- Antitonicity of `choquetIntegralNeg` in the observable `X ≤ Y` for monotone `V`. -/
theorem choquetIntegralNeg_anti {Ω : Type*} {V : Set Ω → ℝ}
    (hV : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B) {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    choquetIntegralNeg V Y ≤ choquetIntegralNeg V X :=
  lintegral_mono fun _t ↦ ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (hV (Set.ofPred_subset_ofPred.mpr fun ω ht ↦ ht.trans (hXY ω))) 1)

/-- Monotonicity of `choquetIntegral` with respect to the set function `V₁ ≤ V₂`. -/
theorem choquetIntegral_mono_setFun {Ω : Type*} {V₁ V₂ : Set Ω → ℝ}
    (hV : ∀ A, V₁ A ≤ V₂ A) (X : Ω → ℝ) :
    choquetIntegral V₁ X ≤ choquetIntegral V₂ X :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (choquetIntegralPos_mono_setFun hV X))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (choquetIntegralNeg_anti_setFun hV X))

/-- Monotonicity of `choquetIntegral` in the observable `X ≤ Y` for monotone `V`. -/
theorem choquetIntegral_mono {Ω : Type*} {V : Set Ω → ℝ}
    (hV : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B) {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    choquetIntegral V X ≤ choquetIntegral V Y :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (choquetIntegralPos_mono hV hXY))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (choquetIntegralNeg_anti hV hXY))

/-- Evaluation of `choquetIntegralPos` on any constant observable `c : ℝ`. -/
theorem choquetIntegralPos_const {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) (hV_empty : V ∅ = 0) (c : ℝ) :
    choquetIntegralPos V (fun _ : Ω ↦ c) = ENNReal.ofReal c := by
  rw [choquetIntegralPos_apply]
  have heq : EqOn (fun t : ℝ ↦ ENNReal.ofReal (V {ω : Ω | t ≤ c}))
      ((Set.Ioc 0 c).indicator (fun _ ↦ (1 : ℝ≥0∞))) (Set.Ioi 0) := by
    intro t ht; dsimp only
    by_cases htc : t ≤ c
    · have hset : {ω : Ω | t ≤ c} = Set.univ := by ext ω; simp [htc]
      have hmem : t ∈ Set.Ioc 0 c := ⟨ht, htc⟩
      rw [hset, hV_univ, ENNReal.ofReal_one, Set.indicator_of_mem hmem]
    · have hset : {ω : Ω | t ≤ c} = ∅ := by ext ω; simp [htc]
      have hnmem : t ∉ Set.Ioc 0 c := fun h ↦ htc h.2
      rw [hset, hV_empty, ENNReal.ofReal_zero, Set.indicator_of_notMem hnmem]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi, max_eq_right le_rfl,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
    sub_zero, one_mul]

/-- Vanishing of `choquetIntegralNeg` on nonnegative observables when `V Set.univ = 1`. -/
theorem choquetIntegralNeg_eq_zero_of_nonneg {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    choquetIntegralNeg V X = 0 := by
  rw [choquetIntegralNeg_apply]
  have heq : EqOn (fun t : ℝ ↦ ENNReal.ofReal (1 - V {ω | t ≤ X ω}))
      (fun _ ↦ (0 : ℝ≥0∞)) (Set.Iio 0) := by
    intro t ht; dsimp only
    have hset : {ω | t ≤ X ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (le_of_lt ht).trans (hX ω)
    rw [hset, hV_univ, sub_self, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Iio heq, lintegral_zero]

/-- On nonnegative observables with `V Set.univ = 1`, `choquetIntegral V X` equals
`(choquetIntegralPos V X : EReal)`. -/
theorem choquetIntegral_eq_coe_choquetIntegralPos_of_nonneg {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    choquetIntegral V X = (choquetIntegralPos V X : EReal) := by
  rw [choquetIntegral_apply, choquetIntegralNeg_eq_zero_of_nonneg hV_univ hX,
    EReal.coe_ennreal_zero, sub_zero]

/-- On nonnegative observables with `V Set.univ = 1`, `0 ≤ choquetIntegral V X`. -/
theorem choquetIntegral_nonneg_of_nonneg {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ choquetIntegral V X := by
  rw [choquetIntegral_eq_coe_choquetIntegralPos_of_nonneg hV_univ hX]
  exact EReal.coe_ennreal_nonneg _

/-- On nonnegative observables with `V Set.univ = 1`, `ChoquetIntegrable V X` is equivalent to
`choquetIntegralPos V X ≠ ⊤`. -/
theorem choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    ChoquetIntegrable V X ↔ choquetIntegralPos V X ≠ ⊤ := by
  rw [choquetIntegrable_iff, choquetIntegralNeg_eq_zero_of_nonneg hV_univ hX]; simp

/-- On nonnegative observables with `V Set.univ = 1`, `ChoquetIntegrable V X` is equivalent to
`choquetIntegral V X < ⊤`. -/
theorem choquetIntegrable_iff_choquetIntegral_lt_top_of_nonneg {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    ChoquetIntegrable V X ↔ choquetIntegral V X < ⊤ := by
  rw [choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg hV_univ hX,
    choquetIntegral_eq_coe_choquetIntegralPos_of_nonneg hV_univ hX]
  simp only [lt_top_iff_ne_top, ne_eq, EReal.coe_ennreal_eq_top_iff]

/-- Evaluation of `choquetIntegralNeg` on any constant observable `c : ℝ`. -/
theorem choquetIntegralNeg_const {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) (hV_empty : V ∅ = 0) (c : ℝ) :
    choquetIntegralNeg V (fun _ : Ω ↦ c) = ENNReal.ofReal (-c) := by
  rw [choquetIntegralNeg_apply]
  have heq : EqOn (fun t : ℝ ↦ ENNReal.ofReal (1 - V {ω : Ω | t ≤ c}))
      ((Set.Ioc c 0).indicator (fun _ ↦ (1 : ℝ≥0∞))) (Set.Iio 0) := by
    intro t ht; dsimp only
    by_cases hct : c < t
    · have hset : {ω : Ω | t ≤ c} = ∅ := by ext ω; simp [not_le.mpr hct]
      have hmem : t ∈ Set.Ioc c 0 := ⟨hct, ht.le⟩
      rw [hset, hV_empty, sub_zero, ENNReal.ofReal_one, Set.indicator_of_mem hmem]
    · have hset : {ω : Ω | t ≤ c} = Set.univ := by ext ω; simp [not_lt.mp hct]
      have hnmem : t ∉ Set.Ioc c 0 := fun h ↦ hct h.1
      rw [hset, hV_univ, sub_self, ENNReal.ofReal_zero, Set.indicator_of_notMem hnmem]
  rw [setLIntegral_congr_fun measurableSet_Iio heq, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc c 0 ∩ Set.Iio 0 = Set.Ioo c 0 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
  rw [hinter, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, zero_sub, one_mul]

/-- Evaluation of the signed Choquet integral on any constant observable `c : ℝ`. -/
theorem choquetIntegral_const {Ω : Type*} {V : Set Ω → ℝ}
    (hV_univ : V Set.univ = 1) (hV_empty : V ∅ = 0) (c : ℝ) :
    choquetIntegral V (fun _ : Ω ↦ c) = (c : EReal) := by
  rw [choquetIntegral_apply, choquetIntegralPos_const hV_univ hV_empty c,
    choquetIntegralNeg_const hV_univ hV_empty c]
  rcases le_total 0 c with hc | hc
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc), EReal.coe_ennreal_zero, sub_zero,
      EReal.coe_ennreal_ofReal, max_eq_left hc]
  · rw [ENNReal.ofReal_of_nonpos hc, EReal.coe_ennreal_zero, zero_sub,
      EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hc), EReal.coe_neg, neg_neg]

private lemma antitone_choquetTail {Ω : Type*} {V : Set Ω → ℝ}
    (hV_mono : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B) (Y : Ω → ℝ) :
    Antitone (fun t : ℝ ↦ ENNReal.ofReal (V {ω | t ≤ Y ω})) := fun _t₁ _t₂ h₁₂ ↦
  ENNReal.ofReal_le_ofReal (hV_mono (Set.ofPred_subset_ofPred.mpr fun _ ht₂ ↦ h₁₂.trans ht₂))

private lemma pairwise_disjoint_Ioc_of_strictMono {b : ℕ → ℝ} (hb : StrictMono b) :
    Pairwise (fun j k : ℕ ↦ Disjoint (Set.Ioc (b j) (b (j + 1))) (Set.Ioc (b k) (b (k + 1)))) := by
  intro j k hne; rw [Set.disjoint_left]; intro t htj htk
  rcases hne.lt_or_gt with hjk | hkj
  · exact (htj.2.trans (hb.monotone (Nat.succ_le_of_lt hjk))).not_gt htk.1
  · exact (htk.2.trans (hb.monotone (Nat.succ_le_of_lt hkj))).not_gt htj.1

private lemma iUnion_Ioc_subset_Ioi {b : ℕ → ℝ} (hb0 : 0 ≤ b 0) (hb : StrictMono b) :
    (⋃ k : ℕ, Set.Ioc (b k) (b (k + 1))) ⊆ Set.Ioi (0 : ℝ) := by
  rintro t ht; rcases Set.mem_iUnion.mp ht with ⟨k, htk⟩
  exact (hb0.trans (hb.monotone (Nat.zero_le k))).trans_lt htk.1

private lemma Ioi_subset_Ioc_union_iUnion {b : ℕ → ℝ} (hb_top : Tendsto b atTop atTop) :
    Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 (b 0) ∪ ⋃ k : ℕ, Set.Ioc (b k) (b (k + 1)) := by
  classical
  intro t ht
  by_cases ht0 : t ≤ b 0
  · exact Or.inl ⟨ht, ht0⟩
  · obtain ⟨N, hN⟩ := (tendsto_atTop.mp hb_top t).exists
    let k : ℕ := Nat.find (⟨N, hN⟩ : ∃ n : ℕ, t ≤ b n)
    have hk : t ≤ b k := Nat.find_spec (⟨N, hN⟩ : ∃ n : ℕ, t ≤ b n)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (fun hk0 ↦ ht0 (hk0 ▸ hk))
    have hm_lt : m < k := by rw [hm_eq]; exact Nat.lt_succ_self m
    have hm : ¬ (t ≤ b m) := Nat.find_min (⟨N, hN⟩ : ∃ n : ℕ, t ≤ b n) hm_lt
    rw [hm_eq] at hk
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, lt_of_not_ge hm, hk⟩)

private lemma lintegral_Ioc_const_ofReal {a b c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ _t in Set.Ioc a b, ENNReal.ofReal c = ENNReal.ofReal ((b - a) * c) := by
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, ENNReal.ofReal_mul' hc, mul_comm]

/-- **Lower dyadic/monotone tail-block `tsum` bound (`≤` tail)** for `choquetIntegralPos`. -/
theorem tsum_ofReal_mul_le_choquetIntegralPos {Ω : Type*} {V : Set Ω → ℝ}
    (hV_mono : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B)
    (hV_nn : ∀ A, 0 ≤ V A) (Y : Ω → ℝ)
    {b : ℕ → ℝ} (hb0 : 0 ≤ b 0) (hb_mono : StrictMono b) :
    ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b (k + 1) ≤ Y ω}) ≤
      choquetIntegralPos V Y := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (V {ω | t ≤ Y ω})
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b (k + 1) ≤ Y ω}) ≤
      ∫⁻ t in Set.Ioc (b k) (b (k + 1)), f t := fun k ↦ by
    rw [← lintegral_Ioc_const_ofReal (hV_nn _)]
    exact setLIntegral_mono' measurableSet_Ioc fun _ ht ↦ antitone_choquetTail hV_mono Y ht.2
  calc ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b (k + 1) ≤ Y ω})
      ≤ ∑' k : ℕ, ∫⁻ t in Set.Ioc (b k) (b (k + 1)), f t := tsum_le_tsum hterm
    _ = ∫⁻ t in (⋃ k : ℕ, Set.Ioc (b k) (b (k + 1))), f t := by
        rw [← lintegral_iUnion (s := fun k ↦ Set.Ioc (b k) (b (k + 1)))
          (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_of_strictMono hb_mono)]
    _ ≤ choquetIntegralPos V Y := lintegral_mono_set (iUnion_Ioc_subset_Ioi hb0 hb_mono)

/-- **Lower dyadic/monotone tail-block `tsum` bound (`<` tail)** for `choquetIntegralPos`. -/
theorem tsum_ofReal_mul_lt_le_choquetIntegralPos {Ω : Type*} {V : Set Ω → ℝ}
    (hV_mono : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B)
    (hV_nn : ∀ A, 0 ≤ V A) (Y : Ω → ℝ)
    {b : ℕ → ℝ} (hb0 : 0 ≤ b 0) (hb_mono : StrictMono b) :
    ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b (k + 1) < Y ω}) ≤
      choquetIntegralPos V Y :=
  (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hV_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le))
    (sub_nonneg.mpr (hb_mono (Nat.lt_succ_self k)).le))).trans
    (tsum_ofReal_mul_le_choquetIntegralPos hV_mono hV_nn Y hb0 hb_mono)

/-- **Upper dyadic/monotone tail-block `tsum` bound** for `choquetIntegralPos`. -/
theorem choquetIntegralPos_le_tsum_ofReal_mul {Ω : Type*} {V : Set Ω → ℝ}
    (hV_mono : ∀ ⦃A B : Set Ω⦄, A ⊆ B → V A ≤ V B)
    (hV_nn : ∀ A, 0 ≤ V A) (Y : Ω → ℝ)
    {b : ℕ → ℝ} (hb0 : 0 ≤ b 0) (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop) :
    choquetIntegralPos V Y ≤
      ENNReal.ofReal (b 0 * V Set.univ) +
        ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b k < Y ω}) := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (V {ω | t ≤ Y ω})
  have h0_bound : ∫⁻ t in Set.Ioc 0 (b 0), f t ≤ ENNReal.ofReal (b 0 * V Set.univ) := by
    rw [show b 0 * V Set.univ = (b 0 - 0) * V Set.univ by ring,
      ← lintegral_Ioc_const_ofReal (hV_nn Set.univ)]
    exact setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
      ENNReal.ofReal_le_ofReal (hV_mono (Set.subset_univ _))
  have hk_bound : ∀ k : ℕ, ∫⁻ t in Set.Ioc (b k) (b (k + 1)), f t ≤
      ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b k < Y ω}) := fun k ↦ by
    rw [← lintegral_Ioc_const_ofReal (hV_nn _)]
    exact setLIntegral_mono' measurableSet_Ioc fun _ ht ↦
      ENNReal.ofReal_le_ofReal (hV_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ ht.1.trans_le hω))
  have hb0_use : 0 ≤ b 0 := hb0
  calc choquetIntegralPos V Y
      ≤ ∫⁻ t in Set.Ioc 0 (b 0) ∪ ⋃ k : ℕ, Set.Ioc (b k) (b (k + 1)), f t :=
        lintegral_mono_set (Ioi_subset_Ioc_union_iUnion hb_top)
    _ ≤ (∫⁻ t in Set.Ioc 0 (b 0), f t) +
          ∫⁻ t in (⋃ k : ℕ, Set.Ioc (b k) (b (k + 1))), f t := lintegral_union_le _ _ _
    _ = (∫⁻ t in Set.Ioc 0 (b 0), f t) +
          ∑' k : ℕ, ∫⁻ t in Set.Ioc (b k) (b (k + 1)), f t := by
        rw [lintegral_iUnion (s := fun k ↦ Set.Ioc (b k) (b (k + 1)))
          (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_of_strictMono hb_mono)]
    _ ≤ ENNReal.ofReal (b 0 * V Set.univ) +
          ∑' k : ℕ, ENNReal.ofReal ((b (k + 1) - b k) * V {ω | b k < Y ω}) := by
        simpa only [hb0_use] using add_le_add h0_bound (tsum_le_tsum hk_bound)

end ChoquetIntegral

end ProbabilityTheory

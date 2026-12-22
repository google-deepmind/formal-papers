module

public import PaperLib.InformationTheory.VajdaPinsker.Basic

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Binette's Reverse Pinsker Inequality and Exact Upper Envelope

This module defines Binette's reverse Pinsker constant `InformationTheory.binetteConst`, the
bounded-density total-variation constraint `InformationTheory.IsReversePinskerPair`, and the
universe-polymorphic supremum `InformationTheory.reversePinskerUpper`, proves Binette's sharp
reverse Pinsker upper bound on `InformationTheory.klDiv` for arbitrary probability spaces,
constructs explicit three-point extremal measures on `Fin 3`, characterizes exact parameter
feasibility, and establishes the two-sided Vajda–Binette sandwich.

## Main declarations

* `InformationTheory.binetteConst`, `InformationTheory.binetteConst_def`,
  `InformationTheory.binetteConst_eq_inv`, `InformationTheory.binetteConst_one_left`,
  `InformationTheory.binetteConst_one_right`, `InformationTheory.binetteConst_eq_klFun_div_add`,
  `InformationTheory.binetteConst_pos`, `InformationTheory.binetteConst_nonneg`: Binette's
  constant, reciprocal-log identity, boundary evaluations, and sign bounds.
* `InformationTheory.IsReversePinskerPair`, `InformationTheory.isReversePinskerPair_def`,
  `InformationTheory.isReversePinskerPair_iff`, `InformationTheory.reversePinskerUpper`,
  `InformationTheory.reversePinskerUpper_def`: constrained probability-pair predicate (using
  `ℝ≥0∞`-valued `essInf` and `essSup`) and sharp upper envelope.
* `InformationTheory.le_one_of_isReversePinskerPair`,
  `InformationTheory.one_le_of_isReversePinskerPair`,
  `InformationTheory.eq_one_and_eq_zero_of_isReversePinskerPair_of_eq_one`,
  `InformationTheory.probTvDist_le_binette_ratio`: necessary parameter bounds and the sharp
  total-variation ratio upper bound.
* `InformationTheory.klDiv_le_ofReal_probTvDist_mul_binetteConst`,
  `InformationTheory.klDiv_le_ofReal_mul_binetteConst_of_isReversePinskerPair`,
  `InformationTheory.klDiv_le_ofReal_binette_ratio`: Binette's reverse Pinsker inequalities.
* `InformationTheory.binetteThreePointP`, `InformationTheory.binetteThreePointQ`,
  `InformationTheory.binetteThreePointP_def`, `InformationTheory.binetteThreePointQ_def`,
  `InformationTheory.binetteThreePoint_isReversePinskerPair`,
  `InformationTheory.klDiv_binetteThreePoint_eq`,
  `InformationTheory.isReversePinskerPair_nonempty_iff`,
  `InformationTheory.reversePinskerUpper_eq_ofReal_mul_binetteConst`,
  `InformationTheory.vajdaLowerBound_le_klDiv_le_reversePinskerUpper`,
  `InformationTheory.reversePinskerUpper_lt_top`,
  `InformationTheory.reversePinskerUpper_eq_zero_of_not_exists`,
  `InformationTheory.exists_isReversePinskerPair_sharp_witness`: sharp three-point attainment on
  `Fin 3`, exact feasibility characterization, exact evaluation and finiteness of
  `reversePinskerUpper`, two-sided Vajda–Binette sandwich, and non-vacuity sharpness witness.

## References

* Michele Caprio, *Refined Pinsker's and reverse Pinsker's inequalities for probability
  distributions of different dimensions*, arXiv:2203.00500 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Binette's constant -/

section BinetteConst

/-- Binette's reverse Pinsker constant
`(M * Real.log M) / (M - 1) + (m * Real.log m) / (1 - m)`. -/
noncomputable def binetteConst (m M : ℝ) : ℝ :=
  (M * Real.log M) / (M - 1) + (m * Real.log m) / (1 - m)

/-- Definitional unfolding of `binetteConst`. -/
theorem binetteConst_def (m M : ℝ) :
    binetteConst m M = (M * Real.log M) / (M - 1) + (m * Real.log m) / (1 - m) := by
  rfl

/-- Reciprocal-logarithm form of Binette's constant for `0 < m` and `0 < M`:
`Real.log M⁻¹ / (M⁻¹ - 1) + Real.log m⁻¹ / (1 - m⁻¹) = binetteConst m M`. -/
theorem binetteConst_eq_inv {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    Real.log M⁻¹ / (M⁻¹ - 1) + Real.log m⁻¹ / (1 - m⁻¹) = binetteConst m M := by
  rw [binetteConst_def]
  congr 1
  · rcases eq_or_ne M 1 with rfl | hM1
    · simp
    · have hM1' : M - 1 ≠ 0 := sub_ne_zero.mpr hM1
      have hMi : M⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hM1)
      rw [Real.log_inv]
      field_simp [hM.ne', hM1', hMi]
      ring
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · have hm1' : 1 - m ≠ 0 := sub_ne_zero.mpr hm1.symm
      have hmi : 1 - m⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hm1).symm
      rw [Real.log_inv]
      field_simp [hm.ne', hm1', hmi]
      ring

/-- Evaluation of `binetteConst` at `m = 1`: `binetteConst 1 M = (M * Real.log M) / (M - 1)`. -/
@[simp]
theorem binetteConst_one_left (M : ℝ) :
    binetteConst 1 M = (M * Real.log M) / (M - 1) := by
  simp [binetteConst_def]

/-- Evaluation of `binetteConst` at `M = 1`: `binetteConst m 1 = (m * Real.log m) / (1 - m)`. -/
@[simp]
theorem binetteConst_one_right (m : ℝ) :
    binetteConst m 1 = (m * Real.log m) / (1 - m) := by
  simp [binetteConst_def]

/-- Expression of `binetteConst m M` as the sum of the two `klFun` secant slopes when `m ≠ 1`
and `M ≠ 1`. -/
theorem binetteConst_eq_klFun_div_add {m M : ℝ} (hm1 : m ≠ 1) (hM1 : M ≠ 1) :
    binetteConst m M = klFun M / (M - 1) + klFun m / (1 - m) := by
  have hM1' : M - 1 ≠ 0 := sub_ne_zero.mpr hM1
  have hm1' : 1 - m ≠ 0 := sub_ne_zero.mpr hm1.symm
  rw [binetteConst_def, klFun_apply, klFun_apply]
  field_simp [hM1', hm1']
  ring

/-- Strict positivity of `binetteConst m M` on the nondegenerate regime `0 ≤ m < 1 < M`. -/
theorem binetteConst_pos {m M : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hM1 : 1 < M) :
    0 < binetteConst m M := by
  rw [binetteConst_eq_klFun_div_add hm1.ne hM1.ne']
  have hklM : 0 < klFun M :=
    lt_of_le_of_ne (klFun_nonneg (by linarith)) fun h ↦
      hM1.ne' ((klFun_eq_zero_iff (by linarith)).mp h.symm)
  have hklm : 0 < klFun m :=
    lt_of_le_of_ne (klFun_nonneg hm0) fun h ↦
      hm1.ne ((klFun_eq_zero_iff hm0).mp h.symm)
  exact add_pos (div_pos hklM (sub_pos.mpr hM1)) (div_pos hklm (sub_pos.mpr hm1))

/-- Nonnegativity of `binetteConst m M` when `0 < m ≤ 1 ≤ M` and `M = 1 → m = 1`. -/
theorem binetteConst_nonneg {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (h : M = 1 → m = 1) : 0 ≤ binetteConst m M := by
  rcases eq_or_lt_of_le hM1 with rfl | hM_gt
  · have hm_eq : m = 1 := h rfl
    subst hm_eq
    simp
  · rcases eq_or_lt_of_le hm1 with rfl | hm_lt
    · rw [binetteConst_one_left]
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hM1)) (by linarith)
    · exact (binetteConst_pos hm0.le hm_lt hM_gt).le

end BinetteConst

/-! ### Reverse Pinsker pairs, upper envelope, and necessary conditions -/

section ReversePinskerPair

/-- Predicate characterizing pairs of probability measures `(P, Q)` with `P ≪ Q`, essential
density bounds `essInf (P.rnDeriv Q) Q = ENNReal.ofReal m` and
`essSup (P.rnDeriv Q) Q = ENNReal.ofReal M`, and normalized total-variation distance
`ProbabilityTheory.probTvDist P Q = δ`. -/
def IsReversePinskerPair {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    (δ m M : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
    essInf (P.rnDeriv Q) Q = ENNReal.ofReal m ∧
    essSup (P.rnDeriv Q) Q = ENNReal.ofReal M ∧
    ProbabilityTheory.probTvDist P Q = δ

/-- Definitional unfolding of `IsReversePinskerPair`. -/
theorem isReversePinskerPair_def {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    (δ m M : ℝ) :
    IsReversePinskerPair P Q δ m M =
      (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
        essInf (P.rnDeriv Q) Q = ENNReal.ofReal m ∧
        essSup (P.rnDeriv Q) Q = ENNReal.ofReal M ∧
        ProbabilityTheory.probTvDist P Q = δ) := by
  rfl

/-- Characterization of `IsReversePinskerPair P Q δ m M`. -/
@[simp, grind =]
theorem isReversePinskerPair_iff {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {δ m M : ℝ} :
    IsReversePinskerPair P Q δ m M ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
        essInf (P.rnDeriv Q) Q = ENNReal.ofReal m ∧
        essSup (P.rnDeriv Q) Q = ENNReal.ofReal M ∧
        ProbabilityTheory.probTvDist P Q = δ :=
  Iff.rfl

/-- Sharp upper envelope on `klDiv P Q` over all measurable spaces `(Ω : Type)` and pairs
`(P, Q)` satisfying `IsReversePinskerPair P Q δ m M`. -/
noncomputable def reversePinskerUpper (δ m M : ℝ) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Q : @Measure Ω mΩ)
    (_ : @IsReversePinskerPair Ω mΩ P Q δ m M), @klDiv Ω mΩ P Q

/-- Definitional unfolding of `reversePinskerUpper`. -/
theorem reversePinskerUpper_def (δ m M : ℝ) :
    reversePinskerUpper δ m M =
      ⨆ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Q : @Measure Ω mΩ)
        (_ : @IsReversePinskerPair Ω mΩ P Q δ m M), @klDiv Ω mΩ P Q := by
  rfl

private lemma ae_rnDeriv_mem_Icc_of_essInf_essSup {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) {m M : ℝ}
    (hinf : essInf (P.rnDeriv Q) Q = ENNReal.ofReal m)
    (hsup : essSup (P.rnDeriv Q) Q = ENNReal.ofReal M) :
    ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M := by
  have h1 : ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x := by
    rw [← hinf]
    exact ae_essInf_le (f := P.rnDeriv Q)
  have h2 : ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ ENNReal.ofReal M := by
    rw [← hsup]
    exact ENNReal.ae_le_essSup (P.rnDeriv Q)
  exact h1.and h2

private lemma ae_toReal_rnDeriv_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) {m M : ℝ} (hm0 : 0 ≤ m) (hM0 : 0 ≤ M)
    (hbound : ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂Q, m ≤ (P.rnDeriv Q x).toReal ∧ (P.rnDeriv Q x).toReal ≤ M := by
  filter_upwards [hbound] with x ⟨hx_low, hx_high⟩
  have hne : P.rnDeriv Q x ≠ ⊤ := (hx_high.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal hm0] using ENNReal.toReal_mono hne hx_low
  · simpa [ENNReal.toReal_ofReal hM0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_high

private lemma essInf_rnDeriv_le_one {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    essInf (P.rnDeriv Q) Q ≤ 1 := by
  calc essInf (P.rnDeriv Q) Q
      = ∫⁻ _, essInf (P.rnDeriv Q) Q ∂Q := by simp
    _ ≤ ∫⁻ x, P.rnDeriv Q x ∂Q := lintegral_mono_ae (ae_essInf_le (f := P.rnDeriv Q))
    _ = 1 := by rw [Measure.lintegral_rnDeriv hPQ, measure_univ]

private lemma one_le_essSup_rnDeriv {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    1 ≤ essSup (P.rnDeriv Q) Q := by
  calc (1 : ℝ≥0∞)
      = ∫⁻ x, P.rnDeriv Q x ∂Q := by rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
    _ ≤ ∫⁻ _, essSup (P.rnDeriv Q) Q ∂Q := lintegral_mono_ae (ENNReal.ae_le_essSup _)
    _ = essSup (P.rnDeriv Q) Q := by simp

private lemma eq_of_one_le_ae_rnDeriv {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hle : ∀ᵐ x ∂Q, 1 ≤ P.rnDeriv Q x) : P = Q := by
  set r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hsub_int : Integrable (fun x ↦ r x - 1) Q := hr_int.sub (integrable_const 1)
  have hsub_nonneg : ∀ᵐ x ∂Q, 0 ≤ r x - 1 := by
    filter_upwards [hle, P.rnDeriv_ne_top Q] with x hx htop
    have hx' : 1 ≤ r x := by simpa using ENNReal.toReal_mono htop hx
    linarith
  have hsub_int_zero : ∫ x, (r x - 1) ∂Q = 0 := by
    rw [integral_sub hr_int (integrable_const 1), Measure.integral_toReal_rnDeriv hPQ,
      integral_const, probReal_univ, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hae0 : (fun x ↦ r x - 1) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_int_zero
  refine (Measure.rnDeriv_eq_one_iff_eq hPQ).mp ?_
  filter_upwards [hae0, P.rnDeriv_ne_top Q] with x hx htop
  rw [Pi.one_apply, ← ENNReal.ofReal_toReal htop]
  change ENNReal.ofReal (r x) = 1
  rw [sub_eq_zero.mp hx, ENNReal.ofReal_one]

private lemma eq_of_ae_rnDeriv_le_one {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hle : ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ 1) : P = Q := by
  set r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hsub_int : Integrable (fun x ↦ 1 - r x) Q := (integrable_const 1).sub hr_int
  have hsub_nonneg : ∀ᵐ x ∂Q, 0 ≤ 1 - r x := by
    filter_upwards [hle] with x hx
    have hx' : r x ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
    linarith
  have hsub_int_zero : ∫ x, (1 - r x) ∂Q = 0 := by
    rw [integral_sub (integrable_const 1) hr_int, integral_const, probReal_univ,
      Measure.integral_toReal_rnDeriv hPQ, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hae0 : (fun x ↦ 1 - r x) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_int_zero
  refine (Measure.rnDeriv_eq_one_iff_eq hPQ).mp ?_
  filter_upwards [hae0, P.rnDeriv_ne_top Q] with x hx htop
  rw [Pi.one_apply, ← ENNReal.ofReal_toReal htop]
  change ENNReal.ofReal (r x) = 1
  rw [show r x = 1 by linarith [show 1 - r x = 0 from hx], ENNReal.ofReal_one]

/-- Any `IsReversePinskerPair P Q δ m M` satisfies `m ≤ 1`. -/
theorem le_one_of_isReversePinskerPair {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) : m ≤ 1 := by
  obtain ⟨_, _, hPQ, hinf, _, _⟩ := h
  have hle : ENNReal.ofReal m ≤ 1 := hinf ▸ essInf_rnDeriv_le_one P Q hPQ
  exact ENNReal.ofReal_le_one.mp hle

/-- Any `IsReversePinskerPair P Q δ m M` satisfies `1 ≤ M`. -/
theorem one_le_of_isReversePinskerPair {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) : 1 ≤ M := by
  obtain ⟨_, _, hPQ, _, hsup, _⟩ := h
  have hle : 1 ≤ ENNReal.ofReal M := hsup ▸ one_le_essSup_rnDeriv P Q hPQ
  by_contra hlt
  push Not at hlt
  exact absurd hle (ENNReal.ofReal_lt_one.mpr hlt).not_ge

/-- Degeneracy of `IsReversePinskerPair` when either `m = 1` or `M = 1`: this forces `m = 1`,
`M = 1`, `δ = 0`, `P = Q`, and `klDiv P Q = 0`. -/
theorem eq_one_and_eq_zero_of_isReversePinskerPair_of_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M)
    (h1 : m = 1 ∨ M = 1) :
    m = 1 ∧ M = 1 ∧ δ = 0 ∧ P = Q ∧ klDiv P Q = 0 := by
  obtain ⟨hP, hQ, hPQ, hinf, hsup, htv⟩ := h
  have hPQ_eq : P = Q := by
    rcases h1 with rfl | rfl
    · refine eq_of_one_le_ae_rnDeriv P Q hPQ ?_
      have hae : ∀ᵐ x ∂Q, essInf (P.rnDeriv Q) Q ≤ P.rnDeriv Q x :=
        ae_essInf_le (f := P.rnDeriv Q)
      simpa [hinf] using hae
    · refine eq_of_ae_rnDeriv_le_one P Q hPQ ?_
      have hae : ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ essSup (P.rnDeriv Q) Q := ENNReal.ae_le_essSup _
      simpa [hsup] using hae
  have hrn1 : P.rnDeriv Q =ᵐ[Q] fun _ ↦ (1 : ℝ≥0∞) := by
    simpa [hPQ_eq] using Q.rnDeriv_self
  have hinf1 : ENNReal.ofReal m = 1 := by
    rw [← hinf, essInf_congr_ae hrn1, essInf_const']
  have hsup1 : ENNReal.ofReal M = 1 := by
    rw [← hsup, essSup_congr_ae hrn1, essSup_const']
  have hm1 : m = 1 := by
    simpa using (ENNReal.ofReal_eq_one).mp hinf1
  have hM1 : M = 1 := by
    simpa using (ENNReal.ofReal_eq_one).mp hsup1
  have hδ0 : δ = 0 := by
    rw [← htv, hPQ_eq, probTvDist_self]
  have hkl0 : klDiv P Q = 0 := by
    rw [hPQ_eq, klDiv_self]
  exact ⟨hm1, hM1, hδ0, hPQ_eq, hkl0⟩

private lemma pos_of_isReversePinskerPair_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M)
    (hm1 : m < 1) : 0 < δ := by
  obtain ⟨_, _, _, hinf, _, htv⟩ := h
  refine lt_of_le_of_ne (htv ▸ probTvDist_nonneg P Q) fun h0 ↦ ?_
  have htv0 : probTvDist P Q = 0 := htv.trans h0.symm
  rw [probTvDist_def, mul_eq_zero] at htv0
  have htv0' : tvDist P Q = 0 := htv0.resolve_left (by norm_num)
  have hPQ_eq : P = Q := tvDist_eq_zero_iff.mp htv0'
  have hrn1 : P.rnDeriv Q =ᵐ[Q] fun _ ↦ (1 : ℝ≥0∞) := by
    simpa [hPQ_eq] using Q.rnDeriv_self
  have hinf1 : ENNReal.ofReal m = 1 := by rw [← hinf, essInf_congr_ae hrn1, essInf_const']
  exact hm1.ne ((ENNReal.ofReal_eq_one).mp hinf1)

end ReversePinskerPair

/-! ### Binette's reverse Pinsker inequality and total-variation ratio bound -/

section BinetteInequality

private lemma max_sub_zero_eq (u : ℝ) : max u 0 = (u + |u|) / 2 := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

private lemma max_neg_zero_eq (u : ℝ) : max (-u) 0 = (|u| - u) / 2 := by
  rw [max_sub_zero_eq (-u), abs_neg]
  ring

private lemma integral_pos_part_rnDeriv_sub_one_eq_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    let r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
    Integrable (fun x ↦ max (r x - 1) 0) Q ∧
      Integrable (fun x ↦ max (1 - r x) 0) Q ∧
      ∫ x, max (r x - 1) 0 ∂Q = ProbabilityTheory.probTvDist P Q ∧
      ∫ x, max (1 - r x) 0 ∂Q = ProbabilityTheory.probTvDist P Q := by
  intro r
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hsub : Integrable (fun x ↦ r x - 1) Q := hr.sub (integrable_const 1)
  have habs : Integrable (fun x ↦ |r x - 1|) Q := hsub.abs
  have hpos_eq : (fun x ↦ max (r x - 1) 0) = fun x ↦ (r x - 1 + |r x - 1|) / 2 :=
    funext fun x ↦ max_sub_zero_eq (r x - 1)
  have hneg_eq : (fun x ↦ max (1 - r x) 0) = fun x ↦ (|r x - 1| - (r x - 1)) / 2 :=
    funext fun x ↦ by simpa [neg_sub] using max_neg_zero_eq (r x - 1)
  have hint_pos : Integrable (fun x ↦ max (r x - 1) 0) Q := by
    rw [hpos_eq]; exact (hsub.add habs).div_const 2
  have hint_neg : Integrable (fun x ↦ max (1 - r x) 0) Q := by
    rw [hneg_eq]; exact (habs.sub hsub).div_const 2
  have hint_sub : ∫ x, (r x - 1) ∂Q = 0 := by
    rw [integral_sub hr (integrable_const 1), Measure.integral_toReal_rnDeriv hPQ,
      integral_const, probReal_univ, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hint_abs : ∫ x, |r x - 1| ∂Q = 2 * ProbabilityTheory.probTvDist P Q := by
    have htv := tvDist_eq_integral_abs_rnDeriv_of_ac hPQ
    have hcomm : (fun x ↦ |r x - 1|) = fun x ↦ |1 - r x| := funext fun x ↦ abs_sub_comm _ _
    rw [hcomm, ← htv, probTvDist_def]
    ring
  refine ⟨hint_pos, hint_neg, ?_, ?_⟩
  · rw [hpos_eq, integral_div, integral_add hsub habs, hint_sub, hint_abs, zero_add]
    ring
  · rw [hneg_eq, integral_div, integral_sub habs hsub, hint_sub, hint_abs, sub_zero]
    ring

private lemma max_sub_one_le_ratio_mul_sub {m M u : ℝ} (hm1 : m < 1) (hM1 : 1 < M)
    (hmu : m ≤ u) (huM : u ≤ M) :
    max (u - 1) 0 ≤ ((M - 1) / (M - m)) * (u - m) := by
  have hMm : 0 < M - m := by linarith
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [max_eq_right (sub_nonpos.mpr hu1)]
    exact mul_nonneg (div_nonneg (by linarith) hMm.le) (by linarith)
  · rw [max_eq_left (sub_nonneg.mpr hu1.le), div_mul_eq_mul_div, le_div_iff₀ hMm]
    nlinarith [mul_nonneg (sub_pos.mpr hm1).le (sub_nonneg.mpr huM)]

private lemma probTvDist_le_binette_ratio_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {m M : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hM1 : 1 < M)
    (hbound : ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M) :
    ProbabilityTheory.probTvDist P Q ≤ (1 - m) * (M - 1) / (M - m) := by
  set r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_bounds := ae_toReal_rnDeriv_mem_Icc P Q hm0 (by linarith) hbound
  obtain ⟨hint_pos, _, hint_pos_eq, _⟩ :=
    integral_pos_part_rnDeriv_sub_one_eq_probTvDist P Q hPQ
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hrhs_int : Integrable (fun x ↦ ((M - 1) / (M - m)) * (r x - m)) Q :=
    (hr_int.sub (integrable_const m)).const_mul ((M - 1) / (M - m))
  have hae : ∀ᵐ x ∂Q, max (r x - 1) 0 ≤ ((M - 1) / (M - m)) * (r x - m) := by
    filter_upwards [hr_bounds] with x ⟨hx_low, hx_high⟩
    exact max_sub_one_le_ratio_mul_sub hm1 hM1 hx_low hx_high
  calc ProbabilityTheory.probTvDist P Q
      = ∫ x, max (r x - 1) 0 ∂Q := hint_pos_eq.symm
    _ ≤ ∫ x, ((M - 1) / (M - m)) * (r x - m) ∂Q :=
        integral_mono_ae hint_pos hrhs_int hae
    _ = ((M - 1) / (M - m)) * (1 - m) := by
        rw [integral_const_mul, integral_sub hr_int (integrable_const m),
          Measure.integral_toReal_rnDeriv hPQ, integral_const, probReal_univ, probReal_univ,
          smul_eq_mul, one_mul]
    _ = (1 - m) * (M - 1) / (M - m) := by ring

/-- Sharp upper bound on total variation for any `IsReversePinskerPair P Q δ m M` with
`0 < m < 1 < M`: `δ ≤ (1 - m) * (M - 1) / (M - m)`. -/
theorem probTvDist_le_binette_ratio {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) (hm0 : 0 < m) (hm1 : m < 1)
    (hM1 : 1 < M) :
    δ ≤ (1 - m) * (M - 1) / (M - m) := by
  obtain ⟨_, _, hPQ, hinf, hsup, htv⟩ := h
  rw [← htv]
  exact probTvDist_le_binette_ratio_of_ae P Q hPQ hm0.le hm1 hM1
    (ae_rnDeriv_mem_Icc_of_essInf_essSup P Q hinf hsup)

private lemma klFun_le_secant_Icc {a b u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hau : a ≤ u) (hub : u ≤ b) :
    klFun u ≤ ((b - u) / (b - a)) * klFun a + ((u - a) / (b - a)) * klFun b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hwa : 0 ≤ (b - u) / (b - a) := div_nonneg (sub_nonneg.mpr hub) hba.le
  have hwb : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr hau) hba.le
  have hw1 : (b - u) / (b - a) + (u - a) / (b - a) = 1 := by
    rw [← add_div, show b - u + (u - a) = b - a by ring, div_self hba.ne']
  have hcomb : ((b - u) / (b - a)) • a + ((u - a) / (b - a)) • b = u := by
    simp only [smul_eq_mul]; field_simp [hba.ne']; ring
  have hcvx := convexOn_klFun.2 ha (ha.trans hab.le) hwa hwb hw1
  rw [hcomb] at hcvx
  simpa only [smul_eq_mul] using hcvx

private lemma klFun_le_binette_secants {m M u : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hM1 : 1 < M)
    (hmu : m ≤ u) (huM : u ≤ M) :
    klFun u ≤ (klFun M / (M - 1)) * max (u - 1) 0 + (klFun m / (1 - m)) * max (1 - u) 0 := by
  rcases le_total 1 u with hu1 | hu1
  · have h := klFun_le_secant_Icc (zero_le_one' ℝ) hM1 hu1 huM
    rw [klFun_one, mul_zero, zero_add] at h
    rw [max_eq_left (sub_nonneg.mpr hu1), max_eq_right (sub_nonpos.mpr hu1), mul_zero, add_zero]
    exact h.trans_eq (by ring)
  · have h := klFun_le_secant_Icc hm0 hm1 hmu hu1
    rw [klFun_one, mul_zero, add_zero] at h
    rw [max_eq_right (sub_nonpos.mpr hu1), max_eq_left (sub_nonneg.mpr hu1), mul_zero, zero_add]
    exact h.trans_eq (by ring)

private lemma klDiv_le_ofReal_of_ae_klFun_le {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q)
    {g : Ω → ℝ} (hg : Integrable g Q)
    (hae : ∀ᵐ x ∂Q, klFun (P.rnDeriv Q x).toReal ≤ g x) :
    klDiv P Q ≤ ENNReal.ofReal (∫ x, g x ∂Q) := by
  have hkl : Integrable (fun x ↦ klFun (P.rnDeriv Q x).toReal) Q := by
    refine hg.mono' (stronglyMeasurable_klFun.comp_measurable
      (P.measurable_rnDeriv Q).ennreal_toReal).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
    exact hx
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hPQ, (integrable_klFun_rnDeriv_iff hPQ).mp hkl⟩]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae hkl hg hae)

/-- **Binette's reverse Pinsker inequality** for probability measures with `P ≪ Q` and
`Q`-almost-everywhere density bounds `m ≤ dP/dQ ≤ M`. -/
theorem klDiv_le_ofReal_probTvDist_mul_binetteConst {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hbound : ∀ᵐ x ∂Q, ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M) :
    klDiv P Q ≤ ENNReal.ofReal (ProbabilityTheory.probTvDist P Q * binetteConst m M) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm_lt
  · have hPQ_eq : P = Q := by
      refine eq_of_one_le_ae_rnDeriv P Q hPQ ?_
      filter_upwards [hbound] with x ⟨hx, _⟩
      simpa using hx
    simp [hPQ_eq]
  rcases eq_or_lt_of_le hM1 with rfl | hM_gt
  · have hPQ_eq : P = Q := by
      refine eq_of_ae_rnDeriv_le_one P Q hPQ ?_
      filter_upwards [hbound] with x ⟨_, hx⟩
      simpa using hx
    simp [hPQ_eq]
  set r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_bounds := ae_toReal_rnDeriv_mem_Icc P Q hm0.le (by linarith) hbound
  obtain ⟨hint_pos, hint_neg, hint_pos_eq, hint_neg_eq⟩ :=
    integral_pos_part_rnDeriv_sub_one_eq_probTvDist P Q hPQ
  set cM : ℝ := klFun M / (M - 1)
  set cm : ℝ := klFun m / (1 - m)
  have hrhs_int : Integrable (fun x ↦ cM * max (r x - 1) 0 + cm * max (1 - r x) 0) Q :=
    (hint_pos.const_mul cM).add (hint_neg.const_mul cm)
  have hae_kl : ∀ᵐ x ∂Q, klFun (r x) ≤ cM * max (r x - 1) 0 + cm * max (1 - r x) 0 := by
    filter_upwards [hr_bounds] with x ⟨hx_low, hx_high⟩
    exact klFun_le_binette_secants hm0.le hm_lt hM_gt hx_low hx_high
  have hle := klDiv_le_ofReal_of_ae_klFun_le P Q hPQ hrhs_int hae_kl
  refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [integral_add (hint_pos.const_mul cM) (hint_neg.const_mul cm),
    integral_const_mul, integral_const_mul, hint_pos_eq, hint_neg_eq,
    binetteConst_eq_klFun_div_add hm_lt.ne hM_gt.ne']
  dsimp [cM, cm]
  ring

/-- **Binette's reverse Pinsker inequality** for any `IsReversePinskerPair P Q δ m M` with
`0 < m`: `klDiv P Q ≤ ENNReal.ofReal (δ * binetteConst m M)`. -/
theorem klDiv_le_ofReal_mul_binetteConst_of_isReversePinskerPair {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) (hm0 : 0 < m) :
    klDiv P Q ≤ ENNReal.ofReal (δ * binetteConst m M) := by
  have hm1 := le_one_of_isReversePinskerPair h
  have hM1 := one_le_of_isReversePinskerPair h
  obtain ⟨_, _, hPQ, hinf, hsup, htv⟩ := h
  rw [← htv]
  exact klDiv_le_ofReal_probTvDist_mul_binetteConst P Q hPQ hm0 hm1 hM1
    (ae_rnDeriv_mem_Icc_of_essInf_essSup P Q hinf hsup)

/-- **Ratio upper bound**: for any `IsReversePinskerPair P Q δ m M` with `0 < m < 1 < M`,
`klDiv P Q ≤ ENNReal.ofReal (((1 - m) * (M - 1) / (M - m)) * binetteConst m M)`. -/
theorem klDiv_le_ofReal_binette_ratio {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) (hm0 : 0 < m) (hm1 : m < 1)
    (hM1 : 1 < M) :
    klDiv P Q ≤ ENNReal.ofReal (((1 - m) * (M - 1) / (M - m)) * binetteConst m M) := by
  have hle := klDiv_le_ofReal_mul_binetteConst_of_isReversePinskerPair h hm0
  have hrat := probTvDist_le_binette_ratio h hm0 hm1 hM1
  have hbc : 0 ≤ binetteConst m M := (binetteConst_pos hm0.le hm1 hM1).le
  exact hle.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrat hbc))

end BinetteInequality

/-! ### Sharp three-point attainment and exact evaluation of `reversePinskerUpper` -/

section ThreePointAttainment

/-- Reference three-point measure on `Fin 3` attaining Binette's reverse Pinsker upper bound,
assigning mass `δ / (1 - m)` to `0`, `δ / (M - 1)` to `1`, and `1 - δ / (1 - m) - δ / (M - 1)`
to `2` (which reduces to `Measure.dirac 2` at `m = 1, M = 1, δ = 0`). -/
noncomputable def binetteThreePointQ (δ m M : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (δ / (1 - m)) • Measure.dirac 0 +
    ENNReal.ofReal (δ / (M - 1)) • Measure.dirac 1 +
    ENNReal.ofReal (1 - δ / (1 - m) - δ / (M - 1)) • Measure.dirac 2

/-- Definitional unfolding of `binetteThreePointQ`. -/
theorem binetteThreePointQ_def (δ m M : ℝ) :
    binetteThreePointQ δ m M =
      ENNReal.ofReal (δ / (1 - m)) • Measure.dirac 0 +
        ENNReal.ofReal (δ / (M - 1)) • Measure.dirac 1 +
        ENNReal.ofReal (1 - δ / (1 - m) - δ / (M - 1)) • Measure.dirac 2 := by
  rfl

/-- Target three-point measure on `Fin 3` attaining Binette's reverse Pinsker upper bound,
assigning mass `m * (δ / (1 - m))` to `0`, `M * (δ / (M - 1))` to `1`, and
`1 - δ / (1 - m) - δ / (M - 1)` to `2` (which reduces to `Measure.dirac 2` at
`m = 1, M = 1, δ = 0`). -/
noncomputable def binetteThreePointP (δ m M : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (m * (δ / (1 - m))) • Measure.dirac 0 +
    ENNReal.ofReal (M * (δ / (M - 1))) • Measure.dirac 1 +
    ENNReal.ofReal (1 - δ / (1 - m) - δ / (M - 1)) • Measure.dirac 2

/-- Definitional unfolding of `binetteThreePointP`. -/
theorem binetteThreePointP_def (δ m M : ℝ) :
    binetteThreePointP δ m M =
      ENNReal.ofReal (m * (δ / (1 - m))) • Measure.dirac 0 +
        ENNReal.ofReal (M * (δ / (M - 1))) • Measure.dirac 1 +
        ENNReal.ofReal (1 - δ / (1 - m) - δ / (M - 1)) • Measure.dirac 2 := by
  rfl

private lemma threePoint_apply_univ (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac 1 +
      ENNReal.ofReal c • Measure.dirac 2) : Measure (Fin 3)) Set.univ =
        ENNReal.ofReal (a + b + c) := by
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc]

private lemma threePoint_singleton_zero (a b c : ℝ) :
    ((ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac 1 +
      ENNReal.ofReal c • Measure.dirac 2) : Measure (Fin 3)) {0} = ENNReal.ofReal a := by
  simp

private lemma threePoint_singleton_one (a b c : ℝ) :
    ((ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac 1 +
      ENNReal.ofReal c • Measure.dirac 2) : Measure (Fin 3)) {1} = ENNReal.ofReal b := by
  simp

private lemma threePoint_singleton_two (a b c : ℝ) :
    ((ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac 1 +
      ENNReal.ofReal c • Measure.dirac 2) : Measure (Fin 3)) {2} = ENNReal.ofReal c := by
  simp

private lemma threePoint_weights_nonneg {δ m M : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hM1 : 1 < M)
    (hδ0 : 0 < δ) (hδ : δ ≤ (1 - m) * (M - 1) / (M - m)) :
    0 < δ / (1 - m) ∧ 0 < δ / (M - 1) ∧
      0 ≤ 1 - δ / (1 - m) - δ / (M - 1) ∧
      0 < m * (δ / (1 - m)) ∧ 0 < M * (δ / (M - 1)) ∧
      m * (δ / (1 - m)) + M * (δ / (M - 1)) + (1 - δ / (1 - m) - δ / (M - 1)) = 1 := by
  have hm_sub : 0 < 1 - m := sub_pos.mpr hm1
  have hM_sub : 0 < M - 1 := sub_pos.mpr hM1
  have hMm : 0 < M - m := by linarith
  have hq0 : 0 < δ / (1 - m) := div_pos hδ0 hm_sub
  have hq1 : 0 < δ / (M - 1) := div_pos hδ0 hM_sub
  have hq01 : δ / (1 - m) + δ / (M - 1) ≤ 1 := by
    have heq : δ / (1 - m) + δ / (M - 1) = δ * (M - m) / ((1 - m) * (M - 1)) := by
      field_simp [hm_sub.ne', hM_sub.ne']
      ring
    rw [heq, div_le_one (mul_pos hm_sub hM_sub)]
    exact (le_div_iff₀ hMm).mp hδ
  have hq2 : 0 ≤ 1 - δ / (1 - m) - δ / (M - 1) := by linarith
  have hp0 : 0 < m * (δ / (1 - m)) := mul_pos hm0 hq0
  have hp1 : 0 < M * (δ / (M - 1)) := mul_pos (by linarith) hq1
  have hp_sum : m * (δ / (1 - m)) + M * (δ / (M - 1)) + (1 - δ / (1 - m) - δ / (M - 1)) = 1 := by
    field_simp [hm_sub.ne', hM_sub.ne']
    ring
  exact ⟨hq0, hq1, hq2, hp0, hp1, hp_sum⟩

private lemma ac_fin_of_singleton_null {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P Q : Measure α} (h : ∀ x : α, Q {x} = 0 → P {x} = 0) :
    P ≪ Q := by
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.AbsolutelyContinuous.mk fun s _ hsQ ↦ ?_
  have hs_fin : s.Finite := Set.toFinite s
  rw [← hs_fin.coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ h x ?_
  exact measure_mono_null (Set.singleton_subset_iff.mpr (hs_fin.mem_toFinset.mp hx)) hsQ

private lemma of_ae_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {Q : Measure α} {R : α → Prop} (h : ∀ᵐ x ∂Q, R x) {a : α}
    (ha : Q {a} ≠ 0) : R a := by
  by_contra hna
  exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hna) h)

private lemma ae_singleton_ne_zero_fin {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q : Measure α) : ∀ᵐ x ∂Q, Q {x} ≠ 0 := by
  let _ : Fintype α := Fintype.ofFinite α
  change Q {x | ¬ Q {x} ≠ 0} = 0
  have hfin : {x : α | ¬ Q {x} ≠ 0}.Finite := Set.toFinite _
  rw [← hfin.coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simpa using (hfin.mem_toFinset.mp hx)

private lemma binetteThreePoint_one_one :
    binetteThreePointP 0 1 1 = Measure.dirac (2 : Fin 3) ∧
      binetteThreePointQ 0 1 1 = Measure.dirac (2 : Fin 3) := by
  simp [binetteThreePointP_def, binetteThreePointQ_def]

private lemma binetteThreePoint_atoms {δ m M : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hM1 : 1 < M)
    (hδ0 : 0 < δ) (hδ : δ ≤ (1 - m) * (M - 1) / (M - m)) :
    let P := binetteThreePointP δ m M
    let Q := binetteThreePointQ δ m M
    let q₀ := δ / (1 - m)
    let q₁ := δ / (M - 1)
    let q₂ := 1 - δ / (1 - m) - δ / (M - 1)
    let p₀ := m * (δ / (1 - m))
    let p₁ := M * (δ / (M - 1))
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P {0} = ENNReal.ofReal p₀ ∧ P {1} = ENNReal.ofReal p₁ ∧ P {2} = ENNReal.ofReal q₂ ∧
      Q {0} = ENNReal.ofReal q₀ ∧ Q {1} = ENNReal.ofReal q₁ ∧ Q {2} = ENNReal.ofReal q₂ ∧
      Q {0} ≠ 0 ∧ Q {1} ≠ 0 ∧
      P.rnDeriv Q 0 = ENNReal.ofReal m ∧ P.rnDeriv Q 1 = ENNReal.ofReal M := by
  obtain ⟨hq0, hq1, hq2, hp0, hp1, hp_sum⟩ :=
    threePoint_weights_nonneg hm0 hm1 hM1 hδ0 hδ
  set P := binetteThreePointP δ m M
  set Q := binetteThreePointQ δ m M
  set q₀ := δ / (1 - m)
  set q₁ := δ / (M - 1)
  set q₂ := 1 - δ / (1 - m) - δ / (M - 1)
  set p₀ := m * (δ / (1 - m))
  set p₁ := M * (δ / (M - 1))
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp [P]
    rw [binetteThreePointP_def, threePoint_apply_univ p₀ p₁ q₂ hp0.le hp1.le hq2, hp_sum,
      ENNReal.ofReal_one]
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    dsimp [Q]
    rw [binetteThreePointQ_def, threePoint_apply_univ q₀ q₁ q₂ hq0.le hq1.le hq2,
      show q₀ + q₁ + q₂ = 1 by dsimp [q₀, q₁, q₂]; ring, ENNReal.ofReal_one]
  have hP0 : P {0} = ENNReal.ofReal p₀ := by
    dsimp [P]; rw [binetteThreePointP_def]; exact threePoint_singleton_zero p₀ p₁ q₂
  have hP1 : P {1} = ENNReal.ofReal p₁ := by
    dsimp [P]; rw [binetteThreePointP_def]; exact threePoint_singleton_one p₀ p₁ q₂
  have hP2 : P {2} = ENNReal.ofReal q₂ := by
    dsimp [P]; rw [binetteThreePointP_def]; exact threePoint_singleton_two p₀ p₁ q₂
  have hQ0 : Q {0} = ENNReal.ofReal q₀ := by
    dsimp [Q]; rw [binetteThreePointQ_def]; exact threePoint_singleton_zero q₀ q₁ q₂
  have hQ1 : Q {1} = ENNReal.ofReal q₁ := by
    dsimp [Q]; rw [binetteThreePointQ_def]; exact threePoint_singleton_one q₀ q₁ q₂
  have hQ2 : Q {2} = ENNReal.ofReal q₂ := by
    dsimp [Q]; rw [binetteThreePointQ_def]; exact threePoint_singleton_two q₀ q₁ q₂
  have hQ0_ne : Q {0} ≠ 0 := by rw [hQ0]; exact (ENNReal.ofReal_pos.mpr hq0).ne'
  have hQ1_ne : Q {1} ≠ 0 := by rw [hQ1]; exact (ENNReal.ofReal_pos.mpr hq1).ne'
  have hrn0 : P.rnDeriv Q 0 = ENNReal.ofReal m := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ0_ne (measure_ne_top Q _), hP0, hQ0,
      ENNReal.ofReal_mul hm0.le,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
  have hrn1 : P.rnDeriv Q 1 = ENNReal.ofReal M := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ1_ne (measure_ne_top Q _), hP1, hQ1,
      ENNReal.ofReal_mul (by linarith),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hq1).ne' ENNReal.ofReal_ne_top]
  exact ⟨hP_prob, hQ_prob, hP0, hP1, hP2, hQ0, hQ1, hQ2, hQ0_ne, hQ1_ne, hrn0, hrn1⟩

/-- The explicit three-point pair `(binetteThreePointP δ m M, binetteThreePointQ δ m M)` on
`Fin 3 : Type` satisfies `IsReversePinskerPair _ _ δ m M` across both the degenerate point
`(m, M, δ) = (1, 1, 0)` and the nondegenerate regime `0 < m < 1 < M`,
`0 < δ ≤ (1 - m) * (M - 1) / (M - m)`. -/
theorem binetteThreePoint_isReversePinskerPair {δ m M : ℝ}
    (hfeas : (m = 1 ∧ M = 1 ∧ δ = 0) ∨
      (0 < m ∧ m < 1 ∧ 1 < M ∧ 0 < δ ∧ δ ≤ (1 - m) * (M - 1) / (M - m))) :
    IsReversePinskerPair (binetteThreePointP δ m M) (binetteThreePointQ δ m M) δ m M := by
  rcases hfeas with ⟨rfl, rfl, rfl⟩ | ⟨hm0, hm1, hM1, hδ0, hδ⟩
  · obtain ⟨hP, hQ⟩ := binetteThreePoint_one_one
    rw [hP, hQ]
    refine ⟨inferInstance, inferInstance, Measure.AbsolutelyContinuous.rfl, ?_, ?_, ?_⟩
    · have hrn : (Measure.dirac (2 : Fin 3)).rnDeriv (Measure.dirac 2) =ᵐ[Measure.dirac 2]
          fun _ ↦ (1 : ℝ≥0∞) := (Measure.dirac (2 : Fin 3)).rnDeriv_self
      rw [essInf_congr_ae hrn, essInf_const', ENNReal.ofReal_one]
    · have hrn : (Measure.dirac (2 : Fin 3)).rnDeriv (Measure.dirac 2) =ᵐ[Measure.dirac 2]
          fun _ ↦ (1 : ℝ≥0∞) := (Measure.dirac (2 : Fin 3)).rnDeriv_self
      rw [essSup_congr_ae hrn, essSup_const', ENNReal.ofReal_one]
    · exact probTvDist_self _
  · obtain ⟨hq0, hq1, hq2, hp0, hp1, _⟩ := threePoint_weights_nonneg hm0 hm1 hM1 hδ0 hδ
    obtain ⟨hP_prob, hQ_prob, hP0, hP1, hP2, hQ0, hQ1, hQ2, hQ0_ne, hQ1_ne, hrn0, hrn1⟩ :=
      binetteThreePoint_atoms hm0 hm1 hM1 hδ0 hδ
    set P := binetteThreePointP δ m M
    set Q := binetteThreePointQ δ m M
    set q₀ := δ / (1 - m)
    set q₁ := δ / (M - 1)
    set q₂ := 1 - δ / (1 - m) - δ / (M - 1)
    set p₀ := m * (δ / (1 - m))
    set p₁ := M * (δ / (M - 1))
    have hPQ : P ≪ Q := by
      refine ac_fin_of_singleton_null fun x hx ↦ ?_
      fin_cases x
      · exact absurd hx hQ0_ne
      · exact absurd hx hQ1_ne
      · dsimp at hx ⊢; rwa [hP2, ← hQ2]
    have hae_mem : ∀ᵐ x ∂Q,
        ENNReal.ofReal m ≤ P.rnDeriv Q x ∧ P.rnDeriv Q x ≤ ENNReal.ofReal M := by
      filter_upwards [ae_singleton_ne_zero_fin Q] with x hx
      fin_cases x
      · dsimp; rw [hrn0]; exact ⟨le_rfl, ENNReal.ofReal_le_ofReal (by linarith)⟩
      · dsimp; rw [hrn1]; exact ⟨ENNReal.ofReal_le_ofReal (by linarith), le_rfl⟩
      · have hrn2 : P.rnDeriv Q 2 = 1 := by
          rw [Measure.rnDeriv_eq_measure_singleton_div (by simpa using hx) (measure_ne_top Q _),
            hP2, hQ2, ENNReal.div_self (by simpa [hQ2] using hx) ENNReal.ofReal_ne_top]
        dsimp; rw [hrn2]
        exact ⟨ENNReal.ofReal_le_one.mpr hm1.le, ENNReal.one_le_ofReal.mpr hM1.le⟩
    have hessInf_eq : essInf (P.rnDeriv Q) Q = ENNReal.ofReal m := by
      refine le_antisymm ?_ (le_essInf_of_ae_le _ (hae_mem.mono fun _ hx ↦ hx.1))
      calc essInf (P.rnDeriv Q) Q
          ≤ P.rnDeriv Q 0 :=
            of_ae_of_singleton_ne_zero (ae_essInf_le (f := P.rnDeriv Q)) hQ0_ne
        _ = ENNReal.ofReal m := hrn0
    have hessSup_eq : essSup (P.rnDeriv Q) Q = ENNReal.ofReal M := by
      refine le_antisymm (essSup_le_of_ae_le _ (hae_mem.mono fun _ hx ↦ hx.2)) ?_
      calc ENNReal.ofReal M
          = P.rnDeriv Q 1 := hrn1.symm
        _ ≤ essSup (P.rnDeriv Q) Q :=
            of_ae_of_singleton_ne_zero (ENNReal.ae_le_essSup (P.rnDeriv Q)) hQ1_ne
    have htv_eq : ProbabilityTheory.probTvDist P Q = δ := by
      rw [probTvDist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype, Fin.sum_univ_three]
      simp only [measureReal_def, hP0, hP1, hP2, hQ0, hQ1, hQ2,
        ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hp1.le,
        ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hq1.le,
        ENNReal.toReal_ofReal hq2]
      have h0 : |p₀ - q₀| = δ := by
        dsimp [p₀, q₀]
        rw [show m * (δ / (1 - m)) - δ / (1 - m) = -δ by
          field_simp [(sub_pos.mpr hm1).ne']; ring, abs_neg, abs_of_pos hδ0]
      have h1 : |p₁ - q₁| = δ := by
        dsimp [p₁, q₁]
        rw [show M * (δ / (M - 1)) - δ / (M - 1) = δ by
          field_simp [(sub_pos.mpr hM1).ne'], abs_of_pos hδ0]
      have h2 : |q₂ - q₂| = 0 := by simp
      rw [h0, h1, h2]
      ring
    exact ⟨hP_prob, hQ_prob, hPQ, hessInf_eq, hessSup_eq, htv_eq⟩

/-- Exact evaluation of `klDiv` on the three-point witness
`(binetteThreePointP, binetteThreePointQ)`, matching `ENNReal.ofReal (δ * binetteConst m M)`. -/
theorem klDiv_binetteThreePoint_eq {δ m M : ℝ}
    (hfeas : (m = 1 ∧ M = 1 ∧ δ = 0) ∨
      (0 < m ∧ m < 1 ∧ 1 < M ∧ 0 < δ ∧ δ ≤ (1 - m) * (M - 1) / (M - m))) :
    klDiv (binetteThreePointP δ m M) (binetteThreePointQ δ m M) =
      ENNReal.ofReal (δ * binetteConst m M) := by
  have hpair := binetteThreePoint_isReversePinskerPair hfeas
  rcases hfeas with ⟨rfl, rfl, rfl⟩ | ⟨hm0, hm1, hM1, hδ0, hδ⟩
  · obtain ⟨_, _, _, _, hkl⟩ :=
      eq_one_and_eq_zero_of_isReversePinskerPair_of_eq_one hpair (Or.inl rfl)
    simpa using hkl
  · obtain ⟨_, _, hPQ, _, _, _⟩ := hpair
    obtain ⟨hq0, hq1, hq2, _, _, _⟩ := threePoint_weights_nonneg hm0 hm1 hM1 hδ0 hδ
    obtain ⟨hP_prob, hQ_prob, _, _, hP2, hQ0, hQ1, hQ2, _, _, hrn0, hrn1⟩ :=
      binetteThreePoint_atoms hm0 hm1 hM1 hδ0 hδ
    set P := binetteThreePointP δ m M
    set Q := binetteThreePointQ δ m M
    set q₀ := δ / (1 - m)
    set q₁ := δ / (M - 1)
    have hrn0_real : (P.rnDeriv Q 0).toReal = m := by
      rw [hrn0, ENNReal.toReal_ofReal hm0.le]
    have hrn1_real : (P.rnDeriv Q 1).toReal = M := by
      rw [hrn1, ENNReal.toReal_ofReal (by linarith)]
    have hterm2 : ENNReal.ofReal (klFun (P.rnDeriv Q 2).toReal) * Q {2} = 0 := by
      rcases hq2.eq_or_lt with hq2_zero | hq2_pos
      · rw [hQ2, ← hq2_zero, ENNReal.ofReal_zero, mul_zero]
      · have hQ2_ne : Q {2} ≠ 0 := by rw [hQ2]; exact (ENNReal.ofReal_pos.mpr hq2_pos).ne'
        have hQ2_ne' : ENNReal.ofReal (1 - δ / (1 - m) - δ / (M - 1)) ≠ 0 := by
          rwa [← hQ2]
        have hrn2 : (P.rnDeriv Q 2).toReal = 1 := by
          rw [Measure.rnDeriv_eq_measure_singleton_div hQ2_ne (measure_ne_top Q _), hP2, hQ2,
            ENNReal.div_self hQ2_ne' ENNReal.ofReal_ne_top, ENNReal.toReal_one]
        rw [hrn2, klFun_one, ENNReal.ofReal_zero, zero_mul]
    rw [klDiv_eq_lintegral_klFun_of_ac hPQ, lintegral_fintype, Fin.sum_univ_three, hterm2, add_zero,
      hrn0_real, hrn1_real, hQ0, hQ1,
      ← ENNReal.ofReal_mul (klFun_nonneg hm0.le),
      ← ENNReal.ofReal_mul (klFun_nonneg (by linarith)),
      ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg hm0.le) hq0.le)
        (mul_nonneg (klFun_nonneg (by linarith)) hq1.le)]
    congr 1
    rw [binetteConst_eq_klFun_div_add hm1.ne hM1.ne']
    dsimp [q₀, q₁]
    ring

private lemma feasible_of_isReversePinskerPair {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) (hm : 0 < m) :
    (m = 1 ∧ M = 1 ∧ δ = 0) ∨
      (m < 1 ∧ 1 < M ∧ 0 < δ ∧ δ ≤ (1 - m) * (M - 1) / (M - m)) := by
  have hm1 := le_one_of_isReversePinskerPair h
  have hM1 := one_le_of_isReversePinskerPair h
  by_cases h1 : m = 1 ∨ M = 1
  · obtain ⟨hm_eq, hM_eq, hδ_eq, _, _⟩ :=
      eq_one_and_eq_zero_of_isReversePinskerPair_of_eq_one h h1
    exact Or.inl ⟨hm_eq, hM_eq, hδ_eq⟩
  · push Not at h1
    have hm_lt : m < 1 := lt_of_le_of_ne hm1 h1.1
    have hM_gt : 1 < M := lt_of_le_of_ne hM1 (Ne.symm h1.2)
    exact Or.inr ⟨hm_lt, hM_gt, pos_of_isReversePinskerPair_of_lt_one h hm_lt,
      probTvDist_le_binette_ratio h hm hm_lt hM_gt⟩

/-- Exact feasibility characterization for `IsReversePinskerPair` when `0 < m`: a pair
`(Ω, P, Q)` satisfying `IsReversePinskerPair P Q δ m M` exists if and only if either
`(m, M, δ) = (1, 1, 0)` or `m < 1`, `1 < M`, and `0 < δ ≤ (1 - m) * (M - 1) / (M - m)`. -/
theorem isReversePinskerPair_nonempty_iff {δ m M : ℝ} (hm : 0 < m) :
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P Q : @Measure Ω mΩ),
      @IsReversePinskerPair Ω mΩ P Q δ m M) ↔
      (m = 1 ∧ M = 1 ∧ δ = 0) ∨
        (m < 1 ∧ 1 < M ∧ 0 < δ ∧ δ ≤ (1 - m) * (M - 1) / (M - m)) := by
  refine ⟨fun ⟨_, _, _, _, hpair⟩ ↦ feasible_of_isReversePinskerPair hpair hm,
    fun hfeas ↦ ⟨Fin 3, inferInstance, binetteThreePointP δ m M, binetteThreePointQ δ m M,
      binetteThreePoint_isReversePinskerPair ?_⟩⟩
  rcases hfeas with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hm, h⟩

/-- Exact evaluation of `reversePinskerUpper δ m M` whenever `0 < m` and the constraint class
is nonempty: `reversePinskerUpper δ m M = ENNReal.ofReal (δ * binetteConst m M)`. -/
theorem reversePinskerUpper_eq_ofReal_mul_binetteConst {δ m M : ℝ} (hm : 0 < m)
    (hne : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P Q : @Measure Ω mΩ),
      @IsReversePinskerPair Ω mΩ P Q δ m M) :
    reversePinskerUpper δ m M = ENNReal.ofReal (δ * binetteConst m M) := by
  refine le_antisymm ?_ ?_
  · rw [reversePinskerUpper_def]
    refine iSup_le fun Ω ↦ iSup_le fun mΩ ↦ iSup_le fun P ↦ iSup_le fun Q ↦
      iSup_le fun hpair ↦ ?_
    exact klDiv_le_ofReal_mul_binetteConst_of_isReversePinskerPair hpair hm
  · have hfeas := (isReversePinskerPair_nonempty_iff hm).mp hne
    have hfeas' : (m = 1 ∧ M = 1 ∧ δ = 0) ∨
        (0 < m ∧ m < 1 ∧ 1 < M ∧ 0 < δ ∧ δ ≤ (1 - m) * (M - 1) / (M - m)) := by
      rcases hfeas with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hm, h⟩
    have hpair := binetteThreePoint_isReversePinskerPair hfeas'
    rw [← klDiv_binetteThreePoint_eq hfeas', reversePinskerUpper_def]
    exact le_iSup_of_le (Fin 3) <| le_iSup_of_le inferInstance <|
      le_iSup_of_le (binetteThreePointP δ m M) <|
        le_iSup_of_le (binetteThreePointQ δ m M) <| le_iSup (fun _ ↦ _) hpair

/-- **Two-sided Vajda–Binette sandwich**: for every measurable space `(Ω : Type*)` in any
universe and any `IsReversePinskerPair P Q δ m M` with `0 < m`,
`vajdaLowerBound δ ≤ klDiv P Q ∧ klDiv P Q ≤ reversePinskerUpper δ m M`. -/
theorem vajdaLowerBound_le_klDiv_le_reversePinskerUpper {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} {δ m M : ℝ} (h : IsReversePinskerPair P Q δ m M) (hm : 0 < m) :
    vajdaLowerBound δ ≤ klDiv P Q ∧ klDiv P Q ≤ reversePinskerUpper δ m M := by
  have hP : IsProbabilityMeasure P := h.1
  have hQ : IsProbabilityMeasure Q := h.2.1
  have htv : ProbabilityTheory.probTvDist P Q = δ := h.2.2.2.2.2
  have hlow : vajdaLowerBound δ ≤ klDiv P Q := htv ▸ vajdaLowerBound_le_klDiv P Q
  have hne : ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (P₀ Q₀ : @Measure Ω₀ mΩ₀),
      @IsReversePinskerPair Ω₀ mΩ₀ P₀ Q₀ δ m M :=
    (isReversePinskerPair_nonempty_iff hm).mpr (feasible_of_isReversePinskerPair h hm)
  have hup : klDiv P Q ≤ reversePinskerUpper δ m M := by
    rw [reversePinskerUpper_eq_ofReal_mul_binetteConst hm hne]
    exact klDiv_le_ofReal_mul_binetteConst_of_isReversePinskerPair h hm
  exact ⟨hlow, hup⟩

/-- For all real parameters `(δ, m, M)`, the sharp upper envelope `reversePinskerUpper δ m M` is
strictly finite. -/
theorem reversePinskerUpper_lt_top (δ m M : ℝ) : reversePinskerUpper δ m M < ⊤ := by
  let K : ℝ := max M 1
  have hK1 : 1 ≤ K := le_max_right M 1
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hbound_le : reversePinskerUpper δ m M ≤ ENNReal.ofReal (1 + klFun K) := by
    rw [reversePinskerUpper_def]
    refine iSup_le fun Ω ↦ iSup_le fun mΩ ↦ iSup_le fun P ↦ iSup_le fun Q ↦
      iSup_le fun hpair ↦ ?_
    obtain ⟨hP, hQ, hPQ, _, hsup, _⟩ := hpair
    have hae_le_M : ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ ENNReal.ofReal K := by
      have hae : ∀ᵐ x ∂Q, P.rnDeriv Q x ≤ essSup (P.rnDeriv Q) Q := ENNReal.ae_le_essSup _
      rw [hsup] at hae
      exact hae.mono fun x hx ↦ hx.trans (ENNReal.ofReal_le_ofReal (le_max_left M 1))
    have hae_kl : ∀ᵐ x ∂Q, klFun (P.rnDeriv Q x).toReal ≤ 1 + klFun K := by
      filter_upwards [hae_le_M] with x hx
      have hxK : (P.rnDeriv Q x).toReal ≤ K := by
        simpa [ENNReal.toReal_ofReal hK0.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      have hsec := klFun_le_secant_Icc (le_refl (0 : ℝ)) hK0 ENNReal.toReal_nonneg hxK
      rw [klFun_zero, mul_one] at hsec
      simp only [sub_zero] at hsec
      have ha_le : (K - (P.rnDeriv Q x).toReal) / K ≤ 1 :=
        (div_le_one hK0).mpr (by linarith [ENNReal.toReal_nonneg (a := P.rnDeriv Q x)])
      have hb_le : (P.rnDeriv Q x).toReal / K ≤ 1 := (div_le_one hK0).mpr hxK
      nlinarith [klFun_nonneg hK0.le]
    refine (klDiv_le_ofReal_of_ae_klFun_le P Q hPQ (integrable_const (1 + klFun K)) hae_kl).trans_eq
      ?_
    simp
  exact hbound_le.trans_lt ENNReal.ofReal_lt_top

/-- When no measurable space `(Ω : Type)` admits a pair satisfying `IsReversePinskerPair P Q δ m M`,
the supremum `reversePinskerUpper δ m M` is `0`. -/
theorem reversePinskerUpper_eq_zero_of_not_exists {δ m M : ℝ}
    (h : ¬ ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P Q : @Measure Ω mΩ),
      @IsReversePinskerPair Ω mΩ P Q δ m M) :
    reversePinskerUpper δ m M = 0 := by
  rw [reversePinskerUpper_def]
  refine le_antisymm (iSup_le fun Ω ↦ iSup_le fun mΩ ↦ iSup_le fun P ↦ iSup_le fun Q ↦
    iSup_le fun hpair ↦ False.elim (h ⟨Ω, mΩ, P, Q, hpair⟩)) bot_le

/-- Concrete non-vacuity and sharpness witness on `Fin 3 : Type` at
`(δ, m, M) = (1 / 4, 1 / 2, 2)`: the three-point pair `(P, Q)` satisfies
`IsReversePinskerPair P Q (1 / 4) (1 / 2) 2`, strictly separates
`0 < vajdaLowerBound (1 / 4) ≤ klDiv P Q`, and attains
`reversePinskerUpper (1 / 4) (1 / 2) 2 < ⊤`. -/
theorem exists_isReversePinskerPair_sharp_witness :
    ∃ P Q : Measure (Fin 3),
      IsReversePinskerPair P Q (1 / 4) (1 / 2) 2 ∧
      0 < vajdaLowerBound (1 / 4) ∧
      vajdaLowerBound (1 / 4) ≤ klDiv P Q ∧
      klDiv P Q = reversePinskerUpper (1 / 4) (1 / 2) 2 ∧
      reversePinskerUpper (1 / 4) (1 / 2) 2 < ⊤ := by
  have hfeas : (1 / 2 : ℝ) = 1 ∧ (2 : ℝ) = 1 ∧ (1 / 4 : ℝ) = 0 ∨
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ 0 < (1 / 4 : ℝ) ∧
        (1 / 4 : ℝ) ≤ (1 - 1 / 2) * (2 - 1) / (2 - 1 / 2) :=
    Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpair := binetteThreePoint_isReversePinskerPair hfeas
  have hne : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P₀ Q₀ : @Measure Ω mΩ),
      @IsReversePinskerPair Ω mΩ P₀ Q₀ (1 / 4) (1 / 2) 2 :=
    ⟨Fin 3, inferInstance, binetteThreePointP (1 / 4) (1 / 2) 2,
      binetteThreePointQ (1 / 4) (1 / 2) 2, hpair⟩
  have hvpos : 0 < vajdaLowerBound (1 / 4) :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le (ofReal_two_mul_sq_le_vajdaLowerBound (1 / 4))
  have hsand := vajdaLowerBound_le_klDiv_le_reversePinskerUpper hpair (by norm_num)
  have heq : klDiv (binetteThreePointP (1 / 4) (1 / 2) 2) (binetteThreePointQ (1 / 4) (1 / 2) 2) =
      reversePinskerUpper (1 / 4) (1 / 2) 2 := by
    rw [klDiv_binetteThreePoint_eq hfeas,
      reversePinskerUpper_eq_ofReal_mul_binetteConst (by norm_num) hne]
  exact ⟨binetteThreePointP (1 / 4) (1 / 2) 2, binetteThreePointQ (1 / 4) (1 / 2) 2,
    hpair, hvpos, hsand.1, heq, reversePinskerUpper_lt_top (1 / 4) (1 / 2) 2⟩

end ThreePointAttainment

end InformationTheory

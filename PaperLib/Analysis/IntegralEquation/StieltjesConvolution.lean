module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Stieltjes Convolution, Integration by Parts, and Signed-Measure Convolution Algebra

Causal convolution of functions with signed measures on `(0, T]`, càdlàg preservation and jump
formulas, Stieltjes convolution integration by parts via Fubini on triangles (allowing simultaneous
jumps), and the causal signed-measure convolution algebra.

## Main declarations

- `MeasureTheory.signedConvFun`, `MeasureTheory.isCadlag_signedConvFun`,
  `MeasureTheory.signedConvFun_sub_leftLim`, `MeasureTheory.continuousOn_signedConvFun_of_atomless`:
  causal function-measure convolution on `(0, t]`, càdlàg preservation, exact jump formulas, and
  continuity for atomless measures.
- `MeasureTheory.signedConvFun_vectorMeasureIcc_sub_eq`,
  `MeasureTheory.signedConvFun_vectorMeasureIcc_eq_add_of_unit_zero`:
  finite-horizon Stieltjes convolution integration by parts for càdlàg BV paths.
- `MeasureTheory.signedConvMeasure`, `MeasureTheory.signedConvMeasure_comm`,
  `MeasureTheory.signedConvMeasure_assoc`, `MeasureTheory.totalVariation_signedConvMeasure_le`,
  `MeasureTheory.restrict_Ioc_signedConvMeasure`, `MeasureTheory.signedConvFun_signedConvFun`:
  signed-measure convolution algebra, total-variation submultiplicativity, horizon invariance, and
  action associativity.
- `MeasureTheory.exists_signedConvFun_jump_and_ibp_witness`,
  `MeasureTheory.exists_not_continuousOn_signedConvFun_of_atom`:
  nontrivial positive and negative jump/continuity witnesses.

## References

* Mingrui Wang, Prakash Chakraborty, *Volterra-Skorokhod Reflection and Fluid Limits of Loss
  Queues*, arXiv:2610.22607 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### 1. Causal Signed-Measure Function Convolution & Càdlàg Regularity -/

section SignedConvFun

/-- Causal convolution of `K : ℝ → ℝ` with a `SignedMeasure ℝ` over `(0, t]`:
`(K ∗ μ)(t) = ∫ s in Ioc 0 t, K (t - s) ∂μ⁺ - ∫ s in Ioc 0 t, K (t - s) ∂μ⁻`. -/
def signedConvFun (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) : ℝ :=
  (∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.posPart) -
    ∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.negPart

theorem signedConvFun_def (K : ℝ → ℝ) (μ : SignedMeasure ℝ) :
    signedConvFun K μ = fun t ↦
      (∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.posPart) -
        ∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.negPart := rfl

@[grind =]
theorem signedConvFun_apply (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun K μ t =
      (∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.posPart) -
        ∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.negPart := rfl

/-- Causal signed-measure convolution vanishes on `(-∞, 0]`. -/
theorem signedConvFun_of_nonpos (K : ℝ → ℝ) (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ≤ 0) :
    signedConvFun K μ t = 0 := by
  simp [signedConvFun_apply, Ioc_eq_empty_of_le ht]

@[simp] theorem signedConvFun_zero (K : ℝ → ℝ) (μ : SignedMeasure ℝ) :
    signedConvFun K μ 0 = 0 := signedConvFun_of_nonpos K μ le_rfl

@[simp] theorem signedConvFun_zero_left (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun 0 μ t = 0 := by simp [signedConvFun_apply]

@[simp] theorem signedConvFun_zero_right (K : ℝ → ℝ) (t : ℝ) :
    signedConvFun K 0 t = 0 := by
  simp [signedConvFun_apply, SignedMeasure.toJordanDecomposition_zero]

@[simp] theorem signedConvFun_neg_left (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun (-K) μ t = -signedConvFun K μ t := by
  simp only [signedConvFun_apply, Pi.neg_apply, integral_neg]; ring

@[simp] theorem signedConvFun_neg_right (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun K (-μ) t = -signedConvFun K μ t := by
  simp only [signedConvFun_apply, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]; ring

theorem signedConvFun_const_mul (c : ℝ) (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun (fun s ↦ c * K s) μ t = c * signedConvFun K μ t := by
  simp only [signedConvFun_apply, integral_const_mul]; ring

/-- Congruence of `signedConvFun` for functions agreeing on `[0, t)`. -/
theorem signedConvFun_congr {K₁ K₂ : ℝ → ℝ} {μ : SignedMeasure ℝ} {t : ℝ}
    (hK : EqOn K₁ K₂ (Ico 0 t)) :
    signedConvFun K₁ μ t = signedConvFun K₂ μ t := by
  have heq : EqOn (fun s ↦ K₁ (t - s)) (fun s ↦ K₂ (t - s)) (Ioc 0 t) :=
    fun s hs ↦ hK ⟨sub_nonneg.mpr hs.2, sub_lt_self t hs.1⟩
  rw [signedConvFun_apply, signedConvFun_apply,
    setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_congr_fun measurableSet_Ioc heq]

private lemma lsmul_flip_eq_mul :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.mul ℝ ℝ := by ext; simp

private lemma posPart_le_totalVariation {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) :
    μ.toJordanDecomposition.posPart ≤ μ.totalVariation :=
  Measure.le_add_right le_rfl

private lemma negPart_le_totalVariation {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) :
    μ.toJordanDecomposition.negPart ≤ μ.totalVariation :=
  Measure.le_add_left le_rfl

private lemma signedMeasure_setIntegral_eq_posPart_sub_negPart
    {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) {s : Set α} {f : α → ℝ}
    (hs : MeasurableSet s) (hf : IntegrableOn f s μ.totalVariation) :
    ∫ᵛ x in s, f x ∂<•μ =
      (∫ x in s, f x ∂μ.toJordanDecomposition.posPart) -
        ∫ x in s, f x ∂μ.toJordanDecomposition.negPart := by
  have hind : μ.Integrable (s.indicator f) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (integrable_indicator_iff hs).mpr hf
  calc
    ∫ᵛ x in s, f x ∂<•μ = ∫ᵛ x, s.indicator f x ∂<•μ := (VectorMeasure.integral_indicator hs).symm
    _ = ∫ᵛ x, s.indicator f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by rw [lsmul_flip_eq_mul]
    _ = (∫ x, s.indicator f x ∂μ.toJordanDecomposition.posPart) -
          ∫ x, s.indicator f x ∂μ.toJordanDecomposition.negPart :=
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hind
    _ = (∫ x in s, f x ∂μ.toJordanDecomposition.posPart) -
          ∫ x in s, f x ∂μ.toJordanDecomposition.negPart := by
        rw [integral_indicator hs, integral_indicator hs]

private lemma integrableOn_sub_of_bdd {K : ℝ → ℝ} {T C : ℝ}
    (hK_meas : Measurable ((Icc 0 T).domRestrict K))
    (hK_bdd : ∀ s ∈ Icc 0 T, |K s| ≤ C) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) ν := by
  let subMap : Ioc (0 : ℝ) t → Icc (0 : ℝ) T :=
    fun s ↦ ⟨t - s.val, sub_nonneg.mpr s.property.2, (sub_le_self t s.property.1.le).trans ht.2⟩
  have hsub_meas : Measurable subMap :=
    Measurable.subtype_mk (measurable_const.sub measurable_subtypeVal)
  let g : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ioc 0 t then (Icc 0 T).domRestrict K (subMap ⟨s, hs⟩) else 0
  have hg_meas : Measurable g :=
    Measurable.dite (s := Ioc 0 t) (f := fun s : Ioc (0 : ℝ) t ↦
      (Icc 0 T).domRestrict K (subMap s)) (g := fun _ ↦ (0 : ℝ))
      (hK_meas.comp hsub_meas) measurable_const measurableSet_Ioc
  have hg_int : IntegrableOn g (Ioc 0 t) ν := by
    refine Integrable.integrableOn (Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun s ↦ ?_))
    dsimp [g, subMap]
    split_ifs with hs
    · exact (hK_bdd (t - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩).trans
        (le_max_left C 0)
    · simp [le_max_right C 0]
  refine hg_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  exact dite_eq_left hs

/-- Representation of `signedConvFun` as a vector-measure set integral against `μ`. -/
theorem signedConvFun_eq_vectorMeasure_setIntegral {K : ℝ → ℝ} {T C : ℝ}
    (hK_meas : Measurable ((Icc 0 T).domRestrict K))
    (hK_bdd : ∀ s ∈ Icc 0 T, |K s| ≤ C) (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K μ t = ∫ᵛ s in Ioc 0 t, K (t - s) ∂<•μ :=
  (signedMeasure_setIntegral_eq_posPart_sub_negPart μ measurableSet_Ioc
    (integrableOn_sub_of_bdd hK_meas hK_bdd μ.totalVariation ht)).symm

/-- Linearity of `signedConvFun` in the function argument. -/
theorem signedConvFun_add_left {K₁ K₂ : ℝ → ℝ} {T C₁ C₂ : ℝ}
    (hK₁_meas : Measurable ((Icc 0 T).domRestrict K₁)) (hK₁_bdd : ∀ s ∈ Icc 0 T, |K₁ s| ≤ C₁)
    (hK₂_meas : Measurable ((Icc 0 T).domRestrict K₂)) (hK₂_bdd : ∀ s ∈ Icc 0 T, |K₂ s| ≤ C₂)
    (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun (K₁ + K₂) μ t = signedConvFun K₁ μ t + signedConvFun K₂ μ t := by
  simp only [signedConvFun_apply, Pi.add_apply]
  rw [integral_add (integrableOn_sub_of_bdd hK₁_meas hK₁_bdd _ ht)
      (integrableOn_sub_of_bdd hK₂_meas hK₂_bdd _ ht),
    integral_add (integrableOn_sub_of_bdd hK₁_meas hK₁_bdd _ ht)
      (integrableOn_sub_of_bdd hK₂_meas hK₂_bdd _ ht)]
  ring

theorem signedConvFun_sub_left {K₁ K₂ : ℝ → ℝ} {T C₁ C₂ : ℝ}
    (hK₁_meas : Measurable ((Icc 0 T).domRestrict K₁)) (hK₁_bdd : ∀ s ∈ Icc 0 T, |K₁ s| ≤ C₁)
    (hK₂_meas : Measurable ((Icc 0 T).domRestrict K₂)) (hK₂_bdd : ∀ s ∈ Icc 0 T, |K₂ s| ≤ C₂)
    (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun (K₁ - K₂) μ t = signedConvFun K₁ μ t - signedConvFun K₂ μ t := by
  have hneg_meas : Measurable ((Icc 0 T).domRestrict (-K₂)) := hK₂_meas.neg
  have hneg_bdd : ∀ s ∈ Icc 0 T, |(-K₂) s| ≤ C₂ := fun s hs ↦ by simpa using hK₂_bdd s hs
  rw [sub_eq_add_neg, signedConvFun_add_left hK₁_meas hK₁_bdd hneg_meas hneg_bdd μ ht,
    signedConvFun_neg_left, sub_eq_add_neg]

/-- Linearity of `signedConvFun` in the signed-measure argument. -/
theorem signedConvFun_add_right {K : ℝ → ℝ} {T C : ℝ}
    (hK_meas : Measurable ((Icc 0 T).domRestrict K)) (hK_bdd : ∀ s ∈ Icc 0 T, |K s| ≤ C)
    (μ ν : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K (μ + ν) t = signedConvFun K μ t + signedConvFun K ν t := by
  have hμ : (μ.restrict (Ioc 0 t)).Integrable (fun s ↦ K (t - s)) := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict measurableSet_Ioc,
      ← SignedMeasure.totalVariation_eq_variation]
    exact integrableOn_sub_of_bdd hK_meas hK_bdd μ.totalVariation ht
  have hν : (ν.restrict (Ioc 0 t)).Integrable (fun s ↦ K (t - s)) := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_restrict measurableSet_Ioc,
      ← SignedMeasure.totalVariation_eq_variation]
    exact integrableOn_sub_of_bdd hK_meas hK_bdd ν.totalVariation ht
  rw [signedConvFun_eq_vectorMeasure_setIntegral hK_meas hK_bdd (μ + ν) ht,
    signedConvFun_eq_vectorMeasure_setIntegral hK_meas hK_bdd μ ht,
    signedConvFun_eq_vectorMeasure_setIntegral hK_meas hK_bdd ν ht,
    VectorMeasure.restrict_add, VectorMeasure.integral_add_vectorMeasure hμ hν]

theorem signedConvFun_sub_right {K : ℝ → ℝ} {T C : ℝ}
    (hK_meas : Measurable ((Icc 0 T).domRestrict K)) (hK_bdd : ∀ s ∈ Icc 0 T, |K s| ≤ C)
    (μ ν : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K (μ - ν) t = signedConvFun K μ t - signedConvFun K ν t := by
  rw [sub_eq_add_neg, signedConvFun_add_right hK_meas hK_bdd μ (-ν) ht,
    signedConvFun_neg_right, sub_eq_add_neg]

theorem signedConvFun_smul_right (c : ℝ) (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (t : ℝ) :
    signedConvFun K (c • μ) t = c * signedConvFun K μ t := by
  rcases le_or_gt 0 c with hc | hc
  · have hpos : (c • μ).toJordanDecomposition.posPart =
        c.toNNReal • μ.toJordanDecomposition.posPart := by
      rw [SignedMeasure.toJordanDecomposition_smul_real, JordanDecomposition.real_smul_def,
        ite_eq_left hc, JordanDecomposition.smul_posPart]
    have hneg : (c • μ).toJordanDecomposition.negPart =
        c.toNNReal • μ.toJordanDecomposition.negPart := by
      rw [SignedMeasure.toJordanDecomposition_smul_real, JordanDecomposition.real_smul_def,
        ite_eq_left hc, JordanDecomposition.smul_negPart]
    simp only [signedConvFun_apply, hpos, hneg, Measure.restrict_smul, integral_smul_nnreal_measure,
      NNReal.smul_def, Real.coe_toNNReal c hc]
    ring
  · have hpos : (c • μ).toJordanDecomposition.posPart =
        (-c).toNNReal • μ.toJordanDecomposition.negPart := by
      rw [SignedMeasure.toJordanDecomposition_smul_real, JordanDecomposition.real_smul_def,
        ite_eq_right hc.not_ge, JordanDecomposition.neg_posPart, JordanDecomposition.smul_negPart]
    have hneg : (c • μ).toJordanDecomposition.negPart =
        (-c).toNNReal • μ.toJordanDecomposition.posPart := by
      rw [SignedMeasure.toJordanDecomposition_smul_real, JordanDecomposition.real_smul_def,
        ite_eq_right hc.not_ge, JordanDecomposition.neg_negPart, JordanDecomposition.smul_posPart]
    simp only [signedConvFun_apply, hpos, hneg, Measure.restrict_smul, integral_smul_nnreal_measure,
      NNReal.smul_def, Real.coe_toNNReal (-c) (neg_nonneg.mpr hc.le)]
    ring

/-- Bridge from a finite nonnegative measure `ν` to `signedConvFun`. -/
@[simp] theorem signedConvFun_toSignedMeasure (K : ℝ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t : ℝ) :
    signedConvFun K ν.toSignedMeasure t = ∫ s in Ioc 0 t, K (t - s) ∂ν := by
  have hj : ν.toSignedMeasure.toJordanDecomposition =
      (⟨ν, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition ℝ) :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [signedConvFun_apply, hj]

/-- Restriction invariance of `signedConvFun` on `(0, T]`. -/
theorem signedConvFun_restrict_Ioc (K : ℝ → ℝ) (μ : SignedMeasure ℝ) {t T : ℝ} (htT : t ≤ T) :
    signedConvFun K (μ.restrict (Ioc 0 T)) t = signedConvFun K μ t := by
  have hj : SignedMeasure.toJordanDecomposition (μ.restrict (Ioc 0 T)) =
      (⟨μ.toJordanDecomposition.posPart.restrict (Ioc 0 T),
        μ.toJordanDecomposition.negPart.restrict (Ioc 0 T),
        ((μ.toJordanDecomposition.mutuallySingular.restrict (Ioc 0 T)).symm.restrict
          (Ioc 0 T)).symm⟩ : JordanDecomposition ℝ) := by
    refine SignedMeasure.toJordanDecomposition_eq ?_
    calc
      μ.restrict (Ioc 0 T) = μ.toJordanDecomposition.toSignedMeasure.restrict (Ioc 0 T) := by
        rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
      _ = (μ.toJordanDecomposition.posPart.restrict (Ioc 0 T)).toSignedMeasure -
            (μ.toJordanDecomposition.negPart.restrict (Ioc 0 T)).toSignedMeasure := by
        rw [JordanDecomposition.toSignedMeasure, VectorMeasure.restrict_sub,
          VectorMeasure.restrict_toSignedMeasure measurableSet_Ioc,
          VectorMeasure.restrict_toSignedMeasure measurableSet_Ioc]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [signedConvFun_of_nonpos _ _ ht0, signedConvFun_of_nonpos _ _ ht0]
  · have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
    simp only [signedConvFun_apply, hj, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]

/-- Bridge from a Lebesgue density `g` on `(0, T]` to standard Bochner convolution. -/
theorem signedConvFun_withDensityᵥ_Ioc {K g : ℝ → ℝ} {T C : ℝ}
    (hK_meas : Measurable ((Icc 0 T).domRestrict K)) (hK_bdd : ∀ s ∈ Icc 0 T, |K s| ≤ C)
    (hg : IntegrableOn g (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K ((volume.restrict (Ioc 0 T)).withDensityᵥ g) t =
      ∫ s in Ioc 0 t, K (t - s) * g s := by
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  calc
    signedConvFun K ((volume.restrict (Ioc 0 T)).withDensityᵥ g) t =
        ∫ᵛ s in Ioc 0 t, K (t - s) ∂<•((volume.restrict (Ioc 0 T)).withDensityᵥ g) :=
      signedConvFun_eq_vectorMeasure_setIntegral hK_meas hK_bdd _ ht
    _ = ∫ᵛ s, (Ioc 0 t).indicator (fun s ↦ K (t - s)) s
          ∂[ContinuousLinearMap.mul ℝ ℝ; (volume.restrict (Ioc 0 T)).withDensityᵥ g] := by
      rw [← VectorMeasure.integral_indicator measurableSet_Ioc, lsmul_flip_eq_mul]
    _ = ∫ s, (Ioc 0 t).indicator (fun s ↦ K (t - s)) s * g s ∂volume.restrict (Ioc 0 T) :=
      VectorMeasure.integral_mul_withDensityᵥ hg
    _ = ∫ s in Ioc 0 T, (Ioc 0 t).indicator (fun s ↦ K (t - s) * g s) s := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : s ∈ Ioc 0 t <;> simp [hs]
    _ = ∫ s in Ioc 0 t, K (t - s) * g s := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : s ∈ Ioc 0 t
      · simp [hs, hsub hs]
      · simp [hs]

/-- Pointwise bound on `signedConvFun` by a bound on `K` times the total variation on `(0, t]`. -/
theorem abs_signedConvFun_le_of_bdd {K : ℝ → ℝ} {μ : SignedMeasure ℝ} {t C : ℝ}
    (hK : ∀ s ∈ Icc 0 t, |K s| ≤ C) :
    |signedConvFun K μ t| ≤ C * μ.totalVariation.real (Ioc 0 t) := by
  have hb : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      |∫ s in Ioc 0 t, K (t - s) ∂ν| ≤ C * ν.real (Ioc 0 t) := fun ν _ ↦ by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs ↦ by
      simpa [Real.norm_eq_abs] using hK (t - s) ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1.le⟩
  calc
    |signedConvFun K μ t| ≤
        |∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.posPart| +
          |∫ s in Ioc 0 t, K (t - s) ∂μ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ C * μ.toJordanDecomposition.posPart.real (Ioc 0 t) +
          C * μ.toJordanDecomposition.negPart.real (Ioc 0 t) := add_le_add (hb _) (hb _)
    _ = C * μ.totalVariation.real (Ioc 0 t) := by
      rw [SignedMeasure.totalVariation, measureReal_add_apply]; ring

private lemma exists_abs_le_of_isCadlag_Icc {K : ℝ → ℝ} {T : ℝ}
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, |K s| ≤ C := by
  have hbdd : Bornology.IsBounded (Set.range ((Icc 0 T).domRestrict K)) := by
    rw [← image_univ]; exact isBounded_image_of_isCadlag_of_isCompact hK isCompact_univ
  rcases hbdd.subset_closedBall 0 with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right C 0, fun s hs ↦
    (by simpa [Real.dist_eq] using hC ⟨⟨s, hs⟩, rfl⟩ : |K s| ≤ C).trans (le_max_left C 0)⟩

private lemma isCadlag_IccExtend {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) :
    IsCadlag (IccExtend hT ((Icc 0 T).domRestrict K)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hrc := continuousWithinAt_Ioi_iff_Ici.mp (hK.isRightContinuous (projIcc 0 T hT x))
    exact hrc.comp (continuous_projIcc (a := 0) (b := T) (h := hT)).continuousWithinAt
      fun _ hy ↦ monotone_projIcc hT hy.le
  · rcases le_or_gt x 0 with hx0 | hx0
    · refine ⟨K 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      simp [IccExtend_of_le_left hT _ (hy.le.trans hx0)]
    · rcases le_or_gt x T with hxT | hxT
      · have hx : x ∈ Icc 0 T := ⟨hx0.le, hxT⟩
        refine ⟨Function.leftLim ((Icc 0 T).domRestrict K) ⟨x, hx⟩, ?_⟩
        have hproj : Tendsto (projIcc 0 T hT) (𝓝[<] x) (𝓝[<] (⟨x, hx⟩ : Icc 0 T)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h1 := ((continuous_projIcc (a := 0) (b := T) (h := hT)).tendsto x).mono_left
              (nhdsWithin_le_nhds (s := Iio x))
            rwa [projIcc_of_mem hT hx] at h1
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0), self_mem_nhdsWithin]
              with y (hy0 : 0 < y) (hyt : y < x)
            have hy : y ∈ Icc 0 T := ⟨hy0.le, hyt.le.trans hxT⟩
            simpa [projIcc_of_mem hT hy] using hyt
        exact (hK.tendsto_nhdsLT_leftLim ⟨x, hx⟩).comp hproj
      · refine ⟨K T, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxT)] with y (hy : T < y)
        simp [IccExtend_of_right_le hT _ hy.le]

private lemma measurable_domRestrict_of_isCadlag {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) :
    Measurable ((Icc 0 T).domRestrict K) := by
  let Kc := IccExtend hT ((Icc 0 T).domRestrict K)
  have hKc_cad : IsCadlag Kc := isCadlag_IccExtend hT hK
  have hKc_meas : Measurable Kc := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) (x : ℝ) ↦ Kc (((⌈x * ((n : ℝ) + 1)⌉ : ℤ) : ℝ) / ((n : ℝ) + 1)))
      (fun n ↦ (measurable_of_countable (fun k : ℤ ↦ Kc ((k : ℝ) / ((n : ℝ) + 1)))).comp
        (Int.measurable_ceil.comp (measurable_id.mul_const _)))
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    have hrc := continuousWithinAt_Ioi_iff_Ici.mp (hKc_cad.isRightContinuous x)
    refine hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
    · have hle : ∀ n : ℕ, x ≤ ((⌈x * ((n : ℝ) + 1)⌉ : ℤ) : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
        rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
      have hup : ∀ n : ℕ,
          ((⌈x * ((n : ℝ) + 1)⌉ : ℤ) : ℝ) / ((n : ℝ) + 1) ≤ x + 1 / ((n : ℝ) + 1) := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hn, add_mul, one_div_mul_cancel hn.ne']
        exact (Int.ceil_lt_add_one _).le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        hle hup
    · rw [mem_Ici, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have heq : (Icc 0 T).domRestrict K = fun s : Icc 0 T ↦ Kc s.val := by
    ext s; exact (IccExtend_of_mem hT _ s.property).symm
  rw [heq]; exact hKc_meas.comp measurable_subtypeVal

private lemma leftLim_eq_domRestrict {K : ℝ → ℝ} {T : ℝ}
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) {u : ℝ} (hu : u ∈ Ioc 0 T) :
    Function.leftLim K u = Function.leftLim ((Icc 0 T).domRestrict K) ⟨u, hu.1.le, hu.2⟩ := by
  have : (𝓝[<] u).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine leftLim_eq_of_tendsto ?_
  have hT : 0 ≤ T := hu.1.le.trans hu.2
  have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2⟩
  have hproj : Tendsto (projIcc 0 T hT) (𝓝[<] u) (𝓝[<] ⟨u, hu'⟩) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := ((continuous_projIcc (a := 0) (b := T) (h := hT)).tendsto u).mono_left
        (nhdsWithin_le_nhds (s := Iio u))
      rwa [projIcc_of_mem hT hu'] at h1
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu.1), self_mem_nhdsWithin]
        with y (hy0 : 0 < y) (hyu : y < u)
      have hy : y ∈ Icc 0 T := ⟨hy0.le, hyu.le.trans hu.2⟩
      simpa [projIcc_of_mem hT hy] using hyu
  refine ((hK.tendsto_nhdsLT_leftLim ⟨u, hu'⟩).comp hproj).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu.1), self_mem_nhdsWithin]
    with y (hy0 : 0 < y) (hyu : y < u)
  change (Icc 0 T).domRestrict K (projIcc 0 T hT y) = K y
  rw [projIcc_of_mem hT ⟨hy0.le, hyu.le.trans hu.2⟩]; rfl

private lemma tendsto_signedConvFun_nhdsGT {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) (μ : SignedMeasure ℝ) (t : Icc 0 T) :
    Tendsto ((Icc 0 T).domRestrict (signedConvFun K μ)) (𝓝[>] t) (𝓝 (signedConvFun K μ t)) := by
  rcases eq_or_lt_of_le t.property.2 with htT | htT
  · have hempty : Ioi t = (∅ : Set (Icc 0 T)) := by
      ext s; simp only [mem_Ioi, mem_empty_iff_false, iff_false, not_lt, ← Subtype.coe_le_coe]
      exact s.property.2.trans htT.symm.le
    simp [nhdsWithin, hempty]
  · obtain ⟨C, hC0, hK_bdd⟩ := exists_abs_le_of_isCadlag_Icc hK
    have hK_meas := measurable_domRestrict_of_isCadlag hT hK
    have hlim_meas : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
        Tendsto (fun u : Icc 0 T ↦ ∫ s in Ioc 0 u.val, K (u.val - s) ∂ν)
          (𝓝[>] t) (𝓝 (∫ s in Ioc 0 t.val, K (t.val - s) ∂ν)) := by
      intro ν _
      simp_rw [← integral_indicator measurableSet_Ioc]
      refine tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall fun u ↦
          (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
            (integrableOn_sub_of_bdd hK_meas hK_bdd ν u.property).aestronglyMeasurable)
        ⟨C, Eventually.of_forall fun u ↦ ae_of_all _ fun s ↦ by
          by_cases hs : s ∈ Ioc 0 u.val
          · simpa [hs, Real.norm_eq_abs] using
              hK_bdd (u.val -
                s) ⟨sub_nonneg.mpr hs.2, (sub_le_self u.val hs.1.le).trans u.property.2⟩
          · simp [hs, hC0]⟩
        (ae_of_all _ fun s ↦ ?_)
      by_cases hs0 : s ≤ 0
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun u ↦ ?_)
        have h1 : s ∉ Ioc 0 t.val := fun h ↦ hs0.not_gt h.1
        have h2 : s ∉ Ioc 0 u.val := fun h ↦ hs0.not_gt h.1
        simp [h1, h2]
      · push Not at hs0
        by_cases hst : s ≤ t.val
        · have hmem_t : s ∈ Ioc 0 t.val := ⟨hs0, hst⟩
          have hts : t.val - s ∈ Icc 0 T :=
            ⟨sub_nonneg.mpr hst, (sub_le_self t.val hs0.le).trans t.property.2⟩
          simp only [indicator_of_mem hmem_t]
          have hrc := hK.isRightContinuous ⟨t.val - s, hts⟩
          let φ : Icc (0 : ℝ) T → Icc (0 : ℝ) T := fun u ↦ projIcc 0 T hT (u.val - s)
          have hφ_cont : Continuous φ :=
            (continuous_projIcc (a := 0) (b := T) (h := hT)).comp
              (continuous_subtypeVal.sub continuous_const)
          have hsub : Tendsto φ (𝓝[>] t) (𝓝[>] ⟨t.val - s, hts⟩) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have h1 := (hφ_cont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
              simpa [φ, projIcc_of_mem hT hts] using h1
            · filter_upwards [self_mem_nhdsWithin] with u (htu : t < u)
              have htu' : t.val < u.val := htu
              have hus : u.val - s ∈ Icc 0 T :=
                ⟨sub_nonneg.mpr (hst.trans htu'.le), (sub_le_self u.val hs0.le).trans u.property.2⟩
              change ⟨t.val - s, hts⟩ < projIcc 0 T hT (u.val - s)
              rw [projIcc_of_mem hT hus, ← Subtype.coe_lt_coe]
              linarith
          refine (hrc.tendsto.comp hsub).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u (htu : t < u)
          have htu' : t.val < u.val := htu
          have hsu : s ∈ Ioc 0 u.val := ⟨hs0, hst.trans htu'.le⟩
          change (Icc 0 T).domRestrict K (φ u) = (Ioc 0 u.val).indicator (fun r ↦ K (u.val - r)) s
          rw [indicator_of_mem hsu]; dsimp [φ]
          rw [projIcc_of_mem hT ⟨sub_nonneg.mpr hsu.2,
            (sub_le_self u.val hs0.le).trans u.property.2⟩]
        · push Not at hst
          have hnot_t : s ∉ Ioc 0 t.val := fun h ↦ hst.not_ge h.2
          simp only [indicator_of_notMem hnot_t]
          refine tendsto_const_nhds.congr' ?_
          have hopen : IsOpen {u : Icc 0 T | u.val < s} :=
            isOpen_lt continuous_subtypeVal continuous_const
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hst)] with u (hus : u.val < s)
          have hnot_u : s ∉ Ioc 0 u.val := fun h ↦ hus.not_ge h.2
          simp [indicator_of_notMem hnot_u]
    exact (hlim_meas μ.toJordanDecomposition.posPart).sub
      (hlim_meas μ.toJordanDecomposition.negPart)

private lemma tendsto_leftLim_indicator_sub {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) {t : ℝ} (ht : t ∈ Ioc 0 T) (s : ℝ) :
    Tendsto (fun u : ℝ ↦ (Ioc 0 u).indicator (fun r ↦ K (u - r)) s) (𝓝[<] t)
      (𝓝 ((Ioo 0 t).indicator (fun r ↦ Function.leftLim K (t - r)) s)) := by
  by_cases hs : s ∈ Ioo 0 t
  · simp only [indicator_of_mem hs]
    have hts_mem : t - s ∈ Ioc 0 T := ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    have hts : t - s ∈ Icc 0 T := ⟨hts_mem.1.le, hts_mem.2⟩
    rw [leftLim_eq_domRestrict hK hts_mem]
    let φ : ℝ → Icc (0 : ℝ) T := fun u ↦ projIcc 0 T hT (u - s)
    have hφ_cont : Continuous φ :=
      (continuous_projIcc (a := 0) (b := T) (h := hT)).comp (continuous_id.sub continuous_const)
    have hsub : Tendsto φ (𝓝[<] t) (𝓝[<] ⟨t - s, hts⟩) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 := (hφ_cont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
        simpa [φ, projIcc_of_mem hT hts] using h1
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2), self_mem_nhdsWithin]
          with u (hsu : s < u) (hut : u < t)
        have hus : u - s ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hsu.le, (sub_le_self u hs.1.le).trans (hut.le.trans ht.2)⟩
        change projIcc 0 T hT (u - s) < ⟨t - s, hts⟩
        rw [projIcc_of_mem hT hus, ← Subtype.coe_lt_coe]; linarith
    refine ((hK.tendsto_nhdsLT_leftLim ⟨t - s, hts⟩).comp hsub).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2), self_mem_nhdsWithin]
      with u (hsu : s < u) (hut : u < t)
    have hsu_mem : s ∈ Ioc 0 u := ⟨hs.1, hsu.le⟩
    change (Icc 0 T).domRestrict K (φ u) = (Ioc 0 u).indicator (fun r ↦ K (u - r)) s
    rw [indicator_of_mem hsu_mem]; dsimp [φ]
    rw [projIcc_of_mem hT ⟨sub_nonneg.mpr hsu.le,
      (sub_le_self u hs.1.le).trans (hut.le.trans ht.2)⟩]
  · simp only [indicator_of_notMem hs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hut : u < t)
    have hnot : s ∉ Ioc 0 u := fun hsu ↦ hs ⟨hsu.1, hsu.2.trans_lt hut⟩
    simp [indicator_of_notMem hnot]

/-- Exact left-limit formula for `signedConvFun K μ` at `t ∈ (0, T]`:
`(K ∗ μ)(t-) = ∫_{s ∈ (0, t)} K((t - s)-) dμ(s)`. -/
theorem tendsto_signedConvFun_nhdsLT {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Tendsto (signedConvFun K μ) (𝓝[<] t)
      (𝓝 ((∫ s in Ioo 0 t, Function.leftLim K (t - s) ∂μ.toJordanDecomposition.posPart) -
        ∫ s in Ioo 0 t, Function.leftLim K (t - s) ∂μ.toJordanDecomposition.negPart)) := by
  obtain ⟨C, hC0, hK_bdd⟩ := exists_abs_le_of_isCadlag_Icc hK
  have hK_meas := measurable_domRestrict_of_isCadlag hT hK
  have hev_mem : ∀ᶠ u in 𝓝[<] t, u ∈ Icc 0 T := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with u hu0 hut
    exact ⟨hu0.le, hut.le.trans ht.2⟩
  have hlim_meas : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Tendsto (fun u : ℝ ↦ ∫ s in Ioc 0 u, K (u - s) ∂ν) (𝓝[<] t)
        (𝓝 (∫ s in Ioo 0 t, Function.leftLim K (t - s) ∂ν)) := fun ν _ ↦ by
    simp_rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    exact tendsto_integral_filter_of_norm_le_const
      (hev_mem.mono fun u hu ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_sub_of_bdd hK_meas hK_bdd ν hu).aestronglyMeasurable)
      ⟨C, hev_mem.mono fun u hu ↦ ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Ioc 0 u
        · simpa [hs, Real.norm_eq_abs] using
            hK_bdd (u - s) ⟨sub_nonneg.mpr hs.2, (sub_le_self u hs.1.le).trans hu.2⟩
        · simp [hs, hC0]⟩
      (ae_of_all _ (tendsto_leftLim_indicator_sub hT hK ht))
  exact (hlim_meas μ.toJordanDecomposition.posPart).sub
    (hlim_meas μ.toJordanDecomposition.negPart)

/-- **Càdlàg preservation under causal signed-measure convolution**: if `K` is càdlàg on `[0, T]`,
then `signedConvFun K μ` is càdlàg on `[0, T]`. -/
theorem isCadlag_signedConvFun {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) (μ : SignedMeasure ℝ) :
    IsCadlag ((Icc 0 T).domRestrict (signedConvFun K μ)) := by
  refine ⟨fun t ↦ tendsto_signedConvFun_nhdsGT hT hK μ t, fun t ↦ ?_⟩
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · have hempty : Iio t = (∅ : Set (Icc 0 T)) := by
      ext s; simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt, ← Subtype.coe_le_coe]
      exact ht0.symm.le.trans s.property.1
    exact ⟨0, by simp [nhdsWithin, hempty]⟩
  · refine ⟨(∫ s in Ioo 0 t.val, Function.leftLim K (t.val - s) ∂μ.toJordanDecomposition.posPart) -
      ∫ s in Ioo 0 t.val, Function.leftLim K (t.val - s) ∂μ.toJordanDecomposition.negPart, ?_⟩
    have hcoe : Tendsto (Subtype.val : Icc 0 T → ℝ) (𝓝[<] t) (𝓝[<] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousWithinAt, self_mem_nhdsWithin⟩
    exact (tendsto_signedConvFun_nhdsLT hT hK μ ⟨ht0, t.property.2⟩).comp hcoe

private lemma integrableOn_leftLim_sub_of_isCadlag {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s ↦ Function.leftLim K (t - s)) (Ioo 0 t) ν := by
  obtain ⟨C, hC0, hK_bdd⟩ := exists_abs_le_of_isCadlag_Icc hK
  have hK_meas := measurable_domRestrict_of_isCadlag hT hK
  rw [← integrable_indicator_iff measurableSet_Ioo]
  have hne : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨u, hu_tend⟩ := (𝓝[<] t).exists_seq_tendsto
  have hev_mem : ∀ᶠ n in atTop, u n ∈ Icc 0 T := by
    refine hu_tend.eventually ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with y hy0 hyt
    exact ⟨hy0.le, hyt.le.trans ht.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_mem
  have haesm : AEStronglyMeasurable
      ((Ioo 0 t).indicator fun r ↦ Function.leftLim K (t - r)) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n s ↦ (Ioc 0 (u (n + N))).indicator (fun r ↦ K (u (n + N) - r)) s)
      (fun n ↦ (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_sub_of_bdd hK_meas hK_bdd ν
          (hN _ (Nat.le_add_left N n))).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ (tendsto_leftLim_indicator_sub hT hK ht s).comp
        (hu_tend.comp (tendsto_add_atTop_nat N)))
  refine Integrable.of_bound haesm C (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioo 0 t
  · have htend : Tendsto (fun y ↦ ‖(Ioc 0 y).indicator (fun r ↦ K (y - r)) s‖) (𝓝[<] t)
        (𝓝 ‖Function.leftLim K (t - s)‖) := by
      simpa [indicator_of_mem hs] using (tendsto_leftLim_indicator_sub hT hK ht s).norm
    rw [indicator_of_mem hs]
    refine le_of_tendsto htend ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs.2), self_mem_nhdsWithin]
      with y (hsy : s < y) (hyt : y < t)
    have hsy_mem : s ∈ Ioc 0 y := ⟨hs.1, hsy.le⟩
    simpa [indicator_of_mem hsy_mem, Real.norm_eq_abs] using
      hK_bdd (y - s) ⟨sub_nonneg.mpr hsy.le, (sub_le_self y hs.1.le).trans (hyt.le.trans ht.2)⟩
  · simp [hs, hC0]

/-- Exact jump formula for `signedConvFun K μ` at `t ∈ (0, T]` for càdlàg `K` on `[0, T]`:
`(K ∗ μ)(t) - (K ∗ μ)(t-) = K(0) * μ({t}) + ∫_{s ∈ (0, t)} (K(t - s) - K((t - s)-)) dμ(s)`. -/
theorem signedConvFun_sub_leftLim {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : IsCadlag ((Icc 0 T).domRestrict K)) (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    signedConvFun K μ t - Function.leftLim (signedConvFun K μ) t =
      K 0 * μ {t} +
        ((∫ s in Ioo 0 t, (K (t - s) - Function.leftLim K (t - s))
            ∂μ.toJordanDecomposition.posPart) -
          ∫ s in Ioo 0 t, (K (t - s) - Function.leftLim K (t - s))
            ∂μ.toJordanDecomposition.negPart) := by
  have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hlim := leftLim_eq_of_tendsto (tendsto_signedConvFun_nhdsLT hT hK μ ht)
  obtain ⟨C, _, hK_bdd⟩ := exists_abs_le_of_isCadlag_Icc hK
  have hK_meas := measurable_domRestrict_of_isCadlag hT hK
  have hsplit : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∫ s in Ioc 0 t, K (t - s) ∂ν) - (∫ s in Ioo 0 t, Function.leftLim K (t - s) ∂ν) =
        K 0 * ν.real {t} + ∫ s in Ioo 0 t, (K (t - s) - Function.leftLim K (t - s)) ∂ν := by
    intro ν _
    have hIoc : Ioc 0 t = Ioo 0 t ∪ {t} := (Ioo_union_right ht.1).symm
    have hint : IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) ν :=
      integrableOn_sub_of_bdd hK_meas hK_bdd ν ⟨ht.1.le, ht.2⟩
    have hint_oo : IntegrableOn (fun s ↦ K (t - s)) (Ioo 0 t) ν :=
      hint.mono_set Ioo_subset_Ioc_self
    have hint_sg : IntegrableOn (fun s ↦ K (t - s)) {t} ν :=
      hint.mono_set (singleton_subset_iff.mpr ⟨ht.1, le_rfl⟩)
    have hint_ll : IntegrableOn (fun s ↦ Function.leftLim K (t - s)) (Ioo 0 t) ν :=
      integrableOn_leftLim_sub_of_isCadlag hT hK ν ht
    rw [hIoc, setIntegral_union (by simp) (measurableSet_singleton t) hint_oo hint_sg,
      integral_singleton, sub_self, smul_eq_mul, mul_comm (ν.real {t}),
      integral_sub hint_oo hint_ll]
    ring
  rw [hlim, signedConvFun_apply]
  have hp := hsplit μ.toJordanDecomposition.posPart
  have hn := hsplit μ.toJordanDecomposition.negPart
  rw [μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton t)]
  linarith

/-- Exact jump formula for `signedConvFun K μ` at `t ∈ (0, T]` when `K` is continuous on `[0, T]`:
`(K ∗ μ)(t) - (K ∗ μ)(t-) = K(0) * μ({t})`. -/
theorem signedConvFun_sub_leftLim_of_continuousOn {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn K (Icc 0 T)) (μ : SignedMeasure ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    signedConvFun K μ t - Function.leftLim (signedConvFun K μ) t = K 0 * μ {t} := by
  have hK_cont := continuousOn_iff_continuous_domRestrict.mp hK
  have hK_cad : IsCadlag ((Icc 0 T).domRestrict K) := hK_cont.isCadlag
  have hzero : EqOn (fun s ↦ K (t - s) - Function.leftLim K (t - s)) 0 (Ioo 0 t) := fun s hs ↦ by
    dsimp only [Pi.zero_apply]
    have hts : t - s ∈ Ioc 0 T := ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    rw [leftLim_eq_domRestrict hK_cad hts, hK_cont.continuousAt.continuousWithinAt.leftLim_eq]
    exact sub_self _
  rw [signedConvFun_sub_leftLim hT hK_cad μ ht,
    setIntegral_congr_fun measurableSet_Ioo hzero, setIntegral_congr_fun measurableSet_Ioo hzero]
  simp

/-- If `K` is continuous on `[0, T]` and `μ` has no atoms in `(0, T]`, then `signedConvFun K μ` is
continuous on `[0, T]`. -/
theorem continuousOn_signedConvFun_of_atomless {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn K (Icc 0 T)) (μ : SignedMeasure ℝ) (hμ : ∀ t ∈ Ioc 0 T, μ {t} = 0) :
    ContinuousOn (signedConvFun K μ) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  have hK_cad := (continuousOn_iff_continuous_domRestrict.mp hK).isCadlag
  have hcad := isCadlag_signedConvFun hT hK_cad μ
  intro t
  have hrc : ContinuousWithinAt ((Icc 0 T).domRestrict (signedConvFun K μ)) (Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.mp (hcad.isRightContinuous t)
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · have hIci : Ici t = (univ : Set (Icc 0 T)) := by
      ext s; simp only [mem_Ici, mem_univ, iff_true, ← Subtype.coe_le_coe]
      exact ht0.symm.le.trans s.property.1
    rwa [hIci, continuousWithinAt_univ] at hrc
  · have hjump := signedConvFun_sub_leftLim_of_continuousOn hT hK μ ⟨ht0, t.property.2⟩
    rw [hμ t.val ⟨ht0, t.property.2⟩, mul_zero, sub_eq_zero] at hjump
    have hcoe : Tendsto (Subtype.val : Icc 0 T → ℝ) (𝓝[<] t) (𝓝[<] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtypeVal.continuousWithinAt, self_mem_nhdsWithin⟩
    have : (𝓝[<] t.val).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hlt_real : Tendsto (signedConvFun K μ) (𝓝[<] t.val) (𝓝 (signedConvFun K μ t.val)) := by
      rw [hjump]
      exact tendsto_leftLim_of_tendsto ⟨_, tendsto_signedConvFun_nhdsLT hT hK_cad μ ⟨ht0,
        t.property.2⟩⟩
    have hlc : ContinuousWithinAt ((Icc 0 T).domRestrict (signedConvFun K μ)) (Iic t) t := by
      rw [← Iio_union_right, continuousWithinAt_union]
      exact ⟨hlt_real.comp hcoe, continuousWithinAt_singleton⟩
    rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := t), continuousWithinAt_union]
    exact ⟨hlc, hrc⟩

end SignedConvFun

/-! ### 2. Finite-Horizon Stieltjes Measures & Integration by Parts -/

section StieltjesIBP

private lemma continuousWithinAt_Icc_of_isCadlag {f : ℝ → ℝ} {T : ℝ}
    (hf : IsCadlag ((Icc 0 T).domRestrict f)) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ContinuousWithinAt f (Icc x T) x := by
  have hT : 0 ≤ T := hx.1.trans hx.2
  have hrc : ContinuousWithinAt ((Icc 0 T).domRestrict f) (Ici ⟨x, hx⟩) ⟨x, hx⟩ :=
    continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous ⟨x, hx⟩)
  have hmap : Tendsto (projIcc 0 T hT) (𝓝[Icc x T] x) (𝓝[Ici ⟨x, hx⟩] ⟨x, hx⟩) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := ((continuous_projIcc (a := 0) (b := T) (h := hT)).tendsto x).mono_left
        (nhdsWithin_le_nhds (s := Icc x T))
      rwa [projIcc_of_mem hT hx] at h1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ∈ Icc 0 T := ⟨hx.1.trans hy.1, hy.2⟩
      change ⟨x, hx⟩ ≤ projIcc 0 T hT y
      rw [projIcc_of_mem hT hy', ← Subtype.coe_le_coe]
      exact hy.1
  refine (hrc.tendsto.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change (Icc 0 T).domRestrict f (projIcc 0 T hT y) = f y
  rw [projIcc_of_mem hT ⟨hx.1.trans hy.1, hy.2⟩]; rfl

private lemma setIntegral_measure_Ioc_sub_comm (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (t : ℝ) :
    (∫ u in Ioc 0 t, ν.real (Ioc 0 (t - u)) ∂μ) =
      ∫ s in Ioc 0 t, μ.real (Ioc 0 (t - s)) ∂ν := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ t}
  have hΔ_meas : MeasurableSet Δ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  have h_int : Integrable (Δ.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hΔ_meas
  have h1 : (∫ p, Δ.indicator (fun _ ↦ (1 : ℝ)) p ∂μ.prod ν) =
      ∫ u in Ioc 0 t, ν.real (Ioc 0 (t - u)) ∂μ := by
    rw [integral_prod _ h_int, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ Ioc 0 t
    · have hslice : (fun s ↦ Δ.indicator (fun _ ↦ (1 : ℝ)) (u, s)) =
          (Ioc 0 (t - u)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext s
        by_cases hs : s ∈ Ioc 0 (t - u)
        · have hΔs : (u, s) ∈ Δ := ⟨hu.1, hs.1, by linarith [hs.2]⟩; simp [hs, hΔs]
        · have hΔs : (u, s) ∉ Δ := fun h ↦ hs ⟨h.2.1, by linarith [h.2.2]⟩; simp [hs, hΔs]
      rw [hslice, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        indicator_of_mem hu]
    · have hslice : (fun s ↦ Δ.indicator (fun _ ↦ (1 : ℝ)) (u, s)) = 0 := by
        ext s
        have hΔs : (u, s) ∉ Δ := fun h ↦ hu ⟨h.1, by linarith [h.2.1, h.2.2]⟩; simp [hΔs]
      simp [hu, hslice]
  have h2 : (∫ p, Δ.indicator (fun _ ↦ (1 : ℝ)) p ∂μ.prod ν) =
      ∫ s in Ioc 0 t, μ.real (Ioc 0 (t - s)) ∂ν := by
    rw [integral_prod_symm _ h_int, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    by_cases hs : s ∈ Ioc 0 t
    · have hslice : (fun u ↦ Δ.indicator (fun _ ↦ (1 : ℝ)) (u, s)) =
          (Ioc 0 (t - s)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u
        by_cases hu : u ∈ Ioc 0 (t - s)
        · have hΔu : (u, s) ∈ Δ := ⟨hu.1, hs.1, by linarith [hu.2]⟩; simp [hu, hΔu]
        · have hΔu : (u, s) ∉ Δ := fun h ↦ hu ⟨h.1, by linarith [h.2.2]⟩; simp [hu, hΔu]
      rw [hslice, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        indicator_of_mem hs]
    · have hslice : (fun u ↦ Δ.indicator (fun _ ↦ (1 : ℝ)) (u, s)) = 0 := by
        ext u
        have hΔu : (u, s) ∉ Δ := fun h ↦ hs ⟨h.2.1, by linarith [h.1, h.2.2]⟩; simp [hΔu]
      simp [hs, hslice]
  exact h1.symm.trans h2

private lemma signedConvFun_sub_const_mul_inc {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cad : IsCadlag ((Icc 0 T).domRestrict f)) (hf_bv : BoundedVariationOn f (Icc 0 T))
    (hg_cad : IsCadlag ((Icc 0 T).domRestrict g)) (hg_bv : BoundedVariationOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun f (hg_bv.vectorMeasureIcc hT) t - f 0 * (g t - g 0) =
      ((∫ u in Ioc 0 t,
            (SignedMeasure.toJordanDecomposition (hf_bv.vectorMeasureIcc hT)).posPart.real
              (Ioc 0 (t - u))
            ∂(SignedMeasure.toJordanDecomposition (hg_bv.vectorMeasureIcc hT)).posPart) -
        ∫ u in Ioc 0 t,
            (SignedMeasure.toJordanDecomposition (hf_bv.vectorMeasureIcc hT)).negPart.real
              (Ioc 0 (t - u))
            ∂(SignedMeasure.toJordanDecomposition (hg_bv.vectorMeasureIcc hT)).posPart) -
      ((∫ u in Ioc 0 t,
            (SignedMeasure.toJordanDecomposition (hf_bv.vectorMeasureIcc hT)).posPart.real
              (Ioc 0 (t - u))
            ∂(SignedMeasure.toJordanDecomposition (hg_bv.vectorMeasureIcc hT)).negPart) -
        ∫ u in Ioc 0 t,
            (SignedMeasure.toJordanDecomposition (hf_bv.vectorMeasureIcc hT)).negPart.real
              (Ioc 0 (t - u))
            ∂(SignedMeasure.toJordanDecomposition (hg_bv.vectorMeasureIcc hT)).negPart) := by
  let μf : SignedMeasure ℝ := hf_bv.vectorMeasureIcc hT
  let μg : SignedMeasure ℝ := hg_bv.vectorMeasureIcc hT
  have hf_inc : ∀ x ∈ Icc 0 T, μf (Ioc 0 x) = f x - f 0 := fun x hx ↦
    hf_bv.vectorMeasureIcc_Ioc hT
      (continuousWithinAt_Icc_of_isCadlag hf_cad ⟨le_rfl, hT⟩)
      (continuousWithinAt_Icc_of_isCadlag hf_cad hx) ⟨le_rfl, hT⟩ hx hx.1
  have hg_inc : μg (Ioc 0 t) = g t - g 0 :=
    hg_bv.vectorMeasureIcc_Ioc hT
      (continuousWithinAt_Icc_of_isCadlag hg_cad ⟨le_rfl, hT⟩)
      (continuousWithinAt_Icc_of_isCadlag hg_cad ht) ⟨le_rfl, hT⟩ ht ht.1
  obtain ⟨Cf, _, hCf⟩ := exists_abs_le_of_isCadlag_Icc hf_cad
  have hf_meas := measurable_domRestrict_of_isCadlag hT hf_cad
  have hsplit : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∫ u in Ioc 0 t, f (t - u) ∂ν) - f 0 * ν.real (Ioc 0 t) =
        (∫ u in Ioc 0 t, μf.toJordanDecomposition.posPart.real (Ioc 0 (t - u)) ∂ν) -
          ∫ u in Ioc 0 t, μf.toJordanDecomposition.negPart.real (Ioc 0 (t - u)) ∂ν := by
    intro ν _
    have hconst : IntegrableOn (fun _ : ℝ ↦ f 0) (Ioc 0 t) ν :=
      Integrable.integrableOn (integrable_const (f 0))
    have hsub_int : (∫ u in Ioc 0 t, (f (t - u) - f 0) ∂ν) =
        (∫ u in Ioc 0 t, f (t - u) ∂ν) - f 0 * ν.real (Ioc 0 t) := by
      rw [integral_sub (integrableOn_sub_of_bdd hf_meas hCf ν ht) hconst,
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hsub_int]
    have heq : EqOn (fun u ↦ f (t - u) - f 0)
        (fun u ↦ μf.toJordanDecomposition.posPart.real (Ioc 0 (t - u)) -
          μf.toJordanDecomposition.negPart.real (Ioc 0 (t - u))) (Ioc 0 t) := by
      intro u hu
      dsimp only
      rw [← μf.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc,
        hf_inc (t - u) ⟨sub_nonneg.mpr hu.2, (sub_le_self t hu.1.le).trans ht.2⟩]
    have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
        IntegrableOn (fun u ↦ ρ.real (Ioc 0 (t - u))) (Ioc 0 t) ν := fun ρ _ ↦
      Integrable.integrableOn (Integrable.of_bound
        (Antitone.measurable fun _ _ hab ↦ measureReal_mono
          (Ioc_subset_Ioc_right (sub_le_sub_left hab t)) (measure_ne_top ρ _)).aestronglyMeasurable
        (ρ.real univ) (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_mono (subset_univ _) (measure_ne_top ρ univ)))
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      integral_sub (hint μf.toJordanDecomposition.posPart)
        (hint μf.toJordanDecomposition.negPart)]
  have hp := hsplit μg.toJordanDecomposition.posPart
  have hn := hsplit μg.toJordanDecomposition.negPart
  have hg_split : g t - g 0 =
      μg.toJordanDecomposition.posPart.real (Ioc 0 t) -
        μg.toJordanDecomposition.negPart.real (Ioc 0 t) := by
    rw [← hg_inc, μg.apply_eq_posPart_real_sub_negPart_real measurableSet_Ioc]
  change signedConvFun f μg t - f 0 * (g t - g 0) =
    ((∫ u in Ioc 0 t, μf.toJordanDecomposition.posPart.real (Ioc 0 (t - u))
          ∂μg.toJordanDecomposition.posPart) -
      ∫ u in Ioc 0 t, μf.toJordanDecomposition.negPart.real (Ioc 0 (t - u))
          ∂μg.toJordanDecomposition.posPart) -
    ((∫ u in Ioc 0 t, μf.toJordanDecomposition.posPart.real (Ioc 0 (t - u))
          ∂μg.toJordanDecomposition.negPart) -
      ∫ u in Ioc 0 t, μf.toJordanDecomposition.negPart.real (Ioc 0 (t - u))
          ∂μg.toJordanDecomposition.negPart)
  rw [signedConvFun_apply, hg_split]
  linarith

/-- **Stieltjes Convolution Integration by Parts** on `[0, T]`: for any two càdlàg paths `K, η` of
bounded variation on `[0, T]` (allowing simultaneous jumps), for every `t ∈ [0, T]`,
`(K ∗ dη)(t) - K(0)(η(t) - η(0)) = (η ∗ dK)(t) - η(0)(K(t) - K(0))`. -/
theorem signedConvFun_vectorMeasureIcc_sub_eq {K η : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_cad : IsCadlag ((Icc 0 T).domRestrict K)) (hK_bv : BoundedVariationOn K (Icc 0 T))
    (hη_cad : IsCadlag ((Icc 0 T).domRestrict η)) (hη_bv : BoundedVariationOn η (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K (hη_bv.vectorMeasureIcc hT) t - K 0 * (η t - η 0) =
      signedConvFun η (hK_bv.vectorMeasureIcc hT) t - η 0 * (K t - K 0) := by
  let jK := SignedMeasure.toJordanDecomposition (hK_bv.vectorMeasureIcc hT)
  let jη := SignedMeasure.toJordanDecomposition (hη_bv.vectorMeasureIcc hT)
  rw [signedConvFun_sub_const_mul_inc hT hK_cad hK_bv hη_cad hη_bv ht,
    signedConvFun_sub_const_mul_inc hT hη_cad hη_bv hK_cad hK_bv ht,
    setIntegral_measure_Ioc_sub_comm jη.posPart jK.posPart t,
    setIntegral_measure_Ioc_sub_comm jη.posPart jK.negPart t,
    setIntegral_measure_Ioc_sub_comm jη.negPart jK.posPart t,
    setIntegral_measure_Ioc_sub_comm jη.negPart jK.negPart t]
  ring

/-- Canonical Volterra–Skorokhod specialization (`K 0 = 1`, `η 0 = 0`) of Stieltjes convolution
integration by parts: `(K ∗ dη)(t) = η(t) + (η ∗ dK)(t)` for all `t ∈ [0, T]`. -/
theorem signedConvFun_vectorMeasureIcc_eq_add_of_unit_zero {K η : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_cad : IsCadlag ((Icc 0 T).domRestrict K)) (hK_bv : BoundedVariationOn K (Icc 0 T))
    (hη_cad : IsCadlag ((Icc 0 T).domRestrict η)) (hη_bv : BoundedVariationOn η (Icc 0 T))
    (hK0 : K 0 = 1) (hη0 : η 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun K (hη_bv.vectorMeasureIcc hT) t =
      η t + signedConvFun η (hK_bv.vectorMeasureIcc hT) t := by
  have h := signedConvFun_vectorMeasureIcc_sub_eq hT hK_cad hK_bv hη_cad hη_bv ht
  rw [hK0, hη0] at h
  linarith

end StieltjesIBP

/-! ### 3. Causal Signed-Measure Convolution Algebra -/

section SignedConvMeasure

/-- Additive convolution of two signed measures on `ℝ`, defined via Jordan decomposition:
`((μ⁺ ∗ ν⁺) + (μ⁻ ∗ ν⁻)).toSignedMeasure - ((μ⁺ ∗ ν⁻) + (μ⁻ ∗ ν⁺)).toSignedMeasure`. -/
def signedConvMeasure (μ ν : SignedMeasure ℝ) : SignedMeasure ℝ :=
  ((μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.posPart) +
      (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.negPart)).toSignedMeasure -
    ((μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.negPart) +
      (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.posPart)).toSignedMeasure

theorem signedConvMeasure_def (μ ν : SignedMeasure ℝ) :
    signedConvMeasure μ ν =
      ((μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.posPart) +
          (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.negPart)).toSignedMeasure -
        ((μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.negPart) +
          (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.posPart)).toSignedMeasure :=
  rfl

/-- Bridge from finite nonnegative measures to `signedConvMeasure`. -/
@[simp, grind =]
theorem signedConvMeasure_toSignedMeasure (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    signedConvMeasure μ.toSignedMeasure ν.toSignedMeasure = (μ ∗ ν).toSignedMeasure := by
  have hμ : μ.toSignedMeasure.toJordanDecomposition =
      ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have hν : ν.toSignedMeasure.toJordanDecomposition =
      ⟨ν, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [signedConvMeasure_def, hμ, hν]

/-- Commutativity of `signedConvMeasure`. -/
theorem signedConvMeasure_comm (μ ν : SignedMeasure ℝ) :
    signedConvMeasure μ ν = signedConvMeasure ν μ := by
  simp only [signedConvMeasure_def, Measure.toSignedMeasure_add,
    Measure.conv_comm μ.toJordanDecomposition.posPart,
    Measure.conv_comm μ.toJordanDecomposition.negPart]
  abel

private lemma signedConvMeasure_toSignedMeasure_sub_left (a b : Measure ℝ) [IsFiniteMeasure a]
    [IsFiniteMeasure b] (ρ : SignedMeasure ℝ) :
    signedConvMeasure (a.toSignedMeasure - b.toSignedMeasure) ρ =
      ((a ∗ ρ.toJordanDecomposition.posPart) +
          (b ∗ ρ.toJordanDecomposition.negPart)).toSignedMeasure -
        ((a ∗ ρ.toJordanDecomposition.negPart) +
          (b ∗ ρ.toJordanDecomposition.posPart)).toSignedMeasure := by
  have hj := Measure.toJordanDecomposition_toSignedMeasure_sub (μ := a) (ν := b)
  have hpos : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.posPart = a - b :=
    congrArg JordanDecomposition.posPart hj
  have hneg : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.negPart = b - a :=
    congrArg JordanDecomposition.negPart hj
  have hba : (a - b) + b = (b - a) + a := by
    have hsub := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := a) (ν := b)
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    have hsum : (a - b).toSignedMeasure - (b - a).toSignedMeasure + (b.toSignedMeasure -
        a.toSignedMeasure) = 0 := by rw [← hsub]; abel
    rw [← sub_eq_zero]
    convert hsum using 1
    abel
  have hp_eq : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.posPart ∗
      ρ.toJordanDecomposition.posPart = (a - b) ∗ ρ.toJordanDecomposition.posPart := by rw [hpos]
  have hn_eq : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.negPart ∗
      ρ.toJordanDecomposition.negPart = (b - a) ∗ ρ.toJordanDecomposition.negPart := by rw [hneg]
  have hpn_eq : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.posPart ∗
      ρ.toJordanDecomposition.negPart = (a - b) ∗ ρ.toJordanDecomposition.negPart := by rw [hpos]
  have hnp_eq : (a.toSignedMeasure - b.toSignedMeasure).toJordanDecomposition.negPart ∗
      ρ.toJordanDecomposition.posPart = (b - a) ∗ ρ.toJordanDecomposition.posPart := by rw [hneg]
  rw [signedConvMeasure_def, sub_eq_iff_eq_add]
  symm
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add]
  simp only [← Measure.toSignedMeasure_add, hp_eq, hn_eq, hpn_eq, hnp_eq]
  congr 1
  calc
    ((a ∗ ρ.toJordanDecomposition.posPart) + (b ∗ ρ.toJordanDecomposition.negPart)) +
        (((a - b) ∗ ρ.toJordanDecomposition.negPart) +
          ((b - a) ∗ ρ.toJordanDecomposition.posPart)) =
        (((b - a) + a) ∗ ρ.toJordanDecomposition.posPart) +
          (((a - b) + b) ∗ ρ.toJordanDecomposition.negPart) := by
      simp only [Measure.add_conv]; abel
    _ = (((a - b) + b) ∗ ρ.toJordanDecomposition.posPart) +
          (((b - a) + a) ∗ ρ.toJordanDecomposition.negPart) := by rw [hba]
    _ = (((a - b) ∗ ρ.toJordanDecomposition.posPart) +
          ((b - a) ∗ ρ.toJordanDecomposition.negPart)) +
        ((a ∗ ρ.toJordanDecomposition.negPart) +
          (b ∗ ρ.toJordanDecomposition.posPart)) := by
      simp only [Measure.add_conv]; abel

/-- Associativity of `signedConvMeasure`. -/
theorem signedConvMeasure_assoc (μ ν ρ : SignedMeasure ℝ) :
    signedConvMeasure (signedConvMeasure μ ν) ρ =
      signedConvMeasure μ (signedConvMeasure ν ρ) := by
  rw [signedConvMeasure_def μ ν, signedConvMeasure_toSignedMeasure_sub_left,
    signedConvMeasure_comm μ, signedConvMeasure_def ν ρ,
    signedConvMeasure_toSignedMeasure_sub_left]
  simp only [Measure.add_conv, Measure.conv_add, Measure.conv_assoc,
    Measure.conv_comm _ μ.toJordanDecomposition.posPart,
    Measure.conv_comm _ μ.toJordanDecomposition.negPart, Measure.toSignedMeasure_add]
  abel

@[simp] theorem signedConvMeasure_zero_left (ν : SignedMeasure ℝ) : signedConvMeasure 0 ν = 0 := by
  simp [signedConvMeasure_def, SignedMeasure.toJordanDecomposition_zero]

@[simp] theorem signedConvMeasure_zero_right (μ : SignedMeasure ℝ) : signedConvMeasure μ 0 = 0 := by
  rw [signedConvMeasure_comm, signedConvMeasure_zero_left]

@[simp] theorem signedConvMeasure_neg_left (μ ν : SignedMeasure ℝ) :
    signedConvMeasure (-μ) ν = -signedConvMeasure μ ν := by
  simp only [signedConvMeasure_def, Measure.toSignedMeasure_add,
    SignedMeasure.toJordanDecomposition_neg, JordanDecomposition.neg_posPart,
    JordanDecomposition.neg_negPart]; abel

@[simp] theorem signedConvMeasure_neg_right (μ ν : SignedMeasure ℝ) :
    signedConvMeasure μ (-ν) = -signedConvMeasure μ ν := by
  rw [signedConvMeasure_comm, signedConvMeasure_neg_left, signedConvMeasure_comm]

theorem signedConvMeasure_add_left (μ₁ μ₂ ν : SignedMeasure ℝ) :
    signedConvMeasure (μ₁ + μ₂) ν = signedConvMeasure μ₁ ν + signedConvMeasure μ₂ ν := by
  have hdecomp : μ₁ + μ₂ =
      (μ₁.toJordanDecomposition.posPart + μ₂.toJordanDecomposition.posPart).toSignedMeasure -
        (μ₁.toJordanDecomposition.negPart + μ₂.toJordanDecomposition.negPart).toSignedMeasure := by
    conv_lhs =>
      rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition μ₁,
        ← SignedMeasure.toSignedMeasure_toJordanDecomposition μ₂]
    simp only [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_add]
    abel
  rw [hdecomp, signedConvMeasure_toSignedMeasure_sub_left, signedConvMeasure_def μ₁,
    signedConvMeasure_def μ₂]
  simp only [Measure.add_conv, Measure.toSignedMeasure_add]
  abel

theorem signedConvMeasure_add_right (μ ν₁ ν₂ : SignedMeasure ℝ) :
    signedConvMeasure μ (ν₁ + ν₂) = signedConvMeasure μ ν₁ + signedConvMeasure μ ν₂ := by
  rw [signedConvMeasure_comm, signedConvMeasure_add_left, signedConvMeasure_comm ν₁,
    signedConvMeasure_comm ν₂]

theorem signedConvMeasure_sub_left (μ₁ μ₂ ν : SignedMeasure ℝ) :
    signedConvMeasure (μ₁ - μ₂) ν = signedConvMeasure μ₁ ν - signedConvMeasure μ₂ ν := by
  rw [sub_eq_add_neg, signedConvMeasure_add_left, signedConvMeasure_neg_left, sub_eq_add_neg]

theorem signedConvMeasure_sub_right (μ ν₁ ν₂ : SignedMeasure ℝ) :
    signedConvMeasure μ (ν₁ - ν₂) = signedConvMeasure μ ν₁ - signedConvMeasure μ ν₂ := by
  rw [sub_eq_add_neg, signedConvMeasure_add_right, signedConvMeasure_neg_right, sub_eq_add_neg]

/-- Submultiplicativity of total variation under `signedConvMeasure`:
`(signedConvMeasure μ ν).totalVariation ≤ μ.totalVariation ∗ ν.totalVariation`. -/
theorem totalVariation_signedConvMeasure_le (μ ν : SignedMeasure ℝ) :
    (signedConvMeasure μ ν).totalVariation ≤ μ.totalVariation ∗ ν.totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
  let a := (μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.posPart) +
    (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.negPart)
  let b := (μ.toJordanDecomposition.posPart ∗ ν.toJordanDecomposition.negPart) +
    (μ.toJordanDecomposition.negPart ∗ ν.toJordanDecomposition.posPart)
  have hab : a + b = μ.totalVariation ∗ ν.totalVariation := by
    dsimp only [a, b, SignedMeasure.totalVariation]
    simp only [Measure.add_conv, Measure.conv_add]
    abel
  have hval : signedConvMeasure μ ν E = a.real E - b.real E := by
    change (a.toSignedMeasure - b.toSignedMeasure) E = a.real E - b.real E
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE]
  have hnorm : ‖signedConvMeasure μ ν E‖ ≤ (a + b).real E := by
    have ha0 : 0 ≤ a.real E := measureReal_nonneg
    have hb0 : 0 ≤ b.real E := measureReal_nonneg
    have hadd : (a + b).real E = a.real E + b.real E := measureReal_add_apply
    rw [hval, Real.norm_eq_abs, hadd]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha0, abs_of_nonneg hb0])
  calc
    ‖signedConvMeasure μ ν E‖ₑ = ENNReal.ofReal ‖signedConvMeasure μ ν E‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((a + b).real E) := ENNReal.ofReal_le_ofReal hnorm
    _ = (a + b) E := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = (μ.totalVariation ∗ ν.totalVariation) E := by rw [hab]

private lemma totalVariation_Iic_eq_zero_of_restrict_Ioi {ρ : SignedMeasure ℝ} {c : ℝ}
    (hρ : ρ.restrict (Ioi c) = ρ) : ρ.totalVariation (Iic c) = 0 := by
  rw [SignedMeasure.totalVariation_eq_variation, ← hρ,
    VectorMeasure.variation_restrict measurableSet_Ioi, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Ioi, Ioc_self, measure_empty]

private lemma ae_gt_of_measure_Iic_zero {α : Measure ℝ} {c : ℝ} (hα : α (Iic c) = 0) :
    ∀ᵐ x ∂α, c < x := by
  rw [ae_iff, show {x : ℝ | ¬ c < x} = Iic c by ext; simp]
  exact hα

/-- Causal support preservation: if `μ` and `ν` vanish on `(-∞, 0]` (i.e. `μ = μ.restrict (Ioi 0)`
and `ν = ν.restrict (Ioi 0)`), then `signedConvMeasure μ ν` vanishes on `(-∞, 0]`. -/
theorem restrict_Ioi_signedConvMeasure {μ ν : SignedMeasure ℝ}
    (hμ : μ.restrict (Ioi 0) = μ) (hν : ν.restrict (Ioi 0) = ν) :
    (signedConvMeasure μ ν).restrict (Ioi 0) = signedConvMeasure μ ν := by
  have hconv0 : (signedConvMeasure μ ν).totalVariation (Iic 0) = 0 := by
    refine le_antisymm ((totalVariation_signedConvMeasure_le μ ν (Iic 0)).trans ?_) bot_le
    rw [← lintegral_indicator_one measurableSet_Iic, Measure.lintegral_conv (by measurability)]
    have h0 : ∀ᵐ x ∂μ.totalVariation,
        ∫⁻ y, (Iic 0).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂ν.totalVariation = 0 := by
      refine (ae_gt_of_measure_Iic_zero (totalVariation_Iic_eq_zero_of_restrict_Ioi hμ)).mono
        fun x hx ↦ (lintegral_eq_zero_iff (by measurability)).mpr ?_
      exact (ae_gt_of_measure_Iic_zero (totalVariation_Iic_eq_zero_of_restrict_Ioi hν)).mono
        fun y hy ↦ indicator_of_notMem (not_le.mpr (add_pos hx hy)) _
    rw [lintegral_congr_ae h0, lintegral_zero]
  have hcompl : (signedConvMeasure μ ν).restrict (Ioi 0)ᶜ = 0 := by
    ext E hE
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioi.compl hE, zero_apply, ← norm_eq_zero]
    refine le_antisymm ((SignedMeasure.norm_le_totalVariation _ _).trans ?_) (norm_nonneg _)
    have hnull : (signedConvMeasure μ ν).totalVariation (E ∩ (Ioi 0)ᶜ) = 0 :=
      measure_mono_null (fun x hx ↦ not_lt.mp hx.2) hconv0
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  conv_rhs => rw [← VectorMeasure.restrict_add_restrict_compl (v := signedConvMeasure μ ν)
    measurableSet_Ioi, hcompl, add_zero]

/-- Finite-horizon restriction invariance of `signedConvMeasure`: if `μ` and `ν` are supported on
`(0, ∞)`, then `(μ ∗ ν)|_{(0, T]}` depends only on `μ|_{(0, T]}` and `ν|_{(0, T]}`. -/
theorem restrict_Ioc_signedConvMeasure {μ ν : SignedMeasure ℝ} {T : ℝ}
    (hμ : μ.restrict (Ioi 0) = μ) (hν : ν.restrict (Ioi 0) = ν) :
    (signedConvMeasure (μ.restrict (Ioc 0 T)) (ν.restrict (Ioc 0 T))).restrict (Ioc 0 T) =
      (signedConvMeasure μ ν).restrict (Ioc 0 T) := by
  have hsplit : ∀ {ρ : SignedMeasure ℝ}, ρ.restrict (Ioi 0) = ρ →
      ρ = ρ.restrict (Ioc 0 T) + ρ.restrict (Ioi T) := by
    intro ρ hρ
    rcases le_or_gt T 0 with hT0 | hT0
    · rw [Ioc_eq_empty (not_lt.mpr hT0), VectorMeasure.restrict_empty, zero_add, ← hρ,
        VectorMeasure.restrict_restrict ρ measurableSet_Ioi measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hT0)]
    · conv_lhs =>
        rw [← hρ, ← VectorMeasure.restrict_add_restrict_compl (v := ρ.restrict (Ioi 0))
          (measurableSet_Iic (a := T))]
      rw [VectorMeasure.restrict_restrict ρ measurableSet_Iic measurableSet_Ioi,
        VectorMeasure.restrict_restrict ρ (measurableSet_Iic (a := T)).compl measurableSet_Ioi,
        Iic_inter_Ioi, compl_Iic, inter_eq_self_of_subset_left (Ioi_subset_Ioi hT0.le)]
  have hvanish_right : ∀ (α β : SignedMeasure ℝ), α.restrict (Ioi 0) = α →
      β.restrict (Ioi T) = β → (signedConvMeasure α β).restrict (Ioc 0 T) = 0 := by
    intro α β hα hβ
    rcases le_or_gt T 0 with hT0 | hT0
    · simp [Ioc_eq_empty (not_lt.mpr hT0)]
    · have hconv0 : (signedConvMeasure α β).totalVariation (Ioc 0 T) = 0 := by
        refine le_antisymm ((totalVariation_signedConvMeasure_le α β (Ioc 0 T)).trans ?_) bot_le
        rw [← lintegral_indicator_one measurableSet_Ioc,
          Measure.lintegral_conv (measurable_one.indicator measurableSet_Ioc)]
        have h0 : ∀ᵐ x ∂α.totalVariation,
            ∫⁻ y, (Ioc 0 T).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂β.totalVariation = 0 := by
          refine (ae_gt_of_measure_Iic_zero (totalVariation_Iic_eq_zero_of_restrict_Ioi hα)).mono
            fun x hx ↦ (lintegral_eq_zero_iff
              ((measurable_one.indicator measurableSet_Ioc).comp (measurable_const_add x))).mpr ?_
          exact (ae_gt_of_measure_Iic_zero (totalVariation_Iic_eq_zero_of_restrict_Ioi hβ)).mono
            fun y hy ↦ indicator_of_notMem (fun (hxy : x + y ∈ Ioc 0 T) ↦
              (by linarith [hxy.2] : ¬ x + y ≤ T) hxy.2) _
        rw [lintegral_congr_ae h0, lintegral_zero]
      ext E hE
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hE, zero_apply, ← norm_eq_zero]
      refine le_antisymm ((SignedMeasure.norm_le_totalVariation _ _).trans ?_) (norm_nonneg _)
      have hnull : (signedConvMeasure α β).totalVariation (E ∩ Ioc 0 T) = 0 :=
        measure_mono_null inter_subset_right hconv0
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hioi : ∀ (ρ : SignedMeasure ℝ) (s : Set ℝ), MeasurableSet s → s ⊆ Ioi 0 →
      (ρ.restrict s).restrict (Ioi 0) = ρ.restrict s := fun ρ s hs hsub ↦ by
    rw [VectorMeasure.restrict_restrict ρ measurableSet_Ioi hs,
      inter_eq_self_of_subset_right hsub]
  have hioiT : ∀ (ρ : SignedMeasure ℝ),
      (ρ.restrict (Ioi T)).restrict (Ioi T) = ρ.restrict (Ioi T) := fun ρ ↦ by
    rw [VectorMeasure.restrict_restrict ρ measurableSet_Ioi measurableSet_Ioi, inter_self]
  conv_rhs => rw [hsplit hμ, hsplit hν]
  simp only [signedConvMeasure_add_left, signedConvMeasure_add_right, VectorMeasure.restrict_add]
  rcases le_or_gt T 0 with hT0 | hT0
  · simp [Ioc_eq_empty (not_lt.mpr hT0)]
  · have hv1 := hvanish_right _ _ (hioi μ (Ioc 0 T) measurableSet_Ioc Ioc_subset_Ioi_self) (hioiT ν)
    have hv2 :
        (signedConvMeasure (μ.restrict (Ioi T)) (ν.restrict (Ioc 0 T))).restrict (Ioc 0 T) =
          0 := by
      rw [signedConvMeasure_comm]
      exact hvanish_right _ _ (hioi ν (Ioc 0 T) measurableSet_Ioc Ioc_subset_Ioi_self) (hioiT μ)
    have hv3 := hvanish_right _ _ (hioi μ (Ioi T) measurableSet_Ioi (Ioi_subset_Ioi hT0.le))
      (hioiT ν)
    rw [hv1, hv2, hv3]
    abel

/-- **Action associativity of causal function convolution**: for any bounded Borel function `f` on
`[0, T]` and signed measures `μ, ν` supported on `(0, ∞)`,
`signedConvFun (signedConvFun f μ) ν t = signedConvFun f (signedConvMeasure μ ν) t`
for `t ∈ [0, T]`. -/
theorem signedConvFun_signedConvFun {f : ℝ → ℝ} {T C : ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    {μ ν : SignedMeasure ℝ} (hμ : μ.restrict (Ioi 0) = μ) (hν : ν.restrict (Ioi 0) = ν)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    signedConvFun (signedConvFun f μ) ν t = signedConvFun f (signedConvMeasure μ ν) t := by
  have hsupp : ∀ {ρ : SignedMeasure ℝ}, ρ.restrict (Ioi 0) = ρ →
      ρ.toJordanDecomposition.posPart (Iic 0) = 0 ∧
        ρ.toJordanDecomposition.negPart (Iic 0) = 0 := by
    intro ρ hρ
    have htv := totalVariation_Iic_eq_zero_of_restrict_Ioi hρ
    exact ⟨le_antisymm ((posPart_le_totalVariation ρ (Iic 0)).trans htv.le) bot_le,
      le_antisymm ((negPart_le_totalVariation ρ (Iic 0)).trans htv.le) bot_le⟩
  let F : ℝ → ℝ := (Ioc 0 t).indicator fun w ↦ f (t - w)
  have hF_int : ∀ (γ : Measure ℝ) [IsFiniteMeasure γ], Integrable F γ := fun γ _ ↦
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_sub_of_bdd hf_meas hf_bdd γ ht)
  have hae_slice : ∀ (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β],
      α (Iic 0) = 0 → β (Iic 0) = 0 →
      ((Ioc 0 t).indicator fun s ↦ ∫ u in Ioc 0 (t - s), f (t - s - u) ∂α) =ᵐ[β]
        fun s ↦ ∫ u, F (s + u) ∂α := by
    intro α β _ _ hα0 hβ0
    have haeα := ae_gt_of_measure_Iic_zero hα0
    refine (ae_gt_of_measure_Iic_zero hβ0).mono fun s hs0 ↦ ?_
    dsimp only
    by_cases hst : s ≤ t
    · have hs_mem : s ∈ Ioc 0 t := ⟨hs0, hst⟩
      rw [indicator_of_mem hs_mem, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (haeα.mono fun u hu0 ↦ ?_)
      dsimp only [F]
      by_cases hut : u ≤ t - s
      · have hu_mem : u ∈ Ioc 0 (t - s) := ⟨hu0, hut⟩
        have hsu_mem : s + u ∈ Ioc 0 t := ⟨add_pos hs0 hu0, by linarith⟩
        rw [indicator_of_mem hu_mem, indicator_of_mem hsu_mem, sub_sub]
      · have hu_not : u ∉ Ioc 0 (t - s) := fun h ↦ hut h.2
        have hsu_not : s + u ∉ Ioc 0 t := fun h ↦ hut (by linarith [h.2])
        simp [hu_not, hsu_not]
    · have hs_not : s ∉ Ioc 0 t := fun h ↦ hst h.2
      rw [indicator_of_notMem hs_not]
      symm
      refine integral_eq_zero_of_ae (haeα.mono fun u _ ↦ ?_)
      have hsu_not : s + u ∉ Ioc 0 t := fun h ↦ hst (by linarith [h.2])
      simp [F, indicator_of_notMem hsu_not]
  have hpair : ∀ (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β],
      α (Iic 0) = 0 → β (Iic 0) = 0 →
      (∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂α) ∂β) =
        ∫ w in Ioc 0 t, f (t - w) ∂(α ∗ β) := by
    intro α β _ _ hα0 hβ0
    calc
      (∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂α) ∂β)
          = ∫ s, (Ioc 0 t).indicator (fun s ↦ ∫ u in Ioc 0 (t - s), f (t - s - u) ∂α) s ∂β :=
        (integral_indicator measurableSet_Ioc).symm
      _ = ∫ s, ∫ u, F (s + u) ∂α ∂β := integral_congr_ae (hae_slice α β hα0 hβ0)
      _ = ∫ w, F w ∂(β ∗ α) := (integral_conv (hF_int (β ∗ α))).symm
      _ = ∫ w, F w ∂(α ∗ β) := by rw [Measure.conv_comm]
      _ = ∫ w in Ioc 0 t, f (t - w) ∂(α ∗ β) := integral_indicator measurableSet_Ioc
  have hp_int : ∀ (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β],
      α (Iic 0) = 0 → β (Iic 0) = 0 →
      IntegrableOn (fun s ↦ ∫ u in Ioc 0 (t - s), f (t - s - u) ∂α) (Ioc 0 t) β := by
    intro α β _ _ hα0 hβ0
    have hconv_int := ((integrable_conv_iff (hF_int (β ∗ α)).1).mp (hF_int (β ∗ α))).2
    have hmeas_g : AEStronglyMeasurable (fun s ↦ ∫ u, F (s + u) ∂α) β :=
      ((integrable_map_measure (hF_int (β ∗ α)).1 (by fun_prop)).mp
        (hF_int (β ∗ α))).integral_prod_left.aestronglyMeasurable
    rw [← integrable_indicator_iff measurableSet_Ioc]
    refine Integrable.congr (Integrable.mono hconv_int hmeas_g (ae_of_all _ fun s ↦ ?_))
      (hae_slice α β hα0 hβ0).symm
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact norm_integral_le_integral_norm _
  obtain ⟨hμp, hμn⟩ := hsupp hμ
  obtain ⟨hνp, hνn⟩ := hsupp hν
  have hlhs : signedConvFun (signedConvFun f μ) ν t =
      ((∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂μ.toJordanDecomposition.posPart)
            ∂ν.toJordanDecomposition.posPart) -
        ∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂μ.toJordanDecomposition.negPart)
            ∂ν.toJordanDecomposition.posPart) -
      ((∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂μ.toJordanDecomposition.posPart)
            ∂ν.toJordanDecomposition.negPart) -
        ∫ s in Ioc 0 t, (∫ u in Ioc 0 (t - s), f (t - s - u) ∂μ.toJordanDecomposition.negPart)
            ∂ν.toJordanDecomposition.negPart) := by
    simp only [signedConvFun_apply]
    rw [integral_sub (hp_int _ _ hμp hνp) (hp_int _ _ hμn hνp),
      integral_sub (hp_int _ _ hμp hνn) (hp_int _ _ hμn hνn)]
  rw [hlhs, hpair _ _ hμp hνp, hpair _ _ hμn hνp, hpair _ _ hμp hνn, hpair _ _ hμn hνn,
    signedConvMeasure_def, signedConvFun_sub_right hf_meas hf_bdd _ _ ht,
    signedConvFun_toSignedMeasure, signedConvFun_toSignedMeasure,
    Measure.restrict_add, Measure.restrict_add,
    integral_add_measure (integrableOn_sub_of_bdd hf_meas hf_bdd _ ht)
      (integrableOn_sub_of_bdd hf_meas hf_bdd _ ht),
    integral_add_measure (integrableOn_sub_of_bdd hf_meas hf_bdd _ ht)
      (integrableOn_sub_of_bdd hf_meas hf_bdd _ ht)]
  ring

end SignedConvMeasure

/-! ### 4. Nontrivial Jump, IBP, and Continuity Witnesses -/

section Witnesses

/-- Positive active witness: for `K(t) = η(t) = 1 + 1_{[1/2, ∞)}(t)` on `[0, 1]` with simultaneous
jumps at `t = 1/2`, `signedConvFun` has a nonzero jump at `1/2` and Stieltjes IBP holds
nontrivially with simultaneous jumps (`K 0 * (η 1 - η 0) ≠ 0`). -/
theorem exists_signedConvFun_jump_and_ibp_witness :
    ∃ (K η : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
      (hK_bv : BoundedVariationOn K (Icc 0 T)) (hη_bv : BoundedVariationOn η (Icc 0 T)),
      IsCadlag ((Icc 0 T).domRestrict K) ∧ IsCadlag ((Icc 0 T).domRestrict η) ∧
        let μ := (Measure.dirac ((1 : ℝ) / 2)).toSignedMeasure
        signedConvFun K μ ((1 : ℝ) / 2) - Function.leftLim (signedConvFun K μ) ((1 : ℝ) / 2) ≠ 0 ∧
          signedConvFun K (hη_bv.vectorMeasureIcc hT) 1 - K 0 * (η 1 - η 0) =
            signedConvFun η (hK_bv.vectorMeasureIcc hT) 1 - η 0 * (K 1 - K 0) ∧
          K 0 * (η 1 - η 0) ≠ 0 := by
  let K : ℝ → ℝ := fun t ↦ 1 + (Ici ((1 : ℝ) / 2)).indicator (fun _ ↦ 1) t
  have hK_mono : Monotone K := fun x y hxy ↦ add_le_add_right (by
    by_cases hx : (1 : ℝ) / 2 ≤ x
    · rw [indicator_of_mem hx, indicator_of_mem (hx.trans hxy)]
    · by_cases hy : (1 : ℝ) / 2 ≤ y
      · rw [indicator_of_notMem hx, indicator_of_mem hy]; exact zero_le_one
      · rw [indicator_of_notMem hx, indicator_of_notMem hy]) 1
  have hK_bv : BoundedVariationOn K (Icc 0 1) :=
    (hK_mono.monotoneOn _).boundedVariationOn (C := 2) fun x _ ↦ by
      dsimp [K]; by_cases hx : (1 : ℝ) / 2 ≤ x <;> [rw [indicator_of_mem hx];
        rw [indicator_of_notMem hx]] <;> norm_num
  have hK_cad : IsCadlag ((Icc (0 : ℝ) 1).domRestrict K) := by
    refine ⟨fun t ↦ tendsto_const_nhds.congr' ?_, fun t ↦ ?_⟩
    · by_cases ht : (1 : ℝ) / 2 ≤ t.val
      · filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        change K t.val =
          K s.val; dsimp [K]; rw [indicator_of_mem ht, indicator_of_mem (ht.trans hs.le)]
      · filter_upwards [nhdsWithin_le_nhds
            ((isOpen_lt continuous_subtypeVal continuous_const).mem_nhds (lt_of_not_ge ht))]
          with s (hs : s.val < 1 / 2)
        change K t.val = K s.val; dsimp [K]
        rw [indicator_of_notMem ht, indicator_of_notMem (not_le.mpr hs)]
    · by_cases ht : t.val ≤ 1 / 2
      · refine ⟨1, tendsto_const_nhds.congr' ?_⟩; filter_upwards [self_mem_nhdsWithin] with s hs
        change 1 = K s.val; dsimp [K]
        rw [indicator_of_notMem (not_le.mpr (lt_of_lt_of_le (Subtype.coe_lt_coe.mpr hs) ht))]
        norm_num
      · refine ⟨2, tendsto_const_nhds.congr' ?_⟩; filter_upwards [nhdsWithin_le_nhds
            ((isOpen_lt continuous_const continuous_subtypeVal).mem_nhds (lt_of_not_ge ht))]
          with s (hs : 1 / 2 < s.val)
        change 2 = K s.val; dsimp [K]; rw [indicator_of_mem hs.le]; norm_num
  refine ⟨K, K, 1, zero_le_one, hK_bv, hK_bv, hK_cad, hK_cad, ?_,
    signedConvFun_vectorMeasureIcc_sub_eq zero_le_one hK_cad hK_bv hK_cad hK_bv
      (by norm_num : (1 : ℝ) ∈ Icc 0 1), by
      dsimp [K]; rw [indicator_of_notMem (by norm_num), indicator_of_mem (by norm_num)]; norm_num⟩
  have hjump := signedConvFun_sub_leftLim (K := K) (T := 1) zero_le_one hK_cad
    (Measure.dirac ((1 : ℝ) / 2)).toSignedMeasure (t := 1 / 2) (by norm_num)
  have hj : (Measure.dirac ((1 : ℝ) / 2)).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac ((1 : ℝ) / 2), 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  rw [congrArg JordanDecomposition.posPart hj, congrArg JordanDecomposition.negPart hj,
    setIntegral_measure_zero _ (by rw [Measure.dirac_apply' _ measurableSet_Ioo]; simp),
    (by simp : (∫ s in Ioo 0 ((1 : ℝ) / 2),
      (K (1 / 2 - s) - Function.leftLim K (1 / 2 - s)) ∂(0 : Measure ℝ)) = 0),
    sub_zero, (by dsimp [K]; rw [indicator_of_notMem (by norm_num)]; norm_num : K 0 = 1),
    Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)] at hjump
  simp only [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff,
    indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, mul_one] at hjump
  rw [hjump]; norm_num

/-- Negative continuity witness: continuity of `signedConvFun K μ` on `[0, T]` fails when `K` is
continuous with `K 0 ≠ 0` and `μ` has an atom in `(0, T]` (`K ≡ 1`, `μ = δ_{1/2}` on `[0, 1]`). -/
theorem exists_not_continuousOn_signedConvFun_of_atom :
    ∃ (K : ℝ → ℝ) (μ : SignedMeasure ℝ) (T : ℝ),
      0 ≤ T ∧ ContinuousOn K (Icc 0 T) ∧ K 0 ≠ 0 ∧ (∃ t ∈ Ioc 0 T, μ {t} ≠ 0) ∧
        ¬ ContinuousOn (signedConvFun K μ) (Icc 0 T) := by
  let μ : SignedMeasure ℝ := (Measure.dirac ((1 : ℝ) / 2)).toSignedMeasure
  have hμ_sing : μ {((1 : ℝ) / 2)} = 1 := by
    change (Measure.dirac ((1 : ℝ) / 2)).toSignedMeasure {((1 : ℝ) / 2)} = 1
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _)]
    simp [measureReal_def]
  refine ⟨fun _ ↦ 1, μ, 1, zero_le_one, continuousOn_const, one_ne_zero,
    ⟨1 / 2, by norm_num, by rw [hμ_sing]; exact one_ne_zero⟩, fun hcont ↦ ?_⟩
  have hjump := signedConvFun_sub_leftLim_of_continuousOn zero_le_one
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1)) μ
    (t := 1 / 2) (by norm_num)
  have : (𝓝[<] ((1 : ℝ) / 2)).NeBot := nhdsWithin_Iio_neBot le_rfl
  rw [leftLim_eq_of_tendsto ((hcont.continuousWithinAt (by norm_num)).mono_left
    (nhdsWithin_le_of_mem <| by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        self_mem_nhdsWithin] with x hx0 hx1
      exact ⟨hx0.le, hx1.le.trans (by norm_num)⟩)), sub_self, hμ_sing] at hjump
  norm_num at hjump

end Witnesses

end MeasureTheory

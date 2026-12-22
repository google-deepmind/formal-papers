module

public import PaperLib.Statistics.Dependence.Quadrant.Basic

import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Hoeffding's Covariance Identity and Lehmann's Uncorrelatedness–Independence Theorem

This module proves Hoeffding's planar Lebesgue integral representation for the covariance of
square-integrable real random variables (`cov[X, Y; μ] = ∫ (F_{X,Y}(x, y) - F_X(x) F_Y(y)) dx dy`)
together with its measure-level specialization on `(ℝ × ℝ, π)`, and deduces Lehmann's theorem
characterizing independence by vanishing covariance under either positive or negative quadrant
dependence.

## Main declarations

* `ProbabilityTheory.integrable_jointCdf_sub_cdf_mul`,
  `ProbabilityTheory.covariance_eq_integral_jointCdf_sub`,
  `ProbabilityTheory.integrable_jointCdf_sub`,
  `ProbabilityTheory.covariance_fst_snd_eq_integral_jointCdf_sub`: Hoeffding's covariance identity.
* `ProbabilityTheory.IsPosQuadrantDepFun.covariance_nonneg`,
  `ProbabilityTheory.IsPosQuadrantDepFun.covariance_eq_zero_iff_indepFun`,
  `ProbabilityTheory.IsNegQuadrantDepFun.covariance_nonpos`,
  `ProbabilityTheory.IsNegQuadrantDepFun.covariance_eq_zero_iff_indepFun`: Lehmann's theorem and
  its negative-dependence dual.
* `ProbabilityTheory.IsPosQuadrantDep.covariance_fst_snd_nonneg`,
  `ProbabilityTheory.IsPosQuadrantDep.covariance_fst_snd_eq_zero_iff`,
  `ProbabilityTheory.IsNegQuadrantDep.covariance_fst_snd_nonpos`,
  `ProbabilityTheory.IsNegQuadrantDep.covariance_fst_snd_eq_zero_iff`: measure-level Lehmann
  criteria on `(ℝ × ℝ, π)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Hoeffding's Covariance Identity -/

section Hoeffding

private def signedRay (a b x : ℝ) : ℝ :=
  (Set.Iic x).indicator (1 : ℝ → ℝ) a - (Set.Iic x).indicator (1 : ℝ → ℝ) b

private lemma signedRay_eq_indicator_Ico_of_le {a b : ℝ} (hab : a ≤ b) :
    signedRay a b = (Set.Ico a b).indicator (1 : ℝ → ℝ) := by
  ext x; rw [signedRay]
  by_cases hax : a ≤ x
  · by_cases hbx : b ≤ x
    · simp [hax, hbx, show x ∉ Set.Ico a b from fun h ↦ h.2.not_ge hbx]
    · simp [hax, hbx, show x ∈ Set.Ico a b from ⟨hax, lt_of_not_ge hbx⟩]
  · simp [hax, show ¬ b ≤ x from fun h ↦ hax (hab.trans h),
      show x ∉ Set.Ico a b from fun h ↦ hax h.1]

private lemma signedRay_swap (a b : ℝ) : signedRay a b = -signedRay b a := by
  ext x; simp [signedRay]

private lemma integrable_indicator_Ico_one (a b : ℝ) :
    Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) volume := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private lemma integral_indicator_Ico_one_of_le {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Set.Ico a b).indicator (1 : ℝ → ℝ) x = b - a := by
  rw [integral_indicator_one measurableSet_Ico, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integrable_signedRay (a b : ℝ) : Integrable (signedRay a b) volume := by
  rcases le_total a b with hab | hba
  · rw [signedRay_eq_indicator_Ico_of_le hab]; exact integrable_indicator_Ico_one a b
  · rw [signedRay_swap, signedRay_eq_indicator_Ico_of_le hba]
    exact (integrable_indicator_Ico_one b a).neg

private lemma integral_signedRay (a b : ℝ) : ∫ x, signedRay a b x = b - a := by
  rcases le_total a b with hab | hba
  · rw [signedRay_eq_indicator_Ico_of_le hab, integral_indicator_Ico_one_of_le hab]
  · rw [signedRay_swap, Pi.neg_def, integral_neg, signedRay_eq_indicator_Ico_of_le hba,
      integral_indicator_Ico_one_of_le hba]; ring

private lemma abs_indicator_one {α : Type*} (s : Set α) (x : α) :
    |s.indicator (1 : α → ℝ) x| = s.indicator (1 : α → ℝ) x := by
  by_cases hx : x ∈ s <;> simp [hx]

private lemma integral_abs_signedRay (a b : ℝ) : ∫ x, |signedRay a b x| = |b - a| := by
  rcases le_total a b with hab | hba
  · have hfn : (fun x ↦ |signedRay a b x|) = (Set.Ico a b).indicator (1 : ℝ → ℝ) := by
      ext x; rw [signedRay_eq_indicator_Ico_of_le hab, abs_indicator_one]
    rw [hfn, integral_indicator_Ico_one_of_le hab, abs_of_nonneg (sub_nonneg.mpr hab)]
  · have hfn : (fun x ↦ |signedRay a b x|) = (Set.Ico b a).indicator (1 : ℝ → ℝ) := by
      ext x; rw [signedRay_swap, Pi.neg_apply, abs_neg, signedRay_eq_indicator_Ico_of_le hba,
        abs_indicator_one]
    rw [hfn, integral_indicator_Ico_one_of_le hba, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hba)]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}

private lemma memLp_indicator_Iic_comp [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (x : ℝ) :
    MemLp ((Set.Iic x).indicator (1 : ℝ → ℝ) ∘ X) 2 μ := by
  refine MemLp.of_bound
    ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable hX).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  by_cases h : X ω ≤ x <;> simp [h]

private lemma hoeffding_measurable [IsProbabilityMeasure μ] (hXm : Measurable X)
    (hYm : Measurable Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦
        jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2)
      volume ∧
      cov[X, Y; μ] = ∫ p : ℝ × ℝ,
        (jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2) := by
  let Φ : (Ω × Ω) × (ℝ × ℝ) → ℝ := fun q ↦
    signedRay (X q.1.1) (X q.1.2) q.2.1 * signedRay (Y q.1.1) (Y q.1.2) q.2.2
  have hmeas_ray {f g : (Ω × Ω) × (ℝ × ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun q ↦ (Set.Iic (g q)).indicator (1 : ℝ → ℝ) (f q)) := by
    have heq : (fun q ↦ (Set.Iic (g q)).indicator (1 : ℝ → ℝ) (f q)) =
        {q | f q ≤ g q}.indicator (1 : (Ω × Ω) × (ℝ × ℝ) → ℝ) := by
      ext q; by_cases h : f q ≤ g q <;> simp [h]
    rw [heq]; exact measurable_const.indicator (measurableSet_le hf hg)
  have hΦ_meas : Measurable Φ :=
    (((hmeas_ray (hXm.comp (measurable_fst.comp measurable_fst))
          (measurable_fst.comp measurable_snd)).sub
        (hmeas_ray (hXm.comp (measurable_snd.comp measurable_fst))
          (measurable_fst.comp measurable_snd))).mul
      ((hmeas_ray (hYm.comp (measurable_fst.comp measurable_fst))
          (measurable_snd.comp measurable_snd)).sub
        (hmeas_ray (hYm.comp (measurable_snd.comp measurable_fst))
          (measurable_snd.comp measurable_snd))))
  have hslice_int (ω : Ω × Ω) : Integrable (fun p : ℝ × ℝ ↦ Φ (ω, p)) volume :=
    (integrable_signedRay (X ω.1) (X ω.2)).mul_prod (integrable_signedRay (Y ω.1) (Y ω.2))
  have hslice_norm (ω : Ω × Ω) :
      ∫ p : ℝ × ℝ, ‖Φ (ω, p)‖ = ‖(X ω.1 - X ω.2) * (Y ω.1 - Y ω.2)‖ := by
    have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖Φ (ω, p)‖) =
        fun p : ℝ × ℝ ↦ |signedRay (X ω.1) (X ω.2) p.1| * |signedRay (Y ω.1) (Y ω.2) p.2| := by
      ext p; simp [Φ, Real.norm_eq_abs]
    rw [hnorm_eq]
    change ∫ p : ℝ × ℝ, |signedRay (X ω.1) (X ω.2) p.1| * |signedRay (Y ω.1) (Y ω.2) p.2|
        ∂(volume.prod volume) = ‖(X ω.1 - X ω.2) * (Y ω.1 - Y ω.2)‖
    rw [integral_prod_mul (fun x ↦ |signedRay (X ω.1) (X ω.2) x|)
        (fun y ↦ |signedRay (Y ω.1) (Y ω.2) y|),
      integral_abs_signedRay, integral_abs_signedRay, Real.norm_eq_abs, abs_mul,
      abs_sub_comm (X ω.2), abs_sub_comm (Y ω.2)]
  have hΦ_int : Integrable Φ ((μ.prod μ).prod volume) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    refine ⟨.of_forall hslice_int, ?_⟩
    simp_rw [hslice_norm]; exact (integrable_sub_mul_sub_prod hX hY).norm
  have hslice_val (ω : Ω × Ω) :
      ∫ p : ℝ × ℝ, Φ (ω, p) = (X ω.1 - X ω.2) * (Y ω.1 - Y ω.2) := by
    change ∫ p : ℝ × ℝ, signedRay (X ω.1) (X ω.2) p.1 * signedRay (Y ω.1) (Y ω.2) p.2
        ∂(volume.prod volume) = (X ω.1 - X ω.2) * (Y ω.1 - Y ω.2)
    rw [integral_prod_mul (signedRay (X ω.1) (X ω.2)) (signedRay (Y ω.1) (Y ω.2)),
      integral_signedRay, integral_signedRay]; ring
  let D : ℝ × ℝ → ℝ := fun p ↦
    jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2
  have hfiber_val (p : ℝ × ℝ) : ∫ ω : Ω × Ω, Φ (ω, p) ∂(μ.prod μ) = 2 * D p := by
    let IX : Ω → ℝ := (Set.Iic p.1).indicator (1 : ℝ → ℝ) ∘ X
    let IY : Ω → ℝ := (Set.Iic p.2).indicator (1 : ℝ → ℝ) ∘ Y
    change ∫ ω : Ω × Ω, (IX ω.1 - IX ω.2) * (IY ω.1 - IY ω.2) ∂(μ.prod μ) = 2 * D p
    rw [integral_sub_mul_sub_prod_eq_two_mul_covariance
        (memLp_indicator_Iic_comp hXm.aemeasurable p.1)
        (memLp_indicator_Iic_comp hYm.aemeasurable p.2),
      covariance_indicator_Iic hXm.aemeasurable hYm.aemeasurable]
  have h2D_int : Integrable (fun p : ℝ × ℝ ↦ 2 * D p) volume := by
    simpa only [hfiber_val] using hΦ_int.integral_prod_right
  have hD_int : Integrable D volume := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero' ℝ), one_mul] using
      h2D_int.const_mul (2⁻¹ : ℝ)
  refine ⟨hD_int, ?_⟩
  have hiter₁ : ∫ q, Φ q ∂((μ.prod μ).prod volume) = 2 * cov[X, Y; μ] := by
    rw [integral_prod Φ hΦ_int]; simp_rw [hslice_val]
    exact integral_sub_mul_sub_prod_eq_two_mul_covariance hX hY
  have hiter₂ : ∫ q, Φ q ∂((μ.prod μ).prod volume) = 2 * ∫ p, D p := by
    rw [integral_prod_symm Φ hΦ_int]; simp_rw [hfiber_val]; exact integral_const_mul 2 D
  linarith

private lemma hoeffding_pair [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦
        jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2)
      volume ∧
      cov[X, Y; μ] = ∫ p : ℝ × ℝ,
        (jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2) := by
  have hXX' : X =ᵐ[μ] hX.aemeasurable.mk X := hX.aemeasurable.ae_eq_mk
  have hYY' : Y =ᵐ[μ] hY.aemeasurable.mk Y := hY.aemeasurable.ae_eq_mk
  have hprod : (fun ω ↦ (X ω, Y ω)) =ᵐ[μ]
      fun ω ↦ (hX.aemeasurable.mk X ω, hY.aemeasurable.mk Y ω) := by
    filter_upwards [hXX', hYY'] with ω hx hy; rw [hx, hy]
  rw [TauCeti.covariance_congr_ae hXX' hYY', Measure.map_congr hprod,
    Measure.map_congr hXX', Measure.map_congr hYY']
  exact hoeffding_measurable hX.aemeasurable.measurable_mk hY.aemeasurable.measurable_mk
    (hX.ae_eq hXX') (hY.ae_eq hYY')

/-- **Hoeffding's covariance integrability**: for any `X, Y ∈ L²(μ)` on a probability space,
`p ↦ jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2` is
integrable with respect to planar Lebesgue measure `volume`. -/
theorem integrable_jointCdf_sub_cdf_mul [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    Integrable (fun p : ℝ × ℝ ↦
      jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 -
        cdf (μ.map X) p.1 * cdf (μ.map Y) p.2) volume :=
  (hoeffding_pair hX hY).1

/-- **Hoeffding's covariance identity**: for any `X, Y ∈ L²(μ)` on a probability space,
`cov[X, Y; μ]` equals the planar Lebesgue integral of the bivariate CDF surplus
`jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2`. -/
theorem covariance_eq_integral_jointCdf_sub [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = ∫ p : ℝ × ℝ,
      (jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 -
        cdf (μ.map X) p.1 * cdf (μ.map Y) p.2) :=
  (hoeffding_pair hX hY).2

end RandomVariables

/-- Measure-level Hoeffding integrability: if `Prod.fst` and `Prod.snd` belong to `L²(π)` under a
probability measure `π` on `ℝ × ℝ`, then `p ↦ jointCdf π p.1 p.2 - cdf π.fst p.1 * cdf π.snd p.2`
is `volume`-integrable. -/
theorem integrable_jointCdf_sub {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hfst : MemLp Prod.fst 2 π) (hsnd : MemLp Prod.snd 2 π) :
    Integrable (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2 - cdf π.fst p.1 * cdf π.snd p.2) volume := by
  have hint := integrable_jointCdf_sub_cdf_mul hfst hsnd
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rwa [hid, Measure.map_id, ← Measure.fst, ← Measure.snd] at hint

/-- Measure-level Hoeffding covariance identity on `(ℝ × ℝ, π)`. -/
theorem covariance_fst_snd_eq_integral_jointCdf_sub {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hfst : MemLp Prod.fst 2 π) (hsnd : MemLp Prod.snd 2 π) :
    cov[Prod.fst, Prod.snd; π] =
      ∫ p : ℝ × ℝ, (jointCdf π p.1 p.2 - cdf π.fst p.1 * cdf π.snd p.2) := by
  have hcov := covariance_eq_integral_jointCdf_sub hfst hsnd
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rwa [hid, Measure.map_id, ← Measure.fst, ← Measure.snd] at hcov

end Hoeffding

/-! ### 2. Lehmann's Uncorrelatedness–Independence Theorem -/

section Lehmann

private lemma exists_mem_Ioo_prod_of_ae {P : ℝ × ℝ → Prop} (hP : ∀ᵐ p ∂volume, P p)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ p ∈ Set.Ioo a b ×ˢ Set.Ioo c d, P p := by
  by_contra hnone
  push Not at hnone
  have hvol_zero : volume (Set.Ioo a b ×ˢ Set.Ioo c d) = 0 :=
    measure_mono_null (fun p hp ↦ hnone p hp) (ae_iff.mp hP)
  have hvol_pos : 0 < volume (Set.Ioo a b ×ˢ Set.Ioo c d) := by
    change 0 < (volume : Measure ℝ).prod (volume : Measure ℝ) (Set.Ioo a b ×ˢ Set.Ioo c d)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'
  exact hvol_pos.ne' hvol_zero

private def approxQuadSeq {D : ℝ × ℝ → ℝ} (hD : ∀ᵐ p ∂volume, D p = 0) (x₀ y₀ : ℝ) :
    ℕ → {p : ℝ × ℝ // x₀ < p.1 ∧ y₀ < p.2 ∧ D p = 0}
  | 0 =>
    let hex := exists_mem_Ioo_prod_of_ae hD (lt_add_one x₀) (lt_add_one y₀)
    ⟨hex.choose, hex.choose_spec.1.1.1, hex.choose_spec.1.2.1, hex.choose_spec.2⟩
  | n + 1 =>
    let prev := approxQuadSeq hD x₀ y₀ n
    let δ := min (1 / ((n : ℝ) + 1)) (min (prev.val.1 - x₀) (prev.val.2 - y₀))
    have hδ : 0 < δ := lt_min (by positivity)
      (lt_min (sub_pos.mpr prev.property.1) (sub_pos.mpr prev.property.2.1))
    let hex := exists_mem_Ioo_prod_of_ae hD (lt_add_of_pos_right x₀ hδ) (lt_add_of_pos_right y₀ hδ)
    ⟨hex.choose, hex.choose_spec.1.1.1, hex.choose_spec.1.2.1, hex.choose_spec.2⟩

private lemma eq_prod_of_jointCdf_sub_ae_eq_zero {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (h_ae : (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2 - cdf π.fst p.1 * cdf π.snd p.2) =ᵐ[volume] 0) :
    π = π.fst.prod π.snd := by
  refine eq_of_jointCdf_eq fun x₀ y₀ ↦ ?_
  rw [jointCdf_prod]
  let D : ℝ × ℝ → ℝ := fun p ↦ jointCdf π p.1 p.2 - cdf π.fst p.1 * cdf π.snd p.2
  have hD : ∀ᵐ p ∂volume, D p = 0 := h_ae
  let s := approxQuadSeq hD x₀ y₀
  let u : ℕ → ℝ := fun n ↦ (s n).val.1
  let v : ℕ → ℝ := fun n ↦ (s n).val.2
  have hstep (n : ℕ) :
      u (n + 1) < x₀ + min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ∧
      v (n + 1) < y₀ + min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) := by
    let δ := min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))
    have hδ : 0 < δ := lt_min (by positivity)
      (lt_min (sub_pos.mpr (s n).property.1) (sub_pos.mpr (s n).property.2.1))
    let hex := exists_mem_Ioo_prod_of_ae hD (lt_add_of_pos_right x₀ hδ) (lt_add_of_pos_right y₀ hδ)
    exact ⟨hex.choose_spec.1.1.2, hex.choose_spec.1.2.2⟩
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    have h := (hstep n).1
    have hmin : min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ≤ u n - x₀ :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦ by
    have h := (hstep n).2
    have hmin : min (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀)) ≤ v n - y₀ :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hlim_aux (z : ℝ) : Tendsto (fun n : ℕ ↦ z + 1 / ((n : ℝ) + 1)) atTop (𝓝 z) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_lim : Tendsto u atTop (𝓝 x₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := x₀)) (hlim_aux x₀)
      (fun n ↦ (s (n + 1)).property.1.le) fun n ↦ ?_
    linarith [(hstep n).1, min_le_left (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))]
  have hv_lim : Tendsto v atTop (𝓝 y₀) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y₀)) (hlim_aux y₀)
      (fun n ↦ (s (n + 1)).property.2.1.le) fun n ↦ ?_
    linarith [(hstep n).2, min_le_left (1 / ((n : ℝ) + 1)) (min (u n - x₀) (v n - y₀))]
  have hlhs : Tendsto (fun n ↦ jointCdf π (u n) (v n)) atTop (𝓝 (jointCdf π x₀ y₀)) :=
    tendsto_jointCdf_of_antitone π hu_anti hv_anti hu_lim hv_lim
  have hu_within : Tendsto u atTop (𝓝[≥] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, .of_forall fun n ↦ (s n).property.1.le⟩
  have hv_within : Tendsto v atTop (𝓝[≥] y₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv_lim, .of_forall fun n ↦ (s n).property.2.1.le⟩
  have hrhs : Tendsto (fun n ↦ cdf π.fst (u n) * cdf π.snd (v n)) atTop
      (𝓝 (cdf π.fst x₀ * cdf π.snd y₀)) :=
    (((cdf π.fst).right_continuous x₀).tendsto.comp hu_within).mul
      (((cdf π.snd).right_continuous y₀).tendsto.comp hv_within)
  have heq_seq : (fun n ↦ jointCdf π (u n) (v n)) = fun n ↦ cdf π.fst (u n) * cdf π.snd (v n) :=
    funext fun n ↦ sub_eq_zero.mp (s n).property.2.2
  rw [heq_seq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}

private lemma fst_map_prodMk' (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := by
  rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hX.prodMk hY)]
  rfl

private lemma snd_map_prodMk' (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    (μ.map fun ω ↦ (X ω, Y ω)).snd = μ.map Y := by
  rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hX.prodMk hY)]
  rfl

private lemma indepFun_of_jointCdf_sub_ae_eq_zero [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (h_ae : (fun p : ℝ × ℝ ↦
      jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 -
        cdf (μ.map X) p.1 * cdf (μ.map Y) p.2) =ᵐ[volume] 0) :
    X ⟂ᵢ[μ] Y := by
  have hπ_fst : (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := fst_map_prodMk' hX hY
  have hπ_snd : (μ.map fun ω ↦ (X ω, Y ω)).snd = μ.map Y := snd_map_prodMk' hX hY
  rw [← hπ_fst, ← hπ_snd] at h_ae
  have hπ_eq := eq_prod_of_jointCdf_sub_ae_eq_zero h_ae
  rw [hπ_fst, hπ_snd] at hπ_eq
  exact (indepFun_iff_map_prod_eq_prod_map_map hX hY).mpr hπ_eq

/-- Positively quadrant dependent random variables in `L²(μ)` on a probability space have
nonnegative covariance. -/
theorem IsPosQuadrantDepFun.covariance_nonneg [IsProbabilityMeasure μ]
    (hPQD : IsPosQuadrantDepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    0 ≤ cov[X, Y; μ] := by
  have hmap := (isPosQuadrantDepFun_iff_map hX.aemeasurable hY.aemeasurable).mp hPQD
  rw [covariance_eq_integral_jointCdf_sub hX hY]
  refine integral_nonneg fun p ↦ ?_
  have hp := (isPosQuadrantDep_iff.mp hmap) p.1 p.2
  rw [fst_map_prodMk' hX.aemeasurable hY.aemeasurable,
    snd_map_prodMk' hX.aemeasurable hY.aemeasurable] at hp
  exact sub_nonneg.mpr hp

/-- **Lehmann's uncorrelatedness–independence theorem**: for positively quadrant dependent random
variables `X, Y ∈ L²(μ)` on a probability space, `cov[X, Y; μ] = 0` holds if and only if
`X ⟂ᵢ[μ] Y`. -/
theorem IsPosQuadrantDepFun.covariance_eq_zero_iff_indepFun [IsProbabilityMeasure μ]
    (hPQD : IsPosQuadrantDepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = 0 ↔ X ⟂ᵢ[μ] Y := by
  refine ⟨fun hcov ↦ ?_, fun hind ↦ hind.covariance_eq_zero hX hY⟩
  have hmap := (isPosQuadrantDepFun_iff_map hX.aemeasurable hY.aemeasurable).mp hPQD
  let D : ℝ × ℝ → ℝ := fun p ↦
    jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2
  have hD_nonneg : 0 ≤ D := fun p ↦ by
    have hp := (isPosQuadrantDep_iff.mp hmap) p.1 p.2
    rw [fst_map_prodMk' hX.aemeasurable hY.aemeasurable,
      snd_map_prodMk' hX.aemeasurable hY.aemeasurable] at hp
    exact sub_nonneg.mpr hp
  have hD_zero : ∫ p, D p = 0 := (covariance_eq_integral_jointCdf_sub hX hY).symm.trans hcov
  exact indepFun_of_jointCdf_sub_ae_eq_zero hX.aemeasurable hY.aemeasurable
    ((integral_eq_zero_iff_of_nonneg hD_nonneg (integrable_jointCdf_sub_cdf_mul hX hY)).mp hD_zero)

/-- Negatively quadrant dependent random variables in `L²(μ)` on a probability space have
nonpositive covariance. -/
theorem IsNegQuadrantDepFun.covariance_nonpos [IsProbabilityMeasure μ]
    (hNQD : IsNegQuadrantDepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ≤ 0 := by
  have hmap := (isNegQuadrantDepFun_iff_map hX.aemeasurable hY.aemeasurable).mp hNQD
  rw [covariance_eq_integral_jointCdf_sub hX hY]
  refine integral_nonpos fun p ↦ ?_
  have hp := (isNegQuadrantDep_iff.mp hmap) p.1 p.2
  rw [fst_map_prodMk' hX.aemeasurable hY.aemeasurable,
    snd_map_prodMk' hX.aemeasurable hY.aemeasurable] at hp
  exact sub_nonpos.mpr hp

/-- **Dual Lehmann theorem under NQD**: for negatively quadrant dependent random variables
`X, Y ∈ L²(μ)` on a probability space, `cov[X, Y; μ] = 0` holds if and only if `X ⟂ᵢ[μ] Y`. -/
theorem IsNegQuadrantDepFun.covariance_eq_zero_iff_indepFun [IsProbabilityMeasure μ]
    (hNQD : IsNegQuadrantDepFun X Y μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = 0 ↔ X ⟂ᵢ[μ] Y := by
  refine ⟨fun hcov ↦ ?_, fun hind ↦ hind.covariance_eq_zero hX hY⟩
  have hmap := (isNegQuadrantDepFun_iff_map hX.aemeasurable hY.aemeasurable).mp hNQD
  let D : ℝ × ℝ → ℝ := fun p ↦
    jointCdf (μ.map fun ω ↦ (X ω, Y ω)) p.1 p.2 - cdf (μ.map X) p.1 * cdf (μ.map Y) p.2
  have hnegD_nonneg : 0 ≤ -D := fun p ↦ by
    have hp := (isNegQuadrantDep_iff.mp hmap) p.1 p.2
    rw [fst_map_prodMk' hX.aemeasurable hY.aemeasurable,
      snd_map_prodMk' hX.aemeasurable hY.aemeasurable] at hp
    exact neg_nonneg.mpr (sub_nonpos.mpr hp)
  have hnegD_zero : ∫ p, (-D) p = 0 := by
    rw [Pi.neg_def, integral_neg, ← covariance_eq_integral_jointCdf_sub hX hY, hcov, neg_zero]
  have hnegD_ae := (integral_eq_zero_iff_of_nonneg hnegD_nonneg
    (integrable_jointCdf_sub_cdf_mul hX hY).neg).mp hnegD_zero
  exact indepFun_of_jointCdf_sub_ae_eq_zero hX.aemeasurable hY.aemeasurable
    (hnegD_ae.mono fun _ hp ↦ neg_eq_zero.mp hp)

end RandomVariables

/-- Measure-level covariance nonnegativity under `ProbabilityTheory.IsPosQuadrantDep`. -/
theorem IsPosQuadrantDep.covariance_fst_snd_nonneg {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hPQD : IsPosQuadrantDep π) (hfst : MemLp Prod.fst 2 π) (hsnd : MemLp Prod.snd 2 π) :
    0 ≤ cov[Prod.fst, Prod.snd; π] :=
  (isPosQuadrantDep_iff_fst_snd.mp hPQD).covariance_nonneg hfst hsnd

/-- Measure-level Lehmann criterion: under `ProbabilityTheory.IsPosQuadrantDep`, zero coordinate
covariance is equivalent to `π = π.fst.prod π.snd`. -/
theorem IsPosQuadrantDep.covariance_fst_snd_eq_zero_iff {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (hPQD : IsPosQuadrantDep π) (hfst : MemLp Prod.fst 2 π)
    (hsnd : MemLp Prod.snd 2 π) :
    cov[Prod.fst, Prod.snd; π] = 0 ↔ π = π.fst.prod π.snd := by
  rw [(isPosQuadrantDep_iff_fst_snd.mp hPQD).covariance_eq_zero_iff_indepFun hfst hsnd,
    indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id, ← Measure.fst, ← Measure.snd]

/-- Measure-level covariance nonpositivity under `ProbabilityTheory.IsNegQuadrantDep`. -/
theorem IsNegQuadrantDep.covariance_fst_snd_nonpos {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hNQD : IsNegQuadrantDep π) (hfst : MemLp Prod.fst 2 π) (hsnd : MemLp Prod.snd 2 π) :
    cov[Prod.fst, Prod.snd; π] ≤ 0 :=
  (isNegQuadrantDep_iff_fst_snd.mp hNQD).covariance_nonpos hfst hsnd

/-- Measure-level dual Lehmann criterion: under `ProbabilityTheory.IsNegQuadrantDep`, zero
coordinate covariance is equivalent to `π = π.fst.prod π.snd`. -/
theorem IsNegQuadrantDep.covariance_fst_snd_eq_zero_iff {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] (hNQD : IsNegQuadrantDep π) (hfst : MemLp Prod.fst 2 π)
    (hsnd : MemLp Prod.snd 2 π) :
    cov[Prod.fst, Prod.snd; π] = 0 ↔ π = π.fst.prod π.snd := by
  rw [(isNegQuadrantDep_iff_fst_snd.mp hNQD).covariance_eq_zero_iff_indepFun hfst hsnd,
    indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun z : ℝ × ℝ ↦ (z.1, z.2)) = id := rfl
  rw [hid, Measure.map_id, ← Measure.fst, ← Measure.snd]

end Lehmann

end ProbabilityTheory

end

end

module

public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Kernel Total-Variation Contraction, Product-Kernel Identities, and Dobrushin Resampling

This module develops total-variation bounds and exact identities for Markov transition kernels,
composition products `μ ⊗ₘ κ`, coupled pushforwards, and Dobrushin's optimal single-step
resampling kernel on general measurable spaces (with
`[MeasurableSpace.CountableOrCountablyGenerated α β]` for rowwise Radon–Nikodym kernel
total-variation measurability and right composition-product integration, and `[MeasurableEq α]`
for diagonal disagreement bounds).

## Main declarations

* `ProbabilityTheory.probTvDist_fst_le`, `ProbabilityTheory.probTvDist_snd_le`: marginal
  data-processing inequalities on `α × β`.
* `ProbabilityTheory.probTvDist_comp_kernel_le`: Markov-kernel contraction for equal-mass finite
  measures.
* `ProbabilityTheory.probTvDist_compProd_left`: invariance of `probTvDist (μ ⊗ₘ κ) (ν ⊗ₘ κ)`
  when varying the base measure on the left of a Markov kernel.
* `ProbabilityTheory.measurable_probTvDist_kernel`,
  `ProbabilityTheory.aestronglyMeasurable_probTvDist_kernel`,
  `ProbabilityTheory.probTvDist_compProd_right`: measurability of rowwise total-variation
  distance and exact integral representation `probTvDist (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫ w,
  probTvDist (κ w) (η w) ∂μ`.
* `ProbabilityTheory.probTvDist_map_le_measureReal_ne`,
  `ProbabilityTheory.probTvDist_map_pair_le_measureReal_ne`: coupling disagreement bounds for
  pushforwards and paired random variables `(U, L)` and `(W, L)` without `[MeasurableEq]`.
* `ProbabilityTheory.dobrushinResampleKernel`,
  `ProbabilityTheory.dobrushinResampleKernel_apply`,
  `ProbabilityTheory.dobrushinResampleKernel_apply'`,
  `ProbabilityTheory.isMarkovKernel_dobrushinResampleKernel`,
  `ProbabilityTheory.instIsMarkovKernelDobrushinResampleKernel`,
  `ProbabilityTheory.comp_dobrushinResampleKernel`,
  `ProbabilityTheory.dobrushinResampleKernel_ne_le`: explicit construction of Dobrushin's optimal
  resampling Markov kernel pushing `μ` to `ν` with off-diagonal coupling probability bounded by
  `probTvDist μ ν`.

## References

* Yassine Hamdi, Deniz Gündüz, *The Rate-Distortion-Perception Trade-off with Side Information*,
  arXiv:2305.13116 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Marginal Data Processing, Kernel Contraction, and Left Product Invariance -/

section MarginalsAndCompProdLeft

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Marginal projection onto the first coordinate does not increase `probTvDist`. -/
theorem probTvDist_fst_le {μ ν : Measure (α × β)} :
    probTvDist μ.fst ν.fst ≤ probTvDist μ ν :=
  probTvDist_map_le measurable_fst μ ν

/-- Marginal projection onto the second coordinate does not increase `probTvDist`. -/
theorem probTvDist_snd_le {μ ν : Measure (α × β)} :
    probTvDist μ.snd ν.snd ≤ probTvDist μ ν :=
  probTvDist_map_le measurable_snd μ ν

/-- **Markov-kernel total-variation contraction**: pushing forward two finite measures of equal
total mass `μ Set.univ = ν Set.univ` along a Markov kernel `κ` does not increase `probTvDist`. -/
theorem probTvDist_comp_kernel_le (κ : Kernel α β) [IsMarkovKernel κ] {μ ν : Measure α}
    [IsFiniteMeasure μ] (h : μ univ = ν univ) :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_comp_le κ h) (by norm_num)

/-- **Left composition-product invariance**: for finite measures `μ, ν` of equal total mass and a
Markov kernel `κ`, `probTvDist (μ ⊗ₘ κ) (ν ⊗ₘ κ) = probTvDist μ ν`. -/
theorem probTvDist_compProd_left (μ ν : Measure α) [IsFiniteMeasure μ] (h : μ univ = ν univ)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    probTvDist (μ ⊗ₘ κ) (ν ⊗ₘ κ) = probTvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  refine le_antisymm ?_ ?_
  · rw [Measure.compProd_eq_comp_prod μ κ, Measure.compProd_eq_comp_prod ν κ]
    exact probTvDist_comp_kernel_le (Kernel.id ×ₖ κ) h
  · calc
      probTvDist μ ν = probTvDist (μ ⊗ₘ κ).fst (ν ⊗ₘ κ).fst := by
        rw [Measure.fst_compProd μ κ, Measure.fst_compProd ν κ]
      _ ≤ probTvDist (μ ⊗ₘ κ) (ν ⊗ₘ κ) := probTvDist_fst_le

end MarginalsAndCompProdLeft

/-! ### Rowwise Measurability and Right Composition-Product Identity -/

section CompProdRight

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private def midpointKernel (κ η : Kernel α β) : Kernel α β where
  toFun w := (2⁻¹ : ℝ≥0∞) • κ w + (2⁻¹ : ℝ≥0∞) • η w
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact ((κ.measurable_coe hs).const_mul _).add ((η.measurable_coe hs).const_mul _)

private lemma midpointKernel_apply (κ η : Kernel α β) (w : α) :
    midpointKernel κ η w = (2⁻¹ : ℝ≥0∞) • κ w + (2⁻¹ : ℝ≥0∞) • η w := rfl

private lemma isMarkovKernel_midpointKernel (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsMarkovKernel (midpointKernel κ η) :=
  ⟨fun w ↦ ⟨by
    simp only [midpointKernel_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.inv_two_add_inv_two]⟩⟩

private lemma absolutelyContinuous_midpointKernel_left (κ η : Kernel α β) (w : α) :
    κ w ≪ midpointKernel κ η w := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  simp only [midpointKernel_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero] at hs
  rcases hs.1 with h2 | hκ
  · exfalso
    exact absurd h2 (by norm_num)
  · exact hκ

private lemma absolutelyContinuous_midpointKernel_right (κ η : Kernel α β) (w : α) :
    η w ≪ midpointKernel κ η w := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  simp only [midpointKernel_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero] at hs
  rcases hs.2 with h2 | hη
  · exfalso
    exact absurd h2 (by norm_num)
  · exact hη

private lemma probTvDist_withDensity_eq_half_integral_abs_sub_of_eq {E : Type*}
    [MeasurableSpace E] (ρ : Measure E) {f g : E → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f ρ) (hg_int : Integrable g ρ)
    (hfg : ∫ x, f x ∂ρ = ∫ x, g x ∂ρ) :
    probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ρ := by
  have hposPart : ∀ {u v : E → ℝ}, Measurable u → Measurable v → (∀ x, 0 ≤ u x) →
      (∀ x, 0 ≤ v x) → Integrable u ρ → Integrable v ρ → (∫ x, u x ∂ρ = ∫ x, v x ∂ρ) →
      probTvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (u x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (v x)) = ∫ x, max (u x - v x) 0 ∂ρ := by
    intro u v hu_meas hv_meas hu_nn hv_nn hu_int hv_int huv
    have hu_l : ∫⁻ x, ENNReal.ofReal (u x) ∂ρ = ENNReal.ofReal (∫ x, u x ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall hu_nn)).symm
    have hv_l : ∫⁻ x, ENNReal.ofReal (v x) ∂ρ = ENNReal.ofReal (∫ x, v x ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hv_int (Eventually.of_forall hv_nn)).symm
    have heq_l : ∫⁻ x, ENNReal.ofReal (u x) ∂ρ = ∫⁻ x, ENNReal.ofReal (v x) ∂ρ := by
      rw [hu_l, hv_l, huv]
    have hfin_l : ∫⁻ x, ENNReal.ofReal (u x) ∂ρ ≠ ∞ := by
      rw [hu_l]; exact ENNReal.ofReal_ne_top
    rw [probTvDist_withDensity_eq_lintegral_sub_of_eq ρ hu_meas.ennreal_ofReal
      hv_meas.ennreal_ofReal heq_l hfin_l]
    have hpw : (fun x ↦ ENNReal.ofReal (u x) - ENNReal.ofReal (v x)) =
        fun x ↦ ENNReal.ofReal (max (u x - v x) 0) := by
      ext x
      rw [← ENNReal.ofReal_sub _ (hv_nn x)]
      rcases le_total (u x - v x) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    have hpos_int : Integrable (fun x ↦ max (u x - v x) 0) ρ :=
      (hu_int.sub hv_int).sup (integrable_zero _ _ _)
    have hli : ∫⁻ x, ENNReal.ofReal (max (u x - v x) 0) ∂ρ =
        ENNReal.ofReal (∫ x, max (u x - v x) 0 ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hpos_int
        (Eventually.of_forall fun x ↦ le_max_right (u x - v x) (0 : ℝ))).symm
    rw [hpw, hli, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ le_max_right (u x - v x) (0 : ℝ))]
  have h1 := hposPart hf_meas hg_meas hf_nn hg_nn hf_int hg_int hfg
  have h2 := hposPart hg_meas hf_meas hg_nn hf_nn hg_int hf_int hfg.symm
  rw [probTvDist_comm] at h2
  have hi1 : Integrable (fun x ↦ max (f x - g x) 0) ρ :=
    (hf_int.sub hg_int).sup (integrable_zero _ _ _)
  have hi2 : Integrable (fun x ↦ max (g x - f x) 0) ρ :=
    (hg_int.sub hf_int).sup (integrable_zero _ _ _)
  have hadd : ∫ x, max (f x - g x) 0 ∂ρ + ∫ x, max (g x - f x) 0 ∂ρ = ∫ x, |f x - g x| ∂ρ := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
        abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
        abs_of_nonneg (sub_nonneg.mpr h)]
  linarith

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Measurability of rowwise kernel total-variation distance**: for Markov kernels `κ` and `η`,
the function `w ↦ probTvDist (κ w) (η w)` is measurable on `α`. -/
theorem measurable_probTvDist_kernel (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable fun w ↦ probTvDist (κ w) (η w) := by
  let ξ := midpointKernel κ η
  have hξ_markov : IsMarkovKernel ξ := isMarkovKernel_midpointKernel κ η
  have hfn : (fun w ↦ probTvDist (κ w) (η w)) =
      fun w ↦ (∫⁻ y, (κ.rnDeriv ξ w y - η.rnDeriv ξ w y) ∂(ξ w)).toReal := by
    ext w
    have hκξ : κ w ≪ ξ w := absolutelyContinuous_midpointKernel_left κ η w
    have hηξ : η w ≪ ξ w := absolutelyContinuous_midpointKernel_right κ η w
    have hκ_eq : (ξ w).withDensity (κ.rnDeriv ξ w) = κ w := by
      rw [← Kernel.withDensity_apply ξ (Kernel.measurable_rnDeriv κ ξ) w,
        Kernel.withDensity_rnDeriv_eq hκξ]
    have hη_eq : (ξ w).withDensity (η.rnDeriv ξ w) = η w := by
      rw [← Kernel.withDensity_apply ξ (Kernel.measurable_rnDeriv η ξ) w,
        Kernel.withDensity_rnDeriv_eq hηξ]
    have hκ_one : ∫⁻ y, κ.rnDeriv ξ w y ∂(ξ w) = 1 := by
      rw [Kernel.lintegral_rnDeriv hκξ, measure_univ]
    have hη_one : ∫⁻ y, η.rnDeriv ξ w y ∂(ξ w) = 1 := by
      rw [Kernel.lintegral_rnDeriv hηξ, measure_univ]
    rw [← hκ_eq, ← hη_eq]
    exact probTvDist_withDensity_eq_lintegral_sub (ξ w)
      (Kernel.measurable_rnDeriv_right κ ξ w) (Kernel.measurable_rnDeriv_right η ξ w)
      hκ_one hη_one
  rw [hfn]
  have hmeas_sub : Measurable fun p : α × β ↦ κ.rnDeriv ξ p.1 p.2 - η.rnDeriv ξ p.1 p.2 :=
    (Kernel.measurable_rnDeriv κ ξ).sub (Kernel.measurable_rnDeriv η ξ)
  exact (Measurable.lintegral_kernel_prod_right' hmeas_sub).ennreal_toReal

/-- **A.e. strong measurability of rowwise kernel total-variation distance**: for Markov
kernels `κ` and `η` and any measure `μ` on `α`, `w ↦ probTvDist (κ w) (η w)` is
`AEStronglyMeasurable` with respect to `μ`. -/
theorem aestronglyMeasurable_probTvDist_kernel (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] (μ : Measure α) :
    AEStronglyMeasurable (fun w ↦ probTvDist (κ w) (η w)) μ :=
  (measurable_probTvDist_kernel κ η).aestronglyMeasurable

/-- **Right composition-product total-variation identity**: for a finite measure `μ` and Markov
kernels `κ, η : Kernel α β`,
`probTvDist (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫ w, probTvDist (κ w) (η w) ∂μ`. -/
theorem probTvDist_compProd_right (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    probTvDist (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫ w, probTvDist (κ w) (η w) ∂μ := by
  let ξ := midpointKernel κ η
  have hξ_markov : IsMarkovKernel ξ := isMarkovKernel_midpointKernel κ η
  have hκξ : ∀ w, κ w ≪ ξ w := absolutelyContinuous_midpointKernel_left κ η
  have hηξ : ∀ w, η w ≪ ξ w := absolutelyContinuous_midpointKernel_right κ η
  have hμκξ : μ ⊗ₘ κ ≪ μ ⊗ₘ ξ :=
    Measure.AbsolutelyContinuous.compProd_right (Eventually.of_forall hκξ)
  have hμηξ : μ ⊗ₘ η ≪ μ ⊗ₘ ξ :=
    Measure.AbsolutelyContinuous.compProd_right (Eventually.of_forall hηξ)
  let f : α × β → ℝ≥0∞ := fun p ↦ κ.rnDeriv ξ p.1 p.2
  let g : α × β → ℝ≥0∞ := fun p ↦ η.rnDeriv ξ p.1 p.2
  let fr : α × β → ℝ := fun p ↦ (f p).toReal
  let gr : α × β → ℝ := fun p ↦ (g p).toReal
  have hf_meas : Measurable f := Kernel.measurable_rnDeriv κ ξ
  have hg_meas : Measurable g := Kernel.measurable_rnDeriv η ξ
  have hfr_meas : Measurable fr := hf_meas.ennreal_toReal
  have hgr_meas : Measurable gr := hg_meas.ennreal_toReal
  have hfr_nn : ∀ p, 0 ≤ fr p := fun _ ↦ ENNReal.toReal_nonneg
  have hgr_nn : ∀ p, 0 ≤ gr p := fun _ ↦ ENNReal.toReal_nonneg
  have hf_ae : (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ ξ) =ᵐ[μ ⊗ₘ ξ] f := rnDeriv_measure_compProd_right μ κ ξ
  have hg_ae : (μ ⊗ₘ η).rnDeriv (μ ⊗ₘ ξ) =ᵐ[μ ⊗ₘ ξ] g := rnDeriv_measure_compProd_right μ η ξ
  have hf_lt : ∀ᵐ p ∂(μ ⊗ₘ ξ), f p ≠ ∞ := by
    filter_upwards [Measure.rnDeriv_lt_top (μ ⊗ₘ κ) (μ ⊗ₘ ξ), hf_ae] with p hp hfp
    rw [← hfp]
    exact hp.ne
  have hg_lt : ∀ᵐ p ∂(μ ⊗ₘ ξ), g p ≠ ∞ := by
    filter_upwards [Measure.rnDeriv_lt_top (μ ⊗ₘ η) (μ ⊗ₘ ξ), hg_ae] with p hp hgp
    rw [← hgp]
    exact hp.ne
  have hμκ_eq : μ ⊗ₘ κ = (μ ⊗ₘ ξ).withDensity fun p ↦ ENNReal.ofReal (fr p) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hμκξ]
    refine withDensity_congr_ae ?_
    filter_upwards [hf_ae, hf_lt] with p hfp hflt
    dsimp only [fr]
    rw [hfp, ENNReal.ofReal_toReal hflt]
  have hμη_eq : μ ⊗ₘ η = (μ ⊗ₘ ξ).withDensity fun p ↦ ENNReal.ofReal (gr p) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hμηξ]
    refine withDensity_congr_ae ?_
    filter_upwards [hg_ae, hg_lt] with p hgp hglt
    dsimp only [gr]
    rw [hgp, ENNReal.ofReal_toReal hglt]
  have hfr_lint : ∫⁻ p, ENNReal.ofReal (fr p) ∂(μ ⊗ₘ ξ) = (μ ⊗ₘ κ) univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hμκ_eq]
  have hgr_lint : ∫⁻ p, ENNReal.ofReal (gr p) ∂(μ ⊗ₘ ξ) = (μ ⊗ₘ η) univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hμη_eq]
  have hfr_int : Integrable fr (μ ⊗ₘ ξ) := by
    refine ⟨hfr_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun p ↦ ‖fr p‖ₑ) = fun p ↦ ENNReal.ofReal (fr p) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hfr_nn p)]
    rw [hnorm, hfr_lint]
    exact measure_lt_top (μ ⊗ₘ κ) univ
  have hgr_int : Integrable gr (μ ⊗ₘ ξ) := by
    refine ⟨hgr_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun p ↦ ‖gr p‖ₑ) = fun p ↦ ENNReal.ofReal (gr p) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgr_nn p)]
    rw [hnorm, hgr_lint]
    exact measure_lt_top (μ ⊗ₘ η) univ
  have hfg_int_eq : ∫ p, fr p ∂(μ ⊗ₘ ξ) = ∫ p, gr p ∂(μ ⊗ₘ ξ) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hfr_int (Eventually.of_forall hfr_nn)
    have h2 := ofReal_integral_eq_lintegral_ofReal hgr_int (Eventually.of_forall hgr_nn)
    have h_univ : (μ ⊗ₘ κ) univ = (μ ⊗ₘ η) univ := by
      rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ]
    have heq : ENNReal.ofReal (∫ p, fr p ∂(μ ⊗ₘ ξ)) =
        ENNReal.ofReal (∫ p, gr p ∂(μ ⊗ₘ ξ)) := by
      rw [h1, h2, hfr_lint, hgr_lint, h_univ]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hfr_nn) (integral_nonneg hgr_nn)).mp heq
  have hrow : ∀ w : α, (1 / 2 : ℝ) * ∫ y, |fr (w, y) - gr (w, y)| ∂(ξ w) =
      probTvDist (κ w) (η w) := by
    intro w
    have hfw_meas : Measurable fun y ↦ fr (w, y) :=
      (Kernel.measurable_rnDeriv_right κ ξ w).ennreal_toReal
    have hgw_meas : Measurable fun y ↦ gr (w, y) :=
      (Kernel.measurable_rnDeriv_right η ξ w).ennreal_toReal
    have hκw_eq : κ w = (ξ w).withDensity fun y ↦ ENNReal.ofReal (fr (w, y)) := by
      rw [← Kernel.withDensity_rnDeriv_eq (hκξ w),
        Kernel.withDensity_apply ξ (Kernel.measurable_rnDeriv κ ξ) w]
      refine withDensity_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_ne_top κ ξ] with y hy
      exact (ENNReal.ofReal_toReal hy).symm
    have hηw_eq : η w = (ξ w).withDensity fun y ↦ ENNReal.ofReal (gr (w, y)) := by
      rw [← Kernel.withDensity_rnDeriv_eq (hηξ w),
        Kernel.withDensity_apply ξ (Kernel.measurable_rnDeriv η ξ) w]
      refine withDensity_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_ne_top η ξ] with y hy
      exact (ENNReal.ofReal_toReal hy).symm
    have hfw_lint : ∫⁻ y, ENNReal.ofReal (fr (w, y)) ∂(ξ w) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hκw_eq, measure_univ]
    have hgw_lint : ∫⁻ y, ENNReal.ofReal (gr (w, y)) ∂(ξ w) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hηw_eq, measure_univ]
    have hfw_int : Integrable (fun y ↦ fr (w, y)) (ξ w) := by
      refine ⟨hfw_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : (fun y ↦ ‖fr (w, y)‖ₑ) = fun y ↦ ENNReal.ofReal (fr (w, y)) := by
        ext y
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hfr_nn (w, y))]
      rw [hnorm, hfw_lint]
      exact ENNReal.one_lt_top
    have hgw_int : Integrable (fun y ↦ gr (w, y)) (ξ w) := by
      refine ⟨hgw_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : (fun y ↦ ‖gr (w, y)‖ₑ) = fun y ↦ ENNReal.ofReal (gr (w, y)) := by
        ext y
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hgr_nn (w, y))]
      rw [hnorm, hgw_lint]
      exact ENNReal.one_lt_top
    have hfw_one : ∫ y, fr (w, y) ∂(ξ w) = 1 := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hfw_int
        (Eventually.of_forall fun y ↦ hfr_nn (w, y))
      rw [hfw_lint, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ hfr_nn (w, y))
        zero_le_one).mp h1
    have hgw_one : ∫ y, gr (w, y) ∂(ξ w) = 1 := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hgw_int
        (Eventually.of_forall fun y ↦ hgr_nn (w, y))
      rw [hgw_lint, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ hgr_nn (w, y))
        zero_le_one).mp h1
    calc
      (1 / 2 : ℝ) * ∫ y, |fr (w, y) - gr (w, y)| ∂(ξ w)
          = probTvDist ((ξ w).withDensity fun y ↦ ENNReal.ofReal (fr (w, y)))
              ((ξ w).withDensity fun y ↦ ENNReal.ofReal (gr (w, y))) :=
            (probTvDist_withDensity_eq_half_integral_abs_sub (ξ w) hfw_meas hgw_meas
              (fun y ↦ hfr_nn (w, y)) (fun y ↦ hgr_nn (w, y)) hfw_int hgw_int
              hfw_one hgw_one).symm
      _ = probTvDist (κ w) (η w) := by rw [← hκw_eq, ← hηw_eq]
  have hdiff_int : Integrable (fun p ↦ |fr p - gr p|) (μ ⊗ₘ ξ) := (hfr_int.sub hgr_int).abs
  calc
    probTvDist (μ ⊗ₘ κ) (μ ⊗ₘ η)
        = probTvDist ((μ ⊗ₘ ξ).withDensity fun p ↦ ENNReal.ofReal (fr p))
            ((μ ⊗ₘ ξ).withDensity fun p ↦ ENNReal.ofReal (gr p)) := by
          rw [← hμκ_eq, ← hμη_eq]
    _ = (1 / 2 : ℝ) * ∫ p, |fr p - gr p| ∂(μ ⊗ₘ ξ) :=
        probTvDist_withDensity_eq_half_integral_abs_sub_of_eq (μ ⊗ₘ ξ) hfr_meas hgr_meas
          hfr_nn hgr_nn hfr_int hgr_int hfg_int_eq
    _ = (1 / 2 : ℝ) * ∫ w, ∫ y, |fr (w, y) - gr (w, y)| ∂(ξ w) ∂μ := by
        rw [Measure.integral_compProd hdiff_int]
    _ = ∫ w, (1 / 2 : ℝ) * ∫ y, |fr (w, y) - gr (w, y)| ∂(ξ w) ∂μ :=
        (integral_const_mul (1 / 2 : ℝ) _).symm
    _ = ∫ w, probTvDist (κ w) (η w) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun w ↦ hrow w)

end CountableOrCountablyGenerated

end CompProdRight

/-! ### Random-Variable Coupling Bounds -/

section PairCoupling

variable {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]

/-- **Coupling total-variation inequality**: pushing a finite measure `P` forward along measurable
maps `f, g : Ω → α` yields normalized total-variation distance at most `P.real {ω | f ω ≠ g ω}`,
without requiring `[MeasurableEq α]`. -/
theorem probTvDist_map_le_measureReal_ne {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → α} (hf : Measurable f) (hg : Measurable g) :
    probTvDist (P.map f) (P.map g) ≤ P.real {ω | f ω ≠ g ω} := by
  have huniv : (P.map f) univ = (P.map g) univ := by
    rw [Measure.map_apply hf .univ, Measure.map_apply hg .univ, preimage_univ, preimage_univ]
  have hetv : etvDist (P.map f) (P.map g) ≤ 2 * P {ω | f ω ≠ g ω} := by
    rw [etvDist_le_two_mul_iff huniv]
    intro E hE
    rw [Measure.map_apply hf hE, Measure.map_apply hg hE]
    have hsub : f ⁻¹' E ⊆ g ⁻¹' E ∪ {ω | f ω ≠ g ω} := by
      intro ω hω
      by_cases hfg : f ω = g ω
      · left
        change g ω ∈ E
        rwa [← hfg]
      · exact Or.inr hfg
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P _)) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def] at hreal
  have hfin1 : IsFiniteMeasure (P.map f) := Measure.isFiniteMeasure_map P f
  have hfin2 : IsFiniteMeasure (P.map g) := Measure.isFiniteMeasure_map P g
  have htv : tvDist (P.map f) (P.map g) ≤ 2 * P.real {ω | f ω ≠ g ω} := by
    rwa [← tvDist] at hreal
  rw [probTvDist_def]
  linarith

/-- **Paired-coupling total-variation inequality**: pushing a finite measure `P` forward along
`(U, L)` and `(W, L)` yields normalized total-variation distance at most `P.real {ω | U ω ≠ W ω}`,
without requiring `[MeasurableEq]` on either coordinate. -/
theorem probTvDist_map_pair_le_measureReal_ne {P : Measure Ω} [IsFiniteMeasure P]
    {U W : Ω → α} {L : Ω → γ}
    (hU : Measurable U) (hW : Measurable W) (hL : Measurable L) :
    probTvDist (P.map fun ω ↦ (U ω, L ω)) (P.map fun ω ↦ (W ω, L ω)) ≤
      P.real {ω | U ω ≠ W ω} := by
  have hset : {ω | (U ω, L ω) ≠ (W ω, L ω)} = {ω | U ω ≠ W ω} := by
    ext ω
    simp
  rw [← hset]
  exact probTvDist_map_le_measureReal_ne (hU.prodMk hL) (hW.prodMk hL)

end PairCoupling

/-! ### Dobrushin's Optimal Resampling Kernel -/

section DobrushinResampleKernel

variable {α : Type*} [MeasurableSpace α]

/-- **Dobrushin resampling kernel** pushing a measure `μ` to a measure `ν` (which is Markov and
pushes `μ` to `ν` when both are probability measures) with maximal overlap: letting `γ := μ ⊓ ν`,
`m := (ν - γ) Set.univ`, and `a x := min (γ.rnDeriv μ x) 1`, if `m = 0` it returns `Kernel.id`,
and otherwise it returns `x ↦ a x • Measure.dirac x + (1 - a x) • (m⁻¹ • (ν - γ))`. -/
def dobrushinResampleKernel (μ ν : Measure α) : Kernel α α :=
  let γ := μ ⊓ ν
  let m := (ν - γ) univ
  if m = 0 then Kernel.id
  else
    let ν₀ : Measure α := m⁻¹ • (ν - γ)
    { toFun := fun x ↦
        min (γ.rnDeriv μ x) 1 • Measure.dirac x + (1 - min (γ.rnDeriv μ x) 1) • ν₀
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have ha : Measurable fun x ↦ min (γ.rnDeriv μ x) 1 :=
          (γ.measurable_rnDeriv μ).min measurable_const
        have hid : Measurable fun x : α ↦ Measure.dirac x s := by
          simpa only [Kernel.id_apply] using (Kernel.id : Kernel α α).measurable_coe hs
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        exact (ha.mul hid).add ((measurable_const.sub ha).mul measurable_const) }

/-- Application formula for `ProbabilityTheory.dobrushinResampleKernel` at a point `x`. -/
theorem dobrushinResampleKernel_apply (μ ν : Measure α) (x : α) :
    dobrushinResampleKernel μ ν x =
      if (ν - μ ⊓ ν) univ = 0 then Measure.dirac x
      else min ((μ ⊓ ν).rnDeriv μ x) 1 • Measure.dirac x +
        (1 - min ((μ ⊓ ν).rnDeriv μ x) 1) • (((ν - μ ⊓ ν) univ)⁻¹ • (ν - μ ⊓ ν)) := by
  unfold dobrushinResampleKernel
  dsimp only
  split_ifs with hm
  · exact Kernel.id_apply x
  · rfl

/-- Setwise evaluation formula for `ProbabilityTheory.dobrushinResampleKernel`. -/
theorem dobrushinResampleKernel_apply' (μ ν : Measure α) (x : α) (s : Set α) :
    dobrushinResampleKernel μ ν x s =
      if (ν - μ ⊓ ν) univ = 0 then Measure.dirac x s
      else min ((μ ⊓ ν).rnDeriv μ x) 1 * Measure.dirac x s +
        (1 - min ((μ ⊓ ν).rnDeriv μ x) 1) * (((ν - μ ⊓ ν) univ)⁻¹ * (ν - μ ⊓ ν) s) := by
  rw [dobrushinResampleKernel_apply]
  split_ifs <;> simp [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- `dobrushinResampleKernel μ ν` is a Markov kernel for any measure `μ` and finite measure `ν`. -/
theorem isMarkovKernel_dobrushinResampleKernel (μ ν : Measure α) [IsFiniteMeasure ν] :
    IsMarkovKernel (dobrushinResampleKernel μ ν) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [dobrushinResampleKernel_apply]
  split_ifs with hm
  · exact measure_univ
  · have hm_top : (ν - μ ⊓ ν) univ ≠ ∞ :=
      ne_of_lt ((Measure.measure_mono_left Measure.sub_le univ).trans_lt (measure_lt_top ν univ))
    have hν₀_univ : (((ν - μ ⊓ ν) univ)⁻¹ • (ν - μ ⊓ ν)) univ = 1 := by
      rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm hm_top]
    have ha_le : min ((μ ⊓ ν).rnDeriv μ x) 1 ≤ 1 := min_le_right _ _
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one, hν₀_univ]
    exact add_tsub_cancel_of_le ha_le

/-- Typeclass instance witnessing that `dobrushinResampleKernel μ ν` is a Markov kernel whenever `ν`
is a finite measure. -/
instance instIsMarkovKernelDobrushinResampleKernel (μ ν : Measure α) [IsFiniteMeasure ν] :
    IsMarkovKernel (dobrushinResampleKernel μ ν) :=
  isMarkovKernel_dobrushinResampleKernel μ ν

/-- Pushing `μ` forward through `dobrushinResampleKernel μ ν` yields `ν`. -/
theorem comp_dobrushinResampleKernel (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (dobrushinResampleKernel μ ν) ∘ₘ μ = ν := by
  let γ := μ ⊓ ν
  let m := (ν - γ) univ
  let κ := dobrushinResampleKernel μ ν
  have hγ_le_μ : γ ≤ μ := inf_le_left
  have hγ_le_ν : γ ≤ ν := inf_le_right
  have hγ_fin : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγ_le_μ
  have hγ_ac : γ ≪ μ := Measure.absolutelyContinuous_of_le hγ_le_μ
  by_cases hm : m = 0
  · have hκ_eq : κ = Kernel.id := by
      ext x
      rw [show κ x = dobrushinResampleKernel μ ν x from rfl, dobrushinResampleKernel_apply,
        Kernel.id_apply]
      split_ifs with h
      · rfl
      · exact (h hm).elim
    have hetv : etvDist μ ν = 0 := by
      rw [etvDist_eq_two_mul_sub_inf_univ (by simp), sub_inf_univ_eq (by simp)]
      change 2 * m = 0
      rw [hm, mul_zero]
    have hμν : μ = ν := etvDist_eq_zero_iff.mp hetv
    change κ ∘ₘ μ = ν
    rw [hκ_eq, Measure.id_comp, hμν]
  · have hm_top : m ≠ ∞ :=
      ne_of_lt ((Measure.measure_mono_left Measure.sub_le univ).trans_lt (measure_lt_top ν univ))
    let ν₀ : Measure α := m⁻¹ • (ν - γ)
    have hκ_apply : ∀ x s, κ x s =
        min (γ.rnDeriv μ x) 1 * Measure.dirac x s + (1 - min (γ.rnDeriv μ x) 1) * ν₀ s := by
      intro x s
      rw [show κ x s = dobrushinResampleKernel μ ν x s from rfl, dobrushinResampleKernel_apply']
      split_ifs with h
      · exact (hm h).elim
      · rfl
    have ha_ae : (fun x ↦ min (γ.rnDeriv μ x) 1) =ᵐ[μ] γ.rnDeriv μ := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hγ_le_μ] with x hx
      exact min_eq_left hx
    have ha_int_univ : ∫⁻ x, min (γ.rnDeriv μ x) 1 ∂μ = γ univ := by
      rw [lintegral_congr_ae ha_ae]
      exact Measure.lintegral_rnDeriv hγ_ac
    have hcompl_int : ∫⁻ x, (1 - min (γ.rnDeriv μ x) 1) ∂μ = m := by
      have ha_meas : Measurable fun x ↦ min (γ.rnDeriv μ x) 1 :=
        (γ.measurable_rnDeriv μ).min measurable_const
      have hsum : (∫⁻ x, min (γ.rnDeriv μ x) 1 ∂μ) + ∫⁻ x, (1 - min (γ.rnDeriv μ x) 1) ∂μ = 1 := by
        rw [← lintegral_add_left ha_meas]
        have hpw : (fun x ↦ min (γ.rnDeriv μ x) 1 + (1 - min (γ.rnDeriv μ x) 1)) =
            fun _ ↦ 1 := by
          ext x
          exact add_tsub_cancel_of_le (min_le_right _ _)
        rw [hpw]
        simp [lintegral_const, measure_univ]
      have hγ_m : γ univ + m = 1 := by
        have hadd : (ν - γ) + γ = ν := Measure.sub_add_cancel_of_le hγ_le_ν
        have huniv := congrArg (fun ρ : Measure α ↦ ρ univ) hadd
        simpa only [_root_.add_apply, measure_univ, add_comm] using huniv
      have hγ_top : γ univ ≠ ∞ := measure_ne_top γ univ
      rw [ha_int_univ] at hsum
      exact (ENNReal.add_right_inj hγ_top).mp (hsum.trans hγ_m.symm)
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp_rw [hκ_apply]
    have ha_meas : Measurable fun x ↦ min (γ.rnDeriv μ x) 1 :=
      (γ.measurable_rnDeriv μ).min measurable_const
    rw [lintegral_add_right _ ((ha_meas.const_sub 1).mul_const (ν₀ s))]
    have h1 : ∫⁻ x, min (γ.rnDeriv μ x) 1 * Measure.dirac x s ∂μ = γ s := by
      have ha_mul : (fun x ↦ min (γ.rnDeriv μ x) 1 * Measure.dirac x s) =ᵐ[μ]
          fun x ↦ s.indicator (γ.rnDeriv μ) x := by
        filter_upwards [ha_ae] with x hx
        rw [hx, Measure.dirac_apply' x hs]
        by_cases hxs : x ∈ s
        · simp [hxs]
        · simp [hxs]
      rw [lintegral_congr_ae ha_mul, lintegral_indicator hs]
      exact Measure.setLIntegral_rnDeriv' hγ_ac hs
    have h2 : ∫⁻ x, (1 - min (γ.rnDeriv μ x) 1) * ν₀ s ∂μ = (ν - γ) s := by
      rw [lintegral_mul_const _ (ha_meas.const_sub 1), hcompl_int]
      simp only [ν₀, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hm hm_top, one_mul]
    rw [h1, h2, ← _root_.add_apply, add_comm γ (ν - γ), Measure.sub_add_cancel_of_le hγ_le_ν]

/-- **Dobrushin resampling disagreement bound**: when the diagonal on `α × α` is measurable,
the coupling `μ ⊗ₘ dobrushinResampleKernel μ ν` disagrees with probability at most
`probTvDist μ ν`. -/
theorem dobrushinResampleKernel_ne_le (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [MeasurableEq α] :
    (μ ⊗ₘ dobrushinResampleKernel μ ν).real {p | p.1 ≠ p.2} ≤ probTvDist μ ν := by
  let γ := μ ⊓ ν
  let m := (ν - γ) univ
  let κ := dobrushinResampleKernel μ ν
  have hγ_le_μ : γ ≤ μ := inf_le_left
  have hγ_fin : IsFiniteMeasure γ := isFiniteMeasure_of_le μ hγ_le_μ
  have hγ_ac : γ ≪ μ := Measure.absolutelyContinuous_of_le hγ_le_μ
  have hdiag_set : {p : α × α | p.1 ≠ p.2} = (diagonal α)ᶜ := rfl
  have hγ_le_one : γ univ ≤ 1 :=
    (Measure.measure_mono_left hγ_le_μ univ).trans_eq measure_univ
  have hdiag_le : γ univ ≤ (μ ⊗ₘ κ) (diagonal α) := by
    by_cases hm : m = 0
    · have hκ_eq : κ = Kernel.id := by
        ext x
        rw [show κ x = dobrushinResampleKernel μ ν x from rfl, dobrushinResampleKernel_apply,
          Kernel.id_apply]
        split_ifs with h
        · rfl
        · exact (h hm).elim
      have hdiag_meas : Measurable (Function.diag : α → α × α) :=
        measurable_id.prodMk measurable_id
      change γ univ ≤ (μ ⊗ₘ κ) (diagonal α)
      rw [hκ_eq, Measure.compProd_id, Measure.map_apply hdiag_meas measurableSet_diagonal]
      have hpre : Function.diag ⁻¹' diagonal α = univ := by
        ext x; simp [Function.diag]
      rw [hpre, measure_univ (μ := μ)]
      exact hγ_le_one
    · have hκ_diag : ∀ x, min (γ.rnDeriv μ x) 1 ≤ κ x {x} := by
        intro x
        rw [show κ x {x} = dobrushinResampleKernel μ ν x {x} from rfl,
          dobrushinResampleKernel_apply']
        split_ifs with h
        · exact (hm h).elim
        · simp only [Measure.dirac_apply_of_mem (mem_singleton x), mul_one]
          exact le_self_add
      have ha_ae : (fun x ↦ min (γ.rnDeriv μ x) 1) =ᵐ[μ] γ.rnDeriv μ := by
        filter_upwards [Measure.rnDeriv_le_one_of_le hγ_le_μ] with x hx
        exact min_eq_left hx
      have ha_int : ∫⁻ x, min (γ.rnDeriv μ x) 1 ∂μ = γ univ := by
        rw [lintegral_congr_ae ha_ae]
        exact Measure.lintegral_rnDeriv hγ_ac
      calc
        γ univ = ∫⁻ x, min (γ.rnDeriv μ x) 1 ∂μ := ha_int.symm
        _ ≤ ∫⁻ x, κ x {x} ∂μ := lintegral_mono hκ_diag
        _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' diagonal α) ∂μ := by
            refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hs : ({x} : Set α) = Prod.mk x ⁻¹' diagonal α := by
              ext y; simp [eq_comm]
            rw [hs]
        _ = (μ ⊗ₘ κ) (diagonal α) := (Measure.compProd_apply measurableSet_diagonal).symm
  have hcompl_le : (μ ⊗ₘ κ) (diagonal α)ᶜ ≤ 1 - γ univ := by
    rw [measure_compl measurableSet_diagonal (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left hdiag_le 1
  have hreal := ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) hcompl_le
  rw [ENNReal.toReal_sub_of_le hγ_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def, ← measureReal_def, ← hdiag_set] at hreal
  have htv : probTvDist μ ν = 1 - γ.real univ := by
    rw [probTvDist_def, tvDist_eq_two_mul_real_univ_sub_inf_real_univ (by simp)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    ring
  linarith

end DobrushinResampleKernel

end ProbabilityTheory

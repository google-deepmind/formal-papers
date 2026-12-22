module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Differential Entropy and Mutual Information for Additive Gaussian Noise

This module develops general conditional differential entropy and mutual information identities for
univariate additive independent Gaussian noise channels on arbitrary measurable spaces:

1. **Conditional differential entropy of additive Gaussian noise**: for a measurable map
   `f : α → ℝ` and independent `U : Ω → α` and `W : Ω → ℝ` with `W ~ gaussianReal 0 v` (`v ≠ 0`),
   the conditional differential entropy of `f(U) + W` given `U` satisfies
   `condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω)) = (diffEntropy (gaussianReal 0 v)).toReal`
   and equals `2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)`.
2. **Mutual information for Gaussian signal and additive Gaussian noise**: when `f(U) ~ gaussianReal
   0 vS`, `I(U; f(U) + W)` is finite and `(mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P).toReal =
   (1 / 2) * Real.log (1 + vS / v) = (diffEntropy (P.map fun ω ↦ f (U ω) + W ω)).toReal -
   condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω))`.
3. **Gaussian SNR differential entropy difference**: for `0 ≤ S` and `0 < N`,
   `diffEntropy (gaussianReal 0 (S + N).toNNReal) - diffEntropy (gaussianReal 0 N.toNNReal)`
   and its `.toReal` counterpart evaluate to `(1 / 2) * Real.log (1 + S / N)`.
4. **Non-vacuity witness**: an unconditional `0`-hypothesis product-Gaussian witness on `Fin 2 → ℝ`
   exhibiting finite positive mutual information `(1 / 2) * Real.log (1 + (vS : ℝ) / v)` and
   matching conditional differential entropy.

## Main declarations

* `InformationTheory.condDiffEntropy_map_add_gaussianReal`,
  `InformationTheory.condDiffEntropy_map_add_gaussianReal_eq_half_log`.
* `InformationTheory.mutualInfoRV_add_gaussianReal`,
  `InformationTheory.mutualInfoRV_add_gaussianReal_ne_top`,
  `InformationTheory.toReal_mutualInfoRV_add_gaussianReal`,
  `InformationTheory.toReal_mutualInfoRV_add_gaussianReal_eq_sub_condDiffEntropy`.
* `InformationTheory.diffEntropy_gaussianReal_snr_sub`,
  `InformationTheory.toReal_diffEntropy_gaussianReal_snr_sub`.
* `InformationTheory.exists_add_gaussianReal_mutualInfoRV_eq_half_log`.

## References

* Akram Entezami, Ghosheh Abed Hodtani, *Communications Performance Analysis of Wireless
  Multiple Access Channel with Specially Correlated Sources*, arXiv:2412.16345 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### 1. Disintegration of Additive Independent Gaussian Noise -/

private def shiftGaussianKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (v : ℝ≥0) : Kernel α ℝ where
  toFun u := (gaussianReal 0 v).map (fun w ↦ f u + w)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hpre : (fun u ↦ (gaussianReal 0 v).map (fun w ↦ f u + w) s) =
        fun u ↦ (gaussianReal 0 v)
          (Prod.mk u ⁻¹' ((fun p : α × ℝ ↦ f p.1 + p.2) ⁻¹' s)) := by
      funext u
      rw [Measure.map_apply (measurable_const_add (f u)) hs]
      rfl
    rw [hpre]
    exact measurable_measure_prodMk_left (((hf.comp measurable_fst).add measurable_snd) hs)

private lemma shiftGaussianKernel_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (v : ℝ≥0) (u : α) :
    shiftGaussianKernel f hf v u = gaussianReal (f u) v := by
  change (gaussianReal 0 v).map (fun w ↦ f u + w) = gaussianReal (f u) v
  have hcomm : (fun w : ℝ ↦ f u + w) = fun w ↦ w + f u := funext fun w ↦ add_comm _ _
  rw [hcomm, gaussianReal_map_add_const, zero_add]

private lemma isMarkovKernel_shiftGaussianKernel {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (v : ℝ≥0) :
    IsMarkovKernel (shiftGaussianKernel f hf v) :=
  ⟨fun u ↦ by rw [shiftGaussianKernel_apply]; infer_instance⟩

private lemma condDiffEntropy_congr {α : Type*} [MeasurableSpace α] {ρ₁ ρ₂ : Measure (α × ℝ)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    condDiffEntropy ρ₁ = condDiffEntropy ρ₂ := by
  subst h; rfl

private lemma map_prod_add_eq_compProd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) :
    P.map (fun ω ↦ (U ω, f (U ω) + W ω)) = (P.map U) ⊗ₘ shiftGaussianKernel f hf v := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have : IsMarkovKernel (shiftGaussianKernel f hf v) := isMarkovKernel_shiftGaussianKernel f hf v
  have hUW : P.map (fun ω ↦ (U ω, W ω)) = (P.map U).prod (gaussianReal 0 v) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU hW.aemeasurable).mp hind, hW.map_eq]
  let φ : α × ℝ → α × ℝ := fun p ↦ (p.1, f p.1 + p.2)
  have hφ : Measurable φ := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hcomp : P.map (fun ω ↦ (U ω, f (U ω) + W ω)) =
      ((P.map U).prod (gaussianReal 0 v)).map φ := by
    rw [← hUW, AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hU.prodMk hW.aemeasurable)]
    rfl
  rw [hcomp]
  ext A hA
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA), Measure.compProd_apply hA]
  refine lintegral_congr fun u ↦ ?_
  change (gaussianReal 0 v) (Prod.mk u ⁻¹' (φ ⁻¹' A)) =
    (gaussianReal 0 v).map (fun w ↦ f u + w) (Prod.mk u ⁻¹' A)
  rw [Measure.map_apply (measurable_const_add (f u)) (measurable_prodMk_left hA)]
  rfl

/-! ### 2. Conditional Differential Entropy and Mutual Information Identities -/

/-- **Conditional differential entropy of additive independent Gaussian noise**: for measurable
`f : α → ℝ` and independent `U : Ω → α`, `W : Ω → ℝ` with `W ~ gaussianReal 0 v` (`v ≠ 0`),
`condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω)) = (diffEntropy (gaussianReal 0 v)).toReal`.
-/
theorem condDiffEntropy_map_add_gaussianReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω)) =
      (diffEntropy (gaussianReal 0 v)).toReal := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have : IsMarkovKernel (shiftGaussianKernel f hf v) := isMarkovKernel_shiftGaussianKernel f hf v
  have hcp := map_prod_add_eq_compProd hf hU hW hind
  have hfst : ((P.map U) ⊗ₘ shiftGaussianKernel f hf v).fst = P.map U :=
    Measure.fst_compProd (P.map U) (shiftGaussianKernel f hf v)
  have hkern : ((P.map U) ⊗ₘ shiftGaussianKernel f hf v).condKernel =ᵐ[P.map U]
      shiftGaussianKernel f hf v :=
    ProbabilityTheory.condKernel_compProd (P.map U) (shiftGaussianKernel f hf v)
  rw [condDiffEntropy_congr hcp, condDiffEntropy_def, condRelDiffEntropy_def, hfst]
  have hae : (fun u ↦ (relDiffEntropy volume
        (((P.map U) ⊗ₘ shiftGaussianKernel f hf v).condKernel u)).toReal) =ᵐ[P.map U]
      fun _ ↦ (diffEntropy (gaussianReal 0 v)).toReal := by
    filter_upwards [hkern] with u hu
    rw [hu, shiftGaussianKernel_apply, ← diffEntropy_def,
      diffEntropy_gaussianReal (f u) hv, diffEntropy_gaussianReal 0 hv]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Closed-form logarithmic evaluation of conditional differential entropy for additive independent
Gaussian noise: `h(f(U) + W | U) = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)`. -/
theorem condDiffEntropy_map_add_gaussianReal_eq_half_log {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ}
    {f : α → ℝ} {v : ℝ≥0} (hf : Measurable f) (hU : AEMeasurable U P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω)) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  rw [condDiffEntropy_map_add_gaussianReal hf hU hW hind hv,
    diffEntropy_gaussianReal 0 hv, EReal.toReal_coe]

/-- **Continuous mutual information for an additive Gaussian channel with Gaussian signal**:
if `U` and `W ~ gaussianReal 0 v` (`v ≠ 0`) are independent and `f(U) ~ gaussianReal 0 vS`, then
`mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + vS / v))`.
-/
theorem mutualInfoRV_add_gaussianReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {vS v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hS : HasLaw (fun ω ↦ f (U ω)) (gaussianReal 0 vS) P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (vS : ℝ) / v)) := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have : IsMarkovKernel (shiftGaussianKernel f hf v) := isMarkovKernel_shiftGaussianKernel f hf v
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvY_ne : vS + v ≠ 0 :=
    NNReal.coe_ne_zero.mp (add_pos_of_nonneg_of_pos vS.coe_nonneg hv_pos).ne'
  have hvY_pos : 0 < ((vS + v : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY_ne)
  have hY : HasLaw (fun ω ↦ f (U ω) + W ω) (gaussianReal 0 (vS + v)) P := by
    have hadd := (hind.comp hf measurable_id).hasLaw_add hS hW
    rwa [gaussianReal_conv_gaussianReal, add_zero] at hadd
  have hcp := map_prod_add_eq_compProd hf hU hW hind
  have hsnd : ((P.map U) ⊗ₘ shiftGaussianKernel f hf v).snd = gaussianReal 0 (vS + v) := by
    rw [← hcp, Measure.snd_map_prodMk₀ hU hY.aemeasurable, hY.map_eq]
  have hmi : mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P =
      ∫⁻ u, klDiv (gaussianReal (f u) v) (gaussianReal 0 (vS + v)) ∂(P.map U) := by
    rw [mutualInfoRV_def, hcp, mutualInfo_def, Measure.fst_compProd, hsnd,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun u ↦ ?_
    rw [shiftGaussianKernel_apply, Kernel.const_apply]
  set c : ℝ := Real.log (((vS + v : ℝ≥0) : ℝ) / v)
  let g : α → ℝ := fun u ↦ 2⁻¹ * (c + ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0) - 1)
  have hg_eq : ∀ u, klDiv (gaussianReal (f u) v) (gaussianReal 0 (vS + v)) =
      ENNReal.ofReal (g u) := fun u ↦ by
    rw [klDiv_gaussianReal (f u) 0 hv hvY_ne, sub_zero]
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
    have htr := toReal_klDiv_gaussianReal (f u) 0 hv hvY_ne
    rw [sub_zero] at htr
    change 0 ≤ 2⁻¹ * (c + ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0) - 1)
    rw [← htr]
    exact ENNReal.toReal_nonneg
  have hf_law : (P.map U).map f = gaussianReal 0 vS := by
    rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hU]
    exact hS.map_eq
  have hsq_g : Integrable (fun x : ℝ ↦ x ^ 2) ((P.map U).map f) := by
    rw [hf_law]
    have h2 := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := vS) 2
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
      aestronglyMeasurable_id).mp h2
  have hf_sq_int : Integrable (fun u ↦ f u ^ 2) (P.map U) :=
    (integrable_map_measure hsq_g.aestronglyMeasurable hf.aemeasurable).mp hsq_g
  have hf_sq_val : ∫ u, f u ^ 2 ∂(P.map U) = (vS : ℝ) := by
    have h1 : ∫ u, f u ^ 2 ∂(P.map U) = ∫ x, x ^ 2 ∂((P.map U).map f) :=
      (integral_map hf.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [h1, hf_law]
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := vS)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq] at hvar
    rw [integral_id_gaussianReal] at hvar
    simpa only [sub_zero] using hvar
  have hadd_int : Integrable (fun u ↦ ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0)) (P.map U) :=
    ((integrable_const (v : ℝ)).add hf_sq_int).div_const _
  have hca_int : Integrable (fun u ↦ c + ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0)) (P.map U) :=
    (integrable_const c).add hadd_int
  have hg_int : Integrable g (P.map U) := (hca_int.sub (integrable_const 1)).const_mul 2⁻¹
  have hg_integral : ∫ u, g u ∂(P.map U) = (1 / 2 : ℝ) * Real.log (1 + (vS : ℝ) / v) := by
    have h2 : ∫ u, ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0) ∂(P.map U) = 1 := by
      rw [integral_div, integral_add (integrable_const _) hf_sq_int, integral_const,
        probReal_univ, one_smul, hf_sq_val, add_comm, ← NNReal.coe_add, div_self hvY_pos.ne']
    have hlog : ((vS + v : ℝ≥0) : ℝ) / v = 1 + (vS : ℝ) / v := by
      rw [NNReal.coe_add, add_div, div_self hv_pos.ne', add_comm]
    change ∫ u, 2⁻¹ * ((c + ((v : ℝ) + f u ^ 2) / (vS + v : ℝ≥0)) - 1) ∂(P.map U) = _
    rw [integral_const_mul, integral_sub hca_int (integrable_const 1),
      integral_add (integrable_const c) hadd_int, integral_const, integral_const, probReal_univ,
      one_smul, one_smul, h2, add_sub_cancel_right,
      show c = Real.log (((vS + v : ℝ≥0) : ℝ) / v) from rfl, hlog, one_div]
  rw [hmi, lintegral_congr hg_eq,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn),
    hg_integral]

/-- Finiteness of mutual information for an additive Gaussian channel with Gaussian signal. -/
theorem mutualInfoRV_add_gaussianReal_ne_top {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {vS v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hS : HasLaw (fun ω ↦ f (U ω)) (gaussianReal 0 vS) P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P ≠ ∞ := by
  rw [mutualInfoRV_add_gaussianReal hf hU hS hW hind hv]
  exact ENNReal.ofReal_ne_top

/-- **Real-valued continuous mutual information for an additive Gaussian channel with Gaussian
signal**: if `U` and `W ~ gaussianReal 0 v` (`v ≠ 0`) are independent and
`f(U) ~ gaussianReal 0 vS`, then
`(mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P).toReal = (1 / 2 : ℝ) * Real.log (1 + vS / v)`. -/
theorem toReal_mutualInfoRV_add_gaussianReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {vS v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hS : HasLaw (fun ω ↦ f (U ω)) (gaussianReal 0 vS) P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    (mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (vS : ℝ) / v) := by
  rw [mutualInfoRV_add_gaussianReal hf hU hS hW hind hv, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right
    (div_nonneg vS.coe_nonneg (NNReal.coe_nonneg v))))

/-- **Mutual information equals marginal minus conditional differential entropy** for an additive
Gaussian channel with Gaussian signal: `I(U; f(U) + W) = h(f(U) + W) - h(f(U) + W | U)`. -/
theorem toReal_mutualInfoRV_add_gaussianReal_eq_sub_condDiffEntropy {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {W : Ω → ℝ} {f : α → ℝ} {vS v : ℝ≥0}
    (hf : Measurable f) (hU : AEMeasurable U P)
    (hS : HasLaw (fun ω ↦ f (U ω)) (gaussianReal 0 vS) P)
    (hW : HasLaw W (gaussianReal 0 v) P) (hind : IndepFun U W P) (hv : v ≠ 0) :
    (mutualInfoRV U (fun ω ↦ f (U ω) + W ω) P).toReal =
      (diffEntropy (P.map fun ω ↦ f (U ω) + W ω)).toReal -
        condDiffEntropy (P.map fun ω ↦ (U ω, f (U ω) + W ω)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvY_ne : vS + v ≠ 0 :=
    NNReal.coe_ne_zero.mp (add_pos_of_nonneg_of_pos vS.coe_nonneg hv_pos).ne'
  have hvY_pos : 0 < ((vS + v : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY_ne)
  have hY : HasLaw (fun ω ↦ f (U ω) + W ω) (gaussianReal 0 (vS + v)) P := by
    have hadd := (hind.comp hf measurable_id).hasLaw_add hS hW
    rwa [gaussianReal_conv_gaussianReal, add_zero] at hadd
  rw [toReal_mutualInfoRV_add_gaussianReal hf hU hS hW hind hv, hY.map_eq,
    diffEntropy_gaussianReal 0 hvY_ne, EReal.toReal_coe,
    condDiffEntropy_map_add_gaussianReal_eq_half_log hf hU hW hind hv]
  have hpi : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hquot : (2 * Real.pi * Real.exp 1 * ((vS + v : ℝ≥0) : ℝ)) /
      (2 * Real.pi * Real.exp 1 * (v : ℝ)) = 1 + (vS : ℝ) / v := by
    rw [mul_div_mul_left _ _ hpi.ne', NNReal.coe_add, add_div, div_self hv_pos.ne', add_comm]
  rw [← mul_sub, ← Real.log_div (mul_pos hpi hvY_pos).ne' (mul_pos hpi hv_pos).ne', hquot, one_div]

/-! ### 3. Gaussian SNR Differential-Entropy Difference -/

/-- Fundamental Gaussian differential-entropy SNR difference identity:
$h(\mathcal{N}(0, S + N)) - h(\mathcal{N}(0, N)) = \frac{1}{2} \log(1 + S / N)$ for $S \ge 0$ and
$N > 0$. -/
theorem diffEntropy_gaussianReal_snr_sub {S N : ℝ} (hS : 0 ≤ S) (hN : 0 < N) :
    diffEntropy (gaussianReal 0 (S + N).toNNReal) - diffEntropy (gaussianReal 0 N.toNNReal) =
      (((1 / 2 : ℝ) * Real.log (1 + S / N) : ℝ) : EReal) := by
  have hSN_pos : 0 < S + N := by linarith
  have hN_ne : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hSN_ne : (S + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hSN_pos).ne'
  rw [diffEntropy_gaussianReal 0 hSN_ne, diffEntropy_gaussianReal 0 hN_ne, ← EReal.coe_sub,
    Real.coe_toNNReal (S + N) hSN_pos.le, Real.coe_toNNReal N hN.le]
  congr 1
  have hpi : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hquot : (2 * Real.pi * Real.exp 1 * (S + N)) / (2 * Real.pi * Real.exp 1 * N) =
      1 + S / N := by
    rw [mul_div_mul_left (S + N) N hpi.ne', add_div, div_self hN.ne', add_comm]
  rw [← mul_sub, ← Real.log_div (mul_pos hpi hSN_pos).ne' (mul_pos hpi hN).ne', hquot, one_div]

/-- Real-valued Gaussian differential-entropy SNR difference identity:
`(diffEntropy (gaussianReal 0 (S + N).toNNReal)).toReal -
(diffEntropy (gaussianReal 0 N.toNNReal)).toReal = (1 / 2 : ℝ) * Real.log (1 + S / N)` for `S ≥ 0`
and `N > 0`. -/
theorem toReal_diffEntropy_gaussianReal_snr_sub {S N : ℝ} (hS : 0 ≤ S) (hN : 0 < N) :
    (diffEntropy (gaussianReal 0 (S + N).toNNReal)).toReal -
      (diffEntropy (gaussianReal 0 N.toNNReal)).toReal = (1 / 2 : ℝ) * Real.log (1 + S / N) := by
  have hN_ne : N.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hN).ne'
  have hSN_ne : (S + N).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by linarith)).ne'
  have h := congrArg EReal.toReal (diffEntropy_gaussianReal_snr_sub hS hN)
  rw [diffEntropy_gaussianReal 0 hSN_ne, diffEntropy_gaussianReal 0 hN_ne, ← EReal.coe_sub,
    EReal.toReal_coe, EReal.toReal_coe] at h
  rw [diffEntropy_gaussianReal 0 hSN_ne, diffEntropy_gaussianReal 0 hN_ne, EReal.toReal_coe,
    EReal.toReal_coe]
  exact h

/-! ### 4. Non-Vacuity Witness -/

/-- **Unconditional product-Gaussian witness**: on `Fin 2 → ℝ` equipped with the product of two
standard Gaussian laws `gaussianReal 0 1`, the coordinate projections `U` and `W` are independent
with `W ~ gaussianReal 0 1`, giving `h(U + W | U) = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)` and
strictly positive finite mutual information `I(U; U + W) = (1 / 2 : ℝ) * Real.log 2 > 0`. -/
theorem exists_add_gaussianReal_mutualInfoRV_eq_half_log :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U W : Ω → ℝ),
      AEMeasurable U P ∧
      HasLaw U (gaussianReal 0 1) P ∧
      HasLaw W (gaussianReal 0 1) P ∧
      IndepFun U W P ∧
      condDiffEntropy (P.map fun ω ↦ (U ω, U ω + W ω)) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) ∧
      mutualInfoRV U (fun ω ↦ U ω + W ω) P ≠ ∞ ∧
      (mutualInfoRV U (fun ω ↦ U ω + W ω) P).toReal = (1 / 2 : ℝ) * Real.log 2 ∧
      0 < (mutualInfoRV U (fun ω ↦ U ω + W ω) P).toReal := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hν_prob : ∀ i : Fin 2, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let W : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hU : HasLaw U (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 0).aemeasurable, (measurePreserving_eval ν 0).map_eq⟩
  have hW : HasLaw W (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply 1).aemeasurable, (measurePreserving_eval ν 1).map_eq⟩
  have hind : IndepFun U W P := by
    have hi : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P :=
      iIndepFun_pi fun i ↦ measurable_id.aemeasurable
    exact hi.indepFun (i := 0) (j := 1) (by decide)
  have hcond := condDiffEntropy_map_add_gaussianReal_eq_half_log
    (f := id) measurable_id hU.aemeasurable hW hind one_ne_zero
  have hne := mutualInfoRV_add_gaussianReal_ne_top
    (f := id) measurable_id hU.aemeasurable hU hW hind one_ne_zero
  have hmi := toReal_mutualInfoRV_add_gaussianReal
    (f := id) measurable_id hU.aemeasurable hU hW hind one_ne_zero
  dsimp only [id_eq] at hcond hne hmi
  simp only [NNReal.coe_one, mul_one, div_one] at hcond hmi
  norm_num at hmi
  have hpos : 0 < (mutualInfoRV U (fun ω ↦ U ω + W ω) P).toReal := by
    rw [hmi]
    exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  exact ⟨Fin 2 → ℝ, inferInstance, P, inferInstance, U, W,
    hU.aemeasurable, hU, hW, hind, hcond, hne, hmi, hpos⟩

end InformationTheory

end

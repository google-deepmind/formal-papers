/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.Probability.SteinMethod.MultivariateNormal
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.MultivariateLogNormal.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Exp.PiLp
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.MultivariateLogNormal.Moments
import TauCeti.Probability.Distributions.MultivariateLogNormal.PDF
import TauCeti.Probability.Distributions.MultivariateLogNormal.Support

/-!
# Coordinate Exponential Jacobian Transform and Log-Normal Differential Entropy

Coordinatewise exponential and logarithmic maps on `EuclideanSpace ℝ ι`, the logarithmic law
characterization of `TauCeti.Probability.multivariateLogNormalMeasure`, the Jacobian
differential-entropy transformation under coordinatewise exponentiation, and closed-form Lebesgue
differential entropy formulas for univariate (`TauCeti.Probability.logNormalMeasure`) and
multivariate (`TauCeti.Probability.multivariateLogNormalMeasure`) log-normal distributions,
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.EuclideanSpace.coordExp`, `PaperLib.EuclideanSpace.coordLog`: coordinatewise
  exponential and logarithmic maps on `EuclideanSpace ℝ ι`.

## Main results

- `PaperLib.EuclideanSpace.coordLog_coordExp`, `PaperLib.EuclideanSpace.coordExp_coordLog`,
  `PaperLib.EuclideanSpace.coordExp_injective`: inverse and injectivity properties of
  coordinatewise exponentiation and logarithm.
- `PaperLib.ProbabilityTheory.hasLaw_multivariateLogNormalMeasure_iff`: characterization of
  multivariate log-normal laws via positivity and the coordinatewise logarithmic Gaussian law.
- `PaperLib.InformationTheory.multivariateDiffEntropy_map_coordExp`,
  `PaperLib.InformationTheory.multivariateDiffEntropy_map_coordExp_of_integrable_id`,
  `PaperLib.InformationTheory.toReal_multivariateDiffEntropy_map_coordExp`: Jacobian differential
  entropy transformation under coordinatewise exponentiation.
- `PaperLib.InformationTheory.multivariateDiffEntropy_multivariateLogNormalMeasure`,
  `PaperLib.InformationTheory.multivariateDiffEntropy_multivariateLogNormalMeasure_of_not_posDef`,
  `PaperLib.InformationTheory.diffEntropy_logNormalMeasure`,
  `PaperLib.InformationTheory.diffEntropy_logNormalMeasure_eq_log_sqrt`,
  `PaperLib.InformationTheory.diffEntropy_logNormalMeasure_zero`: closed-form differential entropy
  of positive-definite, degenerate, and univariate log-normal distributions.
- `PaperLib.InformationTheory.planarPosDefCov_multivariateLogNormalMeasure_benchmark`,
  `PaperLib.InformationTheory.planarRankOneCov_multivariateLogNormalMeasure_sharpness`: planar
  positive-definite and rank-one sharpness benchmarks.

## References

- J. V. Michalowicz, J. M. Nichols, and F. Bucholtz, *Handbook of Differential Entropy*,
  Chapman and Hall/CRC, 2013, doi:10.1201/b15991.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Xinhao Fan, Shreesh P Mysore, *Quantifying information stored in synaptic connections rather
  than in firing activities of neural networks*, arXiv:2411.17692 (2026) (source licensed under
  CC BY 4.0).

## Tags

differential entropy, log-normal distribution, multivariate log-normal, jacobian transformation,
coordinate exponential
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace PaperLib

private lemma measurableSet_forall_pos {ι : Type*} [Finite ι] :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i : ι, 0 < x i} := by
  have : {x : EuclideanSpace ℝ ι | ∀ i : ι, 0 < x i} =
      ⋂ i : ι, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Ioi 0 := by ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (by fun_prop)

namespace EuclideanSpace
variable {ι : Type*}

/-- Coordinatewise exponential map `z ↦ (exp (z i))_i` on `EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def coordExp (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Real.exp (z i)

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.coordExp`. -/
@[simp, grind =]
theorem coordExp_apply (z : EuclideanSpace ℝ ι) (i : ι) :
    coordExp z i = Real.exp (z i) := rfl

/-- Coordinatewise exponential sends `0` to the all-ones vector. -/
theorem coordExp_zero :
    coordExp (0 : EuclideanSpace ℝ ι) = WithLp.toLp 2 fun _ ↦ 1 := by ext i; simp

/-- Coordinatewise exponential converts vector addition into coordinatewise multiplication. -/
theorem coordExp_add (x y : EuclideanSpace ℝ ι) :
    coordExp (x + y) = WithLp.toLp 2 fun i ↦ coordExp x i * coordExp y i := by
  ext i; simp [Real.exp_add]

/-- Every coordinate of `coordExp z` is strictly positive. -/
theorem coordExp_pos (z : EuclideanSpace ℝ ι) (i : ι) : 0 < coordExp z i := Real.exp_pos (z i)

/-- Continuity of `coordExp` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_coordExp : Continuous (coordExp (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    Real.continuous_exp.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

/-- Product measurability of `coordExp` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_coordExp : Measurable (coordExp (ι := ι)) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    Real.measurable_exp.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))

/-- Coordinatewise real logarithm `x ↦ (log (x i))_i` on `EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def coordLog (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ Real.log (x i)

/-- Coordinate evaluation of `PaperLib.EuclideanSpace.coordLog`. -/
@[simp, grind =]
theorem coordLog_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    coordLog x i = Real.log (x i) := rfl

/-- Product measurability of `coordLog` on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_coordLog : Measurable (coordLog (ι := ι)) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦
    Real.measurable_log.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))

/-- `coordLog` is a left inverse to `coordExp` everywhere on `EuclideanSpace ℝ ι`. -/
@[simp]
theorem coordLog_coordExp (z : EuclideanSpace ℝ ι) :
    coordLog (coordExp z) = z := by ext i; simp

/-- `coordExp` is a right inverse to `coordLog` on `{x | ∀ i, 0 < x i}`. -/
theorem coordExp_coordLog {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    coordExp (coordLog x) = x := by ext i; simp [Real.exp_log (hx i)]

/-- Coordinatewise exponentiation `coordExp` is injective on `EuclideanSpace ℝ ι`. -/
theorem coordExp_injective : Function.Injective (coordExp (ι := ι)) :=
  Function.LeftInverse.injective coordLog_coordExp

end EuclideanSpace

namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X` has law `TauCeti.Probability.multivariateLogNormalMeasure m S` under `P` iff `X` is `P`-a.e.
measurable, has strictly positive coordinates `P`-a.e., and `coordLog ∘ X` has law
`multivariateGaussian m S` under `P`. -/
theorem hasLaw_multivariateLogNormalMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} :
    HasLaw X (TauCeti.Probability.multivariateLogNormalMeasure m S) P ↔
      AEMeasurable X P ∧ (∀ᵐ ω ∂P, ∀ i, 0 < X ω i) ∧
        HasLaw (fun ω ↦ EuclideanSpace.coordLog (X ω)) (multivariateGaussian m S) P := by
  refine ⟨fun hX ↦ ⟨hX.aemeasurable,
      (ae_map_iff hX.aemeasurable measurableSet_forall_pos).mp
        (hX.map_eq ▸ TauCeti.Probability.ae_pos_multivariateLogNormalMeasure m S),
      EuclideanSpace.measurable_coordLog.comp_aemeasurable hX.aemeasurable, ?_⟩,
    fun ⟨hXm, hpos, hlog⟩ ↦ ⟨hXm, (Measure.map_congr (hpos.mono fun _ hω ↦
      (EuclideanSpace.coordExp_coordLog hω).symm)).trans ?_⟩⟩
  · change Measure.map (EuclideanSpace.coordLog ∘ X) P = multivariateGaussian m S
    rw [← AEMeasurable.map_map_of_aemeasurable EuclideanSpace.measurable_coordLog.aemeasurable
      hX.aemeasurable, hX.map_eq]
    exact TauCeti.Probability.map_log_multivariateLogNormalMeasure m S
  · change Measure.map (EuclideanSpace.coordExp ∘ fun ω ↦ EuclideanSpace.coordLog (X ω)) P = _
    rw [← AEMeasurable.map_map_of_aemeasurable EuclideanSpace.measurable_coordExp.aemeasurable
      hlog.aemeasurable, hlog.map_eq, TauCeti.Probability.multivariateLogNormalMeasure_def]
    rfl

end ProbabilityTheory

namespace InformationTheory
section EntropyTransform

private lemma measurable_withDensity_aux {ι : Type*} [Fintype ι] {p : EuclideanSpace ℝ ι → ℝ}
    (hp : _root_.InformationTheory.IsProbabilityDensity p) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, Measurable g ∧ (∀ z, 0 ≤ g z) ∧ g =ᵐ[volume] p ∧
      ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun z ↦ ENNReal.ofReal (p z)) =
        volume.withDensity fun z ↦ ENNReal.ofReal (g z) := by
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ max (hp.integrable.aestronglyMeasurable.mk p z) 0
  have hg_ae : g =ᵐ[volume] p := by
    filter_upwards [hp.integrable.aestronglyMeasurable.ae_eq_mk] with z hz
    dsimp only [g]; rw [← hz, max_eq_left (hp.nonneg z)]
  exact ⟨g, hp.integrable.aestronglyMeasurable.measurable_mk.max measurable_const,
    fun _ ↦ le_max_right _ _, hg_ae,
    withDensity_congr_ae (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])⟩

private lemma multivariateDiffEntropy_withDensity_of_integrable {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hf_int : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    _root_.InformationTheory.multivariateDiffEntropy
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ((-(∫ x, f x * Real.log (f x)) : ℝ) : EReal) := by
  have hfn : (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ((f x).toNNReal : ℝ≥0∞) := rfl
  rw [_root_.InformationTheory.multivariateDiffEntropy_def,
    _root_.InformationTheory.relDiffEntropy_def, hfn,
    TauCeti.boltzmannEntropy_withDensity hf_meas.real_toNNReal.aemeasurable,
    show (fun x ↦ ((f x).toNNReal : ℝ) * Real.log (f x).toNNReal) =
      fun x ↦ f x * Real.log (f x) from funext fun x ↦ by simp [hf_nn x],
    TauCeti.potentialEnergy_of_integrable hf_int, ← EReal.coe_neg]

private noncomputable def coordExpJac {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, Real.exp (z i)

private lemma coordExpJac_pos {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    0 < coordExpJac z :=
  Finset.prod_pos fun i _ ↦ Real.exp_pos (z i)

private lemma measurable_coordExpJac {ι : Type*} [Fintype ι] :
    Measurable (coordExpJac (ι := ι)) :=
  Finset.measurable_prod _ fun i _ ↦
    Real.measurable_exp.comp (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι ↦ z i)

private lemma map_withDensity_coordExpJac {ι : Type*} [Fintype ι] :
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun z ↦
        ENNReal.ofReal (coordExpJac z)).map EuclideanSpace.coordExp =
      volume.restrict {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} := by
  classical
  have hjac := map_withDensity_abs_det_fderiv_eq_addHaar volume
    (f := fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ Real.exp (z i))
    MeasurableSet.univ.nullMeasurableSet
    (fun z _ ↦ (PiLp.hasFDerivAt_exp z).hasFDerivWithinAt) (PiLp.exp_injective 2).injOn
  simp only [Measure.restrict_univ, Matrix.det_toEuclideanCLM_diagonal, Set.image_univ,
    PiLp.range_exp] at hjac
  rwa [show EuclideanSpace.coordExp =
      (fun z : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ Real.exp (z i)) from rfl,
    show (fun z : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (coordExpJac z)) =
      fun z ↦ ENNReal.ofReal |∏ i, Real.exp (z i)| from
        funext fun z ↦ congrArg ENNReal.ofReal (abs_of_pos (coordExpJac_pos z)).symm]

private noncomputable def coordExpPushforward {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  by classical
  exact if ∀ i, 0 < x i then (∏ i, (x i)⁻¹) * g (EuclideanSpace.coordLog x) else 0

private lemma measurable_coordExpPushforward {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g) :
    Measurable (coordExpPushforward g) := by
  classical
  exact Measurable.ite measurableSet_forall_pos
    ((Finset.measurable_prod _ fun i _ ↦ (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦
      x i).inv).mul (hg_meas.comp EuclideanSpace.measurable_coordLog)) measurable_const

private lemma coordExpPushforward_nonneg {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ ι → ℝ}
    (hg_nn : ∀ z, 0 ≤ g z) (x : EuclideanSpace ℝ ι) : 0 ≤ coordExpPushforward g x := by
  classical
  dsimp only [coordExpPushforward]; split_ifs with hx
  · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (hx i).le) (hg_nn _)
  · exact le_rfl

private lemma coordExpPushforward_coordExp {ι : Type*} [Fintype ι]
    (g : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    coordExpPushforward g (EuclideanSpace.coordExp z) = (coordExpJac z)⁻¹ * g z := by
  classical
  dsimp only [coordExpPushforward, coordExpJac]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (EuclideanSpace.coordExp_pos z) h,
    EuclideanSpace.coordLog_coordExp]
  simp only [EuclideanSpace.coordExp_apply, Finset.prod_inv_distrib]

private lemma map_withDensity_coordExp_eq {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g) :
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun z ↦ ENNReal.ofReal (g z)).map
        EuclideanSpace.coordExp =
      volume.withDensity fun x ↦ ENNReal.ofReal (coordExpPushforward g x) := by
  classical
  have hfac (z : EuclideanSpace ℝ ι) :
      ENNReal.ofReal (coordExpJac z) *
          ENNReal.ofReal (coordExpPushforward g (EuclideanSpace.coordExp z)) =
        ENNReal.ofReal (g z) := by
    rw [← ENNReal.ofReal_mul (coordExpJac_pos z).le, coordExpPushforward_coordExp,
      ← mul_assoc, mul_inv_cancel₀ (coordExpJac_pos z).ne', one_mul]
  rw [Measure.map_withDensity_eq_withDensity EuclideanSpace.measurable_coordExp.aemeasurable
      measurable_coordExpJac.ennreal_ofReal.aemeasurable
      (measurable_coordExpPushforward hg_meas).ennreal_ofReal.aemeasurable
      map_withDensity_coordExpJac (ae_of_all _ hfac),
    ← withDensity_indicator measurableSet_forall_pos]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : ∀ i, 0 < x i <;> simp [coordExpPushforward, hx])

private lemma coordExpJac_mul_pushforward_mul_log {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (z : EuclideanSpace ℝ ι) :
    coordExpJac z * (coordExpPushforward g (EuclideanSpace.coordExp z) *
        Real.log (coordExpPushforward g (EuclideanSpace.coordExp z))) =
      g z * Real.log (g z) - ∑ i, z i * g z := by
  rw [coordExpPushforward_coordExp]; rcases (hg_nn z).eq_or_lt with h0 | hgz
  · simp [← h0]
  · have hsum : g z * ∑ i, z i = ∑ i, z i * g z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (coordExpJac_pos z).ne', one_mul,
      Real.log_mul (inv_ne_zero (coordExpJac_pos z).ne') hgz.ne', Real.log_inv,
      show coordExpJac z = Real.exp (∑ i, z i) from (Real.exp_sum Finset.univ z).symm,
      Real.log_exp]
    linarith

private lemma integrable_and_integral_coordExpPushforward_mul_log {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z)
    (hg_mom : ∀ i, Integrable (fun z ↦ z i * g z) volume)
    (hg_log : Integrable (fun z ↦ g z * Real.log (g z)) volume) :
    Integrable (fun x ↦ coordExpPushforward g x * Real.log (coordExpPushforward g x)) volume ∧
      ∫ x, coordExpPushforward g x * Real.log (coordExpPushforward g x) =
        (∫ z, g z * Real.log (g z)) - ∑ i : ι, ∫ z, z i * g z := by
  classical
  let F : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ coordExpPushforward g x * Real.log (coordExpPushforward g x)
  have hF_meas : Measurable F :=
    (measurable_coordExpPushforward hg_meas).mul
      (Real.measurable_log.comp (measurable_coordExpPushforward hg_meas))
  have hF_ind : ({x : EuclideanSpace ℝ ι | ∀ i, 0 < x i}).indicator F = F :=
    funext fun x ↦ by by_cases hx : ∀ i, 0 < x i <;> simp [F, coordExpPushforward, hx]
  have hJF_int : Integrable (fun z ↦ coordExpJac z * F (EuclideanSpace.coordExp z)) volume :=
    (funext (coordExpJac_mul_pushforward_mul_log hg_nn) :
        (fun z ↦ coordExpJac z * F (EuclideanSpace.coordExp z)) = _) ▸
      hg_log.sub (integrable_finsetSum Finset.univ fun i _ ↦ hg_mom i)
  refine ⟨?_, ?_⟩
  · change Integrable F volume
    rw [← hF_ind, integrable_indicator_iff measurableSet_forall_pos]
    change Integrable F (volume.restrict {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i})
    rw [← map_withDensity_coordExpJac, integrable_map_measure hF_meas.aestronglyMeasurable
        EuclideanSpace.measurable_coordExp.aemeasurable,
      integrable_withDensity_iff_integrable_smul' measurable_coordExpJac.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hJF_int.congr (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (coordExpJac_pos z).le, smul_eq_mul])
  · change ∫ x, F x = _
    rw [← hF_ind, integral_indicator measurableSet_forall_pos, ← map_withDensity_coordExpJac,
      integral_map EuclideanSpace.measurable_coordExp.aemeasurable hF_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul measurable_coordExpJac.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun z ↦ (ENNReal.ofReal (coordExpJac z)).toReal • F (EuclideanSpace.coordExp z)) =
        fun z ↦ g z * Real.log (g z) - ∑ i, z i * g z from funext fun z ↦ by
          rw [ENNReal.toReal_ofReal (coordExpJac_pos z).le, smul_eq_mul,
            coordExpJac_mul_pushforward_mul_log hg_nn z],
      integral_sub hg_log (integrable_finsetSum Finset.univ fun i _ ↦ hg_mom i),
      integral_finsetSum Finset.univ fun i _ ↦ hg_mom i]

/-- **Jacobian differential-entropy transformation under `PaperLib.EuclideanSpace.coordExp`**. -/
theorem multivariateDiffEntropy_map_coordExp {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : _root_.InformationTheory.IsProbabilityDensity p)
    (hmom : ∀ i, Integrable (fun z ↦ z i * p z) volume)
    (hlog : Integrable (fun z ↦ p z * Real.log (p z)) volume) :
    _root_.InformationTheory.multivariateDiffEntropy
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map EuclideanSpace.coordExp) =
      _root_.InformationTheory.multivariateDiffEntropy
          (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) +
        ((∑ i : ι, ∫ z, z i * p z : ℝ) : EReal) := by
  -- Step 1: Replace `p` by a measurable nonnegative a.e. representative `g`.
  obtain ⟨g, hg_meas, hg_nn, hg_ae, hwd_g⟩ := measurable_withDensity_aux hp
  have hg_log : Integrable (fun z ↦ g z * Real.log (g z)) volume :=
    hlog.congr (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hg_mom (i : ι) : Integrable (fun z ↦ z i * g z) volume :=
    (hmom i).congr (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
  -- Step 2: Express the pushforward measure and its `q * log q` integral via `coordExpPushforward`.
  obtain ⟨hF_int, hF_val⟩ :=
    integrable_and_integral_coordExpPushforward_mul_log hg_meas hg_nn hg_mom hg_log
  -- Step 3: Evaluate both differential entropies and match real parts against `p`.
  have hg_int_eq : ∫ z, g z * Real.log (g z) = ∫ z, p z * Real.log (p z) :=
    integral_congr_ae (hg_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hm_eq : ∑ i : ι, ∫ z, z i * g z = ∑ i : ι, ∫ z, z i * p z :=
    Finset.sum_congr rfl fun _ _ ↦
      integral_congr_ae (hg_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [hwd_g, map_withDensity_coordExp_eq hg_meas,
    multivariateDiffEntropy_withDensity_of_integrable (coordExpPushforward_nonneg hg_nn)
      (measurable_coordExpPushforward hg_meas) hF_int,
    multivariateDiffEntropy_withDensity_of_integrable hg_nn hg_meas hg_log,
    hF_val, hg_int_eq, hm_eq, ← EReal.coe_add]
  congr 1; ring

/-- Measure-mean companion to `multivariateDiffEntropy_map_coordExp` when `Integrable id μ`. -/
theorem multivariateDiffEntropy_map_coordExp_of_integrable_id {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : _root_.InformationTheory.IsProbabilityDensity p)
    (hint : Integrable id (volume.withDensity fun z ↦ ENNReal.ofReal (p z)))
    (hlog : Integrable (fun z ↦ p z * Real.log (p z)) volume) :
    _root_.InformationTheory.multivariateDiffEntropy
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map EuclideanSpace.coordExp) =
      _root_.InformationTheory.multivariateDiffEntropy
          (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) +
        ((∑ i : ι, (∫ z, z ∂volume.withDensity fun z ↦ ENNReal.ofReal (p z)) i : ℝ) : EReal) := by
  obtain ⟨g, hg_meas, hg_nn, hg_ae, hwd⟩ := measurable_withDensity_aux hp
  have hmom (i : ι) : Integrable (fun z ↦ z i * p z) volume ∧
      ∫ z, z i * p z = (∫ z, z ∂volume.withDensity fun z ↦ ENNReal.ofReal (p z)) i := by
    have hi := (_root_.EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
    have hproj := (_root_.EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    simp only [_root_.EuclideanSpace.coe_proj, id_eq] at hi hproj
    rw [hwd, integrable_withDensity_iff_integrable_smul' hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
    refine ⟨hi.congr (hg_ae.mono fun z hz ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hg_nn z), smul_eq_mul, hz, mul_comm]), ?_⟩
    rw [← hproj, hwd, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hg_ae.symm.mono fun z hz ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nn z), smul_eq_mul, ← hz, mul_comm])
  rw [multivariateDiffEntropy_map_coordExp hp (fun i ↦ (hmom i).1) hlog]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ (hmom i).2

/-- Real-valued companion to `multivariateDiffEntropy_map_coordExp`. -/
theorem toReal_multivariateDiffEntropy_map_coordExp {ι : Type*} [Fintype ι]
    {p : EuclideanSpace ℝ ι → ℝ} (hp : _root_.InformationTheory.IsProbabilityDensity p)
    (hmom : ∀ i, Integrable (fun z ↦ z i * p z) volume)
    (hlog : Integrable (fun z ↦ p z * Real.log (p z)) volume) :
    (_root_.InformationTheory.multivariateDiffEntropy
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map EuclideanSpace.coordExp)).toReal =
      -(∫ z, p z * Real.log (p z)) + ∑ i : ι, ∫ z, z i * p z := by
  obtain ⟨g, hg_meas, hg_nn, hg_ae, hwd⟩ := measurable_withDensity_aux hp
  have hg_log : Integrable (fun z ↦ g z * Real.log (g z)) volume :=
    hlog.congr (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hent_p : _root_.InformationTheory.multivariateDiffEntropy
        (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) =
      ((-(∫ z, p z * Real.log (p z)) : ℝ) : EReal) := by
    rw [hwd, multivariateDiffEntropy_withDensity_of_integrable hg_nn hg_meas hg_log]
    congr 2; exact integral_congr_ae (hg_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [multivariateDiffEntropy_map_coordExp hp hmom hlog, hent_p, ← EReal.coe_add,
    EReal.toReal_coe]

end EntropyTransform

section LogNormalEntropy

/-- **Closed-form Lebesgue differential entropy of
`TauCeti.Probability.multivariateLogNormalMeasure`** when `S.PosDef`. -/
theorem multivariateDiffEntropy_multivariateLogNormalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    _root_.InformationTheory.multivariateDiffEntropy
        (TauCeti.Probability.multivariateLogNormalMeasure m S) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) +
        ∑ i : ι, m i : ℝ) : EReal) := by
  -- Step 1: Identify `multivariateGaussian m S` as a probability density with finite `p * log p`.
  let p := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hwd : multivariateGaussian m S = volume.withDensity fun z ↦ ENNReal.ofReal (p z) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hp_rn : (fun z ↦ ((multivariateGaussian m S).rnDeriv volume z).toReal) =ᵐ[volume] p :=
    (TauCeti.Probability.rnDeriv_multivariateGaussian hS m).mono fun z hz ↦ by
      dsimp only [p]; rw [hz, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hac := _root_.InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS
  have hp_prob : _root_.InformationTheory.IsProbabilityDensity p :=
    ⟨TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S,
      (Measure.integrable_toReal_rnDeriv (μ := multivariateGaussian m S)).congr hp_rn,
      (integral_congr_ae hp_rn.symm).trans ((Measure.integral_toReal_rnDeriv hac).trans
        probReal_univ)⟩
  have hboltz : TauCeti.boltzmannEntropy volume (multivariateGaussian m S) =
      ((-(2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det)) : ℝ) :
        EReal) := by
    simpa [_root_.InformationTheory.multivariateDiffEntropy_def,
        _root_.InformationTheory.relDiffEntropy_def] using
      congrArg Neg.neg
        (_root_.InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS)
  have hlog : Integrable (fun z ↦ p z * Real.log (p z)) volume :=
    ((TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr
      (by rw [hboltz]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)).congr
      (hp_rn.mono fun _ hz ↦ by dsimp only at hz ⊢; rw [hz])
  have hint_id : Integrable id (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
    hwd ▸ (IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).integrable one_le_two
  -- Step 2: Apply the Jacobian coordinate-exponential entropy transform and Gaussian formulas.
  rw [TauCeti.Probability.multivariateLogNormalMeasure_def,
    show (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ Real.exp (x i)) =
      EuclideanSpace.coordExp from rfl,
    hwd, multivariateDiffEntropy_map_coordExp_of_integrable_id hp_prob hint_id hlog, ← hwd,
    _root_.InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS,
    integral_id_multivariateGaussian, ← EReal.coe_add]

/-- **Singular / degenerate multivariate log-normal differential entropy** (`¬ S.PosDef`). -/
theorem multivariateDiffEntropy_multivariateLogNormalMeasure_of_not_posDef {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : ¬ S.PosDef) :
    _root_.InformationTheory.multivariateDiffEntropy
        (TauCeti.Probability.multivariateLogNormalMeasure m S) = ⊥ := by
  have hnotac : ¬ TauCeti.Probability.multivariateLogNormalMeasure m S ≪
      (volume : Measure (EuclideanSpace ℝ ι)) := fun hac ↦
    (IsProbabilityMeasure.ne_zero (TauCeti.Probability.multivariateLogNormalMeasure m S))
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
        (TauCeti.Probability.mutuallySingular_multivariateLogNormalMeasure_volume m hS))
  let _ := Measure.haveLebesgueDecomposition_of_sigmaFinite
    (TauCeti.Probability.multivariateLogNormalMeasure m S) (volume : Measure (EuclideanSpace ℝ ι))
  rw [_root_.InformationTheory.multivariateDiffEntropy_def,
    _root_.InformationTheory.relDiffEntropy_of_not_absolutelyContinuous hnotac]

/-- **Univariate log-normal differential entropy** for `v ≠ 0`. -/
theorem diffEntropy_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    _root_.InformationTheory.diffEntropy (TauCeti.Probability.logNormalMeasure m v) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) + m : ℝ) : EReal) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let m₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ m
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (v : ℝ)
  have hS₁ : S₁.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [S₁],
    fun x hx ↦ by
      have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ Fin.eq_zero i ▸ h0)
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, S₁, Matrix.of_apply]
      nlinarith⟩
  let pr : EuclideanSpace ℝ (Fin 1) → ℝ := _root_.EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hemb : MeasurableEmbedding pr := TauCeti.measurableEmbedding_euclideanSpace_proj 0
  have hmap_law : (TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁).map pr =
      TauCeti.Probability.logNormalMeasure m v := by
    rw [show pr = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 from rfl,
      TauCeti.Probability.map_eval_multivariateLogNormalMeasure m₁ hS₁.posSemidef 0]
    simp [m₁, S₁]
  have hac : TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁ ≪ volume :=
    TauCeti.Probability.multivariateLogNormalMeasure_eq_withDensity m₁ hS₁ ▸
      withDensity_absolutelyContinuous _ _
  have hboltz : TauCeti.boltzmannEntropy (volume.map pr)
      ((TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁).map pr) =
      TauCeti.boltzmannEntropy volume (TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁) := by
    have _ := hemb.sigmaFinite_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    have _ := hemb.sigmaFinite_map (μ := TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁)
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hemb.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hemb.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae
      ((hemb.rnDeriv_map (TauCeti.Probability.multivariateLogNormalMeasure m₁ S₁) volume).mono
        fun _ hx ↦ by simp [hx])
  rw [(TauCeti.volume_preserving_euclideanSpace_proj 0).map_eq, hmap_law] at hboltz
  rw [_root_.InformationTheory.diffEntropy_def, _root_.InformationTheory.relDiffEntropy_def,
    hboltz, ← _root_.InformationTheory.relDiffEntropy_def,
    ← _root_.InformationTheory.multivariateDiffEntropy_def,
    multivariateDiffEntropy_multivariateLogNormalMeasure m₁ hS₁]
  congr 1; simp [m₁, S₁]

/-- **Combined square-root logarithm form of univariate log-normal differential entropy**. -/
theorem diffEntropy_logNormalMeasure_eq_log_sqrt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    _root_.InformationTheory.diffEntropy (TauCeti.Probability.logNormalMeasure m v) =
      ((Real.log (Real.sqrt (2 * Real.pi) * Real.sqrt v * Real.exp (m + 1 / 2)) : ℝ) :
        EReal) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [diffEntropy_logNormalMeasure m hv]; congr 1
  rw [Real.log_mul (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hv_pos)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr hv_pos).ne',
    Real.log_sqrt (by positivity), Real.log_sqrt hv_pos.le, Real.log_exp,
    Real.log_mul (by positivity) hv_pos.ne', Real.log_mul (by positivity) (Real.exp_pos 1).ne',
    Real.log_exp]; ring

/-- Zero-variance univariate log-normal law `logNormalMeasure m 0` has entropy `⊥`. -/
theorem diffEntropy_logNormalMeasure_zero (m : ℝ) :
    _root_.InformationTheory.diffEntropy (TauCeti.Probability.logNormalMeasure m 0) = ⊥ := by
  rw [TauCeti.Probability.logNormalMeasure_zero_var, _root_.InformationTheory.diffEntropy_dirac]

/-- **Planar positive-definite multivariate log-normal benchmark** on `Fin 2`. -/
theorem planarPosDefCov_multivariateLogNormalMeasure_benchmark :
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let μ := TauCeti.Probability.multivariateLogNormalMeasure m planarPosDefCov
    (∫ x, x 0 ∂μ = Real.exp 2) ∧ (∫ x, x 1 ∂μ = Real.exp 3) ∧
      (cov[fun x ↦ x 0, fun x ↦ x 1; μ] = Real.exp 5 * (Real.exp 1 - 1)) ∧
      (_root_.InformationTheory.multivariateDiffEntropy μ =
        ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ 2 * 3) + 3 : ℝ) : EReal)) := by
  dsimp only; set m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hpd := posDef_planarPosDefCov.1
  have hdet : planarPosDefCov.det = 3 := by
    rw [Matrix.det_fin_two]; simp [planarPosDefCov_apply]; norm_num
  refine ⟨by rw [TauCeti.Probability.integral_eval_multivariateLogNormalMeasure m hpd.posSemidef 0]
             congr 1; simp [m, planarPosDefCov_apply]; norm_num,
    by rw [TauCeti.Probability.integral_eval_multivariateLogNormalMeasure m hpd.posSemidef 1]
       congr 1; simp [m, planarPosDefCov_apply]; norm_num, ?_, ?_⟩
  · rw [TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure m hpd.posSemidef 0 1]
    simp only [m, planarPosDefCov_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; congr 2; norm_num
  · rw [multivariateDiffEntropy_multivariateLogNormalMeasure m hpd, hdet]; congr 1
    simp only [Fintype.card_fin, Fin.sum_univ_two, m, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- **Planar rank-one log-covariance sharpness benchmark** (`¬ planarRankOneCov.PosDef`). -/
theorem planarRankOneCov_multivariateLogNormalMeasure_sharpness (m : EuclideanSpace ℝ (Fin 2)) :
    planarRankOneCov.PosSemidef ∧
      (TauCeti.covMatrix
          (TauCeti.Probability.multivariateLogNormalMeasure m planarRankOneCov)
          0 1 = Real.exp (m 0 + m 1 + 1) * (Real.exp 1 - 1)) ∧
      _root_.InformationTheory.multivariateDiffEntropy
          (TauCeti.Probability.multivariateLogNormalMeasure m planarRankOneCov) =
        ⊥ := by
  obtain ⟨hpsd, _, hnpd⟩ := posSemidef_and_not_posDef_planarRankOneCov
  refine ⟨hpsd, ?_, multivariateDiffEntropy_multivariateLogNormalMeasure_of_not_posDef m hnpd⟩
  rw [TauCeti.Probability.covMatrix_multivariateLogNormalMeasure m hpsd, Matrix.of_apply]
  simp only [planarRankOneCov_apply]; congr 2; ring

end LogNormalEntropy
end InformationTheory
end PaperLib

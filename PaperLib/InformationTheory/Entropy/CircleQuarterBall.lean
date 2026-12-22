module

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Analysis.Normed.Group.AddCircle

import PaperLib.InformationTheory.Entropy.EntropyPowerInequality
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle Quarter-Ball Entropy Power Inequality and Uniform-Smoothing Contraction

This module develops reusable circle information-theory infrastructure on `AddCircle T` (`T > 0`)
against normalized Haar probability measure `μ_T = Measure.addHaarProbMeasure (AddCircle T)`, under
standard Lean axioms:

1. **Circle geometry and rescaling**: the closed quarter-period ball
   `circleQuarterBall T = Metric.closedBall (0 : AddCircle T) (T / 4)` of Haar measure `1 / 2`
   and the topological additive group isomorphism
   `circleScaleEquiv T : AddCircle T ≃ₜ+ AddCircle (1 : ℝ)`.
2. **Circle-to-real differential entropy bridge and EPI**: exact identities relating
   `InformationTheory.diffEntropy` on `(-T / 2, T / 2] ⊂ ℝ` and
   `InformationTheory.haarDiffEntropy (AddCircle T)`, yielding the linearized Shannon--Stam
   entropy power inequality `circle_quarterBall_epi` for densities supported in
   `circleQuarterBall T`.
3. **Quarter-ball uniform smoothing contraction**: exact KL divergence `log 2` of the uniform
   measure on `circleQuarterBall T`, the Hellinger-variance KL-drop inequality
   `hellinger_variance_kl_drop`, the Parseval `L^2` contraction `l2_conv_quarterUniform_le`, and
   the quantitative KL contraction `klDiv_sub_conv_quarterUniform_ge` giving a drop of at least
   `min (3 / 10) (c / 50)` whenever `D_KL(P ‖ μ_T) ≥ c > 0`.

## Main definitions

- `PaperLib.InformationTheory.circleQuarterBall`: closed ball
  `Metric.closedBall (0 : AddCircle T) (T / 4)`.
- `PaperLib.InformationTheory.circleScaleEquiv`: topological additive group isomorphism
  `AddCircle T ≃ₜ+ AddCircle (1 : ℝ)`.
- `PaperLib.InformationTheory.quarterUniformDensity`,
  `PaperLib.InformationTheory.quarterUniformMeasure`: normalized uniform probability density and
  measure on `circleQuarterBall T`.

## Main results

- `PaperLib.InformationTheory.addHaarProbMeasure_circleQuarterBall`
- `PaperLib.InformationTheory.diffEntropy_eq_haarDiffEntropy_map_coe`
- `PaperLib.InformationTheory.haarDiffEntropy_map_coe_eq_diffEntropy_sub_log`
- `PaperLib.InformationTheory.circle_quarterBall_epi`
- `PaperLib.InformationTheory.klDiv_quarterUniformMeasure`
- `PaperLib.InformationTheory.hellinger_variance_kl_drop`
- `PaperLib.InformationTheory.l2_conv_quarterUniform_le`
- `PaperLib.InformationTheory.klDiv_sub_conv_quarterUniform_ge`

## References

- C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27
  (1948), 379--423 and 623--656, doi:10.1002/j.1538-7305.1948.tb01338.x.
- A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control 2 (1959), 101--112, doi:10.1016/s0019-9958(59)90348-1.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.InformationTheory

/-- The closed quarter-period ball `Metric.closedBall (0 : AddCircle T) (T / 4)` of normalized
Haar measure `1 / 2`. -/
@[expose]
noncomputable def circleQuarterBall (T : ℝ) : Set (AddCircle T) :=
  Metric.closedBall (0 : AddCircle T) (T / 4)

/-- Membership characterization for `circleQuarterBall T`. -/
@[simp]
theorem mem_circleQuarterBall {T : ℝ} {x : AddCircle T} :
    x ∈ circleQuarterBall T ↔ ‖x‖ ≤ T / 4 := by
  simp [circleQuarterBall, Metric.mem_closedBall, dist_zero_right]

/-- The canonical topological additive group isomorphism `AddCircle T ≃ₜ+ AddCircle (1 : ℝ)`
given by rescaling by `T⁻¹`. -/
@[expose]
noncomputable def circleScaleEquiv (T : ℝ) [hT : Fact (0 < T)] :
    AddCircle T ≃ₜ+ AddCircle (1 : ℝ) where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples T)
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (AddMonoidHom.mulLeft T⁻¹))
    (fun x hx ↦ by
      rcases hx with ⟨n, rfl⟩
      change ((T⁻¹ * ((n : ℤ) • T) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨n, by simp [zsmul_eq_mul, mul_comm, hT.out.ne']⟩)
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples T)).comp (AddMonoidHom.mulLeft T))
    (fun x hx ↦ by
      rcases hx with ⟨n, rfl⟩
      change ((T * ((n : ℤ) • (1 : ℝ)) : ℝ) : AddCircle T) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨n, by simp [zsmul_eq_mul, mul_comm]⟩)
  left_inv x := QuotientAddGroup.induction_on x fun r ↦ by
    change ((T * (T⁻¹ * r) : ℝ) : AddCircle T) = (r : AddCircle T)
    rw [← mul_assoc, mul_inv_cancel₀ hT.out.ne', one_mul]
  right_inv x := QuotientAddGroup.induction_on x fun r ↦ by
    change ((T⁻¹ * (T * r) : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
    rw [← mul_assoc, inv_mul_cancel₀ hT.out.ne', one_mul]
  map_add' x y := QuotientAddGroup.induction_on x fun a ↦
    QuotientAddGroup.induction_on y fun b ↦ by
      change ((T⁻¹ * (a + b) : ℝ) : AddCircle (1 : ℝ)) =
        ((T⁻¹ * a : ℝ) : AddCircle (1 : ℝ)) + ((T⁻¹ * b : ℝ) : AddCircle (1 : ℝ))
      rw [mul_add]; rfl
  continuous_toFun := by
    change Continuous (Quotient.lift _ _)
    exact Continuous.quotient_lift ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_const.mul continuous_id)) _
  continuous_invFun := by
    change Continuous (Quotient.lift _ _)
    exact Continuous.quotient_lift ((AddCircle.continuous_mk' T).comp
      (continuous_const.mul continuous_id)) _

/-- Action of `circleScaleEquiv T` on representatives `(r : AddCircle T)`. -/
theorem circleScaleEquiv_coe (T : ℝ) [Fact (0 < T)] (r : ℝ) :
    circleScaleEquiv T (r : AddCircle T) = ((T⁻¹ * r : ℝ) : AddCircle (1 : ℝ)) := rfl

/-! ### Section 1: Circle geometry and density-measure relative entropy -/

private noncomputable abbrev μT (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T) :=
  Measure.addHaarProbMeasure (AddCircle T)

private lemma addHaarProbMeasure_addCircle_eq_haarAddCircle (T : ℝ) [Fact (0 < T)] :
    μT T = AddCircle.haarAddCircle :=
  (Measure.eq_addHaarProbMeasure_of_isAddLeftInvariant AddCircle.haarAddCircle).symm

/-- For every `T > 0`, the closed quarter-period ball `circleQuarterBall T` has normalized Haar
measure `1 / 2`. -/
theorem addHaarProbMeasure_circleQuarterBall (T : ℝ) [hT : Fact (0 < T)] :
    Measure.addHaarProbMeasure (AddCircle T) (circleQuarterBall T) = ENNReal.ofReal (1 / 2) := by
  have hvol : (volume : Measure (AddCircle T)) (circleQuarterBall T) = ENNReal.ofReal (T / 2) := by
    rw [circleQuarterBall, AddCircle.volume_closedBall]
    congr 1; rw [min_eq_right (by linarith [hT.out])]; ring
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ← addHaarProbMeasure_addCircle_eq_haarAddCircle] at hvol
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hT.out).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [hvol, ← ENNReal.ofReal_mul hT.out.le]; congr 1; ring

private lemma measurable_coe_circle (T : ℝ) : Measurable ((↑) : ℝ → AddCircle T) :=
  (AddCircle.continuous_mk' T : Continuous ((↑) : ℝ → AddCircle T)).measurable

private lemma measurePreserving_sub_left_circle {T : ℝ} [Fact (0 < T)] (x : AddCircle T) :
    MeasurePreserving (fun y : AddCircle T ↦ x - y) (μT T) (μT T) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (μT T) x).comp (Measure.measurePreserving_neg (μT T))

private lemma integral_sub_left_circle {T : ℝ} [Fact (0 < T)] (g : AddCircle T → ℝ)
    (x : AddCircle T) : ∫ y, g (x - y) ∂(μT T) = ∫ y, g y ∂(μT T) :=
  (measurePreserving_sub_left_circle x).integral_comp
    (MeasurableEquiv.subLeft x).measurableEmbedding g

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_int : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hf_int; norm_num at hf_int

private lemma integrable_sqrt_of_integrable {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_i : Integrable f (μT T)) :
    Integrable (fun x ↦ Real.sqrt (f x)) (μT T) := by
  refine (hf_i.add (integrable_const (1 : ℝ))).mono'
    (Real.continuous_sqrt.measurable.comp hf_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simp only [Pi.add_apply]
  nlinarith [Real.sq_sqrt (hf_nn x), sq_nonneg (Real.sqrt (f x) - 1)]

/-- `μ_T.withDensity (ENNReal.ofReal ∘ f)` is a probability measure for any nonnegative density
`f` on `AddCircle T` with `∫ f dμ_T = 1`. -/
theorem isProbabilityMeasure_withDensity_circle {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1) :
    IsProbabilityMeasure ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hf_int)
      (ae_of_all _ hf_nn), hf_int, ENNReal.ofReal_one]⟩

private lemma klDiv_withDensity_eq_lintegral_klFun {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(μT T) = 1) :
    klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) =
      ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂(μT T) := by
  classical
  have : IsProbabilityMeasure ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have hac := withDensity_absolutelyContinuous (μT T) (fun x ↦ ENNReal.ofReal (f x))
  rw [klDiv_eq_lintegral_klFun, ite_eq_left_iff.mpr fun h ↦ absurd hac h]
  refine lintegral_congr_ae <| (Measure.rnDeriv_withDensity (μT T) hf_meas.ennreal_ofReal).mono ?_
  intro x hx; dsimp only; rw [hx, ENNReal.toReal_ofReal (hf_nn x)]

private lemma integrable_klFun_of_klDiv_ne_top {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(μT T) = 1)
    (hfin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤) :
    Integrable (fun x ↦ klFun (f x)) (μT T) := by
  rw [klDiv_withDensity_eq_lintegral_klFun hf_meas hf_nn hf_int] at hfin
  refine ⟨(measurable_klFun.comp hf_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ klFun_nonneg (hf_nn x))]; exact hfin.lt_top

/-- Integrability of `f * log f` against `μ_T` when the induced density measure has finite
relative entropy. -/
theorem integrable_mul_log_of_klDiv_ne_top_circle {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hfin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤) :
    Integrable (fun x ↦ f x * Real.log (f x)) (Measure.addHaarProbMeasure (AddCircle T)) := by
  rw [show (fun x ↦ f x * Real.log (f x)) = fun x ↦ klFun (f x) + f x - 1 from
    funext fun x ↦ by rw [klFun_apply]; ring]
  exact ((integrable_klFun_of_klDiv_ne_top hf_meas hf_nn hf_int hfin).add
    (integrable_of_integral_eq_one hf_int)).sub (integrable_const 1)

private lemma toReal_klDiv_withDensity_eq_integral_klFun {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(μT T) = 1)
    (hfin : klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤) :
    (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T)).toReal =
      ∫ x, klFun (f x) ∂(μT T) := by
  rw [klDiv_withDensity_eq_lintegral_klFun hf_meas hf_nn hf_int,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_klFun_of_klDiv_ne_top hf_meas hf_nn hf_int hfin)
      (ae_of_all _ fun x ↦ klFun_nonneg (hf_nn x)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ klFun_nonneg (hf_nn x))]

/-- Exact formula `(klDiv P μ_T).toReal = ∫ f * log f dμ_T` for a density-induced measure
`P = f dμ_T` of finite relative entropy. -/
theorem toReal_klDiv_withDensity_eq_integral_mul_log_circle {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hfin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤) :
    (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T))).toReal =
      ∫ x, f x * Real.log (f x) ∂(Measure.addHaarProbMeasure (AddCircle T)) := by
  rw [toReal_klDiv_withDensity_eq_integral_klFun hf_meas hf_nn hf_int hfin]
  have h1 := integrable_mul_log_of_klDiv_ne_top_circle hf_meas hf_nn hf_int hfin
  have h1c : Integrable (fun x ↦ f x * Real.log (f x) + 1) (μT T) := h1.add (integrable_const 1)
  have hsub := integral_sub h1c (integrable_of_integral_eq_one hf_int)
  rw [show (fun x ↦ klFun (f x)) = fun x ↦ (f x * Real.log (f x) + 1) - f x from
      funext fun x ↦ klFun_apply (f x)]
  rw [hsub, integral_add h1 (integrable_const 1), integral_const, probReal_univ, one_smul, hf_int]
  ring

private lemma klDiv_withDensity_ne_top_of_integrable_mul_log {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(μT T) = 1)
    (hint : Integrable (fun x ↦ f x * Real.log (f x)) (μT T)) :
    klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (f x)) (μT T) ≠ ⊤ := by
  have hkl : Integrable (fun x ↦ klFun (f x)) (μT T) :=
    (show (fun x ↦ klFun (f x)) = fun x ↦ f x * Real.log (f x) + 1 - f x from
      funext fun x ↦ klFun_apply (f x)) ▸
    (hint.add (integrable_const 1)).sub (integrable_of_integral_eq_one hf_int)
  rw [klDiv_withDensity_eq_lintegral_klFun hf_meas hf_nn hf_int,
    ← ofReal_integral_eq_lintegral_ofReal hkl (ae_of_all _ fun x ↦ klFun_nonneg (hf_nn x))]
  exact ENNReal.ofReal_ne_top

/-- Conditioning a finite-KL circle probability density `f` on a measurable set `E` of positive
mass `m = ∫_E f dμ_T` yields a probability density `m⁻¹ · 1_E · f` with finite relative entropy
satisfying `m * D_KL(P_E ‖ μ_T) = ∫_E f log f dμ_T - m log m`. -/
theorem klDiv_restricted_density_circle {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    {E : Set (AddCircle T)} (hE : MeasurableSet E)
    (hm_pos : 0 < ∫ x in E, f x ∂(Measure.addHaarProbMeasure (AddCircle T))) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let m := ∫ x in E, f x ∂μ
    let fE : AddCircle T → ℝ := fun x ↦ m⁻¹ * E.indicator f x
    let PE := μ.withDensity fun x ↦ ENNReal.ofReal (fE x)
    Measurable fE ∧ (∀ x, 0 ≤ fE x) ∧ (∫ x, fE x ∂μ = 1) ∧ klDiv PE μ ≠ ⊤ ∧
      m * (klDiv PE μ).toReal =
        (∫ x in E, f x * Real.log (f x) ∂μ) - m * Real.log m := by
  intro μ m fE PE
  have hf_i := integrable_of_integral_eq_one hf_int
  have hml_f := integrable_mul_log_of_klDiv_ne_top_circle hf_meas hf_nn hf_int hf_fin
  have hfE_m : Measurable fE := (hf_meas.indicator hE).const_mul _
  have hfE_nn : ∀ x, 0 ≤ fE x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (indicator_nonneg (fun y _ ↦ hf_nn y) x)
  have hfE_int : ∫ x, fE x ∂μ = 1 := by
    simp only [fE, integral_const_mul, integral_indicator hE]; exact inv_mul_cancel₀ hm_pos.ne'
  have hmlE_eq : (fun x ↦ fE x * Real.log (fE x)) =
      fun x ↦ m⁻¹ * E.indicator (fun y ↦ f y * Real.log (f y)) x +
        (m⁻¹ * Real.log m⁻¹) * E.indicator f x := funext fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [fE, indicator_of_mem hx]
      rcases (hf_nn x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_mul (inv_ne_zero hm_pos.ne') hpos.ne']; ring
    · simp [fE, indicator_of_notMem hx]
  have hPE_fin : klDiv PE μ ≠ ⊤ := klDiv_withDensity_ne_top_of_integrable_mul_log hfE_m hfE_nn
    hfE_int (hmlE_eq ▸ ((hml_f.indicator hE).const_mul _).add ((hf_i.indicator hE).const_mul _))
  refine ⟨hfE_m, hfE_nn, hfE_int, hPE_fin, ?_⟩
  rw [toReal_klDiv_withDensity_eq_integral_mul_log_circle hfE_m hfE_nn hfE_int hPE_fin, hmlE_eq,
    integral_add ((hml_f.indicator hE).const_mul _) ((hf_i.indicator hE).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hE, integral_indicator hE,
    Real.log_inv]
  calc m * (m⁻¹ * ∫ x in E, f x * Real.log (f x) ∂μ + m⁻¹ * -Real.log m * m)
      = (m * m⁻¹) * (∫ x in E, f x * Real.log (f x) ∂μ) -
          (m * m⁻¹) * (m * Real.log m) := by ring
    _ = (∫ x in E, f x * Real.log (f x) ∂μ) - m * Real.log m := by
        rw [mul_inv_cancel₀ hm_pos.ne', one_mul, one_mul]

/-- Splitting a nonnegative linear combination of densities into a nonnegative scalar mixture
of `withDensity` measures on `AddCircle T`. -/
theorem withDensity_add_smul_circle {T : ℝ} [Fact (0 < T)] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f₁ f₂ : AddCircle T → ℝ} (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂) :
    (Measure.addHaarProbMeasure (AddCircle T)).withDensity
        (fun x ↦ ENNReal.ofReal (a * f₁ x + b * f₂ x)) =
      a.toNNReal • ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
        fun x ↦ ENNReal.ofReal (f₁ x)) +
      b.toNNReal • ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
        fun x ↦ ENNReal.ofReal (f₂ x)) := by
  ext s hs
  rw [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
    withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    show (fun x ↦ ENNReal.ofReal (a * f₁ x + b * f₂ x)) =
        fun x ↦ ENNReal.ofReal a * ENNReal.ofReal (f₁ x) +
          ENNReal.ofReal b * ENNReal.ofReal (f₂ x) from funext fun x ↦ by
      rw [ENNReal.ofReal_add (mul_nonneg ha (hf₁ x)) (mul_nonneg hb (hf₂ x)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb],
    lintegral_add_left (hf₁_m.ennreal_ofReal.const_mul _),
    lintegral_const_mul _ hf₁_m.ennreal_ofReal, lintegral_const_mul _ hf₂_m.ennreal_ofReal]; rfl

/-- Splitting a density measure on `AddCircle T` along a measurable partition `{E, Eᶜ}`. -/
theorem withDensity_indicator_split_circle {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {E : Set (AddCircle T)}
    (hE : MeasurableSet E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Measure.addHaarProbMeasure (AddCircle T)).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      a.toNNReal • ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
        fun x ↦ ENNReal.ofReal (a⁻¹ * E.indicator f x)) +
      b.toNNReal • ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
        fun x ↦ ENNReal.ofReal (b⁻¹ * Eᶜ.indicator f x)) := by
  rw [show (fun x ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ENNReal.ofReal (a * (a⁻¹ * E.indicator f x) + b * (b⁻¹ * Eᶜ.indicator f x)) from by
    funext x; congr 1
    by_cases hx : x ∈ E
    · have hxc : x ∉ Eᶜ := not_not.mpr hx
      simp only [indicator_of_mem hx, indicator_of_notMem hxc, mul_zero, add_zero]
      field_simp [ha.ne']
    · have hxc : x ∈ Eᶜ := hx
      simp only [indicator_of_notMem hx, indicator_of_mem hxc, mul_zero, zero_add]
      field_simp [hb.ne']]
  exact withDensity_add_smul_circle ha.le hb.le
    (fun x ↦ mul_nonneg (inv_nonneg.mpr ha.le) (indicator_nonneg (fun y _ ↦ hf_nn y) x))
    (fun x ↦ mul_nonneg (inv_nonneg.mpr hb.le) (indicator_nonneg (fun y _ ↦ hf_nn y) x))
    ((hf_meas.indicator hE).const_mul _) ((hf_meas.indicator hE.compl).const_mul _)

/-! ### Section 2: Circle-to-Real Shannon--Stam Entropy Power Inequality on `[-T / 4, T / 4]` -/

private lemma mem_circleQuarterBall_iff_mem_Icc {T : ℝ} [hT : Fact (0 < T)] {x : ℝ}
    (hx : x ∈ Ioc (-T / 2) (T / 2)) :
    (x : AddCircle T) ∈ circleQuarterBall T ↔ x ∈ Icc (-T / 4) (T / 4) := by
  have hnorm : ‖(x : AddCircle T)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff T hT.out.ne').mpr <| by
      rw [abs_of_pos hT.out]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  simp only [circleQuarterBall, Metric.mem_closedBall, dist_zero_right, hnorm, mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **Circle-to-real differential entropy identity on `AddCircle (1 : ℝ)`**: for any probability
measure `Q` on `ℝ` supported in `(-1 / 2, 1 / 2]` whose pushforward to `AddCircle (1 : ℝ)` has
finite relative entropy against normalized Haar measure, `diffEntropy Q` equals
`haarDiffEntropy (AddCircle (1 : ℝ)) (Q.map ↑)`. -/
theorem diffEntropy_eq_haarDiffEntropy_map_coe
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hsupp : Q (Ioc (-1 / 2 : ℝ) (1 / 2))ᶜ = 0)
    (hfin : klDiv (Q.map ((↑) : ℝ → AddCircle (1 : ℝ)))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤) :
    diffEntropy Q = haarDiffEntropy (AddCircle (1 : ℝ)) (Q.map ((↑) : ℝ → AddCircle (1 : ℝ))) := by
  set I : Set ℝ := Ioc (-1 / 2 : ℝ) (1 / 2); set μI : Measure ℝ := (volume : Measure ℝ).restrict I
  have hI : MeasurableSet I := measurableSet_Ioc
  have : IsProbabilityMeasure μI := ⟨by simp [μI, I, Real.volume_Ioc]; norm_num⟩
  have hcoe := measurable_coe_circle (1 : ℝ)
  have : IsProbabilityMeasure (Q.map ((↑) : ℝ → AddCircle (1 : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hcoe.aemeasurable).mpr inferInstance
  have hIeq : Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) = I := by simp [I]; norm_num
  have hmp : μI.map ((↑) : ℝ → AddCircle (1 : ℝ)) = μT 1 := by
    simpa [μI, μT, hIeq, Measure.addHaarProbMeasure_addCircle_one_eq_volume] using
      (AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)).map_eq
  have hkl_eq : klDiv (Q.map ((↑) : ℝ → AddCircle (1 : ℝ))) (μT 1) = klDiv Q μI := by
    refine le_antisymm (hmp ▸ klDiv_map_le Q μI hcoe) ?_
    let e := AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)
    let ψ : AddCircle (1 : ℝ) → ℝ := fun z ↦ (e z : ℝ)
    have hψm : Measurable ψ := measurable_subtypeVal.comp e.measurable
    have hψc : ∀ x ∈ I, ψ (x : AddCircle (1 : ℝ)) = x := fun x hx ↦ by
      change ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x : AddCircle (1 : ℝ))) : ℝ) = x
      rw [AddCircle.equivIoc_coe_eq (hIeq.symm ▸ hx)]
    have hQb : (Q.map ((↑) : ℝ → AddCircle (1 : ℝ))).map ψ = Q := by
      have hae : (ψ ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =ᵐ[Q] id :=
        (ae_iff.mpr hsupp).mono fun x hx ↦ hψc x (by simpa using hx)
      rw [Measure.map_map hψm hcoe, Measure.map_congr hae, Measure.map_id]
    have hμb : (μT 1).map ψ = μI := by
      have hae : (ψ ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =ᵐ[μI] id :=
        (ae_restrict_mem hI).mono fun x hx ↦ hψc x hx
      rw [← hmp, Measure.map_map hψm hcoe, Measure.map_congr hae, Measure.map_id]
    exact (by rw [hQb, hμb] : klDiv Q μI = _).trans_le (klDiv_map_le _ _ hψm)
  have hkl_fin : klDiv Q μI ≠ ⊤ := hkl_eq ▸ hfin
  have hQ_ac : Q ≪ μI := (klDiv_ne_top_iff.mp hkl_fin).1
  have hml_μI :
      Integrable (fun x ↦ (Q.rnDeriv μI x).toReal * Real.log (Q.rnDeriv μI x).toReal) μI := by
    have hklF := (integrable_klFun_rnDeriv_iff hQ_ac).mpr (klDiv_ne_top_iff.mp hkl_fin).2
    rw [show (fun x ↦ (Q.rnDeriv μI x).toReal * Real.log (Q.rnDeriv μI x).toReal) =
      fun x ↦ klFun (Q.rnDeriv μI x).toReal + (Q.rnDeriv μI x).toReal - 1 from
      funext fun x ↦ by rw [klFun_apply]; ring]
    exact (hklF.add Measure.integrable_toReal_rnDeriv).sub (integrable_const 1)
  have hQ_wd : (volume : Measure ℝ).withDensity (I.indicator (Q.rnDeriv μI)) = Q := by
    ext s hs; rw [withDensity_apply _ hs, lintegral_indicator hI, Measure.restrict_restrict hI,
      inter_comm, ← Measure.restrict_restrict hs, ← withDensity_apply _ hs,
      Measure.withDensity_rnDeriv_eq Q μI hQ_ac]
  have hrn_ae : Q.rnDeriv (volume : Measure ℝ) =ᵐ[volume] I.indicator (Q.rnDeriv μI) := by
    have h := Measure.rnDeriv_withDensity (volume : Measure ℝ)
      ((Measure.measurable_rnDeriv Q μI).indicator hI)
    rwa [hQ_wd] at h
  have hml_ae : (fun x ↦ (Q.rnDeriv (volume : Measure ℝ) x).toReal *
        Real.log (Q.rnDeriv (volume : Measure ℝ) x).toReal) =ᵐ[volume]
      I.indicator (fun x ↦ (Q.rnDeriv μI x).toReal * Real.log (Q.rnDeriv μI x).toReal) :=
    hrn_ae.mono fun x hx ↦ by dsimp only; rw [hx]; by_cases hxI : x ∈ I <;> simp [hxI]
  have hrel : relDiffEntropy (volume : Measure ℝ) Q = relDiffEntropy μI Q := by
    rw [relDiffEntropy_of_integrable (hQ_ac.trans Measure.restrict_le_self.absolutelyContinuous)
        (((integrable_indicator_iff hI).mpr hml_μI).congr hml_ae.symm),
      relDiffEntropy_of_integrable hQ_ac hml_μI,
      integral_congr_ae hml_ae, integral_indicator hI]
  rw [diffEntropy_def, hrel, relDiffEntropy_eq_log_measureReal_univ_sub_klDiv, probReal_univ,
    Real.log_one, EReal.coe_zero, zero_sub, measure_univ, inv_one, one_smul, ← hkl_eq,
    haarDiffEntropy_eq_neg_klDiv]

/-- **Circle-to-real differential entropy bridge for general period `T > 0`**: for any probability
measure `Q` on `ℝ` supported in `(-T / 2, T / 2]` whose pushforward to `AddCircle T` has finite
relative entropy against normalized Haar measure, `h_T(Q.map ↑) = h(Q) - log T`. -/
theorem haarDiffEntropy_map_coe_eq_diffEntropy_sub_log
    {T : ℝ} [hT : Fact (0 < T)] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hsupp : Q (Ioc (-T / 2) (T / 2))ᶜ = 0)
    (hfin : klDiv (Q.map ((↑) : ℝ → AddCircle T))
      (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤) :
    haarDiffEntropy (AddCircle T) (Q.map ((↑) : ℝ → AddCircle T)) =
      diffEntropy Q - (Real.log T : EReal) := by
  let s : ℝ → ℝ := fun x ↦ T⁻¹ * x
  have hs_m : Measurable s := measurable_const_mul T⁻¹
  let Q₁ : Measure ℝ := Q.map s
  have : IsProbabilityMeasure Q₁ := (Measure.isProbabilityMeasure_map_iff hs_m.aemeasurable).mpr
    inferInstance
  have hsupp₁ : Q₁ (Ioc (-1 / 2 : ℝ) (1 / 2))ᶜ = 0 := by
    rw [Measure.map_apply hs_m measurableSet_Ioc.compl]
    have hpre : s ⁻¹' (Ioc (-1 / 2 : ℝ) (1 / 2))ᶜ = (Ioc (-T / 2) (T / 2))ᶜ := by
      ext x
      have h1 : -1 / 2 < T⁻¹ * x ↔ -T / 2 < x := by
        rw [show (-1 / 2 : ℝ) = T⁻¹ * (-T / 2) by field_simp [hT.out.ne'],
          mul_lt_mul_iff_of_pos_left (inv_pos.mpr hT.out)]
      have h2 : T⁻¹ * x ≤ 1 / 2 ↔ x ≤ T / 2 := by
        rw [show (1 / 2 : ℝ) = T⁻¹ * (T / 2) by field_simp [hT.out.ne'],
          mul_le_mul_iff_of_pos_left (inv_pos.mpr hT.out)]
      change ¬(-1 / 2 < s x ∧ s x ≤ 1 / 2) ↔ ¬(-T / 2 < x ∧ x ≤ T / 2)
      exact not_congr (and_congr h1 h2)
    rwa [hpre]
  have hcoe₁ := measurable_coe_circle (1 : ℝ)
  have hcoeT := measurable_coe_circle T
  have he_m : Measurable (circleScaleEquiv T) := (circleScaleEquiv T).continuous.measurable
  have hmap_eq : Q₁.map ((↑) : ℝ → AddCircle (1 : ℝ)) =
      (Q.map ((↑) : ℝ → AddCircle T)).map (circleScaleEquiv T) := by
    rw [Measure.map_map hcoe₁ hs_m, Measure.map_map he_m hcoeT]; rfl
  have : IsProbabilityMeasure (Q.map ((↑) : ℝ → AddCircle T)) :=
    (Measure.isProbabilityMeasure_map_iff hcoeT.aemeasurable).mpr inferInstance
  have hkl₁ : klDiv (Q₁.map ((↑) : ℝ → AddCircle (1 : ℝ)))
        (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) =
      klDiv (Q.map ((↑) : ℝ → AddCircle T)) (Measure.addHaarProbMeasure (AddCircle T)) := by
    rw [hmap_eq, ← Measure.map_addHaarProbMeasure_continuousAddEquiv (circleScaleEquiv T)]
    exact klDiv_map_measurableEquiv _ _ (circleScaleEquiv T).toHomeomorph.toMeasurableEquiv
  have hfin₁ : klDiv (Q₁.map ((↑) : ℝ → AddCircle (1 : ℝ))) (μT 1) ≠ ⊤ := hkl₁ ▸ hfin
  have hE₁ := diffEntropy_eq_haarDiffEntropy_map_coe Q₁ hsupp₁ hfin₁
  have hhaar_eq : haarDiffEntropy (AddCircle (1 : ℝ)) (Q₁.map ((↑) : ℝ → AddCircle (1 : ℝ))) =
      haarDiffEntropy (AddCircle T) (Q.map ((↑) : ℝ → AddCircle T)) := by
    have : IsProbabilityMeasure (Q₁.map ((↑) : ℝ → AddCircle (1 : ℝ))) :=
      (Measure.isProbabilityMeasure_map_iff hcoe₁.aemeasurable).mpr inferInstance
    rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv, hkl₁]
  have hdiff₁ : diffEntropy Q₁ = diffEntropy Q - (Real.log T : EReal) := by
    rw [show Q₁ = Q.map (fun x : ℝ ↦ T⁻¹ * x) from rfl,
      diffEntropy_map_const_mul (inv_ne_zero hT.out.ne'), abs_of_pos (inv_pos.mpr hT.out),
      Real.log_inv, EReal.coe_neg, sub_eq_add_neg]
  rw [← hhaar_eq, ← hE₁, hdiff₁]

/-- **Circle quarter-ball Shannon--Stam entropy power inequality**: for `T > 0` and probability
densities `u, v : AddCircle T → ℝ` supported inside `circleQuarterBall T` with finite relative
entropy against normalized Haar measure `μ_T`,
`D_KL(Pu ∗ Pv ‖ μ_T) ≤ (D_KL(Pu ‖ μ_T) + D_KL(Pv ‖ μ_T)) / 2 - log 2 / 2`. -/
theorem circle_quarterBall_epi {T : ℝ} [hT : Fact (0 < T)] {u v : AddCircle T → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_int : ∫ x, u x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hv_int : ∫ x, v x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hu_supp : ∀ x, x ∉ circleQuarterBall T → u x = 0)
    (hv_supp : ∀ x, x ∉ circleQuarterBall T → v x = 0)
    (hu_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (u x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hv_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (v x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let Pu := μ.withDensity fun x ↦ ENNReal.ofReal (u x)
    let Pv := μ.withDensity fun x ↦ ENNReal.ofReal (v x)
    (klDiv (Pu ∗ Pv) μ).toReal ≤ ((klDiv Pu μ).toReal + (klDiv Pv μ).toReal) / 2 -
      Real.log 2 / 2 := by
  intro μ Pu Pv
  have : IsProbabilityMeasure Pu := isProbabilityMeasure_withDensity_circle hu_nn hu_int
  have : IsProbabilityMeasure Pv := isProbabilityMeasure_withDensity_circle hv_nn hv_int
  set J : Set ℝ := Icc (-T / 4) (T / 4); set I : Set ℝ := Ioc (-T / 2) (T / 2)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hJI : J ⊆ I := fun x hx ↦ ⟨by linarith [hx.1, hT.out], by linarith [hx.2, hT.out]⟩
  have hcoe := measurable_coe_circle T
  have hIeq : Ioc (-T / 2) (-T / 2 + T) = I := by simp only [I]; ring_nf
  let lift : (AddCircle T → ℝ) → (ℝ → ℝ) :=
    fun w ↦ J.indicator (fun x ↦ T⁻¹ * w (x : AddCircle T))
  have hlift : ∀ (w : AddCircle T → ℝ),
      (∀ x, 0 ≤ w x) → (∫ x, w x ∂μ = 1) → (∀ x, x ∉ circleQuarterBall T → w x = 0) →
      let Pw := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
      let PwR := (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (lift w x)
      PwR Jᶜ = 0 ∧ PwR Iᶜ = 0 ∧ PwR.map ((↑) : ℝ → AddCircle T) = Pw ∧
        IsProbabilityMeasure PwR ∧ MemLp id 2 PwR := by
    intro w hw_nn hw_int hw_supp Pw PwR
    have hJc : PwR Jᶜ = 0 := by
      rw [withDensity_apply _ hJ.compl]
      exact setLIntegral_eq_zero hJ.compl fun x hx ↦ by simp [lift, indicator_of_notMem hx]
    have hIc : PwR Iᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hJI) hJc
    have heqI : ∀ x ∈ I, lift w x = T⁻¹ * w (x : AddCircle T) := fun x hx ↦ by
      by_cases hxJ : x ∈ J
      · simp [lift, hxJ]
      · simp only [lift, indicator_of_notMem hxJ]
        rw [hw_supp _ fun h ↦ hxJ ((mem_circleQuarterBall_iff_mem_Icc hx).mp h), mul_zero]
    have hmap : PwR.map ((↑) : ℝ → AddCircle T) = Pw := by
      ext s hs
      rw [Measure.map_apply hcoe hs, withDensity_apply _ (hcoe hs), withDensity_apply _ hs]
      have hset : ∫⁻ x in ((↑) : ℝ → AddCircle T) ⁻¹' s,
            ENNReal.ofReal (lift w x) ∂(volume : Measure ℝ) =
          ENNReal.ofReal T⁻¹ * ∫⁻ x in I,
            (s.indicator (fun y ↦ ENNReal.ofReal (w y))) (x : AddCircle T)
              ∂(volume : Measure ℝ) := by
        rw [← lintegral_indicator (hcoe hs), ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_const_mul' (ENNReal.ofReal T⁻¹) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxI : x ∈ I
        · rw [indicator_of_mem hxI]
          by_cases hxs : (x : AddCircle T) ∈ s
          · simp [hxs, heqI x hxI, ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le)]
          · simp [hxs]
        · have hxJ : x ∉ J := fun h ↦ hxI (hJI h)
          rw [indicator_of_notMem hxI, mul_zero]
          by_cases hxs : (x : AddCircle T) ∈ s <;> simp [lift, hxJ, hxs]
      have hpre := AddCircle.lintegral_preimage T (-T / 2)
        (s.indicator fun y ↦ ENNReal.ofReal (w y))
      rw [hIeq] at hpre
      rw [hset, hpre, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le),
        inv_mul_cancel₀ hT.out.ne', ENNReal.ofReal_one, one_mul,
        ← addHaarProbMeasure_addCircle_eq_haarAddCircle, lintegral_indicator hs]
    have hprob : IsProbabilityMeasure PwR := by
      have : IsProbabilityMeasure Pw := isProbabilityMeasure_withDensity_circle hw_nn hw_int
      exact ⟨by
        rw [show PwR Set.univ = (PwR.map ((↑) : ℝ → AddCircle T)) Set.univ by
          rw [Measure.map_apply hcoe MeasurableSet.univ, preimage_univ], hmap, measure_univ]⟩
    have hmem2 : MemLp id 2 PwR := MemLp.of_bound aestronglyMeasurable_id (T / 4 : ℝ) <|
      (ae_iff.mpr hJc).mono fun x hx ↦ by
        have hxJ : x ∈ J := by simpa using hx
        rw [id_eq, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hxJ.1], hxJ.2⟩
    exact ⟨hJc, hIc, hmap, hprob, hmem2⟩
  obtain ⟨hPuR_Jc, hPuR_Ic, hPuR_map, _, hPuR_mem2⟩ := hlift u hu_nn hu_int hu_supp
  obtain ⟨hPvR_Jc, hPvR_Ic, hPvR_map, _, hPvR_mem2⟩ := hlift v hv_nn hv_int hv_supp
  set PuR := (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (lift u x)
  set PvR := (volume : Measure ℝ).withDensity fun x ↦ ENNReal.ofReal (lift v x)
  have hconv_map : (PuR ∗ PvR).map ((↑) : ℝ → AddCircle T) = Pu ∗ Pv := by
    change (PuR ∗ PvR).map ((↑) : ℝ → AddCircle T) =
      (μ.withDensity fun x ↦ ENNReal.ofReal (u x)) ∗ (μ.withDensity fun x ↦ ENNReal.ofReal (v x))
    rw [Measure.conv, Measure.conv, Measure.map_map hcoe measurable_add, ← hPuR_map, ← hPvR_map,
      Measure.map_prod_map PuR PvR hcoe hcoe,
      Measure.map_map measurable_add (hcoe.prodMap hcoe)]; congr 1
  have hconv_Icc : (PuR ∗ PvR) (Icc (-T / 2) (T / 2))ᶜ = 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc.compl]
    have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' (Icc (-T / 2) (T / 2))ᶜ ⊆
        (Jᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Jᶜ) := fun ⟨x, y⟩ hxy ↦ by
      by_contra hnot
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
        not_not] at hnot
      exact hxy ⟨by linarith [hnot.1.1, hnot.2.1], by linarith [hnot.1.2, hnot.2.2]⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, Measure.prod_prod, Measure.prod_prod, hPuR_Jc, hPvR_Jc]; simp
  have hconv_ac : PuR ∗ PvR ≪ (volume : Measure ℝ) :=
    Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ by
      rw [Measure.conv, Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
      have hzero : ∀ x : ℝ, PvR (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) = 0 := fun x ↦
        (withDensity_absolutelyContinuous _ _) <| by
          rw [show Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = (-x) +ᵥ s by
            ext y; simp [mem_vadd_set_iff_neg_vadd_mem]]
          rwa [measure_vadd]
      rw [lintegral_congr hzero, lintegral_zero]
  have hconv_Ic : (PuR ∗ PvR) Iᶜ = 0 :=
    measure_mono_null (t := (Icc (-T / 2) (T / 2))ᶜ ∪ {-T / 2})
      (fun x hx ↦ by
        by_cases h1 : x = -T / 2
        · exact Or.inr h1
        · exact Or.inl fun hcc ↦ hx ⟨lt_of_le_of_ne hcc.1 (Ne.symm h1), hcc.2⟩)
      (measure_union_null hconv_Icc (hconv_ac (by simp)))
  have hEu := haarDiffEntropy_map_coe_eq_diffEntropy_sub_log PuR hPuR_Ic (hPuR_map.symm ▸ hu_fin)
  have hEv := haarDiffEntropy_map_coe_eq_diffEntropy_sub_log PvR hPvR_Ic (hPvR_map.symm ▸ hv_fin)
  have hEuv := haarDiffEntropy_map_coe_eq_diffEntropy_sub_log (PuR ∗ PvR) hconv_Ic
    (hconv_map.symm ▸ ne_top_of_le_ne_top hu_fin (klDiv_conv_le_left Pu Pv))
  rw [hPuR_map] at hEu; rw [hPvR_map] at hEv; rw [hconv_map] at hEuv
  have hdiff_toReal : ∀ (Q : Measure ℝ) (P : Measure (AddCircle T)) [IsProbabilityMeasure P],
      haarDiffEntropy (AddCircle T) P = diffEntropy Q - (Real.log T : EReal) →
      klDiv P μ ≠ ⊤ →
      diffEntropy Q ≠ ⊥ ∧ (diffEntropy Q).toReal = (haarDiffEntropy (AddCircle T) P).toReal +
        Real.log T := by
    intro Q P _ hEq hPfin
    have hPbot : haarDiffEntropy (AddCircle T) P ≠ ⊥ := (haarDiffEntropy_ne_bot_iff P).mpr hPfin
    have hPtop : haarDiffEntropy (AddCircle T) P ≠ ⊤ := haarDiffEntropy_ne_top P
    have hQeq : diffEntropy Q = haarDiffEntropy (AddCircle T) P + (Real.log T : EReal) := by
      rw [hEq, EReal.sub_add_cancel]
    have hQbot : diffEntropy Q ≠ ⊥ := by
      rw [hQeq, ne_eq, EReal.add_eq_bot_iff]
      rintro (h | h) <;> [exact hPbot h; exact EReal.coe_ne_bot _ h]
    refine ⟨hQbot, ?_⟩
    rw [hQeq, EReal.toReal_add hPtop hPbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  obtain ⟨hu_bot, hu_tr⟩ := hdiff_toReal PuR Pu hEu hu_fin
  obtain ⟨hv_bot, hv_tr⟩ := hdiff_toReal PvR Pv hEv hv_fin
  obtain ⟨_, huv_tr⟩ := hdiff_toReal (PuR ∗ PvR) (Pu ∗ Pv) hEuv
    (ne_top_of_le_ne_top hu_fin (klDiv_conv_le_left Pu Pv))
  have hepi := linear_diffEntropy_le_conv hPuR_mem2 hPvR_mem2 hu_bot hv_bot
    (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [hu_tr, hv_tr, huv_tr, toReal_haarDiffEntropy (Pu ∗ Pv), toReal_haarDiffEntropy Pu,
    toReal_haarDiffEntropy Pv, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hepi
  linarith

/-! ### Section 3: Quarter-ball uniform smoothing and quantitative KL contraction -/

/-- Normalized uniform probability density `2 * 1_{circleQuarterBall T}` on `AddCircle T`
against normalized Haar measure `μ_T`. -/
@[expose]
noncomputable def quarterUniformDensity (T : ℝ) : AddCircle T → ℝ :=
  (circleQuarterBall T).indicator fun _ ↦ (2 : ℝ)

/-- Uniform probability measure on `circleQuarterBall T` inside `AddCircle T`. -/
@[expose]
noncomputable def quarterUniformMeasure (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T) :=
  (Measure.addHaarProbMeasure (AddCircle T)).withDensity
    fun x ↦ ENNReal.ofReal (quarterUniformDensity T x)

/-- `quarterUniformDensity T` is Borel measurable. -/
@[fun_prop]
theorem measurable_quarterUniformDensity (T : ℝ) : Measurable (quarterUniformDensity T) :=
  measurable_const.indicator Metric.isClosed_closedBall.measurableSet

/-- `quarterUniformDensity T` equals `2` on `circleQuarterBall T`. -/
@[simp]
theorem quarterUniformDensity_of_mem {T : ℝ} {x : AddCircle T} (hx : x ∈ circleQuarterBall T) :
    quarterUniformDensity T x = 2 := by
  simp [quarterUniformDensity, hx]

/-- `quarterUniformDensity T` vanishes outside `circleQuarterBall T`. -/
@[simp]
theorem quarterUniformDensity_of_notMem {T : ℝ} {x : AddCircle T} (hx : x ∉ circleQuarterBall T) :
    quarterUniformDensity T x = 0 := by
  simp [quarterUniformDensity, hx]

/-- `quarterUniformDensity T` is everywhere nonnegative. -/
theorem quarterUniformDensity_nonneg (T : ℝ) (x : AddCircle T) :
    0 ≤ quarterUniformDensity T x :=
  indicator_nonneg (fun _ _ ↦ by norm_num) x

/-- `quarterUniformDensity T` is everywhere at most `2`. -/
theorem quarterUniformDensity_le_two (T : ℝ) (x : AddCircle T) :
    quarterUniformDensity T x ≤ 2 := by
  by_cases hx : x ∈ circleQuarterBall T <;> simp [quarterUniformDensity, hx]

/-- `quarterUniformDensity T` integrates to `1` against normalized Haar measure `μ_T`. -/
theorem integral_quarterUniformDensity (T : ℝ) [Fact (0 < T)] :
    ∫ x, quarterUniformDensity T x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1 := by
  have hB : MeasurableSet (circleQuarterBall T) := Metric.isClosed_closedBall.measurableSet
  rw [quarterUniformDensity, integral_indicator hB, setIntegral_const, smul_eq_mul, Measure.real,
    addHaarProbMeasure_circleQuarterBall, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- `quarterUniformMeasure T` is a probability measure on `AddCircle T`. -/
theorem isProbabilityMeasure_quarterUniformMeasure (T : ℝ) [Fact (0 < T)] :
    IsProbabilityMeasure (quarterUniformMeasure T) :=
  isProbabilityMeasure_withDensity_circle (quarterUniformDensity_nonneg T)
    (integral_quarterUniformDensity T)

/-- Exact relative entropy `D_KL(quarterUniformMeasure T ‖ μ_T) = log 2`. -/
theorem klDiv_quarterUniformMeasure (T : ℝ) [Fact (0 < T)] :
    klDiv (quarterUniformMeasure T) (Measure.addHaarProbMeasure (AddCircle T)) =
      ENNReal.ofReal (Real.log 2) := by
  have hB : MeasurableSet (circleQuarterBall T) := Metric.isClosed_closedBall.measurableSet
  have hml : (fun x ↦ quarterUniformDensity T x * Real.log (quarterUniformDensity T x)) =
      (circleQuarterBall T).indicator (fun _ ↦ 2 * Real.log 2) := by
    ext x; by_cases hx : x ∈ circleQuarterBall T <;> simp [quarterUniformDensity, hx]
  have hfin : klDiv (quarterUniformMeasure T) (μT T) ≠ ⊤ :=
    klDiv_withDensity_ne_top_of_integrable_mul_log (measurable_quarterUniformDensity T)
      (quarterUniformDensity_nonneg T) (integral_quarterUniformDensity T)
      (hml ▸ (integrable_const _).indicator hB)
  have hval := toReal_klDiv_withDensity_eq_integral_mul_log_circle
    (measurable_quarterUniformDensity T) (quarterUniformDensity_nonneg T)
    (integral_quarterUniformDensity T) hfin
  rw [hml, integral_indicator hB, setIntegral_const, smul_eq_mul, Measure.real,
    addHaarProbMeasure_circleQuarterBall, ENNReal.toReal_ofReal (by norm_num)] at hval
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal (by
    change (klDiv ((μT T).withDensity fun x ↦ ENNReal.ofReal (quarterUniformDensity T x))
      (μT T)).toReal = _
    linarith)

private lemma measurable_conv_quarterUniform {T : ℝ} [Fact (0 < T)] {g : AddCircle T → ℝ}
    (hg : Measurable g) :
    Measurable fun x ↦ ∫ y, g (x - y) * quarterUniformDensity T y ∂(Measure.addHaarProbMeasure
      (AddCircle T)) :=
  ((hg.comp measurable_sub).mul ((measurable_quarterUniformDensity T).comp
    measurable_snd)).stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_sub_mul_quarterUniform {T : ℝ} [Fact (0 < T)] {g : AddCircle T → ℝ}
    (hg : Integrable g (μT T)) (x : AddCircle T) :
    Integrable (fun y ↦ g (x - y) * quarterUniformDensity T y) (μT T) := by
  have hsub := (measurePreserving_sub_left_circle x).integrable_comp_of_integrable hg
  refine (hsub.norm.const_mul 2).mono'
    (hsub.aestronglyMeasurable.mul
      (measurable_quarterUniformDensity T).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  simp only [Function.comp_def, norm_mul, Real.norm_of_nonneg (quarterUniformDensity_nonneg T y)]
  nlinarith [norm_nonneg (g (x - y)), quarterUniformDensity_le_two T y]

private lemma integrable_prod_sub_mul_quarterUniform {T : ℝ} [Fact (0 < T)] {g : AddCircle T → ℝ}
    (hg : Integrable g (μT T)) :
    Integrable (fun p : AddCircle T × AddCircle T ↦
        g (p.1 - p.2) * quarterUniformDensity T p.2) ((μT T).prod (μT T)) := by
  have hshear : MeasurePreserving (fun p : AddCircle T × AddCircle T ↦
      (p.1 - p.2, p.2)) ((μT T).prod (μT T)) ((μT T).prod (μT T)) :=
    (measurePreserving_addShear (G := AddCircle T)).symm
  exact hshear.integrable_comp_of_integrable
    (hg.mul_prod (integrable_of_integral_eq_one (integral_quarterUniformDensity T)))

private lemma integral_conv_quarterUniform {T : ℝ} [Fact (0 < T)] {g : AddCircle T → ℝ}
    (hg : Integrable g (μT T)) :
    ∫ x, (∫ y, g (x - y) * quarterUniformDensity T y ∂(μT T)) ∂(μT T) = ∫ x, g x ∂(μT T) := by
  have hp := integrable_prod_sub_mul_quarterUniform hg
  rw [← integral_prod _ hp, integral_prod_symm _ hp]
  have hinner : ∀ y : AddCircle T,
      ∫ x, g (x - y) * quarterUniformDensity T y ∂(μT T) =
        (∫ x, g x ∂(μT T)) * quarterUniformDensity T y :=
    fun y ↦ by rw [integral_mul_const, integral_sub_right_eq_self g y]
  simp_rw [hinner]; rw [integral_const_mul, integral_quarterUniformDensity, mul_one]

private lemma integrable_sq_conv_quarterUniform {T : ℝ} [Fact (0 < T)] (g : AddCircle T → ℝ)
    (hg_m : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_i : Integrable g (μT T)) :
    Integrable (fun x ↦ (∫ y, g (x - y) * quarterUniformDensity T y ∂(μT T)) ^ 2) (μT T) := by
  set c := ∫ y, g y ∂(μT T)
  have hs_b : ∀ x, |∫ y, g (x - y) * quarterUniformDensity T y ∂(μT T)| ≤ 2 * c := fun x ↦ by
    rw [abs_of_nonneg (integral_nonneg fun y ↦
      mul_nonneg (hg_nn _) (quarterUniformDensity_nonneg T y))]
    have h1 := integral_mono (integrable_sub_mul_quarterUniform hg_i x)
      (((measurePreserving_sub_left_circle x).integrable_comp_of_integrable hg_i).const_mul 2)
      fun y ↦ by
        simp only [Function.comp_def]
        nlinarith [hg_nn (x - y), quarterUniformDensity_le_two T y]
    rw [integral_const_mul] at h1
    simpa [Function.comp_def, integral_sub_left_circle g x] using h1
  refine (integrable_const ((2 * c) ^ 2)).mono'
    ((measurable_conv_quarterUniform hg_m).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hs_b x) 2

private lemma klFun_le_twelve_mul_sq_sqrt_sub_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.exp 10) :
    klFun u ≤ 12 * (Real.sqrt u - 1) ^ 2 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp [klFun_apply]
  set t : ℝ := Real.sqrt u
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
  have ht_sq : t ^ 2 = u := Real.sq_sqrt hu0
  have ht_le : t ≤ Real.exp 5 := by
    rw [← Real.sqrt_sq (Real.exp_pos 5).le,
      show Real.exp 5 ^ 2 = Real.exp 10 by rw [sq, ← Real.exp_add]; norm_num]
    exact Real.sqrt_le_sqrt hu1
  have hkl_eq : klFun u = 2 * t ^ 2 * Real.log t + 1 - t ^ 2 := by
    rw [klFun_apply, ← ht_sq, Real.log_pow]; push_cast; ring
  let q : ℝ → ℝ := fun x ↦ 6 * (x - 1) - x * Real.log x
  let h : ℝ → ℝ := fun x ↦ 12 * (x - 1) ^ 2 - (2 * x ^ 2 * Real.log x + 1 - x ^ 2)
  have hq_d : ∀ x : ℝ, 0 < x → HasDerivAt q (5 - Real.log x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 6 * (y - 1)) 6 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 6
    refine (h1.sub ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne'))).congr_deriv ?_
    simp only [id_eq, one_mul, mul_inv_cancel₀ hx.ne']; ring
  have hq_mono : MonotoneOn q (Ioc 0 (Real.exp 5)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.exp 5))
      (fun x hx ↦ (hq_d x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hq_d x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ioc] at hx; rw [(hq_d x hx.1).deriv]
        linarith [(Real.log_le_log hx.1 hx.2.le).trans_eq (Real.log_exp 5)]
  have h1_mem : (1 : ℝ) ∈ Ioc 0 (Real.exp 5) :=
    ⟨by norm_num, Real.exp_zero.symm.trans_le (Real.exp_le_exp.mpr (by norm_num))⟩
  have hq1 : q 1 = 0 := by simp [q]
  have hh_d : ∀ x : ℝ, 0 < x → HasDerivAt h (4 * q x) x := fun x hx ↦ by
    have h1 := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul 12
    have h2 := (((hasDerivAt_id x).pow 2).const_mul 2).mul (Real.hasDerivAt_log hx.ne')
    refine (h1.sub ((h2.add_const 1).sub ((hasDerivAt_id x).pow 2))).congr_deriv ?_
    simp only [q, id_eq, Pi.pow_apply, Nat.cast_ofNat, mul_one]
    have hcancel : x ^ 2 * x⁻¹ = x := by rw [sq, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
    linarith [show 2 * x ^ 2 * x⁻¹ = 2 * x by linarith]
  have hh_nn : 0 ≤ h t := by
    have hh1 : h 1 = 0 := by simp [h]
    by_cases ht1 : t ≤ 1
    · exact hh1 ▸ (antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun x hx ↦ (hh_d x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hh_d x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ioc] at hx; rw [(hh_d x hx.1).deriv]
          linarith [hq1 ▸ hq_mono ⟨hx.1, hx.2.le.trans h1_mem.2⟩ h1_mem hx.2.le])
        ⟨ht_pos, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
    · push Not at ht1
      exact hh1 ▸ (monotoneOn_of_deriv_nonneg (convex_Icc 1 (Real.exp 5))
        (fun x hx ↦ (hh_d x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hh_d x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hh_d x (by linarith [hx.1])).deriv]
          linarith [hq1 ▸ hq_mono h1_mem ⟨by linarith [hx.1], hx.2.le⟩ hx.1.le])
        ⟨le_rfl, h1_mem.2⟩ ⟨ht1.le, ht_le⟩ ht1.le
  rw [hkl_eq]; dsimp only [h] at hh_nn; linarith

private lemma two_mul_sub_sqrt_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    2 * (a - Real.sqrt a * Real.sqrt b) ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  set t : ℝ := Real.sqrt (a / b)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos ha_pos hb)
  have ht_sq : t ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha hb.le)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * b * t ^ 2)
  have hbt2 : b * t ^ 2 = a := by rw [ht_sq, mul_div_cancel₀ _ hb.ne']
  have hbt : b * t = Real.sqrt a * Real.sqrt b := by
    rw [show t = Real.sqrt a / Real.sqrt b from Real.sqrt_div ha b]
    field_simp [(Real.sqrt_pos.mpr hb).ne']; exact (Real.sq_sqrt hb.le).symm
  rw [show 2 * b * t ^ 2 * (t⁻¹ - 1) = 2 * (b * t) - 2 * (b * t ^ 2) by field_simp [ht_pos.ne'],
    show 2 * b * t ^ 2 * -Real.log t = -(b * t ^ 2) * (2 * Real.log t) by ring, hbt2, hbt] at hmul
  rw [show Real.log (a / b) = 2 * Real.log t by rw [← ht_sq, Real.log_pow]; push_cast; ring]
  linarith

private lemma conv_quarterUniformMeasure_eq_withDensity {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂(μT T) = 1) :
    let P := (μT T).withDensity fun x ↦ ENNReal.ofReal (f x)
    let h : AddCircle T → ℝ := fun x ↦ ∫ y, f (x - y) * quarterUniformDensity T y ∂(μT T)
    Measurable h ∧ (∀ x, 0 ≤ h x) ∧ (∫ x, h x ∂(μT T) = 1) ∧
      P ∗ quarterUniformMeasure T = (μT T).withDensity fun x ↦ ENNReal.ofReal (h x) := by
  intro P h
  have : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure (quarterUniformMeasure T) :=
    isProbabilityMeasure_quarterUniformMeasure T
  have hf_i : Integrable f (μT T) := integrable_of_integral_eq_one hf_int
  have hmeas_h : Measurable h := measurable_conv_quarterUniform hf_meas
  have h_nn : ∀ x, 0 ≤ h x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hf_nn _) (quarterUniformDensity_nonneg T y)
  have hconv_eq : P ∗ quarterUniformMeasure T =
      (μT T).withDensity fun x ↦ ENNReal.ofReal (h x) := by
    ext s hs
    let U := quarterUniformDensity T
    let χ : AddCircle T → ℝ≥0∞ := s.indicator fun _ ↦ 1
    have hUm : Measurable U := measurable_quarterUniformDensity T
    have hχm : Measurable χ := measurable_const.indicator hs
    have hχa : Measurable fun p : AddCircle T × AddCircle T ↦ χ (p.1 + p.2) :=
      hχm.comp measurable_add
    rw [Measure.conv, Measure.map_apply measurable_add hs, withDensity_apply _ hs,
      ← lintegral_indicator_one (measurable_add hs)]
    change ∫⁻ p, χ (p.1 + p.2) ∂(P.prod (quarterUniformMeasure T)) = _
    rw [lintegral_prod _ hχa.aemeasurable]
    have hinner : ∀ x, ∫⁻ y, χ (x + y) ∂(quarterUniformMeasure T) =
        ∫⁻ y, ENNReal.ofReal (U y) * χ (x + y) ∂(μT T) := fun x ↦
      lintegral_withDensity_eq_lintegral_mul (μT T) hUm.ennreal_ofReal
        (hχm.comp (measurable_const.add measurable_id))
    simp_rw [hinner]
    have houter_m : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (U y) * χ (x + y) ∂(μT T) :=
      ((hUm.ennreal_ofReal.comp measurable_snd).mul hχa).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul (μT T) hf_meas.ennreal_ofReal houter_m]
    have hmul_in : ∀ x, ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (U y) * χ (x + y) ∂(μT T) =
        ∫⁻ y, ENNReal.ofReal (f x) * (ENNReal.ofReal (U y) * χ (x + y)) ∂(μT T) := fun x ↦
      (lintegral_const_mul _ (hUm.ennreal_ofReal.mul
        (hχm.comp (measurable_const.add measurable_id)))).symm
    simp_rw [Pi.mul_apply, hmul_in]
    rw [lintegral_lintegral_swap ((hf_meas.ennreal_ofReal.comp measurable_fst).mul
      ((hUm.ennreal_ofReal.comp measurable_snd).mul hχa)).aemeasurable]
    have hshift : ∀ y, ∫⁻ x, ENNReal.ofReal (f x) * (ENNReal.ofReal (U y) * χ (x + y)) ∂(μT T) =
        ∫⁻ z, ENNReal.ofReal (f (z - y)) * (ENNReal.ofReal (U y) * χ z) ∂(μT T) := fun y ↦ by
      simpa [sub_add_cancel] using (lintegral_sub_right_eq_self (μ := μT T)
        (fun z ↦ ENNReal.ofReal (f z) * (ENNReal.ofReal (U y) * χ (z + y))) y).symm
    simp_rw [hshift]
    rw [lintegral_lintegral_swap
      (((hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).mul
        ((hUm.ennreal_ofReal.comp measurable_fst).mul (hχm.comp measurable_snd))).aemeasurable,
      ← lintegral_indicator hs]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzs : z ∈ s
    · simp only [χ, indicator_of_mem hzs, mul_one]
      rw [show (fun y ↦ ENNReal.ofReal (f (z - y)) * ENNReal.ofReal (U y)) =
            fun y ↦ ENNReal.ofReal (f (z - y) * U y) from
          funext fun y ↦ (ENNReal.ofReal_mul (hf_nn _)).symm,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_sub_mul_quarterUniform hf_i z)
          (ae_of_all _ fun y ↦ mul_nonneg (hf_nn _) (quarterUniformDensity_nonneg T y))]
    · simp [χ, indicator_of_notMem hzs]
  exact ⟨hmeas_h, h_nn, (integral_conv_quarterUniform hf_i).trans hf_int, hconv_eq⟩

/-- **Hellinger-variance relative-entropy drop under quarter-ball uniform smoothing**: for any
`T > 0` and probability density `f : AddCircle T → ℝ` with finite relative entropy against `μ_T`,
`1 - ∫ (√f * 2·1_{B(0, T/4)})^2 dμ_T ≤ D_KL(P ‖ μ_T) - D_KL(P ∗ U_T ‖ μ_T)`. -/
theorem hellinger_variance_kl_drop {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let P := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    1 - ∫ x, (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) ^ 2 ∂μ ≤
      (klDiv P μ).toReal - (klDiv (P ∗ quarterUniformMeasure T) μ).toReal := by
  intro μ P
  have : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure (quarterUniformMeasure T) :=
    isProbabilityMeasure_quarterUniformMeasure T
  obtain ⟨hh_meas, hh_nn, hh_int, hconv_eq⟩ :=
    conv_quarterUniformMeasure_eq_withDensity hf_meas hf_nn hf_int
  set h : AddCircle T → ℝ := fun x ↦ ∫ y, f (x - y) * quarterUniformDensity T y ∂μ
  have hconv_fin : klDiv (P ∗ quarterUniformMeasure T) μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf_fin (klDiv_conv_le_left P (quarterUniformMeasure T))
  have hml_f := integrable_mul_log_of_klDiv_ne_top_circle hf_meas hf_nn hf_int hf_fin
  have hml_h := integrable_mul_log_of_klDiv_ne_top_circle hh_meas hh_nn hh_int
    (hconv_eq ▸ hconv_fin)
  have hf_i := integrable_of_integral_eq_one hf_int
  have hh_i := integrable_of_integral_eq_one hh_int
  have hsqrt_i := integrable_sqrt_of_integrable hf_meas hf_nn hf_i
  have hF_int := (integrable_prod_sub_mul_quarterUniform hml_f).integral_prod_left
  have hs_sq_int := integrable_sq_conv_quarterUniform (fun x ↦ Real.sqrt (f x))
    (Real.continuous_sqrt.measurable.comp hf_meas) (fun x ↦ Real.sqrt_nonneg _) hsqrt_i
  have hpt : ∀ x : AddCircle T, h x -
      (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) ^ 2 ≤
      (∫ y, f (x - y) * Real.log (f (x - y)) * quarterUniformDensity T y ∂μ) -
        h x * Real.log (h x) := fun x ↦ by
    have hfy_i := integrable_sub_mul_quarterUniform hf_i x
    have hsq_i := integrable_sub_mul_quarterUniform hsqrt_i x
    have hml_y_i := integrable_sub_mul_quarterUniform hml_f x
    rcases (hh_nn x).eq_or_lt with hx0 | hx_pos
    · have hae0 : (fun y ↦ f (x - y) * quarterUniformDensity T y) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun y ↦ mul_nonneg (hf_nn _) (quarterUniformDensity_nonneg T y)) hfy_i).mp
          hx0.symm
      have hzero : ∀ φ : ℝ → ℝ, φ 0 = 0 →
          ∫ y, φ (f (x - y)) * quarterUniformDensity T y ∂μ = 0 := fun φ hφ0 ↦
        integral_eq_zero_of_ae <| hae0.mono fun y hy ↦ by
          rcases mul_eq_zero.mp hy with hf0 | hU0
          · simp [hf0, hφ0]
          · simp [hU0]
      rw [← hx0, hzero Real.sqrt Real.sqrt_zero, hzero (fun r ↦ r * Real.log r) (by simp)]; simp
    · have hL_i : Integrable (fun y ↦ 2 * (f (x - y) * quarterUniformDensity T y -
          Real.sqrt (h x) * (Real.sqrt (f (x - y)) * quarterUniformDensity T y))) μ :=
        (hfy_i.sub (hsq_i.const_mul _)).const_mul 2
      have hR_i : Integrable (fun y ↦
          f (x - y) * Real.log (f (x - y)) * quarterUniformDensity T y -
          (f (x - y) * quarterUniformDensity T y) * Real.log (h x)) μ :=
        hml_y_i.sub (hfy_i.mul_const _)
      have hint_le := integral_mono hL_i hR_i fun y ↦ by
        have hstep := mul_le_mul_of_nonneg_right
          (two_mul_sub_sqrt_le_mul_log_div (hf_nn (x - y)) hx_pos)
          (quarterUniformDensity_nonneg T y)
        rcases (hf_nn (x - y)).eq_or_lt with hf0 | hf_pos
        · simp [← hf0]
        · rw [Real.log_div hf_pos.ne' hx_pos.ne'] at hstep; linarith
      rw [integral_const_mul, integral_sub hfy_i (hsq_i.const_mul _), integral_const_mul,
        integral_sub hml_y_i (hfy_i.mul_const _), integral_mul_const] at hint_le
      set sx := ∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ
      linarith [hint_le, (by nlinarith [sq_nonneg (Real.sqrt (h x) - sx), Real.sq_sqrt (hh_nn x)] :
        h x - sx ^ 2 ≤ 2 * (h x - Real.sqrt (h x) * sx))]
  have hLHS_i : Integrable (fun x ↦ h x -
      (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) ^ 2) μ := hh_i.sub hs_sq_int
  have hRHS_i : Integrable (fun x ↦
      (∫ y, f (x - y) * Real.log (f (x - y)) * quarterUniformDensity T y ∂μ) -
        h x * Real.log (h x)) μ := hF_int.sub hml_h
  have hint_total := integral_mono hLHS_i hRHS_i hpt
  rw [integral_sub hh_i hs_sq_int, hh_int, integral_sub hF_int hml_h,
    integral_conv_quarterUniform hml_f] at hint_total
  rw [toReal_klDiv_withDensity_eq_integral_mul_log_circle hf_meas hf_nn hf_int hf_fin, hconv_eq,
    toReal_klDiv_withDensity_eq_integral_mul_log_circle hh_meas hh_nn hh_int
      (hconv_eq ▸ hconv_fin)]
  exact hint_total

private lemma norm_fourierCoeff_quarterUniform_le {T : ℝ} [hT : Fact (0 < T)] {n : ℤ} (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeff (fun x : AddCircle T ↦ (quarterUniformDensity T x : ℂ)) n‖ ≤
      2 / Real.pi := by
  have hTpos : 0 < T := hT.out
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n (-T / 2 : ℝ),
    show (-T / 2 : ℝ) + T = T / 2 by ring]
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) / (T : ℂ)
  have hint_eq : ∫ x in (-T / 2 : ℝ)..(T / 2),
        AddCircle.fourier (-n) (x : AddCircle T) • (quarterUniformDensity T x : ℂ) =
      (2 : ℂ) * ∫ x in (-T / 4 : ℝ)..(T / 4), Complex.exp (c * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith : (-T / 2 : ℝ) ≤ T / 2),
      intervalIntegral.integral_of_le (by linarith : (-T / 4 : ℝ) ≤ T / 4),
      ← integral_const_mul]
    conv_rhs => rw [← integral_Icc_eq_integral_Ioc]
    have hsub : Icc (-T / 4 : ℝ) (T / 4) ⊆ Ioc (-T / 2 : ℝ) (T / 2) :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxJ : x ∈ Icc (-T / 4 : ℝ) (T / 4)
    · have hxI := hsub hxJ; have hxA := (mem_circleQuarterBall_iff_mem_Icc hxI).mpr hxJ
      rw [indicator_of_mem hxI, indicator_of_mem hxJ]
      simp only [quarterUniformDensity, indicator_of_mem hxA, smul_eq_mul,
        AddCircle.fourier_coe_apply, c]
      push_cast; rw [mul_comm _ (2 : ℂ)]; congr 2; ring
    · by_cases hxI : x ∈ Ioc (-T / 2 : ℝ) (T / 2)
      · have hxA : (x : AddCircle T) ∉ circleQuarterBall T :=
          fun h ↦ hxJ ((mem_circleQuarterBall_iff_mem_Icc hxI).mp h)
        rw [indicator_of_mem hxI, indicator_of_notMem hxJ]
        simp [quarterUniformDensity, indicator_of_notMem hxA]
      · rw [indicator_of_notMem hxI, indicator_of_notMem hxJ]
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, neg_eq_zero, false_or]
    exact not_or.mpr ⟨hn, hTpos.ne'⟩
  rw [hint_eq, integral_exp_mul_complex hc_ne, norm_smul, Real.norm_of_nonneg
      (one_div_nonneg.mpr hTpos.le), norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hre : ∀ r : ℝ, (c * (r : ℂ)).re = 0 := fun r ↦ by
    have hre1 : (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (r : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    have hc_eq : c * (r : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (r : ℂ)) * ((T⁻¹ : ℝ) : ℂ) := by
      simp only [c, Complex.ofReal_inv]; ring
    rw [hc_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre1, zero_mul, mul_zero,
      sub_zero]
  have hnum : ‖Complex.exp (c * ((T / 4 : ℝ) : ℂ)) - Complex.exp (c * ((-T / 4 : ℝ) : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq <| by
      rw [Complex.norm_exp, Complex.norm_exp, hre, hre, Real.exp_zero]; norm_num
  have hden : 2 * Real.pi / T ≤ ‖c‖ := by
    simp only [c, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hTpos, Complex.norm_I, mul_one, Int.cast_neg, norm_neg,
      Complex.norm_intCast]
    have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hmul : 2 * Real.pi ≤ 2 * Real.pi * |(n : ℝ)| := by nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right hmul hTpos.le
  have hpi : 0 < 2 * Real.pi / T := by positivity
  calc (1 / T) * (2 * (‖Complex.exp (c * ((T / 4 : ℝ) : ℂ)) -
          Complex.exp (c * ((-T / 4 : ℝ) : ℂ))‖ / ‖c‖))
      ≤ (1 / T) * (2 * (2 / (2 * Real.pi / T))) := by gcongr
    _ = 2 / Real.pi := by field_simp [Real.pi_ne_zero, hTpos.ne']

/-- **Fourier `L^2` contraction for quarter-ball uniform smoothing**: for any `T > 0` and
zero-mean square-integrable `v : AddCircle T → ℝ`, convolving `v` with `quarterUniformDensity T`
contracts the `L^2(μ_T)` norm squared by at least `4 / π^2`. -/
theorem l2_conv_quarterUniform_le {T : ℝ} [hT : Fact (0 < T)] {v : AddCircle T → ℝ}
    (hv_meas : Measurable v) (hv_mem2 : MemLp v 2 (Measure.addHaarProbMeasure (AddCircle T)))
    (hv_zero : ∫ x, v x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 0) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let w : AddCircle T → ℝ := fun x ↦ ∫ y, v (x - y) * quarterUniformDensity T y ∂μ
    ∫ x, w x ^ 2 ∂μ ≤ (4 / Real.pi ^ 2) * ∫ x, v x ^ 2 ∂μ := by
  intro μ w
  have hhaar : AddCircle.haarAddCircle (T := T) = μ :=
    (addHaarProbMeasure_addCircle_eq_haarAddCircle T).symm
  have hv_i : Integrable v μ := hv_mem2.integrable one_le_two
  have hvC_mem2 : MemLp (fun x ↦ (v x : ℂ)) 2 (AddCircle.haarAddCircle (T := T)) := by
    rw [hhaar]
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.measurable.comp hv_meas).aestronglyMeasurable).mpr ?_
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mp hv_mem2
  have hwC_mem2 : MemLp (fun x ↦ (w x : ℂ)) 2 (AddCircle.haarAddCircle (T := T)) := by
    rw [hhaar]
    have hwm := Complex.continuous_ofReal.measurable.comp (measurable_conv_quarterUniform hv_meas)
    refine MemLp.of_bound hwm.aestronglyMeasurable
      (2 * ∫ y, |v y| ∂μ) (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |w x| = ‖∫ y, v (x - y) * quarterUniformDensity T y ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖v (x - y) * quarterUniformDensity T y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, 2 * |v (x - y)| ∂μ := integral_mono (integrable_sub_mul_quarterUniform hv_i x).norm
          (((measurePreserving_sub_left_circle x).integrable_comp_of_integrable
            hv_i.abs).const_mul 2) fun y ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (quarterUniformDensity_nonneg T y)]
            nlinarith [abs_nonneg (v (x - y)), quarterUniformDensity_le_two T y]
      _ = 2 * ∫ y, |v y| ∂μ := by
          rw [integral_const_mul, integral_sub_left_circle (fun z ↦ |v z|) x]
  have hfc_conv : ∀ n : ℤ, AddCircle.fourierCoeff (fun x ↦ (w x : ℂ)) n =
      AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n *
      AddCircle.fourierCoeff (fun x ↦ (quarterUniformDensity T x : ℂ)) n := fun n ↦ by
    simp only [AddCircle.fourierCoeff, hhaar, smul_eq_mul]
    have hprod_i : Integrable (fun p : AddCircle T × AddCircle T ↦
        AddCircle.fourier (-n) p.1 * (v (p.1 -
            p.2) : ℂ) * (quarterUniformDensity T p.2 : ℂ)) (μ.prod μ) :=
      (integrable_prod_sub_mul_quarterUniform hv_i.abs).mono'
        (((AddCircle.fourier (-n)).continuous.measurable.comp measurable_fst |>.mul
          (Complex.continuous_ofReal.measurable.comp (hv_meas.comp measurable_sub)) |>.mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_quarterUniformDensity T).comp measurable_snd))).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          have hfn : ‖(AddCircle.fourier (-n) p.1 : ℂ)‖ = 1 := by
              rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
          rw [norm_mul, norm_mul, hfn, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (quarterUniformDensity_nonneg T p.2)])
    have hinner_w : ∀ x, AddCircle.fourier (-n) x * (w x : ℂ) =
        ∫ y, AddCircle.fourier (-n) x * (v (x - y) : ℂ) * (quarterUniformDensity T y : ℂ) ∂μ :=
            fun x ↦ by
      have hcast : (w x : ℂ) = ∫ y, (v (x - y) : ℂ) * (quarterUniformDensity T y : ℂ) ∂μ := by
        have hint : Integrable (fun y ↦ v (x - y) * quarterUniformDensity T y) μ :=
          integrable_sub_mul_quarterUniform hv_i x
        change ((∫ y, v (x - y) * quarterUniformDensity T y ∂μ : ℝ) : ℂ) = _
        rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
        simp [Complex.ofRealCLM_apply]
      rw [hcast, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    simp_rw [hinner_w]; rw [← integral_prod _ hprod_i, integral_prod_symm _ hprod_i]
    have hshift : ∀ y, ∫ x, AddCircle.fourier (-n) x * (v (x - y) : ℂ) *
          (quarterUniformDensity T y : ℂ) ∂μ =
        (∫ z, AddCircle.fourier (-n) z * (v z : ℂ) ∂μ) *
          (AddCircle.fourier (-n) y * (quarterUniformDensity T y : ℂ)) := fun y ↦ by
      rw [← integral_add_right_eq_self (μ := μ)
        (fun z ↦ AddCircle.fourier (-n) z * (v (z - y) : ℂ) * (quarterUniformDensity T y : ℂ)) y,
        show (fun z : AddCircle T ↦
            AddCircle.fourier (-n) (z + y) * (v (z + y - y) : ℂ) *
              (quarterUniformDensity T y : ℂ)) =
          fun z ↦ (AddCircle.fourier (-n) z * (v z : ℂ)) *
            (AddCircle.fourier (-n) y * (quarterUniformDensity T y : ℂ)) from funext fun z ↦ by
          rw [add_sub_cancel_right,
            show AddCircle.fourier (-n) (z + y) =
                AddCircle.fourier (-n) z * AddCircle.fourier (-n) y by
              simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add,
                Circle.coe_mul]]; ring,
        integral_mul_const]
    simp_rw [hshift]; rw [integral_const_mul]
  have hfc_v0 : AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) 0 = 0 := by
    simp only [AddCircle.fourierCoeff, hhaar, neg_zero, AddCircle.fourier_zero, one_smul]
    rw [show (fun x ↦ (v x : ℂ)) = fun x ↦ Complex.ofRealCLM (v x) from rfl,
      Complex.ofRealCLM.integral_comp_comm hv_i, hv_zero, map_zero]
  have parseval_real : ∀ (g : AddCircle T → ℝ)
      (hgC : MemLp (fun x ↦ (g x : ℂ)) 2 (AddCircle.haarAddCircle (T := T))),
      HasSum (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (fun x ↦ (g x : ℂ)) n‖ ^ 2)
          (∫ x, g x ^ 2 ∂μ) := by
    intro g hgC; have hae := hgC.coeFn_toLp
    have hfc_eq : ∀ n : ℤ, AddCircle.fourierCoeff (↑↑(hgC.toLp (fun x ↦ (g x : ℂ)))) n =
        AddCircle.fourierCoeff (fun x ↦ (g x : ℂ)) n := fun n ↦ by
      simp only [AddCircle.fourierCoeff]
      exact integral_congr_ae (hae.mono fun x hx ↦ by simp [hx])
    have hint_eq : ∫ t, ‖(hgC.toLp (fun x ↦ (g x : ℂ))) t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ x, g x ^ 2 ∂μ :=
      (integral_congr_ae (f := fun t ↦ ‖(hgC.toLp (fun x ↦ (g x : ℂ))) t‖ ^ 2)
        (g := fun t ↦ ‖(g t : ℂ)‖ ^ 2) (hae.mono fun x hx ↦ by dsimp only; rw [hx])).trans <| by
        rw [hhaar]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    simpa only [hfc_eq, hint_eq] using AddCircle.hasSum_sq_fourierCoeff (hgC.toLp (fun x ↦
        (g x : ℂ)))
  refine hasSum_le (fun n ↦ ?_) (parseval_real w hwC_mem2)
    ((parseval_real v hvC_mem2).mul_left (4 / Real.pi ^ 2))
  rw [hfc_conv n, norm_mul, mul_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hfc_v0]
  · rw [mul_comm (4 / Real.pi ^ 2)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_fourierCoeff_quarterUniform_le hn) 2).trans_eq
        (by ring)) (sq_nonneg _)

private lemma integral_sq_sub_const {T : ℝ} [Fact (0 < T)] {g : AddCircle T → ℝ} (c : ℝ)
    (hg : Integrable g (μT T)) (hg2 : Integrable (fun x ↦ g x ^ 2) (μT T)) :
    ∫ x, (g x - c) ^ 2 ∂(μT T) = (∫ x, g x ^ 2 ∂(μT T)) - 2 * c * (∫ x, g x ∂(μT T)) + c ^ 2 := by
  have hsub : Integrable (fun x ↦ g x ^ 2 - 2 * c * g x) (μT T) := hg2.sub (hg.const_mul (2 * c))
  have heq : (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - 2 * c * g x) + c ^ 2 := by ext x; ring
  rw [heq, integral_add hsub (integrable_const (c ^ 2)), integral_sub hg2 (hg.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma neg_one_sub_mul_log_le {r : ℝ} (hr1 : r < 1) :
    -(1 - r) * Real.log (1 - r) ≤ r := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  nlinarith [mul_le_mul_of_nonneg_left hlog hpos.le, mul_inv_cancel₀ hpos.ne']

private lemma klDiv_convex_left {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ ν : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν]
    {a b : ℝ≥0} (hab : a + b = 1) :
    klDiv (a • μ₁ + b • μ₂) ν ≤ a * klDiv μ₁ ν + b * klDiv μ₂ ν := by
  simpa only [← add_smul, hab, one_smul] using
    klDiv_smul_add_smul_le_add (μ₁ := μ₁) (μ₂ := μ₂) (ν₁ := ν) (ν₂ := ν) hab

private lemma conv_nnreal_smul_left {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] (s : ℝ≥0) : (s • μ) ∗ ν = s • (μ ∗ ν) := by
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, Measure.conv_smul_left]

private lemma toReal_le_of_le_nnreal_mix {x y z : ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ≠ ⊤) (hz : z ≠ ⊤) (hle : x ≤ a.toNNReal * y + b.toNNReal * z) :
    x.toReal ≤ a * y.toReal + b * z.toReal := by
  have h := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at h

/-- **Quantitative relative-entropy contraction under quarter-ball uniform smoothing**: for any
`T > 0`, any KL threshold `c > 0`, and any probability density `f : AddCircle T → ℝ` with finite
KL divergence `D_KL(P ‖ μ_T) ≥ c`, convolving `P` with `quarterUniformMeasure T` drops KL
divergence by at least `min (3 / 10) (c / 50)`. -/
theorem klDiv_sub_conv_quarterUniform_ge {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℝ} {c : ℝ}
    (hc : 0 < c) (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫ x, f x ∂(Measure.addHaarProbMeasure (AddCircle T)) = 1)
    (hf_fin : klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T)) ≠ ⊤)
    (hf_large : c ≤ (klDiv ((Measure.addHaarProbMeasure (AddCircle T)).withDensity
      fun x ↦ ENNReal.ofReal (f x)) (Measure.addHaarProbMeasure (AddCircle T))).toReal) :
    let μ := Measure.addHaarProbMeasure (AddCircle T)
    let P := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    min (3 / 10 : ℝ) (c / 50) ≤
      (klDiv P μ).toReal - (klDiv (P ∗ quarterUniformMeasure T) μ).toReal := by
  intro μ P
  have : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_circle hf_nn hf_int
  have : IsProbabilityMeasure (quarterUniformMeasure T) :=
    isProbabilityMeasure_quarterUniformMeasure T
  set t₁ : ℝ := (klDiv P μ).toReal
  by_cases ht1 : 1 ≤ t₁
  · have hle : (klDiv (P ∗ quarterUniformMeasure T) μ).toReal ≤ Real.log 2 := by
      have h := klDiv_conv_le_right P (quarterUniformMeasure T)
      rw [klDiv_quarterUniformMeasure] at h
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)))
    have hlog2 : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    exact (min_le_left _ _).trans (by linarith)
  push Not at ht1
  refine (min_le_right _ _).trans ?_
  set S : Set (AddCircle T) := {x | Real.exp 10 < f x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hf_meas
  have hf_i := integrable_of_integral_eq_one hf_int
  have hkl_i := integrable_klFun_of_klDiv_ne_top hf_meas hf_nn hf_int hf_fin
  have ht1_eq_kl : t₁ = ∫ x, klFun (f x) ∂μ :=
    toReal_klDiv_withDensity_eq_integral_klFun hf_meas hf_nn hf_int hf_fin
  by_cases hspike : t₁ / 8 ≤ ∫ x in S, klFun (f x) ∂μ
  · have hml_i := integrable_mul_log_of_klDiv_ne_top_circle hf_meas hf_nn hf_int hf_fin
    have ht1_eq_ml :=
      toReal_klDiv_withDensity_eq_integral_mul_log_circle hf_meas hf_nn hf_int hf_fin
    set p : ℝ := ∫ x in S, f x ∂μ; set Asp : ℝ := ∫ x in S, f x * Real.log (f x) ∂μ
    have h1_lt : (1 : ℝ) < Real.exp 10 :=
      Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (by norm_num))
    have hAsp_ge : t₁ / 8 ≤ Asp :=
      hspike.trans (setIntegral_mono_on hkl_i.integrableOn hml_i.integrableOn hS_meas fun x hx ↦ by
        rw [klFun_apply]; linarith [h1_lt.trans hx])
    have hten_p : 10 * p ≤ Asp := (integral_const_mul 10 _).symm.trans_le <|
      setIntegral_mono_on (hf_i.const_mul 10).integrableOn hml_i.integrableOn hS_meas fun x hx ↦ by
        have hlog_ge : 10 ≤ Real.log (f x) :=
          (Real.log_exp 10).symm.trans_le (Real.log_le_log (Real.exp_pos 10) hx.le)
        nlinarith [(Real.exp_pos 10).trans hx]
    have hAsp_le : Asp ≤ t₁ + p := by
      have hkl_add : Integrable (fun x ↦ klFun (f x) + f x) μ := hkl_i.add hf_i
      have h1 := setIntegral_mono_on hml_i.integrableOn hkl_add.integrableOn hS_meas
        fun x _ ↦ by rw [klFun_apply]; linarith
      rw [integral_add hkl_i.integrableOn hf_i.integrableOn] at h1
      have h2 : ∫ x in S, klFun (f x) ∂μ ≤ t₁ :=
        ht1_eq_kl ▸ setIntegral_le_integral hkl_i (ae_of_all _ fun x ↦ klFun_nonneg (hf_nn x))
      linarith
    have hp_lt_one : p < 1 := by linarith
    have hp_pos : 0 < p := by
      rcases (setIntegral_nonneg hS_meas fun x _ ↦ hf_nn x).eq_or_lt with hp0 | hp_pos
      · have hae0 : ∀ᵐ x ∂μ.restrict S, f x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf_nn) hf_i.integrableOn).mp hp0.symm
        have hAsp0 : Asp = 0 := integral_eq_zero_of_ae (hae0.mono fun x hx ↦ by simp [hx])
        linarith
      · exact hp_pos
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hint_Sc : ∫ x in Sᶜ, f x ∂μ = 1 - p := by
      linarith [integral_add_compl hS_meas hf_i, hf_int]
    obtain ⟨_, hf₀_nn, hf₀_int, hP₀_fin, hP₀_val⟩ :=
      klDiv_restricted_density_circle hf_meas hf_nn hf_int hf_fin hS_meas.compl
        (hint_Sc.symm ▸ h1p_pos)
    rw [hint_Sc] at hf₀_nn hf₀_int hP₀_fin hP₀_val
    obtain ⟨_, hf₁_nn, hf₁_int, _, _⟩ :=
      klDiv_restricted_density_circle hf_meas hf_nn hf_int hf_fin hS_meas hp_pos
    set P₀ := μ.withDensity fun x ↦ ENNReal.ofReal ((1 - p)⁻¹ * Sᶜ.indicator f x)
    set P₁' := μ.withDensity fun x ↦ ENNReal.ofReal (p⁻¹ * S.indicator f x)
    have : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_circle hf₀_nn hf₀_int
    have : IsProbabilityMeasure P₁' := isProbabilityMeasure_withDensity_circle hf₁_nn hf₁_int
    have hSc_ml : ∫ x in Sᶜ, f x * Real.log (f x) ∂μ = t₁ - Asp := by
      linarith [integral_add_compl hS_meas hml_i, ht1_eq_ml]
    rw [hSc_ml] at hP₀_val
    have hab₀ : (1 - p).toNNReal + p.toNNReal = 1 := NNReal.coe_injective (by
      simp [Real.coe_toNNReal _ hp_pos.le, Real.coe_toNNReal _ h1p_pos.le])
    have hP_mix : P = (1 - p).toNNReal • P₀ + p.toNNReal • P₁' := by
      simpa only [P, P₀, P₁', compl_compl] using
        withDensity_indicator_split_circle hf_meas hf_nn hS_meas.compl h1p_pos hp_pos
    have hconv_le : klDiv (P ∗ quarterUniformMeasure T) μ ≤
        (1 - p).toNNReal * klDiv P₀ μ + p.toNNReal * ENNReal.ofReal (Real.log 2) := by
      rw [hP_mix, Measure.add_conv, conv_nnreal_smul_left, conv_nnreal_smul_left]
      have hR := klDiv_conv_le_right P₁' (quarterUniformMeasure T)
      rw [klDiv_quarterUniformMeasure] at hR
      exact (klDiv_convex_left hab₀).trans (add_le_add
        (mul_le_mul_right (klDiv_conv_le_left P₀ (quarterUniformMeasure T)) _)
        (mul_le_mul_right hR _))
    have hconv_toReal : (klDiv (P ∗ quarterUniformMeasure T) μ).toReal ≤
        (1 - p) * (klDiv P₀ μ).toReal + p * Real.log 2 := by
      have h := toReal_le_of_le_nnreal_mix h1p_pos.le hp_pos.le hP₀_fin
        ENNReal.ofReal_ne_top hconv_le
      rwa [ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))] at h
    have h1p_log := neg_one_sub_mul_log_le hp_lt_one
    have hplog : p * Real.log 2 ≤ p * 0.7 := mul_le_mul_of_nonneg_left
      (lt_trans Real.log_two_lt_d9 (by norm_num)).le hp_pos.le
    linarith [hconv_toReal, hP₀_val, h1p_log, hplog, hten_p, hAsp_ge, hf_large]
  · push Not at hspike
    have hSc_ge : 7 / 8 * t₁ ≤ ∫ x in Sᶜ, klFun (f x) ∂μ := by
      have hadd := integral_add_compl hS_meas hkl_i; rw [← ht1_eq_kl] at hadd; linarith
    have hsqrt_i := integrable_sqrt_of_integrable hf_meas hf_nn hf_i
    have hsqrt2_eq : (fun x ↦ Real.sqrt (f x) ^ 2) = f := funext fun x ↦ Real.sq_sqrt (hf_nn x)
    have hsq_diff_i : Integrable (fun x ↦ (Real.sqrt (f x) - 1) ^ 2) μ := by
      have heq : (fun x ↦ (Real.sqrt (f x) - 1) ^ 2) = fun x ↦ (f x - 2 * Real.sqrt (f x)) + 1 := by
        ext x; nlinarith [Real.sq_sqrt (hf_nn x)]
      rw [heq]; exact (hf_i.sub (hsqrt_i.const_mul 2)).add (integrable_const 1)
    have hsqrt_bound : 7 / 8 * c ≤ 24 * (1 - ∫ x, Real.sqrt (f x) ∂μ) := by
      have h1 := setIntegral_mono_on hkl_i.integrableOn (hsq_diff_i.const_mul 12).integrableOn
        hS_meas.compl fun x hx ↦ klFun_le_twelve_mul_sq_sqrt_sub_one (hf_nn x) (not_lt.mp hx)
      have h2 := setIntegral_le_integral (s := Sᶜ) (hsq_diff_i.const_mul 12)
        (ae_of_all _ fun x ↦ by positivity)
      have h3 : ∫ x, 12 * (Real.sqrt (f x) - 1) ^ 2 ∂μ = 24 * (1 - ∫ x, Real.sqrt (f x) ∂μ) := by
        rw [integral_const_mul, integral_sq_sub_const 1 hsqrt_i (hsqrt2_eq.symm ▸ hf_i),
          hsqrt2_eq, hf_int]; ring
      linarith [hSc_ge, hf_large, h1, h2, h3]
    set cbar : ℝ := ∫ x, Real.sqrt (f x) ∂μ
    have hcbar_nn : 0 ≤ cbar := integral_nonneg fun x ↦ Real.sqrt_nonneg (f x)
    have hvar_ge : 7 / 192 * c ≤ 1 - cbar ^ 2 := by nlinarith [hsqrt_bound, hcbar_nn, hc]
    let v : AddCircle T → ℝ := fun x ↦ Real.sqrt (f x) - cbar
    have hv_m : Measurable v := (Real.continuous_sqrt.measurable.comp hf_meas).sub measurable_const
    have hv_zero : ∫ x, v x ∂μ = 0 := by
      simp only [v]
      rw [integral_sub hsqrt_i (integrable_const cbar), integral_const, probReal_univ, one_smul,
        sub_self]
    have hv_mem2 : MemLp v 2 μ := by
      refine (memLp_two_iff_integrable_sq hv_m.aestronglyMeasurable).mpr ?_
      have heq : (fun x ↦ v x ^ 2) = fun x ↦ (f x - 2 * cbar * Real.sqrt (f x)) + cbar ^ 2 := by
        ext x; simp only [v]; nlinarith [Real.sq_sqrt (hf_nn x)]
      rw [heq]; exact (hf_i.sub (hsqrt_i.const_mul (2 * cbar))).add (integrable_const (cbar ^ 2))
    have hv_sq_int : ∫ x, v x ^ 2 ∂μ = 1 - cbar ^ 2 := by
      rw [show (fun x ↦ v x ^ 2) = fun x ↦ (Real.sqrt (f x) - cbar) ^ 2 from rfl,
        integral_sq_sub_const cbar hsqrt_i (hsqrt2_eq.symm ▸ hf_i), hsqrt2_eq, hf_int]; ring
    have hw_eq : ∀ x : AddCircle T,
        (∫ y, v (x - y) * quarterUniformDensity T y ∂μ) =
          (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) - cbar := fun x ↦ by
      have hsplit : (fun y ↦ v (x - y) * quarterUniformDensity T y) =
          fun y ↦ Real.sqrt (f (x - y)) * quarterUniformDensity T y -
            cbar * quarterUniformDensity T y := by ext y; simp only [v]; ring
      rw [hsplit, integral_sub (integrable_sub_mul_quarterUniform hsqrt_i x)
          ((integrable_of_integral_eq_one (integral_quarterUniformDensity T)).const_mul cbar),
        integral_const_mul, integral_quarterUniformDensity, mul_one]
    have hparseval : ∫ x, (∫ y, v (x - y) * quarterUniformDensity T y ∂μ) ^ 2 ∂μ ≤
        (4 / Real.pi ^ 2) * ∫ x, v x ^ 2 ∂μ :=
      l2_conv_quarterUniform_le hv_m hv_mem2 hv_zero
    simp_rw [hw_eq] at hparseval
    rw [hv_sq_int] at hparseval
    have hs_i : Integrable (fun x ↦ ∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) μ :=
      (integrable_prod_sub_mul_quarterUniform hsqrt_i).integral_prod_left
    have hs_sq_i := integrable_sq_conv_quarterUniform (fun x ↦ Real.sqrt (f x))
      (Real.continuous_sqrt.measurable.comp hf_meas) (fun x ↦ Real.sqrt_nonneg _) hsqrt_i
    have hsc_sq := integral_sq_sub_const cbar hs_i hs_sq_i
    change ∫ x, ((∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) - cbar) ^ 2 ∂μ =
      (∫ x, (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) ^ 2 ∂μ) -
        2 * cbar * (∫ x, ∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ ∂μ) +
        cbar ^ 2 at hsc_sq
    rw [show ∫ x, ∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ ∂μ = cbar from
      integral_conv_quarterUniform hsqrt_i] at hsc_sq
    have hsc_sq' :
        ∫ x, ((∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) - cbar) ^ 2 ∂μ =
        (∫ x, (∫ y, Real.sqrt (f (x - y)) * quarterUniformDensity T y ∂μ) ^ 2 ∂μ) -
          cbar ^ 2 := by
      linarith [hsc_sq]
    rw [hsc_sq'] at hparseval
    have hdrop := hellinger_variance_kl_drop hf_meas hf_nn hf_int hf_fin
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hfour_pi : 4 / Real.pi ^ 2 < 4 / 9 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmul : (4 / Real.pi ^ 2) * (1 - cbar ^ 2) ≤ (4 / 9) * (1 - cbar ^ 2) :=
      mul_le_mul_of_nonneg_right hfour_pi.le (by linarith [hvar_ge, hc])
    linarith [hdrop, hparseval, hmul, hvar_ge]

end PaperLib.InformationTheory

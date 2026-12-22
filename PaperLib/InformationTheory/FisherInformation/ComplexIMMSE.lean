module

public import PaperLib.InformationTheory.FisherInformation.ConstellationMMSE
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Complex Guo–Shamai–Verdú I-MMSE Identity, Concavity, and Constellation Examples

This module proves the complex Guo–Shamai–Verdú I-MMSE derivative identity
$\frac{d}{d\gamma} I_{\mathrm{nat}}(x, \gamma) = \mathrm{mmse}(x, \gamma)$ (and its bit-rate
counterpart) for any finite nonempty constellation `x : ι → ℂ` over the scalar complex AWGN
channel, together with right-continuity at zero SNR, global continuity and concavity on
`Set.Ici 0`, strict monotonicity for non-constant constellations, and concrete QPSK and zero
constellation examples.

## Main declarations

* `InformationTheory.hasDerivAt_constellationAWGNMutualInfoNat`,
  `InformationTheory.hasDerivAt_constellationAWGNMutualInfoBits`: complex Guo–Shamai–Verdú
  I-MMSE derivative theorems at every positive SNR `γ > 0`.
* `InformationTheory.tendsto_constellationAWGNMutualInfoNat_zero_right`,
  `InformationTheory.continuousOn_constellationAWGNMutualInfoNat_Ici`,
  `InformationTheory.continuousOn_constellationAWGNMutualInfoBits_Ici`: zero-SNR limit and
  continuity on `Set.Ici 0`.
* `InformationTheory.concaveOn_constellationAWGNMutualInfoBits`,
  `InformationTheory.strictMonoOn_constellationAWGNMutualInfoBits`: concavity and strict
  monotonicity of mutual information in bits on `Set.Ici 0`.
* `InformationTheory.qpskConstellation`, `InformationTheory.qpskConstellation_def`,
  `InformationTheory.qpskConstellation_witness`, `InformationTheory.zeroConstellation_witness`:
  canonical QPSK and degenerate constant-constellation examples.

## References

* Subin Shin, Jaehoon Lee, Seok-Hwan Park, Jeonghun Park, *Fronthaul Compression for Uplink
  Cloud-RAN with Finite-Alphabet Inputs: A Reverse Mercury/Waterfilling Approach*,
  arXiv:2609.21265 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Noise-variance derivatives and entropy differentiation -/

section EntropyDerivative

private def kernelDerivV (v : ℝ) (w : ℂ) : ℝ :=
  (Complex.normSq w / v ^ 2 - v⁻¹) * complexAWGNKernelDensity v w

private def mixtureDerivV {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) (z : ℂ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, kernelDerivV v (z - x i)

private lemma continuous_kernelDerivV (v : ℝ) : Continuous (kernelDerivV v) :=
  ((Complex.continuous_normSq.div_const _).sub continuous_const).mul
    (continuous_complexAWGNKernelDensity v)

private lemma continuous_mixtureDerivV {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    Continuous (mixtureDerivV x v) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    (continuous_kernelDerivV v).comp (continuous_id.sub continuous_const))

private lemma integrable_poly2_exp (A B v : ℝ) (hv : 0 < v) :
    Integrable (fun z : ℂ ↦ (A + B * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * v))) :=
  (integrable_poly_exp_bound A B 0 (2 * v)⁻¹ (by positivity)).congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [show -‖z‖ ^ 2 / (2 * v) = -(2 * v)⁻¹ * ‖z‖ ^ 2 by ring]; ring)

private lemma hasDerivAt_constellationMixtureDensity_v {ι : Type*} [Fintype ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    HasDerivAt (fun s ↦ constellationMixtureDensity x s z) (mixtureDerivV x v z) v := by
  have hk : ∀ w : ℂ, HasDerivAt (fun s ↦ complexAWGNKernelDensity s w) (kernelDerivV v w) v :=
    fun w ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (Real.pi * s)⁻¹) (-Real.pi / (Real.pi * v) ^ 2) v := by
      refine (((hasDerivAt_id v).const_mul Real.pi).inv
        (mul_ne_zero Real.pi_pos.ne' hv.ne')).congr_deriv ?_
      simp only [id_eq, mul_one]
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-Complex.normSq w / s))
        ((Complex.normSq w / v ^ 2) * Real.exp (-Complex.normSq w / v)) v := by
      refine ((hasDerivAt_inv hv.ne').const_mul (-Complex.normSq w)).exp.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by rw [div_eq_mul_inv]) |>.congr_deriv ?_
      simp only [neg_mul, mul_neg, neg_neg, div_eq_mul_inv, mul_comm]
    refine ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      complexAWGNKernelDensity_apply s w)).congr_deriv ?_
    rw [kernelDerivV, complexAWGNKernelDensity_apply]; field_simp [Real.pi_pos.ne', hv.ne']; ring
  exact ((HasDerivAt.fun_sum fun i _ ↦ hk (z - x i)).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ constellationMixtureDensity_apply x s z)

private lemma abs_mixtureDerivV_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v₀ v₁ v : ℝ} (hv₀ : 0 < v₀) (hv : v ∈ Set.Icc v₀ v₁) (z : ℂ) :
    |mixtureDerivV x v z| ≤
      ((2 * (∑ i : ι, ‖x i‖) ^ 2 / v₀ ^ 2 + v₀⁻¹) *
          ((Real.pi * v₀)⁻¹ * Real.exp ((∑ i : ι, ‖x i‖) ^ 2 / v₀)) +
        (2 / v₀ ^ 2) * ((Real.pi * v₀)⁻¹ * Real.exp ((∑ i : ι, ‖x i‖) ^ 2 / v₀)) *
          ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * v₁)) := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  have hv_pos : 0 < v := hv₀.trans_le hv.1
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hker : ∀ i : ι, |kernelDerivV v (z - x i)| ≤
      ((2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v₀ ^ 2 + v₀⁻¹) *
        ((Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀) * Real.exp (-‖z‖ ^ 2 / (2 * v₁))) := fun i ↦ by
    have hw := Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)
    have hfac : |Complex.normSq (z - x i) / v ^ 2 - v⁻¹| ≤
        (2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v₀ ^ 2 + v₀⁻¹ := by
      have h1 := abs_sub (Complex.normSq (z - x i) / v ^ 2) v⁻¹
      rw [abs_of_nonneg (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)),
        abs_of_nonneg (inv_nonneg.mpr hv_pos.le)] at h1
      have h4 := (div_le_div_of_nonneg_right (normSq_sub_le (z := z) hw) (sq_nonneg v)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv₀)
          (sq_le_sq' (by linarith) hv.1))
      linarith [inv_anti₀ hv₀ hv.1]
    rw [kernelDerivV, abs_mul, abs_of_nonneg (complexAWGNKernelDensity_nonneg hv_pos.le _)]
    exact mul_le_mul hfac (complexAWGNKernelDensity_le_of_mem_Icc hv₀ hv hw)
      (complexAWGNKernelDensity_nonneg hv_pos.le _) (by positivity)
  rw [mixtureDerivV, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hker i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _ |>.trans hsum)
    (by positivity)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul])).trans_eq
    (by dsimp only [R]; ring)

private lemma integrable_mixtureDerivV {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) : Integrable (mixtureDerivV x v) := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  set A : ℝ := (2 * R ^ 2 / v ^ 2 + v⁻¹) * ((Real.pi * v)⁻¹ * Real.exp (R ^ 2 / v))
  set B : ℝ := (2 / v ^ 2) * ((Real.pi * v)⁻¹ * Real.exp (R ^ 2 / v))
  refine (integrable_poly2_exp A B v hv).mono' (continuous_mixtureDerivV x v).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_mixtureDerivV_le x hv ⟨le_rfl, le_rfl⟩ z

private lemma integral_mixtureDerivV_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) : ∫ z : ℂ, mixtureDerivV x v z = 0 := by
  set v₀ : ℝ := v / 2
  set v₁ : ℝ := v + 1
  have hv₀ : 0 < v₀ := by dsimp only [v₀]; positivity
  have hv₁ : 0 < v₁ := by dsimp only [v₁]; positivity
  set s : Set ℝ := Set.Ioo v₀ v₁
  have hs : s ∈ 𝓝 v := Ioo_mem_nhds (by dsimp only [v₀]; linarith) (by dsimp only [v₁]; linarith)
  set R : ℝ := ∑ i : ι, ‖x i‖
  set A : ℝ := (2 * R ^ 2 / v₀ ^ 2 + v₀⁻¹) * ((Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀))
  set B : ℝ := (2 / v₀ ^ 2) * ((Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ constellationMixtureDensity x t z)
    (F' := fun t z ↦ mixtureDerivV x t z) hs
    (Filter.Eventually.of_forall fun t ↦
      (continuous_constellationMixtureDensity x t).aestronglyMeasurable)
    (integrable_constellationMixtureDensity x hv)
    (continuous_mixtureDerivV x v).aestronglyMeasurable
    (ae_of_all _ fun z t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_mixtureDerivV_le x hv₀ ⟨ht.1.le, ht.2.le⟩ z)
    (integrable_poly2_exp A B v₁ hv₁)
    (ae_of_all _ fun z t ht ↦ hasDerivAt_constellationMixtureDensity_v x (hv₀.trans ht.1) z)).2
  have hconst : HasDerivAt (fun t ↦ ∫ z : ℂ, constellationMixtureDensity x t z) 0 v :=
    (hasDerivAt_const v (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem hs fun t ht ↦
      integral_constellationMixtureDensity x (hv₀.trans ht.1))
  exact hderiv.unique hconst

private lemma hasDerivAt_entropy_v {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s ↦ ∫ z : ℂ, constellationMixtureDensity x s z *
        Real.log (constellationMixtureDensity x s z))
      (∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z) v := by
  set v₀ : ℝ := v / 2
  set v₁ : ℝ := v + 1
  have hv₀ : 0 < v₀ := by dsimp only [v₀]; positivity
  have hv₁ : 0 < v₁ := by dsimp only [v₁]; positivity
  set s : Set ℝ := Set.Ioo v₀ v₁
  have hs : s ∈ 𝓝 v := Ioo_mem_nhds (by dsimp only [v₀]; linarith) (by dsimp only [v₁]; linarith)
  set R : ℝ := ∑ i : ι, ‖x i‖
  set A : ℝ := (2 * R ^ 2 / v₀ ^ 2 + v₀⁻¹) * ((Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀))
  set B : ℝ := (2 / v₀ ^ 2) * ((Real.pi * v₀)⁻¹ * Real.exp (R ^ 2 / v₀))
  have hbound_int : Integrable (fun z : ℂ ↦ (1 + logMixBound x v₀ v₁ z) *
      ((A + B * ‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * v₁)))) :=
    (integrable_poly2_mul_one_add_logMixBound x v₀ hv₁ A B).congr
      (ae_of_all _ fun z ↦ mul_comm _ _)
  have hF_meas : ∀ᶠ t in 𝓝 v, AEStronglyMeasurable
      (fun z : ℂ ↦ constellationMixtureDensity x t z *
        Real.log (constellationMixtureDensity x t z)) :=
    eventually_of_mem hs fun t ht ↦ ((continuous_constellationMixtureDensity x t).mul
      ((continuous_constellationMixtureDensity x t).log fun z ↦
        (constellationMixtureDensity_pos x (hv₀.trans ht.1) z).ne')).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun z : ℂ ↦ (1 + Real.log (constellationMixtureDensity x v z)) * mixtureDerivV x v z) :=
    ((continuous_const.add ((continuous_constellationMixtureDensity x v).log fun z ↦
      (constellationMixtureDensity_pos x hv z).ne')).mul
      (continuous_mixtureDerivV x v)).aestronglyMeasurable
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ constellationMixtureDensity x t z *
      Real.log (constellationMixtureDensity x t z))
    (F' := fun t z ↦ (1 + Real.log (constellationMixtureDensity x t z)) * mixtureDerivV x t z)
    hs hF_meas (integrable_mixture_mul_log x hv) hF'_meas
    (ae_of_all _ fun z t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |1 + Real.log (constellationMixtureDensity x t z)| ≤
          1 + logMixBound x v₀ v₁ z :=
        (abs_add_le 1 _).trans (by
          rw [abs_one]; gcongr
          exact abs_log_constellationMixtureDensity_le x hv₀ ⟨ht.1.le, ht.2.le⟩ z)
      have hlog_nn : 0 ≤ 1 + logMixBound x v₀ v₁ z := by rw [logMixBound_apply]; positivity
      exact mul_le_mul h1 (abs_mixtureDerivV_le x hv₀ ⟨ht.1.le, ht.2.le⟩ z) (abs_nonneg _)
        hlog_nn)
    hbound_int
    (ae_of_all _ fun z t ht ↦ by
      have ht_pos : 0 < t := hv₀.trans ht.1
      have hp_pos : 0 < constellationMixtureDensity x t z :=
        constellationMixtureDensity_pos x ht_pos z
      have hd := hasDerivAt_constellationMixtureDensity_v x ht_pos z
      exact (hd.mul (hd.log hp_pos.ne')).congr_deriv (by field_simp [hp_pos.ne']; ring))
  have hint_m : Integrable (mixtureDerivV x v) := integrable_mixtureDerivV x hv
  have hint_log : Integrable (fun z : ℂ ↦
      Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z) :=
    (h_res.1.sub hint_m).congr (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
  have heval : ∫ z : ℂ, (1 + Real.log (constellationMixtureDensity x v z)) *
      mixtureDerivV x v z =
      ∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z := by
    rw [show (fun z ↦ (1 + Real.log (constellationMixtureDensity x v z)) * mixtureDerivV x v z) =
        fun z ↦ mixtureDerivV x v z +
          Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z from
        funext fun z ↦ by ring,
      integral_add hint_m hint_log, integral_mixtureDerivV_eq_zero x hv, zero_add]
  exact heval ▸ h_res.2

end EntropyDerivative

/-! ### 2. Planar heat equation, slice integration by parts, and I-MMSE theorem -/

section PlanarIBPAndIMMSE

private def kDeriv1 (v : ℝ) (c : ℂ) (a b : ℝ) : ℝ :=
  -(2 * (a - c.re) / v) * complexAWGNKernelDensity v ((a : ℂ) + (b : ℂ) * Complex.I - c)

private def kDeriv2 (v : ℝ) (c : ℂ) (a b : ℝ) : ℝ :=
  -(2 * (b - c.im) / v) * complexAWGNKernelDensity v ((a : ℂ) + (b : ℂ) * Complex.I - c)

private def kDeriv11 (v : ℝ) (c : ℂ) (a b : ℝ) : ℝ :=
  (4 * (a - c.re) ^ 2 / v ^ 2 - 2 / v) *
    complexAWGNKernelDensity v ((a : ℂ) + (b : ℂ) * Complex.I - c)

private def kDeriv22 (v : ℝ) (c : ℂ) (a b : ℝ) : ℝ :=
  (4 * (b - c.im) ^ 2 / v ^ 2 - 2 / v) *
    complexAWGNKernelDensity v ((a : ℂ) + (b : ℂ) * Complex.I - c)

private def mDeriv1 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, kDeriv1 v (x i) a b

private def mDeriv2 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, kDeriv2 v (x i) a b

private def mDeriv11 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, kDeriv11 v (x i) a b

private def mDeriv22 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, kDeriv22 v (x i) a b

private lemma normSq_ofReal_add_mul_I_sub (a b : ℝ) (c : ℂ) :
    Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I - c) = (a - c.re) ^ 2 + (b - c.im) ^ 2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma hasDerivAt_k_1 (v : ℝ) (c : ℂ) (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ complexAWGNKernelDensity v ((s : ℂ) + (b : ℂ) * Complex.I - c))
      (kDeriv1 v c a b) a := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -((s - c.re) ^ 2 + (b - c.im) ^ 2) / v)
      (-(2 * (a - c.re)) / v) a := by
    have h0 :=
      ((((hasDerivAt_id a).sub_const c.re).pow 2).add_const ((b - c.im) ^ 2)).neg.div_const v
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
  refine ((h1.exp.const_mul (Real.pi * v)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    rw [complexAWGNKernelDensity_apply, normSq_ofReal_add_mul_I_sub])).congr_deriv ?_
  rw [kDeriv1, complexAWGNKernelDensity_apply, normSq_ofReal_add_mul_I_sub]; ring

private lemma hasDerivAt_k_2 (v : ℝ) (c : ℂ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ complexAWGNKernelDensity v ((a : ℂ) + (t : ℂ) * Complex.I - c))
      (kDeriv2 v c a b) b := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -((a - c.re) ^ 2 + (t - c.im) ^ 2) / v)
      (-(2 * (b - c.im)) / v) b := by
    have h0 :=
      ((((hasDerivAt_id b).sub_const c.im).pow 2).const_add ((a - c.re) ^ 2)).neg.div_const v
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
  refine ((h1.exp.const_mul (Real.pi * v)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    rw [complexAWGNKernelDensity_apply, normSq_ofReal_add_mul_I_sub])).congr_deriv ?_
  rw [kDeriv2, complexAWGNKernelDensity_apply, normSq_ofReal_add_mul_I_sub]; ring

private lemma hasDerivAt_kDeriv1 (v : ℝ) (c : ℂ) (a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kDeriv1 v c s b) (kDeriv11 v c a b) a := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * (s - c.re) / v)) (-(2 * 1 / v)) a :=
    ((((hasDerivAt_id a).sub_const c.re).const_mul 2).div_const v).neg
  refine ((hlin.mul (hasDerivAt_k_1 v c a b)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [kDeriv1, kDeriv11]; ring

private lemma hasDerivAt_kDeriv2 (v : ℝ) (c : ℂ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kDeriv2 v c a t) (kDeriv22 v c a b) b := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(2 * (t - c.im) / v)) (-(2 * 1 / v)) b :=
    ((((hasDerivAt_id b).sub_const c.im).const_mul 2).div_const v).neg
  refine ((hlin.mul (hasDerivAt_k_2 v c a b)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [kDeriv2, kDeriv22]; ring

private lemma hasDerivAt_m_1 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ constellationMixtureDensity x v ((s : ℂ) + (b : ℂ) * Complex.I))
      (mDeriv1 x v a b) a :=
  ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_k_1 v (x i) a b).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ constellationMixtureDensity_apply x v _)

private lemma hasDerivAt_m_2 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ constellationMixtureDensity x v ((a : ℂ) + (t : ℂ) * Complex.I))
      (mDeriv2 x v a b) b :=
  ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_k_2 v (x i) a b).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ constellationMixtureDensity_apply x v _)

private lemma hasDerivAt_mDeriv1 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) :
    HasDerivAt (fun s : ℝ ↦ mDeriv1 x v s b) (mDeriv11 x v a b) a := by
  simp only [mDeriv1, mDeriv11]
  exact (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_kDeriv1 v (x i) a b).const_mul _

private lemma hasDerivAt_mDeriv2 {ι : Type*} [Fintype ι] (x : ι → ℂ) (v a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mDeriv2 x v a t) (mDeriv22 x v a b) b := by
  simp only [mDeriv2, mDeriv22]
  exact (HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_kDeriv2 v (x i) a b).const_mul _

private lemma four_mul_mixtureDerivV_eq {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) (z : ℂ) :
    4 * mixtureDerivV x v z = mDeriv11 x v z.re z.im + mDeriv22 x v z.re z.im := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  rw [mixtureDerivV, mDeriv11, mDeriv22, ← mul_add, ← Finset.sum_add_distrib, ← mul_assoc,
    mul_comm (4 : ℝ) _, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelDerivV, kDeriv11, kDeriv22, hz]
  have hns : Complex.normSq (z - x i) = (z.re - (x i).re) ^ 2 + (z.im - (x i).im) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq]
  rw [hns]; ring

private lemma mDeriv1_eq_score {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    mDeriv1 x v z.re z.im =
      -(2 / v) * (z.re - (constellationPosteriorMean x v z).re) *
        constellationMixtureDensity x v z := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  set m : ℂ := constellationPosteriorMean x v z
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_k : ∑ i : ι, complexAWGNKernelDensity v (z - x i) =
      (Fintype.card ι : ℝ) * constellationMixtureDensity x v z := by
    rw [constellationMixtureDensity_apply]; field_simp [hcard]
  have hre : ∑ i : ι, complexAWGNKernelDensity v (z - x i) * (m - x i).re = 0 := by
    have h := congrArg Complex.re (sum_kernel_smul_sub_posteriorMean_eq_zero x hv z)
    simpa only [Complex.zero_re, Complex.re_sum, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  have hsum : ∑ i : ι, kDeriv1 v (x i) z.re z.im =
      -(2 / v) * (z.re - m.re) * ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) := by
    simp only [kDeriv1, hz]
    calc ∑ i : ι, -(2 * (z.re - (x i).re) / v) * complexAWGNKernelDensity v (z - x i)
        = -(2 / v) * ∑ i : ι, (complexAWGNKernelDensity v (z - x i) * (z.re - m.re) +
            complexAWGNKernelDensity v (z - x i) * (m - x i).re) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Complex.sub_re]; ring
      _ = -(2 / v) * ((z.re - m.re) * ∑ i : ι, complexAWGNKernelDensity v (z - x i) + 0) := by
          rw [Finset.sum_add_distrib, hre, ← Finset.sum_mul, mul_comm _ (z.re - m.re)]
      _ = -(2 / v) * (z.re - m.re) * ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) :=
          by rw [hsum_k, add_zero]; ring
  rw [mDeriv1, hsum]; field_simp [hcard]

private lemma mDeriv2_eq_score {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) (z : ℂ) :
    mDeriv2 x v z.re z.im =
      -(2 / v) * (z.im - (constellationPosteriorMean x v z).im) *
        constellationMixtureDensity x v z := by
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  set m : ℂ := constellationPosteriorMean x v z
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_k : ∑ i : ι, complexAWGNKernelDensity v (z - x i) =
      (Fintype.card ι : ℝ) * constellationMixtureDensity x v z := by
    rw [constellationMixtureDensity_apply]; field_simp [hcard]
  have him : ∑ i : ι, complexAWGNKernelDensity v (z - x i) * (m - x i).im = 0 := by
    have h := congrArg Complex.im (sum_kernel_smul_sub_posteriorMean_eq_zero x hv z)
    simpa only [Complex.zero_im, Complex.im_sum, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h
  have hsum : ∑ i : ι, kDeriv2 v (x i) z.re z.im =
      -(2 / v) * (z.im - m.im) * ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) := by
    simp only [kDeriv2, hz]
    calc ∑ i : ι, -(2 * (z.im - (x i).im) / v) * complexAWGNKernelDensity v (z - x i)
        = -(2 / v) * ∑ i : ι, (complexAWGNKernelDensity v (z - x i) * (z.im - m.im) +
            complexAWGNKernelDensity v (z - x i) * (m - x i).im) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Complex.sub_im]; ring
      _ = -(2 / v) * ((z.im - m.im) * ∑ i : ι, complexAWGNKernelDensity v (z - x i) + 0) := by
          rw [Finset.sum_add_distrib, him, ← Finset.sum_mul, mul_comm _ (z.im - m.im)]
      _ = -(2 / v) * (z.im - m.im) * ((Fintype.card ι : ℝ) * constellationMixtureDensity x v z) :=
          by rw [hsum_k, add_zero]; ring
  rw [mDeriv2, hsum]; field_simp [hcard]

private lemma continuous_mDeriv1_z {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    Continuous (fun z : ℂ ↦ mDeriv1 x v z.re z.im) := by
  simp only [mDeriv1, kDeriv1]
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ Continuous.mul (by fun_prop) ?_)
  exact (continuous_complexAWGNKernelDensity v).comp (by fun_prop)

private lemma continuous_mDeriv2_z {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    Continuous (fun z : ℂ ↦ mDeriv2 x v z.re z.im) := by
  simp only [mDeriv2, kDeriv2]
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ Continuous.mul (by fun_prop) ?_)
  exact (continuous_complexAWGNKernelDensity v).comp (by fun_prop)

private lemma continuous_mDeriv11_z {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    Continuous (fun z : ℂ ↦ mDeriv11 x v z.re z.im) := by
  simp only [mDeriv11, kDeriv11]
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ Continuous.mul (by fun_prop) ?_)
  exact (continuous_complexAWGNKernelDensity v).comp (by fun_prop)

private lemma continuous_mDeriv22_z {ι : Type*} [Fintype ι] (x : ι → ℂ) (v : ℝ) :
    Continuous (fun z : ℂ ↦ mDeriv22 x v z.re z.im) := by
  simp only [mDeriv22, kDeriv22]
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ Continuous.mul (by fun_prop) ?_)
  exact (continuous_complexAWGNKernelDensity v).comp (by fun_prop)

private lemma integrable_log_mul_secondDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) {m : ℂ → ℝ} (hm_cont : Continuous m)
    (k : ℂ → ℝ → ℝ → ℝ) (hm_eq : ∀ z, m z = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, k (x i) z.re z.im)
    (hk_le : ∀ z (i : ι), |k (x i) z.re z.im| ≤
      (4 * (2 * ‖z‖ ^ 2 + 2 * (∑ j : ι, ‖x j‖) ^ 2) / v ^ 2 + 2 / v) *
        complexAWGNKernelDensity v (z - x i)) :
    Integrable (fun z : ℂ ↦ Real.log (constellationMixtureDensity x v z) * m z) := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  set C_p : ℝ := (Real.pi * v)⁻¹ * Real.exp (R ^ 2 / v)
  refine (integrable_mul_log_of_bound x hv hm_cont
    (A := (8 * R ^ 2 / v ^ 2 + 2 / v) * C_p) (B := (8 / v ^ 2) * C_p) fun z ↦ ?_).congr
    (ae_of_all _ fun z ↦ mul_comm _ _)
  have hm_le : |m z| ≤
      (4 * (2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v ^ 2 + 2 / v) * constellationMixtureDensity x v z := by
    rw [hm_eq z, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      constellationMixtureDensity_apply, ← mul_assoc,
      mul_comm (4 * (2 * ‖z‖ ^ 2 + 2 * R ^ 2) / v ^ 2 + 2 / v) _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hk_le z i
  rw [Real.norm_eq_abs]
  exact hm_le.trans ((mul_le_mul_of_nonneg_left
    (constellationMixtureDensity_le_of_mem_Icc x hv ⟨le_rfl, le_rfl⟩ z)
    (by positivity)).trans_eq (by ring))

private lemma integrable_log_mul_mDeriv11 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      Real.log (constellationMixtureDensity x v z) * mDeriv11 x v z.re z.im) := by
  refine integrable_log_mul_secondDeriv x hv (continuous_mDeriv11_z x v) (kDeriv11 v)
    (fun _ ↦ rfl) fun z i ↦ ?_
  rw [kDeriv11, Complex.re_add_im, abs_mul, abs_of_nonneg (complexAWGNKernelDensity_nonneg hv.le _)]
  refine mul_le_mul_of_nonneg_right ?_ (complexAWGNKernelDensity_nonneg hv.le _)
  have h1 : (z.re - (x i).re) ^ 2 ≤ Complex.normSq (z - x i) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hre_le := h1.trans (normSq_sub_le
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)))
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr)

private lemma integrable_log_mul_mDeriv22 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      Real.log (constellationMixtureDensity x v z) * mDeriv22 x v z.re z.im) := by
  refine integrable_log_mul_secondDeriv x hv (continuous_mDeriv22_z x v) (kDeriv22 v)
    (fun _ ↦ rfl) fun z i ↦ ?_
  rw [kDeriv22, Complex.re_add_im, abs_mul, abs_of_nonneg (complexAWGNKernelDensity_nonneg hv.le _)]
  refine mul_le_mul_of_nonneg_right ?_ (complexAWGNKernelDensity_nonneg hv.le _)
  have h1 : (z.im - (x i).im) ^ 2 ≤ Complex.normSq (z - x i) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have him_le := h1.trans (normSq_sub_le
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)))
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; gcongr)

private lemma integrable_sq_score_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) {m : ℂ → ℝ} (hm_cont : Continuous m)
    (coord : ℂ → ℝ) (hcoord_le : ∀ w : ℂ, |coord w| ≤ ‖w‖)
    (hm_eq : ∀ z : ℂ, m z = -(2 / v) * (coord z - coord (constellationPosteriorMean x v z)) *
      constellationMixtureDensity x v z) :
    Integrable (fun z : ℂ ↦ (m z) ^ 2 / constellationMixtureDensity x v z) := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  set C_p : ℝ := (Real.pi * v)⁻¹ * Real.exp (R ^ 2 / v)
  have hcont : Continuous (fun z : ℂ ↦ (m z) ^ 2 / constellationMixtureDensity x v z) :=
    (hm_cont.pow 2).div (continuous_constellationMixtureDensity x v)
      fun z ↦ (constellationMixtureDensity_pos x hv z).ne'
  refine (integrable_poly2_exp ((8 * R ^ 2 / v ^ 2) * C_p) ((8 / v ^ 2) * C_p) v hv).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hp_pos : 0 < constellationMixtureDensity x v z := constellationMixtureDensity_pos x hv z
  have hf_eq : (m z) ^ 2 / constellationMixtureDensity x v z =
      (4 / v ^ 2) * (coord z - coord (constellationPosteriorMean x v z)) ^ 2 *
        constellationMixtureDensity x v z := by
    rw [hm_eq z]; field_simp [hp_pos.ne']; ring
  have h1 : |coord z - coord (constellationPosteriorMean x v z)| ≤ ‖z‖ + R :=
    (abs_sub _ _).trans (add_le_add (hcoord_le z)
      ((hcoord_le _).trans (norm_constellationPosteriorMean_le x hv z)))
  have hsq : (coord z - coord (constellationPosteriorMean x v z)) ^ 2 ≤
      2 * ‖z‖ ^ 2 + 2 * R ^ 2 := by
    calc (coord z - coord (constellationPosteriorMean x v z)) ^ 2
        = |coord z - coord (constellationPosteriorMean x v z)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖z‖ + R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ 2 * ‖z‖ ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (‖z‖ - R)]
  rw [hf_eq, Real.norm_of_nonneg (by positivity)]
  calc (4 / v ^ 2) * (coord z - coord (constellationPosteriorMean x v z)) ^ 2 *
          constellationMixtureDensity x v z
      ≤ (4 / v ^ 2) * (2 * ‖z‖ ^ 2 + 2 * R ^ 2) * (C_p * Real.exp (-‖z‖ ^ 2 / (2 * v))) := by
        gcongr; exact constellationMixtureDensity_le_of_mem_Icc x hv ⟨le_rfl, le_rfl⟩ z
    _ = _ := by ring

private lemma integrable_sq_mDeriv1_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      (mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z) :=
  integrable_sq_score_div x hv (continuous_mDeriv1_z x v) Complex.re Complex.abs_re_le_norm
    (mDeriv1_eq_score x hv)

private lemma integrable_sq_mDeriv2_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z) :=
  integrable_sq_score_div x hv (continuous_mDeriv2_z x v) Complex.im Complex.abs_im_le_norm
    (mDeriv2_eq_score x hv)

private lemma integrable_log_mul_firstDeriv {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) {m : ℂ → ℝ} (hm_cont : Continuous m)
    (coord : ℂ → ℝ) (hcoord_le : ∀ w : ℂ, |coord w| ≤ ‖w‖)
    (hm_eq : ∀ z : ℂ, m z = -(2 / v) * (coord z - coord (constellationPosteriorMean x v z)) *
      constellationMixtureDensity x v z) :
    Integrable (fun z : ℂ ↦ Real.log (constellationMixtureDensity x v z) * m z) := by
  set R : ℝ := ∑ i : ι, ‖x i‖
  set C_p : ℝ := (Real.pi * v)⁻¹ * Real.exp (R ^ 2 / v)
  refine (integrable_mul_log_of_bound x hv hm_cont
    (A := (2 / v * (1 + R)) * C_p) (B := (2 / v) * C_p) fun z ↦ ?_).congr
    (ae_of_all _ fun z ↦ mul_comm _ _)
  have hm_le : |m z| ≤ (2 / v) * (‖z‖ + R) * constellationMixtureDensity x v z := by
    rw [hm_eq z, abs_mul, abs_mul, abs_of_nonneg (constellationMixtureDensity_nonneg x hv.le z),
      abs_neg, abs_of_nonneg (by positivity)]
    have h1 : |coord z - coord (constellationPosteriorMean x v z)| ≤ ‖z‖ + R :=
      (abs_sub _ _).trans (add_le_add (hcoord_le z)
        ((hcoord_le _).trans (norm_constellationPosteriorMean_le x hv z)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (constellationMixtureDensity_nonneg x hv.le z)
  have hnorm : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [Real.norm_eq_abs]
  calc |m z| ≤ (2 / v) * (‖z‖ + R) * (C_p * Real.exp (-‖z‖ ^ 2 / (2 * v))) :=
        hm_le.trans (mul_le_mul_of_nonneg_left
          (constellationMixtureDensity_le_of_mem_Icc x hv ⟨le_rfl, le_rfl⟩ z) (by positivity))
    _ ≤ (2 / v) * ((1 + ‖z‖ ^ 2) + R) * (C_p * Real.exp (-‖z‖ ^ 2 / (2 * v))) := by gcongr
    _ = _ := by ring

private lemma integrable_log_mul_mDeriv1 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      Real.log (constellationMixtureDensity x v z) * mDeriv1 x v z.re z.im) :=
  integrable_log_mul_firstDeriv x hv (continuous_mDeriv1_z x v) Complex.re Complex.abs_re_le_norm
    (mDeriv1_eq_score x hv)

private lemma integrable_log_mul_mDeriv2 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦
      Real.log (constellationMixtureDensity x v z) * mDeriv2 x v z.re z.im) :=
  integrable_log_mul_firstDeriv x hv (continuous_mDeriv2_z x v) Complex.im Complex.abs_im_le_norm
    (mDeriv2_eq_score x hv)

private lemma integral_log_mixture_mul_mDeriv11 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mDeriv11 x v z.re z.im =
      -∫ z : ℂ, (mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z := by
  let f₁ : ℂ → ℝ := fun z ↦
    Real.log (constellationMixtureDensity x v z) * mDeriv11 x v z.re z.im
  let f₂ : ℂ → ℝ := fun z ↦
    (mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z
  let f₃ : ℂ → ℝ := fun z ↦
    Real.log (constellationMixtureDensity x v z) * mDeriv1 x v z.re z.im
  let e := Complex.measurableEquivRealProd
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hg₁ : Integrable (fun p : ℝ × ℝ ↦ f₁ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_log_mul_mDeriv11 x hv)
  have hg₂ : Integrable (fun p : ℝ × ℝ ↦ f₂ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_sq_mDeriv1_div x hv)
  have hg₃ : Integrable (fun p : ℝ × ℝ ↦ f₃ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_log_mul_mDeriv1 x hv)
  have hae : ∀ᵐ b : ℝ ∂volume, ∫ a : ℝ, f₁ (e.symm (a, b)) = -∫ a : ℝ, f₂ (e.symm (a, b)) := by
    filter_upwards [hg₁.prod_left_ae, hg₂.prod_left_ae, hg₃.prod_left_ae] with b hb₁ hb₂ hb₃
    have he_eq : ∀ a : ℝ, e.symm (a, b) = (a : ℂ) + (b : ℂ) * Complex.I := fun a ↦ by
      apply Complex.ext <;> simp [e]
    let u : ℝ → ℝ := fun a ↦
      Real.log (constellationMixtureDensity x v ((a : ℂ) + (b : ℂ) * Complex.I))
    let u' : ℝ → ℝ := fun a ↦ mDeriv1 x v a b /
      constellationMixtureDensity x v ((a : ℂ) + (b : ℂ) * Complex.I)
    let w : ℝ → ℝ := fun a ↦ mDeriv1 x v a b
    let w' : ℝ → ℝ := fun a ↦ mDeriv11 x v a b
    have hu : ∀ a ∈ tsupport w, HasDerivAt u (u' a) a := fun a _ ↦
      (hasDerivAt_m_1 x v a b).log (constellationMixtureDensity_pos x hv _).ne'
    have hw : ∀ a ∈ tsupport u, HasDerivAt w (w' a) a := fun a _ ↦ hasDerivAt_mDeriv1 x v a b
    have huv' : Integrable (u * w') := hb₁.congr (ae_of_all _ fun a ↦ by
      dsimp only [Pi.mul_apply, u, w', f₁]; rw [he_eq a]; simp)
    have hu'v : Integrable (u' * w) := hb₂.congr (ae_of_all _ fun a ↦ by
      dsimp only [Pi.mul_apply, u', w, f₂]; rw [he_eq a]; simp; ring)
    have huv : Integrable (u * w) := hb₃.congr (ae_of_all _ fun a ↦ by
      dsimp only [Pi.mul_apply, u, w, f₃]; rw [he_eq a]; simp)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hw huv' hu'v huv
    have lhs_eq : ∫ a : ℝ, f₁ (e.symm (a, b)) = ∫ a : ℝ, u a * w' a :=
      integral_congr_ae (ae_of_all _ fun a ↦ by dsimp only [u, w', f₁]; rw [he_eq a]; simp)
    have rhs_eq : ∫ a : ℝ, f₂ (e.symm (a, b)) = ∫ a : ℝ, u' a * w a :=
      integral_congr_ae (ae_of_all _ fun a ↦ by dsimp only [u', w, f₂]; rw [he_eq a]; simp; ring)
    rw [lhs_eq, rhs_eq, hibp]
  calc ∫ z : ℂ, f₁ z
      = ∫ p : ℝ × ℝ, f₁ (e.symm p) := (hmp.integral_comp' f₁).symm
    _ = ∫ b : ℝ, ∫ a : ℝ, f₁ (e.symm (a, b)) := by
        rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hg₁]
    _ = ∫ b : ℝ, -∫ a : ℝ, f₂ (e.symm (a, b)) := integral_congr_ae hae
    _ = -∫ b : ℝ, ∫ a : ℝ, f₂ (e.symm (a, b)) := integral_neg _
    _ = -∫ p : ℝ × ℝ, f₂ (e.symm p) := by
        rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hg₂]
    _ = -∫ z : ℂ, f₂ z := by rw [hmp.integral_comp' f₂]

private lemma integral_log_mixture_mul_mDeriv22 {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mDeriv22 x v z.re z.im =
      -∫ z : ℂ, (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z := by
  let f₁ : ℂ → ℝ := fun z ↦
    Real.log (constellationMixtureDensity x v z) * mDeriv22 x v z.re z.im
  let f₂ : ℂ → ℝ := fun z ↦
    (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z
  let f₃ : ℂ → ℝ := fun z ↦
    Real.log (constellationMixtureDensity x v z) * mDeriv2 x v z.re z.im
  let e := Complex.measurableEquivRealProd
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hg₁ : Integrable (fun p : ℝ × ℝ ↦ f₁ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_log_mul_mDeriv22 x hv)
  have hg₂ : Integrable (fun p : ℝ × ℝ ↦ f₂ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_sq_mDeriv2_div x hv)
  have hg₃ : Integrable (fun p : ℝ × ℝ ↦ f₃ (e.symm p)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_log_mul_mDeriv2 x hv)
  have hae : ∀ᵐ a : ℝ ∂volume, ∫ b : ℝ, f₁ (e.symm (a, b)) = -∫ b : ℝ, f₂ (e.symm (a, b)) := by
    filter_upwards [hg₁.prod_right_ae, hg₂.prod_right_ae, hg₃.prod_right_ae] with a ha₁ ha₂ ha₃
    have he_eq : ∀ b : ℝ, e.symm (a, b) = (a : ℂ) + (b : ℂ) * Complex.I := fun b ↦ by
      apply Complex.ext <;> simp [e]
    let u : ℝ → ℝ := fun b ↦
      Real.log (constellationMixtureDensity x v ((a : ℂ) + (b : ℂ) * Complex.I))
    let u' : ℝ → ℝ := fun b ↦ mDeriv2 x v a b /
      constellationMixtureDensity x v ((a : ℂ) + (b : ℂ) * Complex.I)
    let w : ℝ → ℝ := fun b ↦ mDeriv2 x v a b
    let w' : ℝ → ℝ := fun b ↦ mDeriv22 x v a b
    have hu : ∀ b ∈ tsupport w, HasDerivAt u (u' b) b := fun b _ ↦
      (hasDerivAt_m_2 x v a b).log (constellationMixtureDensity_pos x hv _).ne'
    have hw : ∀ b ∈ tsupport u, HasDerivAt w (w' b) b := fun b _ ↦ hasDerivAt_mDeriv2 x v a b
    have huv' : Integrable (u * w') := ha₁.congr (ae_of_all _ fun b ↦ by
      dsimp only [Pi.mul_apply, u, w', f₁]; rw [he_eq b]; simp)
    have hu'v : Integrable (u' * w) := ha₂.congr (ae_of_all _ fun b ↦ by
      dsimp only [Pi.mul_apply, u', w, f₂]; rw [he_eq b]; simp; ring)
    have huv : Integrable (u * w) := ha₃.congr (ae_of_all _ fun b ↦ by
      dsimp only [Pi.mul_apply, u, w, f₃]; rw [he_eq b]; simp)
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hw huv' hu'v huv
    have lhs_eq : ∫ b : ℝ, f₁ (e.symm (a, b)) = ∫ b : ℝ, u b * w' b :=
      integral_congr_ae (ae_of_all _ fun b ↦ by dsimp only [u, w', f₁]; rw [he_eq b]; simp)
    have rhs_eq : ∫ b : ℝ, f₂ (e.symm (a, b)) = ∫ b : ℝ, u' b * w b :=
      integral_congr_ae (ae_of_all _ fun b ↦ by dsimp only [u', w, f₂]; rw [he_eq b]; simp; ring)
    rw [lhs_eq, rhs_eq, hibp]
  calc ∫ z : ℂ, f₁ z
      = ∫ p : ℝ × ℝ, f₁ (e.symm p) := (hmp.integral_comp' f₁).symm
    _ = ∫ a : ℝ, ∫ b : ℝ, f₁ (e.symm (a, b)) := by
        rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hg₁]
    _ = ∫ a : ℝ, -∫ b : ℝ, f₂ (e.symm (a, b)) := integral_congr_ae hae
    _ = -∫ a : ℝ, ∫ b : ℝ, f₂ (e.symm (a, b)) := integral_neg _
    _ = -∫ p : ℝ × ℝ, f₂ (e.symm p) := by
        rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hg₂]
    _ = -∫ z : ℂ, f₂ z := by rw [hmp.integral_comp' f₂]

/-- **Complex Guo–Shamai–Verdú I-MMSE identity** (in nats): for every finite nonempty constellation
`x : ι → ℂ` and positive SNR `γ > 0`, `HasDerivAt (constellationAWGNMutualInfoNat x)
(constellationAWGNMMSE x γ) γ`. -/
theorem hasDerivAt_constellationAWGNMutualInfoNat {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (constellationAWGNMutualInfoNat x) (constellationAWGNMMSE x γ) γ := by
  set v : ℝ := γ⁻¹
  have hv : 0 < v := inv_pos.mpr hγ
  have hH := hasDerivAt_entropy_v x hv
  have hibp1 := integral_log_mixture_mul_mDeriv11 x hv
  have hibp2 := integral_log_mixture_mul_mDeriv22 x hv
  have hint1 := integrable_log_mul_mDeriv11 x hv
  have hint2 := integrable_log_mul_mDeriv22 x hv
  have hscore1_int := integrable_sq_mDeriv1_div x hv
  have hscore2_int := integrable_sq_mDeriv2_div x hv
  have hscore_eq : ∀ z : ℂ,
      4⁻¹ * ((mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z +
        (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z) =
      v⁻¹ ^ 2 * (constellationMixtureDensity x v z *
        Complex.normSq (z - constellationPosteriorMean x v z)) := fun z ↦ by
    have hp_pos : 0 < constellationMixtureDensity x v z := constellationMixtureDensity_pos x hv z
    rw [mDeriv1_eq_score x hv z, mDeriv2_eq_score x hv z]
    have hns : Complex.normSq (z - constellationPosteriorMean x v z) =
        (z.re - (constellationPosteriorMean x v z).re) ^ 2 +
          (z.im - (constellationPosteriorMean x v z).im) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sq]
    rw [hns]; field_simp [hp_pos.ne', hv.ne']; ring
  have hH_val : ∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z =
      -(v⁻¹ - v⁻¹ ^ 2 * constellationAWGNMMSE x γ) := by
    calc ∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mixtureDerivV x v z
        = ∫ z : ℂ, 4⁻¹ * (Real.log (constellationMixtureDensity x v z) * mDeriv11 x v z.re z.im +
            Real.log (constellationMixtureDensity x v z) * mDeriv22 x v z.re z.im) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have h4 := congrArg (Real.log (constellationMixtureDensity x v z) * ·)
            (four_mul_mixtureDerivV_eq x v z)
          linarith
      _ = 4⁻¹ * ((∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mDeriv11 x v z.re z.im) +
            (∫ z : ℂ, Real.log (constellationMixtureDensity x v z) * mDeriv22 x v z.re z.im)) := by
          rw [integral_const_mul, integral_add hint1 hint2]
      _ = -(4⁻¹ * ((∫ z : ℂ, (mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z) +
            (∫ z : ℂ, (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z))) := by
          rw [hibp1, hibp2]; ring
      _ = -(∫ z : ℂ, 4⁻¹ * ((mDeriv1 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z +
            (mDeriv2 x v z.re z.im) ^ 2 / constellationMixtureDensity x v z)) := by
          rw [integral_const_mul, integral_add hscore1_int hscore2_int]
      _ = -(∫ z : ℂ, v⁻¹ ^ 2 * (constellationMixtureDensity x v z *
            Complex.normSq (z - constellationPosteriorMean x v z))) := by
          congr 1; exact integral_congr_ae (ae_of_all _ hscore_eq)
      _ = -(v⁻¹ ^ 2 * (v - constellationAWGNMMSE x γ)) := by
          rw [integral_const_mul, integral_mixture_mul_normSq_sub_posteriorMean x hv]
          simp only [v, inv_inv]
      _ = -(v⁻¹ - v⁻¹ ^ 2 * constellationAWGNMMSE x γ) := by
          field_simp [hv.ne']
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ -(∫ z : ℂ, constellationMixtureDensity x s⁻¹ z *
        Real.log (constellationMixtureDensity x s⁻¹ z)))
      (constellationAWGNMMSE x γ - γ⁻¹) γ := by
    refine (hH.neg.comp γ (hasDerivAt_inv hγ.ne')).congr_deriv ?_
    rw [hH_val]; dsimp only [v]; field_simp [hγ.ne']; ring
  have hnoise : HasDerivAt (fun s : ℝ ↦ 1 + Real.log (Real.pi * s⁻¹)) (-γ⁻¹) γ := by
    have hlog_eq : ∀ᶠ s in 𝓝 γ, 1 + Real.log (Real.pi * s⁻¹) =
        1 + Real.log Real.pi - Real.log s :=
      eventually_of_mem (Ioi_mem_nhds hγ) fun s (hs : 0 < s) ↦ by
        rw [Real.log_mul Real.pi_pos.ne' (inv_pos.mpr hs).ne', Real.log_inv]; ring
    exact (((hasDerivAt_const γ (1 + Real.log Real.pi)).sub
      (Real.hasDerivAt_log hγ.ne')).congr_of_eventuallyEq hlog_eq).congr_deriv (by ring)
  refine (hcomp.sub hnoise).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hγ)
    fun s (hs : 0 < s) ↦ ?_) |>.congr_deriv (by ring)
  exact constellationAWGNMutualInfoNat_eq_entropy x hs

/-- **Complex Guo–Shamai–Verdú I-MMSE identity** (in bits): for every finite nonempty constellation
`x : ι → ℂ` and positive SNR `γ > 0`, `HasDerivAt (constellationAWGNMutualInfoBits x)
(constellationAWGNMMSE x γ / Real.log 2) γ`. -/
theorem hasDerivAt_constellationAWGNMutualInfoBits {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (constellationAWGNMutualInfoBits x) (constellationAWGNMMSE x γ / Real.log 2) γ :=
  ((hasDerivAt_constellationAWGNMutualInfoNat x hγ).div_const (Real.log 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ constellationAWGNMutualInfoBits_apply x s)

end PlanarIBPAndIMMSE

/-! ### 3. Zero-SNR limit, continuity, concavity, monotonicity, and examples -/

section GlobalPropertiesAndWitnesses

/-- Right-hand limit at zero SNR: `constellationAWGNMutualInfoNat x γ → 0` as `γ → 0⁺`. -/
theorem tendsto_constellationAWGNMutualInfoNat_zero_right {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) : Tendsto (constellationAWGNMutualInfoNat x) (𝓝[>] 0) (𝓝 0) := by
  set C : ℝ := (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ j : ι, Complex.normSq (x i - x j)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hub : ∀ γ : ℝ, 0 < γ → constellationAWGNMutualInfoNat x γ ≤ γ * C := fun γ hγ ↦ by
    have hpt : ∀ i : ι, ∀ n : ℂ,
        Real.log (Fintype.card ι) - Real.log (∑ j : ι,
          Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
          γ * (Complex.normSq (x i - x j + n) - Complex.normSq n) := fun i n ↦ by
      let g : ι → ℝ := fun j ↦ Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n))
      let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
      have hw_sum : ∑ j ∈ (Finset.univ : Finset ι), w j = 1 := by
        simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hcard_pos.ne'
      have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (t := Finset.univ) (w := w) (p := g) (fun _ _ ↦ by dsimp only [w]; positivity)
        hw_sum (fun j _ ↦ Real.exp_pos _)
      have hsum_pos : 0 < ∑ j : ι, g j :=
        Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hrhs : Real.log (∑ j ∈ Finset.univ, w j • g j) =
          Real.log (∑ j : ι, g j) - Real.log (Fintype.card ι) := by
        simp only [w, smul_eq_mul, ← Finset.mul_sum]
        rw [Real.log_mul (inv_ne_zero hcard_pos.ne') hsum_pos.ne', Real.log_inv]; ring
      have hlhs : ∑ j ∈ Finset.univ, w j • Real.log (g j) =
          -((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
            γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)) := by
        simp only [w, smul_eq_mul, g, Real.log_exp, ← Finset.mul_sum, neg_mul,
          Finset.sum_neg_distrib]
        ring
      rw [hlhs, hrhs] at hjensen
      linarith
    have hid_int : Integrable id (complexGaussian1D 0 γ⁻¹) :=
      (memLp_id_complexGaussian1D 0 γ⁻¹ 1 (by simp)).integrable le_rfl
    have hre_zero : ∫ n : ℂ, n.re ∂complexGaussian1D 0 γ⁻¹ = 0 := by
      have h := Complex.reCLM.integral_comp_comm hid_int
      simpa only [Complex.reCLM_apply, id_eq, integral_id_complexGaussian1D,
        Complex.zero_re] using h
    have him_zero : ∫ n : ℂ, n.im ∂complexGaussian1D 0 γ⁻¹ = 0 := by
      have h := Complex.imCLM.integral_comp_comm hid_int
      simpa only [Complex.imCLM_apply, id_eq, integral_id_complexGaussian1D,
        Complex.zero_im] using h
    have hre_int : Integrable (fun n : ℂ ↦ n.re) (complexGaussian1D 0 γ⁻¹) :=
      Complex.reCLM.integrable_comp hid_int
    have him_int : Integrable (fun n : ℂ ↦ n.im) (complexGaussian1D 0 γ⁻¹) :=
      Complex.imCLM.integrable_comp hid_int
    have hexp_diff : ∀ i j : ι, (fun n : ℂ ↦ Complex.normSq (x i - x j + n) - Complex.normSq n) =
        fun n ↦ Complex.normSq (x i - x j) + 2 * (x i - x j).re * n.re +
          2 * (x i - x j).im * n.im := fun i j ↦ funext fun n ↦ by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    have hint_diff : ∀ i j : ι, Integrable
        (fun n : ℂ ↦ Complex.normSq (x i - x j + n) - Complex.normSq n)
        (complexGaussian1D 0 γ⁻¹) := fun i j ↦ by
      rw [hexp_diff i j]
      exact ((integrable_const _).add (hre_int.const_mul _)).add (him_int.const_mul _)
    have heval : ∀ i j : ι,
        ∫ n : ℂ, (Complex.normSq (x i - x j + n) - Complex.normSq n) ∂complexGaussian1D 0 γ⁻¹ =
          Complex.normSq (x i - x j) := fun i j ↦ by
      rw [hexp_diff i j,
        integral_add (f := fun n : ℂ ↦ Complex.normSq (x i - x j) + 2 * (x i - x j).re * n.re)
          (g := fun n : ℂ ↦ 2 * (x i - x j).im * n.im)
          ((integrable_const _).add (hre_int.const_mul _)) (him_int.const_mul _),
        integral_add (f := fun _ : ℂ ↦ Complex.normSq (x i - x j))
          (g := fun n : ℂ ↦ 2 * (x i - x j).re * n.re)
          (integrable_const _) (hre_int.const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_const_mul, hre_zero, him_zero, mul_zero, mul_zero, add_zero, add_zero]
    have hterm : ∀ i : ι,
        Real.log (Fintype.card ι) - ∫ n : ℂ, Real.log (∑ j : ι,
          Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
          ∂complexGaussian1D 0 γ⁻¹ ≤
        γ * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Complex.normSq (x i - x j) := fun i ↦ by
      have hint_rhs : Integrable (fun n : ℂ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι,
          γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)) (complexGaussian1D 0 γ⁻¹) :=
        (integrable_finsetSum _ fun j _ ↦ (hint_diff i j).const_mul γ).const_mul _
      have hmono := integral_mono ((integrable_const _).sub (integrable_log_ratioSum x hγ i))
        hint_rhs fun n ↦ hpt i n
      rw [Pi.sub_def, integral_sub (integrable_const _) (integrable_log_ratioSum x hγ i),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ (hint_diff i j).const_mul γ] at hmono
      simp_rw [integral_const_mul, heval i] at hmono
      linarith [show (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, γ * Complex.normSq (x i - x j) =
          γ * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Complex.normSq (x i - x j) by
        rw [← Finset.mul_sum]; ring]
    rw [constellationAWGNMutualInfoNat_of_pos x hγ]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι)))
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at havg
    calc Real.log (Fintype.card ι) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ n : ℂ, Real.log (∑ j : ι,
            Real.exp (-γ * (Complex.normSq (x i - x j + n) - Complex.normSq n)))
            ∂complexGaussian1D 0 γ⁻¹
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
            γ * (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Complex.normSq (x i - x j) := havg
      _ = γ * C := by dsimp only [C]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hlin : Tendsto (fun γ : ℝ ↦ γ * C) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun γ : ℝ ↦ γ * C) := continuous_id.mul continuous_const
    simpa only [zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
    (Eventually.of_forall fun γ ↦ constellationAWGNMutualInfoNat_nonneg x γ)
    (eventually_mem_nhdsWithin.mono fun γ (hγ : 0 < γ) ↦ hub γ hγ)

/-- Continuity of `constellationAWGNMutualInfoNat x` on `[0, ∞)`. -/
theorem continuousOn_constellationAWGNMutualInfoNat_Ici {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) : ContinuousOn (constellationAWGNMutualInfoNat x) (Set.Ici 0) := by
  intro γ hγ
  rcases eq_or_lt_of_le (hγ : 0 ≤ γ) with rfl | hγ_pos
  · have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext y; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, constellationAWGNMutualInfoNat_of_nonpos x le_rfl, hIci,
      nhdsWithin_insert]
    refine Tendsto.sup ?_ (tendsto_constellationAWGNMutualInfoNat_zero_right x)
    simpa only [constellationAWGNMutualInfoNat_of_nonpos x le_rfl] using
      tendsto_pure_nhds (constellationAWGNMutualInfoNat x) 0
  · exact (hasDerivAt_constellationAWGNMutualInfoNat x hγ_pos).continuousAt.continuousWithinAt

/-- Continuity of `constellationAWGNMutualInfoBits x` on `[0, ∞)`. -/
theorem continuousOn_constellationAWGNMutualInfoBits_Ici {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) : ContinuousOn (constellationAWGNMutualInfoBits x) (Set.Ici 0) := by
  simpa only [constellationAWGNMutualInfoBits_def] using
    (continuousOn_constellationAWGNMutualInfoNat_Ici x).div_const (Real.log 2)

/-- Concavity of `constellationAWGNMutualInfoBits x` on `[0, ∞)`. -/
theorem concaveOn_constellationAWGNMutualInfoBits {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) : ConcaveOn ℝ (Set.Ici 0) (constellationAWGNMutualInfoBits x) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (continuousOn_constellationAWGNMutualInfoBits_Ici x) ?_ ?_
  · rw [interior_Ici]
    intro γ hγ
    exact (hasDerivAt_constellationAWGNMutualInfoBits x hγ).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro γ₁ hγ₁ γ₂ hγ₂ hle
    rw [(hasDerivAt_constellationAWGNMutualInfoBits x hγ₁).deriv,
      (hasDerivAt_constellationAWGNMutualInfoBits x hγ₂).deriv]
    exact div_le_div_of_nonneg_right (antitoneOn_constellationAWGNMMSE x hγ₁ hγ₂ hle)
      (Real.log_pos one_lt_two).le

/-- Strict monotonicity of `constellationAWGNMutualInfoBits x` on `[0, ∞)` when `x` takes at
least two distinct values. -/
theorem strictMonoOn_constellationAWGNMutualInfoBits {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℂ) (hne : ∃ i j : ι, x i ≠ x j) :
    StrictMonoOn (constellationAWGNMutualInfoBits x) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun γ ↦ constellationAWGNMMSE x γ / Real.log 2) (convex_Ici 0)
    (continuousOn_constellationAWGNMutualInfoBits_Ici x) ?_ ?_
  · rw [interior_Ici]
    intro γ hγ
    exact (hasDerivAt_constellationAWGNMutualInfoBits x hγ).hasDerivWithinAt
  · rw [interior_Ici]
    intro γ hγ
    exact div_pos (constellationAWGNMMSE_pos x hγ.le hne) (Real.log_pos one_lt_two)

/-- Canonical unit-circle QPSK constellation `(1, i, -1, -i) : Fin 4 → ℂ`. -/
def qpskConstellation : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- Definitional unfolding of `qpskConstellation`. -/
theorem qpskConstellation_def :
    qpskConstellation = ![1, Complex.I, -1, -Complex.I] := (rfl)

/-- Non-vacuity witness for `qpskConstellation`: positive MMSE, strictly positive bit mutual
information below `log₂ 4`, and strict monotonicity on `[0, ∞)`. -/
theorem qpskConstellation_witness :
    (∀ γ : ℝ, 0 < γ → 0 < constellationAWGNMMSE qpskConstellation γ) ∧
      (∀ γ : ℝ, 0 < γ → 0 < constellationAWGNMutualInfoBits qpskConstellation γ ∧
        constellationAWGNMutualInfoBits qpskConstellation γ < Real.logb 2 4) ∧
      StrictMonoOn (constellationAWGNMutualInfoBits qpskConstellation) (Set.Ici 0) := by
  have hne : ∃ i j : Fin 4, qpskConstellation i ≠ qpskConstellation j :=
    ⟨0, 1, by simp [qpskConstellation_def, Complex.ext_iff]⟩
  have hstrict : StrictMonoOn (constellationAWGNMutualInfoBits qpskConstellation) (Set.Ici 0) :=
    strictMonoOn_constellationAWGNMutualInfoBits qpskConstellation hne
  refine ⟨fun γ hγ ↦ constellationAWGNMMSE_pos qpskConstellation hγ.le hne, fun γ hγ ↦ ⟨?_, ?_⟩,
    hstrict⟩
  · have hlt := hstrict (Set.mem_Ici.mpr le_rfl) (le_of_lt hγ) hγ
    rwa [constellationAWGNMutualInfoBits_of_nonpos _ le_rfl] at hlt
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      constellationAWGNMutualInfoBits_lt_logb_card (by decide) qpskConstellation hγ

/-- Degenerate constant-constellation witness: zero MMSE and zero mutual information for every
`γ : ℝ`. -/
theorem zeroConstellation_witness :
    (∀ γ : ℝ, constellationAWGNMMSE (fun _ : Fin 2 ↦ (0 : ℂ)) γ = 0) ∧
      (∀ γ : ℝ, constellationAWGNMutualInfoNat (fun _ : Fin 2 ↦ (0 : ℂ)) γ = 0) ∧
      (∀ γ : ℝ, constellationAWGNMutualInfoBits (fun _ : Fin 2 ↦ (0 : ℂ)) γ = 0) := by
  let z0 : Fin 2 → ℂ := fun _ ↦ 0
  have hmmse : ∀ γ : ℝ, constellationAWGNMMSE z0 γ = 0 := fun γ ↦ by
    refine le_antisymm ?_ (constellationAWGNMMSE_nonneg z0 γ)
    exact (constellationAWGNMMSE_le_var z0 γ).trans_eq (by simp [z0])
  have hnat : ∀ γ : ℝ, constellationAWGNMutualInfoNat z0 γ = 0 := fun γ ↦ by
    rcases le_or_gt γ 0 with hγ | hγ
    · exact constellationAWGNMutualInfoNat_of_nonpos z0 hγ
    · rw [constellationAWGNMutualInfoNat_of_pos z0 hγ]
      simp only [z0, zero_add, sub_self, mul_zero, Real.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.cast_ofNat]
      ring
  exact ⟨hmmse, hnat, fun γ ↦ by rw [constellationAWGNMutualInfoBits_apply, hnat γ, zero_div]⟩

end GlobalPropertiesAndWitnesses

end InformationTheory

module

public import PaperLib.Analysis.VonNeumannAlgebra.TensorProduct.ModularResolvent

import PaperLib.Analysis.OperatorAlgebraClassification.KCETomitaRes
import PaperLib.Analysis.OperatorAlgebraClassification.TomitaLyapunov
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Tensor Operator Lyapunov Equation and Cyclic-Separating Tomita Commutation

This module establishes the spectral-cutoff Lyapunov identity for the weak Fourier modular integral,
uniqueness of solutions to the two-sided tensor operator Lyapunov equation, and Tomita's commutation
theorem `(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant` in the cyclic-and-separating
case under standard Lean axioms.

## Main declarations

- `VonNeumannAlgebra.commutant_tensor_of_isCyclicVector_of_isSeparatingVector`: Tomita's
  commutation theorem when both factors admit cyclic and separating vectors.

## References

* Laurens T. Ligthart, David Gross, *The inflation hierarchy and the polarization hierarchy are
  complete for the quantum bilocal scenario*, arXiv:2212.11299 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped CStarAlgebra ComplexOrder FourierTransform InnerProductSpace TensorProduct
open Filter MeasureTheory Topology UniformSpace

universe u₁ u₂

namespace VonNeumannAlgebra

section CyclicSeparatingCase

variable {H₁ : Type u₁} {H₂ : Type u₂}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma two_sub_eq_cfc_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} (hRsa : IsSelfAdjoint R) :
    (2 : K →L[ℂ] K) - R = cfc (fun r : ℝ ↦ 2 - r) R := by
  have h2 : (2 : K →L[ℂ] K) = cfc (fun _ : ℝ ↦ (2 : ℝ)) R := by
    rw [cfc_const (2 : ℝ) R, map_ofNat]
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  rw [cfc_sub (fun _ : ℝ ↦ (2 : ℝ)) (fun r : ℝ ↦ r) R continuousOn_const continuousOn_id,
    ← h2, ← hRid]

private lemma exp_smul_regLog_eq_cfc_self {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {R : K →L[ℂ] K} (hRsa : IsSelfAdjoint R)
    {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    NormedSpace.exp (α • regLog R ε) = cfc (fun r : ℝ ↦ Real.exp (α * regLogFn ε r)) R := by
  have h1 : α • regLog R ε = cfc (fun r : ℝ ↦ α * regLogFn ε r) R := by
    rw [regLog_eq_cfc, ← cfc_const_mul α (regLogFn ε) R (continuous_regLogFn hε).continuousOn]
  have hsa : IsSelfAdjoint (α • regLog R ε) := by rw [h1]; exact cfc_predicate _ R
  rw [← CFC.real_exp_eq_normedSpace_exp hsa, h1,
    ← cfc_comp' Real.exp (fun r : ℝ ↦ α * regLogFn ε r) R Real.continuous_exp.continuousOn
      (continuous_const.mul (continuous_regLogFn hε)).continuousOn]

private lemma tendsto_mapL_cutoffG_tmul {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁) (hR₁2 : R₁ ≤ 2)
    (hR₁inj : Function.Injective R₁) (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (x₁ : H₁) (x₂ : H₂) :
    Tendsto (fun n : ℕ ↦ HilbertTensor.mapL (cutoffG R₁ ((n + 1 : ℝ)⁻¹))
      (cutoffG R₂ ((n + 1 : ℝ)⁻¹)) (HilbertTensor.tmul ℂ x₁ x₂))
      atTop (𝓝 (HilbertTensor.tmul ℂ x₁ x₂)) := by
  simpa only [HilbertTensor.mapL_tmul, Function.comp_def] using
    (continuous_tmul_uncurry.tendsto (x₁, x₂)).comp
      ((tendsto_cutoffG_apply hR₁0 hR₁2 hR₁inj h2R₁inj x₁).prodMk_nhds
        (tendsto_cutoffG_apply hR₂0 hR₂2 hR₂inj h2R₂inj x₂))

private lemma regExp_cfc_cutoff_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {α : ℝ} (hz : z * Complex.I = (α : ℂ)) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g)
    (hpt : ∀ r : ℝ, 0 < r → 0 < 2 - r → Real.exp (α * Real.log ((2 - r) / r)) * f r = g r) :
    regExp R (δ / 2) z * (cfc f R * cutoffG R δ) = cfc g R * cutoffG R δ := by
  have hε : 0 < δ / 2 := by positivity
  have hRsa : IsSelfAdjoint R := hR0.isSelfAdjoint
  have harg : regExp R (δ / 2) z = NormedSpace.exp (α • regLog R (δ / 2)) := by
    rw [regExp_eq_exp, hz, Complex.coe_smul]
  let eFn : ℝ → ℝ := fun r ↦ Real.exp (α * regLogFn (δ / 2) r)
  have heFn : Continuous eFn :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_regLogFn hε))
  rw [← mul_assoc, harg, exp_smul_regLog_eq_cfc_self hRsa hε α, cutoffG_eq_cfc,
    ← cfc_mul eFn f R heFn.continuousOn hf.continuousOn,
    ← cfc_mul (fun r ↦ eFn r * f r) (cutoffFn δ) R (heFn.mul hf).continuousOn
      (continuous_cutoffFn δ).continuousOn,
    ← cfc_mul g (cutoffFn δ) R hg.continuousOn (continuous_cutoffFn δ).continuousOn]
  refine cfc_congr fun r hr ↦ ?_
  obtain ⟨_, _⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
  by_cases hle : r * (2 - r) ≤ δ
  · simp [cutoffFn_eq_zero_of_le hδ hle]
  · push Not at hle
    have hr_gt : δ / 2 < r := by nlinarith
    have h2r_gt : δ / 2 < 2 - r := by nlinarith
    have hlog : regLogFn (δ / 2) r = Real.log ((2 - r) / r) := by
      simp only [regLogFn_eq]; rw [max_eq_left h2r_gt.le, max_eq_left hr_gt.le]
    dsimp only [eFn]; rw [hlog, hpt r (hε.trans hr_gt) (hε.trans h2r_gt)]

private lemma one_factor_cutoff_props {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) {δ : ℝ} (hδ : 0 < δ) :
    let ε := δ / 2
    let G := cutoffG R δ
    let Q := (2 : K →L[ℂ] K) - R
    R * G = G * R ∧ Q * G = G * Q ∧
      regExp R ε (Complex.I / 2) * (Q * G) = CFC.sqrt (R * Q) * G ∧
      regExp R ε (-(Complex.I / 2)) * (R * G) = CFC.sqrt (R * Q) * G ∧
      regExp R ε Complex.I * (Q * G) = R * G ∧
      regExp R ε (-Complex.I) * (R * G) = Q * G ∧
      (∀ α : ℝ, |α| ≤ 1 → ‖NormedSpace.exp (α • regLog R ε)‖ ≤ max 2 ε / ε) := by
  intro ε G Q
  have hε : 0 < ε := by positivity
  have hRsa : IsSelfAdjoint R := hR0.isSelfAdjoint
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  have hQ_cfc : Q = cfc (fun r : ℝ ↦ 2 - r) R := two_sub_eq_cfc_self hRsa
  have hQcont : Continuous (fun r : ℝ ↦ 2 - r) := continuous_const.sub continuous_id
  let sqrtFn : ℝ → ℝ := fun r ↦ Real.sqrt (r * (2 - r))
  have hsqrtCont : Continuous sqrtFn := Real.continuous_sqrt.comp (continuous_id.mul hQcont)
  have hsqrt_cfc : CFC.sqrt (R * Q) = cfc sqrtFn R := by
    refine CFC.sqrt_unique ?_ (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    have hRQ : R * Q = cfc (fun r : ℝ ↦ r * (2 - r)) R := by
      conv_lhs => arg 1; rw [hRid]
      rw [hQ_cfc, ← cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ 2 - r) R continuous_id.continuousOn
        hQcont.continuousOn]
    rw [← cfc_mul sqrtFn sqrtFn R hsqrtCont.continuousOn hsqrtCont.continuousOn, hRQ]
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨hr0, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    exact Real.mul_self_sqrt (mul_nonneg hr0 (sub_nonneg.mpr hr2))
  have hcommR : R * G = G * R := by
    dsimp only [G]; rw [cutoffG_eq_cfc]
    conv_lhs => arg 1; rw [hRid]
    conv_rhs => arg 2; rw [hRid]
    rw [← cfc_mul (fun r : ℝ ↦ r) (cutoffFn δ) R continuous_id.continuousOn
        (continuous_cutoffFn δ).continuousOn,
      ← cfc_mul (cutoffFn δ) (fun r : ℝ ↦ r) R (continuous_cutoffFn δ).continuousOn
        continuous_id.continuousOn]
    exact cfc_congr fun _ _ ↦ mul_comm _ _
  have hcommQ : Q * G = G * Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, hcommR, two_mul, mul_two]
  have hsqrt_div (r : ℝ) (hr : 0 < r) (h2r : 0 < 2 - r) :
      Real.exp (2⁻¹ * Real.log ((2 - r) / r)) = Real.sqrt ((2 - r) / r) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h2r hr), one_div, mul_comm]
  refine ⟨hcommR, hcommQ, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => arg 2; arg 1; rw [hQ_cfc]
    rw [hsqrt_cfc]
    refine regExp_cfc_cutoff_eq hR0 hR2 hδ (α := -2⁻¹)
      (by rw [div_mul_eq_mul_div, Complex.I_mul_I]; push_cast; ring) hQcont hsqrtCont
      fun r hr h2r ↦ ?_
    dsimp only [sqrtFn]
    rw [neg_mul, Real.exp_neg, hsqrt_div r hr h2r, Real.sqrt_div h2r.le, inv_div,
      Real.sqrt_mul hr.le, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr h2r).ne',
      mul_assoc, Real.mul_self_sqrt h2r.le]
  · rw [hsqrt_cfc]; conv_lhs => arg 2; arg 1; rw [hRid]
    refine regExp_cfc_cutoff_eq hR0 hR2 hδ (α := 2⁻¹)
      (by rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]; push_cast; ring)
      continuous_id hsqrtCont fun r hr h2r ↦ ?_
    dsimp only [sqrtFn]
    rw [hsqrt_div r hr h2r, Real.sqrt_div h2r.le, Real.sqrt_mul hr.le, div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_pos.mpr hr).ne', mul_comm (Real.sqrt r), mul_assoc,
      Real.mul_self_sqrt hr.le]
  · rw [hQ_cfc]; conv_rhs => arg 1; rw [hRid]
    refine regExp_cfc_cutoff_eq hR0 hR2 hδ (α := -1) (by simp) hQcont continuous_id
      fun r hr h2r ↦ ?_
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (div_pos h2r hr), inv_div]
    exact div_mul_cancel₀ r h2r.ne'
  · rw [hQ_cfc]; conv_lhs => arg 2; arg 1; rw [hRid]
    refine regExp_cfc_cutoff_eq hR0 hR2 hδ (α := 1) (by simp) continuous_id hQcont
      fun r hr h2r ↦ ?_
    rw [one_mul, Real.exp_log (div_pos h2r hr)]
    exact div_mul_cancel₀ (2 - r) hr.ne'
  · intro α hα
    have hMpos : 0 < max 2 ε / ε := div_pos (lt_of_lt_of_le hε (le_max_right 2 ε)) hε
    rw [exp_smul_regLog_eq_cfc_self hRsa hε α]
    refine norm_cfc_le hMpos.le fun r hr ↦ ?_
    obtain ⟨_, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_log hMpos]
    apply Real.exp_le_exp.mpr
    have h2r_pos : 0 < max (2 - r) ε := lt_of_lt_of_le hε (le_max_right _ _)
    have hr_pos : 0 < max r ε := lt_of_lt_of_le hε (le_max_right _ _)
    have htop : max (2 - r) ε / max r ε ≤ max 2 ε / ε :=
      div_le_div₀ (le_trans hε.le (le_max_right 2 ε)) (max_le_max (by linarith) le_rfl)
        hε (le_max_right r ε)
    have hbot : (max 2 ε / ε)⁻¹ ≤ max (2 - r) ε / max r ε := by
      rw [inv_div]
      exact div_le_div₀ h2r_pos.le (le_max_right _ _) hr_pos (max_le_max hr2 le_rfl)
    have habs : |regLogFn ε r| ≤ Real.log (max 2 ε / ε) :=
      abs_le.mpr ⟨by rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hMpos) hbot,
        Real.log_le_log (div_pos h2r_pos hr_pos) htop⟩
    calc α * regLogFn ε r ≤ |α * regLogFn ε r| := le_abs_self _
      _ = |α| * |regLogFn ε r| := abs_mul α _
      _ ≤ 1 * Real.log (max 2 ε / ε) := mul_le_mul hα habs (abs_nonneg _) zero_le_one
      _ = Real.log (max 2 ε / ε) := one_mul _

private lemma differentiable_regExp_mul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (R : K →L[ℂ] K) (ε : ℝ) (sgn : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ regExp R ε (sgn * z)) := by
  have heq : (fun w : ℂ ↦ regExp R ε (sgn * w)) =
      fun w : ℂ ↦ NormedSpace.exp (w • ((sgn * Complex.I) • regLog R ε)) := by
    ext w; rw [regExp_eq_exp, smul_smul, show sgn * w * Complex.I = w * (sgn * Complex.I) by ring]
  rw [heq]
  exact fun z ↦ (hasDerivAt_exp_smul_const ((sgn * Complex.I) • regLog R ε) z).differentiableAt

private lemma differentiable_mapL_regExp {R₁ : H₁ →L[ℂ] H₁} {R₂ : H₂ →L[ℂ] H₂}
    (ε : ℝ) (sgn : ℂ) :
    Differentiable ℂ
      (fun z : ℂ ↦ HilbertTensor.mapL (regExp R₁ ε (sgn * z)) (regExp R₂ ε (sgn * z))) := by
  let L₁ : (H₁ →L[ℂ] H₁) →L[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    LinearMap.mkContinuous
      { toFun := fun S ↦ HilbertTensor.mapL S (.id ℂ H₂)
        map_add' := fun S₁ S₂ ↦ HilbertTensor.mapL_add_left S₁ S₂ _
        map_smul' := fun c S ↦ HilbertTensor.mapL_smul_left c S _ } 1 fun S ↦ by
      simpa using (HilbertTensor.norm_mapL_le S (.id ℂ H₂)).trans
        (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg S))
  let L₂ : (H₂ →L[ℂ] H₂) →L[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ HilbertTensor.mapL (.id ℂ H₁) T
        map_add' := fun T₁ T₂ ↦ HilbertTensor.mapL_add_right _ T₁ T₂
        map_smul' := fun c T ↦ HilbertTensor.mapL_smul_right c _ T } 1 fun T ↦ by
      simpa using (HilbertTensor.norm_mapL_le (.id ℂ H₁) T).trans
        (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg T))
  have hprod :
      (fun z : ℂ ↦ HilbertTensor.mapL (regExp R₁ ε (sgn * z)) (regExp R₂ ε (sgn * z))) =
      fun z : ℂ ↦ L₁ (regExp R₁ ε (sgn * z)) * L₂ (regExp R₂ ε (sgn * z)) := by
    ext z w
    change HilbertTensor.mapL (regExp R₁ ε (sgn * z)) (regExp R₂ ε (sgn * z)) w =
      (HilbertTensor.mapL (regExp R₁ ε (sgn * z)) (.id ℂ H₂) *
        HilbertTensor.mapL (.id ℂ H₁) (regExp R₂ ε (sgn * z))) w
    rw [← HilbertTensor.mapL_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rw [hprod]
  exact (L₁.differentiable.comp (differentiable_regExp_mul R₁ ε sgn)).mul
    (L₂.differentiable.comp (differentiable_regExp_mul R₂ ε sgn))

private lemma norm_regExp_strip_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} {ε M : ℝ}
    (hb : ∀ α : ℝ, |α| ≤ 1 → ‖NormedSpace.exp (α • regLog R ε)‖ ≤ M)
    {sgn x y : ℝ} (hsgn : |sgn| = 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖regExp R ε ((sgn : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M := by
  have hsplit : regExp R ε ((sgn : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      regExp R ε ((sgn * x : ℝ) : ℂ) * NormedSpace.exp ((-(sgn * y)) • regLog R ε) := by
    have hz : (sgn : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((sgn * x : ℝ) : ℂ) + ((sgn * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hz, regExp_add]; congr 1
    rw [regExp_eq_exp, show (((sgn * y : ℝ) : ℂ) * Complex.I) * Complex.I =
        ((-(sgn * y) : ℝ) : ℂ) by rw [mul_assoc, Complex.I_mul_I]; push_cast; ring,
      Complex.coe_smul]
  rw [hsplit]
  have hiso : ‖regExp R ε ((sgn * x : ℝ) : ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [regExp_real_isometry, one_mul]
  have habs : |-(sgn * y)| ≤ 1 := by
    rw [abs_neg, abs_mul, hsgn, one_mul, abs_of_nonneg hy0]; exact hy1
  exact (norm_mul_le _ _).trans (by
    calc ‖regExp R ε ((sgn * x : ℝ) : ℂ)‖ * ‖NormedSpace.exp ((-(sgn * y)) • regLog R ε)‖
        ≤ 1 * M := mul_le_mul hiso (hb _ habs) (norm_nonneg _) zero_le_one
      _ = M := one_mul _)

private lemma differentiable_strip_mod_weight {R₁ : H₁ →L[ℂ] H₁} {R₂ : H₂ →L[ℂ] H₂}
    (s : ℝ) (ε : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (uδ vδ : HilbertTensor ℂ H₁ H₂) :
    Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * z) *
        ⟪uδ, HilbertTensor.mapL (regExp R₁ ε z) (regExp R₂ ε z)
          (A (HilbertTensor.mapL (regExp R₁ ε (-z)) (regExp R₂ ε (-z)) vδ))⟫_ℂ) := by
  have hp := differentiable_mapL_regExp (R₁ := R₁) (R₂ := R₂) ε 1
  have hm := differentiable_mapL_regExp (R₁ := R₁) (R₂ := R₂) ε (-1)
  simp only [one_mul, neg_one_mul] at hp hm
  have hev : Differentiable ℂ (fun z : ℂ ↦
      (HilbertTensor.mapL (regExp R₁ ε z) (regExp R₂ ε z) * A *
        HilbertTensor.mapL (regExp R₁ ε (-z)) (regExp R₂ ε (-z))) vδ) :=
    ((hp.mul_const A).mul hm).clm_apply (differentiable_const vδ)
  exact (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul
    ((InnerProductSpace.toDual ℂ _ uδ).differentiable.comp hev)

private lemma norm_strip_mod_weight_le {R₁ : H₁ →L[ℂ] H₁} {R₂ : H₂ →L[ℂ] H₂}
    (hR₁0 : 0 ≤ R₁) (hR₁2 : R₁ ≤ 2) (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    (uδ vδ : HilbertTensor ℂ H₁ H₂) (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let ε := δ / 2
    let M₁ := max 2 ε / ε
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) *
      ⟪uδ, HilbertTensor.mapL (regExp R₁ ε ((x : ℂ) + (y : ℂ) * Complex.I))
          (regExp R₂ ε ((x : ℂ) + (y : ℂ) * Complex.I))
        (A (HilbertTensor.mapL (regExp R₁ ε (-((x : ℂ) + (y : ℂ) * Complex.I)))
          (regExp R₂ ε (-((x : ℂ) + (y : ℂ) * Complex.I))) vδ))⟫_ℂ‖ ≤
      Real.exp (2 * Real.pi * |s|) * (‖uδ‖ * ‖A‖ * ‖vδ‖ * ((M₁ * M₁) * (M₁ * M₁))) := by
  intro ε M₁
  have hbd₁ := (one_factor_cutoff_props hR₁0 hR₁2 hδ).2.2.2.2.2.2
  have hbd₂ := (one_factor_cutoff_props hR₂0 hR₂2 hδ).2.2.2.2.2.2
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁, ε]; positivity
  have hE_strip (sgn : ℝ) (hsgn : |sgn| = 1) :
      ‖HilbertTensor.mapL (regExp R₁ ε ((sgn : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))
        (regExp R₂ ε ((sgn : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ M₁ * M₁ :=
    (HilbertTensor.norm_mapL_le _ _).trans (mul_le_mul (norm_regExp_strip_le hbd₁ hsgn hy0 hy1)
      (norm_regExp_strip_le hbd₂ hsgn hy0 hy1) (norm_nonneg _) hM₁_nn)
  have hp := hE_strip 1 (by simp)
  have hm := hE_strip (-1) (by simp)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul] at hp hm
  rw [norm_mul]
  have hexp_le : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
      ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ Real.exp (2 * Real.pi * |s|) := by
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) *
        ((x : ℂ) + (y : ℂ) * Complex.I)).re = 2 * Real.pi * s * y := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]; apply Real.exp_le_exp.mpr
    calc 2 * Real.pi * s * y ≤ |2 * Real.pi * s * y| := le_abs_self _
      _ = 2 * Real.pi * |s| * y := by
          rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg hy0]
      _ ≤ 2 * Real.pi * |s| * 1 :=
          mul_le_mul_of_nonneg_left hy1 (mul_nonneg Real.two_pi_pos.le (abs_nonneg s))
      _ = 2 * Real.pi * |s| := mul_one _
  have hin : ‖⟪uδ, HilbertTensor.mapL (regExp R₁ ε ((x : ℂ) + (y : ℂ) * Complex.I))
        (regExp R₂ ε ((x : ℂ) + (y : ℂ) * Complex.I))
      (A (HilbertTensor.mapL (regExp R₁ ε (-((x : ℂ) + (y : ℂ) * Complex.I)))
        (regExp R₂ ε (-((x : ℂ) + (y : ℂ) * Complex.I))) vδ))⟫_ℂ‖ ≤
      ‖uδ‖ * ‖A‖ * ‖vδ‖ * ((M₁ * M₁) * (M₁ * M₁)) := by
    calc ‖⟪uδ, _⟫_ℂ‖ ≤ ‖uδ‖ * ‖_‖ := norm_inner_le_norm _ _
      _ ≤ ‖uδ‖ * ((M₁ * M₁) * ‖A _‖) := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      _ ≤ ‖uδ‖ * ((M₁ * M₁) * (‖A‖ * ‖_‖)) := by gcongr; exact A.le_opNorm _
      _ ≤ ‖uδ‖ * ((M₁ * M₁) * (‖A‖ * ((M₁ * M₁) * ‖vδ‖))) := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      _ = ‖uδ‖ * ‖A‖ * ‖vδ‖ * ((M₁ * M₁) * (M₁ * M₁)) := by ring
  exact mul_le_mul hexp_le hin (norm_nonneg _) (Real.exp_nonneg _)

private lemma weakFourierModIntegral_lyapunov_cutoff {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
    {δ : ℝ} (hδ : 0 < δ) (u v : HilbertTensor ℂ H₁ H₂) :
    let lam : ℝ := Real.exp (Real.pi * s)
    let W := weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A
    let Q₁₂ := HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)
    let R₁₂ := HilbertTensor.mapL R₁ R₂
    let T₁₂ := HilbertTensor.mapL (CFC.sqrt (R₁ * ((2 : H₁ →L[ℂ] H₁) - R₁)))
      (CFC.sqrt (R₂ * ((2 : H₂ →L[ℂ] H₂) - R₂)))
    let G₁₂ := HilbertTensor.mapL (cutoffG R₁ δ) (cutoffG R₂ δ)
    ⟪G₁₂ u, (((Q₁₂ * W * R₁₂) + ((lam ^ 2 : ℝ) : ℂ) • (R₁₂ * W * Q₁₂)) (G₁₂ v))⟫_ℂ =
      (lam : ℂ) * ⟪G₁₂ u, (T₁₂ * A * T₁₂) (G₁₂ v)⟫_ℂ := by
  intro lam W Q₁₂ R₁₂ T₁₂ G₁₂
  have hR₁sa : IsSelfAdjoint R₁ := hR₁0.isSelfAdjoint
  have hR₂sa : IsSelfAdjoint R₂ := hR₂0.isSelfAdjoint
  have hQ₁sa : IsSelfAdjoint ((2 : H₁ →L[ℂ] H₁) - R₁) := by
    rw [two_sub_eq_cfc_self hR₁sa]; exact cfc_predicate _ R₁
  have hQ₂sa : IsSelfAdjoint ((2 : H₂ →L[ℂ] H₂) - R₂) := by
    rw [two_sub_eq_cfc_self hR₂sa]; exact cfc_predicate _ R₂
  have hR₁₂_sa : IsSelfAdjoint R₁₂ := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hR₁sa.star_eq, hR₂sa.star_eq]
  have hQ₁₂_sa : IsSelfAdjoint Q₁₂ := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hQ₁sa.star_eq, hQ₂sa.star_eq]
  have hT₁₂_sa : IsSelfAdjoint T₁₂ := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
  let ε := δ / 2
  obtain ⟨hcR₁, hcQ₁, hhalfL₁, hhalfR₁, honeL₁, honeR₁, -⟩ :=
    one_factor_cutoff_props hR₁0 hR₁2 hδ
  obtain ⟨hcR₂, hcQ₂, hhalfL₂, hhalfR₂, honeL₂, honeR₂, -⟩ :=
    one_factor_cutoff_props hR₂0 hR₂2 hδ
  let E₁₂ := fun z : ℂ ↦ HilbertTensor.mapL (regExp R₁ ε z) (regExp R₂ ε z)
  let uδ := Q₁₂ (G₁₂ u)
  let vδ := R₁₂ (G₁₂ v)
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * z) *
      ⟪uδ, E₁₂ z (A (E₁₂ (-z) vδ))⟫_ℂ
  have hF_diff : Differentiable ℂ F := differentiable_strip_mod_weight s ε A uδ vδ
  let C : ℝ := Real.exp (2 * Real.pi * |s|) *
    (‖uδ‖ * ‖A‖ * ‖vδ‖ * (((max 2 ε / ε) * (max 2 ε / ε)) * ((max 2 ε / ε) * (max 2 ε / ε))))
  have hF_bd (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C :=
    norm_strip_mod_weight_le hR₁0 hR₁2 hR₂0 hR₂2 s hδ A uδ vδ x y hy0 hy1
  have hcauchy := cauchy_strip_cosh_integral F hF_diff C hF_bd
  let U₁₂ := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
    (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
  have hEG (t : ℝ) : E₁₂ t * G₁₂ = U₁₂ t * G₁₂ := by
    dsimp only [E₁₂, G₁₂, U₁₂]; rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul]
    have h1 : regExp R₁ ε t * cutoffG R₁ δ =
        modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t * cutoffG R₁ δ := ContinuousLinearMap.ext fun x ↦
      (modUnitary_cutoffG_apply hR₁0 hR₁2 hR₁inj h2R₁inj hδ (by positivity) le_rfl t x).symm
    have h2 : regExp R₂ ε t * cutoffG R₂ δ =
        modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t * cutoffG R₂ δ := ContinuousLinearMap.ext fun x ↦
      (modUnitary_cutoffG_apply hR₂0 hR₂2 hR₂inj h2R₂inj hδ (by positivity) le_rfl t x).symm
    rw [h1, h2]
  have hcomm_RG : R₁₂ * G₁₂ = G₁₂ * R₁₂ := by
    dsimp only [R₁₂, G₁₂]; rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hcR₁, hcR₂]
  have hcomm_QG : Q₁₂ * G₁₂ = G₁₂ * Q₁₂ := by
    dsimp only [Q₁₂, G₁₂]; rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hcQ₁, hcQ₂]
  have hstE_real (t : ℝ) : star (E₁₂ t) = E₁₂ (-(t : ℂ)) := by
    dsimp only [E₁₂]; rw [HilbertTensor.star_mapL, star_regExp, star_regExp, Complex.conj_ofReal]
  have hstU (t : ℝ) : star (U₁₂ t) = U₁₂ (-t) := by
    dsimp only [U₁₂]; rw [HilbertTensor.star_mapL, star_modUnitary, star_modUnitary]
  have hEU (X : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂)
      (hc : X * G₁₂ = G₁₂ * X) (t : ℝ) (w : HilbertTensor ℂ H₁ H₂) :
      E₁₂ (-(t : ℂ)) (X (G₁₂ w)) = U₁₂ (-t) (X (G₁₂ w)) := by
    calc E₁₂ (-(t : ℂ)) (X (G₁₂ w))
        = (E₁₂ ↑(-t) * (X * G₁₂)) w := by
            rw [Complex.ofReal_neg, mul_apply_eq_comp, mul_apply_eq_comp]
      _ = ((E₁₂ ↑(-t) * G₁₂) * X) w := by rw [hc, mul_assoc]
      _ = ((U₁₂ (-t) * G₁₂) * X) w := by rw [hEG (-t)]
      _ = U₁₂ (-t) (X (G₁₂ w)) := by
            rw [mul_assoc, ← hc, mul_apply_eq_comp, mul_apply_eq_comp]
  have hE_mul {z : ℂ} {A₁ B₁ : H₁ →L[ℂ] H₁} {A₂ B₂ : H₂ →L[ℂ] H₂}
      (h₁ : regExp R₁ ε z * (A₁ * cutoffG R₁ δ) = B₁ * cutoffG R₁ δ)
      (h₂ : regExp R₂ ε z * (A₂ * cutoffG R₂ δ) = B₂ * cutoffG R₂ δ) (w) :
      E₁₂ z (HilbertTensor.mapL A₁ A₂ (G₁₂ w)) = HilbertTensor.mapL B₁ B₂ (G₁₂ w) :=
    DFunLike.congr_fun (by
      dsimp only [E₁₂, G₁₂]
      rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
        h₁, h₂] : E₁₂ z * (HilbertTensor.mapL A₁ A₂ * G₁₂) = HilbertTensor.mapL B₁ B₂ * G₁₂) w
  have hI_bot : ⟪G₁₂ u, (Q₁₂ * W * R₁₂) (G₁₂ v)⟫_ℂ =
      ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F t := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hQ₁₂_sa.star_eq, inner_weakFourierModIntegral_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm : ⟪uδ, E₁₂ t (A (E₁₂ (-(t : ℂ)) vδ))⟫_ℂ = ⟪uδ, U₁₂ t (A (U₁₂ (-t) vδ))⟫_ℂ := by
      rw [hEU R₁₂ hcomm_RG t v, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hstE_real, hEU Q₁₂ hcomm_QG t u, ← hstU,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    dsimp only [F]; rw [hterm]
    have hexp : Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (t : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]; ring
  have hI_top : ((lam ^ 2 : ℝ) : ℂ) * ⟪G₁₂ u, (R₁₂ * W * Q₁₂) (G₁₂ v)⟫_ℂ =
      ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F (t + Complex.I) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hR₁₂_sa.star_eq,
      inner_weakFourierModIntegral_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm : ⟪uδ, E₁₂ ((t : ℂ) + Complex.I) (A (E₁₂ (-((t : ℂ) + Complex.I)) vδ))⟫_ℂ =
        ⟪R₁₂ (G₁₂ u), U₁₂ t (A (U₁₂ (-t) (Q₁₂ (G₁₂ v))))⟫_ℂ := by
      have heL : E₁₂ ((t : ℂ) + Complex.I) = E₁₂ t * E₁₂ Complex.I := by
        dsimp only [E₁₂]; rw [regExp_add, regExp_add, HilbertTensor.mapL_mul]
      have heR : E₁₂ (-((t : ℂ) + Complex.I)) = E₁₂ (-(t : ℂ)) * E₁₂ (-Complex.I) := by
        dsimp only [E₁₂]; rw [neg_add, regExp_add, regExp_add, HilbertTensor.mapL_mul]
      have hstEI : star (E₁₂ Complex.I) = E₁₂ Complex.I := by
        dsimp only [E₁₂]; rw [HilbertTensor.star_mapL, star_regExp, star_regExp, Complex.conj_I,
          neg_neg]
      have hcommEI : E₁₂ Complex.I * E₁₂ (-(t : ℂ)) = E₁₂ (-(t : ℂ)) * E₁₂ Complex.I := by
        dsimp only [E₁₂]
        rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, ← regExp_add, ← regExp_add,
          ← regExp_add, ← regExp_add, add_comm]
      rw [heL, heR, mul_apply_eq_comp, mul_apply_eq_comp, hE_mul honeR₁ honeR₂ v,
        hEU Q₁₂ hcomm_QG t v, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hstE_real, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hstEI, ← mul_apply_eq_comp, hcommEI,
        mul_apply_eq_comp, hE_mul honeL₁ honeL₂ u, hEU R₁₂ hcomm_RG t u, ← hstU,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    dsimp only [F]; rw [hterm]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((t : ℂ) + Complex.I)) =
        ((lam ^ 2 : ℝ) : ℂ) * Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) := by
      have hlam2 : ((lam ^ 2 : ℝ) : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * (s : ℂ)) := by
        dsimp only [lam]; rw [sq, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hlam2, ← Complex.exp_add]; congr 1
      calc -2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((t : ℂ) + Complex.I)
          = -2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (t : ℂ) -
              2 * (Real.pi : ℂ) * (s : ℂ) * (Complex.I * Complex.I) := by ring
        _ = 2 * (Real.pi : ℂ) * (s : ℂ) +
              ((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I := by
              rw [Complex.I_mul_I]; push_cast; ring
    rw [hexp]; ring
  have hInt (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      Integrable (fun t : ℝ ↦
        ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F ((t : ℂ) + (y : ℂ) * Complex.I)) := by
    refine (integrable_inv_two_mul_cosh_pi.const_mul C).mono'
      (continuous_inv_two_cosh_complex.mul (hF_diff.continuous.comp
        (Complex.continuous_ofReal.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_inv_two_cosh_complex, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hF_bd t y hy0 hy1) (by positivity)
  have hmid : F (Complex.I / 2) = (lam : ℂ) * ⟪G₁₂ u, (T₁₂ * A * T₁₂) (G₁₂ v)⟫_ℂ := by
    dsimp only [F, uδ, vδ]
    have hstE : star (E₁₂ (Complex.I / 2)) = E₁₂ (Complex.I / 2) := by
      dsimp only [E₁₂]; rw [HilbertTensor.star_mapL, star_regExp, star_regExp]
      congr 2 <;> rw [map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
    rw [hE_mul hhalfR₁ hhalfR₂ v, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hstE, hE_mul hhalfL₁ hhalfL₂ u,
      mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hT₁₂_sa.star_eq]
    congr 1; dsimp only [lam]; rw [Complex.ofReal_exp]; congr 1
    calc -2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (Complex.I / 2)
        = -(Real.pi : ℂ) * (s : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((Real.pi * s : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right, hI_bot, hI_top,
    ← integral_add (by simpa using hInt 0 le_rfl zero_le_one)
      (by simpa using hInt 1 zero_le_one le_rfl),
    show (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F t +
        ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * F (t + Complex.I)) =
      fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * (F t + F (t + Complex.I)) by
      ext t; ring,
    hcauchy, hmid]

private lemma weakFourierModIntegral_lyapunov {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁)
    (hR₁2 : R₁ ≤ 2) (hR₁inj : Function.Injective R₁)
    (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    (s : ℝ) (A : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :
    let lam : ℝ := Real.exp (Real.pi * s)
    let W := weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A
    let Q₁₂ := HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)
    let R₁₂ := HilbertTensor.mapL R₁ R₂
    let T₁₂ := HilbertTensor.mapL (CFC.sqrt (R₁ * ((2 : H₁ →L[ℂ] H₁) - R₁)))
      (CFC.sqrt (R₂ * ((2 : H₂ →L[ℂ] H₂) - R₂)))
    (lam : ℂ) • (R₁₂ * W * Q₁₂) + ((lam⁻¹ : ℝ) : ℂ) • (Q₁₂ * W * R₁₂) = T₁₂ * A * T₁₂ := by
  intro lam W Q₁₂ R₁₂ T₁₂
  have hscaled : (Q₁₂ * W * R₁₂) + ((lam ^ 2 : ℝ) : ℂ) • (R₁₂ * W * Q₁₂) =
      (lam : ℂ) • (T₁₂ * A * T₁₂) := by
    let L₀ := (Q₁₂ * W * R₁₂) + ((lam ^ 2 : ℝ) : ℂ) • (R₁₂ * W * Q₁₂)
    let R₀ := (lam : ℂ) • (T₁₂ * A * T₁₂)
    refine HilbertTensor.hom_ext fun v₁ v₂ ↦ HilbertTensor.ext_inner_tmul_left fun u₁ u₂ ↦ ?_
    have hGu := tendsto_mapL_cutoffG_tmul hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj u₁ u₂
    have hGv := tendsto_mapL_cutoffG_tmul hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj v₁ v₂
    exact tendsto_nhds_unique (hGu.inner ((L₀.continuous.tendsto _).comp hGv))
      ((hGu.inner ((R₀.continuous.tendsto _).comp hGv)).congr fun n ↦ by
        change ⟪_, R₀ _⟫_ℂ = ⟪_, L₀ _⟫_ℂ
        dsimp only [R₀, L₀]; rw [smul_apply, inner_smul_right]
        exact (weakFourierModIntegral_lyapunov_cutoff hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2
          hR₂inj h2R₂inj s A (by positivity) _ _).symm)
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hmul := congrArg (((lam⁻¹ : ℝ) : ℂ) • ·) hscaled
  simp only [smul_add, smul_smul] at hmul
  rw [show ((lam⁻¹ : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) by
      push_cast; field_simp [hlam_pos.ne'],
    show ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 by
      push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne'),
    one_smul, add_comm] at hmul
  exact hmul

private lemma mapL_nonneg_of_nonneg {P : H₁ →L[ℂ] H₁} {Q : H₂ →L[ℂ] H₂}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ HilbertTensor.mapL P Q := by
  have hsP : IsSelfAdjoint (CFC.sqrt P) := (CFC.sqrt_nonneg P).isSelfAdjoint
  have hsQ : IsSelfAdjoint (CFC.sqrt Q) := (CFC.sqrt_nonneg Q).isSelfAdjoint
  have hEq : HilbertTensor.mapL P Q =
      star (HilbertTensor.mapL (CFC.sqrt P) (CFC.sqrt Q)) *
        HilbertTensor.mapL (CFC.sqrt P) (CFC.sqrt Q) := by
    rw [HilbertTensor.star_mapL, hsP.star_eq, hsQ.star_eq, ← HilbertTensor.mapL_mul,
      CFC.sqrt_mul_sqrt_self P hP, CFC.sqrt_mul_sqrt_self Q hQ]
  rw [hEq]; exact star_mul_self_nonneg _

private lemma lyapunov_factor_props {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {R : K →L[ℂ] K} (hR0 : 0 ≤ R) (hR2 : R ≤ 2) {δ : ℝ} (hδ : 0 < δ) :
    let ε := δ / 2
    let c := ε / max 2 ε
    let B := cfc (fun r : ℝ ↦ max (2 - r) ε / max r ε) R
    let Rinv := cfc (fun r : ℝ ↦ (max r ε)⁻¹) R
    let G := cutoffG R δ
    IsSelfAdjoint B ∧ 0 ≤ B ∧ 0 ≤ B - (c : ℂ) • (1 : K →L[ℂ] K) ∧
      Rinv * G * ((2 : K →L[ℂ] K) - R) = B * G ∧
      R * (G * Rinv) = G ∧
      Rinv * G * R = G ∧
      ((2 : K →L[ℂ] K) - R) * (G * Rinv) = G * B := by
  intro ε c B Rinv G
  have hε : 0 < ε := by positivity
  have hRsa : IsSelfAdjoint R := hR0.isSelfAdjoint
  let dFn : ℝ → ℝ := fun r ↦ max (2 - r) ε / max r ε
  let invFn : ℝ → ℝ := fun r ↦ (max r ε)⁻¹
  have hdFn_cont : Continuous dFn :=
    ((continuous_const.sub continuous_id).max continuous_const).div
      (continuous_id.max continuous_const) fun r ↦ (lt_of_lt_of_le hε (le_max_right r ε)).ne'
  have hinvFn_cont : Continuous invFn :=
    (continuous_id.max continuous_const).inv₀ fun r ↦ (lt_of_lt_of_le hε (le_max_right r ε)).ne'
  have hRid : R = cfc (fun r : ℝ ↦ r) R := (cfc_id' ℝ R).symm
  have hQ_cfc : (2 : K →L[ℂ] K) - R = cfc (fun r : ℝ ↦ 2 - r) R := two_sub_eq_cfc_self hRsa
  have hB_sa : IsSelfAdjoint B := cfc_predicate dFn R
  have hB_nn : 0 ≤ B := cfc_nonneg fun r _ ↦ div_nonneg
    (le_trans hε.le (le_max_right _ _)) (le_trans hε.le (le_max_right _ _))
  have hBc_nn : 0 ≤ B - (c : ℂ) • (1 : K →L[ℂ] K) := by
    have hc1 : (c : ℂ) • (1 : K →L[ℂ] K) = cfc (fun _ : ℝ ↦ c) R := by
      rw [cfc_const c R, Algebra.algebraMap_eq_smul_one]; rfl
    rw [hc1, show B = cfc dFn R from rfl,
      ← cfc_sub dFn (fun _ : ℝ ↦ c) R hdFn_cont.continuousOn continuous_const.continuousOn]
    refine cfc_nonneg fun r hr ↦ sub_nonneg.mpr ?_
    obtain ⟨_, hr2⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    exact div_le_div₀ (le_trans hε.le (le_max_right (2 - r) ε)) (le_max_right (2 - r) ε)
      (lt_of_lt_of_le hε (le_max_right r ε)) (max_le_max hr2 le_rfl)
  have hcut (f g : ℝ → ℝ) (hzero : ∀ r : ℝ, cutoffFn δ r = 0 → f r = 0 ∧ g r = 0)
      (heq : ∀ r : ℝ, ε < r → ε < 2 - r → f r = g r) : cfc f R = cfc g R := by
    refine cfc_congr fun r hr ↦ ?_
    obtain ⟨_, _⟩ := spectrum_subset_Icc_two hR0 hR2 r hr
    by_cases hle : r * (2 - r) ≤ δ
    · have hz := hzero r (cutoffFn_eq_zero_of_le hδ hle); exact hz.1.trans hz.2.symm
    · push Not at hle; exact heq r (by dsimp [ε]; nlinarith) (by dsimp [ε]; nlinarith)
  have hQcont : Continuous (fun r : ℝ ↦ 2 - r) := continuous_const.sub continuous_id
  have hGcont := continuous_cutoffFn δ
  refine ⟨hB_sa, hB_nn, hBc_nn, ?_, ?_, ?_, ?_⟩
  · dsimp only [Rinv, G, B]; rw [cutoffG_eq_cfc, hQ_cfc,
      ← cfc_mul invFn (cutoffFn δ) R hinvFn_cont.continuousOn hGcont.continuousOn,
      ← cfc_mul (fun r : ℝ ↦ invFn r * cutoffFn δ r) (fun r : ℝ ↦ 2 - r) R
        (hinvFn_cont.mul hGcont).continuousOn hQcont.continuousOn,
      ← cfc_mul dFn (cutoffFn δ) R hdFn_cont.continuousOn hGcont.continuousOn]
    refine hcut _ _ (fun r hz ↦ by simp [hz]) fun r hr h2r ↦ ?_
    dsimp only [invFn, dFn]; rw [max_eq_left hr.le, max_eq_left h2r.le]; ring
  · dsimp only [Rinv, G]; rw [cutoffG_eq_cfc, ← mul_assoc]
    conv_lhs => arg 1; arg 1; rw [hRid]
    rw [← cfc_mul (fun r : ℝ ↦ r) (cutoffFn δ) R continuous_id.continuousOn hGcont.continuousOn,
      ← cfc_mul (fun r : ℝ ↦ r * cutoffFn δ r) invFn R
        (continuous_id.mul hGcont).continuousOn hinvFn_cont.continuousOn]
    refine hcut _ _ (fun r hz ↦ by simp [hz]) fun r hr _ ↦ ?_
    dsimp only [invFn]; rw [max_eq_left hr.le, mul_comm r, mul_assoc,
      mul_inv_cancel₀ (hε.trans hr).ne', mul_one]
  · dsimp only [Rinv, G]; rw [cutoffG_eq_cfc]
    conv_lhs => arg 2; rw [hRid]
    rw [← cfc_mul invFn (cutoffFn δ) R hinvFn_cont.continuousOn hGcont.continuousOn,
      ← cfc_mul (fun r : ℝ ↦ invFn r * cutoffFn δ r) (fun r : ℝ ↦ r) R
        (hinvFn_cont.mul hGcont).continuousOn continuous_id.continuousOn]
    refine hcut _ _ (fun r hz ↦ by simp [hz]) fun r hr _ ↦ ?_
    dsimp only [invFn]; rw [max_eq_left hr.le, mul_comm _ r, ← mul_assoc,
      mul_inv_cancel₀ (hε.trans hr).ne', one_mul]
  · dsimp only [Rinv, G, B]; rw [cutoffG_eq_cfc, hQ_cfc, ← mul_assoc,
      ← cfc_mul (fun r : ℝ ↦ 2 - r) (cutoffFn δ) R hQcont.continuousOn hGcont.continuousOn,
      ← cfc_mul (fun r : ℝ ↦ (2 - r) * cutoffFn δ r) invFn R
        (hQcont.mul hGcont).continuousOn hinvFn_cont.continuousOn,
      ← cfc_mul (cutoffFn δ) dFn R hGcont.continuousOn hdFn_cont.continuousOn]
    refine hcut _ _ (fun r hz ↦ by simp [hz]) fun r hr h2r ↦ ?_
    dsimp only [invFn, dFn]; rw [max_eq_left hr.le, max_eq_left h2r.le]; ring

private lemma eq_zero_of_exp_lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B X : E →L[ℂ] E} {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hB_sa : IsSelfAdjoint B) (hB_lb : 0 ≤ B - (c : ℂ) • (1 : E →L[ℂ] E))
    (hBX : B * X + (μ : ℂ) • (X * B) = 0) : X = 0 := by
  have hspec_lb : ∀ r ∈ spectrum ℝ B, c ≤ r := by
    have hcfc_sub : cfc (fun r : ℝ ↦ r - c) B = B - (c : ℂ) • (1 : E →L[ℂ] E) := by
      rw [cfc_sub (fun r : ℝ ↦ r) (fun _ : ℝ ↦ c) B
          continuous_id.continuousOn continuous_const.continuousOn,
        cfc_id' ℝ B, cfc_const c B, Algebra.algebraMap_eq_smul_one]; rfl
    intro r hr
    exact sub_nonneg.mp ((cfc_nonneg_iff (fun x : ℝ ↦ x - c) B).mp (hcfc_sub ▸ hB_lb) r hr)
  have hexp_norm (α : ℝ) (hα : 0 ≤ α) :
      ‖NormedSpace.exp (α • (-B))‖ ≤ Real.exp (-(α * c)) := by
    have h1 : α • (-B) = cfc (fun r : ℝ ↦ (-α) * r) B := by
      rw [smul_neg, ← neg_smul]; conv_lhs => arg 2; rw [← cfc_id' ℝ B]
      rw [← cfc_const_mul (-α) (fun r : ℝ ↦ r) B continuous_id.continuousOn]
    have hsa : IsSelfAdjoint (α • (-B)) := by rw [h1]; exact cfc_predicate _ B
    rw [← CFC.real_exp_eq_normedSpace_exp hsa, h1,
      ← cfc_comp' Real.exp (fun r : ℝ ↦ (-α) * r) B Real.continuous_exp.continuousOn
        (continuous_const.mul continuous_id).continuousOn]
    refine norm_cfc_le (Real.exp_nonneg _) fun r hr ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by nlinarith [hspec_lb r hr])
  let g : ℝ → (E →L[ℂ] E) := fun t ↦
    NormedSpace.exp (t • (-B)) * X * NormedSpace.exp (t • (-(μ • B)))
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have hprod := ((hasDerivAt_exp_smul_const (-B) t).mul_const X).mul
      (hasDerivAt_exp_smul_const' (-(μ • B)) t)
    have hzero : NormedSpace.exp (t • (-B)) * (-B) * X * NormedSpace.exp (t • (-(μ • B))) +
        NormedSpace.exp (t • (-B)) * X * ((-(μ • B)) * NormedSpace.exp (t • (-(μ • B)))) = 0 := by
      have hBX_real : B * X + μ • (X * B) = 0 := by rwa [← Complex.coe_smul]
      have hneg : -(NormedSpace.exp (t • (-B)) * (B * X + μ • (X * B)) *
          NormedSpace.exp (t • (-(μ • B)))) = 0 := by rw [hBX_real]; simp
      rw [← hneg]
      simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, neg_add,
        mul_assoc]
    exact hzero ▸ hprod
  have hg_const (t : ℝ) : g t = X := by
    have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
    have hg0 : g 0 = X := by
      dsimp only [g]; rw [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    exact h0.trans hg0
  have hX_le (t : ℝ) (ht : 0 ≤ t) : ‖X‖ ≤ Real.exp (-(t * ((1 + μ) * c))) * ‖X‖ := by
    have hexp2 : NormedSpace.exp (t • (-(μ • B))) = NormedSpace.exp ((t * μ) • (-B)) := by
      rw [smul_neg, smul_neg, smul_smul]
    calc ‖X‖ = ‖g t‖ := congrArg norm (hg_const t).symm
      _ ≤ ‖NormedSpace.exp (t • (-B))‖ * ‖X‖ * ‖NormedSpace.exp (t • (-(μ • B)))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (-(t * c)) * ‖X‖ * Real.exp (-((t * μ) * c)) := by
          gcongr
          · exact hexp_norm t ht
          · rw [hexp2]; exact hexp_norm (t * μ) (mul_nonneg ht hμ.le)
      _ = Real.exp (-(t * ((1 + μ) * c))) * ‖X‖ := by
          rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  have hrate : 0 < (1 + μ) * c := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(t * ((1 + μ) * c))) * ‖X‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(t * ((1 + μ) * c))) atTop atBot := by
      rw [show (fun t : ℝ ↦ -(t * ((1 + μ) * c))) =
          (fun x : ℝ ↦ -x) ∘ (fun t : ℝ ↦ ((1 + μ) * c) * t) by ext t; simp [mul_comm]]
      exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hrate tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const ‖X‖
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim ((Filter.eventually_ge_atTop (0 : ℝ)).mono hX_le))

private lemma tensor_lyapunov_unique {R₁ : H₁ →L[ℂ] H₁} (hR₁0 : 0 ≤ R₁) (hR₁2 : R₁ ≤ 2)
    (hR₁inj : Function.Injective R₁) (h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁))
    {R₂ : H₂ →L[ℂ] H₂} (hR₂0 : 0 ≤ R₂) (hR₂2 : R₂ ≤ 2)
    (hR₂inj : Function.Injective R₂) (h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂))
    {μ : ℝ} (hμ : 0 < μ) {Z : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
    (hZ : HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂) * Z *
        HilbertTensor.mapL R₁ R₂ +
      (μ : ℂ) • (HilbertTensor.mapL R₁ R₂ * Z *
        HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)) = 0) :
    Z = 0 := by
  have hGZG (δ : ℝ) (hδ : 0 < δ) :
      HilbertTensor.mapL (cutoffG R₁ δ) (cutoffG R₂ δ) * Z *
        HilbertTensor.mapL (cutoffG R₁ δ) (cutoffG R₂ δ) = 0 := by
    let ε := δ / 2
    have hε : 0 < ε := by positivity
    let c := ε / max 2 ε
    have hc_pos : 0 < c := div_pos hε (lt_of_lt_of_le (by norm_num) (le_max_left 2 ε))
    obtain ⟨hB₁_sa, -, hB₁c_nn, h1₁, h2₁, h3₁, h4₁⟩ := lyapunov_factor_props hR₁0 hR₁2 hδ
    obtain ⟨hB₂_sa, hB₂_nn, hB₂c_nn, h1₂, h2₂, h3₂, h4₂⟩ := lyapunov_factor_props hR₂0 hR₂2 hδ
    let B₁ := cfc (fun r : ℝ ↦ max (2 - r) ε / max r ε) R₁
    let B₂ := cfc (fun r : ℝ ↦ max (2 - r) ε / max r ε) R₂
    let Rinv₁ := cfc (fun r : ℝ ↦ (max r ε)⁻¹) R₁
    let Rinv₂ := cfc (fun r : ℝ ↦ (max r ε)⁻¹) R₂
    let G₁ := cutoffG R₁ δ
    let G₂ := cutoffG R₂ δ
    let B₁₂ := HilbertTensor.mapL B₁ B₂
    let G₁₂ := HilbertTensor.mapL G₁ G₂
    let X := G₁₂ * Z * G₁₂
    have hBX : B₁₂ * X + (μ : ℂ) • (X * B₁₂) = 0 := by
      let L := HilbertTensor.mapL (Rinv₁ * G₁) (Rinv₂ * G₂)
      let R := HilbertTensor.mapL (G₁ * Rinv₁) (G₂ * Rinv₂)
      have h0 : L * (HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂) * Z *
            HilbertTensor.mapL R₁ R₂ +
          (μ : ℂ) • (HilbertTensor.mapL R₁ R₂ * Z *
            HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂))) * R = 0 := by
        rw [hZ]; simp
      have ht1 : L * (HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂) * Z *
          HilbertTensor.mapL R₁ R₂) * R = B₁₂ * X := by
        calc L * (HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂) * Z *
              HilbertTensor.mapL R₁ R₂) * R
            = (L * HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)) * Z *
                (HilbertTensor.mapL R₁ R₂ * R) := by noncomm_ring
          _ = (B₁₂ * G₁₂) * Z * G₁₂ := by
                dsimp only [L, R, B₁₂, G₁₂]
                rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, h1₁, h1₂, h2₁, h2₂,
                  HilbertTensor.mapL_mul]
          _ = B₁₂ * X := by dsimp only [X]; noncomm_ring
      have ht2 : L * (HilbertTensor.mapL R₁ R₂ * Z *
          HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)) * R =
          X * B₁₂ := by
        calc L * (HilbertTensor.mapL R₁ R₂ * Z *
              HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)) * R
            = (L * HilbertTensor.mapL R₁ R₂) * Z *
                (HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁)
                  ((2 : H₂ →L[ℂ] H₂) - R₂) * R) := by noncomm_ring
          _ = G₁₂ * Z * (G₁₂ * B₁₂) := by
                dsimp only [L, R, B₁₂, G₁₂]
                rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, h3₁, h3₂, h4₁, h4₂,
                  HilbertTensor.mapL_mul]
          _ = X * B₁₂ := by dsimp only [X]; noncomm_ring
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ht1, ht2] at h0
      exact h0
    have hB₁₂_lb : 0 ≤ B₁₂ - ((c ^ 2 : ℝ) : ℂ) • (1 : HilbertTensor ℂ H₁ H₂ →L[ℂ] _) := by
      have hsubL : HilbertTensor.mapL (B₁ - (c : ℂ) • 1) B₂ =
          B₁₂ - (c : ℂ) • HilbertTensor.mapL 1 B₂ := by
        rw [sub_eq_add_neg, HilbertTensor.mapL_add_left,
          ← neg_one_smul ℂ ((c : ℂ) • (1 : H₁ →L[ℂ] H₁)),
          HilbertTensor.mapL_smul_left, HilbertTensor.mapL_smul_left, neg_one_smul,
          ← sub_eq_add_neg]
      have hsubR : HilbertTensor.mapL ((c : ℂ) • (1 : H₁ →L[ℂ] H₁)) (B₂ - (c : ℂ) • 1) =
          (c : ℂ) • HilbertTensor.mapL 1 B₂ - ((c ^ 2 : ℝ) : ℂ) • 1 := by
        rw [sub_eq_add_neg, HilbertTensor.mapL_add_right, HilbertTensor.mapL_smul_left,
          ← neg_one_smul ℂ ((c : ℂ) • (1 : H₂ →L[ℂ] H₂)), HilbertTensor.mapL_smul_right,
          HilbertTensor.mapL_smul_left, HilbertTensor.mapL_smul_right,
          HilbertTensor.mapL_one_one, neg_one_smul, smul_smul, ← sub_eq_add_neg]
        congr 2; push_cast; ring
      have hc1_nn : 0 ≤ (c : ℂ) • (1 : H₁ →L[ℂ] H₁) := by
        rw [Complex.coe_smul]; exact smul_nonneg hc_pos.le zero_le_one
      rw [show B₁₂ - ((c ^ 2 : ℝ) : ℂ) • (1 : HilbertTensor ℂ H₁ H₂ →L[ℂ] _) =
          HilbertTensor.mapL (B₁ - (c : ℂ) • 1) B₂ +
            HilbertTensor.mapL ((c : ℂ) • (1 : H₁ →L[ℂ] H₁)) (B₂ - (c : ℂ) • 1) by
          rw [hsubL, hsubR]; abel]
      exact add_nonneg (mapL_nonneg_of_nonneg hB₁c_nn hB₂_nn)
        (mapL_nonneg_of_nonneg hc1_nn hB₂c_nn)
    have hB₁₂_sa : IsSelfAdjoint B₁₂ := by
      rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, hB₁_sa.star_eq, hB₂_sa.star_eq]
    exact eq_zero_of_exp_lyapunov hμ (sq_pos_of_pos hc_pos) hB₁₂_sa hB₁₂_lb hBX
  refine HilbertTensor.hom_ext fun v₁ v₂ ↦ HilbertTensor.ext_inner_tmul_left fun u₁ u₂ ↦ ?_
  rw [zero_apply, inner_zero_right]
  have hGu := tendsto_mapL_cutoffG_tmul hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj u₁ u₂
  have hGv := tendsto_mapL_cutoffG_tmul hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj v₁ v₂
  refine tendsto_nhds_unique (hGu.inner ((Z.continuous.tendsto _).comp hGv))
    (tendsto_const_nhds.congr fun n ↦ ?_)
  have hGsa : IsSelfAdjoint (HilbertTensor.mapL (cutoffG R₁ ((n + 1 : ℝ)⁻¹))
      (cutoffG R₂ ((n + 1 : ℝ)⁻¹))) := by
    rw [isSelfAdjoint_iff, HilbertTensor.star_mapL, (isSelfAdjoint_cutoffG R₁ _).star_eq,
      (isSelfAdjoint_cutoffG R₂ _).star_eq]
  dsimp only [Function.comp_def]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hGsa.star_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hGZG _ (by positivity),
    zero_apply, inner_zero_right]

/-- **Tomita's commutation theorem (cyclic and separating case):** if `Ω₁` is cyclic and
separating for `M₁` and `Ω₂` is cyclic and separating for `M₂`, then
`(M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant`. -/
theorem commutant_tensor_of_isCyclicVector_of_isSeparatingVector
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {Ω₁ : H₁} {Ω₂ : H₂}
    (hcyc₁ : M₁.IsCyclicVector Ω₁) (hsep₁ : M₁.IsSeparatingVector Ω₁)
    (hcyc₂ : M₂.IsCyclicVector Ω₂) (hsep₂ : M₂.IsSeparatingVector Ω₂) :
    (M₁.tensor M₂).commutant = M₁.commutant.tensor M₂.commutant := by
  refine le_antisymm ?_ (commutant_tensor_le M₁ M₂)
  let M := M₁.tensor M₂
  let Ω := HilbertTensor.tmul ℂ Ω₁ Ω₂
  have hcyc : M.IsCyclicVector Ω := isCyclicVector_tmul_tensor hcyc₁ hcyc₂
  have hcyc' : M.commutant.IsCyclicVector Ω :=
    isSeparatingVector_iff_isCyclicVector_commutant.mp (isSeparatingVector_tmul_tensor hsep₁ hsep₂)
  let R₁ := opR M₁ Ω₁
  let R₂ := opR M₂ Ω₂
  have hR₁0 : 0 ≤ R₁ := opR_nonneg M₁ Ω₁
  have hR₁2 : R₁ ≤ 2 := opR_le_two M₁ Ω₁
  have hR₁inj : Function.Injective R₁ := opR_injective hcyc₁
  have h2R₁inj : Function.Injective ((2 : H₁ →L[ℂ] H₁) - R₁) := two_sub_opR_injective hcyc₁ hsep₁
  have hR₂0 : 0 ≤ R₂ := opR_nonneg M₂ Ω₂
  have hR₂2 : R₂ ≤ 2 := opR_le_two M₂ Ω₂
  have hR₂inj : Function.Injective R₂ := opR_injective hcyc₂
  have h2R₂inj : Function.Injective ((2 : H₂ →L[ℂ] H₂) - R₂) := two_sub_opR_injective hcyc₂ hsep₂
  let J₁ := conjJ M₁ Ω₁ hcyc₁ hsep₁
  let J₂ := conjJ M₂ Ω₂ hcyc₂ hsep₂
  let J₁₂ := antiTensor J₁ (conjJ_inner hcyc₁ hsep₁) J₂ (conjJ_inner hcyc₂ hsep₂)
  have hsa_mem {a' : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂}
      (ha' : a' ∈ M.commutant) (ha'_sa : IsSelfAdjoint a') :
      a' ∈ M₁.commutant.tensor M₂.commutant := by
    refine (conjAnti_mem_tensor_iff hcyc₁ hsep₁ hcyc₂ hsep₂ a').mpr ?_
    let A := conjAnti J₁₂ a'
    have hW_mem (s : ℝ) :
        weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A ∈ M := by
      let lam := Real.exp (Real.pi * s)
      have hlam : 0 < lam := Real.exp_pos _
      obtain ⟨x, hx, -, -, -, hid⟩ :=
        exists_tomita_resolvent_element M Ω hcyc hcyc' ha' ha'_sa hlam
      have hx_eq := tensor_resolvent_operator_eq hcyc₁ hsep₁ hcyc₂ hsep₂ ha' ha'_sa hx hid
      have hW_eq := weakFourierModIntegral_lyapunov hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj s A
      let W := weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A
      let Q₁₂ := HilbertTensor.mapL ((2 : H₁ →L[ℂ] H₁) - R₁) ((2 : H₂ →L[ℂ] H₂) - R₂)
      let R₁₂ := HilbertTensor.mapL R₁ R₂
      have hdiff : (lam : ℂ) • (R₁₂ * (W - x) * Q₁₂) +
          ((lam⁻¹ : ℝ) : ℂ) • (Q₁₂ * (W - x) * R₁₂) = 0 := by
        have hsub : ((lam : ℂ) • (R₁₂ * W * Q₁₂) + ((lam⁻¹ : ℝ) : ℂ) • (Q₁₂ * W * R₁₂)) -
            ((lam : ℂ) • (R₁₂ * x * Q₁₂) + ((lam⁻¹ : ℝ) : ℂ) • (Q₁₂ * x * R₁₂)) = 0 := by
          rw [hW_eq]
          change HilbertTensor.mapL (CFC.sqrt (R₁ * (2 - R₁))) (CFC.sqrt (R₂ * (2 - R₂))) * A *
              HilbertTensor.mapL (CFC.sqrt (R₁ * (2 - R₁))) (CFC.sqrt (R₂ * (2 - R₂))) - _ = 0
          have hmodT1 : CFC.sqrt (R₁ * ((2 : H₁ →L[ℂ] H₁) - R₁)) = modT M₁ Ω₁ :=
            (CFC.sqrt_eq_iff (R₁ * ((2 : H₁ →L[ℂ] H₁) - R₁)) (modT M₁ Ω₁)
              (opR_mul_two_sub_opR_nonneg M₁ Ω₁) (modT_nonneg M₁ Ω₁)).mpr (modT_sq M₁ Ω₁)
          have hmodT2 : CFC.sqrt (R₂ * ((2 : H₂ →L[ℂ] H₂) - R₂)) = modT M₂ Ω₂ :=
            (CFC.sqrt_eq_iff (R₂ * ((2 : H₂ →L[ℂ] H₂) - R₂)) (modT M₂ Ω₂)
              (opR_mul_two_sub_opR_nonneg M₂ Ω₂) (modT_nonneg M₂ Ω₂)).mpr (modT_sq M₂ Ω₂)
          rw [hmodT1, hmodT2, ← hx_eq, sub_self]
        rw [← hsub]; simp only [mul_sub, sub_mul, smul_sub]; abel
      have hlyap : Q₁₂ * (W - x) * R₁₂ + ((lam ^ 2 : ℝ) : ℂ) • (R₁₂ * (W - x) * Q₁₂) = 0 := by
        have hm := congrArg ((lam : ℂ) • ·) hdiff
        simp only [smul_add, smul_smul, smul_zero] at hm
        rw [show (lam : ℂ) * (lam : ℂ) = ((lam ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 by
            push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam.ne'),
          one_smul, add_comm] at hm
        exact hm
      have hWx : W = x := sub_eq_zero.mp (tensor_lyapunov_unique hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj (sq_pos_of_pos hlam) hlyap)
      change W ∈ M₁.tensor M₂
      rw [hWx]; exact hx
    rw [← (M₁.tensor M₂).commutant_commutant, mem_commutant_iff]
    intro z' hz'
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    let U₁₂ := fun t : ℝ ↦ HilbertTensor.mapL (modUnitary R₁ hR₁0 hR₁2 hR₁inj h2R₁inj t)
      (modUnitary R₂ hR₂0 hR₂2 hR₂inj h2R₂inj t)
    let f : ℝ → ℂ := fun t ↦ ((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
      (⟪u, U₁₂ t (A (U₁₂ (-t) (z' v)))⟫_ℂ - ⟪(star z') u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ)
    have hinner_cont (u' v' : HilbertTensor ℂ H₁ H₂) :
        Continuous (fun t : ℝ ↦ ⟪u', U₁₂ t (A (U₁₂ (-t) v'))⟫_ℂ) := by
      have heq : (fun t : ℝ ↦ ⟪u', U₁₂ t (A (U₁₂ (-t) v'))⟫_ℂ) =
          fun t : ℝ ↦ ⟪U₁₂ (-t) u', A (U₁₂ (-t) v')⟫_ℂ := funext fun t ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          HilbertTensor.star_mapL, star_modUnitary, star_modUnitary]
      rw [heq]
      exact ((continuous_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj u').comp continuous_neg).inner
        (A.continuous.comp ((continuous_mapL_modUnitary_apply hR₁0 hR₁2 hR₁inj h2R₁inj
          hR₂0 hR₂2 hR₂inj h2R₂inj v').comp continuous_neg))
    have hf_cont : Continuous f :=
      continuous_inv_two_cosh_complex.mul
        ((hinner_cont u (z' v)).sub (hinner_cont ((star z') u) v))
    have hf_int : Integrable f := by
      have h1 := (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj 0 A u (z' v)).1
      have h2 := (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj 0 A ((star z') u) v).1
      refine (h1.sub h2).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [f]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Pi.sub_apply]
      ring
    have hFf_zero : 𝓕 f = 0 := by
      ext s
      rw [Real.fourier_eq', Pi.zero_apply]
      have hint1 := (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj s A u (z' v)).1
      have hint2 := (fourierModIntegrand_integrable hR₁0 hR₁2 hR₁inj h2R₁inj
        hR₂0 hR₂2 hR₂inj h2R₂inj s A ((star z') u) v).1
      have heq : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ⟪t, s⟫_ℝ) * Complex.I) • f t) =
          fun t : ℝ ↦
            Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) * ⟪u, U₁₂ t (A (U₁₂ (-t) (z' v)))⟫_ℂ) -
            Complex.exp (((-2 * Real.pi * (t * s) : ℝ) : ℂ) * Complex.I) *
              (((2 * Real.cosh (Real.pi * t))⁻¹ : ℂ) *
                ⟪(star z') u, U₁₂ t (A (U₁₂ (-t) v))⟫_ℂ) := by
        ext t; simp only [f, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          mul_comm s t, mul_sub]
      rw [heq, integral_sub hint1 hint2, ← inner_weakFourierModIntegral_apply,
        ← inner_weakFourierModIntegral_apply]
      let Ws := weakFourierModIntegral hR₁0 hR₁2 hR₁inj h2R₁inj hR₂0 hR₂2 hR₂inj h2R₂inj s A
      have hcomm := mem_commutant_iff.mp hz' Ws (hW_mem s)
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← mul_apply_eq_comp z' Ws, ← hcomm, mul_apply_eq_comp, sub_self]
    have hf_zero : f = 0 := by
      have hinv := hf_cont.fourierInv_fourier_eq hf_int
        (by rw [hFf_zero]; exact integrable_zero _ _ _)
      rw [hFf_zero] at hinv
      rw [← hinv]; ext t; rw [Real.fourierInv_eq']; simp
    have hf0 : f 0 = 0 := congrFun hf_zero 0
    have hU0 : U₁₂ 0 = 1 := by
      dsimp only [U₁₂]; rw [modUnitary_zero, modUnitary_zero, HilbertTensor.mapL_one_one]
    simp only [f, mul_zero, Real.cosh_zero, Complex.ofReal_one, mul_one, neg_zero, hU0,
      one_apply_eq_self, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      sub_eq_zero] at hf0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at hf0
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    exact hf0.symm
  intro T hT
  obtain ⟨a₁', a₂', ha₁', ha₁'_sa, ha₂', ha₂'_sa, rfl, -⟩ := exists_sa_decomp hT
  exact add_mem (hsa_mem ha₁' ha₁'_sa) (SMulMemClass.smul_mem _ (hsa_mem ha₂' ha₂'_sa))

end CyclicSeparatingCase

end VonNeumannAlgebra

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Radial Divergence Identities and Smooth Multidimensional Hardy Inequalities

This module develops the regularized and singular radial weights and vector fields centered at a
pole `x₀` in a finite-dimensional real inner product space, their exact Fréchet derivatives and
divergence identities, the `C_c¹` divergence theorem, and the regularized and singular Hardy
inequalities for compactly supported `C¹` functions.

## Main declarations

* `TauCeti.regRadialWeight`, `TauCeti.regRadialField`, `TauCeti.radialField`:
  regularized and singular radial weights and vector fields centered at `x₀ : E`.
* `TauCeti.contDiff_regRadialWeight`, `TauCeti.contDiff_regRadialField`,
  `TauCeti.hasFDerivAt_regRadialWeight`, `TauCeti.trace_fderiv_regRadialField`,
  `TauCeti.contDiffAt_radialField`, `TauCeti.trace_fderiv_radialField`,
  `TauCeti.norm_regRadialField_two_le`:
  smoothness, Fréchet derivative, exact radial divergence identities, and uniform `β = 2` bound.
* `TauCeti.integral_trace_fderiv_eq_zero`:
  vanishing of the total divergence of any compactly supported `C¹` vector field.
* `TauCeti.eLpNorm_regRadialWeight_mul_le`, `TauCeti.eLpNorm_div_norm_sub_le`:
  regularized and singular Hardy inequalities for compactly supported `C¹` functions on `E`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Regularized and singular radial vector fields -/

section RadialDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The smooth regularized radial weight `x ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2)` centered at `x₀`.
-/
@[expose] def regRadialWeight (x₀ : E) (β ε : ℝ) (x : E) : ℝ :=
  (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2)

/-- Unfolding identity for `TauCeti.regRadialWeight`. -/
theorem regRadialWeight_def (x₀ : E) (β ε : ℝ) :
    regRadialWeight x₀ β ε = fun x ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2) := rfl

/-- Pointwise evaluation formula for `TauCeti.regRadialWeight`. -/
@[simp, grind =] theorem regRadialWeight_apply (x₀ : E) (β ε : ℝ) (x : E) :
    regRadialWeight x₀ β ε x = (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2) := rfl

variable [NormedSpace ℝ E]

/-- The regularized radial vector field `x ↦ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2) • (x - x₀)` centered
at `x₀`. -/
@[expose] def regRadialField (x₀ : E) (β ε : ℝ) (x : E) : E :=
  regRadialWeight x₀ β ε x • (x - x₀)

/-- Unfolding identity for `TauCeti.regRadialField`. -/
theorem regRadialField_def (x₀ : E) (β ε : ℝ) :
    regRadialField x₀ β ε = fun x ↦ regRadialWeight x₀ β ε x • (x - x₀) := rfl

/-- Pointwise evaluation formula for `TauCeti.regRadialField`. -/
@[simp, grind =] theorem regRadialField_apply (x₀ : E) (β ε : ℝ) (x : E) :
    regRadialField x₀ β ε x = regRadialWeight x₀ β ε x • (x - x₀) := rfl

/-- The singular radial vector field `x ↦ ‖x - x₀‖ ^ (-β) • (x - x₀)` centered at `x₀`. -/
@[expose] def radialField (x₀ : E) (β : ℝ) (x : E) : E :=
  ‖x - x₀‖ ^ (-β) • (x - x₀)

/-- Unfolding identity for `TauCeti.radialField`. -/
theorem radialField_def (x₀ : E) (β : ℝ) :
    radialField x₀ β = fun x ↦ ‖x - x₀‖ ^ (-β) • (x - x₀) := rfl

/-- Pointwise evaluation formula for `TauCeti.radialField`. -/
@[simp, grind =] theorem radialField_apply (x₀ : E) (β : ℝ) (x : E) :
    radialField x₀ β x = ‖x - x₀‖ ^ (-β) • (x - x₀) := rfl

end RadialDefs

/-! ### Radial divergence identities and smooth Hardy inequalities -/

section RadialDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `ε ≠ 0`, the regularized radial weight `regRadialWeight x₀ β ε` is smooth on `E`. -/
theorem contDiff_regRadialWeight {x₀ : E} {β ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (regRadialWeight x₀ β ε) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).add
      contDiffAt_const).rpow_const_of_ne (by positivity)

/-- For `ε ≠ 0`, the regularized radial vector field `regRadialField x₀ β ε` is smooth on `E`. -/
theorem contDiff_regRadialField {x₀ : E} {β ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (regRadialField x₀ β ε) :=
  (contDiff_regRadialWeight hε).smul (contDiff_id.sub contDiff_const)

/-- Fréchet derivative of `regRadialWeight x₀ β ε` for `ε ≠ 0`. -/
theorem hasFDerivAt_regRadialWeight (x₀ : E) (β : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    HasFDerivAt (regRadialWeight x₀ β ε)
      ((-β * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2 - 1)) • innerSL ℝ (x - x₀)) x := by
  have hq : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ (x - x₀)) x :=
    (((hasFDerivAt_id x).sub_const x₀).norm_sq).add_const (ε ^ 2)
  refine (h1.rpow_const (p := -β / 2) (Or.inl hq.ne')).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- **Regularized radial divergence identity.** For `ε ≠ 0`, the divergence (trace of the Fréchet
derivative) of `regRadialField x₀ β ε` equals
`(finrank ℝ E - β) * regRadialWeight x₀ β ε x + β * ε ^ 2 * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2 - 1)`.
-/
theorem trace_fderiv_regRadialField [FiniteDimensional ℝ E] (x₀ : E) (β : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (regRadialField x₀ β ε) x : E →ₗ[ℝ] E) =
      ((finrank ℝ E : ℝ) - β) * regRadialWeight x₀ β ε x +
        β * ε ^ 2 * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2 - 1) := by
  have hq : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
  have hw := hasFDerivAt_regRadialWeight x₀ β hε x
  have hid : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  rw [regRadialField_def, trace_fderiv_smul hw.differentiableAt hid.differentiableAt, hw.fderiv,
    hid.fderiv, ContinuousLinearMap.coe_id, LinearMap.trace_id]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hsplit : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2) =
      (‖x - x₀‖ ^ 2 + ε ^ 2) * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-β / 2 - 1) := by
    conv_lhs => rw [show -β / 2 = 1 + (-β / 2 - 1) by ring]
    rw [Real.rpow_add hq, Real.rpow_one]
  rw [regRadialWeight_apply, hsplit]; ring

/-- Away from the pole `x₀`, the singular radial vector field `radialField x₀ β` is smooth. -/
theorem contDiffAt_radialField {x₀ : E} (β : ℝ) {x : E} (hx : x ≠ x₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radialField x₀ β) x := by
  have hq : ‖x - x₀‖ ^ 2 ≠ 0 := by simp [sub_eq_zero, hx]
  have hfun : radialField x₀ β = fun y ↦ ((‖y - x₀‖ ^ 2) ^ (-β / 2)) • (y - x₀) := by
    ext y; simp only [radialField_apply, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; ring
  rw [hfun]
  exact (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).rpow_const_of_ne hq).smul
    (contDiffAt_id.sub contDiffAt_const)

/-- **Singular radial divergence identity.** Away from `x₀`, the divergence of `radialField x₀ β`
equals `(finrank ℝ E - β) * ‖x - x₀‖ ^ (-β)`. -/
theorem trace_fderiv_radialField [FiniteDimensional ℝ E] (x₀ : E) (β : ℝ) {x : E} (hx : x ≠ x₀) :
    LinearMap.trace ℝ E (fderiv ℝ (radialField x₀ β) x : E →ₗ[ℝ] E) =
      ((finrank ℝ E : ℝ) - β) * ‖x - x₀‖ ^ (-β) := by
  have hpos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
  have hq : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos hpos
  have hw1 : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (x - x₀)) x :=
    ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have heq : (fun y : E ↦ ‖y - x₀‖ ^ (-β)) = fun y ↦ (‖y - x₀‖ ^ 2) ^ (-β / 2) := by
    ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hw : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ (-β))
      ((-β * ‖x - x₀‖ ^ (-β - 2)) • innerSL ℝ (x - x₀)) x := by
    rw [heq]; refine (hw1.rpow_const (p := -β / 2) (Or.inl hq.ne')).congr_fderiv ?_; ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    have hpow : (‖x - x₀‖ ^ 2) ^ (-β / 2 - 1) = ‖x - x₀‖ ^ (-β - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hpow]; ring
  have hid : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  rw [radialField_def, trace_fderiv_smul hw.differentiableAt hid.differentiableAt, hw.fderiv,
    hid.fderiv, ContinuousLinearMap.coe_id, LinearMap.trace_id]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hsplit : ‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ 2 = ‖x - x₀‖ ^ (-β) := by
    rw [← Real.rpow_natCast ‖x - x₀‖ 2, ← Real.rpow_add hpos]; congr 1; norm_num
  calc ‖x - x₀‖ ^ (-β) * (finrank ℝ E : ℝ) + -β * ‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ 2
      = ‖x - x₀‖ ^ (-β) * (finrank ℝ E : ℝ) - β * (‖x - x₀‖ ^ (-β - 2) * ‖x - x₀‖ ^ 2) := by ring
    _ = ((finrank ℝ E : ℝ) - β) * ‖x - x₀‖ ^ (-β) := by rw [hsplit]; ring

/-- Uniform bound on the Euclidean norm of the regularized radial vector field at `β = 2`:
for `0 < ε`, `‖regRadialField x₀ 2 ε x‖ ≤ ε⁻¹` everywhere on `E`. -/
theorem norm_regRadialField_two_le (x₀ : E) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖regRadialField x₀ 2 ε x‖ ≤ ε⁻¹ := by
  rw [regRadialField_apply, regRadialWeight_apply]
  have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
  have hpow : (‖x - x₀‖ ^ 2 + ε ^ 2) ^ ((-2 : ℝ) / 2) = (‖x - x₀‖ ^ 2 + ε ^ 2)⁻¹ := by
    have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [norm_smul, hpow, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div, div_le_iff₀ hs]
  have h1 : ε * ‖x - x₀‖ ≤ ‖x - x₀‖ ^ 2 + ε ^ 2 := by
    nlinarith [sq_nonneg (‖x - x₀‖ - ε), norm_nonneg (x - x₀)]
  calc ‖x - x₀‖ = ε⁻¹ * (ε * ‖x - x₀‖) := by field_simp
    _ ≤ ε⁻¹ * (‖x - x₀‖ ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hε.le)

end RadialDivergence

section SmoothHardy

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- **Divergence theorem for compactly supported `C¹` vector fields.** The integral of the
divergence `tr(DW)` of any compactly supported `C¹` vector field `W : E → E` with respect to an
additive Haar measure vanishes. -/
theorem integral_trace_fderiv_eq_zero {W : E → E} (hW : ContDiff ℝ 1 W)
    (hWc : HasCompactSupport W) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) ∂mu = 0 := by
  obtain ⟨R, hR, hsupp⟩ := hWc.isBounded.exists_pos_norm_lt
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, by simp⟩
  have hχ1 (x : E) (hx : x ∈ tsupport W) : (φ : E → ℝ) x = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall.2 (by simpa using (hsupp x hx).le))
  have hgrad0 (x : E) : ⟪∇ (φ : E → ℝ) x, W x⟫_ℝ = 0 := by
    by_cases hx : x ∈ tsupport W
    · have hnear : (φ : E → ℝ) =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds
          (show x ∈ ball 0 R by simpa using hsupp x hx)] with y hy
        exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      rw [gradient, hnear.fderiv_eq]; simp
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
  have hWweak : HasWeakFDerivOn mu ⊤ W (fderiv ℝ W) := hasWeakFDerivOn_of_differentiableOn
      ((hW.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn MeasurableSet.univ)
      fun x _ ↦ hW.differentiable one_ne_zero x
  have key := hWweak.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have hleft : ∫ x, ⟪∇ (φ : E → ℝ) x, W x⟫_ℝ ∂mu = 0 := by simp [hgrad0]
  rw [hleft, eq_comm, neg_eq_zero] at key; rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport W
  · simp [hχ1 x hx]
  · simp [fderiv_of_notMem_tsupport ℝ hx]

private theorem integral_regRadialWeight_mul_abs_rpow_le (x₀ : E) {q ε : ℝ} (hq : 1 ≤ q)
    (hε : 0 < ε) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
    ((finrank ℝ E : ℝ) - q) * ∫ x, regRadialWeight x₀ q ε x * |u x| ^ q ∂mu ≤
      q * ∫ x, regRadialWeight x₀ q ε x * |u x| ^ (q - 1) * ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hw_cont : Continuous (regRadialWeight x₀ q ε) :=
    (contDiff_regRadialWeight hε.ne').continuous
  have hV : ContDiff ℝ (⊤ : ℕ∞) (regRadialField x₀ q ε) := contDiff_regRadialField hε.ne'
  have hstep (δ : ℝ) (hδ : 0 < δ) :
      ((finrank ℝ E : ℝ) - q) *
          ∫ x, regRadialWeight x₀ q ε x * ((u x ^ 2 + δ ^ 2) ^ (q / 2) - δ ^ q) ∂mu ≤
        q * ∫ x, regRadialWeight x₀ q ε x * (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) *
          ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu := by
    let Φ : E → ℝ := fun x ↦ (u x ^ 2 + δ ^ 2) ^ (q / 2) - δ ^ q
    have hδpow : δ ^ q = (δ ^ 2) ^ (q / 2) := by
      rw [← Real.rpow_two δ, ← Real.rpow_mul hδ.le]; congr 1; ring
    have hΦpos (x : E) : 0 ≤ Φ x := by
      dsimp only [Φ]; rw [sub_nonneg, hδpow]
      exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg (u x)]) (by positivity)
    have hΦsupp : Function.support Φ ⊆ tsupport u := fun x hx ↦ by
      by_contra hxu
      have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hxu
      apply hx
      dsimp only [Φ]; rw [hu0, zero_pow two_ne_zero, zero_add, hδpow, sub_self]
    have hΦc : HasCompactSupport Φ := .of_support_subset_isCompact huc hΦsupp
    have hΦdiff : ContDiff ℝ 1 Φ := by
      refine (ContDiff.rpow_const_of_ne ?_ ?_).sub contDiff_const
      · exact (hu.pow 2).add contDiff_const
      · intro x; positivity
    have hΦfderiv (x : E) :
        HasFDerivAt Φ ((q * (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * u x) • fderiv ℝ u x) x := by
      have hd1 := ((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).add_const (δ ^ 2)
      have hd2 := (hd1.rpow_const (p := q / 2) (Or.inl (by positivity))).sub_const (δ ^ q)
      refine hd2.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hexp : q / 2 - 1 = (q - 2) / 2 := by ring
      rw [hexp]; ring
    let W : E → E := fun x ↦ Φ x • regRadialField x₀ q ε x
    have hW : ContDiff ℝ 1 W := hΦdiff.smul (hV.of_le (by simp))
    have hWc : HasCompactSupport W := hΦc.smul_right
    have hzero := integral_trace_fderiv_eq_zero (mu := mu) hW hWc
    have hleib (x : E) :
        LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
          Φ x * LinearMap.trace ℝ E (fderiv ℝ (regRadialField x₀ q ε) x : E →ₗ[ℝ] E) +
            fderiv ℝ Φ x (regRadialField x₀ q ε x) :=
      trace_fderiv_smul (hΦdiff.differentiable one_ne_zero x)
        ((hV.of_le (by simp)).differentiable one_ne_zero x)
    simp_rw [hleib] at hzero
    have hint1 : Integrable (fun x ↦
        Φ x * LinearMap.trace ℝ E (fderiv ℝ (regRadialField x₀ q ε) x : E →ₗ[ℝ] E)) mu := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hΦc.mul_right
      have htr_c : Continuous (fun x ↦
          LinearMap.trace ℝ E (fderiv ℝ (regRadialField x₀ q ε) x : E →ₗ[ℝ] E)) := by
        simpa [Function.comp_def] using
          (traceCLM ℝ E).continuous.comp ((hV.of_le (by simp)).continuous_fderiv one_ne_zero)
      exact hΦdiff.continuous.mul htr_c
    have hint2 : Integrable (fun x ↦ fderiv ℝ Φ x (regRadialField x₀ q ε x)) mu := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (hΦdiff.continuous_fderiv one_ne_zero).clm_apply hV.continuous
      · refine .of_support_subset_isCompact (hΦc.fderiv ℝ) fun x hx ↦ ?_
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    rw [integral_add hint1 hint2] at hzero
    have hint_w : Integrable (fun x ↦ regRadialWeight x₀ q ε x * Φ x) mu :=
      (hw_cont.mul hΦdiff.continuous).integrable_of_hasCompactSupport hΦc.mul_left
    have hlow : ((finrank ℝ E : ℝ) - q) * ∫ x, regRadialWeight x₀ q ε x * Φ x ∂mu ≤
        ∫ x, Φ x * LinearMap.trace ℝ E (fderiv ℝ (regRadialField x₀ q ε) x : E →ₗ[ℝ] E) ∂mu := by
      rw [← integral_const_mul]; refine integral_mono (hint_w.const_mul _) hint1 fun x ↦ ?_
      rw [trace_fderiv_regRadialField x₀ q hε.ne' x]
      have hpos_rem : 0 ≤ Φ x * (q * ε ^ 2 * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-q / 2 - 1)) :=
        mul_nonneg (hΦpos x) (by positivity)
      linarith
    have hupp : -∫ x, fderiv ℝ Φ x (regRadialField x₀ q ε x) ∂mu ≤
        q * ∫ x, regRadialWeight x₀ q ε x * (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) *
          ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu := by
      rw [← integral_neg, ← integral_const_mul]
      have hint_rhs : Integrable (fun x ↦ q * (regRadialWeight x₀ q ε x *
          (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) * ‖x - x₀‖ * ‖fderiv ℝ u x‖)) mu := by
        have hcont : Continuous (fun x ↦ q * (regRadialWeight x₀ q ε x *
            (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) * ‖x - x₀‖ * ‖fderiv ℝ u x‖)) := by
          refine continuous_const.mul ?_
          refine (((hw_cont.mul ?_).mul (continuous_id.sub continuous_const).norm).mul
            (hu.continuous_fderiv one_ne_zero).norm)
          exact ((hu.continuous.pow 2).add continuous_const).rpow_const fun _ ↦
            Or.inl (by dsimp; positivity)
        refine hcont.integrable_of_hasCompactSupport ?_
        refine .of_support_subset_isCompact (huc.fderiv ℝ) fun x hx ↦ ?_
        by_contra hxu
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxu])
      refine integral_mono hint2.neg hint_rhs fun x ↦ ?_
      rw [(hΦfderiv x).fderiv]
      simp only [regRadialField_apply, smul_apply, map_smul, smul_eq_mul]
      have hw_pos : 0 ≤ regRadialWeight x₀ q ε x := by rw [regRadialWeight_apply]; positivity
      have hs_pos : 0 < u x ^ 2 + δ ^ 2 := by positivity
      have hr_pos : 0 ≤ (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) := by positivity
      have hcore : (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * |u x| ≤
          (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) := by
        have hle_u : |u x| ≤ (u x ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        calc (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * |u x|
            ≤ (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * (u x ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hle_u hr_pos
          _ = (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) := by rw [← Real.rpow_add hs_pos]; congr 1; ring
      have hle_op : |fderiv ℝ u x (x - x₀)| ≤ ‖fderiv ℝ u x‖ * ‖x - x₀‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ u x).le_opNorm (x - x₀)
      calc -(regRadialWeight x₀ q ε x *
              (q * (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * u x * fderiv ℝ u x (x - x₀)))
          ≤ |regRadialWeight x₀ q ε x *
              (q * (u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * u x * fderiv ℝ u x (x - x₀))| :=
            neg_le_abs _
        _ = q * regRadialWeight x₀ q ε x * ((u x ^ 2 + δ ^ 2) ^ ((q - 2) / 2) * |u x|) *
              |fderiv ℝ u x (x - x₀)| := by
            simp only [abs_mul, abs_of_pos hq0, abs_of_nonneg hr_pos, abs_of_nonneg hw_pos]; ring
        _ ≤ q * regRadialWeight x₀ q ε x * (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) *
              (‖fderiv ℝ u x‖ * ‖x - x₀‖) := by
            refine mul_le_mul ?_ hle_op (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hcore (mul_nonneg hq0.le hw_pos)
        _ = q * (regRadialWeight x₀ q ε x * (u x ^ 2 + δ ^ 2) ^ ((q - 1) / 2) *
              ‖x - x₀‖ * ‖fderiv ℝ u x‖) := by ring
    linarith
  let δseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδpos (k : ℕ) : 0 < δseq k := by dsimp [δseq]; positivity
  have hδle1 (k : ℕ) : δseq k ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδlim : Tendsto δseq atTop (𝓝 0) := by
    simpa [δseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hbound_lhs : Integrable (tsupport u |>.indicator fun x ↦
      regRadialWeight x₀ q ε x * ((u x ^ 2 + 1) ^ (q / 2) + 1)) mu := by
    refine IntegrableOn.integrable_indicator ?_ (isClosed_tsupport u).measurableSet
    refine (Continuous.continuousOn ?_).integrableOn_compact huc
    exact hw_cont.mul (((hu.continuous.pow 2).add continuous_const).rpow_const
      (fun _ ↦ Or.inl (by dsimp; positivity)) |>.add continuous_const)
  have hlhs_tendsto :
      Tendsto (fun k ↦ ∫ x, regRadialWeight x₀ q ε x *
          ((u x ^ 2 + δseq k ^ 2) ^ (q / 2) - δseq k ^ q) ∂mu) atTop
        (𝓝 (∫ x, regRadialWeight x₀ q ε x * |u x| ^ q ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hbound_lhs (fun k ↦ ?_) ?_
    · refine (hw_cont.mul ((((hu.continuous.pow 2).add continuous_const).rpow_const
        fun _ ↦ Or.inl ?_).sub continuous_const)).aestronglyMeasurable
      dsimp; have := hδpos k; positivity
    · refine Eventually.of_forall fun x ↦ ?_
      have hpos_k : 0 < δseq k := hδpos k
      have hδpow_k : δseq k ^ q = (δseq k ^ 2) ^ (q / 2) := by
        rw [← Real.rpow_two (δseq k), ← Real.rpow_mul hpos_k.le]; congr 1; ring
      by_cases hx : x ∈ tsupport u
      · rw [indicator_of_mem hx]
        have hw0 : 0 ≤ regRadialWeight x₀ q ε x := by rw [regRadialWeight_apply]; positivity
        have hδ1 : δseq k ^ 2 ≤ 1 := pow_le_one₀ hpos_k.le (hδle1 k)
        have h0le : 0 ≤ (u x ^ 2 + δseq k ^ 2) ^ (q / 2) - δseq k ^ q := by
          rw [sub_nonneg, hδpow_k]
          exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg (u x)]) (by positivity)
        rw [Real.norm_of_nonneg (mul_nonneg hw0 h0le)]
        refine mul_le_mul_of_nonneg_left ?_ hw0
        have hle_pow : (u x ^ 2 + δseq k ^ 2) ^ (q / 2) ≤ (u x ^ 2 + 1) ^ (q / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        have hδq : 0 ≤ δseq k ^ q := Real.rpow_nonneg hpos_k.le _
        linarith
      · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [indicator_of_notMem hx, hu0, zero_pow two_ne_zero, zero_add, hδpow_k, sub_self,
          mul_zero, norm_zero]
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (fun k ↦ (u x ^ 2 + δseq k ^ 2) ^ (q / 2)) atTop
          (𝓝 ((u x ^ 2 + 0 ^ 2) ^ (q / 2))) :=
        (tendsto_const_nhds.add (hδlim.pow 2)).rpow_const (Or.inr (by positivity))
      have h2 : Tendsto (fun k ↦ δseq k ^ q) atTop (𝓝 (0 ^ q)) :=
        hδlim.rpow_const (Or.inr hq0.le)
      have h3 := (tendsto_const_nhds (x := regRadialWeight x₀ q ε x)).mul (h1.sub h2)
      have hval : regRadialWeight x₀ q ε x * ((u x ^ 2 + 0 ^ 2) ^ (q / 2) - 0 ^ q) =
          regRadialWeight x₀ q ε x * |u x| ^ q := by
        rw [zero_pow two_ne_zero, add_zero, Real.zero_rpow hq0.ne', sub_zero, ← sq_abs (u x),
          ← Real.rpow_two |u x|, ← Real.rpow_mul (abs_nonneg (u x))]
        congr 2; ring
      rwa [hval] at h3
  have hbound_rhs : Integrable (tsupport (fderiv ℝ u) |>.indicator fun x ↦
      regRadialWeight x₀ q ε x * (u x ^ 2 + 1) ^ ((q - 1) / 2) *
        ‖x - x₀‖ * ‖fderiv ℝ u x‖) mu := by
    refine IntegrableOn.integrable_indicator ?_ (isClosed_tsupport _).measurableSet
    refine (Continuous.continuousOn ?_).integrableOn_compact (huc.fderiv ℝ)
    exact (((hw_cont.mul (((hu.continuous.pow 2).add continuous_const).rpow_const
      fun _ ↦ Or.inl (by dsimp; positivity))).mul (continuous_id.sub continuous_const).norm).mul
      (hu.continuous_fderiv one_ne_zero).norm)
  have hrhs_tendsto :
      Tendsto (fun k ↦ ∫ x, regRadialWeight x₀ q ε x *
          (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2) * ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu) atTop
        (𝓝 (∫ x, regRadialWeight x₀ q ε x * |u x| ^ (q - 1) *
          ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_) hbound_rhs (fun k ↦ ?_) ?_
    · refine (((hw_cont.mul ?_).mul (continuous_id.sub continuous_const).norm).mul
        (hu.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      exact ((hu.continuous.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inl (by dsimp; have := hδpos k; positivity)
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ tsupport (fderiv ℝ u)
      · rw [indicator_of_mem hx]
        have hpos_k : 0 < δseq k := hδpos k
        have hw0 : 0 ≤ regRadialWeight x₀ q ε x := by rw [regRadialWeight_apply]; positivity
        have hr0 : 0 ≤ (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2) := by positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have hδ1 : δseq k ^ 2 ≤ 1 := pow_le_one₀ hpos_k.le (hδle1 k)
        have hpow_le : (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2) ≤ (u x ^ 2 + 1) ^ ((q - 1) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        calc regRadialWeight x₀ q ε x * (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2) *
              ‖x - x₀‖ * ‖fderiv ℝ u x‖
            = (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2) *
                (regRadialWeight x₀ q ε x * ‖x - x₀‖ * ‖fderiv ℝ u x‖) := by ring
          _ ≤ (u x ^ 2 + 1) ^ ((q - 1) / 2) *
                (regRadialWeight x₀ q ε x * ‖x - x₀‖ * ‖fderiv ℝ u x‖) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = regRadialWeight x₀ q ε x * (u x ^ 2 + 1) ^ ((q - 1) / 2) *
                ‖x - x₀‖ * ‖fderiv ℝ u x‖ := by ring
      · have hdu0 : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hx, hdu0]
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 : Tendsto (fun k ↦ (u x ^ 2 + δseq k ^ 2) ^ ((q - 1) / 2)) atTop
          (𝓝 ((u x ^ 2 + 0 ^ 2) ^ ((q - 1) / 2))) :=
        (tendsto_const_nhds.add (hδlim.pow 2)).rpow_const (Or.inr (by linarith))
      have h2 := (((tendsto_const_nhds (x := regRadialWeight x₀ q ε x)).mul h1).mul
        (tendsto_const_nhds (x := ‖x - x₀‖))).mul (tendsto_const_nhds (x := ‖fderiv ℝ u x‖))
      have hval : (u x ^ 2 + 0 ^ 2) ^ ((q - 1) / 2) = |u x| ^ (q - 1) := by
        rw [zero_pow two_ne_zero, add_zero, ← sq_abs (u x), ← Real.rpow_two |u x|,
          ← Real.rpow_mul (abs_nonneg (u x))]
        congr 1; ring
      rwa [hval] at h2
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlhs_tendsto)
    (tendsto_const_nhds.mul hrhs_tendsto) (Eventually.of_forall fun k ↦ hstep (δseq k) (hδpos k))

/-- **Regularized Hardy inequality for compactly supported `C¹` functions.** For `1 ≤ p < ∞`,
`p.toReal < finrank ℝ E`, `0 < ε`, and `u ∈ C_c¹(E)`, the `ε`-regularized inverse-distance weight
satisfies `‖regRadialWeight x₀ 1 ε * u‖_{Lᵖ(μ)} ≤ (p / (finrank ℝ E - p)) * ‖Du‖_{Lᵖ(μ)}`. -/
theorem eLpNorm_regRadialWeight_mul_le (x₀ : E) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hpn : p.toReal < finrank ℝ E) {ε : ℝ} (hε : 0 < ε) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    eLpNorm (fun x ↦ regRadialWeight x₀ 1 ε x * u x) p mu ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) *
        eLpNorm (fderiv ℝ u) p mu := by
  set q := p.toReal
  have hq1 : 1 ≤ q := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hnq : 0 < (finrank ℝ E : ℝ) - q := sub_pos.2 hpn
  have hw_cont : Continuous (regRadialWeight x₀ 1 ε) :=
    (contDiff_regRadialWeight hε.ne').continuous
  have hwq_cont : Continuous (regRadialWeight x₀ q ε) :=
    (contDiff_regRadialWeight hε.ne').continuous
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦ regRadialWeight x₀ 1 ε x * u x) mu :=
    (hw_cont.mul hu.continuous).aestronglyMeasurable
  have hmeas_du : AEStronglyMeasurable (fderiv ℝ u) mu :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hint_lhs : Integrable (fun x ↦ regRadialWeight x₀ q ε x * |u x| ^ q) mu :=
    (hwq_cont.mul
      (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le)).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact huc fun x hx ↦ by
        by_contra hxu
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxu, Real.zero_rpow hq0.ne']))
  have hint_du : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ q) mu :=
    ((hu.continuous_fderiv one_ne_zero).norm.rpow_const
      fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (huc.fderiv ℝ) fun x hx ↦ by
        by_contra hxu
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxu, Real.zero_rpow hq0.ne']))
  set I := ∫ x, regRadialWeight x₀ q ε x * |u x| ^ q ∂mu with hI_def
  set G := ∫ x, ‖fderiv ℝ u x‖ ^ q ∂mu with hG_def
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ by dsimp only; rw [regRadialWeight_apply]; positivity
  have hG0 : 0 ≤ G := integral_nonneg fun x ↦ by positivity
  have hbase := integral_regRadialWeight_mul_abs_rpow_le (mu := mu) x₀ hq1 hε hu huc
  have hpt (x : E) : regRadialWeight x₀ q ε x * ‖x - x₀‖ ≤ regRadialWeight x₀ (q - 1) ε x := by
    simp only [regRadialWeight_apply]
    have hs : 0 < ‖x - x₀‖ ^ 2 + ε ^ 2 := by positivity
    have hnorm_le : ‖x - x₀‖ ≤ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc ‖x - x₀‖ = √(‖x - x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(‖x - x₀‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    calc (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-q / 2) * ‖x - x₀‖
        ≤ (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-q / 2) * (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = (‖x - x₀‖ ^ 2 + ε ^ 2) ^ (-(q - 1) / 2) := by rw [← Real.rpow_add hs]; congr 1; ring
  have hrhs_le :
      ∫ x, regRadialWeight x₀ q ε x * |u x| ^ (q - 1) * ‖x - x₀‖ * ‖fderiv ℝ u x‖ ∂mu ≤
        ∫ x, (regRadialWeight x₀ 1 ε x * |u x|) ^ (q - 1) * ‖fderiv ℝ u x‖ ∂mu := by
    have hint1 : Integrable (fun x ↦ regRadialWeight x₀ q ε x * |u x| ^ (q - 1) *
        ‖x - x₀‖ * ‖fderiv ℝ u x‖) mu := by
      refine Continuous.integrable_of_hasCompactSupport ?_
        (.of_support_subset_isCompact (huc.fderiv ℝ) fun x hx ↦ by
          by_contra hxu; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxu]))
      exact (((hwq_cont.mul (hu.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
        (continuous_id.sub continuous_const).norm).mul (hu.continuous_fderiv one_ne_zero).norm)
    have hint2 : Integrable (fun x ↦
        (regRadialWeight x₀ 1 ε x * |u x|) ^ (q - 1) * ‖fderiv ℝ u x‖) mu := by
      refine Continuous.integrable_of_hasCompactSupport ?_
        (.of_support_subset_isCompact (huc.fderiv ℝ) fun x hx ↦ by
          by_contra hxu; exact hx (by simp [image_eq_zero_of_notMem_tsupport hxu]))
      exact (((hw_cont.mul hu.continuous.abs).rpow_const fun _ ↦ Or.inr (by linarith)).mul
        (hu.continuous_fderiv one_ne_zero).norm)
    refine integral_mono hint1 hint2 fun x ↦ ?_
    have hw1_pos : 0 ≤ regRadialWeight x₀ 1 ε x := by rw [regRadialWeight_apply]; positivity
    have hsplit_pow : (regRadialWeight x₀ 1 ε x * |u x|) ^ (q - 1) =
        regRadialWeight x₀ (q - 1) ε x * |u x| ^ (q - 1) := by
      rw [Real.mul_rpow hw1_pos (abs_nonneg _)]; congr 1; simp only [regRadialWeight_apply]
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hsplit_pow]
    calc regRadialWeight x₀ q ε x * |u x| ^ (q - 1) * ‖x - x₀‖ * ‖fderiv ℝ u x‖
        = (regRadialWeight x₀ q ε x * ‖x - x₀‖) * (|u x| ^ (q - 1) * ‖fderiv ℝ u x‖) := by ring
      _ ≤ regRadialWeight x₀ (q - 1) ε x * (|u x| ^ (q - 1) * ‖fderiv ℝ u x‖) :=
          mul_le_mul_of_nonneg_right (hpt x) (by positivity)
      _ = regRadialWeight x₀ (q - 1) ε x * |u x| ^ (q - 1) * ‖fderiv ℝ u x‖ := by ring
  have hreal_ineq : I ≤ (q / ((finrank ℝ E : ℝ) - q)) ^ q * G := by
    rcases eq_or_lt_of_le hq1 with hq_eq1 | hq_gt1
    · have h1 : ((finrank ℝ E : ℝ) - q) * I ≤ q * G := by
        calc ((finrank ℝ E : ℝ) - q) * I
            ≤ q * ∫ x, (regRadialWeight x₀ 1 ε x * |u x|) ^ (q - 1) * ‖fderiv ℝ u x‖ ∂mu :=
              hbase.trans (mul_le_mul_of_nonneg_left hrhs_le hq0.le)
          _ = q * G := by
              rw [← hq_eq1]; simp [G, ← hq_eq1]
      rw [← hq_eq1, Real.rpow_one]; rw [← hq_eq1] at h1 hnq
      rw [div_mul_eq_mul_div, le_div_iff₀ hnq]; linarith
    · set r := q / (q - 1)
      have hconj : r.HolderConjugate q := by
        rw [Real.holderConjugate_iff]; refine ⟨?_, ?_⟩
        · dsimp [r]; rw [lt_div_iff₀ (by linarith)]; linarith
        · dsimp [r]; field_simp; ring
      let f1 : E → ℝ := fun x ↦ (regRadialWeight x₀ 1 ε x * |u x|) ^ (q - 1)
      let f2 : E → ℝ := fun x ↦ ‖fderiv ℝ u x‖
      have hf1_r : (fun x ↦ f1 x ^ r) = fun x ↦ regRadialWeight x₀ q ε x * |u x| ^ q := by
        ext x; dsimp only [f1, r]
        have hw1_pos : 0 ≤ regRadialWeight x₀ 1 ε x := by rw [regRadialWeight_apply]; positivity
        rw [← Real.rpow_mul (mul_nonneg hw1_pos (abs_nonneg _)),
          mul_div_cancel₀ _ (by linarith), Real.mul_rpow hw1_pos (abs_nonneg _)]
        congr 1; simp only [regRadialWeight_apply]
        rw [← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hmem1 : MemLp f1 (ENNReal.ofReal r) mu := by
        have hr0 : 0 < r := hconj.pos
        refine (integrable_norm_rpow_iff ?_ (ENNReal.ofReal_ne_zero_iff.2 hr0)
          ENNReal.ofReal_ne_top).1 ?_
        · exact ((hw_cont.mul hu.continuous.abs).rpow_const
            fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
        · rw [ENNReal.toReal_ofReal hr0.le]
          refine hint_lhs.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have hf1_pos : 0 ≤ f1 x := by dsimp only [f1]; rw [regRadialWeight_apply]; positivity
          rw [Real.norm_of_nonneg hf1_pos, ← congrFun hf1_r x]
      have hmem2 : MemLp f2 (ENNReal.ofReal q) mu := by
        refine (integrable_norm_rpow_iff hmeas_du.norm (ENNReal.ofReal_ne_zero_iff.2 hq0)
          ENNReal.ofReal_ne_top).1 ?_
        rw [ENNReal.toReal_ofReal hq0.le]
        refine hint_du.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [f2]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun x ↦ by dsimp only [f1]; rw [regRadialWeight_apply]; positivity)
        (Eventually.of_forall fun x ↦ norm_nonneg _) hmem1 hmem2
      rw [hf1_r] at hholder
      have h1r : 1 / r = (q - 1) / q := by dsimp [r]; field_simp
      rw [h1r] at hholder
      have hcomb : ((finrank ℝ E : ℝ) - q) * I ≤ q * (I ^ ((q - 1) / q) * G ^ (1 / q)) :=
        hbase.trans ((mul_le_mul_of_nonneg_left hrhs_le hq0.le).trans
          (mul_le_mul_of_nonneg_left hholder hq0.le))
      rcases eq_or_lt_of_le hI0 with hI_zero | hI_pos
      · rw [← hI_zero]; positivity
      · have hcancel : I / I ^ ((q - 1) / q) = I ^ (1 / q) := by
          have hexp_ne : 1 - (q - 1) / q ≠ 0 := by
            have : 1 - (q - 1) / q = 1 / q := by field_simp; ring
            rw [this]; positivity
          rw [← Real.rpow_one_sub' hI_pos.le hexp_ne]; congr 1; field_simp; ring
        have hstep1 : I ^ (1 / q) ≤ (q / ((finrank ℝ E : ℝ) - q)) * G ^ (1 / q) := by
          rw [← hcancel, div_le_iff₀ (by positivity)]
          calc I ≤ (q / ((finrank ℝ E : ℝ) - q)) * (I ^ ((q - 1) / q) * G ^ (1 / q)) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hnq]; linarith
            _ = (q / ((finrank ℝ E : ℝ) - q)) * G ^ (1 / q) * I ^ ((q - 1) / q) := by ring
        have hstep2 := Real.rpow_le_rpow (by positivity) hstep1 hq0.le
        rwa [← Real.rpow_mul hI0, one_div_mul_cancel hq0.ne', Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hG0,
          one_div_mul_cancel hq0.ne', Real.rpow_one] at hstep2
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp hmeas_lhs ?_
  have hlhs_lint : ∫⁻ x, ‖regRadialWeight x₀ 1 ε x * u x‖ₑ ^ q ∂mu = ENNReal.ofReal I := by
    rw [hI_def, ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall fun x ↦ by dsimp only; rw [regRadialWeight_apply]; positivity)]
    refine lintegral_congr fun x ↦ ?_
    have hw1_pos : 0 ≤ regRadialWeight x₀ 1 ε x := by rw [regRadialWeight_apply]; positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hw1_pos,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw1_pos (abs_nonneg _)) hq0.le]
    congr 1; rw [Real.mul_rpow hw1_pos (abs_nonneg _)]; congr 1; simp only [regRadialWeight_apply]
    rw [← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hrhs_lint : ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ q ∂mu = ENNReal.ofReal G := by
    rw [hG_def, ofReal_integral_eq_lintegral_ofReal hint_du
      (Eventually.of_forall fun x ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [hlhs_lint, hrhs_lint, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal_ineq

/-- **Singular Hardy inequality for compactly supported `C¹` functions.** For `1 ≤ p < ∞`,
`p.toReal < finrank ℝ E`, and `u ∈ C_c¹(E)`,
`‖x ↦ u x / ‖x - x₀‖‖_{Lᵖ(μ)} ≤ (p / (finrank ℝ E - p)) * ‖Du‖_{Lᵖ(μ)}`. -/
theorem eLpNorm_div_norm_sub_le (x₀ : E) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hpn : p.toReal < finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) :
    eLpNorm (fun x ↦ u x / ‖x - x₀‖) p mu ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) *
        eLpNorm (fderiv ℝ u) p mu := by
  have hnpos : 0 < finrank ℝ E := by
    have hp1' : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
    exact_mod_cast (zero_lt_one.trans_le hp1').trans hpn
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hnull : ∀ᵐ x ∂mu, x ≠ x₀ := by
    rw [ae_iff]; simp [measure_singleton]
  let εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεpos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let f : ℕ → E → ℝ≥0∞ := fun k x ↦ ‖regRadialWeight x₀ 1 (εseq k) x * u x‖ₑ
  let g : E → ℝ≥0∞ := fun x ↦ ‖u x / ‖x - x₀‖‖ₑ
  have hf_meas (k : ℕ) : AEMeasurable (f k) mu :=
    ((contDiff_regRadialWeight (hεpos k).ne').continuous.mul hu.continuous).eNorm.aemeasurable
  have hlim : ∀ᵐ x ∂mu, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
    filter_upwards [hnull] with x hx
    have hpos : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
    have h1 : Tendsto (fun k ↦ (‖x - x₀‖ ^ 2 + εseq k ^ 2) ^ (-1 / 2 : ℝ) * u x) atTop
        (𝓝 (((‖x - x₀‖ ^ 2 + 0 ^ 2) ^ (-1 / 2 : ℝ)) * u x)) :=
      ((tendsto_const_nhds.add (hεlim.pow 2)).rpow_const
        (Or.inl (by positivity))).mul tendsto_const_nhds
    have hval : (‖x - x₀‖ ^ 2 + 0 ^ 2) ^ (-1 / 2 : ℝ) * u x = u x / ‖x - x₀‖ := by
      rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_two ‖x - x₀‖, ← Real.rpow_mul hpos.le]
      have hexp : (2 : ℝ) * (-1 / 2) = -1 := by ring
      rw [hexp, Real.rpow_neg_one, inv_mul_eq_div]
    rw [hval] at h1; exact (continuous_eNorm.tendsto _).comp h1
  have hle_seq (k : ℕ) : eLpNorm (f k) p mu ≤
      ENNReal.ofReal (p.toReal / ((finrank ℝ E : ℝ) - p.toReal)) *
        eLpNorm (fderiv ℝ u) p mu := by
    have hmeas_k : AEStronglyMeasurable (fun x ↦ regRadialWeight x₀ 1 (εseq k) x * u x) mu :=
      ((contDiff_regRadialWeight (hεpos k).ne').continuous.mul
        hu.continuous).aestronglyMeasurable
    rw [eLpNorm_eNorm _ hmeas_k]
    exact eLpNorm_regRadialWeight_mul_le x₀ hp1 hp hpn (hεpos k) hu huc
  have hfatou := eLpNorm_ennreal_le_of_ae_tendsto hf_meas hlim (Frequently.of_forall hle_seq)
  have hmeas_g : AEStronglyMeasurable (fun x ↦ u x / ‖x - x₀‖) mu :=
    (hu.continuous.aestronglyMeasurable.mul
      ((measurable_id.sub measurable_const).norm.inv).aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv (u x) ‖x - x₀‖).symm)
  rwa [eLpNorm_eNorm _ hmeas_g] at hfatou

end SmoothHardy

end TauCeti

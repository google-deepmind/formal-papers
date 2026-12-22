module

public import PaperLib.Analysis.Sobolev.Hardy.Operator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.Hardy.Hilbert
import PaperLib.Analysis.Sobolev.Hardy.Radial
import PaperLib.Analysis.Sobolev.HardySharpness.NonAttainment
import PaperLib.Analysis.Sobolev.HardySharpness.Scaling
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Classical and Vázquez–Zuazua Improved Hardy Inequalities on `W^{1,2}_0(Ω)`

This module develops the classical `L²` Hardy inequality, the Vázquez–Zuazua subcritical
improved Hardy inequality, and the bounded Coulomb multiplication operator with its KLMN
relative form bound on `TauCeti.W1p0 volume Ω 2` over any finite-dimensional real inner
product space `E` of dimension `3 ≤ Module.finrank ℝ E`:

1. **Best Hardy constant**: `MeasureTheory.hardyConstant d = ((d : ℝ) - 2) ^ 2 / 4`, with
   unfolding, nonnegativity, and positivity for `3 ≤ d`.
2. **Classical `L²` Hardy inequality**: integrability of `(u x) ^ 2 / ‖x - a‖ ^ 2` on `Ω` and
   `hardyConstant (Module.finrank ℝ E) * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ 2 ≤`
   `∫ x in Ω, ‖∇u x‖ ^ 2`.
3. **Vázquez–Zuazua subcritical improved Hardy inequality**: for every `0 ≤ m` and `γ ∈ (0, 2)`,
   an explicit space-independent constant `MeasureTheory.improvedHardyConst m γ > 0` satisfying
   `m * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ γ ≤`
   `((∫ x in Ω, ‖∇u x‖ ^ 2) - hardyConstant d * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ 2) +`
   `improvedHardyConst m γ * ∫ x in Ω, (u x) ^ 2`.
4. **Bounded Coulomb multiplication operator & KLMN bound**: `MeasureTheory.inverseRadiusMulL`
   mapping `TauCeti.W1p0 volume Ω 2` continuously into `L²(Ω)` with quadratic bound
   `(hardyConstant d)⁻¹ * ‖∇u‖ ^ 2`, symmetry against `TauCeti.W1p0.valueL`, and relative form
   bound `|k * ⟪inverseRadiusMulL hd Ω a u, valueL u⟫_ℝ| ≤ θ * ‖∇u‖ ^ 2 + C * ‖valueL u‖ ^ 2`.
5. **Non-vacuity and sharpness witnesses**: an active three-dimensional witness on
   `EuclideanSpace ℝ (Fin 3)` and two-dimensional non-integrability on `Metric.ball 0 1`
   demonstrating sharpness of the threshold `3 ≤ Module.finrank ℝ E`.

## Main declarations

* `MeasureTheory.hardyConstant`, `MeasureTheory.hardyConstant_def`,
  `MeasureTheory.hardyConstant_apply`, `MeasureTheory.hardyConstant_nonneg`,
  `MeasureTheory.hardyConstant_pos`.
* `MeasureTheory.integrable_sq_div_norm_sub_sq_w1p0`, `MeasureTheory.hardy_ineq_w1p0`.
* `MeasureTheory.improvedHardyConst`, `MeasureTheory.improvedHardyConst_def`,
  `MeasureTheory.improvedHardyConst_apply`, `MeasureTheory.improvedHardyConst_pos`,
  `MeasureTheory.integrable_sq_div_rpow_norm_sub_w1p0`,
  `MeasureTheory.improved_hardy_ineq_w1p0`, `MeasureTheory.exists_improved_hardy_w1p0`.
* `MeasureTheory.inverseRadiusMulL`, `MeasureTheory.inverseRadiusMulL_def`,
  `MeasureTheory.coeFn_inverseRadiusMulL`, `MeasureTheory.norm_inverseRadiusMulL_sq_le`,
  `MeasureTheory.inner_inverseRadiusMulL_symm`, `MeasureTheory.inner_smul_inverseRadiusMulL_le`.
* `MeasureTheory.exists_w1p0_fin_three_improved_hardy_witness`,
  `MeasureTheory.not_integrableOn_inv_norm_sq_ball_fin_two`,
  `MeasureTheory.exists_w1p0_fin_two_not_integrable_sq_div_norm_sq`.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section Constants

/-- Best `L²` Hardy constant `((d : ℝ) - 2) ^ 2 / 4` in dimension `d`. -/
def hardyConstant (d : ℕ) : ℝ := ((d : ℝ) - 2) ^ 2 / 4

/-- Unfolding identity for `MeasureTheory.hardyConstant`. -/
theorem hardyConstant_def : hardyConstant = fun d : ℕ ↦ ((d : ℝ) - 2) ^ 2 / 4 := by rfl

/-- Evaluation formula for `MeasureTheory.hardyConstant`. -/
@[simp, grind =] theorem hardyConstant_apply (d : ℕ) :
    hardyConstant d = ((d : ℝ) - 2) ^ 2 / 4 := by rfl

/-- The Hardy constant `hardyConstant d` is always nonnegative. -/
theorem hardyConstant_nonneg (d : ℕ) : 0 ≤ hardyConstant d := by
  rw [hardyConstant_apply]; positivity

/-- In dimension `3 ≤ d`, the Hardy constant `hardyConstant d` is strictly positive. -/
theorem hardyConstant_pos {d : ℕ} (hd : 3 ≤ d) : 0 < hardyConstant d := by
  rw [hardyConstant_apply]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  positivity

/-- Explicit dimension-independent constant for the Vázquez–Zuazua subcritical improved Hardy
inequality with weight exponent `γ ∈ (0, 2)` and coupling constant `m ≥ 0`. -/
noncomputable def improvedHardyConst (m γ : ℝ) : ℝ :=
  let k := Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊
  (2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ (2 ^ (k + 1)) + m

/-- Unfolding identity for `MeasureTheory.improvedHardyConst`. -/
theorem improvedHardyConst_def :
    improvedHardyConst = fun m γ : ℝ ↦
      (2 : ℝ) ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ * 2 ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ + 2)) *
        (m + 1) ^ (2 ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ + 1)) + m := by rfl

/-- Evaluation formula for `MeasureTheory.improvedHardyConst`. -/
@[simp, grind =] theorem improvedHardyConst_apply (m γ : ℝ) :
    improvedHardyConst m γ =
      (2 : ℝ) ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ * 2 ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ + 2)) *
        (m + 1) ^ (2 ^ (Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊ + 1)) + m := by rfl

/-- Positivity of `MeasureTheory.improvedHardyConst m γ` for `0 ≤ m` and `γ ∈ Set.Ioo 0 2`. -/
theorem improvedHardyConst_pos {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2) :
    0 < improvedHardyConst m γ := by
  rw [improvedHardyConst_apply]
  have hlt : 0 < 2 - γ := sub_pos.2 hγ.2
  have hm1 : 0 < m + 1 := by linarith
  positivity

end Constants

section HardyAndImproved

private theorem two_lt_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hd : 3 ≤ Module.finrank ℝ E) :
    (2 : ℝ≥0∞).toReal < Module.finrank ℝ E := by
  rw [ENNReal.toReal_ofNat]; exact_mod_cast hd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `3 ≤ Module.finrank ℝ E` and `u ∈ W^{1,2}_0(Ω)`, the singular Hardy density
`x ↦ (u x) ^ 2 / ‖x - a‖ ^ 2` is integrable on `Ω`. -/
theorem integrable_sq_div_norm_sub_sq_w1p0 (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2)
      (volume.restrict (Ω : Set E)) := by
  have hu_mem : (u : TauCeti.W1p volume Ω 2) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property
  have hmem := TauCeti.W1p.memLp_value_div_norm_sub a ENNReal.ofNat_ne_top
    (two_lt_finrank hd) hu_mem
  exact hmem.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp only [div_pow])

/-- **Classical `L²` Hardy inequality on `W^{1,2}_0(Ω)`.** For `3 ≤ Module.finrank ℝ E`, every
`u ∈ W^{1,2}_0(Ω)` and every pole `a : E` satisfy
`hardyConstant (Module.finrank ℝ E) * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ 2 ≤ ∫ x in Ω, ‖∇u x‖ ^ 2`.
-/
theorem hardy_ineq_w1p0 (hd : 3 ≤ Module.finrank ℝ E) (Ω : TopologicalSpace.Opens E)
    (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    hardyConstant (Module.finrank ℝ E) *
        ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2 ≤
      ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  have hu_mem : (u : TauCeti.W1p volume Ω 2) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property
  have hrem := TauCeti.W1p.integral_norm_gradient_sq_sub_eq_remainder a hd hu_mem
  have hrem_nn : 0 ≤ ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x +
      (((Module.finrank ℝ E : ℝ) - 2) / 2 *
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x / ‖x - a‖ ^ 2)) • (x - a)‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← hrem] at hrem_nn
  have hconst :
      hardyConstant (Module.finrank ℝ E) = (((Module.finrank ℝ E : ℝ) - 2) / 2) ^ 2 := by
    rw [hardyConstant_apply]; ring
  have hint_eq :
      (∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2) =
        ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x / ‖x - a‖) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ (div_pow _ _ 2).symm)
  rw [hconst, hint_eq]
  linarith

private theorem regRemainder_le_sub_hardy (hd : 3 ≤ Module.finrank ℝ E)
    {Ω : TopologicalSpace.Opens E} (a : E) {δ : ℝ} (hδ : 0 < δ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
        (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
          TauCeti.regRadialField a 2 δ x‖ ^ 2 ≤
      (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 * (φ : E → ℝ) x ^ 2 := by
  have hid := TauCeti.reg_hilbert_remainder_testFunction (mu := volume) a hδ φ
  have hd3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hcoeff_nn :
      0 ≤ (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) / 2 * δ ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hint_nn : 0 ≤ ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  have hconst :
      hardyConstant (Module.finrank ℝ E) = (((Module.finrank ℝ E : ℝ) - 2) / 2) ^ 2 := by
    rw [hardyConstant_apply]; ring
  rw [hid, hconst]
  nlinarith

private theorem regRadialWeight_subcritical_testFunction_le (hd : 3 ≤ Module.finrank ℝ E)
    {Ω : TopologicalSpace.Opens E} (a : E) {δ γ η : ℝ} (hδ : 0 < δ) (hγ0 : 0 < γ)
    (hη : 0 < η) (φ : 𝓓(Ω, ℝ)) :
    (2 - γ) * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
      η * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
          (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
            TauCeti.regRadialField a 2 δ x‖ ^ 2) +
        η⁻¹ * ∫ x in (Ω : Set E),
          TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2 := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := (d - 2) / 2
  set Z := TauCeti.regRadialField a γ δ
  set Z₂ := TauCeti.regRadialField a 2 δ
  set G : E → E := fun x ↦ ∇ (φ : E → ℝ) x + (α * (φ : E → ℝ) x) • Z₂ x
  have hd3 : (3 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd
  have hZ : ContDiff ℝ (⊤ : ℕ∞) Z := TauCeti.contDiff_regRadialField hδ.ne'
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le (by simp)
  have hZ₂ : ContDiff ℝ (⊤ : ℕ∞) Z₂ := TauCeti.contDiff_regRadialField hδ.ne'
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : E → ℝ) := φ.contDiff
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := hφ.of_le (by simp)
  have hgrad_cont : Continuous (∇ (φ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ1.continuous_fderiv one_ne_zero)
  have hgrad_supp : Function.support (∇ (φ : E → ℝ)) ⊆ (Ω : Set E) :=
    TauCeti.support_gradient_testFunction_subset φ
  have hφ2c : HasCompactSupport (fun x ↦ (φ : E → ℝ) x ^ 2) :=
    φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  let W : E → E := fun x ↦ ((φ : E → ℝ) x ^ 2) • Z x
  have hW : ContDiff ℝ 1 W := (hφ1.pow 2).smul hZ1
  have hWc : HasCompactSupport W := hφ2c.smul_right
  have hzero := TauCeti.integral_trace_fderiv_eq_zero (mu := volume) hW hWc
  have hleib (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
        (φ : E → ℝ) x ^ 2 * LinearMap.trace ℝ E (fderiv ℝ Z x : E →ₗ[ℝ] E) +
          2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, Z x⟫_ℝ := by
    have hdφ2 : HasFDerivAt (fun y ↦ (φ : E → ℝ) y ^ 2)
        ((2 * (φ : E → ℝ) x) • fderiv ℝ (φ : E → ℝ) x) x := by
      refine (hφ1.differentiable one_ne_zero x |>.hasFDerivAt.pow 2).congr_fderiv ?_
      ext v
      simp only [smul_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul]
    rw [show W = fun y ↦ ((φ : E → ℝ) y ^ 2) • Z y from rfl,
      TauCeti.trace_fderiv_smul hdφ2.differentiableAt (hZ1.differentiable one_ne_zero x),
      hdφ2.fderiv]
    simp only [smul_apply, smul_eq_mul, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
  have hpt (x : E) :
      (2 - γ) * (TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2) ≤
        LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) + η * ‖G x‖ ^ 2 +
          η⁻¹ *
            (TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2) := by
    have hs : 0 < ‖x - a‖ ^ 2 + δ ^ 2 := by positivity
    have hgrad_split : ∇ (φ : E → ℝ) x = G x - (α * (φ : E → ℝ) x) • Z₂ x := by
      simp [G]
    have hZ₂_weight : TauCeti.regRadialWeight a 2 δ x = (‖x - a‖ ^ 2 + δ ^ 2)⁻¹ := by
      rw [TauCeti.regRadialWeight_apply, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hpow_split :
        TauCeti.regRadialWeight a γ δ x * (‖x - a‖ ^ 2 + δ ^ 2)⁻¹ =
          (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) := by
      rw [TauCeti.regRadialWeight_apply, ← Real.rpow_neg_one, ← Real.rpow_add hs]
      rfl
    have hip_Z₂ : ⟪Z₂ x, Z x⟫_ℝ =
        TauCeti.regRadialWeight a γ δ x * (‖x - a‖ ^ 2 + δ ^ 2)⁻¹ * ‖x - a‖ ^ 2 := by
      dsimp only [Z, Z₂]
      rw [TauCeti.regRadialField_apply, TauCeti.regRadialField_apply, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hZ₂_weight]
      ring
    have hrpow_main :
        TauCeti.regRadialWeight a γ δ x * (‖x - a‖ ^ 2 + δ ^ 2)⁻¹ * (‖x - a‖ ^ 2 + δ ^ 2) =
          TauCeti.regRadialWeight a γ δ x := by
      rw [mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
    have htr_id :
        LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
          (2 - γ) * (TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2) +
            ((d - 2 + γ) * δ ^ 2 * (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1)) * (φ : E → ℝ) x ^ 2 +
            2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ := by
      rw [hleib x, TauCeti.trace_fderiv_regRadialField a γ hδ.ne' x, hgrad_split, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, hip_Z₂, hpow_split]
      have h1 : (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) * ‖x - a‖ ^ 2 =
          TauCeti.regRadialWeight a γ δ x - δ ^ 2 * (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) := by
        calc (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) * ‖x - a‖ ^ 2
            = (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) * ((‖x - a‖ ^ 2 + δ ^ 2) - δ ^ 2) := by
              ring
          _ = (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) * (‖x - a‖ ^ 2 + δ ^ 2) -
                δ ^ 2 * (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) := by ring
          _ = TauCeti.regRadialWeight a γ δ x - δ ^ 2 * (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1) := by
              rw [← hpow_split, hrpow_main]
      have hd_def : (Module.finrank ℝ E : ℝ) = d := rfl
      have hα_def : α = (d - 2) / 2 := rfl
      rw [hd_def, hα_def, h1]
      ring
    have hd2g : 0 ≤ d - 2 + γ := by linarith
    have hrem_nn : 0 ≤ ((d - 2 + γ) * δ ^ 2 * (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2 - 1)) *
        (φ : E → ℝ) x ^ 2 := by positivity
    have hZ_norm : ‖Z x‖ ≤ TauCeti.regRadialWeight a (γ - 1) δ x := by
      dsimp only [Z]
      rw [TauCeti.regRadialField_apply, norm_smul, Real.norm_of_nonneg (by
        rw [TauCeti.regRadialWeight_apply]; positivity)]
      rw [TauCeti.regRadialWeight_apply, TauCeti.regRadialWeight_apply]
      have hnorm_le : ‖x - a‖ ≤ (‖x - a‖ ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x - a))]
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      calc (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2) * ‖x - a‖
          ≤ (‖x - a‖ ^ 2 + δ ^ 2) ^ (-γ / 2) * (‖x - a‖ ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = (‖x - a‖ ^ 2 + δ ^ 2) ^ (-(γ - 1) / 2) := by
            rw [← Real.rpow_add hs]; congr 1; ring
    have hsq_weight : TauCeti.regRadialWeight a (γ - 1) δ x ^ 2 =
        TauCeti.regRadialWeight a (2 * γ - 2) δ x := by
      simp only [TauCeti.regRadialWeight_apply]
      rw [← Real.rpow_two, ← Real.rpow_mul hs.le]; congr 1; ring
    have hcs : -(2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ) ≤
        2 * ‖G x‖ * (TauCeti.regRadialWeight a (γ - 1) δ x * |(φ : E → ℝ) x|) := by
      have h1 : -(2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ) ≤ |2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ| :=
        neg_le_abs _
      have h2 : |⟪G x, Z x⟫_ℝ| ≤ ‖G x‖ * ‖Z x‖ := abs_real_inner_le_norm _ _
      have h3 : |(φ : E → ℝ) x| * ‖Z x‖ ≤
          TauCeti.regRadialWeight a (γ - 1) δ x * |(φ : E → ℝ) x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hZ_norm (abs_nonneg _)
      calc -(2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ)
          ≤ |2 * (φ : E → ℝ) x * ⟪G x, Z x⟫_ℝ| := h1
        _ = 2 * |(φ : E → ℝ) x| * |⟪G x, Z x⟫_ℝ| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |(φ : E → ℝ) x| * (‖G x‖ * ‖Z x‖) := by gcongr
        _ = 2 * ‖G x‖ * (|(φ : E → ℝ) x| * ‖Z x‖) := by ring
        _ ≤ 2 * ‖G x‖ * (TauCeti.regRadialWeight a (γ - 1) δ x * |(φ : E → ℝ) x|) := by gcongr
    have hyoung : 2 * ‖G x‖ * (TauCeti.regRadialWeight a (γ - 1) δ x * |(φ : E → ℝ) x|) ≤
        η * ‖G x‖ ^ 2 +
          η⁻¹ * (TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2) := by
      set B := TauCeti.regRadialWeight a (γ - 1) δ x * |(φ : E → ℝ) x|
      have hB2 : B ^ 2 = TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2 := by
        dsimp only [B]; rw [mul_pow, hsq_weight, sq_abs]
      rw [← hB2]
      have hsq : 0 ≤ (η * ‖G x‖ - B) ^ 2 := sq_nonneg _
      have hmul : η * (η⁻¹ * B ^ 2) = B ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
      have hmain : 2 * ‖G x‖ * B ≤ η * ‖G x‖ ^ 2 + η⁻¹ * B ^ 2 := by
        have h' : η * (2 * ‖G x‖ * B) ≤ η * (η * ‖G x‖ ^ 2 + η⁻¹ * B ^ 2) := by
          nlinarith [hsq, hmul]
        exact le_of_mul_le_mul_left h' hη
      linarith
    linarith
  have htr_c : Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E)) := by
    simpa [Function.comp_def] using
      (TauCeti.traceCLM ℝ E).continuous.comp (hW.continuous_fderiv one_ne_zero)
  have hint_W : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E)) volume :=
    htr_c.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (hWc.fderiv ℝ) fun x hx ↦ by
        by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))
  have hG_c : Continuous G :=
    hgrad_cont.add ((continuous_const.mul hφ.continuous).smul hZ₂.continuous)
  have hG_supp : HasCompactSupport (fun x ↦ ‖G x‖ ^ 2) :=
    .of_support_subset_isCompact (φ.hasCompactSupport.union (φ.hasCompactSupport.fderiv ℝ))
      fun x hx ↦ by
        by_contra hnx
        have h1 : x ∉ tsupport (φ : E → ℝ) := fun hm ↦ hnx (Or.inl hm)
        have h2 : x ∉ tsupport (fderiv ℝ (φ : E → ℝ)) := fun hm ↦ hnx (Or.inr hm)
        have hv : (φ : E → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport h1
        have hg : ∇ (φ : E → ℝ) x = 0 := by
          rw [_root_.gradient, image_eq_zero_of_notMem_tsupport h2, map_zero]
        exact hx (by simp [G, hv, hg])
  have hint_G : Integrable (fun x ↦ ‖G x‖ ^ 2) volume :=
    (hG_c.norm.pow 2).integrable_of_hasCompactSupport hG_supp
  have hint_w (θ : ℝ) :
      Integrable (fun x ↦ TauCeti.regRadialWeight a θ δ x * (φ : E → ℝ) x ^ 2) volume :=
    ((TauCeti.contDiff_regRadialWeight hδ.ne').continuous.mul
      (hφ.continuous.pow 2)).integrable_of_hasCompactSupport hφ2c.mul_left
  have hmono :
      (2 - γ) * ∫ x, TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
        η * (∫ x, ‖G x‖ ^ 2) +
          η⁻¹ * ∫ x, TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2 := by
    calc (2 - γ) * ∫ x, TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2
        = ∫ x, (2 - γ) * (TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ x, ((LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) + η * ‖G x‖ ^ 2) +
            η⁻¹ * (TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2)) :=
          integral_mono ((hint_w γ).const_mul (2 - γ))
            ((hint_W.add (hint_G.const_mul η)).add ((hint_w (2 * γ - 2)).const_mul η⁻¹)) hpt
      _ = (∫ x, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) + η * ‖G x‖ ^ 2) +
            ∫ x, η⁻¹ * (TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2) :=
          integral_add (hint_W.add (hint_G.const_mul η)) ((hint_w (2 * γ - 2)).const_mul η⁻¹)
      _ = ((0 + η * ∫ x, ‖G x‖ ^ 2) +
            η⁻¹ * ∫ x, TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2) := by
          rw [integral_add hint_W (hint_G.const_mul η), hzero, integral_const_mul,
            integral_const_mul]
      _ = η * (∫ x, ‖G x‖ ^ 2) +
            η⁻¹ * ∫ x, TauCeti.regRadialWeight a (2 * γ - 2) δ x * (φ : E → ℝ) x ^ 2 := by
          rw [zero_add]
  have hset_eq {f : E → ℝ} (hvan : ∀ x ∉ (Ω : Set E), f x = 0) :
      ∫ x in (Ω : Set E), f x = ∫ x, f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hvan
  rw [hset_eq fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)],
      hset_eq fun x hx ↦ by
        have h1 : (φ : E → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
        have h2 : ∇ (φ : E → ℝ) x = 0 := Function.notMem_support.1 fun hm ↦ hx (hgrad_supp hm)
        simp [h1, h2],
      hset_eq fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]]
  exact hmono

private theorem regRadialWeight_dyadic_testFunction_le (hd : 3 ≤ Module.finrank ℝ E)
    {Ω : TopologicalSpace.Opens E} (a : E) {δ : ℝ} (hδ : 0 < δ) (φ : 𝓓(Ω, ℝ)) :
    ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∫ x in (Ω : Set E), TauCeti.regRadialWeight a (2 - (2⁻¹ : ℝ) ^ k) δ x * (φ : E → ℝ) x ^ 2 ≤
        ε * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
            (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
              TauCeti.regRadialField a 2 δ x‖ ^ 2) +
          ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * ε⁻¹ ^ (2 ^ (k + 1) - 1)) *
            ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro ε hε
    have hstep := regRadialWeight_subcritical_testFunction_le hd a hδ
      (γ := 1) (η := ε) (by norm_num) hε φ
    have h0_eq :
        (∫ x in (Ω : Set E),
          TauCeti.regRadialWeight a (2 * 1 - 2) δ x * (φ : E → ℝ) x ^ 2) =
          ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [TauCeti.regRadialWeight_apply, show -(2 * (1 : ℝ) - 2) / 2 = 0 by norm_num,
        Real.rpow_zero, one_mul]
    rw [h0_eq] at hstep
    have h20 : (2 - (2⁻¹ : ℝ) ^ 0 : ℝ) = 1 := by norm_num
    have h21 : (2 - 1 : ℝ) = 1 := by norm_num
    have hpow0 : (2 : ℝ) ^ (0 * 2 ^ (0 + 2)) * ε⁻¹ ^ (2 ^ (0 + 1) - 1) = ε⁻¹ := by norm_num
    rw [h20, hpow0]
    rw [h21, one_mul] at hstep
    exact hstep
  | succ k ih =>
    intro ε hε
    set γk1 : ℝ := 2 - (2⁻¹ : ℝ) ^ (k + 1)
    set γk : ℝ := 2 - (2⁻¹ : ℝ) ^ k
    have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    have hpow_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hγ0 : 0 < γk1 := by dsimp [γk1]; linarith
    set η : ℝ := ε / (2 : ℝ) ^ (k + 2)
    have hη : 0 < η := by positivity
    have hstep := regRadialWeight_subcritical_testFunction_le hd a hδ hγ0 hη φ
    have h2sub : 2 - γk1 = ((2 : ℝ) ^ (k + 1))⁻¹ := by
      dsimp [γk1]; rw [inv_pow]; ring
    have h2mul : 2 * γk1 - 2 = γk := by
      dsimp [γk1, γk]; rw [pow_succ]; ring
    rw [h2sub, h2mul] at hstep
    have hstep_mul :=
      mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hstep_mul
    set ε' : ℝ := ε ^ 2 / (2 : ℝ) ^ (2 * k + 4)
    have hε' : 0 < ε' := by positivity
    have hik := ih hε'
    have hcoeff1 : (2 : ℝ) ^ (k + 1) * η = ε / 2 := by
      dsimp [η]
      rw [show (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 by rw [← pow_succ]]
      field_simp
    have hcoeff2 : (2 : ℝ) ^ (k + 1) * η⁻¹ = (2 : ℝ) ^ (2 * k + 3) * ε⁻¹ := by
      dsimp [η]; rw [inv_div, div_eq_mul_inv, ← mul_assoc, ← pow_add]
      congr 2; omega
    have hih_mul := mul_le_mul_of_nonneg_left hik
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 3) * ε⁻¹)
    have hD_comb : (2 : ℝ) ^ (2 * k + 3) * ε⁻¹ * ε' = ε / 2 := by
      dsimp [ε']
      rw [show (2 : ℝ) ^ (2 * k + 4) = (2 : ℝ) ^ (2 * k + 3) * 2 by rw [← pow_succ]]
      field_simp
    have hL_nn : 0 ≤ ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hL_coeff :
        (2 : ℝ) ^ (2 * k + 3) * ε⁻¹ *
            ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (ε')⁻¹ ^ (2 ^ (k + 1) - 1)) ≤
          (2 : ℝ) ^ ((k + 1) * 2 ^ (k + 3)) * ε⁻¹ ^ (2 ^ (k + 2) - 1) := by
      have hε'inv : (ε')⁻¹ = (2 : ℝ) ^ (2 * k + 4) * (ε⁻¹) ^ 2 := by
        dsimp [ε']; rw [inv_div, div_eq_mul_inv, inv_pow, mul_comm]
      rw [hε'inv, mul_pow, ← pow_mul, ← pow_mul]
      have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hp3 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_succ, hp2]; ring
      have hexp_ε : 1 + 2 * (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
        rw [hp2]; omega
      have hexp_2 : (2 * k + 3) + k * 2 ^ (k + 2) + (2 * k + 4) * (2 ^ (k + 1) - 1) ≤
          (k + 1) * 2 ^ (k + 3) := by
        rw [hp2, hp3]
        zify [hp1]
        linarith
      calc (2 : ℝ) ^ (2 * k + 3) * ε⁻¹ *
              ((2 : ℝ) ^ (k * 2 ^ (k + 2)) *
                ((2 : ℝ) ^ ((2 * k + 4) * (2 ^ (k + 1) - 1)) * (ε⁻¹) ^ (2 * (2 ^ (k + 1) - 1))))
          = (2 : ℝ) ^ ((2 * k + 3) + k * 2 ^ (k + 2) + (2 * k + 4) * (2 ^ (k + 1) - 1)) *
              (ε⁻¹) ^ (1 + 2 * (2 ^ (k + 1) - 1)) := by
            simp only [pow_add, pow_one]; ring
        _ ≤ (2 : ℝ) ^ ((k + 1) * 2 ^ (k + 3)) * (ε⁻¹) ^ (2 ^ (k + 2) - 1) := by
            rw [hexp_ε]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hexp_2) (by positivity)
    calc ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γk1 δ x * (φ : E → ℝ) x ^ 2
        ≤ (2 : ℝ) ^ (k + 1) * (η * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
              (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                TauCeti.regRadialField a 2 δ x‖ ^ 2) +
            η⁻¹ * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γk δ x * (φ : E → ℝ) x ^ 2) :=
          hstep_mul
      _ = (ε / 2) * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
              (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                TauCeti.regRadialField a 2 δ x‖ ^ 2) +
            ((2 : ℝ) ^ (2 * k + 3) * ε⁻¹) *
              ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γk δ x * (φ : E → ℝ) x ^ 2 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hcoeff1, hcoeff2]
      _ ≤ (ε / 2) * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
              (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                TauCeti.regRadialField a 2 δ x‖ ^ 2) +
            ((2 : ℝ) ^ (2 * k + 3) * ε⁻¹) *
              (ε' * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
                  (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                    TauCeti.regRadialField a 2 δ x‖ ^ 2) +
                ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (ε')⁻¹ ^ (2 ^ (k + 1) - 1)) *
                  ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2) := by
          gcongr
      _ = ε * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
              (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                TauCeti.regRadialField a 2 δ x‖ ^ 2) +
            ((2 : ℝ) ^ (2 * k + 3) * ε⁻¹ *
              ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (ε')⁻¹ ^ (2 ^ (k + 1) - 1))) *
                ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
          rw [mul_add, ← mul_assoc, hD_comb, ← mul_assoc]; ring
      _ ≤ ε * (∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x +
              (((Module.finrank ℝ E : ℝ) - 2) / 2 * (φ : E → ℝ) x) •
                TauCeti.regRadialField a 2 δ x‖ ^ 2) +
            ((2 : ℝ) ^ ((k + 1) * 2 ^ (k + 3)) * ε⁻¹ ^ (2 ^ (k + 2) - 1)) *
              ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
          gcongr

private theorem regRadialWeight_testFunction_le (hd : 3 ≤ Module.finrank ℝ E)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2) {Ω : TopologicalSpace.Opens E} (a : E)
    {δ : ℝ} (hδ : 0 < δ) (φ : 𝓓(Ω, ℝ)) :
    m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
      ((∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 * (φ : E → ℝ) x ^ 2) +
        improvedHardyConst m γ * ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
  set k := Nat.clog 2 ⌈(2 - γ)⁻¹⌉₊
  have h2γ : 0 < 2 - γ := sub_pos.2 hγ.2
  have hk_pow : (2 - γ)⁻¹ ≤ (2 : ℝ) ^ k := by
    have h1 : (2 - γ)⁻¹ ≤ (⌈(2 - γ)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 - γ)⁻¹⌉₊ : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
    exact h1.trans h2
  have hγ_le : γ ≤ 2 - (2⁻¹ : ℝ) ^ k := by
    have hinv : (2⁻¹ : ℝ) ^ k ≤ 2 - γ := by
      rw [inv_pow]
      exact (inv_le_of_inv_le₀ h2γ hk_pow)
    linarith
  have hpt (x : E) :
      TauCeti.regRadialWeight a γ δ x ≤
        TauCeti.regRadialWeight a (2 - (2⁻¹ : ℝ) ^ k) δ x + 1 := by
    simp only [TauCeti.regRadialWeight_apply]
    set t := ‖x - a‖ ^ 2 + δ ^ 2
    have ht : 0 < t := by positivity
    by_cases ht1 : t ≤ 1
    · have hexp : -(2 - (2⁻¹ : ℝ) ^ k) / 2 ≤ -γ / 2 := by linarith
      have h1 : t ^ (-γ / 2) ≤ t ^ (-(2 - (2⁻¹ : ℝ) ^ k) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 hexp
      linarith [Real.rpow_nonneg ht.le (-(2 - (2⁻¹ : ℝ) ^ k) / 2)]
    · have ht_ge : 1 ≤ t := (not_le.1 ht1).le
      have h1 : t ^ (-γ / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht_ge (by linarith [hγ.1])
      linarith [Real.rpow_nonneg ht.le (-(2 - (2⁻¹ : ℝ) ^ k) / 2)]
  have hint_fn (θ : ℝ) :
      Integrable (fun x ↦ TauCeti.regRadialWeight a θ δ x * (φ : E → ℝ) x ^ 2)
        (volume.restrict (Ω : Set E)) :=
    ((TauCeti.contDiff_regRadialWeight hδ.ne').continuous.mul
      (φ.continuous.pow 2)).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)).mul_left)
      |>.restrict
  have hint_φ2 : Integrable (fun x ↦ (φ : E → ℝ) x ^ 2) (volume.restrict (Ω : Set E)) :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)) |>.restrict
  have hle_int :
      ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
        (∫ x in (Ω : Set E),
          TauCeti.regRadialWeight a (2 - (2⁻¹ : ℝ) ^ k) δ x * (φ : E → ℝ) x ^ 2) +
          ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
    rw [← integral_add (hint_fn _) hint_φ2]
    refine integral_mono (hint_fn γ) ((hint_fn _).add hint_φ2) fun x ↦ ?_
    have := mul_le_mul_of_nonneg_right (hpt x) (sq_nonneg ((φ : E → ℝ) x))
    linarith
  have hm_le : m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
      (m + 1) * (∫ x in (Ω : Set E),
          TauCeti.regRadialWeight a (2 - (2⁻¹ : ℝ) ^ k) δ x * (φ : E → ℝ) x ^ 2) +
        m * ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
    have hnn2 : 0 ≤ ∫ x in (Ω : Set E),
        TauCeti.regRadialWeight a (2 - (2⁻¹ : ℝ) ^ k) δ x * (φ : E → ℝ) x ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (by rw [TauCeti.regRadialWeight_apply]; positivity)
        (sq_nonneg _)
    nlinarith
  have hm1_pos : (0 : ℝ) < m + 1 := by linarith
  have hdy := regRadialWeight_dyadic_testFunction_le hd a hδ φ k (ε := (m + 1)⁻¹)
    (inv_pos.2 hm1_pos)
  have hdy_mul := mul_le_mul_of_nonneg_left hdy hm1_pos.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hm1_pos.ne', one_mul, ← mul_assoc, inv_inv] at hdy_mul
  have hpow_comb : (m + 1) * ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ (2 ^ (k + 1) - 1)) + m =
      improvedHardyConst m γ := by
    have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [improvedHardyConst_apply]
    calc (m + 1) * ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ (2 ^ (k + 1) - 1)) + m
        = (2 : ℝ) ^ (k * 2 ^ (k + 2)) * ((m + 1) ^ (2 ^ (k + 1) - 1) * (m + 1)) + m := by ring
      _ = (2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ ((2 ^ (k + 1) - 1) + 1) + m := by
          rw [← pow_succ]
      _ = (2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ (2 ^ (k + 1)) + m := by
          rw [Nat.sub_add_cancel hp1]
  have hcomb :
      (m + 1) * ((2 : ℝ) ^ (k * 2 ^ (k + 2)) * (m + 1) ^ (2 ^ (k + 1) - 1)) *
          (∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2) +
        m * (∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2) =
        improvedHardyConst m γ * ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 := by
    rw [← add_mul, hpow_comb]
  have hrem := regRemainder_le_sub_hardy hd a hδ φ
  linarith

private theorem continuous_integral_sq_mul_bdd (Ω : TopologicalSpace.Opens E) {h : E → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ x, 0 ≤ h x ∧ h x ≤ M) :
    Continuous (fun v : Lp ℝ 2 (volume.restrict (Ω : Set E)) ↦
      ∫ x in (Ω : Set E), h x * v x ^ 2) := by
  have hsqrt_cont : Continuous (fun x ↦ √(h x)) := hh.sqrt
  let g : E → ℝ →L[ℝ] ℝ := fun x ↦ √(h x) • ContinuousLinearMap.id ℝ ℝ
  have hg : Continuous g := hsqrt_cont.smul continuous_const
  let G : BoundedContinuousFunction E (ℝ →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * √(max M 0)) fun x y ↦ by
      have hg_le (z : E) : ‖g z‖ ≤ √(max M 0) := by
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc √(h z) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ √(h z) * 1 :=
              mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _)
          _ ≤ √(max M 0) := by
              rw [mul_one]; exact Real.sqrt_le_sqrt ((hM z).2.trans (le_max_left _ _))
      calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm _ _
        _ ≤ √(max M 0) + √(max M 0) := add_le_add (hg_le x) (hg_le y)
        _ = 2 * √(max M 0) := by ring
  let T := G.mulLp (volume.restrict (Ω : Set E)) 2 ENNReal.ofNat_ne_top
  have heq (v : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
      (∫ x in (Ω : Set E), h x * v x ^ 2) = ‖T v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (T v)]
    refine integral_congr_ae ?_
    filter_upwards [G.coeFn_mulLp ENNReal.ofNat_ne_top v] with x hx
    dsimp [T] at hx ⊢
    rw [hx]
    change h x * v x ^ 2 = ‖√(h x) * v x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hM x).1]
  simp_rw [heq]
  exact T.continuous.norm.pow 2

private theorem w1p0_regRadial_transfer {m γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ)
    (Ω : TopologicalSpace.Opens E) (a : E) {δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ φ : 𝓓(Ω, ℝ),
      m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
        C₁ * ((∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2) -
          hardyConstant (Module.finrank ℝ E) *
            ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
              (φ : E → ℝ) x ^ 2) +
          C₂ * ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2)
    (u : TauCeti.W1p0 volume Ω 2) :
    m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x *
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 ≤
      C₁ * ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2) +
        C₂ * ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  have hq_cont : Continuous (fun x : E ↦ (‖x - a‖ ^ 2 + δ ^ 2) ^ 2) :=
    (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).pow 2
  have hq_ne (x : E) : (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 ≠ 0 := by dsimp; positivity
  have hc_lhs : Continuous (fun v : TauCeti.W1p volume Ω 2 ↦
      m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x *
        (TauCeti.W1p.value v x) ^ 2) := by
    have hbdd := continuous_integral_sq_mul_bdd Ω
      (TauCeti.contDiff_regRadialWeight (x₀ := a) (β := γ) hδ.ne').continuous
      (M := (δ ^ 2) ^ (-γ / 2)) fun x ↦ by
        rw [TauCeti.regRadialWeight_apply]
        refine ⟨by positivity, Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [sq_nonneg ‖x - a‖]) (by linarith)⟩
    exact continuous_const.mul (hbdd.comp
      (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous)
  have hc_grad : Continuous (fun v : TauCeti.W1p volume Ω 2 ↦
      ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient v x‖ ^ 2) := by
    have heq : (fun v : TauCeti.W1p volume Ω 2 ↦
        ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient v x‖ ^ 2) =
        fun v ↦ ‖TauCeti.W1p.gradient v‖ ^ 2 := by
      ext v; exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v
    rw [heq]
    exact (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.pow 2
  have hc_sing : Continuous (fun v : TauCeti.W1p volume Ω 2 ↦
      ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
        (TauCeti.W1p.value v x) ^ 2) := by
    have hf_cont : Continuous (fun x : E ↦ ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2) :=
      ((continuous_id.sub continuous_const).norm.pow 2).div hq_cont hq_ne
    have hbdd := continuous_integral_sq_mul_bdd Ω hf_cont (M := (δ ^ 2)⁻¹) fun x ↦
      ⟨by positivity, by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖x - a‖, sq_nonneg δ]⟩
    exact hbdd.comp (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous
  have hc_val : Continuous (fun v : TauCeti.W1p volume Ω 2 ↦
      ∫ x in (Ω : Set E), (TauCeti.W1p.value v x) ^ 2) := by
    have heq : (fun v : TauCeti.W1p volume Ω 2 ↦
        ∫ x in (Ω : Set E), (TauCeti.W1p.value v x) ^ 2) =
        fun v ↦ ‖TauCeti.W1p.value v‖ ^ 2 := by
      ext v; exact TauCeti.W1p.integral_value_sq_eq_norm_value_sq v
    rw [heq]
    exact (TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.pow 2
  have hc_rhs : Continuous (fun v : TauCeti.W1p volume Ω 2 ↦
      C₁ * ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient v x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
            (TauCeti.W1p.value v x) ^ 2) +
        C₂ * ∫ x in (Ω : Set E), (TauCeti.W1p.value v x) ^ 2) :=
    (continuous_const.mul (hc_grad.sub (continuous_const.mul hc_sing))).add
      (continuous_const.mul hc_val)
  have hu_mem : (u : TauCeti.W1p volume Ω 2) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property
  refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_le hc_lhs hc_rhs)
    (fun φ ↦ ?_) hu_mem
  have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
  have hgrad : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[
      volume.restrict (Ω : Set E)] ∇ (φ : E → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have heq_w :
      (∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x *
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2) =
        ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 :=
    integral_congr_ae (by filter_upwards [hval] with x hx; rw [hx])
  have heq_g :
      (∫ x in (Ω : Set E),
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x‖ ^ 2) =
        ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [hgrad] with x hx; rw [hx])
  have heq_s :
      (∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2) =
        ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 * (φ : E → ℝ) x ^ 2 :=
    integral_congr_ae (by filter_upwards [hval] with x hx; rw [hx])
  have heq_v :
      (∫ x in (Ω : Set E),
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2) =
        ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 :=
    integral_congr_ae (by filter_upwards [hval] with x hx; rw [hx])
  change m * (∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x *
      (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2) ≤ _
  rw [heq_w, heq_g, heq_s, heq_v]
  exact hφ φ

private theorem rpow_neg_le_inv_sq_add_one {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2) (hr : 0 < r) :
    r ^ (-γ) ≤ (r ^ 2)⁻¹ + 1 := by
  by_cases hr1 : r ≤ 1
  · have hle : r ^ (-γ) ≤ r ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    linarith
  · have hr_ge : 1 ≤ r := (not_le.1 hr1).le
    have hle : r ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr_ge (by linarith)
    linarith [inv_nonneg.2 (sq_nonneg r)]

private lemma ae_ne_of_three_le_finrank (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), x ≠ a := by
  have hnpos : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  exact ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])

private lemma integrable_sq_value_w1p0 (Ω : TopologicalSpace.Opens E)
    (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2)
      (volume.restrict (Ω : Set E)) :=
  (Lp.memLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).integrable_sq.congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- For `3 ≤ Module.finrank ℝ E`, `γ ∈ Set.Ioo 0 2`, and `u ∈ W^{1,2}_0(Ω)`, the subcritical
singular density `x ↦ (u x) ^ 2 / ‖x - a‖ ^ γ` is integrable on `Ω`. -/
theorem integrable_sq_div_rpow_norm_sub_w1p0 (hd : 3 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (Ω : TopologicalSpace.Opens E) (a : E)
    (u : TauCeti.W1p0 volume Ω 2) :
    Integrable (fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ)
      (volume.restrict (Ω : Set E)) := by
  have hm : AEStronglyMeasurable
      (fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ)
      (volume.restrict (Ω : Set E)) := by
    have hmeas : Measurable (fun x : E ↦ (‖x - a‖ ^ γ)⁻¹) :=
      ((measurable_id.sub measurable_const).norm.pow_const γ).inv
    exact (((Lp.aestronglyMeasurable
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).pow 2).mul
      hmeas.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  refine ((integrable_sq_div_norm_sub_sq_w1p0 hd Ω a u).add
    (integrable_sq_value_w1p0 Ω u)).mono' hm ?_
  filter_upwards [ae_ne_of_three_le_finrank hd Ω a] with x hx
  have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.2 hx
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
  calc (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 * ‖x - a‖ ^ (-γ)
      ≤ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 * ((‖x - a‖ ^ 2)⁻¹ + 1) :=
        mul_le_mul_of_nonneg_left (rpow_neg_le_inv_sq_add_one hγ.1.le hγ.2.le hp) (sq_nonneg _)
    _ = (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2 +
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
        rw [div_eq_mul_inv]; ring

private theorem tendsto_integral_regRadialWeight (hd : 3 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (Ω : TopologicalSpace.Opens E) (a : E)
    (u : TauCeti.W1p0 volume Ω 2) :
    Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ ((k : ℝ) + 1)⁻¹ x *
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2) atTop
      (𝓝 (∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ)) := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_)
    ((integrable_sq_div_norm_sub_sq_w1p0 hd Ω a u).add (integrable_sq_value_w1p0 Ω u))
    (fun k ↦ ?_) ?_
  · exact (TauCeti.contDiff_regRadialWeight (hδ_pos k).ne').continuous.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).pow 2)
  · filter_upwards [ae_ne_of_three_le_finrank hd Ω a] with x hx
    have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.2 hx
    rw [TauCeti.regRadialWeight_apply, Real.norm_of_nonneg (by positivity)]
    have hw_le : (‖x - a‖ ^ 2 + δ k ^ 2) ^ (-γ / 2) ≤ ‖x - a‖ ^ (-γ) := by
      have h1 : (‖x - a‖ ^ 2 + δ k ^ 2) ^ (-γ / 2) ≤ (‖x - a‖ ^ 2) ^ (-γ / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg (δ k)])
          (by linarith [hγ.1])
      have h2 : (‖x - a‖ ^ 2) ^ (-γ / 2) = ‖x - a‖ ^ (-γ) := by
        rw [← Real.rpow_two ‖x - a‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
      rwa [h2] at h1
    calc (‖x - a‖ ^ 2 + δ k ^ 2) ^ (-γ / 2) *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2
        ≤ ‖x - a‖ ^ (-γ) * (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      _ ≤ ((‖x - a‖ ^ 2)⁻¹ + 1) *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
          mul_le_mul_of_nonneg_right (rpow_neg_le_inv_sq_add_one hγ.1.le hγ.2.le hp)
            (sq_nonneg _)
      _ = (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2 +
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
          rw [div_eq_mul_inv]; ring
  · filter_upwards [ae_ne_of_three_le_finrank hd Ω a] with x hx
    have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.2 hx
    have h1 : Tendsto (fun k ↦ (‖x - a‖ ^ 2 + δ k ^ 2) ^ (-γ / 2)) atTop
        (𝓝 ((‖x - a‖ ^ 2 + 0 ^ 2) ^ (-γ / 2))) :=
      (tendsto_const_nhds.add (hδ_lim.pow 2)).rpow_const (Or.inl (by positivity))
    have hval : (‖x - a‖ ^ 2 + 0 ^ 2) ^ (-γ / 2) = (‖x - a‖ ^ γ)⁻¹ := by
      rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_two ‖x - a‖,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
      congr 1; ring
    rw [hval] at h1
    simpa only [TauCeti.regRadialWeight_apply, div_eq_inv_mul] using h1.mul tendsto_const_nhds

private theorem tendsto_integral_regSing (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set E),
        ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) ^ 2 *
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2) atTop
      (𝓝 (∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2)) := by
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ ?_)
    (integrable_sq_div_norm_sub_sq_w1p0 hd Ω a u) (fun k ↦ ?_) ?_
  · have hq_m : Measurable (fun x : E ↦ ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ k ^ 2) ^ 2) :=
      ((measurable_id.sub measurable_const).norm.pow_const 2).div
        ((((measurable_id.sub measurable_const).norm.pow_const 2).add
          measurable_const).pow_const 2)
    exact hq_m.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2))).pow 2)
  · filter_upwards [ae_ne_of_three_le_finrank hd Ω a] with x hx
    have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.2 hx
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ k ^ 2) ^ 2 ≤ (‖x - a‖ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ k), sq_nonneg ‖x - a‖]
    calc ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ k ^ 2) ^ 2 *
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2
        ≤ (‖x - a‖ ^ 2)⁻¹ * (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2 := by ring
  · filter_upwards [ae_ne_of_three_le_finrank hd Ω a] with x hx
    have hp : 0 < ‖x - a‖ := norm_sub_pos_iff.2 hx
    have h1 : Tendsto (fun k ↦ ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ k ^ 2) ^ 2 *
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2) atTop
        (𝓝 (‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + 0 ^ 2) ^ 2 *
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2)) :=
      (tendsto_const_nhds.div ((tendsto_const_nhds.add (hδ_lim.pow 2)).pow 2)
        (by positivity)).mul tendsto_const_nhds
    have hval : ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + 0 ^ 2) ^ 2 *
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 =
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2 := by
      rw [zero_pow two_ne_zero, add_zero]; field_simp [hp.ne']
    rwa [hval] at h1

private theorem w1p0_singular_of_regRadial_transfer (hd : 3 ≤ Module.finrank ℝ E)
    {m γ C₁ C₂ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (Ω : TopologicalSpace.Opens E) (a : E)
    (hreg : ∀ {δ : ℝ}, 0 < δ → ∀ φ : 𝓓(Ω, ℝ),
      m * ∫ x in (Ω : Set E), TauCeti.regRadialWeight a γ δ x * (φ : E → ℝ) x ^ 2 ≤
        C₁ * ((∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2) -
          hardyConstant (Module.finrank ℝ E) *
            ∫ x in (Ω : Set E), ‖x - a‖ ^ 2 / (‖x - a‖ ^ 2 + δ ^ 2) ^ 2 *
              (φ : E → ℝ) x ^ 2) +
          C₂ * ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2)
    (u : TauCeti.W1p0 volume Ω 2) :
    m * ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ ≤
      C₁ * ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2) +
        C₂ * ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  have hδ_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_integral_regRadialWeight hd hγ Ω a u))
    ((tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_integral_regSing hd Ω a u)))).add
      tendsto_const_nhds)
    (Eventually.of_forall fun k ↦
      w1p0_regRadial_transfer hγ.1.le Ω a (hδ_pos k) (hreg (hδ_pos k)) u)

/-- **Vázquez–Zuazua subcritical improved Hardy inequality on `W^{1,2}_0(Ω)`.** For
`3 ≤ Module.finrank ℝ E`, `0 ≤ m`, and `γ ∈ Set.Ioo 0 2`, every `u ∈ W^{1,2}_0(Ω)` and `a : E`
satisfy
`m * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ γ ≤`
`((∫ x in Ω, ‖∇u x‖ ^ 2) - hardyConstant d * ∫ x in Ω, (u x) ^ 2 / ‖x - a‖ ^ 2) +`
`improvedHardyConst m γ * ∫ x in Ω, (u x) ^ 2`. -/
theorem improved_hardy_ineq_w1p0 (hd : 3 ≤ Module.finrank ℝ E)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2) (Ω : TopologicalSpace.Opens E)
    (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    m * ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ ≤
      ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2) +
        improvedHardyConst m γ *
          ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  simpa only [one_mul] using
    w1p0_singular_of_regRadial_transfer hd hγ Ω a
      (m := m) (C₁ := 1) (C₂ := improvedHardyConst m γ)
      (fun {δ} hδ φ ↦ by
        simpa only [one_mul] using regRadialWeight_testFunction_le hd hm hγ a hδ φ)
      u

/-- Existential form of the Vázquez–Zuazua subcritical improved Hardy inequality on `W^{1,2}_0(Ω)`
with a strictly positive domain-independent constant `C > 0`. -/
theorem exists_improved_hardy_w1p0 (hd : 3 ≤ Module.finrank ℝ E)
    {m γ : ℝ} (hm : 0 ≤ m) (hγ : γ ∈ Set.Ioo 0 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : TopologicalSpace.Opens E) (a : E) (u : TauCeti.W1p0 volume Ω 2),
        m * ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ γ ≤
          ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
            hardyConstant (Module.finrank ℝ E) *
              ∫ x in (Ω : Set E),
                (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x - a‖ ^ 2) +
            C * ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
  ⟨improvedHardyConst m γ, improvedHardyConst_pos hm hγ,
    fun Ω a u ↦ improved_hardy_ineq_w1p0 hd hm hγ Ω a u⟩

end HardyAndImproved

section CoulombAndKLMN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bounded Coulomb multiplication operator on `W^{1,2}_0(Ω)`.** Sending `u ∈ W^{1,2}_0(Ω)` to
`x ↦ u x / ‖x - a‖` defines a continuous linear map into `L²(Ω)` whenever
`3 ≤ Module.finrank ℝ E`. -/
def inverseRadiusMulL (hd : 3 ≤ Module.finrank ℝ E) (Ω : TopologicalSpace.Opens E) (a : E) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  TauCeti.W1p0.hardyL (mu := volume) (Omega := Ω) (p := 2) a ENNReal.ofNat_ne_top
    (two_lt_finrank hd)

/-- Unfolding identity for `MeasureTheory.inverseRadiusMulL`. -/
theorem inverseRadiusMulL_def (hd : 3 ≤ Module.finrank ℝ E) (Ω : TopologicalSpace.Opens E)
    (a : E) :
    inverseRadiusMulL hd Ω a =
      TauCeti.W1p0.hardyL (mu := volume) (Omega := Ω) (p := 2) a ENNReal.ofNat_ne_top
        (by rw [ENNReal.toReal_ofNat]; exact_mod_cast hd) := by rfl

/-- Almost-everywhere evaluation formula for `MeasureTheory.inverseRadiusMulL`. -/
theorem coeFn_inverseRadiusMulL (hd : 3 ≤ Module.finrank ℝ E) (Ω : TopologicalSpace.Opens E)
    (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    inverseRadiusMulL hd Ω a u =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x / ‖x - a‖ := by
  rw [inverseRadiusMulL_def]
  exact TauCeti.W1p0.hardyL_apply_ae a ENNReal.ofNat_ne_top (two_lt_finrank hd) u

/-- Quadratic Hardy bound on `MeasureTheory.inverseRadiusMulL`:
`‖inverseRadiusMulL hd Ω a u‖ ^ 2 ≤ (hardyConstant (Module.finrank ℝ E))⁻¹ * ‖∇u‖ ^ 2`. -/
theorem norm_inverseRadiusMulL_sq_le (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) (u : TauCeti.W1p0 volume Ω 2) :
    ‖inverseRadiusMulL hd Ω a u‖ ^ 2 ≤
      (hardyConstant (Module.finrank ℝ E))⁻¹ *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  rw [inverseRadiusMulL_def]
  have hle := TauCeti.W1p0.norm_hardyL_le (mu := volume) (Omega := Ω) (p := 2) a
    ENNReal.ofNat_ne_top (two_lt_finrank hd) u
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow, ENNReal.toReal_ofNat] at hsq
  have hd3 : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hsub : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hc : ((2 : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) ^ 2 =
      (hardyConstant (Module.finrank ℝ E))⁻¹ := by
    rw [hardyConstant_apply]
    field_simp
    norm_num
  rwa [hc] at hsq

/-- Symmetry of `MeasureTheory.inverseRadiusMulL` against `TauCeti.W1p0.valueL` in `L²(Ω)`. -/
theorem inner_inverseRadiusMulL_symm (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) (u v : TauCeti.W1p0 volume Ω 2) :
    ⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL v⟫_ℝ =
      ⟪TauCeti.W1p0.valueL u, inverseRadiusMulL hd Ω a v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_inverseRadiusMulL hd Ω a u, coeFn_inverseRadiusMulL hd Ω a v]
    with x hux hvx
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, hux, hvx]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- **KLMN relative form bound for the Coulomb multiplication operator.** For every `k : ℝ`, every
relative weight `θ > 0`, and every `u ∈ W^{1,2}_0(Ω)`,
`|k * ⟪inverseRadiusMulL hd Ω a u, valueL u⟫_ℝ| ≤`
`θ * ‖∇u‖ ^ 2 + (k ^ 2 / (4 * θ * μ*)) * ‖u‖ ^ 2`.
-/
theorem inner_smul_inverseRadiusMulL_le (hd : 3 ≤ Module.finrank ℝ E)
    (Ω : TopologicalSpace.Opens E) (a : E) {k θ : ℝ} (hθ : 0 < θ)
    (u : TauCeti.W1p0 volume Ω 2) :
    |k * ⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ| ≤
      θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        (k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) *
          ‖TauCeti.W1p0.valueL u‖ ^ 2 := by
  have hμ : 0 < hardyConstant (Module.finrank ℝ E) := hardyConstant_pos hd
  have hcs : |⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ| ≤
      ‖inverseRadiusMulL hd Ω a u‖ * ‖TauCeti.W1p0.valueL u‖ :=
    abs_real_inner_le_norm _ _
  have hsq_cs :
      (k * ⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ) ^ 2 ≤
        k ^ 2 * (‖inverseRadiusMulL hd Ω a u‖ ^ 2 * ‖TauCeti.W1p0.valueL u‖ ^ 2) := by
    calc (k * ⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ) ^ 2
        = k ^ 2 * |⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ| ^ 2 := by
          rw [mul_pow, sq_abs]
      _ ≤ k ^ 2 * (‖inverseRadiusMulL hd Ω a u‖ * ‖TauCeti.W1p0.valueL u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcs 2) (sq_nonneg _)
      _ = k ^ 2 * (‖inverseRadiusMulL hd Ω a u‖ ^ 2 * ‖TauCeti.W1p0.valueL u‖ ^ 2) := by
          rw [mul_pow]
  have hhardy := norm_inverseRadiusMulL_sq_le hd Ω a u
  have h1 :
      k ^ 2 * (‖inverseRadiusMulL hd Ω a u‖ ^ 2 * ‖TauCeti.W1p0.valueL u‖ ^ 2) ≤
        k ^ 2 * ((hardyConstant (Module.finrank ℝ E))⁻¹ *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 *
          ‖TauCeti.W1p0.valueL u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhardy (sq_nonneg _)) (sq_nonneg _)
  have h2 :
      k ^ 2 * ((hardyConstant (Module.finrank ℝ E))⁻¹ *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 *
          ‖TauCeti.W1p0.valueL u‖ ^ 2) =
        4 * (θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2) *
          ((k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) *
            ‖TauCeti.W1p0.valueL u‖ ^ 2) := by
    field_simp [hθ.ne', hμ.ne']
  have h3 :
      4 * (θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2) *
          ((k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) *
            ‖TauCeti.W1p0.valueL u‖ ^ 2) ≤
        (θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) *
            ‖TauCeti.W1p0.valueL u‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 -
      (k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) * ‖TauCeti.W1p0.valueL u‖ ^ 2)]
  have hbound_sq :
      |k * ⟪inverseRadiusMulL hd Ω a u, TauCeti.W1p0.valueL u⟫_ℝ| ^ 2 ≤
        (θ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          (k ^ 2 / (4 * θ * hardyConstant (Module.finrank ℝ E))) *
            ‖TauCeti.W1p0.valueL u‖ ^ 2) ^ 2 := by
    rw [sq_abs]
    exact hsq_cs.trans ((h1.trans_eq h2).trans h3)
  exact (abs_le_of_sq_le_sq' hbound_sq (by positivity)).2

end CoulombAndKLMN

section Witnesses

private def unitBallBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def unitBallBumpTest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    𝓓((⟨Metric.ball (0 : E) 1, isOpen_ball⟩ : TopologicalSpace.Opens E), ℝ) :=
  ⟨(unitBallBump E : E → ℝ), (unitBallBump E).contDiff, (unitBallBump E).hasCompactSupport, by
    rw [(unitBallBump E).tsupport_eq]
    exact Metric.closedBall_subset_ball (by change (3 / 4 : ℝ) < 1; norm_num)⟩

private lemma unitBallBumpTest_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E}
    (hx : x ∈ Metric.ball (0 : E) (1 / 2)) :
    (unitBallBumpTest (E := E) : E → ℝ) x = 1 :=
  (unitBallBump E).one_of_mem_closedBall (ball_subset_closedBall hx)

private lemma unitBallBumpTest_zero_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (unitBallBumpTest (E := E) : E → ℝ) 0 ≠ 0 := by
  rw [unitBallBumpTest_eq_one (mem_ball_self (by norm_num))]
  exact one_ne_zero

private lemma abs_unitBallBumpTest_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    |(unitBallBumpTest (E := E) : E → ℝ) x| ≤ 1 := by
  change |(unitBallBump E : E → ℝ) x| ≤ 1
  rw [abs_of_nonneg ((unitBallBump E).nonneg' x)]
  exact (unitBallBump E).le_one

private theorem active_improved_hardy_witness_of_finrank_eq_three {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 3) :
    let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
    ∃ u : TauCeti.W1p0 volume Ω 2,
      u ≠ 0 ∧
      0 < ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 ∧
      0 < ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ∧
      0 < ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ∧
      0 < (∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ∧
      (1 : ℝ) * ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ <
        ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
          hardyConstant (Module.finrank ℝ E) *
            ∫ x in (Ω : Set E),
              (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2) +
          improvedHardyConst 1 1 *
            ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
  have hd3 : 3 ≤ Module.finrank ℝ E := hdim.ge
  let φ : 𝓓(Ω, ℝ) := unitBallBumpTest
  let u : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
      (ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
  have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
  have hhalf_sub : Metric.ball (0 : E) (1 / 2) ⊆ (Ω : Set E) :=
    Metric.ball_subset_ball (by norm_num)
  have hball_pos : 0 < volume.real (Metric.ball (0 : E) (1 / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne' measure_ball_lt_top.ne
  have hφ_one {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2)) : (φ : E → ℝ) x = 1 :=
    unitBallBumpTest_eq_one hx
  have hint_u2 := integrable_sq_value_w1p0 Ω u
  have hu2_pos : 0 < ∫ x in (Ω : Set E),
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
    have hlow : ∫ _ in Metric.ball (0 : E) (1 / 2), (1 : ℝ) ≤
        ∫ x in Metric.ball (0 : E) (1 / 2),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_u2.mono_measure (Measure.restrict_mono hhalf_sub le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hhalf_sub hval_ae,
        ae_restrict_mem measurableSet_ball] with x hx_eq hx_b
      rw [hx_eq, hφ_one hx_b, one_pow]
    have hle_om :
        ∫ x in Metric.ball (0 : E) (1 / 2),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 ≤
          ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
      setIntegral_mono_set hint_u2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hhalf_sub.eventuallySubset
    have hconst_pos : 0 < ∫ _ in Metric.ball (0 : E) (1 / 2), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul]; positivity
    exact hconst_pos.trans_le (hlow.trans hle_om)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hv0 : TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) = 0 := by
      rw [h0, Submodule.coe_zero, map_zero]
    have hzero : ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E))] with x hx
      rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
    linarith
  have hint_sq2 : Integrable (fun x ↦
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := by
    simpa only [sub_zero] using integrable_sq_div_norm_sub_sq_w1p0 hd3 Ω 0 u
  have hsq2_pos : 0 < ∫ x in (Ω : Set E),
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 := by
    have hlow : ∫ _ in Metric.ball (0 : E) (1 / 2), (4 : ℝ) ≤
        ∫ x in Metric.ball (0 : E) (1 / 2),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_sq2.mono_measure (Measure.restrict_mono hhalf_sub le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hhalf_sub hval_ae,
        ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae_restrict_of_subset hhalf_sub (ae_ne_of_three_le_finrank hd3 Ω 0)]
        with x hx_eq hx_b hx0
      have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_lt : ‖x‖ < 1 / 2 := by simpa [dist_zero_right] using hx_b
      rw [hx_eq, hφ_one hx_b, one_pow, show (4 : ℝ) = 1 / (1 / 2 : ℝ) ^ 2 by norm_num]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hxp) (pow_le_pow_left₀ hxp.le hx_lt.le 2)
    have hle_om :
        ∫ x in Metric.ball (0 : E) (1 / 2),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ≤
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 :=
      setIntegral_mono_set hint_sq2 (Eventually.of_forall fun _ ↦ by positivity)
        hhalf_sub.eventuallySubset
    have hconst_pos : 0 < ∫ _ in Metric.ball (0 : E) (1 / 2), (4 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul]; positivity
    exact hconst_pos.trans_le (hlow.trans hle_om)
  have hint_sq1 : Integrable (fun x ↦
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖)
      (volume.restrict (Ω : Set E)) := by
    simpa only [sub_zero, Real.rpow_one] using
      integrable_sq_div_rpow_norm_sub_w1p0 hd3 (show (1 : ℝ) ∈ Set.Ioo 0 2 by norm_num) Ω 0 u
  have hsq1_pos : 0 < ∫ x in (Ω : Set E),
      (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ := by
    have hlow : ∫ _ in Metric.ball (0 : E) (1 / 2), (2 : ℝ) ≤
        ∫ x in Metric.ball (0 : E) (1 / 2),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ := by
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_sq1.mono_measure (Measure.restrict_mono hhalf_sub le_rfl)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hhalf_sub hval_ae,
        ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae_restrict_of_subset hhalf_sub (ae_ne_of_three_le_finrank hd3 Ω 0)]
        with x hx_eq hx_b hx0
      have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_lt : ‖x‖ < 1 / 2 := by simpa [dist_zero_right] using hx_b
      rw [hx_eq, hφ_one hx_b, one_pow, show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
      exact one_div_le_one_div_of_le hxp hx_lt.le
    have hle_om :
        ∫ x in Metric.ball (0 : E) (1 / 2),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ≤
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ :=
      setIntegral_mono_set hint_sq1 (Eventually.of_forall fun _ ↦ by positivity)
        hhalf_sub.eventuallySubset
    have hconst_pos : 0 < ∫ _ in Metric.ball (0 : E) (1 / 2), (2 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul]; positivity
    exact hconst_pos.trans_le (hlow.trans hle_om)
  have hrem_pos : 0 < (∫ x in (Ω : Set E),
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
      hardyConstant (Module.finrank ℝ E) *
        ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 := by
    have hhardy := hardy_ineq_w1p0 hd3 Ω 0 u
    have hu_mem : (u : TauCeti.W1p volume Ω 2) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
      (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property
    have hne : (∫ x in (Ω : Set E),
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) ≠
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 := by
      intro heq
      have hconst : hardyConstant (Module.finrank ℝ E) =
          (((Module.finrank ℝ E : ℝ) - 2) / 2) ^ 2 := by
        rw [hardyConstant_apply]; ring
      have hint_eq :
          (∫ x in (Ω : Set E),
              (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2) =
            ∫ x in (Ω : Set E),
              (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x / ‖x - 0‖) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [sub_zero, div_pow])
      rw [hconst, hint_eq] at heq
      have hu0 := (PaperLib.W1p.integral_norm_gradient_sq_eq_hardy_iff (mu := volume)
        (0 : E) hd3 hu_mem).1 heq
      exact hu_ne (Subtype.ext hu0)
    have hle : hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ≤
        ∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
      simpa only [sub_zero] using hhardy
    exact sub_pos.2 (lt_of_le_of_ne hle hne.symm)
  have hstrict :
      (1 : ℝ) * ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ <
        ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
          hardyConstant (Module.finrank ℝ E) *
            ∫ x in (Ω : Set E),
              (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2) +
          improvedHardyConst 1 1 *
            ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 := by
    have hc11 : improvedHardyConst 1 1 = 5 := by
      rw [improvedHardyConst_apply, show (2 - (1 : ℝ))⁻¹ = 1 by norm_num, Nat.ceil_one,
        Nat.clog_one_right]
      norm_num
    have hdy_half := w1p0_singular_of_regRadial_transfer hd3
      (show (1 : ℝ) ∈ Set.Ioo 0 2 by norm_num) Ω (0 : E) (m := 1) (C₁ := 1 / 2) (C₂ := 2)
      (fun {δ} hδ ψ ↦ by
        have h1 := regRadialWeight_dyadic_testFunction_le hd3 (0 : E) hδ ψ 0
          (ε := (1 / 2 : ℝ)) (by norm_num)
        have h2 := regRemainder_le_sub_hardy hd3 (0 : E) hδ ψ
        have h20 : (2 - (2⁻¹ : ℝ) ^ 0 : ℝ) = 1 := by norm_num
        have hc : (2 : ℝ) ^ (0 * 2 ^ (0 + 2)) * (1 / 2 : ℝ)⁻¹ ^ (2 ^ (0 + 1) - 1) = 2 := by
          norm_num
        rw [h20, hc] at h1
        rw [one_mul]
        nlinarith)
      u
    simp only [sub_zero, Real.rpow_one] at hdy_half
    rw [hc11]
    linarith
  exact ⟨u, hu_ne, hu2_pos, hsq2_pos, hsq1_pos, hrem_pos, hstrict⟩

/-- **Active three-dimensional improved Hardy witness.** On `EuclideanSpace ℝ (Fin 3)` and the
unit ball `Ω = ball 0 1`, there exists `u ∈ W^{1,2}_0(Ω)` with strictly positive `L²`, singular
Hardy, and subcritical Coulomb integrals, strictly positive Hardy remainder, and strict inequality
in `MeasureTheory.improved_hardy_ineq_w1p0` for `m = 1` and `γ = 1`. -/
theorem exists_w1p0_fin_three_improved_hardy_witness :
    let E := EuclideanSpace ℝ (Fin 3)
    let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
    ∃ u : TauCeti.W1p0 volume Ω 2,
      u ≠ 0 ∧
      0 < ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 ∧
      0 < ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ∧
      0 < ∫ x in (Ω : Set E),
        (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ∧
      0 < (∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
        hardyConstant (Module.finrank ℝ E) *
          ∫ x in (Ω : Set E),
            (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2 ∧
      (1 : ℝ) * ∫ x in (Ω : Set E),
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ <
        ((∫ x in (Ω : Set E), ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2) -
          hardyConstant (Module.finrank ℝ E) *
            ∫ x in (Ω : Set E),
              (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2) +
          improvedHardyConst 1 1 *
            ∫ x in (Ω : Set E), (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 :=
  active_improved_hardy_witness_of_finrank_eq_three
    (by rw [finrank_euclideanSpace, Fintype.card_fin])

/-- **Two-dimensional sharpness of the Hardy threshold `3 ≤ Module.finrank ℝ E`.** On
`EuclideanSpace ℝ (Fin 2)`, `x ↦ ‖x‖⁻¹ ^ 2` is not integrable on the unit ball `Metric.ball 0 1`.
-/
theorem not_integrableOn_inv_norm_sq_ball_fin_two :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
  intro hint
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
  have hdim : Module.finrank ℝ E = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  let φ : 𝓓(Ω, ℝ) := unitBallBumpTest
  have hdiv := TauCeti.setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top (mu := volume)
    (by omega : 1 ≤ Module.finrank ℝ E) (mem_ball_self zero_lt_one) φ
    unitBallBumpTest_zero_ne_zero
  rw [hdim] at hdiv
  have hle : (∫⁻ x in (Ω : Set E), ‖(φ : E → ℝ) x / ‖x - 0‖‖ₑ ^ 2) ≤
      ∫⁻ x in (Ω : Set E), ‖‖x‖⁻¹ ^ 2‖ₑ := by
    refine lintegral_mono fun x ↦ ?_
    have hpos : 0 ≤ ‖x‖⁻¹ ^ 2 := sq_nonneg _
    simp only [sub_zero, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, abs_of_nonneg hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv, mul_pow]
    have hsq1 : (φ : E → ℝ) x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_unitBallBumpTest_le_one x) 2
    calc (φ : E → ℝ) x ^ 2 * ‖x‖⁻¹ ^ 2 ≤ 1 * ‖x‖⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
      _ = ‖x‖⁻¹ ^ 2 := one_mul _
  exact hint.2.ne (top_unique (hdiv ▸ hle))

/-- **Two-dimensional Sobolev sharpness witness.** On `EuclideanSpace ℝ (Fin 2)` and the unit ball
`Ω = ball 0 1`, there exists `u ∈ W^{1,2}_0(Ω)` equal to `1` a.e. on `ball 0 (1 / 2)` for which
`x ↦ (u x) ^ 2 / ‖x‖ ^ 2` fails to be integrable on `Ω`. -/
theorem exists_w1p0_fin_two_not_integrable_sq_div_norm_sq :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
    ∃ u : TauCeti.W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) (1 / 2)),
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = 1) ∧
      ¬ Integrable (fun x ↦
          (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (Ω : Set E)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, isOpen_ball⟩
  have hdim : Module.finrank ℝ E = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  let φ : 𝓓(Ω, ℝ) := unitBallBumpTest
  let u : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
      (ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
  have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
  have hhalf_sub : Metric.ball (0 : E) (1 / 2) ⊆ (Ω : Set E) :=
    Metric.ball_subset_ball (by norm_num)
  have hu_one : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E) (1 / 2)),
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hhalf_sub hval_ae,
      ae_restrict_mem measurableSet_ball] with x hx hx_b
    rw [hx]
    exact unitBallBumpTest_eq_one hx_b
  refine ⟨u, hu_one, fun hint ↦ ?_⟩
  have hint_φ : Integrable (fun x ↦ (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := by
    refine hint.congr ?_
    filter_upwards [hval_ae] with x hx
    rw [hx]
  have hdiv := TauCeti.setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top (mu := volume)
    (by omega : 1 ≤ Module.finrank ℝ E) (mem_ball_self zero_lt_one) φ
    unitBallBumpTest_zero_ne_zero
  rw [hdim] at hdiv
  have heq_lint : (∫⁻ x in (Ω : Set E), ‖(φ : E → ℝ) x / ‖x - 0‖‖ₑ ^ 2) =
      ∫⁻ x in (Ω : Set E), ‖(φ : E → ℝ) x ^ 2 / ‖x‖ ^ 2‖ₑ := by
    refine lintegral_congr fun x ↦ ?_
    have hpos : 0 ≤ (φ : E → ℝ) x ^ 2 / ‖x‖ ^ 2 := by positivity
    simp only [sub_zero, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, abs_of_nonneg hpos, div_pow]
  rw [heq_lint] at hdiv
  exact hint_φ.2.ne hdiv

end Witnesses

end MeasureTheory

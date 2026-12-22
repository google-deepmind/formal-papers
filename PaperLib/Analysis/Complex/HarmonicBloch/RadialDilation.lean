module

public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

/-!
# Radial Dilation Operators and Compactness on $\mathcal{HB}(\alpha)$

Constructs the radial dilation operators $K_r f(z) = f(rz)$ ($0 \le r < 1$) on
`Complex.HarmonicBlochSpace α` for $\alpha \ge 0$ and their restrictions to
`Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α` for $\alpha > 0$, establishes their
Wirtinger derivative formulas, pointwise weight-ratio bounds, and seminorm/operator-norm
contraction estimates, and proves compactness of $K_r$ on both $\mathcal{HB}(\alpha)$ and
$\mathcal{HB}_0(\alpha)$ for $\alpha > 0$ via Montel restriction on bounded holomorphic functions
and axis-aligned wedge-integral primitives.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Complex.HarmonicBlochSpace.radialDilationCLM`,
  `Complex.HarmonicBlochSpace.planarWirtingerDeriv_radialDilationCLM_of_mem`,
  `Complex.HarmonicBlochSpace.planarWirtingerDerivBar_radialDilationCLM_of_mem`,
  `Complex.HarmonicBlochSpace.harmonicBlochWeight_radialDilationCLM_le`,
  `Complex.HarmonicBlochSpace.seminorm_radialDilationCLM_le`,
  `Complex.HarmonicBlochSpace.norm_radialDilationCLM_le_one`,
  `Complex.HarmonicBlochSpace.norm_id_sub_radialDilationCLM_le_two`:
  the radial dilation contraction $K_r$ on $\mathcal{HB}(\alpha)$, its Wirtinger derivatives, and
  its weight-ratio, seminorm, and operator-norm bounds.
* `Complex.HarmonicBlochSpace.radialDilationCLM_mem_littleHarmonicBlochSubmodule`,
  `Complex.HarmonicBlochSpace.littleRadialDilationCLM`,
  `Complex.HarmonicBlochSpace.norm_littleRadialDilationCLM_le_one`,
  `Complex.HarmonicBlochSpace.norm_id_sub_littleRadialDilationCLM_le_two`:
  mapping of $\mathcal{HB}(\alpha)$ into $\mathcal{HB}_0(\alpha)$ for $\alpha > 0$ and the
  restricted contraction $K_{r,0}$ on $\mathcal{HB}_0(\alpha)$.
* `Complex.HarmonicBlochSpace.isCompactOperator_radialDilationCLM`,
  `Complex.HarmonicBlochSpace.isCompactOperator_littleRadialDilationCLM`:
  compactness of $K_r$ on $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$ for $\alpha > 0$.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate Real

namespace HarmonicBlochSpace

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

private lemma radial_mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
  calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma planarWirtingerDeriv_conj_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDeriv (fun w ↦ star (f w)) z = star (planarWirtingerDerivBar f z) := by
  have hcomp : fderiv ℝ (fun w ↦ star (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
    rw [show (fun w ↦ star (f w)) = ⇑conjCLE.toContinuousLinearMap ∘ f from rfl,
      fderiv_comp z conjCLE.toContinuousLinearMap.differentiableAt hf,
      conjCLE.toContinuousLinearMap.fderiv]
  rw [planarWirtingerDeriv_eq_fderiv, hcomp, planarWirtingerDerivBar_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    Complex.star_def, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
  ring

private lemma planarWirtingerDerivBar_conj_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDerivBar (fun w ↦ star (f w)) z = star (planarWirtingerDeriv f z) := by
  have hcomp : fderiv ℝ (fun w ↦ star (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
    rw [show (fun w ↦ star (f w)) = ⇑conjCLE.toContinuousLinearMap ∘ f from rfl,
      fderiv_comp z conjCLE.toContinuousLinearMap.differentiableAt hf,
      conjCLE.toContinuousLinearMap.fderiv]
  rw [planarWirtingerDerivBar_eq_fderiv, hcomp, planarWirtingerDeriv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    Complex.star_def, map_mul, map_sub, map_inv₀, map_ofNat, conj_I]
  ring

private lemma planarWirtingerDeriv_fun_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDeriv f₁ z - planarWirtingerDeriv f₂ z := by
  rw [show (fun w ↦ f₁ w - f₂ w) = (fun w ↦ f₁ w + (-f₂) w) from
    funext fun w ↦ sub_eq_add_neg _ _, planarWirtingerDeriv_add h₁ h₂.neg]
  have hneg : planarWirtingerDeriv (-f₂) z = -planarWirtingerDeriv f₂ z := by
    change planarWirtingerDeriv (fun w ↦ -f₂ w) z = -planarWirtingerDeriv f₂ z
    simpa using planarWirtingerDeriv_const_mul_apply (-1 : ℂ) f₂ z
  rw [hneg]; ring

private lemma planarWirtingerDerivBar_fun_sub {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDerivBar (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDerivBar f₁ z - planarWirtingerDerivBar f₂ z := by
  rw [show (fun w ↦ f₁ w - f₂ w) = (fun w ↦ f₁ w + (-f₂) w) from
    funext fun w ↦ sub_eq_add_neg _ _, planarWirtingerDerivBar_add h₁ h₂.neg]
  have hneg : planarWirtingerDerivBar (-f₂) z = -planarWirtingerDerivBar f₂ z := by
    change planarWirtingerDerivBar (fun w ↦ -f₂ w) z = -planarWirtingerDerivBar f₂ z
    simpa using planarWirtingerDerivBar_const_mul_apply (-1 : ℂ) f₂ z
  rw [hneg]; ring

private lemma radial_dilation_weight_ratio_le {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (fun w ↦ f ((r : ℂ) * w)) z ≤
      r * ((1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α) * f.seminorm := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := radial_mul_mem_ball hr0 hr1.le hz
  have hφ_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) z :=
    (differentiable_id.const_mul (r : ℂ)).differentiableAt
  have hderiv : deriv (fun w : ℂ ↦ (r : ℂ) * w) z = (r : ℂ) := by simp
  have hcomp := harmonicBlochWeight_comp_eq_div_mul α (f.differentiableAt_real hrz) hφ_diff hrz
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, hderiv, Complex.norm_of_nonneg hr0]
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1rz_le : 1 - r ^ 2 ≤ 1 - ‖(r : ℂ) * z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0]
    have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    nlinarith [sq_nonneg r]
  have hdiv_le : (1 - ‖z‖ ^ 2) ^ α / (1 - ‖(r : ℂ) * z‖ ^ 2) ^ α ≤
      (1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α)
      (Real.rpow_pos_of_pos h1r_pos α) (Real.rpow_le_rpow h1r_pos.le h1rz_le hα)
  have hcoeff : (1 - ‖z‖ ^ 2) ^ α / (1 - ‖(r : ℂ) * z‖ ^ 2) ^ α * r ≤
      r * ((1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α) := by
    rw [mul_comm _ r]; exact mul_le_mul_of_nonneg_left hdiv_le hr0
  exact mul_le_mul hcoeff (f.harmonicBlochWeight_le_seminorm hrz)
    (harmonicBlochWeight_nonneg α f hrz)
    (mul_nonneg hr0 (div_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α)
      (Real.rpow_nonneg h1r_pos.le α)))

private lemma radial_dilation_weight_le {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (fun w ↦ f ((r : ℂ) * w)) z ≤ r * f.seminorm := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := radial_mul_mem_ball hr0 hr1.le hz
  have hφ_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) z :=
    (differentiable_id.const_mul (r : ℂ)).differentiableAt
  have hderiv : deriv (fun w : ℂ ↦ (r : ℂ) * w) z = (r : ℂ) := by simp
  have hcomp := harmonicBlochWeight_comp_eq_div_mul α (f.differentiableAt_real hrz) hφ_diff hrz
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, hderiv, Complex.norm_of_nonneg hr0]
  have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 - ‖(r : ℂ) * z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0, mul_pow]
    have hrsq : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖z‖]
  have hdiv_le : (1 - ‖z‖ ^ 2) ^ α / (1 - ‖(r : ℂ) * z‖ ^ 2) ^ α ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos (one_sub_norm_sq_pos hrz) α)).mpr
      (Real.rpow_le_rpow (one_sub_norm_sq_pos hz).le h1z_le hα)
  have hcoeff : (1 - ‖z‖ ^ 2) ^ α / (1 - ‖(r : ℂ) * z‖ ^ 2) ^ α * r ≤ r := by nlinarith
  exact mul_le_mul hcoeff (f.harmonicBlochWeight_le_seminorm hrz)
    (harmonicBlochWeight_nonneg α f hrz) hr0

end PrivateHelpers

/-! ### 1. Radial Dilation Operators on $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$ -/

section RadialDilation

/-- The radial dilation operator $K_r f(z) = f(r z)$ on `HarmonicBlochSpace α` for `0 ≤ α` and
`0 ≤ r < 1`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
noncomputable def radialDilationCLM {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  let φ : ℂ → ℂ := fun w ↦ (r : ℂ) * w
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    (differentiable_id.const_mul (r : ℂ)).differentiableOn
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ radial_mul_mem_ball hr0 hr1.le hz
  let toRad : HarmonicBlochSpace α → HarmonicBlochSpace α := fun f ↦
    mkOfHarmonicOnNhd α (fun w ↦ f (φ w))
      (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ_diff hφ_maps)
      (satisfiesHarmonicBlochBound_iff.mpr
        ⟨r * f.seminorm, fun _ hz ↦ radial_dilation_weight_le hα hr0 hr1 f hz⟩)
  LinearMap.mkContinuous
    { toFun := toRad
      map_add' := fun f g ↦ ext_on_ball fun z hz ↦ by
        have hm (x : HarmonicBlochSpace α) : toRad x z = x (φ z) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (f + g), add_apply, add_apply, hm f, hm g]
      map_smul' := fun c f ↦ ext_on_ball fun z hz ↦ by
        have hm (x : HarmonicBlochSpace α) : toRad x z = x (φ z) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (c • f), smul_apply, smul_apply, hm f, RingHom.id_apply] }
    1
    (fun f ↦ by
      have h0 : toRad f 0 = f 0 := by
        simpa [φ] using mkOfHarmonicOnNhd_of_mem α (fun w ↦ f (φ w)) _ _ (mem_ball_self one_pos)
      have hsem : (toRad f).seminorm ≤ r * f.seminorm := by
        refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
        have hcongr : EqOn (toRad f) (fun w ↦ f (φ w)) (ball (0 : ℂ) 1) :=
          fun _ hw ↦ mkOfHarmonicOnNhd_of_mem α _ _ _ hw
        rw [harmonicBlochWeight_congr α hcongr hz]
        exact radial_dilation_weight_le hα hr0 hr1 f hz
      change ‖toRad f 0‖ + (toRad f).seminorm ≤ 1 * (‖f 0‖ + f.seminorm)
      rw [h0, one_mul]
      nlinarith [f.seminorm_nonneg, hr1.le])

/-- Definitional unfolding of `HarmonicBlochSpace.radialDilationCLM`. -/
lemma radialDilationCLM_def {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HarmonicBlochSpace α) (z : ℂ) :
    radialDilationCLM hα hr0 hr1 f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f ((r : ℂ) * z) else 0 := by
  dsimp only [radialDilationCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_def α _ _ _ z

/-- Pointwise evaluation of `HarmonicBlochSpace.radialDilationCLM` inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma radialDilationCLM_apply_of_mem {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radialDilationCLM hα hr0 hr1 f z = f ((r : ℂ) * z) := by
  classical simp [radialDilationCLM_def, hz]

/-- Radial dilation fixes the value at `0`. -/
lemma radialDilationCLM_apply_zero {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HarmonicBlochSpace α) :
    radialDilationCLM hα hr0 hr1 f 0 = f 0 := by
  simp

/-- Holomorphic Wirtinger derivative of `radialDilationCLM hα hr0 hr1 f` inside
`Metric.ball (0 : ℂ) 1`. -/
theorem planarWirtingerDeriv_radialDilationCLM_of_mem {α : ℝ} (hα : 0 ≤ α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDeriv (radialDilationCLM hα hr0 hr1 f) z =
      (r : ℂ) * planarWirtingerDeriv f ((r : ℂ) * z) := by
  have hev := eventuallyEq_on_ball
    (fun _ hw ↦ radialDilationCLM_apply_of_mem hα hr0 hr1 f hw) hz
  rw [hev.planarWirtingerDeriv]
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := radial_mul_mem_ball hr0 hr1.le hz
  have hφ : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) z :=
    (differentiable_id.const_mul (r : ℂ)).differentiableAt
  have hderiv : deriv (fun w : ℂ ↦ (r : ℂ) * w) z = (r : ℂ) := by simp
  change planarWirtingerDeriv (⇑f ∘ fun w : ℂ ↦ (r : ℂ) * w) z = _
  rw [planarWirtingerDeriv_comp_of_differentiableAt_right (f.differentiableAt_real hrz) hφ,
    hderiv, mul_comm]

/-- Antiholomorphic Wirtinger derivative of `radialDilationCLM hα hr0 hr1 f` inside
`Metric.ball (0 : ℂ) 1`. -/
theorem planarWirtingerDerivBar_radialDilationCLM_of_mem {α : ℝ} (hα : 0 ≤ α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    planarWirtingerDerivBar (radialDilationCLM hα hr0 hr1 f) z =
      (r : ℂ) * planarWirtingerDerivBar f ((r : ℂ) * z) := by
  have hev := eventuallyEq_on_ball
    (fun _ hw ↦ radialDilationCLM_apply_of_mem hα hr0 hr1 f hw) hz
  rw [hev.planarWirtingerDerivBar]
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := radial_mul_mem_ball hr0 hr1.le hz
  have hφ : DifferentiableAt ℂ (fun w : ℂ ↦ (r : ℂ) * w) z :=
    (differentiable_id.const_mul (r : ℂ)).differentiableAt
  have hderiv : deriv (fun w : ℂ ↦ (r : ℂ) * w) z = (r : ℂ) := by simp
  change planarWirtingerDerivBar (⇑f ∘ fun w : ℂ ↦ (r : ℂ) * w) z = _
  rw [planarWirtingerDerivBar_comp_of_differentiableAt_right (f.differentiableAt_real hrz) hφ,
    hderiv, Complex.conj_ofReal, mul_comm]

/-- Pointwise harmonic $\alpha$-Bloch weight bound for `radialDilationCLM hα hr0 hr1 f`. -/
theorem harmonicBlochWeight_radialDilationCLM_le {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (radialDilationCLM hα hr0 hr1 f) z ≤
      r * ((1 - ‖z‖ ^ 2) ^ α / (1 - r ^ 2) ^ α) * f.seminorm := by
  have hcongr :
      EqOn (radialDilationCLM hα hr0 hr1 f) (fun w ↦ f ((r : ℂ) * w)) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ radialDilationCLM_apply_of_mem hα hr0 hr1 f hw
  rw [harmonicBlochWeight_congr α hcongr hz]
  exact radial_dilation_weight_ratio_le hα hr0 hr1 f hz

/-- Seminorm contraction estimate `(radialDilationCLM hα hr0 hr1 f).seminorm ≤ r * f.seminorm`. -/
theorem seminorm_radialDilationCLM_le {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HarmonicBlochSpace α) :
    (radialDilationCLM hα hr0 hr1 f).seminorm ≤ r * f.seminorm := by
  refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
  have hcongr :
      EqOn (radialDilationCLM hα hr0 hr1 f) (fun w ↦ f ((r : ℂ) * w)) (ball (0 : ℂ) 1) :=
    fun _ hw ↦ radialDilationCLM_apply_of_mem hα hr0 hr1 f hw
  rw [harmonicBlochWeight_congr α hcongr hz]
  exact radial_dilation_weight_le hα hr0 hr1 f hz

/-- Operator-norm contraction bound `‖radialDilationCLM hα hr0 hr1‖ ≤ 1`. -/
theorem norm_radialDilationCLM_le_one {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖radialDilationCLM (α := α) hα hr0 hr1‖ ≤ 1 := by
  dsimp only [radialDilationCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Uniform norm bound `‖id - radialDilationCLM hα hr0 hr1‖ ≤ 2`. -/
theorem norm_id_sub_radialDilationCLM_le_two {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - radialDilationCLM hα hr0 hr1‖ ≤ 2 := by
  have h := norm_sub_le (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α))
    (radialDilationCLM hα hr0 hr1)
  have hid : ‖ContinuousLinearMap.id ℂ (HarmonicBlochSpace α)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  linarith [norm_radialDilationCLM_le_one (α := α) hα hr0 hr1]

/-- For `α > 0` and `0 ≤ r < 1`, `radialDilationCLM` maps every element of `HarmonicBlochSpace α`
into `littleHarmonicBlochSubmodule α`. -/
theorem radialDilationCLM_mem_littleHarmonicBlochSubmodule {α : ℝ} (hα : 0 < α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HarmonicBlochSpace α) :
    radialDilationCLM hα.le hr0 hr1 f ∈ littleHarmonicBlochSubmodule α := by
  rw [mem_littleHarmonicBlochSubmodule_iff, satisfiesLittleHarmonicBlochBound_iff_tendsto]
  let C : ℝ := r / (1 - r ^ 2) ^ α * f.seminorm
  have hlim : Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α * C)
      (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ α * C) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hsub : Tendsto (fun x : ℝ ↦ 1 - x ^ 2) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcont : Continuous (fun x : ℝ ↦ 1 - x ^ 2) := continuous_const.sub (continuous_pow 2)
        simpa using hcont.tendsto (1 : ℝ)
      have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      have h0 : (0 : ℝ) ^ α * C = 0 := by rw [Real.zero_rpow hα.ne', zero_mul]
      rw [← h0]
      exact (((hrpow.tendsto.comp hsub).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    exact h1.comp tendsto_comap
  refine squeeze_zero' ?_ ?_ hlim
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    exact harmonicBlochWeight_nonneg α _ (mem_ball_zero_iff.mpr hz.2)
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
    refine (harmonicBlochWeight_radialDilationCLM_le hα.le hr0 hr1 f hz_ball).trans_eq ?_
    dsimp only [C]; ring

/-- The radial dilation operator $K_r$ restricted to `LittleHarmonicBlochSpace α` for `α > 0`
and `0 ≤ r < 1`. -/
noncomputable def littleRadialDilationCLM {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
  ((radialDilationCLM hα.le hr0 hr1).comp (littleHarmonicBlochSubmodule α).subtypeL).codRestrict
    (littleHarmonicBlochSubmodule α)
    fun f ↦ radialDilationCLM_mem_littleHarmonicBlochSubmodule hα hr0 hr1 f.val

/-- Definitional unfolding of `HarmonicBlochSpace.littleRadialDilationCLM`. -/
lemma littleRadialDilationCLM_def {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : LittleHarmonicBlochSpace α) :
    littleRadialDilationCLM hα hr0 hr1 f =
      ⟨radialDilationCLM hα.le hr0 hr1 (f : HarmonicBlochSpace α),
        radialDilationCLM_mem_littleHarmonicBlochSubmodule hα hr0 hr1
          (f : HarmonicBlochSpace α)⟩ := by
  rfl

/-- Subtype coercion evaluation of `HarmonicBlochSpace.littleRadialDilationCLM`. -/
@[simp, grind =]
lemma coe_littleRadialDilationCLM_apply {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : LittleHarmonicBlochSpace α) :
    ((littleRadialDilationCLM hα hr0 hr1 f : LittleHarmonicBlochSpace α) : HarmonicBlochSpace α) =
      radialDilationCLM hα.le hr0 hr1 (f : HarmonicBlochSpace α) := by
  rfl

/-- Operator-norm contraction bound `‖littleRadialDilationCLM hα hr0 hr1‖ ≤ 1`. -/
theorem norm_littleRadialDilationCLM_le_one {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ‖littleRadialDilationCLM (α := α) hα hr0 hr1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← Submodule.norm_coe (littleRadialDilationCLM hα hr0 hr1 f),
    coe_littleRadialDilationCLM_apply, ← Submodule.norm_coe f]
  simpa only [one_mul] using (radialDilationCLM hα.le hr0 hr1).le_of_opNorm_le
    (norm_radialDilationCLM_le_one hα.le hr0 hr1) f.val

/-- Uniform norm bound `‖id - littleRadialDilationCLM hα hr0 hr1‖ ≤ 2`. -/
theorem norm_id_sub_littleRadialDilationCLM_le_two {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
      littleRadialDilationCLM hα hr0 hr1‖ ≤ 2 := by
  have h := norm_sub_le (ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α))
    (littleRadialDilationCLM hα hr0 hr1)
  have hid : ‖ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  linarith [norm_littleRadialDilationCLM_le_one (α := α) hα hr0 hr1]

end RadialDilation

/-! ### 2. Compactness of Radial Dilation Operators -/

section Compactness

open TauCeti TauCeti.BoundedHolomorphicFunctions

private noncomputable def constCLM (α : ℝ) : ℂ →L[ℂ] HarmonicBlochSpace α :=
  LinearMap.mkContinuous
    { toFun := const α
      map_add' := fun a b ↦ ext_on_ball fun z hz ↦ by simp [hz]
      map_smul' := fun c a ↦ ext_on_ball fun z hz ↦ by simp [hz] }
    1 (fun c ↦ by simp)

private lemma constCLM_apply (α : ℝ) (c : ℂ) : constCLM α c = const α c := rfl

private lemma segment_mem_ball_re {R : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) {x : ℝ}
    (hx : x ∈ uIcc (0 : ℝ) w.re) : (x : ℂ) + (0 : ℂ).im * I ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hw ⊢
  simp only [Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
    Real.norm_eq_abs]
  have hx_abs : |x| ≤ |w.re| := by
    rw [mem_uIcc] at hx
    rcases hx with ⟨h0, hwre⟩ | ⟨hwre, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hwre)]; exact hwre
    · rw [abs_of_nonpos h0, abs_of_nonpos (hwre.trans h0)]; linarith
  exact (hx_abs.trans (Complex.abs_re_le_norm w)).trans_lt hw

private lemma segment_mem_ball_im {R : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) {y : ℝ}
    (hy : y ∈ uIcc (0 : ℝ) w.im) : (w.re : ℂ) + (y : ℂ) * I ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hw ⊢
  have hy_abs : |y| ≤ |w.im| := by
    rw [mem_uIcc] at hy
    rcases hy with ⟨h0, hwim⟩ | ⟨hwim, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hwim)]; exact hwim
    · rw [abs_of_nonpos h0, abs_of_nonpos (hwim.trans h0)]; linarith
  have hnorm_sq : ‖(w.re : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    have hre : ((w.re : ℂ) + (y : ℂ) * I).re = w.re := by simp
    have him : ((w.re : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre, him]
    have hsq : y * y ≤ w.im * w.im := by simpa only [sq] using sq_le_sq.mpr hy_abs
    linarith
  have hle : ‖(w.re : ℂ) + (y : ℂ) * I‖ ≤ ‖w‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hnorm_sq
  exact hle.trans_lt hw

private lemma extend_add_eq {U : Opens ℂ} (D₁ D₂ : boundedHolomorphicFunctions ℂ U) (z : ℂ) :
    extend (D₁ + D₂) z = extend D₁ z + extend D₂ z := by
  by_cases hz : z ∈ U
  · simp [extend_apply _ ⟨z, hz⟩]
  · simp [extend_apply_of_notMem _ hz]

private lemma extend_smul_eq {U : Opens ℂ} (c : ℂ) (D : boundedHolomorphicFunctions ℂ U)
    (z : ℂ) : extend (c • D) z = c * extend D z := by
  by_cases hz : z ∈ U
  · simp [extend_apply _ ⟨z, hz⟩]
  · simp [extend_apply_of_notMem _ hz]

private lemma wedgeIntegral_extend_add {R : ℝ}
    (D₁ D₂ : boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) R, isOpen_ball⟩)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    wedgeIntegral 0 w (extend (D₁ + D₂)) =
      wedgeIntegral 0 w (extend D₁) + wedgeIntegral 0 w (extend D₂) := by
  have hint_re : ∀ D : boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) R, isOpen_ball⟩,
      IntervalIntegrable (fun x : ℝ ↦ extend D ((x : ℂ) + (0 : ℂ).im * I))
        volume (0 : ℂ).re w.re :=
    fun D ↦ ContinuousOn.intervalIntegrable fun x hx ↦
      ((differentiableOn_extend D).continuousOn.comp
        ((Complex.continuous_ofReal.add continuous_const).continuousOn)
        (fun _ hxt ↦ segment_mem_ball_re hw hxt)) x hx
  have hint_im : ∀ D : boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) R, isOpen_ball⟩,
      IntervalIntegrable (fun y : ℝ ↦ extend D ((w.re : ℂ) + (y : ℂ) * I))
        volume (0 : ℂ).im w.im :=
    fun D ↦ ContinuousOn.intervalIntegrable fun y hy ↦
      ((differentiableOn_extend D).continuousOn.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        (fun _ hyt ↦ segment_mem_ball_im hw hyt)) y hy
  simp only [wedgeIntegral]
  have h1 : (∫ x : ℝ in (0 : ℂ).re..w.re, extend (D₁ + D₂) ((x : ℂ) + (0 : ℂ).im * I)) =
      (∫ x : ℝ in (0 : ℂ).re..w.re, extend D₁ ((x : ℂ) + (0 : ℂ).im * I)) +
      (∫ x : ℝ in (0 : ℂ).re..w.re, extend D₂ ((x : ℂ) + (0 : ℂ).im * I)) := by
    rw [← intervalIntegral.integral_add (hint_re D₁) (hint_re D₂)]
    exact intervalIntegral.integral_congr fun x _ ↦ extend_add_eq D₁ D₂ _
  have h2 : (∫ y : ℝ in (0 : ℂ).im..w.im, extend (D₁ + D₂) ((w.re : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (0 : ℂ).im..w.im, extend D₁ ((w.re : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ in (0 : ℂ).im..w.im, extend D₂ ((w.re : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add (hint_im D₁) (hint_im D₂)]
    exact intervalIntegral.integral_congr fun y _ ↦ extend_add_eq D₁ D₂ _
  rw [h1, h2, smul_add]; ring

private lemma wedgeIntegral_extend_smul {R : ℝ} (c : ℂ)
    (D : boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) R, isOpen_ball⟩) (w : ℂ) :
    wedgeIntegral 0 w (extend (c • D)) = c * wedgeIntegral 0 w (extend D) := by
  simp only [wedgeIntegral]
  have h1 : (∫ x : ℝ in (0 : ℂ).re..w.re, extend (c • D) ((x : ℂ) + (0 : ℂ).im * I)) =
      c * (∫ x : ℝ in (0 : ℂ).re..w.re, extend D ((x : ℂ) + (0 : ℂ).im * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ extend_smul_eq c D _
  have h2 : (∫ y : ℝ in (0 : ℂ).im..w.im, extend (c • D) ((w.re : ℂ) + (y : ℂ) * I)) =
      c * (∫ y : ℝ in (0 : ℂ).im..w.im, extend D ((w.re : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ extend_smul_eq c D _
  rw [h1, h2, smul_eq_mul, smul_eq_mul]; ring

private noncomputable def extractDerivCLM (α : ℝ) (_hα : 0 ≤ α) {R : ℝ} (_hR0 : 0 < R)
    (hR1 : R < 1) :
    HarmonicBlochSpace α →L[ℂ] boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) R, isOpen_ball⟩ :=
  let U : Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  have h1R_pos : 0 < 1 - R ^ 2 := by nlinarith
  let M : ℝ := (1 - R ^ 2) ^ (-α)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg h1R_pos.le _
  have hbd : ∀ (f : HarmonicBlochSpace α), ∀ z ∈ (U : Set ℂ),
      ‖planarWirtingerDeriv f z‖ ≤ M * ‖f‖ := fun f z hz ↦ by
    have h1 := f.norm_planarWirtingerDeriv_le (ball_subset_ball hR1.le hz)
    have h1z_ge : 1 - R ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
      have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h1R_pos h1z_ge (by linarith)) (norm_nonneg f))
  let toHol : HarmonicBlochSpace α → boundedHolomorphicFunctions ℂ U := fun f ↦
    BoundedHolomorphicFunctions.of U (planarWirtingerDeriv f)
      (f.analyticOnNhd_planarWirtingerDeriv.differentiableOn.mono (ball_subset_ball hR1.le))
      (M * ‖f‖) (hbd f)
  LinearMap.mkContinuous
    { toFun := toHol
      map_add' := fun f g ↦ Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        have hz_ball : z.val ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le z.property
        simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, toHol,
          BoundedHolomorphicFunctions.of_apply]
        exact planarWirtingerDeriv_add (f.differentiableAt_real hz_ball)
          (g.differentiableAt_real hz_ball))
      map_smul' := fun c f ↦ Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, toHol, BoundedHolomorphicFunctions.of_apply]
        exact planarWirtingerDeriv_const_mul_apply c f z.val) }
    M
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Submodule.norm_coe (toHol f)]
      refine (BoundedContinuousFunction.norm_le (mul_nonneg hM_nn (norm_nonneg f))).mpr fun z ↦ ?_
      dsimp only [toHol]
      rw [BoundedHolomorphicFunctions.of_apply]
      exact hbd f z.val z.property)

private lemma extractDerivCLM_apply_coe (α : ℝ) (hα : 0 ≤ α) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) (f : HarmonicBlochSpace α)
    (z : (⟨ball (0 : ℂ) R, isOpen_ball⟩ : Opens ℂ)) :
    (extractDerivCLM α hα hR0 hR1 f :
      BoundedContinuousFunction (⟨ball (0 : ℂ) R, isOpen_ball⟩ : Opens ℂ) ℂ) z =
        planarWirtingerDeriv f z.val :=
  BoundedHolomorphicFunctions.of_apply _ _ _ _ z

private noncomputable def reconstructWedgeCLM {α : ℝ} (hα : 0 ≤ α) {r r₁ : ℝ} (hr0 : 0 ≤ r)
    (hrr₁ : r < r₁) (_hr₁1 : r₁ < 1) :
    boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) r₁, isOpen_ball⟩ →L[ℂ] HarmonicBlochSpace α :=
  let U' : Opens ℂ := ⟨ball (0 : ℂ) r₁, isOpen_ball⟩
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) r₁ := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hderiv_comp : ∀ (D : boundedHolomorphicFunctions ℂ U'), ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D))
        (extend D ((r : ℂ) * z) * (r : ℂ)) z := fun D z hz ↦
    ((differentiableOn_extend D).isConservativeOn.hasDerivAt_wedgeIntegral
      (differentiableOn_extend D).continuousOn (hmaps z hz)).comp z
      (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
  have hharm : ∀ (D : boundedHolomorphicFunctions ℂ U'),
      HarmonicOnNhd (fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D)) (ball (0 : ℂ) 1) :=
    fun D ↦ by
      have han := DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (hderiv_comp D z hz).differentiableAt.differentiableWithinAt) isOpen_ball
      exact fun z hz ↦ (han z hz).harmonicAt
  have hwt : ∀ (D : boundedHolomorphicFunctions ℂ U'), ∀ z ∈ ball (0 : ℂ) 1,
      harmonicBlochWeight α (fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D)) z ≤
        r * ‖D‖ := fun D z hz ↦ by
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_of_hasDerivAt (hderiv_comp D z hz),
      planarWirtingerDerivBar_of_hasDerivAt (hderiv_comp D z hz), norm_zero, add_zero, norm_mul,
      Complex.norm_of_nonneg hr0]
    have hpow : (1 - ‖z‖ ^ 2) ^ α ≤ 1 :=
      Real.rpow_le_one (one_sub_norm_sq_pos hz).le (by nlinarith [sq_nonneg ‖z‖]) hα
    calc (1 - ‖z‖ ^ 2) ^ α * (‖extend D ((r : ℂ) * z)‖ * r)
        ≤ 1 * (‖D‖ * r) :=
          mul_le_mul hpow (mul_le_mul_of_nonneg_right (norm_extend_apply_le D _) hr0)
            (by positivity) zero_le_one
      _ = r * ‖D‖ := by ring
  let toHB : boundedHolomorphicFunctions ℂ U' → HarmonicBlochSpace α := fun D ↦
    mkOfHarmonicOnNhd α (fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D)) (hharm D)
      (satisfiesHarmonicBlochBound_iff.mpr ⟨r * ‖D‖, hwt D⟩)
  LinearMap.mkContinuous
    { toFun := toHB
      map_add' := fun D₁ D₂ ↦ ext_on_ball fun z hz ↦ by
        have hm (X : boundedHolomorphicFunctions ℂ U') :
            toHB X z = wedgeIntegral 0 ((r : ℂ) * z) (extend X) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (D₁ + D₂), add_apply, hm D₁, hm D₂]
        exact wedgeIntegral_extend_add D₁ D₂ (hmaps z hz)
      map_smul' := fun c D ↦ ext_on_ball fun z hz ↦ by
        have hm (X : boundedHolomorphicFunctions ℂ U') :
            toHB X z = wedgeIntegral 0 ((r : ℂ) * z) (extend X) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (c • D), smul_apply, hm D, RingHom.id_apply]
        exact wedgeIntegral_extend_smul c D ((r : ℂ) * z) }
    r
    (fun D ↦ by
      have h0 : toHB D 0 = 0 := by
        dsimp only [toHB]
        rw [mkOfHarmonicOnNhd_of_mem _ _ _ _ (mem_ball_self one_pos), mul_zero]
        simp [wedgeIntegral]
      have hsem : (toHB D).seminorm ≤ r * ‖D‖ := by
        refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
        have hcongr : EqOn (toHB D) (fun x ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D))
            (ball (0 : ℂ) 1) := fun _ hw ↦ mkOfHarmonicOnNhd_of_mem _ _ _ _ hw
        rw [harmonicBlochWeight_congr α hcongr hz]
        exact hwt D z hz
      change ‖toHB D 0‖ + (toHB D).seminorm ≤ r * ‖D‖
      rw [h0, norm_zero, zero_add]
      exact hsem)

private lemma reconstructWedgeCLM_apply_of_mem {α : ℝ} (hα : 0 ≤ α) {r r₁ : ℝ} (hr0 : 0 ≤ r)
    (hrr₁ : r < r₁) (hr₁1 : r₁ < 1)
    (D : boundedHolomorphicFunctions ℂ ⟨ball (0 : ℂ) r₁, isOpen_ball⟩)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reconstructWedgeCLM hα hr0 hrr₁ hr₁1 D z =
      wedgeIntegral 0 ((r : ℂ) * z) (extend D) := by
  dsimp only [reconstructWedgeCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_of_mem _ _ _ _ hz

/-- For `α > 0` and `0 ≤ r < 1`, the radial dilation operator `radialDilationCLM hα.le hr0 hr1`
on `HarmonicBlochSpace α` is a compact operator. -/
theorem isCompactOperator_radialDilationCLM {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : IsCompactOperator (radialDilationCLM hα.le hr0 hr1) := by
  let r₁ : ℝ := (1 + r) / 2
  let R : ℝ := (1 + r₁) / 2
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp [R, r₁]; linarith
  have hR1 : R < 1 := by dsimp [R, r₁]; linarith
  have hr₁1 : r₁ < 1 := hr₁R.trans hR1
  have hR0 : 0 < R := by dsimp [R, r₁]; linarith
  let U : Opens ℂ := ⟨ball (0 : ℂ) R, isOpen_ball⟩
  let U' : Opens ℂ := ⟨ball (0 : ℂ) r₁, isOpen_ball⟩
  have hU'U : U' ≤ U := ball_subset_ball hr₁R.le
  let T₀ : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    (constCLM α).comp (evalCLM (mem_ball_self one_pos))
  let extD : HarmonicBlochSpace α →L[ℂ] boundedHolomorphicFunctions ℂ U :=
    extractDerivCLM α hα.le hR0 hR1
  let recW : boundedHolomorphicFunctions ℂ U' →L[ℂ] HarmonicBlochSpace α :=
    reconstructWedgeCLM hα.le hr0 hrr₁ hr₁1
  let T₁ : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    recW.comp ((restrict hU'U).comp extD)
  let T₂ : HarmonicBlochSpace α → HarmonicBlochSpace α :=
    fun f ↦ conjMap α (T₁ (conjMap α f))
  have hT₀ : IsCompactOperator T₀ :=
    (isCompactOperator_of_locallyCompactSpace_dom
      (evalCLM (α := α) (mem_ball_self one_pos))).clm_comp (constCLM α)
  have hrest : IsCompactOperator (restrict (E := ℂ) hU'U) :=
    isCompactOperator_restrict (isCompact_closedBall (0 : ℂ) r₁) Metric.ball_subset_closedBall
      (closedBall_subset_ball hr₁R)
  have hT₁ : IsCompactOperator T₁ := (hrest.comp_clm extD).clm_comp recW
  have hT₂ : IsCompactOperator T₂ :=
    (hT₁.comp_clm (conjMap α : HarmonicBlochSpace α →SL[starRingEnd ℂ] HarmonicBlochSpace α)
      ).continuous_comp (conjMap α).continuous
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) r₁ := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hT₁_wirt : ∀ (g : HarmonicBlochSpace α), ∀ z ∈ ball (0 : ℂ) 1,
      planarWirtingerDeriv (T₁ g) z = (r : ℂ) * planarWirtingerDeriv g ((r : ℂ) * z) ∧
        planarWirtingerDerivBar (T₁ g) z = 0 := fun g z hz ↦ by
    let D' : boundedHolomorphicFunctions ℂ U' := restrict hU'U (extD g)
    have hD'z : extend D' ((r : ℂ) * z) = planarWirtingerDeriv g ((r : ℂ) * z) := by
      have hrz_U' : (r : ℂ) * z ∈ (U' : Set ℂ) := hmaps z hz
      rw [extend_apply D' ⟨(r : ℂ) * z, hrz_U'⟩, restrict_apply hU'U (extD g) ⟨_, hrz_U'⟩]
      exact extractDerivCLM_apply_coe α hα.le hR0 hR1 g _
    have hev : (T₁ g : ℂ → ℂ) =ᶠ[𝓝 z]
        fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D') :=
      eventuallyEq_on_ball
        (fun _ hw ↦ reconstructWedgeCLM_apply_of_mem hα.le hr0 hrr₁ hr₁1 D' hw) hz
    have hderiv_comp : HasDerivAt (fun x : ℂ ↦ wedgeIntegral 0 ((r : ℂ) * x) (extend D'))
        (extend D' ((r : ℂ) * z) * (r : ℂ)) z :=
      ((differentiableOn_extend D').isConservativeOn.hasDerivAt_wedgeIntegral
        (differentiableOn_extend D').continuousOn (hmaps z hz)).comp z
        (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
    rw [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      planarWirtingerDeriv_of_hasDerivAt hderiv_comp,
      planarWirtingerDerivBar_of_hasDerivAt hderiv_comp, hD'z, mul_comm]
    exact ⟨rfl, rfl⟩
  have hT₁_zero : ∀ g : HarmonicBlochSpace α, T₁ g 0 = 0 := fun g ↦ by
    rw [show T₁ g = recW (restrict hU'U (extD g)) from rfl,
      reconstructWedgeCLM_apply_of_mem hα.le hr0 hrr₁ hr₁1 _ (mem_ball_self one_pos), mul_zero]
    simp [wedgeIntegral]
  have heq : (⇑(radialDilationCLM hα.le hr0 hr1)) = ⇑T₀ + ⇑T₁ + T₂ := by
    funext f
    simp only [Pi.add_apply]
    have hT₀_eq : T₀ f = const α (f 0) := by
      simp [T₀, constCLM_apply]
    have hdiff_zero : (radialDilationCLM hα.le hr0 hr1 f - (T₀ f + T₁ f + T₂ f)) 0 = 0 := by
      rw [sub_apply, add_apply, add_apply, radialDilationCLM_apply_zero, hT₀_eq,
        const_apply_of_mem α (f 0) (mem_ball_self one_pos)]
      have hT₂0 : T₂ f 0 = 0 := by
        change star (T₁ (conjMap α f) 0) = 0
        rw [hT₁_zero, star_zero]
      rw [hT₁_zero f, hT₂0]; ring
    have hdiff_sem : (radialDilationCLM hα.le hr0 hr1 f - (T₀ f + T₁ f + T₂ f)).seminorm = 0 := by
      refine le_antisymm ((seminorm_le_iff _).mpr fun z hz ↦ ?_) (seminorm_nonneg _)
      have hrz_ball : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := radial_mul_mem_ball hr0 hr1.le hz
      have hT₀_d : planarWirtingerDeriv (T₀ f) z = 0 := by
        rw [hT₀_eq, (eventuallyEq_on_ball (fun _ hw ↦ const_apply_of_mem α (f 0) hw)
          hz).planarWirtingerDeriv, planarWirtingerDeriv_const]
      have hT₀_b : planarWirtingerDerivBar (T₀ f) z = 0 := by
        rw [hT₀_eq, (eventuallyEq_on_ball (fun _ hw ↦ const_apply_of_mem α (f 0) hw)
          hz).planarWirtingerDerivBar, planarWirtingerDerivBar_const]
      have hT₂_diff : DifferentiableAt ℝ (T₁ (conjMap α f)) z :=
        (T₁ (conjMap α f)).differentiableAt_real hz
      have hT₂_fun : (T₂ f : ℂ → ℂ) = fun w ↦ star (T₁ (conjMap α f) w) :=
        funext fun w ↦ conjMap_apply α (T₁ (conjMap α f)) w
      have hT₂_d : planarWirtingerDeriv (T₂ f) z = 0 := by
        rw [hT₂_fun, planarWirtingerDeriv_conj_of_differentiableAt hT₂_diff,
          (hT₁_wirt (conjMap α f) z hz).2, star_zero]
      have hT₂_b : planarWirtingerDerivBar (T₂ f) z =
          (r : ℂ) * planarWirtingerDerivBar f ((r : ℂ) * z) := by
        rw [hT₂_fun, planarWirtingerDerivBar_conj_of_differentiableAt hT₂_diff,
          (hT₁_wirt (conjMap α f) z hz).1]
        have hcf : (conjMap α f : ℂ → ℂ) = fun w ↦ star (f w) :=
          funext fun w ↦ conjMap_apply α f w
        rw [hcf, planarWirtingerDeriv_conj_of_differentiableAt (f.differentiableAt_real hrz_ball),
          star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
      have hsum_d : planarWirtingerDeriv (⇑(T₀ f + T₁ f + T₂ f)) z =
          (r : ℂ) * planarWirtingerDeriv f ((r : ℂ) * z) := by
        change planarWirtingerDeriv (fun w ↦ (T₀ f + T₁ f) w + T₂ f w) z = _
        rw [planarWirtingerDeriv_add ((T₀ f + T₁ f).differentiableAt_real hz)
            ((T₂ f).differentiableAt_real hz),
          show (⇑(T₀ f + T₁ f) : ℂ → ℂ) = fun w ↦ T₀ f w + T₁ f w from rfl,
          planarWirtingerDeriv_add ((T₀ f).differentiableAt_real hz)
            ((T₁ f).differentiableAt_real hz),
          hT₀_d, (hT₁_wirt f z hz).1, hT₂_d, zero_add, add_zero]
      have hsum_b : planarWirtingerDerivBar (⇑(T₀ f + T₁ f + T₂ f)) z =
          (r : ℂ) * planarWirtingerDerivBar f ((r : ℂ) * z) := by
        change planarWirtingerDerivBar (fun w ↦ (T₀ f + T₁ f) w + T₂ f w) z = _
        rw [planarWirtingerDerivBar_add ((T₀ f + T₁ f).differentiableAt_real hz)
            ((T₂ f).differentiableAt_real hz),
          show (⇑(T₀ f + T₁ f) : ℂ → ℂ) = fun w ↦ T₀ f w + T₁ f w from rfl,
          planarWirtingerDerivBar_add ((T₀ f).differentiableAt_real hz)
            ((T₁ f).differentiableAt_real hz),
          hT₀_b, (hT₁_wirt f z hz).2, hT₂_b, zero_add, zero_add]
      rw [harmonicBlochWeight_apply,
        show (⇑(radialDilationCLM hα.le hr0 hr1 f - (T₀ f + T₁ f + T₂ f)) : ℂ → ℂ) =
          fun w ↦ radialDilationCLM hα.le hr0 hr1 f w - (T₀ f + T₁ f + T₂ f) w from rfl,
        planarWirtingerDeriv_fun_sub
          ((radialDilationCLM hα.le hr0 hr1 f).differentiableAt_real hz)
          ((T₀ f + T₁ f + T₂ f).differentiableAt_real hz),
        planarWirtingerDerivBar_fun_sub
          ((radialDilationCLM hα.le hr0 hr1 f).differentiableAt_real hz)
          ((T₀ f + T₁ f + T₂ f).differentiableAt_real hz),
        planarWirtingerDeriv_radialDilationCLM_of_mem hα.le hr0 hr1 f hz,
        planarWirtingerDerivBar_radialDilationCLM_of_mem hα.le hr0 hr1 f hz,
        hsum_d, hsum_b, sub_self, sub_self, norm_zero, add_zero, mul_zero]
    have hconst := eq_const_of_seminorm_eq_zero hdiff_sem
    rw [hdiff_zero] at hconst
    have hcz : const α (0 : ℂ) = 0 := ext_on_ball fun z hz ↦ by simp [hz]
    exact sub_eq_zero.mp (hconst.trans hcz)
  rw [heq]
  exact (hT₀.add hT₁).add hT₂

/-- For `α > 0` and `0 ≤ r < 1`, the restricted radial dilation operator
`littleRadialDilationCLM hα hr0 hr1` on `LittleHarmonicBlochSpace α` is a compact operator. -/
theorem isCompactOperator_littleRadialDilationCLM {α : ℝ} (hα : 0 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : IsCompactOperator (littleRadialDilationCLM hα hr0 hr1) := by
  have hcomp : IsCompactOperator
      (⇑(radialDilationCLM hα.le hr0 hr1) ∘ ⇑(littleHarmonicBlochSubmodule α).subtypeL) :=
    (isCompactOperator_radialDilationCLM hα hr0 hr1).comp_clm
      (littleHarmonicBlochSubmodule α).subtypeL
  have hcod := hcomp.codRestrict
    (fun f ↦ radialDilationCLM_mem_littleHarmonicBlochSubmodule hα hr0 hr1 f.val)
    (isClosed_littleHarmonicBlochSubmodule α)
  have heq : (⇑(littleRadialDilationCLM hα hr0 hr1)) = Set.codRestrict
      (⇑(radialDilationCLM hα.le hr0 hr1) ∘ ⇑(littleHarmonicBlochSubmodule α).subtypeL)
      (littleHarmonicBlochSubmodule α)
      (fun f ↦ radialDilationCLM_mem_littleHarmonicBlochSubmodule hα hr0 hr1 f.val) := by
    funext f; rfl
  rw [heq]
  exact hcod

end Compactness

end HarmonicBlochSpace

end Complex

end

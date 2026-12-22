module

public import PaperLib.Analysis.Complex.HarmonicBloch.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Banach-Space Structure, Growth Bounds, Splittings, and Composition on $\mathcal{HB}(\alpha)$

Establishes the analytic and Banach-space properties of `Complex.HarmonicBlochSpace α` and
`Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α`: radial growth bounds, completeness,
continuous point and Wirtinger derivative evaluation functionals, holomorphic splitting
$h + \bar g$, analyticity of the Wirtinger derivatives, membership of harmonic monomials in
$\mathcal{HB}_0(\alpha)$ for $\alpha > 0$, composition invariance with holomorphic self-maps of
the unit disc, and boundedness of composition operators $C_\varphi$ for $\alpha \ge 1$.

## Main declarations

* `Complex.HarmonicBlochSpace.norm_sub_rad_le_integral_of_contDiffOn`,
  `Complex.HarmonicBlochSpace.norm_sub_zero_le_integral_seminorm`,
  `Complex.HarmonicBlochSpace.norm_apply_le_of_mem_closedBall`,
  `Complex.HarmonicBlochSpace.norm_sub_zero_le_log_mul_seminorm`,
  `Complex.HarmonicBlochSpace.norm_apply_le_log_mul_norm`,
  `Complex.HarmonicBlochSpace.norm_sub_zero_le_rpow_mul_seminorm`,
  `Complex.HarmonicBlochSpace.norm_sub_rad_le_of_lt_one`,
  `Complex.HarmonicBlochSpace.norm_apply_le_of_lt_one`:
  radial integral and pointwise growth estimates for functions in `HarmonicBlochSpace α`.
* `Complex.HarmonicBlochSpace.exists_analyticOnNhd_add_conj`,
  `Complex.HarmonicBlochSpace.analyticOnNhd_planarWirtingerDeriv`,
  `Complex.HarmonicBlochSpace.analyticOnNhd_conj_planarWirtingerDerivBar`,
  `Complex.HarmonicBlochSpace.monomial_mem_littleHarmonicBlochSubmodule`,
  `Complex.HarmonicBlochSpace.conjMonomial_mem_littleHarmonicBlochSubmodule`,
  `Complex.HarmonicBlochSpace.symmMonomial_mem_littleHarmonicBlochSubmodule`:
  canonical splitting $f = h + \bar g$ with $h(0) = 0$, holomorphicity of $f_z$ and
  $\overline{f_{\bar z}}$, and little Bloch membership of harmonic monomials for $\alpha > 0$.
* `Complex.harmonicOnNhd_comp_analyticOnNhd`,
  `Complex.planarWirtingerDeriv_comp_of_differentiableAt_right`,
  `Complex.planarWirtingerDerivBar_comp_of_differentiableAt_right`,
  `Complex.harmonicBlochWeight_comp_of_differentiableAt`:
  holomorphic pullback of planar harmonicity and Wirtinger chain rules.
* `Complex.HarmonicBlochSpace.evalCLM`, `Complex.HarmonicBlochSpace.wirtingerDerivEvalCLM`,
  `Complex.HarmonicBlochSpace.conjWirtingerDerivEvalCLM`,
  `Complex.HarmonicBlochSpace.instCompleteSpace`,
  `Complex.HarmonicBlochSpace.instCompleteSpaceLittleHarmonicBlochSpace`:
  bounded evaluation functionals and Banach-space completeness of $\mathcal{HB}(\alpha)$ and
  $\mathcal{HB}_0(\alpha)$.
* `Complex.HarmonicBlochSpace.compCLMOfBound`,
  `Complex.one_sub_norm_sq_div_one_sub_norm_sq_comp_le`,
  `Complex.rpow_mul_norm_deriv_comp_le_of_one_le`,
  `Complex.HarmonicBlochSpace.compCLMOfOneLe`:
  Schwarz–Pick weight distortion bounds and bounded composition operators for $\alpha \ge 1$.

## References

* Y. Estaremi, S. Esmaeili, A. Ebadian, *Essential norm of composition operators Harmonic Bloch
  spaces*, arXiv:2202.04326 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

/-- Scalar multiplication rule for `Complex.planarWirtingerDeriv`. -/
lemma planarWirtingerDeriv_const_mul_apply (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul_field c]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- Scalar multiplication rule for `Complex.planarWirtingerDerivBar`. -/
lemma planarWirtingerDerivBar_const_mul_apply (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  change TauCeti.conjWirtingerDeriv (c • f) z 1 = c * planarWirtingerDerivBar f z
  rw [TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, planarWirtingerDerivBar_apply]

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

private lemma harmonicOnNhd_of_re_im {g : ℂ → ℂ}
    (hre : HarmonicOnNhd (Complex.reCLM ∘ g) (ball (0 : ℂ) 1))
    (him : HarmonicOnNhd (Complex.imCLM ∘ g) (ball (0 : ℂ) 1)) :
    HarmonicOnNhd g (ball (0 : ℂ) 1) := by
  have h1 : HarmonicOnNhd (fun z ↦ (Complex.ofRealCLM ((Complex.reCLM ∘ g) z) +
      I * Complex.ofRealCLM ((Complex.imCLM ∘ g) z))) (ball (0 : ℂ) 1) :=
    (hre.comp_CLM Complex.ofRealCLM).add
      ((him.comp_CLM Complex.ofRealCLM).comp_CLM
        ((ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ))
  refine fun z hz ↦ (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ ?_)).mpr (h1 z hz)
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  rw [mul_comm I, Complex.re_add_im]

private lemma continuousOn_radial_wirtinger {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hpath : ∀ t ∈ Icc a b, (t : ℂ) * w ∈ U) :
    ContinuousOn (fun t : ℝ ↦ ‖w‖ *
      (‖planarWirtingerDeriv g ((t : ℂ) * w)‖ + ‖planarWirtingerDerivBar g ((t : ℂ) * w)‖))
      (uIcc a b) := by
  have hfderiv_cont : ContinuousOn (fderiv ℝ g) U := fun z hz ↦
    (((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
      ).continuousWithinAt
  have hline : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (uIcc a b) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hcomp := hfderiv_cont.comp hline fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact hpath t ht
  have hd_cont : ContinuousOn (fun t : ℝ ↦ planarWirtingerDeriv g ((t : ℂ) * w)) (uIcc a b) := by
    have : (fun t : ℝ ↦ planarWirtingerDeriv g ((t : ℂ) * w)) = fun t : ℝ ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ g ((t : ℂ) * w) 1 - I * fderiv ℝ g ((t : ℂ) * w) I) :=
      funext fun t ↦ planarWirtingerDeriv_eq_fderiv g ((t : ℂ) * w)
    rw [this]
    exact continuousOn_const.mul ((hcomp.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hcomp.clm_apply continuousOn_const)))
  have hdb_cont : ContinuousOn (fun t : ℝ ↦ planarWirtingerDerivBar g ((t : ℂ) * w))
      (uIcc a b) := by
    have : (fun t : ℝ ↦ planarWirtingerDerivBar g ((t : ℂ) * w)) = fun t : ℝ ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ g ((t : ℂ) * w) 1 + I * fderiv ℝ g ((t : ℂ) * w) I) :=
      funext fun t ↦ planarWirtingerDerivBar_eq_fderiv g ((t : ℂ) * w)
    rw [this]
    exact continuousOn_const.mul ((hcomp.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hcomp.clm_apply continuousOn_const)))
  exact continuousOn_const.mul (hd_cont.norm.add hdb_cont.norm)

private lemma norm_sub_mul_le_integral_of_contDiffOn {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {a b : ℝ} (hab : a ≤ b) {w : ℂ}
    (hpath : ∀ t ∈ Icc a b, (t : ℂ) * w ∈ U) :
    ‖g ((b : ℂ) * w) - g ((a : ℂ) * w)‖ ≤
      ∫ t in a..b, ‖w‖ *
        (‖planarWirtingerDeriv g ((t : ℂ) * w)‖ + ‖planarWirtingerDerivBar g ((t : ℂ) * w)‖) := by
  let γ' : ℝ → ℂ := fun t ↦ fderiv ℝ g ((t : ℂ) * w) w
  have hfderiv_cont : ContinuousOn (fderiv ℝ g) U := fun z hz ↦
    (((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
      ).continuousWithinAt
  have hline_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * w) (uIcc a b) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hγ'_cont : ContinuousOn γ' (uIcc a b) :=
    (hfderiv_cont.comp hline_cont fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; exact hpath t ht).clm_apply continuousOn_const
  have hftc : ∫ t in a..b, γ' t = g ((b : ℂ) * w) - g ((a : ℂ) * w) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ g ((t : ℂ) * w))
      (fun t ht ↦ ?_) hγ'_cont.intervalIntegrable
    rw [uIcc_of_le hab] at ht
    have hg_at : DifferentiableAt ℝ g ((t : ℂ) * w) :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hpath t ht))
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const w
    exact hg_at.hasFDerivAt.comp_hasDerivAt t hline
  have hbd : ∀ t ∈ Icc a b, ‖γ' t‖ ≤
      ‖w‖ * (‖planarWirtingerDeriv g ((t : ℂ) * w)‖ +
        ‖planarWirtingerDerivBar g ((t : ℂ) * w)‖) := by
    intro t _
    dsimp only [γ']
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    ring
  have hrhs_cont := continuousOn_radial_wirtinger hU hg hab hpath
  calc ‖g ((b : ℂ) * w) - g ((a : ℂ) * w)‖
      = ‖∫ t in a..b, γ' t‖ := by rw [hftc]
    _ ≤ ∫ t in a..b, ‖γ' t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, ‖w‖ *
          (‖planarWirtingerDeriv g ((t : ℂ) * w)‖ +
            ‖planarWirtingerDerivBar g ((t : ℂ) * w)‖) :=
        intervalIntegral.integral_mono_on hab hγ'_cont.norm.intervalIntegrable
          hrhs_cont.intervalIntegrable hbd

private lemma rpow_neg_le_max_real (α : ℝ) {R t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) (hR1 : R < 1) :
    (1 - t ^ 2) ^ (-α) ≤ max 1 ((1 - R ^ 2) ^ (-α)) := by
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  have h1t_le : 1 - R ^ 2 ≤ 1 - t ^ 2 := by nlinarith
  rcases le_or_gt 0 α with hα0 | hα0
  · exact (Real.rpow_le_rpow_of_nonpos h1R h1t_le (by linarith)).trans (le_max_right _ _)
  · exact (Real.rpow_le_one (by linarith) (by nlinarith [sq_nonneg t]) (by linarith)).trans
      (le_max_left _ _)

end PrivateHelpers

/-! ### Holomorphic Pullback and Wirtinger Composition Chain Rules -/

section CompositionChainRule

/-- If `g : ℂ → ℂ` is harmonic on `Metric.ball (0 : ℂ) 1` and `φ : ℂ → ℂ` is complex
differentiable on `Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into itself, then
`g ∘ φ` is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_comp_analyticOnNhd {g φ : ℂ → ℂ}
    (hg : HarmonicOnNhd g (ball (0 : ℂ) 1))
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (g ∘ φ) (ball (0 : ℂ) 1) := by
  obtain ⟨h₁, h₂, hh₁, hh₂, _, hdecomp⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hg
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ_diff.analyticOnNhd isOpen_ball
  have hcomp_harm : HarmonicOnNhd (fun z ↦ h₁ (φ z) + conj (h₂ (φ z))) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_add_conj_of_analyticOnNhd (hh₁.comp hφ_an hφ_maps) (hh₂.comp hφ_an hφ_maps)
  intro z hz
  refine (harmonicAt_congr_nhds ?_).mpr (hcomp_harm z hz)
  have hcont : ContinuousAt φ z :=
    hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  filter_upwards [hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (hφ_maps hz))] with w hw
  exact hdecomp (φ w) hw

/-- Holomorphic-right Wirtinger chain rule for `∂_z`: if `g` is `ℝ`-differentiable at `φ z` and
`φ` is `ℂ`-differentiable at `z`, then
`∂_z (g ∘ φ)(z) = ∂_z g(φ z) * deriv φ z`. -/
theorem planarWirtingerDeriv_comp_of_differentiableAt_right {g φ : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    planarWirtingerDeriv (g ∘ φ) z = planarWirtingerDeriv g (φ z) * deriv φ z := by
  rw [planarWirtingerDeriv_comp hg (hφ.restrictScalars ℝ),
    planarWirtingerDeriv_of_differentiableAt hφ, planarWirtingerDerivBar_of_differentiableAt hφ,
    map_zero, mul_zero, add_zero]

/-- Holomorphic-right Wirtinger chain rule for `∂_{\bar z}`: if `g` is `ℝ`-differentiable at
`φ z` and `φ` is `ℂ`-differentiable at `z`, then
`∂_{\bar z} (g ∘ φ)(z) = ∂_{\bar z} g(φ z) * conj (deriv φ z)`. -/
theorem planarWirtingerDerivBar_comp_of_differentiableAt_right {g φ : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    planarWirtingerDerivBar (g ∘ φ) z = planarWirtingerDerivBar g (φ z) * conj (deriv φ z) := by
  rw [planarWirtingerDerivBar_comp hg (hφ.restrictScalars ℝ),
    planarWirtingerDeriv_of_differentiableAt hφ, planarWirtingerDerivBar_of_differentiableAt hφ,
    mul_zero, zero_add]

/-- Composition formula for `Complex.harmonicBlochWeight` under a map `φ` complex differentiable
at `z` when `g` is `ℝ`-differentiable at `φ z`. -/
theorem harmonicBlochWeight_comp_of_differentiableAt (α : ℝ) {g φ : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    harmonicBlochWeight α (g ∘ φ) z =
      (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ *
        (‖planarWirtingerDeriv g (φ z)‖ + ‖planarWirtingerDerivBar g (φ z)‖) := by
  rw [harmonicBlochWeight_apply, planarWirtingerDeriv_comp_of_differentiableAt_right hg hφ,
    planarWirtingerDerivBar_comp_of_differentiableAt_right hg hφ, norm_mul, norm_mul,
    Complex.norm_conj]
  ring

/-- Weighted ratio composition formula for `Complex.harmonicBlochWeight` when
`φ z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicBlochWeight_comp_eq_div_mul (α : ℝ) {g φ : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℂ φ z)
    (hφz : φ z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (g ∘ φ) z =
      ((1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖) *
        harmonicBlochWeight α g (φ z) := by
  have hden : (1 - ‖φ z‖ ^ 2) ^ α ≠ 0 :=
    (Real.rpow_pos_of_pos (one_sub_norm_sq_pos hφz) α).ne'
  rw [harmonicBlochWeight_comp_of_differentiableAt α hg hφ, harmonicBlochWeight_apply]
  field_simp [hden]

end CompositionChainRule

namespace HarmonicBlochSpace

/-! ### 1. Radial FTC and Growth Estimates -/

section GrowthEstimates

variable {α : ℝ}

/-- Radial fundamental theorem of calculus estimate for `ContDiffOn ℝ 1` functions on
`Metric.ball (0 : ℂ) 1`. -/
theorem norm_sub_rad_le_integral_of_contDiffOn {g : ℂ → ℂ} (hg : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖g ((b : ℂ) * z) - g ((a : ℂ) * z)‖ ≤
      ∫ t in a..b, ‖z‖ *
        (‖planarWirtingerDeriv g ((t : ℂ) * z)‖ + ‖planarWirtingerDerivBar g ((t : ℂ) * z)‖) := by
  refine norm_sub_mul_le_integral_of_contDiffOn isOpen_ball hg hab fun t ht ↦ ?_
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (ha.trans ht.1)]
  calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (ht.2.trans hb) (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

/-- Radial integral growth estimate for every `f : HarmonicBlochSpace α` and `z ∈ ball 0 1`. -/
theorem norm_sub_zero_le_integral_seminorm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α)) * f.seminorm := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by rw [norm_div, Complex.norm_of_nonneg hzr.le, div_self hzr.ne']
  have hpath : ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
    exact ht.2.trans_lt hz1
  have hftc := norm_sub_mul_le_integral_of_contDiffOn isOpen_ball
    (f.contDiffOn.of_le one_le_two) hzr.le hpath
  rw [Complex.ofReal_zero, zero_mul] at hftc
  have hend : (‖z‖ : ℂ) * u = z := by
    simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hzr.ne')]
  rw [hend] at hftc
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ‖u‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * u)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * u)‖))
      volume 0 ‖z‖ :=
    (continuousOn_radial_wirtinger isOpen_ball (f.contDiffOn.of_le one_le_two) hzr.le
      hpath).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-α) * f.seminorm)
      volume 0 ‖z‖ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hzr.le]
    exact (ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t ^ 2) (by fun_prop)
      fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2.trans_lt hz1])).mul continuousOn_const
  have hmono : ∫ t in (0 : ℝ)..‖z‖, ‖u‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * u)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * u)‖) ≤
      ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) * f.seminorm := by
    refine intervalIntegral.integral_mono_on hzr.le hint_lhs hint_rhs fun t ht ↦ ?_
    have hwt := f.harmonicBlochWeight_le_seminorm (hpath t ht)
    rw [harmonicBlochWeight_apply, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one] at hwt
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2.trans_lt hz1]
    have hpow_pos : 0 < (1 - t ^ 2) ^ α := Real.rpow_pos_of_pos hpos α
    rw [hu, one_mul, Real.rpow_neg hpos.le, inv_mul_eq_div, le_div_iff₀' hpow_pos]
    exact hwt
  calc ‖f z - f 0‖
      ≤ ∫ t in (0 : ℝ)..‖z‖, ‖u‖ *
          (‖planarWirtingerDeriv f ((t : ℂ) * u)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * u)‖) :=
        hftc
    _ ≤ ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) * f.seminorm := hmono
    _ = (∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α)) * f.seminorm :=
        intervalIntegral.integral_mul_const _ _

/-- Uniform pointwise growth bound on compact discs `Metric.closedBall (0 : ℂ) R` (`0 ≤ R < 1`). -/
theorem norm_apply_le_of_mem_closedBall (f : HarmonicBlochSpace α) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖f z‖ ≤ (1 + R * max 1 ((1 - R ^ 2) ^ (-α))) * ‖f‖ := by
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzR.trans_lt hR1)
  let M : ℝ := max 1 ((1 - R ^ 2) ^ (-α))
  have hM_nn : 0 ≤ M := by positivity
  have hint_le : ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) ≤ R * M := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-α)) (uIcc 0 ‖z‖) := by
      rw [uIcc_of_le (norm_nonneg z)]
      exact ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t ^ 2) (by fun_prop)
        fun t ht ↦ Or.inl (by nlinarith [ht.1, le_trans ht.2 hzR, hR1])
    have h1 : ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) ≤ ∫ _ in (0 : ℝ)..‖z‖, M :=
      intervalIntegral.integral_mono_on (norm_nonneg z) hcont.intervalIntegrable
        intervalIntegrable_const fun t ht ↦ rpow_neg_le_max_real α ht.1 (ht.2.trans hzR) hR1
    have h2 : ∫ _ in (0 : ℝ)..‖z‖, M = ‖z‖ * M := by simp [intervalIntegral.integral_const]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hzR hM_nn)
  have hsub := (f.norm_sub_zero_le_integral_seminorm hz_ball).trans
    (mul_le_mul_of_nonneg_right hint_le f.seminorm_nonneg)
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  rw [norm_eq_norm_zero_add_seminorm]
  nlinarith [norm_nonneg (f 0), f.seminorm_nonneg, mul_nonneg hR0 hM_nn]

private lemma integral_one_div_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..r, (1 - t ^ 2) ^ (-(1 : ℝ)) = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
        ((1 - t ^ 2) ^ (-(1 : ℝ))) t := by
    intro t ht
    rw [uIcc_of_le hr0] at ht
    have h1p : 1 + t ≠ 0 := by linarith [ht.1]
    have h1m : 1 - t ≠ 0 := by linarith [ht.2.trans_lt hr1]
    have hrat : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1m
    convert (hrat.log (div_ne_zero h1p h1m)).const_mul (1 / 2 : ℝ) using 1
    rw [Real.rpow_neg_one]
    field_simp [h1p, h1m, show 1 - t ^ 2 ≠ 0 by nlinarith [ht.1, ht.2.trans_lt hr1]]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hr0]
    exact ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t ^ 2) (by fun_prop)
      fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2.trans_lt hr1])))]
  simp

/-- Logarithmic interior growth bound for `α = 1`. -/
theorem norm_sub_zero_le_log_mul_seminorm (f : HarmonicBlochSpace 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) * f.seminorm := by
  have h := f.norm_sub_zero_le_integral_seminorm hz
  rwa [integral_one_div_one_sub_sq (norm_nonneg z) (mem_ball_zero_iff.mp hz)] at h

/-- Logarithmic norm bound for `α = 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_log_mul_norm (f : HarmonicBlochSpace 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * ‖f‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := mul_nonneg (by positivity)
    (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith [norm_nonneg z]))
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  have hsem : f.seminorm ≤ ‖f‖ := by
    rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
  nlinarith [f.norm_sub_zero_le_log_mul_seminorm hz, f.norm_apply_zero_le,
    mul_le_mul_of_nonneg_left hsem hlog]

/-- Power-type interior growth bound for `0 < α`, `α ≠ 1`. -/
theorem norm_sub_zero_le_rpow_mul_seminorm (hα0 : 0 < α) (hα1 : α ≠ 1) (f : HarmonicBlochSpace α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (((1 - ‖z‖) ^ (1 - α) - 1) / (α - 1)) * f.seminorm := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hint_le : ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) ≤
      ((1 - ‖z‖) ^ (1 - α) - 1) / (α - 1) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-α)) (uIcc 0 ‖z‖) := by
      rw [uIcc_of_le hz_nn]
      exact ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t ^ 2) (by fun_prop)
        fun t ht ↦ Or.inl (by nlinarith [ht.1, ht.2.trans_lt hz1])
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-α)) (uIcc 0 ‖z‖) := by
      rw [uIcc_of_le hz_nn]
      exact ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t) (by fun_prop)
        fun t ht ↦ Or.inl (by linarith [ht.2.trans_lt hz1])
    have hmono : ∫ t in (0 : ℝ)..‖z‖, (1 - t ^ 2) ^ (-α) ≤
        ∫ t in (0 : ℝ)..‖z‖, (1 - t) ^ (-α) :=
      intervalIntegral.integral_mono_on hz_nn hc1.intervalIntegrable hc2.intervalIntegrable
        fun t ht ↦ Real.rpow_le_rpow_of_nonpos (by linarith [ht.2.trans_lt hz1])
          (by nlinarith [ht.1, ht.2.trans_lt hz1]) (by linarith)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) ‖z‖,
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 - α) / (α - 1)) ((1 - t) ^ (-α)) t := by
      intro t ht
      rw [uIcc_of_le hz_nn] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2.trans_lt hz1]
      have hpow := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := 1 - α) (Or.inl hpos.ne')
      convert hpow.div_const (α - 1) using 1
      rw [show (1 - α) - 1 = -α by ring]
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      field_simp [hne]; ring
    have heval : ∫ t in (0 : ℝ)..‖z‖, (1 - t) ^ (-α) = ((1 - ‖z‖) ^ (1 - α) - 1) / (α - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc2.intervalIntegrable]
      simp [sub_div]
    exact hmono.trans_eq heval
  exact (f.norm_sub_zero_le_integral_seminorm hz).trans
    (mul_le_mul_of_nonneg_right hint_le f.seminorm_nonneg)

/-- Uniform radial oscillation bound for `0 < α < 1`. -/
theorem norm_sub_rad_le_of_lt_one (hα0 : 0 < α) (hα1 : α < 1) (f : HarmonicBlochSpace α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f ((r : ℂ) * z)‖ ≤ ((1 - r) ^ (1 - α) / (1 - α)) * f.seminorm := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [mul_zero, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
      f.seminorm_nonneg
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hftc := norm_sub_rad_le_integral_of_contDiffOn (f.contDiffOn.of_le one_le_two) hr0 hr1.le
    le_rfl hz
  rw [Complex.ofReal_one, one_mul] at hftc
  have hpath : ∀ t ∈ Icc r 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr0.trans ht.1)]
    nlinarith [ht.2, norm_nonneg z]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ‖z‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * z)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖))
      volume r 1 :=
    (continuousOn_radial_wirtinger isOpen_ball (f.contDiffOn.of_le one_le_two) hr1.le
      hpath).intervalIntegrable
  have hcont_int : ContinuousOn (fun t : ℝ ↦ ‖z‖ * (1 - t * ‖z‖) ^ (-α)) (uIcc r 1) := by
    rw [uIcc_of_le hr1.le]
    exact continuousOn_const.mul (ContinuousOn.rpow_const (f := fun t : ℝ ↦ 1 - t * ‖z‖)
      (by fun_prop) fun t ht ↦ Or.inl (by nlinarith [ht.2, hz1]))
  have hmono : ∫ t in r..1, ‖z‖ *
      (‖planarWirtingerDeriv f ((t : ℂ) * z)‖ + ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖) ≤
      ∫ t in r..1, ‖z‖ * (1 - t * ‖z‖) ^ (-α) * f.seminorm := by
    refine intervalIntegral.integral_mono_on hr1.le hint_lhs
      (hcont_int.mul continuousOn_const).intervalIntegrable fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := hr0.trans ht.1
    have hwt := f.harmonicBlochWeight_le_seminorm (hpath t ht)
    rw [harmonicBlochWeight_apply, norm_mul, Complex.norm_of_nonneg ht_nn] at hwt
    have htz_lt : t * ‖z‖ < 1 := by nlinarith [ht.2, hzr_pos]
    have h1tz2_pos : 0 < 1 - (t * ‖z‖) ^ 2 := by nlinarith [mul_nonneg ht_nn hzr_pos.le, htz_lt]
    have hle_wt : ‖planarWirtingerDeriv f ((t : ℂ) * z)‖ +
        ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖ ≤ (1 - (t * ‖z‖) ^ 2) ^ (-α) * f.seminorm := by
      rw [Real.rpow_neg h1tz2_pos.le, inv_mul_eq_div,
        le_div_iff₀' (Real.rpow_pos_of_pos h1tz2_pos α)]
      exact hwt
    have hrpow_le : (1 - (t * ‖z‖) ^ 2) ^ (-α) ≤ (1 - t * ‖z‖) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr htz_lt)
        (by nlinarith [mul_nonneg ht_nn hzr_pos.le, htz_lt]) (by linarith)
    calc ‖z‖ * (‖planarWirtingerDeriv f ((t : ℂ) * z)‖ +
          ‖planarWirtingerDerivBar f ((t : ℂ) * z)‖)
        ≤ ‖z‖ * ((1 - (t * ‖z‖) ^ 2) ^ (-α) * f.seminorm) :=
          mul_le_mul_of_nonneg_left hle_wt hzr_pos.le
      _ ≤ ‖z‖ * ((1 - t * ‖z‖) ^ (-α) * f.seminorm) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrpow_le f.seminorm_nonneg) hzr_pos.le
      _ = ‖z‖ * (1 - t * ‖z‖) ^ (-α) * f.seminorm := by ring
  have hderiv : ∀ t ∈ uIcc r 1,
      HasDerivAt (fun x : ℝ ↦ -(1 - x * ‖z‖) ^ (1 - α) / (1 - α))
        (‖z‖ * (1 - t * ‖z‖) ^ (-α)) t := by
    intro t ht
    rw [uIcc_of_le hr1.le] at ht
    have hpos : 0 < 1 - t * ‖z‖ := by nlinarith [ht.2, hz1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * ‖z‖) (-‖z‖) t := by
      convert ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1 using 1 <;> simp
    convert (hlin.rpow_const (p := 1 - α) (Or.inl hpos.ne')).neg.div_const (1 - α) using 1
    rw [show (1 - α) - 1 = -α by ring]
    have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    field_simp [hne]
  have heval : ∫ t in r..1, ‖z‖ * (1 - t * ‖z‖) ^ (-α) =
      ((1 - r * ‖z‖) ^ (1 - α) - (1 - ‖z‖) ^ (1 - α)) / (1 - α) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int.intervalIntegrable]
    simp only [one_mul]; ring
  have hsubadd : (1 - r * ‖z‖) ^ (1 - α) - (1 - ‖z‖) ^ (1 - α) ≤ (1 - r) ^ (1 - α) := by
    have h1 := Real.rpow_add_le_add_rpow (p := 1 - α) (a := 1 - ‖z‖) (b := (1 - r) * ‖z‖)
      (by linarith) (mul_nonneg (by linarith) hzr_pos.le) (by linarith) (by linarith)
    rw [show 1 - ‖z‖ + (1 - r) * ‖z‖ = 1 - r * ‖z‖ by ring] at h1
    have h2 : ((1 - r) * ‖z‖) ^ (1 - α) ≤ (1 - r) ^ (1 - α) :=
      Real.rpow_le_rpow (mul_nonneg (by linarith) hzr_pos.le)
        (by nlinarith [hr1, hz1]) (by linarith)
    linarith
  calc ‖f z - f ((r : ℂ) * z)‖
      ≤ ∫ t in r..1, ‖z‖ * (1 - t * ‖z‖) ^ (-α) * f.seminorm := hftc.trans hmono
    _ = (∫ t in r..1, ‖z‖ * (1 - t * ‖z‖) ^ (-α)) * f.seminorm :=
        intervalIntegral.integral_mul_const _ _
    _ = (((1 - r * ‖z‖) ^ (1 - α) - (1 - ‖z‖) ^ (1 - α)) / (1 - α)) * f.seminorm := by rw [heval]
    _ ≤ ((1 - r) ^ (1 - α) / (1 - α)) * f.seminorm :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsubadd (by linarith))
          f.seminorm_nonneg

/-- Uniform boundedness on `Metric.ball (0 : ℂ) 1` when `0 < α < 1`. -/
theorem norm_apply_le_of_lt_one (hα0 : 0 < α) (hα1 : α < 1) (f : HarmonicBlochSpace α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + 1 / (1 - α)) * ‖f‖ := by
  have hsub := f.norm_sub_rad_le_of_lt_one hα0 hα1 le_rfl one_pos hz
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Real.one_rpow] at hsub
  have htri : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
  have h1a : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one (by linarith)
  rw [norm_eq_norm_zero_add_seminorm]
  nlinarith [norm_nonneg (f 0), f.seminorm_nonneg]

end GrowthEstimates

/-! ### 2. Holomorphic Splitting, Analyticity, and Little Bloch Monomials -/

section SplittingAndMonomials

variable {α : ℝ}

/-- Every `f : HarmonicBlochSpace α` decomposes on `Metric.ball (0 : ℂ) 1` as
`f z = h z + conj (g z)` with `h, g` complex-analytic on `Metric.ball (0 : ℂ) 1`, `h 0 = 0`,
`h' = ∂_z f`, and `g' = conj ∘ ∂_{\bar z} f`. -/
theorem exists_analyticOnNhd_add_conj (f : HarmonicBlochSpace α) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv h z = planarWirtingerDeriv f z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv g z = conj (planarWirtingerDerivBar f z)) := by
  obtain ⟨h₀, g₀, hh₀, hg₀, _, hdecomp⟩ :=
    exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball f.harmonicOnNhd
  let h : ℂ → ℂ := fun z ↦ h₀ z - h₀ 0
  let g : ℂ → ℂ := fun z ↦ g₀ z + conj (h₀ 0)
  have hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh₀.sub analyticOnNhd_const
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg₀.add analyticOnNhd_const
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z) := fun z hz ↦ by
    rw [hdecomp z hz]
    simp [h, g]
  refine ⟨h, g, hh, hg, sub_self (h₀ 0), hsum, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := eventuallyEq_on_ball hsum hz
    rw [hev.planarWirtingerDeriv,
      planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt]
  · have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := eventuallyEq_on_ball hsum hz
    rw [hev.planarWirtingerDerivBar,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      conj_conj]

/-- For every `f : HarmonicBlochSpace α`, `planarWirtingerDeriv f` is complex-analytic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_planarWirtingerDeriv (f : HarmonicBlochSpace α) :
    AnalyticOnNhd ℂ (planarWirtingerDeriv f) (ball (0 : ℂ) 1) := by
  obtain ⟨h, _, hh, _, _, _, hd, _⟩ := f.exists_analyticOnNhd_add_conj
  exact hh.deriv.congr isOpen_ball fun z hz ↦ hd z hz

/-- For every `f : HarmonicBlochSpace α`, `z ↦ conj (planarWirtingerDerivBar f z)` is
complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_conj_planarWirtingerDerivBar (f : HarmonicBlochSpace α) :
    AnalyticOnNhd ℂ (fun z ↦ conj (planarWirtingerDerivBar f z)) (ball (0 : ℂ) 1) := by
  obtain ⟨_, g, _, hg, _, _, _, hd⟩ := f.exists_analyticOnNhd_add_conj
  exact hg.deriv.congr isOpen_ball fun z hz ↦ hd z hz

private lemma tendsto_one_sub_norm_sq_rpow_mul (hα : 0 < α) (n : ℕ) :
    Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α * (n : ℝ)) (Filter.comap norm (𝓝[<] (1 : ℝ)))
      (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ α * (n : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x ^ 2) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous (fun x : ℝ ↦ 1 - x ^ 2) := continuous_const.sub (continuous_pow 2)
      simpa using hcont.tendsto (1 : ℝ)
    have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    have h0 : (0 : ℝ) ^ α * (n : ℝ) = 0 := by rw [Real.zero_rpow hα.ne', zero_mul]
    rw [← h0]
    exact (((hrpow.tendsto.comp hsub).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
  exact h1.comp tendsto_comap

/-- For `α > 0`, every holomorphic monomial `z ↦ z ^ n` lies in `littleHarmonicBlochSubmodule α`. -/
theorem monomial_mem_littleHarmonicBlochSubmodule (hα : 0 < α) (n : ℕ) :
    monomial hα.le n ∈ littleHarmonicBlochSubmodule α := by
  rw [mem_littleHarmonicBlochSubmodule_iff, satisfiesLittleHarmonicBlochBound_iff_tendsto]
  refine squeeze_zero' ?_ ?_ (tendsto_one_sub_norm_sq_rpow_mul hα n)
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    exact harmonicBlochWeight_nonneg α _ (mem_ball_zero_iff.mpr hz.2)
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
    change harmonicBlochWeight α (monomial hα.le n) z ≤ (1 - ‖z‖ ^ 2) ^ α * (n : ℝ)
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_monomial_of_mem hα.le n hz_ball,
      planarWirtingerDerivBar_monomial_of_mem hα.le n hz_ball, norm_zero, add_zero, norm_mul,
      Complex.norm_natCast, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (one_sub_norm_sq_pos hz_ball).le α)
    have hpow : ‖z‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.2.le
    calc (n : ℝ) * ‖z‖ ^ (n - 1) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
      _ = n := mul_one _

/-- For `α > 0`, every antiholomorphic monomial `z ↦ (star z) ^ n` lies in
`littleHarmonicBlochSubmodule α`. -/
theorem conjMonomial_mem_littleHarmonicBlochSubmodule (hα : 0 < α) (n : ℕ) :
    conjMonomial hα.le n ∈ littleHarmonicBlochSubmodule α := by
  rw [mem_littleHarmonicBlochSubmodule_iff, satisfiesLittleHarmonicBlochBound_iff_tendsto]
  refine squeeze_zero' ?_ ?_ (tendsto_one_sub_norm_sq_rpow_mul hα n)
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    exact harmonicBlochWeight_nonneg α _ (mem_ball_zero_iff.mpr hz.2)
  · refine Filter.mem_comap.mpr ⟨Ico (-1) 1, Ico_mem_nhdsLT (by norm_num), fun z hz ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz.2
    change harmonicBlochWeight α (conjMonomial hα.le n) z ≤ (1 - ‖z‖ ^ 2) ^ α * (n : ℝ)
    rw [harmonicBlochWeight_apply, planarWirtingerDeriv_conjMonomial_of_mem hα.le n hz_ball,
      planarWirtingerDerivBar_conjMonomial_of_mem hα.le n hz_ball, norm_zero, zero_add, norm_mul,
      Complex.norm_natCast, norm_pow, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (one_sub_norm_sq_pos hz_ball).le α)
    have hpow : ‖z‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.2.le
    calc (n : ℝ) * ‖z‖ ^ (n - 1) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
      _ = n := mul_one _

/-- For `α > 0`, every symmetric harmonic monomial `z ↦ z ^ n + (star z) ^ n` lies in
`littleHarmonicBlochSubmodule α`. -/
theorem symmMonomial_mem_littleHarmonicBlochSubmodule (hα : 0 < α) (n : ℕ) :
    symmMonomial hα.le n ∈ littleHarmonicBlochSubmodule α := by
  rw [symmMonomial_def]
  exact Submodule.add_mem _ (monomial_mem_littleHarmonicBlochSubmodule hα n)
    (conjMonomial_mem_littleHarmonicBlochSubmodule hα n)

end SplittingAndMonomials

/-! ### 3. Bounded Evaluation Functionals and Completeness -/

section FunctionalsAndCompleteness

variable {α : ℝ}

/-- Pointwise evaluation bound for `f : HarmonicBlochSpace α` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + ‖z‖ * max 1 ((1 - ‖z‖ ^ 2) ^ (-α))) * ‖f‖ :=
  f.norm_apply_le_of_mem_closedBall (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    (mem_closedBall_zero_iff.mpr le_rfl)

/-- Continuous point evaluation functional `f ↦ f z` on `HarmonicBlochSpace α` for
`z ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def evalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : HarmonicBlochSpace α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 + ‖z‖ * max 1 ((1 - ‖z‖ ^ 2) ^ (-α)))
    (fun f ↦ f.norm_apply_le hz)

/-- Definitional unfolding of `HarmonicBlochSpace.evalCLM`. -/
lemma evalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : HarmonicBlochSpace α) :
    evalCLM hz f = f z :=
  rfl

/-- Pointwise evaluation of `HarmonicBlochSpace.evalCLM`. -/
@[simp, grind =]
lemma evalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : HarmonicBlochSpace α) :
    evalCLM hz f = f z :=
  rfl

/-- Operator-norm bound for `HarmonicBlochSpace.evalCLM`. -/
theorem norm_evalCLM_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM (α := α) hz‖ ≤ 1 + ‖z‖ * max 1 ((1 - ‖z‖ ^ 2) ^ (-α)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma norm_wirtinger_add_le_seminorm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ ≤
      (1 - ‖z‖ ^ 2) ^ (-α) * f.seminorm := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [Real.rpow_neg hpos.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hpos α)]
  exact f.harmonicBlochWeight_le_seminorm hz

/-- Seminorm bound on `‖planarWirtingerDeriv f z‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_planarWirtingerDeriv_le_seminorm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDeriv f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) * f.seminorm :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (f.norm_wirtinger_add_le_seminorm hz)

/-- Norm bound on `‖planarWirtingerDeriv f z‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_planarWirtingerDeriv_le (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDeriv f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) * ‖f‖ := by
  have hsem : f.seminorm ≤ ‖f‖ := by
    rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
  exact (f.norm_planarWirtingerDeriv_le_seminorm hz).trans
    (mul_le_mul_of_nonneg_left hsem (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _))

/-- Seminorm bound on `‖planarWirtingerDerivBar f z‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_planarWirtingerDerivBar_le_seminorm (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDerivBar f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) * f.seminorm :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (f.norm_wirtinger_add_le_seminorm hz)

/-- Norm bound on `‖planarWirtingerDerivBar f z‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_planarWirtingerDerivBar_le (f : HarmonicBlochSpace α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDerivBar f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) * ‖f‖ := by
  have hsem : f.seminorm ≤ ‖f‖ := by
    rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
  exact (f.norm_planarWirtingerDerivBar_le_seminorm hz).trans
    (mul_le_mul_of_nonneg_left hsem (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _))

/-- Continuous holomorphic Wirtinger derivative evaluation functional `f ↦ ∂_z f(z)` on
`HarmonicBlochSpace α` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def wirtingerDerivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HarmonicBlochSpace α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ planarWirtingerDeriv f z
      map_add' := fun f g ↦
        planarWirtingerDeriv_add (f.differentiableAt_real hz) (g.differentiableAt_real hz)
      map_smul' := fun c f ↦ planarWirtingerDeriv_const_mul_apply c f z }
    ((1 - ‖z‖ ^ 2) ^ (-α))
    (fun f ↦ f.norm_planarWirtingerDeriv_le hz)

/-- Definitional unfolding of `HarmonicBlochSpace.wirtingerDerivEvalCLM`. -/
lemma wirtingerDerivEvalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : HarmonicBlochSpace α) :
    wirtingerDerivEvalCLM hz f = planarWirtingerDeriv f z :=
  rfl

/-- Pointwise evaluation of `HarmonicBlochSpace.wirtingerDerivEvalCLM`. -/
@[simp, grind =]
lemma wirtingerDerivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : HarmonicBlochSpace α) :
    wirtingerDerivEvalCLM hz f = planarWirtingerDeriv f z :=
  rfl

/-- Operator-norm bound for `HarmonicBlochSpace.wirtingerDerivEvalCLM`. -/
theorem norm_wirtingerDerivEvalCLM_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖wirtingerDerivEvalCLM (α := α) hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _) _

/-- Continuous antiholomorphic Wirtinger derivative evaluation functional `f ↦ ∂_{\bar z} f(z)`
on `HarmonicBlochSpace α` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
noncomputable def conjWirtingerDerivEvalCLM {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HarmonicBlochSpace α →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ planarWirtingerDerivBar f z
      map_add' := fun f g ↦
        planarWirtingerDerivBar_add (f.differentiableAt_real hz) (g.differentiableAt_real hz)
      map_smul' := fun c f ↦ planarWirtingerDerivBar_const_mul_apply c f z }
    ((1 - ‖z‖ ^ 2) ^ (-α))
    (fun f ↦ f.norm_planarWirtingerDerivBar_le hz)

/-- Definitional unfolding of `HarmonicBlochSpace.conjWirtingerDerivEvalCLM`. -/
lemma conjWirtingerDerivEvalCLM_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : HarmonicBlochSpace α) :
    conjWirtingerDerivEvalCLM hz f = planarWirtingerDerivBar f z :=
  rfl

/-- Pointwise evaluation of `HarmonicBlochSpace.conjWirtingerDerivEvalCLM`. -/
@[simp, grind =]
lemma conjWirtingerDerivEvalCLM_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (f : HarmonicBlochSpace α) :
    conjWirtingerDerivEvalCLM hz f = planarWirtingerDerivBar f z :=
  rfl

/-- Operator-norm bound for `HarmonicBlochSpace.conjWirtingerDerivEvalCLM`. -/
theorem norm_conjWirtingerDerivEvalCLM_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖conjWirtingerDerivEvalCLM (α := α) hz‖ ≤ (1 - ‖z‖ ^ 2) ^ (-α) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _) _

private lemma rpow_neg_le_max_of_mem_closedBall (α : ℝ) {R : ℝ} (hR1 : R < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) :
    (1 - ‖z‖ ^ 2) ^ (-α) ≤ max 1 ((1 - R ^ 2) ^ (-α)) :=
  rpow_neg_le_max_real α (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) hR1

private lemma tendstoLocallyUniformlyOn_of_compact_bound {u : ℕ → HarmonicBlochSpace α}
    (hu : CauchySeq u) (F : ℕ → ℂ → ℂ)
    (hbd : ∀ R ∈ Ico (0 : ℝ) 1, ∃ C > 0, ∀ m n : ℕ, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖F m z - F n z‖ ≤ C * ‖u m - u n‖) :
    ∃ f_lim : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f_lim z))) ∧
      TendstoLocallyUniformlyOn F f_lim atTop (ball (0 : ℂ) 1) := by
  have hcauchy : ∀ z ∈ ball (0 : ℂ) 1, CauchySeq (fun n ↦ F n z) := fun z hz ↦ by
    obtain ⟨C, hC, hCb⟩ := hbd ‖z‖ ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hCb m n z (mem_closedBall_zero_iff.mpr le_rfl)).trans_lt <|
      (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn) hC).trans_eq
        (mul_div_cancel₀ ε hC.ne')
  let f_lim : ℂ → ℂ := fun z ↦ limUnder atTop (fun n ↦ F n z)
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ F n z) atTop (𝓝 (f_lim z)) := fun z hz ↦
    (hcauchy z hz).tendsto_limUnder
  refine ⟨f_lim, hpt, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr ?_⟩
  intro K hKsub hKcomp
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨z₀, hz₀, hmax⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
  obtain ⟨C, hC, hCb⟩ := hbd ‖z₀‖ ⟨norm_nonneg z₀, mem_ball_zero_iff.mp (hKsub hz₀)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / (2 * C)) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
  have hle : ∀ m ≥ N, dist (F m z) (F n z) ≤ C * (ε / (2 * C)) := fun m hm ↦ by
    rw [dist_eq_norm]
    exact (hCb m n z (mem_closedBall_zero_iff.mpr (hmax hz))).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hN m hm n hn).le) hC.le)
  exact ((le_of_tendsto ((hpt z (hKsub hz)).dist tendsto_const_nhds)
    (Filter.eventually_atTop.mpr ⟨N, hle⟩)).trans_eq (by field_simp [hC.ne'])).trans_lt
    (half_lt_self hε)

private lemma hasFDerivAt_of_segment_integral {g D B : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hD_cont : ContinuousAt D z) (hB_cont : ContinuousAt B z)
    (hD_ball : ContinuousOn D (ball z r)) (hB_ball : ContinuousOn B (ball z r))
    (hint : ∀ w ∈ ball z r, g w - g z = ∫ s in (0 : ℝ)..1,
      (D (z + (s : ℂ) * (w - z)) * (w - z) + conj (B (z + (s : ℂ) * (w - z))) * conj (w - z))) :
    HasFDerivAt g (((ContinuousLinearMap.mul ℂ ℂ (D z)).restrictScalars ℝ) +
      ((ContinuousLinearMap.mul ℂ ℂ (conj (B z))).restrictScalars ℝ).comp
        conjCLE.toContinuousLinearMap) z := by
  let L : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℂ ℂ (D z)).restrictScalars ℝ) +
    ((ContinuousLinearMap.mul ℂ ℂ (conj (B z))).restrictScalars ℝ).comp
      conjCLE.toContinuousLinearMap
  have hL_apply : ∀ v : ℂ, L v = D z * v + conj (B z) * conj v := fun v ↦ rfl
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δD, hδD_pos, hδD⟩ := Metric.tendsto_nhds_nhds.mp hD_cont.tendsto (ε / 4) (by positivity)
  obtain ⟨δB, hδB_pos, hδB⟩ := Metric.tendsto_nhds_nhds.mp hB_cont.tendsto (ε / 4) (by positivity)
  let δ : ℝ := min r (min δD δB)
  have hδ_pos : 0 < δ := lt_min hr (lt_min hδD_pos hδB_pos)
  refine eventually_of_mem (Metric.ball_mem_nhds z hδ_pos) fun w hw ↦ ?_
  have hw_r : w ∈ ball z r := (Metric.ball_subset_ball (min_le_left _ _)) hw
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, z + (s : ℂ) * (w - z) ∈ ball z δ := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs.1]
    have hlt : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
    calc s * ‖w - z‖ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖w - z‖ := one_mul _
      _ < δ := hlt
  have hseg_r : ∀ s ∈ Icc (0 : ℝ) 1, z + (s : ℂ) * (w - z) ∈ ball z r := fun s hs ↦
    (Metric.ball_subset_ball (min_le_left _ _)) (hseg s hs)
  let F : ℝ → ℂ := fun s ↦
    D (z + (s : ℂ) * (w - z)) * (w - z) + conj (B (z + (s : ℂ) * (w - z))) * conj (w - z)
  have hF_cont : ContinuousOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hline : ContinuousOn (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) (Icc 0 1) :=
      continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    exact ((hD_ball.comp hline hseg_r).mul continuousOn_const).add
      ((Complex.continuous_conj.comp_continuousOn (hB_ball.comp hline hseg_r)).mul
        continuousOn_const)
  have hsub_eq : g w - g z - L (w - z) = ∫ s in (0 : ℝ)..1, (F s - L (w - z)) := by
    rw [hint w hw_r, intervalIntegral.integral_sub hF_cont.intervalIntegrable
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
  have hbd_int : ‖g w - g z - L (w - z)‖ ≤ (ε / 2) * ‖w - z‖ := by
    have hmono : ∫ s in (0 : ℝ)..1, ‖F s - L (w - z)‖ ≤
        ∫ _ in (0 : ℝ)..1, (ε / 2) * ‖w - z‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hF_cont.sub continuousOn_const).norm.intervalIntegrable intervalIntegrable_const
        fun s hs ↦ ?_
      have hmem := hseg s hs
      have hmD : dist (D (z + (s : ℂ) * (w - z))) (D z) < ε / 4 :=
        hδD (mem_ball.mpr ((mem_ball.mp hmem).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))))
      have hmB : dist (B (z + (s : ℂ) * (w - z))) (B z) < ε / 4 :=
        hδB (mem_ball.mpr ((mem_ball.mp hmem).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))))
      have hdiff : F s - L (w - z) =
          (D (z + (s : ℂ) * (w - z)) - D z) * (w - z) +
            conj (B (z + (s : ℂ) * (w - z)) - B z) * conj (w - z) := by
        dsimp only [F]; rw [hL_apply, map_sub (starRingEnd ℂ) (B (z + (s : ℂ) * (w - z))) (B z)]
        ring
      rw [hdiff]
      have hn : ‖(D (z + (s : ℂ) * (w - z)) - D z) * (w - z) +
          conj (B (z + (s : ℂ) * (w - z)) - B z) * conj (w - z)‖ ≤
          (‖D (z + (s : ℂ) * (w - z)) - D z‖ + ‖B (z + (s : ℂ) * (w - z)) - B z‖) * ‖w - z‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; ring
      rw [dist_eq_norm] at hmD hmB
      exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    calc ‖g w - g z - L (w - z)‖
        = ‖∫ s in (0 : ℝ)..1, (F s - L (w - z))‖ := by rw [hsub_eq]
      _ ≤ ∫ s in (0 : ℝ)..1, ‖F s - L (w - z)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) * ‖w - z‖ := hmono
      _ = (ε / 2) * ‖w - z‖ := by simp [intervalIntegral.integral_const]
  change dist (‖w - z‖⁻¹ * ‖g w - g z - L (w - z)‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))]
  by_cases hwz : w = z
  · subst hwz; simpa using hε
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    calc ‖w - z‖⁻¹ * ‖g w - g z - L (w - z)‖
        ≤ ‖w - z‖⁻¹ * ((ε / 2) * ‖w - z‖) :=
          mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by field_simp [hpos.ne']
      _ < ε := half_lt_self hε

private lemma segment_ftc_of_cauchy {u : ℕ → HarmonicBlochSpace α} {g D B : ℂ → ℂ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)))
    (hD_loc : TendstoLocallyUniformlyOn (fun n z ↦ planarWirtingerDeriv (u n) z) D atTop
      (ball (0 : ℂ) 1))
    (hB_loc : TendstoLocallyUniformlyOn (fun n z ↦ conj (planarWirtingerDerivBar (u n) z)) B
      atTop (ball (0 : ℂ) 1))
    (hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1))
    (hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {r : ℝ} (hzr : ball z r ⊆ ball (0 : ℂ) 1)
    {w : ℂ} (hw : w ∈ ball z r) :
    g w - g z = ∫ s in (0 : ℝ)..1,
      (D (z + (s : ℂ) * (w - z)) * (w - z) + conj (B (z + (s : ℂ) * (w - z))) * conj (w - z)) := by
  let D_seq : ℕ → ℂ → ℂ := fun n y ↦ planarWirtingerDeriv (u n) y
  let B_seq : ℕ → ℂ → ℂ := fun n y ↦ conj (planarWirtingerDerivBar (u n) y)
  have hseg_sub : (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) '' Icc (0 : ℝ) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨s, hs, rfl⟩
    refine hzr ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs.1]
    have hlt : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hlt
  have hseg_comp : IsCompact ((fun s : ℝ ↦ z + (s : ℂ) * (w - z)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hD_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hD_loc _
    hseg_sub hseg_comp
  have hB_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hB_loc _
    hseg_sub hseg_comp
  have hline_cont : ContinuousOn (fun s : ℝ ↦ z + (s : ℂ) * (w - z)) (uIcc 0 1) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hmem_seg : ∀ s ∈ uIcc (0 : ℝ) 1, z + (s : ℂ) * (w - z) ∈ ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; exact hseg_sub ⟨s, hs, rfl⟩
  have hcont_seg : ∀ {A₁ A₂ : ℂ → ℂ}, ContinuousOn A₁ (ball (0 : ℂ) 1) →
      ContinuousOn A₂ (ball (0 : ℂ) 1) → ContinuousOn (fun s : ℝ ↦
        A₁ (z + (s : ℂ) * (w - z)) * (w - z) +
          conj (A₂ (z + (s : ℂ) * (w - z))) * conj (w - z)) (uIcc 0 1) :=
    fun h1 h2 ↦ ((h1.comp hline_cont hmem_seg).mul continuousOn_const).add
      ((Complex.continuous_conj.comp_continuousOn (h2.comp hline_cont hmem_seg)).mul
        continuousOn_const)
  have hftc_n : ∀ n : ℕ, u n w - u n z = ∫ s in (0 : ℝ)..1,
      (D_seq n (z + (s : ℂ) * (w - z)) * (w - z) +
        conj (B_seq n (z + (s : ℂ) * (w - z))) * conj (w - z)) := fun n ↦ by
    have hγ'_cont := hcont_seg (u n).analyticOnNhd_planarWirtingerDeriv.continuousOn
      (u n).analyticOnNhd_conj_planarWirtingerDerivBar.continuousOn
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ u n (z + (t : ℂ) * (w - z)))
          (D_seq n (z + (s : ℂ) * (w - z)) * (w - z) +
            conj (B_seq n (z + (s : ℂ) * (w - z))) * conj (w - z)) s := fun s hs ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * (w - z)) (w - z) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (w - z)).const_add z
      have hc : HasDerivAt (fun t : ℝ ↦ u n (z + (t : ℂ) * (w - z)))
          ((fderiv ℝ (⇑(u n)) (z + (s : ℂ) * (w - z))) (w - z)) s :=
        ((u n).differentiableAt_real (hmem_seg s hs)).hasFDerivAt.comp_hasDerivAt s hline
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar] at hc
      simpa [D_seq, B_seq] using hc
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hγ'_cont.intervalIntegrable).symm
  have hF_cont := hcont_seg hD_diff.continuousOn hB_diff.continuousOn
  have hlim_int : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..1,
      (D_seq n (z + (s : ℂ) * (w - z)) * (w - z) +
        conj (B_seq n (z + (s : ℂ) * (w - z))) * conj (w - z))) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, (D (z + (s : ℂ) * (w - z)) * (w - z) +
        conj (B (z + (s : ℂ) * (w - z))) * conj (w - z)))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ₁ : ℝ := ε / (2 * (‖w - z‖ + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD_unif δ₁ hδ₁,
      Metric.tendstoUniformlyOn_iff.mp hB_unif δ₁ hδ₁] with n hnD hnB
    have hFn_cont := hcont_seg (u n).analyticOnNhd_planarWirtingerDeriv.continuousOn
      (u n).analyticOnNhd_conj_planarWirtingerDerivBar.continuousOn
    rw [dist_eq_norm,
      ← intervalIntegral.integral_sub hFn_cont.intervalIntegrable hF_cont.intervalIntegrable]
    have hmono : ∫ s in (0 : ℝ)..1,
        ‖(D_seq n (z + (s : ℂ) * (w - z)) * (w - z) +
            conj (B_seq n (z + (s : ℂ) * (w - z))) * conj (w - z)) -
          (D (z + (s : ℂ) * (w - z)) * (w - z) +
            conj (B (z + (s : ℂ) * (w - z))) * conj (w - z))‖ ≤
        ∫ _ in (0 : ℝ)..1, (2 * δ₁) * ‖w - z‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hFn_cont.sub hF_cont).norm.intervalIntegrable intervalIntegrable_const fun s hs ↦ ?_
      have hmem : z + (s : ℂ) * (w - z) ∈
          (fun t : ℝ ↦ z + (t : ℂ) * (w - z)) '' Icc (0 : ℝ) 1 := ⟨s, hs, rfl⟩
      have hdD : ‖D_seq n (z + (s : ℂ) * (w - z)) - D (z + (s : ℂ) * (w - z))‖ < δ₁ := by
        simpa [dist_eq_norm, norm_sub_rev] using hnD _ hmem
      have hdB : ‖B_seq n (z + (s : ℂ) * (w - z)) - B (z + (s : ℂ) * (w - z))‖ < δ₁ := by
        simpa [dist_eq_norm, norm_sub_rev] using hnB _ hmem
      have hrew : (D_seq n (z + (s : ℂ) * (w - z)) * (w - z) +
            conj (B_seq n (z + (s : ℂ) * (w - z))) * conj (w - z)) -
          (D (z + (s : ℂ) * (w - z)) * (w - z) +
            conj (B (z + (s : ℂ) * (w - z))) * conj (w - z)) =
          (D_seq n (z + (s : ℂ) * (w - z)) - D (z + (s : ℂ) * (w - z))) * (w - z) +
            conj (B_seq n (z + (s : ℂ) * (w - z)) - B (z + (s : ℂ) * (w - z))) *
              conj (w - z) := by
        rw [map_sub (starRingEnd ℂ) (B_seq n _) (B _)]; ring
      rw [hrew]
      have hn : ‖(D_seq n (z + (s : ℂ) * (w - z)) - D (z + (s : ℂ) * (w - z))) * (w - z) +
          conj (B_seq n (z + (s : ℂ) * (w - z)) - B (z + (s : ℂ) * (w - z))) * conj (w - z)‖ ≤
          (‖D_seq n (z + (s : ℂ) * (w - z)) - D (z + (s : ℂ) * (w - z))‖ +
            ‖B_seq n (z + (s : ℂ) * (w - z)) - B (z + (s : ℂ) * (w - z))‖) * ‖w - z‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; ring
      exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hfin : (2 * δ₁) * ‖w - z‖ < ε := by
      have hden : 0 < ‖w - z‖ + 1 := by positivity
      calc (2 * (ε / (2 * (‖w - z‖ + 1)))) * ‖w - z‖
          = ε * (‖w - z‖ / (‖w - z‖ + 1)) := by field_simp [hden.ne']
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith)) hε
        _ = ε := mul_one ε
    exact ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hmono).trans_lt
      (by simpa [intervalIntegral.integral_const] using hfin)
  exact tendsto_nhds_unique ((hg w (hzr hw)).sub (hg z hz))
    (hlim_int.congr' (Eventually.of_forall fun n ↦ (hftc_n n).symm))

/-- Completeness of `HarmonicBlochSpace α` for every `α : ℝ`. -/
instance instCompleteSpace : CompleteSpace (HarmonicBlochSpace α) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g₀, hg₀_pt, hloc₀⟩ := tendstoLocallyUniformlyOn_of_compact_bound hu (fun n z ↦ u n z)
    fun R hR ↦ ⟨1 + R * max 1 ((1 - R ^ 2) ^ (-α)), by have := hR.1; positivity,
      fun m n z hz ↦ by
        rw [← sub_apply]; exact (u m - u n).norm_apply_le_of_mem_closedBall hR.1 hR.2 hz⟩
  let g : ℂ → ℂ := fun z ↦ if z ∈ ball (0 : ℂ) 1 then g₀ z else 0
  have hg_zero : ∀ z, z ∉ ball (0 : ℂ) 1 → g z = 0 := fun z hz ↦ by
    dsimp only [g]; rw [ite_eq_right_iff]; exact fun h ↦ absurd h hz
  have hg_pt : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ u n z) atTop (𝓝 (g z)) := fun z hz ↦ by
    have hgz : g z = g₀ z := by dsimp only [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hz h
    rw [hgz]; exact hg₀_pt z hz
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ u n z) g atTop (ball (0 : ℂ) 1) :=
    hloc₀.congr_right fun z hz ↦ by
      dsimp only [g]; rw [eq_comm, ite_eq_left_iff]; exact fun h ↦ absurd hz h
  have hloc_clm : ∀ L : ℂ →L[ℝ] ℝ,
      TendstoLocallyUniformlyOn (fun n ↦ L ∘ u n) (L ∘ g) atTop (ball (0 : ℂ) 1) := fun L ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      L.uniformContinuous.comp_tendstoUniformlyOn
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc K hKsub hK)
  have hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1) := harmonicOnNhd_of_re_im
    (TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.reCLM)
      (hloc_clm Complex.reCLM))
    (TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun n ↦ (u n).harmonicOnNhd.comp_CLM Complex.imCLM)
      (hloc_clm Complex.imCLM))
  let D_seq : ℕ → ℂ → ℂ := fun n z ↦ planarWirtingerDeriv (u n) z
  let B_seq : ℕ → ℂ → ℂ := fun n z ↦ conj (planarWirtingerDerivBar (u n) z)
  obtain ⟨D, hD_pt, hD_loc⟩ := tendstoLocallyUniformlyOn_of_compact_bound hu D_seq
    fun R hR ↦ ⟨max 1 ((1 - R ^ 2) ^ (-α)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun m n z hz ↦ by
        have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR.2 hz
        have hsub : D_seq m z - D_seq n z = planarWirtingerDeriv (⇑(u m - u n)) z :=
          (planarWirtingerDeriv_fun_sub ((u m).differentiableAt_real hz_ball)
            ((u n).differentiableAt_real hz_ball)).symm
        rw [hsub]
        exact ((u m - u n).norm_planarWirtingerDeriv_le hz_ball).trans
          (mul_le_mul_of_nonneg_right (rpow_neg_le_max_of_mem_closedBall α hR.2 hz)
            (norm_nonneg _))⟩
  obtain ⟨B, hB_pt, hB_loc⟩ := tendstoLocallyUniformlyOn_of_compact_bound hu B_seq
    fun R hR ↦ ⟨max 1 ((1 - R ^ 2) ^ (-α)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun m n z hz ↦ by
        have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR.2 hz
        have hsub : B_seq m z - B_seq n z = conj (planarWirtingerDerivBar (⇑(u m - u n)) z) := by
          dsimp only [B_seq]; rw [← map_sub]
          exact congrArg conj (planarWirtingerDerivBar_fun_sub ((u m).differentiableAt_real hz_ball)
            ((u n).differentiableAt_real hz_ball)).symm
        rw [hsub, Complex.norm_conj]
        exact ((u m - u n).norm_planarWirtingerDerivBar_le hz_ball).trans
          (mul_le_mul_of_nonneg_right (rpow_neg_le_max_of_mem_closedBall α hR.2 hz)
            (norm_nonneg _))⟩
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) := hD_loc.differentiableOn
    (Eventually.of_forall fun n ↦ (u n).analyticOnNhd_planarWirtingerDeriv.differentiableOn)
    isOpen_ball
  have hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) 1) := hB_loc.differentiableOn
    (Eventually.of_forall fun n ↦
      (u n).analyticOnNhd_conj_planarWirtingerDerivBar.differentiableOn) isOpen_ball
  have hg_wirt : ∀ z ∈ ball (0 : ℂ) 1,
      planarWirtingerDeriv g z = D z ∧ planarWirtingerDerivBar g z = conj (B z) := by
    intro z hz
    obtain ⟨r, hr, hzr⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    have hf_eq := (hasFDerivAt_of_segment_integral hr
      (hD_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
      (hB_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
      (hD_diff.continuousOn.mono hzr) (hB_diff.continuousOn.mono hzr)
      (fun w hw ↦ segment_ftc_of_cauchy hg_pt hD_loc hB_loc hD_diff hB_diff hz hzr hw)).fderiv
    constructor
    · rw [planarWirtingerDeriv_eq_fderiv, hf_eq]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
        ContinuousLinearEquiv.coe_coe, conjCLE_apply, Complex.conj_I, map_one]
      ring_nf; simp only [I_sq]; ring
    · rw [planarWirtingerDerivBar_eq_fderiv, hf_eq]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
        ContinuousLinearEquiv.coe_coe, conjCLE_apply, Complex.conj_I, map_one]
      ring_nf; simp only [I_sq]; ring
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      ‖g 0 - u m 0‖ + ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) ^ α *
        (‖planarWirtingerDeriv g z - planarWirtingerDeriv (u m) z‖ +
          ‖planarWirtingerDerivBar g z - planarWirtingerDerivBar (u m) z‖) ≤ ε ∧
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α *
        (‖planarWirtingerDeriv g z - planarWirtingerDeriv (u m) z‖ +
          ‖planarWirtingerDerivBar g z - planarWirtingerDerivBar (u m) z‖) ≤
        ε - ‖g 0 - u m 0‖ := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hpt_b : ∀ z ∈ ball (0 : ℂ) 1, ‖g 0 - u m 0‖ + (1 - ‖z‖ ^ 2) ^ α *
        (‖planarWirtingerDeriv g z - planarWirtingerDeriv (u m) z‖ +
          ‖planarWirtingerDerivBar g z - planarWirtingerDerivBar (u m) z‖) ≤ ε / 2 := by
      intro z hz
      have hlim_D : Tendsto (fun n ↦ D_seq n z - D_seq m z) atTop
          (𝓝 (planarWirtingerDeriv g z - planarWirtingerDeriv (u m) z)) := by
        rw [(hg_wirt z hz).1]; exact (hD_pt z hz).sub tendsto_const_nhds
      have hlim_B : Tendsto (fun n ↦ conj (B_seq n z) - conj (B_seq m z)) atTop
          (𝓝 (planarWirtingerDerivBar g z - planarWirtingerDerivBar (u m) z)) := by
        rw [(hg_wirt z hz).2]
        have hBm : conj (B_seq m z) = planarWirtingerDerivBar (u m) z := by
          dsimp only [B_seq]; exact conj_conj _
        rw [← hBm]
        exact (Complex.continuous_conj.continuousAt.tendsto.comp (hB_pt z hz)).sub
          tendsto_const_nhds
      have hlim_lhs := (((hg_pt 0 (mem_ball_self one_pos)).sub (tendsto_const_nhds (x := u m 0))
        ).norm).add ((tendsto_const_nhds (x := (1 - ‖z‖ ^ 2) ^ α)).mul
          (hlim_D.norm.add hlim_B.norm))
      refine le_of_tendsto hlim_lhs (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have h1 := (u n - u m).harmonicBlochWeight_le_seminorm hz
      have hsubD : D_seq n z - D_seq m z = planarWirtingerDeriv (⇑(u n - u m)) z :=
        (planarWirtingerDeriv_fun_sub ((u n).differentiableAt_real hz)
          ((u m).differentiableAt_real hz)).symm
      have hsubB : conj (B_seq n z) - conj (B_seq m z) =
          planarWirtingerDerivBar (⇑(u n - u m)) z := by
        dsimp only [B_seq]; simp only [conj_conj]
        exact (planarWirtingerDerivBar_fun_sub ((u n).differentiableAt_real hz)
          ((u m).differentiableAt_real hz)).symm
      rw [harmonicBlochWeight_apply, ← hsubD, ← hsubB] at h1
      have hdist : ‖(u n - u m) 0‖ + (u n - u m).seminorm < ε / 2 := by
        simpa [dist_eq_norm, norm_eq_norm_zero_add_seminorm] using hN n hn m hm
      rw [sub_apply] at hdist; linarith
    have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
    have hsup := ciSup_le fun z : ball (0 : ℂ) 1 ↦ show (1 - ‖(z : ℂ)‖ ^ 2) ^ α *
        (‖planarWirtingerDeriv g z.val - planarWirtingerDeriv (u m) z.val‖ +
          ‖planarWirtingerDerivBar g z.val - planarWirtingerDerivBar (u m) z.val‖) ≤
        ε / 2 - ‖g 0 - u m 0‖ by linarith [hpt_b z.val z.property]
    exact ⟨by linarith, fun z hz ↦ by linarith [hpt_b z hz]⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  have hg_bd : SatisfiesHarmonicBlochBound α g := ⟨1 + (u N₀).seminorm, fun z hz ↦ by
    have ht1 : ‖planarWirtingerDeriv g z‖ ≤ ‖planarWirtingerDeriv g z -
        planarWirtingerDeriv (u N₀) z‖ + ‖planarWirtingerDeriv (u N₀) z‖ := by
      simpa using norm_add_le (planarWirtingerDeriv g z - planarWirtingerDeriv (u N₀) z)
        (planarWirtingerDeriv (u N₀) z)
    have ht2 : ‖planarWirtingerDerivBar g z‖ ≤ ‖planarWirtingerDerivBar g z -
        planarWirtingerDerivBar (u N₀) z‖ + ‖planarWirtingerDerivBar (u N₀) z‖ := by
      simpa using norm_add_le (planarWirtingerDerivBar g z - planarWirtingerDerivBar (u N₀) z)
        (planarWirtingerDerivBar (u N₀) z)
    have h1 := (hN₀ N₀ le_rfl).2 z hz
    have h2 := (u N₀).harmonicBlochWeight_le_seminorm hz
    rw [harmonicBlochWeight_apply] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
      (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α), norm_nonneg (g 0 - u N₀ 0)]⟩
  let f : HarmonicBlochSpace α := ⟨g, hg_harm, hg_zero, hg_bd⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_eq_norm_zero_add_seminorm, sub_apply]
  have hsem_eq : (f - u n).seminorm = ⨆ z : ball (0 : ℂ) 1, (1 - ‖(z : ℂ)‖ ^ 2) ^ α *
      (‖planarWirtingerDeriv g z.val - planarWirtingerDeriv (u n) z.val‖ +
        ‖planarWirtingerDerivBar g z.val - planarWirtingerDerivBar (u n) z.val‖) := by
    simp only [seminorm_def]; congr 1; ext z
    have hcoe : (⇑(f - u n) : ℂ → ℂ) = fun w ↦ f w - u n w := rfl
    rw [harmonicBlochWeight_apply, hcoe,
      planarWirtingerDeriv_fun_sub (f.differentiableAt_real z.property)
          ((u n).differentiableAt_real z.property),
      planarWirtingerDerivBar_fun_sub (f.differentiableAt_real z.property)
        ((u n).differentiableAt_real z.property)]
    rfl
  rw [hsem_eq]
  exact ((hN n hn).1).trans_lt (half_lt_self hε)

/-- Completeness of the little harmonic $\alpha$-Bloch Banach space `LittleHarmonicBlochSpace α`.
-/
noncomputable instance instCompleteSpaceLittleHarmonicBlochSpace (α : ℝ) :
    CompleteSpace (LittleHarmonicBlochSpace α) :=
  (isClosed_littleHarmonicBlochSubmodule α).completeSpace_coe

end FunctionalsAndCompleteness

/-! ### 4. Composition Operators -/

section CompositionOperators

private lemma nonneg_of_comp_bound (α : ℝ) {φ : ℂ → ℂ}
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {C : ℝ}
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C) : 0 ≤ C := by
  have hpos1 : 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) ^ α :=
    Real.rpow_nonneg (one_sub_norm_sq_pos (mem_ball_self one_pos)).le α
  have hpos2 : 0 ≤ (1 - ‖φ 0‖ ^ 2) ^ α :=
    Real.rpow_nonneg (one_sub_norm_sq_pos (hφ_maps (mem_ball_self one_pos))).le α
  exact (mul_nonneg (div_nonneg hpos1 hpos2) (norm_nonneg _)).trans (hbd 0 (mem_ball_self one_pos))

/-- General boundedness constructor for holomorphic composition operators `f ↦ f ∘ φ` on
`HarmonicBlochSpace α` given a uniform weighted distortion bound `C`. -/
noncomputable def compCLMOfBound (α : ℝ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (C : ℝ)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  have hC_nn : 0 ≤ C := by
    have hpos1 : 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) ^ α :=
      Real.rpow_nonneg (one_sub_norm_sq_pos (mem_ball_self one_pos)).le α
    have hpos2 : 0 ≤ (1 - ‖φ 0‖ ^ 2) ^ α :=
      Real.rpow_nonneg (one_sub_norm_sq_pos (hφ_maps (mem_ball_self one_pos))).le α
    exact (mul_nonneg (div_nonneg hpos1 hpos2) (norm_nonneg _)).trans
      (hbd 0 (mem_ball_self one_pos))
  have hwt_bd : ∀ (f : HarmonicBlochSpace α), ∀ z ∈ ball (0 : ℂ) 1,
      harmonicBlochWeight α (fun w ↦ f (φ w)) z ≤ C * f.seminorm := fun f z hz ↦ by
    have hfz_ball : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
    have heq := harmonicBlochWeight_comp_eq_div_mul α (f.differentiableAt_real hfz_ball)
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)) hfz_ball
    dsimp only [Function.comp_def] at heq; rw [heq]
    exact mul_le_mul (hbd z hz) (f.harmonicBlochWeight_le_seminorm hfz_ball)
      (harmonicBlochWeight_nonneg α f hfz_ball) hC_nn
  let toComp : HarmonicBlochSpace α → HarmonicBlochSpace α := fun f ↦
    mkOfHarmonicOnNhd α (fun w ↦ f (φ w))
      (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ_diff hφ_maps)
      ⟨C * f.seminorm, hwt_bd f⟩
  LinearMap.mkContinuous
    { toFun := toComp
      map_add' := fun f g ↦ ext_on_ball fun z hz ↦ by
        have hm (x : HarmonicBlochSpace α) : toComp x z = x (φ z) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (f + g), add_apply, add_apply, hm f, hm g]
      map_smul' := fun c f ↦ ext_on_ball fun z hz ↦ by
        have hm (x : HarmonicBlochSpace α) : toComp x z = x (φ z) :=
          mkOfHarmonicOnNhd_of_mem _ _ _ _ hz
        rw [hm (c • f), smul_apply, smul_apply, hm f, RingHom.id_apply] }
    (1 + ‖φ 0‖ * max 1 ((1 - ‖φ 0‖ ^ 2) ^ (-α)) + C)
    (fun f ↦ by
      have h0 : ‖toComp f 0‖ ≤ (1 + ‖φ 0‖ * max 1 ((1 - ‖φ 0‖ ^ 2) ^ (-α))) * ‖f‖ := by
        rw [show toComp f 0 = f (φ 0) from
          mkOfHarmonicOnNhd_of_mem α _ _ _ (mem_ball_self one_pos)]
        exact f.norm_apply_le (hφ_maps (mem_ball_self one_pos))
      have hsem : (toComp f).seminorm ≤ C * ‖f‖ := by
        refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
        have hcongr : EqOn (toComp f) (fun w ↦ f (φ w)) (ball (0 : ℂ) 1) := fun w hw ↦
          mkOfHarmonicOnNhd_of_mem α _ _ _ hw
        rw [harmonicBlochWeight_congr α hcongr hz]
        have hsf : f.seminorm ≤ ‖f‖ := by
          rw [norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
        exact (hwt_bd f z hz).trans (mul_le_mul_of_nonneg_left hsf hC_nn)
      change ‖toComp f 0‖ + (toComp f).seminorm ≤ _
      linarith)

/-- Definitional unfolding of `HarmonicBlochSpace.compCLMOfBound`. -/
lemma compCLMOfBound_def (α : ℝ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (C : ℝ)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C)
    (f : HarmonicBlochSpace α) (z : ℂ) :
    compCLMOfBound α hφ_diff hφ_maps C hbd f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f (φ z) else 0 := by
  dsimp only [compCLMOfBound, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact mkOfHarmonicOnNhd_def α _ _ _ z

/-- Pointwise evaluation of `HarmonicBlochSpace.compCLMOfBound` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma compCLMOfBound_apply_of_mem (α : ℝ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (C : ℝ)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compCLMOfBound α hφ_diff hφ_maps C hbd f z = f (φ z) := by
  classical simp [compCLMOfBound_def, hz]

/-- Seminorm bound for `HarmonicBlochSpace.compCLMOfBound`. -/
theorem seminorm_compCLMOfBound_le (α : ℝ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (C : ℝ)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C)
    (f : HarmonicBlochSpace α) :
    (compCLMOfBound α hφ_diff hφ_maps C hbd f).seminorm ≤ C * f.seminorm := by
  have hC_nn : 0 ≤ C := nonneg_of_comp_bound α hφ_maps hbd
  refine (seminorm_le_iff _).mpr fun z hz ↦ ?_
  have hcongr : EqOn (compCLMOfBound α hφ_diff hφ_maps C hbd f) (fun w ↦ f (φ w))
      (ball (0 : ℂ) 1) := fun w hw ↦
    compCLMOfBound_apply_of_mem α hφ_diff hφ_maps C hbd f hw
  rw [harmonicBlochWeight_congr α hcongr hz]
  have hfz_ball : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have heq := harmonicBlochWeight_comp_eq_div_mul α (f.differentiableAt_real hfz_ball)
    (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)) hfz_ball
  dsimp only [Function.comp_def] at heq
  rw [heq]
  exact mul_le_mul (hbd z hz) (f.harmonicBlochWeight_le_seminorm hfz_ball)
    (harmonicBlochWeight_nonneg α f hfz_ball) hC_nn

/-- Operator-norm bound for `HarmonicBlochSpace.compCLMOfBound`. -/
theorem norm_compCLMOfBound_le (α : ℝ) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (C : ℝ)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ C) :
    ‖compCLMOfBound α hφ_diff hφ_maps C hbd‖ ≤
      1 + ‖φ 0‖ * max 1 ((1 - ‖φ 0‖ ^ 2) ^ (-α)) + C := by
  have hC_nn : 0 ≤ C := nonneg_of_comp_bound α hφ_maps hbd
  dsimp only [compCLMOfBound]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end CompositionOperators

end HarmonicBlochSpace

section SchwarzPickDistortion

/-- Schwarz–Pick hyperbolic defect ratio bound for holomorphic self-maps of `Metric.ball (0 : ℂ) 1`:
`(1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖)`. -/
theorem one_sub_norm_sq_div_one_sub_norm_sq_comp_le {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (1 + ‖φ 0‖) / (1 - ‖φ 0‖) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hφ_maps h0_mem)
  have hφz : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
  have h1φ0 : 0 < 1 - ‖φ 0‖ := sub_pos.mpr hφ0
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hφ_diff hφ_maps hz h0_mem
  rw [TauCeti.pseudoHyperbolicExpr_zero_right] at hsp
  have hsp_sq : TauCeti.pseudoHyperbolicExpr (φ z) (φ 0) ^ 2 ≤ ‖z‖ ^ 2 :=
    sq_le_sq' (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (φ z) (φ 0), norm_nonneg z]) hsp
  set D : ℝ := ‖(1 : ℂ) - conj (φ 0) * φ z‖
  have hD_pos : 0 < D :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hφz.le hφ0
  have hD_lower : 1 - ‖φ 0‖ ≤ D := by
    have hrev := norm_sub_norm_le (1 : ℂ) (conj (φ 0) * φ z)
    rw [norm_one, norm_mul, Complex.norm_conj] at hrev
    linarith [mul_le_of_le_one_right (norm_nonneg (φ 0)) hφz.le]
  have hsp_eq : 1 - TauCeti.pseudoHyperbolicExpr (φ z) (φ 0) ^ 2 =
      (1 - ‖φ z‖ ^ 2) * (1 - ‖φ 0‖ ^ 2) / D ^ 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (sq_pos_of_pos hD_pos).ne']
    exact congrArg (· / D ^ 2)
      (by simpa [D] using TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (φ z) (φ 0))
  have h1 : 1 - ‖z‖ ^ 2 ≤ (1 - ‖φ z‖ ^ 2) * (1 - ‖φ 0‖ ^ 2) / D ^ 2 := by
    linarith [hsp_sq, hsp_eq]
  have h2 : (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (1 - ‖φ 0‖ ^ 2) / D ^ 2 := by
    rw [div_le_iff₀ (one_sub_norm_sq_pos (hφ_maps hz))]
    linarith [show (1 - ‖φ z‖ ^ 2) * (1 - ‖φ 0‖ ^ 2) / D ^ 2 =
      ((1 - ‖φ 0‖ ^ 2) / D ^ 2) * (1 - ‖φ z‖ ^ 2) by ring]
  have h3 : (1 - ‖φ 0‖ ^ 2) / D ^ 2 ≤ (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) ^ 2 :=
    div_le_div_of_nonneg_left (one_sub_norm_sq_pos (hφ_maps h0_mem)).le
      (sq_pos_of_pos h1φ0) (sq_le_sq' (by linarith) hD_lower)
  have h4 : (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖) ^ 2 = (1 + ‖φ 0‖) / (1 - ‖φ 0‖) := by
    field_simp [h1φ0.ne']; ring
  exact h2.trans (h3.trans_eq h4)

/-- Weighted Schwarz–Pick derivative distortion bound for `1 ≤ α`:
`(1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1)`.
-/
theorem rpow_mul_norm_deriv_comp_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1) := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hφz_pos : 0 < 1 - ‖φ z‖ ^ 2 := one_sub_norm_sq_pos (hφ_maps hz)
  have hφ0_pos : 0 < 1 - ‖φ 0‖ :=
    sub_pos.mpr (mem_ball_zero_iff.mp (hφ_maps (mem_ball_self one_pos)))
  have hsplit_z : (1 - ‖z‖ ^ 2) ^ α = (1 - ‖z‖ ^ 2) ^ (α - 1) * (1 - ‖z‖ ^ 2) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hz_pos, Real.rpow_one]
  have hsplit_φz : (1 - ‖φ z‖ ^ 2) ^ α = (1 - ‖φ z‖ ^ 2) ^ (α - 1) * (1 - ‖φ z‖ ^ 2) := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hφz_pos, Real.rpow_one]
  have hfac1 : ((1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2)) ^ (α - 1) ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1) :=
    Real.rpow_le_rpow (div_nonneg hz_pos.le hφz_pos.le)
      (one_sub_norm_sq_div_one_sub_norm_sq_comp_le hφ_diff hφ_maps hz) (by linarith)
  have hfac2 : (1 - ‖z‖ ^ 2) * (‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2)) ≤ 1 := by
    simpa [mul_one_div, mul_inv_cancel₀ hz_pos.ne'] using mul_le_mul_of_nonneg_left
      (TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps hz) hz_pos.le
  have hrew : (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ =
      ((1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2)) ^ (α - 1) *
        ((1 - ‖z‖ ^ 2) * (‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2))) := by
    rw [hsplit_z, hsplit_φz, Real.div_rpow hz_pos.le hφz_pos.le]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrew]
  exact (mul_le_mul hfac1 hfac2 (by positivity)
    (Real.rpow_nonneg (div_nonneg (by positivity) hφ0_pos.le) _)).trans_eq (mul_one _)

end SchwarzPickDistortion

namespace HarmonicBlochSpace

section CompositionOperatorsOneLe

/-- Bounded composition operator `C_φ : f ↦ f ∘ φ` on `HarmonicBlochSpace α` for `1 ≤ α`
and any holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def compCLMOfOneLe {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  compCLMOfBound α hφ_diff hφ_maps (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1))
    fun _ hz ↦ rpow_mul_norm_deriv_comp_le_of_one_le hα hφ_diff hφ_maps hz

/-- Definitional unfolding of `HarmonicBlochSpace.compCLMOfOneLe`. -/
lemma compCLMOfOneLe_def {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HarmonicBlochSpace α) (z : ℂ) :
    compCLMOfOneLe hα hφ_diff hφ_maps f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f (φ z) else 0 := by
  rw [compCLMOfOneLe]; exact compCLMOfBound_def α hφ_diff hφ_maps _ _ f z

/-- Pointwise evaluation of `HarmonicBlochSpace.compCLMOfOneLe` inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma compCLMOfOneLe_apply_of_mem {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compCLMOfOneLe hα hφ_diff hφ_maps f z = f (φ z) := by
  classical simp [compCLMOfOneLe_def, hz]

/-- Seminorm bound for `HarmonicBlochSpace.compCLMOfOneLe`. -/
theorem seminorm_compCLMOfOneLe_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HarmonicBlochSpace α) :
    (compCLMOfOneLe hα hφ_diff hφ_maps f).seminorm ≤
      ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1) * f.seminorm :=
  seminorm_compCLMOfBound_le α hφ_diff hφ_maps _ _ f

/-- Operator-norm bound for `HarmonicBlochSpace.compCLMOfOneLe`. -/
theorem norm_compCLMOfOneLe_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ‖compCLMOfOneLe hα hφ_diff hφ_maps‖ ≤
      1 + ‖φ 0‖ * (1 - ‖φ 0‖ ^ 2) ^ (-α) + ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1) := by
  have h1 : 1 ≤ (1 - ‖φ 0‖ ^ 2) ^ (-α) := by
    have hpos : 0 < 1 - ‖φ 0‖ ^ 2 := one_sub_norm_sq_pos (hφ_maps (mem_ball_self one_pos))
    rw [Real.rpow_neg hpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hpos α)]
    exact Real.rpow_le_one hpos.le (by nlinarith [sq_nonneg ‖φ 0‖]) (by linarith)
  simpa [compCLMOfOneLe, max_eq_right h1] using norm_compCLMOfBound_le α hφ_diff hφ_maps
    (((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1))
    (fun _ hz ↦ rpow_mul_norm_deriv_comp_le_of_one_le hα hφ_diff hφ_maps hz)

end CompositionOperatorsOneLe

end HarmonicBlochSpace

end Complex

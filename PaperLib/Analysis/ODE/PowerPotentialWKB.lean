module

public import PaperLib.Analysis.ODE.LiouvilleGreenPower

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Variable-Coefficient Power-Potential WKB Asymptotics and Sharpness Witnesses

This module establishes oscillatory and exponential Wentzel–Kramers–Brillouin (WKB) asymptotics
for variable-coefficient second-order linear ordinary differential equations with power potentials
`w'' ± c² |x|^α w = g w` (`c > 0`, `α > -2`) on both positive and negative half-lines
`[x₀, ∞)` and `(-∞, -x₀]` (`x₀ > 0`) over `[RCLike 𝕜]`, under standard Lean axioms. Composing
the oscillatory and exponential normal-form Liouville–Green theorems from
`PaperLib.Analysis.ODE.LiouvilleGreen` and `PaperLib.Analysis.ODE.LiouvilleGreenPower` with
the normalized Liouville pullback along `ODE.lgPowerCoord` yields asymptotic approximations,
unique-continuation vanishing, fundamental exponential bases, and sub-exponential recessive
selection, together with Airy and quartic witnesses and a logarithmic-phase counterexample proving
sharpness of the `L¹` perturbation-integrability hypothesis.

## Main declarations

* `ODE.exists_wkb_oscillatory_power_pos`, `ODE.exists_wkb_oscillatory_power_pos_real`,
  `ODE.eq_zero_of_wkb_oscillatory_power_pos_tendsto_zero`, `ODE.exists_wkb_oscillatory_power_neg`,
  `ODE.exists_wkb_oscillatory_power_neg_real`,
  `ODE.eq_zero_of_wkb_oscillatory_power_neg_tendsto_zero`: oscillatory power-potential WKB
  asymptotics and unique-continuation vanishing on `[x₀, ∞)` and `(-∞, -x₀]`.
* `ODE.exists_wkb_exponential_power_basis_pos`, `ODE.exists_wkb_exponential_power_pos`,
  `ODE.exists_wkb_exponential_power_neg`: exponential power-potential WKB fundamental basis and
  sub-exponential recessive selection over `[RCLike 𝕜]`.
* `ODE.exists_airy_wkb_oscillatory_and_exponential_witness`, `ODE.quartic_wkb_explicit_witness`,
  `ODE.lgSharpnessCoord`, `ODE.lgSharpnessSol`, `ODE.lgSharpnessPotential`,
  `ODE.lg_not_integrableOn_sharpness_counterexample`: Airy and quartic witnesses and `L¹`
  sharpness counterexample.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace ODE

section PrivateHelpers

private lemma exists_tail_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a ε : ℝ} (hf : IntegrableOn f (Ici a)) (hε : 0 < ε) :
    ∃ x₁ ≥ a, ∫ s in Ioi x₁, ‖f s‖ ≤ ε := by
  have hfn := (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hf).norm
  have hsub : Tendsto (fun x ↦ (∫ s in Ioi a, ‖f s‖) - ∫ s in a..x, ‖f s‖) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi a, ‖f s‖)).sub
      (intervalIntegral_tendsto_integral_Ioi a hfn tendsto_id)
  have hlim : Tendsto (fun x ↦ ∫ s in Ioi x, ‖f s‖) atTop (𝓝 0) := hsub.congr' <| by
    filter_upwards [eventually_ge_atTop a] with x hx
    have hdisj : Disjoint (Ioc a x) (Ioi x) :=
      disjoint_left.mpr fun _ hs₁ hs₂ ↦ not_lt_of_ge hs₁.2 hs₂
    have hsp : ∫ s in Ioi a, ‖f s‖ = (∫ s in Ioc a x, ‖f s‖) + ∫ s in Ioi x, ‖f s‖ := by
      rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union hdisj measurableSet_Ioi
        (IntegrableOn.mono_set hfn Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hfn (Ioi_subset_Ioi hx))]
    rw [intervalIntegral.integral_of_le hx, hsp, add_sub_cancel_left]
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max a R, le_max_left a R, ?_⟩
  have hlt := hR (max a R) (le_max_right a R)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)] at hlt
  exact hlt.le

private lemma lgPowerCoord_ge_of_ge {c α x₀ ξ : ℝ} (hc : 0 < c) (hα : -2 < α)
    (hx₀ : 0 < x₀) (hξ : lgPowerPhase c α x₀ ≤ ξ) : x₀ ≤ lgPowerCoord c α ξ := by
  have hα2 : 0 < α + 2 := by linarith
  rw [← lgPowerCoord_lgPowerPhase hc hα hx₀, lgPowerCoord_apply, lgPowerCoord_apply]
  exact Real.rpow_le_rpow
    (mul_nonneg (div_nonneg hα2.le (mul_pos two_pos hc).le) (lgPowerPhase_pos hc hα hx₀).le)
    (mul_le_mul_of_nonneg_left hξ (div_nonneg hα2.le (mul_pos two_pos hc).le))
    (div_nonneg two_pos.le hα2.le)

private lemma lgPowerPhase_ge_of_ge {c α x₀ x : ℝ} (hc : 0 < c) (hα : -2 < α)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) : lgPowerPhase c α x₀ ≤ lgPowerPhase c α x := by
  have hα2 : 0 < α + 2 := by linarith
  rw [lgPowerPhase_apply, lgPowerPhase_apply]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀.le hx (by positivity)) (by positivity)

private lemma lgTransform_lgPowerCoord_apply {𝕜 : Type*} [RCLike 𝕜] {c α : ℝ}
    (hc : 0 < c) (hα : -2 < α) (w : ℝ → 𝕜) {ξ : ℝ} (hξ : 0 < ξ) :
    lgTransform (lgPowerCoord c α) w ξ =
      Real.sqrt c • ((lgPowerCoord c α ξ) ^ (α / 4) • w (lgPowerCoord c α ξ)) := by
  have hz := lgPowerCoord_pos hc hα hξ
  have hrp : (lgPowerCoord c α ξ) ^ (-α / 2) =
      (lgPowerCoord c α ξ) ^ (-α / 4) * (lgPowerCoord c α ξ) ^ (-α / 4) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  rw [lgTransform_apply, deriv_lgPowerCoord hc hα hξ, Real.sqrt_mul (inv_nonneg.mpr hc.le),
    Real.sqrt_inv, hrp, Real.sqrt_mul_self (Real.rpow_pos_of_pos hz _).le, mul_inv, inv_inv,
    show (lgPowerCoord c α ξ ^ (-α / 4))⁻¹ = lgPowerCoord c α ξ ^ (α / 4) by
      rw [show α / 4 = -(-α / 4) by ring, Real.rpow_neg hz.le], smul_smul]

private lemma lgTransform_lgPowerCoord_lgPowerPhase {𝕜 : Type*} [RCLike 𝕜] {c α : ℝ}
    (hc : 0 < c) (hα : -2 < α) (w : ℝ → 𝕜) {x : ℝ} (hx : 0 < x) :
    lgTransform (lgPowerCoord c α) w (lgPowerPhase c α x) =
      Real.sqrt c • (x ^ (α / 4) • w x) := by
  rw [lgTransform_lgPowerCoord_apply hc hα w (lgPowerPhase_pos hc hα hx),
    lgPowerCoord_lgPowerPhase hc hα hx]

private lemma lgPotential_lgPowerCoord_lgPowerPhase {𝕜 : Type*} [RCLike 𝕜] {c α : ℝ}
    (hc : 0 < c) (hα : -2 < α) (g : ℝ → 𝕜) {x : ℝ} (hx : 0 < x) :
    lgPotential (lgPowerCoord c α) g (lgPowerPhase c α x) =
      (c⁻¹ ^ 2 * x ^ (-α)) • g x +
        algebraMap ℝ 𝕜 (-α * (α + 4) / (16 * c ^ 2) * x ^ (-α - 2)) := by
  have hα2 : α + 2 ≠ 0 := by linarith
  have hξ_pos := lgPowerPhase_pos hc hα hx
  rw [lgPotential_apply, schwarzian_lgPowerCoord hc hα hξ_pos, deriv_lgPowerCoord hc hα hξ_pos,
    lgPowerCoord_lgPowerPhase hc hα hx, mul_pow,
    show (x ^ (-α / 2)) ^ 2 = x ^ (-α) by
      rw [← Real.rpow_natCast (x ^ (-α / 2)) 2, ← Real.rpow_mul hx.le]; congr 1; norm_num,
    show (lgPowerPhase c α x) ^ 2 = (2 * c / (α + 2)) ^ 2 * x ^ (α + 2) by
      rw [lgPowerPhase_apply, mul_pow, ← Real.rpow_natCast (x ^ ((α + 2) / 2)) 2,
        ← Real.rpow_mul hx.le]; congr 2; ring,
    show x ^ (-α - 2) = (x ^ (α + 2))⁻¹ by
      rw [show -α - 2 = -(α + 2) by ring, Real.rpow_neg hx.le]]
  congr 2; field_simp [hc.ne', hα2]; ring

private lemma wkb_pullback_forward {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜} (s : ℝ)
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x = (s * (c ^ 2 * x ^ α)) • w x + g x * w x) :
    ContinuousOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) ∧
    IntegrableOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) ∧
    (∀ ξ ≥ lgPowerPhase c α x₀, HasDerivAt (lgTransform (lgPowerCoord c α) w)
      (deriv (lgTransform (lgPowerCoord c α) w) ξ) ξ) ∧
    (∀ ξ ≥ lgPowerPhase c α x₀, HasDerivAt (deriv (lgTransform (lgPowerCoord c α) w))
      (s • lgTransform (lgPowerCoord c α) w ξ +
        lgPotential (lgPowerCoord c α) g ξ * lgTransform (lgPowerCoord c α) w ξ) ξ) := by
  have hξ₀ := lgPowerPhase_pos hc hα hx₀
  obtain ⟨hη_cont, hη_int⟩ := integrableOn_lgPotential_lgPowerCoord hc hα hx₀ hg_cont hg_int
  have hW_c2 : ∀ ξ ≥ lgPowerPhase c α x₀,
      ContDiffAt ℝ 2 (lgTransform (lgPowerCoord c α) w) ξ := fun ξ hξ ↦
    contDiffAt_lgTransform (lgPowerCoord c α) w
      (contDiffAt_lgPowerCoord hc hα (hξ₀.trans_le hξ) 3)
      (hw_c2 _ (lgPowerCoord_ge_of_ge hc hα hx₀ hξ))
      (deriv_lgPowerCoord_pos hc hα (hξ₀.trans_le hξ))
  refine ⟨hη_cont, hη_int, fun ξ hξ ↦ ((hW_c2 ξ hξ).differentiableAt (by norm_num)).hasDerivAt,
    fun ξ hξ ↦ ?_⟩
  rw [← deriv_deriv_lgTransform_of_normalized (lgPowerCoord c α) (fun t ↦ c ^ 2 * t ^ α) w g s
    (contDiffAt_lgPowerCoord hc hα (hξ₀.trans_le hξ) 3)
    (hw_c2 _ (lgPowerCoord_ge_of_ge hc hα hx₀ hξ))
    (deriv_lgPowerCoord_pos hc hα (hξ₀.trans_le hξ))
    (deriv_sq_mul_power_lgPowerCoord hc hα (hξ₀.trans_le hξ))
    (hw_ode _ (lgPowerCoord_ge_of_ge hc hα hx₀ hξ))]
  exact (((hW_c2 ξ hξ).derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

private lemma wkb_pullback_backward {𝕜 : Type*} [RCLike 𝕜] {c α x₁ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₁ : 0 < x₁) {W g : ℝ → 𝕜} (s : ℝ)
    (hW_c2 : ContDiff ℝ 2 W)
    (hW_ode : ∀ ξ ≥ lgPowerPhase c α x₁,
      deriv (deriv W) ξ = s • W ξ + lgPotential (lgPowerCoord c α) g ξ * W ξ) :
    let w : ℝ → 𝕜 := fun x ↦ x ^ (-α / 4) • W (lgPowerPhase c α x)
    (∀ x ≥ x₁, ContDiffAt ℝ 2 w x) ∧
    (∀ x ≥ x₁, deriv w x =
      (-α / 4 * x ^ (-α / 4 - 1)) • W (lgPowerPhase c α x) +
        (c * x ^ (α / 4)) • deriv W (lgPowerPhase c α x)) ∧
    (∀ x ≥ x₁, deriv (deriv w) x = (s * (c ^ 2 * x ^ α)) • w x + g x * w x) := by
  intro w
  have hW_d : ∀ ξ : ℝ, HasDerivAt W (deriv W ξ) ξ := fun ξ ↦
    ((hW_c2.contDiffAt (x := ξ)).differentiableAt (by norm_num)).hasDerivAt
  have hW'_d : ∀ ξ : ℝ, HasDerivAt (deriv W) (deriv (deriv W) ξ) ξ := fun ξ ↦
    (((hW_c2.contDiffAt (x := ξ)).derivWithin (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt
  let w₁ : ℝ → 𝕜 := fun x ↦ (-α / 4 * x ^ (-α / 4 - 1)) • W (lgPowerPhase c α x) +
    (c * x ^ (α / 4)) • deriv W (lgPowerPhase c α x)
  have hw_deriv : ∀ x > 0, deriv w x = w₁ x := fun x hx ↦ by
    refine (((Real.hasDerivAt_rpow_const (p := -α / 4) (Or.inl hx.ne')).smul
      ((hW_d (lgPowerPhase c α x)).scomp x (hasDerivAt_lgPowerPhase hc hα hx))).congr_deriv
      ?_).deriv
    dsimp only [w₁, Function.comp_apply]
    rw [smul_smul, mul_left_comm, ← Real.rpow_add hx, show -α / 4 + α / 2 = α / 4 by ring,
      add_comm]
  refine ⟨fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne (hx₁.trans_le hx).ne').smul
    ((hW_c2.contDiffAt).comp x (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne
      (hx₁.trans_le hx).ne').comp x contDiffAt_id))),
    fun x hx ↦ hw_deriv x (hx₁.trans_le hx), fun x hx ↦ ?_⟩
  have hx_pos := hx₁.trans_le hx
  have hev : deriv w =ᶠ[𝓝 x] w₁ := by
    filter_upwards [Ioi_mem_nhds hx_pos] with t ht using hw_deriv t ht
  have ht1 : HasDerivAt (fun t ↦ (-α / 4 * t ^ (-α / 4 - 1)) • W (lgPowerPhase c α t))
      ((-α / 4 * (-α / 4 - 1) * x ^ (-α / 4 - 1 - 1)) • W (lgPowerPhase c α x) +
        (-α / 4 * x ^ (-α / 4 - 1) * (c * x ^ (α / 2))) • deriv W (lgPowerPhase c α x)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := -α / 4 - 1) (Or.inl hx_pos.ne')).const_mul
      (-α / 4)).smul ((hW_d (lgPowerPhase c α x)).scomp x
        (hasDerivAt_lgPowerPhase hc hα hx_pos))).congr_deriv ?_
    simp only [Function.comp_apply, smul_smul]; rw [add_comm]; congr 2; ring
  have ht2 : HasDerivAt (fun t ↦ (c * t ^ (α / 4)) • deriv W (lgPowerPhase c α t))
      ((c * (α / 4) * x ^ (α / 4 - 1)) • deriv W (lgPowerPhase c α x) +
        (c * x ^ (α / 4) * (c * x ^ (α / 2))) • deriv (deriv W) (lgPowerPhase c α x)) x := by
    refine (((Real.hasDerivAt_rpow_const (p := α / 4) (Or.inl hx_pos.ne')).const_mul c).smul
      ((hW'_d (lgPowerPhase c α x)).scomp x
        (hasDerivAt_lgPowerPhase hc hα hx_pos))).congr_deriv ?_
    simp only [Function.comp_apply, smul_smul]; rw [add_comm]; congr 2; ring
  have hw1_eq : w₁ = (fun t ↦ (-α / 4 * t ^ (-α / 4 - 1)) • W (lgPowerPhase c α t)) +
      (fun t ↦ (c * t ^ (α / 4)) • deriv W (lgPowerPhase c α t)) := rfl
  rw [hev.deriv_eq, hw1_eq, (ht1.add ht2).deriv]
  have hcancel :
      (-α / 4 * x ^ (-α / 4 - 1) * (c * x ^ (α / 2))) • deriv W (lgPowerPhase c α x) +
        (c * (α / 4) * x ^ (α / 4 - 1)) • deriv W (lgPowerPhase c α x) = 0 := by
    have hpow : x ^ (-α / 4 - 1) * (c * x ^ (α / 2)) = c * x ^ (α / 4 - 1) := by
      rw [mul_left_comm, ← Real.rpow_add hx_pos]; congr 2; ring
    rw [← add_smul, mul_assoc (-α / 4), hpow,
      show -α / 4 * (c * x ^ (α / 4 - 1)) + c * (α / 4) * x ^ (α / 4 - 1) = 0 by ring, zero_smul]
  have h_coeff : c * x ^ (α / 4) * (c * x ^ (α / 2)) = c ^ 2 * x ^ (3 * α / 4) := by
    rw [mul_assoc, mul_left_comm (x ^ (α / 4)), ← mul_assoc, ← sq, ← Real.rpow_add hx_pos,
      show α / 4 + α / 2 = 3 * α / 4 by ring]
  have h1 : (c ^ 2 * x ^ (3 * α / 4)) • (s • W (lgPowerPhase c α x)) =
      (s * (c ^ 2 * x ^ α)) • w x := by
    dsimp only [w]; simp only [smul_smul]; congr 1
    rw [show c ^ 2 * x ^ (3 * α / 4) * s = s * c ^ 2 * x ^ (3 * α / 4) by ring,
      show s * (c ^ 2 * x ^ α) * x ^ (-α / 4) = s * c ^ 2 * (x ^ α * x ^ (-α / 4)) by ring,
      ← Real.rpow_add hx_pos, show α + -α / 4 = 3 * α / 4 by ring]
  have h2 : (c ^ 2 * x ^ (3 * α / 4)) •
        (((c⁻¹ ^ 2 * x ^ (-α)) • g x) * W (lgPowerPhase c α x)) = g x * w x := by
    dsimp only [w]; rw [smul_mul_assoc, smul_smul,
      show c ^ 2 * x ^ (3 * α / 4) * (c⁻¹ ^ 2 * x ^ (-α)) =
        (c ^ 2 * c⁻¹ ^ 2) * (x ^ (3 * α / 4) * x ^ (-α)) by ring,
      ← Real.rpow_add hx_pos, show 3 * α / 4 + -α = -α / 4 by ring,
      show c ^ 2 * c⁻¹ ^ 2 = 1 by field_simp [hc.ne'], one_mul,
      Algebra.smul_def, Algebra.smul_def]; ring
  have h3 : (c ^ 2 * x ^ (3 * α / 4)) • (algebraMap ℝ 𝕜
        (-α * (α + 4) / (16 * c ^ 2) * x ^ (-α - 2)) * W (lgPowerPhase c α x)) =
      -((-α / 4 * (-α / 4 - 1) * x ^ (-α / 4 - 1 - 1)) • W (lgPowerPhase c α x)) := by
    rw [← Algebra.smul_def, smul_smul, ← neg_smul,
      show c ^ 2 * x ^ (3 * α / 4) * (-α * (α + 4) / (16 * c ^ 2) * x ^ (-α - 2)) =
        (c ^ 2 * (-α * (α + 4) / (16 * c ^ 2))) * (x ^ (3 * α / 4) * x ^ (-α - 2)) by ring,
      ← Real.rpow_add hx_pos, show 3 * α / 4 + (-α - 2) = -α / 4 - 1 - 1 by ring]
    field_simp [hc.ne']; congr 1; ring
  rw [← add_assoc,
    add_assoc _ _ ((c * (α / 4) * x ^ (α / 4 - 1)) • deriv W (lgPowerPhase c α x)),
    hcancel, add_zero, h_coeff, hW_ode _ (lgPowerPhase_ge_of_ge hc hα hx₁ hx),
    lgPotential_lgPowerCoord_lgPowerPhase hc hα g hx_pos, add_mul, smul_add, smul_add, h1, h2, h3]
  module

private lemma tendsto_deriv_wkb_pullback {𝕜 : Type*} [RCLike 𝕜] {c α x₁ σ s : ℝ}
    (hα : -2 < α) (hx₁ : 0 < x₁) {w W : ℝ → 𝕜} {b₁ d₁ : 𝕜}
    (hd : ∀ x ≥ x₁, deriv w x =
      (s * (-α / 4 * x ^ (-α / 4 - 1))) • W (lgPowerPhase c α x) +
        (s * c * x ^ (α / 4)) • deriv W (lgPowerPhase c α x))
    (hW_lim : Tendsto (fun x ↦ Real.exp (σ * lgPowerPhase c α x) • W (lgPowerPhase c α x))
      atTop (𝓝 b₁))
    (hW'_lim : Tendsto (fun x ↦ Real.exp (σ * lgPowerPhase c α x) •
      deriv W (lgPowerPhase c α x)) atTop (𝓝 d₁)) :
    Tendsto (fun x ↦ (Real.exp (σ * lgPowerPhase c α x) * x ^ (-α / 4)) • deriv w x)
      atTop (𝓝 ((s * c) • d₁)) := by
  have hrpow0 : Tendsto (fun x : ℝ ↦ (-α / 4 * x ^ (-α / 2 - 1)) * s) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(-α / 2 - 1))).const_mul (-α / 4)
    rw [mul_zero] at h0
    simpa only [zero_mul] using (h0.mul_const s).congr fun x ↦ by rw [neg_neg]
  have h1 := hrpow0.smul hW_lim
  rw [zero_smul] at h1
  have hsum := h1.add (hW'_lim.const_smul (s * c))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop x₁] with x hx
  have hx_pos := hx₁.trans_le hx
  rw [hd x hx, smul_add]; simp only [smul_smul]; congr 2
  · rw [show Real.exp (σ * lgPowerPhase c α x) * x ^ (-α / 4) *
        (s * (-α / 4 * x ^ (-α / 4 - 1))) = -α / 4 * (x ^ (-α / 4) * x ^ (-α / 4 - 1)) *
        s * Real.exp (σ * lgPowerPhase c α x) by ring,
      ← Real.rpow_add hx_pos, show -α / 4 + (-α / 4 - 1) = -α / 2 - 1 by ring]
  · rw [show Real.exp (σ * lgPowerPhase c α x) * x ^ (-α / 4) * (s * c * x ^ (α / 4)) =
        s * c * (x ^ (-α / 4) * x ^ (α / 4)) * Real.exp (σ * lgPowerPhase c α x) by ring,
      ← Real.rpow_add hx_pos, show -α / 4 + α / 4 = 0 by ring, Real.rpow_zero, mul_one]

private lemma continuousOn_comp_neg_Ici {𝕜 : Type*} [TopologicalSpace 𝕜] {x₀ : ℝ}
    {g : ℝ → 𝕜} (hg : ContinuousOn g (Iic (-x₀))) : ContinuousOn (fun y ↦ g (-y)) (Ici x₀) :=
  hg.comp continuous_neg.continuousOn fun _ hy ↦ neg_le_neg hy

private lemma integrableOn_rpow_neg_half_comp_neg {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {α x₀ : ℝ} {g : ℝ → 𝕜} (hg : IntegrableOn (fun x ↦ (-x) ^ (-α / 2) * ‖g x‖) (Iic (-x₀))) :
    IntegrableOn (fun y ↦ y ^ (-α / 2) * ‖g (-y)‖) (Ici x₀) := by
  have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hg
  rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Iic (-x₀) = Ici x₀ by ext y; simp [mem_Ici]] at hcomp
  exact hcomp.congr_fun (fun y _ ↦ by simp) measurableSet_Ici

private lemma contDiffAt_comp_neg {𝕜 : Type*} [RCLike 𝕜] {x₀ : ℝ} {w : ℝ → 𝕜}
    (hw : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x) : ∀ y ≥ x₀, ContDiffAt ℝ 2 (fun t ↦ w (-t)) y :=
  fun y hy ↦ (hw (-y) (neg_le_neg hy)).comp y contDiff_neg.contDiffAt

private lemma deriv_comp_neg {𝕜 : Type*} [RCLike 𝕜] {w : ℝ → 𝕜} {y : ℝ}
    (hw : ContDiffAt ℝ 2 w (-y)) : deriv (fun t ↦ w (-t)) y = -deriv w (-y) :=
  ((((hw.differentiableAt (by norm_num)).hasDerivAt).scomp y
    (hasDerivAt_id y).neg).congr_deriv (by simp)).deriv

private lemma deriv_deriv_comp_neg {𝕜 : Type*} [RCLike 𝕜] {w : ℝ → 𝕜} {y : ℝ}
    (hw : ContDiffAt ℝ 2 w (-y)) : deriv (deriv (fun t ↦ w (-t))) y = deriv (deriv w) (-y) := by
  have hev : deriv (fun t ↦ w (-t)) =ᶠ[𝓝 y] fun t ↦ -deriv w (-t) := by
    filter_upwards [(continuous_neg.continuousAt (x := y)).eventually
      (hw.eventually (by norm_num))] with t ht using deriv_comp_neg ht
  rw [hev.deriv_eq]
  exact ((((((hw.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).scomp y
    (hasDerivAt_id y).neg).neg).congr_deriv (by simp)).deriv

end PrivateHelpers

/-! ### 1. Oscillatory Power-Potential WKB Asymptotics -/

section OscillatoryPowerWKB

private lemma wkb_osc_pullback {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x + (c ^ 2 * x ^ α) • w x = g x * w x) :
    ContinuousOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) ∧
    IntegrableOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) ∧
    (∀ ξ ≥ lgPowerPhase c α x₀, HasDerivAt (lgTransform (lgPowerCoord c α) w)
      (deriv (lgTransform (lgPowerCoord c α) w) ξ) ξ) ∧
    (∀ ξ ≥ lgPowerPhase c α x₀, HasDerivAt (deriv (lgTransform (lgPowerCoord c α) w))
      (lgPotential (lgPowerCoord c α) g ξ * lgTransform (lgPowerCoord c α) w ξ -
        ((1 : ℝ) ^ 2) • lgTransform (lgPowerCoord c α) w ξ) ξ) := by
  obtain ⟨hη_cont, hη_int, hW_d, hW'_d⟩ := wkb_pullback_forward hc hα hx₀ (-1) hg_cont hg_int
    hw_c2 fun x hx ↦ by
      rw [neg_one_mul, neg_smul]; exact eq_neg_add_of_add_eq ((add_comm _ _).trans (hw_ode x hx))
  exact ⟨hη_cont, hη_int, hW_d, fun ξ hξ ↦ by
    simpa only [one_pow, one_smul, neg_one_smul, sub_eq_add_neg, add_comm] using hW'_d ξ hξ⟩

private lemma wkb_osc_ode_comp_neg {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    {w g : ℝ → 𝕜} (hw_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≤ -x₀, deriv (deriv w) x + (c ^ 2 * (-x) ^ α) • w x = g x * w x) :
    ∀ y ≥ x₀, deriv (deriv fun t ↦ w (-t)) y + (c ^ 2 * y ^ α) • w (-y) = g (-y) * w (-y) :=
  fun y hy ↦ by
    rw [deriv_deriv_comp_neg (hw_c2 (-y) (neg_le_neg hy))]
    simpa only [neg_neg] using hw_ode (-y) (neg_le_neg hy)

/-- **Oscillatory power-potential WKB asymptotics on `[x₀, ∞)`** over `[RCLike 𝕜]`: every `C²`
solution of `w'' + c² x^α w = g w` (`c > 0`, `α > -2`, `x₀ > 0`, `g` continuous and
`x^{-α/2} ‖g(x)‖` integrable on `[x₀, ∞)`) satisfies
`x^{α/4} w(x) - (cos(Ξ(x)) c₁ + sin(Ξ(x)) c₂) → 0` as `x → +∞`. -/
theorem exists_wkb_oscillatory_power_pos {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x + (c ^ 2 * x ^ α) • w x = g x * w x) :
    ∃ c₁ c₂ : 𝕜, Tendsto (fun x ↦ x ^ (α / 4) • w x -
      (Real.cos (lgPowerPhase c α x) • c₁ + Real.sin (lgPowerPhase c α x) • c₂))
      atTop (𝓝 0) := by
  obtain ⟨hη_cont, hη_int, hW_d, hW'_osc⟩ :=
    wkb_osc_pullback hc hα hx₀ hg_cont hg_int hw_c2 hw_ode
  obtain ⟨d₁, d₂, _, _, _, _, _, _, _, hrem, _⟩ :=
    exists_lgOsc_asymptotic one_pos hη_cont hη_int hW_d hW'_osc
  let s := (Real.sqrt c)⁻¹
  have hscaled : Tendsto (fun x ↦ s • (lgTransform (lgPowerCoord c α) w (lgPowerPhase c α x) -
      (Real.cos (1 * lgPowerPhase c α x) • d₁ + Real.sin (1 * lgPowerPhase c α x) • d₂)))
      atTop (𝓝 0) := by
    simpa only [smul_zero, Function.comp_apply] using
      (hrem.comp (tendsto_lgPowerPhase_atTop hc hα)).const_smul s
  refine ⟨s • d₁, s • d₂, hscaled.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [one_mul, smul_sub, lgTransform_lgPowerCoord_lgPowerPhase hc hα w hx, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul, smul_add, smul_comm s, smul_comm s]

/-- **Real phase-amplitude oscillatory WKB asymptotics on `[x₀, ∞)`**: every real `C²` solution
of `w'' + c² x^α w = g w` (`c > 0`, `α > -2`, `x₀ > 0`, `g` continuous and `x^{-α/2} |g(x)|`
integrable on `[x₀, ∞)`) satisfies `x^{α/4} w(x) - A sin(Ξ(x) - φ₀) → 0` as `x → +∞`. -/
theorem exists_wkb_oscillatory_power_pos_real {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * |g x|) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x + (c ^ 2 * x ^ α) * w x = g x * w x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ φ₀ : ℝ,
      Tendsto (fun x ↦ x ^ (α / 4) * w x - A * Real.sin (lgPowerPhase c α x - φ₀))
        atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, hlim⟩ := exists_wkb_oscillatory_power_pos hc hα hx₀ hg_cont
    (by simpa [Real.norm_eq_abs] using hg_int) hw_c2 (by simpa [smul_eq_mul] using hw_ode)
  let z : ℂ := ⟨c₂, -c₁⟩
  have hc₂ : c₂ = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hc₁ : c₁ = -(‖z‖ * Real.sin z.arg) := by linarith [Complex.norm_mul_sin_arg z]
  refine ⟨‖z‖, norm_nonneg z, z.arg, hlim.congr fun x ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.sin_sub, hc₁, hc₂]; ring

/-- **Oscillatory WKB decaying-solution vanishing theorem on `[x₀, ∞)`**: if a `C²` solution of
`w'' + c² x^α w = g w` over `[RCLike 𝕜]` satisfies `x^{α/4} w(x) → 0` as `x → +∞`, then
`w(x) = 0` for all `x ≥ x₀`. -/
theorem eq_zero_of_wkb_oscillatory_power_pos_tendsto_zero {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x + (c ^ 2 * x ^ α) • w x = g x * w x)
    (hw0 : Tendsto (fun x ↦ x ^ (α / 4) • w x) atTop (𝓝 0)) :
    ∀ x ≥ x₀, w x = 0 := by
  obtain ⟨hη_cont, hη_int, hW_d, hW'_osc⟩ :=
    wkb_osc_pullback hc hα hx₀ hg_cont hg_int hw_c2 hw_ode
  have hW0 : Tendsto (lgTransform (lgPowerCoord c α) w) atTop (𝓝 0) := by
    have hcomp := (hw0.comp (tendsto_lgPowerCoord_atTop hc hα)).const_smul (Real.sqrt c)
    rw [smul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    exact (lgTransform_lgPowerCoord_apply hc hα w hξ).symm
  intro x hx
  have hx_pos := hx₀.trans_le hx
  have hW_zero := (eq_zero_of_lgOsc_tendsto_zero one_pos hη_cont hη_int hW_d hW'_osc hW0
    (lgPowerPhase c α x) (lgPowerPhase_ge_of_ge hc hα hx₀ hx)).1
  rw [lgTransform_lgPowerCoord_lgPowerPhase hc hα w hx_pos, smul_smul] at hW_zero
  exact (smul_eq_zero.mp hW_zero).resolve_left
    (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (Real.rpow_pos_of_pos hx_pos _).ne')

/-- **Oscillatory power-potential WKB asymptotics on `(-∞, -x₀]`** over `[RCLike 𝕜]`: every `C²`
solution of `w'' + c² (-x)^α w = g w` (`c > 0`, `α > -2`, `x₀ > 0`, `g` continuous and
`(-x)^{-α/2} ‖g(x)‖` integrable on `(-∞, -x₀]`) satisfies
`(-x)^{α/4} w(x) - (cos(Ξ(-x)) c₁ + sin(Ξ(-x)) c₂) → 0` as `x → -∞`. -/
theorem exists_wkb_oscillatory_power_neg {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Iic (-x₀)))
    (hg_int : IntegrableOn (fun x ↦ (-x) ^ (-α / 2) * ‖g x‖) (Iic (-x₀)))
    (hw_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≤ -x₀, deriv (deriv w) x + (c ^ 2 * (-x) ^ α) • w x = g x * w x) :
    ∃ c₁ c₂ : 𝕜, Tendsto (fun x ↦ (-x) ^ (α / 4) • w x -
      (Real.cos (lgPowerPhase c α (-x)) • c₁ + Real.sin (lgPowerPhase c α (-x)) • c₂))
      atBot (𝓝 0) := by
  obtain ⟨c₁, c₂, hlim⟩ := exists_wkb_oscillatory_power_pos hc hα hx₀
    (continuousOn_comp_neg_Ici hg_cont) (integrableOn_rpow_neg_half_comp_neg hg_int)
    (contDiffAt_comp_neg hw_c2) (wkb_osc_ode_comp_neg hw_c2 hw_ode)
  exact ⟨c₁, c₂, (hlim.comp tendsto_neg_atBot_atTop).congr fun _ ↦
    by simp only [Function.comp_apply, neg_neg]⟩

/-- **Real phase-amplitude oscillatory WKB asymptotics on `(-∞, -x₀]`**: every real `C²` solution
of `w'' + c² (-x)^α w = g w` (`c > 0`, `α > -2`, `x₀ > 0`, `g` continuous and
`(-x)^{-α/2} |g(x)|` integrable on `(-∞, -x₀]`) satisfies
`(-x)^{α/4} w(x) - A sin(Ξ(-x) - φ₀) → 0` as `x → -∞`. -/
theorem exists_wkb_oscillatory_power_neg_real {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Iic (-x₀)))
    (hg_int : IntegrableOn (fun x ↦ (-x) ^ (-α / 2) * |g x|) (Iic (-x₀)))
    (hw_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≤ -x₀, deriv (deriv w) x + (c ^ 2 * (-x) ^ α) * w x = g x * w x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ φ₀ : ℝ,
      Tendsto (fun x ↦ (-x) ^ (α / 4) * w x - A * Real.sin (lgPowerPhase c α (-x) - φ₀))
        atBot (𝓝 0) := by
  have hg_int' : IntegrableOn (fun y ↦ y ^ (-α / 2) * |g (-y)|) (Ici x₀) := by
    simpa [Real.norm_eq_abs] using integrableOn_rpow_neg_half_comp_neg (𝕜 := ℝ)
      (by simpa [Real.norm_eq_abs] using hg_int)
  have hw_ode' : ∀ y ≥ x₀,
      deriv (deriv fun t ↦ w (-t)) y + (c ^ 2 * y ^ α) * w (-y) = g (-y) * w (-y) := by
    simpa only [smul_eq_mul] using
      wkb_osc_ode_comp_neg (𝕜 := ℝ) hw_c2 (by simpa [smul_eq_mul] using hw_ode)
  obtain ⟨A, hA, φ₀, hlim⟩ := exists_wkb_oscillatory_power_pos_real hc hα hx₀
    (continuousOn_comp_neg_Ici hg_cont) hg_int' (contDiffAt_comp_neg hw_c2) hw_ode'
  exact ⟨A, hA, φ₀, (hlim.comp tendsto_neg_atBot_atTop).congr fun _ ↦
    by simp only [Function.comp_apply, neg_neg]⟩

/-- **Oscillatory WKB decaying-solution vanishing theorem on `(-∞, -x₀]`**: if a `C²` solution
of `w'' + c² (-x)^α w = g w` over `[RCLike 𝕜]` satisfies `(-x)^{α/4} w(x) → 0` as `x → -∞`, then
`w(x) = 0` for all `x ≤ -x₀`. -/
theorem eq_zero_of_wkb_oscillatory_power_neg_tendsto_zero {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Iic (-x₀)))
    (hg_int : IntegrableOn (fun x ↦ (-x) ^ (-α / 2) * ‖g x‖) (Iic (-x₀)))
    (hw_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≤ -x₀, deriv (deriv w) x + (c ^ 2 * (-x) ^ α) • w x = g x * w x)
    (hw0 : Tendsto (fun x ↦ (-x) ^ (α / 4) • w x) atBot (𝓝 0)) :
    ∀ x ≤ -x₀, w x = 0 := fun x hx ↦ by
  simpa only [neg_neg] using eq_zero_of_wkb_oscillatory_power_pos_tendsto_zero hc hα hx₀
    (continuousOn_comp_neg_Ici hg_cont) (integrableOn_rpow_neg_half_comp_neg hg_int)
    (contDiffAt_comp_neg hw_c2) (wkb_osc_ode_comp_neg hw_c2 hw_ode)
    ((hw0.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp only [Function.comp_apply, neg_neg])
    (-x) (le_neg.mpr hx)

end OscillatoryPowerWKB

/-! ### 2. Exponential Power-Potential WKB Basis and Sub-Exponential Selection -/

section ExponentialPowerWKB

/-- **Exponential power-potential WKB fundamental basis on `[x₁, ∞)`** over `[RCLike 𝕜]`: for
`c > 0`, `α > -2`, `x₀ > 0`, `g` continuous and `x^{-α/2} ‖g(x)‖` integrable on `[x₀, ∞)`,
there exist `x₁ ≥ x₀` and recessive/dominant `C²` solutions `w_neg, w_pos` of
`w'' - c² x^α w = g w` on `[x₁, ∞)` satisfying `exp(±Ξ(x)) x^{α/4} w_∓(x) → 1` and
`exp(±Ξ(x)) x^{-α/4} w_∓'(x) → ∓c` as `x → +∞`. -/
theorem exists_wkb_exponential_power_basis_pos {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀)) :
    ∃ x₁ ≥ x₀, ∃ w_neg w_pos : ℝ → 𝕜,
      (∀ x ≥ x₁, ContDiffAt ℝ 2 w_neg x) ∧
      (∀ x ≥ x₁, ContDiffAt ℝ 2 w_pos x) ∧
      (∀ x ≥ x₁, deriv (deriv w_neg) x - (c ^ 2 * x ^ α) • w_neg x = g x * w_neg x) ∧
      (∀ x ≥ x₁, deriv (deriv w_pos) x - (c ^ 2 * x ^ α) • w_pos x = g x * w_pos x) ∧
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α x) * x ^ (α / 4)) • w_neg x)
        atTop (𝓝 1) ∧
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α x) * x ^ (-α / 4)) • deriv w_neg x)
        atTop (𝓝 (-(c : 𝕜))) ∧
      Tendsto (fun x ↦ (Real.exp (-lgPowerPhase c α x) * x ^ (α / 4)) • w_pos x)
        atTop (𝓝 1) ∧
      Tendsto (fun x ↦ (Real.exp (-lgPowerPhase c α x) * x ^ (-α / 4)) • deriv w_pos x)
        atTop (𝓝 (c : 𝕜)) := by
  obtain ⟨hη_cont, hη_int⟩ := integrableOn_lgPotential_lgPowerCoord hc hα hx₀ hg_cont hg_int
  obtain ⟨ξ₁, hξ₁_ge, htail⟩ := exists_tail_norm_le hη_int (by norm_num : (0 : ℝ) < 1 / 4)
  have hsmall : (1 : ℝ)⁻¹ * ∫ s in Ioi ξ₁, ‖lgPotential (lgPowerCoord c α) g s‖ ≤ 1 / 4 := by
    simpa only [inv_one, one_mul] using htail
  obtain ⟨Wn, Wp, hWn_c2, hWp_c2, hWn_ode, hWp_ode, hWn_lim, hWn'_lim, hWp_lim, hWp'_lim,
    _, _⟩ := exists_lgExp_fundamental_basis one_pos hξ₁_ge hη_cont hη_int hsmall
  let x₁ := lgPowerCoord c α ξ₁
  have hx₁_ge : x₀ ≤ x₁ := lgPowerCoord_ge_of_ge hc hα hx₀ hξ₁_ge
  have hx₁_pos : 0 < x₁ := hx₀.trans_le hx₁_ge
  have hξ₁_eq : lgPowerPhase c α x₁ = ξ₁ :=
    lgPowerPhase_lgPowerCoord hc hα ((lgPowerPhase_pos hc hα hx₀).trans_le hξ₁_ge)
  obtain ⟨hn_c2, hn_d, hn_ode⟩ := wkb_pullback_backward hc hα hx₁_pos 1 hWn_c2 fun ξ hξ ↦ by
    rw [hξ₁_eq] at hξ; have h := hWn_ode ξ hξ
    simp only [one_pow, one_smul] at h ⊢; rw [← h]; module
  obtain ⟨hp_c2, hp_d, hp_ode⟩ := wkb_pullback_backward hc hα hx₁_pos 1 hWp_c2 fun ξ hξ ↦ by
    rw [hξ₁_eq] at hξ; have h := hWp_ode ξ hξ
    simp only [one_pow, one_smul] at h ⊢; rw [← h]; module
  have hWn_c := (hWn_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr (fun _ ↦ rfl)
  have hWn'_c : Tendsto (fun x ↦ Real.exp (1 * lgPowerPhase c α x) •
      deriv Wn (lgPowerPhase c α x)) atTop (𝓝 (-1 : 𝕜)) := by
    rw [RCLike.ofReal_one] at hWn'_lim
    exact (hWn'_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr fun _ ↦ rfl
  have hWp_c := (hWp_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr (fun _ ↦ rfl)
  have hWp'_c : Tendsto (fun x ↦ Real.exp (-1 * lgPowerPhase c α x) •
      deriv Wp (lgPowerPhase c α x)) atTop (𝓝 (1 : 𝕜)) := by
    rw [RCLike.ofReal_one] at hWp'_lim
    exact (hWp'_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr fun _ ↦ rfl
  refine ⟨x₁, hx₁_ge, fun x ↦ x ^ (-α / 4) • Wn (lgPowerPhase c α x),
    fun x ↦ x ^ (-α / 4) • Wp (lgPowerPhase c α x), hn_c2, hp_c2,
    fun x hx ↦ sub_eq_iff_eq_add.mpr (by rw [hn_ode x hx, one_mul]; module),
    fun x hx ↦ sub_eq_iff_eq_add.mpr (by rw [hp_ode x hx, one_mul]; module), ?_, ?_, ?_, ?_⟩
  · refine hWn_c.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, one_mul, smul_smul, mul_assoc, ← Real.rpow_add hx,
      show α / 4 + -α / 4 = 0 by ring, Real.rpow_zero, mul_one]
  · have hd := tendsto_deriv_wkb_pullback hα hx₁_pos (σ := 1) (s := 1)
      (fun x hx ↦ by simpa only [one_mul] using hn_d x hx) hWn_c hWn'_c
    simpa only [one_mul, smul_neg, Algebra.smul_def, mul_one, mul_neg_one,
      RCLike.algebraMap_eq_ofReal] using hd
  · refine hWp_c.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, neg_one_mul, smul_smul, mul_assoc, ← Real.rpow_add hx,
      show α / 4 + -α / 4 = 0 by ring, Real.rpow_zero, mul_one]
  · have hd := tendsto_deriv_wkb_pullback hα hx₁_pos (σ := -1) (s := 1)
      (fun x hx ↦ by simpa only [one_mul] using hp_d x hx) hWp_c hWp'_c
    simpa only [one_mul, neg_one_mul, Algebra.smul_def, mul_one,
      RCLike.algebraMap_eq_ofReal] using hd

/-- **Sub-exponential recessive selection and fast-decay vanishing on `[x₀, ∞)`** over
`[RCLike 𝕜]`: any `C²` solution of `w'' - c² x^α w = g w` on `[x₀, ∞)` satisfying
`exp(-Ξ(x)) x^{α/4} w(x) → 0` decays as `exp(Ξ(x)) x^{α/4} w(x) → b`,
`exp(Ξ(x)) x^{-α/4} w'(x) → -(c • b)`, and vanishes identically on `[x₀, ∞)` whenever `b = 0`. -/
theorem exists_wkb_exponential_power_pos {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀))
    (hw_c2 : ∀ x ≥ x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≥ x₀, deriv (deriv w) x - (c ^ 2 * x ^ α) • w x = g x * w x)
    (hw_sub : Tendsto (fun x ↦ (Real.exp (-lgPowerPhase c α x) * x ^ (α / 4)) • w x)
      atTop (𝓝 0)) :
    ∃ b : 𝕜,
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α x) * x ^ (α / 4)) • w x) atTop (𝓝 b) ∧
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α x) * x ^ (-α / 4)) • deriv w x)
        atTop (𝓝 (-(c • b))) ∧
      (b = 0 → ∀ x ≥ x₀, w x = 0) := by
  obtain ⟨hη_cont, hη_int, hW_d, hW'_d⟩ := wkb_pullback_forward hc hα hx₀ 1 hg_cont hg_int hw_c2
    fun x hx ↦ by rw [one_mul, add_comm]; exact eq_add_of_sub_eq (hw_ode x hx)
  have hW'_exp : ∀ ξ ≥ lgPowerPhase c α x₀, HasDerivAt (deriv (lgTransform (lgPowerCoord c α) w))
      (((1 : ℝ) ^ 2) • lgTransform (lgPowerCoord c α) w ξ +
        lgPotential (lgPowerCoord c α) g ξ * lgTransform (lgPowerCoord c α) w ξ) ξ :=
    fun ξ hξ ↦ by simpa only [one_pow, one_smul] using hW'_d ξ hξ
  obtain ⟨ξ₁, hξ₁_ge, htail⟩ := exists_tail_norm_le hη_int (by norm_num : (0 : ℝ) < 1 / 4)
  have hW_sub : Tendsto (fun ξ ↦ Real.exp (-1 * ξ) • lgTransform (lgPowerCoord c α) w ξ)
      atTop (𝓝 0) := by
    have hcomp := (hw_sub.comp (tendsto_lgPowerCoord_atTop hc hα)).const_smul (Real.sqrt c)
    rw [smul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    simp only [Function.comp_apply, neg_one_mul, lgTransform_lgPowerCoord_apply hc hα w hξ,
      lgPowerPhase_lgPowerCoord hc hα hξ, smul_smul]; congr 1; ring
  obtain ⟨b₁, hb₁_lim, hb₁'_lim, _⟩ := exists_lgExp_recessive_multiple_of_subexp one_pos
    hξ₁_ge hη_cont hη_int (by simpa only [inv_one, one_mul] using htail)
    (fun ξ hξ ↦ hW_d ξ (hξ₁_ge.trans hξ)) (fun ξ hξ ↦ hW'_exp ξ (hξ₁_ge.trans hξ)) hW_sub
  let s := (Real.sqrt c)⁻¹
  have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
  refine ⟨s • b₁, ?_, ?_, fun hb0 x hx ↦ ?_⟩
  · refine ((hb₁_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).const_smul s).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply, one_mul, lgTransform_lgPowerCoord_lgPowerPhase hc hα w hx,
      smul_smul]
    congr 1; rw [show s * (Real.exp (lgPowerPhase c α x) * (Real.sqrt c * x ^ (α / 4))) =
      (s * Real.sqrt c) * (Real.exp (lgPowerPhase c α x) * x ^ (α / 4)) by ring,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]
  · have hw_eq : ∀ t > 0,
        w t = (s * t ^ (-α / 4)) • lgTransform (lgPowerCoord c α) w (lgPowerPhase c α t) :=
      fun t ht ↦ by
        simp only [lgTransform_lgPowerCoord_lgPowerPhase hc hα w ht, smul_smul]
        rw [show s * t ^ (-α / 4) * (Real.sqrt c * t ^ (α / 4)) =
          (s * Real.sqrt c) * (t ^ (-α / 4) * t ^ (α / 4)) by ring,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul, ← Real.rpow_add ht,
          show -α / 4 + α / 4 = 0 by ring, Real.rpow_zero, one_smul]
    have hw_deriv : ∀ x ≥ x₀, deriv w x =
        (s * (-α / 4 * x ^ (-α / 4 - 1))) •
            lgTransform (lgPowerCoord c α) w (lgPowerPhase c α x) +
          (s * c * x ^ (α / 4)) •
            deriv (lgTransform (lgPowerCoord c α) w) (lgPowerPhase c α x) := fun x hx ↦ by
      have hx_pos := hx₀.trans_le hx
      have hev : w =ᶠ[𝓝 x] fun t ↦
          (s * t ^ (-α / 4)) • lgTransform (lgPowerCoord c α) w (lgPowerPhase c α t) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with t ht using hw_eq t ht
      have hr := (Real.hasDerivAt_rpow_const (p := -α / 4) (Or.inl hx_pos.ne')).const_mul s
      have hcomp := (hW_d (lgPowerPhase c α x)
        (lgPowerPhase_ge_of_ge hc hα hx₀ hx)).scomp x (hasDerivAt_lgPowerPhase hc hα hx_pos)
      have hd_rhs : HasDerivAt (fun t ↦ (s * t ^ (-α / 4)) •
          lgTransform (lgPowerCoord c α) w (lgPowerPhase c α t)) _ x := hr.smul hcomp
      rw [hev.deriv_eq, hd_rhs.deriv, smul_smul, add_comm,
        show s * x ^ (-α / 4) * (c * x ^ (α / 2)) = s * c * (x ^ (-α / 4) * x ^ (α / 2)) by ring,
        ← Real.rpow_add hx_pos, show -α / 4 + α / 2 = α / 4 by ring]
    rw [one_smul] at hb₁'_lim
    have hd' := tendsto_deriv_wkb_pullback hα hx₀ (σ := 1) (s := s) hw_deriv
      ((hb₁_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr fun _ ↦ rfl)
      ((hb₁'_lim.comp (tendsto_lgPowerPhase_atTop hc hα)).congr fun _ ↦ rfl)
    simp only [one_mul, smul_neg] at hd'; rwa [mul_comm s c, ← smul_smul] at hd'
  · have hb₁0 : b₁ = 0 := (smul_eq_zero.mp hb0).resolve_left hs_ne
    have hzero := eq_zero_of_lgExp_fast_decay one_pos hη_cont hη_int hW_d hW'_exp
      (by rwa [hb₁0] at hb₁_lim)
    have hW0 := (hzero (lgPowerPhase c α x) (lgPowerPhase_ge_of_ge hc hα hx₀ hx)).1
    have hx_pos := hx₀.trans_le hx
    rw [lgTransform_lgPowerCoord_lgPowerPhase hc hα w hx_pos, smul_smul] at hW0
    exact (smul_eq_zero.mp hW0).resolve_left
      (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (Real.rpow_pos_of_pos hx_pos _).ne')

/-- **Sub-exponential recessive selection and fast-decay vanishing on `(-∞, -x₀]`** over
`[RCLike 𝕜]`: any `C²` solution of `w'' - c² (-x)^α w = g w` on `(-∞, -x₀]` satisfying
`exp(-Ξ(-x)) (-x)^{α/4} w(x) → 0` as `x → -∞` decays as `exp(Ξ(-x)) (-x)^{α/4} w(x) → b`,
`exp(Ξ(-x)) (-x)^{-α/4} w'(x) → c • b`, and vanishes identically on `(-∞, -x₀]` whenever
`b = 0`. -/
theorem exists_wkb_exponential_power_neg {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {w g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Iic (-x₀)))
    (hg_int : IntegrableOn (fun x ↦ (-x) ^ (-α / 2) * ‖g x‖) (Iic (-x₀)))
    (hw_c2 : ∀ x ≤ -x₀, ContDiffAt ℝ 2 w x)
    (hw_ode : ∀ x ≤ -x₀, deriv (deriv w) x - (c ^ 2 * (-x) ^ α) • w x = g x * w x)
    (hw_sub : Tendsto (fun x ↦ (Real.exp (-lgPowerPhase c α (-x)) * (-x) ^ (α / 4)) • w x)
      atBot (𝓝 0)) :
    ∃ b : 𝕜,
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α (-x)) * (-x) ^ (α / 4)) • w x)
        atBot (𝓝 b) ∧
      Tendsto (fun x ↦ (Real.exp (lgPowerPhase c α (-x)) * (-x) ^ (-α / 4)) • deriv w x)
        atBot (𝓝 (c • b)) ∧
      (b = 0 → ∀ x ≤ -x₀, w x = 0) := by
  obtain ⟨b, hb_lim, hb'_lim, hzero⟩ := exists_wkb_exponential_power_pos hc hα hx₀
    (continuousOn_comp_neg_Ici hg_cont) (integrableOn_rpow_neg_half_comp_neg hg_int)
    (contDiffAt_comp_neg hw_c2) (fun y hy ↦ by
      rw [deriv_deriv_comp_neg (hw_c2 (-y) (neg_le_neg hy))]
      simpa only [neg_neg] using hw_ode (-y) (neg_le_neg hy))
    ((hw_sub.comp tendsto_neg_atTop_atBot).congr fun _ ↦
      by simp only [Function.comp_apply, neg_neg])
  refine ⟨b, (hb_lim.comp tendsto_neg_atBot_atTop).congr fun _ ↦
      by simp only [Function.comp_apply, neg_neg], ?_,
    fun hb0 x hx ↦ by simpa only [neg_neg] using hzero hb0 (-x) (le_neg.mpr hx)⟩
  have hneg := (hb'_lim.neg).comp tendsto_neg_atBot_atTop
  rw [neg_neg] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_le_atBot (-x₀)] with x hx
  have hd := deriv_comp_neg (by rw [neg_neg]; exact hw_c2 x hx)
  rw [neg_neg] at hd
  simp only [Function.comp_apply, neg_neg, ← smul_neg, hd]

end ExponentialPowerWKB

/-! ### 3. Airy, Quartic, and `L¹`-Sharpness Witnesses -/

section PowerWKBWitnesses

/-- **Airy oscillatory and exponential WKB witnesses** on `[x₁, ∞)` for `w'' + x w = 0` and
`w'' - x w = 0` (`c = 1`, `α = 1`, `g = 0`, phase `Ξ(x) = (2/3) x^{3/2}`). -/
theorem exists_airy_wkb_oscillatory_and_exponential_witness :
    ∃ x₁ ≥ (1 : ℝ), ∃ w_osc w_neg w_pos : ℝ → ℝ,
      (∀ x ≥ x₁, ContDiffAt ℝ 2 w_osc x) ∧ (∀ x ≥ x₁, ContDiffAt ℝ 2 w_neg x) ∧
      (∀ x ≥ x₁, ContDiffAt ℝ 2 w_pos x) ∧
      (∀ x ≥ x₁, deriv (deriv w_osc) x + x * w_osc x = 0) ∧
      (∀ x ≥ x₁, deriv (deriv w_neg) x - x * w_neg x = 0) ∧
      (∀ x ≥ x₁, deriv (deriv w_pos) x - x * w_pos x = 0) ∧
      Tendsto (fun x ↦ x ^ ((1 : ℝ) / 4) * w_osc x -
        Real.cos (2 / 3 * x ^ ((3 : ℝ) / 2))) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ Real.exp (2 / 3 * x ^ ((3 : ℝ) / 2)) * x ^ ((1 : ℝ) / 4) * w_neg x)
        atTop (𝓝 1) ∧
      Tendsto (fun x ↦ Real.exp (-(2 / 3 * x ^ ((3 : ℝ) / 2))) * x ^ ((1 : ℝ) / 4) * w_pos x)
        atTop (𝓝 1) := by
  have hg_cont : ContinuousOn (0 : ℝ → ℝ) (Ici 1) := continuousOn_const
  have hg_int : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2) * ‖(0 : ℝ)‖) (Ici 1) := by simp
  obtain ⟨x_exp, _, w_neg, w_pos, hn_c2, hp_c2, hn_ode, hp_ode, hn_lim, _, hp_lim, _⟩ :=
    exists_wkb_exponential_power_basis_pos one_pos (by norm_num) one_pos hg_cont hg_int
  obtain ⟨hη_cont, hη_int⟩ := integrableOn_lgPotential_lgPowerCoord (c := 1) (α := 1)
    one_pos (by norm_num) one_pos hg_cont hg_int
  obtain ⟨ξ₁, hξ₁_ge, htail⟩ := exists_tail_norm_le hη_int (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨W, hW_c2, hW_ode, _, _, hW_lim⟩ := exists_lgOsc_realization one_pos hξ₁_ge hη_cont
    hη_int (by simpa only [inv_one, one_mul] using htail) (1 : ℝ) 0
  let x_osc := lgPowerCoord 1 1 ξ₁
  have hx_osc := lgPowerCoord_ge_of_ge (c := 1) (α := 1) one_pos (by norm_num) one_pos hξ₁_ge
  have hξ₁_eq : lgPowerPhase 1 1 x_osc = ξ₁ := lgPowerPhase_lgPowerCoord one_pos (by norm_num)
    ((lgPowerPhase_pos (c := 1) (α := 1) one_pos (by norm_num) one_pos).trans_le hξ₁_ge)
  obtain ⟨hosc_c2, _, hosc_ode⟩ := wkb_pullback_backward (c := 1) (α := 1)
    one_pos (by norm_num) (zero_lt_one.trans_le hx_osc) (-1) hW_c2 fun ξ hξ ↦ by
      rw [hξ₁_eq] at hξ; have h := hW_ode ξ hξ
      simp only [one_pow, one_smul] at h ⊢; rw [← h]; ring
  have hphase : ∀ x : ℝ, lgPowerPhase 1 1 x = 2 / 3 * x ^ ((3 : ℝ) / 2) := fun x ↦ by
    rw [lgPowerPhase_apply]; norm_num
  refine ⟨max x_osc x_exp, le_trans hx_osc (le_max_left _ _),
    fun x ↦ x ^ (-(1 : ℝ) / 4) • W (lgPowerPhase 1 1 x), w_neg, w_pos,
    fun x hx ↦ hosc_c2 x ((le_max_left _ _).trans hx),
    fun x hx ↦ hn_c2 x ((le_max_right _ _).trans hx),
    fun x hx ↦ hp_c2 x ((le_max_right _ _).trans hx),
    fun x hx ↦ by
      have h := hosc_ode x ((le_max_left _ _).trans hx)
      simp only [one_pow, one_mul, neg_one_mul, Pi.zero_apply, zero_mul, add_zero,
        Real.rpow_one] at h; rw [h, smul_eq_mul]; ring,
    fun x hx ↦ by simpa only [one_pow, one_mul, smul_eq_mul, Real.rpow_one, Pi.zero_apply,
      zero_mul] using hn_ode x ((le_max_right _ _).trans hx),
    fun x hx ↦ by simpa only [one_pow, one_mul, smul_eq_mul, Real.rpow_one, Pi.zero_apply,
      zero_mul] using hp_ode x ((le_max_right _ _).trans hx),
    ?_, hn_lim.congr (fun x ↦ by rw [smul_eq_mul, hphase, mul_assoc]),
    hp_lim.congr (fun x ↦ by rw [smul_eq_mul, hphase, mul_assoc])⟩
  refine (hW_lim.comp (tendsto_lgPowerPhase_atTop (c := 1) (α := 1) one_pos
    (by norm_num))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, one_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [hphase, ← mul_assoc, ← Real.rpow_add hx, show (1 : ℝ) / 4 + -1 / 4 = 0 by norm_num,
    Real.rpow_zero, one_mul]

/-- **Explicit quartic-potential WKB witness**: on `[1, ∞)` with `c = 1`, `α = 2`, and
nonvanishing perturbation `g(x) = 3 / (4 x²)`, `w(x) = x^{-1/2} sin(x² / 2)` is `C²`, solves
`w'' + x² w = g w`, and satisfies `x^{1/2} w(x) = sin(x² / 2)`. -/
theorem quartic_wkb_explicit_witness :
    let w : ℝ → ℝ := fun x ↦ x ^ (-(1 : ℝ) / 2) * Real.sin (1 / 2 * x ^ 2)
    let g : ℝ → ℝ := fun x ↦ 3 / (4 * x ^ 2)
    ContinuousOn g (Ici 1) ∧ IntegrableOn (fun x ↦ x ^ (-(2 : ℝ) / 2) * |g x|) (Ici 1) ∧
    (∀ x ≥ (1 : ℝ), ContDiffAt ℝ 2 w x) ∧
    (∀ x ≥ (1 : ℝ), deriv (deriv w) x + x ^ 2 * w x = g x * w x) ∧
    (∀ x ≥ (1 : ℝ), x ^ ((1 : ℝ) / 2) * w x = Real.sin (1 / 2 * x ^ 2)) := by
  intro w g
  have hg_cont : ContinuousOn g (Ici 1) := continuousOn_const.div
    (continuousOn_const.mul (continuousOn_id.pow 2)) fun x hx ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (zero_lt_one.trans_le hx).ne')
  have hg_int : IntegrableOn (fun x ↦ x ^ (-(2 : ℝ) / 2) * |g x|) (Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
      zero_lt_one).const_mul (3 / 4 : ℝ)) (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos := zero_lt_one.trans hx
    dsimp only [g]
    rw [abs_of_pos (by positivity), show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show x⁻¹ * (3 / (4 * x ^ 2)) = (3 / 4) * (x ^ (3 : ℕ))⁻¹ by ring,
      ← Real.rpow_natCast x 3, ← Real.rpow_neg hx_pos.le]; norm_num
  have hphase : ∀ x : ℝ, lgPowerPhase 1 2 x = 1 / 2 * x ^ 2 := fun x ↦ by
    rw [lgPowerPhase_apply, show (2 : ℝ) * 1 / (2 + 2) = 1 / 2 by norm_num,
      show ((2 : ℝ) + 2) / 2 = 2 by norm_num, Real.rpow_two]
  have hpot0 : ∀ ξ ≥ lgPowerPhase 1 2 1,
      deriv (deriv Real.sin) ξ =
        (-1 : ℝ) • Real.sin ξ + lgPotential (lgPowerCoord 1 2) g ξ * Real.sin ξ := fun ξ hξ ↦ by
    have hξp := (lgPowerPhase_pos one_pos (by norm_num) zero_lt_one).trans_le hξ
    have hpot : lgPotential (lgPowerCoord 1 2) g ξ = 0 := by
      rw [lgPotential_apply, schwarzian_lgPowerCoord one_pos (by norm_num) hξp,
        deriv_lgPowerCoord one_pos (by norm_num) hξp, show (-(2 : ℝ)) / 2 = -1 by norm_num,
        Real.rpow_neg_one, inv_one, one_mul,
        show (lgPowerCoord 1 2 ξ)⁻¹ ^ 2 = ((lgPowerCoord 1 2 ξ) ^ 2)⁻¹ by ring]
      have hzsq : (lgPowerCoord 1 2 ξ) ^ 2 = 2 * ξ := by
        rw [lgPowerCoord_apply, show ((2 : ℝ) + 2) / (2 * 1) * ξ = 2 * ξ by norm_num,
          show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num,
          ← Real.rpow_natCast ((2 * ξ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      dsimp only [g]; rw [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, hzsq]
      field_simp [hξp.ne']; ring
    rw [hpot, zero_mul, add_zero, Real.deriv_sin, Real.deriv_cos]; simp
  obtain ⟨hw_c2, _, hw_ode⟩ := wkb_pullback_backward (c := 1) (α := 2) (x₁ := 1)
    one_pos (by norm_num) zero_lt_one (-1) Real.contDiff_sin hpot0
  have hw_eq : ∀ x : ℝ, w x = x ^ (-(2 : ℝ) / 4) • Real.sin (lgPowerPhase 1 2 x) := fun x ↦ by
    dsimp only [w]; rw [hphase x, smul_eq_mul, show -(2 : ℝ) / 4 = -(1 : ℝ) / 2 by norm_num]
  refine ⟨hg_cont, hg_int,
    fun x hx ↦ (hw_c2 x hx).congr_of_eventuallyEq (Eventually.of_forall hw_eq),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := hw_ode x hx
    rw [show (fun x ↦ x ^ (-(2 : ℝ) / 4) • Real.sin (lgPowerPhase 1 2 x)) = w from
      funext fun t ↦ (hw_eq t).symm] at h
    simp only [one_pow, one_mul, neg_one_mul, smul_eq_mul, Real.rpow_two] at h; rw [h]; ring
  · dsimp only [w]; rw [← mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx),
      show (1 : ℝ) / 2 + -1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul]

/-- Logarithmic-phase sharpness coordinate `z(ξ) = ξ + log ξ`. -/
noncomputable def lgSharpnessCoord (ξ : ℝ) : ℝ := ξ + Real.log ξ

/-- Unapplied defining formula for `ODE.lgSharpnessCoord`. -/
theorem lgSharpnessCoord_def :
    lgSharpnessCoord = fun ξ ↦ ξ + Real.log ξ := by unfold lgSharpnessCoord; rfl

@[simp, grind =]
theorem lgSharpnessCoord_apply (ξ : ℝ) :
    lgSharpnessCoord ξ = ξ + Real.log ξ := by unfold lgSharpnessCoord; rfl

/-- Logarithmic-phase sharpness profile `W(ξ) = sin(ξ + log ξ) / √(1 + ξ⁻¹)`. -/
noncomputable def lgSharpnessSol (ξ : ℝ) : ℝ :=
  Real.sin (lgSharpnessCoord ξ) / Real.sqrt (1 + ξ⁻¹)

/-- Unapplied defining formula for `ODE.lgSharpnessSol`. -/
theorem lgSharpnessSol_def :
    lgSharpnessSol = fun ξ ↦ Real.sin (lgSharpnessCoord ξ) / Real.sqrt (1 + ξ⁻¹) := by
  unfold lgSharpnessSol; rfl

@[simp, grind =]
theorem lgSharpnessSol_apply (ξ : ℝ) :
    lgSharpnessSol ξ = Real.sin (lgSharpnessCoord ξ) / Real.sqrt (1 + ξ⁻¹) := by
  unfold lgSharpnessSol; rfl

/-- Schwarzian-shifted perturbation `η(ξ) = 1 - (z'(ξ))² + 3(z''(ξ))²/(4(z'(ξ))²) -
z'''(ξ)/(2z'(ξ))` for `z(ξ) = ξ + log ξ`. -/
noncomputable def lgSharpnessPotential (ξ : ℝ) : ℝ :=
  1 - (deriv lgSharpnessCoord ξ) ^ 2 +
    3 * (deriv (deriv lgSharpnessCoord) ξ) ^ 2 / (4 * (deriv lgSharpnessCoord ξ) ^ 2) -
    deriv (deriv (deriv lgSharpnessCoord)) ξ / (2 * deriv lgSharpnessCoord ξ)

/-- Unapplied defining formula for `ODE.lgSharpnessPotential`. -/
theorem lgSharpnessPotential_def :
    lgSharpnessPotential = fun ξ ↦ 1 - (deriv lgSharpnessCoord ξ) ^ 2 +
      3 * (deriv (deriv lgSharpnessCoord) ξ) ^ 2 / (4 * (deriv lgSharpnessCoord ξ) ^ 2) -
      deriv (deriv (deriv lgSharpnessCoord)) ξ / (2 * deriv lgSharpnessCoord ξ) := by
  unfold lgSharpnessPotential; rfl

@[simp, grind =]
theorem lgSharpnessPotential_apply (ξ : ℝ) :
    lgSharpnessPotential ξ = 1 - (deriv lgSharpnessCoord ξ) ^ 2 +
      3 * (deriv (deriv lgSharpnessCoord) ξ) ^ 2 / (4 * (deriv lgSharpnessCoord ξ) ^ 2) -
      deriv (deriv (deriv lgSharpnessCoord)) ξ / (2 * deriv lgSharpnessCoord ξ) := by
  unfold lgSharpnessPotential; rfl

private lemma lgSharpnessCoord_derivs {ξ : ℝ} (hξ : 0 < ξ) :
    deriv lgSharpnessCoord ξ = 1 + ξ⁻¹ ∧
    deriv (deriv lgSharpnessCoord) ξ = -(ξ ^ 2)⁻¹ ∧
    deriv (deriv (deriv lgSharpnessCoord)) ξ = 2 * (ξ ^ 3)⁻¹ := by
  have hd1 : ∀ t > (0 : ℝ), deriv lgSharpnessCoord t = 1 + t⁻¹ := fun t ht ↦ by
    have h : HasDerivAt (fun ξ ↦ ξ + Real.log ξ) (1 + t⁻¹) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_log ht.ne')
    rw [← lgSharpnessCoord_def] at h; exact h.deriv
  have hd2 : ∀ t > (0 : ℝ), deriv (deriv lgSharpnessCoord) t = -(t ^ 2)⁻¹ := fun t ht ↦ by
    have hev : deriv lgSharpnessCoord =ᶠ[𝓝 t] fun s ↦ 1 + s⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hd1 s hs
    have h : HasDerivAt (fun s : ℝ ↦ 1 + s⁻¹) (-(t ^ 2)⁻¹) t := by
      simpa only [zero_add] using (hasDerivAt_inv ht.ne').const_add 1
    rw [hev.deriv_eq, h.deriv]
  have hev2 : deriv (deriv lgSharpnessCoord) =ᶠ[𝓝 ξ] fun t ↦ -(t ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hξ] with t ht using hd2 t ht
  have h3 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 * (ξ ^ 3)⁻¹) ξ := by
    refine ((hasDerivAt_pow 2 ξ).inv (pow_ne_zero 2 hξ.ne')).neg.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hξ.ne']
  exact ⟨hd1 ξ hξ, hd2 ξ hξ, by rw [hev2.deriv_eq, h3.deriv]⟩

private lemma lgSharpnessPotential_eq_on_pos {ξ : ℝ} (hξ : 0 < ξ) :
    lgSharpnessPotential ξ =
      -2 / ξ - (4 * ξ ^ 2 + 12 * ξ + 5) / (4 * ξ ^ 2 * (ξ + 1) ^ 2) := by
  obtain ⟨hd1, hd2, hd3⟩ := lgSharpnessCoord_derivs hξ
  rw [lgSharpnessPotential_apply, hd1, hd2, hd3]
  have h1p : 1 + ξ⁻¹ ≠ 0 := by positivity
  field_simp [hξ.ne', h1p]; ring

private lemma tendsto_div_nat_floor_atTop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun k ↦ Nat.floor (x k)) atTop atTop ∧
    Tendsto (fun k ↦ x k / (Nat.floor (x k) : ℝ)) atTop (𝓝 1) := by
  have hn : Tendsto (fun k ↦ Nat.floor (x k)) atTop atTop := Filter.tendsto_atTop.mpr fun N ↦ by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hx N)
    exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ Nat.le_floor (hK k hk)⟩
  have hn1 : ∀ᶠ k in atTop, 1 ≤ Nat.floor (x k) := Filter.tendsto_atTop.mp hn 1
  have hxp : ∀ᶠ k in atTop, 0 ≤ x k := Filter.tendsto_atTop.mp hx 0
  have hge : ∀ᶠ k in atTop, (1 : ℝ) ≤ x k / (Nat.floor (x k) : ℝ) := by
    filter_upwards [hn1, hxp] with k hk hx0
    exact (one_le_div₀ (by exact_mod_cast Nat.succ_le_iff.mp hk)).mpr (Nat.floor_le hx0)
  have hle : ∀ᶠ k in atTop, x k / (Nat.floor (x k) : ℝ) ≤ 1 + ((Nat.floor (x k) : ℝ))⁻¹ := by
    filter_upwards [hn1] with k hk
    have hnp : (0 : ℝ) < Nat.floor (x k) := by exact_mod_cast Nat.succ_le_iff.mp hk
    calc x k / (Nat.floor (x k) : ℝ)
        ≤ ((Nat.floor (x k) : ℝ) + 1) / (Nat.floor (x k) : ℝ) :=
          div_le_div_of_nonneg_right (Nat.lt_floor_add_one (x k)).le hnp.le
      _ = 1 + ((Nat.floor (x k) : ℝ))⁻¹ := by rw [add_div, div_self hnp.ne', one_div]
  have hup : Tendsto (fun k ↦ 1 + ((Nat.floor (x k) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn))
  exact ⟨hn, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup hge hle⟩

private lemma sin_log_seq_eq {θ x : ℝ} {k n : ℕ} (hnp : (0 : ℝ) < n) (hx : 0 < x)
    (hx_eq : 2 * Real.pi * x = Real.exp (2 * Real.pi * (k : ℝ) + θ)) :
    Real.sin (2 * Real.pi * (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ))) =
      Real.sin (θ - Real.log (x / (n : ℝ))) := by
  have hlog : Real.log (2 * Real.pi * (n : ℝ)) =
      2 * Real.pi * (k : ℝ) + θ - Real.log (x / (n : ℝ)) := by
    rw [show 2 * Real.pi * (n : ℝ) = (2 * Real.pi * x) / (x / (n : ℝ)) by
      field_simp [Real.two_pi_pos.ne', hnp.ne', hx.ne'],
      Real.log_div (mul_pos Real.two_pi_pos hx).ne' (div_pos hx hnp).ne', hx_eq, Real.log_exp]
  rw [show 2 * Real.pi * (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) =
    (θ - Real.log (x / (n : ℝ))) + ((n + k : ℕ) : ℝ) * (2 * Real.pi) by
      rw [hlog]; push_cast; ring]
  exact Real.sin_add_nat_mul_two_pi _ _

private lemma tendsto_sin_sub_cos_eval {c₁ c₂ θ : ℝ}
    (hlim : Tendsto (fun ξ ↦ Real.sin (ξ + Real.log ξ) - (c₁ * Real.cos ξ + c₂ * Real.sin ξ))
      atTop (𝓝 0))
    (x : ℕ → ℝ) (hx_pos : ∀ k, 0 < x k)
    (hx_eq : ∀ k, 2 * Real.pi * x k = Real.exp (2 * Real.pi * (k : ℝ) + θ))
    (hx_top : Tendsto x atTop atTop) (n : ℕ → ℕ) (hn_eq : ∀ k, n k = Nat.floor (x k)) :
    c₁ = Real.sin θ := by
  obtain ⟨hn_top, hrat⟩ := tendsto_div_nat_floor_atTop hx_top
  simp_rw [← hn_eq] at hn_top hrat
  have hcomp := (hlim.comp
    ((tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop Real.two_pi_pos)).congr
      fun _ ↦ rfl
  have hlog : Tendsto (fun k ↦ Real.log (x k / (n k : ℝ))) atTop (𝓝 0) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Real.log_one] at hl; exact hl.congr fun _ ↦ rfl
  have hsin : Tendsto (fun k ↦ Real.sin (θ - Real.log (x k / (n k : ℝ))) - c₁)
      atTop (𝓝 (Real.sin θ - c₁)) := by
    simpa only [sub_zero, Function.comp_apply] using
      (Real.continuous_sin.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := θ)).sub hlog)).sub (tendsto_const_nhds (x := c₁))
  have heq : (fun k ↦ Real.sin (2 * Real.pi * (n k : ℝ) + Real.log (2 * Real.pi * (n k : ℝ))) -
      (c₁ * Real.cos (2 * Real.pi * (n k : ℝ)) +
        c₂ * Real.sin (2 * Real.pi * (n k : ℝ)))) =ᶠ[atTop]
      fun k ↦ Real.sin (θ - Real.log (x k / (n k : ℝ))) - c₁ := by
    filter_upwards [Filter.tendsto_atTop.mp hn_top 1] with k hk
    have hnp : (0 : ℝ) < n k := by exact_mod_cast Nat.succ_le_iff.mp hk
    rw [sin_log_seq_eq hnp (hx_pos k) (hx_eq k),
      show 2 * Real.pi * (n k : ℝ) = 0 + (n k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, add_zero]
  linarith [tendsto_nhds_unique hsin (hcomp.congr' heq)]

private lemma tendsto_sin_sub_cos_contradiction {c₁ c₂ : ℝ}
    (hlim : Tendsto (fun ξ ↦ Real.sin (ξ + Real.log ξ) - (c₁ * Real.cos ξ + c₂ * Real.sin ξ))
      atTop (𝓝 0)) : False := by
  have hθ : ∀ θ : ℝ, c₁ = Real.sin θ := fun θ ↦
    tendsto_sin_sub_cos_eval hlim (fun k ↦ Real.exp (2 * Real.pi * (k : ℝ) + θ) / (2 * Real.pi))
      (fun _ ↦ div_pos (Real.exp_pos _) Real.two_pi_pos)
      (fun k ↦ by field_simp [Real.two_pi_pos.ne'])
      (((Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
        Real.two_pi_pos).atTop_add tendsto_const_nhds)).atTop_div_const Real.two_pi_pos).congr
        fun _ ↦ rfl) (fun k ↦ Nat.floor _) (fun _ ↦ rfl)
  have h1 := hθ (Real.pi / 2)
  have h2 := hθ (-(Real.pi / 2))
  rw [Real.sin_pi_div_two] at h1; rw [Real.sin_neg, Real.sin_pi_div_two] at h2; linarith

/-- **Sharpness of `η ∈ L¹` via logarithmic phase drift**: `lgSharpnessSol` is `C²` and solves
`W'' + W = η W` on `[1, ∞)` with `η = lgSharpnessPotential` continuous on `[1, ∞)` and
`η(ξ) → 0` as `ξ → +∞`, yet `η ∉ L¹([1, ∞))` and `lgSharpnessSol(ξ) - (c₁ cos ξ + c₂ sin ξ)`
fails to converge to `0` for every `(c₁, c₂) ∈ ℝ²`. -/
theorem lg_not_integrableOn_sharpness_counterexample :
    (∀ ξ ≥ (1 : ℝ), ContDiffAt ℝ 2 lgSharpnessSol ξ) ∧
    (∀ ξ ≥ (1 : ℝ),
      deriv (deriv lgSharpnessSol) ξ + lgSharpnessSol ξ =
        lgSharpnessPotential ξ * lgSharpnessSol ξ) ∧
    ContinuousOn lgSharpnessPotential (Ici 1) ∧
    Tendsto lgSharpnessPotential atTop (𝓝 0) ∧
    ¬ IntegrableOn lgSharpnessPotential (Ici 1) ∧
    ∀ c₁ c₂ : ℝ, ¬ Tendsto (fun ξ ↦
      lgSharpnessSol ξ - (c₁ * Real.cos ξ + c₂ * Real.sin ξ)) atTop (𝓝 0) := by
  have hev_sol : ∀ ξ > (0 : ℝ),
      TauCeti.liouvilleTransform lgSharpnessCoord Real.sin =ᶠ[𝓝 ξ] lgSharpnessSol := fun ξ hξ ↦ by
    filter_upwards [Ioi_mem_nhds hξ] with t ht
    rw [TauCeti.liouvilleTransform_apply, lgSharpnessSol_apply, (lgSharpnessCoord_derivs ht).1]
  have hz_c3 : ∀ ξ > (0 : ℝ), ContDiffAt ℝ 3 lgSharpnessCoord ξ := fun ξ hξ ↦ by
    rw [lgSharpnessCoord_def]; exact contDiffAt_id.add (Real.contDiffAt_log.mpr hξ.ne')
  have hz_pos : ∀ ξ > (0 : ℝ), 0 < deriv lgSharpnessCoord ξ := fun ξ hξ ↦ by
    rw [(lgSharpnessCoord_derivs hξ).1]; positivity
  have hsol_c2 : ∀ ξ ≥ (1 : ℝ), ContDiffAt ℝ 2 lgSharpnessSol ξ := fun ξ hξ ↦ by
    have hξp : 0 < ξ := zero_lt_one.trans_le hξ
    exact (TauCeti.contDiffAt_liouvilleTransform lgSharpnessCoord Real.sin (hz_c3 ξ hξp)
      Real.contDiff_sin.contDiffAt (hz_pos ξ hξp)).congr_of_eventuallyEq (hev_sol ξ hξp).symm
  have hsol_ode : ∀ ξ ≥ (1 : ℝ), deriv (deriv lgSharpnessSol) ξ + lgSharpnessSol ξ =
      lgSharpnessPotential ξ * lgSharpnessSol ξ := fun ξ hξ ↦ by
    have hξp : 0 < ξ := zero_lt_one.trans_le hξ
    have heq_sin : deriv (deriv Real.sin) (lgSharpnessCoord ξ) =
        (-1 : ℝ) * Real.sin (lgSharpnessCoord ξ) := by rw [Real.deriv_sin, Real.deriv_cos]; simp
    have hlt := TauCeti.deriv_deriv_liouvilleTransform_of_eq lgSharpnessCoord Real.sin
      (fun _ ↦ (-1 : ℝ)) (hz_c3 ξ hξp) Real.contDiff_sin.contDiffAt (hz_pos ξ hξp) heq_sin
    have hpot_eq : TauCeti.liouvillePotential lgSharpnessCoord (fun _ ↦ (-1 : ℝ)) ξ =
        lgSharpnessPotential ξ - 1 := by
      rw [TauCeti.liouvillePotential_eq lgSharpnessCoord (fun _ ↦ (-1 : ℝ))
        (hz_c3 ξ hξp) (hz_pos ξ hξp), lgSharpnessPotential_apply]; ring
    rw [← (hev_sol ξ hξp).deriv.deriv.eq_of_nhds, hlt, (hev_sol ξ hξp).eq_of_nhds, hpot_eq]; ring
  have hpot_cont : ContinuousOn lgSharpnessPotential (Ici 1) := by
    have hc : ContinuousOn (fun ξ : ℝ ↦
        -2 / ξ - (4 * ξ ^ 2 + 12 * ξ + 5) / (4 * ξ ^ 2 * (ξ + 1) ^ 2)) (Ici 1) :=
      (continuousOn_const.div continuousOn_id fun x hx ↦ (zero_lt_one.trans_le hx).ne').sub
        ((((continuousOn_const.mul (continuousOn_id.pow 2)).add
          (continuousOn_const.mul continuousOn_id)).add continuousOn_const).div
          ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
            ((continuousOn_id.add continuousOn_const).pow 2)) fun x hx ↦ by
              have hxp : 0 < x := zero_lt_one.trans_le hx; positivity)
    exact hc.congr fun ξ hξ ↦ lgSharpnessPotential_eq_on_pos (zero_lt_one.trans_le hξ)
  have hpot_lim : Tendsto lgSharpnessPotential atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun ξ : ℝ ↦ ξ ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have h_num : Tendsto (fun ξ : ℝ ↦ 4 + 12 * ξ⁻¹ + 5 * (ξ ^ 2)⁻¹) atTop (𝓝 4) := by
      simpa using ((tendsto_const_nhds (x := (4 : ℝ))).add
        (tendsto_inv_atTop_zero.const_mul (12 : ℝ))).add
          (((tendsto_inv_atTop_zero.comp hpow2).const_mul (5 : ℝ)).congr fun _ ↦ rfl)
    have h2 : Tendsto (fun ξ : ℝ ↦ (4 * ξ ^ 2 + 12 * ξ + 5) / (4 * ξ ^ 2 * (ξ + 1) ^ 2))
        atTop (𝓝 0) := (h_num.div_atTop ((hpow2.comp (tendsto_id.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop
            (by norm_num : (0 : ℝ) < 4))).congr' <| by
      filter_upwards [eventually_gt_atTop 0] with ξ hξ
      simp only [Function.comp_apply, id_eq]; field_simp [hξ.ne']
    have hsub := (tendsto_const_nhds (x := (-2 : ℝ)).div_atTop tendsto_id).sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ using
      (lgSharpnessPotential_eq_on_pos hξ).symm
  have hnot_int : ¬ IntegrableOn lgSharpnessPotential (Ici 1) := fun hint ↦ by
    have hinv : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-1 : ℝ)) (Ioi 1) := by
      refine ((Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hint).neg).mono'
        ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦
          Or.inl (zero_lt_one.trans hx).ne').aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      have hξp : 0 < ξ := zero_lt_one.trans hξ
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hξp _), Real.rpow_neg_one,
        Pi.neg_apply, lgSharpnessPotential_eq_on_pos hξp]
      have hrem : 0 < (4 * ξ ^ 2 + 12 * ξ + 5) / (4 * ξ ^ 2 * (ξ + 1) ^ 2) := by positivity
      linarith [inv_pos.mpr hξp, show -(-2 / ξ) = 2 * ξ⁻¹ by ring]
    exact (by norm_num : ¬ (-1 : ℝ) < -1) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hinv)
  refine ⟨hsol_c2, hsol_ode, hpot_cont, hpot_lim, hnot_int, fun c₁ c₂ hlim ↦ ?_⟩
  have hroot : Tendsto (fun ξ : ℝ ↦ 1 - (Real.sqrt (1 + ξ⁻¹))⁻¹) atTop (𝓝 0) := by
    have hr0 := (Real.continuous_sqrt.tendsto 1).comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero)
    rw [Real.sqrt_one] at hr0
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hr0.congr fun _ ↦ rfl).inv₀ one_ne_zero)
  have hnorm : Tendsto (fun ξ : ℝ ↦ ‖1 - (Real.sqrt (1 + ξ⁻¹))⁻¹‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hroot.norm
  have hfactor : Tendsto (fun ξ ↦ (1 - (Real.sqrt (1 + ξ⁻¹))⁻¹) * Real.sin (ξ + Real.log ξ))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun ξ ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hnorm
  have hsin_lim :
      Tendsto (fun ξ ↦ Real.sin (ξ + Real.log ξ) - (c₁ * Real.cos ξ + c₂ * Real.sin ξ))
      atTop (𝓝 0) := by
    have hsum := hlim.add hfactor
    rw [zero_add] at hsum
    exact hsum.congr fun ξ ↦ by
      rw [lgSharpnessSol_apply, lgSharpnessCoord_apply, div_eq_mul_inv]; ring
  exact tendsto_sin_sub_cos_contradiction hsin_lim

end PowerWKBWitnesses

end ODE

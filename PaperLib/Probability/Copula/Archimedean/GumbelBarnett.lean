module

public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth Strict Laplace Generators and the Gumbel–Barnett Copula Family

This module develops smoothness and mixed-partial density calculus for strict Laplace-type
Archimedean copulas and constructs the Gumbel–Barnett parametric copula family for `θ ∈ (0, 1]`.

## Main declarations

* `ProbabilityTheory.continuousOn_strictLaplaceInv`,
  `ProbabilityTheory.hasDerivAt_strictLaplaceInv`: continuity on `(0, 1]` and inverse-function
  differentiability on `(0, 1)` of `strictLaplaceInv ψ`.
* `ProbabilityTheory.hasDerivAt_ofStrictLaplace_cdf_right`,
  `ProbabilityTheory.hasDerivAt_deriv_ofStrictLaplace_cdf`,
  `ProbabilityTheory.deriv_deriv_ofStrictLaplace_cdf`: first and mixed second partial derivatives
  of the clamped distribution function `(Copula.ofStrictLaplace ψ hψ).cdf` on `(0, 1)²`.
* `ProbabilityTheory.gumbelBarnettGen`, `ProbabilityTheory.hasDerivAt_gumbelBarnettGen`,
  `ProbabilityTheory.hasDerivAt_deriv_gumbelBarnettGen`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelBarnettGen_iff`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelBarnettGen`,
  `ProbabilityTheory.not_isStrictLaplaceGenerator_gumbelBarnettGen_two`,
  `ProbabilityTheory.strictLaplaceInv_gumbelBarnettGen`: the Gumbel–Barnett generator, its first
  and second derivatives, sharp parameter characterization `θ ∈ (0, 1]`, counterexample at `θ = 2`,
  and closed-form inverse.
* `ProbabilityTheory.Copula.gumbelBarnett`, `ProbabilityTheory.Copula.gumbelBarnett_apply_of_pos`,
  `ProbabilityTheory.Copula.swap_gumbelBarnett`, `ProbabilityTheory.Copula.gumbelBarnett_lt_indep`,
  `ProbabilityTheory.Copula.frechetLower_lt_gumbelBarnett`,
  `ProbabilityTheory.Copula.gumbelBarnett_strictAnti`,
  `ProbabilityTheory.Copula.tendsto_gumbelBarnett_nhdsGT_zero`,
  `ProbabilityTheory.Copula.hasDerivAt_deriv_gumbelBarnett_cdf`,
  `ProbabilityTheory.Copula.deriv_deriv_gumbelBarnett_cdf`: bundled Gumbel–Barnett copulas,
  symmetry, strict negative quadrant dependence, strict lower-bound separation, strict parameter
  antitonicity, right-hand convergence to `Copula.indep` as `θ → 0⁺`, and interior mixed-partial
  density.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Smooth Strict Laplace-Type Generator Inverses and Mixed-Partial Copula Density -/

/-- The inverse `strictLaplaceInv ψ` of a strict Laplace-type generator is continuous on
`(0, 1]`. -/
theorem continuousOn_strictLaplaceInv {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) :
    ContinuousOn (strictLaplaceInv ψ) (Set.Ioc 0 1) := by
  refine Metric.continuousOn_iff.mpr fun u₀ hu₀ ε hε ↦ ?_
  let s₀ := strictLaplaceInv ψ u₀
  have hs₀ : 0 ≤ s₀ := strictLaplaceInv_nonneg hψ hu₀.1
  have hψs₀ : ψ s₀ = u₀ := apply_strictLaplaceInv hψ hu₀
  let s₂ := s₀ + ε
  have hs₂ : 0 ≤ s₂ := by linarith
  have hψs₂_lt : ψ s₂ < u₀ := hψs₀ ▸ hψ.strictAntiOn hs₀ hs₂ (by linarith)
  have hψs₂_mem : ψ s₂ ∈ Set.Ioc (0 : ℝ) 1 := hψ.apply_mem_Ioc hs₂
  rcases eq_or_lt_of_le hs₀ with hs₀0 | hs₀_pos
  · refine ⟨u₀ - ψ s₂, sub_pos.mpr hψs₂_lt, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hu_gt : ψ s₂ < u := by linarith [(abs_lt.mp hdist).1]
    have hlt : strictLaplaceInv ψ u < s₂ := by
      have := strictAntiOn_strictLaplaceInv hψ hψs₂_mem hu hu_gt
      rwa [strictLaplaceInv_apply_self hψ hs₂] at this
    have hnn : 0 ≤ strictLaplaceInv ψ u := strictLaplaceInv_nonneg hψ hu.1
    rw [abs_lt]
    constructor <;> linarith
  · let s₁ := max 0 (s₀ - ε)
    have hs₁_nn : 0 ≤ s₁ := le_max_left _ _
    have hs₁_lt : s₁ < s₀ := max_lt hs₀_pos (by linarith)
    have hψs₁_gt : u₀ < ψ s₁ := hψs₀ ▸ hψ.strictAntiOn hs₁_nn hs₀ hs₁_lt
    have hψs₁_mem : ψ s₁ ∈ Set.Ioc (0 : ℝ) 1 := hψ.apply_mem_Ioc hs₁_nn
    refine ⟨min (u₀ - ψ s₂) (ψ s₁ - u₀), lt_min (sub_pos.mpr hψs₂_lt) (sub_pos.mpr hψs₁_gt),
      fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_min := abs_lt.mp hdist
    have hu_gt : ψ s₂ < u := by linarith [min_le_left (u₀ - ψ s₂) (ψ s₁ - u₀)]
    have hu_lt : u < ψ s₁ := by linarith [min_le_right (u₀ - ψ s₂) (ψ s₁ - u₀)]
    have h_upper : strictLaplaceInv ψ u < s₂ := by
      have := strictAntiOn_strictLaplaceInv hψ hψs₂_mem hu hu_gt
      rwa [strictLaplaceInv_apply_self hψ hs₂] at this
    have h_lower : s₁ < strictLaplaceInv ψ u := by
      have := strictAntiOn_strictLaplaceInv hψ hu hψs₁_mem hu_lt
      rwa [strictLaplaceInv_apply_self hψ hs₁_nn] at this
    have hs₁_ge : s₀ - ε ≤ s₁ := le_max_right _ _
    rw [abs_lt]
    constructor <;> linarith

/-- Inverse-function differentiability of `strictLaplaceInv ψ` at an interior point `u ∈ (0, 1)`
whenever `ψ` has nonzero derivative `ψ'` at `strictLaplaceInv ψ u`. -/
theorem hasDerivAt_strictLaplaceInv {ψ : ℝ → ℝ} (hψ : IsStrictLaplaceGenerator ψ) {u ψ' : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hd : HasDerivAt ψ ψ' (strictLaplaceInv ψ u)) (hψ' : ψ' ≠ 0) :
    HasDerivAt (strictLaplaceInv ψ) ψ'⁻¹ u := by
  have hIoc_nhds : Set.Ioc (0 : ℝ) 1 ∈ 𝓝 u :=
    Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) Ioo_subset_Ioc_self
  have hcont : ContinuousAt (strictLaplaceInv ψ) u :=
    (continuousOn_strictLaplaceInv hψ).continuousAt hIoc_nhds
  have hinv : ∀ᶠ y in 𝓝 u, ψ (strictLaplaceInv ψ y) = y :=
    Filter.mem_of_superset hIoc_nhds fun _ hy ↦ apply_strictLaplaceInv hψ hy
  exact hd.of_local_left_inverse hcont hψ' hinv

/-- First partial derivative in the second variable of the clamped strict Archimedean copula
distribution function `(Copula.ofStrictLaplace ψ hψ).cdf` at `(u, v₀) ∈ (0, 1)²`. -/
theorem hasDerivAt_ofStrictLaplace_cdf_right {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) {u v₀ : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'v : ψ' (strictLaplaceInv ψ v₀) ≠ 0) :
    HasDerivAt (fun v ↦ (Copula.ofStrictLaplace ψ hψ).cdf u v)
      (ψ' (strictLaplaceInv ψ u + strictLaplaceInv ψ v₀) / ψ' (strictLaplaceInv ψ v₀)) v₀ := by
  have hs_pos : 0 < strictLaplaceInv ψ u := strictLaplaceInv_pos hψ hu
  have ht₀_pos : 0 < strictLaplaceInv ψ v₀ := strictLaplaceInv_pos hψ hv₀
  have hinv_v : HasDerivAt (strictLaplaceInv ψ) (ψ' (strictLaplaceInv ψ v₀))⁻¹ v₀ :=
    hasDerivAt_strictLaplaceInv hψ hv₀ (hψ' _ ht₀_pos) hψ'v
  have hadd : HasDerivAt (fun v ↦ strictLaplaceInv ψ u + strictLaplaceInv ψ v)
      (ψ' (strictLaplaceInv ψ v₀))⁻¹ v₀ := by
    simpa using hinv_v.const_add (strictLaplaceInv ψ u)
  have hcomp : HasDerivAt (fun v ↦ ψ (strictLaplaceInv ψ u + strictLaplaceInv ψ v))
      (ψ' (strictLaplaceInv ψ u + strictLaplaceInv ψ v₀) / ψ' (strictLaplaceInv ψ v₀)) v₀ := by
    rw [div_eq_mul_inv]
    exact (hψ' _ (add_pos hs_pos ht₀_pos)).comp v₀ hadd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv₀.1 hv₀.2] with v hv
  rw [Copula.cdf_of_mem_Icc _ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩,
    Copula.ofStrictLaplace_apply_of_pos hψ hu.1 hv.1]

/-- Mixed second partial derivative (copula density) of `(Copula.ofStrictLaplace ψ hψ).cdf` at
`(u₀, v₀) ∈ (0, 1)²` in `HasDerivAt` form:
`∂_u (∂_v C(u, v₀))|_{u = u₀} = ψ''(s₀ + t₀) / (ψ'(s₀) ψ'(t₀))`. -/
theorem hasDerivAt_deriv_ofStrictLaplace_cdf {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) {u₀ v₀ ψ'' : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'u : ψ' (strictLaplaceInv ψ u₀) ≠ 0)
    (hψ'v : ψ' (strictLaplaceInv ψ v₀) ≠ 0)
    (hψ'' : HasDerivAt ψ' ψ'' (strictLaplaceInv ψ u₀ + strictLaplaceInv ψ v₀)) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ (Copula.ofStrictLaplace ψ hψ).cdf u v) v₀)
      (ψ'' / (ψ' (strictLaplaceInv ψ u₀) * ψ' (strictLaplaceInv ψ v₀))) u₀ := by
  have hs₀_pos : 0 < strictLaplaceInv ψ u₀ := strictLaplaceInv_pos hψ hu₀
  have hinv_u : HasDerivAt (strictLaplaceInv ψ) (ψ' (strictLaplaceInv ψ u₀))⁻¹ u₀ :=
    hasDerivAt_strictLaplaceInv hψ hu₀ (hψ' _ hs₀_pos) hψ'u
  have hadd : HasDerivAt (fun u ↦ strictLaplaceInv ψ u + strictLaplaceInv ψ v₀)
      (ψ' (strictLaplaceInv ψ u₀))⁻¹ u₀ := hinv_u.add_const (strictLaplaceInv ψ v₀)
  have hnum : HasDerivAt (fun u ↦ ψ' (strictLaplaceInv ψ u + strictLaplaceInv ψ v₀))
      (ψ'' * (ψ' (strictLaplaceInv ψ u₀))⁻¹) u₀ := hψ''.comp u₀ hadd
  have hdiv : HasDerivAt
      (fun u ↦ ψ' (strictLaplaceInv ψ u + strictLaplaceInv ψ v₀) / ψ' (strictLaplaceInv ψ v₀))
      (ψ'' / (ψ' (strictLaplaceInv ψ u₀) * ψ' (strictLaplaceInv ψ v₀))) u₀ := by
    convert hnum.div_const (ψ' (strictLaplaceInv ψ v₀)) using 1
    ring
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu
  exact (hasDerivAt_ofStrictLaplace_cdf_right hψ hu hv₀ hψ' hψ'v).deriv

/-- Explicit mixed second partial derivative identity for `(Copula.ofStrictLaplace ψ hψ).cdf` at
`(u₀, v₀) ∈ (0, 1)²`: `∂_u ∂_v C(u₀, v₀) = ψ''(s₀ + t₀) / (ψ'(s₀) ψ'(t₀))`. -/
theorem deriv_deriv_ofStrictLaplace_cdf {ψ ψ' : ℝ → ℝ}
    (hψ : IsStrictLaplaceGenerator ψ) {u₀ v₀ ψ'' : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ' : ∀ s > 0, HasDerivAt ψ (ψ' s) s)
    (hψ'u : ψ' (strictLaplaceInv ψ u₀) ≠ 0)
    (hψ'v : ψ' (strictLaplaceInv ψ v₀) ≠ 0)
    (hψ'' : HasDerivAt ψ' ψ'' (strictLaplaceInv ψ u₀ + strictLaplaceInv ψ v₀)) :
    deriv (fun u ↦ deriv (fun v ↦ (Copula.ofStrictLaplace ψ hψ).cdf u v) v₀) u₀ =
      ψ'' / (ψ' (strictLaplaceInv ψ u₀) * ψ' (strictLaplaceInv ψ v₀)) :=
  (hasDerivAt_deriv_ofStrictLaplace_cdf hψ hu₀ hv₀ hψ' hψ'u hψ'v hψ'').deriv

/-! ### 2. Gumbel–Barnett Generator and Parametric Copula Family -/

/-- The **Gumbel–Barnett Laplace generator** `ψ_{GB,θ}(s) = exp((1 - exp s) / θ)`. -/
def gumbelBarnettGen (θ s : ℝ) : ℝ := Real.exp ((1 - Real.exp s) / θ)

/-- Definitional unfolding of `gumbelBarnettGen`. -/
theorem gumbelBarnettGen_def (θ : ℝ) :
    gumbelBarnettGen θ = fun s ↦ Real.exp ((1 - Real.exp s) / θ) := (rfl)

/-- Pointwise evaluation of `gumbelBarnettGen`. -/
@[simp, grind =] theorem gumbelBarnettGen_apply (θ s : ℝ) :
    gumbelBarnettGen θ s = Real.exp ((1 - Real.exp s) / θ) := (rfl)

/-- First derivative of `gumbelBarnettGen θ`:
`ψ_{GB,θ}'(s) = -(exp s / θ) * ψ_{GB,θ}(s)`. -/
theorem hasDerivAt_gumbelBarnettGen (θ s : ℝ) :
    HasDerivAt (gumbelBarnettGen θ) (-(Real.exp s / θ) * gumbelBarnettGen θ s) s := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp t) / θ) (-(Real.exp s / θ)) s := by
    convert ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_exp s)).div_const θ using 1
    ring
  rw [gumbelBarnettGen_def]
  convert hinner.exp using 1
  dsimp only
  ring

/-- Explicit `deriv` formula for `gumbelBarnettGen θ`. -/
theorem deriv_gumbelBarnettGen (θ s : ℝ) :
    deriv (gumbelBarnettGen θ) s = -(Real.exp s / θ) * gumbelBarnettGen θ s :=
  (hasDerivAt_gumbelBarnettGen θ s).deriv

/-- Second derivative of `gumbelBarnettGen θ` for `θ ≠ 0`:
`ψ_{GB,θ}''(s) = (exp s * (exp s - θ) / θ²) * ψ_{GB,θ}(s)`. -/
theorem hasDerivAt_deriv_gumbelBarnettGen {θ : ℝ} (hθ : θ ≠ 0) (s : ℝ) :
    HasDerivAt (deriv (gumbelBarnettGen θ))
      ((Real.exp s * (Real.exp s - θ) / θ ^ 2) * gumbelBarnettGen θ s) s := by
  have hfun : deriv (gumbelBarnettGen θ) =
      fun t ↦ -(Real.exp t / θ) * gumbelBarnettGen θ t :=
    funext (deriv_gumbelBarnettGen θ)
  rw [hfun]
  have hf : HasDerivAt (fun t : ℝ ↦ -(Real.exp t / θ)) (-(Real.exp s / θ)) s :=
    ((Real.hasDerivAt_exp s).div_const θ).neg
  have hg : HasDerivAt (gumbelBarnettGen θ) (-(Real.exp s / θ) * gumbelBarnettGen θ s) s :=
    hasDerivAt_gumbelBarnettGen θ s
  convert hf.mul hg using 1
  field_simp [hθ]
  ring

/-- Explicit second `deriv` formula for `gumbelBarnettGen θ` (`θ ≠ 0`). -/
theorem deriv_deriv_gumbelBarnettGen {θ : ℝ} (hθ : θ ≠ 0) (s : ℝ) :
    deriv (deriv (gumbelBarnettGen θ)) s =
      (Real.exp s * (Real.exp s - θ) / θ ^ 2) * gumbelBarnettGen θ s :=
  (hasDerivAt_deriv_gumbelBarnettGen hθ s).deriv

/-- **Sharp parameter characterization of the Gumbel–Barnett generator**: for `θ > 0`,
`gumbelBarnettGen θ` is a strict Laplace-type generator on `[0, ∞)` if and only if `θ ≤ 1`. -/
theorem isStrictLaplaceGenerator_gumbelBarnettGen_iff {θ : ℝ} (hθ : 0 < θ) :
    IsStrictLaplaceGenerator (gumbelBarnettGen θ) ↔ θ ≤ 1 := by
  have hcont : Continuous (gumbelBarnettGen θ) := by
    rw [gumbelBarnettGen_def]
    exact Real.continuous_exp.comp ((continuous_const.sub Real.continuous_exp).div_const θ)
  constructor
  · intro hgen
    by_contra hgt
    push Not at hgt
    have hlog_pos : 0 < Real.log θ := Real.log_pos hgt
    have hsc : StrictConcaveOn ℝ (Set.Icc 0 (Real.log θ)) (gumbelBarnettGen θ) := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (Real.log θ)) hcont.continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      change deriv (deriv (gumbelBarnettGen θ)) s < 0
      rw [deriv_deriv_gumbelBarnettGen hθ.ne']
      have hexp_lt : Real.exp s < θ := by
        simpa [Real.exp_log hθ] using Real.exp_lt_exp.mpr hs.2
      have hnum_neg : Real.exp s * (Real.exp s - θ) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos s) (sub_neg.mpr hexp_lt)
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hθ))
        (Real.exp_pos _)
    have hstrict := hsc.2 (⟨le_rfl, hlog_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 (Real.log θ))
      (⟨hlog_pos.le, le_rfl⟩ : Real.log θ ∈ Set.Icc 0 (Real.log θ)) hlog_pos.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hconv := hgen.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (hlog_pos.le : Real.log θ ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact not_lt_of_ge hconv hstrict
  · intro hθ₁
    rw [isStrictLaplaceGenerator_iff]
    refine ⟨by simp [gumbelBarnettGen_apply], ?_, hcont.continuousOn, ?_, ?_⟩
    · have hinner : Tendsto (fun s : ℝ ↦ (1 - Real.exp s) / θ) atTop atBot := by
        have hsub : Tendsto (fun s : ℝ ↦ 1 - Real.exp s) atTop atBot := by
          simpa only [sub_eq_add_neg, Function.comp_apply] using
            tendsto_atBot_add_const_left _ (1 : ℝ)
              (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)
        exact hsub.atBot_div_const hθ
      rw [gumbelBarnettGen_def]
      exact Real.tendsto_exp_atBot.comp hinner
    · intro s₁ _ s₂ _ hlt
      simp only [gumbelBarnettGen_apply]
      exact Real.exp_lt_exp.mpr
        (div_lt_div_of_pos_right (sub_lt_sub_left (Real.exp_lt_exp.mpr hlt) 1) hθ)
    · refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont.continuousOn
        (fun s _ ↦ (hasDerivAt_gumbelBarnettGen θ s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦
          (hasDerivAt_deriv_gumbelBarnettGen hθ.ne' s).differentiableAt.differentiableWithinAt)
        ?_
      intro s hs
      rw [interior_Ici] at hs
      change 0 ≤ deriv (deriv (gumbelBarnettGen θ)) s
      rw [deriv_deriv_gumbelBarnettGen hθ.ne']
      have hexp_ge : θ ≤ Real.exp s := hθ₁.trans (Real.one_le_exp hs.le)
      exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos s).le (sub_nonneg.mpr hexp_ge))
        (sq_nonneg θ)) (Real.exp_pos _).le

/-- For every `θ ∈ (0, 1]`, `gumbelBarnettGen θ` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_gumbelBarnettGen {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    IsStrictLaplaceGenerator (gumbelBarnettGen θ) :=
  (isStrictLaplaceGenerator_gumbelBarnettGen_iff hθ₀).mpr hθ₁

/-- Sharpness witness: `gumbelBarnettGen 2` is not a strict Laplace-type generator on `[0, ∞)`. -/
theorem not_isStrictLaplaceGenerator_gumbelBarnettGen_two :
    ¬ IsStrictLaplaceGenerator (gumbelBarnettGen 2) := by
  rw [isStrictLaplaceGenerator_gumbelBarnettGen_iff (by norm_num)]
  norm_num

/-- Explicit inverse `ψ_{GB,θ}^{-1}(u) = log(1 - θ log u)` of the Gumbel–Barnett generator on
`(0, 1]`. -/
@[simp, grind =] theorem strictLaplaceInv_gumbelBarnettGen {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (gumbelBarnettGen θ) u = Real.log (1 - θ * Real.log u) := by
  have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2
  have harg_ge : 1 ≤ 1 - θ * Real.log u := by nlinarith
  have hs_nn : 0 ≤ Real.log (1 - θ * Real.log u) := Real.log_nonneg harg_ge
  have heval : gumbelBarnettGen θ (Real.log (1 - θ * Real.log u)) = u := by
    rw [gumbelBarnettGen_apply, Real.exp_log (by linarith),
      show (1 - (1 - θ * Real.log u)) / θ = Real.log u by field_simp [hθ₀.ne']; ring,
      Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁) hs_nn

namespace Copula

/-- The **Gumbel–Barnett copula** `C_{GB,θ}` with parameter `θ ∈ (0, 1]`. -/
def gumbelBarnett (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) : Copula :=
  ofStrictLaplace (gumbelBarnettGen θ) (isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁)

/-- Definitional unfolding of `Copula.gumbelBarnett`. -/
theorem gumbelBarnett_def (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    gumbelBarnett θ hθ₀ hθ₁ =
      ofStrictLaplace (gumbelBarnettGen θ) (isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁) :=
  (rfl)

/-- Explicit closed-form evaluation of `Copula.gumbelBarnett θ hθ₀ hθ₁` on `(0, 1] × (0, 1]`:
`C_{GB,θ}(u, v) = u v exp(-θ log u log v)`. -/
@[simp, grind =] theorem gumbelBarnett_apply_of_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    gumbelBarnett θ hθ₀ hθ₁ u v = (u : ℝ) * v * Real.exp (-θ * Real.log u * Real.log v) := by
  have hgen := isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁
  have hlu : Real.log (u : ℝ) ≤ 0 := Real.log_nonpos hu.le u.property.2
  have hlv : Real.log (v : ℝ) ≤ 0 := Real.log_nonpos hv.le v.property.2
  have hau : 0 < 1 - θ * Real.log (u : ℝ) := by nlinarith
  have hav : 0 < 1 - θ * Real.log (v : ℝ) := by nlinarith
  rw [gumbelBarnett_def, ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_gumbelBarnettGen hθ₀ hθ₁ ⟨hu, u.property.2⟩,
    strictLaplaceInv_gumbelBarnettGen hθ₀ hθ₁ ⟨hv, v.property.2⟩,
    gumbelBarnettGen_apply, Real.exp_add, Real.exp_log hau, Real.exp_log hav]
  have hexp_eq :
      (1 - (1 - θ * Real.log (u : ℝ)) * (1 - θ * Real.log (v : ℝ))) / θ =
        (Real.log (u : ℝ) + Real.log (v : ℝ)) + (-θ * Real.log (u : ℝ) * Real.log (v : ℝ)) := by
    field_simp [hθ₀.ne']
    ring
  rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_log hu, Real.exp_log hv]

/-- Every Gumbel–Barnett copula is symmetric. -/
@[simp] theorem swap_gumbelBarnett {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (gumbelBarnett θ hθ₀ hθ₁).swap = gumbelBarnett θ hθ₀ hθ₁ :=
  swap_ofStrictLaplace _ _

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem log_halfUnit_neg : Real.log (halfUnit : ℝ) < 0 :=
  Real.log_neg (by norm_num [halfUnit]) (by norm_num [halfUnit])

/-- Strict negative quadrant dependence of the Gumbel–Barnett copula:
`gumbelBarnett θ hθ₀ hθ₁ < indep` for every `θ ∈ (0, 1]`. -/
theorem gumbelBarnett_lt_indep {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    gumbelBarnett θ hθ₀ hθ₁ < indep := by
  have hle : gumbelBarnett θ hθ₀ hθ₁ ≤ indep := Copula.le_def.mpr fun u v ↦ by
    rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
    · rw [show u = 0 from Subtype.ext hu0.symm]; simp
    rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
    · rw [show v = 0 from Subtype.ext hv0.symm]; simp
    rw [gumbelBarnett_apply_of_pos hθ₀ hθ₁ hu hv, indep_apply]
    have hprod_nn : 0 ≤ Real.log (u : ℝ) * Real.log (v : ℝ) :=
      mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hu.le u.property.2)
          (Real.log_nonpos hv.le v.property.2)
    have hexp_le : Real.exp (-θ * Real.log (u : ℝ) * Real.log (v : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_pos hu hv]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  have hpos : 0 < (halfUnit : ℝ) := by norm_num [halfUnit]
  rw [gumbelBarnett_apply_of_pos hθ₀ hθ₁ hpos hpos, indep_apply] at hval
  have hsq_pos : 0 < Real.log (halfUnit : ℝ) * Real.log (halfUnit : ℝ) :=
    mul_pos_of_neg_of_neg log_halfUnit_neg log_halfUnit_neg
  have hexp_lt : Real.exp (-θ * Real.log (halfUnit : ℝ) * Real.log (halfUnit : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith [mul_pos hpos hpos]

/-- Strict lower-bound separation `frechetLower < gumbelBarnett θ hθ₀ hθ₁` for every
`θ ∈ (0, 1]`. -/
theorem frechetLower_lt_gumbelBarnett {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    frechetLower < gumbelBarnett θ hθ₀ hθ₁ := by
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  have hpos : 0 < (halfUnit : ℝ) := by norm_num [halfUnit]
  have hgb_pos : 0 < gumbelBarnett θ hθ₀ hθ₁ halfUnit halfUnit :=
    ofStrictLaplace_pos (isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁) hpos hpos
  rw [frechetLower_apply] at hval
  have hfl0 : max ((halfUnit : ℝ) + (halfUnit : ℝ) - 1) 0 = 0 := by norm_num [halfUnit]
  linarith

/-- **Strict parameter antitonicity of the Gumbel–Barnett copula family**:
`0 < θ₁ < θ₂ ≤ 1 → gumbelBarnett θ₂ < gumbelBarnett θ₁`. -/
theorem gumbelBarnett_strictAnti {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂ : θ₂ ≤ 1) :
    gumbelBarnett θ₂ (hθ₁.trans hθ₁₂) hθ₂ < gumbelBarnett θ₁ hθ₁ (hθ₁₂.le.trans hθ₂) := by
  have hθ₂₀ : 0 < θ₂ := hθ₁.trans hθ₁₂
  have hθ₁₁ : θ₁ ≤ 1 := hθ₁₂.le.trans hθ₂
  have hle : gumbelBarnett θ₂ hθ₂₀ hθ₂ ≤ gumbelBarnett θ₁ hθ₁ hθ₁₁ :=
    Copula.le_def.mpr fun u v ↦ by
      rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
      · rw [show u = 0 from Subtype.ext hu0.symm]; simp
      rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
      · rw [show v = 0 from Subtype.ext hv0.symm]; simp
      rw [gumbelBarnett_apply_of_pos hθ₂₀ hθ₂ hu hv, gumbelBarnett_apply_of_pos hθ₁ hθ₁₁ hu hv]
      have hprod_nn : 0 ≤ Real.log (u : ℝ) * Real.log (v : ℝ) :=
        mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hu.le u.property.2)
            (Real.log_nonpos hv.le v.property.2)
      have hexp_le : Real.exp (-θ₂ * Real.log (u : ℝ) * Real.log (v : ℝ)) ≤
          Real.exp (-θ₁ * Real.log (u : ℝ) * Real.log (v : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hexp_le (mul_pos hu hv).le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  have hpos : 0 < (halfUnit : ℝ) := by norm_num [halfUnit]
  rw [gumbelBarnett_apply_of_pos hθ₂₀ hθ₂ hpos hpos,
    gumbelBarnett_apply_of_pos hθ₁ hθ₁₁ hpos hpos] at hval
  have hsq_pos : 0 < Real.log (halfUnit : ℝ) * Real.log (halfUnit : ℝ) :=
    mul_pos_of_neg_of_neg log_halfUnit_neg log_halfUnit_neg
  have hexp_lt : Real.exp (-θ₂ * Real.log (halfUnit : ℝ) * Real.log (halfUnit : ℝ)) <
      Real.exp (-θ₁ * Real.log (halfUnit : ℝ) * Real.log (halfUnit : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  nlinarith [mul_pos hpos hpos]

/-- Pointwise convergence of the Gumbel–Barnett copula to the independence copula as `θ → 0⁺`. -/
theorem tendsto_gumbelBarnett_nhdsGT_zero (u v : unitInterval) :
    Tendsto (fun θ : Set.Ioc (0 : ℝ) 1 ↦ gumbelBarnett θ.val θ.property.1 θ.property.2 u v)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 (indep u v)) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]
    simpa using tendsto_const_nhds
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]
    simpa using tendsto_const_nhds
  have hcont : Continuous (fun t : ℝ ↦ (u : ℝ) * v * Real.exp (-t * Real.log u * Real.log v)) :=
    continuous_const.mul
      (Real.continuous_exp.comp ((continuous_neg.mul continuous_const).mul continuous_const))
  have htend : Tendsto (fun t : ℝ ↦ (u : ℝ) * v * Real.exp (-t * Real.log u * Real.log v))
      (𝓝[>] 0) (𝓝 (indep u v)) := by
    simpa [indep_apply] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine (htend.comp tendsto_comap).congr fun θ ↦ ?_
  exact (gumbelBarnett_apply_of_pos θ.property.1 θ.property.2 hu hv).symm

/-- Mixed second partial derivative (copula density) of `(Copula.gumbelBarnett θ hθ₀ hθ₁).cdf` on
`(0, 1)²` in `HasDerivAt` form:
`∂_u ∂_v C_{GB,θ}(u, v) = ((1 - θ log u)(1 - θ log v) - θ) exp(-θ log u log v)`. -/
theorem hasDerivAt_deriv_gumbelBarnett_cdf {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ (gumbelBarnett θ hθ₀ hθ₁).cdf u v) v₀)
      (((1 - θ * Real.log u₀) * (1 - θ * Real.log v₀) - θ) *
        Real.exp (-θ * Real.log u₀ * Real.log v₀)) u₀ := by
  have hgen := isStrictLaplaceGenerator_gumbelBarnettGen hθ₀ hθ₁
  set s₀ := strictLaplaceInv (gumbelBarnettGen θ) u₀
  set t₀ := strictLaplaceInv (gumbelBarnettGen θ) v₀
  have hs₀_eq : s₀ = Real.log (1 - θ * Real.log u₀) :=
    strictLaplaceInv_gumbelBarnettGen hθ₀ hθ₁ ⟨hu₀.1, hu₀.2.le⟩
  have ht₀_eq : t₀ = Real.log (1 - θ * Real.log v₀) :=
    strictLaplaceInv_gumbelBarnettGen hθ₀ hθ₁ ⟨hv₀.1, hv₀.2.le⟩
  have hlu : Real.log u₀ < 0 := Real.log_neg hu₀.1 hu₀.2
  have hlv : Real.log v₀ < 0 := Real.log_neg hv₀.1 hv₀.2
  have hau : 0 < 1 - θ * Real.log u₀ := by nlinarith
  have hav : 0 < 1 - θ * Real.log v₀ := by nlinarith
  have hes₀ : Real.exp s₀ = 1 - θ * Real.log u₀ := by rw [hs₀_eq, Real.exp_log hau]
  have het₀ : Real.exp t₀ = 1 - θ * Real.log v₀ := by rw [ht₀_eq, Real.exp_log hav]
  have hψs₀ : gumbelBarnettGen θ s₀ = u₀ := apply_strictLaplaceInv hgen ⟨hu₀.1, hu₀.2.le⟩
  have hψt₀ : gumbelBarnettGen θ t₀ = v₀ := apply_strictLaplaceInv hgen ⟨hv₀.1, hv₀.2.le⟩
  have hψ'u : deriv (gumbelBarnettGen θ) s₀ ≠ 0 := by
    rw [deriv_gumbelBarnettGen θ, hψs₀]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.exp_pos _).ne' hθ₀.ne')) hu₀.1.ne'
  have hψ'v : deriv (gumbelBarnettGen θ) t₀ ≠ 0 := by
    rw [deriv_gumbelBarnettGen θ, hψt₀]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Real.exp_pos _).ne' hθ₀.ne')) hv₀.1.ne'
  have hbase := hasDerivAt_deriv_ofStrictLaplace_cdf hgen hu₀ hv₀
    (fun s _ ↦ (hasDerivAt_gumbelBarnettGen θ s).congr_deriv
      (deriv_gumbelBarnettGen θ s).symm)
    hψ'u hψ'v (hasDerivAt_deriv_gumbelBarnettGen hθ₀.ne' (s₀ + t₀))
  rw [gumbelBarnett_def]
  convert hbase using 1
  have hψst : gumbelBarnettGen θ (s₀ + t₀) =
      u₀ * v₀ * Real.exp (-θ * Real.log u₀ * Real.log v₀) := by
    have hgb := gumbelBarnett_apply_of_pos hθ₀ hθ₁
      (u := ⟨u₀, hu₀.1.le, hu₀.2.le⟩) (v := ⟨v₀, hv₀.1.le, hv₀.2.le⟩) hu₀.1 hv₀.1
    rw [gumbelBarnett_def, ofStrictLaplace_apply_of_pos hgen hu₀.1 hv₀.1] at hgb
    exact hgb
  rw [deriv_gumbelBarnettGen θ s₀, deriv_gumbelBarnettGen θ t₀, hψs₀, hψt₀,
    hψst, Real.exp_add, hes₀, het₀]
  field_simp [hθ₀.ne', hu₀.1.ne', hv₀.1.ne', hau.ne', hav.ne']

/-- Explicit interior mixed second partial derivative (copula density) of
`(Copula.gumbelBarnett θ hθ₀ hθ₁).cdf` on `(0, 1)²`. -/
theorem deriv_deriv_gumbelBarnett_cdf {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    {u₀ v₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun u ↦ deriv (fun v ↦ (gumbelBarnett θ hθ₀ hθ₁).cdf u v) v₀) u₀ =
      ((1 - θ * Real.log u₀) * (1 - θ * Real.log v₀) - θ) *
        Real.exp (-θ * Real.log u₀ * Real.log v₀) :=
  (hasDerivAt_deriv_gumbelBarnett_cdf hθ₀ hθ₁ hu₀ hv₀).deriv

end Copula

end ProbabilityTheory

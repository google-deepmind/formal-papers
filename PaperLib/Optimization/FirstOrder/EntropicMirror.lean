module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

import Mathlib.Analysis.ODE.Gronwall

/-!
# Regularized Entropic Mirror Dynamics and Reverse Kullback–Leibler Lyapunov Functionals

Develops one-dimensional regularized entropic mirror-ascent geometry, ODE duality,
boundary-face and positivity invariance, the branch-free scalar reverse Kullback–Leibler
divergence bridged directly to `InformationTheory.klFun`, and the regularized entropic Bregman
Lyapunov functional with exact derivative cancellation, two-sided quadratic comparison bounds,
sublevel compactness, and sharpness bounds and counterexamples.

## Main declarations

- `Optimization.regEntropicFactor`: mobility factor `s ↦ s / (1 + η * s)` with `_def`, `_zero`,
  `_zero_reg`, positivity/ceiling bounds, inverse identities, derivative, `C^n` smoothness, and
  strict monotonicity.
- `Optimization.regEntropicPotential`, `Optimization.regEntropicMirrorDual`: regularized
  negative-entropy potential `ψ_η(s) = (η / 2) * s ^ 2 + s * log s`, dual variable
  `ψ_η'(s) = η * s + log s + 1`, derivatives, strong convexity, and strict convexity.
- `Optimization.hasDerivWithinAt_regEntropicMirrorDual_iff`,
  `Optimization.hasDerivAt_regEntropicMirrorDual_iff`: mirror-ascent ODE duality equivalences.
- `Optimization.eq_zero_of_regEntropicFactor_ode_zero`,
  `Optimization.eq_zero_of_regEntropicFactor_ode_zero_Ici`,
  `Optimization.pos_of_regEntropicFactor_ode_pos`,
  `Optimization.pos_of_regEntropicFactor_ode_pos_Ici`,
  `Optimization.abs_log_sub_le_of_regEntropicFactor_ode`,
  `Optimization.exp_bounds_of_regEntropicFactor_ode`: boundary-face invariance, positivity
  invariance, and two-sided exponential comparison bounds.
- `Optimization.klDivergenceScalar`: branch-free scalar reverse KL divergence
  `a * log (a / b) + b - a`, bridged to `InformationTheory.klFun`, with nonnegativity,
  definiteness, continuity, right derivative `1 - a / b`, sharp tangent bound, and blowup limits.
- `Optimization.regEntropicLyapunov`: regularized entropic Lyapunov functional
  `(η / 2) * (b - a) ^ 2 + klDivergenceScalar a b`, Bregman tangent-gap and `deriv` identities,
  exact derivative cancellation, two-sided quadratic bounds, coercivity, and sublevel compactness.
- `Optimization.exists_regEntropicLyapunov_nontrivial_witness`,
  `Optimization.exists_swapped_kl_deriv_ne`, `Optimization.klDivergenceScalar_zero_right_neg`,
  `Optimization.klDivergenceScalar_two_mul_eq_tangent`,
  `Optimization.exists_klDivergenceScalar_lt_sub`: positive and negative sharpness witnesses.

## References

* Waïss Azizian, Franck Iutzeler, Jérôme Malick, Panayotis Mertikopoulos, *The Rate of
  Convergence of Bregman Proximal Methods: Local Geometry Versus Regularity Versus Sharpness*,
  arXiv:2211.08043 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Real
open scoped ContDiff Topology

namespace Optimization

private lemma hasDerivAt_half_mul_sq_sub (c a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (c / 2) * (y - a) ^ 2) (c * (x - a)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2) (2 * (x - a)) x := by
    convert! (hasDerivAt_pow 2 (x - a)).comp x ((hasDerivAt_id x).sub_const a) using 1; ring
  convert! hp.const_mul (c / 2) using 1; ring

private lemma nonneg_of_deriv_sign_change {φ φ' : ℝ → ℝ} {a b : ℝ} (hφa : φ a = 0)
    (hcont : ContinuousOn φ (Icc (min a b) (max a b)))
    (hd : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt φ (φ' x) x)
    (hge : ∀ x ∈ Ioo a b, 0 ≤ φ' x) (hle : ∀ x ∈ Ioo b a, φ' x ≤ 0) :
    0 ≤ φ b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hcont hd
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hge x hx)
    exact hφa ▸ hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  · rw [min_eq_right hba, max_eq_left hba] at hcont hd
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont
      (fun x hx ↦ (hd x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hle x hx)
    exact hφa ▸ hanti ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba

/-! ### Regularized entropic mobility factor and potential -/

/-- The regularized entropic mobility factor `s ↦ s / (1 + η * s)`. -/
noncomputable def regEntropicFactor (η s : ℝ) : ℝ := s / (1 + η * s)

/-- Definitional unfolding of `regEntropicFactor`. -/
theorem regEntropicFactor_def (η s : ℝ) : regEntropicFactor η s = s / (1 + η * s) := rfl

@[simp, grind =] theorem regEntropicFactor_zero (η : ℝ) : regEntropicFactor η 0 = 0 := by
  simp [regEntropicFactor_def]

@[simp, grind =] theorem regEntropicFactor_zero_reg (s : ℝ) : regEntropicFactor 0 s = s := by
  simp [regEntropicFactor_def]

/-- Positivity of `regEntropicFactor η s` for `0 ≤ η` and `0 < s`. -/
theorem regEntropicFactor_pos {η s : ℝ} (hη : 0 ≤ η) (hs : 0 < s) :
    0 < regEntropicFactor η s := by rw [regEntropicFactor_def]; positivity

/-- Nonnegativity of `regEntropicFactor η s` for `0 ≤ η` and `0 ≤ s`. -/
theorem regEntropicFactor_nonneg {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) :
    0 ≤ regEntropicFactor η s := by rw [regEntropicFactor_def]; positivity

/-- Upper bound `regEntropicFactor η s ≤ s` for `0 ≤ η` and `0 ≤ s`. -/
theorem regEntropicFactor_le {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) :
    regEntropicFactor η s ≤ s := div_le_self hs (by nlinarith)

/-- Strict ceiling bound `regEntropicFactor η s < 1 / η` for `0 < η` and `0 ≤ s`. -/
theorem regEntropicFactor_lt_one_div {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) :
    regEntropicFactor η s < 1 / η := by
  rw [regEntropicFactor_def, div_lt_div_iff₀ (by positivity) hη]; linarith

/-- Multiplicative cancellation `regEntropicFactor η s * (s⁻¹ + η) = 1`. -/
theorem regEntropicFactor_mul_inv_add {η s : ℝ} (hs : s ≠ 0) (hden : 1 + η * s ≠ 0) :
    regEntropicFactor η s * (s⁻¹ + η) = 1 := by
  have h1 : s⁻¹ + η = (1 + η * s) / s := by rw [add_div, mul_div_cancel_right₀ _ hs, one_div]
  rw [regEntropicFactor_def, h1, div_mul_div_comm, mul_comm s (1 + η * s),
    div_self (mul_ne_zero hden hs)]

/-- Inverse mobility identity `1 / regEntropicFactor η s = 1 / s + η`. -/
theorem one_div_regEntropicFactor {η s : ℝ} (hs : s ≠ 0) (hden : 1 + η * s ≠ 0) :
    1 / regEntropicFactor η s = 1 / s + η := by
  have hfac : regEntropicFactor η s ≠ 0 := div_ne_zero hs hden
  rw [div_eq_iff hfac, one_div]
  exact (regEntropicFactor_mul_inv_add hs hden).symm.trans (mul_comm _ _)

/-- Derivative of `regEntropicFactor η` at any point `s` with `1 + η * s ≠ 0`. -/
theorem hasDerivAt_regEntropicFactor {η s : ℝ} (hden : 1 + η * s ≠ 0) :
    HasDerivAt (regEntropicFactor η) (1 / (1 + η * s) ^ 2) s := by
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + η * x) η s := by
    convert! ((hasDerivAt_id s).const_mul η).const_add (1 : ℝ) using 1; ring
  convert! (hasDerivAt_id s).div hden_d hden using 1
  simp only [id_eq]; ring

/-- Continuity of `regEntropicFactor η` on `{s : ℝ | 1 + η * s ≠ 0}`. -/
theorem continuousOn_regEntropicFactor (η : ℝ) :
    ContinuousOn (regEntropicFactor η) {s : ℝ | 1 + η * s ≠ 0} :=
  continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun _ hs ↦ hs)

/-- Continuity of `regEntropicFactor η` on `[0, ∞)` when `0 ≤ η`. -/
theorem continuousOn_regEntropicFactor_Ici {η : ℝ} (hη : 0 ≤ η) :
    ContinuousOn (regEntropicFactor η) (Ici 0) :=
  (continuousOn_regEntropicFactor η).mono fun s hs ↦
    ne_of_gt (by linarith [mul_nonneg hη hs])

/-- Smoothness (`C^n` for any `n : ℕ∞ω`) of `regEntropicFactor η` on `[0, ∞)` when `0 ≤ η`. -/
theorem contDiffOn_regEntropicFactor {η : ℝ} {n : ℕ∞ω} (hη : 0 ≤ η) :
    ContDiffOn ℝ n (regEntropicFactor η) (Ici 0) :=
  contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
    fun s hs ↦ ne_of_gt (by linarith [mul_nonneg hη hs])

/-- Strict monotonicity of `regEntropicFactor η` on `[0, ∞)` when `0 ≤ η`. -/
theorem strictMonoOn_regEntropicFactor {η : ℝ} (hη : 0 ≤ η) :
    StrictMonoOn (regEntropicFactor η) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_regEntropicFactor_Ici hη) ?_
  intro s hs; rw [interior_Ici] at hs
  have hden : 0 < 1 + η * s := by nlinarith [hs.out]
  rw [(hasDerivAt_regEntropicFactor hden.ne').deriv]; positivity

/-- The regularized negative-entropy potential `ψ_η(s) = (η / 2) * s ^ 2 + s * log s`.
Derivative theorems guard `0 < s` against Mathlib's totalized `Real.log`. -/
noncomputable def regEntropicPotential (η s : ℝ) : ℝ := (η / 2) * s ^ 2 + s * log s

/-- Definitional unfolding of `regEntropicPotential`. -/
theorem regEntropicPotential_def (η s : ℝ) :
    regEntropicPotential η s = (η / 2) * s ^ 2 + s * log s := rfl

@[simp, grind =] theorem regEntropicPotential_zero (η : ℝ) : regEntropicPotential η 0 = 0 := by
  simp [regEntropicPotential_def]

@[simp, grind =] theorem regEntropicPotential_zero_reg (s : ℝ) :
    regEntropicPotential 0 s = s * log s := by simp [regEntropicPotential_def]

/-- Continuity of `regEntropicPotential η` on `ℝ` (extending continuously to `0`). -/
theorem continuous_regEntropicPotential (η : ℝ) : Continuous (regEntropicPotential η) := by
  unfold regEntropicPotential; fun_prop

/-- The mirror-dual variable `ψ_η'(s) = η * s + log s + 1` on `(0, ∞)`. -/
noncomputable def regEntropicMirrorDual (η s : ℝ) : ℝ := η * s + log s + 1

/-- Definitional unfolding of `regEntropicMirrorDual`. -/
theorem regEntropicMirrorDual_def (η s : ℝ) :
    regEntropicMirrorDual η s = η * s + log s + 1 := rfl

@[simp, grind =] theorem regEntropicMirrorDual_zero_reg (s : ℝ) :
    regEntropicMirrorDual 0 s = log s + 1 := by simp [regEntropicMirrorDual_def]

/-- First derivative of `regEntropicPotential η` at `s > 0`:
`ψ_η'(s) = regEntropicMirrorDual η s`. -/
theorem hasDerivAt_regEntropicPotential {η s : ℝ} (hs : 0 < s) :
    HasDerivAt (regEntropicPotential η) (regEntropicMirrorDual η s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (η / 2) * x ^ 2) (η * s) s := by
    convert! (hasDerivAt_pow 2 s).const_mul (η / 2) using 1; ring
  convert! h1.add (hasDerivAt_mul_log hs.ne') using 1; rw [regEntropicMirrorDual_def]; ring

/-- Derivative of `regEntropicMirrorDual η` at `s > 0`: `(ψ_η')'(s) = η + s⁻¹`. -/
theorem hasDerivAt_regEntropicMirrorDual {η s : ℝ} (hs : 0 < s) :
    HasDerivAt (regEntropicMirrorDual η) (η + s⁻¹) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ η * x) η s := by
    convert! (hasDerivAt_id s).const_mul η using 1; ring
  convert! (h1.add (hasDerivAt_log hs.ne')).add_const (1 : ℝ) using 1

/-- Second derivative of `regEntropicPotential η` at `s > 0`: `ψ_η''(s) = η + s⁻¹`. -/
theorem deriv2_regEntropicPotential {η s : ℝ} (hs : 0 < s) :
    deriv^[2] (regEntropicPotential η) s = η + s⁻¹ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have heq : deriv (regEntropicPotential η) =ᶠ[𝓝 s] regEntropicMirrorDual η := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact (hasDerivAt_regEntropicPotential hx).deriv
  exact heq.deriv_eq.trans (hasDerivAt_regEntropicMirrorDual hs).deriv

/-- `regEntropicPotential η` is `η`-strongly convex on `[0, ∞)` for every `η : ℝ`. -/
theorem strongConvexOn_regEntropicPotential (η : ℝ) :
    StrongConvexOn (Ici 0) η (regEntropicPotential η) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun x : ℝ ↦ regEntropicPotential η x - η / 2 * ‖x‖ ^ 2) = fun x ↦ x * log x := by
    ext x; rw [regEntropicPotential_def, Real.norm_eq_abs, sq_abs]; ring
  exact hsub ▸ convexOn_mul_log

/-- `regEntropicPotential η` is `η`-strongly convex on `(0, ∞)` for every `η : ℝ`. -/
theorem strongConvexOn_Ioi_regEntropicPotential (η : ℝ) :
    StrongConvexOn (Ioi 0) η (regEntropicPotential η) :=
  ⟨convex_Ioi 0, fun _ hx _ hy _ _ ha hb hab ↦
    (strongConvexOn_regEntropicPotential η).2 hx.le hy.le ha hb hab⟩

/-- `regEntropicPotential η` is strictly convex on `[0, ∞)` whenever `0 ≤ η`. -/
theorem strictConvexOn_regEntropicPotential {η : ℝ} (hη : 0 ≤ η) :
    StrictConvexOn ℝ (Ici 0) (regEntropicPotential η) :=
  ((convexOn_pow 2).smul (by linarith : 0 ≤ η / 2)).add_strictConvexOn strictConvexOn_mul_log

/-- `regEntropicPotential η` is strictly convex on `(0, ∞)` whenever `0 ≤ η`. -/
theorem strictConvexOn_Ioi_regEntropicPotential {η : ℝ} (hη : 0 ≤ η) :
    StrictConvexOn ℝ (Ioi 0) (regEntropicPotential η) :=
  (strictConvexOn_regEntropicPotential hη).subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)

/-! ### Entropic mirror-ascent ODE duality -/

/-- Strict monotonicity of `regEntropicMirrorDual η` on `(0, ∞)` when `0 ≤ η`. -/
theorem strictMonoOn_regEntropicMirrorDual {η : ℝ} (hη : 0 ≤ η) :
    StrictMonoOn (regEntropicMirrorDual η) (Ioi 0) := fun _ hx _ _ hxy ↦ by
  rw [regEntropicMirrorDual_def, regEntropicMirrorDual_def]
  linarith [log_lt_log hx hxy, mul_le_mul_of_nonneg_left hxy.le hη]

/-- Forward chain rule for `regEntropicMirrorDual η` along a curve `s : ℝ → ℝ` with `0 < s t`. -/
theorem hasDerivWithinAt_regEntropicMirrorDual {η : ℝ} {s : ℝ → ℝ} {S : Set ℝ} {t d : ℝ}
    (hs : 0 < s t) (hd : HasDerivWithinAt s d S t) :
    HasDerivWithinAt (fun τ ↦ regEntropicMirrorDual η (s τ)) ((η + (s t)⁻¹) * d) S t :=
  (hasDerivAt_regEntropicMirrorDual hs).comp_hasDerivWithinAt t hd

/-- **Mirror-ascent ODE duality (within `S`)**: for `0 ≤ η`, a curve `s : ℝ → ℝ` differentiable
within `S` at `t` with `0 < s t`, `(d/dt)(η * s(t) + log(s(t)) + 1) = v` within `S` if and only
if `s'(t) = regEntropicFactor η (s(t)) * v` within `S`. -/
theorem hasDerivWithinAt_regEntropicMirrorDual_iff {η : ℝ} {s : ℝ → ℝ} {S : Set ℝ} {t v : ℝ}
    (hη : 0 ≤ η) (hs : 0 < s t) (hdiff : DifferentiableWithinAt ℝ s S t) :
    HasDerivWithinAt (fun τ ↦ regEntropicMirrorDual η (s τ)) v S t ↔
      HasDerivWithinAt s (regEntropicFactor η (s t) * v) S t := by
  have hden : 0 < 1 + η * s t := by nlinarith
  have hcancel := regEntropicFactor_mul_inv_add hs.ne' hden.ne'
  constructor
  · intro hv
    by_cases hbot : 𝓝[S \ {t}] t = ⊥
    · rw [hasDerivWithinAt_iff_tendsto_slope, hbot]; exact tendsto_bot
    · have : (𝓝[S \ {t}] t).NeBot := ⟨hbot⟩
      have hd := hdiff.hasDerivWithinAt
      have heq : (η + (s t)⁻¹) * derivWithin s S t = v := tendsto_nhds_unique
        (hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_regEntropicMirrorDual hs hd))
        (hasDerivWithinAt_iff_tendsto_slope.mp hv)
      have hval : derivWithin s S t = regEntropicFactor η (s t) * v := by
        calc derivWithin s S t
            = (regEntropicFactor η (s t) * ((s t)⁻¹ + η)) * derivWithin s S t := by
              rw [hcancel, one_mul]
          _ = regEntropicFactor η (s t) * ((η + (s t)⁻¹) * derivWithin s S t) := by ring
          _ = regEntropicFactor η (s t) * v := by rw [heq]
      rwa [← hval]
  · intro hs'
    convert hasDerivWithinAt_regEntropicMirrorDual hs hs' using 1
    calc v = (regEntropicFactor η (s t) * ((s t)⁻¹ + η)) * v := by rw [hcancel, one_mul]
      _ = (η + (s t)⁻¹) * (regEntropicFactor η (s t) * v) := by ring

/-- **Mirror-ascent ODE duality (full derivative)**: for `0 ≤ η` and `s` differentiable at `t`
with `0 < s t`, `(d/dt)(η * s(t) + log(s(t)) + 1) = v` iff
`s'(t) = regEntropicFactor η (s t) * v`. -/
theorem hasDerivAt_regEntropicMirrorDual_iff {η : ℝ} {s : ℝ → ℝ} {t v : ℝ}
    (hη : 0 ≤ η) (hs : 0 < s t) (hdiff : DifferentiableAt ℝ s t) :
    HasDerivAt (fun τ ↦ regEntropicMirrorDual η (s τ)) v t ↔
      HasDerivAt s (regEntropicFactor η (s t) * v) t := by
  simp only [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_regEntropicMirrorDual_iff hη hs hdiff.differentiableWithinAt

/-! ### Positivity and boundary-face invariance for regularized entropic ODEs -/

/-- **Boundary-face invariance on `[a, b]`**: if `s` solves
`s'(t) = regEntropicFactor η (s t) * v t` within `[a, b]` with bounded drive `v`,
`1 + η * s t > 0` on `[a, b]`, and `s t₀ = 0` at some `t₀ ∈ [a, b]`, then `s` vanishes
identically on `[a, b]`. -/
theorem eq_zero_of_regEntropicFactor_ode_zero {η a b t₀ M : ℝ} {s v : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs0 : s t₀ = 0)
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Icc a b) t)
    (hden : ∀ t ∈ Icc a b, 0 < 1 + η * s t) (hv : ∀ t ∈ Icc a b, |v t| ≤ M) :
    ∀ t ∈ Icc a b, s t = 0 := by
  have hs_cont : ContinuousOn s (Icc a b) := fun t ht ↦ (hode t ht).continuousWithinAt
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ht₀.1.trans ht₀.2))
    (continuousOn_const.add (continuousOn_const.mul hs_cont))
  set c : ℝ := 1 + η * s tm
  have hc_pos : 0 < c := hden tm htm
  have hnorm_bound : ∀ t ∈ Icc a b, ‖regEntropicFactor η (s t) * v t‖ ≤ (M / c) * ‖s t‖ := by
    intro t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, regEntropicFactor_def, abs_mul, abs_div,
      abs_of_pos (hden t ht)]
    have hdiv := div_le_div_of_nonneg_left (abs_nonneg (s t)) hc_pos (hmin ht)
    calc |s t| / (1 + η * s t) * |v t|
        ≤ |s t| / c * M :=
          mul_le_mul hdiv (hv t ht) (abs_nonneg _) (div_nonneg (abs_nonneg _) hc_pos.le)
      _ = (M / c) * |s t| := by ring
  intro t ht
  rcases le_total t₀ t with hle | hle
  · refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun x ↦ regEntropicFactor η (s x) * v x) (K := M / c)
      (hs_cont.mono (Icc_subset_Icc_left ht₀.1)) ?_ hs0
      (fun x hx ↦ hnorm_bound x ⟨ht₀.1.trans hx.1, hx.2.le⟩) t ⟨hle, ht.2⟩
    exact fun x hx ↦ (hode x ⟨ht₀.1.trans hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin <|
      mem_of_superset (Ico_mem_nhdsGE hx.2) fun _ hy ↦ ⟨ht₀.1.trans (hx.1.trans hy.1), hy.2.le⟩
  · let g : ℝ → ℝ := fun τ ↦ s (-τ)
    have hg_cont : ContinuousOn g (Icc (-t₀) (-a)) := hs_cont.comp continuous_neg.continuousOn
      fun _ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩
    have hg_all : ∀ τ ∈ Icc (-t₀) (-a), g τ = 0 :=
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f' := fun τ ↦ -(regEntropicFactor η (s (-τ)) * v (-τ))) (K := M / c) hg_cont
        (fun τ hτ ↦ by
          have hm : -τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩
          have hmaps : MapsTo (fun x : ℝ ↦ -x) (Ico τ (-a)) (Icc a b) :=
            fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hτ.1, hx.1, ht₀.2]⟩
          have hcomp : HasDerivWithinAt g (-(regEntropicFactor η (s (-τ)) * v (-τ)))
              (Ico τ (-a)) τ := by
            convert! (hode (-τ) hm).comp τ (hasDerivAt_neg τ).hasDerivWithinAt hmaps using 1; ring
          exact hcomp.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hτ.2))
        (by simp [g, hs0])
        (fun τ hτ ↦ by
          have hm : -τ ∈ Icc a b := ⟨by linarith [hτ.2], by linarith [hτ.1, ht₀.2]⟩
          simpa [g, norm_neg] using hnorm_bound (-τ) hm)
    simpa [g] using hg_all (-t) ⟨by linarith, by linarith [ht.1]⟩

/-- **Boundary-face invariance on `[0, ∞)`**: if `s` solves
`s'(t) = regEntropicFactor η (s t) * v t` within `[0, ∞)` with `1 + η * s t > 0` and locally
bounded drive `v`, and `s t₀ = 0` for some `t₀ ≥ 0`, then `s t = 0` for all `t ≥ 0`. -/
theorem eq_zero_of_regEntropicFactor_ode_zero_Ici {η t₀ : ℝ} {s v : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hs0 : s t₀ = 0)
    (hode : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Ici 0) t)
    (hden : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + η * s t)
    (hv_loc : ∀ T ≥ 0, ∃ M, ∀ t ∈ Icc 0 T, |v t| ≤ M) :
    ∀ t ∈ Ici (0 : ℝ), s t = 0 := fun t ht ↦ by
  obtain ⟨M, hM⟩ := hv_loc (max t₀ t) (ht₀.trans (le_max_left t₀ t))
  have hsub : Icc 0 (max t₀ t) ⊆ Ici 0 := fun _ hx ↦ hx.1
  exact eq_zero_of_regEntropicFactor_ode_zero ⟨ht₀, le_max_left t₀ t⟩ hs0
    (fun x hx ↦ (hode x (hsub hx)).mono hsub) (fun x hx ↦ hden x (hsub hx))
    hM t ⟨ht, le_max_right t₀ t⟩

/-- **Strict positivity invariance on `[a, b]`**: under the ODE hypotheses of
`eq_zero_of_regEntropicFactor_ode_zero`, `0 < s t₀` at some `t₀ ∈ [a, b]` implies `0 < s t` on
`[a, b]`. -/
theorem pos_of_regEntropicFactor_ode_pos {η a b t₀ M : ℝ} {s v : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hs_pos : 0 < s t₀)
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Icc a b) t)
    (hden : ∀ t ∈ Icc a b, 0 < 1 + η * s t) (hv : ∀ t ∈ Icc a b, |v t| ≤ M) :
    ∀ t ∈ Icc a b, 0 < s t := by
  have hs_cont : ContinuousOn s (Icc a b) := fun t ht ↦ (hode t ht).continuousWithinAt
  intro t ht; by_contra hle; push Not at hle
  obtain ⟨t₁, ht₁, hs1⟩ : ∃ t₁ ∈ Icc a b, s t₁ = 0 := by
    rcases le_total t₀ t with hord | hord
    · obtain ⟨t₁, ht₁, hs1⟩ := intermediate_value_Icc' hord
        (hs_cont.mono (Icc_subset_Icc ht₀.1 ht.2)) ⟨hle, hs_pos.le⟩
      exact ⟨t₁, ⟨ht₀.1.trans ht₁.1, ht₁.2.trans ht.2⟩, hs1⟩
    · obtain ⟨t₁, ht₁, hs1⟩ := intermediate_value_Icc hord
        (hs_cont.mono (Icc_subset_Icc ht.1 ht₀.2)) ⟨hle, hs_pos.le⟩
      exact ⟨t₁, ⟨ht.1.trans ht₁.1, ht₁.2.trans ht₀.2⟩, hs1⟩
  linarith [eq_zero_of_regEntropicFactor_ode_zero ht₁ hs1 hode hden hv t₀ ht₀]

/-- **Strict positivity invariance on `[0, ∞)`**: if `s` solves
`s'(t) = regEntropicFactor η (s t) * v t` within `[0, ∞)` with `1 + η * s t > 0` and locally
bounded drive `v`, and `0 < s t₀` for some `t₀ ≥ 0`, then `0 < s t` for all `t ≥ 0`. -/
theorem pos_of_regEntropicFactor_ode_pos_Ici {η t₀ : ℝ} {s v : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hs_pos : 0 < s t₀)
    (hode : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Ici 0) t)
    (hden : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + η * s t)
    (hv_loc : ∀ T ≥ 0, ∃ M, ∀ t ∈ Icc 0 T, |v t| ≤ M) :
    ∀ t ∈ Ici (0 : ℝ), 0 < s t := fun t ht ↦ by
  obtain ⟨M, hM⟩ := hv_loc (max t₀ t) (ht₀.trans (le_max_left t₀ t))
  have hsub : Icc 0 (max t₀ t) ⊆ Ici 0 := fun _ hx ↦ hx.1
  exact pos_of_regEntropicFactor_ode_pos ⟨ht₀, le_max_left t₀ t⟩ hs_pos
    (fun x hx ↦ (hode x (hsub hx)).mono hsub) (fun x hx ↦ hden x (hsub hx))
    hM t ⟨ht, le_max_right t₀ t⟩

/-- Logarithmic Lipschitz bound `|log (s t) - log (s t₀)| ≤ M * |t - t₀|` along a positive
solution of the regularized entropic ODE when `0 ≤ η` and `|v| ≤ M` on `[a, b]`. -/
theorem abs_log_sub_le_of_regEntropicFactor_ode {η a b t₀ M : ℝ} {s v : ℝ → ℝ}
    (hη : 0 ≤ η) (ht₀ : t₀ ∈ Icc a b) (hs_pos : 0 < s t₀)
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Icc a b) t)
    (hden : ∀ t ∈ Icc a b, 0 < 1 + η * s t) (hv : ∀ t ∈ Icc a b, |v t| ≤ M) :
    ∀ t ∈ Icc a b, |log (s t) - log (s t₀)| ≤ M * |t - t₀| := by
  have hall_pos := pos_of_regEntropicFactor_ode_pos ht₀ hs_pos hode hden hv
  have hf_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ log (s τ)) (v t / (1 + η * s t)) (Icc a b) t := fun t ht ↦ by
    convert! (hasDerivAt_log (hall_pos t ht).ne').comp_hasDerivWithinAt t (hode t ht) using 1
    rw [regEntropicFactor_def]; field_simp [(hall_pos t ht).ne', (hden t ht).ne']
  have hf_bound : ∀ t ∈ Icc a b, ‖v t / (1 + η * s t)‖ ≤ M := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden t ht)]
    exact (div_le_self (abs_nonneg _) (by nlinarith [hall_pos t ht])).trans (hv t ht)
  exact fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_deriv hf_bound (convex_Icc a b) ht₀ ht

/-- Quantitative two-sided exponential comparison bounds along a positive solution of the
regularized entropic ODE when `0 ≤ η` and `|v| ≤ M` on `[a, b]`. -/
theorem exp_bounds_of_regEntropicFactor_ode {η a b t₀ M : ℝ} {s v : ℝ → ℝ}
    (hη : 0 ≤ η) (ht₀ : t₀ ∈ Icc a b) (hs_pos : 0 < s t₀)
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt s (regEntropicFactor η (s t) * v t) (Icc a b) t)
    (hden : ∀ t ∈ Icc a b, 0 < 1 + η * s t) (hv : ∀ t ∈ Icc a b, |v t| ≤ M) :
    ∀ t ∈ Icc a b, s t₀ * exp (-M * |t - t₀|) ≤ s t ∧ s t ≤ s t₀ * exp (M * |t - t₀|) :=
  fun t ht ↦ by
    have hs_t := pos_of_regEntropicFactor_ode_pos ht₀ hs_pos hode hden hv t ht
    have hlog := abs_le.mp <|
      abs_log_sub_le_of_regEntropicFactor_ode hη ht₀ hs_pos hode hden hv t ht
    refine ⟨?_, ?_⟩
    · calc s t₀ * exp (-M * |t - t₀|)
          = exp (log (s t₀) + (-M * |t - t₀|)) := by rw [exp_add, exp_log hs_pos]
        _ ≤ exp (log (s t)) := exp_le_exp.mpr (by linarith [hlog.1])
        _ = s t := exp_log hs_t
    · calc s t = exp (log (s t)) := (exp_log hs_t).symm
        _ ≤ exp (log (s t₀) + M * |t - t₀|) := exp_le_exp.mpr (by linarith [hlog.2])
        _ = s t₀ * exp (M * |t - t₀|) := by rw [exp_add, exp_log hs_pos]

/-! ### Scalar reverse Kullback–Leibler divergence -/

/-- Branch-free scalar reverse Kullback–Leibler divergence (Bregman divergence of `s ↦ s * log s`):
`klDivergenceScalar a b = a * log (a / b) + b - a`. Satisfies `klDivergenceScalar 0 b = b` via
`0 * log 0 = 0` and agrees with `b * InformationTheory.klFun (a / b)` for `b ≠ 0`. -/
noncomputable def klDivergenceScalar (a b : ℝ) : ℝ := a * log (a / b) + b - a

/-- Definitional unfolding of `klDivergenceScalar`. -/
theorem klDivergenceScalar_def (a b : ℝ) :
    klDivergenceScalar a b = a * log (a / b) + b - a := rfl

@[simp, grind =] theorem klDivergenceScalar_zero_left (b : ℝ) :
    klDivergenceScalar 0 b = b := by simp [klDivergenceScalar_def]

@[simp, grind =] theorem klDivergenceScalar_self (a : ℝ) : klDivergenceScalar a a = 0 := by
  by_cases ha : a = 0 <;> simp [klDivergenceScalar_def, ha, div_self]

/-- Bridge to Mathlib's `InformationTheory.klFun`: `klDivergenceScalar a b = b * klFun (a / b)`
for `b ≠ 0`. -/
theorem klDivergenceScalar_eq_mul_klFun {a b : ℝ} (hb : b ≠ 0) :
    klDivergenceScalar a b = b * InformationTheory.klFun (a / b) := by
  rw [klDivergenceScalar_def, InformationTheory.klFun_apply]; field_simp

/-- Nonnegativity of `klDivergenceScalar a b` for `0 ≤ a` and `0 < b`. -/
theorem klDivergenceScalar_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ klDivergenceScalar a b := by
  rw [klDivergenceScalar_eq_mul_klFun hb.ne']
  exact mul_nonneg hb.le (InformationTheory.klFun_nonneg (div_nonneg ha hb.le))

/-- Definiteness of `klDivergenceScalar`: for `0 ≤ a` and `0 < b`,
`klDivergenceScalar a b = 0 ↔ b = a`. -/
theorem klDivergenceScalar_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klDivergenceScalar a b = 0 ↔ b = a := by
  rw [klDivergenceScalar_eq_mul_klFun hb.ne', mul_eq_zero, or_iff_right hb.ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg ha hb.le), div_eq_one_iff_eq hb.ne', eq_comm]

/-- Strict positivity of `klDivergenceScalar a b` for `0 ≤ a`, `0 < b`, and `b ≠ a`. -/
theorem klDivergenceScalar_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : b ≠ a) :
    0 < klDivergenceScalar a b :=
  lt_of_le_of_ne (klDivergenceScalar_nonneg ha hb)
    (fun h ↦ hne ((klDivergenceScalar_eq_zero_iff ha hb).mp h.symm))

/-- Joint continuity of `(a, b) ↦ klDivergenceScalar a b` on `[0, ∞) × (0, ∞)`. -/
theorem continuousOn_klDivergenceScalar :
    ContinuousOn (fun p : ℝ × ℝ ↦ klDivergenceScalar p.1 p.2) (Ici 0 ×ˢ Ioi 0) :=
  ContinuousOn.congr (continuousOn_snd.mul (InformationTheory.continuous_klFun.comp_continuousOn
    (continuousOn_fst.div continuousOn_snd fun _ hp ↦ hp.2.ne')))
    (fun _ hp ↦ klDivergenceScalar_eq_mul_klFun hp.2.ne')

/-- Continuity of `b ↦ klDivergenceScalar a b` on `(0, ∞)` for `0 ≤ a`. -/
theorem continuousOn_klDivergenceScalar_right {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (klDivergenceScalar a) (Ioi 0) :=
  continuousOn_klDivergenceScalar.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hb ↦ ⟨ha, hb⟩)

/-- Derivative of `b ↦ klDivergenceScalar a b` at `b > 0` for `0 ≤ a`: `1 - a / b`. -/
theorem hasDerivAt_klDivergenceScalar_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (klDivergenceScalar a) (1 - a / b) b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, sub_zero]
    rw [show klDivergenceScalar 0 = id from funext klDivergenceScalar_zero_left]
    exact hasDerivAt_id b
  · have hev : klDivergenceScalar a =ᶠ[𝓝 b] fun x : ℝ ↦ a * (log a - log x) + x - a := by
      filter_upwards [isOpen_Ioi.mem_nhds hb] with x hx
      rw [klDivergenceScalar_def, log_div ha_pos.ne' hx.ne']
    have hlog : HasDerivAt (fun x : ℝ ↦ log a - log x) (-b⁻¹) b := by
      convert! (hasDerivAt_const b (log a)).sub (hasDerivAt_log hb.ne') using 1; ring
    have hd : HasDerivAt (fun x : ℝ ↦ a * (log a - log x) + x - a) (1 - a / b) b := by
      convert! ((hlog.const_mul a).add (hasDerivAt_id b)).sub_const a using 1
      field_simp [hb.ne']; ring
    exact hd.congr_of_eventuallyEq hev

/-- Sharp linear tangent lower bound: `b / 2 - a * log 2 ≤ klDivergenceScalar a b` for
`0 ≤ a` and `0 < b` (equality at `b = 2 * a`). -/
theorem half_sub_mul_log_two_le_klDivergenceScalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b / 2 - a * log 2 ≤ klDivergenceScalar a b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, sub_zero, klDivergenceScalar_zero_left]; linarith
  · have hpos : 0 < b / (2 * a) := by positivity
    have hident : log (a / b) = -(log (b / (2 * a)) + log 2) := by
      have h1 : log (b / a) = log (b / (2 * a)) + log 2 := by
        rw [← log_mul hpos.ne' two_ne_zero]; congr 1; field_simp
      rw [log_div ha_pos.ne' hb.ne', ← neg_sub, ← log_div hb.ne' ha_pos.ne', h1]
    rw [klDivergenceScalar_def, hident]
    have hmul := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hpos) ha_pos.le
    have hsimp : a * (b / (2 * a) - 1) = b / 2 - a := by field_simp
    linarith

/-- Coercivity at `+∞`: `klDivergenceScalar a b → +∞` as `b → +∞` for `0 ≤ a`. -/
theorem tendsto_klDivergenceScalar_atTop {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (klDivergenceScalar a) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun b : ℝ ↦ b / 2 + -(a * log 2)) ?_
    ((tendsto_id.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  simpa [sub_eq_add_neg] using half_sub_mul_log_two_le_klDivergenceScalar ha hb

/-- Boundary barrier at `0⁺`: for `0 < a`, `klDivergenceScalar a b → +∞` as `b → 0⁺`. -/
theorem tendsto_klDivergenceScalar_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (klDivergenceScalar a) (𝓝[>] 0) atTop := by
  have heq : klDivergenceScalar a =ᶠ[𝓝[>] 0]
      fun b : ℝ ↦ (a * (-log b) + b) + (a * log a - a) := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [klDivergenceScalar_def, log_div ha.ne' hb.ne']; ring
  refine (tendsto_congr' heq).mpr ?_
  have h1 : Tendsto (fun b : ℝ ↦ a * (-log b)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop ha (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  exact (h1.atTop_add continuousWithinAt_id).atTop_add tendsto_const_nhds

/-! ### Regularized entropic Lyapunov functional and exact derivative cancellation -/

/-- Regularized entropic Lyapunov functional
`regEntropicLyapunov η a b = (η / 2) * (b - a) ^ 2 + klDivergenceScalar a b`,
the Bregman divergence `D_{ψ_η}(a, b)` of `regEntropicPotential η`. -/
noncomputable def regEntropicLyapunov (η a b : ℝ) : ℝ :=
  (η / 2) * (b - a) ^ 2 + klDivergenceScalar a b

/-- Definitional unfolding of `regEntropicLyapunov`. -/
theorem regEntropicLyapunov_def (η a b : ℝ) :
    regEntropicLyapunov η a b = (η / 2) * (b - a) ^ 2 + klDivergenceScalar a b := rfl

@[simp, grind =] theorem regEntropicLyapunov_self (η a : ℝ) :
    regEntropicLyapunov η a a = 0 := by simp [regEntropicLyapunov_def]

@[simp, grind =] theorem regEntropicLyapunov_zero_reg (a b : ℝ) :
    regEntropicLyapunov 0 a b = klDivergenceScalar a b := by simp [regEntropicLyapunov_def]

@[simp, grind =] theorem regEntropicLyapunov_zero_left (η b : ℝ) :
    regEntropicLyapunov η 0 b = (η / 2) * b ^ 2 + b := by simp [regEntropicLyapunov_def]

/-- Lower domination by the pure KL term when `0 ≤ η`. -/
theorem klDivergenceScalar_le_regEntropicLyapunov {η a b : ℝ} (hη : 0 ≤ η) :
    klDivergenceScalar a b ≤ regEntropicLyapunov η a b := by
  rw [regEntropicLyapunov_def]; linarith [show 0 ≤ (η / 2) * (b - a) ^ 2 by positivity]

/-- Nonnegativity of `regEntropicLyapunov η a b` for `0 ≤ η`, `0 ≤ a`, and `0 < b`. -/
theorem regEntropicLyapunov_nonneg {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ regEntropicLyapunov η a b :=
  (klDivergenceScalar_nonneg ha hb).trans (klDivergenceScalar_le_regEntropicLyapunov hη)

/-- Definiteness of `regEntropicLyapunov`: `regEntropicLyapunov η a b = 0 ↔ b = a`. -/
theorem regEntropicLyapunov_eq_zero_iff {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 < b) :
    regEntropicLyapunov η a b = 0 ↔ b = a :=
  ⟨fun h ↦ (klDivergenceScalar_eq_zero_iff ha hb).mp <|
    le_antisymm (h ▸ klDivergenceScalar_le_regEntropicLyapunov hη)
      (klDivergenceScalar_nonneg ha hb),
   fun h ↦ h ▸ regEntropicLyapunov_self η a⟩

/-- Strict positivity of `regEntropicLyapunov η a b` for `0 ≤ η`, `0 ≤ a`, `0 < b`, `b ≠ a`. -/
theorem regEntropicLyapunov_pos {η a b : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 < b) (hne : b ≠ a) :
    0 < regEntropicLyapunov η a b :=
  lt_of_le_of_ne (regEntropicLyapunov_nonneg hη ha hb)
    (fun h ↦ hne ((regEntropicLyapunov_eq_zero_iff hη ha hb).mp h.symm))

/-- Joint continuity of `(a, b) ↦ regEntropicLyapunov η a b` on `[0, ∞) × (0, ∞)`. -/
theorem continuousOn_regEntropicLyapunov (η : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ regEntropicLyapunov η p.1 p.2) (Ici 0 ×ˢ Ioi 0) :=
  (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow 2)).add
    continuousOn_klDivergenceScalar

/-- Continuity of `b ↦ regEntropicLyapunov η a b` on `(0, ∞)` for `0 ≤ a`. -/
theorem continuousOn_regEntropicLyapunov_right (η : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (regEntropicLyapunov η a) (Ioi 0) :=
  (continuousOn_regEntropicLyapunov η).comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hb ↦ ⟨ha, hb⟩)

/-- **Exact Bregman tangent-gap identity**: for `0 ≤ a` (including `a = 0`) and `0 < b`,
`regEntropicLyapunov η a b = ψ_η(a) - ψ_η(b) - ψ_η'(b) * (a - b)`. -/
theorem regEntropicLyapunov_eq_tangent_gap {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    regEntropicLyapunov η a b =
      regEntropicPotential η a - regEntropicPotential η b -
        regEntropicMirrorDual η b * (a - b) := by
  rw [regEntropicLyapunov_def, regEntropicPotential_def, regEntropicPotential_def,
    regEntropicMirrorDual_def, klDivergenceScalar_def]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, log_zero, mul_zero, zero_add, sub_zero, zero_pow two_ne_zero]; ring
  · rw [log_div ha_pos.ne' hb.ne']; ring

/-- **Exact Bregman identity via `deriv`**: for `0 ≤ a` and `0 < b`,
`regEntropicLyapunov η a b = ψ_η(a) - ψ_η(b) - deriv ψ_η b * (a - b)`. -/
theorem regEntropicLyapunov_eq_deriv_gap {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    regEntropicLyapunov η a b =
      regEntropicPotential η a - regEntropicPotential η b -
        deriv (regEntropicPotential η) b * (a - b) := by
  rw [regEntropicLyapunov_eq_tangent_gap ha hb, (hasDerivAt_regEntropicPotential hb).deriv]

/-- Derivative of `b ↦ regEntropicLyapunov η a b` at `b > 0` for `0 ≤ a`:
`(b - a) * (η + b⁻¹)`. -/
theorem hasDerivAt_regEntropicLyapunov_right {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (regEntropicLyapunov η a) ((b - a) * (η + b⁻¹)) b := by
  convert! (hasDerivAt_half_mul_sq_sub η a b).add
    (hasDerivAt_klDivergenceScalar_right ha hb) using 1
  field_simp [hb.ne']

/-- **Exact derivative cancellation along mirror-ascent curves (within `S`)**: for `0 ≤ η`,
`0 ≤ a`, `0 < b t`, and `HasDerivWithinAt b (regEntropicFactor η (b t) * v) S t`,
`d/dt (regEntropicLyapunov η a (b t)) = (b t - a) * v` within `S` at `t`. -/
theorem hasDerivWithinAt_regEntropicLyapunov_comp {η a v t : ℝ} {b : ℝ → ℝ} {S : Set ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hb_pos : 0 < b t)
    (hb : HasDerivWithinAt b (regEntropicFactor η (b t) * v) S t) :
    HasDerivWithinAt (fun τ ↦ regEntropicLyapunov η a (b τ)) ((b t - a) * v) S t := by
  have hden : 0 < 1 + η * b t := by nlinarith
  have hcancel := regEntropicFactor_mul_inv_add hb_pos.ne' hden.ne'
  convert! (hasDerivAt_regEntropicLyapunov_right (η := η) ha hb_pos).comp_hasDerivWithinAt t hb
    using 1
  calc (b t - a) * v
      = (b t - a) * ((regEntropicFactor η (b t) * ((b t)⁻¹ + η)) * v) := by rw [hcancel, one_mul]
    _ = (b t - a) * (η + (b t)⁻¹) * (regEntropicFactor η (b t) * v) := by ring

/-- **Exact derivative cancellation along mirror-ascent curves (full derivative)**: for `0 ≤ η`,
`0 ≤ a`, `0 < b t`, and `HasDerivAt b (regEntropicFactor η (b t) * v) t`,
`d/dt (regEntropicLyapunov η a (b t)) = (b t - a) * v` at `t`. -/
theorem hasDerivAt_regEntropicLyapunov_comp {η a v t : ℝ} {b : ℝ → ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hb_pos : 0 < b t)
    (hb : HasDerivAt b (regEntropicFactor η (b t) * v) t) :
    HasDerivAt (fun τ ↦ regEntropicLyapunov η a (b τ)) ((b t - a) * v) t := by
  rw [← hasDerivWithinAt_univ] at hb ⊢
  exact hasDerivWithinAt_regEntropicLyapunov_comp hη ha hb_pos hb

/-! ### Sharp two-sided quadratic comparison bounds -/

/-- Sharp quadratic lower bound on `klDivergenceScalar`: whenever `0 ≤ a ≤ M` and `0 < b ≤ M`,
`(M⁻¹ / 2) * (b - a) ^ 2 ≤ klDivergenceScalar a b`. -/
theorem klDivergenceScalar_ge_half_inv_mul_sq {a b M : ℝ}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 < b) (hbM : b ≤ M) :
    (M⁻¹ / 2) * (b - a) ^ 2 ≤ klDivergenceScalar a b := by
  have hM : 0 < M := lt_of_lt_of_le hb0 hbM
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [sub_zero, klDivergenceScalar_zero_left]
    have h1 : M⁻¹ * b ≤ 1 := by rw [inv_mul_le_iff₀ hM]; linarith
    nlinarith
  · set φ : ℝ → ℝ := fun x ↦ klDivergenceScalar a x - (M⁻¹ / 2) * (x - a) ^ 2
    have hmin_pos : 0 < min a b := lt_min ha_pos hb0
    have hcont : ContinuousOn φ (Icc (min a b) (max a b)) :=
      ((continuousOn_klDivergenceScalar_right ha0).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).mono
        fun _ hx ↦ hmin_pos.trans_le hx.1
    have hge : 0 ≤ φ b := nonneg_of_deriv_sign_change (by simp [φ]) hcont
      (fun x hx ↦ by
        have hx0 : 0 < x := hmin_pos.trans hx.1
        convert! (hasDerivAt_klDivergenceScalar_right ha0 hx0).sub
          (hasDerivAt_half_mul_sq_sub M⁻¹ a x) using 1
        field_simp [hx0.ne'])
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr hx.1.le)
        (sub_nonneg.mpr (inv_anti₀ (ha_pos.trans hx.1) (hx.2.le.trans hbM))))
      (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le)
        (sub_nonneg.mpr (inv_anti₀ (hb0.trans hx.1) (hx.2.le.trans haM))))
    dsimp only [φ] at hge; linarith

/-- Sharp quadratic upper bound on `klDivergenceScalar`: whenever `0 < m`, `m ≤ a`, and `m ≤ b`,
`klDivergenceScalar a b ≤ (m⁻¹ / 2) * (b - a) ^ 2`. -/
theorem klDivergenceScalar_le_half_inv_mul_sq {a b m : ℝ}
    (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    klDivergenceScalar a b ≤ (m⁻¹ / 2) * (b - a) ^ 2 := by
  have ha0 : 0 ≤ a := (hm.trans_le hma).le
  set ψ : ℝ → ℝ := fun x ↦ (m⁻¹ / 2) * (x - a) ^ 2 - klDivergenceScalar a x
  have hm_le : m ≤ min a b := le_min hma hmb
  have hcont : ContinuousOn ψ (Icc (min a b) (max a b)) :=
    ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
      (continuousOn_klDivergenceScalar_right ha0)).mono fun _ hx ↦ hm.trans_le (hm_le.trans hx.1)
  have hge : 0 ≤ ψ b := nonneg_of_deriv_sign_change (by simp [ψ]) hcont
    (fun x hx ↦ by
      have hx0 : 0 < x := hm.trans_le (hm_le.trans hx.1.le)
      convert! (hasDerivAt_half_mul_sq_sub m⁻¹ a x).sub
        (hasDerivAt_klDivergenceScalar_right ha0 hx0) using 1
      field_simp [hx0.ne'])
    (fun x hx ↦ mul_nonneg (sub_nonneg.mpr hx.1.le)
      (sub_nonneg.mpr (inv_anti₀ hm (hma.trans hx.1.le))))
    (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le)
      (sub_nonneg.mpr (inv_anti₀ hm (hmb.trans hx.1.le))))
  dsimp only [ψ] at hge; linarith

/-- Quadratic lower bound on `regEntropicLyapunov` for `0 ≤ a ≤ M` and `0 < b ≤ M`. -/
theorem regEntropicLyapunov_ge_quadratic {η a b M : ℝ}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 < b) (hbM : b ≤ M) :
    ((η + M⁻¹) / 2) * (b - a) ^ 2 ≤ regEntropicLyapunov η a b := by
  rw [regEntropicLyapunov_def]; linarith [klDivergenceScalar_ge_half_inv_mul_sq ha0 haM hb0 hbM]

/-- Quadratic upper bound on `regEntropicLyapunov` for `0 < m`, `m ≤ a`, and `m ≤ b`. -/
theorem regEntropicLyapunov_le_quadratic {η a b m : ℝ}
    (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    regEntropicLyapunov η a b ≤ ((η + m⁻¹) / 2) * (b - a) ^ 2 := by
  rw [regEntropicLyapunov_def]; linarith [klDivergenceScalar_le_half_inv_mul_sq hm hma hmb]

/-- Two-sided quadratic comparison on a compact positive interval `[m, M] ⊂ (0, ∞)`. -/
theorem regEntropicLyapunov_quadratic_bounds {η a b m M : ℝ}
    (hm : 0 < m) (ha : a ∈ Icc m M) (hb : b ∈ Icc m M) :
    ((η + M⁻¹) / 2) * (b - a) ^ 2 ≤ regEntropicLyapunov η a b ∧
      regEntropicLyapunov η a b ≤ ((η + m⁻¹) / 2) * (b - a) ^ 2 :=
  ⟨regEntropicLyapunov_ge_quadratic (hm.trans_le ha.1).le ha.2 (hm.trans_le hb.1) hb.2,
    regEntropicLyapunov_le_quadratic hm ha.1 hb.1⟩

/-! ### Coercivity and sublevel compactness -/

/-- Coercivity at `+∞`: `regEntropicLyapunov η a b → +∞` as `b → +∞` for `0 ≤ η`, `0 ≤ a`. -/
theorem tendsto_regEntropicLyapunov_atTop {η a : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) :
    Tendsto (regEntropicLyapunov η a) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ klDivergenceScalar_le_regEntropicLyapunov hη)
    (tendsto_klDivergenceScalar_atTop ha)

/-- Boundary blowup at `0⁺`: `regEntropicLyapunov η a b → +∞` as `b → 0⁺` for `0 ≤ η`, `0 < a`. -/
theorem tendsto_regEntropicLyapunov_nhdsGT_zero {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a) :
    Tendsto (regEntropicLyapunov η a) (𝓝[>] 0) atTop :=
  tendsto_atTop_mono (fun _ ↦ klDivergenceScalar_le_regEntropicLyapunov hη)
    (tendsto_klDivergenceScalar_nhdsGT_zero ha)

/-- Explicit upper bound on sublevel sets: if `0 ≤ η`, `0 ≤ a`, `0 < b`, and
`regEntropicLyapunov η a b ≤ C`, then `b ≤ 2 * (C + a * log 2)`. -/
theorem le_two_mul_add_mul_log_two_of_regEntropicLyapunov_le {η a b C : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hb : 0 < b) (hC : regEntropicLyapunov η a b ≤ C) :
    b ≤ 2 * (C + a * log 2) := by
  linarith [half_sub_mul_log_two_le_klDivergenceScalar ha hb,
    klDivergenceScalar_le_regEntropicLyapunov (a := a) (b := b) hη]

/-- Sharp boundary upper bound at `a = 0`: `0 ≤ η` and `regEntropicLyapunov η 0 b ≤ C` imply
`b ≤ C`. -/
theorem le_of_regEntropicLyapunov_zero_left_le {η b C : ℝ}
    (hη : 0 ≤ η) (hC : regEntropicLyapunov η 0 b ≤ C) : b ≤ C := by
  rw [regEntropicLyapunov_zero_left] at hC
  linarith [show 0 ≤ (η / 2) * b ^ 2 by positivity]

/-- Explicit positive lower bound on sublevel sets away from `0`: if `0 ≤ η`, `0 < a`, `0 < b`,
and `regEntropicLyapunov η a b ≤ C`, then `a * exp (-(1 + C / a)) < b`. -/
theorem mul_exp_neg_lt_of_regEntropicLyapunov_le {η a b C : ℝ}
    (hη : 0 ≤ η) (ha : 0 < a) (hb : 0 < b) (hC : regEntropicLyapunov η a b ≤ C) :
    a * exp (-(1 + C / a)) < b := by
  have hkl : klDivergenceScalar a b ≤ C := (klDivergenceScalar_le_regEntropicLyapunov hη).trans hC
  rw [klDivergenceScalar_def] at hkl
  have hlog : log (a / b) < 1 + C / a := by
    refine lt_of_mul_lt_mul_left ?_ ha.le
    have : a * (1 + C / a) = a + C := by field_simp [ha.ne']
    linarith
  have hexp : a / b < exp (1 + C / a) := by rwa [← exp_log (div_pos ha hb), exp_lt_exp]
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith [(div_lt_iff₀ hb).mp hexp]

/-- **Sublevel compactness (positive anchor)**: for `0 ≤ η`, `0 < a`, and any `C : ℝ`, the
positive sublevel set `{b : ℝ | 0 < b ∧ regEntropicLyapunov η a b ≤ C}` is compact. -/
theorem isCompact_sublevel_regEntropicLyapunov {η a C : ℝ} (hη : 0 ≤ η) (ha : 0 < a) :
    IsCompact {b : ℝ | 0 < b ∧ regEntropicLyapunov η a b ≤ C} := by
  set m : ℝ := a * exp (-(1 + C / a))
  set M : ℝ := 2 * (C + a * log 2)
  have hm : 0 < m := by positivity
  have heq : {b : ℝ | 0 < b ∧ regEntropicLyapunov η a b ≤ C} =
      Icc m M ∩ (regEntropicLyapunov η a) ⁻¹' Iic C := by
    ext b; simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hb, hle⟩ ↦ ⟨⟨(mul_exp_neg_lt_of_regEntropicLyapunov_le hη ha hb hle).le,
      le_two_mul_add_mul_log_two_of_regEntropicLyapunov_le hη ha.le hb hle⟩, hle⟩,
      fun ⟨⟨hmb, _⟩, hle⟩ ↦ ⟨lt_of_lt_of_le hm hmb, hle⟩⟩
  rw [heq]
  have hcont : ContinuousOn (regEntropicLyapunov η a) (Icc m M) :=
    (continuousOn_regEntropicLyapunov_right η ha.le).mono fun _ hx ↦ lt_of_lt_of_le hm hx.1
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left

/-- **Sublevel compactness (boundary anchor `a = 0`)**: for `0 ≤ η` and any `C : ℝ`, the
nonnegative sublevel set `{b : ℝ | 0 ≤ b ∧ regEntropicLyapunov η 0 b ≤ C}` is compact. -/
theorem isCompact_sublevel_regEntropicLyapunov_zero {η C : ℝ} (hη : 0 ≤ η) :
    IsCompact {b : ℝ | 0 ≤ b ∧ regEntropicLyapunov η 0 b ≤ C} := by
  have heq : {b : ℝ | 0 ≤ b ∧ regEntropicLyapunov η 0 b ≤ C} =
      Icc 0 C ∩ (regEntropicLyapunov η 0) ⁻¹' Iic C := by
    ext b; simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
    exact ⟨fun ⟨hb, hle⟩ ↦ ⟨⟨hb, le_of_regEntropicLyapunov_zero_left_le hη hle⟩, hle⟩,
      fun ⟨⟨hb, _⟩, hle⟩ ↦ ⟨hb, hle⟩⟩
  rw [heq]
  have hcont : Continuous (regEntropicLyapunov η 0) := by
    rw [show regEntropicLyapunov η 0 = fun b : ℝ ↦ (η / 2) * b ^ 2 + b from
      funext (regEntropicLyapunov_zero_left η)]
    fun_prop
  exact isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Iic.preimage hcont)) inter_subset_left

/-! ### Positive and negative sharpness witnesses -/

private lemma hasDerivAt_witness_curve :
    HasDerivAt (fun τ : ℝ ↦ 2 - (2 / 3 : ℝ) * τ) (-(2 / 3 : ℝ)) 0 := by
  convert! (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 3 : ℝ))
    using 1; norm_num

/-- **Nontrivial positive witness**: at `η = 1`, `a = 1`, `b = 2`, the mobility factor is `2 / 3`,
the Lyapunov value is `3 / 2 - log 2 > 0`, and along `b(τ) = 2 - (2 / 3) * τ` solving
`b'(0) = regEntropicFactor 1 (b 0) * (-1)`, the Lyapunov derivative cancels exactly to `-1`. -/
theorem exists_regEntropicLyapunov_nontrivial_witness :
    ∃ (b : ℝ → ℝ), b 0 = 2 ∧
      regEntropicFactor 1 (b 0) = 2 / 3 ∧
      0 < regEntropicLyapunov 1 1 (b 0) ∧
      regEntropicLyapunov 1 1 (b 0) = 3 / 2 - log 2 ∧
      HasDerivAt b (regEntropicFactor 1 (b 0) * (-1)) 0 ∧
      HasDerivAt (fun τ ↦ regEntropicLyapunov 1 1 (b τ)) ((b 0 - 1) * (-1)) 0 := by
  let b : ℝ → ℝ := fun τ ↦ 2 - (2 / 3 : ℝ) * τ
  have hb0 : b 0 = 2 := by simp [b]
  have hfac : regEntropicFactor 1 (b 0) = 2 / 3 := by rw [hb0, regEntropicFactor_def]; norm_num
  have hlyap_eq : regEntropicLyapunov 1 1 (b 0) = 3 / 2 - log 2 := by
    rw [hb0, regEntropicLyapunov_def, klDivergenceScalar_def, log_div one_ne_zero two_ne_zero,
      log_one]; ring
  have hbd : HasDerivAt b (regEntropicFactor 1 (b 0) * (-1)) 0 := by
    rw [hfac]; convert hasDerivAt_witness_curve using 1; norm_num
  have hlyap_pos : 0 < regEntropicLyapunov 1 1 (b 0) := by
    rw [hb0]; exact regEntropicLyapunov_pos zero_le_one zero_le_one zero_lt_two (by norm_num)
  exact ⟨b, hb0, hfac, hlyap_pos, hlyap_eq, hbd,
    hasDerivAt_regEntropicLyapunov_comp zero_le_one zero_le_one (by rw [hb0]; positivity) hbd⟩

/-- **Swapped-KL counterexample**: replacing reverse KL `klDivergenceScalar a b` with forward KL
`klDivergenceScalar b a` destroys derivative cancellation along the regularized entropic ODE.
At `η = 1`, `a = 1`, `b(τ) = 2 - (2 / 3) * τ`, `v = -1`, the swapped functional has derivative
`-(2 / 3) * (1 + log 2) ≠ -1 = (b 0 - 1) * (-1)`. -/
theorem exists_swapped_kl_deriv_ne :
    ∃ (b : ℝ → ℝ), b 0 = 2 ∧
      HasDerivAt b (regEntropicFactor 1 (b 0) * (-1)) 0 ∧
      HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (b τ - 1) ^ 2 + klDivergenceScalar (b τ) 1)
        (-(2 / 3) * (1 + log 2)) 0 ∧
      (-(2 / 3 : ℝ) * (1 + log 2)) ≠ (b 0 - 1) * (-1) := by
  let b : ℝ → ℝ := fun τ ↦ 2 - (2 / 3 : ℝ) * τ
  have hb0 : b 0 = 2 := by simp [b]
  have hfac : regEntropicFactor 1 (b 0) = 2 / 3 := by rw [hb0, regEntropicFactor_def]; norm_num
  have hF : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2 + klDivergenceScalar x 1)
      (1 + log 2) (b 0) := by
    rw [hb0]
    have hkl : HasDerivAt (fun x : ℝ ↦ klDivergenceScalar x 1) (log 2) (2 : ℝ) := by
      rw [show (fun x : ℝ ↦ klDivergenceScalar x 1) = fun x ↦ x * log x + 1 - x from
        funext fun x ↦ by simp [klDivergenceScalar_def]]
      convert! ((hasDerivAt_mul_log two_ne_zero).add_const (1 : ℝ)).sub (hasDerivAt_id (2 : ℝ))
        using 1; ring
    have hq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) 1 (2 : ℝ) := by
      convert hasDerivAt_half_mul_sq_sub (1 : ℝ) 1 2 using 1; norm_num
    convert! hq.add hkl using 1
  have hcomp : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (b τ - 1) ^ 2 + klDivergenceScalar (b τ) 1)
      (-(2 / 3) * (1 + log 2)) 0 := by
    convert! hF.comp (0 : ℝ) hasDerivAt_witness_curve using 1; ring
  have hlog2 : (1 / 2 : ℝ) < log 2 := by
    have hlt : -(1 / 2 : ℝ) + 1 < exp (-(1 / 2 : ℝ)) := add_one_lt_exp (by norm_num)
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)] at hlt
    simpa [log_exp] using log_lt_log (exp_pos _) (by linarith : exp (1 / 2 : ℝ) < 2)
  refine ⟨b, hb0, ?_, hcomp, by rw [hb0]; linarith⟩
  rw [hfac]; convert hasDerivAt_witness_curve using 1; norm_num

/-- **Swapped-KL boundary breakdown**: evaluating `klDivergenceScalar b 0` at `0` produces
`-b < 0` for `0 < b`, whereas `klDivergenceScalar 0 b = b > 0`. -/
theorem klDivergenceScalar_zero_right_neg {b : ℝ} (hb : 0 < b) :
    klDivergenceScalar b 0 = -b ∧ klDivergenceScalar b 0 < 0 :=
  ⟨by simp [klDivergenceScalar_def], by simp [klDivergenceScalar_def]; linarith⟩

/-- Sharpness of `half_sub_mul_log_two_le_klDivergenceScalar`: equality at `b = 2 * a`. -/
theorem klDivergenceScalar_two_mul_eq_tangent {a : ℝ} (ha : 0 < a) :
    klDivergenceScalar a (2 * a) = (2 * a) / 2 - a * log 2 := by
  rw [klDivergenceScalar_def, show a / (2 * a) = (2 : ℝ)⁻¹ by field_simp [ha.ne'], log_inv]; ring

/-- Counterexample to the naive coercivity bound `b ≤ a + C` when `η = 0` and `a > 0`:
at `a = 1`, `b = exp 2`, `klDivergenceScalar 1 (exp 2) = exp 2 - 3 < exp 2 - 1`. -/
theorem exists_klDivergenceScalar_lt_sub :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ klDivergenceScalar a b < b - a := by
  refine ⟨1, exp 2, zero_lt_one, exp_pos 2, ?_⟩
  rw [klDivergenceScalar_def, one_mul, one_div, log_inv, log_exp]; linarith

end Optimization

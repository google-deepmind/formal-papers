module

public import PaperLib.NumericalAnalysis.RootFinding.Core.NewtonKantorovichSecant
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Halley's Root-Finding Iteration and Local Cubic Convergence

This module defines Halley's third-order root-finding iteration generically over fields, normed
fields, and univariate polynomials, and proves its local cubic convergence and strict order-`3`
sharpness around simple `C^3` zeros under standard Lean axioms by building on
`PaperLib.NumericalAnalysis.RootFinding.Core.NewtonKantorovichSecant`:

1. **Halley update maps (`halleyEvalStep`, `halleyStep`, `halleyPolyStep`)**: generic rational step
   $r \mapsto r - 2 d_1 v / (2 d_1^2 - d_2 v)$ over any field, scalar analytic specialization
   `halleyStep f x`, univariate polynomial specialization `halleyPolyStep p r`, and exact
   agreement `halleyPolyStep_eq_halleyStep`.
2. **Scalar step monotonicity inequalities**: `halleyEvalStep_gt_self` and `halleyEvalStep_lt_self`
   over linearly ordered fields.
3. **Local cubic convergence (`halleyStep_eq_rootFinding`, `halleyStep_cubic_local_convergence`,
   `halleyStep_isBigO_cubic`, `exists_ball_iterate_tendsto_halleyStep`)**: bridge to
   `NumericalAnalysis.RootFinding.halley_cubic_local_convergence`, cubic `O((x - α)^3)` error bound,
   local ball invariance and cubic iterate contraction around simple `C^3` zeros on `ℝ`, and strict
   order-`3` sharpness on `x^2 - 1` at `α = 1` (`halleyStep_cubic_witness`,
   `not_isBigO_four_halleyStep_witness`).

## Main declarations

- `NumericalAnalysis.halleyEvalStep`, `NumericalAnalysis.halleyEvalStep_def`,
  `NumericalAnalysis.halleyEvalStep_apply`, `NumericalAnalysis.halleyEvalStep_zero`,
  `NumericalAnalysis.halleyEvalStep_gt_self`, `NumericalAnalysis.halleyEvalStep_lt_self`.
- `NumericalAnalysis.halleyStep`, `NumericalAnalysis.halleyStep_def`,
  `NumericalAnalysis.halleyStep_apply`, `NumericalAnalysis.halleyStep_of_map_eq_zero`.
- `NumericalAnalysis.halleyPolyStep`, `NumericalAnalysis.halleyPolyStep_def`,
  `NumericalAnalysis.halleyPolyStep_apply`, `NumericalAnalysis.halleyPolyStep_eq_halleyStep`.
- `NumericalAnalysis.halleyStep_eq_rootFinding`,
  `NumericalAnalysis.halleyStep_cubic_local_convergence`,
  `NumericalAnalysis.halleyStep_isBigO_cubic`,
  `NumericalAnalysis.exists_ball_iterate_tendsto_halleyStep`,
  `NumericalAnalysis.halleyStep_cubic_witness`,
  `NumericalAnalysis.not_isBigO_four_halleyStep_witness`.

## References

* José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort, Mohamed Djemai,
  Alexander G. Loukianov, *On the Efficient Implementation of an Implicit Discrete-Time
  Differentiator*, arXiv:2105.00126 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace NumericalAnalysis

/-! ### 1. Halley Update Maps -/

section HalleyUpdate

/-- Single Halley update step `r - (2 * pDeriv1 * pVal) / (2 * pDeriv1 ^ 2 - pDeriv2 * pVal)`
over an arbitrary field `𝕜`. -/
def halleyEvalStep {𝕜 : Type*} [Field 𝕜] (pVal pDeriv1 pDeriv2 r : 𝕜) : 𝕜 :=
  r - (2 * pDeriv1 * pVal) / (2 * pDeriv1 ^ 2 - pDeriv2 * pVal)

/-- Definitional unfolding of `NumericalAnalysis.halleyEvalStep`. -/
theorem halleyEvalStep_def {𝕜 : Type*} [Field 𝕜] :
    halleyEvalStep (𝕜 := 𝕜) = fun pVal pDeriv1 pDeriv2 r ↦
      r - (2 * pDeriv1 * pVal) / (2 * pDeriv1 ^ 2 - pDeriv2 * pVal) := by rfl

/-- Evaluation equation for `NumericalAnalysis.halleyEvalStep`. -/
@[simp, grind =]
theorem halleyEvalStep_apply {𝕜 : Type*} [Field 𝕜] (pVal pDeriv1 pDeriv2 r : 𝕜) :
    halleyEvalStep pVal pDeriv1 pDeriv2 r =
      r - (2 * pDeriv1 * pVal) / (2 * pDeriv1 ^ 2 - pDeriv2 * pVal) := by rfl

/-- When `pVal = 0`, `halleyEvalStep` leaves `r` fixed. -/
@[grind =]
theorem halleyEvalStep_zero {𝕜 : Type*} [Field 𝕜] (pDeriv1 pDeriv2 r : 𝕜) :
    halleyEvalStep 0 pDeriv1 pDeriv2 r = r := by
  simp [halleyEvalStep_apply]

/-- If `pVal < 0`, `0 < pDeriv1`, and `0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal`, then
`r < halleyEvalStep pVal pDeriv1 pDeriv2 r`. -/
theorem halleyEvalStep_gt_self {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {pVal pDeriv1 pDeriv2 r : 𝕜} (hv : pVal < 0) (hd1 : 0 < pDeriv1)
    (hden : 0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal) :
    r < halleyEvalStep pVal pDeriv1 pDeriv2 r := by
  rw [halleyEvalStep_apply, lt_sub_iff_add_lt, add_lt_iff_neg_left]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hv) hden

/-- If `0 < pVal`, `0 < pDeriv1`, and `0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal`, then
`halleyEvalStep pVal pDeriv1 pDeriv2 r < r`. -/
theorem halleyEvalStep_lt_self {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {pVal pDeriv1 pDeriv2 r : 𝕜} (hv : 0 < pVal) (hd1 : 0 < pDeriv1)
    (hden : 0 < 2 * pDeriv1 ^ 2 - pDeriv2 * pVal) :
    halleyEvalStep pVal pDeriv1 pDeriv2 r < r := by
  rw [halleyEvalStep_apply, sub_lt_self_iff]
  exact div_pos (by positivity) hden

/-- Halley's iteration map `x ↦ x - 2 f'(x) f(x) / (2 (f'(x))^2 - f''(x) f(x))` for a scalar
function `f : 𝕜 → 𝕜` over a nontrivially normed field `𝕜`. -/
noncomputable def halleyStep {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  halleyEvalStep (f x) (deriv f x) (deriv (deriv f) x) x

/-- Definitional unfolding of `NumericalAnalysis.halleyStep`. -/
theorem halleyStep_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) :
    halleyStep f = fun x ↦ halleyEvalStep (f x) (deriv f x) (deriv (deriv f) x) x := by rfl

/-- Evaluation equation for `NumericalAnalysis.halleyStep`. -/
@[simp, grind =]
theorem halleyStep_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) (x : 𝕜) :
    halleyStep f x =
      x - (2 * deriv f x * f x) / (2 * (deriv f x) ^ 2 - deriv (deriv f) x * f x) := by
  rw [halleyStep, halleyEvalStep_apply]

/-- Any zero `f x = 0` is a fixed point of `halleyStep f`. -/
@[grind =]
theorem halleyStep_of_map_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜}
    (hx : f x = 0) : halleyStep f x = x := by
  simp [halleyStep_apply, hx]

/-- Halley's iteration step for a univariate polynomial `p : Polynomial 𝕜` at `r : 𝕜`. -/
noncomputable def halleyPolyStep {𝕜 : Type*} [Field 𝕜] (p : Polynomial 𝕜) (r : 𝕜) : 𝕜 :=
  halleyEvalStep (p.eval r) (p.derivative.eval r) (p.derivative.derivative.eval r) r

/-- Definitional unfolding of `NumericalAnalysis.halleyPolyStep`. -/
theorem halleyPolyStep_def {𝕜 : Type*} [Field 𝕜] (p : Polynomial 𝕜) :
    halleyPolyStep p = fun r ↦
      halleyEvalStep (p.eval r) (p.derivative.eval r) (p.derivative.derivative.eval r) r := by rfl

/-- Evaluation equation for `NumericalAnalysis.halleyPolyStep`. -/
@[simp, grind =]
theorem halleyPolyStep_apply {𝕜 : Type*} [Field 𝕜] (p : Polynomial 𝕜) (r : 𝕜) :
    halleyPolyStep p r =
      r - (2 * p.derivative.eval r * p.eval r) /
        (2 * (p.derivative.eval r) ^ 2 - p.derivative.derivative.eval r * p.eval r) := by
  rw [halleyPolyStep, halleyEvalStep_apply]

/-- On any nontrivially normed field `𝕜`, the algebraic polynomial Halley step `halleyPolyStep p`
agrees everywhere with the analytic Halley step `halleyStep (fun x ↦ p.eval x)`. -/
theorem halleyPolyStep_eq_halleyStep {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : Polynomial 𝕜) (r : 𝕜) :
    halleyPolyStep p r = halleyStep (fun x ↦ p.eval x) r := by
  have h1 : deriv (fun x ↦ p.eval x) r = p.derivative.eval r := p.deriv
  have hfun : deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x :=
    funext fun _ ↦ p.deriv
  have h2 : deriv (deriv (fun x ↦ p.eval x)) r = p.derivative.derivative.eval r := by
    rw [hfun]
    exact p.derivative.deriv
  rw [halleyPolyStep_apply, halleyStep_apply, h1, h2]

end HalleyUpdate

/-! ### 2. Local Cubic Convergence at Simple `C^3` Zeros -/

section HalleyConvergence

/-- On `ℝ`, `NumericalAnalysis.halleyStep` coincides everywhere with
`NumericalAnalysis.RootFinding.halleyStep` instantiated with `deriv f` and `deriv (deriv f)`. -/
theorem halleyStep_eq_rootFinding (f : ℝ → ℝ) (x : ℝ) :
    halleyStep f x =
      NumericalAnalysis.RootFinding.halleyStep f (deriv f) (deriv (deriv f)) x := by
  rw [halleyStep_apply, NumericalAnalysis.RootFinding.halleyStep_def]
  ring

/-- Local cubic convergence theorem for `NumericalAnalysis.halleyStep` at a simple zero `xStar`
assuming explicit derivative witnesses `f'`, `f''`, `f'''` and a bound `|f'''| ≤ M₃` on a closed
ball around `xStar`. -/
theorem halleyStep_cubic_local_convergence
    (f f' f'' f''' : ℝ → ℝ) (xStar δ M₃ : ℝ)
    (hδ : 0 < δ) (hM₃ : 0 ≤ M₃) (hroot : f xStar = 0) (hderiv : f' xStar ≠ 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x ∧ |f''' x| ≤ M₃) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < C ∧
      (∀ x ∈ Metric.ball xStar r,
        2 * (deriv f x) ^ 2 - f x * deriv (deriv f) x ≠ 0 ∧
        |halleyStep f x - xStar| ≤ C * |x - xStar| ^ 3) ∧
      (∀ x₀, ‖x₀ - xStar‖ < r →
        (∀ k, ‖(halleyStep f)^[k] x₀ - xStar‖ < r) ∧
        (∀ k, ‖(halleyStep f)^[k + 1] x₀ - xStar‖ ≤ C * ‖(halleyStep f)^[k] x₀ - xStar‖ ^ 3) ∧
        Filter.Tendsto (fun k ↦ (halleyStep f)^[k] x₀) Filter.atTop (𝓝 xStar)) := by
  obtain ⟨r₀, C, hr₀_pos, hr₀_le, hC_pos, hball₀, hconv₀⟩ :=
    NumericalAnalysis.RootFinding.halley_cubic_local_convergence f f' f'' f''' xStar δ M₃
      hδ hM₃ hroot hderiv hf
  let r : ℝ := min r₀ (min 1 (1 / (2 * C)))
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min one_pos (by positivity))
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_le_δ : r ≤ δ := le_trans hr_le_r₀ hr₀_le
  have hr_le_one : r ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hCr2 : C * r ^ 2 ≤ 1 / 2 := by
    have hr_le_inv : r ≤ 1 / (2 * C) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hr2_le : r ^ 2 ≤ r := by nlinarith [hr_pos.le, hr_le_one]
    calc
      C * r ^ 2 ≤ C * r := mul_le_mul_of_nonneg_left hr2_le hC_pos.le
      _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hr_le_inv hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  have hderiv_eq : ∀ x ∈ Metric.ball xStar r,
      deriv f x = f' x ∧ deriv (deriv f) x = f'' x := by
    intro x hx
    have hball_sub : Metric.ball xStar r ⊆ Metric.closedBall xStar δ :=
      fun y hy ↦ Metric.closedBall_subset_closedBall hr_le_δ (Metric.ball_subset_closedBall hy)
    have hx_closed : x ∈ Metric.closedBall xStar δ := hball_sub hx
    have hfeq : deriv f =ᶠ[𝓝 x] f' :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
        (hf y (hball_sub hy)).1.deriv
    refine ⟨(hf x hx_closed).1.deriv, ?_⟩
    rw [hfeq.deriv_eq]
    exact (hf x hx_closed).2.1.deriv
  have hpt : ∀ x ∈ Metric.ball xStar r,
      2 * (deriv f x) ^ 2 - f x * deriv (deriv f) x ≠ 0 ∧
      |halleyStep f x - xStar| ≤ C * |x - xStar| ^ 3 := by
    intro x hx
    obtain ⟨hd1, hd2⟩ := hderiv_eq x hx
    have hx₀ : x ∈ Metric.closedBall xStar r₀ :=
      Metric.closedBall_subset_closedBall hr_le_r₀ (Metric.ball_subset_closedBall hx)
    obtain ⟨hden, hbd⟩ := hball₀ x hx₀
    refine ⟨?_, ?_⟩
    · rwa [hd1, hd2]
    · rw [halleyStep_eq_rootFinding, NumericalAnalysis.RootFinding.halleyStep_def, hd1, hd2]
      rwa [NumericalAnalysis.RootFinding.halleyStep_def] at hbd
  refine ⟨r, C, hr_pos, hr_le_δ, hC_pos, hpt, fun x₀ hx₀ ↦ ?_⟩
  have hind : ∀ k : ℕ, ‖(halleyStep f)^[k] x₀ - xStar‖ < r ∧
      (halleyStep f)^[k] x₀ = NumericalAnalysis.RootFinding.halleyIter f f' f'' x₀ k := by
    intro k
    induction k with
    | zero => exact ⟨hx₀, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hk_lt, hk_iter⟩
      have hk_mem : (halleyStep f)^[k] x₀ ∈ Metric.ball xStar r := by
        simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using hk_lt
      obtain ⟨hd1, hd2⟩ := hderiv_eq _ hk_mem
      have hk_step_bd : |(halleyStep f)^[k + 1] x₀ - xStar| ≤
          C * |(halleyStep f)^[k] x₀ - xStar| ^ 3 := by
        rw [Function.iterate_succ_apply']
        exact (hpt _ hk_mem).2
      have h_contr : |(halleyStep f)^[k + 1] x₀ - xStar| ≤
          (1 / 2) * |(halleyStep f)^[k] x₀ - xStar| := by
        have hk_abs_lt : |(halleyStep f)^[k] x₀ - xStar| < r := by
          simpa [Real.norm_eq_abs] using hk_lt
        have hk_sq : |(halleyStep f)^[k] x₀ - xStar| ^ 2 ≤ r ^ 2 := by
          nlinarith [abs_nonneg ((halleyStep f)^[k] x₀ - xStar), hk_abs_lt]
        calc
          |(halleyStep f)^[k + 1] x₀ - xStar| ≤ C * |(halleyStep f)^[k] x₀ - xStar| ^ 3 :=
            hk_step_bd
          _ = (C * |(halleyStep f)^[k] x₀ - xStar| ^ 2) * |(halleyStep f)^[k] x₀ - xStar| := by
            ring
          _ ≤ (C * r ^ 2) * |(halleyStep f)^[k] x₀ - xStar| := by
            gcongr
          _ ≤ (1 / 2) * |(halleyStep f)^[k] x₀ - xStar| := by
            gcongr
      have hk1_lt : ‖(halleyStep f)^[k + 1] x₀ - xStar‖ < r := by
        rw [Real.norm_eq_abs]
        have hk_abs_lt : |(halleyStep f)^[k] x₀ - xStar| < r := by
          simpa [Real.norm_eq_abs] using hk_lt
        linarith
      have hk1_iter : (halleyStep f)^[k + 1] x₀ =
          NumericalAnalysis.RootFinding.halleyIter f f' f'' x₀ (k + 1) := by
        rw [Function.iterate_succ_apply', NumericalAnalysis.RootFinding.halleyIter_succ,
          ← hk_iter, halleyStep_eq_rootFinding, NumericalAnalysis.RootFinding.halleyStep_def,
          hd1, hd2, ← NumericalAnalysis.RootFinding.halleyStep_def]
      exact ⟨hk1_lt, hk1_iter⟩
  have hx₀_abs_le : |x₀ - xStar| ≤ r₀ :=
    le_trans (by simpa [Real.norm_eq_abs] using hx₀.le) hr_le_r₀
  have hCq : C * |x₀ - xStar| ^ 2 ≤ 1 / 2 := by
    have hx₀_sq : |x₀ - xStar| ^ 2 ≤ r ^ 2 := by
      have hx₀_abs : |x₀ - xStar| < r := by simpa [Real.norm_eq_abs] using hx₀
      nlinarith [abs_nonneg (x₀ - xStar), hx₀_abs]
    calc
      C * |x₀ - xStar| ^ 2 ≤ C * r ^ 2 := by gcongr
      _ ≤ 1 / 2 := hCr2
  have htend := (hconv₀ x₀ (1 / 2) hx₀_abs_le (by norm_num) (by norm_num) hCq).2
  refine ⟨fun k ↦ (hind k).1, fun k ↦ ?_, ?_⟩
  · have hk_mem : (halleyStep f)^[k] x₀ ∈ Metric.ball xStar r := by
      simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using (hind k).1
    rw [Function.iterate_succ_apply']
    simpa [Real.norm_eq_abs] using (hpt _ hk_mem).2
  · exact htend.congr fun k ↦ ((hind k).2).symm

private lemma exists_closedBall_deriv_bounds {f : ℝ → ℝ} {α : ℝ} (hf : ContDiffAt ℝ 3 f α) :
    ∃ δ M₃ : ℝ, 0 < δ ∧ 0 ≤ M₃ ∧
      ∀ x ∈ Metric.closedBall α δ,
        HasDerivAt f (deriv f x) x ∧
        HasDerivAt (deriv f) (deriv (deriv f) x) x ∧
        HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x ∧
        |deriv (deriv (deriv f)) x| ≤ M₃ := by
  have hev : ∀ᶠ y in 𝓝 α, ContDiffAt ℝ 3 f y := hf.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsub : Metric.closedBall α δ ⊆ Metric.ball α ε :=
    Metric.closedBall_subset_ball (half_lt_self hε)
  have hcont3 : ContinuousOn (deriv (deriv (deriv f))) (Metric.closedBall α δ) := by
    intro x hx
    have hx3 : ContDiffAt ℝ 3 f x := hball (hsub hx)
    have hx2 : ContDiffAt ℝ 2 (deriv f) x := hx3.derivWithin (m := 2) (by norm_num)
    have hx1 : ContDiffAt ℝ 1 (deriv (deriv f)) x := hx2.derivWithin (m := 1) (by norm_num)
    have hx0 : ContDiffAt ℝ 0 (deriv (deriv (deriv f))) x :=
      hx1.derivWithin (m := 0) (by norm_num)
    exact hx0.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall α δ).exists_bound_of_continuousOn hcont3
  refine ⟨δ, max M 0, hδ, le_max_right M 0, fun x hx ↦ ?_⟩
  have hx3 : ContDiffAt ℝ 3 f x := hball (hsub hx)
  have hx2 : ContDiffAt ℝ 2 (deriv f) x := hx3.derivWithin (m := 2) (by norm_num)
  have hx1 : ContDiffAt ℝ 1 (deriv (deriv f)) x := hx2.derivWithin (m := 1) (by norm_num)
  refine ⟨(hx3.differentiableAt (by simp)).hasDerivAt,
    (hx2.differentiableAt (by simp)).hasDerivAt,
    (hx1.differentiableAt (by simp)).hasDerivAt, ?_⟩
  exact le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_left M 0)

/-- Local cubic error estimate for Halley's method: at any simple `C^3` zero `α` of `f : ℝ → ℝ`,
`halleyStep f x - α = O((x - α)^3)` as `x → α`. -/
theorem halleyStep_isBigO_cubic {f : ℝ → ℝ} {α : ℝ} (hf : ContDiffAt ℝ 3 f α)
    (h0 : f α = 0) (h1 : deriv f α ≠ 0) :
    (fun x ↦ halleyStep f x - α) =O[𝓝 α] (fun x ↦ (x - α) ^ 3) := by
  obtain ⟨δ, M₃, hδ, hM₃, hderivs⟩ := exists_closedBall_deriv_bounds hf
  obtain ⟨r, C, hr_pos, _, _, hpt, _⟩ :=
    halleyStep_cubic_local_convergence f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f)))
      α δ M₃ hδ hM₃ h0 h1 hderivs
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Metric.ball_mem_nhds α hr_pos) fun x hx ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_pow] using (hpt x hx).2

/-- Local cubic convergence theorem for Halley's method on `ℝ`: near any simple `C^3` zero `α`
of `f`, there exist `δ > 0` and `C ≥ 0` such that the open ball `‖x₀ - α‖ < δ` is invariant under
`halleyStep f`, consecutive errors satisfy `‖Φ^[k+1] x₀ - α‖ ≤ C * ‖Φ^[k] x₀ - α‖ ^ 3`, and
`Φ^[k] x₀ → α` as `k → ∞`. -/
theorem exists_ball_iterate_tendsto_halleyStep {f : ℝ → ℝ} {α : ℝ} (hf : ContDiffAt ℝ 3 f α)
    (h0 : f α = 0) (h1 : deriv f α ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, ‖x₀ - α‖ < δ →
      (∀ k, ‖(halleyStep f)^[k] x₀ - α‖ < δ) ∧
      (∀ k, ‖(halleyStep f)^[k + 1] x₀ - α‖ ≤ C * ‖(halleyStep f)^[k] x₀ - α‖ ^ 3) ∧
      Filter.Tendsto (fun k ↦ (halleyStep f)^[k] x₀) Filter.atTop (𝓝 α) := by
  obtain ⟨δ, M₃, hδ, hM₃, hderivs⟩ := exists_closedBall_deriv_bounds hf
  obtain ⟨r, C, hr_pos, _, hC_pos, _, hconv⟩ :=
    halleyStep_cubic_local_convergence f (deriv f) (deriv (deriv f)) (deriv (deriv (deriv f)))
      α δ M₃ hδ hM₃ h0 h1 hderivs
  exact ⟨r, hr_pos, C, hC_pos.le, hconv⟩

private lemma halleyStep_sq_sub_one_eq (x : ℝ) :
    halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1 = (x - 1) ^ 3 / (3 * x ^ 2 + 1) := by
  let p : Polynomial ℝ := Polynomial.X ^ 2 - 1
  have hp_fun : (fun y : ℝ ↦ p.eval y) = fun y : ℝ ↦ y ^ 2 - 1 :=
    funext fun y ↦ by simp [p]
  have hp_step : halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x = halleyPolyStep p x := by
    rw [← hp_fun, halleyPolyStep_eq_halleyStep]
  have hd1 : p.derivative = Polynomial.C 2 * Polynomial.X := by
    simp [p, Polynomial.derivative_sub, Polynomial.derivative_pow]
  have hd2 : p.derivative.derivative = Polynomial.C 2 := by
    rw [hd1]
    simp
  have hval : p.eval x = x ^ 2 - 1 := by simp [p]
  have hd1x : p.derivative.eval x = 2 * x := by rw [hd1]; simp
  have hd2x : p.derivative.derivative.eval x = 2 := by rw [hd2]; simp
  rw [hp_step, halleyPolyStep_apply, hval, hd1x, hd2x]
  have hdiv : 2 * (2 * x) ^ 2 - 2 * (x ^ 2 - 1) = 2 * (3 * x ^ 2 + 1) := by ring
  rw [hdiv]
  have hden : 3 * x ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Non-degenerate cubic convergence witness: for `f(x) = x^2 - 1` at `α = 1`, the scaled
Halley step error `(halleyStep f x - 1) / (x - 1)^3` converges to `1 / 4` as `x → 1`, `x ≠ 1`. -/
theorem halleyStep_cubic_witness :
    Filter.Tendsto
      (fun x : ℝ ↦ (halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1) / (x - 1) ^ 3)
      (𝓝[≠] 1) (𝓝 (1 / 4 : ℝ)) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 / (3 * x ^ 2 + 1)) (1 : ℝ) :=
    continuousAt_const.div
      (((continuousAt_id.pow 2).const_mul 3).add continuousAt_const) (by norm_num)
  have htend : Filter.Tendsto (fun x : ℝ ↦ 1 / (3 * x ^ 2 + 1)) (𝓝[≠] 1) (𝓝 (1 / 4 : ℝ)) := by
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ 1 / (3 * x ^ 2 + 1)) (𝓝 (1 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
      convert hcont.tendsto using 2
      norm_num
    exact ht1.mono_left nhdsWithin_le_nhds
  refine htend.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  dsimp only
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [halleyStep_sq_sub_one_eq, div_div, mul_comm (3 * x ^ 2 + 1) ((x - 1) ^ 3), ← div_div,
    div_self (pow_ne_zero 3 hne)]

/-- Sharpness witness: for `f(x) = x^2 - 1` at `α = 1`, `halleyStep f x - 1` is not
`O((x - 1)^4)` as `x → 1`. -/
theorem not_isBigO_four_halleyStep_witness :
    ¬ ((fun x : ℝ ↦ halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1) =O[𝓝 1] (fun x ↦ (x - 1) ^ 4)) := by
  intro hbigO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbigO
  have hC' : ∀ᶠ x in 𝓝[≠] (1 : ℝ),
      ‖halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1‖ ≤ C * ‖(x - 1) ^ 4‖ :=
    hC.filter_mono nhdsWithin_le_nhds
  have hdiv : ∀ᶠ x in 𝓝[≠] (1 : ℝ),
      |(halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1) / (x - 1) ^ 3| ≤ C * |x - 1| := by
    filter_upwards [hC', self_mem_nhdsWithin] with x hbd hx
    have hpow_pos : 0 < |x - 1| ^ 3 := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) 3
    simp only [Real.norm_eq_abs, abs_pow] at hbd
    rw [abs_div, abs_pow, div_le_iff₀ hpow_pos]
    calc
      |halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1| ≤ C * |x - 1| ^ 4 := hbd
      _ = (C * |x - 1|) * |x - 1| ^ 3 := by ring
  have hlim1 : Filter.Tendsto
      (fun x : ℝ ↦ |(halleyStep (fun y : ℝ ↦ y ^ 2 - 1) x - 1) / (x - 1) ^ 3|)
      (𝓝[≠] 1) (𝓝 (1 / 4 : ℝ)) := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using halleyStep_cubic_witness.abs
  have hlim2 : Filter.Tendsto (fun x : ℝ ↦ C * |x - 1|) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ C * |x - 1|) (1 : ℝ) :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs
    have ht : Filter.Tendsto (fun x : ℝ ↦ C * |x - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hle : (1 / 4 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 hdiv
  norm_num at hle

end HalleyConvergence

end NumericalAnalysis

end

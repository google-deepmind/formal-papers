module

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Minimum-Norm Global Minimizers and Convex Tikhonov-Regularized Functionals

Given a differentiable convex objective `g : H → ℝ` on an arbitrary complete real inner product
space `H` (without finite-dimensionality or separability assumptions), Tikhonov regularization adds
a vanishing quadratic anchor `(ε / 2) * ‖x‖ ^ 2` (`ε > 0`) to restore strong convexity, global
coercivity, and unique solvability under standard Lean axioms:

1. **Minimum-norm global minimizer (`InnerProductSpace.minNormMinimizer`)**: when
   `{x : H | IsMinOn g Set.univ x}` is nonempty, continuity and convexity of `g` make `argmin g`
   closed, complete, and convex, so Hilbert metric projection of `0` yields the unique minimum-norm
   global minimizer characterized by the Stampacchia variational inequality
   `0 ≤ ⟪x*, z - x*⟫_ℝ` for all `z ∈ argmin g`.
2. **Tikhonov-regularized functional (`InnerProductSpace.tikhonovReg`) and curve
   (`InnerProductSpace.tikhonovCurve`)**: gradient formula `∇ g_ε(x) = ∇ g(x) + ε • x`, gradient
   and midpoint parallelogram strong convexity, coercivity / boundedness from below for `ε > 0`,
   existence and uniqueness of the global minimizer `x_ε := tikhonovCurve g ε`, first-order
   optimality `∇ g(x_ε) + ε • x_ε = 0`, quadratic growth, value-excess bounds, and norm contraction
   `‖x_ε‖ ≤ ‖z‖` against every `z ∈ argmin g`, together with closed-form evaluation on `-x`.

## Main declarations

- Minimum-norm minimizer: `InnerProductSpace.isClosed_setOf_isMinOn_univ`,
  `InnerProductSpace.convex_setOf_isMinOn_univ`,
  `InnerProductSpace.completeSpace_setOf_isMinOn_univ`,
  `InnerProductSpace.minNormMinimizer`, `InnerProductSpace.minNormMinimizer_def`,
  `InnerProductSpace.isMinOn_minNormMinimizer`, `InnerProductSpace.norm_minNormMinimizer_le`,
  `InnerProductSpace.inner_minNormMinimizer_sub_nonneg`,
  `InnerProductSpace.eq_minNormMinimizer_of_isMinOn_of_norm_le`,
  `InnerProductSpace.eq_minNormMinimizer_iff`,
  `InnerProductSpace.existsUnique_isMinOn_and_forall_norm_le`.
- Tikhonov functional and curve: `InnerProductSpace.tikhonovReg`,
  `InnerProductSpace.tikhonovReg_def`, `InnerProductSpace.tikhonovReg_apply`,
  `InnerProductSpace.tikhonovReg_zero`, `InnerProductSpace.hasGradientAt_tikhonovReg`,
  `InnerProductSpace.gradient_tikhonovReg`,
  `InnerProductSpace.tikhonovReg_sub_ge_inner_add_norm_sq`,
  `InnerProductSpace.tikhonovReg_midpoint_le`,
  `InnerProductSpace.sub_norm_gradient_sq_div_le_tikhonovReg`,
  `InnerProductSpace.bddBelow_range_tikhonovReg`,
  `InnerProductSpace.existsUnique_isMinOn_tikhonovReg`, `InnerProductSpace.tikhonovCurve`,
  `InnerProductSpace.tikhonovCurve_def`, `InnerProductSpace.tikhonovCurve_of_nonpos`,
  `InnerProductSpace.isMinOn_tikhonovCurve`, `InnerProductSpace.eq_tikhonovCurve_iff_isMinOn`,
  `InnerProductSpace.gradient_add_smul_tikhonovCurve`,
  `InnerProductSpace.eq_tikhonovCurve_iff_gradient_eq`,
  `InnerProductSpace.tikhonovReg_sub_tikhonovCurve_ge`,
  `InnerProductSpace.sub_le_tikhonovReg_sub_tikhonovCurve_add`,
  `InnerProductSpace.norm_tikhonovCurve_le_of_isMinOn`,
  `InnerProductSpace.norm_tikhonovCurve_le_minNormMinimizer`,
  `InnerProductSpace.tikhonovCurve_neg_id_real`.

## References

* Szilárd Csaba László, *On the strong convergence of the trajectories of a Tikhonov regularized
  second order dynamical system with asymptotically vanishing damping*, arXiv:2202.08980 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace

namespace InnerProductSpace

/-! ### 1. Minimum-Norm Global Minimizer (`minNormMinimizer`) -/

section ClosedArgmin

variable {X : Type*} [TopologicalSpace X]

/-- The set `{x : X | IsMinOn g Set.univ x}` of global minimizers of a continuous real-valued
functional `g : X → ℝ` is closed. -/
theorem isClosed_setOf_isMinOn_univ {g : X → ℝ} (hg_cont : Continuous g) :
    IsClosed {x : X | IsMinOn g Set.univ x} := by
  have heq : {x : X | IsMinOn g Set.univ x} = ⋂ y : X, {x : X | g x ≤ g y} := by
    ext x
    simp [IsMinOn, IsMinFilter]
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_le hg_cont continuous_const

end ClosedArgmin

section CompleteArgmin

variable {E : Type*} [UniformSpace E] [CompleteSpace E]

/-- In a complete uniform space `E`, the subtype `{x : E | IsMinOn g Set.univ x}` of global
minimizers of a continuous functional `g : E → ℝ` is complete. -/
theorem completeSpace_setOf_isMinOn_univ {g : E → ℝ} (hg_cont : Continuous g) :
    CompleteSpace {x : E | IsMinOn g Set.univ x} :=
  (isClosed_setOf_isMinOn_univ hg_cont).completeSpace_coe

end CompleteArgmin

section ConvexArgmin

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The set `{x : E | IsMinOn g Set.univ x}` of global minimizers of a convex functional
`g : E → ℝ` is convex. -/
theorem convex_setOf_isMinOn_univ {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) :
    Convex ℝ {x : E | IsMinOn g Set.univ x} := by
  intro x hx y hy a b ha hb hab z hz
  calc g (a • x + b • y)
      ≤ a • g x + b • g y := hg_conv.2 trivial trivial ha hb hab
    _ ≤ a • g z + b • g z := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx hz) ha)
          (mul_le_mul_of_nonneg_left (hy hz) hb)
    _ = g z := by simp only [← add_smul, hab, one_smul]

end ConvexArgmin

section MinNormMinimizer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The unique minimum-norm global minimizer of a continuous convex functional `g : H → ℝ` on a
complete real inner product space `H` whose global minimizer set `{x : H | IsMinOn g Set.univ x}` is
nonempty, defined via Hilbert metric projection of `0` onto `argmin g`. -/
noncomputable def minNormMinimizer (g : H → ℝ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) : H :=
  Classical.choose
    (exists_norm_eq_iInf_of_complete_convex hne
      (isClosed_setOf_isMinOn_univ hg_cont).isComplete
      (convex_setOf_isMinOn_univ hg_conv) 0)

/-- Defining formula for `InnerProductSpace.minNormMinimizer`. -/
theorem minNormMinimizer_def (g : H → ℝ)
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) :
    minNormMinimizer g hg_conv hg_cont hne =
      Classical.choose
        (exists_norm_eq_iInf_of_complete_convex hne
          (isClosed_setOf_isMinOn_univ hg_cont).isComplete
          (convex_setOf_isMinOn_univ hg_conv) 0) := by
  rfl

/-- `minNormMinimizer g hg_conv hg_cont hne` is a global minimizer of `g` on `H`. -/
theorem isMinOn_minNormMinimizer {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) :
    IsMinOn g Set.univ (minNormMinimizer g hg_conv hg_cont hne) := by
  rw [minNormMinimizer_def]
  exact (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne
      (isClosed_setOf_isMinOn_univ hg_cont).isComplete
      (convex_setOf_isMinOn_univ hg_conv) 0)).1

/-- `minNormMinimizer g hg_conv hg_cont hne` has norm at most `‖z‖` for every global minimizer `z`
of `g`. -/
theorem norm_minNormMinimizer_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {z : H} (hz : IsMinOn g Set.univ z) :
    ‖minNormMinimizer g hg_conv hg_cont hne‖ ≤ ‖z‖ := by
  rw [minNormMinimizer_def]
  have hspec := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne
      (isClosed_setOf_isMinOn_univ hg_cont).isComplete
      (convex_setOf_isMinOn_univ hg_conv) 0)).2
  have hbdd : BddBelow (Set.range fun w : {x : H | IsMinOn g Set.univ x} ↦ ‖(0 : H) - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hle : (⨅ w : {x : H | IsMinOn g Set.univ x}, ‖(0 : H) - w‖) ≤ ‖(0 : H) - z‖ :=
    ciInf_le hbdd ⟨z, hz⟩
  simpa only [zero_sub, norm_neg] using hspec.trans_le hle

/-- Stampacchia variational inequality for `minNormMinimizer`: for every global minimizer `z` of
`g`, `0 ≤ ⟪x*, z - x*⟫_ℝ` where `x* := minNormMinimizer g hg_conv hg_cont hne`. -/
theorem inner_minNormMinimizer_sub_nonneg {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {z : H} (hz : IsMinOn g Set.univ z) :
    0 ≤ ⟪minNormMinimizer g hg_conv hg_cont hne, z - minNormMinimizer g hg_conv hg_cont hne⟫_ℝ := by
  rw [minNormMinimizer_def]
  have hspec := Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne
      (isClosed_setOf_isMinOn_univ hg_cont).isComplete
      (convex_setOf_isMinOn_univ hg_conv) 0)
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero
    (convex_setOf_isMinOn_univ hg_conv) hspec.1).mp hspec.2 z hz
  rw [zero_sub, inner_neg_left] at hvi
  linarith

/-- Uniqueness criterion for `minNormMinimizer`: any global minimizer `z` of `g` satisfying
`‖z‖ ≤ ‖minNormMinimizer g hg_conv hg_cont hne‖` equals `minNormMinimizer g hg_conv hg_cont hne`. -/
theorem eq_minNormMinimizer_of_isMinOn_of_norm_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {z : H} (hz : IsMinOn g Set.univ z)
    (hnorm : ‖z‖ ≤ ‖minNormMinimizer g hg_conv hg_cont hne‖) :
    z = minNormMinimizer g hg_conv hg_cont hne := by
  set x_star := minNormMinimizer g hg_conv hg_cont hne
  have hvi : 0 ≤ ⟪x_star, z - x_star⟫_ℝ :=
    inner_minNormMinimizer_sub_nonneg hg_conv hg_cont hne hz
  have hsq_le : ‖z‖ ^ 2 ≤ ‖x_star‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
  have hid : ‖z - x_star‖ ^ 2 = ‖z‖ ^ 2 - ‖x_star‖ ^ 2 - 2 * ⟪x_star, z - x_star⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x_star z]
    ring
  have hnonpos : ‖z - x_star‖ ^ 2 ≤ 0 := by linarith
  have hzero : ‖z - x_star‖ ^ 2 = 0 := le_antisymm hnonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Characterization of `minNormMinimizer` as the global minimizer of minimum norm. -/
theorem eq_minNormMinimizer_iff {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) {x : H} :
    x = minNormMinimizer g hg_conv hg_cont hne ↔
      IsMinOn g Set.univ x ∧ ∀ z : H, IsMinOn g Set.univ z → ‖x‖ ≤ ‖z‖ := by
  refine ⟨?_, fun ⟨hx_min, hx_le⟩ ↦ eq_minNormMinimizer_of_isMinOn_of_norm_le hg_conv hg_cont hne
    hx_min (hx_le _ (isMinOn_minNormMinimizer hg_conv hg_cont hne))⟩
  rintro rfl
  exact ⟨isMinOn_minNormMinimizer hg_conv hg_cont hne,
    fun _ hz ↦ norm_minNormMinimizer_le hg_conv hg_cont hne hz⟩

/-- Existence and uniqueness of the minimum-norm global minimizer of a continuous convex functional
`g : H → ℝ` with nonempty global minimizer set on a complete real inner product space `H`. -/
theorem existsUnique_isMinOn_and_forall_norm_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_cont : Continuous g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) :
    ∃! x_star : H, IsMinOn g Set.univ x_star ∧ ∀ z : H, IsMinOn g Set.univ z → ‖x_star‖ ≤ ‖z‖ := by
  refine ⟨minNormMinimizer g hg_conv hg_cont hne,
    (eq_minNormMinimizer_iff hg_conv hg_cont hne).mp rfl, ?_⟩
  intro y hy
  exact (eq_minNormMinimizer_iff hg_conv hg_cont hne).mpr hy

end MinNormMinimizer

/-! ### 2. Tikhonov-Regularized Functional (`tikhonovReg`) and Unique Minimizer (`tikhonovCurve`) -/

section TikhonovDef

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Tikhonov-regularized functional `g_ε(x) := g(x) + (ε / 2) * ‖x‖ ^ 2`. -/
noncomputable def tikhonovReg (g : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  g x + ε / 2 * ‖x‖ ^ 2

/-- Function-level defining formula for `InnerProductSpace.tikhonovReg`. -/
theorem tikhonovReg_def (g : E → ℝ) (ε : ℝ) :
    tikhonovReg g ε = fun x ↦ g x + ε / 2 * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem tikhonovReg_apply (g : E → ℝ) (ε : ℝ) (x : E) :
    tikhonovReg g ε x = g x + ε / 2 * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem tikhonovReg_zero (g : E → ℝ) :
    tikhonovReg g 0 = g := by
  ext x
  simp

end TikhonovDef

section TikhonovMidpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Midpoint parallelogram strong convexity identity/inequality for `tikhonovReg`: if `g` is convex
on `H`, then `tikhonovReg g ε ((1 / 2) • (x + y)) ≤ (tikhonovReg g ε x + tikhonovReg g ε y) / 2 -
(ε / 8) * ‖x - y‖ ^ 2`. -/
theorem tikhonovReg_midpoint_le {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (ε : ℝ) (x y : H) :
    tikhonovReg g ε ((1 / 2 : ℝ) • (x + y)) ≤
      (tikhonovReg g ε x + tikhonovReg g ε y) / 2 - ε / 8 * ‖x - y‖ ^ 2 := by
  have hg_mid : g ((1 / 2 : ℝ) • (x + y)) ≤ (g x + g y) / 2 := by
    rw [smul_add]
    have h : g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (1 / 2 : ℝ) • g x + (1 / 2 : ℝ) • g y :=
      hg_conv.2 (mem_univ x) (mem_univ y) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    linarith
  have hpar : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖x - y‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  simp only [tikhonovReg_apply, hpar]
  linarith

end TikhonovMidpoint

section TikhonovCurve

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gradient of `tikhonovReg g ε` at a point `x` where `g` is Fréchet differentiable:
`HasGradientAt (tikhonovReg g ε) (gradient g x + ε • x) x`. -/
theorem hasGradientAt_tikhonovReg {g : H → ℝ} {x : H} (hg : DifferentiableAt ℝ g x) (ε : ℝ) :
    HasGradientAt (tikhonovReg g ε) (gradient g x + ε • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have hq : HasFDerivAt (fun y : H ↦ ε / 2 * ‖y‖ ^ 2) (toDual ℝ H (ε • x)) x := by
    simpa only [add_zero, hasGradientAt_iff_hasFDerivAt] using
      TauCeti.hasGradientAt_mul_norm_sq_add ε 0 x
  exact hg.hasGradientAt.hasFDerivAt.add hq

/-- Formula for the gradient of `tikhonovReg g ε` at any point of differentiability of `g`. -/
theorem gradient_tikhonovReg {g : H → ℝ} {x : H} (hg : DifferentiableAt ℝ g x) (ε : ℝ) :
    gradient (tikhonovReg g ε) x = gradient g x + ε • x :=
  (hasGradientAt_tikhonovReg hg ε).gradient

/-- Strong-convexity gradient inequality for `tikhonovReg`: for convex differentiable `g : H → ℝ`,
`⟪gradient g x + ε • x, y - x⟫_ℝ + (ε / 2) * ‖x - y‖ ^ 2 ≤
  tikhonovReg g ε y - tikhonovReg g ε x`. -/
theorem tikhonovReg_sub_ge_inner_add_norm_sq {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (ε : ℝ) (x y : H) :
    ⟪gradient g x + ε • x, y - x⟫_ℝ + ε / 2 * ‖x - y‖ ^ 2 ≤
      tikhonovReg g ε y - tikhonovReg g ε x := by
  have hsub : ⟪gradient g x, y - x⟫_ℝ ≤ g y - g x :=
    hg_conv.inner_gradient_sub_le (hg_diff x) y
  have hquad : ε / 2 * (‖y‖ ^ 2 - ‖x‖ ^ 2) = ⟪ε • x, y - x⟫_ℝ + ε / 2 * ‖x - y‖ ^ 2 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  rw [inner_add_left]
  simp only [tikhonovReg_apply]
  linarith

/-- Explicit coercive lower bound for `tikhonovReg g ε` on `H` for `ε > 0`:
`g 0 - ‖gradient g 0‖ ^ 2 / (2 * ε) ≤ tikhonovReg g ε x` for all `x : H`. -/
theorem sub_norm_gradient_sq_div_le_tikhonovReg {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    g 0 - ‖gradient g 0‖ ^ 2 / (2 * ε) ≤ tikhonovReg g ε x := by
  have htan : ⟪gradient g 0, x⟫_ℝ ≤ g x - g 0 := by
    simpa only [sub_zero] using hg_conv.inner_gradient_sub_le (hg_diff 0) x
  have hcs : -(‖gradient g 0‖ * ‖x‖) ≤ ⟪gradient g 0, x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm (gradient g 0) x)
  have hsq : 0 ≤ ε / 2 * (‖x‖ - ‖gradient g 0‖ / ε) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hid : g 0 - ‖gradient g 0‖ * ‖x‖ + ε / 2 * ‖x‖ ^ 2 =
      (g 0 - ‖gradient g 0‖ ^ 2 / (2 * ε)) + ε / 2 * (‖x‖ - ‖gradient g 0‖ / ε) ^ 2 := by
    field_simp
    ring
  simp only [tikhonovReg_apply]
  linarith

/-- Global coercivity / boundedness from below of `tikhonovReg g ε` on `H` for `ε > 0`. -/
theorem bddBelow_range_tikhonovReg {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) :
    BddBelow (Set.range (tikhonovReg g ε)) := by
  refine ⟨g 0 - ‖gradient g 0‖ ^ 2 / (2 * ε), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact sub_norm_gradient_sq_div_le_tikhonovReg hg_conv hg_diff hε x

/-- Existence and uniqueness of a global minimizer of `tikhonovReg g ε` on an arbitrary complete
real inner product space `H` for convex differentiable `g : H → ℝ` and `ε > 0`. -/
theorem existsUnique_isMinOn_tikhonovReg {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃! x_eps : H, IsMinOn (tikhonovReg g ε) Set.univ x_eps := by
  let f := tikhonovReg g ε
  let μ := sInf (Set.range f)
  have hbdd : BddBelow (Set.range f) := bddBelow_range_tikhonovReg hg_conv hg_diff hε
  have hμ_le : ∀ z : H, μ ≤ f z := fun z ↦ csInf_le hbdd ⟨z, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ u : H, f u < μ + 1 / (n + 1 : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
      (lt_add_of_pos_right μ hpos)
    exact ⟨u, hu⟩
  choose u hu using hex_seq
  have hu_tendsto : Tendsto (fun n ↦ f (u n)) atTop (𝓝 μ) := by
    have hupper : Tendsto (fun n : ℕ ↦ μ + 1 / (n + 1 : ℝ)) atTop (𝓝 μ) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := μ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hμ_le (u n)) fun n ↦ (hu n).le
  have hcauchy : CauchySeq u := by
    rw [cauchySeq_iff_le_tendsto_0]
    refine ⟨fun n : ℕ ↦ Real.sqrt (8 / ε * (1 / (n + 1 : ℝ))), fun _ ↦ Real.sqrt_nonneg _,
      fun p q N hp hq ↦ ?_, ?_⟩
    · have hmid := tikhonovReg_midpoint_le hg_conv ε (u p) (u q)
      have hμ_mid : μ ≤ f ((1 / 2 : ℝ) • (u p + u q)) := hμ_le _
      have hp_bound : f (u p) ≤ μ + 1 / (N + 1 : ℝ) :=
        (hu p).le.trans (add_le_add_right (Nat.one_div_le_one_div hp) μ)
      have hq_bound : f (u q) ≤ μ + 1 / (N + 1 : ℝ) :=
        (hu q).le.trans (add_le_add_right (Nat.one_div_le_one_div hq) μ)
      have hsq_eps : ε / 8 * ‖u p - u q‖ ^ 2 ≤ 1 / (N + 1 : ℝ) := by
        change f ((1 / 2 : ℝ) • (u p + u q)) ≤ (f (u p) + f (u q)) / 2 - ε / 8 * ‖u p - u q‖ ^ 2
          at hmid
        linarith
      have hsq : ‖u p - u q‖ ^ 2 ≤ 8 / ε * (1 / (N + 1 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hsq_eps (show (0 : ℝ) ≤ 8 / ε by positivity)
        have hcancel : 8 / ε * (ε / 8 * ‖u p - u q‖ ^ 2) = ‖u p - u q‖ ^ 2 := by
          field_simp
        linarith
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    · have hcont : Continuous (fun r : ℝ ↦ Real.sqrt (8 / ε * r)) := by fun_prop
      have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt (8 / ε * (1 / (n + 1 : ℝ)))) atTop
          (𝓝 (Real.sqrt (8 / ε * 0))) :=
        (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, Real.sqrt_zero] using h0
  obtain ⟨x_eps, hx_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hf_cont : Continuous f :=
    hg_diff.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hfx_eq : f x_eps = μ :=
    tendsto_nhds_unique ((hf_cont.tendsto x_eps).comp hx_tendsto) hu_tendsto
  have hx_min : IsMinOn f Set.univ x_eps := fun z _ ↦ hfx_eq ▸ hμ_le z
  refine ⟨x_eps, hx_min, fun y hy ↦ ?_⟩
  have hmid := tikhonovReg_midpoint_le hg_conv ε y x_eps
  have hy_le : f y ≤ f x_eps := hy trivial
  have hx_le_mid : f x_eps ≤ f ((1 / 2 : ℝ) • (y + x_eps)) := hx_min trivial
  have hnonpos : ε / 8 * ‖y - x_eps‖ ^ 2 ≤ 0 := by
    change f ((1 / 2 : ℝ) • (y + x_eps)) ≤ (f y + f x_eps) / 2 - ε / 8 * ‖y - x_eps‖ ^ 2 at hmid
    linarith
  have hsq_le : ‖y - x_eps‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos (by positivity)
  have hzero : ‖y - x_eps‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Totalized Tikhonov regularization curve `ε ↦ x_ε`: for convex differentiable `g : H → ℝ` and
`ε > 0`, `tikhonovCurve g ε` is the unique global minimizer of `tikhonovReg g ε`; outside that
domain it defaults to `0`. -/
noncomputable def tikhonovCurve (g : H → ℝ) (ε : ℝ) : H :=
  @dite H (ConvexOn ℝ Set.univ g ∧ Differentiable ℝ g ∧ 0 < ε) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_isMinOn_tikhonovReg h.1 h.2.1 h.2.2).exists)
    (fun _ ↦ 0)

/-- Defining formula for `InnerProductSpace.tikhonovCurve`. -/
theorem tikhonovCurve_def (g : H → ℝ) (ε : ℝ) :
    tikhonovCurve g ε =
      @dite H (ConvexOn ℝ Set.univ g ∧ Differentiable ℝ g ∧ 0 < ε) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_isMinOn_tikhonovReg h.1 h.2.1 h.2.2).exists)
        (fun _ ↦ 0) := by
  rfl

/-- Totalization guard: for `ε ≤ 0`, `tikhonovCurve g ε = 0`. -/
theorem tikhonovCurve_of_nonpos (g : H → ℝ) {ε : ℝ} (hε : ε ≤ 0) :
    tikhonovCurve g ε = 0 := by
  rw [tikhonovCurve_def]
  split_ifs with h
  · exact (not_lt_of_ge hε h.2.2).elim
  · rfl

/-- For convex differentiable `g` and `ε > 0`, `tikhonovCurve g ε` globally minimizes
`tikhonovReg g ε` on `H`. -/
theorem isMinOn_tikhonovCurve {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (tikhonovReg g ε) Set.univ (tikhonovCurve g ε) := by
  have h : ConvexOn ℝ Set.univ g ∧ Differentiable ℝ g ∧ 0 < ε := ⟨hg_conv, hg_diff, hε⟩
  rw [tikhonovCurve_def]
  split_ifs
  exact Classical.choose_spec (existsUnique_isMinOn_tikhonovReg h.1 h.2.1 h.2.2).exists

/-- Uniqueness equivalence characterizing `tikhonovCurve g ε` via global minimization of
`tikhonovReg g ε`. -/
theorem eq_tikhonovCurve_iff_isMinOn {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) {x : H} :
    x = tikhonovCurve g ε ↔ IsMinOn (tikhonovReg g ε) Set.univ x := by
  refine ⟨fun hx ↦ hx ▸ isMinOn_tikhonovCurve hg_conv hg_diff hε, fun hx ↦ ?_⟩
  exact (existsUnique_isMinOn_tikhonovReg hg_conv hg_diff hε).unique
    hx (isMinOn_tikhonovCurve hg_conv hg_diff hε)

/-- First-order Euler–Lagrange optimality equation for `tikhonovCurve g ε`:
`gradient g (tikhonovCurve g ε) + ε • tikhonovCurve g ε = 0`. -/
theorem gradient_add_smul_tikhonovCurve {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) :
    gradient g (tikhonovCurve g ε) + ε • tikhonovCurve g ε = 0 := by
  have hloc : IsLocalMin (tikhonovReg g ε) (tikhonovCurve g ε) :=
    (isMinOn_tikhonovCurve hg_conv hg_diff hε).isLocalMin univ_mem
  have hfderiv : toDual ℝ H (gradient g (tikhonovCurve g ε) + ε • tikhonovCurve g ε) = 0 :=
    hloc.hasFDerivAt_eq_zero
      (hasGradientAt_tikhonovReg (hg_diff (tikhonovCurve g ε)) ε).hasFDerivAt
  exact (map_eq_zero_iff (toDual ℝ H) (toDual ℝ H).injective).mp hfderiv

/-- First-order optimality characterization: `x = tikhonovCurve g ε` if and only if
`gradient g x + ε • x = 0`. -/
theorem eq_tikhonovCurve_iff_gradient_eq {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) {x : H} :
    x = tikhonovCurve g ε ↔ gradient g x + ε • x = 0 := by
  refine ⟨fun hx ↦ hx ▸ gradient_add_smul_tikhonovCurve hg_conv hg_diff hε, fun hgrad ↦ ?_⟩
  rw [eq_tikhonovCurve_iff_isMinOn hg_conv hg_diff hε]
  intro y _
  change tikhonovReg g ε x ≤ tikhonovReg g ε y
  have hge := tikhonovReg_sub_ge_inner_add_norm_sq hg_conv hg_diff ε x y
  rw [hgrad, inner_zero_left, zero_add] at hge
  have hnn : 0 ≤ ε / 2 * ‖x - y‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Quadratic growth of `tikhonovReg g ε` around its unique minimizer `tikhonovCurve g ε`. -/
theorem tikhonovReg_sub_tikhonovCurve_ge {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) (x : H) :
    ε / 2 * ‖x - tikhonovCurve g ε‖ ^ 2 ≤
      tikhonovReg g ε x - tikhonovReg g ε (tikhonovCurve g ε) := by
  have hge := tikhonovReg_sub_ge_inner_add_norm_sq hg_conv hg_diff ε (tikhonovCurve g ε) x
  rw [gradient_add_smul_tikhonovCurve hg_conv hg_diff hε, inner_zero_left, zero_add,
    norm_sub_rev] at hge
  exact hge

/-- Value-excess inequality comparing `g x - g y` to the Tikhonov objective gap at
`tikhonovCurve g ε` plus `(ε / 2) * ‖y‖ ^ 2`. -/
theorem sub_le_tikhonovReg_sub_tikhonovCurve_add {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) (x y : H) :
    g x - g y ≤ tikhonovReg g ε x - tikhonovReg g ε (tikhonovCurve g ε) + ε / 2 * ‖y‖ ^ 2 := by
  have hmin : tikhonovReg g ε (tikhonovCurve g ε) ≤ tikhonovReg g ε y :=
    isMinOn_tikhonovCurve hg_conv hg_diff hε trivial
  have hnn : 0 ≤ ε / 2 * ‖x‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  simp only [tikhonovReg_apply] at hmin ⊢
  linarith

/-- Norm contraction bound: for every global minimizer `z` of `g` and every `ε > 0`,
`‖tikhonovCurve g ε‖ ≤ ‖z‖`. -/
theorem norm_tikhonovCurve_le_of_isMinOn {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε : ℝ} (hε : 0 < ε) {z : H} (hz : IsMinOn g Set.univ z) :
    ‖tikhonovCurve g ε‖ ≤ ‖z‖ := by
  have hreg : tikhonovReg g ε (tikhonovCurve g ε) ≤ tikhonovReg g ε z :=
    isMinOn_tikhonovCurve hg_conv hg_diff hε trivial
  have hgz : g z ≤ g (tikhonovCurve g ε) := hz trivial
  simp only [tikhonovReg_apply] at hreg
  have hmul : ε / 2 * ‖tikhonovCurve g ε‖ ^ 2 ≤ ε / 2 * ‖z‖ ^ 2 := by linarith
  have hsq : ‖tikhonovCurve g ε‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    le_of_mul_le_mul_left hmul (by positivity)
  rw [← Real.sqrt_sq (norm_nonneg (tikhonovCurve g ε)), ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform norm bound against the minimum-norm minimizer:
`‖tikhonovCurve g ε‖ ≤ ‖minNormMinimizer g hg_conv hg_diff.continuous hne‖` for all `ε > 0`. -/
theorem norm_tikhonovCurve_le_minNormMinimizer {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ‖tikhonovCurve g ε‖ ≤ ‖minNormMinimizer g hg_conv hg_diff.continuous hne‖ :=
  norm_tikhonovCurve_le_of_isMinOn hg_conv hg_diff hε
    (isMinOn_minNormMinimizer hg_conv hg_diff.continuous hne)

/-- Explicit closed form of `tikhonovCurve` for the unbounded-below linear objective `g(x) = -x` on
`ℝ`: for every `ε > 0`, `tikhonovCurve (fun x : ℝ ↦ -x) ε = 1 / ε`. -/
theorem tikhonovCurve_neg_id_real {ε : ℝ} (hε : 0 < ε) :
    tikhonovCurve (fun x : ℝ ↦ -x) ε = 1 / ε := by
  have hg_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) :=
    (-LinearMap.id).convexOn convex_univ
  have hg_diff : Differentiable ℝ (fun x : ℝ ↦ -x) := differentiable_id.neg
  symm
  rw [eq_tikhonovCurve_iff_gradient_eq hg_conv hg_diff hε, gradient_eq_deriv']
  have hd : deriv (fun x : ℝ ↦ -x) (1 / ε) = -1 := (hasDerivAt_id (1 / ε)).fun_neg.deriv
  rw [hd, smul_eq_mul, mul_one_div_cancel hε.ne', neg_add_cancel]

end TikhonovCurve

end InnerProductSpace

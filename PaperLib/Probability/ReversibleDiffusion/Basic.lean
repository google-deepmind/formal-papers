module

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symmetric Divergence-Form Diffusions: Euclidean Calculus, Generators, and Realization Interfaces

Standard Lean axioms for reversible symmetric divergence-form diffusions on
`EuclideanSpace ℝ (Fin d)` with generator
$\mathcal{L} V = \pi^{-1} \nabla \cdot (\pi a \nabla V)
= \langle a \nabla \log \pi + \nabla a, \nabla V \rangle + a \Delta V$:

1. **Euclidean differential operators**: coordinate partials `eucPartial`, Hessians `eucHessian`,
   Riesz gradient `eucGrad`, divergence `eucDiv`, and Laplacian `eucLaplacian`, with chain rules,
   product rules, and divergence product identity.
2. **Local Hölder-Hessian and space-time $C^{1, 2}$ regularity**: `IsLocHolderHessian` (closed
   under post-composition with $C^3$ functions on $(0, \infty)$, in particular real powers
   $x \mapsto f(x)^\beta$ of positive densities) and `IsC12SpaceTimeOn` (with spatial, exponential
   time-weighted, and scalar-composition constructors).
3. **Divergence-form drift, generator, and normalized stationary measure**: `divFormDrift`,
   `divFormGenerator`, divergence identity `divFormGenerator_eq_eucDiv`, and
   `lebesgueDensityMeasure` with probability-measure certification.
4. **Canonical exit, entry, and explosion times & realization predicates**: `ballExitTime`,
   `ballExplosionTime`, `closedBallEntryTime`, `IsNonExplosiveProcess`,
   `diffusionTransitionKernel`, `IsLocalDivFormDiffusion` (with pre-explosion sphere-exit and
   continuous-time Markov semigroup consequences), `HasPreExplosionTransitionDensity`, and
   `HasReversibleTransitionDensity`.

## Main declarations

* `ProbabilityTheory.eucPartial`, `ProbabilityTheory.eucHessian`, `ProbabilityTheory.eucGrad`,
  `ProbabilityTheory.eucDiv`, `ProbabilityTheory.eucLaplacian`,
  `ProbabilityTheory.eucLaplacian_comp_scalar`, `ProbabilityTheory.eucDiv_smul`.
* `ProbabilityTheory.IsLocHolderHessian`, `ProbabilityTheory.IsLocHolderHessian.comp_pos`,
  `ProbabilityTheory.IsLocHolderHessian.rpow_const`, `ProbabilityTheory.IsC12SpaceTimeOn`,
  `ProbabilityTheory.IsC12SpaceTimeOn.const_time`,
  `ProbabilityTheory.IsC12SpaceTimeOn.exp_mul_const_time`,
  `ProbabilityTheory.IsC12SpaceTimeOn.comp_spatial`.
* `ProbabilityTheory.divFormDrift`, `ProbabilityTheory.divFormGenerator`,
  `ProbabilityTheory.divFormGenerator_eq_eucDiv`, `ProbabilityTheory.lebesgueDensityMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_lebesgueDensityMeasure`.
* `ProbabilityTheory.ballExitTime`, `ProbabilityTheory.ballExplosionTime`,
  `ProbabilityTheory.closedBallEntryTime`, `ProbabilityTheory.IsNonExplosiveProcess`,
  `ProbabilityTheory.diffusionTransitionKernel`, `ProbabilityTheory.IsLocalDivFormDiffusion`,
  `ProbabilityTheory.IsLocalDivFormDiffusion.exit_lt_explosion_and_mem_sphere`,
  `ProbabilityTheory.IsLocalDivFormDiffusion.isMarkovSemigroup_diffusionTransitionKernel`,
  `ProbabilityTheory.HasPreExplosionTransitionDensity`,
  `ProbabilityTheory.HasReversibleTransitionDensity`,
  `ProbabilityTheory.HasPreExplosionTransitionDensity.toHasReversibleTransitionDensity`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Euclidean Differential Operators -/

section EuclideanOperators

variable {d : ℕ}

/-- Coordinate partial derivative $\partial_i f(x) = D f(x)(e_i)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def eucPartial (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `ProbabilityTheory.eucPartial`. -/
theorem eucPartial_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucPartial i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucPartial`. -/
@[simp, grind =]
theorem eucPartial_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Second coordinate partial derivative $\partial_i \partial_j f(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def eucHessian (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucPartial i (eucPartial j f) x

/-- Definitional unfolding of `ProbabilityTheory.eucHessian`. -/
theorem eucHessian_def (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucHessian i j f = fun x ↦ eucPartial i (eucPartial j f) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucHessian`. -/
@[simp, grind =]
theorem eucHessian_apply (i j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j f x = eucPartial i (eucPartial j f) x := rfl

/-- Euclidean Riesz gradient $\nabla f(x) \in \mathbb{R}^d$. -/
def eucGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)

/-- Definitional unfolding of `ProbabilityTheory.eucGrad`. -/
theorem eucGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucGrad f = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x) := rfl

/-- Inner product with `eucGrad f x` recovers the Fréchet derivative. -/
@[simp, grind =]
theorem inner_eucGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪eucGrad f x, v⟫ = fderiv ℝ f x v := by
  simp [eucGrad]

/-- Coordinate evaluation of `eucGrad`. -/
@[simp, grind =]
theorem eucGrad_coord (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    eucGrad f x i = eucPartial i f x := by
  have h := inner_eucGrad f x (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_right] using h

/-- The gradient of a constant function vanishes. -/
@[simp]
theorem eucGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun _ ↦ c) x = 0 := by
  simp [eucGrad]

/-- Norm of `eucGrad f x` equals `‖fderiv ℝ f x‖`. -/
theorem norm_eucGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖eucGrad f x‖ = ‖fderiv ℝ f x‖ := by
  simp [eucGrad]

/-- Coordinate inner-product expansion for `eucGrad`. -/
theorem inner_eucGrad_eq_sum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪eucGrad f x, v⟫ = ∑ i : Fin d, eucPartial i f x * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eucGrad_coord, real_inner_eq_re_inner, mul_comm]
  simp

/-- Squared norm of `eucGrad f x` as sum of squared coordinate partials. -/
theorem norm_sq_eucGrad_eq_sum (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖eucGrad f x‖ ^ 2 = ∑ i : Fin d, eucPartial i f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucGrad_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eucGrad_coord, sq]

/-- Coordinate divergence $\mathrm{div}\,F(x) = \sum_{i=1}^d \partial_i F_i(x)$. -/
def eucDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, eucPartial i (fun y ↦ F y i) x

/-- Definitional unfolding of `ProbabilityTheory.eucDiv`. -/
theorem eucDiv_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    eucDiv F = fun x ↦ ∑ i : Fin d, eucPartial i (fun y ↦ F y i) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucDiv`. -/
@[simp, grind =]
theorem eucDiv_apply (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv F x = ∑ i : Fin d, eucPartial i (fun y ↦ F y i) x := rfl

/-- Euclidean Laplacian $\Delta f(x) = \sum_{i=1}^d \partial_i^2 f(x)$. -/
def eucLaplacian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, eucHessian i i f x

/-- Definitional unfolding of `ProbabilityTheory.eucLaplacian`. -/
theorem eucLaplacian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eucLaplacian f = fun x ↦ ∑ i : Fin d, eucHessian i i f x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.eucLaplacian`. -/
theorem eucLaplacian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian f x = ∑ i : Fin d, eucHessian i i f x := rfl

/-- Identity $\Delta f = \mathrm{div}(\nabla f)$. -/
theorem eucLaplacian_eq_eucDiv_eucGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian f x = eucDiv (eucGrad f) x := by
  simp only [eucLaplacian_apply, eucDiv_apply, eucHessian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext y; exact (eucGrad_coord f y i).symm

/-- The Laplacian of a constant function vanishes. -/
@[simp]
theorem eucLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun _ ↦ c) x = 0 := by
  have h1 : ∀ i : Fin d, eucPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 :=
    fun i ↦ by ext y; simp [eucPartial]
  simp [eucLaplacian, eucHessian, h1, eucPartial]

private lemma fderiv_comp_scalar_euc {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ (g x)) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ φ (g y)) x = (deriv φ (g x)) • fderiv ℝ g x := by
  have h := (hφ.hasDerivAt.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ g) x = _
  rw [h]; ext v; simp [mul_comm]

/-- Scalar chain rule for `eucGrad`. -/
theorem eucGrad_comp_scalar {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ (g x)) (hg : DifferentiableAt ℝ g x) :
    eucGrad (fun y ↦ φ (g y)) x = (deriv φ (g x)) • eucGrad g x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_eucGrad, fderiv_comp_scalar_euc hφ hg, FunLike.coe_smul, Pi.smul_apply,
    inner_smul_left, inner_eucGrad, RCLike.conj_to_real, smul_eq_mul]

/-- Scalar chain rule for `eucPartial`. -/
theorem eucPartial_comp_scalar {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hφ : DifferentiableAt ℝ φ (g x)) (hg : DifferentiableAt ℝ g x) :
    eucPartial i (fun y ↦ φ (g y)) x = deriv φ (g x) * eucPartial i g x := by
  rw [eucPartial_apply, fderiv_comp_scalar_euc hφ hg, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, eucPartial_apply]

/-- Product rule for `eucPartial`. -/
theorem eucPartial_mul {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucPartial i (fun y ↦ u y * v y) x =
      eucPartial i u x * v x + u x * eucPartial i v x := by
  have h := (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  change fderiv ℝ (u * v) x (EuclideanSpace.single i 1) = _
  rw [h]; simp [eucPartial_apply, mul_comm, add_comm]

/-- Addition rule for `eucPartial`. -/
theorem eucPartial_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucPartial i (fun y ↦ u y + v y) x = eucPartial i u x + eucPartial i v x := by
  have h := (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv
  change fderiv ℝ (u + v) x (EuclideanSpace.single i 1) = _
  rw [h]; simp [eucPartial_apply]

/-- Continuity of `eucPartial i f` when `ContDiff ℝ 1 f`. -/
theorem continuous_eucPartial {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (eucPartial i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

/-- `C^1` regularity of `eucPartial i f` when `ContDiff ℝ 2 f`. -/
theorem contDiff_one_eucPartial {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i : Fin d) : ContDiff ℝ 1 (eucPartial i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right (by norm_num))

/-- Continuity of `eucHessian i j f` when `ContDiff ℝ 2 f`. -/
theorem continuous_eucHessian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) : Continuous (eucHessian i j f) :=
  continuous_eucPartial (contDiff_one_eucPartial hf j) i

/-- Continuity of `eucGrad f` when `ContDiff ℝ 1 f`. -/
theorem continuous_eucGrad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (eucGrad f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

/-- Continuity of `eucLaplacian f` when `ContDiff ℝ 2 f`. -/
theorem continuous_eucLaplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (eucLaplacian f) := by
  unfold eucLaplacian
  exact Finset.univ.induction_on continuous_const fun i s hi ih ↦ by
    simpa only [Finset.sum_insert hi] using (continuous_eucHessian hf i i).fun_add ih

/-- Second-order chain rule for `eucHessian i j (φ ∘ g)`. -/
theorem eucHessian_comp_scalar {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i j : Fin d)
    (hg : ContDiff ℝ 2 g) (hφ1_nbd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ (g y))
    (hφ2 : DifferentiableAt ℝ (deriv φ) (g x)) :
    eucHessian i j (fun y ↦ φ (g y)) x =
      deriv (deriv φ) (g x) * eucPartial i g x * eucPartial j g x +
        deriv φ (g x) * eucHessian i j g x := by
  have hg_diff : ∀ y, DifferentiableAt ℝ g y := fun y ↦
    (hg.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hloc : eucPartial j (fun y ↦ φ (g y)) =ᶠ[𝓝 x]
      fun y ↦ deriv φ (g y) * eucPartial j g y :=
    hφ1_nbd.mono fun y hy ↦ eucPartial_comp_scalar j hy (hg_diff y)
  have heq : eucHessian i j (fun y ↦ φ (g y)) x =
      eucPartial i (fun y ↦ deriv φ (g y) * eucPartial j g y) x := by
    simp only [eucHessian_apply, eucPartial_apply, hloc.fderiv_eq]
  rw [heq]
  have hd1 : DifferentiableAt ℝ (fun y ↦ deriv φ (g y)) x := hφ2.comp x (hg_diff x)
  have hd2 : DifferentiableAt ℝ (eucPartial j g) x :=
    ((contDiff_one_eucPartial hg j).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [eucPartial_mul i hd1 hd2, eucPartial_comp_scalar i hφ2 (hg_diff x)]
  simp only [eucHessian_apply]

/-- Second-order chain rule for `eucLaplacian (φ ∘ g)`. -/
theorem eucLaplacian_comp_scalar {φ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiff ℝ 2 g) (hφ1_nbd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ (g y))
    (hφ2 : DifferentiableAt ℝ (deriv φ) (g x)) :
    eucLaplacian (fun y ↦ φ (g y)) x =
      deriv (deriv φ) (g x) * ‖eucGrad g x‖ ^ 2 + deriv φ (g x) * eucLaplacian g x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, norm_sq_eucGrad_eq_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eucHessian_comp_scalar i i hg hφ1_nbd hφ2]
  ring

/-- Divergence product identity $\mathrm{div}(u \cdot F) = \langle \nabla u, F \rangle +
u\,\mathrm{div}\,F$. -/
theorem eucDiv_smul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    eucDiv (fun y ↦ u y • F y) x = ⟪eucGrad u x, F x⟫ + u x * eucDiv F x := by
  rw [eucDiv_apply, inner_eucGrad_eq_sum, eucDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Pi.smul_apply, smul_eq_mul] using eucPartial_mul i hu (hF i)

end EuclideanOperators

/-! ### 2. Local Hölder-Hessian and Space-Time $C^{1, 2}$ Regularity -/

section Regularity

variable {d : ℕ}

/-- Local Hölder regularity of second partial derivatives ($f \in C^{2, \gamma}_{\mathrm{loc}}$):
`f` is $C^2(\mathbb{R}^d)$ and there exists $\gamma \in (0, 1]$ such that every second partial
`eucHessian i j f` is $\gamma$-Hölder on every closed ball `closedBall 0 R` ($R > 0$). -/
def IsLocHolderHessian (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧
    ∀ R : ℝ, 0 < R → ∀ i j : Fin d, ∃ C : ℝ≥0,
      HolderOnWith C γ (eucHessian i j f) (Metric.closedBall 0 R)

/-- Definitional unfolding of `ProbabilityTheory.IsLocHolderHessian`. -/
theorem isLocHolderHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLocHolderHessian f =
      (ContDiff ℝ 2 f ∧ ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧
        ∀ R : ℝ, 0 < R → ∀ i j : Fin d, ∃ C : ℝ≥0,
          HolderOnWith C γ (eucHessian i j f) (Metric.closedBall 0 R)) := rfl

/-- Characterization of `ProbabilityTheory.IsLocHolderHessian`. -/
@[simp, grind =]
theorem isLocHolderHessian_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLocHolderHessian f ↔
      ContDiff ℝ 2 f ∧ ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧
        ∀ R : ℝ, 0 < R → ∀ i j : Fin d, ∃ C : ℝ≥0,
          HolderOnWith C γ (eucHessian i j f) (Metric.closedBall 0 R) := Iff.rfl

/-- Underlying $C^2$ regularity of an `IsLocHolderHessian` function. -/
theorem IsLocHolderHessian.contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLocHolderHessian f) : ContDiff ℝ 2 f := hf.1

/-- Constant functions belong to $C^{2, \gamma}_{\mathrm{loc}}$. -/
theorem isLocHolderHessian_const (c : ℝ) :
    IsLocHolderHessian (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨contDiff_const, 1, zero_lt_one, le_rfl, fun R _ i j ↦ ⟨0, ?_⟩⟩
  have h0 : eucHessian i j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
    ext x
    have h1 : eucPartial j (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
      ext y; simp [eucPartial]
    simp [eucHessian, h1, eucPartial]
  rw [h0]
  intro x _ y _; simp

private lemma holderOnWith_of_lipschitzOnWith_closedBall {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} (hR : 0 < R) {K : ℝ≥0} (hlip : LipschitzOnWith K g (Metric.closedBall 0 R))
    {γ : ℝ≥0} (hγ1 : γ ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C γ g (Metric.closedBall 0 R) := by
  refine ⟨_, hlip.holderOnWith.of_le (D := (2 * R).toNNReal) (fun x hx y hy ↦ ?_) hγ1⟩
  rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist,
    Real.coe_toNNReal _ (by positivity)]
  calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
    _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
    _ = 2 * R := by ring

private lemma holderOnWith_mul_closedBall {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} {γ : ℝ≥0}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hv_cont : ContinuousOn v (Metric.closedBall 0 R))
    {Cu Cv : ℝ≥0}
    (hu : HolderOnWith Cu γ u (Metric.closedBall 0 R))
    (hv : HolderOnWith Cv γ v (Metric.closedBall 0 R)) :
    ∃ C : ℝ≥0, HolderOnWith C γ (fun x ↦ u x * v x) (Metric.closedBall 0 R) := by
  have hcpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨Mu, hMu⟩ := hcpt.exists_bound_of_continuousOn hu_cont
  obtain ⟨Mv, hMv⟩ := hcpt.exists_bound_of_continuousOn hv_cont
  set Bu : ℝ≥0 := (max Mu 0).toNNReal
  set Bv : ℝ≥0 := (max Mv 0).toNNReal
  refine ⟨Bu * Cv + Bv * Cu, fun x hx y hy ↦ ?_⟩
  have hux : |u x| ≤ Bu := by
    have h1 : |u x| ≤ max Mu 0 := (Real.norm_eq_abs _ ▸ hMu x hx).trans (le_max_left _ _)
    simpa [Bu, Real.coe_toNNReal _ (le_max_right Mu 0)] using h1
  have hvy : |v y| ≤ Bv := by
    have h1 : |v y| ≤ max Mv 0 := (Real.norm_eq_abs _ ▸ hMv y hy).trans (le_max_left _ _)
    simpa [Bv, Real.coe_toNNReal _ (le_max_right Mv 0)] using h1
  have hdu : dist (u x) (u y) ≤ (Cu : ℝ) * dist x y ^ (γ : ℝ) := hu.dist_le hx hy
  have hdv : dist (v x) (v y) ≤ (Cv : ℝ) * dist x y ^ (γ : ℝ) := hv.dist_le hx hy
  have htri : dist (u x * v x) (u y * v y) ≤
      ((Bu * Cv + Bv * Cu : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by
    rw [Real.dist_eq] at hdu hdv ⊢
    have hsplit : u x * v x - u y * v y = u x * (v x - v y) + v y * (u x - u y) := by ring
    calc |u x * v x - u y * v y|
        = |u x * (v x - v y) + v y * (u x - u y)| := by rw [hsplit]
      _ ≤ |u x * (v x - v y)| + |v y * (u x - u y)| := abs_add_le _ _
      _ = |u x| * |v x - v y| + |v y| * |u x - u y| := by rw [abs_mul, abs_mul]
      _ ≤ (Bu : ℝ) * ((Cv : ℝ) * dist x y ^ (γ : ℝ)) +
            (Bv : ℝ) * ((Cu : ℝ) * dist x y ^ (γ : ℝ)) :=
          add_le_add (mul_le_mul hux hdv (abs_nonneg _) Bu.val_nonneg)
            (mul_le_mul hvy hdu (abs_nonneg _) Bv.val_nonneg)
      _ = ((Bu * Cv + Bv * Cu : ℝ≥0) : ℝ) * dist x y ^ (γ : ℝ) := by push_cast; ring
  dsimp only
  have hrpow : ENNReal.ofReal (dist x y) ^ (γ : ℝ) = ENNReal.ofReal (dist x y ^ (γ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.val_nonneg
  rw [edist_dist, edist_dist, hrpow, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal htri

private lemma holderOnWith_add_closedBall {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} {γ : ℝ≥0} {Cu Cv : ℝ≥0}
    (hu : HolderOnWith Cu γ u (Metric.closedBall 0 R))
    (hv : HolderOnWith Cv γ v (Metric.closedBall 0 R)) :
    HolderOnWith (Cu + Cv) γ (fun x ↦ u x + v x) (Metric.closedBall 0 R) := by
  intro x hx y hy
  dsimp only
  calc edist (u x + v x) (u y + v y)
      ≤ edist (u x) (u y) + edist (v x) (v y) := edist_add_add_le (u x) (v x) (u y) (v y)
    _ ≤ Cu * edist x y ^ (γ : ℝ) + Cv * edist x y ^ (γ : ℝ) :=
        add_le_add (hu x hx y hy) (hv x hx y hy)
    _ = ↑(Cu + Cv) * edist x y ^ (γ : ℝ) := by push_cast; rw [add_mul]

private lemma lipschitzOnWith_of_contDiff_one_closedBall {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Metric.closedBall 0 R) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(max M 0).toNNReal, ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hg.contDiffAt (x := x)).differentiableAt one_ne_zero)
    (fun x hx ↦ ?_) (convex_closedBall 0 R)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right M 0), coe_nnNorm]
  exact (hM x hx).trans (le_max_left M 0)

/-- Closure of `IsLocHolderHessian` under post-composition with a $C^3$ function on $(0, \infty)$
when $f > 0$. -/
theorem IsLocHolderHessian.comp_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLocHolderHessian f) (hf_pos : ∀ x, 0 < f x)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Ioi 0)) :
    IsLocHolderHessian (fun x ↦ φ (f x)) := by
  have hcd_comp : ContDiff ℝ 2 (fun x ↦ φ (f x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact ((hφ.contDiffAt (Ioi_mem_nhds (hf_pos x))).of_le (by norm_num)).comp x
      hf.contDiff.contDiffAt
  obtain ⟨γ, hγ0, hγ1, hhold⟩ := hf.2
  refine ⟨hcd_comp, γ, hγ0, hγ1, fun R hR i j ↦ ?_⟩
  have hφ_cd1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
    hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hφ_cd2 : ContDiffOn ℝ 1 (deriv (deriv φ)) (Ioi 0) :=
    (hφ.deriv_of_isOpen isOpen_Ioi (m := 2) (by norm_num)).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd1_comp : ContDiff ℝ 1 (fun x ↦ deriv φ (f x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (hφ_cd1.contDiffAt (Ioi_mem_nhds (hf_pos x))).comp x
      (hf.contDiff.contDiffAt.of_le (by norm_num))
  have hd2_comp : ContDiff ℝ 1 (fun x ↦ deriv (deriv φ) (f x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (hφ_cd2.contDiffAt (Ioi_mem_nhds (hf_pos x))).comp x
      (hf.contDiff.contDiffAt.of_le (by norm_num))
  obtain ⟨K_d1, hlip_d1⟩ := lipschitzOnWith_of_contDiff_one_closedBall hd1_comp R
  obtain ⟨K_d2, hlip_d2⟩ := lipschitzOnWith_of_contDiff_one_closedBall hd2_comp R
  obtain ⟨K_pi, hlip_pi⟩ :=
    lipschitzOnWith_of_contDiff_one_closedBall (contDiff_one_eucPartial hf.contDiff i) R
  obtain ⟨K_pj, hlip_pj⟩ :=
    lipschitzOnWith_of_contDiff_one_closedBall (contDiff_one_eucPartial hf.contDiff j) R
  obtain ⟨C_d1, hh_d1⟩ := holderOnWith_of_lipschitzOnWith_closedBall hR hlip_d1 hγ1
  obtain ⟨C_d2, hh_d2⟩ := holderOnWith_of_lipschitzOnWith_closedBall hR hlip_d2 hγ1
  obtain ⟨C_pi, hh_pi⟩ := holderOnWith_of_lipschitzOnWith_closedBall hR hlip_pi hγ1
  obtain ⟨C_pj, hh_pj⟩ := holderOnWith_of_lipschitzOnWith_closedBall hR hlip_pj hγ1
  obtain ⟨C_hij, hh_hij⟩ := hhold R hR i j
  obtain ⟨C_pij, hh_pij⟩ := holderOnWith_mul_closedBall
    (continuous_eucPartial (hf.contDiff.of_le (by norm_num)) i).continuousOn
    (continuous_eucPartial (hf.contDiff.of_le (by norm_num)) j).continuousOn
    hh_pi hh_pj
  obtain ⟨C_term1, hh_term1⟩ := holderOnWith_mul_closedBall
    hd2_comp.continuous.continuousOn
    ((continuous_eucPartial (hf.contDiff.of_le (by norm_num)) i).mul
      (continuous_eucPartial (hf.contDiff.of_le (by norm_num)) j)).continuousOn
    hh_d2 hh_pij
  obtain ⟨C_term2, hh_term2⟩ := holderOnWith_mul_closedBall
    hd1_comp.continuous.continuousOn
    (continuous_eucHessian hf.contDiff i j).continuousOn
    hh_d1 hh_hij
  have hsum := holderOnWith_add_closedBall hh_term1 hh_term2
  refine ⟨C_term1 + C_term2, fun x hx y hy ↦ ?_⟩
  have hhess_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      eucHessian i j (fun w ↦ φ (f w)) z =
        deriv (deriv φ) (f z) * (eucPartial i f z * eucPartial j f z) +
          deriv φ (f z) * eucHessian i j f z := fun z ↦ by
    have hφ1 : ∀ w, DifferentiableAt ℝ φ (f w) := fun w ↦
      ((hφ.contDiffAt (Ioi_mem_nhds (hf_pos w))).of_le (by norm_num)).differentiableAt one_ne_zero
    have hφ2 : DifferentiableAt ℝ (deriv φ) (f z) :=
      (hφ_cd1.contDiffAt (Ioi_mem_nhds (hf_pos z))).differentiableAt one_ne_zero
    rw [eucHessian_comp_scalar i j hf.contDiff (Eventually.of_forall hφ1) hφ2]
    ring
  rw [hhess_eq x, hhess_eq y]
  exact hsum x hx y hy

/-- Real powers $x \mapsto (f(x))^\beta$ ($\beta \in \mathbb{R}$) of a positive
`IsLocHolderHessian` function remain `IsLocHolderHessian`. -/
theorem IsLocHolderHessian.rpow_const {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLocHolderHessian f) (hf_pos : ∀ x, 0 < f x) (β : ℝ) :
    IsLocHolderHessian (fun x ↦ (f x) ^ β) :=
  hf.comp_pos hf_pos <| fun u (hu : 0 < u) ↦
    (Real.contDiffAt_rpow_const (n := 3) (Or.inl hu.ne')).contDiffWithinAt

/-- Space-time $C^{1, 2}([0, T] \times \mathbb{R}^d)$ regularity for localized Itô/Dynkin
calculus. -/
def IsC12SpaceTimeOn (T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (fun u ↦ F u y) t) ∧
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ F u q.2) q.1)
      (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
    (∀ i : Fin d, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucPartial i (F q.1) q.2) (Icc 0 T ×ˢ univ)) ∧
    (∀ i j : Fin d, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucHessian i j (F q.1) q.2) (Icc 0 T ×ˢ univ))

/-- Definitional unfolding of `ProbabilityTheory.IsC12SpaceTimeOn`. -/
theorem isC12SpaceTimeOn_def (T : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC12SpaceTimeOn T F =
      (ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (fun u ↦ F u y) t) ∧
        ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ F u q.2) q.1)
          (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
        (∀ i : Fin d, ContinuousOn
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucPartial i (F q.1) q.2)
          (Icc 0 T ×ˢ univ)) ∧
        (∀ i j : Fin d, ContinuousOn
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucHessian i j (F q.1) q.2)
          (Icc 0 T ×ˢ univ))) := rfl

/-- Characterization of `ProbabilityTheory.IsC12SpaceTimeOn`. -/
@[simp, grind =]
theorem isC12SpaceTimeOn_iff {T : ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsC12SpaceTimeOn T F ↔
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, ∀ y, DifferentiableAt ℝ (fun u ↦ F u y) t) ∧
        ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun u ↦ F u q.2) q.1)
          (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (F t)) ∧
        (∀ i : Fin d, ContinuousOn
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucPartial i (F q.1) q.2)
          (Icc 0 T ×ˢ univ)) ∧
        (∀ i j : Fin d, ContinuousOn
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eucHessian i j (F q.1) q.2)
          (Icc 0 T ×ˢ univ)) := Iff.rfl

/-- Time-independent $C^2$ functions satisfy `IsC12SpaceTimeOn T`. -/
theorem IsC12SpaceTimeOn.const_time {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (T : ℝ) :
    IsC12SpaceTimeOn T (fun _ y ↦ V y) := by
  refine ⟨(hV.continuous.comp continuous_snd).continuousOn,
    fun _ _ _ ↦ differentiableAt_const _, ?_, fun _ _ ↦ hV,
    fun i ↦ ((continuous_eucPartial (hV.of_le (by norm_num)) i).comp continuous_snd).continuousOn,
    fun i j ↦ ((continuous_eucHessian hV i j).comp continuous_snd).continuousOn⟩
  have h0 : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun _ : ℝ ↦ V q.2) q.1) =
      fun _ ↦ 0 := by ext q; simp
  rw [h0]; exact continuousOn_const

/-- Exponentially time-weighted $C^2$ functions $(t, y) \mapsto e^{c t} V(y)$ satisfy
`IsC12SpaceTimeOn T`. -/
theorem IsC12SpaceTimeOn.exp_mul_const_time {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (c T : ℝ) :
    IsC12SpaceTimeOn T (fun t y ↦ Real.exp (c * t) * V y) := by
  have hexp_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (c * q.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hdt : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun u ↦ Real.exp (c * u) * V q.2) (c * Real.exp (c * q.1) * V q.2) q.1 :=
    fun q ↦ by
      have h1 := ((hasDerivAt_id q.1).const_mul c).exp.mul_const (V q.2)
      simpa [mul_assoc, mul_comm] using h1
  refine ⟨(hexp_cont.mul (hV.continuous.comp continuous_snd)).continuousOn,
    fun t _ y ↦ (hdt (t, y)).differentiableAt, ?_,
    fun t _ ↦ contDiff_const.mul hV, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun u ↦ Real.exp (c * u) * V q.2) q.1) =
        fun q ↦ c * Real.exp (c * q.1) * V q.2 := by
      ext q; exact (hdt q).deriv
    rw [heq]
    exact ((continuous_const.mul hexp_cont).mul (hV.continuous.comp continuous_snd)).continuousOn
  · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucPartial i (fun y ↦ Real.exp (c * q.1) * V y) q.2) =
        fun q ↦ Real.exp (c * q.1) * eucPartial i V q.2 := by
      ext q
      have hdV : DifferentiableAt ℝ V q.2 :=
        (hV.contDiffAt (x := q.2)).differentiableAt (by norm_num)
      rw [eucPartial_mul i (differentiableAt_const _) hdV]
      simp [eucPartial]
    rw [heq]
    exact (hexp_cont.mul
      ((continuous_eucPartial (hV.of_le (by norm_num)) i).comp continuous_snd)).continuousOn
  · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucHessian i j (fun y ↦ Real.exp (c * q.1) * V y) q.2) =
        fun q ↦ Real.exp (c * q.1) * eucHessian i j V q.2 := by
      ext q
      have h1 : eucPartial j (fun y ↦ Real.exp (c * q.1) * V y) =
          fun y ↦ Real.exp (c * q.1) * eucPartial j V y := by
        ext y
        rw [eucPartial_mul j (differentiableAt_const _)
          ((hV.contDiffAt (x := y)).differentiableAt (by norm_num))]
        simp [eucPartial]
      rw [eucHessian_apply, h1, eucPartial_mul i (differentiableAt_const _)
        (((contDiff_one_eucPartial hV j).contDiffAt (x := q.2)).differentiableAt one_ne_zero)]
      simp [eucPartial, eucHessian_apply]
    rw [heq]
    exact (hexp_cont.mul ((continuous_eucHessian hV i j).comp continuous_snd)).continuousOn

/-- Scalar-spatial composition $(t, y) \mapsto \varphi(t, \Phi(y)) + \psi(t)$ satisfies
`IsC12SpaceTimeOn T`. -/
theorem IsC12SpaceTimeOn.comp_spatial {T : ℝ}
    {φ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hψ_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ ψ t)
    (hψ_cont : ContinuousOn ψ (Icc 0 T))
    (hψ'_cont : ContinuousOn (deriv ψ) (Icc 0 T))
    (hφ_tdiff : ∀ t ∈ Icc 0 T, ∀ z : ℝ, DifferentiableAt ℝ (fun u ↦ φ u z) t)
    (hφ_tcont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ φ u p.2) p.1) (Icc 0 T ×ˢ univ))
    (hφ_zcd : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (φ t))
    (hφ_z1cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) (Icc 0 T ×ˢ univ))
    (hφ_z2cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) (Icc 0 T ×ˢ univ)) :
    IsC12SpaceTimeOn T (fun t y ↦ φ t (Φ y) + ψ t) := by
  let pMap : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × ℝ := fun q ↦ (q.1, Φ q.2)
  have hpMap_cont : Continuous pMap := continuous_fst.prodMk (hΦ.continuous.comp continuous_snd)
  have hpMap_maps : MapsTo pMap (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun q hq ↦ ⟨hq.1, trivial⟩
  refine ⟨(hφ_cont.comp hpMap_cont.continuousOn hpMap_maps).add
      (hψ_cont.comp continuous_fst.continuousOn fun q hq ↦ hq.1),
    fun t ht y ↦ (hφ_tdiff t ht (Φ y)).add (hψ_diff t ht), ?_,
    fun t ht ↦ ((hφ_zcd t ht).comp hΦ).add contDiff_const,
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun u ↦ φ u (Φ q.2) + ψ u) q.1)
        (fun q ↦ deriv (fun u ↦ φ u (Φ q.2)) q.1 + deriv ψ q.1) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ deriv_add (hφ_tdiff q.1 hq.1 (Φ q.2)) (hψ_diff q.1 hq.1)
    exact ((hφ_tcont.comp hpMap_cont.continuousOn hpMap_maps).add
      (hψ'_cont.comp continuous_fst.continuousOn fun q hq ↦ hq.1)).congr hcongr
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucPartial i (fun y ↦ φ q.1 (Φ y) + ψ q.1) q.2)
        (fun q ↦ deriv (φ q.1) (Φ q.2) * eucPartial i Φ q.2) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ by
        dsimp only
        have hd1 : DifferentiableAt ℝ (φ q.1) (Φ q.2) :=
          ((hφ_zcd q.1 hq.1).contDiffAt (x := Φ q.2)).differentiableAt (by norm_num)
        have hdΦ : DifferentiableAt ℝ Φ q.2 :=
          (hΦ.contDiffAt (x := q.2)).differentiableAt (by norm_num)
        have hd_comp : DifferentiableAt ℝ (fun y ↦ φ q.1 (Φ y)) q.2 := hd1.comp q.2 hdΦ
        rw [eucPartial_add i hd_comp (differentiableAt_const _),
          eucPartial_comp_scalar i hd1 hdΦ]
        simp [eucPartial]
    exact ((hφ_z1cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) i).comp continuous_snd).continuousOn)).congr
      hcongr
  · have hcongr : EqOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        eucHessian i j (fun y ↦ φ q.1 (Φ y) + ψ q.1) q.2)
        (fun q ↦ deriv (deriv (φ q.1)) (Φ q.2) * eucPartial i Φ q.2 * eucPartial j Φ q.2 +
          deriv (φ q.1) (Φ q.2) * eucHessian i j Φ q.2) (Icc 0 T ×ˢ univ) :=
      fun q hq ↦ by
        dsimp only
        have hcd_q := hφ_zcd q.1 hq.1
        have hd1 : ∀ y, DifferentiableAt ℝ (φ q.1) (Φ y) := fun y ↦
          (hcd_q.contDiffAt (x := Φ y)).differentiableAt (by norm_num)
        have hd2 : DifferentiableAt ℝ (deriv (φ q.1)) (Φ q.2) :=
          hcd_q.differentiable_deriv_two (Φ q.2)
        have hpj : eucPartial j (fun y ↦ φ q.1 (Φ y) + ψ q.1) =
            eucPartial j (fun y ↦ φ q.1 (Φ y)) := by
          ext y
          have hdΦ : DifferentiableAt ℝ Φ y :=
            (hΦ.contDiffAt (x := y)).differentiableAt (by norm_num)
          have hd_comp : DifferentiableAt ℝ (fun z ↦ φ q.1 (Φ z)) y := (hd1 y).comp y hdΦ
          rw [eucPartial_add j hd_comp (differentiableAt_const _)]
          simp [eucPartial]
        rw [eucHessian_apply, hpj, ← eucHessian_apply,
          eucHessian_comp_scalar i j hΦ (Eventually.of_forall hd1) hd2]
    have hcont1 := ((hφ_z2cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) i).comp continuous_snd).continuousOn)).mul
      (((continuous_eucPartial (hΦ.of_le (by norm_num)) j).comp continuous_snd).continuousOn)
    have hcont2 := (hφ_z1cont.comp hpMap_cont.continuousOn hpMap_maps).mul
      (((continuous_eucHessian hΦ i j).comp continuous_snd).continuousOn)
    exact (hcont1.add hcont2).congr hcongr

end Regularity

/-! ### 3. Symmetric Divergence-Form Generator and Normalized Stationary Measure -/

section DivFormGenerator

variable {d : ℕ}

/-- Drift vector field $b_{\pi, a}(x) = \frac{a(x)}{\pi(x)} \nabla \pi(x) + \nabla a(x)$ of a
symmetric divergence-form diffusion with target density $\pi$ and scalar diffusivity $a$. -/
def divFormDrift (π a : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (a x / π x) • eucGrad π x + eucGrad a x

/-- Definitional unfolding of `ProbabilityTheory.divFormDrift`. -/
theorem divFormDrift_def (π a : EuclideanSpace ℝ (Fin d) → ℝ) :
    divFormDrift π a = fun x ↦ (a x / π x) • eucGrad π x + eucGrad a x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.divFormDrift`. -/
@[simp, grind =]
theorem divFormDrift_apply (π a : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormDrift π a x = (a x / π x) • eucGrad π x + eucGrad a x := rfl

/-- Extended generator $\mathcal{L}_{\pi, a} V(x) = \langle b_{\pi, a}(x), \nabla V(x) \rangle +
a(x) \Delta V(x)$ of a symmetric divergence-form diffusion. -/
def divFormGenerator (π a V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪divFormDrift π a x, eucGrad V x⟫ + a x * eucLaplacian V x

/-- Definitional unfolding of `ProbabilityTheory.divFormGenerator`. -/
theorem divFormGenerator_def (π a V : EuclideanSpace ℝ (Fin d) → ℝ) :
    divFormGenerator π a V =
      fun x ↦ ⟪divFormDrift π a x, eucGrad V x⟫ + a x * eucLaplacian V x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.divFormGenerator`. -/
theorem divFormGenerator_apply (π a V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormGenerator π a V x =
      ⟪divFormDrift π a x, eucGrad V x⟫ + a x * eucLaplacian V x := rfl

/-- Constant functions belong to the kernel of `divFormGenerator`. -/
@[simp]
theorem divFormGenerator_const (π a : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divFormGenerator π a (fun _ ↦ c) x = 0 := by
  simp [divFormGenerator]

/-- Symmetric divergence-form identity:
$\mathcal{L}_{\pi, a} V(x) = \pi(x)^{-1} \mathrm{div}(\pi a \nabla V)(x)$. -/
theorem divFormGenerator_eq_eucDiv {π a V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hπ_ne : π x ≠ 0)
    (hπ : DifferentiableAt ℝ π x) (ha : DifferentiableAt ℝ a x)
    (hV : ContDiff ℝ 2 V) :
    divFormGenerator π a V x =
      (π x)⁻¹ * eucDiv (fun y ↦ (π y * a y) • eucGrad V y) x := by
  have hgradV_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ eucGrad V y i) x := fun i ↦ by
    have h : (fun y ↦ eucGrad V y i) = eucPartial i V := by ext y; exact eucGrad_coord V y i
    rw [h]
    exact ((contDiff_one_eucPartial hV i).contDiffAt (x := x)).differentiableAt one_ne_zero
  rw [eucDiv_smul (hπ.fun_mul ha) hgradV_diff, ← eucLaplacian_eq_eucDiv_eucGrad]
  have hgrad_prod : eucGrad (fun y ↦ π y * a y) x = a x • eucGrad π x + π x • eucGrad a x := by
    apply ext_inner_right ℝ; intro v
    rw [inner_eucGrad]
    change fderiv ℝ (π * a) x v = _
    rw [(hπ.hasFDerivAt.mul ha.hasFDerivAt).fderiv]
    simp [inner_add_left, inner_smul_left]
    ring
  rw [hgrad_prod, divFormGenerator_apply, divFormDrift_apply]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  field_simp [hπ_ne]

/-- Continuity of `divFormGenerator π a V` for $C^1$ positive $\pi$, $C^1$ $a$, and $C^2$ $V$. -/
theorem continuous_divFormGenerator {π a V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ : ContDiff ℝ 1 π) (hπ_pos : ∀ x, 0 < π x)
    (ha : ContDiff ℝ 1 a) (hV : ContDiff ℝ 2 V) :
    Continuous (divFormGenerator π a V) := by
  have hb : Continuous (divFormDrift π a) :=
    ((ha.continuous.div hπ.continuous fun x ↦ (hπ_pos x).ne').smul
      (continuous_eucGrad hπ)).add (continuous_eucGrad ha)
  exact (hb.inner (continuous_eucGrad (hV.of_le (by norm_num)))).add
    (ha.continuous.mul (continuous_eucLaplacian hV))

/-- Normalized probability measure $\Pi(\mathrm{d}x) = Z_\pi^{-1} \pi(x)\,\mathrm{d}x$ associated
with a positive integrable Lebesgue density $\pi$ on `EuclideanSpace ℝ (Fin d)`. -/
def lebesgueDensityMeasure (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, π y)⁻¹ * π x))

/-- Definitional unfolding of `ProbabilityTheory.lebesgueDensityMeasure`. -/
theorem lebesgueDensityMeasure_def (π : EuclideanSpace ℝ (Fin d) → ℝ) :
    lebesgueDensityMeasure π =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((∫ y, π y)⁻¹ * π x)) := rfl

/-- Strict positivity of the normalizing constant $Z_\pi = \int \pi\,\mathrm{d}x > 0$ for any
continuous strictly positive integrable density $\pi$. -/
theorem integral_pos_of_continuous_pos {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    0 < ∫ x, π x := by
  have hcpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨x₀, _, hx₀⟩ := hcpt.exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
    hπ_cont.continuousOn
  have hvol_pos : (0 : ℝ) < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  calc 0 < π x₀ * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
        mul_pos (hπ_pos x₀) hvol_pos
    _ = ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, π x₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, π x :=
        setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
          hπ_int.integrableOn measurableSet_closedBall hx₀
    _ ≤ ∫ x, π x :=
        setIntegral_le_integral hπ_int (Eventually.of_forall fun x ↦ (hπ_pos x).le)

/-- `lebesgueDensityMeasure π` is a probability measure whenever $\pi$ is continuous, strictly
positive, and integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_lebesgueDensityMeasure {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x) (hπ_int : Integrable π volume) :
    IsProbabilityMeasure (lebesgueDensityMeasure π) := by
  have hZ : 0 < ∫ y, π y := integral_pos_of_continuous_pos hπ_cont hπ_pos hπ_int
  constructor
  rw [lebesgueDensityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint_norm : Integrable (fun x ↦ (∫ y, π y)⁻¹ * π x) volume := hπ_int.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_norm
    (Eventually.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (hπ_pos x).le),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

end DivFormGenerator

/-! ### 4. Exit, Entry, Explosion Times and Diffusion Realization Predicates -/

section RealizationInterfaces

variable {d : ℕ} {Ω : Type*}

/-- First exit time $\zeta_R = \inf\{t > 0 : R \le \|X_t\|\} \in [0, \infty]$ from the open ball
$B_R(0)$. -/
def ballExitTime (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 < t) (_ : R ≤ ‖X t ω‖), ENNReal.ofReal t

/-- Definitional unfolding of `ProbabilityTheory.ballExitTime`. -/
theorem ballExitTime_def (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : Ω) :
    ballExitTime X R ω = ⨅ (t : ℝ) (_ : 0 < t) (_ : R ≤ ‖X t ω‖), ENNReal.ofReal t := rfl

/-- Monotonicity of `ballExitTime` in the radius $R$. -/
theorem ballExitTime_mono (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) (ω : Ω) :
    ballExitTime X R₁ ω ≤ ballExitTime X R₂ ω := by
  simp only [ballExitTime_def]
  exact le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun h₂ ↦
    iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le (hR.trans h₂) le_rfl))

/-- Explosion time $\zeta = \sup_{n \in \mathbb{N}} \zeta_n \in [0, \infty]$. -/
def ballExplosionTime (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ballExitTime X (n : ℝ) ω

/-- Definitional unfolding of `ProbabilityTheory.ballExplosionTime`. -/
theorem ballExplosionTime_def (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ballExplosionTime X ω = ⨆ n : ℕ, ballExitTime X (n : ℝ) ω := rfl

/-- First entry time $\tau_{\bar{B}_R} = \inf\{t \ge 0 : \|X_t\| \le R\} \in [0, \infty]$ into the
closed ball $\bar{B}_R(0)$. -/
def closedBallEntryTime (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : ‖X t ω‖ ≤ R), ENNReal.ofReal t

/-- Definitional unfolding of `ProbabilityTheory.closedBallEntryTime`. -/
theorem closedBallEntryTime_def (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (R : ℝ) (ω : Ω) :
    closedBallEntryTime X R ω = ⨅ (t : ℝ) (_ : 0 ≤ t) (_ : ‖X t ω‖ ≤ R), ENNReal.ofReal t := rfl

/-- For negative radius $R < 0$, `closedBallEntryTime X R ω = ∞` identically. -/
@[simp]
theorem closedBallEntryTime_of_neg (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : R < 0) (ω : Ω) :
    closedBallEntryTime X R ω = ∞ := by
  rw [closedBallEntryTime_def, eq_top_iff]
  exact le_iInf fun t ↦ le_iInf fun _ ↦ le_iInf fun hle ↦
    False.elim ((not_lt_of_ge (norm_nonneg (X t ω))) (hle.trans_lt hR))

/-- Non-explosion of a process family $(P_x)_{x \in \mathbb{R}^d}$:
$\zeta = \infty$ $P_x$-almost surely for every starting state $x \in \mathbb{R}^d$. -/
def IsNonExplosiveProcess [MeasurableSpace Ω]
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω) (ζ : Ω → ℝ≥0∞) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P x, ζ ω = ∞

/-- Definitional unfolding of `ProbabilityTheory.IsNonExplosiveProcess`. -/
theorem isNonExplosiveProcess_def [MeasurableSpace Ω]
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω) (ζ : Ω → ℝ≥0∞) :
    IsNonExplosiveProcess P ζ = (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P x, ζ ω = ∞) := rfl

/-- Characterization of `ProbabilityTheory.IsNonExplosiveProcess`. -/
@[simp, grind =]
theorem isNonExplosiveProcess_iff [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω} {ζ : Ω → ℝ≥0∞} :
    IsNonExplosiveProcess P ζ ↔ ∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P x, ζ ω = ∞ := Iff.rfl

/-- Time-`t` Markov transition kernel `x ↦ (P x).map (X t)` induced by a measurable path-law
family `P` and measurable coordinate evaluation `X t`. -/
def diffusionTransitionKernel [MeasurableSpace Ω]
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : ∀ t : ℝ, Measurable (X t)) (t : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := if 0 ≤ t then (P x).map (X t) else Measure.dirac x
  measurable' := by
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      simp only [Measure.map_apply (hX t) hA]
      exact hP (hA.preimage (hX t))
    · simp only [ht, ↓reduceIte]
      exact Measure.measurable_dirac

/-- Evaluation of `diffusionTransitionKernel` at $t \ge 0$. -/
@[simp]
theorem diffusionTransitionKernel_of_nonneg [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hP : ∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A))
    (hX : ∀ t : ℝ, Measurable (X t)) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionTransitionKernel P X hP hX t x = (P x).map (X t) := by
  simp [diffusionTransitionKernel, ht]

/-- **Maximal local strong/martingale realization of a symmetric divergence-form diffusion**
$\mathrm{d}X_t = b_{\pi, a}(X_t)\,\mathrm{d}t + \sqrt{2 a(X_t)}\,\mathrm{d}B_t$ on
`EuclideanSpace ℝ (Fin d)` up to explosion time $\zeta = \mathrm{ballExplosionTime}\,X$ (with
cemetery value $0$ for $t \ge \zeta$), bundling:
1. probability laws $(P_x)_{x \in \mathbb{R}^d}$, kernel measurability, adaptedness, and stopping
   measurability;
2. $P_x$-a.s. initial condition $X_0 = x$, strictly positive explosion time $\zeta > 0$,
   pre-explosion continuity, and cemetery clamping $X_t = 0$ for $t \ge \zeta$;
3. localized space-time $C^{1, 2}$ Dynkin formula on $\{R_0 < \|y\| < R\}$ up to horizon $T$;
4. pre-explosion Markov shift identity for $\zeta$;
5. reversible conormal ball reflection Lyons–Zheng forward-backward $L^2$-martingale decomposition
   on $B_{2R}(0)$ matching exit probabilities from $B_R(0)$; and
6. under non-explosion $\zeta = \infty$ a.s., the Markov semigroup property, filtration conditional
   Markov property, strong Markov disintegration at `closedBallEntryTime`, and 1D
   Dambis–Dubins–Schwarz / Kazamaki Brownian representation for $C^2$ observables. -/
def IsLocalDivFormDiffusion [mΩ : MeasurableSpace Ω]
    (π a : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ)
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ x, IsProbabilityMeasure (P x)) ∧
  (∀ {A : Set Ω}, MeasurableSet A → Measurable (fun x ↦ P x A)) ∧
  (∀ t : ℝ, Measurable (X t)) ∧
  (∀ t : ℝ≥0, Measurable[ℱ t] (X t)) ∧
  (∀ R : ℝ, 0 < R → Measurable (ballExitTime X R)) ∧
  (∀ R : ℝ, 0 < R → Measurable (closedBallEntryTime X R)) ∧
  (∀ x, ∀ᵐ ω ∂P x, X 0 ω = x) ∧
  (∀ x, ∀ᵐ ω ∂P x, 0 < ballExplosionTime X ω) ∧
  (∀ x, ∀ᵐ ω ∂P x, ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < ballExplosionTime X ω →
    ContinuousOn (fun s ↦ X s ω) (Icc 0 T)) ∧
  (∀ ω, ∀ t : ℝ, ballExplosionTime X ω ≤ ENNReal.ofReal t → X t ω = 0) ∧
  (∀ (T R R₀ : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
    0 < T → R₀ < ‖x‖ → ‖x‖ < R → IsC12SpaceTimeOn T F →
      let τ : Ω → ℝ := fun ω ↦
        (min (min (ENNReal.ofReal T) (ballExitTime X R ω)) (closedBallEntryTime X R₀ ω)).toReal
      Integrable (fun ω ↦ F (τ ω) (X (τ ω) ω)) (P x) ∧
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..τ ω,
        (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) (P x) ∧
      (∀ᵐ ω ∂P x, IntervalIntegrable (fun s ↦
        deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω)) volume 0 (τ ω)) ∧
      ∫ ω, F (τ ω) (X (τ ω) ω) ∂P x =
        F 0 x + ∫ ω, (∫ s in (0 : ℝ)..τ ω,
          (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ∂P x) ∧
  (∀ (x : EuclideanSpace ℝ (Fin d)) (ε T : ℝ), 0 < ε → ε < T →
    P x {ω | ENNReal.ofReal ε < ballExplosionTime X ω ∧
      ballExplosionTime X ω ≤ ENNReal.ofReal T} =
    ∫⁻ ω in {ω | ENNReal.ofReal ε < ballExplosionTime X ω},
      P (X ε ω) {ω' | ballExplosionTime X ω' ≤ ENNReal.ofReal (T - ε)} ∂P x) ∧
  (∀ (R₀ R T : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
    0 < R₀ → R₀ < R → 0 < T → ContDiff ℝ 2 u →
    (∀ x ∈ Metric.ball 0 R₀, u x = 1) → (∀ x, R ≤ ‖x‖ → u x = 0) →
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω'),
      let _ : MeasurableSpace Ω' := mΩ'
      ∃ (P_R : Measure Ω') (𝒢_F 𝒢_B : Filtration ℝ≥0 mΩ')
        (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)) (M N : ℝ → Ω' → ℝ),
        IsProbabilityMeasure P_R ∧
        (∀ ω', ContinuousOn (fun t ↦ Y t ω') (Icc 0 T) ∧
          ContinuousOn (fun t ↦ M t ω') (Icc 0 T) ∧
          ContinuousOn (fun t ↦ N t ω') (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, Measurable (Y t) ∧ Measurable (M t) ∧ Measurable (N t)) ∧
        (∀ (s : ℕ → ℝ≥0) (hs : Monotone s), (∀ k, (s k : ℝ) ≤ T) →
          Martingale (fun k ω' ↦ M (s k) ω')
            ⟨fun k ↦ 𝒢_F (s k), fun _ _ hij ↦ 𝒢_F.mono (hs hij), fun k ↦ 𝒢_F.le (s k)⟩ P_R ∧
          Martingale (fun k ω' ↦ N (s k) ω')
            ⟨fun k ↦ 𝒢_B (s k), fun _ _ hij ↦ 𝒢_B.mono (hs hij), fun k ↦ 𝒢_B.le (s k)⟩ P_R) ∧
        MemLp (M T) 2 P_R ∧ MemLp (N T) 2 P_R ∧
        (∫ ω', (M T ω') ^ 2 ∂P_R) =
          2 * T * (∫ x in Metric.ball 0 (2 * R), π x)⁻¹ *
            (∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) ∧
        (∫ ω', (N T ω') ^ 2 ∂P_R) =
          2 * T * (∫ x in Metric.ball 0 (2 * R), π x)⁻¹ *
            (∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) ∧
        (∀ᵐ ω' ∂P_R, ∀ t ∈ Icc 0 T,
          u (Y t ω') - u (Y 0 ω') = (1 / 2) * M t ω' - (1 / 2) * (N T ω' - N (T - t) ω')) ∧
        ∫⁻ x in Metric.ball 0 R₀,
          P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x) ≤
          (∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (π x)) *
            P_R {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖}) ∧
  (IsNonExplosiveProcess P (ballExplosionTime X) →
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ x, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (X (s + t) ω) ∂P x = ∫⁻ ω, (∫⁻ ω', f (X t ω') ∂P (X s ω)) ∂P x) ∧
    (∀ T > 0, ∀ x, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → ∀ n : ℕ,
      (P x)[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (((n + 1 : ℕ) : ℝ) * T) |
        ℱ ((n : ℝ) * T).toNNReal] =ᵐ[P x]
        fun ω ↦ (P (X ((n : ℝ) * T) ω)).real (X T ⁻¹' A)) ∧
    (∀ R₀ > 0, ∀ t₀ ≥ 0, ∀ T ≥ t₀, ∀ x, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P x ({ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀} ∩ X T ⁻¹' A) =
        ∫⁻ ω in {ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀},
          P (X (closedBallEntryTime X R₀ ω).toReal ω)
            (X (T - (closedBallEntryTime X R₀ ω).toReal) ⁻¹' A) ∂P x) ∧
    (∀ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)), ContDiff ℝ 2 Φ →
      ∃ (𝒢 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
        TauCeti.Probability.IsFilteredPreBrownianReal 𝒢 W (P x) ∧
        (∀ ω, Continuous (W · ω)) ∧ (∀ ω, W 0 ω = 0) ∧
        ∀ᵐ ω ∂P x, X 0 ω = x ∧ ContinuousOn (fun s ↦ X s ω) (Ici 0) ∧
          ∀ s : ℝ, 0 ≤ s →
            Φ (X s ω) - Φ x - (∫ u in (0 : ℝ)..s, divFormGenerator π a Φ (X u ω)) =
              W (∫ u in (0 : ℝ)..s, 2 * a (X u ω) * ‖eucGrad Φ (X u ω)‖ ^ 2).toNNReal ω))

section LocalDiffusionProjections

variable [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Probability-measure projection for `IsLocalDivFormDiffusion`. -/
theorem IsLocalDivFormDiffusion.isProb (h : IsLocalDivFormDiffusion π a ℱ P X)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (P x) := h.1 x

/-- Kernel measurability of `x ↦ P x A`. -/
theorem IsLocalDivFormDiffusion.measurable_prob (h : IsLocalDivFormDiffusion π a ℱ P X)
    {A : Set Ω} (hA : MeasurableSet A) : Measurable (fun x ↦ P x A) := h.2.1 hA

/-- Measurability of `X t`. -/
theorem IsLocalDivFormDiffusion.measurable_X (h : IsLocalDivFormDiffusion π a ℱ P X)
    (t : ℝ) : Measurable (X t) := h.2.2.1 t

/-- Adaptedness of `X t` to `ℱ t`. -/
theorem IsLocalDivFormDiffusion.adapted_X (h : IsLocalDivFormDiffusion π a ℱ P X)
    (t : ℝ≥0) : Measurable[ℱ t] (X t) := h.2.2.2.1 t

/-- Measurability of `ballExitTime X R` for $R > 0$. -/
theorem IsLocalDivFormDiffusion.measurable_exit (h : IsLocalDivFormDiffusion π a ℱ P X)
    {R : ℝ} (hR : 0 < R) : Measurable (ballExitTime X R) := h.2.2.2.2.1 R hR

/-- Measurability of `ballExplosionTime X`. -/
theorem IsLocalDivFormDiffusion.measurable_explosion (h : IsLocalDivFormDiffusion π a ℱ P X) :
    Measurable (ballExplosionTime X) := by
  have heq : ballExplosionTime X = fun ω ↦ ⨆ n : ℕ, ballExitTime X ((n + 1 : ℕ) : ℝ) ω := by
    ext ω; rw [ballExplosionTime_def]
    refine le_antisymm ?_ (iSup_le fun n ↦ le_iSup (fun k : ℕ ↦ ballExitTime X (k : ℝ) ω) (n + 1))
    refine iSup_le fun n ↦ ?_
    exact (ballExitTime_mono X (Nat.cast_le.mpr (Nat.le_succ n)) ω).trans
      (le_iSup (fun k : ℕ ↦ ballExitTime X ((k + 1 : ℕ) : ℝ) ω) n)
  rw [heq]
  exact Measurable.iSup fun n ↦ h.measurable_exit (by positivity)

/-- Measurability of `closedBallEntryTime X R` for $R > 0$. -/
theorem IsLocalDivFormDiffusion.measurable_entry (h : IsLocalDivFormDiffusion π a ℱ P X)
    {R : ℝ} (hR : 0 < R) : Measurable (closedBallEntryTime X R) := h.2.2.2.2.2.1 R hR

/-- Almost-sure initial condition $X_0 = x$ under $P_x$. -/
theorem IsLocalDivFormDiffusion.init_ae (h : IsLocalDivFormDiffusion π a ℱ P X)
    (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P x, X 0 ω = x := h.2.2.2.2.2.2.1 x

/-- Almost-sure positivity $0 < \zeta$ under $P_x$. -/
theorem IsLocalDivFormDiffusion.pos_explosion_ae (h : IsLocalDivFormDiffusion π a ℱ P X)
    (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P x, 0 < ballExplosionTime X ω :=
  h.2.2.2.2.2.2.2.1 x

/-- Pre-explosion sample-path continuity on $[0, T]$ when $T < \zeta$. -/
theorem IsLocalDivFormDiffusion.continuousOn_preExplosion (h : IsLocalDivFormDiffusion π a ℱ P X)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P x, ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < ballExplosionTime X ω →
      ContinuousOn (fun s ↦ X s ω) (Icc 0 T) := h.2.2.2.2.2.2.2.2.1 x

/-- Post-explosion cemetery clamping $X_t = 0$ for $t \ge \zeta$. -/
theorem IsLocalDivFormDiffusion.cemetery_zero (h : IsLocalDivFormDiffusion π a ℱ P X)
    (ω : Ω) {t : ℝ} (ht : ballExplosionTime X ω ≤ ENNReal.ofReal t) : X t ω = 0 :=
  h.2.2.2.2.2.2.2.2.2.1 ω t ht

/-- Localized space-time $C^{1, 2}$ Dynkin formula on $\{R_0 < \|y\| < R\}$. -/
theorem IsLocalDivFormDiffusion.stopped_dynkin (h : IsLocalDivFormDiffusion π a ℱ P X)
    {T R R₀ : ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hR₀ : R₀ < ‖x‖) (hR : ‖x‖ < R) (hF : IsC12SpaceTimeOn T F) :
    let τ : Ω → ℝ := fun ω ↦
      (min (min (ENNReal.ofReal T) (ballExitTime X R ω)) (closedBallEntryTime X R₀ ω)).toReal
    Integrable (fun ω ↦ F (τ ω) (X (τ ω) ω)) (P x) ∧
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..τ ω,
      (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) (P x) ∧
    (∀ᵐ ω ∂P x, IntervalIntegrable (fun s ↦
      deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω)) volume 0 (τ ω)) ∧
    ∫ ω, F (τ ω) (X (τ ω) ω) ∂P x =
      F 0 x + ∫ ω, (∫ s in (0 : ℝ)..τ ω,
        (deriv (fun u ↦ F u (X s ω)) s + divFormGenerator π a (F s) (X s ω))) ∂P x :=
  h.2.2.2.2.2.2.2.2.2.2.1 T R R₀ F x hT hR₀ hR hF

/-- Pre-explosion Markov shift identity for `ballExplosionTime X`. -/
theorem IsLocalDivFormDiffusion.preExplosion_markov_explosionTime
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (x : EuclideanSpace ℝ (Fin d)) {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) :
    P x {ω | ENNReal.ofReal ε < ballExplosionTime X ω ∧
      ballExplosionTime X ω ≤ ENNReal.ofReal T} =
    ∫⁻ ω in {ω | ENNReal.ofReal ε < ballExplosionTime X ω},
      P (X ε ω) {ω' | ballExplosionTime X ω' ≤ ENNReal.ofReal (T - ε)} ∂P x :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 x ε T hε hεT

/-- Reversible conormal ball reflection Lyons–Zheng decomposition on $B_{2R}(0)$. -/
theorem IsLocalDivFormDiffusion.reflected_lyons_zheng
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    {R₀ R T : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 < T) (hu : ContDiff ℝ 2 u)
    (hu1 : ∀ x ∈ Metric.ball 0 R₀, u x = 1) (hu0 : ∀ x, R ≤ ‖x‖ → u x = 0) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω'),
      let _ : MeasurableSpace Ω' := mΩ'
      ∃ (P_R : Measure Ω') (𝒢_F 𝒢_B : Filtration ℝ≥0 mΩ')
        (Y : ℝ → Ω' → EuclideanSpace ℝ (Fin d)) (M N : ℝ → Ω' → ℝ),
        IsProbabilityMeasure P_R ∧
        (∀ ω', ContinuousOn (fun t ↦ Y t ω') (Icc 0 T) ∧
          ContinuousOn (fun t ↦ M t ω') (Icc 0 T) ∧
          ContinuousOn (fun t ↦ N t ω') (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, Measurable (Y t) ∧ Measurable (M t) ∧ Measurable (N t)) ∧
        (∀ (s : ℕ → ℝ≥0) (hs : Monotone s), (∀ k, (s k : ℝ) ≤ T) →
          Martingale (fun k ω' ↦ M (s k) ω')
            ⟨fun k ↦ 𝒢_F (s k), fun _ _ hij ↦ 𝒢_F.mono (hs hij), fun k ↦ 𝒢_F.le (s k)⟩ P_R ∧
          Martingale (fun k ω' ↦ N (s k) ω')
            ⟨fun k ↦ 𝒢_B (s k), fun _ _ hij ↦ 𝒢_B.mono (hs hij), fun k ↦ 𝒢_B.le (s k)⟩ P_R) ∧
        MemLp (M T) 2 P_R ∧ MemLp (N T) 2 P_R ∧
        (∫ ω', (M T ω') ^ 2 ∂P_R) =
          2 * T * (∫ x in Metric.ball 0 (2 * R), π x)⁻¹ *
            (∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) ∧
        (∫ ω', (N T ω') ^ 2 ∂P_R) =
          2 * T * (∫ x in Metric.ball 0 (2 * R), π x)⁻¹ *
            (∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) ∧
        (∀ᵐ ω' ∂P_R, ∀ t ∈ Icc 0 T,
          u (Y t ω') - u (Y 0 ω') = (1 / 2) * M t ω' - (1 / 2) * (N T ω' - N (T - t) ω')) ∧
        ∫⁻ x in Metric.ball 0 R₀,
          P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x) ≤
          (∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (π x)) *
            P_R {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖} :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 R₀ R T u hR₀ hR hT hu hu1 hu0

/-- Non-explosive Markov, conditional Markov, strong Markov, and 1D DDS bundle. -/
theorem IsLocalDivFormDiffusion.nonExplosive_properties
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X)) :
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ x, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (X (s + t) ω) ∂P x = ∫⁻ ω, (∫⁻ ω', f (X t ω') ∂P (X s ω)) ∂P x) ∧
    (∀ T > 0, ∀ x, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → ∀ n : ℕ,
      (P x)[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (((n + 1 : ℕ) : ℝ) * T) |
        ℱ ((n : ℝ) * T).toNNReal] =ᵐ[P x]
        fun ω ↦ (P (X ((n : ℝ) * T) ω)).real (X T ⁻¹' A)) ∧
    (∀ R₀ > 0, ∀ t₀ ≥ 0, ∀ T ≥ t₀, ∀ x, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P x ({ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀} ∩ X T ⁻¹' A) =
        ∫⁻ ω in {ω | closedBallEntryTime X R₀ ω ≤ ENNReal.ofReal t₀},
          P (X (closedBallEntryTime X R₀ ω).toReal ω)
            (X (T - (closedBallEntryTime X R₀ ω).toReal) ⁻¹' A) ∂P x) ∧
    (∀ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)), ContDiff ℝ 2 Φ →
      ∃ (𝒢 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
        TauCeti.Probability.IsFilteredPreBrownianReal 𝒢 W (P x) ∧
        (∀ ω, Continuous (W · ω)) ∧ (∀ ω, W 0 ω = 0) ∧
        ∀ᵐ ω ∂P x, X 0 ω = x ∧ ContinuousOn (fun s ↦ X s ω) (Ici 0) ∧
          ∀ s : ℝ, 0 ≤ s →
            Φ (X s ω) - Φ x - (∫ u in (0 : ℝ)..s, divFormGenerator π a Φ (X u ω)) =
              W (∫ u in (0 : ℝ)..s, 2 * a (X u ω) * ‖eucGrad Φ (X u ω)‖ ^ 2).toNNReal ω) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2 hnonexp

/-- **Pre-explosion sphere-exit characterization**: starting from $\|x\| < R$, $P_x$-a.s.
1. whenever $\zeta_R(\omega) < \infty$, we have $0 < \zeta_R(\omega) < \zeta(\omega)$ and
   $\|X_{\zeta_R(\omega)}(\omega)\| = R$;
2. for every $s \ge 0$ with $\mathrm{ofReal}\,s < \zeta_R(\omega)$, we have
   $\|X_s(\omega)\| < R$. -/
theorem IsLocalDivFormDiffusion.exit_lt_explosion_and_mem_sphere
    (h : IsLocalDivFormDiffusion π a ℱ P X) {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hxR : ‖x‖ < R) :
    ∀ᵐ ω ∂P x,
      (ballExitTime X R ω < ∞ →
        0 < ballExitTime X R ω ∧
        ballExitTime X R ω < ballExplosionTime X ω ∧
        ‖X (ballExitTime X R ω).toReal ω‖ = R) ∧
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < ballExitTime X R ω → ‖X s ω‖ < R) := by
  have hR_pos : 0 < R := (norm_nonneg x).trans_lt hxR
  filter_upwards [h.init_ae x, h.continuousOn_preExplosion x] with ω hX0 hcont
  refine ⟨fun hfin ↦ ?_, fun s hs hslt ↦ ?_⟩
  · obtain ⟨t₁, ht₁_pos, ht₁_ge, ht₁_lt⟩ :
        ∃ t₁ : ℝ, 0 < t₁ ∧ R ≤ ‖X t₁ ω‖ ∧ ENNReal.ofReal t₁ < ballExplosionTime X ω := by
      have hex : ∃ t₁ : ℝ, 0 < t₁ ∧ R ≤ ‖X t₁ ω‖ := by
        by_contra! hnone
        have htop : ballExitTime X R ω = ∞ := by
          rw [ballExitTime_def, iInf_eq_top]
          intro t; rw [iInf_eq_top]; intro ht; rw [iInf_eq_top]; intro hge
          exact False.elim ((hnone t ht).not_ge hge)
        exact hfin.ne htop
      obtain ⟨t₁, ht₁_pos, ht₁_ge⟩ := hex
      refine ⟨t₁, ht₁_pos, ht₁_ge, ?_⟩
      by_contra hge_exp
      have hzero := h.cemetery_zero ω (not_lt.mp hge_exp)
      rw [hzero, norm_zero] at ht₁_ge
      linarith
    have hc_on : ContinuousOn (fun u ↦ ‖X u ω‖) (Icc 0 t₁) :=
      continuous_norm.comp_continuousOn (hcont t₁ ht₁_pos.le ht₁_lt)
    let S : Set ℝ := {u ∈ Icc 0 t₁ | R ≤ ‖X u ω‖}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁_pos.le, le_rfl⟩, ht₁_ge⟩
    have hS_closed : IsClosed S :=
      hc_on.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun u hu ↦ hu.1.1⟩
    set τ₀ : ℝ := sInf S
    have hτ₀_mem : τ₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ₀_pos : 0 < τ₀ := by
      rcases eq_or_lt_of_le hτ₀_mem.1.1 with h0 | hpos
      · exfalso; have := hτ₀_mem.2; rw [← h0, hX0] at this; linarith
      · exact hpos
    have hexit_eq : ballExitTime X R ω = ENNReal.ofReal τ₀ := by
      refine le_antisymm ?_ ?_
      · exact iInf_le_of_le τ₀ (iInf_le_of_le hτ₀_pos (iInf_le_of_le hτ₀_mem.2 le_rfl))
      · refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hge ↦ ?_
        by_cases htt₁ : t ≤ t₁
        · exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨⟨ht.le, htt₁⟩, hge⟩)
        · exact ENNReal.ofReal_le_ofReal (hτ₀_mem.1.2.trans (not_le.mp htt₁).le)
    have hlt_before : ∀ u ∈ Ico 0 τ₀, ‖X u ω‖ < R := fun u hu ↦ by
      by_contra hge
      exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hτ₀_mem.1.2⟩, not_lt.mp hge⟩)
    have hnorm_eq : ‖X τ₀ ω‖ = R := by
      refine le_antisymm ?_ hτ₀_mem.2
      have hlim : Tendsto (fun u ↦ ‖X u ω‖) (𝓝[Icc 0 t₁ ∩ Iio τ₀] τ₀) (𝓝 ‖X τ₀ ω‖) :=
        (hc_on τ₀ hτ₀_mem.1).mono inter_subset_left
      have hne_nhds : (𝓝[Icc 0 t₁ ∩ Iio τ₀] τ₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
        intro ε hε
        set δ : ℝ := min (τ₀ / 2) (ε / 2)
        have hδ : 0 < δ := lt_min (half_pos hτ₀_pos) (half_pos hε)
        have hδ_le : δ ≤ τ₀ / 2 := min_le_left _ _
        have hτ_le : τ₀ ≤ t₁ := hτ₀_mem.1.2
        refine ⟨τ₀ - δ, ⟨⟨by linarith, by linarith⟩, show τ₀ - δ < τ₀ by linarith⟩, ?_⟩
        rw [Real.dist_eq, show τ₀ - (τ₀ - δ) = δ by ring, abs_of_pos hδ]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hlt_before u ⟨hu.1.1, hu.2⟩).le
    rw [hexit_eq, ENNReal.toReal_ofReal hτ₀_pos.le]
    exact ⟨ENNReal.ofReal_pos.mpr hτ₀_pos,
      (ENNReal.ofReal_le_ofReal hτ₀_mem.1.2).trans_lt ht₁_lt, hnorm_eq⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rwa [hX0]
    · by_contra hge
      exact hslt.not_ge
        (iInf_le_of_le s (iInf_le_of_le hs_pos (iInf_le_of_le (not_lt.mp hge) le_rfl)))

/-- Under non-explosion, `diffusionTransitionKernel` forms a continuous-time Markov transition
semigroup (`ProbabilityTheory.IsMarkovSemigroup`). -/
theorem IsLocalDivFormDiffusion.isMarkovSemigroup_diffusionTransitionKernel
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X)) :
    IsMarkovSemigroup (diffusionTransitionKernel P X h.measurable_prob h.measurable_X) := by
  classical
  let _ := h.isProb
  have hsemi := (h.nonExplosive_properties hnonexp).1
  refine ⟨fun t ht ↦ ?_, ?_, fun s hs t ht ↦ ?_⟩
  · constructor; intro x
    rw [diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X ht]
    exact ⟨by rw [Measure.map_apply (h.measurable_X t) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  · ext x A hA
    rw [diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X le_rfl,
      Measure.map_apply (h.measurable_X 0) hA, Kernel.id_apply, Measure.dirac_apply' x hA]
    have hae : (X 0 ⁻¹' A : Set Ω) =ᵐ[P x] (if x ∈ A then univ else ∅) := by
      filter_upwards [h.init_ae x] with ω hω
      by_cases hx : x ∈ A <;> simp [hx, hω]
    rw [measure_congr hae]
    by_cases hx : x ∈ A <;> simp [hx]
  · ext x A hA
    have hst : 0 ≤ s + t := add_nonneg hs ht
    have : IsMarkovKernel (diffusionTransitionKernel P X h.measurable_prob h.measurable_X t) := by
      constructor; intro y
      rw [diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X ht]
      exact ⟨by rw [Measure.map_apply (h.measurable_X t) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have hmeas_kt :=
      (diffusionTransitionKernel P X h.measurable_prob h.measurable_X t).measurable_coe hA
    rw [diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X hst,
      Kernel.comp_apply' _ _ _ hA,
      diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X hs,
      lintegral_map hmeas_kt (h.measurable_X s),
      Measure.map_apply (h.measurable_X (s + t)) hA]
    have h1 := hsemi s hs t ht x (A.indicator 1) (measurable_const.indicator hA)
    have hlhs : ∫⁻ ω, A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X (s + t) ω) ∂P x =
        P x (X (s + t) ⁻¹' A) := by
      have hind : (fun ω ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X (s + t) ω)) =
          (X (s + t) ⁻¹' A).indicator 1 := by ext ω; by_cases hω : X (s + t) ω ∈ A <;> simp [hω]
      rw [hind, lintegral_indicator_one (hA.preimage (h.measurable_X (s + t)))]
    rw [← hlhs, h1]
    refine lintegral_congr fun ω ↦ ?_
    rw [diffusionTransitionKernel_of_nonneg h.measurable_prob h.measurable_X ht,
      Measure.map_apply (h.measurable_X t) hA]
    have hind : (fun ω' ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X t ω')) =
        (X t ⁻¹' A).indicator 1 := by ext ω'; by_cases hω : X t ω' ∈ A <;> simp [hω]
    rw [hind, lintegral_indicator_one (hA.preimage (h.measurable_X t))]

end LocalDiffusionProjections

/-- **Minimal pre-explosion transition density** $p : (0, \infty) \times \mathbb{R}^d \times
\mathbb{R}^d \to (0, \infty)$ of a possibly explosive diffusion $(P, X)$, jointly continuous on
$(0, \infty) \times \mathbb{R}^d \times \mathbb{R}^d$, strictly positive, representing the
sub-probability law of $X_t$ on $\{t < \zeta\}$, and satisfying Chapman–Kolmogorov and
$\pi$-detailed balance. -/
def HasPreExplosionTransitionDensity [MeasurableSpace Ω]
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ tdens q.1 q.2.1 q.2.2)
    (Ioi (0 : ℝ) ×ˢ univ) ∧
  (∀ t > 0, ∀ x y, 0 < tdens t x y) ∧
  (∀ t > 0, ∀ x, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
    ∫⁻ ω in {ω | ENNReal.ofReal t < ballExplosionTime X ω}, f (X t ω) ∂P x =
      ∫⁻ y, f y * ENNReal.ofReal (tdens t x y) ∂volume) ∧
  (∀ s > 0, ∀ t > 0, ∀ x y,
    ENNReal.ofReal (tdens (s + t) x y) =
      ∫⁻ w, ENNReal.ofReal (tdens s x w) * ENNReal.ofReal (tdens t w y) ∂volume) ∧
  (∀ t > 0, ∀ x y, tdens t x y * π x = tdens t y x * π y)

/-- **Reversible positive transition density** of a non-explosive diffusion $(P, X)$ with respect
to target weight $\pi$. -/
def HasReversibleTransitionDensity [MeasurableSpace Ω]
    (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ tdens q.1 q.2.1 q.2.2)
    (Ioi (0 : ℝ) ×ˢ univ) ∧
  (∀ t > 0, ∀ x y, 0 < tdens t x y) ∧
  (∀ t > 0, ∀ x, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (X t ω) ∂P x =
      ∫⁻ y, f y * ENNReal.ofReal (tdens t x y) ∂volume) ∧
  (∀ s > 0, ∀ t > 0, ∀ x y,
    ENNReal.ofReal (tdens (s + t) x y) =
      ∫⁻ w, ENNReal.ofReal (tdens s x w) * ENNReal.ofReal (tdens t w y) ∂volume) ∧
  (∀ t > 0, ∀ x y, tdens t x y * π x = tdens t y x * π y)

/-- Fixed-time joint spatial continuity of `tdens t` from `HasReversibleTransitionDensity`. -/
theorem HasReversibleTransitionDensity.continuous_at_time [MeasurableSpace Ω]
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : HasReversibleTransitionDensity π P X tdens) {t : ℝ} (ht : 0 < t) :
    Continuous (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tdens t xy.1 xy.2) := by
  rw [continuous_iff_continuousAt]
  intro xy
  have hmem : (t, xy) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) := ⟨ht, trivial⟩
  exact (hd.1.continuousAt (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) hmem)).comp
    (continuousAt_const.prodMk continuousAt_id)

/-- Upgrading `HasPreExplosionTransitionDensity` to `HasReversibleTransitionDensity` under
non-explosion `IsNonExplosiveProcess P (ballExplosionTime X)`. -/
theorem HasPreExplosionTransitionDensity.toHasReversibleTransitionDensity [MeasurableSpace Ω]
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hpre : HasPreExplosionTransitionDensity π P X tdens)
    (hnonexp : IsNonExplosiveProcess P (ballExplosionTime X)) :
    HasReversibleTransitionDensity π P X tdens := by
  refine ⟨hpre.1, hpre.2.1, fun t ht x f hf ↦ ?_, hpre.2.2.2.1, hpre.2.2.2.2⟩
  rw [← hpre.2.2.1 t ht x f hf]
  have hae : ({ω : Ω | ENNReal.ofReal t < ballExplosionTime X ω} : Set Ω) =ᵐ[P x] univ := by
    filter_upwards [hnonexp x] with ω hω
    simp [hω]
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ]

end RealizationInterfaces

end ProbabilityTheory

end

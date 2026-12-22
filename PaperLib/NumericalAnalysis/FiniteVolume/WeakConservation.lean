/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Affine
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Multidimensional Weak Conservation Laws and Polytopal Cell Gauss–Green

Reusable finite-volume foundations on canonical Euclidean coordinate spaces `Fin d → ℝ`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multidimensional scalar weak conservation solutions (`IsWeakConservationSolution`)**:
   local integrability of the initial datum `u₀`, state `u`, and flux composition `f ∘ u`,
   together with the distributional weak formulation of $\partial_t u + \nabla \cdot f(u) = 0$ on
   $(0, \infty) \times \mathbb{R}^d$ with initial trace $u_0$, classical-to-weak soundness
   (`isWeakConservationSolution_of_classical`), constant-state solutions, and non-solution
   witnesses (`not_isWeakConservationSolution_const_mismatch`).
2. **Polytopal cell Gauss–Green identity (`HasCellGaussGreen`) and affine parallelepiped witness**:
   abstract cell divergence identity for constant flux vectors against $C^1$ test functions,
   its closed-cell normal cancellation corollary (`HasCellGaussGreen.sum_faceInt_const_eq_zero`),
   and a concrete verification on every nondegenerate $(n + 1)$-dimensional affine parallelepiped
   $p + L([0, 1]^{n + 1})$ via `ContinuousLinearEquiv.integral_divergence_eq_affineFluxBoundary`.
3. **Uniform Cartesian cube mesh**:
   scaling equivalence `uniformCubeEquiv`, cell geometry `uniformCubeCell`, Lebesgue volume,
   a.e. disjointness, local finiteness, neighbor-swap involution `uniformCubeSwap`, and
   face-integral compatibility.

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume.IsWeakConservationSolution`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isWeakConservationSolution_iff`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsWeakConservationSolution.locallyIntegrable_init`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsWeakConservationSolution.locallyIntegrable_state`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsWeakConservationSolution.locallyIntegrable_flux`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsWeakConservationSolution.weak_eq`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isWeakConservationSolution_const`,
  `PaperLib.NumericalAnalysis.FiniteVolume.not_isWeakConservationSolution_const_mismatch`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isWeakConservationSolution_of_classical`,
  `PaperLib.NumericalAnalysis.FiniteVolume.HasCellGaussGreen`,
  `PaperLib.NumericalAnalysis.FiniteVolume.hasCellGaussGreen_iff`,
  `PaperLib.NumericalAnalysis.FiniteVolume.HasCellGaussGreen.sum_faceInt_const_eq_zero`,
  `PaperLib.NumericalAnalysis.FiniteVolume.parallelepipedFaceInt`,
  `PaperLib.NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_linear`,
  `PaperLib.NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal`,
  `PaperLib.NumericalAnalysis.FiniteVolume.hasCellGaussGreen_affineParallelepiped`,
  `PaperLib.NumericalAnalysis.FiniteVolume.not_hasCellGaussGreen_unitCube_zeroFaceInt`,
  `PaperLib.NumericalAnalysis.FiniteVolume.uniformCubeEquiv`,
  `PaperLib.NumericalAnalysis.FiniteVolume.uniformCubeOrigin`,
  `PaperLib.NumericalAnalysis.FiniteVolume.uniformCubeCell`,
  `PaperLib.NumericalAnalysis.FiniteVolume.uniformCubeSwap`.

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society (2010), `doi:10.1090/gsm/019`.
- C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 3rd ed., Springer
  (2010), `doi:10.1007/978-3-642-04048-1`.
- P. D. Lax and B. Wendroff, *Systems of conservation laws*, Comm. Pure Appl. Math. **13** (1960),
  217–237, `doi:10.1002/cpa.3160130205`.
- R. Eymard, T. Gallouët, and R. Herbin, *Finite volume methods*, in *Handbook of Numerical
  Analysis*, Vol. VII, Elsevier (2000), 713–1018, `doi:10.1016/s1570-8659(00)07005-8`.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press
  (2002), `doi:10.1017/cbo9780511791253`.
- C. Shi and C.-W. Shu, *On local conservation of numerical methods for conservation laws*,
  Computers & Fluids **169** (2018), 3–9, `doi:10.1016/j.compfluid.2017.06.018`.
-/

public section

open MeasureTheory Set Filter Topology

namespace PaperLib.NumericalAnalysis.FiniteVolume

/-! ### 1. Multidimensional Scalar Conservation Law Weak Solutions -/

section WeakConservationLaw

variable {d : ℕ}

/-- A function `u : ℝ → (Fin d → ℝ) → ℝ` is a weak solution of the multidimensional scalar
conservation law $\partial_t u + \nabla_x \cdot f(u) = 0$ on $(0, \infty) \times \mathbb{R}^d$
with initial datum `u₀ : (Fin d → ℝ) → ℝ` if `u₀` is locally integrable on $\mathbb{R}^d$,
`u` and `f ∘ u` are locally integrable on $[0, \infty) \times \mathbb{R}^d$ (with respect to
`(volume.restrict (Set.Ioi 0)).prod volume`), and for every compactly supported $C^1$ space-time
test function $\varphi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$,
$$\int_{\mathbb{R}^d} u_0(x)\,\varphi(0, x)\,dx +
  \int_0^\infty \int_{\mathbb{R}^d} \bigl(u(t, x)\,\partial_t \varphi(t, x)
  + \sum_{i = 1}^d f_i(u(t, x))\,\partial_{x_i}\varphi(t, x)\bigr)\,dx\,dt = 0.$$ -/
def IsWeakConservationSolution (f : ℝ → (Fin d → ℝ)) (u₀ : (Fin d → ℝ) → ℝ)
    (u : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  LocallyIntegrable u₀ volume ∧
  LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  ∀ φ : ℝ → (Fin d → ℝ) → ℝ,
    ContDiff ℝ 1 (Function.uncurry φ) →
    HasCompactSupport (Function.uncurry φ) →
    (∫ x : Fin d → ℝ, u₀ x * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) = 0

/-- Definitional unfolding of `IsWeakConservationSolution`. -/
@[grind =]
theorem isWeakConservationSolution_iff {f : ℝ → (Fin d → ℝ)} {u₀ : (Fin d → ℝ) → ℝ}
    {u : ℝ → (Fin d → ℝ) → ℝ} :
    IsWeakConservationSolution f u₀ u ↔
      LocallyIntegrable u₀ volume ∧
      LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      ∀ φ : ℝ → (Fin d → ℝ) → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : Fin d → ℝ, u₀ x * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            (u t x * deriv (fun s ↦ φ s x) t +
              ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) = 0 :=
  Iff.rfl

/-- Local integrability of the initial datum `u₀` for a weak conservation solution. -/
theorem IsWeakConservationSolution.locallyIntegrable_init {f : ℝ → (Fin d → ℝ)}
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (h : IsWeakConservationSolution f u₀ u) :
    LocallyIntegrable u₀ volume :=
  h.1

/-- Local integrability of the state `u` on `[0, ∞) × ℝ^d` for a weak conservation solution. -/
theorem IsWeakConservationSolution.locallyIntegrable_state {f : ℝ → (Fin d → ℝ)}
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (h : IsWeakConservationSolution f u₀ u) :
    LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  h.2.1

/-- Local integrability of the flux composition `f ∘ u` on `[0, ∞) × ℝ^d` for a weak
conservation solution. -/
theorem IsWeakConservationSolution.locallyIntegrable_flux {f : ℝ → (Fin d → ℝ)}
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (h : IsWeakConservationSolution f u₀ u) :
    LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  h.2.2.1

/-- Distributional weak conservation identity against any compactly supported $C^1$ test
function `φ`. -/
theorem IsWeakConservationSolution.weak_eq {f : ℝ → (Fin d → ℝ)}
    {u₀ : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    (h : IsWeakConservationSolution f u₀ u) {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hsupp : HasCompactSupport (Function.uncurry φ)) :
    (∫ x : Fin d → ℝ, u₀ x * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) = 0 :=
  h.2.2.2 φ hφ hsupp

/-- Every fixed-time spatial slice `φ t` of a $C^1$ space-time test function `φ` is $C^1$. -/
theorem testFun_slice_contDiff {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) : ContDiff ℝ 1 (φ t) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

/-- Every fixed-time spatial slice `φ t` of a compactly supported test function `φ` has compact
support. -/
theorem testFun_slice_hasCompactSupport {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hsupp : HasCompactSupport (Function.uncurry φ)) (t : ℝ) : HasCompactSupport (φ t) := by
  refine HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun x hx ↦ ?_
  exact ⟨(t, x), subset_tsupport (Function.uncurry φ) hx, rfl⟩

/-- Every fixed-space temporal slice `s ↦ φ s x` of a $C^1$ space-time test function `φ` is
$C^1$. -/
theorem testFun_timeSlice_contDiff {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x : Fin d → ℝ) : ContDiff ℝ 1 (fun s ↦ φ s x) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

/-- Every fixed-space temporal slice `s ↦ φ s x` of a compactly supported test function `φ` has
compact support. -/
theorem testFun_timeSlice_hasCompactSupport {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hsupp : HasCompactSupport (Function.uncurry φ)) (x : Fin d → ℝ) :
    HasCompactSupport (fun s ↦ φ s x) := by
  refine HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun t ht ↦ ?_
  exact ⟨(t, x), subset_tsupport (Function.uncurry φ) ht, rfl⟩

/-- The temporal partial derivative of a $C^1$ space-time test function `φ` agrees with its joint
Fréchet derivative in direction `(1, 0)`. -/
theorem testFun_deriv_time_eq {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s ↦ φ s x) t = fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Fin d → ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h2 := ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t h1
  exact h2.deriv

/-- The `i`-th spatial partial derivative of a $C^1$ space-time test function `φ` agrees with its
joint Fréchet derivative in direction `(0, Pi.single i 1)`. -/
theorem testFun_fderiv_space_eq {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (φ t) x (Pi.single i 1) =
      fderiv ℝ (Function.uncurry φ) (t, x) (0, Pi.single i 1) := by
  have h1 : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
      ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ Function.uncurry φ (t, y))
      ((fderiv ℝ (Function.uncurry φ) (t, x)).comp
        ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) x :=
    ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp x h1
  have hf : fderiv ℝ (φ t) x = (fderiv ℝ (Function.uncurry φ) (t, x)).comp
      ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) := h2.fderiv
  simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hf

/-- Spatial Lipschitz bound for a $C^1$ space-time test function `φ` whose joint Fréchet derivative
norm is uniformly bounded by `M_grad`. -/
theorem testFun_lip_x {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {M_grad : ℝ} (hM_grad : 0 ≤ M_grad)
    (hφ_grad_bd : ∀ t x, ‖fderiv ℝ (Function.uncurry φ) (t, x)‖ ≤ M_grad) :
    ∀ t x y, |φ t x - φ t y| ≤ M_grad * ‖x - y‖ := fun t x y ↦ by
  have hdiff : ∀ z : Fin d → ℝ, HasFDerivAt (φ t)
      ((fderiv ℝ (Function.uncurry φ) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) z := fun z ↦
    ((hφ.differentiable one_ne_zero (t, z)).hasFDerivAt).comp z
      ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have hbd : ∀ z : Fin d → ℝ, ‖fderiv ℝ (φ t) z‖ ≤ M_grad := fun z ↦ by
    rw [(hdiff z).fderiv]
    calc ‖(fderiv ℝ (Function.uncurry φ) (t, z)).comp
            (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))‖
        ≤ ‖fderiv ℝ (Function.uncurry φ) (t, z)‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_grad * 1 := mul_le_mul (hφ_grad_bd t z)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def])
          (norm_nonneg _) hM_grad
      _ = M_grad := mul_one _
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hdiff z).differentiableAt) (fun z _ ↦ hbd z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)

/-- Joint continuity of the temporal partial derivative of a $C^1$ space-time test function `φ`. -/
theorem testFun_continuous_deriv_time {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ φ s p.2) p.1) := by
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ φ s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := funext fun p ↦
    testFun_deriv_time_eq hφ p.1 p.2
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Joint continuity of the `i`-th spatial partial derivative of a $C^1$ space-time test function
`φ`. -/
theorem testFun_continuous_fderiv_space {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (i : Fin d) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) := by
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) =
      fun p ↦ fderiv ℝ (Function.uncurry φ) p (0, Pi.single i 1) := funext fun p ↦
    testFun_fderiv_space_eq hφ p.1 p.2 i
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Compact support of the temporal partial derivative of a compactly supported $C^1$ test
function `φ`. -/
theorem testFun_hasCompactSupport_deriv_time {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hsupp : HasCompactSupport (Function.uncurry φ)) :
    HasCompactSupport (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ φ s p.2) p.1) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_
  by_contra hnot
  have h0 : deriv (fun s ↦ φ s p.2) p.1 = 0 := by
    rw [testFun_deriv_time_eq hφ p.1 p.2, fderiv_of_notMem_tsupport ℝ hnot]; simp
  exact hp h0

/-- Compact support of the `i`-th spatial partial derivative of a compactly supported $C^1$ test
function `φ`. -/
theorem testFun_hasCompactSupport_fderiv_space {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hsupp : HasCompactSupport (Function.uncurry φ)) (i : Fin d) :
    HasCompactSupport (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (φ p.1) p.2 (Pi.single i 1)) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_
  by_contra hnot
  have h0 : fderiv ℝ (φ p.1) p.2 (Pi.single i 1) = 0 := by
    rw [testFun_fderiv_space_eq hφ p.1 p.2 i, fderiv_of_notMem_tsupport ℝ hnot]; simp
  exact hp h0

/-- Compact support of `x ↦ deriv (fun s ↦ φ s x) t` for fixed `t`. -/
theorem testFun_hasCompactSupport_slice_deriv_time {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hsupp : HasCompactSupport (Function.uncurry φ)) (t : ℝ) :
    HasCompactSupport (fun x : Fin d → ℝ ↦ deriv (fun s ↦ φ s x) t) := by
  refine HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_snd) fun x hx ↦ ?_
  by_contra hnot
  have hnt : (t, x) ∉ tsupport (Function.uncurry φ) := fun hm ↦ hnot ⟨(t, x), hm, rfl⟩
  have h0 : deriv (fun s ↦ φ s x) t = 0 := by
    rw [testFun_deriv_time_eq hφ t x, fderiv_of_notMem_tsupport ℝ hnt]; simp
  exact hx h0

private lemma integral_fderiv_single_eq_zero {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (i : Fin d) :
    ∫ x : Fin d → ℝ, fderiv ℝ ψ x (Pi.single i 1) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x j ↦ if j = i then ψ x else 0
    have hF : ContDiff ℝ 1 F := by
      rw [contDiff_pi]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [F] using hψ
      · simpa [F, hj] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin (n + 1) → ℝ ↦ (0 : ℝ))
    have hFsupp : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
      by_contra hnot
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (funext fun j ↦ by by_cases hj : j = i <;> simp [F, hj, hψ0])
    have hdiv := (MeasureTheory.integral_divergence_eq_zero (f := F) hF hFsupp).2
    have hpt : ∀ x : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ F x (Pi.single j 1) j) = fderiv ℝ ψ x (Pi.single i 1) := by
      intro x
      have hFj : ∀ j : Fin (n + 1),
          fderiv ℝ F x (Pi.single j 1) j = if j = i then fderiv ℝ ψ x (Pi.single i 1) else 0 := by
        intro j
        have hcomp : HasFDerivAt (fun y ↦ F y j)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).comp
              (fderiv ℝ F x)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).hasFDerivAt.comp x
            (hF.differentiable one_ne_zero x).hasFDerivAt
        have h1 : fderiv ℝ (fun y ↦ F y j) x (Pi.single j 1) = fderiv ℝ F x (Pi.single j 1) j := by
          rw [hcomp.fderiv]; rfl
        rw [← h1]
        by_cases hj : j = i
        · subst hj; simp [F]
        · simp [F, hj]
      simp [hFj]
    simpa [hpt] using hdiv

/-- Every constant state `u(t, x) = c` is a weak solution of the multidimensional scalar
conservation law for any flux `f : ℝ → (Fin d → ℝ)`. -/
theorem isWeakConservationSolution_const (f : ℝ → (Fin d → ℝ)) (c : ℝ) :
    IsWeakConservationSolution f (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨locallyIntegrable_const c, locallyIntegrable_const c, locallyIntegrable_const (f c),
    fun φ hφ hsupp ↦ ?_⟩
  have hspatial_zero : ∀ t : ℝ,
      ∫ x : Fin d → ℝ, (∑ i : Fin d, f c i * fderiv ℝ (φ t) x (Pi.single i 1)) = 0 := by
    intro t
    have hψ := testFun_slice_contDiff hφ t
    have hψs := testFun_slice_hasCompactSupport hsupp t
    have hint : ∀ i : Fin d, Integrable (fun x ↦ f c i * fderiv ℝ (φ t) x (Pi.single i 1)) :=
      fun i ↦ (continuous_const.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
          by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_fderiv_single_eq_zero hψ hψs i, mul_zero]
  have hstep1 :
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (c * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f c i * fderiv ℝ (φ t) x (Pi.single i 1)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, c * deriv (fun s ↦ φ s x) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h1 : Integrable (fun x : Fin d → ℝ ↦ c * deriv (fun s ↦ φ s x) t) :=
      (continuous_const.mul ((testFun_continuous_deriv_time hφ).comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        ((testFun_hasCompactSupport_slice_deriv_time hφ hsupp t).mul_left)
    have h2 : Integrable (fun x : Fin d → ℝ ↦
        ∑ i : Fin d, f c i * fderiv ℝ (φ t) x (Pi.single i 1)) := by
      have hψ := testFun_slice_contDiff hφ t
      have hψs := testFun_slice_hasCompactSupport hsupp t
      refine MeasureTheory.integrable_finsetSum _ fun i _ ↦
        (continuous_const.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
            by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    rw [integral_add h1 h2, hspatial_zero t, add_zero]
  rw [hstep1]
  have hprod_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ c * deriv (fun s ↦ φ s p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((continuous_const.mul (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
      ((testFun_hasCompactSupport_deriv_time hφ hsupp).mul_left)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap hprod_int]
  have hftc : ∀ x : Fin d → ℝ,
      ∫ t in Set.Ioi (0 : ℝ), c * deriv (fun s ↦ φ s x) t = -(c * φ 0 x) := by
    intro x
    have hφx := testFun_timeSlice_contDiff hφ x
    have hφxs := testFun_timeSlice_hasCompactSupport hsupp x
    have hint_t : IntegrableOn (fun t ↦ c * deriv (fun s ↦ φ s x) t) (Set.Ioi 0) :=
      ((continuous_const.mul (hφx.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφxs fun t ht ↦ by
          by_contra hnot; exact ht (by simp [deriv_of_notMem_tsupport hnot]))).integrableOn
    have htop : Tendsto (fun t ↦ c * φ t x) atTop (𝓝 0) := by
      obtain ⟨T, hTpos, hT⟩ := hφxs.isBounded.exists_pos_norm_lt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      have hn : t ∉ tsupport (fun s ↦ φ s x) := fun hm ↦ by
        have := hT t hm; rw [Real.norm_eq_abs, abs_of_pos (lt_trans hTpos ht)] at this; linarith
      simp [image_eq_zero_of_notMem_tsupport hn]
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto
      (continuous_const.mul hφx.continuous).continuousWithinAt
      (fun t _ ↦ (hφx.differentiable one_ne_zero t).hasDerivAt.const_mul c) hint_t htop
  simp_rw [hftc, integral_neg, add_neg_cancel]

/-- Non-tautology witness: distinct constant initial and evolutionary states `c₀ ≠ c₁` do not
form a weak conservation solution. -/
theorem not_isWeakConservationSolution_const_mismatch (f : ℝ → (Fin d → ℝ)) {c₀ c₁ : ℝ}
    (hne : c₀ ≠ c₁) :
    ¬ IsWeakConservationSolution f (fun _ ↦ c₀) (fun _ _ ↦ c₁) := by
  intro hweak
  let bx : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let φ : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦ bt t * bx x
  have hφ : ContDiff ℝ 1 (Function.uncurry φ) :=
    ((bt.contDiff : ContDiff ℝ 1 (bt : ℝ → ℝ)).comp contDiff_fst).mul
      ((bx.contDiff : ContDiff ℝ 1 (bx : (Fin d → ℝ) → ℝ)).comp contDiff_snd)
  have hsupp : HasCompactSupport (Function.uncurry φ) :=
    HasCompactSupport.of_support_subset_isCompact (bt.hasCompactSupport.prod bx.hasCompactSupport)
      fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have h0 := hweak.weak_eq hφ hsupp
  have hconst := (isWeakConservationSolution_const f c₁).weak_eq hφ hsupp
  have hbt0 : bt 0 = 1 := bt.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hdiff : (c₀ - c₁) * ∫ x : Fin d → ℝ, bx x = 0 := by
    have h1 : (∫ x : Fin d → ℝ, c₀ * φ 0 x) - (∫ x : Fin d → ℝ, c₁ * φ 0 x) = 0 := by linarith
    have hφ0 : ∀ x, φ 0 x = bx x := fun x ↦ by simp [φ, hbt0]
    simp_rw [hφ0, integral_const_mul] at h1
    linarith
  have hpos : 0 < ∫ x : Fin d → ℝ, bx x := by
    have hbx_int : Integrable (fun x : Fin d → ℝ ↦ bx x) :=
      bx.continuous.integrable_of_hasCompactSupport bx.hasCompactSupport
    have hne0 : ∫ x : Fin d → ℝ, bx x ≠ 0 := by
      intro heq
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ bx.nonneg) hbx_int).mp heq
      have hle : volume (Metric.ball (0 : Fin d → ℝ) 1) ≤ volume {x : Fin d → ℝ | bx x ≠ 0} :=
        measure_mono fun x hx ↦ by
          simp [bx.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      rw [show volume {x : Fin d → ℝ | bx x ≠ 0} = 0 by rw [← ae_iff]; exact hae] at hle
      exact (Metric.measure_ball_pos volume (0 : Fin d → ℝ) zero_lt_one).ne'
        (nonpos_iff_eq_zero.mp hle)
    exact lt_of_le_of_ne (integral_nonneg fun _ ↦ bx.nonneg) hne0.symm
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne'))

/-- Classical-to-weak soundness: every globally $C^1$ solution `u : ℝ → (Fin d → ℝ) → ℝ` of the
multidimensional scalar conservation law $\partial_t u + \sum_i \partial_{x_i}(f_i(u)) = 0$ on
$[0, \infty) \times \mathbb{R}^d$ with $C^1$ flux `f : ℝ → (Fin d → ℝ)` is a weak conservation
solution with initial datum `u 0`. -/
theorem isWeakConservationSolution_of_classical
    {f : ℝ → (Fin d → ℝ)} {u : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hpde : ∀ t ≥ 0, ∀ x : Fin d → ℝ,
      deriv (fun s ↦ u s x) t +
        ∑ i : Fin d, deriv (fun r ↦ f (u t (Function.update x i r)) i) (x i) = 0) :
    IsWeakConservationSolution f (u 0) u := by
  refine ⟨(hu.comp (contDiff_const.prodMk contDiff_id)).continuous.locallyIntegrable,
    hu.continuous.locallyIntegrable,
    (hf.continuous.comp hu.continuous).locallyIntegrable,
    fun φ hφ hsupp ↦ ?_⟩
  have hfi : ∀ (t : ℝ) (i : Fin d), ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ f (u t y) i) := fun t i ↦
    (contDiff_pi.mp (hf.comp (hu.comp (contDiff_const.prodMk contDiff_id)))) i
  have hderiv_eq : ∀ t : ℝ, ∀ x : Fin d → ℝ, ∀ i : Fin d,
      deriv (fun r ↦ f (u t (Function.update x i r)) i) (x i) =
        fderiv ℝ (fun y ↦ f (u t y) i) x (Pi.single i 1) := by
    intro t x i
    have hdiff_fi : HasFDerivAt (fun y ↦ f (u t y) i)
        (fderiv ℝ (fun y ↦ f (u t y) i) x) (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using ((hfi t i).differentiable one_ne_zero x).hasFDerivAt
    have hupd : HasDerivAt (fun r : ℝ ↦ Function.update x i r) (Pi.single i 1) (x i) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = i
      · subst hj; simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
    exact (hdiff_fi.comp_hasDerivAt (x i) hupd).deriv
  have hspace_ibp : ∀ t : ℝ,
      ∫ x : Fin d → ℝ, (∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) =
      -(∫ x : Fin d → ℝ,
        (∑ i : Fin d, fderiv ℝ (fun y ↦ f (u t y) i) x (Pi.single i 1)) * φ t x) := by
    intro t
    have hψ := testFun_slice_contDiff hφ t
    have hψs := testFun_slice_hasCompactSupport hsupp t
    have hterm_int1 : ∀ i : Fin d,
        Integrable (fun x ↦ f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) := fun i ↦
      ((hfi t i).continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
          by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    have hterm_int2 : ∀ i : Fin d,
        Integrable (fun x ↦ fderiv ℝ (fun y ↦ f (u t y) i) x (Pi.single i 1) * φ t x) := fun i ↦
      ((((hfi t i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int1 i]
    simp_rw [Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int2 i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 := integral_fderiv_single_eq_zero ((hfi t i).mul hψ) hψs.mul_left i
    have hleib : ∀ x : Fin d → ℝ,
        fderiv ℝ (fun y ↦ f (u t y) i * φ t y) x (Pi.single i 1) =
        fderiv ℝ (fun y ↦ f (u t y) i) x (Pi.single i 1) * φ t x +
          f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1) := fun x ↦ by
      have hm := (((hfi t i).differentiable one_ne_zero x).hasFDerivAt).fun_mul
        ((hψ.differentiable one_ne_zero x).hasFDerivAt)
      rw [hm.fderiv]; simp [add_comm, mul_comm]
    simp_rw [hleib] at h0
    rw [integral_add (hterm_int2 i) (hterm_int1 i)] at h0
    linarith
  have htime_ibp : ∀ x : Fin d → ℝ,
      ∫ t in Set.Ioi (0 : ℝ), u t x * deriv (fun s ↦ φ s x) t =
      -(u 0 x * φ 0 x) - ∫ t in Set.Ioi (0 : ℝ), deriv (fun s ↦ u s x) t * φ t x := by
    intro x
    have hux : ContDiff ℝ 1 (fun s ↦ u s x) := hu.comp (contDiff_id.prodMk contDiff_const)
    have hφx := testFun_timeSlice_contDiff hφ x
    have hφxs := testFun_timeSlice_hasCompactSupport hsupp x
    have hint1 : IntegrableOn (fun t ↦ u t x * deriv (fun s ↦ φ s x) t) (Set.Ioi 0) :=
      ((hux.continuous.mul (hφx.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφxs fun t ht ↦ by
          by_contra hnot; exact ht (by simp [deriv_of_notMem_tsupport hnot]))).integrableOn
    have hint2 : IntegrableOn (fun t ↦ deriv (fun s ↦ u s x) t * φ t x) (Set.Ioi 0) :=
      (((hux.continuous_deriv le_rfl).mul hφx.continuous).integrable_of_hasCompactSupport
        hφxs.mul_left).integrableOn
    have htop : Tendsto (fun t ↦ u t x * φ t x) atTop (𝓝 0) := by
      obtain ⟨T, hTpos, hT⟩ := hφxs.isBounded.exists_pos_norm_lt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      have hn : t ∉ tsupport (fun s ↦ φ s x) := fun hm ↦ by
        have := hT t hm; rw [Real.norm_eq_abs, abs_of_pos (lt_trans hTpos ht)] at this; linarith
      simp [image_eq_zero_of_notMem_tsupport hn]
    simpa using integral_Ioi_mul_deriv_eq_deriv_mul
      (fun t _ ↦ (hux.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ ↦ (hφx.differentiable one_ne_zero t).hasDerivAt)
      hint1 hint2 (hux.continuous.mul hφx.continuous).continuousWithinAt.tendsto htop
  have hprod_int_u_dφ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 p.2 * deriv (fun s ↦ φ s p.2) p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((hu.continuous.mul (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
      ((testFun_hasCompactSupport_deriv_time hφ hsupp).mul_left)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hprod_int_du_φ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ u s p.2) p.1 * φ p.1 p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (((testFun_continuous_deriv_time hu).mul hφ.continuous).integrable_of_hasCompactSupport
      hsupp.mul_left).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hprod_int_f_dφ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        ∑ i : Fin d, f (u p.1 p.2) i * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      ((((continuous_apply i).comp (hf.continuous.comp hu.continuous)).mul
        (testFun_continuous_fderiv_space hφ i)).integrable_of_hasCompactSupport
        ((testFun_hasCompactSupport_fderiv_space hφ hsupp i).mul_left)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hsplit_inner : ∀ t : ℝ,
      ∫ x : Fin d → ℝ,
        (u t x * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) =
      (∫ x : Fin d → ℝ, u t x * deriv (fun s ↦ φ s x) t) +
        ∫ x : Fin d → ℝ, ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1) := by
    intro t
    have h1 : Integrable (fun x ↦ u t x * deriv (fun s ↦ φ s x) t) :=
      ((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((testFun_continuous_deriv_time hφ).comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        ((testFun_hasCompactSupport_slice_deriv_time hφ hsupp t).mul_left)
    have h2 : Integrable (fun x ↦
        ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1)) := by
      have hψ := testFun_slice_contDiff hφ t
      have hψs := testFun_slice_hasCompactSupport hsupp t
      refine MeasureTheory.integrable_finsetSum _ fun i _ ↦
        ((hfi t i).continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
            by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    exact integral_add h1 h2
  simp_rw [hsplit_inner]
  rw [integral_add hprod_int_u_dφ.integral_prod_left hprod_int_f_dφ.integral_prod_left]
  have hterm1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, u t x * deriv (fun s ↦ φ s x) t =
      -(∫ x : Fin d → ℝ, u 0 x * φ 0 x) -
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun s ↦ u s x) t * φ t x := by
    rw [integral_integral_swap hprod_int_u_dφ]
    simp_rw [htime_ibp]
    have hu0_int : Integrable (fun x : Fin d → ℝ ↦ -(u 0 x * φ 0 x)) :=
      (((hu.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (testFun_slice_contDiff hφ 0).continuous).integrable_of_hasCompactSupport
        (testFun_slice_hasCompactSupport hsupp 0).mul_left).neg
    rw [integral_sub hu0_int hprod_int_du_φ.integral_prod_right, integral_neg,
      ← integral_integral_swap hprod_int_du_φ]
  have hterm2 : ∫ t in Set.Ioi (0 : ℝ),
        ∫ x : Fin d → ℝ, ∑ i : Fin d, f (u t x) i * fderiv ℝ (φ t) x (Pi.single i 1) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun s ↦ u s x) t * φ t x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hspace_ibp t, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hp := hpde t (le_of_lt ht) x
    simp_rw [hderiv_eq t x] at hp
    linear_combination -hp * φ t x
  rw [hterm1, hterm2]; ring

end WeakConservationLaw

/-! ### 2. Polytopal Cell Gauss–Green Identity and Affine Parallelepiped Instance -/

section CellGaussGreen

variable {d : ℕ}

/-- A measurable cell `K ⊆ Fin d → ℝ` equipped with a finite facet index `E`, linear facet
integration functionals `faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ`, and facet outward normal vectors
`ν : E → (Fin d → ℝ)` satisfies the **cell Gauss–Green identity** if for every constant flux vector
`c : Fin d → ℝ` and every globally $C^1$ scalar test function `ψ : (Fin d → ℝ) → ℝ`,
$$\sum_{e \in E} \mathrm{faceInt}_e\bigl(x \mapsto (c \cdot \nu_e)\,\psi(x)\bigr)
  = \int_K \sum_{i = 1}^d c_i\,\partial_{x_i}\psi(x)\,dx.$$ -/
def HasCellGaussGreen (K : Set (Fin d → ℝ)) {E : Type*} [Fintype E]
    (faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ) (ν : E → (Fin d → ℝ)) : Prop :=
  ∀ (c : Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ), ContDiff ℝ 1 ψ →
    ∑ e : E, faceInt e (fun x ↦ (∑ i : Fin d, c i * ν e i) * ψ x) =
      ∫ x in K, ∑ i : Fin d, c i * fderiv ℝ ψ x (Pi.single i 1)

/-- Definitional characterization of `HasCellGaussGreen`. -/
@[grind =]
theorem hasCellGaussGreen_iff {K : Set (Fin d → ℝ)} {E : Type*} [Fintype E]
    {faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ} {ν : E → (Fin d → ℝ)} :
    HasCellGaussGreen K faceInt ν ↔
      ∀ (c : Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ), ContDiff ℝ 1 ψ →
        ∑ e : E, faceInt e (fun x ↦ (∑ i : Fin d, c i * ν e i) * ψ x) =
          ∫ x in K, ∑ i : Fin d, c i * fderiv ℝ ψ x (Pi.single i 1) :=
  Iff.rfl

/-- Geometric closure identity: for any cell satisfying `HasCellGaussGreen`, the boundary integral
of any constant flux vector `c` vanishes: $\sum_e \mathrm{faceInt}_e(c \cdot \nu_e) = 0$. -/
theorem HasCellGaussGreen.sum_faceInt_const_eq_zero {K : Set (Fin d → ℝ)} {E : Type*} [Fintype E]
    {faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ} {ν : E → (Fin d → ℝ)}
    (hGG : HasCellGaussGreen K faceInt ν) (c : Fin d → ℝ) :
    ∑ e : E, faceInt e (fun _ ↦ ∑ i : Fin d, c i * ν e i) = 0 := by
  simpa using hGG c (fun _ ↦ (1 : ℝ)) contDiff_const

/-- Face integration functional on the `2 * (n + 1)` facets `(j, b) : Fin (n + 1) × Bool` of the
affine parallelepiped `p + L([0, 1]^{n + 1})`, pulled back to the unit cube `[0, 1]^n` with
area-element weight `|det L|`. -/
@[expose] noncomputable def parallelepipedFaceInt {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) (g : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| *
    ∫ y in Icc (0 : Fin n → ℝ) 1, g (p + L (e.1.insertNth (if e.2 then 1 else 0) y))

/-- Cofactor outward normal vector on the facet `e = (j, b)` of the affine parallelepiped
`p + L([0, 1]^{n + 1})`, scaled by the Jacobian cofactor factor so that pairing with
`parallelepipedFaceInt` gives the exact oriented surface flux. -/
@[expose] noncomputable def parallelepipedFaceNormal {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (e : Fin (n + 1) × Bool) : Fin (n + 1) → ℝ :=
  fun i ↦ (if e.2 then (1 : ℝ) else -1) * L.symm (Pi.single i 1) e.1

theorem parallelepipedFaceInt_def {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) (g : (Fin (n + 1) → ℝ) → ℝ) :
    parallelepipedFaceInt L p e g =
      |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| *
        ∫ y in Icc (0 : Fin n → ℝ) 1, g (p + L (e.1.insertNth (if e.2 then 1 else 0) y)) :=
  rfl

@[simp, grind =]
theorem parallelepipedFaceInt_zero {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) :
    parallelepipedFaceInt L p e (fun _ ↦ 0) = 0 := by
  simp [parallelepipedFaceInt_def]

@[simp, grind =]
theorem parallelepipedFaceInt_one {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) :
    parallelepipedFaceInt L p e (fun _ ↦ 1) =
      |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| := by
  simp [parallelepipedFaceInt_def, Measure.real, Real.volume_Icc_pi]

theorem parallelepipedFaceInt_one_nonneg {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) :
    0 ≤ parallelepipedFaceInt L p e (fun _ ↦ 1) := by
  rw [parallelepipedFaceInt_one]; exact abs_nonneg _

/-- `parallelepipedFaceInt` is linear on continuous integrands (which are automatically Bochner
integrable on the compact pullback facet `[0, 1]^n`). -/
theorem parallelepipedFaceInt_linear {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) (a b : ℝ) {ψ₁ ψ₂ : (Fin (n + 1) → ℝ) → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    parallelepipedFaceInt L p e (fun x ↦ a * ψ₁ x + b * ψ₂ x) =
      a * parallelepipedFaceInt L p e ψ₁ + b * parallelepipedFaceInt L p e ψ₂ := by
  have hmap : Continuous (fun y : Fin n → ℝ ↦ p + L (e.1.insertNth (if e.2 then 1 else 0) y)) :=
    continuous_const.add (L.continuous.comp (continuous_pi fun i ↦ by
      rcases eq_or_ne i e.1 with rfl | hne
      · simpa using continuous_const
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using continuous_apply k))
  have hint₁ : IntegrableOn (fun y : Fin n → ℝ ↦
      a * ψ₁ (p + L (e.1.insertNth (if e.2 then 1 else 0) y))) (Icc 0 1) volume :=
    (continuous_const.mul (hψ₁.comp hmap)).continuousOn.integrableOn_compact isCompact_Icc
  have hint₂ : IntegrableOn (fun y : Fin n → ℝ ↦
      b * ψ₂ (p + L (e.1.insertNth (if e.2 then 1 else 0) y))) (Icc 0 1) volume :=
    (continuous_const.mul (hψ₂.comp hmap)).continuousOn.integrableOn_compact isCompact_Icc
  simp only [parallelepipedFaceInt_def]
  rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul]
  ring

/-- Uniform bound on `parallelepipedFaceInt` for any integrand bounded by `M` on the closed cell
`p + L([0, 1]^{n + 1})` (valid unconditionally even for non-integrable functions). -/
theorem abs_parallelepipedFaceInt_le {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) × Bool) {ψ : (Fin (n + 1) → ℝ) → ℝ} {M : ℝ}
    (hψ : ∀ x ∈ (fun u ↦ p + L u) '' Icc (0 : Fin (n + 1) → ℝ) 1, |ψ x| ≤ M) :
    |parallelepipedFaceInt L p e ψ| ≤ M * parallelepipedFaceInt L p e (fun _ ↦ 1) := by
  rw [parallelepipedFaceInt_def, parallelepipedFaceInt_one, abs_mul, abs_abs]
  have hvol : volume.real (Icc (0 : Fin n → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  have hI : |∫ y in Icc (0 : Fin n → ℝ) 1,
      ψ (p + L (e.1.insertNth (if e.2 then 1 else 0) y))| ≤ M := by
    have hpt : ∀ y ∈ Icc (0 : Fin n → ℝ) 1,
        ‖ψ (p + L (e.1.insertNth (if e.2 then 1 else 0) y))‖ ≤ M := fun y hy ↦ by
      rw [Real.norm_eq_abs]
      refine hψ _ ⟨e.1.insertNth (if e.2 then 1 else 0) y, ?_, rfl⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rcases eq_or_ne i e.1 with rfl | hne
        · cases e.2 <;> simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa using hy.1 k
      · rcases eq_or_ne i e.1 with rfl | hne
        · cases e.2 <;> simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa using hy.2 k
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Icc (0 : Fin n → ℝ) 1)
      (f := fun y ↦ ψ (p + L (e.1.insertNth (if e.2 then 1 else 0) y)))
      (by simp [Real.volume_Icc_pi]) hpt
    simpa [Real.norm_eq_abs, hvol] using hbd
  calc |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| *
        |∫ y in Icc (0 : Fin n → ℝ) 1, ψ (p + L (e.1.insertNth (if e.2 then 1 else 0) y))|
      ≤ |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| * M :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ = M * |LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)| := mul_comm _ _

/-- Adjacent-facet agreement of `parallelepipedFaceInt`: translating `p + L([0, 1]^{n+1})`
by `L (Pi.single j 1)` identifies its upper `j`-facet `(j, true)` with the neighbor's lower
`j`-facet `(j, false)`. -/
theorem parallelepipedFaceInt_translate_eq {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (ψ : (Fin (n + 1) → ℝ) → ℝ) :
    parallelepipedFaceInt L (p + L (Pi.single j 1)) (j, false) ψ =
      parallelepipedFaceInt L p (j, true) ψ := by
  simp only [parallelepipedFaceInt_def, Bool.false_eq_true, ↓reduceIte]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  have hvec : (j.insertNth (α := fun _ ↦ ℝ) (0 : ℝ) y) + Pi.single j 1 =
      j.insertNth (α := fun _ ↦ ℝ) (1 : ℝ) y := by
    ext i
    rcases eq_or_ne i j with rfl | hne
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      simp
  rw [add_assoc, ← map_add, add_comm (Pi.single j 1), hvec]

theorem parallelepipedFaceNormal_def {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (e : Fin (n + 1) × Bool) (i : Fin (n + 1)) :
    parallelepipedFaceNormal L e i =
      (if e.2 then (1 : ℝ) else -1) * L.symm (Pi.single i 1) e.1 :=
  rfl

@[simp, grind =]
theorem parallelepipedFaceNormal_apply {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (e : Fin (n + 1) × Bool) (i : Fin (n + 1)) :
    parallelepipedFaceNormal L e i =
      (if e.2 then (1 : ℝ) else -1) * L.symm (Pi.single i 1) e.1 :=
  rfl

/-- Every affine parallelepiped $K = p + L([0, 1]^{n + 1})$ (for any continuous linear automorphism
$L$ of $\mathbb{R}^{n + 1}$ and translation $p$) satisfies `HasCellGaussGreen`, proved directly from
`ContinuousLinearEquiv.integral_divergence_eq_affineFluxBoundary`. This witnesses non-vacuity of
`HasCellGaussGreen` on genuine $(n + 1)$-dimensional polytopal cells. -/
theorem hasCellGaussGreen_affineParallelepiped {n : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) (p : Fin (n + 1) → ℝ) :
    HasCellGaussGreen ((fun u ↦ p + L u) '' Icc (0 : Fin (n + 1) → ℝ) 1)
      (parallelepipedFaceInt L p) (parallelepipedFaceNormal L) := by
  intro c ψ hψ
  let detL : ℝ := LinearMap.det (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
  let sgn : ℝ := if 0 ≤ detL then 1 else -1
  have hsgn_det : sgn * detL = |detL| := by
    by_cases h : 0 ≤ detL <;> simp [sgn, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦ c i * ψ x
  let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x ↦ c i • fderiv ℝ ψ x
  have hdiv := L.integral_divergence_eq_affineFluxBoundary p F F' ∅ countable_empty
    (fun i ↦ (continuous_const.mul hψ.continuous).continuousOn)
    (fun u _ i ↦ ((hψ.differentiable one_ne_zero (p + L u)).hasFDerivAt).const_mul (c i))
    (ContinuousOn.integrableOn_compact isCompact_Icc <| continuousOn_finsetSum _ fun i _ ↦ by
      have h1 : Continuous (fun u ↦ c i * fderiv ℝ ψ (p + L u) (Pi.single i 1)) :=
        continuous_const.mul (((hψ.continuous_fderiv one_ne_zero).comp
          (continuous_const.add L.continuous)).clm_apply continuous_const)
      simpa [F'] using h1.continuousOn)
  have hcov : ∫ x in (fun u ↦ p + L u) '' Icc (0 : Fin (n + 1) → ℝ) 1,
        (∑ i : Fin (n + 1), c i * fderiv ℝ ψ x (Pi.single i 1)) =
      |detL| * ∫ u in Icc (0 : Fin (n + 1) → ℝ) 1,
        (∑ i : Fin (n + 1), c i * fderiv ℝ ψ (p + L u) (Pi.single i 1)) := by
    have hinj : InjOn (fun u ↦ p + L u) (Icc (0 : Fin (n + 1) → ℝ) 1) :=
      ((add_right_injective p).comp L.injective).injOn
    have hfd : ∀ u ∈ Icc (0 : Fin (n + 1) → ℝ) 1,
        HasFDerivWithinAt (fun v ↦ p + L v) (L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ)
          (Icc 0 1) u := fun u _ ↦
      ((L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ).hasFDerivAt.const_add p).hasFDerivWithinAt
    have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_Icc hfd hinj (fun x ↦ ∑ i : Fin (n + 1), c i * fderiv ℝ ψ x (Pi.single i 1))
    have hdet_eq : (L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ).det = detL := rfl
    simpa [hdet_eq, smul_eq_mul, integral_const_mul] using hjac
  rw [hcov]
  have hface_id : ∀ j : Fin (n + 1),
      parallelepipedFaceInt L p (j, true)
        (fun x ↦ (∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, true) i) * ψ x) +
      parallelepipedFaceInt L p (j, false)
        (fun x ↦ (∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, false) i) * ψ x) =
      sgn * ((∫ y in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 1 y)) -
        ∫ y in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 0 y)) := by
    intro j
    have hpt : ∀ (b : Bool) (y : Fin n → ℝ),
        |detL| * ((∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, b) i) *
          ψ (p + L (j.insertNth (if b then 1 else 0) y))) =
        (if b then (1 : ℝ) else -1) *
          (sgn * L.affineFluxPullback p F j (j.insertNth (if b then 1 else 0) y)) := by
      intro b y
      simp only [parallelepipedFaceNormal_def, ContinuousLinearEquiv.affineFluxPullback_apply,
        F, smul_eq_mul]
      change |detL| * ((∑ i : Fin (n + 1), c i * ((if b then (1 : ℝ) else -1) *
          L.symm (Pi.single i 1) j)) * ψ (p + L (j.insertNth (if b then 1 else 0) y))) =
        (if b then (1 : ℝ) else -1) * (sgn * (detL *
          ∑ i : Fin (n + 1), L.symm (Pi.single i 1) j *
            (c i * ψ (p + L (j.insertNth (if b then 1 else 0) y)))))
      have h1 : ∑ i : Fin (n + 1), c i * ((if b then (1 : ℝ) else -1) * L.symm (Pi.single i 1) j) =
          (if b then (1 : ℝ) else -1) * ∑ i : Fin (n + 1), L.symm (Pi.single i 1) j * c i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : Fin (n + 1), L.symm (Pi.single i 1) j *
            (c i * ψ (p + L (j.insertNth (if b then 1 else 0) y))) =
          (∑ i : Fin (n + 1), L.symm (Pi.single i 1) j * c i) *
            ψ (p + L (j.insertNth (if b then 1 else 0) y)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2, ← hsgn_det]; ring
    simp only [parallelepipedFaceInt_def]
    change |detL| * (∫ y in Icc (0 : Fin n → ℝ) 1,
        (∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, true) i) *
          ψ (p + L (j.insertNth 1 y))) +
      |detL| * (∫ y in Icc (0 : Fin n → ℝ) 1,
        (∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, false) i) *
          ψ (p + L (j.insertNth 0 y))) = _
    rw [← integral_const_mul, ← integral_const_mul]
    have hptT : ∀ y, |detL| * ((∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, true) i) *
        ψ (p + L (j.insertNth 1 y))) = sgn * L.affineFluxPullback p F j (j.insertNth 1 y) :=
      fun y ↦ by simpa using hpt true y
    have hptF : ∀ y, |detL| * ((∑ i : Fin (n + 1), c i * parallelepipedFaceNormal L (j, false) i) *
        ψ (p + L (j.insertNth 0 y))) = -(sgn * L.affineFluxPullback p F j (j.insertNth 0 y)) :=
      fun y ↦ by simpa using hpt false y
    simp_rw [hptT, hptF, integral_neg, integral_const_mul]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, hface_id, ← Finset.mul_sum]
  have hdiv' : ∑ j : Fin (n + 1),
        ((∫ y in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 1 y)) -
          ∫ y in Icc (0 : Fin n → ℝ) 1, L.affineFluxPullback p F j (j.insertNth 0 y)) =
      detL * ∫ u in Icc (0 : Fin (n + 1) → ℝ) 1,
        (∑ i : Fin (n + 1), c i * fderiv ℝ ψ (p + L u) (Pi.single i 1)) := by
    rw [L.affineFluxBoundary_eq_sum] at hdiv
    simpa [detL, F', smul_eq_mul] using hdiv.symm
  rw [hdiv', ← mul_assoc, hsgn_det]

/-- Negative non-tautology witness for `HasCellGaussGreen`: on the `(n + 1)`-dimensional unit cube
`Icc (0 : Fin (n + 1) → ℝ) 1` equipped with vanishing boundary face integrals, `HasCellGaussGreen`
fails for every normal assignment `ν` (refuted by `c = Pi.single 0 1` and `ψ x = x 0`, whose
interior divergence integral is `1 ≠ 0`). -/
theorem not_hasCellGaussGreen_unitCube_zeroFaceInt {n : ℕ} {E : Type*} [Fintype E]
    (ν : E → (Fin (n + 1) → ℝ)) :
    ¬ HasCellGaussGreen (Icc (0 : Fin (n + 1) → ℝ) 1) (fun _ _ ↦ (0 : ℝ)) ν := by
  intro hGG
  let c : Fin (n + 1) → ℝ := Pi.single 0 1
  let P : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0
  have hzero := hGG c P P.contDiff
  simp only [Finset.sum_const_zero] at hzero
  have hpt : ∀ x : Fin (n + 1) → ℝ,
      ∑ i : Fin (n + 1), c i * fderiv ℝ (P : (Fin (n + 1) → ℝ) → ℝ) x (Pi.single i 1) = 1 :=
    fun x ↦ by
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [c, Pi.single_eq_of_ne hi]) (by simp),
        P.hasFDerivAt.fderiv]
      simp [c, P]
  simp_rw [hpt] at hzero
  have hvol : volume.real (Icc (0 : Fin (n + 1) → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  rw [setIntegral_const, smul_eq_mul, mul_one, hvol] at hzero
  exact zero_ne_one hzero

end CellGaussGreen

section UniformCubeGrid

/-- Scaling automorphism `x ↦ r • x` on `Fin d → ℝ` for nonzero `r : ℝ`. -/
@[expose] noncomputable def uniformCubeEquiv (d : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  { toFun := fun x ↦ r • x
    invFun := fun x ↦ r⁻¹ • x
    map_add' := fun x y ↦ smul_add r x y
    map_smul' := fun c x ↦ smul_comm r c x
    left_inv := fun x ↦ inv_smul_smul₀ hr x
    right_inv := fun x ↦ smul_inv_smul₀ hr x
    continuous_toFun := continuous_const_smul r
    continuous_invFun := continuous_const_smul r⁻¹ }

@[simp, grind =]
theorem uniformCubeEquiv_apply {d : ℕ} {r : ℝ} (hr : r ≠ 0) (x : Fin d → ℝ) :
    uniformCubeEquiv d hr x = r • x := rfl

@[simp, grind =]
theorem uniformCubeEquiv_symm_apply {d : ℕ} {r : ℝ} (hr : r ≠ 0) (x : Fin d → ℝ) :
    (uniformCubeEquiv d hr).symm x = r⁻¹ • x := rfl

/-- Determinant of the uniform scaling `x ↦ r • x` on `Fin d → ℝ` is `r ^ d`. -/
@[simp, grind =]
theorem det_uniformCubeEquiv {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    LinearMap.det ((uniformCubeEquiv d hr : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) = r ^ d := by
  have hlin : ((uniformCubeEquiv d hr : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) = r • LinearMap.id := by
    ext x i; simp
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

/-- Origin corner `(r * κ_0, …, r * κ_{d-1})` of the grid cell indexed by `κ : Fin d → ℤ`. -/
@[expose] def uniformCubeOrigin {d : ℕ} (r : ℝ) (κ : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ r * (κ i : ℝ)

@[simp, grind =]
theorem uniformCubeOrigin_apply {d : ℕ} (r : ℝ) (κ : Fin d → ℤ) (i : Fin d) :
    uniformCubeOrigin r κ i = r * (κ i : ℝ) := rfl

/-- Closed grid cube `uniformCubeOrigin r κ + r • [0, 1]^d` indexed by `κ : Fin d → ℤ`. -/
noncomputable def uniformCubeCell {d : ℕ} {r : ℝ} (hr : r ≠ 0) (κ : Fin d → ℤ) :
    Set (Fin d → ℝ) :=
  (fun u ↦ uniformCubeOrigin r κ + uniformCubeEquiv d hr u) '' Icc (0 : Fin d → ℝ) 1

/-- Coordinate box characterization of `uniformCubeCell` for `r > 0`. -/
theorem mem_uniformCubeCell_iff {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ)
    (x : Fin d → ℝ) :
    x ∈ uniformCubeCell hr.ne' κ ↔
      ∀ i : Fin d, r * (κ i : ℝ) ≤ x i ∧ x i ≤ r * ((κ i : ℝ) + 1) := by
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩ i
    have h0 : 0 ≤ u i := hu0 i
    have h1 : u i ≤ 1 := hu1 i
    simp only [uniformCubeOrigin_apply, uniformCubeEquiv_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hx
    refine ⟨fun i ↦ r⁻¹ * (x i - r * (κ i : ℝ)), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · exact mul_nonneg (inv_nonneg.mpr hr.le) (sub_nonneg.mpr (hx i).1)
    · change r⁻¹ * (x i - r * (κ i : ℝ)) ≤ 1
      rw [inv_mul_le_iff₀ hr]; linarith [(hx i).2]
    · ext i
      simp only [uniformCubeOrigin_apply, uniformCubeEquiv_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [hr.ne']; ring

/-- Box-product form of `uniformCubeCell` for `r > 0`. -/
theorem uniformCubeCell_eq_pi_Icc {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ) :
    uniformCubeCell hr.ne' κ =
      Set.univ.pi (fun i : Fin d ↦ Icc (r * (κ i : ℝ)) (r * ((κ i : ℝ) + 1))) := by
  ext x
  simp only [mem_uniformCubeCell_iff hr, Set.mem_univ_pi, Set.mem_Icc]

/-- Every uniform grid cube is measurable. -/
theorem measurableSet_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ) :
    MeasurableSet (uniformCubeCell hr.ne' κ) := by
  rw [uniformCubeCell_eq_pi_Icc hr]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Lebesgue volume of a uniform grid cube of side length `r > 0` in `ℝ^d` is `r ^ d`. -/
theorem volume_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ) :
    volume (uniformCubeCell hr.ne' κ) = ENNReal.ofReal (r ^ d) := by
  rw [uniformCubeCell_eq_pi_Icc hr, volume_pi_pi]
  have hterm : ∀ i : Fin d, volume (Icc (r * (κ i : ℝ)) (r * ((κ i : ℝ) + 1))) =
      ENNReal.ofReal r := fun i ↦ by
    rw [Real.volume_Icc]; congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow hr.le d).symm

/-- Real volume of a uniform grid cube of side length `r > 0` in `ℝ^d` is `r ^ d`. -/
theorem volume_real_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ) :
    volume.real (uniformCubeCell hr.ne' κ) = r ^ d := by
  rw [Measure.real, volume_uniformCubeCell hr, ENNReal.toReal_ofReal (by positivity)]

/-- Distinct uniform grid cubes are a.e. disjoint (their intersection lies in a coordinate
hyperplane). -/
theorem pairwise_aedisjoint_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Pairwise (Function.onFun (AEDisjoint volume) (uniformCubeCell (d := d) hr.ne')) := by
  intro κ₁ κ₂ hne
  have hcoord : ∃ i : Fin d, κ₁ i ≠ κ₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  have hsub : uniformCubeCell hr.ne' κ₁ ∩ uniformCubeCell hr.ne' κ₂ ⊆
      {x : Fin d → ℝ | x i = r * (max (κ₁ i) (κ₂ i) : ℝ)} := fun x ⟨hx1, hx2⟩ ↦ by
    have h1 := (mem_uniformCubeCell_iff hr κ₁ x).mp hx1 i
    have h2 := (mem_uniformCubeCell_iff hr κ₂ x).mp hx2 i
    change x i = r * (max (κ₁ i) (κ₂ i) : ℝ)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : (κ₁ i : ℝ) + 1 ≤ (κ₂ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have hmax : (max (κ₁ i) (κ₂ i) : ℝ) = (κ₂ i : ℝ) := by
        exact_mod_cast max_eq_right hlt.le
      rw [hmax]
      have hmul : r * ((κ₁ i : ℝ) + 1) ≤ r * (κ₂ i : ℝ) := mul_le_mul_of_nonneg_left hle hr.le
      linarith [h1.2, h2.1]
    · have hle : (κ₂ i : ℝ) + 1 ≤ (κ₁ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      have hmax : (max (κ₁ i) (κ₂ i) : ℝ) = (κ₁ i : ℝ) := by
        exact_mod_cast max_eq_left hgt.le
      rw [hmax]
      have hmul : r * ((κ₂ i : ℝ) + 1) ≤ r * (κ₁ i : ℝ) := mul_le_mul_of_nonneg_left hle hr.le
      linarith [h2.2, h1.1]
  have hnull : volume {x : Fin d → ℝ | x i = r * (max (κ₁ i) (κ₂ i) : ℝ)} = 0 := by
    let s : Fin d → Set ℝ := Function.update (fun _ ↦ Set.univ) i {r * (max (κ₁ i) (κ₂ i) : ℝ)}
    have heq : {x : Fin d → ℝ | x i = r * (max (κ₁ i) (κ₂ i) : ℝ)} = Set.univ.pi s := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, s]
      constructor
      · intro h j; by_cases hj : j = i
        · subst hj; simpa using h
        · simp [Function.update_of_ne hj]
      · intro h; simpa using h i
    rw [heq, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [s])
  exact measure_mono_null hsub hnull

/-- Uniform grid cubes cover every point of `ℝ^d`. -/
theorem exists_mem_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    ∃ κ : Fin d → ℤ, x ∈ uniformCubeCell hr.ne' κ := by
  refine ⟨fun i ↦ ⌊r⁻¹ * x i⌋, (mem_uniformCubeCell_iff hr _ x).mpr fun i ↦ ?_⟩
  have h1 : (⌊r⁻¹ * x i⌋ : ℝ) ≤ r⁻¹ * x i := Int.floor_le _
  have h2 : r⁻¹ * x i ≤ (⌊r⁻¹ * x i⌋ : ℝ) + 1 := (Int.lt_floor_add_one _).le
  exact ⟨by have := mul_le_mul_of_nonneg_left h1 hr.le; rwa [mul_inv_cancel_left₀ hr.ne'] at this,
    by have := mul_le_mul_of_nonneg_left h2 hr.le; rwa [mul_inv_cancel_left₀ hr.ne'] at this⟩

/-- Diameter bound on a uniform grid cube in the sup norm `‖·‖` on `Fin d → ℝ`. -/
theorem norm_sub_le_of_mem_uniformCubeCell {d : ℕ} {r : ℝ} (hr : 0 < r) (κ : Fin d → ℤ)
    {x y : Fin d → ℝ} (hx : x ∈ uniformCubeCell hr.ne' κ) (hy : y ∈ uniformCubeCell hr.ne' κ) :
    ‖x - y‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr.le]
  intro i
  have h1 := (mem_uniformCubeCell_iff hr κ x).mp hx i
  have h2 := (mem_uniformCubeCell_iff hr κ y).mp hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Local finiteness of the uniform grid: only finitely many cubes intersect any closed ball. -/
theorem uniformCubeCell_local_fin {d : ℕ} {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ S : Finset (Fin d → ℤ), ∀ κ : Fin d → ℤ,
      ((uniformCubeCell hr.ne' κ) ∩ Metric.closedBall 0 R).Nonempty → κ ∈ S := by
  let N : ℤ := ⌈(|R| / r)⌉ + 2
  refine ⟨Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-N) N), fun κ ⟨x, hxκ, hxB⟩ ↦ ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hxi : |x i| ≤ |R| := by
    have hnx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
    have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact h1.trans (hnx.trans (le_abs_self R))
  have hbox := (mem_uniformCubeCell_iff hr κ x).mp hxκ i
  have hNR : |R| / r ≤ (⌈(|R| / r)⌉ : ℝ) := Int.le_ceil _
  have hdiv : |x i| ≤ r * (⌈(|R| / r)⌉ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hNR hr.le
    rw [mul_div_cancel₀ _ hr.ne'] at this
    exact hxi.trans this
  have habs := abs_le.mp hdiv
  have hlo : (-(N : ℝ)) ≤ (κ i : ℝ) := by
    have hstep : r * (-(N : ℝ)) ≤ r * (κ i : ℝ) := by
      dsimp only [N]; push_cast; linarith [habs.1, hbox.2]
    exact le_of_mul_le_mul_left hstep hr
  have hhi : (κ i : ℝ) ≤ (N : ℝ) := by
    have hstep : r * (κ i : ℝ) ≤ r * (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [habs.2, hbox.1]
    exact le_of_mul_le_mul_left hstep hr
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Adjacent-facet involution on the uniform grid `(Fin (n + 1) → ℤ) × (Fin (n + 1) × Bool)`:
flips facet orientation `b ↦ !b` and steps `±1` along axis `j`. -/
@[expose] def uniformCubeSwap {n : ℕ} :
    (Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) →
      (Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) :=
  fun ⟨κ, j, b⟩ ↦
    ⟨Function.update κ j (κ j + if b then 1 else -1), (j, !b)⟩

@[simp, grind =]
theorem uniformCubeSwap_fst {n : ℕ} (z : Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) :
    (uniformCubeSwap z).1 = Function.update z.1 z.2.1 (z.1 z.2.1 + if z.2.2 then 1 else -1) := rfl

@[simp, grind =]
theorem uniformCubeSwap_snd {n : ℕ} (z : Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) :
    (uniformCubeSwap z).2 = (z.2.1, !z.2.2) := rfl

/-- `uniformCubeSwap` is an involution. -/
theorem uniformCubeSwap_involutive {n : ℕ} (z : Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) :
    uniformCubeSwap (uniformCubeSwap z) = z := by
  rcases z with ⟨κ, j, b⟩
  cases b <;>
    simp only [uniformCubeSwap, Bool.not_true, Bool.not_false, ↓reduceIte, Sigma.mk.inj_iff,
      heq_eq_eq, and_true] <;>
    (ext i; by_cases hi : i = j <;> simp [hi])

/-- `parallelepipedFaceInt` agrees across paired facets under `uniformCubeSwap`. -/
theorem parallelepipedFaceInt_uniformCubeSwap {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (z : Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) (ψ : (Fin (n + 1) → ℝ) → ℝ) :
    parallelepipedFaceInt (uniformCubeEquiv (n + 1) hr)
        (uniformCubeOrigin r (uniformCubeSwap z).1) (uniformCubeSwap z).2 ψ =
      parallelepipedFaceInt (uniformCubeEquiv (n + 1) hr)
        (uniformCubeOrigin r z.1) z.2 ψ := by
  rcases z with ⟨κ, j, b⟩
  cases b
  · have horig : uniformCubeOrigin r κ =
        uniformCubeOrigin r (Function.update κ j (κ j + -1)) +
          uniformCubeEquiv (n + 1) hr (Pi.single j 1) := by
      ext i; by_cases hi : i = j
      · subst hi
        simp only [uniformCubeOrigin, uniformCubeEquiv_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Function.update_self, Pi.single_eq_same, mul_one, Int.cast_add,
          Int.cast_neg, Int.cast_one]
        ring
      · simp [uniformCubeOrigin, uniformCubeEquiv_apply, Function.update_of_ne hi,
          Pi.single_eq_of_ne hi]
    simp only [uniformCubeSwap, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    conv_rhs => rw [horig]
    exact (parallelepipedFaceInt_translate_eq _ _ j ψ).symm
  · have horig : uniformCubeOrigin r (Function.update κ j (κ j + 1)) =
        uniformCubeOrigin r κ + uniformCubeEquiv (n + 1) hr (Pi.single j 1) := by
      ext i; by_cases hi : i = j
      · subst hi
        simp only [uniformCubeOrigin, uniformCubeEquiv_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Function.update_self, Pi.single_eq_same, mul_one, Int.cast_add,
          Int.cast_one]
        ring
      · simp [uniformCubeOrigin, uniformCubeEquiv_apply, Function.update_of_ne hi,
          Pi.single_eq_of_ne hi]
    simp only [uniformCubeSwap, ↓reduceIte, Bool.not_true]
    rw [horig]
    exact parallelepipedFaceInt_translate_eq _ _ j ψ

/-- Points in adjacent uniform cubes under `uniformCubeSwap` are within distance `2 * r`. -/
theorem norm_sub_le_of_mem_uniformCubeSwap {n : ℕ} {r : ℝ} (hr : 0 < r)
    (z : Σ _ : Fin (n + 1) → ℤ, Fin (n + 1) × Bool) {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ uniformCubeCell hr.ne' z.1)
    (hy : y ∈ uniformCubeCell hr.ne' (uniformCubeSwap z).1) :
    ‖x - y‖ ≤ 2 * r := by
  rcases z with ⟨κ, j, b⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := (mem_uniformCubeCell_iff hr κ x).mp hx i
  have h2 := (mem_uniformCubeCell_iff hr _ y).mp hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  dsimp only [uniformCubeSwap] at h2
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self] at h2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_neg,
      Int.cast_one] at h2 <;> constructor <;> linarith
  · simp only [Function.update_of_ne hi] at h2
    constructor <;> linarith

/-- Explicit evaluation of the constant flux face integral on a uniform grid cube facet:
$$\mathrm{parallelepipedFaceInt}(r I, p_\kappa, (j, b), \textstyle\sum_i c_i \nu_i) =
  \pm r^n c_j.$$ -/
theorem parallelepipedFaceInt_uniformCube_const_flux {n : ℕ} {r : ℝ} (hr : 0 < r)
    (κ : Fin (n + 1) → ℤ) (e : Fin (n + 1) × Bool) (v : Fin (n + 1) → ℝ) :
    parallelepipedFaceInt (uniformCubeEquiv (n + 1) hr.ne') (uniformCubeOrigin r κ) e
        (fun _ ↦ ∑ i : Fin (n + 1), v i *
          parallelepipedFaceNormal (uniformCubeEquiv (n + 1) hr.ne') e i) =
      (if e.2 then (1 : ℝ) else -1) * r ^ n * v e.1 := by
  have hsum : ∑ i : Fin (n + 1), v i *
        parallelepipedFaceNormal (uniformCubeEquiv (n + 1) hr.ne') e i =
      (if e.2 then (1 : ℝ) else -1) * r⁻¹ * v e.1 := by
    rw [Finset.sum_eq_single e.1]
    · simp only [parallelepipedFaceNormal_apply, uniformCubeEquiv_symm_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      ring
    · intro i _ hi
      simp [parallelepipedFaceNormal_apply, uniformCubeEquiv_symm_apply, Pi.single_eq_of_ne hi.symm]
    · intro h; exact absurd (Finset.mem_univ e.1) h
  rw [hsum, parallelepipedFaceInt_def, det_uniformCubeEquiv, abs_of_pos (pow_pos hr _)]
  have hvol : volume.real (Icc (0 : Fin n → ℝ) 1) = 1 := by
    simp [Measure.real, Real.volume_Icc_pi]
  rw [setIntegral_const, smul_eq_mul, hvol, one_mul, pow_succ]
  field_simp [hr.ne']

end UniformCubeGrid

end PaperLib.NumericalAnalysis.FiniteVolume

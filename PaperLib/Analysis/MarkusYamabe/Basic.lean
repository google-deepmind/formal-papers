module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.ODE.Gronwall

/-!
# The Markus–Yamabe Global Stability Problem: One-Dimensional, Coercive, and Sharpness Theory

Foundational infrastructure, unconditional positive regimes, and hypothesis-sharpness
counterexamples under standard Lean axioms for the Markus–Yamabe global asymptotic stability
problem on real normed and inner product spaces:

1. **Affine-equivariant transfer (`ODE`)**: invariance of global forward ODE solutions, Lyapunov
   stability, and global asymptotic stability in `Set.univ` under conjugation by continuous linear
   equivalences `e : E ≃L[ℝ] F` and spatial translations `x ↦ x + x₀`.
2. **Coordinate-free low-dimensional Hurwitz characterizations (`ContinuousLinearMap`)**: scalar
   and `Module.finrank ℝ E = 1` trace characterizations, the coordinate-free planar
   (`Module.finrank ℝ E = 2`) trace-determinant characterization, and the `EuclideanSpace ℝ ι` /
   `EuclideanSpace ℝ (Fin 2)` orthonormal-basis matrix bridges.
3. **Unconditional one-dimensional Markus–Yamabe theorem (`ODE`)**: strict antitonicity, global
   injectivity, global forward existence, and global asymptotic stability in `Set.univ` for `C¹`
   scalar fields (`ODE.markus_yamabe_real`) and coordinate-free Hurwitz fields on one-dimensional
   spaces (`ODE.markus_yamabe_finrank_one`).
4. **Krasovskii–Hadamard coercive symmetric-Jacobian global stability (`ODE`)**: global dissipative
   monotonicity `⟪x - y, f x - f y⟫_ℝ ≤ -c * ‖x - y‖ ^ 2`, global injectivity, exponential
   trajectory contraction `‖x t - x_star‖ ≤ Real.exp (-c * t) * ‖x 0 - x_star‖`, global forward
   existence, and global asymptotic stability on finite-dimensional real inner product spaces
   (`ODE.markus_yamabe_of_inner_fderiv_le_neg`).
5. **Dimension and hypothesis sharpness counterexamples (`ODE`)**:
   - *Dimension `n = 3`*: `ODE.cimaThreeDimField` (Cima, van den Essen, Gasull, Hubbers, and
     Mañosas 1997) fixing `0` with Jacobian characteristic polynomial `(X + 1) ^ 3` everywhere and
     closed-form unbounded trajectory `ODE.cimaRunawayCurve`.
   - *Equilibrium existence (`n = 2`)*: `ODE.planarExpDriftField` with Hurwitz Jacobian everywhere,
     no equilibrium, and explicit logarithmic runaway trajectory `ODE.planarExpDriftCurve`.
   - *Strict left-half-plane eigenvalues (`n = 2`)*: `ODE.planarCenterField` fixing `0` with purely
     imaginary eigenvalues (`z.re = 0`) and unit-circle periodic orbit `ODE.planarCenterOrbit`.

## Main declarations

* `ODE.IsGlobalForwardODESol.comp_continuousLinearEquiv`, `ODE.isGlobalForwardODESol_univ_conj_iff`,
  `ODE.forall_exists_isGlobalForwardODESol_univ_conj_iff`,
  `ODE.isGloballyAsymptoticallyStableIn_univ_conj_iff`,
  `ODE.isGlobalForwardODESol_univ_translate_iff`,
  `ODE.forall_exists_isGlobalForwardODESol_univ_translate_iff`,
  `ODE.isLyapunovStable_translate_iff`, `ODE.isGloballyAsymptoticallyStableIn_univ_translate_iff`.
* `ContinuousLinearMap.isHurwitzStable_real_iff`,
  `ContinuousLinearMap.isHurwitzStable_iff_trace_neg`,
  `ContinuousLinearMap.isHurwitzStable_iff_trace_neg_and_det_pos`,
  `ContinuousLinearMap.isHurwitzStable_euclideanSpace_iff_toMatrix`,
  `ContinuousLinearMap.isHurwitzStable_euclideanSpace_fin_two_iff`.
* `ODE.strictAnti_of_deriv_neg`, `ODE.injective_of_deriv_neg`, `ODE.markus_yamabe_real`,
  `ODE.injective_of_isHurwitzStable_finrank_one`, `ODE.markus_yamabe_finrank_one`.
* `ODE.inner_sub_apply_le_neg_mul_norm_sq`, `ODE.injective_of_inner_fderiv_le_neg`,
  `ODE.norm_sub_le_exp_mul_of_inner_fderiv_le_neg`, `ODE.markus_yamabe_of_inner_fderiv_le_neg`.
* `ODE.cimaThreeDimField`, `ODE.contDiff_cimaThreeDimField`,
  `ODE.charpoly_fderiv_cimaThreeDimField`, `ODE.isHurwitzStable_fderiv_cimaThreeDimField`,
  `ODE.cimaRunawayCurve`, `ODE.isGlobalForwardODESol_cimaRunawayCurve`,
  `ODE.tendsto_norm_cimaRunawayCurve_atTop`,
  `ODE.not_isGloballyAsymptoticallyStableIn_cimaThreeDimField`, `ODE.planarExpDriftField`,
  `ODE.contDiff_planarExpDriftField`, `ODE.isHurwitzStable_fderiv_planarExpDriftField`,
  `ODE.planarExpDriftField_ne_zero`, `ODE.planarExpDriftCurve`,
  `ODE.isGlobalForwardODESol_planarExpDriftCurve`, `ODE.tendsto_norm_planarExpDriftCurve_atTop`,
  `ODE.not_isGloballyAsymptoticallyStableIn_planarExpDriftField`, `ODE.planarCenterField`,
  `ODE.contDiff_planarCenterField`, `ODE.charpoly_fderiv_planarCenterField`,
  `ODE.re_eq_zero_of_aeval_charpoly_fderiv_planarCenterField`, `ODE.planarCenterOrbit`,
  `ODE.isGlobalForwardODESol_planarCenterOrbit`, `ODE.norm_planarCenterOrbit`,
  `ODE.not_isGloballyAsymptoticallyStableIn_planarCenterField`.

## References

* Cheng Zhao, Lei Guo, *Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear
  Systems*, arXiv:2010.06864 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set Topology
open scoped InnerProductSpace

/-! ### 1. Affine-Equivariant Transfer of Global Forward Solutions and Global Stability -/

namespace ODE

section AffineTransfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conjugating a global forward ODE solution `x` of `f` on `Set.univ` by a continuous linear
equivalence `e : E ≃L[ℝ] F` yields a global forward ODE solution of `y ↦ e (f (e.symm y))`. -/
theorem IsGlobalForwardODESol.comp_continuousLinearEquiv (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    {x : ℝ → E} (hx : IsGlobalForwardODESol f univ x₀ x) :
    IsGlobalForwardODESol (fun y ↦ e (f (e.symm y))) univ (e x₀) (fun t ↦ e (x t)) :=
  ⟨congrArg e hx.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      (e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)⟩

/-- Equivalence of global forward ODE solutions on `Set.univ` under conjugation by `e : E ≃L[ℝ] F`.
-/
theorem isGlobalForwardODESol_univ_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) (x : ℝ → E) :
    IsGlobalForwardODESol (fun y ↦ e (f (e.symm y))) univ (e x₀) (fun t ↦ e (x t)) ↔
      IsGlobalForwardODESol f univ x₀ x :=
  ⟨fun hy ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hy.comp_continuousLinearEquiv e.symm,
   fun hx ↦ hx.comp_continuousLinearEquiv e⟩

/-- Global forward existence from every initial state is invariant under conjugation by
`e : E ≃L[ℝ] F`. -/
theorem forall_exists_isGlobalForwardODESol_univ_conj_iff (e : E ≃L[ℝ] F) (f : E → E) :
    (∀ y₀ : F, ∃ y : ℝ → F, IsGlobalForwardODESol (fun y ↦ e (f (e.symm y))) univ y₀ y) ↔
      (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) := by
  refine ⟨fun h x₀ ↦ ?_, fun h y₀ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (e x₀)
    exact ⟨fun t ↦ e.symm (y t), by
      simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.apply_symm_apply] using hy.comp_continuousLinearEquiv e.symm⟩
  · obtain ⟨x, hx⟩ := h (e.symm y₀)
    exact ⟨fun t ↦ e (x t), by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx.comp_continuousLinearEquiv e⟩

private lemma isGloballyAsymptoticallyStableIn_univ_conj_of (e : E ≃L[ℝ] F) {f : E → E} {x₀ : E}
    (hf : IsGloballyAsymptoticallyStableIn f univ x₀) :
    IsGloballyAsymptoticallyStableIn (fun y ↦ e (f (e.symm y))) univ (e x₀) := by
  refine ⟨mem_univ _, (isLyapunovStable_conj_iff e f x₀).mpr hf.isLyapunovStable, fun y hy _ ↦ ?_⟩
  have hx : IsGlobalForwardODESol f univ (e.symm (y 0)) (fun t ↦ e.symm (y t)) := by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hy.comp_continuousLinearEquiv e.symm
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (e.continuous.tendsto x₀).comp (hf.2.2 (fun t ↦ e.symm (y t)) hx (mem_univ _))

/-- Global asymptotic stability in `Set.univ` is invariant under conjugation by a continuous linear
equivalence `e : E ≃L[ℝ] F`. -/
theorem isGloballyAsymptoticallyStableIn_univ_conj_iff (e : E ≃L[ℝ] F) (f : E → E) (x₀ : E) :
    IsGloballyAsymptoticallyStableIn (fun y ↦ e (f (e.symm y))) univ (e x₀) ↔
      IsGloballyAsymptoticallyStableIn f univ x₀ :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using
      isGloballyAsymptoticallyStableIn_univ_conj_of e.symm h,
   isGloballyAsymptoticallyStableIn_univ_conj_of e⟩

/-- Equivalence of global forward ODE solutions on `Set.univ` under spatial translation by `x₀`. -/
theorem isGlobalForwardODESol_univ_translate_iff (f : E → E) (x₀ y₀ : E) (y : ℝ → E) :
    IsGlobalForwardODESol (fun z ↦ f (z + x₀)) univ y₀ y ↔
      IsGlobalForwardODESol f univ (y₀ + x₀) (fun t ↦ y t + x₀) :=
  ⟨fun hy ↦ ⟨congrArg (· + x₀) hy.apply_zero, fun _ _ ↦ mem_univ _,
    fun t ht ↦ (hy.hasDerivWithinAt ht).add_const x₀⟩,
   fun hx ↦ ⟨add_right_cancel hx.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ by
    simpa only [add_sub_cancel_right] using (hx.hasDerivWithinAt ht).sub_const x₀⟩⟩

/-- Global forward existence from every initial state is invariant under spatial translation. -/
theorem forall_exists_isGlobalForwardODESol_univ_translate_iff (f : E → E) (x₀ : E) :
    (∀ y₀ : E, ∃ y : ℝ → E, IsGlobalForwardODESol (fun z ↦ f (z + x₀)) univ y₀ y) ↔
      (∀ z₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f univ z₀ x) := by
  refine ⟨fun h z₀ ↦ ?_, fun h y₀ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (z₀ - x₀)
    exact ⟨fun t ↦ y t + x₀, by
      simpa only [sub_add_cancel] using (isGlobalForwardODESol_univ_translate_iff f x₀ _ y).mp hy⟩
  · obtain ⟨x, hx⟩ := h (y₀ + x₀)
    exact ⟨fun t ↦ x t - x₀, (isGlobalForwardODESol_univ_translate_iff f x₀ y₀ _).mpr
      (by simpa only [sub_add_cancel] using hx)⟩

/-- Lyapunov stability at `x₀` is equivalent to Lyapunov stability of the translated field
`z ↦ f (z + x₀)` at `0`. -/
theorem isLyapunovStable_translate_iff (f : E → E) (x₀ : E) :
    IsLyapunovStable (fun z ↦ f (z + x₀)) 0 ↔ IsLyapunovStable f x₀ := by
  refine ⟨fun hf0 ↦ ⟨by simpa using hf0.1, fun ε hε ↦ ?_⟩,
    fun hf ↦ ⟨by simpa using hf.1, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hstab⟩ := hf0.2 ε hε
    refine ⟨δ, hδ, fun T hT x hx hinit t ht ↦ ?_⟩
    have hy : IsLocalForwardODESol (fun z ↦ f (z + x₀)) univ (x 0 - x₀) T (fun s ↦ x s - x₀) :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [sub_add_cancel] using (hx.hasDerivWithinAt hs).sub_const x₀⟩
    simpa only [sub_zero] using hstab T hT (fun s ↦ x s - x₀) hy (by simpa using hinit) t ht
  · obtain ⟨δ, hδ, hstab⟩ := hf.2 ε hε
    refine ⟨δ, hδ, fun T hT y hy hinit t ht ↦ ?_⟩
    have hx : IsLocalForwardODESol f univ (y 0 + x₀) T (fun s ↦ y s + x₀) :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hy.hasDerivWithinAt hs).add_const x₀⟩
    simpa only [add_sub_cancel_right, sub_zero] using
      hstab T hT (fun s ↦ y s + x₀) hx (by simpa using hinit) t ht

/-- Global asymptotic stability of `x₀` in `Set.univ` is equivalent to global asymptotic stability
of `0` in `Set.univ` for the translated field `z ↦ f (z + x₀)`. -/
theorem isGloballyAsymptoticallyStableIn_univ_translate_iff (f : E → E) (x₀ : E) :
    IsGloballyAsymptoticallyStableIn (fun z ↦ f (z + x₀)) univ 0 ↔
      IsGloballyAsymptoticallyStableIn f univ x₀ := by
  refine ⟨fun h ↦ ⟨mem_univ _, (isLyapunovStable_translate_iff f x₀).mp h.isLyapunovStable,
    fun x hx _ ↦ ?_⟩,
    fun h ↦ ⟨mem_univ _, (isLyapunovStable_translate_iff f x₀).mpr h.isLyapunovStable,
    fun y hy _ ↦ ?_⟩⟩
  · have hy : IsGlobalForwardODESol (fun z ↦ f (z + x₀)) univ (x 0 - x₀) (fun t ↦ x t - x₀) :=
      (isGlobalForwardODESol_univ_translate_iff f x₀ (x 0 - x₀) (fun t ↦ x t - x₀)).mpr
        (by simpa only [sub_add_cancel] using hx)
    have hlim := (tendsto_id.add_const x₀).comp (h.2.2 (fun t ↦ x t - x₀) hy (mem_univ _))
    simpa only [Function.comp_def, id_eq, sub_add_cancel, zero_add] using hlim
  · have hx : IsGlobalForwardODESol f univ (y 0 + x₀) (fun t ↦ y t + x₀) :=
      (isGlobalForwardODESol_univ_translate_iff f x₀ (y 0) y).mp hy
    have hlim := (tendsto_id.sub_const x₀).comp (h.2.2 (fun t ↦ y t + x₀) hx (mem_univ _))
    simpa only [Function.comp_def, id_eq, add_sub_cancel_right, sub_self] using hlim

end AffineTransfer

end ODE

/-! ### 2. Coordinate-Free Hurwitz Characterizations in Dimensions One and Two -/

namespace ContinuousLinearMap

section LowDimHurwitz

/-- On `ℝ`, a continuous linear operator `L : ℝ →L[ℝ] ℝ` is Hurwitz stable iff `L 1 < 0`. -/
theorem isHurwitzStable_real_iff (L : ℝ →L[ℝ] ℝ) :
    L.IsHurwitzStable ↔ L 1 < 0 := by
  let b : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
  let M : Matrix (Fin 1) (Fin 1) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hM : M = (L 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [M, b, LinearMap.toMatrix_apply]
  rw [isHurwitzStable_iff, ← LinearMap.charpoly_toMatrix L.toLinearMap b,
    ← Matrix.isHurwitzStable_iff]
  change M.IsHurwitzStable ↔ L 1 < 0
  rw [hM, Matrix.isHurwitzStable_smul_one_iff]

/-- On a one-dimensional real normed space `E`, `L : E →L[ℝ] E` is Hurwitz stable if and only if
`LinearMap.trace ℝ E L.toLinearMap < 0`. -/
theorem isHurwitzStable_iff_trace_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) (L : E →L[ℝ] E) :
    L.IsHurwitzStable ↔ LinearMap.trace ℝ E L.toLinearMap < 0 := by
  let b : Module.Basis (Fin 1) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  let M : Matrix (Fin 1) (Fin 1) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have htr : LinearMap.trace ℝ E L.toLinearMap = M 0 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b L.toLinearMap]; simp [M, Matrix.trace]
  rw [isHurwitzStable_iff, ← LinearMap.charpoly_toMatrix L.toLinearMap b,
    ← Matrix.isHurwitzStable_iff]
  change M.IsHurwitzStable ↔ LinearMap.trace ℝ E L.toLinearMap < 0
  rw [hM, Matrix.isHurwitzStable_smul_one_iff, htr]

/-- **Coordinate-free planar Routh–Hurwitz characterization**: on any two-dimensional real normed
space `E`, `L : E →L[ℝ] E` is Hurwitz stable if and only if
`LinearMap.trace ℝ E L.toLinearMap < 0` and `0 < LinearMap.det L.toLinearMap`. -/
theorem isHurwitzStable_iff_trace_neg_and_det_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (L : E →L[ℝ] E) :
    L.IsHurwitzStable ↔
      LinearMap.trace ℝ E L.toLinearMap < 0 ∧ 0 < LinearMap.det L.toLinearMap := by
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  rw [isHurwitzStable_iff, ← LinearMap.charpoly_toMatrix L.toLinearMap b,
    ← Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_fin_two_iff,
    ← LinearMap.trace_eq_matrix_trace ℝ b L.toLinearMap, LinearMap.det_toMatrix b L.toLinearMap]

/-- On `EuclideanSpace ℝ ι`, `L` is Hurwitz stable if and only if its matrix with respect to the
standard orthonormal basis `EuclideanSpace.basisFun ι ℝ` is Hurwitz stable. -/
theorem isHurwitzStable_euclideanSpace_iff_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    L.IsHurwitzStable ↔
      (LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis L.toLinearMap).IsHurwitzStable := by
  rw [isHurwitzStable_iff, ← LinearMap.charpoly_toMatrix L.toLinearMap
    (EuclideanSpace.basisFun ι ℝ).toBasis, Matrix.isHurwitzStable_iff]

/-- On `EuclideanSpace ℝ (Fin 2)`, `L` is Hurwitz stable if and only if the `2 × 2` matrix of `L`
in the standard orthonormal basis has strictly negative trace and strictly positive determinant. -/
theorem isHurwitzStable_euclideanSpace_fin_two_iff
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L.IsHurwitzStable ↔
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap).trace < 0 ∧
      0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap).det := by
  rw [isHurwitzStable_euclideanSpace_iff_toMatrix, Matrix.isHurwitzStable_fin_two_iff]

end LowDimHurwitz

end ContinuousLinearMap

/-! ### 3. Unconditional One-Dimensional Markus–Yamabe Theorem -/

namespace ODE

section SharedHelpers

private lemma locallyLipschitzOn_univ_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    (hf : ContDiff ℝ 1 f) : LocallyLipschitzOn univ f := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

private lemma tendsto_mul_exp_neg_atTop (A : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * t)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(μ * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
  simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds.mul hexp

end SharedHelpers

section OneDimMarkusYamabe

/-- A function `f : ℝ → ℝ` with `deriv f x < 0` everywhere is strictly decreasing. -/
theorem strictAnti_of_deriv_neg {f : ℝ → ℝ} (hderiv : ∀ x : ℝ, deriv f x < 0) : StrictAnti f :=
  _root_.strictAnti_of_deriv_neg hderiv

/-- Global injectivity of a function `f : ℝ → ℝ` with strictly negative derivative everywhere
(without assuming an equilibrium). -/
theorem injective_of_deriv_neg {f : ℝ → ℝ} (hderiv : ∀ x : ℝ, deriv f x < 0) :
    Function.Injective f :=
  (strictAnti_of_deriv_neg hderiv).injective

private lemma mul_sub_apply_nonpos_of_strictAnti {f : ℝ → ℝ} {x_star : ℝ}
    (hanti : StrictAnti f) (hf_eq : f x_star = 0) (z : ℝ) :
    2 * (z - x_star) * f z ≤ 0 := by
  rcases lt_trichotomy z x_star with hlt | rfl | hgt
  · have hfz : 0 < f z := by rw [← hf_eq]; exact hanti hlt
    nlinarith
  · simp [hf_eq]
  · have hfz : f z < 0 := by rw [← hf_eq]; exact hanti hgt
    nlinarith

private lemma mul_sub_apply_le_neg_mul_sq_on_Icc {f : ℝ → ℝ} {x_star R c : ℝ}
    (hf : Differentiable ℝ f) (hf_eq : f x_star = 0)
    (hbound : ∀ ξ ∈ Icc (x_star - R) (x_star + R), deriv f ξ ≤ -c)
    {z : ℝ} (hz : z ∈ Icc (x_star - R) (x_star + R)) (hR : 0 ≤ R) :
    (z - x_star) * f z ≤ -c * (z - x_star) ^ 2 := by
  rcases lt_trichotomy z x_star with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      hf.continuous.continuousOn (fun s _ ↦ (hf s).hasDerivAt)
    have hξK : ξ ∈ Icc (x_star - R) (x_star + R) :=
      ⟨hz.1.trans hξ.1.le, hξ.2.le.trans (by linarith)⟩
    have hfz : f z = deriv f ξ * (z - x_star) := by
      have h1 := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
      rw [hf_eq] at h1; linarith
    rw [hfz]; nlinarith [hbound ξ hξK, sq_nonneg (z - x_star)]
  · simp [hf_eq]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      hf.continuous.continuousOn (fun s _ ↦ (hf s).hasDerivAt)
    have hξK : ξ ∈ Icc (x_star - R) (x_star + R) :=
      ⟨(by linarith : x_star - R ≤ x_star).trans hξ.1.le, hξ.2.le.trans hz.2⟩
    have hfz : f z = deriv f ξ * (z - x_star) := by
      have h1 := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope
      rw [hf_eq] at h1; linarith
    rw [hfz]; nlinarith [hbound ξ hξK, sq_nonneg (z - x_star)]

/-- **Unconditional One-Dimensional Markus–Yamabe Theorem on `ℝ`**: if `f : ℝ → ℝ` is `C¹`,
`f x_star = 0`, and `deriv f x < 0` for all `x : ℝ`, then every initial condition `x₀ : ℝ` admits a
global forward ODE solution on `[0, ∞)` and `x_star` is globally asymptotically stable in `Set.univ`
for `f`. -/
theorem markus_yamabe_real {f : ℝ → ℝ} {x_star : ℝ}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0) (hderiv : ∀ x : ℝ, deriv f x < 0) :
    (∀ x₀ : ℝ, ∃ x : ℝ → ℝ, IsGlobalForwardODESol f univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f univ x_star := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hanti : StrictAnti f := strictAnti_of_deriv_neg hderiv
  have hlip : LocallyLipschitzOn univ f := locallyLipschitzOn_univ_of_contDiff hf
  let V : ℝ → ℝ := fun z ↦ (z - x_star) ^ 2
  let V' : ℝ → ℝ →L[ℝ] ℝ := fun z ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * (z - x_star))
  have hV' : ∀ z : ℝ, HasFDerivAt V (V' z) z := fun z ↦ by
    have hmul : HasDerivAt (fun w : ℝ ↦ (w - x_star) * (w - x_star)) (2 * (z - x_star)) z :=
      (((hasDerivAt_id' z).sub_const x_star).fun_mul
        ((hasDerivAt_id' z).sub_const x_star)).congr_deriv (by ring)
    simpa only [V, sq] using hmul.hasFDerivAt
  have hdiss : ∀ z : ℝ, V' z (f z) ≤ 0 := fun z ↦ by
    simpa only [V', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm (f z),
      ← mul_assoc] using mul_sub_apply_nonpos_of_strictAnti hanti hf_eq z
  have hV_mono_Icc : ∀ {T : ℝ} {x : ℝ → ℝ}, IsLocalForwardODESol f univ (x 0) T x →
      ∀ t ∈ Icc 0 T, |x t - x_star| ≤ |x 0 - x_star| := fun {T x} hx t ht ↦ by
    have hcomp : ContinuousOn (V ∘ x) (Icc 0 T) :=
      (continuous_id.sub continuous_const |>.pow 2).comp_continuousOn hx.continuousOn
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcomp
      (fun s hs ↦ (hV' (x s)).comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs))
      (fun s _ ↦ by simpa using hdiss (x s)) ht
    simp only [Function.comp_apply, V, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle
  refine ⟨fun x₀ ↦ ?_, mem_univ _, ⟨hf_eq, fun ε hε ↦ ⟨ε, hε, fun T _ x hx hinit t ht ↦ ?_⟩⟩,
    fun x hx _ ↦ ?_⟩
  · let R : ℝ := |x₀ - x_star|
    obtain ⟨x, hx, _, _, _⟩ := exists_globalForwardODESol_of_lyapunov_hasFDerivAt
      isOpen_univ hlip (isCompact_Icc (a := x_star - R) (b := x_star + R)) (subset_univ _)
      (mem_univ x₀) (fun z hz ↦ by
        have hle : |z - x_star| ≤ R := by
          simpa only [V, R, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hz.2
        exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩)
      (fun z _ ↦ hV' z) (fun z _ ↦ hdiss z)
    exact ⟨x, hx⟩
  · simpa only [Real.norm_eq_abs] using
      (hV_mono_Icc hx t ht).trans_lt (by simpa only [Real.norm_eq_abs] using hinit)
  · let R : ℝ := |x 0 - x_star|
    have hR : 0 ≤ R := abs_nonneg _
    let K : Set ℝ := Icc (x_star - R) (x_star + R)
    have hK_ne : K.Nonempty := ⟨x_star, by dsimp [K]; constructor <;> linarith⟩
    have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ by
      have habs := hV_mono_Icc (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    obtain ⟨z_max, _, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hK_ne (hf.continuous_deriv le_rfl).continuousOn
    let c : ℝ := -deriv f z_max
    have hc : 0 < c := neg_pos.mpr (hderiv z_max)
    have hbound : ∀ ξ ∈ K, deriv f ξ ≤ -c := fun ξ hξ ↦ by dsimp [c]; rw [neg_neg]; exact hmax hξ
    have hV_cont : ContinuousOn (V ∘ x) (Ici 0) :=
      (continuous_id.sub continuous_const |>.pow 2).comp_continuousOn hx.continuousOn
    have hV_deriv : ∀ s ∈ Ici 0,
        HasDerivWithinAt (V ∘ x) (2 * (x s - x_star) * f (x s)) (Ici s) s := fun s hs ↦ by
      simpa only [V', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm (f (x s)),
        ← mul_assoc] using (hV' (x s)).comp_hasDerivWithinAt s (hx.hasDerivWithinAt_Ici hs)
    have hV_dec : ∀ s ∈ Ici 0, 2 * (x s - x_star) * f (x s) ≤ -(2 * c) * (V ∘ x) s := fun s hs ↦ by
      have hmvt := mul_sub_apply_le_neg_mul_sq_on_Icc hdiff hf_eq hbound (hxK s hs) hR
      dsimp [V]; linarith
    have hlim_sq : Tendsto (fun t : ℝ ↦ (x t - x_star) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_mul_exp_neg_atTop (V (x 0)) (by positivity : 0 < 2 * c))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa only [Function.comp_apply, V, sub_zero, neg_mul] using
        TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_dec ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

private noncomputable def cleRealOfFinrankOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) : ℝ ≃L[ℝ] E :=
  ((Module.Basis.singleton (Fin 1) ℝ).equiv
    (Module.finBasisOfFinrankEq ℝ E hdim) (Equiv.refl (Fin 1))).toContinuousLinearEquiv

private lemma deriv_conj_cleRealOfFinrankOne_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) {f : E → E} (hf : ContDiff ℝ 1 f)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) (s : ℝ) :
    let e := cleRealOfFinrankOne hdim
    deriv (fun r ↦ e.symm (f (e r))) s < 0 := by
  intro e
  let g : ℝ → ℝ := fun r ↦ e.symm (f (e r))
  have hf_diff : DifferentiableAt ℝ f (e s) := (hf.differentiable one_ne_zero) (e s)
  have hg_fderiv : HasFDerivAt g
      ((e.symm : E →L[ℝ] ℝ).comp ((fderiv ℝ f (e s)).comp (e : ℝ →L[ℝ] E))) s :=
    e.symm.hasFDerivAt.comp s (hf_diff.hasFDerivAt.comp s e.hasFDerivAt)
  have hghurw :
      ((e.symm : E →L[ℝ] ℝ).comp ((fderiv ℝ f (e s)).comp (e : ℝ →L[ℝ] E))).IsHurwitzStable := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      (ContinuousLinearMap.isHurwitzStable_conj_iff e.symm (fderiv ℝ f (e s))).mpr (hhurw (e s))
  rw [hg_fderiv.hasDerivAt.deriv]
  exact (ContinuousLinearMap.isHurwitzStable_real_iff _).mp hghurw

/-- Global injectivity of any `C¹` map `f : E → E` with Hurwitz-stable derivative everywhere on a
one-dimensional real normed space `E` (without assuming an equilibrium). -/
theorem injective_of_isHurwitzStable_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) {f : E → E} (hf : ContDiff ℝ 1 f)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) : Function.Injective f := by
  let e := cleRealOfFinrankOne hdim
  let g : ℝ → ℝ := fun s ↦ e.symm (f (e s))
  have hginj : Function.Injective g :=
    injective_of_deriv_neg (deriv_conj_cleRealOfFinrankOne_neg hdim hf hhurw)
  intro x₁ x₂ hfx
  have hg_eq : g (e.symm x₁) = g (e.symm x₂) := by
    dsimp [g]; rw [e.apply_symm_apply, e.apply_symm_apply, hfx]
  exact e.symm.injective (hginj hg_eq)

/-- **Coordinate-Free One-Dimensional Markus–Yamabe Theorem**: on any real normed space `E` with
`Module.finrank ℝ E = 1`, if `f : E → E` is `C¹`, `f x_star = 0`, and `fderiv ℝ f x` is Hurwitz
stable for all `x : E`, then every initial state `x₀ : E` admits a global forward ODE solution on
`[0, ∞)` and `x_star` is globally asymptotically stable in `Set.univ` for `f`. -/
theorem markus_yamabe_finrank_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 1) {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) :
    (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f univ x_star := by
  let e := cleRealOfFinrankOne hdim
  let g : ℝ → ℝ := fun s ↦ e.symm (f (e s))
  have hg : ContDiff ℝ 1 g := e.symm.contDiff.comp (hf.comp e.contDiff)
  have hg_eq : g (e.symm x_star) = 0 := by dsimp [g]; rw [e.apply_symm_apply, hf_eq, map_zero]
  obtain ⟨hg_ex, hg_stab⟩ :=
    markus_yamabe_real hg hg_eq (deriv_conj_cleRealOfFinrankOne_neg hdim hf hhurw)
  exact ⟨by simpa only [g, ContinuousLinearEquiv.apply_symm_apply] using
      (forall_exists_isGlobalForwardODESol_univ_conj_iff e g).mpr hg_ex,
    by simpa only [g, ContinuousLinearEquiv.apply_symm_apply] using
      (isGloballyAsymptoticallyStableIn_univ_conj_iff e g (e.symm x_star)).mpr hg_stab⟩

end OneDimMarkusYamabe

/-! ### 4. Coercive Symmetric-Jacobian Global Stability (Krasovskii–Hadamard) -/

section KrasovskiiHadamard

/-- **Uniform dissipative monotonicity under coercive symmetric Jacobian**: on any real inner
product space `E`, if `f : E → E` is Fréchet differentiable everywhere and
`⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2` for all `x, v : E`, then
`⟪x - y, f x - f y⟫_ℝ ≤ -c * ‖x - y‖ ^ 2` for all `x, y : E`. -/
theorem inner_sub_apply_le_neg_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {c : ℝ} (hf : Differentiable ℝ f)
    (hcoerc : ∀ x v : E, ⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2) (x y : E) :
    ⟪x - y, f x - f y⟫_ℝ ≤ -c * ‖x - y‖ ^ 2 := by
  let v : E := x - y
  let φ : ℝ → ℝ := fun s ↦ ⟪v, f (y + s • v)⟫_ℝ
  have hφ : ∀ s : ℝ, HasDerivAt φ ⟪v, fderiv ℝ f (y + s • v) v⟫_ℝ s := fun s ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ y + r • v) v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add y
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (y + r • v)) (fderiv ℝ f (y + s • v) v) s :=
      (hf (y + s • v)).hasFDerivAt.comp_hasDerivAt s hline
    exact ((hasDerivAt_const s v).inner ℝ hcomp).congr_deriv
      (by simp only [inner_zero_left, add_zero])
  obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ ⟪v, fderiv ℝ f (y + s • v) v⟫_ℝ) zero_lt_one
    (fun s _ ↦ (hφ s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ s)
  have hdiff_φ : φ 1 - φ 0 = ⟪x - y, f x - f y⟫_ℝ := by
    dsimp [φ, v]; rw [one_smul, zero_smul, add_zero, add_sub_cancel, ← inner_sub_right]
  rw [sub_zero, div_one, hdiff_φ] at hslope
  rw [← hslope]
  exact hcoerc (y + ξ • v) v

/-- **Hadamard global injectivity for coercive symmetric Jacobians**: if `f : E → E` is Fréchet
differentiable everywhere on a real inner product space `E`, `0 < c`, and
`⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2` for all `x, v : E`, then `f` is globally injective. -/
theorem injective_of_inner_fderiv_le_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {c : ℝ} (hf : Differentiable ℝ f) (hc : 0 < c)
    (hcoerc : ∀ x v : E, ⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2) :
    Function.Injective f := by
  intro x y hxy
  have hle := inner_sub_apply_le_neg_mul_norm_sq hf hcoerc x y
  rw [hxy, sub_self, inner_zero_right] at hle
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- **Krasovskii–Hadamard global exponential trajectory contraction**: on any real inner product
space `E`, if `f : E → E` is Fréchet differentiable everywhere with `f x_star = 0` and
`⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2` for all `x, v : E`, then every global forward ODE solution
`x` of `f` satisfies `‖x t - x_star‖ ≤ Real.exp (-c * t) * ‖x 0 - x_star‖` for all `t ≥ 0`. -/
theorem norm_sub_le_exp_mul_of_inner_fderiv_le_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} {x_star x₀ : E} {c : ℝ} {x : ℝ → E}
    (hf : Differentiable ℝ f) (hf_eq : f x_star = 0)
    (hcoerc : ∀ z v : E, ⟪v, fderiv ℝ f z v⟫_ℝ ≤ -c * ‖v‖ ^ 2)
    (hx : IsGlobalForwardODESol f univ x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - x_star‖ ≤ Real.exp (-c * t) * ‖x 0 - x_star‖ := by
  let W : ℝ → ℝ := fun s ↦ ‖x s - x_star‖ ^ 2
  have hW_cont : ContinuousOn W (Ici 0) :=
    ((hx.continuousOn.sub continuousOn_const).norm).pow 2
  have hW_deriv : ∀ s ∈ Ici 0, HasDerivWithinAt W (2 * ⟪x s - x_star, f (x s)⟫_ℝ) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_norm_sq ((hx.hasDerivWithinAt_Ici hs).sub_const x_star)
  have hW_ineq : ∀ s ∈ Ici 0, 2 * ⟪x s - x_star, f (x s)⟫_ℝ ≤ -(2 * c) * W s := fun s _ ↦ by
    have hmon := inner_sub_apply_le_neg_mul_norm_sq hf hcoerc (x s) x_star
    rw [hf_eq, sub_zero] at hmon
    dsimp [W]; linarith
  have hle := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq ht
  rw [sub_zero] at hle
  have hsq : ‖x t - x_star‖ ^ 2 ≤ (Real.exp (-c * t) * ‖x 0 - x_star‖) ^ 2 := by
    refine hle.trans_eq ?_
    dsimp [W]
    rw [mul_pow, ← Real.exp_natCast_mul,
      show (2 : ℕ) * (-c * t) = -((2 * c) * t) by push_cast; ring, mul_comm]
  have hrhs_nn : 0 ≤ Real.exp (-c * t) * ‖x 0 - x_star‖ := by positivity
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsq

/-- **Krasovskii–Hadamard Coercive Markus–Yamabe Theorem**: on any finite-dimensional real inner
product space `E`, if `f : E → E` is `C¹`, `f x_star = 0`, `0 < c`, and
`⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2` for all `x, v : E`, then every initial state `x₀ : E`
admits a global forward ODE solution on `[0, ∞)` and `x_star` is globally asymptotically stable in
`Set.univ` for `f`. -/
theorem markus_yamabe_of_inner_fderiv_le_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E} {c : ℝ}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0) (hc : 0 < c)
    (hcoerc : ∀ x v : E, ⟪v, fderiv ℝ f x v⟫_ℝ ≤ -c * ‖v‖ ^ 2) :
    (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f univ x_star := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hlip : LocallyLipschitzOn univ f := locallyLipschitzOn_univ_of_contDiff hf
  let V : E → ℝ := fun z ↦ ‖z - x_star‖ ^ 2
  have hV_cont : ContinuousOn V univ :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have hVd : ∀ z : E, 2 * ⟪z - x_star, f z⟫_ℝ ≤ 0 := fun z ↦ by
    have hmon := inner_sub_apply_le_neg_mul_norm_sq hdiff hcoerc z x_star
    rw [hf_eq, sub_zero] at hmon
    have hnn : 0 ≤ c * ‖z - x_star‖ ^ 2 := by positivity
    linarith
  refine ⟨fun x₀ ↦ ?_, mem_univ _, ⟨hf_eq, fun ε hε ↦ ⟨ε, hε, fun T _ x hx hinit t ht ↦ ?_⟩⟩,
    fun x hx _ ↦ ?_⟩
  · let R : ℝ := ‖x₀ - x_star‖
    obtain ⟨x, hx, _, _, _⟩ := exists_globalForwardODESol_of_lyapunov_deriv_nonpos
      isOpen_univ hlip (isCompact_closedBall x_star R) (subset_univ _) (mem_univ x₀) hV_cont
      (fun z hz ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have hle : ‖z - x_star‖ ^ 2 ≤ R ^ 2 := hz.2
        have hR : 0 ≤ R := norm_nonneg (x₀ - x_star)
        simpa only [Real.sqrt_sq (norm_nonneg (z - x_star)), Real.sqrt_sq hR] using
          Real.sqrt_le_sqrt hle)
      (fun T _ x hx s hs ↦ ⟨2 * ⟪x s - x_star, f (x s)⟫_ℝ,
        hasDerivWithinAt_norm_sq ((hx.hasDerivWithinAt_Ici hs).sub_const x_star), hVd (x s)⟩)
    exact ⟨x, hx⟩
  · have hcomp : ContinuousOn (V ∘ x) (Icc 0 T) :=
      ((hx.continuousOn.sub continuousOn_const).norm).pow 2
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcomp
      (fun s hs ↦ hasDerivWithinAt_norm_sq ((hx.hasDerivWithinAt_Ici hs).sub_const x_star))
      (fun s _ ↦ by simpa using hVd (x s)) ht
    simp only [Function.comp_apply, V, zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    have hn : ‖x t - x_star‖ ≤ ‖x 0 - x_star‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
    exact hn.trans_lt hinit
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_exp_neg_atTop ‖x 0 - x_star‖ hc)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [mul_comm]
    exact norm_sub_le_exp_mul_of_inner_fderiv_le_neg hdiff hf_eq hcoerc hx ht

end KrasovskiiHadamard

/-! ### 5. Dimension and Hypothesis Sharpness Counterexamples -/

section EuclideanHelpers

private noncomputable def euclCoordCLM (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private lemma euclCoordCLM_apply {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclCoordCLM n j x = x j := rfl

private lemma contDiff_euclideanSpace_of_coord {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ i : Fin n, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ F x i)) :
    ContDiff ℝ 1 F := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : F = fun x ↦ e.symm (fun i ↦ F x i) := funext fun x ↦ by ext i; rfl
  rw [hcomp]
  exact e.symm.contDiff.comp (contDiff_pi.mpr hcoord)

private lemma charpoly_fderiv_euclideanSpace_of_coord {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ i : Fin n, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ F z i)
      (∑ j : Fin n, M i j • euclCoordCLM n j) x) :
    ((fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).charpoly = M.charpoly := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦ F z i)
      (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin n, M i j • euclCoordCLM n j) x :=
    hasFDerivAt_pi.mpr hcoord
  have hcomp := e.symm.hasFDerivAt.comp x hpi
  have hf_eq : (e.symm ∘ fun z : EuclideanSpace ℝ (Fin n) ↦ fun i : Fin n ↦ F z i) = F :=
    funext fun z ↦ by ext i; rfl
  rw [hf_eq] at hcomp
  have hfderiv : HasFDerivAt F
      ((e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((LinearMap.toContinuousLinearMap M.mulVecLin).comp
          (e : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)))) x :=
    hcomp.congr_fderiv (by ext v i; simp [e, euclCoordCLM, Matrix.mulVec, dotProduct])
  rw [hfderiv.fderiv]
  simpa only [ContinuousLinearEquiv.symm_symm] using
    (ContinuousLinearMap.charpoly_conj e.symm (LinearMap.toContinuousLinearMap M.mulVecLin)).trans
      (Matrix.charpoly_toContinuousLinearMap_mulVecLin M)

private lemma isGlobalForwardODESol_euclideanSpace_of_coord {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ γ s i) (F (γ t) i) (Ici 0) t) :
    IsGlobalForwardODESol F univ (γ 0) γ := by
  refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hsum : HasDerivWithinAt
      (fun s : ℝ ↦ ∑ i ∈ Finset.univ, γ s i • e.symm (Pi.single i 1))
      (∑ i ∈ Finset.univ, F (γ t) i • e.symm (Pi.single i 1)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hcoord t ht i).smul_const (e.symm (Pi.single i 1))
  have hvec : ∀ v : EuclideanSpace ℝ (Fin n),
      ∑ i ∈ Finset.univ, v i • e.symm (Pi.single i 1) = v :=
    fun v ↦ by ext j; simp [e, Pi.single_apply]
  exact (hsum.congr (fun s _ ↦ (hvec (γ s)).symm) (hvec (γ t)).symm).congr_deriv (hvec (F (γ t)))

private lemma not_tendsto_zero_of_tendsto_norm_atTop
    {E : Type*} [NormedAddCommGroup E] {γ : ℝ → E}
    (h : Tendsto (fun t : ℝ ↦ ‖γ t‖) atTop atTop) :
    ¬ Tendsto γ atTop (𝓝 0) := by
  intro h0
  have hnorm0 : Tendsto (fun t : ℝ ↦ ‖γ t‖) atTop (𝓝 0) := by simpa only [norm_zero] using h0.norm
  obtain ⟨t, ht1, ht2⟩ :=
    ((h.eventually_ge_atTop 1).and (hnorm0.eventually (gt_mem_nhds zero_lt_one))).exists
  linarith

end EuclideanHelpers

section CimaCounterexample

/-- **Cima–van den Essen–Gasull–Hubbers–Mañosas three-dimensional polynomial vector field**
(*Adv. Math.* 131 (1997), 453–457):
`x ↦ ![-x 0 + x 2 * (x 0 + x 1 * x 2) ^ 2, -x 1 - (x 0 + x 1 * x 2) ^ 2, -x 2]` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cimaThreeDimField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 0 + x 2 * (x 0 + x 1 * x 2) ^ 2, -x 1 - (x 0 + x 1 * x 2) ^ 2, -x 2]

/-- Defining equation for `ODE.cimaThreeDimField`. -/
theorem cimaThreeDimField_def (x : EuclideanSpace ℝ (Fin 3)) :
    cimaThreeDimField x =
      WithLp.toLp 2 ![-x 0 + x 2 * (x 0 + x 1 * x 2) ^ 2, -x 1 - (x 0 + x 1 * x 2) ^ 2, -x 2] := rfl

@[simp, grind =] theorem cimaThreeDimField_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cimaThreeDimField x 0 = -x 0 + x 2 * (x 0 + x 1 * x 2) ^ 2 := rfl

@[simp, grind =] theorem cimaThreeDimField_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    cimaThreeDimField x 1 = -x 1 - (x 0 + x 1 * x 2) ^ 2 := rfl

@[simp, grind =] theorem cimaThreeDimField_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    cimaThreeDimField x 2 = -x 2 := rfl

/-- The origin `0` is an equilibrium of `ODE.cimaThreeDimField`. -/
@[simp, grind =] theorem cimaThreeDimField_zero : cimaThreeDimField 0 = 0 := by
  ext i; fin_cases i <;> simp [cimaThreeDimField_def]

/-- `ODE.cimaThreeDimField` is continuously differentiable (`C¹`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_cimaThreeDimField : ContDiff ℝ 1 cimaThreeDimField := by
  refine contDiff_euclideanSpace_of_coord fun i ↦ ?_
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := (euclCoordCLM 3 0).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := (euclCoordCLM 3 1).contDiff
  have hp2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := (euclCoordCLM 3 2).contDiff
  fin_cases i
  · exact hp0.neg.add (hp2.mul ((hp0.add (hp1.mul hp2)).pow 2))
  · exact hp1.neg.sub ((hp0.add (hp1.mul hp2)).pow 2)
  · exact hp2.neg

private noncomputable def cimaJacobianMatrix (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let u := x 0 + x 1 * x 2
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 + 2 * x 2 * u | 0, 1 => 2 * x 2 ^ 2 * u | 0, 2 => u ^ 2 + 2 * x 1 * x 2 * u
    | 1, 0 => -2 * u | 1, 1 => -1 - 2 * x 2 * u | 1, 2 => -2 * x 1 * u
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -1

private lemma hasFDerivAt_cimaThreeDimField_coord (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ cimaThreeDimField z i)
      (∑ j : Fin 3, cimaJacobianMatrix x i j • euclCoordCLM 3 j) x := by
  let p0 := euclCoordCLM 3 0; let p1 := euclCoordCLM 3 1; let p2 := euclCoordCLM 3 2
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) p0 x := p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) p1 x := p1.hasFDerivAt
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) p2 x := p2.hasFDerivAt
  have hdu : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 + z 1 * z 2)
      (p0 + (x 1 • p2 + x 2 • p1)) x := hd0.add (hd1.fun_mul hd2)
  have hdu2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0 + z 1 * z 2) ^ 2)
      ((x 0 + x 1 * x 2) • (p0 + (x 1 • p2 + x 2 • p1)) +
        (x 0 + x 1 * x 2) • (p0 + (x 1 • p2 + x 2 • p1))) x := by
    simpa only [sq] using hdu.fun_mul hdu
  fin_cases i
  · refine (hd0.neg.add (hd2.fun_mul hdu2)).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, cimaJacobianMatrix, p0, p1, p2, euclCoordCLM_apply]; ring
  · refine (hd1.neg.sub hdu2).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, cimaJacobianMatrix, p0, p1, p2, euclCoordCLM_apply]; ring
  · refine hd2.neg.congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three, cimaJacobianMatrix, p2, euclCoordCLM_apply]

/-- At every `x : EuclideanSpace ℝ (Fin 3)`, the characteristic polynomial of
`fderiv ℝ cimaThreeDimField x` is `(X + 1) ^ 3`. -/
theorem charpoly_fderiv_cimaThreeDimField (x : EuclideanSpace ℝ (Fin 3)) :
    ((fderiv ℝ cimaThreeDimField x : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).charpoly = (X + 1) ^ 3 := by
  rw [charpoly_fderiv_euclideanSpace_of_coord (hasFDerivAt_cimaThreeDimField_coord x),
    Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [cimaJacobianMatrix, Matrix.of_apply, map_add, map_sub, map_mul, map_pow, map_neg,
    map_one, map_zero, map_ofNat]
  ring

/-- The Jacobian `fderiv ℝ cimaThreeDimField x` is Hurwitz stable at every point
`x : EuclideanSpace ℝ (Fin 3)` (all complex eigenvalues equal `-1 < 0`). -/
theorem isHurwitzStable_fderiv_cimaThreeDimField (x : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ cimaThreeDimField x).IsHurwitzStable := by
  rw [ContinuousLinearMap.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_fderiv_cimaThreeDimField x, map_pow, map_add, aeval_X, map_one,
    pow_eq_zero_iff'] at hz
  rw [eq_neg_of_add_eq_zero_left hz.1]; norm_num

/-- Explicit unbounded solution curve `t ↦ ![18 * exp t, -12 * exp (2 * t), exp (-t)]` for
`ODE.cimaThreeDimField`. -/
noncomputable def cimaRunawayCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![18 * Real.exp t, -12 * Real.exp (2 * t), Real.exp (-t)]

/-- Defining equation for `ODE.cimaRunawayCurve`. -/
theorem cimaRunawayCurve_def (t : ℝ) :
    cimaRunawayCurve t =
      WithLp.toLp 2 ![18 * Real.exp t, -12 * Real.exp (2 * t), Real.exp (-t)] := rfl

@[simp, grind =] theorem cimaRunawayCurve_apply_zero (t : ℝ) :
    cimaRunawayCurve t 0 = 18 * Real.exp t := rfl

@[simp, grind =] theorem cimaRunawayCurve_apply_one (t : ℝ) :
    cimaRunawayCurve t 1 = -12 * Real.exp (2 * t) := rfl

@[simp, grind =] theorem cimaRunawayCurve_apply_two (t : ℝ) :
    cimaRunawayCurve t 2 = Real.exp (-t) := rfl

/-- `ODE.cimaRunawayCurve` is a global forward ODE solution of `ODE.cimaThreeDimField` on `[0, ∞)`.
-/
theorem isGlobalForwardODESol_cimaRunawayCurve :
    IsGlobalForwardODESol cimaThreeDimField univ (cimaRunawayCurve 0) cimaRunawayCurve := by
  refine isGlobalForwardODESol_euclideanSpace_of_coord fun t _ i ↦ ?_
  have hexp2 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_sq : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_prod : Real.exp (-t) * Real.exp (2 * t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  fin_cases i
  · refine (((Real.hasDerivAt_exp t).const_mul 18).hasDerivWithinAt).congr_deriv ?_
    simp only [Fin.zero_eta, cimaThreeDimField_apply_zero, cimaRunawayCurve_apply_zero,
      cimaRunawayCurve_apply_one, cimaRunawayCurve_apply_two]
    calc 18 * Real.exp t
        = -18 * Real.exp t + 36 * (Real.exp (-t) * Real.exp (2 * t)) := by rw [hexp_prod]; ring
      _ = -18 * Real.exp t + Real.exp (-t) * (6 * Real.exp t) ^ 2 := by
            rw [mul_pow, hexp_sq]; ring
      _ = -(18 * Real.exp t) +
            Real.exp (-t) * (18 * Real.exp t + -12 * Real.exp (2 * t) * Real.exp (-t)) ^ 2 := by
            rw [mul_assoc (-12), hexp2]; ring
  · have hd2 : HasDerivAt (fun s : ℝ ↦ -12 * Real.exp (2 * s)) (-24 * Real.exp (2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact (((Real.hasDerivAt_exp (2 * t)).comp t hlin).const_mul (-12)).congr_deriv (by ring)
    refine hd2.hasDerivWithinAt.congr_deriv ?_
    simp only [Fin.mk_one, cimaThreeDimField_apply_one, cimaRunawayCurve_apply_zero,
      cimaRunawayCurve_apply_one, cimaRunawayCurve_apply_two]
    calc -24 * Real.exp (2 * t)
        = 12 * Real.exp (2 * t) - (6 * Real.exp t) ^ 2 := by rw [mul_pow, hexp_sq]; ring
      _ = -(-12 * Real.exp (2 * t)) -
            (18 * Real.exp t + -12 * Real.exp (2 * t) * Real.exp (-t)) ^ 2 := by
            rw [mul_assoc (-12), hexp2]; ring
  · have hdn : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
    exact hdn.hasDerivWithinAt

/-- The Euclidean norm `‖cimaRunawayCurve t‖` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_norm_cimaRunawayCurve_atTop :
    Tendsto (fun t : ℝ ↦ ‖cimaRunawayCurve t‖) atTop atTop := by
  refine tendsto_atTop_mono (fun t ↦ ?_)
    (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 18))
  have hle : ‖cimaRunawayCurve t 0‖ ≤ ‖cimaRunawayCurve t‖ :=
    PiLp.norm_apply_le (cimaRunawayCurve t) 0
  rw [cimaRunawayCurve_apply_zero, Real.norm_of_nonneg (by positivity)] at hle
  exact hle

/-- **Dimension `n = 3` sharpness of the Markus–Yamabe conjecture**: `ODE.cimaThreeDimField` is
`C¹`, fixes `0`, and has Hurwitz-stable Jacobian everywhere, yet `0` is not globally asymptotically
stable in `Set.univ`. -/
theorem not_isGloballyAsymptoticallyStableIn_cimaThreeDimField :
    ¬ IsGloballyAsymptoticallyStableIn cimaThreeDimField univ 0 := fun hstab ↦
  not_tendsto_zero_of_tendsto_norm_atTop tendsto_norm_cimaRunawayCurve_atTop
    (hstab.2.2 cimaRunawayCurve isGlobalForwardODESol_cimaRunawayCurve (mem_univ _))

end CimaCounterexample

section PlanarSharpness

/-- **Planar exponential drift vector field**: `x ↦ ![-exp (x 0), -exp (x 1)]` on
`EuclideanSpace ℝ (Fin 2)`, demonstrating sharpness of the equilibrium hypothesis `f x_star = 0`.
-/
noncomputable def planarExpDriftField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.exp (x 0), -Real.exp (x 1)]

/-- Defining equation for `ODE.planarExpDriftField`. -/
theorem planarExpDriftField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpDriftField x = WithLp.toLp 2 ![-Real.exp (x 0), -Real.exp (x 1)] := rfl

@[simp, grind =] theorem planarExpDriftField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpDriftField x 0 = -Real.exp (x 0) := rfl

@[simp, grind =] theorem planarExpDriftField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpDriftField x 1 = -Real.exp (x 1) := rfl

/-- `ODE.planarExpDriftField` is `C¹` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarExpDriftField : ContDiff ℝ 1 planarExpDriftField := by
  refine contDiff_euclideanSpace_of_coord fun i ↦ ?_
  fin_cases i
  · exact (Real.contDiff_exp.comp (euclCoordCLM 2 0).contDiff).neg
  · exact (Real.contDiff_exp.comp (euclCoordCLM 2 1).contDiff).neg

/-- `ODE.planarExpDriftField` has Hurwitz-stable Jacobian at every `x : EuclideanSpace ℝ (Fin 2)`.
-/
theorem isHurwitzStable_fderiv_planarExpDriftField (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ planarExpDriftField x).IsHurwitzStable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-Real.exp (x 0), -Real.exp (x 1)]
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarExpDriftField z i)
        (∑ j : Fin 2, M i j • euclCoordCLM 2 j) x := fun i ↦ by
    fin_cases i
    · refine ((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x
        (euclCoordCLM 2 0).hasFDerivAt).neg.congr_fderiv ?_
      ext v; simp [M, euclCoordCLM_apply]
    · refine ((Real.hasDerivAt_exp (x 1)).comp_hasFDerivAt x
        (euclCoordCLM 2 1).hasFDerivAt).neg.congr_fderiv ?_
      ext v; simp [M, euclCoordCLM_apply]
  have hM : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> simp [Real.exp_pos]
  rw [ContinuousLinearMap.isHurwitzStable_iff, charpoly_fderiv_euclideanSpace_of_coord hcoord]
  exact Matrix.isHurwitzStable_iff.mp hM

/-- `ODE.planarExpDriftField` has no equilibrium in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarExpDriftField_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarExpDriftField x ≠ 0 := by
  intro h0
  have hc0 : planarExpDriftField x 0 = 0 := by rw [h0]; rfl
  rw [planarExpDriftField_apply_zero] at hc0
  linarith [Real.exp_pos (x 0)]

/-- Explicit logarithmic runaway forward solution `t ↦ ![-log (1 + t), -log (1 + t)]` starting at
`0` for `ODE.planarExpDriftField`. -/
noncomputable def planarExpDriftCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.log (1 + t), -Real.log (1 + t)]

/-- Defining equation for `ODE.planarExpDriftCurve`. -/
theorem planarExpDriftCurve_def (t : ℝ) :
    planarExpDriftCurve t = WithLp.toLp 2 ![-Real.log (1 + t), -Real.log (1 + t)] := rfl

@[simp, grind =] theorem planarExpDriftCurve_apply_zero (t : ℝ) :
    planarExpDriftCurve t 0 = -Real.log (1 + t) := rfl

@[simp, grind =] theorem planarExpDriftCurve_apply_one (t : ℝ) :
    planarExpDriftCurve t 1 = -Real.log (1 + t) := rfl

/-- `ODE.planarExpDriftCurve` solves `ODE.planarExpDriftField` on `[0, ∞)` starting at `0`. -/
theorem isGlobalForwardODESol_planarExpDriftCurve :
    IsGlobalForwardODESol planarExpDriftField univ 0 planarExpDriftCurve := by
  have h0 : planarExpDriftCurve 0 = 0 := by ext i; fin_cases i <;> simp [planarExpDriftCurve_def]
  rw [← h0]
  refine isGlobalForwardODESol_euclideanSpace_of_coord fun t (ht : 0 ≤ t) i ↦ ?_
  have ht1 : 0 < 1 + t := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.log (1 + s)) (-Real.exp (-Real.log (1 + t))) t := by
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t :=
      ((Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id' t).const_add 1)).congr_deriv
        (mul_one _)
    refine hlog.neg.congr_deriv ?_
    rw [Real.exp_neg, Real.exp_log ht1]
  fin_cases i <;> exact hd.hasDerivWithinAt

/-- The Euclidean norm `‖planarExpDriftCurve t‖` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_norm_planarExpDriftCurve_atTop :
    Tendsto (fun t : ℝ ↦ ‖planarExpDriftCurve t‖) atTop atTop := by
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  refine tendsto_atTop_mono (fun t ↦ ?_) hlog
  have hle : ‖planarExpDriftCurve t 0‖ ≤ ‖planarExpDriftCurve t‖ :=
    PiLp.norm_apply_le (planarExpDriftCurve t) 0
  rw [planarExpDriftCurve_apply_zero, Real.norm_eq_abs, abs_neg] at hle
  exact (le_abs_self _).trans hle

/-- **Equilibrium-existence sharpness in dimension `2`**: no point `x_star` is globally
asymptotically stable in `Set.univ` for `ODE.planarExpDriftField`. -/
theorem not_isGloballyAsymptoticallyStableIn_planarExpDriftField
    (x_star : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsGloballyAsymptoticallyStableIn planarExpDriftField univ x_star :=
  fun hstab ↦ planarExpDriftField_ne_zero x_star hstab.isLyapunovStable.apply_eq_zero

/-- **Planar linear center vector field**: `x ↦ ![-x 1, x 0]` on `EuclideanSpace ℝ (Fin 2)`,
demonstrating sharpness of strict left-half-plane eigenvalue containment `z.re < 0`. -/
noncomputable def planarCenterField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 1, x 0]

/-- Defining equation for `ODE.planarCenterField`. -/
theorem planarCenterField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarCenterField x = WithLp.toLp 2 ![-x 1, x 0] := rfl

@[simp, grind =] theorem planarCenterField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarCenterField x 0 = -x 1 := rfl

@[simp, grind =] theorem planarCenterField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarCenterField x 1 = x 0 := rfl

/-- `ODE.planarCenterField` fixes `0`. -/
@[simp, grind =] theorem planarCenterField_zero : planarCenterField 0 = 0 := by
  ext i; fin_cases i <;> simp [planarCenterField_def]

/-- `ODE.planarCenterField` is `C¹` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarCenterField : ContDiff ℝ 1 planarCenterField := by
  refine contDiff_euclideanSpace_of_coord fun i ↦ ?_
  fin_cases i
  · exact (euclCoordCLM 2 1).contDiff.neg
  · exact (euclCoordCLM 2 0).contDiff

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, the characteristic polynomial of
`fderiv ℝ planarCenterField x` is `X ^ 2 + 1`. -/
theorem charpoly_fderiv_planarCenterField (x : EuclideanSpace ℝ (Fin 2)) :
    ((fderiv ℝ planarCenterField x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = X ^ 2 + 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ planarCenterField z i)
        (∑ j : Fin 2, M i j • euclCoordCLM 2 j) x := fun i ↦ by
    fin_cases i
    · refine (euclCoordCLM 2 1).hasFDerivAt.neg.congr_fderiv ?_
      ext v; simp [M, euclCoordCLM_apply]
    · refine (euclCoordCLM 2 0).hasFDerivAt.congr_fderiv ?_
      ext v; simp [M, euclCoordCLM_apply]
  rw [charpoly_fderiv_euclideanSpace_of_coord hcoord, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [M, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, map_add, map_sub, map_mul,
    map_neg, map_one, map_zero]
  ring

/-- Every complex root `z` of `(fderiv ℝ planarCenterField x).toLinearMap.charpoly` has `z.re = 0`.
-/
theorem re_eq_zero_of_aeval_charpoly_fderiv_planarCenterField
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℂ}
    (hz : aeval z ((fderiv ℝ planarCenterField x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0) :
    z.re = 0 := by
  rw [charpoly_fderiv_planarCenterField x, map_add, map_pow, aeval_X, map_one] at hz
  have him : 2 * z.re * z.im = 0 := by
    have h0 := congrArg Complex.im hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, add_zero] at h0
    linarith
  have hre : z.re ^ 2 - z.im ^ 2 + 1 = 0 := by
    have h0 := congrArg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at h0
    linarith
  rcases mul_eq_zero.mp him with h2re | him0
  · linarith
  · rw [him0] at hre; nlinarith [sq_nonneg z.re]

/-- Unit-circle periodic orbit `t ↦ ![cos t, sin t]` of `ODE.planarCenterField`. -/
noncomputable def planarCenterOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Defining equation for `ODE.planarCenterOrbit`. -/
theorem planarCenterOrbit_def (t : ℝ) :
    planarCenterOrbit t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl

@[simp, grind =] theorem planarCenterOrbit_apply_zero (t : ℝ) :
    planarCenterOrbit t 0 = Real.cos t := rfl

@[simp, grind =] theorem planarCenterOrbit_apply_one (t : ℝ) :
    planarCenterOrbit t 1 = Real.sin t := rfl

/-- `ODE.planarCenterOrbit` is a global forward ODE solution of `ODE.planarCenterField` on `[0, ∞)`.
-/
theorem isGlobalForwardODESol_planarCenterOrbit :
    IsGlobalForwardODESol planarCenterField univ (planarCenterOrbit 0) planarCenterOrbit := by
  refine isGlobalForwardODESol_euclideanSpace_of_coord fun t _ i ↦ ?_
  fin_cases i
  · exact (Real.hasDerivAt_cos t).hasDerivWithinAt
  · exact (Real.hasDerivAt_sin t).hasDerivWithinAt

/-- `ODE.planarCenterOrbit` has constant Euclidean norm `1` for all `t : ℝ`. -/
@[simp, grind =]
theorem norm_planarCenterOrbit (t : ℝ) : ‖planarCenterOrbit t‖ = 1 := by
  have hsq : ‖planarCenterOrbit t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarCenterOrbit t)]

/-- **Strict-left-half-plane eigenvalue sharpness in dimension `2`**: `ODE.planarCenterField` is
`C¹`, fixes `0`, and has eigenvalues with `z.re = 0 ≤ 0` everywhere, yet `0` is not globally
asymptotically stable in `Set.univ`. -/
theorem not_isGloballyAsymptoticallyStableIn_planarCenterField :
    ¬ IsGloballyAsymptoticallyStableIn planarCenterField univ 0 := by
  intro hstab
  have hlim : Tendsto (fun t : ℝ ↦ ‖planarCenterOrbit t‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using
      (hstab.2.2 planarCenterOrbit isGlobalForwardODESol_planarCenterOrbit (mem_univ _)).norm
  simp only [norm_planarCenterOrbit] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end PlanarSharpness

end ODE

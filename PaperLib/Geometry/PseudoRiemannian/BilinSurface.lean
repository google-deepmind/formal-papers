module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Pseudo-Riemannian Parametric Surfaces for Continuous Bilinear Forms

Extrinsic differential geometry of two-parameter surfaces `x : ℝ → ℝ → V` in a real normed
space `V` equipped with a continuous symmetric bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`, built on
`Mathlib` calculus and `Matrix (Fin 2) (Fin 2) ℝ` under standard Lean axioms.

## Main declarations

- **Coordinate partial derivatives**: `PseudoEuclidean.paramPartialS`,
  `PseudoEuclidean.paramPartialT`, `PseudoEuclidean.paramVec`, `PseudoEuclidean.paramSecondPartial`,
  `PseudoEuclidean.hasDerivAt_paramPartialS`, `PseudoEuclidean.hasDerivAt_paramPartialT`,
  `PseudoEuclidean.paramSecondPartial_comm`.
- **First fundamental form and unit normals**: `PseudoEuclidean.bilinFirstFundForm`,
  `PseudoEuclidean.isSymm_bilinFirstFundForm`, `PseudoEuclidean.IsBilinSurfaceRegularAt`,
  `PseudoEuclidean.bilinFirstFundForm_inv`, `PseudoEuclidean.IsBilinUnitNormalAt`.
- **Second fundamental form and Weingarten identity**: `PseudoEuclidean.bilinSecondFundForm`,
  `PseudoEuclidean.isSymm_bilinSecondFundForm`,
  `PseudoEuclidean.bilin_paramVec_eq_neg_secondFundForm_of_slices`,
  `PseudoEuclidean.bilin_paramVec_eq_neg_secondFundForm`,
  `PseudoEuclidean.weingarten_mul_bilinFirstFundForm`,
  `PseudoEuclidean.weingarten_eq_neg_secondFundForm_mul_inv`.
- **Shape operator and curvatures**: `PseudoEuclidean.bilinShapeOp`,
  `PseudoEuclidean.bilinGaussCurvature`, `PseudoEuclidean.bilinMeanCurvature`,
  `PseudoEuclidean.bilinWeingartenMeanCurvature`,
  `PseudoEuclidean.weingarten_gaussCurvature_eq`,
  `PseudoEuclidean.weingarten_meanCurvature_eq_neg`,
  `PseudoEuclidean.weingarten_curvature_relations`.
- **Non-vacuity witnesses**: `PseudoEuclidean.exists_bilinSurface_regular_weingarten_witness`,
  `PseudoEuclidean.exists_bilinSurface_degenerate_witness`.

## References

* Metin Gürses, Asli Pekcan, *Moving null curves and integrability*, arXiv:2401.12841 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Topology

namespace PseudoEuclidean

section PartialDerivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First coordinate partial derivative `∂_s x(s, t)` of `x : ℝ → ℝ → V`. -/
noncomputable def paramPartialS (x : ℝ → ℝ → V) (s t : ℝ) : V :=
  deriv (fun u ↦ x u t) s

theorem paramPartialS_def (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialS x s t = deriv (fun u ↦ x u t) s := by rfl

/-- Second coordinate partial derivative `∂_t x(s, t)` of `x : ℝ → ℝ → V`. -/
noncomputable def paramPartialT (x : ℝ → ℝ → V) (s t : ℝ) : V :=
  deriv (fun v ↦ x s v) t

theorem paramPartialT_def (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialT x s t = deriv (fun v ↦ x s v) t := by rfl

/-- Coordinate tangent frame `i ↦ ∂_i x(s, t)` of `x : ℝ → ℝ → V` at `(s, t)`. -/
noncomputable def paramVec (x : ℝ → ℝ → V) (s t : ℝ) : Fin 2 → V :=
  ![paramPartialS x s t, paramPartialT x s t]

theorem paramVec_def (x : ℝ → ℝ → V) (s t : ℝ) :
    paramVec x s t = ![paramPartialS x s t, paramPartialT x s t] := by rfl

@[simp, grind =] theorem paramVec_apply (x : ℝ → ℝ → V) (s t : ℝ) (i : Fin 2) :
    paramVec x s t i =
      if i = 0 then paramPartialS x s t else paramPartialT x s t := by
  fin_cases i <;> rfl

theorem paramVec_zero (x : ℝ → ℝ → V) (s t : ℝ) :
    paramVec x s t 0 = paramPartialS x s t := by rfl

theorem paramVec_one (x : ℝ → ℝ → V) (s t : ℝ) :
    paramVec x s t 1 = paramPartialT x s t := by rfl

/-- Second coordinate partial derivative `∂_i ∂_j x(s, t)` (`i = 0` differentiates in `s`,
`i = 1` differentiates in `t`). -/
noncomputable def paramSecondPartial (x : ℝ → ℝ → V) (s t : ℝ) (i j : Fin 2) : V :=
  if i = 0 then deriv (fun u ↦ paramVec x u t j) s
  else deriv (fun v ↦ paramVec x s v j) t

theorem paramSecondPartial_def (x : ℝ → ℝ → V) (s t : ℝ) (i j : Fin 2) :
    paramSecondPartial x s t i j =
      if i = 0 then deriv (fun u ↦ paramVec x u t j) s
      else deriv (fun v ↦ paramVec x s v j) t := by rfl

@[simp, grind =] theorem paramSecondPartial_apply (x : ℝ → ℝ → V) (s t : ℝ) (i j : Fin 2) :
    paramSecondPartial x s t i j =
      if i = 0 then deriv (fun u ↦ paramVec x u t j) s
      else deriv (fun v ↦ paramVec x s v j) t := by rfl

theorem paramSecondPartial_zero (x : ℝ → ℝ → V) (s t : ℝ) (j : Fin 2) :
    paramSecondPartial x s t 0 j = deriv (fun u ↦ paramVec x u t j) s := by rfl

theorem paramSecondPartial_one (x : ℝ → ℝ → V) (s t : ℝ) (j : Fin 2) :
    paramSecondPartial x s t 1 j = deriv (fun v ↦ paramVec x s v j) t := by rfl

/-- Evaluation of `paramPartialS` from a `HasDerivAt` witness in the first variable. -/
theorem hasDerivAt_paramPartialS {x : ℝ → ℝ → V} {s t : ℝ} {v : V}
    (h : HasDerivAt (fun u ↦ x u t) v s) : paramPartialS x s t = v :=
  h.deriv

/-- Evaluation of `paramPartialT` from a `HasDerivAt` witness in the second variable. -/
theorem hasDerivAt_paramPartialT {x : ℝ → ℝ → V} {s t : ℝ} {v : V}
    (h : HasDerivAt (fun r ↦ x s r) v t) : paramPartialT x s t = v :=
  h.deriv

/-- A `HasDerivAt` witness for `paramPartialS` from slice differentiability. -/
theorem hasDerivAt_paramPartialS_of_differentiableAt {x : ℝ → ℝ → V} {s t : ℝ}
    (h : DifferentiableAt ℝ (fun u ↦ x u t) s) :
    HasDerivAt (fun u ↦ x u t) (paramPartialS x s t) s :=
  h.hasDerivAt

/-- A `HasDerivAt` witness for `paramPartialT` from slice differentiability. -/
theorem hasDerivAt_paramPartialT_of_differentiableAt {x : ℝ → ℝ → V} {s t : ℝ}
    (h : DifferentiableAt ℝ (fun r ↦ x s r) t) :
    HasDerivAt (fun r ↦ x s r) (paramPartialT x s t) t :=
  h.hasDerivAt

/-- Evaluation of `paramSecondPartial` at `i = 0` from a `HasDerivAt` witness. -/
theorem hasDerivAt_paramSecondPartial_zero {x : ℝ → ℝ → V} {s t : ℝ} {j : Fin 2} {v : V}
    (h : HasDerivAt (fun u ↦ paramVec x u t j) v s) :
    paramSecondPartial x s t 0 j = v :=
  h.deriv

/-- Evaluation of `paramSecondPartial` at `i = 1` from a `HasDerivAt` witness. -/
theorem hasDerivAt_paramSecondPartial_one {x : ℝ → ℝ → V} {s t : ℝ} {j : Fin 2} {v : V}
    (h : HasDerivAt (fun r ↦ paramVec x s r j) v t) :
    paramSecondPartial x s t 1 j = v :=
  h.deriv

@[simp] theorem paramPartialS_const (c : V) (s t : ℝ) :
    paramPartialS (fun _ _ ↦ c) s t = 0 :=
  deriv_const s c

@[simp] theorem paramPartialT_const (c : V) (s t : ℝ) :
    paramPartialT (fun _ _ ↦ c) s t = 0 :=
  deriv_const t c

@[simp] theorem paramPartialS_zero (s t : ℝ) :
    paramPartialS (0 : ℝ → ℝ → V) s t = 0 :=
  paramPartialS_const 0 s t

@[simp] theorem paramPartialT_zero (s t : ℝ) :
    paramPartialT (0 : ℝ → ℝ → V) s t = 0 :=
  paramPartialT_const 0 s t

/-- Negation equivariance of `paramPartialS`. -/
theorem paramPartialS_neg (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialS (fun u v ↦ -x u v) s t = -paramPartialS x s t :=
  deriv.fun_neg

/-- Negation equivariance of `paramPartialT`. -/
theorem paramPartialT_neg (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialT (fun u v ↦ -x u v) s t = -paramPartialT x s t :=
  deriv.fun_neg

/-- Scalar homogeneity of `paramPartialS`. -/
theorem paramPartialS_smul (c : ℝ) (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialS (fun u v ↦ c • x u v) s t = c • paramPartialS x s t :=
  deriv_const_smul_field c (fun u ↦ x u t)

/-- Scalar homogeneity of `paramPartialT`. -/
theorem paramPartialT_smul (c : ℝ) (x : ℝ → ℝ → V) (s t : ℝ) :
    paramPartialT (fun u v ↦ c • x u v) s t = c • paramPartialT x s t :=
  deriv_const_smul_field c (fun r ↦ x s r)

/-- Additivity of `paramPartialS` for slice-differentiable surfaces. -/
theorem paramPartialS_add {x y : ℝ → ℝ → V} {s t : ℝ}
    (hx : DifferentiableAt ℝ (fun u ↦ x u t) s)
    (hy : DifferentiableAt ℝ (fun u ↦ y u t) s) :
    paramPartialS (fun u v ↦ x u v + y u v) s t =
      paramPartialS x s t + paramPartialS y s t :=
  (hx.hasDerivAt.add hy.hasDerivAt).deriv

/-- Additivity of `paramPartialT` for slice-differentiable surfaces. -/
theorem paramPartialT_add {x y : ℝ → ℝ → V} {s t : ℝ}
    (hx : DifferentiableAt ℝ (fun r ↦ x s r) t)
    (hy : DifferentiableAt ℝ (fun r ↦ y s r) t) :
    paramPartialT (fun u v ↦ x u v + y u v) s t =
      paramPartialT x s t + paramPartialT y s t :=
  (hx.hasDerivAt.add hy.hasDerivAt).deriv

private lemma hasDerivAt_paramPartialS_of_differentiableAt_uncurry {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : DifferentiableAt ℝ (Function.uncurry x) (s, t)) :
    HasDerivAt (fun u ↦ x u t) (fderiv ℝ (Function.uncurry x) (s, t) (1, 0)) s := by
  have hL : HasFDerivAt (fun u : ℝ ↦ (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
  exact (hx.hasFDerivAt.comp s hL).hasDerivAt

private lemma hasDerivAt_paramPartialT_of_differentiableAt_uncurry {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : DifferentiableAt ℝ (Function.uncurry x) (s, t)) :
    HasDerivAt (fun r ↦ x s r) (fderiv ℝ (Function.uncurry x) (s, t) (0, 1)) t := by
  have hL : HasFDerivAt (fun r : ℝ ↦ (s, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
  exact (hx.hasFDerivAt.comp t hL).hasDerivAt

private def basisDir (i : Fin 2) : ℝ × ℝ :=
  if i = 0 then (1, 0) else (0, 1)

private lemma paramVec_eq_fderiv_of_differentiableAt {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : DifferentiableAt ℝ (Function.uncurry x) (s, t)) (j : Fin 2) :
    paramVec x s t j = fderiv ℝ (Function.uncurry x) (s, t) (basisDir j) := by
  fin_cases j
  · exact hasDerivAt_paramPartialS (hasDerivAt_paramPartialS_of_differentiableAt_uncurry hx)
  · exact hasDerivAt_paramPartialT (hasDerivAt_paramPartialT_of_differentiableAt_uncurry hx)

private lemma hasDerivAt_paramVec_of_contDiffAt {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t)) (i j : Fin 2) :
    HasDerivAt (fun r ↦ if i = 0 then paramVec x r t j else paramVec x s r j)
      (fderiv ℝ (fderiv ℝ (Function.uncurry x)) (s, t) (basisDir i) (basisDir j))
      (if i = 0 then s else t) := by
  have hdiff : ∀ᶠ q in nhds (s, t), DifferentiableAt ℝ (Function.uncurry x) q :=
    (hx.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry x)) (s, t) :=
    (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf_apply : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry x) q (basisDir j))
      ((ContinuousLinearMap.apply ℝ V (basisDir j)).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry x)) (s, t))) (s, t) :=
    (ContinuousLinearMap.apply ℝ V (basisDir j)).hasFDerivAt.comp (s, t) hdf.hasFDerivAt
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hd := hdf_apply.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    dsimp only [Function.comp_def] at hd
    have hev : (fun u ↦ fderiv ℝ (Function.uncurry x) (u, t) (basisDir j)) =ᶠ[nhds s]
        fun u ↦ paramVec x u t j := by
      have htend : Filter.Tendsto (fun u : ℝ ↦ (u, t)) (nhds s) (nhds (s, t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [htend.eventually hdiff] with u hu
      exact (paramVec_eq_fderiv_of_differentiableAt hu j).symm
    simpa only [↓reduceIte, basisDir, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hd.congr_of_eventuallyEq hev.symm
  · have hd := hdf_apply.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
    dsimp only [Function.comp_def] at hd
    have hev : (fun r ↦ fderiv ℝ (Function.uncurry x) (s, r) (basisDir j)) =ᶠ[nhds t]
        fun r ↦ paramVec x s r j := by
      have htend : Filter.Tendsto (fun r : ℝ ↦ (s, r)) (nhds t) (nhds (s, t)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [htend.eventually hdiff] with r hr
      exact (paramVec_eq_fderiv_of_differentiableAt hr j).symm
    simpa only [Fin.isValue, one_ne_zero, ↓reduceIte, basisDir, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hd.congr_of_eventuallyEq hev.symm

/-- **Schwarz symmetry** of `paramSecondPartial` at a `C²` point of `Function.uncurry x`. -/
theorem paramSecondPartial_comm {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t)) (i j : Fin 2) :
    paramSecondPartial x s t i j = paramSecondPartial x s t j i := by
  have hij : paramSecondPartial x s t i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry x)) (s, t) (basisDir i) (basisDir j) := by
    have hd := hasDerivAt_paramVec_of_contDiffAt hx i j
    fin_cases i
    · exact hasDerivAt_paramSecondPartial_zero (by simpa using hd)
    · exact hasDerivAt_paramSecondPartial_one (by simpa using hd)
  have hji : paramSecondPartial x s t j i =
      fderiv ℝ (fderiv ℝ (Function.uncurry x)) (s, t) (basisDir j) (basisDir i) := by
    have hd := hasDerivAt_paramVec_of_contDiffAt hx j i
    fin_cases j
    · exact hasDerivAt_paramSecondPartial_zero (by simpa using hd)
    · exact hasDerivAt_paramSecondPartial_one (by simpa using hd)
  rw [hij, hji]
  exact (hx.isSymmSndFDerivAt (by simp)).eq (basisDir i) (basisDir j)

end PartialDerivatives

section FirstFundFormAndNormals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First fundamental form matrix `g_{ij}(s, t) = B(∂_i x(s, t), ∂_j x(s, t))` of `x` with
respect to a continuous bilinear form `B`. -/
noncomputable def bilinFirstFundForm (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ B (paramVec x s t i) (paramVec x s t j)

theorem bilinFirstFundForm_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V) (s t : ℝ) :
    bilinFirstFundForm B x s t =
      Matrix.of fun i j ↦ B (paramVec x s t i) (paramVec x s t j) := by rfl

@[simp, grind =] theorem bilinFirstFundForm_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V)
    (s t : ℝ) (i j : Fin 2) :
    bilinFirstFundForm B x s t i j = B (paramVec x s t i) (paramVec x s t j) := by rfl

/-- Entrywise symmetry of `bilinFirstFundForm` when `B.toBilinForm.IsSymm`. -/
theorem bilinFirstFundForm_comm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.toBilinForm.IsSymm)
    (x : ℝ → ℝ → V) (s t : ℝ) (i j : Fin 2) :
    bilinFirstFundForm B x s t i j = bilinFirstFundForm B x s t j i :=
  hB.eq (paramVec x s t i) (paramVec x s t j)

/-- Matrix symmetry `(bilinFirstFundForm B x s t).IsSymm` when `B.toBilinForm.IsSymm`. -/
theorem isSymm_bilinFirstFundForm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.toBilinForm.IsSymm)
    (x : ℝ → ℝ → V) (s t : ℝ) : (bilinFirstFundForm B x s t).IsSymm := by
  ext i j
  exact bilinFirstFundForm_comm hB x s t j i

/-- Explicit `2 × 2` determinant formula for `bilinFirstFundForm`. -/
theorem bilinFirstFundForm_det (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V) (s t : ℝ) :
    (bilinFirstFundForm B x s t).det =
      bilinFirstFundForm B x s t 0 0 * bilinFirstFundForm B x s t 1 1 -
        bilinFirstFundForm B x s t 0 1 * bilinFirstFundForm B x s t 1 0 :=
  Matrix.det_fin_two (bilinFirstFundForm B x s t)

/-- Regularity (non-degeneracy) of the induced metric `bilinFirstFundForm B x s t` at `(s, t)`:
`det g(s, t) ≠ 0`. -/
def IsBilinSurfaceRegularAt (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V) (s t : ℝ) : Prop :=
  (bilinFirstFundForm B x s t).det ≠ 0

theorem isBilinSurfaceRegularAt_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x : ℝ → ℝ → V) (s t : ℝ) :
    IsBilinSurfaceRegularAt B x s t = ((bilinFirstFundForm B x s t).det ≠ 0) := by rfl

@[simp, grind =] theorem isBilinSurfaceRegularAt_iff (B : V →L[ℝ] V →L[ℝ] ℝ)
    (x : ℝ → ℝ → V) (s t : ℝ) :
    IsBilinSurfaceRegularAt B x s t ↔ (bilinFirstFundForm B x s t).det ≠ 0 := by rfl

/-- Explicit `2 × 2` inverse matrix formula for `bilinFirstFundForm` at a regular point. -/
theorem bilinFirstFundForm_inv {B : V →L[ℝ] V →L[ℝ] ℝ} {x : ℝ → ℝ → V} {s t : ℝ}
    (hreg : IsBilinSurfaceRegularAt B x s t) :
    (bilinFirstFundForm B x s t)⁻¹ =
      (bilinFirstFundForm B x s t).det⁻¹ •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => bilinFirstFundForm B x s t 1 1
          | 0, 1 => -(bilinFirstFundForm B x s t 0 1)
          | 1, 0 => -(bilinFirstFundForm B x s t 1 0)
          | 1, 1 => bilinFirstFundForm B x s t 0 0 := by
  refine Matrix.inv_eq_right_inv ?_
  have hadj : (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => bilinFirstFundForm B x s t 1 1
      | 0, 1 => -(bilinFirstFundForm B x s t 0 1)
      | 1, 0 => -(bilinFirstFundForm B x s t 1 0)
      | 1, 1 => bilinFirstFundForm B x s t 0 0) = (bilinFirstFundForm B x s t).adjugate := by
    ext i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hadj, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ ((isBilinSurfaceRegularAt_iff B x s t).mp hreg), one_smul]

/-- Right inverse identity `g * g⁻¹ = 1` at a regular point. -/
theorem bilinFirstFundForm_mul_inv {B : V →L[ℝ] V →L[ℝ] ℝ} {x : ℝ → ℝ → V} {s t : ℝ}
    (hreg : IsBilinSurfaceRegularAt B x s t) :
    bilinFirstFundForm B x s t * (bilinFirstFundForm B x s t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((isBilinSurfaceRegularAt_iff B x s t).mp hreg))

/-- Left inverse identity `g⁻¹ * g = 1` at a regular point. -/
theorem bilinFirstFundForm_inv_mul {B : V →L[ℝ] V →L[ℝ] ℝ} {x : ℝ → ℝ → V} {s t : ℝ}
    (hreg : IsBilinSurfaceRegularAt B x s t) :
    (bilinFirstFundForm B x s t)⁻¹ * bilinFirstFundForm B x s t = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((isBilinSurfaceRegularAt_iff B x s t).mp hreg))

/-- `N` is a `B`-unit normal field to `x` at `(s, t)` if `B (N s t) (N s t) ^ 2 = 1` and
`B (paramVec x s t i) (N s t) = 0` for `i : Fin 2`. -/
def IsBilinUnitNormalAt (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) : Prop :=
  B (N s t) (N s t) ^ 2 = 1 ∧ ∀ i : Fin 2, B (paramVec x s t i) (N s t) = 0

theorem isBilinUnitNormalAt_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    IsBilinUnitNormalAt B x N s t =
      (B (N s t) (N s t) ^ 2 = 1 ∧ ∀ i : Fin 2, B (paramVec x s t i) (N s t) = 0) := by rfl

@[simp, grind =] theorem isBilinUnitNormalAt_iff (B : V →L[ℝ] V →L[ℝ] ℝ)
    (x N : ℝ → ℝ → V) (s t : ℝ) :
    IsBilinUnitNormalAt B x N s t ↔
      B (N s t) (N s t) ^ 2 = 1 ∧ ∀ i : Fin 2, B (paramVec x s t i) (N s t) = 0 := by rfl

/-- Squared causal norm `B (N s t) (N s t) ^ 2 = 1` of a unit normal. -/
theorem IsBilinUnitNormalAt.sq_eq_one {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    (hN : IsBilinUnitNormalAt B x N s t) : B (N s t) (N s t) ^ 2 = 1 := hN.1

/-- Non-vanishing causal norm `B (N s t) (N s t) ≠ 0` of a unit normal. -/
theorem IsBilinUnitNormalAt.self_ne_zero {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    (hN : IsBilinUnitNormalAt B x N s t) : B (N s t) (N s t) ≠ 0 := by
  intro h0
  have h1 := hN.sq_eq_one
  rw [h0] at h1
  norm_num at h1

/-- Causal sign `B (N s t) (N s t) = 1 ∨ B (N s t) (N s t) = -1` of a unit normal. -/
theorem IsBilinUnitNormalAt.eq_one_or_neg_one {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V}
    {s t : ℝ} (hN : IsBilinUnitNormalAt B x N s t) :
    B (N s t) (N s t) = 1 ∨ B (N s t) (N s t) = -1 :=
  sq_eq_one_iff.mp hN.sq_eq_one

/-- Orthogonality of each coordinate tangent vector `paramVec x s t i` to a unit normal. -/
theorem IsBilinUnitNormalAt.orthogonal {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    (hN : IsBilinUnitNormalAt B x N s t) (i : Fin 2) : B (paramVec x s t i) (N s t) = 0 :=
  hN.2 i

/-- Symmetry-flipped orthogonality `B (N s t) (paramVec x s t i) = 0` when `B` is symmetric. -/
theorem IsBilinUnitNormalAt.orthogonal_symm {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.toBilinForm.IsSymm) {x N : ℝ → ℝ → V} {s t : ℝ}
    (hN : IsBilinUnitNormalAt B x N s t) (i : Fin 2) : B (N s t) (paramVec x s t i) = 0 :=
  (hB.eq (N s t) (paramVec x s t i)).trans (hN.orthogonal i)

/-- Negating the normal field preserves `IsBilinUnitNormalAt`. -/
theorem isBilinUnitNormalAt_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    IsBilinUnitNormalAt B x (-N) s t ↔ IsBilinUnitNormalAt B x N s t := by
  simp only [isBilinUnitNormalAt_iff, Pi.neg_apply, map_neg, neg_apply, neg_neg, neg_eq_zero]

end FirstFundFormAndNormals

section SecondFundFormAndWeingarten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Second fundamental form matrix `h_{ij}(s, t) = B(∂_i ∂_j x(s, t), N(s, t))` of `(x, N)`
with respect to `B`. -/
noncomputable def bilinSecondFundForm (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ B (paramSecondPartial x s t i j) (N s t)

theorem bilinSecondFundForm_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinSecondFundForm B x N s t =
      Matrix.of fun i j ↦ B (paramSecondPartial x s t i j) (N s t) := by rfl

@[simp, grind =] theorem bilinSecondFundForm_apply (B : V →L[ℝ] V →L[ℝ] ℝ)
    (x N : ℝ → ℝ → V) (s t : ℝ) (i j : Fin 2) :
    bilinSecondFundForm B x N s t i j = B (paramSecondPartial x s t i j) (N s t) := by rfl

/-- Negating the normal field negates `bilinSecondFundForm`. -/
theorem bilinSecondFundForm_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinSecondFundForm B x (-N) s t = -bilinSecondFundForm B x N s t := by
  ext i j
  simp only [bilinSecondFundForm_apply, Pi.neg_apply, Matrix.neg_apply, map_neg]

/-- Symmetry `(bilinSecondFundForm B x N s t).IsSymm` at a `C²` point of `Function.uncurry x`. -/
theorem isSymm_bilinSecondFundForm (B : V →L[ℝ] V →L[ℝ] ℝ) {x : ℝ → ℝ → V} {s t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t)) (N : ℝ → ℝ → V) :
    (bilinSecondFundForm B x N s t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bilinSecondFundForm_apply, paramSecondPartial_comm hx j i]

/-- **Weingarten derivative identity (slice form).** If `B` is symmetric,
`r ↦ B (paramVec x · · j) (N · ·)` vanishes near `(s, t)` along the `i`-th coordinate slice,
and both `paramVec x · · j` and `N` are differentiable along that slice, then
`B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j)`. -/
theorem bilin_paramVec_eq_neg_secondFundForm_of_slices {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.toBilinForm.IsSymm) {x N : ℝ → ℝ → V} {s t : ℝ} {i j : Fin 2}
    (horth : (fun r ↦ if i = 0 then B (paramVec x r t j) (N r t)
        else B (paramVec x s r j) (N s r)) =ᶠ[nhds (if i = 0 then s else t)] 0)
    (hx : DifferentiableAt ℝ (fun r ↦ if i = 0 then paramVec x r t j else paramVec x s r j)
      (if i = 0 then s else t))
    (hN : DifferentiableAt ℝ (fun r ↦ if i = 0 then N r t else N s r)
      (if i = 0 then s else t)) :
    B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j) := by
  have hzero : HasDerivAt (fun r ↦ B (if i = 0 then paramVec x r t j else paramVec x s r j)
      (if i = 0 then N r t else N s r)) 0 (if i = 0 then s else t) := by
    refine (hasDerivAt_const (if i = 0 then s else t) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [horth] with r hr
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Pi.zero_apply] at hr ⊢
      exact hr
    · simp only [hi, ↓reduceIte, Pi.zero_apply] at hr ⊢
      exact hr
  have hprod := B.hasDerivAt_of_bilinear (fun _ ↦ hx.hasDerivAt) (fun _ ↦ hN.hasDerivAt)
  have hsum := hprod.unique hzero
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [↓reduceIte] at hsum
    have hNx : B (paramVec x s t j) (paramVec N s t 0) =
        B (paramVec N s t 0) (paramVec x s t j) := hB.eq _ _
    have h2 : deriv (fun u ↦ paramVec x u t j) s = paramSecondPartial x s t 0 j := by rfl
    have hN0 : deriv (fun u ↦ N u t) s = paramVec N s t 0 := by rfl
    rw [h2, hN0, hNx] at hsum
    rw [bilinSecondFundForm_apply]
    linarith
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hsum
    have hNx : B (paramVec x s t j) (paramVec N s t 1) =
        B (paramVec N s t 1) (paramVec x s t j) := hB.eq _ _
    have h2 : deriv (fun r ↦ paramVec x s r j) t = paramSecondPartial x s t 1 j := by rfl
    have hN1 : deriv (fun r ↦ N s r) t = paramVec N s t 1 := by rfl
    rw [h2, hN1, hNx] at hsum
    rw [bilinSecondFundForm_apply]
    linarith

/-- **Weingarten derivative identity (`C²` neighborhood form).** If `B` is symmetric,
`Function.uncurry x` is `C²` at `(s, t)`, `Function.uncurry N` is differentiable at `(s, t)`, and
`N` is `B`-orthogonal to `paramVec x` on a neighborhood of `(s, t)`, then
`B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j)`. -/
theorem bilin_paramVec_eq_neg_secondFundForm {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : B.toBilinForm.IsSymm) {x N : ℝ → ℝ → V} {s t : ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t))
    (hN : DifferentiableAt ℝ (Function.uncurry N) (s, t))
    (horth : ∀ᶠ p in nhds (s, t), ∀ k : Fin 2, B (paramVec x p.1 p.2 k) (N p.1 p.2) = 0)
    (i j : Fin 2) :
    B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j) := by
  refine bilin_paramVec_eq_neg_secondFundForm_of_slices hB ?_
    (hasDerivAt_paramVec_of_contDiffAt hx i j).differentiableAt ?_
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have htend : Filter.Tendsto (fun u : ℝ ↦ (u, t)) (nhds s) (nhds (s, t)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [htend.eventually horth] with u hu
      exact hu j
    · have htend : Filter.Tendsto (fun r : ℝ ↦ (s, r)) (nhds t) (nhds (s, t)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [htend.eventually horth] with r hr
      exact hr j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [↓reduceIte]
      have hL : DifferentiableAt ℝ (fun u : ℝ ↦ (u, t)) s :=
        differentiableAt_id.prodMk (differentiableAt_const t)
      exact hN.comp s hL
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hN.comp t ((differentiableAt_const s).prodMk differentiableAt_id)

/-- **Weingarten shape-matrix equation** (`W * g = -h`). If `paramVec N s t i` expands as
`∑ e : Fin 2, W i e • paramVec x s t e` and `B (paramVec N s t i) (paramVec x s t j) = -h_{ij}`,
then `W * bilinFirstFundForm B x s t = -(bilinSecondFundForm B x N s t)`. -/
theorem weingarten_mul_bilinFirstFundForm {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hweing : ∀ i j : Fin 2,
      B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j))
    (hW : ∀ i : Fin 2, paramVec N s t i = ∑ e : Fin 2, W i e • paramVec x s t e) :
    W * bilinFirstFundForm B x s t = -(bilinSecondFundForm B x N s t) := by
  ext i j
  have h1 : (W * bilinFirstFundForm B x s t) i j = B (paramVec N s t i) (paramVec x s t j) := by
    rw [hW i, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.mul_apply, bilinFirstFundForm_apply]
  rw [h1, hweing i j, Matrix.neg_apply]

/-- **Weingarten matrix formula** (`W = -h * g⁻¹`) at a regular point. -/
theorem weingarten_eq_neg_secondFundForm_mul_inv {B : V →L[ℝ] V →L[ℝ] ℝ}
    {x N : ℝ → ℝ → V} {s t : ℝ} {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hreg : IsBilinSurfaceRegularAt B x s t)
    (hweing : ∀ i j : Fin 2,
      B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j))
    (hW : ∀ i : Fin 2, paramVec N s t i = ∑ e : Fin 2, W i e • paramVec x s t e) :
    W = -(bilinSecondFundForm B x N s t) * (bilinFirstFundForm B x s t)⁻¹ := by
  have hmul := congrArg (fun M ↦ M * (bilinFirstFundForm B x s t)⁻¹)
    (weingarten_mul_bilinFirstFundForm hweing hW)
  simpa only [Matrix.mul_assoc, bilinFirstFundForm_mul_inv hreg, Matrix.mul_one] using hmul

end SecondFundFormAndWeingarten

section ShapeOperatorAndCurvatures

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Shape operator matrix `g(s, t)⁻¹ * h(s, t)` of `(x, N)` with respect to `B`. -/
noncomputable def bilinShapeOp (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V)
    (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (bilinFirstFundForm B x s t)⁻¹ * bilinSecondFundForm B x N s t

theorem bilinShapeOp_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinShapeOp B x N s t = (bilinFirstFundForm B x s t)⁻¹ * bilinSecondFundForm B x N s t := by
  rfl

/-- Negating the normal field negates `bilinShapeOp`. -/
theorem bilinShapeOp_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinShapeOp B x (-N) s t = -bilinShapeOp B x N s t := by
  rw [bilinShapeOp_def, bilinSecondFundForm_neg, Matrix.mul_neg, ← bilinShapeOp_def]

/-- Gaussian curvature `K = B(N, N) * det(g⁻¹ * h)` of `(x, N)` at `(s, t)`. -/
noncomputable def bilinGaussCurvature (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V)
    (s t : ℝ) : ℝ :=
  B (N s t) (N s t) * (bilinShapeOp B x N s t).det

theorem bilinGaussCurvature_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinGaussCurvature B x N s t = B (N s t) (N s t) * (bilinShapeOp B x N s t).det := by rfl

/-- Geometric mean curvature `H_geom = (B(N, N) / 2) * tr(g⁻¹ * h)` of `(x, N)` at `(s, t)`. -/
noncomputable def bilinMeanCurvature (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V)
    (s t : ℝ) : ℝ :=
  B (N s t) (N s t) * (bilinShapeOp B x N s t).trace / 2

theorem bilinMeanCurvature_def (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinMeanCurvature B x N s t = B (N s t) (N s t) * (bilinShapeOp B x N s t).trace / 2 := by
  rfl

/-- Weingarten mean curvature `(1 / 2) * tr(W)` of a `2 × 2` Weingarten matrix `W`. -/
noncomputable def bilinWeingartenMeanCurvature (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  W.trace / 2

theorem bilinWeingartenMeanCurvature_def (W : Matrix (Fin 2) (Fin 2) ℝ) :
    bilinWeingartenMeanCurvature W = W.trace / 2 := by rfl

/-- Determinant ratio formula `K = B(N, N) * det h / det g` at a regular point. -/
theorem bilinGaussCurvature_eq_det_div {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    (hreg : IsBilinSurfaceRegularAt B x s t) :
    bilinGaussCurvature B x N s t =
      B (N s t) (N s t) * (bilinSecondFundForm B x N s t).det /
        (bilinFirstFundForm B x s t).det := by
  have hdet : IsUnit (bilinFirstFundForm B x s t).det :=
    isUnit_iff_ne_zero.mpr ((isBilinSurfaceRegularAt_iff B x s t).mp hreg)
  have hinv_det : (bilinFirstFundForm B x s t)⁻¹.det = (bilinFirstFundForm B x s t).det⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det (bilinFirstFundForm B x s t) hdet)
  rw [bilinGaussCurvature_def, bilinShapeOp_def, Matrix.det_mul, hinv_det, div_eq_inv_mul]
  ring

/-- Negating the normal field preserves `bilinGaussCurvature`. -/
theorem bilinGaussCurvature_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinGaussCurvature B x (-N) s t = bilinGaussCurvature B x N s t := by
  rw [bilinGaussCurvature_def, bilinGaussCurvature_def, bilinShapeOp_neg, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul]
  simp only [Pi.neg_apply, map_neg, neg_apply, neg_neg]

/-- Negating the normal field negates `bilinMeanCurvature`. -/
theorem bilinMeanCurvature_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (x N : ℝ → ℝ → V) (s t : ℝ) :
    bilinMeanCurvature B x (-N) s t = -bilinMeanCurvature B x N s t := by
  rw [bilinMeanCurvature_def, bilinMeanCurvature_def, bilinShapeOp_neg, Matrix.trace_neg]
  simp only [Pi.neg_apply, map_neg, neg_apply, neg_neg]
  ring

private lemma matrix_eq_neg_mul_inv_of_mul_eq_neg {W g h : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * g = -h) (hdet : g.det ≠ 0) : W = -h * g⁻¹ := by
  have hmul := congrArg (fun M ↦ M * g⁻¹) hW
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hdet),
    Matrix.mul_one] using hmul

/-- Abstract `2 × 2` determinant agreement: if `W * g = -h` and `det g ≠ 0`, then
`W.det = (g⁻¹ * h).det`. -/
theorem det_eq_det_inv_mul_of_mul_eq_neg {W g h : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * g = -h) (hdet : g.det ≠ 0) : W.det = (g⁻¹ * h).det := by
  rw [matrix_eq_neg_mul_inv_of_mul_eq_neg hW hdet, Matrix.neg_mul, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, Matrix.det_mul, Matrix.det_mul, mul_comm]

/-- Abstract `2 × 2` trace sign relation: if `W * g = -h` and `det g ≠ 0`, then
`W.trace / 2 = -(g⁻¹ * h).trace / 2`. -/
theorem trace_div_two_eq_neg_inv_mul_of_mul_eq_neg {W g h : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * g = -h) (hdet : g.det ≠ 0) : W.trace / 2 = -(g⁻¹ * h).trace / 2 := by
  rw [matrix_eq_neg_mul_inv_of_mul_eq_neg hW hdet, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.trace_mul_comm h g⁻¹]

/-- Transpose symmetry relation: if `W * g = -h` with symmetric `g`, `h` and `det g ≠ 0`,
then `Wᵀ = -(g⁻¹ * h)`. -/
theorem transpose_eq_neg_inv_mul_of_mul_eq_neg {W g h : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * g = -h) (hg : g.IsSymm) (hh : h.IsSymm) (hdet : g.det ≠ 0) :
    Wᵀ = -(g⁻¹ * h) := by
  rw [matrix_eq_neg_mul_inv_of_mul_eq_neg hW hdet, Matrix.neg_mul, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hg.eq, hh.eq]

/-- **Gauss curvature agreement.** When `W * g = -h`, `det g ≠ 0`, and `B (N s t) (N s t) = 1`,
`W.det = (bilinShapeOp B x N s t).det = bilinGaussCurvature B x N s t`. -/
theorem weingarten_gaussCurvature_eq {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * bilinFirstFundForm B x s t = -(bilinSecondFundForm B x N s t))
    (hreg : IsBilinSurfaceRegularAt B x s t) (hNN : B (N s t) (N s t) = 1) :
    W.det = (bilinShapeOp B x N s t).det ∧
      (bilinShapeOp B x N s t).det = bilinGaussCurvature B x N s t := by
  have h1 : W.det = (bilinShapeOp B x N s t).det :=
    det_eq_det_inv_mul_of_mul_eq_neg hW ((isBilinSurfaceRegularAt_iff B x s t).mp hreg)
  have h2 : (bilinShapeOp B x N s t).det = bilinGaussCurvature B x N s t := by
    rw [bilinGaussCurvature_def, hNN, one_mul]
  exact ⟨h1, h2⟩

/-- **Mean curvature sign relation.** When `W * g = -h`, `det g ≠ 0`, and `B (N s t) (N s t) = 1`,
`W.trace / 2 = -(g⁻¹ * h).trace / 2 = -bilinMeanCurvature B x N s t`. -/
theorem weingarten_meanCurvature_eq_neg {B : V →L[ℝ] V →L[ℝ] ℝ} {x N : ℝ → ℝ → V} {s t : ℝ}
    {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W * bilinFirstFundForm B x s t = -(bilinSecondFundForm B x N s t))
    (hreg : IsBilinSurfaceRegularAt B x s t) (hNN : B (N s t) (N s t) = 1) :
    bilinWeingartenMeanCurvature W = -(bilinShapeOp B x N s t).trace / 2 ∧
      -(bilinShapeOp B x N s t).trace / 2 = -bilinMeanCurvature B x N s t := by
  have h1 : bilinWeingartenMeanCurvature W = -(bilinShapeOp B x N s t).trace / 2 := by
    rw [bilinWeingartenMeanCurvature_def, bilinShapeOp_def]
    exact trace_div_two_eq_neg_inv_mul_of_mul_eq_neg hW
      ((isBilinSurfaceRegularAt_iff B x s t).mp hreg)
  have h2 : -(bilinShapeOp B x N s t).trace / 2 = -bilinMeanCurvature B x N s t := by
    rw [bilinMeanCurvature_def, hNN, one_mul]; ring
  exact ⟨h1, h2⟩

/-- **Complete Weingarten and curvature relations** for a `C²` regular surface with a
differentiable unit normal field satisfying `B (N s t) (N s t) = 1`. -/
theorem weingarten_curvature_relations {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : B.toBilinForm.IsSymm)
    {x N : ℝ → ℝ → V} {s t : ℝ} {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hx : ContDiffAt ℝ 2 (Function.uncurry x) (s, t))
    (hN : DifferentiableAt ℝ (Function.uncurry N) (s, t))
    (hunit : ∀ᶠ p in nhds (s, t), IsBilinUnitNormalAt B x N p.1 p.2)
    (hNN : B (N s t) (N s t) = 1) (hreg : IsBilinSurfaceRegularAt B x s t)
    (hW : ∀ i : Fin 2, paramVec N s t i = ∑ e : Fin 2, W i e • paramVec x s t e) :
    W * bilinFirstFundForm B x s t = -(bilinSecondFundForm B x N s t) ∧
      W = -(bilinSecondFundForm B x N s t) * (bilinFirstFundForm B x s t)⁻¹ ∧
      W.det = bilinGaussCurvature B x N s t ∧
      bilinWeingartenMeanCurvature W = -bilinMeanCurvature B x N s t := by
  have horth : ∀ᶠ p in nhds (s, t), ∀ k : Fin 2, B (paramVec x p.1 p.2 k) (N p.1 p.2) = 0 := by
    filter_upwards [hunit] with p hp; exact hp.2
  have hweing : ∀ i j : Fin 2,
      B (paramVec N s t i) (paramVec x s t j) = -(bilinSecondFundForm B x N s t i j) :=
    bilin_paramVec_eq_neg_secondFundForm hB hx hN horth
  have hmul := weingarten_mul_bilinFirstFundForm hweing hW
  have hmat := weingarten_eq_neg_secondFundForm_mul_inv hreg hweing hW
  have hG := weingarten_gaussCurvature_eq hmul hreg hNN
  have hH := weingarten_meanCurvature_eq_neg hmul hreg hNN
  exact ⟨hmul, hmat, hG.1.trans hG.2, hH.1.trans hH.2⟩

end ShapeOperatorAndCurvatures

section Witnesses

private noncomputable def lorentzBilin3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0) +
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1) -
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2)

private lemma lorentzBilin3_apply (u v : Fin 3 → ℝ) :
    lorentzBilin3 u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  simp [lorentzBilin3]

private lemma lorentzBilin3_isSymm : lorentzBilin3.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, lorentzBilin3_apply]; ring⟩

private def saddleSurf (s t : ℝ) : Fin 3 → ℝ := ![s ^ 2 + 2 * t ^ 2, s, t]

private noncomputable def saddleNorm (s t : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (1 + 4 * s ^ 2 - 16 * t ^ 2))⁻¹ • ![1, -2 * s, 4 * t]

private lemma paramVec_saddleSurf (s t : ℝ) (i : Fin 2) :
    paramVec saddleSurf s t i = if i = 0 then ![2 * s, 1, 0] else ![4 * t, 0, 1] := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [paramVec_zero]
    refine hasDerivAt_paramPartialS (hasDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    · simpa [saddleSurf] using ((hasDerivAt_pow 2 s).add_const (2 * t ^ 2))
    · simpa [saddleSurf] using hasDerivAt_id' s
    · simpa [saddleSurf] using hasDerivAt_const s t
  · rw [paramVec_one]
    refine hasDerivAt_paramPartialT (hasDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    · dsimp [saddleSurf]
      rw [show (4 * t : ℝ) = 2 * ((2 : ℕ) * t ^ (2 - 1)) by norm_num; ring]
      exact ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).const_add (s ^ 2)
    · simpa [saddleSurf] using hasDerivAt_const t s
    · simpa [saddleSurf] using hasDerivAt_id' t

private lemma paramSecondPartial_saddleSurf (i j : Fin 2) :
    paramSecondPartial saddleSurf 0 0 i j =
      if i = 0 ∧ j = 0 then ![2, 0, 0]
      else if i = 1 ∧ j = 1 then ![4, 0, 0] else 0 := by
  fin_cases i <;> fin_cases j
  · refine hasDerivAt_paramSecondPartial_zero ?_
    simp_rw [paramVec_saddleSurf]
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · refine hasDerivAt_paramSecondPartial_zero ?_
    simp_rw [paramVec_saddleSurf]
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k <;> simpa using hasDerivAt_const (0 : ℝ) _
  · refine hasDerivAt_paramSecondPartial_one ?_
    simp_rw [paramVec_saddleSurf]
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k <;> simpa using hasDerivAt_const (0 : ℝ) _
  · refine hasDerivAt_paramSecondPartial_one ?_
    simp_rw [paramVec_saddleSurf]
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 4
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)

private lemma saddleSurf_firstFundForm :
    bilinFirstFundForm lorentzBilin3 saddleSurf 0 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j
  simp_rw [bilinFirstFundForm_apply, paramVec_saddleSurf, lorentzBilin3_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma saddleSurf_firstFundForm_inv :
    (bilinFirstFundForm lorentzBilin3 saddleSurf 0 0)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  have hreg : IsBilinSurfaceRegularAt lorentzBilin3 saddleSurf 0 0 := by
    rw [isBilinSurfaceRegularAt_iff, saddleSurf_firstFundForm, Matrix.det_fin_two]
    norm_num
  rw [bilinFirstFundForm_inv hreg, saddleSurf_firstFundForm, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private lemma saddleSurf_secondFundForm :
    bilinSecondFundForm lorentzBilin3 saddleSurf saddleNorm 0 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 4 := by
  ext i j
  simp_rw [bilinSecondFundForm_apply, paramSecondPartial_saddleSurf, lorentzBilin3_apply]
  fin_cases i <;> fin_cases j <;> simp [saddleNorm]

private lemma saddleSurf_K :
    bilinGaussCurvature lorentzBilin3 saddleSurf saddleNorm 0 0 = -8 := by
  rw [bilinGaussCurvature_def, bilinShapeOp_def, saddleSurf_firstFundForm_inv,
    saddleSurf_secondFundForm]
  simp [saddleNorm, lorentzBilin3_apply, Matrix.det_fin_two]
  norm_num

private lemma saddleSurf_H :
    bilinMeanCurvature lorentzBilin3 saddleSurf saddleNorm 0 0 = -1 := by
  rw [bilinMeanCurvature_def, bilinShapeOp_def, saddleSurf_firstFundForm_inv,
    saddleSurf_secondFundForm]
  simp [saddleNorm, lorentzBilin3_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]
  norm_num

/-- **Positive non-vacuity witness:** in `(Fin 3 → ℝ, lorentzBilin3)`, the hyperbolic paraboloid
`(s, t) ↦ (s² + 2t², s, t)` with unit normal `(1 + 4s² - 16t²)⁻¹/² (1, -2s, 4t)` near `(0, 0)`
satisfies `det g ≠ 0`, `B(N, N) = 1`, `K = -8 ≠ 0`, `H = -1 ≠ 0`, and the Weingarten curvature
relations. -/
theorem exists_bilinSurface_regular_weingarten_witness :
    ∃ (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) (x N : ℝ → ℝ → Fin 3 → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ),
      B.toBilinForm.IsSymm ∧ ContDiff ℝ 2 (Function.uncurry x) ∧
        DifferentiableAt ℝ (Function.uncurry N) (0, 0) ∧
        (∀ᶠ p in nhds ((0 : ℝ), (0 : ℝ)), IsBilinUnitNormalAt B x N p.1 p.2) ∧
        B (N 0 0) (N 0 0) = 1 ∧ IsBilinSurfaceRegularAt B x 0 0 ∧
        (∀ i : Fin 2, paramVec N 0 0 i = ∑ e : Fin 2, W i e • paramVec x 0 0 e) ∧
        bilinGaussCurvature B x N 0 0 = -8 ∧ bilinGaussCurvature B x N 0 0 ≠ 0 ∧
        bilinMeanCurvature B x N 0 0 = -1 ∧ bilinMeanCurvature B x N 0 0 ≠ 0 ∧
        W.det = bilinGaussCurvature B x N 0 0 ∧
        bilinWeingartenMeanCurvature W = -bilinMeanCurvature B x N 0 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => -2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 4
  refine ⟨lorentzBilin3, saddleSurf, saddleNorm, W, lorentzBilin3_isSymm, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : Function.uncurry saddleSurf = fun p : ℝ × ℝ ↦
        ![p.1 ^ 2 + 2 * p.2 ^ 2, p.1, p.2] := by funext p; rfl
    rw [hx]
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact (contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
    · exact contDiff_fst
    · exact contDiff_snd
  · let φ : ℝ × ℝ → ℝ := fun p ↦ 1 + 4 * p.1 ^ 2 - 16 * p.2 ^ 2
    have hφ : DifferentiableAt ℝ φ (0, 0) :=
      ((differentiableAt_const 1).add ((differentiableAt_fst.pow 2).const_mul 4)).sub
        ((differentiableAt_snd.pow 2).const_mul 16)
    have hsqrt : DifferentiableAt ℝ (fun p ↦ (Real.sqrt (φ p))⁻¹) (0, 0) :=
      (hφ.sqrt (by norm_num [φ])).inv (by norm_num [φ])
    have hv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (![1, -2 * p.1, 4 * p.2] : Fin 3 → ℝ)) (0, 0) :=
      differentiableAt_pi.mpr fun k ↦ by
        fin_cases k
        · exact differentiableAt_const 1
        · exact differentiableAt_fst.const_mul (-2)
        · exact differentiableAt_snd.const_mul 4
    exact hsqrt.smul hv
  · have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 1 / 4} :=
      isOpen_Iio.preimage (continuous_abs.comp continuous_snd)
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | |p.2| < 1 / 4} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hpos : 0 < 1 + 4 * p.1 ^ 2 - 16 * p.2 ^ 2 := by
      have hp2 : p.2 ^ 2 < (1 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_lt.mp hp])
        (abs_lt.mp hp).2
      nlinarith [sq_nonneg p.1]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hnorm : lorentzBilin3 (saddleNorm p.1 p.2) (saddleNorm p.1 p.2) = 1 := by
        simp only [saddleNorm, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          lorentzBilin3_apply]
        have hvec : (![1, -2 * p.1, 4 * p.2] : Fin 3 → ℝ) 0 * ![1, -2 * p.1, 4 * p.2] 0 +
            ![1, -2 * p.1, 4 * p.2] 1 * ![1, -2 * p.1, 4 * p.2] 1 -
            ![1, -2 * p.1, 4 * p.2] 2 * ![1, -2 * p.1, 4 * p.2] 2 =
            1 + 4 * p.1 ^ 2 - 16 * p.2 ^ 2 := by
          simp; ring
        rw [hvec]
        have hsq : Real.sqrt (1 + 4 * p.1 ^ 2 - 16 * p.2 ^ 2) ^ 2 =
            1 + 4 * p.1 ^ 2 - 16 * p.2 ^ 2 := Real.sq_sqrt hpos.le
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        exact hsq.symm
      rw [hnorm]; norm_num
    · rw [paramVec_saddleSurf]
      fin_cases i <;> simp [saddleNorm, lorentzBilin3_apply] <;> ring
  · simp [saddleNorm, lorentzBilin3_apply]
  · rw [isBilinSurfaceRegularAt_iff, saddleSurf_firstFundForm, Matrix.det_fin_two]; norm_num
  · have hNs : paramVec saddleNorm 0 0 0 = ![0, -2, 0] := by
      rw [paramVec_zero]
      refine hasDerivAt_paramPartialS ?_
      have hs : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (1 + 4 * u ^ 2))⁻¹) 0 0 := by
        have hu : HasDerivAt (fun u : ℝ ↦ 1 + 4 * u ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_add 1
        have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + 4 * u ^ 2)) 0 0 := by
          simpa using hu.sqrt (by norm_num)
        have hs0 := hsq.inv (by norm_num)
        rw [show -0 / Real.sqrt (1 + 4 * 0 ^ 2) ^ 2 = 0 by norm_num] at hs0
        exact hs0
      have hv : HasDerivAt (fun u : ℝ ↦ (![1, -2 * u, 0] : Fin 3 → ℝ)) ![0, -2, 0] 0 :=
        hasDerivAt_pi.mpr fun k ↦ by
          fin_cases k
          · simpa using hasDerivAt_const (0 : ℝ) 1
          · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-2)
          · simpa using hasDerivAt_const (0 : ℝ) 0
      have hsaddle : (fun u : ℝ ↦ saddleNorm u 0) =
          fun u ↦ (Real.sqrt (1 + 4 * u ^ 2))⁻¹ • ![1, -2 * u, 0] := by
        funext u
        simp only [saddleNorm, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      rw [hsaddle]
      have hsmul := hs.smul hv
      rw [show (Real.sqrt (1 + 4 * 0 ^ 2))⁻¹ • (![0, -2, 0] : Fin 3 → ℝ) +
          (0 : ℝ) • ![1, -2 * 0, 0] = ![0, -2, 0] by simp] at hsmul
      exact hsmul
    have hNt : paramVec saddleNorm 0 0 1 = ![0, 0, 4] := by
      rw [paramVec_one]
      refine hasDerivAt_paramPartialT ?_
      have ht : HasDerivAt (fun r : ℝ ↦ (Real.sqrt (1 - 16 * r ^ 2))⁻¹) 0 0 := by
        have hr : HasDerivAt (fun r : ℝ ↦ 1 - 16 * r ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 16).const_sub 1
        have hsq : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - 16 * r ^ 2)) 0 0 := by
          simpa using hr.sqrt (by norm_num)
        have ht0 := hsq.inv (by norm_num)
        rw [show -0 / Real.sqrt (1 - 16 * 0 ^ 2) ^ 2 = 0 by norm_num] at ht0
        exact ht0
      have hv : HasDerivAt (fun r : ℝ ↦ (![1, 0, 4 * r] : Fin 3 → ℝ)) ![0, 0, 4] 0 :=
        hasDerivAt_pi.mpr fun k ↦ by
          fin_cases k
          · simpa using hasDerivAt_const (0 : ℝ) 1
          · simpa using hasDerivAt_const (0 : ℝ) 0
          · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 4
      have hsaddle : (fun r : ℝ ↦ saddleNorm 0 r) =
          fun r ↦ (Real.sqrt (1 - 16 * r ^ 2))⁻¹ • ![1, 0, 4 * r] := by
        funext r
        simp only [saddleNorm, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
      rw [hsaddle]
      have hsmul := ht.smul hv
      rw [show (Real.sqrt (1 - 16 * 0 ^ 2))⁻¹ • (![0, 0, 4] : Fin 3 → ℝ) +
          (0 : ℝ) • ![1, 0, 4 * 0] = ![0, 0, 4] by simp] at hsmul
      exact hsmul
    intro i
    simp_rw [paramVec_saddleSurf]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hNs, Fin.sum_univ_two]; ext k; fin_cases k <;> simp [W]
    · rw [hNt, Fin.sum_univ_two]; ext k; fin_cases k <;> simp [W]
  · exact saddleSurf_K
  · rw [saddleSurf_K]; norm_num
  · exact saddleSurf_H
  · rw [saddleSurf_H]; norm_num
  · rw [saddleSurf_K, Matrix.det_fin_two]; norm_num [W]
  · rw [saddleSurf_H, bilinWeingartenMeanCurvature_def]
    simp [Matrix.trace, Matrix.diag, W]; norm_num

/-- **Degenerate non-vacuity witness:** the surface `(s, t) ↦ (s², t, 0)` in
`(Fin 3 → ℝ, lorentzBilin3)` has vanishing `s`-partial at `(0, 0)`, hence is not regular
(`det g(0, 0) = 0`). -/
theorem exists_bilinSurface_degenerate_witness :
    ∃ (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) (x : ℝ → ℝ → Fin 3 → ℝ),
      B.toBilinForm.IsSymm ∧ ¬ IsBilinSurfaceRegularAt B x 0 0 := by
  refine ⟨lorentzBilin3, fun s t ↦ ![s ^ 2, t, 0], lorentzBilin3_isSymm, ?_⟩
  have hx0 : paramVec (fun s t : ℝ ↦ ![s ^ 2, t, 0]) 0 0 0 = 0 := by
    rw [paramVec_zero]
    refine hasDerivAt_paramPartialS (hasDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k
    · simpa using hasDerivAt_pow 2 (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [isBilinSurfaceRegularAt_iff, not_not, Matrix.det_fin_two, bilinFirstFundForm_apply,
    bilinFirstFundForm_apply, bilinFirstFundForm_apply, bilinFirstFundForm_apply, hx0]
  simp

end Witnesses

end PseudoEuclidean

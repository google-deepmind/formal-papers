/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Matrix-Metric Divergence-Form Laplacian, Block-Diagonal Splitting, and SPD Interval Averages

This module develops coordinate divergence-form Laplace–Beltrami formulas for matrix-valued
Riemannian metrics `TauCeti.Manifold.matrixRiemannianMetric` on `EuclideanSpace ℝ (Fin n)`,
block-diagonal time-space metric splitting on `Fin (1 + d)`, and interval-averaged symmetric
positive-definite matrix fields:

1. **Coordinate volume density and divergence-form Laplace–Beltrami**: on
   `TauCeti.WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)`, we evaluate `chartGramMatrix`
   and `chartVolumeDensity` via the change-of-basis matrix `stdToFinBasisMatrix` from
   `Module.finBasis` to `EuclideanSpace.basisFun`, evaluate `TauCeti.riemannianJacobian` in the
   standard basis as `√((g x).det)`, evaluate `localFrameCoeff` of `mgradient`, and deduce from
   `TauCeti.chartVolumeDensity_mul_divergence` the coordinate divergence-form Laplace–Beltrami
   identity
   `√((g x).det) * Δ_g f(x) = ∑ i, ∂_i (√((g z).det) * ∑ j, (g z)⁻¹ i j * ∂_j f z)(x)`
   together with its constant-determinant simplification (`∀ x, (g x).det = c`, `0 < c`), in which
   all `√det` volume-distortion factors cancel out:
   `Δ_g f(x) = ∑ i, ∂_i (∑ j, (g z)⁻¹ i j * ∂_j f z)(x)`.
2. **Block-diagonal `(1 + d) × (1 + d)` time-space metrics**: we define
   `blockDiagMatrix α M : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ` with `(0, 0)` entry `α`, vanishing
   time-space off-diagonal blocks, and spatial block `M`, prove determinant, multiplication,
   nonsingular-inverse, symmetry, and `Matrix.PosDef` characterizations, and establish for
   `G(t, x) = blockDiagMatrix (1 / a ^ 2) (g t x)` (`a ≠ 0`) both the squared Riemannian gradient
   splitting `‖∇_G F‖_G ^ 2 = a ^ 2 * (∂_t F) ^ 2 + ‖∇_{g_t} F(t, ·)‖_{g_t} ^ 2` and the
   constant/unit-determinant time-space Laplace–Beltrami splitting
   `Δ_G F = a ^ 2 * ∂_t^2 F + Δ_{g_t} F(t, ·)`.
3. **Interval-averaged SPD matrix fields**: we define `matrixIntervalAverage a b A` on `[a, b]`
   and prove preservation of symmetry (`Matrix.IsSymm`) and positive-definiteness (`Matrix.PosDef`)
   under continuity on `[a, b]` with `a < b`.
4. **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**: the flat Euclidean metric
   `g = 1` (`Δ_1 f = ∂_0^2 f + ∂_1^2 f`), a non-constant unimodular shear metric
   `[[1, x₁], [x₁, 1 + x₁^2]]` (`det = 1`, `PosDef`, zero volume-distortion drift), and a
   variable-determinant metric `diag(exp(2 x₀), 1)` exhibiting a nonzero volume-distortion drift
   term that invalidates the constant-determinant formula when `det g` varies.

## Main declarations

* `TauCeti.Manifold.finBasisReindex`, `TauCeti.Manifold.stdToFinBasisMatrix`,
  `TauCeti.Manifold.finToStdBasisMatrix`,
  `TauCeti.Manifold.chartGramMatrix_submatrix_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.chartVolumeDensity_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.gram_basisFun_toWithMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.riemannianJacobian_toWithMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.localFrameCoeff_mgradient_withMetric_matrixRiemannianMetric`: chart Gram
  matrix, volume density, standard-basis Jacobian, and `mgradient` local-frame coefficients.
* `TauCeti.Manifold.laplaceBeltrami_withMetric_matrixRiemannianMetric_mul_sqrt_det`,
  `TauCeti.Manifold.laplaceBeltrami_withMetric_matrixRiemannianMetric`,
  `TauCeti.Manifold.laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const`:
  divergence-form coordinate Laplace–Beltrami formulas and constant-determinant simplification.
* `TauCeti.Manifold.timeSpaceJoin`, `TauCeti.Manifold.timeSpaceJoin_def`,
  `TauCeti.Manifold.blockDiagMatrix`, `TauCeti.Manifold.blockDiagMatrix_def`,
  `TauCeti.Manifold.det_blockDiagMatrix`, `TauCeti.Manifold.blockDiagMatrix_mul`,
  `TauCeti.Manifold.blockDiagMatrix_inv`, `TauCeti.Manifold.isSymm_blockDiagMatrix_iff`,
  `TauCeti.Manifold.posDef_blockDiagMatrix_iff`: time-space coordinate packing and block-diagonal
  `(1 + d) × (1 + d)` matrix algebra.
* `TauCeti.Manifold.timeSpaceBlockMatrix`, `TauCeti.Manifold.timeSpaceBlockMatrix_def`,
  `TauCeti.Manifold.posDef_timeSpaceBlockMatrix`, `TauCeti.Manifold.timeSpaceBlockMatrix_inv`,
  `TauCeti.Manifold.norm_sq_mgradient_timeSpaceBlockMatrix`,
  `TauCeti.Manifold.laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_const`,
  `TauCeti.Manifold.laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_one`: block-diagonal time-space
  metric field, inverse, squared gradient splitting, and constant/unit-determinant Laplacian
  splitting.
* `TauCeti.Manifold.matrixIntervalAverage`, `TauCeti.Manifold.matrixIntervalAverage_def`,
  `TauCeti.Manifold.matrixIntervalAverage_apply`, `TauCeti.Manifold.isSymm_matrixIntervalAverage`,
  `TauCeti.Manifold.posDef_matrixIntervalAverage`: interval average of matrix fields and SPD
  preservation.
* `TauCeti.Manifold.laplaceBeltrami_const_one_fin_two`, `TauCeti.Manifold.shearMetricFinTwo`,
  `TauCeti.Manifold.shearMetricFinTwo_def`, `TauCeti.Manifold.det_and_posDef_shearMetricFinTwo`,
  `TauCeti.Manifold.laplaceBeltrami_shearMetricFinTwo`, `TauCeti.Manifold.expDiagMetricFinTwo`,
  `TauCeti.Manifold.expDiagMetricFinTwo_def`, `TauCeti.Manifold.det_and_posDef_expDiagMetricFinTwo`,
  `TauCeti.Manifold.laplaceBeltrami_expDiagMetricFinTwo_drift_ne_zero`: concrete `[Nontrivial]`
  positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Gary Froyland, Péter Koltai, *Detecting the birth and death of finite-time coherent sets*,
  arXiv:2103.16286 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Riemannian.Tensor Set Topology
open scoped ContDiff Manifold Matrix Topology

namespace TauCeti.Manifold

/-! ### 1. Coordinate Volume Density and Divergence-Form Laplace–Beltrami -/

section CoordinateDivergence

variable {n : ℕ} {m : ℕ∞ω}
  {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
  {hg_pos : ∀ x, (g x).PosDef}

/-- Reindexing of `Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))` along `Fin n`. -/
def finBasisReindex (n : ℕ) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex (finCongr finrank_euclideanSpace_fin)

/-- Definitional unfolding of `finBasisReindex`. -/
theorem finBasisReindex_def (n : ℕ) :
    finBasisReindex n =
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).reindex
        (finCongr finrank_euclideanSpace_fin) := rfl

/-- Change-of-basis matrix from `finBasisReindex n` to `EuclideanSpace.basisFun (Fin n) ℝ`. -/
def stdToFinBasisMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (finBasisReindex n)

/-- Definitional unfolding of `stdToFinBasisMatrix`. -/
theorem stdToFinBasisMatrix_def (n : ℕ) :
    stdToFinBasisMatrix n =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (finBasisReindex n) := rfl

/-- Change-of-basis matrix from `EuclideanSpace.basisFun (Fin n) ℝ` to `finBasisReindex n`. -/
def finToStdBasisMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (finBasisReindex n).toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Definitional unfolding of `finToStdBasisMatrix`. -/
theorem finToStdBasisMatrix_def (n : ℕ) :
    finToStdBasisMatrix n =
      (finBasisReindex n).toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := rfl

private lemma stdToFin_mul_finToStd (n : ℕ) :
    stdToFinBasisMatrix n * finToStdBasisMatrix n = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (finBasisReindex n)

private lemma det_stdToFinBasisMatrix_ne_zero (n : ℕ) : (stdToFinBasisMatrix n).det ≠ 0 := by
  have hmul : (stdToFinBasisMatrix n).det * (finToStdBasisMatrix n).det = 1 := by
    rw [← Matrix.det_mul, stdToFin_mul_finToStd, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hmul

private lemma finBasisReindex_eq_sum_stdToFin (n : ℕ) (k : Fin n) :
    finBasisReindex n k = ∑ i, stdToFinBasisMatrix n i k • EuclideanSpace.single i 1 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr (finBasisReindex n k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [stdToFinBasisMatrix, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

private lemma finBasisReindex_apply_coord (n : ℕ) (k i : Fin n) :
    (finBasisReindex n k) i = stdToFinBasisMatrix n i k := by
  rw [finBasisReindex_eq_sum_stdToFin]; simp [EuclideanSpace.single, Pi.single_apply]

private lemma chartLocalFrame_withMetric_coord
    (α p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p
        (chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α k p) =
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)) k := by
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      WithMetric.ofWithMetric p
      (chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α k p) =
      chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α.ofWithMetric k p.ofWithMetric :=
    WithMetric.mfderiv_ofWithMetric_chartLocalFrame α p k
  rw [WithMetric.mfderiv_ofWithMetric_apply] at h1
  rw [h1, chartLocalFrame_eq_symmL, TangentBundle.symmL_model_space]; rfl

/-- Evaluation of `chartGramMatrix` on `WithMetric (matrixRiemannianMetric ...)` at any point `p`:
reindexed along `finCongr finrank_euclideanSpace_fin`, it equals
`(stdToFinBasisMatrix n)ᵀ * g p.ofWithMetric * stdToFinBasisMatrix n`. -/
theorem chartGramMatrix_submatrix_withMetric_matrixRiemannianMetric
    (α p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :
    (chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α p).submatrix
        (finCongr finrank_euclideanSpace_fin).symm
        (finCongr finrank_euclideanSpace_fin).symm =
      (stdToFinBasisMatrix n)ᵀ * g p.ofWithMetric * stdToFinBasisMatrix n := by
  ext a b
  simp only [Matrix.submatrix_apply, chartGramMatrix_apply, inner_withMetric_matrixRiemannianMetric,
    chartLocalFrame_withMetric_coord]
  have hre (k : Fin n) :
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
        ((finCongr finrank_euclideanSpace_fin).symm k) = finBasisReindex n k := by
    simp [finBasisReindex, Module.Basis.reindex_apply]
  rw [hre a, hre b]
  simp_rw [finBasisReindex_apply_coord]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluation of `chartVolumeDensity` on `WithMetric (matrixRiemannianMetric ...)`: it equals
`|(stdToFinBasisMatrix n).det| * √((g p.ofWithMetric).det)`. -/
theorem chartVolumeDensity_withMetric_matrixRiemannianMetric
    (α p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) :
    chartVolumeDensity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α p =
      |(stdToFinBasisMatrix n).det| * Real.sqrt (g p.ofWithMetric).det := by
  rw [chartVolumeDensity_def]
  have hdet : (chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α p).det =
      ((chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α p).submatrix
        (finCongr finrank_euclideanSpace_fin).symm
        (finCongr finrank_euclideanSpace_fin).symm).det :=
    (Matrix.det_submatrix_equiv_self (finCongr finrank_euclideanSpace_fin).symm _).symm
  rw [hdet, chartGramMatrix_submatrix_withMetric_matrixRiemannianMetric,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show (stdToFinBasisMatrix n).det * (g p.ofWithMetric).det * (stdToFinBasisMatrix n).det =
      (stdToFinBasisMatrix n).det ^ 2 * (g p.ofWithMetric).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- In the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`, the Gram matrix of the
coordinate differential of `WithMetric.toWithMetric (matrixRiemannianMetric ...)` at `x` equals
`g x`. -/
theorem gram_basisFun_toWithMetric_matrixRiemannianMetric (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) x
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) = g x := by
  ext i j
  rw [Matrix.gram_apply, WithMetric.mfderiv_toWithMetric x,
    inner_withMetric_matrixRiemannianMetric]
  change ∑ p : Fin n, ∑ q : Fin n, g x p q *
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) p *
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) q = g x i j
  simp [EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']

/-- In the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`, the Riemannian Jacobian
`TauCeti.riemannianJacobian` of `WithMetric.toWithMetric (matrixRiemannianMetric ...)` at `x`
equals `√((g x).det)`. -/
@[simp, grind =]
theorem riemannianJacobian_toWithMetric_matrixRiemannianMetric (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.riemannianJacobian (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos)) x =
      Real.sqrt (g x).det := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram,
    gram_basisFun_toWithMetric_matrixRiemannianMetric]

private lemma localFrameCoeff_withMetric_eq
    (α p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p) (k : Fin n) :
    (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).localFrameCoeff
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
          ((finCongr finrank_euclideanSpace_fin).symm k) p v =
      ∑ i, finToStdBasisMatrix n k i *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v) i := by
  have hp : p ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).baseSet := by simp
  rw [Trivialization.localFrameCoeff_apply_of_mem_baseSet
    (e := trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α)
    (b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))) (x := p) hp (s := fun _ ↦ v),
    Trivialization.basisAt]
  have hle : ((trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).linearEquivAt ℝ p hp) v =
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v := by
    rw [Trivialization.linearEquivAt_apply,
      ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp,
      Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp,
      WithMetric.trivializationAt_apply_snd, trivializationAt_model_space_apply]; rfl
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, hle]
  set w := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p v
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hrepr : (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))).repr
      (EuclideanSpace.single i (1 : ℝ)) ((finCongr finrank_euclideanSpace_fin).symm k) =
      finToStdBasisMatrix n k i := by
    simp only [finToStdBasisMatrix, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, finBasisReindex, Module.Basis.repr_reindex_apply]
  rw [hrepr, mul_comm]

/-- Evaluation of `localFrameCoeff` of `mgradient` on `WithMetric (matrixRiemannianMetric ...)` in
terms of `(g p.ofWithMetric)⁻¹` and standard coordinate partial derivatives. -/
theorem localFrameCoeff_mgradient_withMetric_matrixRiemannianMetric
    (α p : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
    (f : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos) → ℝ) (k : Fin n) :
    (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).localFrameCoeff
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
          ((finCongr finrank_euclideanSpace_fin).symm k) p
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p) =
      ∑ i : Fin n, finToStdBasisMatrix n k i *
        ∑ j : Fin n, (g p.ofWithMetric)⁻¹ i j *
          fderiv ℝ (f ∘ WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos))
            p.ofWithMetric (EuclideanSpace.single j 1) := by
  rw [localFrameCoeff_withMetric_eq]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (finToStdBasisMatrix n k i * ·) ?_
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  have hf_comp : (f ∘ WithMetric.toWithMetric gM) ∘ WithMetric.ofWithMetric = f := by
    ext q; simp [gM]
  have hp_comp : WithMetric.toWithMetric gM p.ofWithMetric = p :=
    WithMetric.toWithMetric_ofWithMetric gM p
  simpa only [hf_comp, hp_comp] using mgradient_withMetric_matrixRiemannianMetric_coord
    (g := g) (hg_smooth := hg_smooth) (hg_pos := hg_pos) (f ∘ WithMetric.toWithMetric gM)
    p.ofWithMetric i

/-- Coordinate divergence-form Laplace–Beltrami identity on
`WithMetric (matrixRiemannianMetric ...)`: for a `C¹` metric field `g` and `C²` function `f`,
`√((g x).det) * Δ_g f(x) = ∑ i, ∂_i (√((g z).det) * ∑ j, (g z)⁻¹ i j * ∂_j f z)(x)`. -/
theorem laplaceBeltrami_withMetric_matrixRiemannianMetric_mul_sqrt_det
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (g x).det *
        laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x) =
      ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det *
        ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1) := by
  let gM := matrixRiemannianMetric g hg_smooth hg_pos
  let p := WithMetric.toWithMetric gM x
  have hf_md : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 2
      (f ∘ (WithMetric.ofWithMetric : WithMetric gM → EuclideanSpace ℝ (Fin n))) :=
    (contMDiff_iff_contDiff.mpr hf).comp (WithMetric.contMDiff_ofWithMetric (g := gM))
  have hgrad_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))).tangent
      (fun q ↦ (⟨q, mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric) q⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (WithMetric gM))) p :=
    (contMDiffAt_mgradient (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := 1)
      hf_md.contMDiffAt).mdifferentiableAt one_ne_zero
  have hp_base : p ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).baseSet := by simp
  have hdiv := chartVolumeDensity_mul_divergence (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    p hp_base hgrad_md
  rw [← laplaceBeltrami_def] at hdiv
  let c : ℝ := |(stdToFinBasisMatrix n).det|
  have hρ_pos : 0 < c := abs_pos.mpr (det_stdToFinBasisMatrix_ne_zero n)
  have hρ_eq : chartVolumeDensity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p p =
      c * Real.sqrt (g x).det := chartVolumeDensity_withMetric_matrixRiemannianMetric p p
  have hsqrt_g : ContDiff ℝ 1 (fun z ↦ Real.sqrt (g z).det) :=
    ContDiff.sqrt (ContDiff.matrix_det fun i j ↦ (hg_smooth i j).of_le hm)
      fun z ↦ (hg_pos z).det_pos.ne'
  have hinv_g : ∀ i j, ContDiff ℝ 1 (fun z ↦ (g z)⁻¹ i j) := fun i j ↦
    contDiff_matrix_inv_entry (fun a b ↦ (hg_smooth a b).of_le hm)
      (fun z ↦ (hg_pos z).det_pos.ne') i j
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  let ψ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i z ↦
    Real.sqrt (g z).det * ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1)
  have hψ_diff (i : Fin n) : DifferentiableAt ℝ (ψ i) x :=
    (hsqrt_g.differentiable one_ne_zero x).mul <| DifferentiableAt.fun_sum fun j _ ↦
      ((hinv_g i j).differentiable one_ne_zero x).mul
        ((hdf.differentiable one_ne_zero x).clm_apply (differentiableAt_const _))
  have hsum_lhs : ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun q ↦
        chartVolumeDensity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p q *
          (trivializationAt (EuclideanSpace ℝ (Fin n))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).localFrameCoeff
              𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))) k q
              (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric) q))
        p (chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p k p) =
      c * ∑ i : Fin n, fderiv ℝ (ψ i) x (EuclideanSpace.single i 1) := by
    rw [← (finCongr finrank_euclideanSpace_fin).symm.sum_comp]
    have hterm (k : Fin n) :
        (fun q : WithMetric gM ↦
          chartVolumeDensity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p q *
            (trivializationAt (EuclideanSpace ℝ (Fin n))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).localFrameCoeff
                𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
                ((finCongr finrank_euclideanSpace_fin).symm k) q
                (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric) q)) =
        (fun z ↦ c * ∑ i : Fin n, finToStdBasisMatrix n k i * ψ i z) ∘
          WithMetric.ofWithMetric := by
      ext q
      rw [Function.comp_apply, chartVolumeDensity_withMetric_matrixRiemannianMetric,
        localFrameCoeff_mgradient_withMetric_matrixRiemannianMetric, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hf_id : (f ∘ WithMetric.ofWithMetric) ∘ WithMetric.toWithMetric gM = f := by ext z; simp
      rw [hf_id]; dsimp only [c, ψ]; ring
    have hmv (k : Fin n) :
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun q ↦
          chartVolumeDensity (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p q *
            (trivializationAt (EuclideanSpace ℝ (Fin n))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p).localFrameCoeff
                𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))
                ((finCongr finrank_euclideanSpace_fin).symm k) q
                (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric) q))
          p (chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p
            ((finCongr finrank_euclideanSpace_fin).symm k) p) =
        c * ∑ i : Fin n, finToStdBasisMatrix n k i *
          ∑ l : Fin n, stdToFinBasisMatrix n l k *
            fderiv ℝ (ψ i) x (EuclideanSpace.single l 1) := by
      rw [hterm k, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_eq_fderiv]
      have hcast : NormedSpace.fromTangentSpace p.ofWithMetric
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            WithMetric.ofWithMetric p (chartLocalFrame (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) p
              ((finCongr finrank_euclideanSpace_fin).symm k) p)) = finBasisReindex n k := by
        rw [WithMetric.mfderiv_ofWithMetric_apply]
        exact (chartLocalFrame_withMetric_coord p p _).trans (by
          simp [finBasisReindex, Module.Basis.reindex_apply])
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcast]
      have hlin : (fun z ↦ c * ∑ i : Fin n, finToStdBasisMatrix n k i * ψ i z) =
          c • ∑ i : Fin n, finToStdBasisMatrix n k i • ψ i := by ext z; simp [Finset.mul_sum]
      change (fderiv ℝ (fun z ↦ c * ∑ i : Fin n, finToStdBasisMatrix n k i * ψ i z) x)
        (finBasisReindex n k) = _
      rw [hlin, fderiv_const_smul (DifferentiableAt.sum fun i _ ↦ (hψ_diff i).const_smul _),
        fderiv_sum (fun i _ ↦ (hψ_diff i).const_smul _)]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, fderiv_const_smul (hψ_diff _)]
      refine congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [finBasisReindex_eq_sum_stdToFin n k, map_sum]; simp only [map_smul, smul_eq_mul]
    simp_rw [hmv, ← Finset.mul_sum]
    refine congrArg (c * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (∑ k : Fin n, finToStdBasisMatrix n k i *
        ∑ l : Fin n, stdToFinBasisMatrix n l k *
          fderiv ℝ (ψ i) x (EuclideanSpace.single l 1)) =
        ∑ l : Fin n, (stdToFinBasisMatrix n * finToStdBasisMatrix n) l i *
          fderiv ℝ (ψ i) x (EuclideanSpace.single l 1) := by
      trans ∑ k : Fin n, ∑ l : Fin n, finToStdBasisMatrix n k i *
          (stdToFinBasisMatrix n l k * fderiv ℝ (ψ i) x (EuclideanSpace.single l 1))
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, stdToFin_mul_finToStd]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsum_lhs, hρ_eq] at hdiv
  exact mul_left_cancel₀ hρ_pos.ne' (by simpa [c, mul_assoc] using hdiv)

/-- Explicit coordinate divergence-form formula for `laplaceBeltrami` on
`WithMetric (matrixRiemannianMetric ...)`:
`Δ_g f(x) = (√((g x).det))⁻¹ * ∑ i, ∂_i (√((g z).det) * ∑ j, (g z)⁻¹ i j * ∂_j f z)(x)`. -/
theorem laplaceBeltrami_withMetric_matrixRiemannianMetric
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (EuclideanSpace ℝ (Fin n))
      (fun q : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    (hm : 1 ≤ m) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x) =
      (Real.sqrt (g x).det)⁻¹ *
        ∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det *
          ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
            x (EuclideanSpace.single i 1) := by
  have hsqrt_ne : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.mpr (hg_pos x).det_pos).ne'
  exact eq_inv_mul_iff_mul_eq₀ hsqrt_ne |>.mpr
    (laplaceBeltrami_withMetric_matrixRiemannianMetric_mul_sqrt_det
      (g := g) (hg_smooth := hg_smooth) (hg_pos := hg_pos) hm hf x)

/-- **Constant-determinant simplification of the Laplace–Beltrami operator.**
When `(g z).det = c` is constant across `z : EuclideanSpace ℝ (Fin n)` (note `0 < c` automatically
since `g x` is positive-definite), the volume-distortion factor `√((g z).det)` cancels and
`Δ_g f(x) = ∑ i, ∂_i (∑ j, (g z)⁻¹ i j * ∂_j f z)(x)`. -/
theorem laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)}
    {hg_pos : ∀ x, (g x).PosDef}
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
      (EuclideanSpace ℝ (Fin n))
      (fun q : WithMetric (matrixRiemannianMetric g hg_smooth hg_pos) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)]
    (hm : 1 ≤ m) {c : ℝ} (hdet : ∀ z, (g z).det = c)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (matrixRiemannianMetric g hg_smooth hg_pos) x) =
      ∑ i : Fin n, fderiv ℝ (fun z ↦
        ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1) := by
  have hc_pos : 0 < c := hdet x ▸ (hg_pos x).det_pos
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hinv_g : ∀ i j, ContDiff ℝ 1 (fun z ↦ (g z)⁻¹ i j) := fun i j ↦
    contDiff_matrix_inv_entry (fun a b ↦ (hg_smooth a b).of_le hm)
      (fun z ↦ (hg_pos z).det_pos.ne') i j
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hinner_diff (i : Fin n) : DifferentiableAt ℝ (fun z ↦
      ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1)) x :=
    DifferentiableAt.fun_sum fun j _ ↦
      ((hinv_g i j).differentiable one_ne_zero x).mul
        ((hdf.differentiable one_ne_zero x).clm_apply (differentiableAt_const _))
  rw [laplaceBeltrami_withMetric_matrixRiemannianMetric hm hf x, hdet x]
  have hrew : (∑ i : Fin n, fderiv ℝ (fun z ↦ Real.sqrt (g z).det *
      ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1)) =
      Real.sqrt c * ∑ i : Fin n, fderiv ℝ (fun z ↦
        ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun z ↦ Real.sqrt (g z).det *
        ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
        Real.sqrt c • (fun z ↦
          ∑ j : Fin n, (g z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1)) := by
      ext z; simp [hdet z]
    rw [hfun, fderiv_const_smul (hinner_diff i), smul_apply, smul_eq_mul]
  rw [hrew, inv_mul_cancel_left₀ hsqrt_ne]

end CoordinateDivergence

/-! ### 2. Block-Diagonal Time-Space Matrices and Operator Splitting -/

section BlockDiagMatrix

variable {d : ℕ}

/-- Combine a scalar temporal coordinate `t : ℝ` and a spatial vector
`x : EuclideanSpace ℝ (Fin d)` into `(t, x) : EuclideanSpace ℝ (Fin (1 + d))`. -/
def timeSpaceJoin (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (1 + d)) :=
  WithLp.toLp 2 (Fin.addCases (fun _ : Fin 1 ↦ t) (fun i : Fin d ↦ x i))

/-- Definitional unfolding of `timeSpaceJoin`. -/
theorem timeSpaceJoin_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeSpaceJoin t x =
      WithLp.toLp 2 (Fin.addCases (fun _ : Fin 1 ↦ t) (fun i : Fin d ↦ x i)) :=
  rfl

private lemma castAdd_zero_eq_zero : Fin.castAdd d (0 : Fin 1) = (0 : Fin (1 + d)) := rfl

private lemma zero_ne_natAdd_one (j : Fin d) : (0 : Fin (1 + d)) ≠ Fin.natAdd 1 j := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

@[simp, grind =]
theorem timeSpaceJoin_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeSpaceJoin t x 0 = t := by
  change Fin.addCases (fun _ : Fin 1 ↦ t) (fun i : Fin d ↦ x i) (Fin.castAdd d 0) = t
  exact Fin.addCases_left 0

@[simp, grind =]
theorem timeSpaceJoin_natAdd (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    timeSpaceJoin t x (Fin.natAdd 1 i) = x i := by
  change Fin.addCases (fun _ : Fin 1 ↦ t) (fun j : Fin d ↦ x j) (Fin.natAdd 1 i) = x i
  exact Fin.addCases_right i

@[simp, grind =]
theorem timeSpaceJoin_eta (z : EuclideanSpace ℝ (Fin (1 + d))) :
    timeSpaceJoin (z 0) (WithLp.toLp 2 fun i : Fin d ↦ z (Fin.natAdd 1 i)) = z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; exact timeSpaceJoin_zero _ _
  · exact timeSpaceJoin_natAdd _ _ j

private lemma timeSpaceJoin_add (t₁ t₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    timeSpaceJoin (t₁ + t₂) (x₁ + x₂) = timeSpaceJoin t₁ x₁ + timeSpaceJoin t₂ x₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp
  · simp

private lemma timeSpaceJoin_smul (c t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeSpaceJoin (c * t) (c • x) = c • timeSpaceJoin t x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp
  · simp

private lemma timeSpaceJoin_zero_single (i : Fin d) :
    timeSpaceJoin (0 : ℝ) (EuclideanSpace.single i 1) =
      EuclideanSpace.single (Fin.natAdd 1 i) 1 := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.eq_zero a, castAdd_zero_eq_zero]
    simp [EuclideanSpace.single, zero_ne_natAdd_one i]
  · have hinj : Fin.natAdd 1 j = Fin.natAdd 1 i ↔ j = i := (Fin.natAdd_injective d 1).eq_iff
    simp [EuclideanSpace.single, hinj]

/-- Smoothness of `t ↦ timeSpaceJoin t x`. -/
theorem contDiff_timeSpaceJoin_left {k : ℕ∞ω} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ k (fun t : ℝ ↦ timeSpaceJoin t x) := by
  rw [contDiff_piLp]
  intro idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simpa only [timeSpaceJoin_zero] using contDiff_fun_id
  · simpa only [timeSpaceJoin_natAdd] using contDiff_const

/-- Smoothness of `x ↦ timeSpaceJoin t x`. -/
theorem contDiff_timeSpaceJoin_right {k : ℕ∞ω} (t : ℝ) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ timeSpaceJoin t x) := by
  rw [contDiff_piLp]
  intro idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simpa only [timeSpaceJoin_zero] using contDiff_const
  · simpa only [timeSpaceJoin_natAdd] using contDiff_piLp_apply (p := 2) (i := j)

private lemma hasDerivAt_comp_timeSpaceJoin_left {F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F (timeSpaceJoin t x)) :
    HasDerivAt (fun s : ℝ ↦ F (timeSpaceJoin s x))
      (fderiv ℝ F (timeSpaceJoin t x) (EuclideanSpace.single 0 1)) t := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (1 + d)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin (1 + d)) 1)
  have hjoin : (fun s : ℝ ↦ timeSpaceJoin s x) = fun s : ℝ ↦ timeSpaceJoin 0 x + L s := by
    ext s k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp [L, EuclideanSpace.single]
    · simp [L, EuclideanSpace.single, (zero_ne_natAdd_one j).symm]
  have hL : HasDerivAt (fun s : ℝ ↦ timeSpaceJoin s x)
      (EuclideanSpace.single (0 : Fin (1 + d)) 1) t := by
    rw [hjoin]
    simpa [L] using (L.hasFDerivAt.const_add (timeSpaceJoin 0 x)).hasDerivAt
  exact hF.hasFDerivAt.comp_hasDerivAt t hL

private lemma fderiv_comp_timeSpaceJoin_right {F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F (timeSpaceJoin t x))
    (i : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ F (timeSpaceJoin t y)) x
        (EuclideanSpace.single i 1) =
      fderiv ℝ F (timeSpaceJoin t x) (EuclideanSpace.single (Fin.natAdd 1 i) 1) := by
  let ι_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + d)) :=
    { toFun := fun y ↦ timeSpaceJoin 0 y
      map_add' := fun y₁ y₂ ↦ by simpa using timeSpaceJoin_add 0 0 y₁ y₂
      map_smul' := fun c y ↦ by simpa using timeSpaceJoin_smul c 0 y }
  let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (1 + d)) :=
    ι_lin.toContinuousLinearMap
  have hdecomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ timeSpaceJoin t y) =
      fun y ↦ timeSpaceJoin t 0 + ι y := by
    ext y k
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.eq_zero a, castAdd_zero_eq_zero]; simp [ι, ι_lin]
    · simp [ι, ι_lin]
  have hι : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ timeSpaceJoin t y) ι x := by
    rw [hdecomp]
    simpa using ι.hasFDerivAt.const_add (timeSpaceJoin t 0)
  have hcomp : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ F (timeSpaceJoin t y)) x =
      (fderiv ℝ F (timeSpaceJoin t x)).comp ι := (hF.hasFDerivAt.comp x hι).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ F (timeSpaceJoin t x)) (timeSpaceJoin 0 (EuclideanSpace.single i 1)) = _
  rw [timeSpaceJoin_zero_single]

/-- Block-diagonal `(1 + d) × (1 + d)` real matrix with `(0, 0)` temporal entry `α`, zero
time-space off-diagonal entries, and spatial `d × d` block `M`. -/
def blockDiagMatrix (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ :=
  (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ α) 0 0 M).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `blockDiagMatrix`. -/
theorem blockDiagMatrix_def (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagMatrix α M =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ α) 0 0 M).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

@[simp, grind =]
theorem blockDiagMatrix_zero_zero (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagMatrix α M 0 0 = α := by
  rw [blockDiagMatrix_def, ← castAdd_zero_eq_zero]
  simp [finSumFinEquiv_symm_apply_castAdd]

@[simp, grind =]
theorem blockDiagMatrix_zero_natAdd (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    blockDiagMatrix α M 0 (Fin.natAdd 1 j) = 0 := by
  rw [blockDiagMatrix_def, ← castAdd_zero_eq_zero]
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp, grind =]
theorem blockDiagMatrix_natAdd_zero (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    blockDiagMatrix α M (Fin.natAdd 1 i) 0 = 0 := by
  rw [blockDiagMatrix_def, ← castAdd_zero_eq_zero]
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp, grind =]
theorem blockDiagMatrix_natAdd_natAdd (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    blockDiagMatrix α M (Fin.natAdd 1 i) (Fin.natAdd 1 j) = M i j := by
  rw [blockDiagMatrix_def]
  simp [finSumFinEquiv_symm_apply_natAdd]

@[simp, grind =]
theorem blockDiagMatrix_one_one :
    blockDiagMatrix (1 : ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext a b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
  · rw [Fin.eq_zero i, Fin.eq_zero j, castAdd_zero_eq_zero]; simp
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp [zero_ne_natAdd_one j]
  · rw [Fin.eq_zero j, castAdd_zero_eq_zero]; simp [(zero_ne_natAdd_one i).symm]
  · have hinj : Fin.natAdd 1 i = Fin.natAdd 1 j ↔ i = j := (Fin.natAdd_injective d 1).eq_iff
    simp [Matrix.one_apply, hinj]

@[simp, grind =]
theorem blockDiagMatrix_transpose (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagMatrix α M)ᵀ = blockDiagMatrix α Mᵀ := by
  ext a b
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
  · rw [Fin.eq_zero i, Fin.eq_zero j, castAdd_zero_eq_zero]; simp
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp
  · rw [Fin.eq_zero j, castAdd_zero_eq_zero]; simp
  · simp

private lemma sum_fin_one_add {β : Type*} [AddCommMonoid β] (f : Fin (1 + d) → β) :
    (∑ k : Fin (1 + d), f k) = f 0 + ∑ i : Fin d, f (Fin.natAdd 1 i) := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
  rfl

/-- Product of two `blockDiagMatrix` matrices multiplies the blocks entrywise. -/
@[simp, grind =]
theorem blockDiagMatrix_mul (α β : ℝ) (M N : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagMatrix α M * blockDiagMatrix β N = blockDiagMatrix (α * β) (M * N) := by
  ext a b
  rw [Matrix.mul_apply, sum_fin_one_add]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
  · rw [Fin.eq_zero i, Fin.eq_zero j, castAdd_zero_eq_zero]; simp
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp
  · rw [Fin.eq_zero j, castAdd_zero_eq_zero]; simp
  · simp [Matrix.mul_apply]

/-- Determinant of `blockDiagMatrix α M` equals `α * M.det`. -/
@[simp, grind =]
theorem det_blockDiagMatrix (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagMatrix α M).det = α * M.det := by
  rw [blockDiagMatrix_def, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, Matrix.of_apply]

/-- Nonsingular inverse of `blockDiagMatrix α M` when `α ≠ 0` and `M.det ≠ 0`. -/
theorem blockDiagMatrix_inv {α : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hα : α ≠ 0) (hM : M.det ≠ 0) :
    (blockDiagMatrix α M)⁻¹ = blockDiagMatrix α⁻¹ M⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [blockDiagMatrix_mul, inv_mul_cancel₀ hα,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), blockDiagMatrix_one_one]

/-- Symmetry characterization for `blockDiagMatrix α M`. -/
@[simp, grind =]
theorem isSymm_blockDiagMatrix_iff (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagMatrix α M).IsSymm ↔ M.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    simpa using congrFun (congrFun h (Fin.natAdd 1 i)) (Fin.natAdd 1 j)
  · rw [Matrix.IsSymm, blockDiagMatrix_transpose, h.eq]

/-- Positive-definiteness characterization: `(blockDiagMatrix α M).PosDef ↔ 0 < α ∧ M.PosDef`. -/
@[simp, grind =]
theorem posDef_blockDiagMatrix_iff (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagMatrix α M).PosDef ↔ 0 < α ∧ M.PosDef := by
  rw [matrix_posDef_iff_isSymm_and_sum_pos, matrix_posDef_iff_isSymm_and_sum_pos,
    isSymm_blockDiagMatrix_iff]
  have hquad (v : EuclideanSpace ℝ (Fin (1 + d))) :
      (∑ a : Fin (1 + d), ∑ b : Fin (1 + d), blockDiagMatrix α M a b * v a * v b) =
        α * v 0 ^ 2 +
          ∑ i : Fin d, ∑ j : Fin d, M i j * v (Fin.natAdd 1 i) * v (Fin.natAdd 1 j) := by
    rw [sum_fin_one_add]
    simp only [sum_fin_one_add, blockDiagMatrix_zero_zero, blockDiagMatrix_zero_natAdd,
      blockDiagMatrix_natAdd_zero, blockDiagMatrix_natAdd_natAdd, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    ring
  refine ⟨fun ⟨hsym, hpos⟩ ↦ ⟨?_, hsym, fun w hw ↦ ?_⟩,
    fun ⟨hα, hsym, hpos⟩ ↦ ⟨hsym, fun v hv ↦ ?_⟩⟩
  · have he0 : (EuclideanSpace.single (0 : Fin (1 + d)) (1 : ℝ)) ≠ 0 := by simp
    have hp := hpos _ he0
    rw [hquad] at hp
    have h0 : (EuclideanSpace.single (0 : Fin (1 + d)) (1 : ℝ)) 0 = 1 := by
      simp [EuclideanSpace.single]
    have hnat (i : Fin d) :
        (EuclideanSpace.single (0 : Fin (1 + d)) (1 : ℝ)) (Fin.natAdd 1 i) = 0 := by
      simp [EuclideanSpace.single, (zero_ne_natAdd_one i).symm]
    simp only [h0, hnat, mul_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one] at hp
    exact hp
  · let v := timeSpaceJoin 0 w
    have hv : v ≠ 0 := fun h0 ↦ hw <| by
      ext i
      simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin (1 + d)) ↦ u (Fin.natAdd 1 i)) h0
    have hp := hpos v hv
    rw [hquad] at hp
    simpa [v] using hp
  · rw [hquad]
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ v (Fin.natAdd 1 i)
    by_cases hw : w = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv <| by
        rw [← timeSpaceJoin_eta v, h0]
        change timeSpaceJoin 0 w = 0
        rw [hw]
        ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [Fin.eq_zero i, castAdd_zero_eq_zero]; simp
        · simp
      have hw_sum : (∑ i : Fin d, ∑ j : Fin d,
          M i j * v (Fin.natAdd 1 i) * v (Fin.natAdd 1 j)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hi : w i = 0 := by rw [hw]; rfl
        change M i j * w i * w j = 0
        rw [hi, mul_zero, zero_mul]
      rw [hw_sum, add_zero]
      exact mul_pos hα (sq_pos_of_ne_zero hv0)
    · have hw_pos : 0 < ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j := hpos w hw
      have hfirst : 0 ≤ α * v 0 ^ 2 := mul_nonneg hα.le (sq_nonneg _)
      change 0 < α * v 0 ^ 2 + ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j
      linarith

/-- Entrywise `C^m` smoothness of `z ↦ blockDiagMatrix α (G z)` from entrywise `C^m` smoothness
of `G`. -/
theorem contDiff_blockDiagMatrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} (α : ℝ) {G : E → Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ i j, ContDiff ℝ m (fun z ↦ G z i j))
    (a b : Fin (1 + d)) :
    ContDiff ℝ m (fun z ↦ blockDiagMatrix α (G z) a b) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
  · rw [Fin.eq_zero i, Fin.eq_zero j, castAdd_zero_eq_zero]
    simpa only [blockDiagMatrix_zero_zero] using contDiff_const
  · rw [Fin.eq_zero i, castAdd_zero_eq_zero]
    simpa only [blockDiagMatrix_zero_natAdd] using contDiff_const
  · rw [Fin.eq_zero j, castAdd_zero_eq_zero]
    simpa only [blockDiagMatrix_natAdd_zero] using contDiff_const
  · simpa only [blockDiagMatrix_natAdd_natAdd] using hG i j

/-- Spatial slice smoothness: if `(t, x) ↦ g t x i j` is `C^m` on `EuclideanSpace ℝ (Fin (1 + d))`,
then `y ↦ g t y i j` is `C^m` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_spatialSlice {m : ℕ∞ω}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j))
    (t : ℝ) (i j : Fin d) :
    ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin d) ↦ g t y i j) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ g t y i j) =
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j) ∘
        (fun y ↦ timeSpaceJoin t y) := by
    ext y
    change g t y i j =
      g (timeSpaceJoin t y 0) (WithLp.toLp 2 fun k ↦ timeSpaceJoin t y (Fin.natAdd 1 k)) i j
    have hproj : (WithLp.toLp 2 fun k : Fin d ↦ timeSpaceJoin t y (Fin.natAdd 1 k)) = y := by
      ext k; exact timeSpaceJoin_natAdd t y k
    rw [timeSpaceJoin_zero, hproj]
  rw [heq]
  exact (hg_smooth i j).comp (contDiff_timeSpaceJoin_right t)

/-- Inverse of the time-space metric matrix `blockDiagMatrix (1 / a ^ 2) M` for `a ≠ 0` and
nonsingular `M`. -/
theorem timeSpaceBlockMatrix_inv {a : ℝ} (ha : a ≠ 0) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) :
    (blockDiagMatrix (1 / a ^ 2) M)⁻¹ = blockDiagMatrix (a ^ 2) M⁻¹ := by
  have ha2 : 1 / a ^ 2 ≠ 0 := one_div_ne_zero (pow_ne_zero 2 ha)
  rw [blockDiagMatrix_inv ha2 hM, one_div, inv_inv]

/-- The `(1 + d) × (1 + d)` time-space metric matrix field
`z ↦ blockDiagMatrix (1 / a ^ 2) (g (z 0) (z_spatial))` on `EuclideanSpace ℝ (Fin (1 + d))`. -/
def timeSpaceBlockMatrix (a : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin (1 + d))) : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ :=
  blockDiagMatrix (1 / a ^ 2) (g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)))

/-- Definitional unfolding of `timeSpaceBlockMatrix`. -/
theorem timeSpaceBlockMatrix_def (a : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin (1 + d))) :
    timeSpaceBlockMatrix a g z =
      blockDiagMatrix (1 / a ^ 2) (g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k))) := rfl

/-- Positive-definiteness of `timeSpaceBlockMatrix a g z` when `a ≠ 0` and `g t x` is
positive-definite. -/
theorem posDef_timeSpaceBlockMatrix {a : ℝ} (ha : a ≠ 0)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_pos : ∀ t x, (g t x).PosDef) (z : EuclideanSpace ℝ (Fin (1 + d))) :
    (timeSpaceBlockMatrix a g z).PosDef :=
  (posDef_blockDiagMatrix_iff _ _).2 ⟨by positivity, hg_pos _ _⟩

/-- Smoothness of `z ↦ timeSpaceBlockMatrix a g z i j` from entrywise smoothness of `g`. -/
theorem contDiff_timeSpaceBlockMatrix_entry {m : ℕ∞ω} (a : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j))
    (i j : Fin (1 + d)) :
    ContDiff ℝ m (fun z ↦ timeSpaceBlockMatrix a g z i j) :=
  contDiff_blockDiagMatrix_entry (1 / a ^ 2) hg_smooth i j

/-- **Squared Riemannian gradient norm splitting for block-diagonal time-space metrics.**
For `G = timeSpaceBlockMatrix a g` (`a ≠ 0`), at `z = (t, x)` and any differentiable
`F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ`,
`‖∇_G F(t, x)‖_G ^ 2 = a ^ 2 * (∂_t F(t, x)) ^ 2 + ‖∇_{g_t} (F(t, ·))(x)‖_{g_t} ^ 2`. -/
theorem norm_sq_mgradient_timeSpaceBlockMatrix {m : ℕ∞ω} {a : ℝ} (ha : a ≠ 0)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j))
    (hg_pos : ∀ t x, (g t x).PosDef)
    {F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hF : DifferentiableAt ℝ F (timeSpaceJoin t x)) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) (F ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (matrixRiemannianMetric (timeSpaceBlockMatrix a g)
            (contDiff_timeSpaceBlockMatrix_entry a hg_smooth)
            (posDef_timeSpaceBlockMatrix ha hg_pos)) (timeSpaceJoin t x))‖ ^ 2 =
      a ^ 2 * (deriv (fun s ↦ F (timeSpaceJoin s x)) t) ^ 2 +
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            ((fun y ↦ F (timeSpaceJoin t y)) ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric
              (matrixRiemannianMetric (g t) (contDiff_spatialSlice hg_smooth t) (hg_pos t))
              x)‖ ^ 2 := by
  rw [norm_sq_mgradient_withMetric_matrixRiemannianMetric,
    norm_sq_mgradient_withMetric_matrixRiemannianMetric]
  have hG_at : timeSpaceBlockMatrix a g (timeSpaceJoin t x) =
      blockDiagMatrix (1 / a ^ 2) (g t x) := by
    rw [timeSpaceBlockMatrix_def, timeSpaceJoin_zero]
    congr 1; congr 1; ext k; exact timeSpaceJoin_natAdd t x k
  rw [hG_at, timeSpaceBlockMatrix_inv ha (hg_pos t x).det_pos.ne', sum_fin_one_add]
  simp only [sum_fin_one_add, blockDiagMatrix_zero_zero, blockDiagMatrix_zero_natAdd,
    blockDiagMatrix_natAdd_zero, blockDiagMatrix_natAdd_natAdd, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]
  rw [(hasDerivAt_comp_timeSpaceJoin_left hF).deriv]
  simp_rw [fderiv_comp_timeSpaceJoin_right hF]
  ring

/-- **Time-space Laplace–Beltrami splitting for constant-determinant block-diagonal metrics.**
If `G = timeSpaceBlockMatrix a g` with `a ≠ 0` and `(g t x).det = c` constant in both `t` and `x`,
then for every `C²` function `F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ`,
`Δ_G F(t, x) = a ^ 2 * ∂_t^2 F(t, x) + Δ_{g_t} (F(t, ·))(x)`. -/
theorem laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_const
    {m : ℕ∞ω} (hm : 1 ≤ m) {a : ℝ} (ha : a ≠ 0)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j))
    (hg_pos : ∀ t x, (g t x).PosDef)
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) 1
      (EuclideanSpace ℝ (Fin (1 + d)))
      (fun q : WithMetric (matrixRiemannianMetric (timeSpaceBlockMatrix a g)
          (contDiff_timeSpaceBlockMatrix_entry a hg_smooth)
          (posDef_timeSpaceBlockMatrix ha hg_pos)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) q)]
    {c : ℝ} (hdet : ∀ t x, (g t x).det = c)
    {F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ} (hF : ContDiff ℝ 2 F)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 (EuclideanSpace ℝ (Fin d))
      (fun q : WithMetric (matrixRiemannianMetric (g t)
          (contDiff_spatialSlice hg_smooth t) (hg_pos t)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) q)] :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) (F ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (matrixRiemannianMetric (timeSpaceBlockMatrix a g)
            (contDiff_timeSpaceBlockMatrix_entry a hg_smooth)
            (posDef_timeSpaceBlockMatrix ha hg_pos)) (timeSpaceJoin t x)) =
      a ^ 2 * deriv (deriv (fun s ↦ F (timeSpaceJoin s x))) t +
        laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          ((fun y ↦ F (timeSpaceJoin t y)) ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric
            (matrixRiemannianMetric (g t) (contDiff_spatialSlice hg_smooth t) (hg_pos t)) x) := by
  have hG_det : ∀ z, (timeSpaceBlockMatrix a g z).det = (1 / a ^ 2) * c := fun z ↦ by
    rw [timeSpaceBlockMatrix_def, det_blockDiagMatrix, hdet]
  have hF_t : ContDiff ℝ 2 (fun y ↦ F (timeSpaceJoin t y)) :=
    hF.comp (contDiff_timeSpaceJoin_right t)
  rw [laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const hm hG_det hF,
    laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const hm (hdet t) hF_t,
    sum_fin_one_add]
  have hG_inv (z : EuclideanSpace ℝ (Fin (1 + d))) :
      (timeSpaceBlockMatrix a g z)⁻¹ = blockDiagMatrix (a ^ 2)
        (g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)))⁻¹ :=
    timeSpaceBlockMatrix_inv ha (hg_pos _ _).det_pos.ne'
  have hdf : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have htemp : fderiv ℝ (fun z ↦ ∑ j : Fin (1 + d),
      (timeSpaceBlockMatrix a g z)⁻¹ 0 j * fderiv ℝ F z (EuclideanSpace.single j 1))
        (timeSpaceJoin t x) (EuclideanSpace.single 0 1) =
      a ^ 2 * deriv (deriv (fun s ↦ F (timeSpaceJoin s x))) t := by
    have hfun0 : (fun z ↦ ∑ j : Fin (1 + d),
        (timeSpaceBlockMatrix a g z)⁻¹ 0 j * fderiv ℝ F z (EuclideanSpace.single j 1)) =
        a ^ 2 • (fun z ↦ fderiv ℝ F z (EuclideanSpace.single 0 1)) := by
      ext z; rw [sum_fin_one_add, hG_inv z]; simp
    have hd1 : Differentiable ℝ (fun z ↦ fderiv ℝ F z (EuclideanSpace.single 0 1)) :=
      (hdf.differentiable one_ne_zero).clm_apply (differentiable_const _)
    rw [hfun0, fderiv_const_smul (hd1 (timeSpaceJoin t x)), smul_apply, smul_eq_mul]
    congr 1
    have hderiv1 : deriv (fun s ↦ F (timeSpaceJoin s x)) =
        fun s ↦ fderiv ℝ F (timeSpaceJoin s x) (EuclideanSpace.single 0 1) := by
      ext s
      exact (hasDerivAt_comp_timeSpaceJoin_left
        ((hF.differentiable (by norm_num)) (timeSpaceJoin s x))).deriv
    rw [hderiv1]
    exact (hasDerivAt_comp_timeSpaceJoin_left (hd1 (timeSpaceJoin t x))).deriv.symm
  have hspat (k : Fin d) : fderiv ℝ (fun z ↦ ∑ j : Fin (1 + d),
      (timeSpaceBlockMatrix a g z)⁻¹ (Fin.natAdd 1 k) j * fderiv ℝ F z (EuclideanSpace.single j 1))
        (timeSpaceJoin t x) (EuclideanSpace.single (Fin.natAdd 1 k) 1) =
      fderiv ℝ (fun y ↦ ∑ j : Fin d, (g t y)⁻¹ k j *
        fderiv ℝ (fun w ↦ F (timeSpaceJoin t w)) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single k 1) := by
    let Φ : EuclideanSpace ℝ (Fin (1 + d)) → ℝ := fun z ↦
      ∑ j : Fin d, (g (z 0) (WithLp.toLp 2 fun r ↦ z (Fin.natAdd 1 r)))⁻¹ k j *
        fderiv ℝ F z (EuclideanSpace.single (Fin.natAdd 1 j) 1)
    have hfun_k : (fun z ↦ ∑ j : Fin (1 + d),
        (timeSpaceBlockMatrix a g z)⁻¹ (Fin.natAdd 1 k) j *
          fderiv ℝ F z (EuclideanSpace.single j 1)) = Φ := by
      ext z; rw [sum_fin_one_add, hG_inv z]; simp [Φ]
    have hinv_smooth : ∀ r s, ContDiff ℝ 1
        (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
          (g (z 0) (WithLp.toLp 2 fun q ↦ z (Fin.natAdd 1 q)))⁻¹ r s) := fun r s ↦
      contDiff_matrix_inv_entry (fun a b ↦ (hg_smooth a b).of_le hm)
        (fun z ↦ (hg_pos _ _).det_pos.ne') r s
    have hΦ_diff : DifferentiableAt ℝ Φ (timeSpaceJoin t x) :=
      DifferentiableAt.fun_sum fun j _ ↦
        ((hinv_smooth k j).differentiable one_ne_zero _).mul
          ((hdf.differentiable one_ne_zero _).clm_apply (differentiableAt_const _))
    rw [hfun_k, ← fderiv_comp_timeSpaceJoin_right hΦ_diff k]
    have hcomp_eq : (fun y ↦ Φ (timeSpaceJoin t y)) =
        fun y ↦ ∑ j : Fin d, (g t y)⁻¹ k j *
          fderiv ℝ (fun w ↦ F (timeSpaceJoin t w)) y (EuclideanSpace.single j 1) := by
      ext y; dsimp only [Φ]
      have hproj : (WithLp.toLp 2 fun r : Fin d ↦ timeSpaceJoin t y (Fin.natAdd 1 r)) = y := by
        ext r; exact timeSpaceJoin_natAdd t y r
      rw [timeSpaceJoin_zero, hproj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_comp_timeSpaceJoin_right
        ((hF.differentiable (by norm_num)) (timeSpaceJoin t y)) j]
    rw [hcomp_eq]
  rw [htemp]
  exact congrArg (a ^ 2 * deriv (deriv (fun s ↦ F (timeSpaceJoin s x))) t + ·)
    (Finset.sum_congr rfl fun k _ ↦ hspat k)

/-- Unit-determinant (`∀ t x, (g t x).det = 1`) specialization of
`laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_const`: for volume-preserving spatial metrics,
`Δ_G F(t, x) = a ^ 2 * ∂_t^2 F(t, x) + Δ_{g_t} (F(t, ·))(x)`. -/
theorem laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_one
    {m : ℕ∞ω} (hm : 1 ≤ m) {a : ℝ} (ha : a ≠ 0)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg_smooth : ∀ i j, ContDiff ℝ m
      (fun z : EuclideanSpace ℝ (Fin (1 + d)) ↦
        g (z 0) (WithLp.toLp 2 fun k ↦ z (Fin.natAdd 1 k)) i j))
    (hg_pos : ∀ t x, (g t x).PosDef)
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) 1
      (EuclideanSpace ℝ (Fin (1 + d)))
      (fun q : WithMetric (matrixRiemannianMetric (timeSpaceBlockMatrix a g)
          (contDiff_timeSpaceBlockMatrix_entry a hg_smooth)
          (posDef_timeSpaceBlockMatrix ha hg_pos)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) q)]
    (hdet : ∀ t x, (g t x).det = 1)
    {F : EuclideanSpace ℝ (Fin (1 + d)) → ℝ} (hF : ContDiff ℝ 2 F)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1 (EuclideanSpace ℝ (Fin d))
      (fun q : WithMetric (matrixRiemannianMetric (g t)
          (contDiff_spatialSlice hg_smooth t) (hg_pos t)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) q)] :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + d))) (F ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (matrixRiemannianMetric (timeSpaceBlockMatrix a g)
            (contDiff_timeSpaceBlockMatrix_entry a hg_smooth)
            (posDef_timeSpaceBlockMatrix ha hg_pos)) (timeSpaceJoin t x)) =
      a ^ 2 * deriv (deriv (fun s ↦ F (timeSpaceJoin s x))) t +
        laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          ((fun y ↦ F (timeSpaceJoin t y)) ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric
            (matrixRiemannianMetric (g t) (contDiff_spatialSlice hg_smooth t) (hg_pos t)) x) :=
  laplaceBeltrami_timeSpaceBlockMatrix_of_det_eq_const hm ha hg_smooth hg_pos hdet hF t x

end BlockDiagMatrix

/-! ### 3. Interval Averages of Symmetric Positive-Definite Matrix Fields -/

section MatrixIntervalAverage

variable {d : ℕ}

/-- Interval average `(b - a)⁻¹ * ∫ t in a..b, A t` of a matrix-valued curve on `[a, b]`, defined
entrywise. -/
def matrixIntervalAverage (a b : ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (b - a)⁻¹ * ∫ t in a..b, A t i j

/-- Definitional unfolding of `matrixIntervalAverage`. -/
theorem matrixIntervalAverage_def (a b : ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    matrixIntervalAverage a b A = Matrix.of fun i j ↦ (b - a)⁻¹ * ∫ t in a..b, A t i j := rfl

/-- Entrywise evaluation of `matrixIntervalAverage`. -/
@[simp, grind =]
theorem matrixIntervalAverage_apply (a b : ℝ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matrixIntervalAverage a b A i j = (b - a)⁻¹ * ∫ t in a..b, A t i j := rfl

/-- If `A t` is symmetric on `Icc a b` (with `a ≤ b`), then `matrixIntervalAverage a b A` is
symmetric. -/
theorem isSymm_matrixIntervalAverage {a b : ℝ} (hab : a ≤ b)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hsym : ∀ t ∈ Icc a b, (A t).IsSymm) :
    (matrixIntervalAverage a b A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrixIntervalAverage_apply]
  exact congrArg ((b - a)⁻¹ * ·) (intervalIntegral.integral_congr (uIcc_of_le hab ▸ fun t ht ↦
    congrFun (congrFun (hsym t ht) i) j))

/-- If `a < b`, `A` has continuous entries on `Icc a b`, and `A t` is positive-definite for all
`t ∈ Icc a b`, then `matrixIntervalAverage a b A` is positive-definite. -/
theorem posDef_matrixIntervalAverage {a b : ℝ} (hab : a < b)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hcont : ∀ i j, ContinuousOn (fun t ↦ A t i j) (Icc a b))
    (hpos : ∀ t ∈ Icc a b, (A t).PosDef) :
    (matrixIntervalAverage a b A).PosDef := by
  rw [matrix_posDef_iff_isSymm_and_sum_pos]
  refine ⟨isSymm_matrixIntervalAverage hab.le fun t ht ↦ (hpos t ht).isHermitian, fun v hv ↦ ?_⟩
  have hint (i j : Fin d) : IntervalIntegrable (fun t ↦ A t i j * v i * v j) volume a b :=
    (((hcont i j).mul continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hab.le
  have hint_row (i : Fin d) :
      IntervalIntegrable (fun t ↦ ∑ j : Fin d, A t i j * v i * v j) volume a b := by
    have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin d)) fun j _ ↦ hint i j
    have heq : (∑ j : Fin d, fun t ↦ A t i j * v i * v j) =
        fun t ↦ ∑ j : Fin d, A t i j * v i * v j := by ext t; simp
    rwa [heq] at h
  have hsum_int :
      (∫ t in a..b, ∑ i : Fin d, ∑ j : Fin d, A t i j * v i * v j) =
        ∑ i : Fin d, ∑ j : Fin d, ∫ t in a..b, A t i j * v i * v j :=
    (intervalIntegral.integral_finsetSum fun i _ ↦ hint_row i).trans <|
      Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_finsetSum fun j _ ↦ hint i j
  have hquad_eq :
      (∑ i : Fin d, ∑ j : Fin d, matrixIntervalAverage a b A i j * v i * v j) =
        (b - a)⁻¹ * ∫ t in a..b, (∑ i : Fin d, ∑ j : Fin d, A t i j * v i * v j) := by
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [matrixIntervalAverage_apply, mul_assoc,
      ← intervalIntegral.integral_mul_const (v i * v j) (fun t ↦ A t i j)]
  rw [hquad_eq]
  refine mul_pos (inv_pos.mpr (sub_pos.mpr hab)) ?_
  have hq_cont : ContinuousOn (fun t ↦ ∑ i : Fin d, ∑ j : Fin d, A t i j * v i * v j) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hcont i j).mul continuousOn_const).mul continuousOn_const
  have hq_pos : ∀ t ∈ Icc a b, 0 < ∑ i : Fin d, ∑ j : Fin d, A t i j * v i * v j := fun t ht ↦
    ((matrix_posDef_iff_isSymm_and_sum_pos (A t)).1 (hpos t ht)).2 v hv
  exact intervalIntegral.integral_pos hab hq_cont
    (fun t ht ↦ (hq_pos t (Ioc_subset_Icc_self ht)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hq_pos a (left_mem_Icc.mpr hab.le)⟩

end MatrixIntervalAverage

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma hasFDerivAt_coord_fin_two (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) z :=
  PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 z i

/-- Positive witness on `ℝ²`: for the flat Euclidean metric `g = 1`, the Laplace–Beltrami operator
recovers the sum of unmixed second coordinate partial derivatives `∂_0^2 f + ∂_1^2 f`. -/
theorem laplaceBeltrami_const_one_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (matrixRiemannianMetric (n := 2) (m := ∞)
            (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)) x) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) := by
  have hdet : ∀ z : EuclideanSpace ℝ (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    fun _ ↦ Matrix.det_one
  rw [laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const (by simp) hdet hf x,
    Fin.sum_univ_two]
  simp [Fin.sum_univ_two]

/-- Non-constant unimodular shear metric on `ℝ²`: `[[1, x₁], [x₁, 1 + x₁^2]]`. -/
def shearMetricFinTwo (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => x 1
    | 1, 0 => x 1
    | 1, 1 => 1 + x 1 ^ 2

/-- Definitional unfolding of `shearMetricFinTwo`. -/
theorem shearMetricFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    shearMetricFinTwo x = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => x 1 | 1, 0 => x 1 | 1, 1 => 1 + x 1 ^ 2 := rfl

/-- Entrywise `C^∞` smoothness of `shearMetricFinTwo`. -/
theorem contDiff_shearMetricFinTwo_entry (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ shearMetricFinTwo x i j) := by
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact contDiff_piLp_apply (p := 2) (i := 1)
  · exact contDiff_piLp_apply (p := 2) (i := 1)
  · exact contDiff_const.add ((contDiff_piLp_apply (p := 2) (i := 1)).pow 2)

/-- Positive witness on `ℝ²`: `shearMetricFinTwo x` is non-constant, everywhere positive-definite,
and unimodular (`det = 1`). -/
theorem det_and_posDef_shearMetricFinTwo :
    (∀ x, (shearMetricFinTwo x).det = 1) ∧ (∀ x, (shearMetricFinTwo x).PosDef) ∧
      shearMetricFinTwo 0 ≠ shearMetricFinTwo (EuclideanSpace.single 1 1) := by
  have hdet (x : EuclideanSpace ℝ (Fin 2)) : (shearMetricFinTwo x).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [shearMetricFinTwo, Matrix.of_apply]; ring
  have hpos (x : EuclideanSpace ℝ (Fin 2)) : (shearMetricFinTwo x).PosDef := by
    rw [matrix_posDef_iff_isSymm_and_sum_pos]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, shearMetricFinTwo x i j * v i * v j) =
        (v 0 + x 1 * v 1) ^ 2 + v 1 ^ 2 := by
      simp only [Fin.sum_univ_two, shearMetricFinTwo, Matrix.of_apply]; ring
    rw [hsum]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext k; fin_cases k <;> simp [hv0, hv1])
      rw [hv1]; simp [sq_pos_of_ne_zero hv0]
    · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (v 0 + x 1 * v 1)]
  have hne : shearMetricFinTwo 0 ≠ shearMetricFinTwo (EuclideanSpace.single 1 1) := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [shearMetricFinTwo, EuclideanSpace.single] at h01
  exact ⟨hdet, hpos, hne⟩

private lemma shearMetricFinTwo_inv (z : EuclideanSpace ℝ (Fin 2)) :
    (shearMetricFinTwo z)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 + z 1 ^ 2 | 0, 1 => -z 1 | 1, 0 => -z 1 | 1, 1 => 1 := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [shearMetricFinTwo] <;> ring

/-- Evaluation of `laplaceBeltrami` for `shearMetricFinTwo` on the quadratic test function
`f(x) = x₀^2 / 2`: `det = 1` eliminates volume distortion while `(g x)⁻¹ 0 0 = 1 + x₁^2` and
`∂₁((g x)⁻¹ 1 0) = -1` yield `Δ_g (x₀^2 / 2)(x) = 1 + x₁^2 - x₀`. -/
theorem laplaceBeltrami_shearMetricFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 / 2) ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric
          (matrixRiemannianMetric (n := 2) (m := ∞) shearMetricFinTwo
            contDiff_shearMetricFinTwo_entry det_and_posDef_shearMetricFinTwo.2.1) x) =
      1 + x 1 ^ 2 - x 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 ^ 2 / 2
  have hf : ContDiff ℝ 2 f := ((contDiff_piLp_apply (p := 2) (i := 0)).pow 2).div_const 2
  rw [laplaceBeltrami_withMetric_matrixRiemannianMetric_of_det_eq_const (by simp)
    det_and_posDef_shearMetricFinTwo.1 hf x, Fin.sum_univ_two]
  have hfderiv (z : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt f ((z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) z := by
    have hp := hasFDerivAt_coord_fin_two 0 z
    have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0 * w 0))
        ((1 / 2 : ℝ) • (z 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
          z 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)) z :=
      (hp.mul hp).const_mul (1 / 2 : ℝ)
    have hfeq : f = fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0 * w 0) := by
      ext w; dsimp only [f]; ring
    have hdeq : ((1 / 2 : ℝ) • (z 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        z 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0)) =
        (z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 := by ext v; simp; ring
    rwa [← hfeq, hdeq] at hmul
  have hterm0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin 2, (shearMetricFinTwo z)⁻¹ 0 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
      fun z ↦ (1 + z 1 ^ 2) * z 0 := by
    ext z; rw [Fin.sum_univ_two, shearMetricFinTwo_inv z, (hfderiv z).fderiv]
    simp [EuclideanSpace.single]
  have hterm1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin 2, (shearMetricFinTwo z)⁻¹ 1 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
      fun z ↦ -z 1 * z 0 := by
    ext z; rw [Fin.sum_univ_two, shearMetricFinTwo_inv z, (hfderiv z).fderiv]
    simp [EuclideanSpace.single]
  rw [hterm0, hterm1]
  have hc0 := hasFDerivAt_coord_fin_two 0 x
  have hc1 := hasFDerivAt_coord_fin_two 1 x
  have hd0 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + z 1 ^ 2) * z 0) x
      (EuclideanSpace.single 0 1) = 1 + x 1 ^ 2 := by
    have hhas : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + z 1 * z 1) * z 0) _ x :=
      ((hasFDerivAt_const (1 : ℝ) x).add (hc1.mul hc1)).mul hc0
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + z 1 ^ 2) * z 0) =
        fun z ↦ (1 + z 1 * z 1) * z 0 := by ext z; ring
    rw [heq, hhas.fderiv]; simp [EuclideanSpace.single]; ring
  have hd1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z 1 * z 0) x
      (EuclideanSpace.single 1 1) = -x 0 := by
    have hhas : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-z 1) * z 0) _ x :=
      hc1.neg.mul hc0
    rw [hhas.fderiv]; simp [EuclideanSpace.single]
  rw [hd0, hd1]; ring

/-- Variable-determinant diagonal metric on `ℝ²`: `diag(exp(2 x₀), 1)`, with determinant
`exp(2 x₀)`. -/
def expDiagMetricFinTwo (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => Real.exp (2 * x 0) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- Definitional unfolding of `expDiagMetricFinTwo`. -/
theorem expDiagMetricFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    expDiagMetricFinTwo x = Matrix.of fun i j ↦
      match i, j with | 0, 0 => Real.exp (2 * x 0) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- Entrywise `C^∞` smoothness of `expDiagMetricFinTwo`. -/
theorem contDiff_expDiagMetricFinTwo_entry (i j : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ expDiagMetricFinTwo x i j) := by
  fin_cases i <;> fin_cases j
  · exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := 0)))
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- Determinant and positive-definiteness of `expDiagMetricFinTwo`. -/
theorem det_and_posDef_expDiagMetricFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    (expDiagMetricFinTwo x).det = Real.exp (2 * x 0) ∧ (expDiagMetricFinTwo x).PosDef := by
  refine ⟨by rw [Matrix.det_fin_two]; simp [expDiagMetricFinTwo], ?_⟩
  rw [matrix_posDef_iff_isSymm_and_sum_pos]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v hv ↦ ?_⟩
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, expDiagMetricFinTwo x i j * v i * v j) =
      Real.exp (2 * x 0) * v 0 ^ 2 + v 1 ^ 2 := by
    simp only [Fin.sum_univ_two, expDiagMetricFinTwo, Matrix.of_apply]; ring
  rw [hsum]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext k; fin_cases k <;> simp [hv0, hv1])
    rw [hv1]; simp [mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hv0)]
  · linarith [sq_pos_of_ne_zero hv1, mul_nonneg (Real.exp_pos (2 * x 0)).le (sq_nonneg (v 0))]

private lemma expDiagMetricFinTwo_inv (z : EuclideanSpace ℝ (Fin 2)) :
    (expDiagMetricFinTwo z)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => Real.exp (-2 * z 0) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [expDiagMetricFinTwo, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true]
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

/-- **Negative witness (sharpness of constant-determinant hypothesis).**
For the variable-determinant metric `expDiagMetricFinTwo x = diag(exp(2 x₀), 1)` and linear
coordinate `f(x) = x₀`, the true Laplace–Beltrami operator equals `-exp(-2 x₀)`, whereas the
unweighted divergence `∑ i, ∂_i (∑ j, (g z)⁻¹ i j * ∂_j f z)` equals `-2 * exp(-2 x₀)`. Their
difference — the volume-distortion drift `(∂₀ log √det g) g^{00} ∂₀ f = exp(-2 x₀)` — is strictly
nonzero at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem laplaceBeltrami_expDiagMetricFinTwo_drift_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    let gM := matrixRiemannianMetric (n := 2) (m := ∞) expDiagMetricFinTwo
      contDiff_expDiagMetricFinTwo_entry (fun z ↦ (det_and_posDef_expDiagMetricFinTwo z).2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric gM x) -
      (∑ i : Fin 2, fderiv ℝ (fun z ↦
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1)) = Real.exp (-2 * x 0) ∧
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric gM x) ≠
      ∑ i : Fin 2, fderiv ℝ (fun z ↦
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1) := by
  intro gM f
  have hf : ContDiff ℝ 2 f := contDiff_piLp_apply (p := 2) (i := 0)
  have hdf (z : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ f z = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 :=
    (hasFDerivAt_coord_fin_two 0 z).fderiv
  have hsqrt (z : EuclideanSpace ℝ (Fin 2)) :
      Real.sqrt (expDiagMetricFinTwo z).det = Real.exp (z 0) := by
    rw [(det_and_posDef_expDiagMetricFinTwo z).1,
      show 2 * z 0 = z 0 + z 0 by ring, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  have hfderiv_exp (a : ℝ) :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (a * z 0)) x
        (EuclideanSpace.single 0 1) = a * Real.exp (a * x 0) := by
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0)
        (a • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
      (hasFDerivAt_coord_fin_two 0 x).const_mul a
    have hcomp := ((Real.hasDerivAt_exp (a * x 0)).comp_hasFDerivAt x hlin).fderiv
    change fderiv ℝ (Real.exp ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0) x
      (EuclideanSpace.single 0 1) = a * Real.exp (a * x 0)
    rw [hcomp]; simp [EuclideanSpace.single, mul_comm]
  have hfderiv_zero : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 :=
    (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hlap : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric gM x) = -Real.exp (-2 * x 0) := by
    rw [laplaceBeltrami_withMetric_matrixRiemannianMetric (by simp) hf x, hsqrt x, Fin.sum_univ_two]
    have hw0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (expDiagMetricFinTwo z).det *
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ 0 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
        fun z ↦ Real.exp ((-1 : ℝ) * z 0) := by
      ext z; rw [hsqrt z, Fin.sum_univ_two, expDiagMetricFinTwo_inv z, hdf z]
      simp only [Matrix.of_apply, PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply,
        ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, mul_one, mul_zero, add_zero,
        ← Real.exp_add]
      congr 1; ring
    have hw1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (expDiagMetricFinTwo z).det *
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ 1 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
        fun _ ↦ (0 : ℝ) := by
      ext z; rw [Fin.sum_univ_two, expDiagMetricFinTwo_inv z, hdf z]; simp
    rw [hw0, hw1, hfderiv_exp (-1), hfderiv_zero]
    simp only [zero_apply, add_zero, ← Real.exp_neg, neg_one_mul, mul_neg, ← Real.exp_add]
    congr 2; ring
  have hunw : (∑ i : Fin 2, fderiv ℝ (fun z ↦
      ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1)) = -2 * Real.exp (-2 * x 0) := by
    rw [Fin.sum_univ_two]
    have hu0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ 0 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
        fun z ↦ Real.exp ((-2 : ℝ) * z 0) := by
      ext z; rw [Fin.sum_univ_two, expDiagMetricFinTwo_inv z, hdf z]; simp [EuclideanSpace.single]
    have hu1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ 1 j * fderiv ℝ f z (EuclideanSpace.single j 1)) =
        fun _ ↦ (0 : ℝ) := by
      ext z; rw [Fin.sum_univ_two, expDiagMetricFinTwo_inv z, hdf z]; simp
    rw [hu0, hu1, hfderiv_exp (-2), hfderiv_zero]; simp
  have hdiff : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (f ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric gM x) -
      (∑ i : Fin 2, fderiv ℝ (fun z ↦
        ∑ j : Fin 2, (expDiagMetricFinTwo z)⁻¹ i j * fderiv ℝ f z (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1)) = Real.exp (-2 * x 0) := by rw [hlap, hunw]; ring
  exact ⟨hdiff, fun heq ↦ (Real.exp_ne_zero _) (by rw [← hdiff, sub_eq_zero]; exact heq)⟩

end Witnesses

end TauCeti.Manifold

end
end

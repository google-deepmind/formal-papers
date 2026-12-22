module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.SphericalEnergy
public import PaperLib.Probability.GaussianComparison.Slepian
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Regular Simplex Covariance Matrices, Spherical Cap Conjectures, and Implication Network

Develops regular simplex correlation matrices (`regularSimplexCorrMatrix`), inscribed regular
spherical simplices (`simplexRowMatrix`), maximal inner products on the unit sphere
(`sphereMaxInner`), canonical open-conjecture `ℕ → Prop` predicates
(`SphericalCapCoveringConjecture`, `SimplexSphericalOrderConjecture`,
`SimplexSphericalOrderRigidityConjecture`, `OneSidedGaussianMaxConjecture`,
`SimplexMeanWidthConjecture`, `WeakSimplexConjecture`), and the proved structural and implication
theorems connecting them.

## Main declarations

- `ProbabilityTheory.regularSimplexCorrMatrix`, `ProbabilityTheory.simplexRowMatrix`,
  `ProbabilityTheory.isCorrelationMatrix_regularSimplexCorrMatrix`,
  `ProbabilityTheory.det_regularSimplexCorrMatrix`,
  `ProbabilityTheory.rank_regularSimplexCorrMatrix`,
  `ProbabilityTheory.isRegularSphericalSimplex_iff_simplexRowMatrix`,
  `ProbabilityTheory.exists_regularSphericalSimplex_sphere`,
  `InnerProductGeometry.IsRegularSphericalSimplex.transpose_mul_simplexRowMatrix`
- `ProbabilityTheory.sphereMaxInner`,
  `ProbabilityTheory.map_sphereMaxInner_eq_of_isRegularSphericalSimplex`,
  `ProbabilityTheory.uniformSphereMeasure_iUnion_closedSphericalCap_eq_of_isRegularSphericalSimplex`
- `InnerProductGeometry.IsRegularSphericalSimplex.inv_sub_one_le_sphereMaxInner`,
  `InnerProductGeometry.IsRegularSphericalSimplex.iUnion_closedSphericalCap_eq_univ`
- `ProbabilityTheory.SphericalCapCoveringConjecture`,
  `ProbabilityTheory.SimplexSphericalOrderConjecture`,
  `ProbabilityTheory.SimplexSphericalOrderRigidityConjecture`,
  `ProbabilityTheory.OneSidedGaussianMaxConjecture`, `ProbabilityTheory.SimplexMeanWidthConjecture`,
  `ProbabilityTheory.WeakSimplexConjecture`
- `ProbabilityTheory.exists_singular_correlationMatrix_le`,
  `ProbabilityTheory.exists_simplexRowMatrix_eq_of_isCorrelationMatrix_det_eq_zero`,
  `ProbabilityTheory.multivariateGaussian_le_eq_lintegral_chiMeasure`,
  `ProbabilityTheory.multivariateGaussian_regularSimplexCorrMatrix_nonpos`,
  `ProbabilityTheory.sphericalCapCoveringConjecture_iff_simplexSphericalOrderConjecture`,
  `ProbabilityTheory.simplexSphericalOrderConjecture_iff_rigidity`,
  `ProbabilityTheory.integral_sphereMaxInner_mono_of_cdf_le`,
  `ProbabilityTheory.SimplexSphericalOrderConjecture.oneSidedGaussianMax`,
  `ProbabilityTheory.SimplexSphericalOrderConjecture.{simplexMeanWidth,weakSimplex}`

## References

* Jiashun Jin, Zheng Tracy Ke, Jingming Wang, *Applications of Royen's Gaussian Correlation
  Inequality in high-dimensional testing*, arXiv:2610.15188 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real
open InnerProductGeometry (IsRegularSphericalSimplex)
open TauCeti.Probability (chiMeasure chiSquaredMeasure uniformSphereMeasure)
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Regular Simplex Correlation Matrix -/

section RegularSimplexMatrix

/-- The regular simplex correlation matrix of order `n`: `1` on the diagonal and
`-1 / ((n : ℝ) - 1)` off the diagonal. -/
def regularSimplexCorrMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1 / ((n : ℝ) - 1)

/-- Definitional formula for `ProbabilityTheory.regularSimplexCorrMatrix`. -/
theorem regularSimplexCorrMatrix_def (n : ℕ) : regularSimplexCorrMatrix n =
    Matrix.of fun i j ↦ if i = j then 1 else -1 / ((n : ℝ) - 1) := rfl

/-- Entrywise evaluation of `regularSimplexCorrMatrix`. -/
@[simp, grind =]
theorem regularSimplexCorrMatrix_apply (n : ℕ) (i j : Fin n) :
    regularSimplexCorrMatrix n i j = if i = j then 1 else -1 / ((n : ℝ) - 1) := rfl

/-- Diagonal entries of `regularSimplexCorrMatrix n` equal `1`. -/
theorem regularSimplexCorrMatrix_diag (n : ℕ) (i : Fin n) :
    regularSimplexCorrMatrix n i i = 1 := by simp

/-- Off-diagonal entries of `regularSimplexCorrMatrix n` equal `-1 / ((n : ℝ) - 1)`. -/
theorem regularSimplexCorrMatrix_offDiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    regularSimplexCorrMatrix n i j = -1 / ((n : ℝ) - 1) := by simp [hij]

/-- Decomposition of `regularSimplexCorrMatrix n` (`2 ≤ n`) as
`(n / (n - 1)) • 1 - (1 / (n - 1)) • allOnes`. -/
theorem regularSimplexCorrMatrix_eq_sub_allOnes {n : ℕ} (hn : 2 ≤ n) :
    regularSimplexCorrMatrix n = ((n : ℝ) / ((n : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        (1 / ((n : ℝ) - 1)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  have hm1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [regularSimplexCorrMatrix_diag, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, mul_one]; field_simp [hm1]
  · simp only [regularSimplexCorrMatrix_offDiag hij, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_sub]; ring

/-- The all-ones vector lies in the kernel of `regularSimplexCorrMatrix n` for `2 ≤ n`. -/
theorem regularSimplexCorrMatrix_mulVec_one {n : ℕ} (hn : 2 ≤ n) :
    regularSimplexCorrMatrix n *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hm1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  ext i; rw [regularSimplexCorrMatrix_eq_sub_allOnes hn, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, smul_eq_mul, mul_one, show ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ))
      *ᵥ fun _ ↦ (1 : ℝ)) i = n by simp [Matrix.mulVec, dotProduct]]; field_simp [hm1]; ring

/-- On vectors with coordinate sum `0`, `regularSimplexCorrMatrix n` scales by `n / (n - 1)`. -/
theorem regularSimplexCorrMatrix_mulVec_of_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∑ i, x i = 0) : regularSimplexCorrMatrix n *ᵥ x = ((n : ℝ) / ((n : ℝ) - 1)) • x := by
  ext i; rw [regularSimplexCorrMatrix_eq_sub_allOnes hn, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    show ((Matrix.of fun _ _ : Fin n ↦ (1 : ℝ)) *ᵥ x) i = 0 by
      simpa [Matrix.mulVec, dotProduct] using hx, smul_zero, sub_zero]

/-- For every `n : ℕ`, `regularSimplexCorrMatrix n` is a correlation matrix. -/
theorem isCorrelationMatrix_regularSimplexCorrMatrix (n : ℕ) :
    IsCorrelationMatrix (regularSimplexCorrMatrix n) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    exact (isCorrelationMatrix_iff _).2 ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i; exact Fin.elim0 i) fun x ↦ by simp [dotProduct], fun i ↦ Fin.elim0 i⟩
  · rw [show regularSimplexCorrMatrix 1 = 1 by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j,
      Matrix.one_apply]]; exact isCorrelationMatrix_one
  · have hm1 : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    refine (isCorrelationMatrix_iff _).2 ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; simp [Matrix.conjTranspose_apply, eq_comm]) fun x ↦ ?_,
      regularSimplexCorrMatrix_diag n⟩
    rw [regularSimplexCorrMatrix_eq_sub_allOnes hn2, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      star_trivial, smul_eq_mul, smul_eq_mul, show x ⬝ᵥ x = ∑ i, x i ^ 2 by simp [dotProduct, sq],
      show x ⬝ᵥ ((Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ x) = (∑ i, x i) ^ 2 by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    rw [show ((n : ℝ) / ((n : ℝ) - 1)) * ∑ i, x i ^ 2 - (1 / ((n : ℝ) - 1)) * (∑ i, x i) ^ 2 =
        ((n : ℝ) * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) / ((n : ℝ) - 1) by ring]
    exact div_nonneg (sub_nonneg.2 hcs) hm1.le

/-- For `2 ≤ n`, `regularSimplexCorrMatrix n` is singular (`det = 0`). -/
theorem det_regularSimplexCorrMatrix {n : ℕ} (hn : 2 ≤ n) :
    (regularSimplexCorrMatrix n).det = 0 := by rw [← Matrix.exists_mulVec_eq_zero_iff]; exact
  ⟨fun _ ↦ (1 : ℝ), fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; norm_num at h0,
    regularSimplexCorrMatrix_mulVec_one hn⟩

/-- For `2 ≤ n`, `regularSimplexCorrMatrix n` has rank `n - 1`. -/
theorem rank_regularSimplexCorrMatrix {n : ℕ} (hn : 2 ≤ n) :
    (regularSimplexCorrMatrix n).rank = n - 1 := by
  have hm0 : (n : ℝ) ≠ 0 := by positivity [show 0 < n by omega]
  have hm1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hker : LinearMap.ker (regularSimplexCorrMatrix n).mulVecLin =
      Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
    ext x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨(∑ j, x j) / (n : ℝ), funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hi := congrFun hx i; rw [regularSimplexCorrMatrix_eq_sub_allOnes hn, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_eq_mul, show ((Matrix.of fun _ _ : Fin n ↦
          (1 : ℝ)) *ᵥ x) i = ∑ j, x j by simp [Matrix.mulVec, dotProduct]] at hi
      have h1 := congrArg (((n : ℝ) - 1) * ·) hi
      have h2 : ((n : ℝ) - 1) * (((n : ℝ) / ((n : ℝ) - 1)) * x i - (1 / ((n : ℝ) - 1)) *
          ∑ j, x j) = (n : ℝ) * x i - ∑ j, x j := by field_simp [hm1]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]; field_simp [hm0]; linarith
    · rw [← hc, show (c • fun _ : Fin n ↦ (1 : ℝ)) = c • (fun _ ↦ (1 : ℝ)) from rfl,
        Matrix.mulVec_smul, regularSimplexCorrMatrix_mulVec_one hn, smul_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker (regularSimplexCorrMatrix n).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hker,
    finrank_span_singleton (fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; norm_num at h0),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk; omega

end RegularSimplexMatrix

/-! ### 2. Inscribed Regular Spherical Simplices and Row Matrices -/

section SimplexRowMatrix

/-- The `n × (n - 1)` matrix whose `i`-th row is the unit sphere vector `v i`. -/
def simplexRowMatrix {n : ℕ} (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦ (v i : EuclideanSpace ℝ (Fin (n - 1))) j

/-- Definitional formula for `ProbabilityTheory.simplexRowMatrix`. -/
theorem simplexRowMatrix_def {n : ℕ}
    (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) : simplexRowMatrix v =
      Matrix.of fun i j ↦ (v i : EuclideanSpace ℝ (Fin (n - 1))) j := rfl

/-- Entry `(i, j)` of `simplexRowMatrix v` is the `j`-th coordinate of `v i`. -/
@[simp, grind =]
theorem simplexRowMatrix_apply {n : ℕ}
    (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) (i : Fin n)
    (j : Fin (n - 1)) : simplexRowMatrix v i j = (v i : EuclideanSpace ℝ (Fin (n - 1))) j := rfl

/-- Entry `(i, j)` of `simplexRowMatrix v * (simplexRowMatrix v)ᵀ` is `⟪(v i : _), (v j : _)⟫`. -/
theorem simplexRowMatrix_mul_transpose_apply {n : ℕ}
    (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) (i j : Fin n) :
    (simplexRowMatrix v * (simplexRowMatrix v)ᵀ) i j =
      ⟪(v i : EuclideanSpace ℝ (Fin (n - 1))), (v j : EuclideanSpace ℝ (Fin (n - 1)))⟫ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexRowMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- An `n`-tuple on the unit sphere in `ℝⁿ⁻¹` (`2 ≤ n`) is a regular spherical simplex iff its
row matrix `V` satisfies `V * Vᵀ = regularSimplexCorrMatrix n`. -/
theorem isRegularSphericalSimplex_iff_simplexRowMatrix {n : ℕ} (_hn : 2 ≤ n)
    (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) :
    IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))) ↔
      simplexRowMatrix v * (simplexRowMatrix v)ᵀ = regularSimplexCorrMatrix n := by
  rw [InnerProductGeometry.isRegularSphericalSimplex_iff]
  refine ⟨fun ⟨_, hinner⟩ ↦ ?_, fun hmat ↦ ⟨fun i ↦ norm_eq_of_mem_sphere (v i), fun i j hij ↦ ?_⟩⟩
  · ext i j; rw [simplexRowMatrix_mul_transpose_apply, regularSimplexCorrMatrix_apply]
    split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v i), one_pow]
    · simpa using hinner i j hij
  · have hij_eq := congrFun (congrFun hmat i) j; rw [simplexRowMatrix_mul_transpose_apply,
      regularSimplexCorrMatrix_offDiag hij] at hij_eq; simpa using hij_eq

/-- For every `2 ≤ n`, the unit sphere in `EuclideanSpace ℝ (Fin (n - 1))` contains a regular
spherical `n`-simplex. -/
theorem exists_regularSphericalSimplex_sphere {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))) := by
  obtain ⟨x, hx⟩ := InnerProductGeometry.exists_isRegularSphericalSimplex
    (E := EuclideanSpace ℝ (Fin (n - 1))) hn (by simp)
  exact ⟨fun i ↦ ⟨x i, mem_sphere_zero_iff_norm.2
    ((InnerProductGeometry.isRegularSphericalSimplex_iff.1 hx).1 i)⟩, hx⟩

end SimplexRowMatrix

end ProbabilityTheory

namespace InnerProductGeometry

open ProbabilityTheory

/-- For any regular spherical `n`-simplex (`2 ≤ n`) on `Metric.sphere (0 : ℝⁿ⁻¹) 1`, its row
matrix `V` satisfies `Vᵀ * V = (n / (n - 1)) • 1`. -/
theorem IsRegularSphericalSimplex.transpose_mul_simplexRowMatrix {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1))))) :
    (simplexRowMatrix v)ᵀ * simplexRowMatrix v =
      ((n : ℝ) / ((n : ℝ) - 1)) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
  set V := simplexRowMatrix v
  have hVVT := (isRegularSphericalSimplex_iff_simplexRowMatrix hn v).1 hv
  have hsum0 := hv.sum_eq_zero (by simpa using hn)
  have hSV : regularSimplexCorrMatrix n * V = ((n : ℝ) / ((n : ℝ) - 1)) • V := by
    ext i k; have hcol_sum : ∑ j : Fin n, V j k = 0 := by
      simpa [V, PiLp.zero_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin (n - 1)) ↦ x k) hsum0
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply] using
      congrFun (regularSimplexCorrMatrix_mulVec_of_sum_eq_zero hn hcol_sum) i
  have hsq : (Vᵀ * V) * (Vᵀ * V) = ((n : ℝ) / ((n : ℝ) - 1)) • (Vᵀ * V) := by
    rw [Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc V Vᵀ, hVVT, hSV, Matrix.mul_smul]
  have hrank : (Vᵀ * V).rank = Fintype.card (Fin (n - 1)) := by
    rw [Matrix.rank_transpose_mul_self V, ← Matrix.rank_self_mul_transpose V, hVVT,
      rank_regularSimplexCorrMatrix hn, Fintype.card_fin]
  choose b hb using fun j : Fin (n - 1) ↦
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 hrank) (Pi.single j (1 : ℝ))
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun i j ↦ b j i
  have hMB : (Vᵀ * V) * B = 1 := by ext i j; rw [show ((Vᵀ * V) * B) i j = ((Vᵀ * V) *ᵥ b j) i
    by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, B], congrFun (hb j) i, Pi.single_apply,
    Matrix.one_apply, eq_comm]
  rw [← Matrix.mul_one (Vᵀ * V), ← hMB, ← Matrix.mul_assoc, hsq, Matrix.smul_mul, hMB]

end InnerProductGeometry

namespace ProbabilityTheory

/-! ### 3. Maximal Inner Product on the Unit Sphere -/

section SphereMaxInner

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximal inner product `⨆ i : ι, ⟪(u : E), (v i : E)⟫` of a unit vector `u` with a family
`v : ι → sphere (0 : E) 1`. -/
def sphereMaxInner (v : ι → Metric.sphere (0 : E) 1) (u : Metric.sphere (0 : E) 1) : ℝ :=
  ⨆ i : ι, ⟪(u : E), (v i : E)⟫

/-- Definitional formula for `ProbabilityTheory.sphereMaxInner`. -/
theorem sphereMaxInner_def (v : ι → Metric.sphere (0 : E) 1) (u : Metric.sphere (0 : E) 1) :
    sphereMaxInner v u = ⨆ i : ι, ⟪(u : E), (v i : E)⟫ := rfl

/-- For a nonempty finite index type `ι`, `sphereMaxInner v u` equals `Finset.univ.sup'`. -/
theorem sphereMaxInner_eq_sup' [Fintype ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) : sphereMaxInner v u =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ⟪(u : E), (v i : E)⟫) := by
  rw [sphereMaxInner_def, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]; rfl

/-- For nonempty finite `ι`, `sphereMaxInner v u ≤ t` iff `⟪(u : E), (v i : E)⟫ ≤ t` for all `i`. -/
theorem sphereMaxInner_le_iff [Finite ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) (t : ℝ) : sphereMaxInner v u ≤ t ↔
      ∀ i : ι, ⟪(u : E), (v i : E)⟫ ≤ t := by
  have := Fintype.ofFinite ι; rw [sphereMaxInner_eq_sup', Finset.sup'_le_iff]; simp

/-- For nonempty finite `ι`, `t ≤ sphereMaxInner v u` iff `∃ i, t ≤ ⟪(u : E), (v i : E)⟫`. -/
theorem le_sphereMaxInner_iff [Finite ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) (t : ℝ) : t ≤ sphereMaxInner v u ↔
      ∃ i : ι, t ≤ ⟪(u : E), (v i : E)⟫ := by
  have := Fintype.ofFinite ι; rw [sphereMaxInner_eq_sup', Finset.le_sup'_iff]; simp

/-- For nonempty finite `ι`, `t < sphereMaxInner v u` iff `∃ i, t < ⟪(u : E), (v i : E)⟫`. -/
theorem lt_sphereMaxInner_iff [Finite ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) (t : ℝ) : t < sphereMaxInner v u ↔
      ∃ i : ι, t < ⟪(u : E), (v i : E)⟫ := by
  have := Fintype.ofFinite ι; rw [sphereMaxInner_eq_sup', Finset.lt_sup'_iff]; simp

/-- For nonempty finite `ι`, `sphereMaxInner v u < t` iff `⟪(u : E), (v i : E)⟫ < t` for all `i`. -/
theorem sphereMaxInner_lt_iff [Finite ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) (t : ℝ) : sphereMaxInner v u < t ↔
      ∀ i : ι, ⟪(u : E), (v i : E)⟫ < t := by
  have := Fintype.ofFinite ι; rw [sphereMaxInner_eq_sup', Finset.sup'_lt_iff]; simp

/-- `sphereMaxInner v` is continuous on the unit sphere when `ι` is finite. -/
@[fun_prop]
theorem continuous_sphereMaxInner [Finite ι] (v : ι → Metric.sphere (0 : E) 1) :
    Continuous (sphereMaxInner v) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [show sphereMaxInner v = fun _ ↦ (0 : ℝ) from funext fun u ↦ by simp [sphereMaxInner_def]]
    exact continuous_const
  · have := Fintype.ofFinite ι; rw [show sphereMaxInner v = fun u : Metric.sphere (0 : E) 1 ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ⟪(u : E), (v i : E)⟫) from
        funext (sphereMaxInner_eq_sup' v)]
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_subtypeVal.inner continuous_const

/-- `sphereMaxInner v` is measurable on the unit sphere when `ι` is finite. -/
@[fun_prop]
theorem measurable_sphereMaxInner [Finite ι] [MeasurableSpace E] [BorelSpace E]
    (v : ι → Metric.sphere (0 : E) 1) : Measurable (sphereMaxInner v) :=
  (continuous_sphereMaxInner v).measurable

private lemma bddAbove_sphere_inner (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) : BddAbove (Set.range fun i : ι ↦ ⟪(u : E), (v i : E)⟫) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; have hcs := abs_real_inner_le_norm (u : E) (v i : E)
         rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (v i), mul_one] at hcs
         exact (abs_le.1 hcs).2⟩

/-- Lower bound `-1 ≤ sphereMaxInner v u`. -/
theorem neg_one_le_sphereMaxInner (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) : -1 ≤ sphereMaxInner v u := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · simp [sphereMaxInner_def]
  · have hcs := abs_real_inner_le_norm (u : E) (v i : E); rw [norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere (v i), mul_one] at hcs
    exact (abs_le.1 hcs).1.trans (le_ciSup (bddAbove_sphere_inner v u) i)

/-- Upper bound `sphereMaxInner v u ≤ 1`. -/
theorem sphereMaxInner_le_one (v : ι → Metric.sphere (0 : E) 1)
    (u : Metric.sphere (0 : E) 1) : sphereMaxInner v u ≤ 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [sphereMaxInner_def]
  · refine ciSup_le fun i ↦ ?_; have hcs := abs_real_inner_le_norm (u : E) (v i : E); rw
      [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere (v i), mul_one] at hcs; exact (abs_le.1 hcs).2

/-- For nonempty finite `ι`, `sphereMaxInner v ⁻¹' Set.Ici t` equals the union of closed
spherical caps `⋃ i, Metric.closedSphericalCap (v i : E) t`. -/
theorem preimage_sphereMaxInner_Ici [Finite ι] [Nonempty ι] (v : ι → Metric.sphere (0 : E) 1)
    (t : ℝ) : sphereMaxInner v ⁻¹' Set.Ici t = ⋃ i : ι, Metric.closedSphericalCap (v i : E) t := by
  ext u; simp [Set.mem_preimage, Set.mem_Ici, le_sphereMaxInner_iff, Metric.mem_closedSphericalCap]

/-- The pushforward law of `sphereMaxInner` under `uniformSphereMeasure E` is identical for any
two regular spherical simplices indexed by `ι`. -/
theorem map_sphereMaxInner_eq_of_isRegularSphericalSimplex [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] {v w : ι → Metric.sphere (0 : E) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : E)))
    (hw : IsRegularSphericalSimplex (fun i ↦ (w i : E))) :
    (uniformSphereMeasure E).map (sphereMaxInner v) =
      (uniformSphereMeasure E).map (sphereMaxInner w) := by
  obtain ⟨U, hU⟩ := hv.exists_linearIsometryEquiv hw
  let φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hcomp : sphereMaxInner w ∘ φ = sphereMaxInner v := funext fun u ↦ by
    simp only [Function.comp_apply, sphereMaxInner_def]; refine congrArg iSup (funext fun i ↦ ?_)
    rw [show (φ u : E) = U (u : E) from rfl, ← hU i, U.inner_map_map]
  rw [← hcomp, ← Measure.map_map (measurable_sphereMaxInner w)
      (U.continuous.measurable.subtype_map _), U.map_uniformSphereMeasure]

/-- The uniform sphere measure of the union of closed spherical caps of height `t` centered at the
vertices of a regular spherical simplex depends only on `t` and `ι`. -/
theorem uniformSphereMeasure_iUnion_closedSphericalCap_eq_of_isRegularSphericalSimplex
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {v w : ι → Metric.sphere (0 : E) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : E)))
    (hw : IsRegularSphericalSimplex (fun i ↦ (w i : E))) (t : ℝ) :
    uniformSphereMeasure E (⋃ i : ι, Metric.closedSphericalCap (v i : E) t) =
      uniformSphereMeasure E (⋃ i : ι, Metric.closedSphericalCap (w i : E) t) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · rw [← preimage_sphereMaxInner_Ici v t, ← preimage_sphereMaxInner_Ici w t, ← Measure.map_apply
      (measurable_sphereMaxInner v) measurableSet_Ici, ← Measure.map_apply
      (measurable_sphereMaxInner w) measurableSet_Ici,
      map_sphereMaxInner_eq_of_isRegularSphericalSimplex hv hw]

end SphereMaxInner

end ProbabilityTheory

namespace InnerProductGeometry

open ProbabilityTheory

/-- For a regular spherical simplex `v` with `u ∈ span (range v)` (`2 ≤ |ι|`), every unit vector
`u` satisfies `1 / (|ι| - 1) ≤ sphereMaxInner v u`. -/
theorem IsRegularSphericalSimplex.inv_sub_one_le_sphereMaxInner_of_mem_span
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {v : ι → Metric.sphere (0 : E) 1}
    (hv : IsRegularSphericalSimplex (fun i ↦ (v i : E))) {u : Metric.sphere (0 : E) 1}
    (hu : (u : E) ∈ Submodule.span ℝ (Set.range (fun i ↦ (v i : E)))) :
    1 / ((Fintype.card ι : ℝ) - 1) ≤ sphereMaxInner v u := by
  classical
  have hm0 : (0 : ℝ) < Fintype.card ι := by positivity [show 0 < Fintype.card ι by omega]
  have hm1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]
  let x : ι → ℝ := fun i ↦ ⟪(u : E), (v i : E)⟫
  have hx_sum : ∑ i : ι, x i = 0 := by
    simp only [x, ← inner_sum, hv.sum_eq_zero hcard, inner_zero_right]
  let w : E := ∑ i : ι, x i • (v i : E)
  let c : ℝ := ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)
  have hw_inner : ∀ k : ι, ⟪w, (v k : E)⟫ =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * x k := fun k ↦ by
    have hk_erase : ∑ i ∈ Finset.univ.erase k, x i = -x k :=
      eq_neg_of_add_eq_zero_right ((Finset.add_sum_erase _ _ (Finset.mem_univ k)).trans hx_sum)
    have hsum_er : ∑ i ∈ Finset.univ.erase k, x i * ⟪(v i : E), (v k : E)⟫ =
        (-x k) * (-1 / ((Fintype.card ι : ℝ) - 1)) := by
      rw [← hk_erase, Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(isRegularSphericalSimplex_iff.1 hv).2 i k (Finset.ne_of_mem_erase hi)]
    rw [show ⟪w, (v k : E)⟫ = ∑ i : ι, x i * ⟪(v i : E), (v k : E)⟫ by simp only [w, sum_inner,
      real_inner_smul_left], ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v k), one_pow, mul_one, hsum_er]
    field_simp [hm0.ne', hm1.ne']; ring
  have hr_orth : (u : E) - c • w ∈ (Submodule.span ℝ (Set.range (fun i ↦ (v i : E))))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz; induction hz using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨k, rfl⟩ := hmem; have h1 : ⟪(v k : E), (u : E)⟫ = x k := real_inner_comm _ _
      have h2 : ⟪(v k : E), w⟫ = ⟪w, (v k : E)⟫ := real_inner_comm _ _; dsimp only
      rw [inner_sub_right, real_inner_smul_right, h1, h2, hw_inner k]
      dsimp only [c]; field_simp [hm0.ne', hm1.ne']; ring
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have hu_eq : (u : E) = c • w := sub_eq_zero.1 (inner_self_eq_zero.1
    ((Submodule.mem_orthogonal _ _).1 hr_orth _ (Submodule.sub_mem _ hu (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))))))
  have hu_sq : ∑ i : ι, x i ^ 2 = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
    have hnorm : (1 : ℝ) = c * ∑ i : ι, x i ^ 2 := by
      have h1 : (1 : ℝ) = ⟪(u : E), c • w⟫ := by
        rw [← hu_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
      rwa [real_inner_smul_right, show ⟪(u : E), w⟫ = ∑ i : ι, x i ^ 2 by
        simp [w, inner_sum, real_inner_smul_right, x, sq]] at h1
    dsimp [c] at hnorm; field_simp [hm0.ne', hm1.ne'] at hnorm ⊢; linarith
  have hNE : Nonempty ι := Fintype.card_pos_iff.1 (by omega); let M : ℝ := sphereMaxInner v u
  have hx_le : ∀ i : ι, x i ≤ M := fun i ↦ (sphereMaxInner_le_iff v u M).1 le_rfl i
  have hM_nn : 0 ≤ M := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hx_le i
    rw [hx_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle; nlinarith [hm0]
  have hy_sq : ∑ i : ι, (M - x i) ^ 2 =
      (Fintype.card ι : ℝ) * M ^ 2 + (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
    rw [show (fun i : ι ↦ (M - x i) ^ 2) = fun i ↦ M ^ 2 - 2 * M * x i + x i ^ 2 from funext
      fun i ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hx_sum, mul_zero, sub_zero, hu_sq]
  have hsq_le :=
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ ↦ sub_nonneg.2 (hx_le i)
  rw [hy_sq, show ∑ i : ι, (M - x i) = (Fintype.card ι : ℝ) * M by simp [Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx_sum], mul_pow] at hsq_le
  have hM_sq : (1 / ((Fintype.card ι : ℝ) - 1)) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, one_pow, div_le_iff₀ (sq_pos_of_pos hm1)]
    have hmul : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) ≤
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * M ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hmul hm1.le
    have hcard_eq : (Fintype.card ι : ℝ) = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        ((Fintype.card ι : ℝ) - 1) := by field_simp [hm1.ne']
    nlinarith [hm0, hcard_eq]
  rwa [← sq_le_sq₀ (div_nonneg zero_le_one hm1.le) hM_nn]

/-- In dimension `|ι| - 1` (`2 ≤ |ι|`), every regular spherical simplex `v` satisfies
`1 / (|ι| - 1) ≤ sphereMaxInner v u` for all unit vectors `u`. -/
theorem IsRegularSphericalSimplex.inv_sub_one_le_sphereMaxInner
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (hdim : Module.finrank ℝ E = Fintype.card ι - 1)
    {v : ι → Metric.sphere (0 : E) 1} (hv : IsRegularSphericalSimplex (fun i ↦ (v i : E)))
    (u : Metric.sphere (0 : E) 1) : 1 / ((Fintype.card ι : ℝ) - 1) ≤ sphereMaxInner v u := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  exact hv.inv_sub_one_le_sphereMaxInner_of_mem_span hcard
    ((Submodule.eq_top_of_finrank_eq ((hv.finrank_span hcard).trans hdim.symm)) ▸ Submodule.mem_top)

/-- In dimension `|ι| - 1` (`2 ≤ |ι|`), the closed spherical caps of height
`t ≤ 1 / (|ι| - 1)` centered at a regular spherical simplex cover the entire unit sphere. -/
theorem IsRegularSphericalSimplex.iUnion_closedSphericalCap_eq_univ
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (hdim : Module.finrank ℝ E = Fintype.card ι - 1)
    {v : ι → Metric.sphere (0 : E) 1} (hv : IsRegularSphericalSimplex (fun i ↦ (v i : E)))
    {t : ℝ} (ht : t ≤ 1 / ((Fintype.card ι : ℝ) - 1)) :
    (⋃ i : ι, Metric.closedSphericalCap (v i : E) t) = Set.univ := by
  have hNE : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  rw [← preimage_sphereMaxInner_Ici v t, Set.eq_univ_iff_forall]
  exact fun u ↦ le_trans ht (hv.inv_sub_one_le_sphereMaxInner hcard hdim u)

end InnerProductGeometry

namespace ProbabilityTheory

/-! ### 4. Canonical Open Conjectures (`ℕ → Prop`) -/

section Conjectures

/-- **Spherical Cap Covering (SCC) conjecture** (Balitskiy–Karasev–Tsigler 2017): for `2 ≤ n`,
`v`, regular simplex `vStar`, and `t ∈ [-1, 1]`, the cap-union measure for `v` is at most that
for `vStar`. -/
def SphericalCapCoveringConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
    IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
          (⋃ i : Fin n, Metric.closedSphericalCap (v i : EuclideanSpace ℝ (Fin (n - 1))) t) ≤
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
          (⋃ i : Fin n, Metric.closedSphericalCap (vStar i : EuclideanSpace ℝ (Fin (n - 1))) t)

/-- Definitional formula for `ProbabilityTheory.SphericalCapCoveringConjecture`. -/
theorem sphericalCapCoveringConjecture_def (n : ℕ) : SphericalCapCoveringConjecture n = (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
        ∀ t ∈ Set.Icc (-1 : ℝ) 1, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
          (⋃ i : Fin n, Metric.closedSphericalCap (v i : EuclideanSpace ℝ (Fin (n - 1))) t) ≤
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) (⋃ i : Fin n,
          Metric.closedSphericalCap (vStar i : EuclideanSpace ℝ (Fin (n - 1))) t)) := rfl

/-- Characterization of `SphericalCapCoveringConjecture`. -/
theorem sphericalCapCoveringConjecture_iff (n : ℕ) : SphericalCapCoveringConjecture n ↔ (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
        ∀ t ∈ Set.Icc (-1 : ℝ) 1, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
          (⋃ i : Fin n, Metric.closedSphericalCap (v i : EuclideanSpace ℝ (Fin (n - 1))) t) ≤
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) (⋃ i : Fin n,
          Metric.closedSphericalCap (vStar i : EuclideanSpace ℝ (Fin (n - 1))) t)) := Iff.rfl

/-- **Simplex Spherical Order conjecture** (Jin–Ke–Wang 2026): for `2 ≤ n`, `v`, regular simplex
`vStar`, and `x : ℝ`, `sphereMaxInner vStar` first-order stochastically dominates
`sphereMaxInner v`. -/
def SimplexSphericalOrderConjecture (n : ℕ) : Prop := 2 ≤ n →
  ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
    IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ x : ℝ,
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar u ≤ x} ≤
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x}

/-- Definitional formula for `ProbabilityTheory.SimplexSphericalOrderConjecture`. -/
theorem simplexSphericalOrderConjecture_def (n : ℕ) : SimplexSphericalOrderConjecture n = (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ x : ℝ,
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar u ≤ x} ≤
          uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x}) :=
  rfl

/-- Characterization of `SimplexSphericalOrderConjecture`. -/
theorem simplexSphericalOrderConjecture_iff (n : ℕ) : SimplexSphericalOrderConjecture n ↔ (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ x : ℝ,
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar u ≤ x} ≤
          uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x}) :=
  Iff.rfl

/-- CDF characterization of `SimplexSphericalOrderConjecture`. -/
theorem simplexSphericalOrderConjecture_iff_cdf (n : ℕ) : SimplexSphericalOrderConjecture n ↔
    (2 ≤ n → ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ x : ℝ,
        cdf ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))).map (sphereMaxInner vStar))
          x ≤ cdf ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))).map
            (sphereMaxInner v)) x) := by
  refine forall_congr' fun hn ↦ ?_; let E := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let σ := uniformSphereMeasure E; refine forall₄_congr fun v vStar _ x ↦ ?_
  rw [show σ {u | sphereMaxInner v u ≤ x} = (σ.map (sphereMaxInner v)) (Set.Iic x) by
      rw [Measure.map_apply (measurable_sphereMaxInner v) measurableSet_Iic]; rfl,
    show σ {u | sphereMaxInner vStar u ≤ x} = (σ.map (sphereMaxInner vStar)) (Set.Iic x) by
      rw [Measure.map_apply (measurable_sphereMaxInner vStar) measurableSet_Iic]; rfl,
    ← ofReal_cdf _ x, ← ofReal_cdf _ x]
  exact ENNReal.ofReal_le_ofReal_iff (cdf_nonneg _ x)

/-- **Simplex Spherical Order conjecture (rigidity form)** (Jin–Ke–Wang 2026): stochastic order
holds for `2 ≤ n`, and equality of distributions holds iff `v` is a regular spherical simplex. -/
def SimplexSphericalOrderRigidityConjecture (n : ℕ) : Prop := 2 ≤ n →
  ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
    IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
      (∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar u ≤
          x} ≤ uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x}) ∧
      ((∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x}
          = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
              {u | sphereMaxInner vStar u ≤ x}) ↔
        IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))))

/-- Definitional formula for `ProbabilityTheory.SimplexSphericalOrderRigidityConjecture`. -/
theorem simplexSphericalOrderRigidityConjecture_def (n : ℕ) :
    SimplexSphericalOrderRigidityConjecture n = (2 ≤ n →
      ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
        IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
          (∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar
              u ≤ x} ≤ uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
              {u | sphereMaxInner v u ≤ x}) ∧
          ((∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤
              x} = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
              {u | sphereMaxInner vStar u ≤ x}) ↔ IsRegularSphericalSimplex
              (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))))) := rfl

/-- Characterization of `SimplexSphericalOrderRigidityConjecture`. -/
theorem simplexSphericalOrderRigidityConjecture_iff (n : ℕ) :
    SimplexSphericalOrderRigidityConjecture n ↔ (2 ≤ n →
      ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
        IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
          (∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar
              u ≤ x} ≤ uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
              {u | sphereMaxInner v u ≤ x}) ∧
          ((∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤
              x} = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
              {u | sphereMaxInner vStar u ≤ x}) ↔ IsRegularSphericalSimplex
              (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))))) := Iff.rfl

/-- **One-Sided Gaussian Maximum conjecture** (Jin–Ke–Wang 2026): for `2 ≤ n`, correlation
matrix `S`, and `x : ℝ`, `regularSimplexCorrMatrix n` minimizes the lower-orthant probability. -/
def OneSidedGaussianMaxConjecture (n : ℕ) : Prop := 2 ≤ n →
  ∀ (S : Matrix (Fin n) (Fin n) ℝ), IsCorrelationMatrix S → ∀ x : ℝ,
    multivariateGaussian 0 (regularSimplexCorrMatrix n) {z | ∀ i, z i ≤ x} ≤
      multivariateGaussian 0 S {z | ∀ i, z i ≤ x}

/-- Definitional formula for `ProbabilityTheory.OneSidedGaussianMaxConjecture`. -/
theorem oneSidedGaussianMaxConjecture_def (n : ℕ) : OneSidedGaussianMaxConjecture n = (2 ≤ n →
    ∀ (S : Matrix (Fin n) (Fin n) ℝ), IsCorrelationMatrix S → ∀ x : ℝ, multivariateGaussian 0
      (regularSimplexCorrMatrix n) {z | ∀ i, z i ≤ x} ≤
      multivariateGaussian 0 S {z | ∀ i, z i ≤ x}) := rfl

/-- Characterization of `OneSidedGaussianMaxConjecture`. -/
theorem oneSidedGaussianMaxConjecture_iff (n : ℕ) : OneSidedGaussianMaxConjecture n ↔ (2 ≤ n →
    ∀ (S : Matrix (Fin n) (Fin n) ℝ), IsCorrelationMatrix S → ∀ x : ℝ, multivariateGaussian 0
      (regularSimplexCorrMatrix n) {z | ∀ i, z i ≤ x} ≤
      multivariateGaussian 0 S {z | ∀ i, z i ≤ x}) := Iff.rfl

/-- **Simplex Mean Width (SMW) conjecture** (Litvak 2018): for `2 ≤ n`, `v`, and regular simplex
`vStar`, `∫ u, sphereMaxInner v u ∂σ ≤ ∫ u, sphereMaxInner vStar u ∂σ`. -/
def SimplexMeanWidthConjecture (n : ℕ) : Prop := 2 ≤ n →
  ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
    IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner v u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) ≤
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner vStar u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))

/-- Definitional formula for `ProbabilityTheory.SimplexMeanWidthConjecture`. -/
theorem simplexMeanWidthConjecture_def (n : ℕ) : SimplexMeanWidthConjecture n = (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner v u
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) ≤ ∫ u : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner vStar u
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))) := rfl

/-- Characterization of `SimplexMeanWidthConjecture`. -/
theorem simplexMeanWidthConjecture_iff (n : ℕ) : SimplexMeanWidthConjecture n ↔ (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner v u
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) ≤ ∫ u : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, sphereMaxInner vStar u
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))) := Iff.rfl

/-- **Weak Simplex (WS) conjecture** (Balitskiy–Karasev–Tsigler 2017): for `2 ≤ n`, `v`,
regular simplex `vStar`, and `λ > 0`, `𝔼[exp (λ R U_n(v))] ≤ 𝔼[exp (λ R U_n(vStar))]` under the
product of `chiMeasure (n - 1) 1` and `uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))`. -/
def WeakSimplexConjecture (n : ℕ) : Prop := 2 ≤ n →
  ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
    IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ lam : ℝ,
      0 < lam → ∫ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Real.exp (lam * p.1
          * sphereMaxInner v p.2) ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod (uniformSphereMeasure
          (EuclideanSpace ℝ (Fin (n - 1))))) ≤ ∫ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ
          (Fin (n - 1))) 1, Real.exp (lam * p.1 * sphereMaxInner vStar p.2) ∂((chiMeasure
          ((n - 1 : ℕ) : ℝ) 1).prod (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))))

/-- Definitional formula for `ProbabilityTheory.WeakSimplexConjecture`. -/
theorem weakSimplexConjecture_def (n : ℕ) : WeakSimplexConjecture n = (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ lam : ℝ,
        0 < lam → ∫ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Real.exp (lam *
            p.1 * sphereMaxInner v p.2) ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))))) ≤ ∫ p : ℝ × Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Real.exp (lam * p.1 * sphereMaxInner vStar p.2)
            ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod (uniformSphereMeasure
            (EuclideanSpace ℝ (Fin (n - 1)))))) := rfl

/-- Characterization of `WeakSimplexConjecture`. -/
theorem weakSimplexConjecture_iff (n : ℕ) : WeakSimplexConjecture n ↔ (2 ≤ n →
    ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) → ∀ lam : ℝ,
        0 < lam → ∫ p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Real.exp (lam *
            p.1 * sphereMaxInner v p.2) ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod
            (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))))) ≤ ∫ p : ℝ × Metric.sphere
            (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, Real.exp (lam * p.1 * sphereMaxInner vStar p.2)
            ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod (uniformSphereMeasure
            (EuclideanSpace ℝ (Fin (n - 1)))))) := Iff.rfl

/-- An almost surely nonnegative random variable `R` whose square has the chi-squared law
`chiSquaredMeasure k` has the unit-scale chi law `chiMeasure k 1`. -/
theorem hasLaw_chiMeasure_of_ae_nonneg_hasLaw_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℝ} {R : Ω → ℝ} (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hR_sq : HasLaw (fun ω ↦ R ω ^ 2) (chiSquaredMeasure k) P) : HasLaw R (chiMeasure k 1) P := by
  refine (TauCeti.Probability.hasLaw_chiMeasure_of_hasLaw_chiSquaredMeasure one_pos hR_sq).congr ?_
  filter_upwards [hR_nonneg] with ω hω; rw [one_mul, Real.sqrt_sq hω]

/-- Transferring `WeakSimplexConjecture n` to arbitrary probability spaces carrying independent
`R ≥ 0` a.e. (with `R^2 ~ chiSquaredMeasure (n - 1)`) and `u ~ uniformSphereMeasure`. -/
theorem WeakSimplexConjecture.integral_exp_le_of_hasLaw {n : ℕ}
    (hWS : WeakSimplexConjecture n) (hn : 2 ≤ n)
    (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))))
    {lam : ℝ} (hlam : 0 < lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → ℝ}
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1} (hR_nonneg : ∀ᵐ ω ∂P, 0 ≤ R ω)
    (hR_sq : HasLaw (fun ω ↦ R ω ^ 2) (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) P)
    (hu : HasLaw u (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))) P)
    (hindep : IndepFun R u P) :
    ∫ ω, Real.exp (lam * R ω * sphereMaxInner v (u ω)) ∂P ≤
      ∫ ω, Real.exp (lam * R ω * sphereMaxInner vStar (u ω)) ∂P := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have : IsProbabilityMeasure P := hu.isProbabilityMeasure
  have hpair := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_chiMeasure_of_ae_nonneg_hasLaw_sq hR_nonneg hR_sq) hu).1 hindep
  have hrew (w : Fin n → Metric.sphere (0 : E) 1) :
      ∫ ω, Real.exp (lam * R ω * sphereMaxInner w (u ω)) ∂P =
        ∫ p : ℝ × Metric.sphere (0 : E) 1, Real.exp (lam * p.1 * sphereMaxInner w p.2)
          ∂((chiMeasure ((n - 1 : ℕ) : ℝ) 1).prod (uniformSphereMeasure E)) := by
    have hcont : Continuous fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        Real.exp (lam * p.1 * sphereMaxInner w p.2) := ((continuous_const.mul
      continuous_fst).mul ((continuous_sphereMaxInner w).comp continuous_snd)).rexp
    have hmap := integral_map hpair.aemeasurable hcont.aestronglyMeasurable
    rw [hpair.map_eq] at hmap; exact hmap.symm
  rw [hrew v, hrew vStar]; exact hWS hn v vStar hvStar lam hlam

/-- Equivalence of `WeakSimplexConjecture n` with its `HasLaw`/`IndepFun` formulation across
arbitrary probability spaces. -/
theorem weakSimplexConjecture_iff_hasLaw (n : ℕ) : WeakSimplexConjecture n ↔
    (2 ≤ n → ∀ (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1),
      IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1)))) →
        ∀ lam : ℝ, 0 < lam → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
          {R : Ω → ℝ} {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1},
          (∀ᵐ ω ∂P, 0 ≤ R ω) → HasLaw (fun ω ↦ R ω ^ 2) (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) P →
          HasLaw u (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))) P → IndepFun R u P →
          ∫ ω, Real.exp (lam * R ω * sphereMaxInner v (u ω)) ∂P ≤
            ∫ ω, Real.exp (lam * R ω * sphereMaxInner vStar (u ω)) ∂P) := by
  refine ⟨fun h hn v vStar hvStar lam hlam Ω _ P R u hR_nn hR_sq hu hind ↦
      h.integral_exp_le_of_hasLaw hn v vStar hvStar hlam hR_nn hR_sq hu hind,
    fun h hn v vStar hvStar lam hlam ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let μR := chiMeasure ((n - 1 : ℕ) : ℝ) 1; let σ := uniformSphereMeasure E
  have : IsProbabilityMeasure μR :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hfst_nn : ∀ᵐ p ∂(μR.prod σ), 0 ≤ p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)]
    filter_upwards [TauCeti.Probability.ae_pos_chiMeasure (s := 1)
      (by exact_mod_cast (by omega : 0 < n - 1))] with _ hr
    exact ae_of_all _ fun _ ↦ hr.le
  have hfst_sq : HasLaw (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 ^ 2)
      (chiSquaredMeasure ((n - 1 : ℕ) : ℝ)) (μR.prod σ) := ⟨by fun_prop, by
    rw [show (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ p.1 ^ 2) = (fun r : ℝ ↦ r ^ 2) ∘ Prod.fst
      from rfl, ← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq,
      TauCeti.Probability.chiMeasure_map_sq one_pos]; simp⟩
  exact h hn v vStar hvStar lam hlam hfst_nn hfst_sq measurePreserving_snd.hasLaw
    (indepFun_prod measurable_id measurable_id)

end Conjectures

/-! ### 5. Structural Theorems and Implication Network -/

section StructureAndImplications

private lemma posDef_of_posSemidef_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdet : A.det ≠ 0) : A.PosDef := by
  rw [hA.isHermitian.posDef_iff_eigenvalues_pos]; intro i
  refine lt_of_le_of_ne (hA.eigenvalues_nonneg i) fun h0 ↦ hdet ?_
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])

/-- Every `n × n` correlation matrix (`2 ≤ n`) dominates entrywise a singular correlation matrix
`STilde` (`IsCorrelationMatrix STilde` and `STilde.det = 0`). -/
theorem exists_singular_correlationMatrix_le {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    ∃ STilde : Matrix (Fin n) (Fin n) ℝ,
      IsCorrelationMatrix STilde ∧ STilde.det = 0 ∧ ∀ i j, STilde i j ≤ S i j := by
  by_cases hdet : S.det = 0
  · exact ⟨S, hS, hdet, fun _ _ ↦ le_rfl⟩
  have hS_pd := posDef_of_posSemidef_of_det_ne_zero hS.posSemidef hdet
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let ones : Fin n → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; norm_num [ones] at h0
  have hn_pos : (0 : ℝ) < n := by positivity [show 0 < n by omega]
  let u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨(1 / Real.sqrt n) • WithLp.toLp 2 ones, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), show ‖WithLp.toLp 2 ones‖ =
        Real.sqrt n by rw [EuclideanSpace.norm_eq]; simp [ones], one_div, inv_mul_cancel₀
        (Real.sqrt_pos.2 hn_pos).ne']⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨u₁⟩
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1; let D := J - 1
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ S - s • D
  let Q : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun s y ↦ y.val.ofLp ⬝ᵥ (M s *ᵥ y.val.ofLp)
  have hQ_cont (s : ℝ) : Continuous (Q s) := (show Continuous (fun z : EuclideanSpace ℝ
      (Fin n) ↦ z.ofLp ⬝ᵥ (M s *ᵥ z.ofLp)) by simp only [dotProduct, Matrix.mulVec]; fun_prop).comp
    continuous_subtypeVal
  let f : ℝ → ℝ := fun s ↦ ⨅ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Q s y
  have hf_le (s : ℝ) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : f s ≤ Q s z := by
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hQ_cont s).continuousOn
    exact ciInf_le ⟨Q s y, by rintro _ ⟨w, rfl⟩; exact hy (Set.mem_univ w)⟩ z
  have hf_att (s : ℝ) : ∃ y, Q s y = f s := by
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hQ_cont s).continuousOn
    exact ⟨y, le_antisymm (le_ciInf fun z ↦ hy (Set.mem_univ z)) (hf_le s y)⟩
  have hD_bound (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      |y.val.ofLp ⬝ᵥ (D *ᵥ y.val.ofLp)| ≤ (n : ℝ) := by
    have hsum_sq : ∑ i : Fin n, y.val i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere y, one_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ y.val i)
    simp only [Finset.card_univ, Fintype.card_fin, hsum_sq, mul_one] at hcs
    rw [show y.val.ofLp ⬝ᵥ (D *ᵥ y.val.ofLp) = (∑ i : Fin n, y.val i) ^ 2 - 1 by
      simp only [D, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      rw [show y.val.ofLp ⬝ᵥ (J *ᵥ y.val.ofLp) = (∑ i : Fin n, y.val i) ^ 2 by
          simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq],
        show y.val.ofLp ⬝ᵥ y.val.ofLp = 1 by simpa [dotProduct, sq] using hsum_sq], abs_le]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    constructor <;> linarith [sq_nonneg (∑ i : Fin n, y.val i)]
  have hf_cont : Continuous f := by
    have hle_side (a b : ℝ) : f a ≤ f b + (n : ℝ) * |a - b| := by
      obtain ⟨yb, hyb⟩ := hf_att b
      have hdiff : Q a yb - Q b yb = (b - a) * (yb.val.ofLp ⬝ᵥ (D *ᵥ yb.val.ofLp)) := by
        simp only [Q, M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]; ring
      have h1 : (b - a) * (yb.val.ofLp ⬝ᵥ (D *ᵥ yb.val.ofLp)) ≤
          |b - a| * |yb.val.ofLp ⬝ᵥ (D *ᵥ yb.val.ofLp)| := (le_abs_self _).trans_eq (abs_mul _ _)
      have h2 := mul_le_mul_of_nonneg_left (hD_bound yb) (abs_nonneg (a - b))
      rw [abs_sub_comm] at h1; linarith [hf_le a yb, hyb]
    rw [Metric.continuous_iff]; intro s ε hε
    refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h12 := hle_side t s; have h21 := hle_side s t; rw [abs_sub_comm] at h21
    have h_abs : |f t - f s| ≤ (n : ℝ) * |t - s| := abs_le.2 ⟨by linarith, by linarith⟩
    have h_lt : ((n : ℝ) + 1) * |t - s| < ε := by
      rw [Real.dist_eq] at ht; nlinarith [mul_div_cancel₀ ε hn0.ne']
    rw [Real.dist_eq]; nlinarith [abs_nonneg (t - s)]
  have hf0_pos : 0 < f 0 := by
    obtain ⟨y₀, hy₀⟩ := hf_att 0; rw [← hy₀]
    simpa [Q, M] using hS_pd.re_dotProduct_pos (fun h0 ↦ by
      have hn0 : ‖y₀.val‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [h0]
      linarith [norm_eq_of_mem_sphere y₀])
  have hm_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  let s₀ : ℝ := (ones ⬝ᵥ (S *ᵥ ones)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hs0_pos : 0 < s₀ := div_pos (by simpa using hS_pd.re_dotProduct_pos hones_ne) hm_pos
  have hD_ones : ones ⬝ᵥ (D *ᵥ ones) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [dotProduct, ones, one_mul, show ∀ i : Fin n, (D *ᵥ ones) i = (n : ℝ) - 1 from fun i ↦
      by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; simp [J, Matrix.mulVec, dotProduct, ones],
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hfs0_le : f s₀ ≤ 0 := by
    refine (hf_le s₀ u₁).trans_eq ?_
    have hquad : Q s₀ u₁ = (1 / (n : ℝ)) * (ones ⬝ᵥ (M s₀ *ᵥ ones)) := by
      simp only [Q, show u₁.val.ofLp = (1 / Real.sqrt n) • ones from rfl, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, one_div, ← inv_mul_eq_div, ← mul_inv, Real.mul_self_sqrt hn_pos.le,
        inv_eq_one_div, mul_one]
    rw [hquad]; simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hD_ones, s₀]; rw [div_mul_cancel₀ _ hm_pos.ne', sub_self,
        mul_zero]
  let K : Set ℝ := Set.Icc 0 s₀ ∩ f ⁻¹' Set.Iic 0; have hK_bdd : BddBelow K := ⟨0, fun _ h ↦ h.1.1⟩
  let sStar : ℝ := sInf K
  have hsStar_mem : sStar ∈ K := (isClosed_Icc.inter (isClosed_Iic.preimage hf_cont)).csInf_mem
    ⟨s₀, ⟨hs0_pos.le, le_rfl⟩, hfs0_le⟩ hK_bdd
  have hsStar_pos : 0 < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun h0 ↦ by
    have hle0 : f 0 ≤ 0 := h0 ▸ hsStar_mem.2; linarith [hf0_pos]
  have hfsStar_eq : f sStar = 0 := by
    refine le_antisymm hsStar_mem.2 (by_contra fun hlt ↦ ?_); push Not at hlt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      (Metric.continuous_iff.1 hf_cont) sStar (-(f sStar)) (by linarith)
    let t := max 0 (sStar - min (δ / 2) (sStar / 2))
    have ht_lt : t < sStar :=
      max_lt hsStar_pos (sub_lt_self sStar (lt_min (half_pos hδ_pos) (half_pos hsStar_pos)))
    have ht_dist : dist t sStar < δ := by
      have : sStar - min (δ / 2) (sStar / 2) ≤ t := le_max_right _ _
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 ht_lt), neg_sub]; linarith [min_le_left (δ / 2)
        (sStar / 2)]
    have hdt := hδ_ball t ht_dist; rw [Real.dist_eq] at hdt; linarith [csInf_le hK_bdd
      ⟨⟨le_max_left _ _, ht_lt.le.trans hsStar_mem.1.2⟩,
        show f t ≤ 0 by linarith [(abs_lt.1 hdt).2]⟩]
  let STilde : Matrix (Fin n) (Fin n) ℝ := M sStar
  have hSTilde_psd : STilde.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [STilde, M, Matrix.conjTranspose_apply, D, J, Matrix.one_apply, eq_comm,
      hS.isSymm.apply i j]) fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp
      · have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ :=
          norm_pos_iff.2 fun h0 ↦ hx (WithLp.toLp_injective 2 h0)
        let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨‖WithLp.toLp 2 x‖⁻¹ •
          WithLp.toLp 2 x, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hnorm_pos.ne'])⟩
        conv_rhs => rw [show x =
            ‖WithLp.toLp 2 x‖ • y.val.ofLp by simp [y, smul_smul, hnorm_pos.ne']]
        rw [star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; exact mul_nonneg (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (hfsStar_eq ▸ hf_le sStar y))
  have hSTilde_diag : ∀ i, STilde i i = 1 := fun i ↦ by simp [STilde, M, D, J, hS.diag_eq_one i]
  have hSTilde_det : STilde.det = 0 := by
    obtain ⟨yStar, hyStar⟩ := hf_att sStar; rw [hfsStar_eq] at hyStar; by_contra hdet0
    have hy_ne : yStar.val.ofLp ≠ 0 := fun h0 ↦ by
      have h1 := norm_eq_of_mem_sphere yStar; rw [EuclideanSpace.norm_eq, h0] at h1; norm_num at h1
    have hpos := (posDef_of_posSemidef_of_det_ne_zero hSTilde_psd hdet0).re_dotProduct_pos hy_ne
    simp only [RCLike.re_to_real, star_trivial] at hpos
    have h0 : yStar.val.ofLp ⬝ᵥ (STilde *ᵥ yStar.val.ofLp) = 0 := hyStar; linarith
  refine ⟨STilde, (isCorrelationMatrix_iff _).2 ⟨hSTilde_psd, hSTilde_diag⟩, hSTilde_det,
    fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hSTilde_diag i, hS.diag_eq_one i]
  · simp only [STilde, M, Matrix.sub_apply, Matrix.smul_apply, D, J, Matrix.of_apply,
      Matrix.one_apply_ne hij, sub_zero, smul_eq_mul, mul_one]; linarith [hsStar_pos]

/-- Every singular correlation matrix `S` of order `2 ≤ n` factors as `V * Vᵀ` for an `n`-tuple
`v : Fin n → sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1`. -/
theorem exists_simplexRowMatrix_eq_of_isCorrelationMatrix_det_eq_zero {n : ℕ} (_hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) (hdet : S.det = 0) :
    ∃ v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
      simplexRowMatrix v * (simplexRowMatrix v)ᵀ = S := by
  let hH := hS.posSemidef.isHermitian
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.1 (by
    have hdet' := hH.det_eq_prod_eigenvalues; simpa [hdet] using hdet'.symm)
  have hcard_ne : Fintype.card {k : Fin n // k ≠ i₀} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let e : Fin (n - 1) ≃ {k : Fin n // k ≠ i₀} := (Fintype.equivFinOfCardEq hcard_ne).symm
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hS_entry (i j : Fin n) : S i j = ∑ k : Fin n, U i k * hH.eigenvalues k * U j k := by
    have hspec := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [congrFun (congrFun hspec i) j]; simp only [U, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_ite, Finset.sum_ite_eq']
  let x : Fin n → EuclideanSpace ℝ (Fin (n - 1)) := fun i ↦
    WithLp.toLp 2 fun m ↦ Real.sqrt (hH.eigenvalues (e m).val) * U i (e m).val
  have hx_inner (i j : Fin n) : ⟪x i, x j⟫ = S i j := by
    rw [hS_entry i j, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, mul_zero, zero_mul,
      zero_add, (Finset.sum_bij (fun m _ ↦ (e m).val) (fun m _ ↦ Finset.mem_erase.2 ⟨(e m).property,
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun k hk ↦
        ⟨e.symm ⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm]
    simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hS.posSemidef.eigenvalues_nonneg (e m).val)]; ring
  refine ⟨fun i ↦ ⟨x i, mem_sphere_zero_iff_norm.2 <| by
    have hsq : ‖x i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hx_inner i i, hS.diag_eq_one i]
    nlinarith [norm_nonneg (x i)]⟩, ?_⟩
  ext i j; rw [simplexRowMatrix_mul_transpose_apply]; exact hx_inner i j

/-- Polar factorization of the centered multivariate Gaussian orthant probability for `V * Vᵀ`
(`2 ≤ n`). -/
theorem multivariateGaussian_le_eq_lintegral_chiMeasure {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) (x : ℝ) :
    multivariateGaussian 0 (simplexRowMatrix v * (simplexRowMatrix v)ᵀ) {z | ∀ i, z i ≤ x} =
      ∫⁻ r, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1)))
        {u | sphereMaxInner v u ≤ x / r} ∂chiMeasure ((n - 1 : ℕ) : ℝ) 1 := by
  let E := EuclideanSpace ℝ (Fin (n - 1)); let V := simplexRowMatrix v
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e : Metric.sphere (0 : E) 1 := ⟨WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ)),
    mem_sphere_zero_iff_norm.2 <| by rw [EuclideanSpace.norm_eq]; simp [Pi.single_apply]⟩
  have hmap_V : (stdGaussian E).map (fun z ↦ V.toEuclideanLin z + 0) =
      multivariateGaussian 0 (V * Vᵀ) := by
    simpa [Matrix.mul_one] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : E) (Matrix.PosSemidef.one) V 0
  have hA_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} := by
    rw [show {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} =
        ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | z i ≤ x} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre_V : (fun z : E ↦ V.toEuclideanLin z + 0) ⁻¹' {z | ∀ i, z i ≤ x} =
      {z : E | ∀ i, ⟪z, (v i : E)⟫ ≤ x} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
    rw [show (V.toEuclideanLin z + 0) i = ⟪z, (v i : E)⟫ by rw [add_zero, congrFun
      (Matrix.ofLp_toLpLin (p := 2) (q := 2) V z) i, PiLp.inner_apply]; simp [Matrix.mulVec,
      dotProduct, V, RCLike.inner_apply]]
  rw [← hmap_V, Measure.map_apply (by fun_prop) hA_meas, hpre_V]
  let Φ : E → Metric.sphere (0 : E) 1 × ℝ := fun z ↦ (TauCeti.sphereDirection e z, ‖z‖)
  let A : Set (Metric.sphere (0 : E) 1 × ℝ) := {p | p.2 * sphereMaxInner v p.1 ≤ x}
  let B : Set (Metric.sphere (0 : E) 1 × ℝ) := {p | sphereMaxInner v p.1 ≤ x / p.2}
  have hpre_Φ : Φ ⁻¹' A = {z : E | ∀ i, ⟪z, (v i : E)⟫ ≤ x} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Φ]
    have hinner_eq (i : Fin n) :
        ⟪z, (v i : E)⟫ = ‖z‖ * ⟪(TauCeti.sphereDirection e z : E), (v i : E)⟫ := by
      conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e z]
      rw [real_inner_smul_left]
    refine ⟨fun h i ↦ (hinner_eq i).symm ▸ (mul_le_mul_of_nonneg_left ((sphereMaxInner_le_iff v
        (TauCeti.sphereDirection e z) _).1 le_rfl i) (norm_nonneg z)).trans h, fun h ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · have h0 := h ⟨0, by omega⟩
      rw [hinner_eq ⟨0, by omega⟩, ← hz0, zero_mul] at h0; rw [← hz0, zero_mul]; exact h0
    · rw [← le_div_iff₀' hz_pos, sphereMaxInner_le_iff]
      intro i; rw [le_div_iff₀' hz_pos, ← hinner_eq i]; exact h i
  let μR := chiMeasure ((n - 1 : ℕ) : ℝ) 1; let σ := uniformSphereMeasure E
  have : IsProbabilityMeasure μR :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hpol := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  have hA_prod_meas : MeasurableSet A := (isClosed_le (continuous_snd.mul
    ((continuous_sphereMaxInner v).comp continuous_fst)) continuous_const).measurableSet
  rw [show Module.finrank ℝ E = n - 1 by simp [E]] at hpol
  rw [← hpre_Φ, ← Measure.map_apply ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)
    hA_prod_meas, hpol]
  have hnull : (σ.prod μR) (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0 := by
    rw [Measure.prod_prod, show Set.Iic (0 : ℝ) = {a : ℝ | ¬0 < a} from by ext a; simp [not_lt],
      ae_iff.1 (TauCeti.Probability.ae_pos_chiMeasure (s := 1) (by
        exact_mod_cast (by omega : 0 < n - 1))), mul_zero]
  have hAB_ae : A =ᵐ[σ.prod μR] B := by
    rw [ae_eq_set]
    have hsub (p : Metric.sphere (0 : E) 1 × ℝ) (hp : ¬(p.1 ∈ Set.univ ∧ p.2 ≤ 0)) :
        (p ∈ A) ↔ (p ∈ B) := by
      have hp2 : 0 < p.2 := lt_of_not_ge fun hle ↦ hp ⟨Set.mem_univ _, hle⟩
      simp only [A, B, Set.mem_ofPred_eq]; rw [mul_comm, le_div_iff₀ hp2]
    exact ⟨measure_mono_null (fun p hp ↦ by by_contra hnot; exact hp.2 ((hsub p hnot).1 hp.1))
        hnull, measure_mono_null (fun p hp ↦ by by_contra hnot; exact hp.2 ((hsub p hnot).2 hp.1))
        hnull⟩
  have hB_prod_meas : MeasurableSet B := measurableSet_le
    ((continuous_sphereMaxInner v).measurable.comp measurable_fst)
    (measurable_const.div measurable_snd)
  rw [measure_congr hAB_ae, Measure.prod_apply_symm hB_prod_meas]; rfl

/-- For `2 ≤ n` and `x ≤ 0`,
`multivariateGaussian 0 (regularSimplexCorrMatrix n) {z | ∀ i, z i ≤ x} = 0`. -/
theorem multivariateGaussian_regularSimplexCorrMatrix_nonpos {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : x ≤ 0) :
    multivariateGaussian 0 (regularSimplexCorrMatrix n) {z | ∀ i, z i ≤ x} = 0 := by
  let μ := multivariateGaussian 0 (regularSimplexCorrMatrix n)
  have hS_psd := (isCorrelationMatrix_regularSimplexCorrMatrix n).posSemidef
  have hmem (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hsum_mem : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ fun i _ ↦ hmem i
  have hmean : ∫ z : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, z i) ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem i).integrable one_le_two]; simp [μ]
  have hvar : Var[fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i; μ] = 0 := by
    rw [← covariance_self hsum_mem.aemeasurable]
    change cov[fun z ↦ ∑ i, z i, fun z ↦ ∑ j, z j; μ] = 0
    rw [covariance_fun_sum_left (fun i ↦ hmem i) hsum_mem]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ hmem j) (hmem i)]; dsimp only [μ]
    simp_rw [covariance_eval_multivariateGaussian (μ := 0) hS_psd i]
    simpa [Matrix.mulVec, dotProduct] using congrFun (regularSimplexCorrMatrix_mulVec_one hn) i
  rw [variance_eq_sub hsum_mem, hmean, zero_pow two_ne_zero, sub_zero] at hvar
  let i₀ : Fin n := ⟨0, by omega⟩
  have hle_null : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ≤ x} ≤ᵐ[μ] {z | z i₀ = 0} := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _)
      hsum_mem.integrable_sq).1 hvar] with z hsum hz; exact (Finset.sum_eq_zero_iff_of_nonpos fun i
      _ ↦ (hz i).trans hx).1 (sq_eq_zero_iff.1 hsum) i₀ (Finset.mem_univ i₀)
  have hsingle : μ {z | z i₀ = 0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS_psd (i := i₀)
    have hmap := Measure.map_apply (μ := μ) hmp.measurable (measurableSet_singleton (0 : ℝ))
    rw [hmp.map_eq] at hmap; change μ ((fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i₀) ⁻¹' {0}) = 0
    rw [← hmap, show (0 : EuclideanSpace ℝ (Fin n)) i₀ = 0 from rfl, show
      (regularSimplexCorrMatrix n i₀ i₀).toNNReal = 1 by simp]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0)
  exact nonpos_iff_eq_zero.1 ((measure_mono_ae hle_null).trans_eq hsingle)

private lemma measure_sphereMaxInner_gt_mono {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Finite ι] {v w : ι → Metric.sphere (0 : E) 1}
    (hle : ∀ y : ℝ, uniformSphereMeasure E {u | sphereMaxInner w u ≤ y} ≤
      uniformSphereMeasure E {u | sphereMaxInner v u ≤ y}) (y : ℝ) :
    uniformSphereMeasure E {u | y < sphereMaxInner v u} ≤
      uniformSphereMeasure E {u | y < sphereMaxInner w u} := by
  rw [show {u : Metric.sphere (0 : E) 1 | y < sphereMaxInner v u} = {u | sphereMaxInner v u ≤ y}ᶜ by
        ext; simp [not_le],
      show {u : Metric.sphere (0 : E) 1 | y < sphereMaxInner w u} = {u | sphereMaxInner w u ≤ y}ᶜ by
        ext; simp [not_le],
      measure_compl (isClosed_le (continuous_sphereMaxInner v) continuous_const).measurableSet
        (measure_ne_top _ _),
      measure_compl (isClosed_le (continuous_sphereMaxInner w) continuous_const).measurableSet
        (measure_ne_top _ _)]
  exact tsub_le_tsub_left (hle y) (uniformSphereMeasure E Set.univ)

private lemma measure_sphereMaxInner_lt_eq_iSup {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : ι → Metric.sphere (0 : E) 1) (x : ℝ) :
    uniformSphereMeasure E {u | x < sphereMaxInner v u} =
      ⨆ k : ℕ, uniformSphereMeasure E {u | x + 1 / ((k : ℝ) + 1) ≤ sphereMaxInner v u} := by
  let A : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun k ↦ {u | x + 1 / ((k : ℝ) + 1) ≤ sphereMaxInner v u}
  have hEq : {u : Metric.sphere (0 : E) 1 | x < sphereMaxInner v u} = ⋃ k : ℕ, A k := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    refine ⟨fun hu ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hu); exact ⟨k, by linarith⟩
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hMono : Monotone A := fun j k hjk u hu ↦ by
    dsimp [A] at hu ⊢; have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by gcongr
    linarith
  rw [hEq, hMono.measure_iUnion]

private lemma measure_sphereMaxInner_le_eq_iInf {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Finite ι] (v : ι → Metric.sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E {u | t ≤ sphereMaxInner v u} =
      ⨅ k : ℕ, uniformSphereMeasure E {u | t - 1 / ((k : ℝ) + 1) < sphereMaxInner v u} := by
  let A : ℕ → Set (Metric.sphere (0 : E) 1) :=
    fun k ↦ {u | t - 1 / ((k : ℝ) + 1) < sphereMaxInner v u}
  have hEq : {u : Metric.sphere (0 : E) 1 | t ≤ sphereMaxInner v u} = ⋂ k : ℕ, A k := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, A]
    refine ⟨fun hu k ↦ ?_, fun hu ↦ ?_⟩
    · have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · by_contra hlt; push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [hu k]
  have hAnti : Antitone A := fun j k hjk u hu ↦ by
    dsimp [A] at hu ⊢; have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by gcongr
    linarith
  rw [hEq, hAnti.measure_iInter (fun k ↦
    (isOpen_lt continuous_const (continuous_sphereMaxInner v)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]

/-- Equivalence of `SphericalCapCoveringConjecture n` and `SimplexSphericalOrderConjecture n`. -/
theorem sphericalCapCoveringConjecture_iff_simplexSphericalOrderConjecture (n : ℕ) :
    SphericalCapCoveringConjecture n ↔ SimplexSphericalOrderConjecture n := by
  constructor
  · intro hSCC hn v vStar hvStar x; let E := EuclideanSpace ℝ (Fin (n - 1))
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
    let σ := uniformSphereMeasure E; have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hsuper : ∀ t : ℝ, σ {u | t ≤ sphereMaxInner v u} ≤ σ {u | t ≤ sphereMaxInner vStar u} :=
      fun t ↦ by
        rcases lt_or_ge t (-1) with ht1 | ht1
        · have hv : {u : Metric.sphere (0 : E) 1 | t ≤ sphereMaxInner v u} = Set.univ :=
            Set.eq_univ_iff_forall.2 fun u ↦ ht1.le.trans (neg_one_le_sphereMaxInner v u)
          have hs : {u : Metric.sphere (0 : E) 1 | t ≤ sphereMaxInner vStar u} = Set.univ :=
            Set.eq_univ_iff_forall.2 fun u ↦ ht1.le.trans (neg_one_le_sphereMaxInner vStar u)
          rw [hv, hs]
        · rcases le_or_gt t 1 with ht2 | ht2
          · change σ (sphereMaxInner v ⁻¹' Set.Ici t) ≤ σ (sphereMaxInner vStar ⁻¹' Set.Ici t)
            rw [preimage_sphereMaxInner_Ici v t, preimage_sphereMaxInner_Ici vStar t]
            exact hSCC hn v vStar hvStar t ⟨ht1, ht2⟩
          · have hv : {u : Metric.sphere (0 : E) 1 | t ≤ sphereMaxInner v u} = ∅ :=
              Set.eq_empty_iff_forall_notMem.2 fun u hu ↦
                not_le_of_gt ((sphereMaxInner_le_one v u).trans_lt ht2) hu
            rw [hv, measure_empty]; exact zero_le
    have hgt : σ {u | x < sphereMaxInner v u} ≤ σ {u | x < sphereMaxInner vStar u} := by
      rw [measure_sphereMaxInner_lt_eq_iSup v x, measure_sphereMaxInner_lt_eq_iSup vStar x]
      exact iSup_mono fun k ↦ hsuper (x + 1 / ((k : ℝ) + 1))
    rw [show {u : Metric.sphere (0 : E) 1 | sphereMaxInner v u ≤ x} =
          {u | x < sphereMaxInner v u}ᶜ by ext u; simp [not_lt],
        show {u : Metric.sphere (0 : E) 1 | sphereMaxInner vStar u ≤ x} =
          {u | x < sphereMaxInner vStar u}ᶜ by ext u; simp [not_lt],
        measure_compl (isOpen_lt continuous_const (continuous_sphereMaxInner v)).measurableSet
          (measure_ne_top _ _),
        measure_compl (isOpen_lt continuous_const (continuous_sphereMaxInner vStar)).measurableSet
          (measure_ne_top _ _)]
    exact tsub_le_tsub_left hgt (σ Set.univ)
  · intro hSSO hn v vStar hvStar t _; let E := EuclideanSpace ℝ (Fin (n - 1))
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
    have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [show (⋃ i : Fin n, Metric.closedSphericalCap (v i : E) t) = {u | t ≤ sphereMaxInner v u}
          by rw [← preimage_sphereMaxInner_Ici v t]; rfl,
        show (⋃ i : Fin n, Metric.closedSphericalCap (vStar i : E) t) =
          {u | t ≤ sphereMaxInner vStar u} by rw [← preimage_sphereMaxInner_Ici vStar t]; rfl,
        measure_sphereMaxInner_le_eq_iInf v t, measure_sphereMaxInner_le_eq_iInf vStar t]
    exact iInf_mono fun k ↦ measure_sphereMaxInner_gt_mono (hSSO hn v vStar hvStar) _

private lemma forall_measure_sphereMaxInner_eq_iff_isRegularSphericalSimplex {n : ℕ} (hn : 2 ≤ n)
    (v vStar : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
    (hvStar : IsRegularSphericalSimplex (fun i ↦ (vStar i : EuclideanSpace ℝ (Fin (n - 1))))) :
    (∀ x : ℝ, uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner v u ≤ x} =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n - 1))) {u | sphereMaxInner vStar u ≤ x}) ↔
      IsRegularSphericalSimplex (fun i ↦ (v i : EuclideanSpace ℝ (Fin (n - 1)))) := by
  let E := EuclideanSpace ℝ (Fin (n - 1)); let σ := uniformSphereMeasure E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  constructor
  · intro heq
    have hm0 : (0 : ℝ) < n := by positivity [show 0 < n by omega]
    have hm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have hlow_vStar : ∀ u : Metric.sphere (0 : E) 1, 1 / ((n : ℝ) - 1) ≤ sphereMaxInner vStar u :=
      fun u ↦ by simpa using hvStar.inv_sub_one_le_sphereMaxInner (by simpa using hn) (by simp) u
    have hlow_v : ∀ u : Metric.sphere (0 : E) 1, 1 / ((n : ℝ) - 1) ≤ sphereMaxInner v u := by
      intro u; by_contra hlt; push Not at hlt; let x := (sphereMaxInner v u + 1 / ((n : ℝ) - 1)) / 2
      have h_empty : {w : Metric.sphere (0 : E) 1 | sphereMaxInner vStar w ≤ x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun w hw ↦
          not_le_of_gt (lt_of_lt_of_le (by dsimp [x]; linarith) (hlow_vStar w)) hw
      have hv0 : σ {w : Metric.sphere (0 : E) 1 | sphereMaxInner v w ≤ x} = 0 := by
        rw [heq x, h_empty, measure_empty]
      exact ((Measure.mem_support_iff_forall u).1 (by simp [σ]) _ ((isOpen_lt
        (continuous_sphereMaxInner v) continuous_const).mem_nhds (by dsimp [x]; linarith))).ne'
        (nonpos_iff_eq_zero.1 ((measure_mono (Set.ofPred_subset_ofPred.2
          fun _ ↦ le_of_lt)).trans_eq hv0))
    let S_pts : Finset E := Finset.univ.image (fun i : Fin n ↦ (v i : E))
    have h0_mem : (0 : E) ∈ convexHull ℝ (S_pts : Set E) := by
      by_contra h0_not; obtain ⟨f, a, hf0, hfa⟩ := geometric_hahn_banach_point_closed
        (convex_convexHull ℝ _) (S_pts.finite_toSet.isCompact_convexHull ℝ).isClosed h0_not
      let y : E := (InnerProductSpace.toDual ℝ E).symm f
      have hy_pos (i : Fin n) : 0 < ⟪y, (v i : E)⟫ := by
        have hyi : ⟪y, (v i : E)⟫ = f (v i : E) := InnerProductSpace.toDual_symm_apply
        linarith [show (0 : ℝ) < a by simpa using hf0, hfa (v i : E) (subset_convexHull ℝ _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))]
      have hy_ne : y ≠ 0 := fun h ↦ by
        have hi0 := hy_pos ⟨0, by omega⟩; rw [h, inner_zero_left] at hi0; exact lt_irrefl 0 hi0
      let u0 : Metric.sphere (0 : E) 1 := ⟨(-‖y‖⁻¹) • y, mem_sphere_zero_iff_norm.2
        (by simp [norm_smul, norm_ne_zero_iff.2 hy_ne])⟩
      have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hmax_neg : sphereMaxInner v u0 < 0 := (sphereMaxInner_lt_iff v u0 0).2 fun i ↦ by
        rw [show (u0 : E) = (-‖y‖⁻¹) • y from rfl, real_inner_smul_left]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (inv_pos.2 (norm_pos_iff.2 hy_ne))) (hy_pos i)
      linarith [lt_of_lt_of_le (one_div_pos.2 hm1) (hlow_v u0)]
    obtain ⟨w, hw_nn, hw_sum, hw_zero⟩ := Finset.mem_convexHull'.1 h0_mem
    let mult : E → ℕ := fun y ↦ (Finset.univ.filter fun i : Fin n ↦ (v i : E) = y).card
    let α : Fin n → ℝ := fun i ↦ w (v i : E) / (mult (v i : E) : ℝ)
    have hα_nn (i : Fin n) : 0 ≤ α i :=
      div_nonneg (hw_nn _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (Nat.cast_nonneg _)
    have hmult_pos (y : E) (hy : y ∈ S_pts) : 0 < (mult y : ℝ) := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hy
      exact_mod_cast Finset.Nonempty.card_pos ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    have hα_sum : ∑ i : Fin n, α i = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := S_pts) (fun i _ ↦ Finset.mem_image_of_mem _
          (Finset.mem_univ i)) α]
      refine (Finset.sum_congr rfl fun y hy ↦ ?_).trans hw_sum
      have hc : ∀ i ∈ Finset.univ.filter (fun j : Fin n ↦ (v j : E) = y),
          α i = w y / (mult y : ℝ) := fun i hi ↦ by dsimp [α]; rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (hmult_pos y hy).ne']
    have hα_zero : ∑ i : Fin n, α i • (v i : E) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := S_pts) (fun i _ ↦ Finset.mem_image_of_mem _
          (Finset.mem_univ i)) (fun i ↦ α i • (v i : E))]
      refine (Finset.sum_congr rfl fun y hy ↦ ?_).trans hw_zero
      have hc : ∀ i ∈ Finset.univ.filter (fun j : Fin n ↦ (v j : E) = y),
          α i • (v i : E) = (w y / (mult y : ℝ)) • y := fun i hi ↦ by
        dsimp [α]; rw [(Finset.mem_filter.1 hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        show (mult y : ℝ) * (w y / (mult y : ℝ)) = w y from mul_div_cancel₀ _ (hmult_pos y hy).ne']
    have hNontriv_Fin : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have hhyper : ∀ k : Fin n, ∃ (u : Metric.sphere (0 : E) 1) (c : ℝ), ⟪(u : E), (v k : E)⟫ ≤ 0 ∧
        (∀ j, j ≠ k → ⟪(u : E), (v j : E)⟫ = c) ∧ 1 / ((n : ℝ) - 1) ≤ c := fun k ↦ by
      obtain ⟨j₀, hj₀⟩ := exists_ne k; let S_k : Finset (Fin n) := (Finset.univ.erase k).erase j₀
      let M_k : Submodule ℝ E :=
        Submodule.span ℝ ((S_k.image fun j ↦ (v j : E) - (v j₀ : E)) : Set E)
      have hfin_Mk : Module.finrank ℝ M_k ≤ n - 2 := by
        refine (finrank_span_le_card (R := ℝ) _).trans ?_
        rw [Finset.toFinset_coe]; refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hj₀, Finset.mem_univ j₀⟩),
          Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
      have horth_pos : 0 < Module.finrank ℝ (M_kᗮ) := by
        have := Submodule.finrank_add_finrank_orthogonal M_k
        have : Module.finrank ℝ E = n - 1 := by simp [E]
        omega
      obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show M_kᗮ ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at horth_pos; omega)
      let u0_vec : E := ‖w0‖⁻¹ • w0
      have hu0_norm : ‖u0_vec‖ = 1 := by simp [u0_vec, norm_smul, hw0_ne]
      have hu0_eq : ∀ j, j ≠ k → ⟪u0_vec, (v j : E)⟫ = ⟪u0_vec, (v j₀ : E)⟫ := fun j hj ↦ by
        by_cases hjj0 : j = j₀
        · subst hjj0; rfl
        · have horth := (M_k.mem_orthogonal u0_vec).1 (Submodule.smul_mem _ _ hw0_mem) _
            (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _
              (Finset.mem_erase.2 ⟨hjj0, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩))))
          rw [real_inner_comm, inner_sub_right] at horth; exact sub_eq_zero.1 horth
      let u_k : Metric.sphere (0 : E) 1 :=
        if ⟪u0_vec, (v k : E)⟫ ≤ 0 then ⟨u0_vec, mem_sphere_zero_iff_norm.2 hu0_norm⟩
        else ⟨-u0_vec, mem_sphere_zero_iff_norm.2 (by simp [hu0_norm])⟩
      have huk_le : ⟪(u_k : E), (v k : E)⟫ ≤ 0 := by
        dsimp only [u_k]; split_ifs with hk0; exacts [hk0, by rw [inner_neg_left]; linarith]
      let c_k : ℝ := ⟪(u_k : E), (v j₀ : E)⟫
      have huk_eq : ∀ j, j ≠ k → ⟪(u_k : E), (v j : E)⟫ = c_k := fun j hj ↦ by
        dsimp only [u_k, c_k]; split_ifs; exacts [hu0_eq j hj, by simp [hu0_eq j hj]]
      refine ⟨u_k, c_k, huk_le, huk_eq, ?_⟩; have hNE : Nonempty (Fin n) := ⟨k⟩
      obtain ⟨j, hj⟩ := (le_sphereMaxInner_iff v u_k _).1 (hlow_v u_k)
      by_cases hjk : j = k
      · subst hjk; linarith [one_div_pos.2 hm1]
      · rwa [huk_eq j hjk] at hj
    have hinner_ge (u : Metric.sphere (0 : E) 1) (k : Fin n) : -1 ≤ ⟪(u : E), (v k : E)⟫ := by
      have hcs := abs_real_inner_le_norm (u : E) (v k : E); rw [norm_eq_of_mem_sphere u,
        norm_eq_of_mem_sphere (v k), mul_one] at hcs; exact (abs_le.1 hcs).1
    have h0_eq (u_k : Metric.sphere (0 : E) 1) (c_k : ℝ) (k : Fin n)
        (huk_eq : ∀ j, j ≠ k → ⟪(u_k : E), (v j : E)⟫ = c_k) :
        0 = α k * ⟪(u_k : E), (v k : E)⟫ + (1 - α k) * c_k := by
      have hinner0 : ⟪(u_k : E), ∑ i : Fin n, α i • (v i : E)⟫ = 0 := by
        rw [hα_zero, inner_zero_right]
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), real_inner_smul_right,
        Finset.sum_congr rfl fun j hj ↦ by
          rw [real_inner_smul_right, huk_eq j (Finset.ne_of_mem_erase hj)], ← Finset.sum_mul,
        eq_sub_of_add_eq' ((Finset.add_sum_erase _ _ (Finset.mem_univ k)).trans hα_sum)] at hinner0
      exact hinner0.symm
    have hα_ge : ∀ k : Fin n, 1 / (n : ℝ) ≤ α k := fun k ↦ by
      obtain ⟨u_k, c_k, _, huk_eq, hc_ge⟩ := hhyper k; have h0 := h0_eq u_k c_k k huk_eq
      have hα_le1 : α k ≤ 1 := by
        linarith [Finset.single_le_sum (fun i _ ↦ hα_nn i) (Finset.mem_univ k), hα_sum]
      have h1 : (1 - (n : ℝ) * α k) / ((n : ℝ) - 1) ≤ 0 := by
        calc (1 - (n : ℝ) * α k) / ((n : ℝ) - 1)
            = α k * (-1) + (1 - α k) * (1 / ((n : ℝ) - 1)) := by field_simp [hm1.ne']; ring
          _ ≤ α k * ⟪(u_k : E), (v k : E)⟫ + (1 - α k) * c_k := add_le_add
              (mul_le_mul_of_nonneg_left (hinner_ge u_k k) (hα_nn k))
              (mul_le_mul_of_nonneg_left hc_ge (sub_nonneg.2 hα_le1))
          _ = 0 := h0.symm
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 hm1.le
      rw [div_mul_cancel₀ _ hm1.ne'] at h2; rw [div_le_iff₀ hm0]; linarith
    have hα_eq : ∀ k : Fin n, α k = 1 / (n : ℝ) := fun k ↦ by
      have hsum_diff : ∑ i : Fin n, (α i - 1 / (n : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hα_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one_div, div_self hm0.ne', sub_self]
      exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.2 (hα_ge i)).1 hsum_diff k (Finset.mem_univ k))
    rw [InnerProductGeometry.isRegularSphericalSimplex_iff]
    refine ⟨fun i ↦ norm_eq_of_mem_sphere (v i), fun k j hkj ↦ ?_⟩
    obtain ⟨u_k, c_k, _, huk_eq, hc_ge⟩ := hhyper k
    have h0 := h0_eq u_k c_k k huk_eq; rw [hα_eq k] at h0
    have h1_sub_pos : 0 < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hm0]; exact_mod_cast (by omega : 1 < n)
    have h1_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 hm0
    have h_alg : (1 / (n : ℝ)) * (-1) + (1 - 1 / (n : ℝ)) * (1 / ((n : ℝ) - 1)) = 0 := by
      field_simp [hm0.ne', hm1.ne']; ring
    have hc_eq : c_k = 1 / ((n : ℝ) - 1) :=
      le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left (hinner_ge u_k k) h1_pos.le]) hc_ge
    have huk_vk_eq : ⟪(u_k : E), (v k : E)⟫ = -1 := by rw [hc_eq] at h0; nlinarith
    have huk_eq_neg : (u_k : E) = -(v k : E) := eq_neg_of_add_eq_zero_left (norm_eq_zero.1
      (sq_eq_zero_iff.1 (by rw [norm_add_sq_real, norm_eq_of_mem_sphere u_k,
        norm_eq_of_mem_sphere (v k), huk_vk_eq]; ring)))
    have hj_eq := huk_eq j hkj.symm
    rw [huk_eq_neg, hc_eq, inner_neg_left] at hj_eq; rw [Fintype.card_fin, neg_div]; linarith
  · intro hv x
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Set.Iic x))
      (map_sphereMaxInner_eq_of_isRegularSphericalSimplex hv hvStar)
    rwa [Measure.map_apply (measurable_sphereMaxInner v) measurableSet_Iic,
      Measure.map_apply (measurable_sphereMaxInner vStar) measurableSet_Iic] at hmap

/-- Unconditional equivalence of `SimplexSphericalOrderConjecture n` and its rigidity form
`SimplexSphericalOrderRigidityConjecture n` for all `n : ℕ`. -/
theorem simplexSphericalOrderConjecture_iff_rigidity (n : ℕ) :
    SimplexSphericalOrderConjecture n ↔ SimplexSphericalOrderRigidityConjecture n := ⟨fun h hn v
      vStar hvStar ↦ ⟨h hn v vStar hvStar,
        forall_measure_sphereMaxInner_eq_iff_isRegularSphericalSimplex hn v vStar hvStar⟩,
    fun h hn v vStar hvStar ↦ (h hn v vStar hvStar).1⟩

/-- Monotone layer-cake comparison for expectations of continuous nondecreasing functions of
`sphereMaxInner`. -/
theorem integral_sphereMaxInner_mono_of_cdf_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Finite ι]
    {v w : ι → Metric.sphere (0 : E) 1}
    (hcdf : ∀ x : ℝ, uniformSphereMeasure E {u | sphereMaxInner w u ≤ x} ≤
      uniformSphereMeasure E {u | sphereMaxInner v u ≤ x})
    {φ : ℝ → ℝ} (hmono : Monotone φ) (hcont : Continuous φ) :
    ∫ u : Metric.sphere (0 : E) 1, φ (sphereMaxInner v u) ∂uniformSphereMeasure E ≤
      ∫ u : Metric.sphere (0 : E) 1, φ (sphereMaxInner w u) ∂uniformSphereMeasure E := by
  let σ := uniformSphereMeasure E; let ψ : ℝ → ℝ := fun y ↦ φ y - φ (-1)
  have hψ_mono : Monotone ψ := fun _ _ hab ↦ sub_le_sub_right (hmono hab) _
  have hψ_cont : Continuous ψ := hcont.sub continuous_const
  have hψ_nn (z : ι → Metric.sphere (0 : E) 1) (u : Metric.sphere (0 : E) 1) :
      0 ≤ ψ (sphereMaxInner z u) := sub_nonneg.2 (hmono (neg_one_le_sphereMaxInner z u))
  have hψ_le (z : ι → Metric.sphere (0 : E) 1) (u : Metric.sphere (0 : E) 1) :
      ψ (sphereMaxInner z u) ≤ ψ 1 := hψ_mono (sphereMaxInner_le_one z u)
  have hφ_eq (z : ι → Metric.sphere (0 : E) 1) :
      ∫ u, φ (sphereMaxInner z u) ∂σ = φ (-1) + ∫ u, ψ (sphereMaxInner z u) ∂σ := by
    have hint : Integrable (fun u ↦ ψ (sphereMaxInner z u)) σ := Integrable.of_bound
      (hψ_cont.comp (continuous_sphereMaxInner z)).aestronglyMeasurable (ψ 1)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn z u)]; exact hψ_le z u)
    rw [show (fun u ↦ φ (sphereMaxInner z u)) = fun u ↦ φ (-1) + ψ (sphereMaxInner z u) from
        funext fun u ↦ by simp [ψ],
      integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  rw [hφ_eq v, hφ_eq w]; refine add_le_add_right ?_ _
  have h_layer (z : ι → Metric.sphere (0 : E) 1) :
      ∫⁻ u, ENNReal.ofReal (ψ (sphereMaxInner z u)) ∂σ =
        ∫⁻ s in Set.Ioi (0 : ℝ), σ {u | s < ψ (sphereMaxInner z u)} ∂volume := by
    let F : Metric.sphere (0 : E) 1 → ℝ → ℝ≥0∞ :=
      fun u s ↦ (Set.Iio (ψ (sphereMaxInner z u))).indicator (fun _ ↦ 1) s
    have hF_meas : Measurable (Function.uncurry F) := measurable_const.indicator
      (isOpen_lt continuous_snd ((hψ_cont.comp (continuous_sphereMaxInner z)).comp
        continuous_fst)).measurableSet
    simp_rw [show ∀ u : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (ψ (sphereMaxInner z u)) = ∫⁻ s in Set.Ioi (0 : ℝ), F u s ∂volume from
      fun u ↦ by simp only [F]; rw [lintegral_indicator measurableSet_Iio, setLIntegral_one,
        Measure.restrict_apply' measurableSet_Ioi, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]]
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hm : MeasurableSet {u : Metric.sphere (0 : E) 1 | s < ψ (sphereMaxInner z u)} :=
      (isOpen_lt continuous_const (hψ_cont.comp (continuous_sphereMaxInner z))).measurableSet
    rw [show (fun u ↦ F u s) = {u : Metric.sphere (0 : E) 1 | s < ψ (sphereMaxInner z u)}.indicator
        (fun _ ↦ 1) from funext fun u ↦ by simp [F, Set.indicator_apply],
      lintegral_indicator hm, setLIntegral_one]
  have h_lin : ∫⁻ u, ENNReal.ofReal (ψ (sphereMaxInner v u)) ∂σ ≤
      ∫⁻ u, ENNReal.ofReal (ψ (sphereMaxInner w u)) ∂σ := by
    rw [h_layer v, h_layer w]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)
    have hs_pos : 0 < s := Set.mem_Ioi.1 hs
    let T : Set ℝ := {y : ℝ | s < ψ y}
    rcases T.eq_empty_or_nonempty with hT_empty | hT_ne
    · have hv_empty : {u : Metric.sphere (0 : E) 1 | s < ψ (sphereMaxInner v u)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ by
          have : sphereMaxInner v u ∈ T := hu; rwa [hT_empty] at this
      rw [hv_empty, measure_empty]; exact zero_le
    · have hT_bdd : BddBelow T := ⟨-1, fun y hy ↦ by
        by_contra hlt; push Not at hlt; have h0 : ψ (-1) = 0 := by simp [ψ]
        have hy' : s < ψ y := hy; linarith [hψ_mono hlt.le]⟩
      let a : ℝ := sInf T
      have hT_eq : T = Set.Ioi a := by
        ext y; simp only [Set.mem_Ioi]
        refine ⟨fun hy ↦ lt_of_le_of_ne (csInf_le hT_bdd hy) fun heq ↦ ?_, fun hy ↦ ?_⟩
        · obtain ⟨ε, hε, hball⟩ :=
            Metric.isOpen_iff.1 (isOpen_lt continuous_const hψ_cont) a (heq ▸ hy)
          have hsub : a - ε / 2 ∈ T := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
          linarith [csInf_le hT_bdd hsub]
        · obtain ⟨z, hzT, hzy⟩ := exists_lt_of_csInf_lt hT_ne hy; exact lt_of_lt_of_le hzT
            (hψ_mono hzy.le)
      have hv_eq : {u : Metric.sphere (0 : E) 1 | s < ψ (sphereMaxInner v u)} =
          {u | a < sphereMaxInner v u} := by
        ext u; change sphereMaxInner v u ∈ T ↔ _; rw [hT_eq, Set.mem_Ioi]; rfl
      have hw_eq : {u : Metric.sphere (0 : E) 1 | s < ψ (sphereMaxInner w u)} =
          {u | a < sphereMaxInner w u} := by
        ext u; change sphereMaxInner w u ∈ T ↔ _; rw [hT_eq, Set.mem_Ioi]; rfl
      rw [hv_eq, hw_eq]; exact measure_sphereMaxInner_gt_mono hcdf a
  have hw_top : ∫⁻ u, ENNReal.ofReal (ψ (sphereMaxInner w u)) ∂σ ≠ ⊤ := ne_top_of_le_ne_top
    (by simp) (lintegral_mono (μ := σ) fun u ↦ ENNReal.ofReal_le_ofReal (hψ_le w u))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hψ_nn v))
      (hψ_cont.comp (continuous_sphereMaxInner v)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hψ_nn w))
      (hψ_cont.comp (continuous_sphereMaxInner w)).aestronglyMeasurable]
  exact ENNReal.toReal_mono hw_top h_lin

/-- `SimplexSphericalOrderConjecture n` implies `OneSidedGaussianMaxConjecture n`. -/
theorem SimplexSphericalOrderConjecture.oneSidedGaussianMax {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : OneSidedGaussianMaxConjecture n := by
  intro hn S hS x; rcases le_or_gt x 0 with hx | _
  · rw [multivariateGaussian_regularSimplexCorrMatrix_nonpos hn hx]; exact zero_le
  · obtain ⟨STilde, hSTilde, hdet, hle⟩ := exists_singular_correlationMatrix_le hn hS
    have hslepian := multivariateGaussian_le_of_entrywise_le 0 hSTilde.posSemidef hS.posSemidef
      (fun i ↦ by rw [hSTilde.diag_eq_one i, hS.diag_eq_one i]) hle (fun _ ↦ x)
    obtain ⟨v, hv⟩ := exists_simplexRowMatrix_eq_of_isCorrelationMatrix_det_eq_zero hn hSTilde hdet
    obtain ⟨vStar, hvStar⟩ := exists_regularSphericalSimplex_sphere hn
    have hps := multivariateGaussian_le_eq_lintegral_chiMeasure hn vStar x
    have hpv := multivariateGaussian_le_eq_lintegral_chiMeasure hn v x
    rw [(isRegularSphericalSimplex_iff_simplexRowMatrix hn vStar).1 hvStar] at hps; rw [hv] at hpv
    refine le_trans ?_ hslepian; rw [hps, hpv]; exact lintegral_mono fun r ↦
      hSSO hn v vStar hvStar (x / r)

/-- `SimplexSphericalOrderConjecture n` implies `SimplexMeanWidthConjecture n`. -/
theorem SimplexSphericalOrderConjecture.simplexMeanWidth {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : SimplexMeanWidthConjecture n := by
  intro hn v vStar hvStar; let E := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; exact integral_sphereMaxInner_mono_of_cdf_le
    (E := E) (v := v) (w := vStar) (hSSO hn v vStar hvStar) monotone_id continuous_id

/-- `SimplexSphericalOrderConjecture n` implies `WeakSimplexConjecture n`. -/
theorem SimplexSphericalOrderConjecture.weakSimplex {n : ℕ}
    (hSSO : SimplexSphericalOrderConjecture n) : WeakSimplexConjecture n := by
  intro hn v vStar hvStar lam hlam; let E := EuclideanSpace ℝ (Fin (n - 1))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hNE : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let μR := chiMeasure ((n - 1 : ℕ) : ℝ) 1; let σ := uniformSphereMeasure E
  have : IsProbabilityMeasure μR :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hR_ae : ∀ᵐ r ∂μR, 0 < r := TauCeti.Probability.ae_pos_chiMeasure (s := 1)
    (by exact_mod_cast (by omega : 0 < n - 1))
  have hint_exp (w : Fin n → Metric.sphere (0 : E) 1) : Integrable (fun p :
      ℝ × Metric.sphere (0 : E) 1 ↦ Real.exp (lam * p.1 * sphereMaxInner w p.2)) (μR.prod σ) := by
    have hdom_prod : Integrable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦ Real.exp (lam * p.1))
        (μR.prod σ) := (TauCeti.Probability.integrable_exp_mul_id_chiMeasure _ _ _).comp_fst σ
    have hae : ∀ᵐ p : ℝ × Metric.sphere (0 : E) 1 ∂(μR.prod σ), 0 < p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
      filter_upwards [hR_ae] with r hr; exact ae_of_all _ fun _ ↦ hr
    refine hdom_prod.mono' (((continuous_const.mul continuous_fst).mul
      ((continuous_sphereMaxInner w).comp continuous_snd)).rexp).aestronglyMeasurable ?_
    filter_upwards [hae] with p hp; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_exp]; exact mul_le_of_le_one_right (mul_pos hlam hp).le
        (sphereMaxInner_le_one w p.2)
  have hint_v := hint_exp v; have hint_s := hint_exp vStar
  rw [integral_prod _ hint_v, integral_prod _ hint_s]
  refine integral_mono_ae hint_v.integral_prod_left hint_s.integral_prod_left ?_
  filter_upwards [hR_ae] with r hr; exact integral_sphereMaxInner_mono_of_cdf_le (E := E) (v := v)
    (w := vStar) (hSSO hn v vStar hvStar) (fun _ _ hy ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hy (mul_pos hlam hr).le))
    ((continuous_const.mul continuous_id).rexp)

end StructureAndImplications

end ProbabilityTheory

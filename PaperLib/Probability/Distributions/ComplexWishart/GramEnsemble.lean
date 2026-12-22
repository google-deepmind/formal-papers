module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Non-Central Wishart Gram Ensembles

Distributional theory of complex non-central and central Wishart Gram ensembles
$W = Y Y^*$ where the columns of $Y \in \mathbb{C}^{m \times N}$ are independent proper complex
Gaussian vectors with common Hermitian positive-semidefinite covariance $\Sigma \in \mathbb{C}^{m
\times m}$ and column means $M_{\cdot, k} \in \mathbb{C}^m$.

For arbitrary finite row and sample index types $m$ and $N$, this module assembles column vectors
into $m \times N$ matrices (`colsToMatrix`), constructs the matrix Gaussian law
`complexGaussianMatrixMeasure`, defines the Gram map `complexWishartGram`, pushes forward to the
non-central and central Wishart Gram laws `complexWishartGramMeasure` and
`centralComplexWishartGramMeasure`, and establishes congruence, whitening to standard scale `1` via
`(CFC.sqrt Σ)⁻¹`, entrywise integrability and first moments, and the trace identity for rank-one
non-centrality matrices `rankOneMeanMatrix`. All theorems are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.colsToMatrix`, `ProbabilityTheory.complexGaussianMatrixMeasure`,
  `ProbabilityTheory.complexWishartGram`, `ProbabilityTheory.complexWishartGramMeasure`,
  `ProbabilityTheory.centralComplexWishartGramMeasure`, `ProbabilityTheory.rankOneMeanMatrix`:
  column assembly, Gaussian matrix law, Wishart Gram map, non-central/central Gram measures, and
  rank-one mean matrix, with `_def` and `@[simp]` `_apply` APIs.
- `ProbabilityTheory.isHermitian_complexWishartGram`,
  `ProbabilityTheory.posSemidef_complexWishartGram`,
  `ProbabilityTheory.complexWishartGram_mul_left`,
  `ProbabilityTheory.complexWishartGram_zero_cols`: Hermitian and positive-semidefinite cone
  properties, left-multiplication equivariance, and empty-sample degeneration.
- `ProbabilityTheory.isProbabilityMeasure_complexGaussianMatrixMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_complexWishartGramMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_centralComplexWishartGramMeasure`,
  `ProbabilityTheory.map_mul_left_complexGaussianMatrixMeasure`,
  `ProbabilityTheory.map_congruence_complexWishartGramMeasure`,
  `ProbabilityTheory.map_whitening_complexWishartGramMeasure`,
  `ProbabilityTheory.map_whitening_centralComplexWishartGramMeasure`: probability instances, left
  linear transport, congruence invariance, and square-root whitening.
- `ProbabilityTheory.integrable_complexWishartGram_apply`,
  `ProbabilityTheory.integral_complexWishartGram_apply`,
  `ProbabilityTheory.rankOneMeanMatrix_mul_conjTranspose`,
  `ProbabilityTheory.trace_inv_mul_rankOneMeanMatrix_gram`: entrywise integrability, exact first
  moment `N * Σ + M * Mᴴ`, and rank-one non-centrality trace identity.
- `ProbabilityTheory.complexWishartGram_finTwo_finThree_witness`: non-degenerate positive-definite
  `Fin 2` / `Fin 3` witness with non-diagonal complex covariance and exact expectation.

## References

* Prathapasinghe Dharmawansa, Saman Atapattu, Jamie Evans, Kandeepan Sithamparanathan,
  *Detection of Signals in Colored Noise: Leading Eigenvalue Test for Non-central $F$-matrices*,
  arXiv:2401.17442 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder ENNReal MatrixOrder

/-! ### Section 1: Definitions and Entrywise API -/

section Defs

/-- Assemble a family of `N` column vectors in `m → ℂ` into an `m × N` complex matrix. -/
def colsToMatrix {m N : Type*} (cols : N → m → ℂ) : Matrix m N ℂ :=
  Matrix.of fun i k ↦ cols k i

/-- Definitional unfolding of `colsToMatrix`. -/
lemma colsToMatrix_def {m N : Type*} (cols : N → m → ℂ) :
    colsToMatrix cols = Matrix.of fun i k ↦ cols k i :=
  rfl

/-- Entry `(i, k)` of `colsToMatrix cols` is the `i`-th coordinate of column `k`. -/
@[simp, grind =]
lemma colsToMatrix_apply {m N : Type*} (cols : N → m → ℂ) (i : m) (k : N) :
    colsToMatrix cols i k = cols k i :=
  rfl

/-- Continuity of `colsToMatrix`. -/
@[fun_prop]
theorem continuous_colsToMatrix {m N : Type*} :
    Continuous (colsToMatrix (m := m) (N := N)) :=
  continuous_matrix fun i k ↦ (continuous_apply i).comp (continuous_apply k)

/-- Measurability of `colsToMatrix`. -/
@[fun_prop]
theorem measurable_colsToMatrix {m N : Type*} :
    Measurable (colsToMatrix (m := m) (N := N)) :=
  Measurable.of_eval fun i ↦
    Measurable.of_eval fun k ↦ (measurable_pi_apply i).comp (measurable_pi_apply k)

/-- Assembling the zero column family gives the zero matrix. -/
@[simp]
lemma colsToMatrix_zero {m N : Type*} :
    colsToMatrix (0 : N → m → ℂ) = 0 :=
  rfl

/-- Left matrix multiplication acts columnwise under `colsToMatrix`. -/
lemma mul_colsToMatrix {κ m N : Type*} [Fintype m] (A : Matrix κ m ℂ) (cols : N → m → ℂ) :
    A * colsToMatrix cols = colsToMatrix fun k ↦ A *ᵥ cols k := by
  ext i k
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Law of an `m × N` complex Gaussian random matrix whose columns are independent proper complex
Gaussians with column means `M · k` and common covariance `Sigma`. Outside the positive-semidefinite
cone of `Sigma`, each column reduces to the Dirac mass at `M · k`, so this law is `Measure.dirac M`.
-/
def complexGaussianMatrixMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    Measure (Matrix m N ℂ) :=
  (Measure.pi fun k : N ↦
    TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M i k) Sigma).map colsToMatrix

/-- Definitional unfolding of `complexGaussianMatrixMeasure`. -/
lemma complexGaussianMatrixMeasure_def {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    complexGaussianMatrixMeasure M Sigma =
      (Measure.pi fun k : N ↦
        TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M i k) Sigma).map
          colsToMatrix :=
  rfl

/-- Evaluation of `complexGaussianMatrixMeasure M Sigma` on a measurable set. -/
@[simp]
lemma complexGaussianMatrixMeasure_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ)
    {s : Set (Matrix m N ℂ)} (hs : MeasurableSet s) :
    complexGaussianMatrixMeasure M Sigma s =
      (Measure.pi fun k : N ↦
        TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M i k) Sigma)
          (colsToMatrix ⁻¹' s) := by
  rw [complexGaussianMatrixMeasure_def, Measure.map_apply measurable_colsToMatrix hs]

/-- The complex Wishart Gram matrix `Y * Yᴴ` associated to a sample matrix `Y : Matrix m N ℂ`. -/
def complexWishartGram {m N : Type*} [Fintype N] (Y : Matrix m N ℂ) : Matrix m m ℂ :=
  Y * Yᴴ

/-- Definitional unfolding of `complexWishartGram`. -/
lemma complexWishartGram_def {m N : Type*} [Fintype N] (Y : Matrix m N ℂ) :
    complexWishartGram Y = Y * Yᴴ :=
  rfl

/-- Entry `(i, j)` of `complexWishartGram Y` is `∑ k, Y i k * star (Y j k)`. -/
@[simp, grind =]
lemma complexWishartGram_apply {m N : Type*} [Fintype N] (Y : Matrix m N ℂ) (i j : m) :
    complexWishartGram Y i j = ∑ k : N, Y i k * star (Y j k) := by
  simp [complexWishartGram_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Continuity of `complexWishartGram`. -/
@[fun_prop]
theorem continuous_complexWishartGram {m N : Type*} [Fintype N] :
    Continuous (complexWishartGram (m := m) (N := N)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [complexWishartGram_apply]
  fun_prop

/-- Measurability of `complexWishartGram`. -/
@[fun_prop]
theorem measurable_complexWishartGram {m N : Type*} [Fintype N] :
    Measurable (complexWishartGram (m := m) (N := N)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [complexWishartGram_apply]
  fun_prop

/-- The non-central complex Wishart Gram measure with mean matrix `M` and covariance `Sigma`: the
pushforward of `complexGaussianMatrixMeasure M Sigma` under `Y ↦ Y * Yᴴ`. -/
def complexWishartGramMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    Measure (Matrix m m ℂ) :=
  (complexGaussianMatrixMeasure M Sigma).map complexWishartGram

/-- Definitional unfolding of `complexWishartGramMeasure`. -/
lemma complexWishartGramMeasure_def {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    complexWishartGramMeasure M Sigma =
      (complexGaussianMatrixMeasure M Sigma).map complexWishartGram :=
  rfl

/-- Evaluation of `complexWishartGramMeasure M Sigma` on a measurable set. -/
@[simp]
lemma complexWishartGramMeasure_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ)
    {s : Set (Matrix m m ℂ)} (hs : MeasurableSet s) :
    complexWishartGramMeasure M Sigma s =
      complexGaussianMatrixMeasure M Sigma (complexWishartGram ⁻¹' s) := by
  rw [complexWishartGramMeasure_def, Measure.map_apply measurable_complexWishartGram hs]

/-- The central complex Wishart Gram measure with `N` sample columns and covariance `Sigma`. -/
def centralComplexWishartGramMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (Sigma : Matrix m m ℂ) : Measure (Matrix m m ℂ) :=
  complexWishartGramMeasure (0 : Matrix m N ℂ) Sigma

/-- Definitional unfolding of `centralComplexWishartGramMeasure`. -/
lemma centralComplexWishartGramMeasure_def {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (Sigma : Matrix m m ℂ) :
    centralComplexWishartGramMeasure (N := N) Sigma =
      complexWishartGramMeasure (0 : Matrix m N ℂ) Sigma :=
  rfl

/-- Evaluation of `centralComplexWishartGramMeasure Sigma` on a measurable set. -/
@[simp]
lemma centralComplexWishartGramMeasure_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (Sigma : Matrix m m ℂ) {s : Set (Matrix m m ℂ)}
    (hs : MeasurableSet s) :
    centralComplexWishartGramMeasure (N := N) Sigma s =
      complexGaussianMatrixMeasure (0 : Matrix m N ℂ) Sigma (complexWishartGram ⁻¹' s) := by
  rw [centralComplexWishartGramMeasure_def, complexWishartGramMeasure_apply _ _ hs]

/-- Rank-one mean matrix `v ⊗ u = Matrix.vecMulVec v u` in `Matrix m N ℂ`. -/
def rankOneMeanMatrix {m N : Type*} (v : m → ℂ) (u : N → ℂ) : Matrix m N ℂ :=
  Matrix.vecMulVec v u

/-- Definitional unfolding of `rankOneMeanMatrix`. -/
lemma rankOneMeanMatrix_def {m N : Type*} (v : m → ℂ) (u : N → ℂ) :
    rankOneMeanMatrix v u = Matrix.vecMulVec v u :=
  rfl

/-- Entry `(i, k)` of `rankOneMeanMatrix v u` is `v i * u k`. -/
@[simp, grind =]
lemma rankOneMeanMatrix_apply {m N : Type*} (v : m → ℂ) (u : N → ℂ) (i : m) (k : N) :
    rankOneMeanMatrix v u i k = v i * u k :=
  rfl

end Defs

/-! ### Section 2: Algebraic Properties of the Wishart Gram Matrix -/

section GramAlgebra

/-- Every complex Wishart Gram matrix `Y * Yᴴ` is Hermitian. -/
theorem isHermitian_complexWishartGram {m N : Type*} [Fintype N] (Y : Matrix m N ℂ) :
    (complexWishartGram Y).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self Y

/-- Every complex Wishart Gram matrix `Y * Yᴴ` is positive semidefinite. -/
theorem posSemidef_complexWishartGram {m N : Type*} [Finite m] [Fintype N] (Y : Matrix m N ℂ) :
    (complexWishartGram Y).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose Y

/-- Left matrix multiplication transforms the Gram matrix by congruence:
`complexWishartGram (A * Y) = A * complexWishartGram Y * Aᴴ`. -/
theorem complexWishartGram_mul_left {κ m N : Type*} [Fintype m] [Fintype N]
    (A : Matrix κ m ℂ) (Y : Matrix m N ℂ) :
    complexWishartGram (A * Y) = A * complexWishartGram Y * Aᴴ := by
  simp [complexWishartGram_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The Gram matrix of the zero matrix vanishes. -/
@[simp]
theorem complexWishartGram_zero {m N : Type*} [Fintype N] :
    complexWishartGram (0 : Matrix m N ℂ) = 0 := by
  simp [complexWishartGram_def]

/-- When the sample index type `N` is empty, `complexWishartGram Y` is zero. -/
@[simp]
theorem complexWishartGram_zero_cols {m N : Type*} [Fintype N] [IsEmpty N]
    (Y : Matrix m N ℂ) : complexWishartGram Y = 0 := by
  ext i j
  simp

/-- The Gram matrix of an assembled column matrix equals the sum of rank-one outer products
`cols k ⊗ star (cols k)` over all columns `k`. -/
theorem complexWishartGram_colsToMatrix {m N : Type*} [Fintype N] (cols : N → m → ℂ) :
    complexWishartGram (colsToMatrix cols) =
      ∑ k : N, Matrix.vecMulVec (cols k) (star (cols k)) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

end GramAlgebra

/-! ### Section 3: Probability Instances, Support, and Dirac Degeneration -/

section MeasureProperties

private lemma measure_pi_dirac {N : Type*} {α : N → Type*} [Fintype N]
    [∀ k, MeasurableSpace (α k)] (f : ∀ k, α k) :
    Measure.pi (fun k : N ↦ Measure.dirac (f k)) = Measure.dirac f := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (.univ_pi hs), Set.indicator_apply]
  by_cases hf : f ∈ Set.univ.pi s
  · simp only [hf, ↓reduceIte]
    exact (Finset.prod_eq_one fun k _ ↦
      Measure.dirac_apply_of_mem (hf k (Set.mem_univ k))).symm
  · simp only [hf, ↓reduceIte]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hf
    rcases hf with ⟨k, hk⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp [Measure.dirac_apply' _ (hs k), hk])).symm

/-- `complexGaussianMatrixMeasure M Sigma` is always a probability measure. -/
instance isProbabilityMeasure_complexGaussianMatrixMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    IsProbabilityMeasure (complexGaussianMatrixMeasure M Sigma) :=
  ⟨by rw [complexGaussianMatrixMeasure_def, Measure.map_apply measurable_colsToMatrix .univ]; simp⟩

/-- `complexWishartGramMeasure M Sigma` is always a probability measure. -/
instance isProbabilityMeasure_complexWishartGramMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    IsProbabilityMeasure (complexWishartGramMeasure M Sigma) :=
  ⟨by
    rw [complexWishartGramMeasure_def, Measure.map_apply measurable_complexWishartGram .univ]
    simp⟩

/-- `centralComplexWishartGramMeasure Sigma` is always a probability measure. -/
instance isProbabilityMeasure_centralComplexWishartGramMeasure {m N : Type*} [Fintype m]
    [Fintype N] [DecidableEq m] (Sigma : Matrix m m ℂ) :
    IsProbabilityMeasure (centralComplexWishartGramMeasure (N := N) Sigma) := by
  rw [centralComplexWishartGramMeasure_def]
  infer_instance

/-- Outside the positive-semidefinite cone of `Sigma`, `complexGaussianMatrixMeasure M Sigma`
degenerates to the Dirac mass at `M`. -/
theorem complexGaussianMatrixMeasure_of_not_posSemidef {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ}
    (hSigma : ¬ Sigma.PosSemidef) :
    complexGaussianMatrixMeasure M Sigma = Measure.dirac M := by
  rw [complexGaussianMatrixMeasure_def]
  have hcol (k : N) :
      TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M i k) Sigma =
        Measure.dirac (fun i ↦ M i k) :=
    TauCeti.Probability.properComplexGaussianMeasure_of_not_posSemidef _ hSigma
  simp_rw [hcol, measure_pi_dirac]
  rw [Measure.map_dirac' measurable_colsToMatrix]
  rfl

/-- At zero covariance, `complexGaussianMatrixMeasure M 0` is the Dirac mass at `M`. -/
@[simp]
theorem complexGaussianMatrixMeasure_zero_cov {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) :
    complexGaussianMatrixMeasure M 0 = Measure.dirac M := by
  rw [complexGaussianMatrixMeasure_def]
  simp only [TauCeti.Probability.properComplexGaussianMeasure_zero, measure_pi_dirac]
  rw [Measure.map_dirac' measurable_colsToMatrix]
  rfl

/-- Outside the positive-semidefinite cone of `Sigma`, `complexWishartGramMeasure M Sigma`
degenerates to the Dirac mass at `M * Mᴴ`. -/
theorem complexWishartGramMeasure_of_not_posSemidef {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ}
    (hSigma : ¬ Sigma.PosSemidef) :
    complexWishartGramMeasure M Sigma = Measure.dirac (M * Mᴴ) := by
  rw [complexWishartGramMeasure_def, complexGaussianMatrixMeasure_of_not_posSemidef M hSigma,
    Measure.map_dirac' measurable_complexWishartGram]
  rfl

/-- At zero covariance, `complexWishartGramMeasure M 0` is the Dirac mass at `M * Mᴴ`. -/
@[simp]
theorem complexWishartGramMeasure_zero_cov {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) :
    complexWishartGramMeasure M 0 = Measure.dirac (M * Mᴴ) := by
  rw [complexWishartGramMeasure_def, complexGaussianMatrixMeasure_zero_cov M,
    Measure.map_dirac' measurable_complexWishartGram]
  rfl

/-- When the sample index type `N` is empty, `complexWishartGramMeasure M Sigma` is
`Measure.dirac 0`. -/
@[simp]
theorem complexWishartGramMeasure_isEmpty {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] [IsEmpty N] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    complexWishartGramMeasure M Sigma = Measure.dirac 0 := by
  rw [complexWishartGramMeasure_def]
  have hzero : (complexWishartGram (m := m) (N := N)) = fun _ ↦ 0 :=
    funext complexWishartGram_zero_cols
  rw [hzero, Measure.map_const, measure_univ, one_smul]

/-- A matrix drawn from `complexWishartGramMeasure M Sigma` is positive semidefinite almost surely.
-/
theorem ae_posSemidef_complexWishartGramMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    ∀ᵐ W : Matrix m m ℂ ∂complexWishartGramMeasure M Sigma, W.PosSemidef := by
  have hclosed : IsClosed {W : Matrix m m ℂ | W.PosSemidef} := by
    have heq : {W : Matrix m m ℂ | W.PosSemidef} =
        {W | Wᴴ = W} ∩ ⋂ x : m → ℂ, {W | 0 ≤ (star x ⬝ᵥ (W *ᵥ x)).re ∧
          0 = (star x ⬝ᵥ (W *ᵥ x)).im} := by
      ext W
      simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
    have hquad_closed (x : m → ℂ) :
        IsClosed {W : Matrix m m ℂ | 0 ≤ (star x ⬝ᵥ (W *ᵥ x)).re ∧
          0 = (star x ⬝ᵥ (W *ᵥ x)).im} := by
      refine IsClosed.inter
        (isClosed_le (continuous_const : Continuous fun _ : Matrix m m ℂ ↦ (0 : ℝ)) ?_)
        (isClosed_eq (continuous_const : Continuous fun _ : Matrix m m ℂ ↦ (0 : ℝ)) ?_)
      · simp only [dotProduct, Matrix.mulVec]
        fun_prop
      · simp only [dotProduct, Matrix.mulVec]
        fun_prop
    rw [heq]
    refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter hquad_closed)
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    fun_prop
  rw [complexWishartGramMeasure_def,
    MeasureTheory.ae_map_iff measurable_complexWishartGram.aemeasurable hclosed.measurableSet]
  exact Filter.Eventually.of_forall posSemidef_complexWishartGram

/-- A matrix drawn from `complexWishartGramMeasure M Sigma` is Hermitian almost surely. -/
theorem ae_isHermitian_complexWishartGramMeasure {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) :
    ∀ᵐ W : Matrix m m ℂ ∂complexWishartGramMeasure M Sigma, W.IsHermitian :=
  (ae_posSemidef_complexWishartGramMeasure M Sigma).mono fun _ hW ↦ hW.isHermitian

end MeasureProperties

/-! ### Section 4: Left Multiplication, Congruence, and Whitening -/

section CongruenceAndWhitening

/-- Left multiplication by `A : Matrix κ m ℂ` pushes `complexGaussianMatrixMeasure M Sigma`
forward to `complexGaussianMatrixMeasure (A * M) (A * Sigma * Aᴴ)` whenever `Sigma.PosSemidef`. -/
theorem map_mul_left_complexGaussianMatrixMeasure {κ m N : Type*}
    [Fintype κ] [Fintype m] [Fintype N] [DecidableEq κ] [DecidableEq m]
    (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosSemidef) (A : Matrix κ m ℂ) :
    (complexGaussianMatrixMeasure M Sigma).map (fun Y ↦ A * Y) =
      complexGaussianMatrixMeasure (A * M) (A * Sigma * Aᴴ) := by
  let μ : N → Measure (m → ℂ) := fun k ↦
    TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ M i k) Sigma
  have hcol (k : N) :
      (μ k).map (fun z : m → ℂ ↦ A *ᵥ z) =
        TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ (A * M) i k)
          (A * Sigma * Aᴴ) := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (fun i ↦ M i k) hSigma A 0
    have hmean : A *ᵥ (fun i ↦ M i k) = fun i ↦ (A * M) i k := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simpa only [add_zero, hmean] using haff
  have hmap_sf : ∀ k : N, SigmaFinite ((μ k).map (fun z : m → ℂ ↦ A *ᵥ z)) := fun k ↦ by
    rw [hcol k]
    infer_instance
  have hmul_meas : Measurable (fun Y : Matrix m N ℂ ↦ A * Y) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ by
      simp only [Matrix.mul_apply]
      fun_prop
  have hmulVec_meas : Measurable (fun z : m → ℂ ↦ A *ᵥ z) :=
    Measurable.of_eval fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
  have hcols_meas : Measurable (fun cols : N → m → ℂ ↦ fun k ↦ A *ᵥ cols k) :=
    Measurable.of_eval fun k ↦ hmulVec_meas.comp (measurable_pi_apply k)
  have hcomp : ((fun Y : Matrix m N ℂ ↦ A * Y) ∘ colsToMatrix) =
      colsToMatrix ∘ (fun cols k ↦ A *ᵥ cols k) := by
    funext cols
    exact mul_colsToMatrix A cols
  rw [complexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
  simp_rw [← hcol]
  rw [← Measure.pi_map_pi fun _ ↦ hmulVec_meas.aemeasurable,
    Measure.map_map hmul_meas measurable_colsToMatrix,
    Measure.map_map measurable_colsToMatrix hcols_meas, hcomp]

/-- Congruence `W ↦ A * W * Aᴴ` pushes `complexWishartGramMeasure M Sigma` forward to
`complexWishartGramMeasure (A * M) (A * Sigma * Aᴴ)` whenever `Sigma.PosSemidef`. -/
theorem map_congruence_complexWishartGramMeasure {κ m N : Type*}
    [Fintype κ] [Fintype m] [Fintype N] [DecidableEq κ] [DecidableEq m]
    (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosSemidef) (A : Matrix κ m ℂ) :
    (complexWishartGramMeasure M Sigma).map (fun W ↦ A * W * Aᴴ) =
      complexWishartGramMeasure (A * M) (A * Sigma * Aᴴ) := by
  have hcong_meas : Measurable (fun W : Matrix m m ℂ ↦ A * W * Aᴴ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      fun_prop
  have hmul_meas : Measurable (fun Y : Matrix m N ℂ ↦ A * Y) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦ by
      simp only [Matrix.mul_apply]
      fun_prop
  have hcomp : ((fun W : Matrix m m ℂ ↦ A * W * Aᴴ) ∘ complexWishartGram (m := m) (N := N)) =
      complexWishartGram ∘ (fun Y ↦ A * Y) := by
    funext Y
    exact (complexWishartGram_mul_left A Y).symm
  rw [complexWishartGramMeasure_def, complexWishartGramMeasure_def,
    Measure.map_map hcong_meas measurable_complexWishartGram, hcomp,
    ← Measure.map_map measurable_complexWishartGram hmul_meas,
    map_mul_left_complexGaussianMatrixMeasure M hSigma A]

private lemma conjTranspose_inv_cfcSqrt {m : Type*} [Fintype m] [DecidableEq m]
    (Sigma : Matrix m m ℂ) : ((CFC.sqrt Sigma)⁻¹)ᴴ = (CFC.sqrt Sigma)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)).isHermitian.eq]

private lemma inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {m : Type*} [Fintype m] [DecidableEq m]
    {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosDef) :
    (CFC.sqrt Sigma)⁻¹ * Sigma * ((CFC.sqrt Sigma)⁻¹)ᴴ = 1 := by
  have hsq : CFC.sqrt Sigma * CFC.sqrt Sigma = Sigma :=
    CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  have hdet : IsUnit (CFC.sqrt Sigma).det := by
    have hpos := hSigma.det_pos
    rw [← hsq, Matrix.det_mul] at hpos
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [conjTranspose_inv_cfcSqrt Sigma]
  have h1 : (CFC.sqrt Sigma)⁻¹ * CFC.sqrt Sigma = 1 := Matrix.nonsing_inv_mul _ hdet
  have h2 : CFC.sqrt Sigma * (CFC.sqrt Sigma)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  calc
    (CFC.sqrt Sigma)⁻¹ * Sigma * (CFC.sqrt Sigma)⁻¹
        = (CFC.sqrt Sigma)⁻¹ * (CFC.sqrt Sigma * CFC.sqrt Sigma) * (CFC.sqrt Sigma)⁻¹ := by
          rw [hsq]
    _ = ((CFC.sqrt Sigma)⁻¹ * CFC.sqrt Sigma) * (CFC.sqrt Sigma * (CFC.sqrt Sigma)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, h2, mul_one]

/-- Whitening by `(CFC.sqrt Sigma)⁻¹` sends `complexWishartGramMeasure M Sigma` to
`complexWishartGramMeasure ((CFC.sqrt Sigma)⁻¹ * M) 1` when `Sigma` is positive definite. -/
theorem map_whitening_complexWishartGramMeasure {m N : Type*}
    [Fintype m] [Fintype N] [DecidableEq m]
    (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosDef) :
    (complexWishartGramMeasure M Sigma).map
        (fun W ↦ (CFC.sqrt Sigma)⁻¹ * W * (CFC.sqrt Sigma)⁻¹) =
      complexWishartGramMeasure ((CFC.sqrt Sigma)⁻¹ * M) 1 := by
  have hfun : (fun W : Matrix m m ℂ ↦ (CFC.sqrt Sigma)⁻¹ * W * (CFC.sqrt Sigma)⁻¹) =
      fun W ↦ (CFC.sqrt Sigma)⁻¹ * W * ((CFC.sqrt Sigma)⁻¹)ᴴ := by
    funext W
    rw [conjTranspose_inv_cfcSqrt]
  rw [hfun, map_congruence_complexWishartGramMeasure M hSigma.posSemidef (CFC.sqrt Sigma)⁻¹,
    inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hSigma]

/-- Whitening by `(CFC.sqrt Sigma)⁻¹` sends `centralComplexWishartGramMeasure Sigma` to the standard
central Wishart Gram measure `centralComplexWishartGramMeasure 1` when `Sigma` is positive
definite. -/
theorem map_whitening_centralComplexWishartGramMeasure {m N : Type*}
    [Fintype m] [Fintype N] [DecidableEq m]
    {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosDef) :
    (centralComplexWishartGramMeasure (N := N) Sigma).map
        (fun W ↦ (CFC.sqrt Sigma)⁻¹ * W * (CFC.sqrt Sigma)⁻¹) =
      centralComplexWishartGramMeasure (N := N) 1 := by
  rw [centralComplexWishartGramMeasure_def, centralComplexWishartGramMeasure_def,
    map_whitening_complexWishartGramMeasure 0 hSigma, Matrix.mul_zero]

end CongruenceAndWhitening

/-! ### Section 5: Integrability, First Moment, and Rank-One Non-Centrality Trace -/

section MomentsAndNoncentrality

private lemma integrable_mul_conj_properComplexGaussianMeasure {m : Type*}
    [Fintype m] [DecidableEq m] (μ₀ : m → ℂ) (Sigma : Matrix m m ℂ) (i j : m) :
    Integrable (fun z : m → ℂ ↦ z i * star (z j))
      (TauCeti.Probability.properComplexGaussianMeasure μ₀ Sigma) :=
  (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ₀ Sigma i 2
    (by simp)).integrable_mul
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ₀ Sigma j 2 (by simp)).star

private lemma integral_eval_properComplexGaussianMeasure {m : Type*}
    [Fintype m] [DecidableEq m] (μ₀ : m → ℂ) (Sigma : Matrix m m ℂ) (i : m) :
    ∫ z : m → ℂ, z i ∂TauCeti.Probability.properComplexGaussianMeasure μ₀ Sigma = μ₀ i := by
  have hint : Integrable (fun z : m → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure μ₀ Sigma) :=
    (ProbabilityTheory.IsGaussian.memLp_id _ 1 (by simp)).integrable (by simp)
  have hproj := (ContinuousLinearMap.proj i : (m → ℂ) →L[ℝ] ℂ).integral_comp_comm hint
  rw [TauCeti.Probability.integral_id_properComplexGaussianMeasure] at hproj
  exact hproj

private lemma integral_mul_conj_properComplexGaussianMeasure {m : Type*}
    [Fintype m] [DecidableEq m] (μ₀ : m → ℂ) {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosSemidef)
    (i j : m) :
    ∫ z : m → ℂ, z i * star (z j) ∂TauCeti.Probability.properComplexGaussianMeasure μ₀ Sigma =
      Sigma i j + μ₀ i * star (μ₀ j) := by
  let ν := TauCeti.Probability.properComplexGaussianMeasure μ₀ Sigma
  have hsub_int : ∀ r : m, Integrable (fun z : m → ℂ ↦ z r - μ₀ r) ν := fun r ↦
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ₀ Sigma r 1
      (by simp)).sub (memLp_const (μ₀ r))).integrable (by simp)
  have hsub_zero : ∀ r : m, ∫ z : m → ℂ, (z r - μ₀ r) ∂ν = 0 := fun r ↦ by
    have hr := (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ₀ Sigma r 1
      (by simp)).integrable (by simp)
    rw [integral_sub hr (integrable_const (μ₀ r)),
      integral_eval_properComplexGaussianMeasure, integral_const]
    simp [Measure.real]
  have hdecomp : ∀ z : m → ℂ, z i * star (z j) =
      (z i - μ₀ i) * star (z j - μ₀ j) +
        (μ₀ i * star (z j - μ₀ j) +
          ((z i - μ₀ i) * star (μ₀ j) + μ₀ i * star (μ₀ j))) := fun z ↦ by
    rw [star_sub]
    ring
  have h1 : Integrable (fun z : m → ℂ ↦ (z i - μ₀ i) * star (z j - μ₀ j)) ν :=
    TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure μ₀ Sigma i j
  have hconj_eq : (fun z : m → ℂ ↦ star (z j - μ₀ j)) =
      fun z ↦ (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap (z j - μ₀ j) := by
    funext z
    simp [RCLike.star_def]
  have hstar_int : Integrable (fun z : m → ℂ ↦ star (z j - μ₀ j)) ν := by
    rw [hconj_eq]
    exact (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp (hsub_int j)
  have h2 : Integrable (fun z : m → ℂ ↦ μ₀ i * star (z j - μ₀ j)) ν :=
    hstar_int.const_mul (μ₀ i)
  have h3 : Integrable (fun z : m → ℂ ↦ (z i - μ₀ i) * star (μ₀ j)) ν :=
    (hsub_int i).mul_const (star (μ₀ j))
  have h4 : Integrable (fun _ : m → ℂ ↦ μ₀ i * star (μ₀ j)) ν := integrable_const _
  have h2_int : ∫ z : m → ℂ, μ₀ i * star (z j - μ₀ j) ∂ν = 0 := by
    have hconj : ∫ z : m → ℂ, star (z j - μ₀ j) ∂ν = 0 := by
      rw [hconj_eq, (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integral_comp_comm (hsub_int j),
        hsub_zero j, map_zero]
    rw [integral_const_mul, hconj, mul_zero]
  have h3_int : ∫ z : m → ℂ, (z i - μ₀ i) * star (μ₀ j) ∂ν = 0 := by
    rw [integral_mul_const, hsub_zero i, zero_mul]
  have h34 : Integrable (fun z : m → ℂ ↦
      (z i - μ₀ i) * star (μ₀ j) + μ₀ i * star (μ₀ j)) ν := h3.add h4
  have h234 : Integrable (fun z : m → ℂ ↦
      μ₀ i * star (z j - μ₀ j) + ((z i - μ₀ i) * star (μ₀ j) + μ₀ i * star (μ₀ j))) ν :=
    h2.add h34
  change ∫ z : m → ℂ, z i * star (z j) ∂ν = Sigma i j + μ₀ i * star (μ₀ j)
  calc
    ∫ z : m → ℂ, z i * star (z j) ∂ν
        = ∫ z : m → ℂ, ((z i - μ₀ i) * star (z j - μ₀ j) +
            (μ₀ i * star (z j - μ₀ j) +
              ((z i - μ₀ i) * star (μ₀ j) + μ₀ i * star (μ₀ j)))) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall hdecomp)
    _ = ∫ z : m → ℂ, (z i - μ₀ i) * star (z j - μ₀ j) ∂ν +
          ∫ z : m → ℂ, (μ₀ i * star (z j - μ₀ j) +
            ((z i - μ₀ i) * star (μ₀ j) + μ₀ i * star (μ₀ j))) ∂ν :=
          integral_add h1 h234
    _ = ∫ z : m → ℂ, (z i - μ₀ i) * star (z j - μ₀ j) ∂ν +
          (∫ z : m → ℂ, μ₀ i * star (z j - μ₀ j) ∂ν +
            (∫ z : m → ℂ, (z i - μ₀ i) * star (μ₀ j) ∂ν +
              ∫ _ : m → ℂ, μ₀ i * star (μ₀ j) ∂ν)) := by
          rw [integral_add h2 h34, integral_add h3 h4]
    _ = Sigma i j + (0 + (0 + μ₀ i * star (μ₀ j))) := by
          rw [TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
            μ₀ hSigma i j, h2_int, h3_int, integral_const]
          simp [Measure.real]
    _ = Sigma i j + μ₀ i * star (μ₀ j) := by ring

/-- Every entry `W ↦ W i j` is integrable with respect to `complexWishartGramMeasure M Sigma`
for any mean `M` and any matrix `Sigma`. -/
theorem integrable_complexWishartGram_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) (Sigma : Matrix m m ℂ) (i j : m) :
    Integrable (fun W : Matrix m m ℂ ↦ W i j) (complexWishartGramMeasure M Sigma) := by
  classical
  let μ : N → Measure (m → ℂ) := fun k ↦
    TauCeti.Probability.properComplexGaussianMeasure (fun r ↦ M r k) Sigma
  have hcol : ∀ k : N, Integrable (fun cols : N → m → ℂ ↦ cols k i * star (cols k j))
      (Measure.pi μ) := fun k ↦
    (MeasureTheory.measurePreserving_eval μ k).integrable_comp_of_integrable
      (integrable_mul_conj_properComplexGaussianMeasure (fun r ↦ M r k) Sigma i j)
  have hmeas_eval : Measurable (fun W : Matrix m m ℂ ↦ W i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  rw [complexWishartGramMeasure_def,
    integrable_map_measure hmeas_eval.aestronglyMeasurable
      measurable_complexWishartGram.aemeasurable,
    complexGaussianMatrixMeasure_def,
    integrable_map_measure (hmeas_eval.comp
      measurable_complexWishartGram).aestronglyMeasurable
      measurable_colsToMatrix.aemeasurable]
  change Integrable (fun cols : N → m → ℂ ↦
      complexWishartGram (colsToMatrix cols) i j) (Measure.pi μ)
  simp_rw [complexWishartGram_apply, colsToMatrix_apply]
  induction (Finset.univ : Finset N) using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hcol k).add ih

/-- Exact first moment of a non-central complex Wishart Gram matrix: for `Sigma.PosSemidef`,
`∫ W, W i j ∂complexWishartGramMeasure M Sigma = (Fintype.card N : ℂ) * Sigma i j + (M * Mᴴ) i j`.
-/
theorem integral_complexWishartGram_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (M : Matrix m N ℂ) {Sigma : Matrix m m ℂ}
    (hSigma : Sigma.PosSemidef) (i j : m) :
    ∫ W : Matrix m m ℂ, W i j ∂complexWishartGramMeasure M Sigma =
      (Fintype.card N : ℂ) * Sigma i j + (M * Mᴴ) i j := by
  classical
  let μ : N → Measure (m → ℂ) := fun k ↦
    TauCeti.Probability.properComplexGaussianMeasure (fun r ↦ M r k) Sigma
  have hcol_int : ∀ k : N, Integrable (fun cols : N → m → ℂ ↦ cols k i * star (cols k j))
      (Measure.pi μ) := fun k ↦
    (MeasureTheory.measurePreserving_eval μ k).integrable_comp_of_integrable
      (integrable_mul_conj_properComplexGaussianMeasure (fun r ↦ M r k) Sigma i j)
  have hcol_eval (k : N) :
      ∫ cols : N → m → ℂ, cols k i * star (cols k j) ∂Measure.pi μ =
        Sigma i j + M i k * star (M j k) := by
    have hp : (Measure.pi μ).map (fun f : N → m → ℂ ↦ f k) = μ k :=
      (MeasureTheory.measurePreserving_eval μ k).map_eq
    have hzm : AEStronglyMeasurable (fun z : m → ℂ ↦ z i * star (z j))
        ((Measure.pi μ).map (fun f : N → m → ℂ ↦ f k)) := by
      have hm : Measurable (fun z : m → ℂ ↦ z i * star (z j)) := by fun_prop
      exact hm.aestronglyMeasurable
    calc
      ∫ cols : N → m → ℂ, cols k i * star (cols k j) ∂Measure.pi μ
          = ∫ z : m → ℂ, z i * star (z j) ∂((Measure.pi μ).map (fun f : N → m → ℂ ↦ f k)) :=
            (integral_map (μ := Measure.pi μ) (f := fun z : m → ℂ ↦ z i * star (z j))
              (measurable_pi_apply k).aemeasurable hzm).symm
      _ = ∫ z : m → ℂ, z i * star (z j) ∂(μ k) := by rw [hp]
      _ = Sigma i j + M i k * star (M j k) :=
            integral_mul_conj_properComplexGaussianMeasure (fun r ↦ M r k) hSigma i j
  have hmeas_eval : Measurable (fun W : Matrix m m ℂ ↦ W i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hstep1 :
      ∫ W : Matrix m m ℂ, W i j ∂complexWishartGramMeasure M Sigma =
        ∫ Y : Matrix m N ℂ, complexWishartGram Y i j ∂complexGaussianMatrixMeasure M Sigma :=
    integral_map measurable_complexWishartGram.aemeasurable hmeas_eval.aestronglyMeasurable
  have hstep2 :
      ∫ Y : Matrix m N ℂ, complexWishartGram Y i j ∂complexGaussianMatrixMeasure M Sigma =
        ∫ cols : N → m → ℂ, complexWishartGram (colsToMatrix cols) i j ∂Measure.pi μ :=
    integral_map measurable_colsToMatrix.aemeasurable
      (hmeas_eval.comp measurable_complexWishartGram).aestronglyMeasurable
  rw [hstep1, hstep2]
  simp_rw [complexWishartGram_apply, colsToMatrix_apply]
  have hs_int : ∀ s : Finset N, Integrable (fun cols : N → m → ℂ ↦
      ∑ r ∈ s, cols r i * star (cols r j)) (Measure.pi μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert r s' hr ih' =>
      simp_rw [Finset.sum_insert hr]
      exact (hcol_int r).add ih'
  have hsum_int : ∀ s : Finset N,
      ∫ cols : N → m → ℂ, ∑ k ∈ s, cols k i * star (cols k j) ∂Measure.pi μ =
        ∑ k ∈ s, ∫ cols : N → m → ℂ, cols k i * star (cols k j) ∂Measure.pi μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      rw [integral_add (hcol_int k) (hs_int s), ih]
  rw [hsum_int Finset.univ]
  simp_rw [hcol_eval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1

/-- Exact first moment of a central complex Wishart Gram matrix: for `Sigma.PosSemidef`,
`∫ W, W i j ∂centralComplexWishartGramMeasure Sigma = (Fintype.card N : ℂ) * Sigma i j`. -/
theorem integral_centralComplexWishartGram_apply {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] {Sigma : Matrix m m ℂ} (hSigma : Sigma.PosSemidef) (i j : m) :
    ∫ W : Matrix m m ℂ, W i j ∂centralComplexWishartGramMeasure (N := N) Sigma =
      (Fintype.card N : ℂ) * Sigma i j := by
  rw [centralComplexWishartGramMeasure_def, integral_complexWishartGram_apply 0 hSigma i j]
  simp

/-- Gram matrix of a rank-one mean matrix `rankOneMeanMatrix v u`:
`rankOneMeanMatrix v u * (rankOneMeanMatrix v u)ᴴ = (star u ⬝ᵥ u) • Matrix.vecMulVec v (star v)`.
-/
theorem rankOneMeanMatrix_mul_conjTranspose {m N : Type*} [Fintype N]
    (v : m → ℂ) (u : N → ℂ) :
    rankOneMeanMatrix v u * (rankOneMeanMatrix v u)ᴴ =
      (star u ⬝ᵥ u) • Matrix.vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneMeanMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
    star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Trace of `A * Matrix.vecMulVec v (star v)` equals the quadratic form `star v ⬝ᵥ (A *ᵥ v)`. -/
theorem trace_mul_vecMulVec_star {m : Type*} [Fintype m]
    (A : Matrix m m ℂ) (v : m → ℂ) :
    Matrix.trace (A * Matrix.vecMulVec v (star v)) = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Non-centrality trace identity for a rank-one mean matrix `rankOneMeanMatrix v u`:
`Matrix.trace (Sigma⁻¹ * (rankOneMeanMatrix v u * (rankOneMeanMatrix v u)ᴴ)) =
  (star u ⬝ᵥ u) * (star v ⬝ᵥ (Sigma⁻¹ *ᵥ v))`. -/
theorem trace_inv_mul_rankOneMeanMatrix_gram {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] (Sigma : Matrix m m ℂ) (v : m → ℂ) (u : N → ℂ) :
    Matrix.trace (Sigma⁻¹ * (rankOneMeanMatrix v u * (rankOneMeanMatrix v u)ᴴ)) =
      (star u ⬝ᵥ u) * (star v ⬝ᵥ (Sigma⁻¹ *ᵥ v)) := by
  rw [rankOneMeanMatrix_mul_conjTranspose, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_vecMulVec_star]

end MomentsAndNoncentrality

/-! ### Section 6: Positive-Definite Non-Central Witness -/

section Witness

/-- Non-degenerate `Fin 2` / `Fin 3` positive-definite complex non-central Wishart witness:
`Sigma₀ = Matrix.of ![![2, I], ![-I, 2]]` is positive definite with inverse
`(1 / 3) • Matrix.of ![![2, -I], ![I, 2]]`,
`v₀ = ![2, 1 + I]` satisfies `0 < (star v₀ ⬝ᵥ (Sigma₀⁻¹ *ᵥ v₀)).re` (with value `16 / 3`),
`u₀ = ![1, I, 2]` gives non-centrality trace `32`, and the exact expectation of
`complexWishartGramMeasure (rankOneMeanMatrix v₀ u₀) Sigma₀` matches
`3 • Sigma₀ + 6 • (v₀ ⊗ star v₀)`. -/
theorem complexWishartGram_finTwo_finThree_witness :
    let Sigma₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, (2 : ℂ)]]
    let v₀ : Fin 2 → ℂ := ![2, 1 + Complex.I]
    let u₀ : Fin 3 → ℂ := ![1, Complex.I, 2]
    let M₀ : Matrix (Fin 2) (Fin 3) ℂ := rankOneMeanMatrix v₀ u₀
    Sigma₀.PosDef ∧
      0 < (star v₀ ⬝ᵥ (Sigma₀⁻¹ *ᵥ v₀)).re ∧
      Matrix.trace (Sigma₀⁻¹ * (M₀ * M₀ᴴ)) = 32 ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 0 0 ∂complexWishartGramMeasure M₀ Sigma₀ = 30) ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 0 1 ∂complexWishartGramMeasure M₀ Sigma₀ =
        12 - 9 * Complex.I) ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 1 0 ∂complexWishartGramMeasure M₀ Sigma₀ =
        12 + 9 * Complex.I) ∧
      (∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 1 1 ∂complexWishartGramMeasure M₀ Sigma₀ = 18) := by
  intro Sigma₀ v₀ u₀ M₀
  have hHerm : Sigma₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sigma₀]
  have hPos : Sigma₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (Sigma₀ *ᵥ x) =
        ((2 * ‖x 0 + (Complex.I / 2) * x 1‖ ^ 2 + (3 / 2 : ℝ) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      refine Complex.ext ?_ ?_
      · simp [Sigma₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply]
        ring
      · simp [Sigma₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
    rw [hquad, Complex.pos_iff]
    refine ⟨?_, (Complex.ofReal_im _).symm⟩
    rw [Complex.ofReal_re]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp only [hx1, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    · have h1 : 0 < ‖x 1‖ := norm_pos_iff.mpr hx1
      positivity
  have hInv : Sigma₀⁻¹ =
      (1 / 3 : ℂ) • Matrix.of ![![(2 : ℂ), -Complex.I], ![Complex.I, (2 : ℂ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sigma₀, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hQuadVal : star v₀ ⬝ᵥ (Sigma₀⁻¹ *ᵥ v₀) = (16 / 3 : ℂ) := by
    rw [hInv]
    simp [v₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.ext_iff]
    norm_num
  have hQuadPos : 0 < (star v₀ ⬝ᵥ (Sigma₀⁻¹ *ᵥ v₀)).re := by
    rw [hQuadVal]
    norm_num
  have hU : star u₀ ⬝ᵥ u₀ = 6 := by
    simp [u₀, dotProduct, Fin.sum_univ_three, Complex.ext_iff]
    norm_num
  have hTr : Matrix.trace (Sigma₀⁻¹ * (M₀ * M₀ᴴ)) = 32 := by
    change Matrix.trace (Sigma₀⁻¹ * (rankOneMeanMatrix v₀ u₀ * (rankOneMeanMatrix v₀ u₀)ᴴ)) = 32
    rw [trace_inv_mul_rankOneMeanMatrix_gram, hU, hQuadVal]
    norm_num
  have hE00 : ∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 0 0 ∂complexWishartGramMeasure M₀ Sigma₀ = 30 := by
    rw [integral_complexWishartGram_apply M₀ hPos.posSemidef 0 0]
    simp only [M₀, rankOneMeanMatrix_mul_conjTranspose, hU, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp [Sigma₀, v₀, Complex.ext_iff]
    norm_num
  have hE01 : ∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 0 1 ∂complexWishartGramMeasure M₀ Sigma₀ =
      12 - 9 * Complex.I := by
    rw [integral_complexWishartGram_apply M₀ hPos.posSemidef 0 1]
    simp only [M₀, rankOneMeanMatrix_mul_conjTranspose, hU, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp [Sigma₀, v₀, Complex.ext_iff]
    norm_num
  have hE10 : ∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 1 0 ∂complexWishartGramMeasure M₀ Sigma₀ =
      12 + 9 * Complex.I := by
    rw [integral_complexWishartGram_apply M₀ hPos.posSemidef 1 0]
    simp only [M₀, rankOneMeanMatrix_mul_conjTranspose, hU, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp [Sigma₀, v₀, Complex.ext_iff]
    norm_num
  have hE11 : ∫ W : Matrix (Fin 2) (Fin 2) ℂ, W 1 1 ∂complexWishartGramMeasure M₀ Sigma₀ = 18 := by
    rw [integral_complexWishartGram_apply M₀ hPos.posSemidef 1 1]
    simp only [M₀, rankOneMeanMatrix_mul_conjTranspose, hU, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp [Sigma₀, v₀, Complex.ext_iff]
    norm_num
  exact ⟨hPos, hQuadPos, hTr, hE00, hE01, hE10, hE11⟩

end Witness

end ProbabilityTheory

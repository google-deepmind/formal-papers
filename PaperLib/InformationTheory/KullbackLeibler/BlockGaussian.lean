module

public import PaperLib.Analysis.Matrix.Fischer
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Block-Partitioned Covariance Matrices, Gaussian Relative Entropy, and Block Mutual Information

For a finite index type `n` partitioned by a map `f : n → ι`, this module develops the
block-diagonal projection `Matrix.blockDiagOfPartition f S` obtained by zeroing all entries outside
the diagonal blocks $f^{-1}(k) \times f^{-1}(k)$, its closed-form Kullback–Leibler divergence
against `ProbabilityTheory.multivariateGaussian`, and the exact mutual information identity between
complementary coordinate blocks of a multivariate Gaussian vector.

## Main declarations

* `Matrix.blockDiagOfPartition`, `Matrix.blockDiagOfPartition_def`,
  `Matrix.blockDiagOfPartition_apply`,
  `Matrix.blockDiagOfPartition_eq_hadamard_blockIndicatorMatrix`,
  `Matrix.blockDiagOfPartition_eq_self_iff`,
  `Matrix.IsHermitian.blockDiagOfPartition`, `Matrix.IsSymm.blockDiagOfPartition`,
  `Matrix.det_blockDiagOfPartition`, `Matrix.PosSemidef.blockDiagOfPartition`,
  `Matrix.PosDef.blockDiagOfPartition`, `Matrix.blockDiagOfPartition_diagonal_mul_mul_diagonal`,
  `Matrix.trace_inv_blockDiagOfPartition_mul`: block-diagonal partition matrix API, determinant,
  positivity preservation, diagonal congruence equivariance, and precision trace identity.
* `Matrix.PosDef.tendsto_eventually_posDef`, `Matrix.PosDef.det_fromBlocks_eq_iff`,
  `Matrix.PosDef.det_eq_prod_submatrix_iff`,
  `Matrix.continuousAt_log_det_blockDiagOfPartition_div`: neighborhood stability of positive
  definiteness, equality characterization in Fischer's and Hadamard–Fischer's inequalities for
  positive-definite matrices, and continuity of the log-determinant gap.
* `InformationTheory.toReal_klDiv_multivariateGaussian_blockDiagOfPartition`,
  `InformationTheory.toReal_klDiv_multivariateGaussian_blockDiagOfPartition_eq_prod`,
  `InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition`,
  `InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff`,
  `InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_diagonal_congruence`:
  closed-form block-diagonal Gaussian relative entropy, vanishing iff off-block covariances
  vanish, and diagonal scale invariance.
* `InformationTheory.mutualInfoRV_sumCompl_multivariateGaussian`,
  `InformationTheory.mutualInfoRV_block_multivariateGaussian`,
  `InformationTheory.toReal_mutualInfoRV_block_multivariateGaussian`,
  `InformationTheory.mutualInfoRV_block_multivariateGaussian_eq_zero_iff_indepFun`:
  exact binary-partition mutual information of a multivariate Gaussian and equivalence between
  vanishing mutual information, block independence, and zero cross-covariance.
* `InformationTheory.blockGaussianWitnessCov`,
  `InformationTheory.posDef_blockGaussianWitnessCov`,
  `InformationTheory.toReal_klDiv_fischerSeparationMatrix_blockDiagOfPartition`,
  `InformationTheory.exists_klDiv_blockDiagOfPartition_pos_and_zero`:
  concrete `Fin 3` separation and zero-divergence witnesses.

## References

* G. Marrelec, A. Giron, *Inferring the finest pattern of mutual independence from data*,
  arXiv:2306.12984 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace ComplexOrder

namespace Matrix

/-! ### 1. Block-diagonal partition projection -/

section BlockDiagOfPartition

/-- The block-diagonal matrix associated to a partition `f : n → ι`, retaining `S i j` when
`f i = f j` and setting off-block entries (`f i ≠ f j`) to `0`. -/
def blockDiagOfPartition {R n ι : Type*} [Zero R] [DecidableEq ι] (f : n → ι)
    (S : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if f i = f j then S i j else 0

/-- Definitional expansion of `Matrix.blockDiagOfPartition`. -/
theorem blockDiagOfPartition_def {R n ι : Type*} [Zero R] [DecidableEq ι] (f : n → ι)
    (S : Matrix n n R) :
    blockDiagOfPartition f S = Matrix.of fun i j ↦ if f i = f j then S i j else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockDiagOfPartition`. -/
@[simp, grind =]
theorem blockDiagOfPartition_apply {R n ι : Type*} [Zero R] [DecidableEq ι] (f : n → ι)
    (S : Matrix n n R) (i j : n) :
    blockDiagOfPartition f S i j = if f i = f j then S i j else 0 := by rfl

/-- `blockDiagOfPartition f S` coincides with the Hadamard product of `S` with the block-partition
indicator matrix `blockIndicatorMatrix R f`. -/
theorem blockDiagOfPartition_eq_hadamard_blockIndicatorMatrix {R n ι : Type*} [MulZeroOneClass R]
    [DecidableEq ι] (f : n → ι) (S : Matrix n n R) :
    blockDiagOfPartition f S = S ⊙ blockIndicatorMatrix R f := by
  ext i j
  simp only [blockDiagOfPartition_apply, hadamard_apply, blockIndicatorMatrix_apply]
  split_ifs <;> simp

/-- `blockDiagOfPartition f S = S` holds if and only if all off-block entries of `S` vanish. -/
theorem blockDiagOfPartition_eq_self_iff {R n ι : Type*} [Zero R] [DecidableEq ι] (f : n → ι)
    (S : Matrix n n R) :
    blockDiagOfPartition f S = S ↔ ∀ i j, f i ≠ f j → S i j = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (congrFun h i) j
    simpa [blockDiagOfPartition_apply, hij] using this.symm
  · ext i j
    simp only [blockDiagOfPartition_apply]
    split_ifs with hij
    · rfl
    · exact (h i j hij).symm

/-- Restricting a Hermitian matrix to diagonal blocks along a partition preserves Hermiticity. -/
theorem IsHermitian.blockDiagOfPartition {R n ι : Type*} [AddMonoid R] [StarAddMonoid R]
    [DecidableEq ι] (f : n → ι) {S : Matrix n n R} (hS : S.IsHermitian) :
    (Matrix.blockDiagOfPartition f S).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, blockDiagOfPartition_apply, blockDiagOfPartition_apply]
  by_cases hij : f i = f j
  · simp [hij, hS.apply i j]
  · have hji : f j ≠ f i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- Restricting a symmetric matrix to diagonal blocks along a partition preserves symmetry. -/
theorem IsSymm.blockDiagOfPartition {R n ι : Type*} [Zero R] [DecidableEq ι] (f : n → ι)
    {S : Matrix n n R} (hS : S.IsSymm) :
    (Matrix.blockDiagOfPartition f S).IsSymm := by
  ext i j
  rw [transpose_apply, blockDiagOfPartition_apply, blockDiagOfPartition_apply]
  by_cases hij : f i = f j
  · simp [hij, hS.apply i j]
  · have hji : f j ≠ f i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- The determinant of `blockDiagOfPartition f S` equals the product of the determinants of its
fiber principal submatrices. -/
theorem det_blockDiagOfPartition {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (f : n → ι) (S : Matrix n n R) :
    (blockDiagOfPartition f S).det =
      ∏ k : ι, (S.submatrix (fun x : {i : n // f i = k} ↦ x.val)
        (fun x : {i : n // f i = k} ↦ x.val)).det := by
  rw [blockDiagOfPartition_eq_hadamard_blockIndicatorMatrix, det_hadamard_blockIndicatorMatrix]

/-- Block-diagonal restriction preserves positive semidefiniteness. -/
theorem PosSemidef.blockDiagOfPartition {𝕜 n ι : Type*} [RCLike 𝕜] [Finite n] [Finite ι]
    [DecidableEq ι] (f : n → ι) {S : Matrix n n 𝕜} (hS : S.PosSemidef) :
    (Matrix.blockDiagOfPartition f S).PosSemidef := by
  rw [blockDiagOfPartition_eq_hadamard_blockIndicatorMatrix]
  exact hS.hadamard (posSemidef_blockIndicatorMatrix 𝕜 f)

/-- Block-diagonal restriction preserves strict positive definiteness. -/
theorem PosDef.blockDiagOfPartition {𝕜 n ι : Type*} [RCLike 𝕜] [Finite n] [Finite ι]
    [DecidableEq ι] (f : n → ι) {S : Matrix n n 𝕜} (hS : S.PosDef) :
    (Matrix.blockDiagOfPartition f S).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let _ : Fintype ι := Fintype.ofFinite ι
  refine (hS.posSemidef.blockDiagOfPartition f).posDef_iff_det_ne_zero.mpr ?_
  rw [det_blockDiagOfPartition]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  exact (hS.submatrix Subtype.val_injective).det_pos.ne'

/-- Block-diagonal projection commutes with left-and-right multiplication by a diagonal matrix. -/
theorem blockDiagOfPartition_diagonal_mul_mul_diagonal {R n ι : Type*} [Semiring R]
    [Fintype n] [DecidableEq n] [DecidableEq ι] (f : n → ι) (d : n → R) (S : Matrix n n R) :
    diagonal d * blockDiagOfPartition f S * diagonal d =
      blockDiagOfPartition f (diagonal d * S * diagonal d) := by
  ext i j
  simp only [Matrix.mul_apply, diagonal_apply, blockDiagOfPartition_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · by_cases h : f i = f j <;> simp [h, mul_assoc]
  · intro k _ hk
    simp [hk.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma blockDiagOfPartition_submatrix_sigmaFiberEquiv {R n ι : Type*} [Zero R]
    [DecidableEq ι] (f : n → ι) (S : Matrix n n R) :
    (blockDiagOfPartition f S).submatrix (Equiv.sigmaFiberEquiv f) (Equiv.sigmaFiberEquiv f) =
      blockDiagonal' fun k : ι ↦
        S.submatrix (fun x : {i : n // f i = k} ↦ x.val) (fun x : {i : n // f i = k} ↦ x.val) := by
  ext ⟨k₁, ⟨i₁, hi₁⟩⟩ ⟨k₂, ⟨i₂, hi₂⟩⟩
  simp only [submatrix_apply, blockDiagOfPartition_apply, Equiv.sigmaFiberEquiv_apply,
    blockDiagonal'_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp [hi₁, hi₂]
  · have hne : f i₁ ≠ f i₂ := by rwa [hi₁, hi₂]
    simp [hk, hne]

private lemma inv_blockDiagonal'_of_isUnit {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {m : ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    (M : ∀ k : ι, Matrix (m k) (m k) R) (hM : ∀ k : ι, IsUnit (M k)) :
    (blockDiagonal' M)⁻¹ = blockDiagonal' fun k : ι ↦ (M k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul]
  have hone : (fun k : ι ↦ M k * (M k)⁻¹) = 1 := funext fun k ↦
    Matrix.mul_nonsing_inv (M k) ((isUnit_iff_isUnit_det (M k)).mp (hM k))
  rw [hone, blockDiagonal'_one]

/-- **Precision-covariance trace identity for block-diagonal projections**: for any
positive-definite real matrix `S : Matrix n n ℝ` and partition `f : n → ι`,
`((blockDiagOfPartition f S)⁻¹ * S).trace = (Fintype.card n : ℝ)`. -/
theorem trace_inv_blockDiagOfPartition_mul {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] [DecidableEq ι] (f : n → ι) {S : Matrix n n ℝ} (hS : S.PosDef) :
    ((blockDiagOfPartition f S)⁻¹ * S).trace = (Fintype.card n : ℝ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : (k : ι) × {i : n // f i = k} ≃ n := Equiv.sigmaFiberEquiv f
  let B := blockDiagOfPartition f S
  let S_blk : ∀ k : ι, Matrix {i : n // f i = k} {i : n // f i = k} ℝ := fun k ↦
    S.submatrix (fun x : {i : n // f i = k} ↦ x.val) (fun x : {i : n // f i = k} ↦ x.val)
  have hB_sub : B.submatrix e e = blockDiagonal' S_blk :=
    blockDiagOfPartition_submatrix_sigmaFiberEquiv f S
  have hS_blk_unit : ∀ k : ι, IsUnit (S_blk k) := fun k ↦
    (hS.submatrix Subtype.val_injective).isUnit
  have hinv_sub : B⁻¹.submatrix e e = blockDiagonal' fun k : ι ↦ (S_blk k)⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv B e e, hB_sub, inv_blockDiagonal'_of_isUnit S_blk hS_blk_unit]
  have hprod_sub : (B⁻¹ * S).submatrix e e = (B⁻¹.submatrix e e) * (S.submatrix e e) :=
    (Matrix.submatrix_mul_equiv B⁻¹ S e e e).symm
  have htrace_sub : ((B⁻¹ * S).submatrix e e).trace = (B⁻¹ * S).trace :=
    e.sum_comp (fun i ↦ (B⁻¹ * S) i i)
  rw [← htrace_sub, hprod_sub, hinv_sub]
  simp only [Matrix.trace, Matrix.diag, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  have hsum : (∑ k : ι, ∑ i : {i : n // f i = k},
      ((blockDiagonal' fun j : ι ↦ (S_blk j)⁻¹) * (S.submatrix e e)) ⟨k, i⟩ ⟨k, i⟩) =
      ∑ k : ι, ((S_blk k)⁻¹ * S_blk k).trace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, blockDiagonal'_apply, submatrix_apply,
      ← Finset.univ_sigma_univ, Finset.sum_sigma]
    rw [Finset.sum_eq_single k]
    · dsimp only [e]
      simp only [↓reduceDIte, cast_eq, Equiv.sigmaFiberEquiv_apply, S_blk, submatrix_apply]
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk']
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have htrace_eq : ∀ k : ι, ((S_blk k)⁻¹ * S_blk k).trace = (Fintype.card {i : n // f i = k} : ℝ) :=
    fun k ↦ by
      have h1 : (S_blk k)⁻¹ * S_blk k = 1 :=
        Matrix.nonsing_inv_mul (S_blk k) ((isUnit_iff_isUnit_det (S_blk k)).mp (hS_blk_unit k))
      rw [h1, Matrix.trace_one]
  calc
    (∑ k : ι, ∑ i : {i : n // f i = k},
        ((blockDiagonal' fun j : ι ↦ (S_blk j)⁻¹) * (S.submatrix e e)) ⟨k, i⟩ ⟨k, i⟩)
        = ∑ k : ι, ((S_blk k)⁻¹ * S_blk k).trace := hsum
    _ = ∑ k : ι, (Fintype.card {i : n // f i = k} : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ htrace_eq k
    _ = ((∑ k : ι, Fintype.card {i : n // f i = k} : ℕ) : ℝ) := by push_cast; rfl
    _ = (Fintype.card n : ℝ) := by
        rw [← Fintype.card_sigma, Fintype.card_congr e]

end BlockDiagOfPartition

/-! ### 2. Positive-definite neighborhood stability and Hadamard–Fischer equality -/

section PosDefEqualityAndContinuity

/-- **Neighborhood stability of positive definiteness**: if `M x → S` along a filter `F` on `X`,
`M x` is eventually Hermitian, and `S` is positive definite, then `M x` is eventually positive
definite. -/
theorem PosDef.tendsto_eventually_posDef {X 𝕜 n : Type*} [RCLike 𝕜] [Finite n] {F : Filter X}
    {M : X → Matrix n n 𝕜} {S : Matrix n n 𝕜} (hS : S.PosDef) (hM : Filter.Tendsto M F (𝓝 S))
    (hHerm : ∀ᶠ x in F, (M x).IsHermitian) :
    ∀ᶠ x in F, (M x).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  have hopen : IsOpen {A : Matrix n n 𝕜 | ∀ v : n → 𝕜, v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ A *ᵥ v)} :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos
  have hmem : S ∈ {A : Matrix n n 𝕜 | ∀ v : n → 𝕜, v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ A *ᵥ v)} :=
    fun _ hv ↦ hS.re_dotProduct_pos hv
  filter_upwards [hHerm, hM.eventually (hopen.mem_nhds hmem)] with x hxH hxPos
  exact PosDef.of_dotProduct_mulVec_pos hxH fun v hv ↦
    RCLike.pos_iff.mpr ⟨hxPos v hv, hxH.im_star_dotProduct_mulVec_self v⟩

private lemma posDef_eq_zero_of_det_add_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A P : Matrix n n 𝕜} (hA : A.PosDef) (hP : P.PosSemidef) (hdet : (A + P).det = A.det) :
    P = 0 := by
  let S := CFC.sqrt A⁻¹
  let N := S * P * S
  have hA_inv : A⁻¹.PosDef := hA.inv
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian
  have hN_psd : N.PosSemidef := by
    simpa only [N, hS_herm.eq] using hP.mul_mul_conjTranspose_same S
  have hN_herm : N.IsHermitian := hN_psd.isHermitian
  have hpencil : (1 + N).det = (1 + A⁻¹ * P).det := by
    have h1 := hA_inv.posSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul P (-1)
    simpa [N, S, Matrix.det_one_add_mul_comm P A⁻¹] using h1
  have hfactor : A + P = A * (1 + A⁻¹ * P) := by
    simp [mul_add, ← Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hdet_1N : (1 + N).det = 1 := by
    have h1 : A.det * (1 + N).det = A.det * 1 := by
      rw [hpencil, ← det_mul, ← hfactor, hdet, mul_one]
    exact mul_left_cancel₀ hA.det_pos.ne' h1
  have h1N_eq : 1 + N = 1 - (-1 : 𝕜) • N := by simp
  rw [h1N_eq, hN_herm.det_one_sub_smul (-1 : 𝕜)] at hdet_1N
  have hprod_re : (∏ j : n, (1 + hN_herm.eigenvalues j)) = 1 := by
    have hcast : ((∏ j : n, (1 + hN_herm.eigenvalues j) : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
      simpa [RCLike.ofReal_prod] using hdet_1N
    exact RCLike.ofReal_injective hcast
  have heig_le : ∀ j : n, 1 + hN_herm.eigenvalues j ≤ 1 := by
    intro j
    have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase j, (1 + hN_herm.eigenvalues i) :=
      Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (hN_psd.eigenvalues_nonneg i)
    have hj_pos : 0 < 1 + hN_herm.eigenvalues j := by
      linarith [hN_psd.eigenvalues_nonneg j]
    have hsplit := Finset.mul_prod_erase Finset.univ (fun i : n ↦ 1 + hN_herm.eigenvalues i)
      (Finset.mem_univ j)
    rw [hprod_re] at hsplit
    nlinarith
  have heig_zero : ∀ j : n, hN_herm.eigenvalues j = 0 := fun j ↦
    le_antisymm (by linarith [heig_le j]) (hN_psd.eigenvalues_nonneg j)
  have hN_zero : N = 0 := by
    rw [hN_herm.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hdiag : diagonal (RCLike.ofReal ∘ hN_herm.eigenvalues) = (0 : Matrix n n 𝕜) := by
      ext i j
      simp [diagonal_apply, heig_zero]
    rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
  have hS_unit : IsUnit S := hA_inv.isStrictlyPositive.isUnit_cfcSqrt A⁻¹
  have hS_mul : S * P = 0 := by
    have h := congrArg (· * S⁻¹) hN_zero
    dsimp only [N] at h
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit),
      Matrix.mul_one, Matrix.zero_mul] at h
  have h2 := congrArg (S⁻¹ * ·) hS_mul
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hS_unit),
    Matrix.one_mul, Matrix.mul_zero] at h2

/-- **Equality case in Fischer's $2 \times 2$ block determinant inequality**: for a
positive-definite Hermitian block matrix $\begin{pmatrix} A & B \\ B^* & D \end{pmatrix} > 0$,
$\det\begin{pmatrix} A & B \\ B^* & D \end{pmatrix} = \det(A)\det(D)$ holds if and only if
the off-diagonal block vanishes ($B = 0$). -/
theorem PosDef.det_fromBlocks_eq_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (h : (fromBlocks A B Bᴴ D).PosDef) :
    (fromBlocks A B Bᴴ D).det = A.det * D.det ↔ B = 0 := by
  refine ⟨fun hdet ↦ ?_, fun hB ↦ by subst hB; simp [det_fromBlocks_zero₂₁]⟩
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hD : D.PosDef := h.submatrix Sum.inr_injective
  cases hA.isUnit.nonempty_invertible
  have hS_psd : (D - Bᴴ * A⁻¹ * B).PosSemidef :=
    h.posSemidef.schur_complement₁₁ hA.inv.isHermitian (by simp)
  have hS_pd : (D - Bᴴ * A⁻¹ * B).PosDef := by
    refine hS_psd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, h0, mul_zero] at hdet
    exact mul_ne_zero hA.det_pos.ne' hD.det_pos.ne' hdet.symm
  have hP_psd : (Bᴴ * A⁻¹ * B).PosSemidef := hA.inv.posSemidef.conjTranspose_mul_mul_same B
  have hdet_add : ((D - Bᴴ * A⁻¹ * B) + Bᴴ * A⁻¹ * B).det = (D - Bᴴ * A⁻¹ * B).det := by
    rw [sub_add_cancel]
    have h1 : A.det * D.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
      rw [← hdet, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact mul_left_cancel₀ hA.det_pos.ne' h1
  have hP_zero : Bᴴ * A⁻¹ * B = 0 := posDef_eq_zero_of_det_add_eq hS_pd hP_psd hdet_add
  have hS_herm : (CFC.sqrt A⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).isHermitian
  have hsq : CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹ = A⁻¹ :=
    CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hgram : (CFC.sqrt A⁻¹ * B)ᴴ * (CFC.sqrt A⁻¹ * B) = 0 := by
    calc (CFC.sqrt A⁻¹ * B)ᴴ * (CFC.sqrt A⁻¹ * B)
        = Bᴴ * (CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹) * B := by
          simp only [conjTranspose_mul, hS_herm.eq, Matrix.mul_assoc]
      _ = Bᴴ * A⁻¹ * B := by rw [hsq]
      _ = 0 := hP_zero
  have hSB_zero : CFC.sqrt A⁻¹ * B = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hgram
  have hS_unit : IsUnit (CFC.sqrt A⁻¹) := hA.inv.isStrictlyPositive.isUnit_cfcSqrt A⁻¹
  have hB_eq := congrArg ((CFC.sqrt A⁻¹)⁻¹ * ·) hSB_zero
  rwa [← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (CFC.sqrt A⁻¹) ((isUnit_iff_isUnit_det _).mp hS_unit),
    Matrix.one_mul, Matrix.mul_zero] at hB_eq

private lemma prod_submatrix_det_eq_ofReal_bg {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] (f : n → ι) {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) :
    (∏ k : ι, (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det) =
      ((∏ k : ι, RCLike.re (A.submatrix (fun x : {i : n // f i = k} ↦ x.val)
        (fun x : {i : n // f i = k} ↦ x.val)).det : ℝ) : 𝕜) := by
  rw [RCLike.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact ((hA.submatrix (fun x : {i : n // f i = k} ↦ x.val)).isHermitian.ofReal_re_det).symm

/-- **Equality case in the general Hadamard–Fischer block partition inequality**: for a
positive-definite matrix $S \in M_{n \times n}(\mathbb{K})$ and partition $f : n \to \iota$,
$\det(S) = \prod_{k \in \iota} \det(S[f^{-1}(k)])$ holds if and only if $S$ is block-diagonal
along $f$ (`∀ i j, f i ≠ f j → S i j = 0`). -/
theorem PosDef.det_eq_prod_submatrix_iff {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (f : n → ι) {S : Matrix n n 𝕜} (hS : S.PosDef) :
    S.det = ∏ k : ι, (S.submatrix (fun x : {i : n // f i = k} ↦ x.val)
      (fun x : {i : n // f i = k} ↦ x.val)).det ↔ ∀ i j, f i ≠ f j → S i j = 0 := by
  refine ⟨fun hdet i₀ j₀ hne ↦ ?_, fun hzero ↦ ?_⟩
  · let k₀ := f i₀
    let p : n → Prop := fun i ↦ f i = k₀
    let e : {i : n // p i} ⊕ {i : n // ¬p i} ≃ n := Equiv.sumCompl p
    let M := S.submatrix e e
    have hM : M.PosDef := hS.submatrix e.injective
    have hM_blk : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ := by
      have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
        ext a b; exact (hM.isHermitian.apply (Sum.inr a) (Sum.inl b)).symm
      simpa only [← h21] using (fromBlocks_toBlocks M).symm
    have hM_fb : (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂).PosDef :=
      hM_blk ▸ hM
    let f₂ : {i : n // ¬p i} → {k : ι // k ≠ k₀} := fun x ↦ ⟨f x.val, x.property⟩
    have hM11 : M.toBlocks₁₁.PosDef := hM.submatrix Sum.inl_injective
    have hM22 : M.toBlocks₂₂.PosDef := hM.submatrix Sum.inr_injective
    have hprod_split :
        (∏ k : ι, (S.submatrix (fun x : {i : n // f i = k} ↦ x.val)
          (fun x : {i : n // f i = k} ↦ x.val)).det) =
          M.toBlocks₁₁.det *
            ∏ k : {k : ι // k ≠ k₀}, (M.toBlocks₂₂.submatrix (fun x : {y // f₂ y = k} ↦ x.val)
              (fun x : {y // f₂ y = k} ↦ x.val)).det := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase k₀)]
      let ek : {k : ι // k ≠ k₀} ≃ {k // k ∈ Finset.univ.erase k₀} :=
        { toFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
          invFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [← ek.prod_comp (fun x : {k // k ∈ Finset.univ.erase k₀} ↦
        (S.submatrix (fun i : {i : n // f i = x.val} ↦ i.val)
          (fun i : {i : n // f i = x.val} ↦ i.val)).det)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      let ex : {y : {i : n // ¬p i} // f₂ y = k} ≃ {i : n // f i = k.val} :=
        { toFun := fun y ↦ ⟨y.val.val, congrArg Subtype.val y.property⟩
          invFun := fun i ↦ ⟨⟨i.val, by dsimp only [p]; rw [i.property]; exact k.property⟩,
              Subtype.ext i.property⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hsub :
          (M.toBlocks₂₂.submatrix (fun x : {y // f₂ y = k} ↦ x.val)
            (fun x : {y // f₂ y = k} ↦ x.val)) =
            (S.submatrix (fun i : {i : n // f i = k.val} ↦ i.val)
              (fun i : {i : n // f i = k.val} ↦ i.val)).submatrix ex ex := by
        ext a b; rfl
      rw [hsub, det_submatrix_equiv_self]
      rfl
    have hM_det : M.det = S.det := det_submatrix_equiv_self e S
    have hM11_pos : 0 < RCLike.re M.toBlocks₁₁.det :=
      RCLike.ofReal_pos.mp (by rw [hM11.isHermitian.ofReal_re_det]; exact hM11.det_pos)
    have hM22_le : RCLike.re M.toBlocks₂₂.det ≤
        RCLike.re (∏ k : {k : ι // k ≠ k₀}, (M.toBlocks₂₂.submatrix
          (fun x : {y // f₂ y = k} ↦ x.val) (fun x : {y // f₂ y = k} ↦ x.val)).det) := by
      rw [prod_submatrix_det_eq_ofReal_bg f₂ hM22.posSemidef, RCLike.ofReal_re]
      exact hM22.posSemidef.re_det_le_prod_re_submatrix f₂
    have hM_le : RCLike.re M.det ≤ RCLike.re M.toBlocks₁₁.det * RCLike.re M.toBlocks₂₂.det :=
      hM.posSemidef.re_det_le_re_det_toBlocks₁₁_mul_re_det_toBlocks₂₂
    have hprod_re : RCLike.re (M.toBlocks₁₁.det *
        ∏ k : {k : ι // k ≠ k₀}, (M.toBlocks₂₂.submatrix
          (fun x : {y // f₂ y = k} ↦ x.val) (fun x : {y // f₂ y = k} ↦ x.val)).det) =
        RCLike.re M.toBlocks₁₁.det *
          RCLike.re (∏ k : {k : ι // k ≠ k₀}, (M.toBlocks₂₂.submatrix
            (fun x : {y // f₂ y = k} ↦ x.val) (fun x : {y // f₂ y = k} ↦ x.val)).det) := by
      nth_rw 1 [← hM11.isHermitian.ofReal_re_det]
      rw [prod_submatrix_det_eq_ofReal_bg f₂ hM22.posSemidef, ← RCLike.ofReal_mul,
        RCLike.ofReal_re, RCLike.ofReal_re]
    have hdet_eq : RCLike.re M.det = RCLike.re M.toBlocks₁₁.det * RCLike.re M.toBlocks₂₂.det := by
      have htop : RCLike.re M.det =
          RCLike.re M.toBlocks₁₁.det *
            RCLike.re (∏ k : {k : ι // k ≠ k₀}, (M.toBlocks₂₂.submatrix
              (fun x : {y // f₂ y = k} ↦ x.val) (fun x : {y // f₂ y = k} ↦ x.val)).det) := by
        rw [hM_det, hdet, hprod_split, hprod_re]
      exact le_antisymm hM_le
        (htop ▸ mul_le_mul_of_nonneg_left hM22_le hM11_pos.le)
    have hfb_det : (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂).det =
        M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
      have hcast :
          ((RCLike.re (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂).det :
            ℝ) : 𝕜) =
          ((RCLike.re M.toBlocks₁₁.det * RCLike.re M.toBlocks₂₂.det : ℝ) : 𝕜) := by
        rw [← hM_blk, hdet_eq]
      rw [hM_fb.isHermitian.ofReal_re_det, RCLike.ofReal_mul,
        hM11.isHermitian.ofReal_re_det, hM22.isHermitian.ofReal_re_det] at hcast
      exact hcast
    have hB12 : M.toBlocks₁₂ = 0 := (hM_fb.det_fromBlocks_eq_iff).mp hfb_det
    have hentry := congrFun (congrFun hB12 ⟨i₀, rfl⟩) ⟨j₀, Ne.symm hne⟩
    simpa [M, e, toBlocks₁₂] using hentry
  · rw [← det_blockDiagOfPartition, (blockDiagOfPartition_eq_self_iff f S).mpr hzero]

/-- **Continuity of the block log-determinant ratio**: around any positive-definite real matrix
`S : Matrix n n ℝ`, `M ↦ Real.log ((blockDiagOfPartition f M).det / M.det)` is continuous. -/
theorem continuousAt_log_det_blockDiagOfPartition_div {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] [DecidableEq ι] (f : n → ι) {S : Matrix n n ℝ} (hS : S.PosDef) :
    ContinuousAt (fun M : Matrix n n ℝ ↦ Real.log ((blockDiagOfPartition f M).det / M.det)) S := by
  have hcont_blk : Continuous (fun M : Matrix n n ℝ ↦ blockDiagOfPartition f M) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [blockDiagOfPartition_apply]
    split_ifs
    · exact continuous_id.matrix_elem i j
    · exact continuous_const
  have hnum : ContinuousAt (fun M : Matrix n n ℝ ↦ (blockDiagOfPartition f M).det) S :=
    hcont_blk.matrix_det.continuousAt
  have hden : ContinuousAt (fun M : Matrix n n ℝ ↦ M.det) S :=
    continuous_id.matrix_det.continuousAt
  have hdiv : ContinuousAt (fun M : Matrix n n ℝ ↦ (blockDiagOfPartition f M).det / M.det) S :=
    hnum.div hden hS.det_pos.ne'
  have hpos : 0 < (blockDiagOfPartition f S).det / S.det :=
    div_pos (hS.blockDiagOfPartition f).det_pos hS.det_pos
  exact (Real.continuousAt_log hpos.ne').comp
    (f := fun M : Matrix n n ℝ ↦ (blockDiagOfPartition f M).det / M.det) hdiv

end PosDefEqualityAndContinuity

end Matrix

namespace InformationTheory

/-! ### 3. Block-diagonal Gaussian relative entropy and scale invariance -/

section BlockGaussianKL

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]

/-- **Closed-form relative entropy to a block-diagonalized Gaussian** (`toReal` form): for any
mean `m : EuclideanSpace ℝ n`, positive-definite covariance matrix `S : Matrix n n ℝ`, and
partition `f : n → ι`,
`(klDiv (multivariateGaussian m S) (multivariateGaussian m (blockDiagOfPartition f S))).toReal =
  2⁻¹ * Real.log ((Matrix.blockDiagOfPartition f S).det / S.det)`. -/
theorem toReal_klDiv_multivariateGaussian_blockDiagOfPartition [Finite ι]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) (f : n → ι) :
    (klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.blockDiagOfPartition f S))).toReal =
      2⁻¹ * Real.log ((Matrix.blockDiagOfPartition f S).det / S.det) := by
  have hB : (Matrix.blockDiagOfPartition f S).PosDef := hS.blockDiagOfPartition f
  rw [toReal_klDiv_multivariateGaussian_same_mean m hS hB,
    Matrix.trace_inv_blockDiagOfPartition_mul f hS]
  ring

/-- **Expanded fiber-determinant form of block-diagonal Gaussian relative entropy** (`toReal` form).
-/
theorem toReal_klDiv_multivariateGaussian_blockDiagOfPartition_eq_prod [Fintype ι]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) (f : n → ι) :
    (klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.blockDiagOfPartition f S))).toReal =
      2⁻¹ * Real.log ((∏ k : ι, (S.submatrix (fun x : {i : n // f i = k} ↦ x.val)
        (fun x : {i : n // f i = k} ↦ x.val)).det) / S.det) := by
  rw [toReal_klDiv_multivariateGaussian_blockDiagOfPartition m hS f,
    Matrix.det_blockDiagOfPartition]

/-- **Extended-nonnegative relative entropy to a block-diagonalized Gaussian**. -/
theorem klDiv_multivariateGaussian_blockDiagOfPartition [Finite ι]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) (f : n → ι) :
    klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.blockDiagOfPartition f S)) =
      ENNReal.ofReal (2⁻¹ * Real.log ((Matrix.blockDiagOfPartition f S).det / S.det)) := by
  have hB : (Matrix.blockDiagOfPartition f S).PosDef := hS.blockDiagOfPartition f
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS hB),
    toReal_klDiv_multivariateGaussian_blockDiagOfPartition m hS f]

/-- **Vanishing characterization of block-diagonal Gaussian relative entropy**: for `S.PosDef`,
`klDiv (multivariateGaussian m S) (multivariateGaussian m (Matrix.blockDiagOfPartition f S)) = 0`
if and only if all off-block covariances vanish (`∀ i j, f i ≠ f j → S i j = 0`). -/
theorem klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff [Finite ι]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosDef) (f : n → ι) :
    klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.blockDiagOfPartition f S)) = 0 ↔
      ∀ i j, f i ≠ f j → S i j = 0 := by
  have hB : (Matrix.blockDiagOfPartition f S).PosDef := hS.blockDiagOfPartition f
  rw [klDiv_eq_zero_iff]
  refine ⟨fun heq ↦ ?_, fun hzero ↦ ?_⟩
  · have hcov := congrArg TauCeti.covMatrix heq
    rw [covMatrix_multivariateGaussian m hS.posSemidef,
      covMatrix_multivariateGaussian m hB.posSemidef] at hcov
    exact (Matrix.blockDiagOfPartition_eq_self_iff f S).mp hcov.symm
  · rw [(Matrix.blockDiagOfPartition_eq_self_iff f S).mpr hzero]

/-- **Scale invariance of block-diagonal Gaussian relative entropy**: under invertible diagonal
congruence `S = diagonal d * R * diagonal d` (`∀ i, d i ≠ 0`),
`klDiv (multivariateGaussian m S) (multivariateGaussian m (blockDiagOfPartition f S))` equals
`klDiv (multivariateGaussian 0 R) (multivariateGaussian 0 (blockDiagOfPartition f R))`. -/
theorem klDiv_multivariateGaussian_blockDiagOfPartition_diagonal_congruence [Finite ι]
    (m : EuclideanSpace ℝ n) {d : n → ℝ} (hd : ∀ i, d i ≠ 0) {R : Matrix n n ℝ}
    (hR : R.PosDef) (f : n → ι) :
    klDiv (multivariateGaussian m (Matrix.diagonal d * R * Matrix.diagonal d))
        (multivariateGaussian m
          (Matrix.blockDiagOfPartition f (Matrix.diagonal d * R * Matrix.diagonal d))) =
      klDiv (multivariateGaussian 0 R)
        (multivariateGaussian 0 (Matrix.blockDiagOfPartition f R)) := by
  rw [← Matrix.blockDiagOfPartition_diagonal_mul_mul_diagonal]
  exact klDiv_multivariateGaussian_diagonal_congruence m hd hR (hR.blockDiagOfPartition f)

end BlockGaussianKL

/-! ### 4. Binary-partition mutual information of multivariate Gaussians -/

section BlockGaussianMutualInformation

private lemma klDiv_map_measurableEquiv_bg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_map_measurableEquiv_prod {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  have hfst : (ρ.map (Prod.map e₁ e₂)).fst = ρ.fst.map e₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst (e₁.measurable.prodMap e₂.measurable),
      show Prod.fst ∘ Prod.map e₁ e₂ = e₁ ∘ Prod.fst from rfl,
      ← Measure.map_map e₁.measurable measurable_fst, ← Measure.fst]
  have hsnd : (ρ.map (Prod.map e₁ e₂)).snd = ρ.snd.map e₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd (e₁.measurable.prodMap e₂.measurable),
      show Prod.snd ∘ Prod.map e₁ e₂ = e₂ ∘ Prod.snd from rfl,
      ← Measure.map_map e₂.measurable measurable_snd, ← Measure.snd]
  rw [mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  exact klDiv_map_measurableEquiv_bg ρ (ρ.fst.prod ρ.snd) (e₁.prodCongr e₂)

private lemma multivariateGaussian_map_linearIsometryEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (m : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef)
    (σ : β ≃ α) :
    (multivariateGaussian m S).map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv =
      multivariateGaussian
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv m)
        (S.submatrix σ σ) := by
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [L.integral_id_map (μ := multivariateGaussian m S),
      integral_id_multivariateGaussian, integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun β ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have hcoord : ∀ b : β, (fun u : EuclideanSpace ℝ β ↦
          ⟪(EuclideanSpace.basisFun β ℝ).toBasis b, u⟫) ∘ L =
          fun x : EuclideanSpace ℝ α ↦ x (σ b) := fun b ↦ by
        ext x
        change ∑ k : β, (L x).ofLp k * (EuclideanSpace.basisFun β ℝ b).ofLp k = x.ofLp (σ b)
        simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_boole,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hcoord i, hcoord j, covariance_eval_multivariateGaussian hS,
        covarianceBilin_multivariateGaussian (hS.submatrix σ)]
      simp
    any_goals exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact L.continuous.aemeasurable
    · exact IsGaussian.memLp_two_id

private lemma map_sumComplEquivProd_multivariateGaussian_blockDiag {n : Type*} [Fintype n]
    [DecidableEq n] (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (p : n → Prop) [DecidablePred p] :
    let B := Matrix.blockDiagOfPartition (fun i ↦ decide (p i)) S
    let e := EuclideanSpace.sumComplEquivProd ℝ p
    (multivariateGaussian m B).map e =
      ((multivariateGaussian m S).map (fun x ↦ (e x).1)).prod
        ((multivariateGaussian m S).map (fun x ↦ (e x).2)) := by
  dsimp only
  let B := Matrix.blockDiagOfPartition (fun i ↦ decide (p i)) S
  let e := EuclideanSpace.sumComplEquivProd ℝ p
  let σ : {i : n // p i} ⊕ {i : n // ¬p i} ≃ n := Equiv.sumCompl p
  let L := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  let π₁ : EuclideanSpace ℝ ({i : n // p i} ⊕ {i : n // ¬p i}) →L[ℝ]
      EuclideanSpace ℝ {i : n // p i} :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ {i : n // p i})
      (EuclideanSpace ℝ {i : n // ¬p i})).comp EuclideanSpace.sumEquivProd.toContinuousLinearMap
  let π₂ : EuclideanSpace ℝ ({i : n // p i} ⊕ {i : n // ¬p i}) →L[ℝ]
      EuclideanSpace ℝ {i : n // ¬p i} :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ {i : n // p i})
      (EuclideanSpace ℝ {i : n // ¬p i})).comp EuclideanSpace.sumEquivProd.toContinuousLinearMap
  have hB_psd : B.PosSemidef := hS.blockDiagOfPartition (fun i ↦ decide (p i))
  have he_eq : (e : EuclideanSpace ℝ n →
      EuclideanSpace ℝ {i : n // p i} × EuclideanSpace ℝ {i : n // ¬p i}) =
      EuclideanSpace.sumEquivProd ∘ L := by
    ext x i <;> simp [e, L, σ, Equiv.piCongrLeft']
  have h1 : (fun x : EuclideanSpace ℝ n ↦ (e x).1) = π₁ ∘ L := by
    ext x i; simp [π₁, e, L, σ, Equiv.piCongrLeft']
  have h2 : (fun x : EuclideanSpace ℝ n ↦ (e x).2) = π₂ ∘ L := by
    ext x i; simp [π₂, e, L, σ, Equiv.piCongrLeft']
  have hind : IndepFun π₁ π₂ (multivariateGaussian (L m) (B.submatrix σ σ)) := by
    refine (indepFun_sumEquivProd_multivariateGaussian_iff (L m) (hB_psd.submatrix σ)).mpr ?_
    ext a b
    simp [B, σ, Matrix.blockDiagOfPartition_apply, a.property, b.property]
  have hprod_B : (multivariateGaussian m B).map e =
      ((multivariateGaussian m B).map (fun x ↦ (e x).1)).prod
        ((multivariateGaussian m B).map (fun x ↦ (e x).2)) := by
    conv_lhs => rw [he_eq]
    rw [h1, h2, ← Measure.map_map (by fun_prop) L.continuous.measurable,
      ← Measure.map_map (by fun_prop) L.continuous.measurable,
      ← Measure.map_map (by fun_prop) L.continuous.measurable,
      multivariateGaussian_map_linearIsometryEquiv m hB_psd σ]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      π₁.continuous.aemeasurable π₂.continuous.aemeasurable).mp hind
  have hmarg1 : (multivariateGaussian m B).map (fun x ↦ (e x).1) =
      (multivariateGaussian m S).map (fun x ↦ (e x).1) := by
    rw [h1, ← Measure.map_map (by fun_prop) L.continuous.measurable,
      ← Measure.map_map (by fun_prop) L.continuous.measurable,
      multivariateGaussian_map_linearIsometryEquiv m hB_psd σ,
      multivariateGaussian_map_linearIsometryEquiv m hS σ]
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [π₁.integral_id_map, π₁.integral_id_map,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian]
      all_goals exact IsGaussian.integrable_id
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun {i : n // p i} ℝ).toBasis fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov, covariance_map, covariance_map]
      · have hcoord : ∀ a : {i : n // p i},
            (fun u : EuclideanSpace ℝ {i : n // p i} ↦
              ⟪(EuclideanSpace.basisFun {i : n // p i} ℝ).toBasis a, u⟫) ∘ π₁ =
            fun y ↦ y (Sum.inl a) := fun a ↦ by ext y; simp [π₁, PiLp.inner_apply]
        simp_rw [hcoord, covariance_eval_multivariateGaussian (hB_psd.submatrix σ),
          covariance_eval_multivariateGaussian (hS.submatrix σ)]
        simp [B, σ, Matrix.blockDiagOfPartition_apply, i.property, j.property]
      any_goals exact Continuous.aestronglyMeasurable (by fun_prop)
      any_goals exact π₁.continuous.aemeasurable
      all_goals exact IsGaussian.memLp_two_id
  have hmarg2 : (multivariateGaussian m B).map (fun x ↦ (e x).2) =
      (multivariateGaussian m S).map (fun x ↦ (e x).2) := by
    rw [h2, ← Measure.map_map (by fun_prop) L.continuous.measurable,
      ← Measure.map_map (by fun_prop) L.continuous.measurable,
      multivariateGaussian_map_linearIsometryEquiv m hB_psd σ,
      multivariateGaussian_map_linearIsometryEquiv m hS σ]
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [π₂.integral_id_map, π₂.integral_id_map,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian]
      all_goals exact IsGaussian.integrable_id
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun {i : n // ¬p i} ℝ).toBasis fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov, covariance_map, covariance_map]
      · have hcoord : ∀ a : {i : n // ¬p i},
            (fun u : EuclideanSpace ℝ {i : n // ¬p i} ↦
              ⟪(EuclideanSpace.basisFun {i : n // ¬p i} ℝ).toBasis a, u⟫) ∘ π₂ =
            fun y ↦ y (Sum.inr a) := fun a ↦ by ext y; simp [π₂, PiLp.inner_apply]
        simp_rw [hcoord, covariance_eval_multivariateGaussian (hB_psd.submatrix σ),
          covariance_eval_multivariateGaussian (hS.submatrix σ)]
        simp [B, σ, Matrix.blockDiagOfPartition_apply, i.property, j.property]
      any_goals exact Continuous.aestronglyMeasurable (by fun_prop)
      any_goals exact π₂.continuous.aemeasurable
      all_goals exact IsGaussian.memLp_two_id
  rw [hprod_B, hmarg1, hmarg2]

/-- **Binary-partition mutual information of a multivariate Gaussian** (predicate splitting form):
splitting `EuclideanSpace ℝ n` along `p : n → Prop` via `EuclideanSpace.sumComplEquivProd ℝ p`,
the mutual information between the `p`-block and `(¬ p)`-block equals the Kullback–Leibler
divergence against the two-block diagonalized Gaussian. -/
theorem mutualInfoRV_sumCompl_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (m : EuclideanSpace ℝ n) {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (p : n → Prop) [DecidablePred p] :
    mutualInfoRV (fun x : EuclideanSpace ℝ n ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).1)
        (fun x : EuclideanSpace ℝ n ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).2)
        (multivariateGaussian m S) =
      klDiv (multivariateGaussian m S)
        (multivariateGaussian m (Matrix.blockDiagOfPartition (fun i ↦ decide (p i)) S)) := by
  let e : EuclideanSpace ℝ n ≃ᵐ
      EuclideanSpace ℝ {i : n // p i} × EuclideanSpace ℝ {i : n // ¬p i} :=
    (EuclideanSpace.sumComplEquivProd ℝ p).toHomeomorph.toMeasurableEquiv
  have hfst : ((multivariateGaussian m S).map e).fst =
      (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).1) := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    rfl
  have hsnd : ((multivariateGaussian m S).map e).snd =
      (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).2) := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    rfl
  have hB_map : (multivariateGaussian m
      (Matrix.blockDiagOfPartition (fun i ↦ decide (p i)) S)).map e =
      ((multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).1)).prod
        ((multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).2)) :=
    map_sumComplEquivProd_multivariateGaussian_blockDiag m hS p
  rw [mutualInfoRV_def]
  change mutualInfo ((multivariateGaussian m S).map e) = _
  rw [mutualInfo_def, hfst, hsnd, ← hB_map, klDiv_map_measurableEquiv_bg]

/-- **Binary-partition mutual information of a multivariate Gaussian** (`Finset` restriction form):
for `s : Finset n`, the mutual information between the coordinate restrictions
`X_s x := EuclideanSpace.restrict₂ (Finset.subset_univ s) x` and
`X_sc x := EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x` under `multivariateGaussian m S`
equals `klDiv (multivariateGaussian m S)` against
`multivariateGaussian m (Matrix.blockDiagOfPartition (fun i ↦ decide (i.1 ∈ s)) S)`. -/
theorem mutualInfoRV_block_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (m : EuclideanSpace ℝ ↥(Finset.univ : Finset n))
    {S : Matrix ↥(Finset.univ : Finset n) ↥(Finset.univ : Finset n) ℝ} (hS : S.PosSemidef)
    (s : Finset n) :
    mutualInfoRV (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ s) x)
        (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x)
        (multivariateGaussian m S) =
      klDiv (multivariateGaussian m S)
        (multivariateGaussian m
          (Matrix.blockDiagOfPartition
            (fun i : ↥(Finset.univ : Finset n) ↦ decide (i.val ∈ s)) S)) := by
  let p : ↥(Finset.univ : Finset n) → Prop := fun i ↦ i.val ∈ s
  let σ₁ : {i : ↥(Finset.univ : Finset n) // p i} ≃ ↥s :=
    { toFun := fun i ↦ ⟨i.val.val, i.property⟩
      invFun := fun i ↦ ⟨⟨i.val, Finset.mem_univ _⟩, i.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let σ₂ : {i : ↥(Finset.univ : Finset n) // ¬p i} ≃ ↥sᶜ :=
    { toFun := fun i ↦ ⟨i.val.val, Finset.mem_compl.mpr i.property⟩
      invFun := fun i ↦ ⟨⟨i.val, Finset.mem_univ _⟩, Finset.mem_compl.mp i.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let e₁ : EuclideanSpace ℝ {i : ↥(Finset.univ : Finset n) // p i} ≃ᵐ EuclideanSpace ℝ ↥s :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₁).toHomeomorph.toMeasurableEquiv
  let e₂ : EuclideanSpace ℝ {i : ↥(Finset.univ : Finset n) // ¬p i} ≃ᵐ EuclideanSpace ℝ ↥sᶜ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ₂).toHomeomorph.toMeasurableEquiv
  have hcomp₁ : (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
      EuclideanSpace.restrict₂ (Finset.subset_univ s) x) =
      e₁ ∘ (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).1) := by
    ext x i
    simp [e₁, σ₁, Equiv.piCongrLeft', EuclideanSpace.restrict₂_apply]
  have hcomp₂ : (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
      EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x) =
      e₂ ∘ (fun x ↦ (EuclideanSpace.sumComplEquivProd ℝ p x).2) := by
    ext x i
    simp [e₂, σ₂, Equiv.piCongrLeft', EuclideanSpace.restrict₂_apply]
  have hmap : ((multivariateGaussian m S).map fun x ↦
      (EuclideanSpace.restrict₂ (Finset.subset_univ s) x,
       EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x)) =
      ((multivariateGaussian m S).map fun x ↦
        ((EuclideanSpace.sumComplEquivProd ℝ p x).1,
         (EuclideanSpace.sumComplEquivProd ℝ p x).2)).map (Prod.map e₁ e₂) := by
    rw [Measure.map_map (e₁.measurable.prodMap e₂.measurable) (by fun_prop)]
    congr 1
    funext x
    exact Prod.ext (congrFun hcomp₁ x) (congrFun hcomp₂ x)
  rw [mutualInfoRV_def, hmap, mutualInfo_map_measurableEquiv_prod, ← mutualInfoRV_def,
    mutualInfoRV_sumCompl_multivariateGaussian m hS p]

/-- **Closed-form real mutual information between complementary Gaussian coordinate blocks**:
for positive-definite `S`,
`(mutualInfoRV X_s X_sc (multivariateGaussian m S)).toReal =
  2⁻¹ * Real.log ((Matrix.blockDiagOfPartition (fun i ↦ decide (i.1 ∈ s)) S).det / S.det)`. -/
theorem toReal_mutualInfoRV_block_multivariateGaussian {n : Type*} [Fintype n] [DecidableEq n]
    (m : EuclideanSpace ℝ ↥(Finset.univ : Finset n))
    {S : Matrix ↥(Finset.univ : Finset n) ↥(Finset.univ : Finset n) ℝ} (hS : S.PosDef)
    (s : Finset n) :
    (mutualInfoRV (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ s) x)
        (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x)
        (multivariateGaussian m S)).toReal =
      2⁻¹ * Real.log
        ((Matrix.blockDiagOfPartition
          (fun i : ↥(Finset.univ : Finset n) ↦ decide (i.val ∈ s)) S).det / S.det) := by
  rw [mutualInfoRV_block_multivariateGaussian m hS.posSemidef s,
    toReal_klDiv_multivariateGaussian_blockDiagOfPartition m hS]

/-- **Gibbs independence characterization for complementary Gaussian coordinate blocks**: for a
positive-definite covariance matrix `S`, `X_s` and `X_sc` are independent under
`multivariateGaussian m S` if and only if all cross-block covariances `S i j` (`i ∈ s`, `j ∉ s`)
vanish. -/
theorem mutualInfoRV_block_multivariateGaussian_eq_zero_iff_indepFun {n : Type*} [Fintype n]
    [DecidableEq n] (m : EuclideanSpace ℝ ↥(Finset.univ : Finset n))
    {S : Matrix ↥(Finset.univ : Finset n) ↥(Finset.univ : Finset n) ℝ} (hS : S.PosDef)
    (s : Finset n) :
    (IndepFun (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ s) x)
        (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset n) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x)
        (multivariateGaussian m S)) ↔
      ∀ i : ↥(Finset.univ : Finset n), i.val ∈ s →
        ∀ j : ↥(Finset.univ : Finset n), j.val ∉ s → S i j = 0 := by
  rw [← mutualInfoRV_eq_zero_iff_indepFun (by fun_prop) (by fun_prop),
    mutualInfoRV_block_multivariateGaussian m hS.posSemidef s,
    klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff m hS]
  refine ⟨fun h i hi j hj ↦ h i j (by simp [hi, hj]), fun h i j hij ↦ ?_⟩
  by_cases hi : i.val ∈ s
  · have hj : j.val ∉ s := by
      intro hjs
      exact hij (by simp [hi, hjs])
    exact h i hi j hj
  · have hj : j.val ∈ s := by
      by_contra hjs
      exact hij (by simp [hi, hjs])
    rw [← hS.isHermitian.apply i j, star_trivial]
    exact h j hj i hi

end BlockGaussianMutualInformation

/-! ### 5. Domain-authentic non-vacuity and strict separation witnesses -/

section BlockGaussianWitnesses

/-- A positive-definite $3 \times 3$ block-diagonal covariance matrix on `Fin 3` with blocks
`{0, 1}` and `{2}`:
$\begin{pmatrix} 2 & 1 & 0 \\ 1 & 2 & 0 \\ 0 & 0 & 2 \end{pmatrix}$. -/
def blockGaussianWitnessCov (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.blockDiagOfPartition (![0, 0, 1] : Fin 3 → Fin 2) (Matrix.fischerSeparationMatrix 𝕜)

/-- Definitional expansion of `blockGaussianWitnessCov`. -/
theorem blockGaussianWitnessCov_def (𝕜 : Type*) [RCLike 𝕜] :
    blockGaussianWitnessCov 𝕜 =
      Matrix.blockDiagOfPartition (![0, 0, 1] : Fin 3 → Fin 2)
        (Matrix.fischerSeparationMatrix 𝕜) := (rfl)

/-- `blockGaussianWitnessCov 𝕜` is strictly positive definite. -/
theorem posDef_blockGaussianWitnessCov (𝕜 : Type*) [RCLike 𝕜] :
    (blockGaussianWitnessCov 𝕜).PosDef :=
  (Matrix.posDef_fischerSeparationMatrix 𝕜).blockDiagOfPartition (![0, 0, 1] : Fin 3 → Fin 2)

/-- Exact block-diagonal Gaussian relative entropy on `Matrix.fischerSeparationMatrix ℝ` under the
partition `{0, 1} ⊔ {2}`: `2⁻¹ * Real.log (3 / 2) > 0`. -/
theorem toReal_klDiv_fischerSeparationMatrix_blockDiagOfPartition (m : EuclideanSpace ℝ (Fin 3)) :
    (klDiv (multivariateGaussian m (Matrix.fischerSeparationMatrix ℝ))
        (multivariateGaussian m
          (Matrix.blockDiagOfPartition (![0, 0, 1] : Fin 3 → Fin 2)
            (Matrix.fischerSeparationMatrix ℝ)))).toReal =
      2⁻¹ * Real.log (3 / 2) := by
  let f : Fin 3 → Fin 2 := ![0, 0, 1]
  have hpd := Matrix.posDef_fischerSeparationMatrix ℝ
  have hdetA : (Matrix.fischerSeparationMatrix ℝ).det = 4 :=
    Matrix.det_fischerSeparationMatrix ℝ
  have hdetB : (Matrix.blockDiagOfPartition f (Matrix.fischerSeparationMatrix ℝ)).det = 6 := by
    rw [Matrix.det_blockDiagOfPartition]
    exact (Matrix.fischerSeparationMatrix_strict_bounds ℝ).2.2.1
  rw [toReal_klDiv_multivariateGaussian_blockDiagOfPartition m hpd f, hdetA, hdetB]
  norm_num

/-- **Strict separation and zero-divergence non-vacuity witness** on `EuclideanSpace ℝ (Fin 3)`:
exhibits both a coupled positive-definite Gaussian with strictly positive block-diagonal KL
divergence `2⁻¹ * log(3/2) > 0` and a genuinely block-diagonal positive-definite Gaussian with
zero KL divergence. -/
theorem exists_klDiv_blockDiagOfPartition_pos_and_zero :
    let f : Fin 3 → Fin 2 := ![0, 0, 1]
    (∃ S : Matrix (Fin 3) (Fin 3) ℝ, S.PosDef ∧
      0 < klDiv (multivariateGaussian 0 S)
        (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S)) ∧
      klDiv (multivariateGaussian 0 S)
        (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S)) < ∞) ∧
    (∃ S₀ : Matrix (Fin 3) (Fin 3) ℝ, S₀.PosDef ∧ S₀ ≠ 1 ∧
      klDiv (multivariateGaussian 0 S₀)
        (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S₀)) = 0) := by
  dsimp only
  let f : Fin 3 → Fin 2 := ![0, 0, 1]
  let S := Matrix.fischerSeparationMatrix ℝ
  let S₀ := blockGaussianWitnessCov ℝ
  have hS : S.PosDef := Matrix.posDef_fischerSeparationMatrix ℝ
  have hB : (Matrix.blockDiagOfPartition f S).PosDef := hS.blockDiagOfPartition f
  have hfin : klDiv (multivariateGaussian 0 S)
      (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S)) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top hS hB
  have hpos : 0 < klDiv (multivariateGaussian 0 S)
      (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S)) := by
    rw [pos_iff_ne_zero, ne_eq, klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff 0 hS f]
    intro hall
    have h02 := hall 0 2 (by decide)
    simp [S, Matrix.fischerSeparationMatrix_apply] at h02
  have hne1 : S₀ ≠ 1 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [S₀, blockGaussianWitnessCov_def, Matrix.blockDiagOfPartition_apply,
      Matrix.fischerSeparationMatrix_apply] at h00
  have hzero : klDiv (multivariateGaussian 0 S₀)
      (multivariateGaussian 0 (Matrix.blockDiagOfPartition f S₀)) = 0 := by
    rw [klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff 0
      (posDef_blockGaussianWitnessCov ℝ) f]
    intro i j hij
    rw [blockGaussianWitnessCov_def, Matrix.blockDiagOfPartition_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  exact ⟨⟨S, hS, hpos, hfin.lt_top⟩, ⟨S₀, posDef_blockGaussianWitnessCov ℝ, hne1, hzero⟩⟩

end BlockGaussianWitnesses

end InformationTheory

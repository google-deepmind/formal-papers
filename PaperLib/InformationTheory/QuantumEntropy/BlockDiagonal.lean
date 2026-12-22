module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Matrix.Entropy

import PaperLib.Analysis.Matrix.SpectralFunction
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Von Neumann Entropy of Diagonal, Block-Diagonal, and Two-by-Two Hermitian Matrices

For finite-dimensional matrix algebras `Matrix n n 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
establishes density-matrix characterizations and exact von Neumann entropy formulas for
`Matrix.diagonal`, unitary eigenbasis factorizations `U * Matrix.diagonal lam * Uᴴ`, block-diagonal
matrices `Matrix.blockDiagonal`, direct-sum block matrices `Matrix.fromBlocks A 0 0 D`, and
two-by-two Hermitian matrices.

## Main declarations

- `Matrix.isDensityMatrix_diagonal_iff`, `Matrix.vonNeumannEntropy_diagonal`,
  `Matrix.isDensityMatrix_conj_diagonal_iff`,
  `Matrix.vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal`.
- `Matrix.IsHermitian.blockDiagonal`, `Matrix.isDensityMatrix_blockDiagonal_iff`,
  `Matrix.IsHermitian.cfc_blockDiagonal`, `Matrix.IsHermitian.vonNeumannEntropy_blockDiagonal`.
- `Matrix.isDensityMatrix_fromBlocks_zero_iff`,
  `Matrix.IsHermitian.vonNeumannEntropy_fromBlocks_zero`.
- `Matrix.twoByTwoHermitian`, `Matrix.isHermitian_twoByTwoHermitian`,
  `Matrix.vonNeumannEntropy_twoByTwoHermitian_eq_diag`.

## References

* Yingcheng Li, *Characterizing the ambiguity in topological entanglement entropy*,
  arXiv:2311.17569 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Diagonal Matrices and Unitary Eigenbasis Factorizations -/

section Diagonal

variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

private lemma isHermitian_diagonal_ofReal (d : n → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1; simp
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · simp

variable [Fintype n]

private lemma cfc_diagonal_ofReal (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : 𝕜)) = Matrix.diagonal fun i ↦ (f (d i) : 𝕜) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun n 𝕜).toBasis.ext fun k ↦ ?_)
  have heig :
      toEuclideanLin (Matrix.diagonal fun i ↦ (d i : 𝕜)) (EuclideanSpace.basisFun n 𝕜 k) =
        (d k : 𝕜) • EuclideanSpace.basisFun n 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [(isHermitian_diagonal_ofReal d).toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- A real diagonal matrix `Matrix.diagonal (fun i ↦ (d i : 𝕜))` is a density matrix if and only
if every diagonal entry is nonnegative and their sum equals `1`. -/
theorem isDensityMatrix_diagonal_iff {d : n → ℝ} :
    (Matrix.diagonal fun i ↦ (d i : 𝕜)).IsDensityMatrix ↔ (∀ i, 0 ≤ d i) ∧ ∑ i, d i = 1 := by
  rw [isDensityMatrix_iff, posSemidef_diagonal_iff, trace_diagonal, ← RCLike.ofReal_sum,
    ← RCLike.ofReal_one, RCLike.ofReal_inj]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, h2⟩⟩
  · have hi := h1 i
    rw [RCLike.nonneg_iff] at hi
    simpa using hi.1
  · rw [RCLike.nonneg_iff]
    exact ⟨by simpa using h1 i, by simp⟩

/-- The von Neumann entropy of a real diagonal matrix `Matrix.diagonal (fun i ↦ (d i : 𝕜))` equals
`∑ i, Real.negMulLog (d i)`. -/
@[simp]
theorem vonNeumannEntropy_diagonal (d : n → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : 𝕜)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  rw [vonNeumannEntropy_def, cfc_diagonal_ofReal, trace_diagonal, ← RCLike.ofReal_sum,
    RCLike.ofReal_re]

/-- If `U : Matrix m n 𝕜` is an isometry (`Uᴴ * U = 1`), then `U * diagonal lam * Uᴴ` is a
density matrix if and only if every `lam i` is nonnegative and `∑ i, lam i = 1`. -/
theorem isDensityMatrix_conj_diagonal_iff {m : Type*} [Fintype m]
    {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) {lam : n → ℝ} :
    (U * Matrix.diagonal (fun i ↦ (lam i : 𝕜)) * Uᴴ).IsDensityMatrix ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 := by
  rw [isDensityMatrix_conj_iff_of_conjTranspose_mul_self hU, isDensityMatrix_diagonal_iff]

/-- If `U : Matrix m n 𝕜` satisfies `Uᴴ * U = 1`, then the von Neumann entropy of
`U * diagonal lam * Uᴴ` is `∑ i, Real.negMulLog (lam i)`. -/
theorem vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal
    {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m n 𝕜} (hU : Uᴴ * U = 1) (lam : n → ℝ) :
    (U * Matrix.diagonal (fun i ↦ (lam i : 𝕜)) * Uᴴ).vonNeumannEntropy =
      ∑ i, Real.negMulLog (lam i) := by
  rw [vonNeumannEntropy_conj_of_conjTranspose_mul_self hU, vonNeumannEntropy_diagonal]

end Diagonal

/-! ### Block-Diagonal and Direct-Sum Matrices -/

section BlockDiagonal

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [DecidableEq ι]

/-- A block-diagonal matrix `Matrix.blockDiagonal B` is Hermitian whenever every block `B i` is
Hermitian. -/
theorem IsHermitian.blockDiagonal {B : ι → Matrix κ κ 𝕜} (hB : ∀ i, (B i).IsHermitian) :
    (Matrix.blockDiagonal B).IsHermitian := by
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [conjTranspose_apply, blockDiagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1
    exact congrFun (congrFun (hB _) j₁) j₂
  · exact (h2 h1.symm).elim
  · exact (h1 h2.symm).elim
  · simp

variable [Fintype ι] [Fintype κ]

/-- A block-diagonal matrix `Matrix.blockDiagonal B` is a density matrix if and only if each block
`B i` is positive semidefinite and the sum of block traces equals `1`. -/
theorem isDensityMatrix_blockDiagonal_iff {B : ι → Matrix κ κ 𝕜} :
    (Matrix.blockDiagonal B).IsDensityMatrix ↔
      (∀ i, (B i).PosSemidef) ∧ ∑ i, (B i).trace = 1 := by
  classical
  rw [isDensityMatrix_iff, Matrix.trace_blockDiagonal]
  refine ⟨fun ⟨hpsd, htr⟩ ↦ ⟨fun i ↦ ?_, htr⟩, fun ⟨hB, htr⟩ ↦ ⟨?_, htr⟩⟩
  · rw [posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · ext j₁ j₂
      have h := congrFun (congrFun hpsd.1 (j₁, i)) (j₂, i)
      simpa [conjTranspose_apply, blockDiagonal_apply] using h
    · let w : κ × ι → 𝕜 := fun p ↦ if p.2 = i then v p.1 else 0
      have hw := hpsd.2 w
      have heq :
          star w ⬝ᵥ (Matrix.blockDiagonal B).mulVec w = star v ⬝ᵥ (B i).mulVec v := by
        simp only [w, dotProduct, mulVec, Pi.star_apply, blockDiagonal_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_comm, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'; simp [hi']
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro i' _ hi'; simp [hi']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rwa [heq] at hw
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨IsHermitian.blockDiagonal fun i ↦ (hB i).isHermitian, fun x ↦ ?_⟩
    have hsum :
        star x ⬝ᵥ (Matrix.blockDiagonal B).mulVec x =
          ∑ i : ι, star (fun j : κ ↦ x (j, i)) ⬝ᵥ (B i).mulVec (fun j : κ ↦ x (j, i)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, blockDiagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Finset.sum_comm]
      simp
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg _

variable [DecidableEq κ]

/-- Continuous functional calculus commutes with `Matrix.blockDiagonal` for Hermitian blocks
whenever `f 0 = 0`. -/
theorem IsHermitian.cfc_blockDiagonal {f : ℝ → ℝ} (hf0 : f 0 = 0) {B : ι → Matrix κ κ 𝕜}
    (hB : ∀ i, (B i).IsHermitian) :
    cfc f (Matrix.blockDiagonal B) = Matrix.blockDiagonal fun i ↦ cfc f (B i) := by
  let U : ι → Matrix κ κ 𝕜 := fun i ↦ ((hB i).eigenvectorUnitary : Matrix κ κ 𝕜)
  have hU : ∀ i, (U i)ᴴ * U i = 1 := fun i ↦ Unitary.coe_star_mul_self (hB i).eigenvectorUnitary
  have hB_i_eq : ∀ i,
      B i = U i * Matrix.diagonal (RCLike.ofReal ∘ (hB i).eigenvalues) * (U i)ᴴ := fun i ↦ by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      (hB i).spectral_theorem
  let W : Matrix (κ × ι) (κ × ι) 𝕜 := Matrix.blockDiagonal U
  have hW : Wᴴ * W = 1 := by
    ext p q
    rcases p with ⟨j₁, i₁⟩
    rcases q with ⟨j₂, i₂⟩
    simp only [W, Matrix.mul_apply, conjTranspose_apply, blockDiagonal_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      have hUi := congrFun (congrFun (hU i₁) j₁) j₂
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hUi
      rw [Finset.sum_comm, Finset.sum_eq_single i₁]
      · simpa using hUi
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    · simp only [hi, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases hi' : i' = i₂
      · subst hi'; simp [Ne.symm hi]
      · simp [hi']
  have hB_eq :
      Matrix.blockDiagonal B =
        W * (Matrix.diagonal fun p : κ × ι ↦ ((hB p.2).eigenvalues p.1 : 𝕜)) * Wᴴ := by
    ext p q
    rcases p with ⟨j₁, i₁⟩
    rcases q with ⟨j₂, i₂⟩
    simp only [W, Matrix.mul_apply, conjTranspose_apply, blockDiagonal_apply, diagonal_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      have hbi := congrFun (congrFun (hB_i_eq i₁) j₁) j₂
      simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Function.comp_apply] at hbi
      simp only [↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_eq_single i₁]
      · simp only [↓reduceIte]
        refine Eq.trans hbi ?_
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        rw [Finset.sum_comm, Finset.sum_eq_single i₁]
        · simp
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro h; exact (h (Finset.mem_univ i₁)).elim
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    · simp only [hi, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases hi' : i' = i₁
      · subst hi'; simp [Ne.symm hi]
      · rw [mul_eq_zero]
        left
        refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ ?_
        split_ifs with h1 h2 <;> simp_all
  rw [hB_eq, cfc_conj_of_conjTranspose_mul_self hW hf0,
    cfc_diagonal_ofReal (fun p : κ × ι ↦ (hB p.2).eigenvalues p.1) f]
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [W, Matrix.mul_apply, conjTranspose_apply, blockDiagonal_apply, diagonal_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte]
    have hcfc_i : cfc f (B i₁) =
        U i₁ * Matrix.diagonal (fun k ↦ (f ((hB i₁).eigenvalues k) : 𝕜)) * (U i₁)ᴴ := by
      conv_lhs => rw [hB_i_eq i₁]
      rw [cfc_conj_of_conjTranspose_mul_self (hU i₁) hf0]
      exact congrArg (fun M ↦ U i₁ * M * (U i₁)ᴴ)
        (cfc_diagonal_ofReal (hB i₁).eigenvalues f)
    have hci := congrFun (congrFun hcfc_i j₁) j₂
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] at hci
    rw [Finset.sum_comm, Finset.sum_eq_single i₁]
    · simp only [↓reduceIte]
      refine Eq.trans ?_ hci.symm
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [Finset.sum_comm, Finset.sum_eq_single i₁]
      · simp
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro h; exact (h (Finset.mem_univ i₁)).elim
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
    by_cases hi' : i' = i₁
    · subst hi'; simp [Ne.symm hi]
    · rw [mul_eq_zero]
      left
      refine Finset.sum_eq_zero fun x₁ _ ↦ Finset.sum_eq_zero fun x₂ _ ↦ ?_
      split_ifs with h1 h2 <;> simp_all

/-- The von Neumann entropy of a block-diagonal Hermitian matrix `Matrix.blockDiagonal B` equals
the sum of the von Neumann entropies of its diagonal blocks `∑ i, (B i).vonNeumannEntropy`. -/
theorem IsHermitian.vonNeumannEntropy_blockDiagonal {B : ι → Matrix κ κ 𝕜}
    (hB : ∀ i, (B i).IsHermitian) :
    (Matrix.blockDiagonal B).vonNeumannEntropy = ∑ i, (B i).vonNeumannEntropy := by
  simp only [vonNeumannEntropy_def, IsHermitian.cfc_blockDiagonal Real.negMulLog_zero hB,
    Matrix.trace_blockDiagonal, map_sum]

end BlockDiagonal

section FromBlocks

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma trace_fromBlocks_zero (A : Matrix m m 𝕜) (D : Matrix n n 𝕜) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- A direct-sum block matrix `Matrix.fromBlocks A 0 0 D` is a density matrix if and only if both
diagonal blocks `A` and `D` are positive semidefinite and `A.trace + D.trace = 1`. -/
theorem isDensityMatrix_fromBlocks_zero_iff {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} :
    (Matrix.fromBlocks A 0 0 D).IsDensityMatrix ↔
      A.PosSemidef ∧ D.PosSemidef ∧ A.trace + D.trace = 1 := by
  rw [isDensityMatrix_iff, trace_fromBlocks_zero]
  refine ⟨fun ⟨hpsd, htr⟩ ↦ ⟨?_, ?_, htr⟩, fun ⟨hA, hD, htr⟩ ↦ ⟨?_, htr⟩⟩
  · rw [posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
    refine ⟨(isHermitian_fromBlocks_iff.mp hpsd.1).1, fun v ↦ ?_⟩
    have hw := hpsd.2 (Sum.elim v 0)
    simpa [fromBlocks_mulVec, dotProduct] using hw
  · rw [posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
    refine ⟨(isHermitian_fromBlocks_iff.mp hpsd.1).2.2.2, fun v ↦ ?_⟩
    have hw := hpsd.2 (Sum.elim 0 v)
    simpa [fromBlocks_mulVec, dotProduct] using hw
  · rw [posSemidef_iff_dotProduct_mulVec] at hA hD ⊢
    refine ⟨IsHermitian.fromBlocks hA.1 (by simp) hD.1, fun x ↦ ?_⟩
    have h1 := hA.2 (x ∘ Sum.inl)
    have h2 := hD.2 (x ∘ Sum.inr)
    have hsum :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D).mulVec x =
          star (x ∘ Sum.inl) ⬝ᵥ A.mulVec (x ∘ Sum.inl) +
            star (x ∘ Sum.inr) ⬝ᵥ D.mulVec (x ∘ Sum.inr) := by
      simp [Fintype.sum_sum_type, dotProduct, mulVec, fromBlocks]
    rw [hsum]
    exact add_nonneg h1 h2

/-- The von Neumann entropy of a block-diagonal direct sum `Matrix.fromBlocks A 0 0 D` of
Hermitian matrices equals `A.vonNeumannEntropy + D.vonNeumannEntropy`. -/
theorem IsHermitian.vonNeumannEntropy_fromBlocks_zero [DecidableEq m] [DecidableEq n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.IsHermitian) (hD : D.IsHermitian) :
    (Matrix.fromBlocks A 0 0 D).vonNeumannEntropy =
      A.vonNeumannEntropy + D.vonNeumannEntropy := by
  let UA : Matrix m m 𝕜 := (hA.eigenvectorUnitary : Matrix m m 𝕜)
  let UD : Matrix n n 𝕜 := (hD.eigenvectorUnitary : Matrix n n 𝕜)
  have hUA : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUD : UDᴴ * UD = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hA_eq : A = UA * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * UAᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hD_eq : D = UD * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * UDᴴ := by
    simpa [UD, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hD.spectral_theorem
  let U : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := Matrix.fromBlocks UA 0 0 UD
  have hU : Uᴴ * U = 1 := by
    simp [U, fromBlocks_conjTranspose, fromBlocks_multiply, hUA, hUD, fromBlocks_one]
  let lam : m ⊕ n → ℝ := Sum.elim hA.eigenvalues hD.eigenvalues
  have hblock :
      Matrix.fromBlocks A 0 0 D = U * Matrix.diagonal (fun i ↦ (lam i : 𝕜)) * Uᴴ := by
    have hdiag :
        Matrix.diagonal (fun i ↦ (lam i : 𝕜)) =
          Matrix.fromBlocks (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) 0 0
            (Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) := by
      ext i j
      cases i <;> cases j <;> simp [lam, diagonal_apply]
    rw [hdiag]
    simp only [U, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← hA_eq, ← hD_eq]
  rw [hblock, vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal hU lam,
    Fintype.sum_sum_type, hA.vonNeumannEntropy_eq_sum_negMulLog,
    hD.vonNeumannEntropy_eq_sum_negMulLog]
  simp [lam]

end FromBlocks

/-! ### Two-by-Two Hermitian Matrices -/

section TwoByTwo

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Explicit `2 × 2` Hermitian matrix `[[a, c], [star c, b]]` over `[RCLike 𝕜]`. -/
def twoByTwoHermitian (a b : ℝ) (c : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (a : 𝕜)
    | 0, 1 => c
    | 1, 0 => star c
    | 1, 1 => (b : 𝕜)

@[simp] lemma twoByTwoHermitian_zero_zero (a b : ℝ) (c : 𝕜) :
    twoByTwoHermitian a b c 0 0 = (a : 𝕜) := by simp [twoByTwoHermitian]

@[simp] lemma twoByTwoHermitian_zero_one (a b : ℝ) (c : 𝕜) :
    twoByTwoHermitian a b c 0 1 = c := by simp [twoByTwoHermitian]

@[simp] lemma twoByTwoHermitian_one_zero (a b : ℝ) (c : 𝕜) :
    twoByTwoHermitian a b c 1 0 = star c := by simp [twoByTwoHermitian]

@[simp] lemma twoByTwoHermitian_one_one (a b : ℝ) (c : 𝕜) :
    twoByTwoHermitian a b c 1 1 = (b : 𝕜) := by simp [twoByTwoHermitian]

/-- `twoByTwoHermitian a b c` is Hermitian for all real `a, b` and `c : 𝕜`. -/
theorem isHermitian_twoByTwoHermitian (a b : ℝ) (c : 𝕜) :
    (twoByTwoHermitian a b c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-- Trace of `twoByTwoHermitian a b c` equals `((a + b : ℝ) : 𝕜)`. -/
@[simp]
theorem trace_twoByTwoHermitian (a b : ℝ) (c : 𝕜) :
    (twoByTwoHermitian a b c).trace = ((a + b : ℝ) : 𝕜) := by
  simp [Matrix.trace, Fin.sum_univ_two, RCLike.ofReal_add]

/-- A `2 × 2` Hermitian matrix `[[a, c], [star c, a]]` with equal diagonal entries has von Neumann
entropy `Real.negMulLog (a + ‖c‖) + Real.negMulLog (a - ‖c‖)`. -/
theorem vonNeumannEntropy_twoByTwoHermitian_eq_diag (a : ℝ) (c : 𝕜) :
    (twoByTwoHermitian a a c).vonNeumannEntropy =
      Real.negMulLog (a + ‖c‖) + Real.negMulLog (a - ‖c‖) := by
  by_cases hc : c = 0
  · subst hc
    have hdiag : twoByTwoHermitian a a (0 : 𝕜) = Matrix.diagonal fun _ : Fin 2 ↦ (a : 𝕜) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag, vonNeumannEntropy_diagonal, Fin.sum_univ_two]
    simp
  · have hnorm : (‖c‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    let u : 𝕜 := c / (‖c‖ : 𝕜)
    have hu_star : star u * u = 1 := by
      dsimp [u]
      rw [map_div₀, RCLike.conj_ofReal, div_mul_div_comm,
        RCLike.conj_mul, sq, div_self (mul_ne_zero hnorm hnorm)]
    have hu_mul_norm : u * (‖c‖ : 𝕜) = c := div_mul_cancel₀ c hnorm
    have hstar_u_mul_norm : star u * (‖c‖ : 𝕜) = star c := by
      have := congrArg star hu_mul_norm
      simpa [RCLike.star_def, RCLike.conj_ofReal, mul_comm] using this
    let s : 𝕜 := ((Real.sqrt 2 : ℝ)⁻¹ : 𝕜)
    have hs2 : s * s = (2 : 𝕜)⁻¹ := by
      dsimp [s]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num), RCLike.ofReal_inv, RCLike.ofReal_ofNat]
    have hs_star : star s = s := by simp [s]
    let U : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s
      | 0, 1 => s
      | 1, 0 => s * star u
      | 1, 1 => -(s * star u)
    have hU : Uᴴ * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [U, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply,
          Matrix.of_apply, ↓reduceIte, hs_star, star_mul', star_star, star_neg,
          neg_mul, mul_neg, neg_neg]
      · calc s * s + s * u * (s * star u)
            = s * s + (s * s) * (star u * u) := by ring
          _ = (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ * 1 := by rw [hs2, hu_star]
          _ = 1 := by norm_num
      · calc s * s + -(s * u * (s * star u))
            = s * s - (s * s) * (star u * u) := by ring
          _ = (2 : 𝕜)⁻¹ - (2 : 𝕜)⁻¹ * 1 := by rw [hs2, hu_star]
          _ = 0 := by norm_num
      · calc s * s + -(s * u * (s * star u))
            = s * s - (s * s) * (star u * u) := by ring
          _ = (2 : 𝕜)⁻¹ - (2 : 𝕜)⁻¹ * 1 := by rw [hs2, hu_star]
          _ = 0 := by norm_num
      · calc s * s + s * u * (s * star u)
            = s * s + (s * s) * (star u * u) := by ring
          _ = (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ * 1 := by rw [hs2, hu_star]
          _ = 1 := by norm_num
    let lam : Fin 2 → ℝ := ![a + ‖c‖, a - ‖c‖]
    have hdiag : Uᴴ * twoByTwoHermitian a a c * U = Matrix.diagonal fun i ↦ (lam i : 𝕜) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [U, lam, twoByTwoHermitian, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply, diagonal_apply, Matrix.of_apply, ↓reduceIte,
          hs_star, star_mul', star_star, star_neg, neg_mul, mul_neg]
      · calc (s * (a : 𝕜) + s * u * star c) * s + (s * c + s * u * (a : 𝕜)) * (s * star u)
            = (s * s) * ((a : 𝕜) + star u * c + u * star c + (star u * u) * (a : 𝕜)) := by
              ring
          _ = (2 : 𝕜)⁻¹ * ((a : 𝕜) + star u * (u * (‖c‖ : 𝕜)) +
                u * (star u * (‖c‖ : 𝕜)) + 1 * (a : 𝕜)) := by
              rw [hs2, hu_star, hu_mul_norm, hstar_u_mul_norm]
          _ = (2 : 𝕜)⁻¹ * ((a : 𝕜) + (star u * u) * (‖c‖ : 𝕜) +
                (star u * u) * (‖c‖ : 𝕜) + 1 * (a : 𝕜)) := by ring
          _ = (2 : 𝕜)⁻¹ * (2 * ((a : 𝕜) + (‖c‖ : 𝕜))) := by rw [hu_star]; ring
          _ = ((a + ‖c‖ : ℝ) : 𝕜) := by rw [RCLike.ofReal_add]; ring
      · calc (s * (a : 𝕜) + s * u * star c) * s +
                -((s * c + s * u * (a : 𝕜)) * (s * star u))
            = (s * s) * (u * star c - star u * c + (a : 𝕜) * (1 - star u * u)) := by ring
          _ = (s * s) * (u * (star u * (‖c‖ : 𝕜)) - star u * (u * (‖c‖ : 𝕜))) := by
              rw [hu_star, hstar_u_mul_norm, hu_mul_norm]; ring
          _ = 0 := by ring
      · calc (s * (a : 𝕜) + -(s * u * star c)) * s +
                (s * c + -(s * u * (a : 𝕜))) * (s * star u)
            = (s * s) * (star u * c - u * star c + (a : 𝕜) * (1 - star u * u)) := by ring
          _ = (s * s) * (star u * (u * (‖c‖ : 𝕜)) - u * (star u * (‖c‖ : 𝕜))) := by
              rw [hu_star, hstar_u_mul_norm, hu_mul_norm]; ring
          _ = 0 := by ring
      · calc (s * (a : 𝕜) + -(s * u * star c)) * s +
                -((s * c + -(s * u * (a : 𝕜))) * (s * star u))
            = (s * s) * ((a : 𝕜) - star u * c - u * star c + (star u * u) * (a : 𝕜)) := by
              ring
          _ = (2 : 𝕜)⁻¹ * ((a : 𝕜) - star u * (u * (‖c‖ : 𝕜)) -
                u * (star u * (‖c‖ : 𝕜)) + 1 * (a : 𝕜)) := by
              rw [hs2, hu_star, hu_mul_norm, hstar_u_mul_norm]
          _ = (2 : 𝕜)⁻¹ * ((a : 𝕜) - (star u * u) * (‖c‖ : 𝕜) -
                (star u * u) * (‖c‖ : 𝕜) + 1 * (a : 𝕜)) := by ring
          _ = (2 : 𝕜)⁻¹ * (2 * ((a : 𝕜) - (‖c‖ : 𝕜))) := by rw [hu_star]; ring
          _ = ((a - ‖c‖ : ℝ) : 𝕜) := by rw [RCLike.ofReal_sub]; ring
    have hconj : twoByTwoHermitian a a c = U * (Matrix.diagonal fun i ↦ (lam i : 𝕜)) * Uᴴ := by
      have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mpr hU
      calc twoByTwoHermitian a a c
          = (U * Uᴴ) * twoByTwoHermitian a a c * (U * Uᴴ) := by simp [hUU]
        _ = U * (Uᴴ * twoByTwoHermitian a a c * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal fun i ↦ (lam i : 𝕜)) * Uᴴ := by rw [hdiag]
    rw [hconj, vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal hU lam,
      Fin.sum_univ_two]
    simp [lam]

end TwoByTwo

end Matrix

end

end

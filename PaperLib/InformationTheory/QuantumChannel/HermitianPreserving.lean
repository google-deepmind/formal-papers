module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Tensor

import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.InformationTheory.QuantumEntropy.Gibbs
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Hermitian-Preserving Maps, HPTP Maps, and CPTP Difference Decompositions

Theory of Hermitian-preserving (self-adjoint-preserving) and Hermitian-preserving trace-preserving
(HPTP) linear maps on finite-dimensional matrix C⋆-algebras `CStarMatrix n n ℂ`:

1. **Hermitian-preserving linear maps**: `QuantumInformation.IsHermitianPreserving` (`Φ` maps
   self-adjoint matrices to self-adjoint matrices), together with equivalent characterizations via
   `Matrix.IsHermitian`, `⋆`-equivariance (`Φ (star X) = star (Φ X)`), and self-adjointness of the
   Choi–Jamiołkowski matrix (`blockNonUnitalStarAlgEquiv (choiMatrix Φ)`), plus closure under
   identity, composition, real linear combinations, and complete positivity.
2. **HPTP maps and Choi characterization**: `QuantumInformation.IsHPTP` (`IsHermitianPreserving Φ ∧
   IsTracePreserving Φ`), the Choi partial-trace characterization of trace preservation
   (`QuantumInformation.isTracePreserving_iff_choiMatrix`) and HPTP maps
   (`QuantumInformation.isHPTP_iff_choiMatrix`), closure under identity, composition, and real
   affine combinations (`c₁ • Φ₁ - c₂ • Φ₂` with `c₁ - c₂ = 1`), and membership of every
   `QuantumChannel`.
3. **Choi action formula and CPTP difference decomposition**: the left partial-trace formula
   recovering `Φ X` from `Xᵀ` and the Choi matrix
   (`CStarMatrix.apply_eq_partialTraceLeft_transpose_mul_choi`), and the explicit Jordan–Choi
   quasiprobability decomposition (`QuantumInformation.exists_quantumChannel_sub_decomposition` and
   `QuantumInformation.isHPTP_iff_exists_quantumChannel_sub`) expressing any HPTP map as
   `c₁ • N₁ - c₂ • N₂` for nonnegative reals `c₁ - c₂ = 1` and quantum channels `N₁, N₂`.
4. **Non-degenerate witnesses**: the transpose map `CStarMatrix.transposeLinearMap` is HPTP on any
   finite index type (`QuantumInformation.isHPTP_transposeLinearMap`) yet fails complete positivity
   whenever the dimension is nontrivial (`QuantumInformation.exists_isHPTP_not_cp_fin_two` and
   `QuantumInformation.exists_isHPTP_not_cp_of_nontrivial`).

## Main declarations

- `CStarMatrix.isSelfAdjoint_iff_isHermitian`,
  `CStarMatrix.apply_eq_partialTraceLeft_transpose_mul_choi`.
- `QuantumInformation.IsHermitianPreserving`, `QuantumInformation.isHermitianPreserving_def`,
  `QuantumInformation.isHermitianPreserving_iff`,
  `QuantumInformation.isHermitianPreserving_iff_forall_isHermitian`,
  `QuantumInformation.isHermitianPreserving_iff_map_star`,
  `QuantumInformation.isHermitianPreserving_iff_choiMatrix`,
  `QuantumInformation.isHermitianPreserving_iff_isHermitian_choiMatrix`,
  `CompletelyPositiveMap.isHermitianPreserving`.
- `QuantumInformation.IsHPTP`, `QuantumInformation.isHPTP_def`, `QuantumInformation.isHPTP_iff`,
  `QuantumInformation.isTracePreserving_iff_choiMatrix`,
  `QuantumInformation.isTracePreserving_iff_trace_choiMatrix`,
  `QuantumInformation.isHPTP_iff_choiMatrix`, `QuantumInformation.QuantumChannel.isHPTP`,
  `QuantumInformation.isHPTP_id`, `QuantumInformation.IsHPTP.comp`,
  `QuantumInformation.IsHPTP.sub_smul`.
- `QuantumInformation.exists_quantumChannel_sub_decomposition`,
  `QuantumInformation.isHPTP_iff_exists_quantumChannel_sub`.
- `QuantumInformation.isHPTP_transposeLinearMap`,
  `QuantumInformation.exists_isHPTP_not_cp_of_nontrivial`,
  `QuantumInformation.exists_isHPTP_not_cp_fin_two`.

## References

* Yu-Ao Chen, Chengkai Zhu, Keming He, Mingrui Jing, Xin Wang, *Virtual Quantum Markov Chains*,
  arXiv:2312.02031 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace CStarMatrix

section Helpers

/-- A matrix in `CStarMatrix n n ℂ` is self-adjoint iff its underlying `Matrix n n ℂ` is
Hermitian. -/
theorem isSelfAdjoint_iff_isHermitian {n : Type*} (X : CStarMatrix n n ℂ) :
    IsSelfAdjoint X ↔ (ofMatrix.symm X).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, isSelfAdjoint_iff, isSelfAdjoint_iff]
  constructor
  · intro h
    simpa [Matrix.star_eq_conjTranspose, ofMatrix_symm_star] using congrArg ofMatrix.symm h
  · intro h
    exact ofMatrix.symm.injective
      (by simpa [Matrix.star_eq_conjTranspose, ofMatrix_symm_star] using h)

/-- Action of a complex linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` expressed as
the left partial trace of `((Xᵀ ⊗ₖ 1) * J_Φ)`, where `J_Φ` is the flattened Choi matrix. -/
theorem apply_eq_partialTraceLeft_transpose_mul_choi {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (X : CStarMatrix n n ℂ) :
    Φ X = partialTraceLeftLinearMap n k
      (ofMatrix ((ofMatrix.symm X.transpose) ⊗ₖ (1 : Matrix k k ℂ)) *
        blockNonUnitalStarAlgEquiv (choiMatrix Φ)) := by
  ext a b
  rw [apply_eq_sum_choiMatrix Φ X]
  simp only [sum_apply, smul_apply, smul_eq_mul, partialTraceLeftLinearMap_apply, mul_apply,
    ofMatrix_apply, blockNonUnitalStarAlgEquiv_apply]
  have hterm (k₁ : n) :
      (∑ q : n × k, (X.transpose k₁ q.1 * (1 : Matrix k k ℂ) a q.2) *
          choiMatrix Φ q.1 k₁ q.2 b) =
        ∑ j : n, X j k₁ * choiMatrix Φ j k₁ a b := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [transpose_apply]
    · intro c _ hca
      simp [hca.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  calc ∑ i : n, ∑ j : n, X i j * choiMatrix Φ i j a b
      = ∑ j : n, ∑ i : n, X i j * choiMatrix Φ i j a b := Finset.sum_comm
    _ = ∑ k₁ : n, ∑ q : n × k,
          ((ofMatrix ((ofMatrix.symm X.transpose) ⊗ₖ (1 : Matrix k k ℂ))) (k₁, a) q *
            choiMatrix Φ q.1 k₁ q.2 b) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        simpa [ofMatrix_apply, Matrix.kronecker_apply, ofMatrix_symm_apply] using (hterm k₁).symm

end Helpers

end CStarMatrix

namespace QuantumInformation

section HermitianPreserving

/-- A complex linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is
*Hermitian-preserving* if it maps every self-adjoint matrix to a self-adjoint matrix. -/
def IsHermitianPreserving {n k : Type*} (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : Prop :=
  ∀ X : CStarMatrix n n ℂ, IsSelfAdjoint X → IsSelfAdjoint (Φ X)

/-- Definitional unfolding of `QuantumInformation.IsHermitianPreserving`. -/
theorem isHermitianPreserving_def {n k : Type*}
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : CStarMatrix n n ℂ, IsSelfAdjoint X → IsSelfAdjoint (Φ X) :=
  Iff.rfl

/-- Characterization of `QuantumInformation.IsHermitianPreserving`. -/
@[simp, grind =] theorem isHermitianPreserving_iff {n k : Type*}
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : CStarMatrix n n ℂ, IsSelfAdjoint X → IsSelfAdjoint (Φ X) :=
  Iff.rfl

/-- Applying a Hermitian-preserving linear map to a self-adjoint matrix yields a self-adjoint
matrix. -/
theorem IsHermitianPreserving.map_isSelfAdjoint {n k : Type*}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΦ : IsHermitianPreserving Φ)
    {X : CStarMatrix n n ℂ} (hX : IsSelfAdjoint X) : IsSelfAdjoint (Φ X) :=
  (isHermitianPreserving_iff Φ).mp hΦ X hX

/-- A linear map is Hermitian-preserving iff it sends `Matrix.IsHermitian` matrices to
`Matrix.IsHermitian` matrices. -/
theorem isHermitianPreserving_iff_forall_isHermitian {n k : Type*}
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔
      ∀ X : CStarMatrix n n ℂ, (CStarMatrix.ofMatrix.symm X).IsHermitian →
        (CStarMatrix.ofMatrix.symm (Φ X)).IsHermitian := by
  simp only [isHermitianPreserving_iff, CStarMatrix.isSelfAdjoint_iff_isHermitian]

/-- A `ℂ`-linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is Hermitian-preserving iff
it commutes with the involution `star`, i.e., `∀ X, Φ (star X) = star (Φ X)`. -/
theorem isHermitianPreserving_iff_map_star {n k : Type*}
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : CStarMatrix n n ℂ, Φ (star X) = star (Φ X) := by
  constructor
  · intro hHP X
    let H₁ : CStarMatrix n n ℂ := (1 / 2 : ℂ) • (X + star X)
    let H₂ : CStarMatrix n n ℂ := (-Complex.I / 2 : ℂ) • (X - star X)
    have hH₁ : IsSelfAdjoint H₁ := by
      rw [isSelfAdjoint_iff]
      ext i j
      simp [H₁, CStarMatrix.star_apply, add_comm]
    have hH₂ : IsSelfAdjoint H₂ := by
      rw [isSelfAdjoint_iff]
      ext i j
      simp [H₂, CStarMatrix.star_apply, Complex.conj_I]
      ring
    have hX : X = H₁ + Complex.I • H₂ := by
      ext i j
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
        CStarMatrix.sub_apply, H₁, H₂]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hXstar : star X = H₁ - Complex.I • H₂ := by
      calc star X = star (H₁ + Complex.I • H₂) := congrArg star hX
        _ = star H₁ + star (Complex.I • H₂) := star_add H₁ (Complex.I • H₂)
        _ = H₁ - Complex.I • H₂ := by
            rw [hH₁.star_eq, star_smul Complex.I H₂, hH₂.star_eq, Complex.star_def,
              Complex.conj_I, neg_smul, sub_eq_add_neg]
    have h₁ : star (Φ H₁) = Φ H₁ := (hHP.map_isSelfAdjoint hH₁).star_eq
    have h₂ : star (Φ H₂) = Φ H₂ := (hHP.map_isSelfAdjoint hH₂).star_eq
    have hstep1 : Φ (star X) = Φ H₁ - Complex.I • Φ H₂ := by
      rw [hXstar, map_sub]
      congr 1
      exact map_smul Φ Complex.I H₂
    have hstep2 : star (Φ X) = Φ H₁ - Complex.I • Φ H₂ := by
      have hmap : Φ X = Φ H₁ + Complex.I • Φ H₂ := by
        rw [hX, map_add]
        congr 1
        exact map_smul Φ Complex.I H₂
      rw [hmap, star_add, star_smul, h₁, h₂, Complex.star_def, Complex.conj_I, neg_smul,
        sub_eq_add_neg]
    exact hstep1.trans hstep2.symm
  · intro hstar X hX
    rw [isSelfAdjoint_iff, ← hstar X, hX.star_eq]

/-- A Hermitian-preserving `ℂ`-linear map commutes with `star`. -/
theorem IsHermitianPreserving.map_star {n k : Type*}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΦ : IsHermitianPreserving Φ)
    (X : CStarMatrix n n ℂ) : Φ (star X) = star (Φ X) :=
  (isHermitianPreserving_iff_map_star Φ).mp hΦ X

/-- The identity linear map on `CStarMatrix n n ℂ` is Hermitian-preserving. -/
theorem isHermitianPreserving_id (n : Type*) :
    IsHermitianPreserving (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :=
  (isHermitianPreserving_iff _).mpr fun _ hX ↦ hX

/-- Composition of Hermitian-preserving linear maps is Hermitian-preserving. -/
theorem IsHermitianPreserving.comp {n k m : Type*}
    {Ψ : CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (hΨ : IsHermitianPreserving Ψ) (hΦ : IsHermitianPreserving Φ) :
    IsHermitianPreserving (Ψ.comp Φ) :=
  (isHermitianPreserving_iff _).mpr fun _ hX ↦ hΨ.map_isSelfAdjoint (hΦ.map_isSelfAdjoint hX)

/-- Real linear combinations `c₁ • Φ₁ - c₂ • Φ₂` of Hermitian-preserving maps are
Hermitian-preserving. -/
theorem IsHermitianPreserving.sub_smul {n k : Type*}
    {Φ₁ Φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (h₁ : IsHermitianPreserving Φ₁) (h₂ : IsHermitianPreserving Φ₂) (c₁ c₂ : ℝ) :
    IsHermitianPreserving ((c₁ : ℂ) • Φ₁ - (c₂ : ℂ) • Φ₂) := by
  rw [isHermitianPreserving_iff_map_star]
  intro X
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, h₁.map_star, h₂.map_star,
    star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- A linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is Hermitian-preserving iff its
flattened Choi matrix `blockNonUnitalStarAlgEquiv (choiMatrix Φ)` is self-adjoint. -/
theorem isHermitianPreserving_iff_choiMatrix {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔
      IsSelfAdjoint (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) := by
  rw [isHermitianPreserving_iff_map_star]
  constructor
  · intro hstar
    rw [isSelfAdjoint_iff]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [CStarMatrix.star_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
      CStarMatrix.choiMatrix_apply, ← CStarMatrix.star_stdBasis j i,
      hstar (CStarMatrix.stdBasis j i), CStarMatrix.star_apply]
  · intro hJ X
    rw [CStarMatrix.apply_eq_sum_choiMatrix Φ (star X), CStarMatrix.apply_eq_sum_choiMatrix Φ X]
    ext a b
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.star_apply,
      star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : CStarMatrix.choiMatrix Φ j i a b = star (CStarMatrix.choiMatrix Φ i j b a) := by
      have hs := congrArg
        (fun Z : CStarMatrix (n × k) (n × k) ℂ ↦ Z (j, a) (i, b)) hJ.star_eq
      simpa [CStarMatrix.star_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply] using hs.symm
    rw [hentry, mul_comm]

/-- A linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is Hermitian-preserving iff the
underlying `Matrix` of its flattened Choi matrix is `Matrix.IsHermitian`. -/
theorem isHermitianPreserving_iff_isHermitian_choiMatrix {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHermitianPreserving Φ ↔
      (CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ))).IsHermitian := by
  rw [isHermitianPreserving_iff_choiMatrix, CStarMatrix.isSelfAdjoint_iff_isHermitian]

end HermitianPreserving

end QuantumInformation

namespace CompletelyPositiveMap

/-- Every completely positive map `CStarMatrix n n ℂ →CP CStarMatrix k k ℂ` is
Hermitian-preserving. -/
theorem isHermitianPreserving {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ) :
    QuantumInformation.IsHermitianPreserving Φ.toLinearMap := by
  classical
  rw [QuantumInformation.isHermitianPreserving_iff_isHermitian_choiMatrix]
  exact (CStarMatrix.nonneg_iff_posSemidef.mp
    ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr Φ.choiMatrix_nonneg)).isHermitian

end CompletelyPositiveMap

namespace QuantumInformation

section TracePreservingChoi

/-- A linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is trace-preserving iff the
right partial trace of its flattened Choi matrix equals the identity `1 : CStarMatrix n n ℂ`. -/
theorem isTracePreserving_iff_choiMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ ↔
      CStarMatrix.partialTraceRightLinearMap n k
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) = 1 := by
  rw [isTracePreserving_iff]
  constructor
  · intro htp
    ext i j
    have hij := htp (CStarMatrix.stdBasis i j)
    rw [CStarMatrix.partialTraceRightLinearMap_apply]
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
    rw [show (∑ c : k, Φ (CStarMatrix.stdBasis i j) c c) =
        CStarMatrix.trace (Φ (CStarMatrix.stdBasis i j)) from rfl, hij,
      CStarMatrix.trace_stdBasis]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro hpt X
    rw [CStarMatrix.apply_eq_sum_choiMatrix Φ X]
    simp only [CStarMatrix.trace_sum, CStarMatrix.trace_smul, smul_eq_mul]
    have hbasis (i j : n) :
        CStarMatrix.trace (CStarMatrix.choiMatrix Φ i j) =
          CStarMatrix.trace (CStarMatrix.stdBasis i j) := by
      have hij := congrArg (fun Z : CStarMatrix n n ℂ ↦ Z i j) hpt
      rw [CStarMatrix.partialTraceRightLinearMap_apply] at hij
      simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply] at hij
      rw [show CStarMatrix.trace (CStarMatrix.choiMatrix Φ i j) =
          ∑ c : k, Φ (CStarMatrix.stdBasis i j) c c from rfl, hij, CStarMatrix.trace_stdBasis]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    simp_rw [hbasis]
    conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [CStarMatrix.trace_sum, CStarMatrix.trace_smul, smul_eq_mul]

/-- Entrywise Choi trace characterization of `QuantumInformation.IsTracePreserving`. -/
theorem isTracePreserving_iff_trace_choiMatrix {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ ↔
      Matrix.of (fun i j ↦ CStarMatrix.trace (CStarMatrix.choiMatrix Φ i j)) = 1 := by
  rw [isTracePreserving_iff_choiMatrix]
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun Z : CStarMatrix n n ℂ ↦ Z i j) h
    rw [CStarMatrix.partialTraceRightLinearMap_apply] at hij
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply] at hij
    change CStarMatrix.trace (Φ (CStarMatrix.stdBasis i j)) = (1 : CStarMatrix n n ℂ) i j at hij
    rw [Matrix.of_apply, CStarMatrix.choiMatrix_apply, hij]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro h
    ext i j
    have hij := congrArg (fun Z : Matrix n n ℂ ↦ Z i j) h
    rw [CStarMatrix.partialTraceRightLinearMap_apply]
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
    change CStarMatrix.trace (Φ (CStarMatrix.stdBasis i j)) = (1 : CStarMatrix n n ℂ) i j
    rw [Matrix.of_apply, CStarMatrix.choiMatrix_apply] at hij
    rw [hij]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- Real affine combinations `c₁ • Φ₁ - c₂ • Φ₂` with `c₁ - c₂ = 1` preserve trace preservation. -/
theorem IsTracePreserving.sub_smul {n k : Type*} [Fintype n] [Fintype k]
    {Φ₁ Φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (h₁ : IsTracePreserving Φ₁) (h₂ : IsTracePreserving Φ₂) {c₁ c₂ : ℝ} (hc : c₁ - c₂ = 1) :
    IsTracePreserving ((c₁ : ℂ) • Φ₁ - (c₂ : ℂ) • Φ₂) := by
  rw [isTracePreserving_iff] at h₁ h₂ ⊢
  intro X
  have hcC : (c₁ : ℂ) - (c₂ : ℂ) = 1 := by exact_mod_cast hc
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, CStarMatrix.trace_sub,
    CStarMatrix.trace_smul, smul_eq_mul, h₁ X, h₂ X, ← sub_mul, hcC, one_mul]

end TracePreservingChoi

section HPTP

/-- A complex linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` is *Hermitian-preserving
and trace-preserving* (HPTP) if it preserves self-adjointness and trace. -/
def IsHPTP {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : Prop :=
  IsHermitianPreserving Φ ∧ IsTracePreserving Φ

/-- Definitional unfolding of `QuantumInformation.IsHPTP`. -/
theorem isHPTP_def {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHPTP Φ ↔ IsHermitianPreserving Φ ∧ IsTracePreserving Φ := Iff.rfl

/-- Characterization of `QuantumInformation.IsHPTP`. -/
@[simp, grind =] theorem isHPTP_iff {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHPTP Φ ↔ IsHermitianPreserving Φ ∧ IsTracePreserving Φ := Iff.rfl

/-- An HPTP map is Hermitian-preserving. -/
theorem IsHPTP.isHermitianPreserving {n k : Type*} [Fintype n] [Fintype k]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΦ : IsHPTP Φ) :
    IsHermitianPreserving Φ := ((isHPTP_iff Φ).mp hΦ).1

/-- An HPTP map is trace-preserving. -/
theorem IsHPTP.isTracePreserving {n k : Type*} [Fintype n] [Fintype k]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΦ : IsHPTP Φ) :
    IsTracePreserving Φ := ((isHPTP_iff Φ).mp hΦ).2

/-- Choi characterization of HPTP maps: `Φ` is HPTP iff its flattened Choi matrix is self-adjoint
and has right partial trace `1`. -/
theorem isHPTP_iff_choiMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHPTP Φ ↔
      IsSelfAdjoint (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) ∧
        CStarMatrix.partialTraceRightLinearMap n k
          (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) = 1 := by
  rw [isHPTP_iff, isHermitianPreserving_iff_choiMatrix, isTracePreserving_iff_choiMatrix]

/-- Every quantum channel is HPTP. -/
theorem QuantumChannel.isHPTP {n k : Type*} [Fintype n] [Fintype k] (Φ : QuantumChannel n k) :
    IsHPTP Φ.toCP.toLinearMap :=
  (isHPTP_iff _).mpr ⟨Φ.toCP.isHermitianPreserving, Φ.isTracePreserving⟩

/-- The identity linear map on `CStarMatrix n n ℂ` is HPTP. -/
theorem isHPTP_id (n : Type*) [Fintype n] :
    IsHPTP (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :=
  (isHPTP_iff _).mpr ⟨isHermitianPreserving_id n, isTracePreserving_id n⟩

/-- Composition of HPTP maps is HPTP. -/
theorem IsHPTP.comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    {Ψ : CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (hΨ : IsHPTP Ψ) (hΦ : IsHPTP Φ) : IsHPTP (Ψ.comp Φ) :=
  (isHPTP_iff _).mpr
    ⟨hΨ.isHermitianPreserving.comp hΦ.isHermitianPreserving,
      hΨ.isTracePreserving.comp hΦ.isTracePreserving⟩

/-- Real affine combinations `c₁ • Φ₁ - c₂ • Φ₂` with `c₁ - c₂ = 1` preserve the HPTP property. -/
theorem IsHPTP.sub_smul {n k : Type*} [Fintype n] [Fintype k]
    {Φ₁ Φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ}
    (h₁ : IsHPTP Φ₁) (h₂ : IsHPTP Φ₂) {c₁ c₂ : ℝ} (hc : c₁ - c₂ = 1) :
    IsHPTP ((c₁ : ℂ) • Φ₁ - (c₂ : ℂ) • Φ₂) :=
  (isHPTP_iff _).mpr
    ⟨h₁.isHermitianPreserving.sub_smul h₂.isHermitianPreserving c₁ c₂,
      h₁.isTracePreserving.sub_smul h₂.isTracePreserving hc⟩

end HPTP

section Decomposition

private lemma posSemidef_re_trace_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ((RCLike.re M.trace : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef := by
  let u := hM.1.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ RCLike.re M.trace - hM.1.eigenvalues i
  have hd : ∀ i, 0 ≤ d i := fun i ↦ by
    have htr : RCLike.re M.trace = ∑ j, hM.1.eigenvalues j := by
      rw [hM.1.trace_eq_sum_eigenvalues, map_sum]
      simp only [RCLike.ofReal_re]
    have hle : hM.1.eigenvalues i ≤ ∑ j, hM.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hnonneg : 0 ≤ (∑ j, hM.1.eigenvalues j) - hM.1.eigenvalues i := sub_nonneg.mpr hle
    change 0 ≤ RCLike.re M.trace - hM.1.eigenvalues i
    rw [htr]
    exact hnonneg
  have hdiag : (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by
      rw [Pi.zero_apply, Complex.nonneg_iff]
      exact ⟨hd i, rfl⟩
  have hconj : ((u : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      Matrix.conjTranspose (u : Matrix n n ℂ)).PosSemidef :=
    hdiag.mul_mul_conjTranspose_same (u : Matrix n n ℂ)
  have heq : (u : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      Matrix.conjTranspose (u : Matrix n n ℂ) =
      (RCLike.re M.trace : ℂ) • (1 : Matrix n n ℂ) - M := by
    have hspec : M = (u : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) *
        Matrix.conjTranspose (u : Matrix n n ℂ) := by
      simpa [u, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
        using hM.1.spectral_theorem
    have hu_unit : (u : Matrix n n ℂ) * Matrix.conjTranspose (u : Matrix n n ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.property
    have hdiag_split : Matrix.diagonal (fun i ↦ (d i : ℂ)) =
        (RCLike.re M.trace : ℂ) • (1 : Matrix n n ℂ) -
          Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [d]
      · simp [hij]
    rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hu_unit, ← hspec]
  exact heq ▸ hconj

/-- Explicit two-term CPTP (quasiprobability) difference decomposition of an HPTP map: every HPTP
linear map `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ` decomposes as
`Φ = c₁ • N₁ - c₂ • N₂` for nonnegative reals `c₁, c₂ ≥ 0` with `c₁ - c₂ = 1` and quantum
channels `N₁, N₂ : QuantumChannel n k`. -/
theorem exists_quantumChannel_sub_decomposition {n k : Type*} [Fintype n] [Fintype k]
    {Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ} (hΦ : IsHPTP Φ) :
    ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumChannel n k),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ - c₂ = 1 ∧ ∀ X, Φ X = (c₁ : ℂ) • N₁ X - (c₂ : ℂ) • N₂ X := by
  classical
  by_cases hk : Nonempty k
  · obtain ⟨k₀⟩ := hk
    have : Nonempty k := ⟨k₀⟩
    let Jc : CStarMatrix (n × k) (n × k) ℂ :=
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)
    let J : Matrix (n × k) (n × k) ℂ := CStarMatrix.ofMatrix.symm Jc
    have hJ : J.IsHermitian :=
      (isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mp hΦ.isHermitianPreserving
    let Jp : Matrix (n × k) (n × k) ℂ := hJ.posSemidefPart
    let Jn : Matrix (n × k) (n × k) ℂ := hJ.neg.posSemidefPart
    have hJp : Jp.PosSemidef := hJ.posSemidef_posSemidefPart
    have hJn : Jn.PosSemidef := hJ.neg.posSemidef_posSemidefPart
    have hJsub : Jp - Jn = J := hJ.posSemidefPart_sub_neg
    let M : Matrix n n ℂ := Matrix.partialTraceRight Jn
    have hM : M.PosSemidef := hJn.partialTraceRight
    let t : ℝ := RCLike.re M.trace
    have ht_nn : 0 ≤ t := by
      have htr : RCLike.re M.trace = ∑ i, hM.1.eigenvalues i := by
        rw [hM.1.trace_eq_sum_eigenvalues, map_sum]
        simp only [RCLike.ofReal_re]
      rw [show t = RCLike.re M.trace from rfl, htr]
      exact Finset.sum_nonneg fun i _ ↦ hM.eigenvalues_nonneg i
    by_cases ht : t = 0
    · have hJn_tr : RCLike.re Jn.trace = 0 := by
        have hpt : M.trace = Jn.trace := Matrix.trace_partialTraceRight Jn
        rw [← hpt]
        exact ht
      have hJn0 : Jn = 0 := hJn.re_trace_eq_zero_iff.mp hJn_tr
      have hJ_psd : J.PosSemidef := by
        rw [← hJsub, hJn0, sub_zero]
        exact hJp
      have hchoi_nn : 0 ≤ CStarMatrix.choiMatrix Φ := by
        rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
        exact hJ_psd
      let N₁ : QuantumChannel n k :=
        ⟨CompletelyPositiveMap.ofChoiNonneg Φ hchoi_nn, hΦ.isTracePreserving⟩
      let N₂ : QuantumChannel n k :=
        QuantumChannel.replace (CStarMatrix.stdBasis k₀ k₀)
          (CStarMatrix.isDensityMatrix_pure_stdBasis k₀)
      refine ⟨1, 0, N₁, N₂, zero_le_one, le_rfl, sub_zero 1, fun X ↦ ?_⟩
      have hN₁ : N₁ X = Φ X := by
        change (CompletelyPositiveMap.ofChoiNonneg Φ hchoi_nn) X = Φ X
        exact CompletelyPositiveMap.ofChoiNonneg_apply Φ hchoi_nn X
      rw [hN₁]
      simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht)
      have hA : ((t : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef :=
        posSemidef_re_trace_smul_one_sub hM
      let d : ℝ := (Fintype.card k : ℝ)
      have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
      let A : Matrix n n ℂ := (t : ℂ) • (1 : Matrix n n ℂ) - M
      let D : Matrix (n × k) (n × k) ℂ := d⁻¹ • (A ⊗ₖ (1 : Matrix k k ℂ))
      have hD : D.PosSemidef :=
        (hA.kronecker Matrix.PosSemidef.one).smul (inv_nonneg.mpr hd_pos.le)
      have hD_pt : Matrix.partialTraceRight D = A := by
        rw [show D = d⁻¹ • (A ⊗ₖ (1 : Matrix k k ℂ)) from rfl, Matrix.partialTraceRight_smul,
          Matrix.partialTraceRight_kronecker, Matrix.trace_one]
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        have hdC : ((d⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hd_pos.ne'
        rw [show (Fintype.card k : ℂ) = (d : ℂ) from rfl, ← mul_assoc, hdC, one_mul]
      let J₁ : Matrix (n × k) (n × k) ℂ := Jp + D
      let J₂ : Matrix (n × k) (n × k) ℂ := Jn + D
      have hJ₁ : J₁.PosSemidef := hJp.add hD
      have hJ₂ : J₂.PosSemidef := hJn.add hD
      have hJ₁₂ : J₁ - J₂ = J := by
        dsimp [J₁, J₂]
        rw [add_sub_add_right_eq_sub, hJsub]
      have hpt_J : Matrix.partialTraceRight J = 1 := by
        have htp := (isTracePreserving_iff_choiMatrix Φ).mp hΦ.isTracePreserving
        exact CStarMatrix.ofMatrix.injective (by
          change CStarMatrix.ofMatrix (Matrix.partialTraceRight (CStarMatrix.ofMatrix.symm Jc)) =
            (1 : CStarMatrix n n ℂ)
          rw [← CStarMatrix.partialTraceRightLinearMap_def]
          exact htp)
      have hpt_Jp : Matrix.partialTraceRight Jp = 1 + M := by
        have hsub : Matrix.partialTraceRight Jp - M = 1 := by
          ext i j
          have hpt_eq : (Matrix.partialTraceRight (Jp - Jn)) i j = (1 : Matrix n n ℂ) i j :=
            congrArg (fun Z : Matrix n n ℂ ↦ Z i j) (hJsub.symm ▸ hpt_J)
          simpa [M, Matrix.partialTraceRight_apply, Finset.sum_sub_distrib] using hpt_eq
        exact eq_add_of_sub_eq hsub
      have hpt_J₁ : Matrix.partialTraceRight J₁ = (1 + t : ℝ) • (1 : Matrix n n ℂ) := by
        rw [show J₁ = Jp + D from rfl, Matrix.partialTraceRight_add, hpt_Jp, hD_pt]
        ext i j
        simp [A, Complex.real_smul]
        ring
      have hpt_J₂ : Matrix.partialTraceRight J₂ = t • (1 : Matrix n n ℂ) := by
        rw [show J₂ = Jn + D from rfl, Matrix.partialTraceRight_add, hD_pt]
        ext i j
        simp [M, A, Complex.real_smul]
      let c₁ : ℝ := 1 + t
      let c₂ : ℝ := t
      have hc₁_pos : 0 < c₁ := by linarith
      let C₁ : CStarMatrix n n (CStarMatrix k k ℂ) :=
        CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix (c₁⁻¹ • J₁))
      let C₂ : CStarMatrix n n (CStarMatrix k k ℂ) :=
        CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix (c₂⁻¹ • J₂))
      let Φ₁ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ := CStarMatrix.choiEquiv.symm C₁
      let Φ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ := CStarMatrix.choiEquiv.symm C₂
      have hΦ₁_choi : CStarMatrix.choiMatrix Φ₁ = C₁ := by
        rw [← CStarMatrix.choiEquiv_apply]
        exact CStarMatrix.choiEquiv.apply_symm_apply C₁
      have hΦ₂_choi : CStarMatrix.choiMatrix Φ₂ = C₂ := by
        rw [← CStarMatrix.choiEquiv_apply]
        exact CStarMatrix.choiEquiv.apply_symm_apply C₂
      have hflat₁ : CStarMatrix.blockNonUnitalStarAlgEquiv C₁ = CStarMatrix.ofMatrix (c₁⁻¹ • J₁) :=
        CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply _
      have hflat₂ : CStarMatrix.blockNonUnitalStarAlgEquiv C₂ = CStarMatrix.ofMatrix (c₂⁻¹ • J₂) :=
        CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply _
      have hΦ₁_nn : 0 ≤ CStarMatrix.choiMatrix Φ₁ := by
        rw [hΦ₁_choi, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hflat₁,
          CStarMatrix.nonneg_iff_posSemidef]
        exact hJ₁.smul (inv_nonneg.mpr hc₁_pos.le)
      have hΦ₂_nn : 0 ≤ CStarMatrix.choiMatrix Φ₂ := by
        rw [hΦ₂_choi, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hflat₂,
          CStarMatrix.nonneg_iff_posSemidef]
        exact hJ₂.smul (inv_nonneg.mpr ht_pos.le)
      have hΦ₁_tp : IsTracePreserving Φ₁ := by
        rw [isTracePreserving_iff_choiMatrix, hΦ₁_choi, hflat₁,
          CStarMatrix.partialTraceRightLinearMap_ofMatrix, Matrix.partialTraceRight_smul,
          hpt_J₁, smul_smul, inv_mul_cancel₀ hc₁_pos.ne', one_smul]
        rfl
      have hΦ₂_tp : IsTracePreserving Φ₂ := by
        rw [isTracePreserving_iff_choiMatrix, hΦ₂_choi, hflat₂,
          CStarMatrix.partialTraceRightLinearMap_ofMatrix, Matrix.partialTraceRight_smul,
          hpt_J₂, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rfl
      let N₁ : QuantumChannel n k := ⟨CompletelyPositiveMap.ofChoiNonneg Φ₁ hΦ₁_nn, hΦ₁_tp⟩
      let N₂ : QuantumChannel n k := ⟨CompletelyPositiveMap.ofChoiNonneg Φ₂ hΦ₂_nn, hΦ₂_tp⟩
      refine ⟨c₁, c₂, N₁, N₂, hc₁_pos.le, ht_nn, by dsimp [c₁, c₂]; ring, fun X ↦ ?_⟩
      have hlin : (c₁ : ℂ) • Φ₁ - (c₂ : ℂ) • Φ₂ = Φ := by
        apply CStarMatrix.choiEquiv.injective
        rw [map_sub, map_smul, map_smul, CStarMatrix.choiEquiv_apply, CStarMatrix.choiEquiv_apply,
          CStarMatrix.choiEquiv_apply, hΦ₁_choi, hΦ₂_choi]
        apply CStarMatrix.blockNonUnitalStarAlgEquiv.injective
        change (c₁ : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv C₁ -
            (c₂ : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv C₂ = Jc
        rw [hflat₁, hflat₂]
        apply CStarMatrix.ofMatrix.symm.injective
        change (c₁ : ℂ) • (c₁⁻¹ • J₁) - (c₂ : ℂ) • (c₂⁻¹ • J₂) = J
        rw [← hJ₁₂]
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        have hc₁C : (c₁ : ℂ) * ((c₁⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ hc₁_pos.ne'
        have hc₂C : (c₂ : ℂ) * ((c₂⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast mul_inv_cancel₀ ht_pos.ne'
        rw [← mul_assoc, hc₁C, one_mul, ← mul_assoc, hc₂C, one_mul]
      have hX := congrArg (fun Ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ ↦ Ψ X) hlin
      exact hX.symm
  · have hke : IsEmpty k := not_nonempty_iff.mp hk
    have hne : IsEmpty n := ⟨fun i ↦ by
      have h1 : CStarMatrix.trace (CStarMatrix.stdBasis i i) = 1 := by simp
      have h0 : CStarMatrix.trace (Φ (CStarMatrix.stdBasis i i)) = 0 := by
        simp [CStarMatrix.trace_def, Matrix.trace]
      have htp := hΦ.isTracePreserving (CStarMatrix.stdBasis i i)
      rw [h1, h0] at htp
      exact zero_ne_one htp⟩
    let Z : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ := 0
    have hZ_tp : IsTracePreserving Z.toLinearMap := fun X ↦ by
      simp [CStarMatrix.trace_def, Matrix.trace]
    let N : QuantumChannel n k := ⟨Z, hZ_tp⟩
    refine ⟨1, 0, N, N, zero_le_one, le_rfl, sub_zero 1, fun X ↦ ?_⟩
    ext a
    exact (IsEmpty.false a).elim

/-- An HPTP characterization via CPTP differences: `Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ`
is HPTP iff it equals `(c₁ : ℂ) • N₁ - (c₂ : ℂ) • N₂` for nonnegative reals `c₁, c₂ ≥ 0` with
`c₁ - c₂ = 1` and quantum channels `N₁, N₂ : QuantumChannel n k`. -/
theorem isHPTP_iff_exists_quantumChannel_sub {n k : Type*} [Fintype n] [Fintype k]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsHPTP Φ ↔
      ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumChannel n k),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ - c₂ = 1 ∧ ∀ X, Φ X = (c₁ : ℂ) • N₁ X - (c₂ : ℂ) • N₂ X := by
  constructor
  · exact exists_quantumChannel_sub_decomposition
  · rintro ⟨c₁, c₂, N₁, N₂, _, _, hc, hΦ⟩
    have hlin : Φ = (c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap := by
      ext X
      exact congrArg (fun Z : CStarMatrix k k ℂ ↦ Z _ _) (hΦ X)
    rw [hlin]
    exact N₁.isHPTP.sub_smul N₂.isHPTP hc

end Decomposition

section Witnesses

/-- Matrix transposition `CStarMatrix.transposeLinearMap n` is Hermitian-preserving. -/
theorem isHermitianPreserving_transposeLinearMap (n : Type*) :
    IsHermitianPreserving (CStarMatrix.transposeLinearMap n) := by
  rw [isHermitianPreserving_iff_map_star]
  intro X
  ext i j
  simp [CStarMatrix.transposeLinearMap_apply, CStarMatrix.star_apply, CStarMatrix.transpose_apply]

/-- Matrix transposition `CStarMatrix.transposeLinearMap n` is trace-preserving. -/
theorem isTracePreserving_transposeLinearMap (n : Type*) [Fintype n] :
    IsTracePreserving (CStarMatrix.transposeLinearMap n) :=
  fun _ ↦ rfl

/-- Matrix transposition `CStarMatrix.transposeLinearMap n` is HPTP. -/
theorem isHPTP_transposeLinearMap (n : Type*) [Fintype n] :
    IsHPTP (CStarMatrix.transposeLinearMap n) :=
  (isHPTP_iff _).mpr
    ⟨isHermitianPreserving_transposeLinearMap n, isTracePreserving_transposeLinearMap n⟩

/-- Whenever `n` is nontrivial, matrix transposition gives an HPTP map that is not completely
positive. -/
theorem exists_isHPTP_not_cp_of_nontrivial (n : Type*) [Fintype n] [Nontrivial n] :
    ∃ Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ,
      IsHPTP Φ ∧ ¬ ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ, φ.toLinearMap = Φ :=
  ⟨CStarMatrix.transposeLinearMap n, isHPTP_transposeLinearMap n,
    CStarMatrix.not_exists_completelyPositiveMap_transposeLinearMap⟩

/-- Non-degenerate qubit witness: there exists an HPTP map on `CStarMatrix (Fin 2) (Fin 2) ℂ`
that is not completely positive (namely `CStarMatrix.transposeLinearMap (Fin 2)`). -/
theorem exists_isHPTP_not_cp_fin_two :
    ∃ Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsHPTP Φ ∧ ¬ ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ,
        φ.toLinearMap = Φ :=
  exists_isHPTP_not_cp_of_nontrivial (Fin 2)

end Witnesses

end QuantumInformation

end

module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Data.Matrix.Basis
import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Optimization.Conic.HermitianSemidefinite
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Quantum Channels, Operations, Instruments, and the Choi–Jamiołkowski Isomorphism

Foundational matrix-algebraic theory of finite-dimensional quantum operations and quantum channels
over $\mathbb{C}$:
1. **Choi–Jamiołkowski isomorphism**: `PaperLib.QuantumChannel.choiMatrix`,
   `PaperLib.QuantumChannel.choiEquiv`, `PaperLib.QuantumChannel.apply_eq_sum_choiMatrix`,
   linearity (`choiMatrix_zero`, `choiMatrix_add`, `choiMatrix_sub`, `choiMatrix_neg`,
   `choiMatrix_smul`, `choiMatrix_real_smul`, `choiMatrix_sum`), and
   `PaperLib.QuantumChannel.choiMatrix_id`.
2. **Ancilla-identity amplification**: `PaperLib.QuantumChannel.tensorId`, Kronecker product action
   (`PaperLib.QuantumChannel.tensorId_kronecker`), partial-trace commutation
   (`PaperLib.QuantumChannel.partialTraceLeft_tensorId`, `PaperLib.QuantumChannel.trace_tensorId`),
   functoriality (`PaperLib.QuantumChannel.tensorId_id`,
   `PaperLib.QuantumChannel.tensorId_comp`), and linearity in $\Phi$.
3. **Hermitian-preserving maps**: `PaperLib.QuantumChannel.IsHermitianPreserving`,
   `PaperLib.QuantumChannel.IsHermitianPreserving.map_conjTranspose`, Choi-matrix Hermiticity
   (`PaperLib.QuantumChannel.isHermitianPreserving_iff_isHermitian_choiMatrix`),
   `PaperLib.QuantumChannel.IsHermitianPreserving.tensorId`, and closure under `0`, `+`, `-`, `neg`,
   real scalar multiplication, `id`, `comp`, and `Finset.sum`.
4. **Completely positive maps**: `PaperLib.QuantumChannel.IsCompletelyPositive`, Choi's theorem
   (`PaperLib.QuantumChannel.isCompletelyPositive_iff_choiMatrix_posSemidef`), Kraus representations
   (`PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_kraus`,
   `PaperLib.QuantumChannel.isCompletelyPositive_iff_exists_kraus_mul_conjTranspose`),
   arbitrary-universe ancilla stabilization
   (`PaperLib.QuantumChannel.IsCompletelyPositive.tensorId`), positivity
   (`PaperLib.QuantumChannel.IsCompletelyPositive.posSemidef`), Hermiticity preservation
   (`PaperLib.QuantumChannel.IsCompletelyPositive.isHermitianPreserving`), and convex-cone closure.
5. **Trace-preserving and trace-non-increasing maps**: `PaperLib.QuantumChannel.IsTracePreserving`,
   `PaperLib.QuantumChannel.isTracePreserving_iff_partialTraceRight_choiMatrix`,
   `PaperLib.QuantumChannel.IsTraceNonIncreasing`, and
   `PaperLib.QuantumChannel.IsHermitianPreserving.isTraceNonIncreasing_iff_partialTraceRight_le`.
6. **Quantum operations, channels, and instruments**: `PaperLib.QuantumChannel.IsCPTN`,
   `PaperLib.QuantumChannel.IsCPTP`, `PaperLib.QuantumChannel.isCPTN_iff_choiMatrix`,
   `PaperLib.QuantumChannel.isCPTP_iff_choiMatrix`, `PaperLib.QuantumChannel.convex_setOf_isCPTN`,
   `PaperLib.QuantumChannel.convex_setOf_isCPTP`, `PaperLib.QuantumChannel.isCPTN_sum_smul`,
   `PaperLib.QuantumChannel.isCPTP_sum_smul`, `PaperLib.QuantumChannel.IsCPTN.comp`,
   `PaperLib.QuantumChannel.IsCPTP.comp`, `PaperLib.QuantumChannel.IsQuantumInstrument`, and
   `PaperLib.QuantumChannel.isQuantumInstrument_iff_isTracePreserving`.
7. **Concrete `Fin 2` witnesses**: `PaperLib.QuantumChannel.isCPTP_id`,
   `transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive`,
   and `PaperLib.QuantumChannel.exists_nontrivial_isQuantumInstrument_fin_two`.

## References

* Xuanqiang Zhao, Lei Zhang, Benchi Zhao, Xin Wang, *Power of quantum measurement in simulating
  unphysical operations*, arXiv:2309.09963 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace PaperLib.QuantumChannel

/-! ### Section 1: Choi–Jamiołkowski Isomorphism -/

section ChoiMatrix

private lemma matrix_eq_sum_single {A : Type*} [Fintype A] [DecidableEq A]
    (X : Matrix A A ℂ) :
    X = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ • Matrix.single a₁ a₂ (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  · rw [Finset.sum_eq_single j _ (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    · simp
    · intro a₂ _ ha₂; rw [Matrix.single_apply_of_col_ne _ _ ha₂, mul_zero]
  · intro a₁ _ ha₁
    exact Finset.sum_eq_zero fun a₂ _ ↦ by rw [Matrix.single_apply_of_row_ne ha₁, mul_zero]

/-- The Choi matrix $C_\Phi \in M_{A \times B}(\mathbb{C})$ of $\Phi : M_A(\mathbb{C}) \to
M_B(\mathbb{C})$, with entries $C_\Phi((a_1, b_1), (a_2, b_2)) = \Phi(E_{a_1, a_2})_{b_1, b_2}$.
-/
@[expose] def choiMatrix {A B : Type*} [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2

/-- Explicit entry formula for `PaperLib.QuantumChannel.choiMatrix`. -/
theorem choiMatrix_def {A B : Type*} [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 := rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.choiMatrix`. -/
@[simp, grind =]
theorem choiMatrix_apply {A B : Type*} [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (p q : A × B) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 := by
  simp [choiMatrix]

/-- The Choi matrix of the zero linear map is zero. -/
@[simp, grind =]
theorem choiMatrix_zero {A B : Type*} [DecidableEq A] :
    choiMatrix (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by ext p q; simp

/-- The Choi matrix is additive in the linear map. -/
@[simp, grind =]
theorem choiMatrix_add {A B : Type*} [DecidableEq A]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (Φ + Ψ) = choiMatrix Φ + choiMatrix Ψ := by ext p q; simp

/-- The Choi matrix preserves differences of linear maps. -/
@[simp, grind =]
theorem choiMatrix_sub {A B : Type*} [DecidableEq A]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (Φ - Ψ) = choiMatrix Φ - choiMatrix Ψ := by ext p q; simp

/-- The Choi matrix preserves negations of linear maps. -/
@[simp, grind =]
theorem choiMatrix_neg {A B : Type*} [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (-Φ) = -choiMatrix Φ := by ext p q; simp

/-- The Choi matrix is $\mathbb{C}$-homogeneous. -/
@[simp, grind =]
theorem choiMatrix_smul {A B : Type*} [DecidableEq A]
    (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (c • Φ) = c • choiMatrix Φ := by ext p q; simp

/-- The Choi matrix is $\mathbb{R}$-homogeneous. -/
theorem choiMatrix_real_smul {A B : Type*} [DecidableEq A]
    (r : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (r • Φ) = r • choiMatrix Φ := by ext p q; simp

/-- The Choi matrix distributes over finite sums of linear maps. -/
theorem choiMatrix_sum {ι A B : Type*} [DecidableEq A] (s : Finset ι)
    (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiMatrix (∑ i ∈ s, Φ i) = ∑ i ∈ s, choiMatrix (Φ i) := by
  ext p q; simp [Matrix.sum_apply]

/-- The Choi matrix of the identity map on $M_A(\mathbb{C})$ is the unnormalized maximally
entangled matrix $\sum_{a_1, a_2} E_{a_1, a_2} \otimes E_{a_1, a_2}$. -/
@[simp]
theorem choiMatrix_id {A : Type*} [DecidableEq A] :
    choiMatrix (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) =
      Matrix.of fun p q : A × A ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  ext p q; simp [Matrix.single_apply]

/-- Entrywise formula for the Choi matrix of the identity map. -/
@[grind =]
theorem choiMatrix_id_apply {A : Type*} [DecidableEq A] (p q : A × A) :
    choiMatrix (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) p q =
      if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  simp [Matrix.single_apply]

/-- Reconstruction of $\Phi(X)$ from its Choi matrix $C_\Phi$:
$\Phi(X)_{b_1, b_2} = \sum_{a_1, a_2} X_{a_1, a_2} C_\Phi((a_1, b_1), (a_2, b_2))$. -/
theorem apply_eq_sum_choiMatrix {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix A A ℂ) :
    Φ X = Matrix.of fun b₁ b₂ ↦
      ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * choiMatrix Φ (a₁, b₁) (a₂, b₂) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  ext b₁ b₂
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, choiMatrix_apply]

/-- Entrywise reconstruction of $\Phi(X)_{b_1, b_2}$ from its Choi matrix $C_\Phi$. -/
theorem apply_eq_sum_choiMatrix_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix A A ℂ) (b₁ b₂ : B) :
    Φ X b₁ b₂ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * choiMatrix Φ (a₁, b₁) (a₂, b₂) :=
  congrArg (fun M ↦ M b₁ b₂) (apply_eq_sum_choiMatrix Φ X)

/-- The Choi–Jamiołkowski linear equivalence
$(M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C})) \simeq_{\mathbb{C}} M_{A \times B}(\mathbb{C})$.
-/
@[expose] def choiEquiv {A B : Type*} [Fintype A] [DecidableEq A] :
    (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) ≃ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := choiMatrix
  invFun C :=
    { toFun := fun X ↦ Matrix.of fun b₁ b₂ ↦
        ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * C (a₁, b₁) (a₂, b₂)
      map_add' := fun X Y ↦ by ext b₁ b₂; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by ext b₁ b₂; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  left_inv Φ := by ext X b₁ b₂; exact (apply_eq_sum_choiMatrix_apply Φ X b₁ b₂).symm
  right_inv C := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [choiMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a₁ _ (fun h ↦ False.elim (h (Finset.mem_univ a₁)))]
    · rw [Finset.sum_eq_single a₂ _ (fun h ↦ False.elim (h (Finset.mem_univ a₂)))]
      · simp
      · intro j _ hj; simp [hj.symm]
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  map_add' := choiMatrix_add
  map_smul' := choiMatrix_smul

/-- Forward evaluation of `PaperLib.QuantumChannel.choiEquiv` yields
`PaperLib.QuantumChannel.choiMatrix`. -/
@[simp, grind =]
theorem choiEquiv_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiEquiv Φ = choiMatrix Φ := rfl

/-- Inverse evaluation of `PaperLib.QuantumChannel.choiEquiv` reconstructs a linear map from a
matrix. -/
@[simp, grind =]
theorem choiEquiv_symm_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (C : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) :
    choiEquiv.symm C X = Matrix.of fun b₁ b₂ ↦
      ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * C (a₁, b₁) (a₂, b₂) := by
  simp [choiEquiv]

end ChoiMatrix

/-! ### Section 2: Ancilla-Identity Amplification (`tensorId`) -/

section TensorId

/-- The tensor-product amplification $\mathrm{id}_C \otimes \Phi :
M_{C \times A}(\mathbb{C}) \to M_{C \times B}(\mathbb{C})$ applying $\Phi$ blockwise. -/
@[expose] def tensorId (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix (C × A) (C × A) ℂ →ₗ[ℂ] Matrix (C × B) (C × B) ℂ where
  toFun M := Matrix.of fun p q ↦ Φ (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) p.2 q.2
  map_add' M N := by
    ext p q
    have hadd : (Matrix.of fun a₁ a₂ ↦ (M + N) (p.1, a₁) (q.1, a₂)) =
        (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) +
          (Matrix.of fun a₁ a₂ ↦ N (p.1, a₁) (q.1, a₂)) := by ext; simp
    simp only [Matrix.of_apply]
    rw [hadd, map_add]
    simp
  map_smul' c M := by
    ext p q
    have hsmul : (Matrix.of fun a₁ a₂ ↦ (c • M) (p.1, a₁) (q.1, a₂)) =
        c • (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) := by ext; simp
    simp only [Matrix.of_apply, RingHom.id_apply]
    rw [hsmul, map_smul]
    simp

/-- Explicit block-entry formula for `PaperLib.QuantumChannel.tensorId`. -/
theorem tensorId_def (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : Matrix (C × A) (C × A) ℂ) :
    tensorId C Φ M =
      Matrix.of fun p q ↦ Φ (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) p.2 q.2 := rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.tensorId`. -/
@[simp, grind =]
theorem tensorId_apply (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : Matrix (C × A) (C × A) ℂ) (p q : C × B) :
    tensorId C Φ M p q = Φ (Matrix.of fun a₁ a₂ ↦ M (p.1, a₁) (q.1, a₂)) p.2 q.2 := by
  simp [tensorId]

/-- Tensoring with the identity sends the zero map to zero. -/
@[simp, grind =]
theorem tensorId_zero (C : Type*) {A B : Type*} :
    tensorId C (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by ext M p q; simp

/-- Tensoring with the identity is additive in the linear map. -/
@[simp, grind =]
theorem tensorId_add (C : Type*) {A B : Type*}
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (Φ + Ψ) = tensorId C Φ + tensorId C Ψ := by ext M p q; simp

/-- Tensoring with the identity preserves differences of linear maps. -/
@[simp, grind =]
theorem tensorId_sub (C : Type*) {A B : Type*}
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (Φ - Ψ) = tensorId C Φ - tensorId C Ψ := by ext M p q; simp

/-- Tensoring with the identity preserves negations of linear maps. -/
@[simp, grind =]
theorem tensorId_neg (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (-Φ) = -tensorId C Φ := by ext M p q; simp

/-- Tensoring with the identity is $\mathbb{C}$-homogeneous in the linear map. -/
@[simp, grind =]
theorem tensorId_smul (C : Type*) {A B : Type*}
    (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (c • Φ) = c • tensorId C Φ := by ext M p q; simp

/-- Tensoring with the identity is $\mathbb{R}$-homogeneous in the linear map. -/
theorem tensorId_real_smul (C : Type*) {A B : Type*}
    (r : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (r • Φ) = r • tensorId C Φ := by ext M p q; simp

/-- Tensoring with the identity distributes over finite sums of linear maps. -/
theorem tensorId_sum {ι : Type*} (C : Type*) {A B : Type*}
    (s : Finset ι) (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (∑ i ∈ s, Φ i) = ∑ i ∈ s, tensorId C (Φ i) := by
  ext M p q; simp [Matrix.sum_apply]

/-- Tensoring the identity map with the identity yields the identity map. -/
@[simp]
theorem tensorId_id (C A : Type*) :
    tensorId C (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) = LinearMap.id := by
  ext M ⟨c₁, a₁⟩ ⟨c₂, a₂⟩; simp

/-- Functoriality of `tensorId` under composition:
$(\mathrm{id}_C \otimes (\Psi \circ \Phi)) = (\mathrm{id}_C \otimes \Psi) \circ
(\mathrm{id}_C \otimes \Phi)$. -/
@[simp]
theorem tensorId_comp (C : Type*) {A B D : Type*}
    (Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    tensorId C (Ψ.comp Φ) = (tensorId C Ψ).comp (tensorId C Φ) := by
  ext M ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  simp only [tensorId_apply, LinearMap.comp_apply]
  have heta : (Matrix.of fun b₁ b₂ ↦
      Φ (Matrix.of fun a₁ a₂ ↦ M (c₁, a₁) (c₂, a₂)) b₁ b₂) =
      Φ (Matrix.of fun a₁ a₂ ↦ M (c₁, a₁) (c₂, a₂)) := by ext; simp
  rw [heta]

/-- Action of `tensorId C Φ` on a Kronecker product:
$(\mathrm{id}_C \otimes \Phi)(X \otimes Y) = X \otimes \Phi(Y)$. -/
@[simp, grind =]
theorem tensorId_kronecker (C : Type*) {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix C C ℂ) (Y : Matrix A A ℂ) :
    tensorId C Φ (X ⊗ₖ Y) = X ⊗ₖ Φ Y := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  have hblock : (Matrix.of fun a₁ a₂ ↦ (X ⊗ₖ Y) (c₁, a₁) (c₂, a₂)) = X c₁ c₂ • Y := by
    ext a₁ a₂; simp
  rw [tensorId_apply, hblock, map_smul]
  simp

/-- Partial trace over the ancilla $C$ commutes with `tensorId C Φ`:
$\mathrm{Tr}_C((\mathrm{id}_C \otimes \Phi)(M)) = \Phi(\mathrm{Tr}_C(M))$. -/
@[simp, grind =]
theorem partialTraceLeft_tensorId (C : Type*) {A B : Type*} [Fintype C]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : Matrix (C × A) (C × A) ℂ) :
    Matrix.partialTraceLeft (tensorId C Φ M) = Φ (Matrix.partialTraceLeft M) := by
  ext b₁ b₂
  simp only [Matrix.partialTraceLeft_apply, tensorId_apply]
  have harg : (∑ c : C, Matrix.of fun a₁ a₂ ↦ M (c, a₁) (c, a₂)) =
      Matrix.partialTraceLeft M := by ext a₁ a₂; simp [Matrix.sum_apply]
  have hsum : (∑ c : C, Φ (Matrix.of fun a₁ a₂ ↦ M (c, a₁) (c, a₂))) =
      Φ (Matrix.partialTraceLeft M) := by rw [← map_sum, harg]
  simpa only [Matrix.sum_apply] using congrArg (fun Z : Matrix B B ℂ ↦ Z b₁ b₂) hsum

/-- Trace of an amplified matrix:
$\mathrm{Tr}((\mathrm{id}_C \otimes \Phi)(M)) = \mathrm{Tr}(\Phi(\mathrm{Tr}_C(M)))$. -/
@[simp, grind =]
theorem trace_tensorId (C : Type*) {A B : Type*} [Fintype C] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : Matrix (C × A) (C × A) ℂ) :
    (tensorId C Φ M).trace = (Φ (Matrix.partialTraceLeft M)).trace := by
  rw [← Matrix.trace_partialTraceLeft (tensorId C Φ M), partialTraceLeft_tensorId]

end TensorId

/-! ### Section 3: Hermitian-Preserving Linear Maps -/

section HermitianPreserving

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is
*Hermitian-preserving* if $\Phi(X)$ is Hermitian whenever $X$ is Hermitian. -/
@[expose] def IsHermitianPreserving {A B : Type*} (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian

/-- Explicit definition of `PaperLib.QuantumChannel.IsHermitianPreserving`. -/
theorem isHermitianPreserving_def {A B : Type*} (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHermitianPreserving Φ = (∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsHermitianPreserving`. -/
@[grind =]
theorem isHermitianPreserving_iff {A B : Type*} (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian :=
  Iff.rfl

/-- Applying a Hermitian-preserving map to a Hermitian matrix yields a Hermitian matrix. -/
theorem IsHermitianPreserving.apply {A B : Type*} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHermitianPreserving Φ) {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (Φ X).IsHermitian := hΦ X hX

/-- A Hermitian-preserving $\mathbb{C}$-linear map commutes with conjugate transposition on all
matrices: $\Phi(X^*) = \Phi(X)^*$. -/
theorem IsHermitianPreserving.map_conjTranspose {A B : Type*}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    (X : Matrix A A ℂ) : Φ Xᴴ = (Φ X)ᴴ := by
  obtain ⟨H₁, hH₁_def⟩ : ∃ H₁ : Matrix A A ℂ, H₁ = (1 / 2 : ℂ) • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂_def⟩ : ∃ H₂ : Matrix A A ℂ, H₂ = (-(Complex.I / 2) : ℂ) • (X - Xᴴ) := ⟨_, rfl⟩
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp only [hH₁_def, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, star_mul', star_add, star_star]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]; ring
  have hH₂ : H₂.IsHermitian := by
    ext i j
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [hH₂_def, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, star_mul', star_sub, star_star, star_neg, star_div₀, hI, star_ofNat]
    ring
  have hX : X = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [hH₁_def, hH₂_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    calc X i j
        = (1 / 2 : ℂ) * (X i j + star (X j i)) +
            (-(Complex.I * Complex.I) / 2 : ℂ) * (X i j - star (X j i)) := by
          rw [Complex.I_mul_I]; ring
      _ = (1 / 2 : ℂ) * (X i j + star (X j i)) +
            Complex.I * (-(Complex.I / 2 : ℂ) * (X i j - star (X j i))) := by ring
  have hXh : Xᴴ = H₁ - Complex.I • H₂ := by
    ext i j
    simp only [hH₁_def, hH₂_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    calc star (X j i)
        = (1 / 2 : ℂ) * (X i j + star (X j i)) -
            (-(Complex.I * Complex.I) / 2 : ℂ) * (X i j - star (X j i)) := by
          rw [Complex.I_mul_I]; ring
      _ = (1 / 2 : ℂ) * (X i j + star (X j i)) -
            Complex.I * (-(Complex.I / 2 : ℂ) * (X i j - star (X j i))) := by ring
  have h1 : Φ Xᴴ = Φ H₁ - Complex.I • Φ H₂ := by
    rw [hXh, map_sub, map_smul]
  have h2 : (Φ X)ᴴ = Φ H₁ - Complex.I • Φ H₂ := by
    rw [hX, map_add, map_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      (hΦ H₁ hH₁).eq, (hΦ H₂ hH₂).eq, RCLike.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  exact h1.trans h2.symm

/-- A $\mathbb{C}$-linear map is Hermitian-preserving iff it commutes with conjugate transposition.
-/
theorem isHermitianPreserving_iff_map_conjTranspose {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHermitianPreserving Φ ↔ ∀ X : Matrix A A ℂ, Φ Xᴴ = (Φ X)ᴴ :=
  ⟨fun hΦ ↦ hΦ.map_conjTranspose, fun h X hX ↦ by change (Φ X)ᴴ = Φ X; rw [← h X, hX.eq]⟩

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is Hermitian-preserving
if and only if its Choi matrix $C_\Phi$ is Hermitian. -/
theorem isHermitianPreserving_iff_isHermitian_choiMatrix {A B : Type*} [Finite A] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHermitianPreserving Φ ↔ (choiMatrix Φ).IsHermitian := by
  have := Fintype.ofFinite A
  constructor
  · intro hΦ
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.conjTranspose_apply, choiMatrix_apply]
    have hsingle : (Matrix.single a₂ a₁ (1 : ℂ))ᴴ = Matrix.single a₁ a₂ (1 : ℂ) := by
      ext i j; simp [Matrix.single_apply, and_comm]
    have hmap := congrArg (fun Z : Matrix B B ℂ ↦ Z b₁ b₂)
      (hΦ.map_conjTranspose (Matrix.single a₂ a₁ (1 : ℂ)))
    simpa [hsingle] using hmap.symm
  · intro hC X hX
    ext b₁ b₂
    rw [Matrix.conjTranspose_apply, apply_eq_sum_choiMatrix_apply,
      apply_eq_sum_choiMatrix_apply, star_sum]
    simp_rw [star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
    have hX' : star (X a₁ a₂) = X a₂ a₁ := by
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq a₂) a₁
    have hC' : star (choiMatrix Φ (a₁, b₂) (a₂, b₁)) = choiMatrix Φ (a₂, b₁) (a₁, b₂) := by
      simpa only [Matrix.conjTranspose_apply] using
        congrFun (congrFun hC.eq (a₂, b₁)) (a₁, b₂)
    rw [hX', hC']

/-- A Hermitian-preserving map commutes with conjugate transposition after ancilla amplification:
$(\mathrm{id}_C \otimes \Phi)(M^*) = (\mathrm{id}_C \otimes \Phi)(M)^*$. -/
theorem tensorId_conjTranspose (C : Type*) {A B : Type*}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ)
    (M : Matrix (C × A) (C × A) ℂ) :
    tensorId C Φ Mᴴ = (tensorId C Φ M)ᴴ := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, tensorId_apply]
  have hinner : (Matrix.of fun a₁ a₂ ↦ star (M (c₂, a₂) (c₁, a₁))) =
      (Matrix.of fun a₁ a₂ ↦ M (c₂, a₁) (c₁, a₂))ᴴ := by
    ext a₁ a₂; simp
  rw [hinner, hΦ.map_conjTranspose, Matrix.conjTranspose_apply]

/-- Ancilla-identity amplification $\mathrm{id}_C \otimes \Phi$ preserves Hermiticity whenever
$\Phi$ does. -/
theorem IsHermitianPreserving.tensorId (C : Type*) {A B : Type*}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    IsHermitianPreserving (PaperLib.QuantumChannel.tensorId C Φ) := by
  intro M hM
  change (PaperLib.QuantumChannel.tensorId C Φ M)ᴴ = PaperLib.QuantumChannel.tensorId C Φ M
  rw [← tensorId_conjTranspose C hΦ M, hM.eq]

/-- The zero map is Hermitian-preserving. -/
theorem isHermitianPreserving_zero {A B : Type*} :
    IsHermitianPreserving (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by intro X _; simp

/-- Sums of Hermitian-preserving maps are Hermitian-preserving. -/
theorem IsHermitianPreserving.add {A B : Type*} {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHermitianPreserving Φ) (hΨ : IsHermitianPreserving Ψ) :
    IsHermitianPreserving (Φ + Ψ) := fun X hX ↦ (hΦ X hX).add (hΨ X hX)

/-- Differences of Hermitian-preserving maps are Hermitian-preserving. -/
theorem IsHermitianPreserving.sub {A B : Type*} {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHermitianPreserving Φ) (hΨ : IsHermitianPreserving Ψ) :
    IsHermitianPreserving (Φ - Ψ) := fun X hX ↦ (hΦ X hX).sub (hΨ X hX)

/-- Negations of Hermitian-preserving maps are Hermitian-preserving. -/
theorem IsHermitianPreserving.neg {A B : Type*} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHermitianPreserving Φ) : IsHermitianPreserving (-Φ) := fun X hX ↦ (hΦ X hX).neg

/-- Real scalar multiples of Hermitian-preserving maps are Hermitian-preserving. -/
theorem IsHermitianPreserving.smul {A B : Type*} (r : ℝ)
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    IsHermitianPreserving (r • Φ) := fun X hX ↦ (hΦ X hX).smul (IsSelfAdjoint.all r)

/-- The identity map is Hermitian-preserving. -/
theorem isHermitianPreserving_id {A : Type*} :
    IsHermitianPreserving (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := fun _ hX ↦ hX

/-- Compositions of Hermitian-preserving maps are Hermitian-preserving. -/
theorem IsHermitianPreserving.comp {A B D : Type*}
    {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΨ : IsHermitianPreserving Ψ) (hΦ : IsHermitianPreserving Φ) :
    IsHermitianPreserving (Ψ.comp Φ) := fun X hX ↦ hΨ (Φ X) (hΦ X hX)

/-- Finite sums of Hermitian-preserving maps are Hermitian-preserving. -/
theorem isHermitianPreserving_sum {ι A B : Type*} (s : Finset ι)
    (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΦ : ∀ i ∈ s, IsHermitianPreserving (Φ i)) :
    IsHermitianPreserving (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHermitianPreserving_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hΦ i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj))

end HermitianPreserving

/-! ### Section 4: Completely Positive Maps, Choi's Theorem, and Kraus Representations -/

section CompletelyPositive

private def toCStarMap {A B : Type*} (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ where
  toFun X := CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
  map_add' X Y := by
    change CStarMatrix.ofMatrix
        (Φ (CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y)) =
      CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X)) +
        CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm Y))
    rw [map_add]; rfl
  map_smul' c X := by
    change CStarMatrix.ofMatrix (Φ (c • CStarMatrix.ofMatrix.symm X)) =
      c • CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
    rw [map_smul]; rfl

private lemma blockDiag_conjTranspose_mul_mul_blockDiag_apply {C A B : Type*}
    [Fintype C] [DecidableEq C] [Fintype A]
    (M : Matrix (C × A) (C × A) ℂ) (K : Matrix A B ℂ) (c₁ c₂ : C) (b₁ b₂ : B) :
    let W : Matrix (C × A) (C × B) ℂ := fun p q ↦ if p.1 = q.1 then K p.2 q.2 else 0
    (Wᴴ * M * W) (c₁, b₁) (c₂, b₂) =
      ((Kᴴ * (Matrix.of fun a₁ a₂ ↦ M (c₁, a₁) (c₂, a₂)) : Matrix B A ℂ) * K) b₁ b₂ := by
  intro W
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have h1 (a₂ : A) :
      (∑ p : C × A, star (W p (c₁, b₁)) * M p (c₂, a₂)) =
        ∑ a₁ : A, star (K a₁ b₁) * M (c₁, a₁) (c₂, a₂) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c₁]
    · exact Finset.sum_congr rfl fun a₁ _ ↦ by
        rw [show W (c₁, a₁) (c₁, b₁) = K a₁ b₁ by simp [W]]
    · intro x _ hx; exact Finset.sum_eq_zero fun a₁ _ ↦ by simp [W, hx]
    · intro h; exact False.elim (h (Finset.mem_univ c₁))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c₂]
  · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [h1 a₂, show W (c₂, a₂) (c₂, b₂) = K a₂ b₂ by simp [W]]
  · intro x _ hx; exact Finset.sum_eq_zero fun a₂ _ ↦ by simp [W, hx]
  · intro h; exact False.elim (h (Finset.mem_univ c₂))

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is *completely
positive* if every ancilla amplification $\mathrm{id}_{\mathrm{Fin}\,k} \otimes \Phi$ preserves
positive semidefiniteness. -/
@[expose] def IsCompletelyPositive {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × A) (Fin k × A) ℂ),
    M.PosSemidef → (tensorId (Fin k) Φ M).PosSemidef

/-- Explicit definition of `PaperLib.QuantumChannel.IsCompletelyPositive`. -/
theorem isCompletelyPositive_def {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ =
      (∀ (k : ℕ) (M : Matrix (Fin k × A) (Fin k × A) ℂ),
        M.PosSemidef → (tensorId (Fin k) Φ M).PosSemidef) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsCompletelyPositive`. -/
@[grind =]
theorem isCompletelyPositive_iff {A B : Type*}
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (M : Matrix (Fin k × A) (Fin k × A) ℂ),
        M.PosSemidef → (tensorId (Fin k) Φ M).PosSemidef :=
  Iff.rfl

private lemma blockFlatten_map_toCStarMap {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)) :
    CStarMatrix.blockNonUnitalStarAlgEquiv (M.map (toCStarMap Φ)) =
      CStarMatrix.ofMatrix (tensorId (Fin k) Φ
        (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M))) := by
  apply CStarMatrix.ext
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
    CStarMatrix.ofMatrix_apply, tensorId_apply]
  have hinner : (Matrix.of fun a₁ a₂ ↦
      (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)) (i, a₁) (j, a₂)) =
      CStarMatrix.ofMatrix.symm (M i j) := by ext a₁ a₂; simp
  rw [hinner]
  rfl

private lemma isCompletelyPositive_iff_cstar {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)),
        0 ≤ M → 0 ≤ M.map (toCStarMap Φ) := by
  constructor
  · intro hΦ k M hM
    let M' : Matrix (Fin k × A) (Fin k × A) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)
    have hM' : M'.PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp
        ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      blockFlatten_map_toCStarMap Φ k M]
    exact CStarMatrix.nonneg_iff_posSemidef.mpr (hΦ k M' hM')
  · intro hΦ k M' hM'
    let M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ) :=
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M')
    have hM : 0 ≤ M :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff (CStarMatrix.ofMatrix M')).mpr
        (CStarMatrix.nonneg_iff_posSemidef.mpr hM')
    have hpos : 0 ≤ CStarMatrix.ofMatrix (tensorId (Fin k) Φ M') := by
      have hflat := blockFlatten_map_toCStarMap Φ k M
      have hM_eq : CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M) = M' := by
        ext p q; simp [M]
      rw [hM_eq] at hflat
      rw [← hflat, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
      exact hΦ k M hM
    have hpos' : (CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrix (tensorId (Fin k) Φ M'))).PosSemidef :=
      CStarMatrix.nonneg_iff_posSemidef.mp hpos
    rwa [Equiv.symm_apply_apply] at hpos'

private lemma choiMatrix_posSemidef_iff_cstar {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (choiMatrix Φ).PosSemidef ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarMap Φ) := by
  have hflat : CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (toCStarMap Φ)) =
      CStarMatrix.ofMatrix (choiMatrix Φ) := by
    apply CStarMatrix.ext
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
      CStarMatrix.ofMatrix_apply, choiMatrix_apply]
    have hinner : CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis a₁ a₂) =
        Matrix.single a₁ a₂ (1 : ℂ) := by
      ext i j; simp [CStarMatrix.stdBasis_apply, Matrix.single_apply]
    change Φ (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis a₁ a₂)) b₁ b₂ =
      Φ (Matrix.single a₁ a₂ (1 : ℂ)) b₁ b₂
    rw [hinner]
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, hflat]
  have hiff : 0 ≤ CStarMatrix.ofMatrix (choiMatrix Φ) ↔
      (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (choiMatrix Φ))).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef
  rw [Equiv.symm_apply_apply] at hiff
  exact hiff.symm

/-- **Choi's Theorem**: a $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is
completely positive if and only if its Choi matrix $C_\Phi$ is positive semidefinite. -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef {A B : Type*}
    [Finite A] [Finite B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔ (choiMatrix Φ).PosSemidef := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  rw [isCompletelyPositive_iff_cstar, choiMatrix_posSemidef_iff_cstar]
  exact (CStarMatrix.choi_tfae (toCStarMap Φ)).out 1 4

/-- Every finite Kraus sum $X \mapsto \sum_{s \in \iota} K_s^* X K_s$ is completely positive. -/
theorem isCompletelyPositive_of_kraus {ι A B : Type*} [Fintype ι] [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (K : ι → Matrix A B ℂ)
    (hK : ∀ X : Matrix A A ℂ, Φ X = ∑ s : ι, (K s)ᴴ * X * K s) :
    IsCompletelyPositive Φ := by
  intro k M hM
  let W : ι → Matrix (Fin k × A) (Fin k × B) ℂ :=
    fun s p q ↦ if p.1 = q.1 then K s p.2 q.2 else 0
  have hsum : tensorId (Fin k) Φ M = ∑ s : ι, (W s)ᴴ * M * W s := by
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    simp only [tensorId_apply, hK, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (blockDiag_conjTranspose_mul_mul_blockDiag_apply M (K s) c₁ c₂ b₁ b₂).symm
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun s _ ↦ hM.conjTranspose_mul_mul_same (W s)

/-- Every finite Kraus sum $X \mapsto \sum_{s \in \iota} L_s X L_s^*$ is completely positive. -/
theorem isCompletelyPositive_of_kraus_mul_conjTranspose {ι A B : Type*}
    [Fintype ι] [Fintype A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (L : ι → Matrix B A ℂ)
    (hL : ∀ X : Matrix A A ℂ, Φ X = ∑ s : ι, L s * X * (L s)ᴴ) :
    IsCompletelyPositive Φ :=
  isCompletelyPositive_of_kraus (fun s ↦ (L s)ᴴ) fun X ↦ by
    simpa only [Matrix.conjTranspose_conjTranspose] using hL X

/-- **Kraus Representation Theorem** ($K_s^* X K_s$ form): $\Phi$ is completely positive iff
$\Phi(X) = \sum_{s \in A \times B} K_s^* X K_s$ for some
$K : A \times B \to M_{A \times B}(\mathbb{C})$. -/
theorem isCompletelyPositive_iff_exists_kraus {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ K : (A × B) → Matrix A B ℂ,
        ∀ X : Matrix A A ℂ, Φ X = ∑ s : A × B, (K s)ᴴ * X * K s := by
  classical
  refine ⟨fun hΦ ↦ ?_, fun ⟨K, hK⟩ ↦ isCompletelyPositive_of_kraus K hK⟩
  rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_posSemidef_iff_cstar,
    CStarMatrix.choiMatrix_nonneg_iff_exists_kraus] at hΦ
  obtain ⟨K, hK⟩ := hΦ
  refine ⟨fun s ↦ CStarMatrix.ofMatrix.symm (K s), fun X ↦ ?_⟩
  ext b₁ b₂
  have h1 := congrArg (fun Z ↦ Z b₁ b₂) (hK (CStarMatrix.ofMatrix X))
  simpa [toCStarMap, CStarMatrix.sum_apply, CStarMatrix.mul_apply,
    CStarMatrix.conjTranspose_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using h1

/-- **Kraus Representation Theorem** ($L_s X L_s^*$ form): $\Phi$ is completely positive iff
$\Phi(X) = \sum_{s \in A \times B} L_s X L_s^*$ for some
$L : A \times B \to M_{B \times A}(\mathbb{C})$. -/
theorem isCompletelyPositive_iff_exists_kraus_mul_conjTranspose {A B : Type*}
    [Fintype A] [Fintype B] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCompletelyPositive Φ ↔
      ∃ L : (A × B) → Matrix B A ℂ,
        ∀ X : Matrix A A ℂ, Φ X = ∑ s : A × B, L s * X * (L s)ᴴ := by
  rw [isCompletelyPositive_iff_exists_kraus]
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨fun s ↦ (K s)ᴴ, fun X ↦ by
      simpa only [Matrix.conjTranspose_conjTranspose] using hK X⟩,
    fun ⟨L, hL⟩ ↦ ⟨fun s ↦ (L s)ᴴ, fun X ↦ by
      simpa only [Matrix.conjTranspose_conjTranspose] using hL X⟩⟩

/-- Ancilla-identity amplification $\mathrm{id}_C \otimes \Phi$ preserves complete positivity for
any finite ancilla index type $C$ in an arbitrary universe. -/
theorem IsCompletelyPositive.tensorId (C : Type*) {A B : Type*}
    [Finite C] [Finite A] [Finite B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (PaperLib.QuantumChannel.tensorId C Φ) := by
  classical
  have := Fintype.ofFinite C
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨K, hK⟩ := (isCompletelyPositive_iff_exists_kraus Φ).mp hΦ
  let K' : (A × B) → Matrix (C × A) (C × B) ℂ :=
    fun s p q ↦ if p.1 = q.1 then K s p.2 q.2 else 0
  refine isCompletelyPositive_of_kraus K' fun M ↦ ?_
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  simp only [tensorId_apply, hK, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact (blockDiag_conjTranspose_mul_mul_blockDiag_apply M (K s) c₁ c₂ b₁ b₂).symm

/-- Every completely positive map preserves positive semidefiniteness. -/
theorem IsCompletelyPositive.posSemidef {A B : Type*}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCompletelyPositive Φ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have hkron : ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hX
  have hamp :
      (PaperLib.QuantumChannel.tensorId (Fin 1) Φ
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X)).PosSemidef :=
    hΦ 1 _ hkron
  rw [tensorId_kronecker] at hamp
  have hsub : ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Φ X).submatrix
      (fun b : B ↦ ((0 : Fin 1), b)) (fun b : B ↦ ((0 : Fin 1), b)) = Φ X := by
    ext b₁ b₂; simp
  exact hsub ▸ hamp.submatrix (fun b : B ↦ ((0 : Fin 1), b))

/-- Every completely positive map is Hermitian-preserving. -/
theorem IsCompletelyPositive.isHermitianPreserving {A B : Type*} [Finite A] [Finite B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCompletelyPositive Φ) :
    IsHermitianPreserving Φ := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  exact (isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mpr
    ((isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hΦ).isHermitian

/-- The zero map is completely positive. -/
theorem isCompletelyPositive_zero {A B : Type*} :
    IsCompletelyPositive (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  intro k _ _; simp [Matrix.PosSemidef.zero]

/-- Sums of completely positive maps are completely positive. -/
theorem IsCompletelyPositive.add {A B : Type*}
    {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := by
  intro k M hM
  rw [tensorId_add, LinearMap.add_apply]
  exact (hΦ k M hM).add (hΨ k M hM)

/-- Nonnegative real scalar multiples of completely positive maps are completely positive. -/
theorem IsCompletelyPositive.smul {A B : Type*}
    {r : ℝ} (hr : 0 ≤ r) {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsCompletelyPositive Φ) : IsCompletelyPositive (r • Φ) := by
  intro k M hM
  rw [tensorId_real_smul, LinearMap.smul_apply]
  exact (hΦ k M hM).smul hr

/-- The identity map on $M_A(\mathbb{C})$ is completely positive. -/
theorem isCompletelyPositive_id {A : Type*} :
    IsCompletelyPositive (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := by
  intro k M hM; simpa using hM

/-- Compositions of completely positive maps are completely positive. -/
theorem IsCompletelyPositive.comp {A B D : Type*}
    {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΨ : IsCompletelyPositive Ψ) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (Ψ.comp Φ) := by
  intro k M hM
  rw [tensorId_comp, LinearMap.comp_apply]
  exact hΨ k _ (hΦ k M hM)

/-- Finite sums of completely positive maps are completely positive. -/
theorem isCompletelyPositive_sum {ι A B : Type*} (s : Finset ι)
    (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hΦ : ∀ i ∈ s, IsCompletelyPositive (Φ i)) :
    IsCompletelyPositive (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isCompletelyPositive_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hΦ i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj))

end CompletelyPositive

/-! ### Section 5: Trace-Preserving and Trace-Non-Increasing Linear Maps -/

section TraceProperties

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is
*trace-preserving* if $\mathrm{Tr}(\Phi(X)) = \mathrm{Tr}(X)$ for all $X \in M_A(\mathbb{C})$. -/
@[expose] def IsTracePreserving {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace

/-- Explicit definition of `PaperLib.QuantumChannel.IsTracePreserving`. -/
theorem isTracePreserving_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTracePreserving Φ = (∀ X : Matrix A A ℂ, (Φ X).trace = X.trace) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsTracePreserving`. -/
@[grind =]
theorem isTracePreserving_iff {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTracePreserving Φ ↔ ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace := Iff.rfl

/-- Applying a trace-preserving map preserves the matrix trace. -/
theorem IsTracePreserving.apply {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTracePreserving Φ) (X : Matrix A A ℂ) :
    (Φ X).trace = X.trace := hΦ X

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is trace-preserving if
and only if $\mathrm{Tr}_B(C_\Phi) = I_A$. -/
theorem isTracePreserving_iff_partialTraceRight_choiMatrix {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTracePreserving Φ ↔ Matrix.partialTraceRight (choiMatrix Φ) = 1 := by
  constructor
  · intro hΦ
    ext a₁ a₂
    rw [Matrix.partialTraceRight_apply]
    have htr : (∑ b : B, choiMatrix Φ (a₁, b) (a₂, b)) =
        (Φ (Matrix.single a₁ a₂ (1 : ℂ))).trace := rfl
    rw [htr, hΦ (Matrix.single a₁ a₂ (1 : ℂ)), Matrix.trace]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · simp [ha]
  · intro hpt X
    calc (Φ X).trace
        = ∑ b : B, ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * choiMatrix Φ (a₁, b) (a₂, b) := by
          simp only [Matrix.trace, Matrix.diag_apply, apply_eq_sum_choiMatrix_apply]
      _ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * (∑ b : B, choiMatrix Φ (a₁, b) (a₂, b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a₂ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * Matrix.partialTraceRight (choiMatrix Φ) a₁ a₂ := by
          simp [Matrix.partialTraceRight_apply]
      _ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * (1 : Matrix A A ℂ) a₁ a₂ := by rw [hpt]
      _ = X.trace := by simp [Matrix.trace, Matrix.one_apply]

/-- The identity map is trace-preserving. -/
theorem isTracePreserving_id {A : Type*} [Fintype A] :
    IsTracePreserving (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := fun _ ↦ rfl

/-- Compositions of trace-preserving maps are trace-preserving. -/
theorem IsTracePreserving.comp {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΨ : IsTracePreserving Ψ) (hΦ : IsTracePreserving Φ) :
    IsTracePreserving (Ψ.comp Φ) := fun X ↦ (hΨ (Φ X)).trans (hΦ X)

/-- Ancilla-identity amplification $\mathrm{id}_C \otimes \Phi$ preserves trace preservation. -/
theorem IsTracePreserving.tensorId (C : Type*) {A B : Type*}
    [Fintype C] [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTracePreserving Φ) :
    IsTracePreserving (tensorId C Φ) := by
  intro M
  rw [trace_tensorId, hΦ (Matrix.partialTraceLeft M), Matrix.trace_partialTraceLeft]

/-- Affine real combinations of trace-preserving maps are trace-preserving. -/
theorem isTracePreserving_sum_smul {ι A B : Type*} [Fintype A] [Fintype B] (s : Finset ι)
    (w : ι → ℝ) (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hw1 : ∑ i ∈ s, w i = 1) (hΦ : ∀ i ∈ s, IsTracePreserving (Φ i)) :
    IsTracePreserving (∑ i ∈ s, w i • Φ i) := by
  intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
    Complex.real_smul]
  calc ∑ i ∈ s, (w i : ℂ) * (Φ i X).trace
      = ∑ i ∈ s, (w i : ℂ) * X.trace :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hΦ i hi X]
    _ = ((∑ i ∈ s, w i : ℝ) : ℂ) * X.trace := by
        rw [← Finset.sum_mul, Complex.ofReal_sum]
    _ = X.trace := by rw [hw1, Complex.ofReal_one, one_mul]

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is
*trace-non-increasing* if $\mathrm{Tr}(\Phi(X)) \le \mathrm{Tr}(X)$ for all $X \succeq 0$. -/
@[expose] def IsTraceNonIncreasing {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace

/-- Explicit definition of `PaperLib.QuantumChannel.IsTraceNonIncreasing`. -/
theorem isTraceNonIncreasing_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTraceNonIncreasing Φ =
      (∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsTraceNonIncreasing`. -/
@[grind =]
theorem isTraceNonIncreasing_iff {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTraceNonIncreasing Φ ↔ ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace :=
  Iff.rfl

/-- Applying a trace-non-increasing map to a PSD matrix does not increase its trace. -/
theorem IsTraceNonIncreasing.apply {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTraceNonIncreasing Φ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (Φ X).trace ≤ X.trace := hΦ X hX

/-- Every trace-preserving map is trace-non-increasing. -/
theorem IsTracePreserving.isTraceNonIncreasing {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTracePreserving Φ) :
    IsTraceNonIncreasing Φ := fun X _ ↦ (hΦ X).le

private lemma trace_isHermitian_im {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : M.trace.im = 0 := by
  have hconj : star M.trace = M.trace := by rw [← Matrix.trace_conjTranspose, hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- For a Hermitian-preserving linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, $\Phi$ is
trace-non-increasing if and only if $I_A - \mathrm{Tr}_B(C_\Phi) \succeq 0$. -/
theorem IsHermitianPreserving.isTraceNonIncreasing_iff_partialTraceRight_le
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    IsTraceNonIncreasing Φ ↔ (1 - Matrix.partialTraceRight (choiMatrix Φ)).PosSemidef := by
  let P : Matrix A A ℂ := Matrix.partialTraceRight (choiMatrix Φ)
  have hC : (choiMatrix Φ).IsHermitian :=
    (isHermitianPreserving_iff_isHermitian_choiMatrix Φ).mp hΦ
  have hP : P.IsHermitian := by
    change Pᴴ = P
    rw [← Matrix.partialTraceRight_conjTranspose, hC.eq]
  have h1Pt : (1 - Pᵀ).IsHermitian := Matrix.isHermitian_one.sub hP.transpose
  have htr_eq (X : Matrix A A ℂ) : (Pᵀ * X).trace = (Φ X).trace := by
    calc (Pᵀ * X).trace
        = ∑ a₁ : A, ∑ a₂ : A, P a₂ a₁ * X a₂ a₁ := by
          simp [Matrix.trace, Matrix.mul_apply]
      _ = ∑ a₁ : A, ∑ a₂ : A, ∑ b : B, X a₂ a₁ * choiMatrix Φ (a₂, b) (a₁, b) := by
          refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
          dsimp only [P]
          rw [mul_comm, Matrix.partialTraceRight_apply, Finset.mul_sum]
      _ = ∑ a₁ : A, ∑ b : B, ∑ a₂ : A, X a₂ a₁ * choiMatrix Φ (a₂, b) (a₁, b) :=
          Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
      _ = ∑ b : B, ∑ a₁ : A, ∑ a₂ : A, X a₂ a₁ * choiMatrix Φ (a₂, b) (a₁, b) :=
          Finset.sum_comm
      _ = (Φ X).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, apply_eq_sum_choiMatrix_apply]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  have hinner_eq (X : Matrix A A ℂ) :
      Matrix.hermTraceInner (1 - Pᵀ) X = X.trace.re - (Φ X).trace.re := by
    rw [Matrix.hermTraceInner_def, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      htr_eq, Complex.sub_re]
  rw [← Matrix.posSemidef_transpose_iff, Matrix.transpose_sub, Matrix.transpose_one,
    h1Pt.posSemidef_iff_forall_hermTraceInner_nonneg]
  refine ⟨fun hni X hX ↦ ?_, fun hpos X hX ↦ ?_⟩
  · have hle := (Complex.le_def.mp (hni X hX)).1
    rw [hinner_eq X]; linarith
  · have himX : X.trace.im = 0 := trace_isHermitian_im hX.isHermitian
    have himΦX : (Φ X).trace.im = 0 := trace_isHermitian_im (hΦ X hX.isHermitian)
    have hnn := hpos X hX
    rw [hinner_eq X] at hnn
    exact Complex.le_def.mpr ⟨by linarith, himΦX.trans himX.symm⟩

/-- Loewner-order form of trace non-increasingness: for a Hermitian-preserving map $\Phi$,
`IsTraceNonIncreasing Φ` holds if and only if $\mathrm{Tr}_B(C_\Phi) \le I_A$. -/
theorem IsHermitianPreserving.isTraceNonIncreasing_iff_partialTraceRight_le_one
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHermitianPreserving Φ) :
    IsTraceNonIncreasing Φ ↔ Matrix.partialTraceRight (choiMatrix Φ) ≤ 1 := by
  rw [hΦ.isTraceNonIncreasing_iff_partialTraceRight_le, Matrix.le_iff]

/-- The zero map is trace-non-increasing. -/
theorem isTraceNonIncreasing_zero {A B : Type*} [Fintype A] [Fintype B] :
    IsTraceNonIncreasing (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) := by
  intro X hX; simpa using hX.trace_nonneg

/-- The identity map is trace-non-increasing. -/
theorem isTraceNonIncreasing_id {A : Type*} [Fintype A] :
    IsTraceNonIncreasing (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  isTracePreserving_id.isTraceNonIncreasing

/-- Sub-unit nonnegative real scalar multiples of trace-non-increasing maps are
trace-non-increasing. -/
theorem IsTraceNonIncreasing.smul {A B : Type*} [Fintype A] [Fintype B]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTraceNonIncreasing Φ) :
    IsTraceNonIncreasing (r • Φ) := by
  intro X hX
  have hle : (Φ X).trace ≤ X.trace := hΦ X hX
  have hre : (Φ X).trace.re ≤ X.trace.re := (Complex.le_def.mp hle).1
  have him : (Φ X).trace.im = X.trace.im := (Complex.le_def.mp hle).2
  have himX : X.trace.im = 0 := trace_isHermitian_im hX.isHermitian
  have hXre : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have hrΦ : ((r • Φ) X).trace = (r : ℂ) * (Φ X).trace := by simp [Complex.real_smul]
  rw [hrΦ, Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc r * (Φ X).trace.re ≤ r * X.trace.re := mul_le_mul_of_nonneg_left hre hr0
      _ ≤ 1 * X.trace.re := mul_le_mul_of_nonneg_right hr1 hXre
      _ = X.trace.re := one_mul _
  · simp [him, himX]

end TraceProperties

/-! ### Section 6: Quantum Operations (`IsCPTN`), Quantum Channels (`IsCPTP`), and Instruments -/

section QuantumOperationsAndChannels

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is a *quantum operation*
(`IsCPTN`) if it is completely positive and trace-non-increasing. -/
@[expose] def IsCPTN {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTraceNonIncreasing Φ

/-- Explicit definition of `PaperLib.QuantumChannel.IsCPTN`. -/
theorem isCPTN_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ = (IsCompletelyPositive Φ ∧ IsTraceNonIncreasing Φ) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsCPTN`. -/
@[simp, grind =]
theorem isCPTN_iff {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ ↔ IsCompletelyPositive Φ ∧ IsTraceNonIncreasing Φ := Iff.rfl

/-- A quantum operation is completely positive. -/
theorem IsCPTN.isCompletelyPositive {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) : IsCompletelyPositive Φ := hΦ.1

/-- A quantum operation is trace-non-increasing. -/
theorem IsCPTN.isTraceNonIncreasing {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) : IsTraceNonIncreasing Φ := hΦ.2

/-- A quantum operation is Hermitian-preserving. -/
theorem IsCPTN.isHermitianPreserving {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) : IsHermitianPreserving Φ :=
  hΦ.1.isHermitianPreserving

/-- A quantum operation preserves positive semidefiniteness. -/
theorem IsCPTN.posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := hΦ.1.posSemidef hX

/-- A $\mathbb{C}$-linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is a *quantum channel*
(`IsCPTP`) if it is completely positive and trace-preserving. -/
@[expose] def IsCPTP {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- Explicit definition of `PaperLib.QuantumChannel.IsCPTP`. -/
theorem isCPTP_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTP Φ = (IsCompletelyPositive Φ ∧ IsTracePreserving Φ) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsCPTP`. -/
@[simp, grind =]
theorem isCPTP_iff {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTP Φ ↔ IsCompletelyPositive Φ ∧ IsTracePreserving Φ := Iff.rfl

/-- A quantum channel is completely positive. -/
theorem IsCPTP.isCompletelyPositive {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsCompletelyPositive Φ := hΦ.1

/-- A quantum channel is trace-preserving. -/
theorem IsCPTP.isTracePreserving {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsTracePreserving Φ := hΦ.2

/-- A quantum channel is Hermitian-preserving. -/
theorem IsCPTP.isHermitianPreserving {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsHermitianPreserving Φ :=
  hΦ.1.isHermitianPreserving

/-- A quantum channel preserves positive semidefiniteness. -/
theorem IsCPTP.posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := hΦ.1.posSemidef hX

/-- Every quantum channel (`IsCPTP`) is a quantum operation (`IsCPTN`). -/
theorem IsCPTP.isCPTN {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsCPTN Φ :=
  ⟨hΦ.1, hΦ.2.isTraceNonIncreasing⟩

/-- Choi characterization of quantum operations (`IsCPTN`): $\Phi$ is CPTN iff $C_\Phi \succeq 0$
and $I_A - \mathrm{Tr}_B(C_\Phi) \succeq 0$. -/
theorem isCPTN_iff_choiMatrix {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ ↔
      (choiMatrix Φ).PosSemidef ∧ (1 - Matrix.partialTraceRight (choiMatrix Φ)).PosSemidef := by
  refine ⟨fun ⟨hcp, htni⟩ ↦ ⟨(isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mp hcp,
      (hcp.isHermitianPreserving.isTraceNonIncreasing_iff_partialTraceRight_le).mp htni⟩,
    fun ⟨hC, htr⟩ ↦ ?_⟩
  have hcp := (isCompletelyPositive_iff_choiMatrix_posSemidef Φ).mpr hC
  exact ⟨hcp,
    (hcp.isHermitianPreserving.isTraceNonIncreasing_iff_partialTraceRight_le).mpr htr⟩

/-- Loewner-order Choi characterization of quantum operations (`IsCPTN`). -/
theorem isCPTN_iff_choiMatrix_le_one {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ ↔
      (choiMatrix Φ).PosSemidef ∧ Matrix.partialTraceRight (choiMatrix Φ) ≤ 1 := by
  rw [isCPTN_iff_choiMatrix, Matrix.le_iff]

/-- Choi characterization of quantum channels (`IsCPTP`): $\Phi$ is CPTP iff $C_\Phi \succeq 0$
and $\mathrm{Tr}_B(C_\Phi) = I_A$. -/
theorem isCPTP_iff_choiMatrix {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTP Φ ↔
      (choiMatrix Φ).PosSemidef ∧ Matrix.partialTraceRight (choiMatrix Φ) = 1 := by
  rw [isCPTP_iff, isCompletelyPositive_iff_choiMatrix_posSemidef,
    isTracePreserving_iff_partialTraceRight_choiMatrix]

/-- Sub-convex real combinations of quantum operations (`IsCPTN`) are quantum operations. -/
theorem isCPTN_sum_smul {ι A B : Type*} [Fintype A] [Fintype B] (s : Finset ι)
    (w : ι → ℝ) (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (hΦ : ∀ i ∈ s, IsCPTN (Φ i)) :
    IsCPTN (∑ i ∈ s, w i • Φ i) := by
  refine ⟨isCompletelyPositive_sum s (fun i ↦ w i • Φ i) fun i hi ↦
      (hΦ i hi).isCompletelyPositive.smul (hw0 i hi), fun X hX ↦ ?_⟩
  have himX : X.trace.im = 0 := trace_isHermitian_im hX.isHermitian
  have hXre : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
    Complex.real_smul]
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    calc ∑ i ∈ s, w i * (Φ i X).trace.re
        ≤ ∑ i ∈ s, w i * X.trace.re := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (Complex.le_def.mp ((hΦ i hi).isTraceNonIncreasing X hX)).1
            (hw0 i hi)
      _ = (∑ i ∈ s, w i) * X.trace.re := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * X.trace.re := mul_le_mul_of_nonneg_right hw1 hXre
      _ = X.trace.re := one_mul _
  · rw [Complex.im_sum, Finset.sum_eq_zero, himX]
    intro i hi
    have himi : (Φ i X).trace.im = 0 :=
      (Complex.le_def.mp ((hΦ i hi).isTraceNonIncreasing X hX)).2.trans himX
    simp [himi]

/-- Convex real combinations of quantum operations (`IsCPTN`) are quantum operations. -/
theorem isCPTN_sum_smul_of_sum_eq_one {ι A B : Type*} [Fintype A] [Fintype B] (s : Finset ι)
    (w : ι → ℝ) (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hΦ : ∀ i ∈ s, IsCPTN (Φ i)) :
    IsCPTN (∑ i ∈ s, w i • Φ i) :=
  isCPTN_sum_smul s w Φ hw0 hw1.le hΦ

/-- Convex real combinations of quantum channels (`IsCPTP`) are quantum channels. -/
theorem isCPTP_sum_smul {ι A B : Type*} [Fintype A] [Fintype B] (s : Finset ι)
    (w : ι → ℝ) (Φ : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hΦ : ∀ i ∈ s, IsCPTP (Φ i)) :
    IsCPTP (∑ i ∈ s, w i • Φ i) :=
  ⟨isCompletelyPositive_sum s (fun i ↦ w i • Φ i) fun i hi ↦
      (hΦ i hi).isCompletelyPositive.smul (hw0 i hi),
    isTracePreserving_sum_smul s w Φ hw1 fun i hi ↦ (hΦ i hi).isTracePreserving⟩

/-- The set of quantum operations (`IsCPTN`) is convex over $\mathbb{R}$. -/
theorem convex_setOf_isCPTN {A B : Type*} [Fintype A] [Fintype B] :
    Convex ℝ {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ | IsCPTN Φ} := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab
  let w : Bool → ℝ := fun i ↦ cond i a b
  let Ψ : Bool → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun i ↦ cond i Φ₁ Φ₂
  have hsum : a • Φ₁ + b • Φ₂ = ∑ i : Bool, w i • Ψ i := by
    rw [Fintype.sum_bool]; rfl
  rw [Set.mem_ofPred_eq, hsum]
  exact isCPTN_sum_smul Finset.univ w Ψ (fun i _ ↦ by cases i <;> assumption)
    (by rw [Fintype.sum_bool]; exact hab.le) (fun i _ ↦ by cases i <;> assumption)

/-- The set of quantum channels (`IsCPTP`) is convex over $\mathbb{R}$. -/
theorem convex_setOf_isCPTP {A B : Type*} [Fintype A] [Fintype B] :
    Convex ℝ {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ | IsCPTP Φ} := by
  intro Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab
  let w : Bool → ℝ := fun i ↦ cond i a b
  let Ψ : Bool → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun i ↦ cond i Φ₁ Φ₂
  have hsum : a • Φ₁ + b • Φ₂ = ∑ i : Bool, w i • Ψ i := by
    rw [Fintype.sum_bool]; rfl
  rw [Set.mem_ofPred_eq, hsum]
  exact isCPTP_sum_smul Finset.univ w Ψ (fun i _ ↦ by cases i <;> assumption)
    (by rw [Fintype.sum_bool]; exact hab) (fun i _ ↦ by cases i <;> assumption)

/-- The zero map is a quantum operation (`IsCPTN`). -/
theorem isCPTN_zero {A B : Type*} [Fintype A] [Fintype B] :
    IsCPTN (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :=
  ⟨isCompletelyPositive_zero, isTraceNonIncreasing_zero⟩

/-- The identity map is a quantum operation (`IsCPTN`). -/
theorem isCPTN_id {A : Type*} [Fintype A] :
    IsCPTN (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  ⟨isCompletelyPositive_id, isTraceNonIncreasing_id⟩

/-- Compositions of quantum operations (`IsCPTN`) are quantum operations. -/
theorem IsCPTN.comp {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΨ : IsCPTN Ψ) (hΦ : IsCPTN Φ) : IsCPTN (Ψ.comp Φ) :=
  ⟨hΨ.1.comp hΦ.1, fun X hX ↦ (hΨ.2 (Φ X) (hΦ.posSemidef hX)).trans (hΦ.2 X hX)⟩

/-- Ancilla-identity amplification $\mathrm{id}_C \otimes \Phi$ preserves `IsCPTN`. -/
theorem IsCPTN.tensorId (C : Type*) {A B : Type*}
    [Fintype C] [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) :
    IsCPTN (PaperLib.QuantumChannel.tensorId C Φ) := by
  refine ⟨hΦ.1.tensorId C, fun M hM ↦ ?_⟩
  rw [trace_tensorId]
  exact (hΦ.2 (Matrix.partialTraceLeft M) hM.partialTraceLeft).trans_eq
    (Matrix.trace_partialTraceLeft M)

/-- The identity map on $M_A(\mathbb{C})$ is a quantum channel (`IsCPTP`). -/
theorem isCPTP_id {A : Type*} [Fintype A] :
    IsCPTP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  ⟨isCompletelyPositive_id, isTracePreserving_id⟩

/-- Compositions of quantum channels (`IsCPTP`) are quantum channels. -/
theorem IsCPTP.comp {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix D D ℂ} {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΨ : IsCPTP Ψ) (hΦ : IsCPTP Φ) : IsCPTP (Ψ.comp Φ) :=
  ⟨hΨ.1.comp hΦ.1, hΨ.2.comp hΦ.2⟩

/-- Ancilla-identity amplification $\mathrm{id}_C \otimes \Phi$ preserves `IsCPTP`. -/
theorem IsCPTP.tensorId (C : Type*) {A B : Type*}
    [Fintype C] [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    IsCPTP (PaperLib.QuantumChannel.tensorId C Φ) :=
  ⟨hΦ.1.tensorId C, hΦ.2.tensorId C⟩

/-- Every quantum channel (`IsCPTP`) maps density matrices to density matrices. -/
theorem IsCPTP.map_isDensityMatrix {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨hΦ.posSemidef hρ.posSemidef, (hΦ.isTracePreserving ρ).trans hρ.trace⟩

/-- A finite family $\mathcal{M} : \iota \to (M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C}))$ is
a *quantum instrument* if each branch $\mathcal{M}_j$ is `IsCPTN` and $\sum_j \mathcal{M}_j$ is
`IsCPTP`. -/
@[expose] def IsQuantumInstrument {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  (∀ j, IsCPTN (M j)) ∧ IsCPTP (∑ j, M j)

/-- Explicit definition of `PaperLib.QuantumChannel.IsQuantumInstrument`. -/
theorem isQuantumInstrument_def {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsQuantumInstrument M = ((∀ j, IsCPTN (M j)) ∧ IsCPTP (∑ j, M j)) := rfl

/-- Unfolding characterization of `PaperLib.QuantumChannel.IsQuantumInstrument`. -/
@[grind =]
theorem isQuantumInstrument_iff {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsQuantumInstrument M ↔ (∀ j, IsCPTN (M j)) ∧ IsCPTP (∑ j, M j) := Iff.rfl

/-- Each outcome branch of a quantum instrument is a quantum operation (`IsCPTN`). -/
theorem IsQuantumInstrument.isCPTN {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) (j : ι) :
    IsCPTN (M j) := hM.1 j

/-- Each outcome branch of a quantum instrument is completely positive. -/
theorem IsQuantumInstrument.isCompletelyPositive {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) (j : ι) :
    IsCompletelyPositive (M j) := (hM.1 j).1

/-- Each outcome branch of a quantum instrument is trace-non-increasing. -/
theorem IsQuantumInstrument.isTraceNonIncreasing {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) (j : ι) :
    IsTraceNonIncreasing (M j) := (hM.1 j).2

/-- The total map $\sum_j \mathcal{M}_j$ of a quantum instrument is a quantum channel (`IsCPTP`). -/
theorem IsQuantumInstrument.isCPTP_sum {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) :
    IsCPTP (∑ j, M j) := hM.2

/-- The total map $\sum_j \mathcal{M}_j$ of a quantum instrument is trace-preserving. -/
theorem IsQuantumInstrument.isTracePreserving_sum {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) :
    IsTracePreserving (∑ j, M j) := hM.2.2

/-- A family of maps $\mathcal{M}_j$ is a quantum instrument iff every $\mathcal{M}_j$ is
completely positive and $\sum_j \mathcal{M}_j$ is trace-preserving. -/
theorem isQuantumInstrument_iff_isTracePreserving {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsQuantumInstrument M ↔
      (∀ j, IsCompletelyPositive (M j)) ∧ IsTracePreserving (∑ j, M j) := by
  refine ⟨fun hM ↦ ⟨fun j ↦ (hM.1 j).1, hM.2.2⟩, fun ⟨hcp, htp⟩ ↦ ?_⟩
  refine ⟨fun j ↦ ⟨hcp j, fun X hX ↦ ?_⟩,
    ⟨isCompletelyPositive_sum Finset.univ M fun j _ ↦ hcp j, htp⟩⟩
  have hle : (M j X).trace ≤ ∑ k : ι, (M k X).trace :=
    Finset.single_le_sum (fun k _ ↦ ((hcp k).posSemidef hX).trace_nonneg) (Finset.mem_univ j)
  have hsum : (∑ k : ι, (M k X).trace) = X.trace := by
    simpa [LinearMap.sum_apply, Matrix.trace_sum] using htp X
  exact hle.trans_eq hsum

/-- Choi-matrix characterization of quantum instruments. -/
theorem isQuantumInstrument_iff_choiMatrix {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A]
    (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsQuantumInstrument M ↔
      (∀ j, (choiMatrix (M j)).PosSemidef) ∧
        Matrix.partialTraceRight (choiMatrix (∑ j, M j)) = 1 := by
  rw [isQuantumInstrument_iff_isTracePreserving,
    isTracePreserving_iff_partialTraceRight_choiMatrix]
  simp_rw [isCompletelyPositive_iff_choiMatrix_posSemidef]

/-- Coarse-graining any subset $s \subseteq \iota$ of outcomes of a quantum instrument yields a
quantum operation (`IsCPTN`). -/
theorem IsQuantumInstrument.isCPTN_sum_finset {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M) (s : Finset ι) :
    IsCPTN (∑ j ∈ s, M j) := by
  classical
  refine ⟨isCompletelyPositive_sum s M fun j _ ↦ hM.isCompletelyPositive j, fun X hX ↦ ?_⟩
  have hle : (∑ j ∈ s, M j X).trace ≤ ∑ j : ι, (M j X).trace := by
    rw [Matrix.trace_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦
      ((hM.isCompletelyPositive j).posSemidef hX).trace_nonneg
  have hsum : (∑ j : ι, (M j X).trace) = X.trace := by
    simpa [LinearMap.sum_apply, Matrix.trace_sum] using hM.isTracePreserving_sum X
  simpa [LinearMap.sum_apply] using hle.trans_eq hsum

/-- Applying a quantum instrument to a density matrix yields outcome traces summing to $1$. -/
theorem IsQuantumInstrument.sum_trace_of_isDensityMatrix {ι A B : Type*}
    [Fintype ι] [Fintype A] [Fintype B]
    {M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : IsQuantumInstrument M)
    {ρ : Matrix A A ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ j : ι, (M j ρ).trace = 1 := by
  have htr := hM.isTracePreserving_sum ρ
  simpa [LinearMap.sum_apply, Matrix.trace_sum, hρ.trace] using htr

end QuantumOperationsAndChannels

/-! ### Section 7: Concrete Intended-Domain Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Positive qubit witness: the identity map on $M_2(\mathbb{C})$ is a quantum channel (`IsCPTP`).
-/
theorem isCPTP_id_fin_two :
    IsCPTP (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
  isCPTP_id

/-- Matrix transposition $X \mapsto X^{\mathsf{T}}$ as a $\mathbb{C}$-linear map
$M_A(\mathbb{C}) \to M_A(\mathbb{C})$. -/
@[expose] def transposeMap (A : Type*) : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  (Matrix.transposeLinearEquiv A A ℂ ℂ).toLinearMap

/-- Explicit definition of `PaperLib.QuantumChannel.transposeMap`. -/
theorem transposeMap_def (A : Type*) :
    transposeMap A = (Matrix.transposeLinearEquiv A A ℂ ℂ).toLinearMap := rfl

/-- Entrywise evaluation of `PaperLib.QuantumChannel.transposeMap`. -/
@[simp, grind =]
theorem transposeMap_apply {A : Type*} (X : Matrix A A ℂ) :
    transposeMap A X = Xᵀ := by simp [transposeMap]

/-- Negative separation witness on $M_2(\mathbb{C})$: matrix transposition is Hermitian-preserving
and trace-preserving, yet fails complete positivity (witnessed by the unnormalized maximally
entangled matrix on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$). -/
theorem transposeMap_isHermitianPreserving_isTracePreserving_not_isCompletelyPositive :
    IsHermitianPreserving (transposeMap (Fin 2)) ∧
      IsTracePreserving (transposeMap (Fin 2)) ∧
      ¬ IsCompletelyPositive (transposeMap (Fin 2)) := by
  refine ⟨fun X hX ↦ hX.transpose, fun X ↦ Matrix.trace_transpose X, fun hcp ↦ ?_⟩
  let ψ : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.vecMulVec ψ (star ψ)
  have hM : M.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have hW : (tensorId (Fin 2) (transposeMap (Fin 2)) M).PosSemidef := hcp 2 M hM
  have hW_apply (p q : Fin 2 × Fin 2) :
      tensorId (Fin 2) (transposeMap (Fin 2)) M p q =
        if p.1 = q.2 ∧ q.1 = p.2 then 1 else 0 := by
    simp only [tensorId_apply, transposeMap_apply, Matrix.transpose_apply, Matrix.of_apply, M,
      Matrix.vecMulVec_apply, Pi.star_apply, ψ]
    by_cases h1 : p.1 = q.2 <;> by_cases h2 : q.1 = p.2 <;> simp [h1, h2]
  let v : Fin 2 × Fin 2 → ℂ :=
    fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hquad := hW.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (tensorId (Fin 2) (transposeMap (Fin 2)) M *ᵥ v) = (-2 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, hW_apply, Pi.star_apply, v,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [hval, Complex.nonneg_iff] at hquad
  norm_num at hquad

/-- Positive separation witness on $M_2(\mathbb{C})$: existence of a nontrivial $2$-outcome
computational-basis projective measurement instrument with distinct nonzero outcome branches. -/
theorem exists_nontrivial_isQuantumInstrument_fin_two :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsQuantumInstrument M ∧ M 0 ≠ 0 ∧ M 1 ≠ 0 ∧ M 0 ≠ M 1 := by
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ Matrix.single j j (1 : ℂ)
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    { toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j
      map_add' := fun X Y : Matrix (Fin 2) (Fin 2) ℂ ↦ by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        change (P j * (c • X) : Matrix (Fin 2) (Fin 2) ℂ) * P j =
          c • ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j)
        simp }
  have hPj (j : Fin 2) : (P j)ᴴ = P j := by
    ext a b; simp [P, Matrix.single_apply, and_comm]
  have hcp (j : Fin 2) : IsCompletelyPositive (M j) :=
    isCompletelyPositive_of_kraus (fun _ : Unit ↦ P j) fun X ↦ by simp [M, hPj j]
  have htr (j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j).trace = X j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P, Matrix.single_apply,
      Fin.sum_univ_two]
    fin_cases j <;> simp
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [isQuantumInstrument_iff_isTracePreserving]
    refine ⟨hcp, fun X ↦ ?_⟩
    simp only [LinearMap.sum_apply, Matrix.trace_sum, LinearMap.coe_mk, AddHom.coe_mk, M]
    simp_rw [htr]
    rfl
  · intro h0
    have h1 := congrArg (fun Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
      Φ 1 0 0) h0
    simp [M, P] at h1
  · intro h1
    have h2 := congrArg (fun Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
      Φ 1 1 1) h1
    simp [M, P] at h2
  · intro h01
    have h1 := congrArg (fun Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
      Φ 1 0 0) h01
    simp [M, P] at h1

/-- Positive qubit state witness: applying any quantum channel on $M_2(\mathbb{C})$ to the
maximally mixed qubit state yields a valid density matrix. -/
theorem exists_isCPTP_map_isDensityMatrix_fin_two :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      IsCPTP Φ ∧ ρ.IsDensityMatrix ∧ (Φ ρ).IsDensityMatrix := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (Fintype.card (Fin 2) : ℝ)⁻¹ • 1
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  exact ⟨LinearMap.id, ρ, isCPTP_id_fin_two, hρ, isCPTP_id_fin_two.map_isDensityMatrix hρ⟩

end FinTwoWitnesses

end PaperLib.QuantumChannel

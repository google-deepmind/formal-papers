module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Partial Transpose, Flat Choi Operators, and the Quantum Link Product

Matrix-algebraic and quantum-information calculus for bipartite operators and sequential channel
composition:

1. **Partial transpose** (`Matrix.partialTransposeFst`, `Matrix.partialTransposeSnd`):
   linearity, involution, commutation to full transpose, Kronecker, trace, and Hermiticity APIs.
2. **Vectorization & rank-one Choi operators** (`Matrix.vecKet`, `Matrix.choiRankOne`):
   Hermiticity, positive semidefiniteness, trace/partial-trace formulas, and the quadratic trace
   identity against tensor-product pure projectors.
3. **Link product** (`Matrix.linkProduct`, `Matrix.linkProductLeft`, `Matrix.linkProductRight`):
   partial-trace equivalence, bilinearity, continuity, commutativity, associativity, disjoint-system
   Kronecker reduction, rank-one composition, and Hermiticity/PSD preservation.
4. **Flat-matrix Choi bridge** (`QuantumInformation.choiOperator`): Kraus expansion, Choi's theorem,
   trace-preservation criterion, input-output action, and channel composition as link product.
5. **Non-degenerate `Fin 2` witnesses**: Bell-state partial transpose failure, non-commuting PSD
   link product, and Pauli-X self-composition.

## Main declarations

- `Matrix.partialTransposeFst`, `Matrix.partialTransposeSnd`,
  `Matrix.partialTransposeFst_partialTransposeSnd`, `Matrix.IsHermitian.partialTransposeFst`,
  `Matrix.IsHermitian.partialTransposeSnd`.
- `Matrix.vecKet`, `Matrix.choiRankOne`, `Matrix.posSemidef_choiRankOne`,
  `Matrix.trace_choiRankOne`, `Matrix.partialTraceRight_choiRankOne`,
  `Matrix.choiRankOne_unitary_trace`, `Matrix.vecMulVec_star_eq_transpose`,
  `Matrix.trace_choiRankOne_mul_kronecker_vecMulVec`,
  `Matrix.trace_choiRankOne_mul_kronecker_conj_vecMulVec`.
- `Matrix.linkProduct`, `Matrix.linkProductLeft`, `Matrix.linkProductRight`,
  `Matrix.linkProduct_eq_partialTrace`, `Matrix.linkProductLeft_eq_partialTraceLeft`,
  `Matrix.linkProductRight_eq_partialTraceRight`, `Matrix.continuous_linkProduct`,
  `Matrix.linkProduct_comm`, `Matrix.linkProduct_assoc`, `Matrix.linkProduct_punit`,
  `Matrix.linkProduct_choiRankOne`, `Matrix.trace_linkProductLeft`,
  `Matrix.IsHermitian.linkProduct`, `Matrix.PosSemidef.linkProduct`,
  `Matrix.PosSemidef.linkProductLeft`, `Matrix.PosSemidef.linkProductRight`.
- `QuantumInformation.choiOperator`, `QuantumInformation.choiOperator_schrodingerKrausLinearMap`,
  `QuantumInformation.choiOperator_posSemidef_iff_exists_cp`,
  `QuantumInformation.QuantumChannel.choiOperator_posSemidef`,
  `QuantumInformation.isTracePreserving_iff_partialTraceRight_choiOperator_eq_one`,
  `QuantumInformation.QuantumChannel.partialTraceRight_choiOperator`,
  `QuantumInformation.apply_eq_linkProductLeft_choiOperator`,
  `QuantumInformation.apply_eq_partialTraceLeft_choiOperator`,
  `QuantumInformation.choiOperator_comp`, `QuantumInformation.QuantumChannel.choiOperator_comp`.
- `Matrix.exists_posSemidef_not_posSemidef_partialTransposeSnd_fin_two`,
  `Matrix.exists_noncomm_posSemidef_linkProduct_fin_two`,
  `QuantumInformation.exists_nonid_quantumChannel_linkProduct_self_eq_choi_id_fin_two`.

## References

* Yu-Ao Chen, Chenghong Zhu, Keming He, Yingjian Liu, Xin Wang, *Hypothesis testing of symmetry
  in quantum dynamics*, arXiv:2411.14292 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Matrix

/-! ### Partial transpose on product-indexed matrices -/

section PartialTranspose

variable {m n R : Type*}

/-- Partial transpose over the first subsystem: `(partialTransposeFst M) (i₁, j₁) (i₂, j₂) =
M (i₂, j₁) (i₁, j₂)`. -/
def partialTransposeFst (M : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ M (q.1, p.2) (p.1, q.2)

/-- Definitional unfolding of `Matrix.partialTransposeFst`. -/
theorem partialTransposeFst_def (M : Matrix (m × n) (m × n) R) :
    partialTransposeFst M = Matrix.of fun p q ↦ M (q.1, p.2) (p.1, q.2) := rfl

@[simp, grind =] theorem partialTransposeFst_apply (M : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeFst M p q = M (q.1, p.2) (p.1, q.2) := rfl

/-- Partial transpose over the second subsystem: `(partialTransposeSnd M) (i₁, j₁) (i₂, j₂) =
M (i₁, j₂) (i₂, j₁)`. -/
def partialTransposeSnd (M : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  Matrix.of fun p q ↦ M (p.1, q.2) (q.1, p.2)

/-- Definitional unfolding of `Matrix.partialTransposeSnd`. -/
theorem partialTransposeSnd_def (M : Matrix (m × n) (m × n) R) :
    partialTransposeSnd M = Matrix.of fun p q ↦ M (p.1, q.2) (q.1, p.2) := rfl

@[simp, grind =] theorem partialTransposeSnd_apply (M : Matrix (m × n) (m × n) R) (p q : m × n) :
    partialTransposeSnd M p q = M (p.1, q.2) (q.1, p.2) := rfl

@[simp] theorem partialTransposeFst_partialTransposeFst (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeFst.partialTransposeFst = M := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp] theorem partialTransposeSnd_partialTransposeSnd (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeSnd.partialTransposeSnd = M := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- Composing left and right partial transposes gives the full transpose `Mᵀ`. -/
theorem partialTransposeFst_partialTransposeSnd (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeSnd.partialTransposeFst = Mᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- Composing right and left partial transposes gives the full transpose `Mᵀ`. -/
theorem partialTransposeSnd_partialTransposeFst (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeFst.partialTransposeSnd = Mᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- Left and right partial transposes commute. -/
theorem partialTransposeFst_comm_partialTransposeSnd (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeSnd.partialTransposeFst = M.partialTransposeFst.partialTransposeSnd :=
  rfl

@[simp] theorem partialTransposeFst_zero [Zero R] :
    partialTransposeFst (0 : Matrix (m × n) (m × n) R) = 0 := rfl

@[simp] theorem partialTransposeSnd_zero [Zero R] :
    partialTransposeSnd (0 : Matrix (m × n) (m × n) R) = 0 := rfl

@[simp] theorem partialTransposeFst_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeFst (A + B) = partialTransposeFst A + partialTransposeFst B := rfl

@[simp] theorem partialTransposeSnd_add [Add R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeSnd (A + B) = partialTransposeSnd A + partialTransposeSnd B := rfl

@[simp] theorem partialTransposeFst_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeFst (A - B) = partialTransposeFst A - partialTransposeFst B := rfl

@[simp] theorem partialTransposeSnd_sub [Sub R] (A B : Matrix (m × n) (m × n) R) :
    partialTransposeSnd (A - B) = partialTransposeSnd A - partialTransposeSnd B := rfl

@[simp] theorem partialTransposeFst_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeFst (-A) = -partialTransposeFst A := rfl

@[simp] theorem partialTransposeSnd_neg [Neg R] (A : Matrix (m × n) (m × n) R) :
    partialTransposeSnd (-A) = -partialTransposeSnd A := rfl

@[simp] theorem partialTransposeFst_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeFst (c • A) = c • partialTransposeFst A := rfl

@[simp] theorem partialTransposeSnd_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (m × n) (m × n) R) :
    partialTransposeSnd (c • A) = c • partialTransposeSnd A := rfl

@[simp] theorem partialTransposeFst_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeFst (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp] theorem partialTransposeSnd_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTransposeSnd (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

@[simp] theorem trace_partialTransposeFst [Fintype m] [Fintype n] [AddCommMonoid R]
    (M : Matrix (m × n) (m × n) R) : M.partialTransposeFst.trace = M.trace := rfl

@[simp] theorem trace_partialTransposeSnd [Fintype m] [Fintype n] [AddCommMonoid R]
    (M : Matrix (m × n) (m × n) R) : M.partialTransposeSnd.trace = M.trace := rfl

@[simp] theorem conjTranspose_partialTransposeFst [Star R] (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeFstᴴ = Mᴴ.partialTransposeFst := rfl

@[simp] theorem conjTranspose_partialTransposeSnd [Star R] (M : Matrix (m × n) (m × n) R) :
    M.partialTransposeSndᴴ = Mᴴ.partialTransposeSnd := rfl

/-- Left partial transpose preserves Hermiticity. -/
theorem IsHermitian.partialTransposeFst [Star R] {M : Matrix (m × n) (m × n) R}
    (hM : M.IsHermitian) : M.partialTransposeFst.IsHermitian := by
  change M.partialTransposeFstᴴ = M.partialTransposeFst
  rw [conjTranspose_partialTransposeFst, hM.eq]

/-- Right partial transpose preserves Hermiticity. -/
theorem IsHermitian.partialTransposeSnd [Star R] {M : Matrix (m × n) (m × n) R}
    (hM : M.IsHermitian) : M.partialTransposeSnd.IsHermitian := by
  change M.partialTransposeSndᴴ = M.partialTransposeSnd
  rw [conjTranspose_partialTransposeSnd, hM.eq]

end PartialTranspose

/-! ### Vectorization and rank-one Choi operators -/

section ChoiRankOne

variable {m n R : Type*}

/-- Column-stacked ket vectorization $|K\rangle\!\rangle = \sum_j |j\rangle \otimes K|j\rangle$
of `K : Matrix m n R`, indexed by `n × m`. -/
def vecKet (K : Matrix m n R) : n × m → R := fun p ↦ K p.2 p.1

/-- Definitional unfolding of `Matrix.vecKet`. -/
theorem vecKet_def (K : Matrix m n R) : vecKet K = fun p ↦ K p.2 p.1 := rfl

@[simp, grind =] theorem vecKet_apply (K : Matrix m n R) (p : n × m) :
    vecKet K p = K p.2 p.1 := rfl

/-- Rank-one Choi operator $|K\rangle\!\rangle\langle\!\langle K|$ of `K : Matrix m n R`,
with entry `(j₁, a₁), (j₂, a₂)` equal to `K a₁ j₁ * star (K a₂ j₂)`. -/
def choiRankOne [Mul R] [Star R] (K : Matrix m n R) : Matrix (n × m) (n × m) R :=
  vecMulVec (vecKet K) (star (vecKet K))

/-- Definitional unfolding of `Matrix.choiRankOne`. -/
theorem choiRankOne_def [Mul R] [Star R] (K : Matrix m n R) :
    choiRankOne K = vecMulVec (vecKet K) (star (vecKet K)) := rfl

@[simp, grind =] theorem choiRankOne_apply [Mul R] [Star R] (K : Matrix m n R) (p q : n × m) :
    choiRankOne K p q = K p.2 p.1 * star (K q.2 q.1) := rfl

@[simp] theorem choiRankOne_conjTranspose [Mul R] [StarMul R] (K : Matrix m n R) :
    (choiRankOne K)ᴴ = choiRankOne K := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [conjTranspose_apply, star_mul]

/-- Every rank-one Choi operator is Hermitian. -/
theorem isHermitian_choiRankOne [Mul R] [StarMul R] (K : Matrix m n R) :
    (choiRankOne K).IsHermitian := choiRankOne_conjTranspose K

/-- Every rank-one Choi operator over a star-ordered ring is positive semidefinite. -/
theorem posSemidef_choiRankOne [Finite m] [Finite n] [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (K : Matrix m n R) : (choiRankOne K).PosSemidef :=
  posSemidef_vecMulVec_self_star (vecKet K)

/-- The trace of `choiRankOne K` equals the Hilbert–Schmidt trace `(Kᴴ * K).trace`. -/
theorem trace_choiRankOne [Fintype m] [Fintype n] [CommSemiring R] [Star R] (K : Matrix m n R) :
    (choiRankOne K).trace = (Kᴴ * K).trace := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, choiRankOne_apply, Matrix.mul_apply,
    conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Tracing out the output subsystem of `choiRankOne K` yields `(Kᴴ * K)ᵀ`. -/
theorem partialTraceRight_choiRankOne [Fintype m] [CommSemiring R] [Star R] (K : Matrix m n R) :
    (choiRankOne K).partialTraceRight = (Kᴴ * K)ᵀ := by
  ext j₁ j₂
  simp only [partialTraceRight_apply, choiRankOne_apply, transpose_apply, Matrix.mul_apply,
    conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- For an isometric or unitary matrix (`Kᴴ * K = 1`), `choiRankOne K` has trace `card n`. -/
theorem choiRankOne_unitary_trace [Fintype m] [Fintype n] [DecidableEq n] [CommSemiring R]
    [Star R] {K : Matrix m n R} (hK : Kᴴ * K = 1) :
    (choiRankOne K).trace = (Fintype.card n : R) := by
  rw [trace_choiRankOne, hK, trace_one]

/-- Entrywise conjugation of a rank-one outer product `|ψ⟩⟨ψ|` equals its transpose. -/
theorem vecMulVec_star_eq_transpose [Mul R] [StarMul R] (ψ : n → R) :
    (vecMulVec ψ (star ψ)).map star = (vecMulVec ψ (star ψ))ᵀ := by
  ext i j; simp [vecMulVec_apply, star_mul]

private lemma vecMulVec_star_self_eq_map_star [CommSemigroup R] [StarMul R] (ψ : n → R) :
    vecMulVec (star ψ) ψ = (vecMulVec ψ (star ψ)).map star := by
  ext i j; simp [vecMulVec_apply, star_mul, mul_comm]

/-- Rectangular quadratic trace identity for a rank-one Choi operator paired with a tensor
product of rank-one pure projectors. -/
theorem trace_choiRankOne_mul_kronecker_vecMulVec_rect [Fintype m] [Fintype n]
    (V : Matrix m n ℂ) (φ : m → ℂ) (ψ : n → ℂ) :
    (choiRankOne V * (vecMulVec (star ψ) ψ ⊗ₖ vecMulVec φ (star φ))).trace =
      (‖star φ ⬝ᵥ (V *ᵥ ψ)‖ : ℂ) ^ 2 := by
  have hterm :
      (choiRankOne V * (vecMulVec (star ψ) ψ ⊗ₖ vecMulVec φ (star φ))).trace =
        (star φ ⬝ᵥ (V *ᵥ ψ)) * star (star φ ⬝ᵥ (V *ᵥ ψ)) := by
    have hdot : star φ ⬝ᵥ (V *ᵥ ψ) = ∑ a : m, ∑ j : n, star (φ a) * V a j * ψ j := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rw [hdot]
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, choiRankOne_apply,
      kroneckerMap_apply, vecMulVec_apply, Pi.star_apply, star_sum, star_mul, star_star]
    conv_rhs => simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hterm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Quadratic trace identity for a rank-one Choi operator paired with `|ψ⟩⟨ψ|^* ⊗ |ψ⟩⟨ψ|`. -/
theorem trace_choiRankOne_mul_kronecker_vecMulVec [Fintype n] (V : Matrix n n ℂ) (ψ : n → ℂ) :
    (choiRankOne V * (vecMulVec (star ψ) ψ ⊗ₖ vecMulVec ψ (star ψ))).trace =
      (‖star ψ ⬝ᵥ (V *ᵥ ψ)‖ : ℂ) ^ 2 :=
  trace_choiRankOne_mul_kronecker_vecMulVec_rect V ψ ψ

/-- Entrywise-conjugate form of the quadratic trace identity for a rank-one Choi operator. -/
theorem trace_choiRankOne_mul_kronecker_conj_vecMulVec [Fintype n] (V : Matrix n n ℂ)
    (ψ : n → ℂ) :
    (choiRankOne V * ((vecMulVec ψ (star ψ)).map star ⊗ₖ vecMulVec ψ (star ψ))).trace =
      (‖star ψ ⬝ᵥ (V *ᵥ ψ)‖ : ℂ) ^ 2 := by
  rw [← vecMulVec_star_self_eq_map_star ψ]
  exact trace_choiRankOne_mul_kronecker_vecMulVec V ψ

end ChoiRankOne

/-! ### Quantum link product and one-sided contractions -/

section LinkProduct

variable {α β γ δ R : Type*}

/-- The Chiribella–D'Ariano–Perinotti link product contracting the shared subsystem `β` between
`A : Matrix (α × β) (α × β) R` and `B : Matrix (β × γ) (β × γ) R`. -/
def linkProduct [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    Matrix (α × γ) (α × γ) R :=
  Matrix.of fun p q ↦ ∑ b₁ : β, ∑ b₂ : β, A (p.1, b₂) (q.1, b₁) * B (b₂, p.2) (b₁, q.2)

/-- Definitional unfolding of `Matrix.linkProduct`. -/
theorem linkProduct_def [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct A B =
      Matrix.of fun p q ↦ ∑ b₁ : β, ∑ b₂ : β, A (p.1, b₂) (q.1, b₁) * B (b₂, p.2) (b₁, q.2) :=
  rfl

@[simp, grind =] theorem linkProduct_apply [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) (p q : α × γ) :
    linkProduct A B p q = ∑ b₁ : β, ∑ b₂ : β, A (p.1, b₂) (q.1, b₁) * B (b₂, p.2) (b₁, q.2) :=
  rfl

/-- Left-contracted link product pairing `A : Matrix β β R` with `B : Matrix (β × γ) (β × γ) R`. -/
def linkProductLeft [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) : Matrix γ γ R :=
  Matrix.of fun c₁ c₂ ↦ ∑ b₁ : β, ∑ b₂ : β, A b₂ b₁ * B (b₂, c₁) (b₁, c₂)

/-- Definitional unfolding of `Matrix.linkProductLeft`. -/
theorem linkProductLeft_def [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft A B =
      Matrix.of fun c₁ c₂ ↦ ∑ b₁ : β, ∑ b₂ : β, A b₂ b₁ * B (b₂, c₁) (b₁, c₂) := rfl

@[simp, grind =] theorem linkProductLeft_apply [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) (c₁ c₂ : γ) :
    linkProductLeft A B c₁ c₂ = ∑ b₁ : β, ∑ b₂ : β, A b₂ b₁ * B (b₂, c₁) (b₁, c₂) := rfl

/-- Right-contracted link product pairing `A : Matrix (α × β) (α × β) R` with `B : Matrix β β R`. -/
def linkProductRight [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) : Matrix α α R :=
  Matrix.of fun a₁ a₂ ↦ ∑ b₁ : β, ∑ b₂ : β, A (a₁, b₂) (a₂, b₁) * B b₂ b₁

/-- Definitional unfolding of `Matrix.linkProductRight`. -/
theorem linkProductRight_def [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    linkProductRight A B =
      Matrix.of fun a₁ a₂ ↦ ∑ b₁ : β, ∑ b₂ : β, A (a₁, b₂) (a₂, b₁) * B b₂ b₁ := rfl

@[simp, grind =] theorem linkProductRight_apply [Fintype β] [AddCommMonoid R] [Mul R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) (a₁ a₂ : α) :
    linkProductRight A B a₁ a₂ = ∑ b₁ : β, ∑ b₂ : β, A (a₁, b₂) (a₂, b₁) * B b₂ b₁ := rfl

/-- Textbook partial-trace-and-partial-transpose formula for `Matrix.linkProduct`:
$A * B = \mathrm{Tr}_\beta[(A^{T_\beta} \otimes I_\gamma)(I_\alpha \otimes B)]$. -/
theorem linkProduct_eq_partialTrace [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [Semiring R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct A B =
      (((A.partialTransposeSnd ⊗ₖ (1 : Matrix γ γ R)) *
        Matrix.reindex (Equiv.prodAssoc α β γ).symm (Equiv.prodAssoc α β γ).symm
          ((1 : Matrix α α R) ⊗ₖ B)).submatrix
        (fun p : (α × γ) × β ↦ ((p.1.1, p.2), p.1.2))
        (fun p : (α × γ) × β ↦ ((p.1.1, p.2), p.1.2))).partialTraceRight := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [linkProduct_apply, partialTraceRight_apply, submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, partialTransposeSnd_apply, reindex_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  symm
  rw [Finset.sum_eq_single a₂]
  · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact (h (Finset.mem_univ c₁)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
  · intro h; exact (h (Finset.mem_univ a₂)).elim

/-- Partial-trace formula for `Matrix.linkProductLeft`:
`linkProductLeft A B = ((Aᵀ ⊗ₖ 1) * B).partialTraceLeft`. -/
theorem linkProductLeft_eq_partialTraceLeft [Fintype β] [Fintype γ] [DecidableEq γ] [Semiring R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft A B = ((Aᵀ ⊗ₖ (1 : Matrix γ γ R)) * B).partialTraceLeft := by
  ext c₁ c₂
  simp only [linkProductLeft_apply, partialTraceLeft_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  symm
  rw [Finset.sum_eq_single c₁]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ c₁)).elim

/-- Partial-trace formula for `Matrix.linkProductRight`:
`linkProductRight A B = (A * (1 ⊗ₖ Bᵀ)).partialTraceRight`. -/
theorem linkProductRight_eq_partialTraceRight [Fintype α] [Fintype β] [DecidableEq α] [Semiring R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    linkProductRight A B = (A * ((1 : Matrix α α R) ⊗ₖ Bᵀ)).partialTraceRight := by
  ext a₁ a₂
  simp only [linkProductRight_apply, partialTraceRight_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  symm
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
  · intro h; exact (h (Finset.mem_univ a₂)).elim

section Bilinearity

variable [Fintype β] [NonUnitalNonAssocSemiring R]

@[simp] theorem linkProduct_zero_left (B : Matrix (β × γ) (β × γ) R) :
    linkProduct (0 : Matrix (α × β) (α × β) R) B = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp

@[simp] theorem linkProduct_zero_right (A : Matrix (α × β) (α × β) R) :
    linkProduct A (0 : Matrix (β × γ) (β × γ) R) = 0 := by ext ⟨_, _⟩ ⟨_, _⟩; simp

theorem linkProduct_add_left (A₁ A₂ : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct (A₁ + A₂) B = linkProduct A₁ B + linkProduct A₂ B := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [add_mul, Finset.sum_add_distrib]

theorem linkProduct_add_right (A : Matrix (α × β) (α × β) R) (B₁ B₂ : Matrix (β × γ) (β × γ) R) :
    linkProduct A (B₁ + B₂) = linkProduct A B₁ + linkProduct A B₂ := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem linkProduct_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct (c • A) B = c • linkProduct A B := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [smul_mul_assoc, Finset.smul_sum]

@[simp] theorem linkProduct_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct A (c • B) = c • linkProduct A B := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_smul_comm, Finset.smul_sum]

theorem linkProduct_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    linkProduct (∑ i ∈ s, F i) B = ∑ i ∈ s, linkProduct (F i) B := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [linkProduct_apply, Matrix.sum_apply, Finset.sum_mul]
  conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

theorem linkProduct_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (α × β) (α × β) R) (G : ι → Matrix (β × γ) (β × γ) R) :
    linkProduct A (∑ i ∈ s, G i) = ∑ i ∈ s, linkProduct A (G i) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [linkProduct_apply, Matrix.sum_apply, Finset.mul_sum]
  conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

@[simp] theorem linkProductLeft_zero_left (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft (0 : Matrix β β R) B = 0 := by ext _ _; simp

@[simp] theorem linkProductLeft_zero_right (A : Matrix β β R) :
    linkProductLeft A (0 : Matrix (β × γ) (β × γ) R) = 0 := by ext _ _; simp

theorem linkProductLeft_add_left (A₁ A₂ : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft (A₁ + A₂) B = linkProductLeft A₁ B + linkProductLeft A₂ B := by
  ext _ _; simp [add_mul, Finset.sum_add_distrib]

theorem linkProductLeft_add_right (A : Matrix β β R) (B₁ B₂ : Matrix (β × γ) (β × γ) R) :
    linkProductLeft A (B₁ + B₂) = linkProductLeft A B₁ + linkProductLeft A B₂ := by
  ext _ _; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem linkProductLeft_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft (c • A) B = c • linkProductLeft A B := by
  ext _ _; simp [smul_mul_assoc, Finset.smul_sum]

@[simp] theorem linkProductLeft_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    linkProductLeft A (c • B) = c • linkProductLeft A B := by
  ext _ _; simp [mul_smul_comm, Finset.smul_sum]

@[simp] theorem linkProductRight_zero_left (B : Matrix β β R) :
    linkProductRight (0 : Matrix (α × β) (α × β) R) B = 0 := by ext _ _; simp

@[simp] theorem linkProductRight_zero_right (A : Matrix (α × β) (α × β) R) :
    linkProductRight A (0 : Matrix β β R) = 0 := by ext _ _; simp

theorem linkProductRight_add_left (A₁ A₂ : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    linkProductRight (A₁ + A₂) B = linkProductRight A₁ B + linkProductRight A₂ B := by
  ext _ _; simp [add_mul, Finset.sum_add_distrib]

theorem linkProductRight_add_right (A : Matrix (α × β) (α × β) R) (B₁ B₂ : Matrix β β R) :
    linkProductRight A (B₁ + B₂) = linkProductRight A B₁ + linkProductRight A B₂ := by
  ext _ _; simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem linkProductRight_smul_left {S : Type*} [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    linkProductRight (c • A) B = c • linkProductRight A B := by
  ext _ _; simp [smul_mul_assoc, Finset.smul_sum]

@[simp] theorem linkProductRight_smul_right {S : Type*} [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    linkProductRight A (c • B) = c • linkProductRight A B := by
  ext _ _; simp [mul_smul_comm, Finset.smul_sum]

end Bilinearity

section Continuity

variable [Fintype β] [TopologicalSpace R] [AddCommMonoid R] [Mul R]
  [ContinuousAdd R] [ContinuousMul R]

/-- Joint continuity of `Matrix.linkProduct` in the product topology on matrices. -/
theorem continuous_linkProduct :
    Continuous (fun p : Matrix (α × β) (α × β) R × Matrix (β × γ) (β × γ) R ↦
      linkProduct p.1 p.2) :=
  continuous_pi fun p ↦ continuous_pi fun q ↦
    continuous_finsetSum _ fun b₁ _ ↦ continuous_finsetSum _ fun b₂ _ ↦
      continuous_mul.comp
        (((continuous_apply (q.1, b₁)).comp ((continuous_apply (p.1, b₂)).comp continuous_fst))
          |>.prodMk
          ((continuous_apply (b₁, q.2)).comp ((continuous_apply (b₂, p.2)).comp continuous_snd)))

/-- Joint continuity of `Matrix.linkProductLeft` in the product topology on matrices. -/
theorem continuous_linkProductLeft :
    Continuous (fun p : Matrix β β R × Matrix (β × γ) (β × γ) R ↦ linkProductLeft p.1 p.2) :=
  continuous_pi fun c₁ ↦ continuous_pi fun c₂ ↦
    continuous_finsetSum _ fun b₁ _ ↦ continuous_finsetSum _ fun b₂ _ ↦
      continuous_mul.comp
        (((continuous_apply b₁).comp ((continuous_apply b₂).comp continuous_fst)).prodMk
          ((continuous_apply (b₁, c₂)).comp ((continuous_apply (b₂, c₁)).comp continuous_snd)))

/-- Joint continuity of `Matrix.linkProductRight` in the product topology on matrices. -/
theorem continuous_linkProductRight :
    Continuous (fun p : Matrix (α × β) (α × β) R × Matrix β β R ↦ linkProductRight p.1 p.2) :=
  continuous_pi fun a₁ ↦ continuous_pi fun a₂ ↦
    continuous_finsetSum _ fun b₁ _ ↦ continuous_finsetSum _ fun b₂ _ ↦
      continuous_mul.comp
        (((continuous_apply (a₂, b₁)).comp ((continuous_apply (a₁, b₂)).comp continuous_fst)).prodMk
          ((continuous_apply b₁).comp ((continuous_apply b₂).comp continuous_snd)))

end Continuity

/-- Subsystem-swap commutativity of `Matrix.linkProduct` over commutative scalars. -/
theorem linkProduct_comm [Fintype β] [AddCommMonoid R] [CommMagma R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    (linkProduct A B).submatrix (Equiv.prodComm γ α) (Equiv.prodComm γ α) =
      linkProduct (B.submatrix (Equiv.prodComm γ β) (Equiv.prodComm γ β))
        (A.submatrix (Equiv.prodComm β α) (Equiv.prodComm β α)) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [submatrix_apply, linkProduct_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Associativity of `Matrix.linkProduct` across two disjoint intermediate subsystems. -/
theorem linkProduct_assoc [Fintype β] [Fintype γ] [NonUnitalSemiring R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R)
    (C : Matrix (γ × δ) (γ × δ) R) :
    linkProduct (linkProduct A B) C = linkProduct A (linkProduct B C) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [linkProduct_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

/-- Link product over a trivial (`PUnit`) shared subsystem reduces to the Kronecker product. -/
theorem linkProduct_punit [AddCommMonoid R] [Mul R]
    (A : Matrix (α × PUnit) (α × PUnit) R) (B : Matrix (PUnit × γ) (PUnit × γ) R) :
    linkProduct A B =
      (A.submatrix (Equiv.prodPUnit α).symm (Equiv.prodPUnit α).symm) ⊗ₖ
        (B.submatrix (Equiv.punitProd γ).symm (Equiv.punitProd γ).symm) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [linkProduct_apply, kroneckerMap_apply]

/-- Disjoint-system specialization: linking lifted matrices over `PUnit` yields `A ⊗ₖ B`. -/
theorem linkProduct_kronecker_punit [AddCommMonoid R] [Mul R]
    (A : Matrix α α R) (B : Matrix γ γ R) :
    linkProduct (A.submatrix Prod.fst Prod.fst : Matrix (α × PUnit) (α × PUnit) R)
      (B.submatrix Prod.snd Prod.snd : Matrix (PUnit × γ) (PUnit × γ) R) = A ⊗ₖ B := by
  rw [linkProduct_punit]; rfl

/-- Disjoint-system Kronecker corollary: linking `A ⊗ₖ 1` with `1 ⊗ₖ B` over `PUnit` yields
`A ⊗ₖ B`. -/
theorem linkProduct_kronecker_one_punit [NonAssocSemiring R]
    (A : Matrix α α R) (B : Matrix γ γ R) :
    linkProduct (A ⊗ₖ (1 : Matrix PUnit PUnit R)) ((1 : Matrix PUnit PUnit R) ⊗ₖ B) = A ⊗ₖ B := by
  rw [linkProduct_punit]
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [kroneckerMap_apply]

/-- Link product of two rank-one Choi operators corresponds to matrix composition `K₂ * K₁`. -/
theorem linkProduct_choiRankOne [Fintype β] [CommSemiring R] [StarRing R]
    (K₁ : Matrix β α R) (K₂ : Matrix γ β R) :
    linkProduct (choiRankOne K₁) (choiRankOne K₂) = choiRankOne (K₂ * K₁) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [linkProduct_apply, choiRankOne_apply, Matrix.mul_apply, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- The trace of `linkProductLeft A B` equals `(Aᵀ * B.partialTraceRight).trace`. -/
theorem trace_linkProductLeft [Fintype β] [Fintype γ] [NonUnitalNonAssocSemiring R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    (linkProductLeft A B).trace = (Aᵀ * B.partialTraceRight).trace := by
  simp only [trace, diag_apply, linkProductLeft_apply, Matrix.mul_apply, transpose_apply,
    partialTraceRight_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

section HermiticityAndPositivity

variable [Fintype β]

@[simp] theorem conjTranspose_linkProduct [NonUnitalCommSemiring R] [StarRing R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix (β × γ) (β × γ) R) :
    (linkProduct A B)ᴴ = linkProduct Aᴴ Bᴴ := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [conjTranspose_apply, linkProduct_apply, star_sum, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem conjTranspose_linkProductLeft [NonUnitalCommSemiring R] [StarRing R]
    (A : Matrix β β R) (B : Matrix (β × γ) (β × γ) R) :
    (linkProductLeft A B)ᴴ = linkProductLeft Aᴴ Bᴴ := by
  ext _ _
  simp only [conjTranspose_apply, linkProductLeft_apply, star_sum, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] theorem conjTranspose_linkProductRight [NonUnitalCommSemiring R] [StarRing R]
    (A : Matrix (α × β) (α × β) R) (B : Matrix β β R) :
    (linkProductRight A B)ᴴ = linkProductRight Aᴴ Bᴴ := by
  ext _ _
  simp only [conjTranspose_apply, linkProductRight_apply, star_sum, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The link product of two Hermitian matrices is Hermitian. -/
theorem IsHermitian.linkProduct [NonUnitalCommSemiring R] [StarRing R]
    {A : Matrix (α × β) (α × β) R} {B : Matrix (β × γ) (β × γ) R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.linkProduct A B).IsHermitian := by
  change (Matrix.linkProduct A B)ᴴ = Matrix.linkProduct A B
  rw [conjTranspose_linkProduct, hA.eq, hB.eq]

/-- The left-contracted link product of two Hermitian matrices is Hermitian. -/
theorem IsHermitian.linkProductLeft [NonUnitalCommSemiring R] [StarRing R]
    {A : Matrix β β R} {B : Matrix (β × γ) (β × γ) R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.linkProductLeft A B).IsHermitian := by
  change (Matrix.linkProductLeft A B)ᴴ = Matrix.linkProductLeft A B
  rw [conjTranspose_linkProductLeft, hA.eq, hB.eq]

/-- The right-contracted link product of two Hermitian matrices is Hermitian. -/
theorem IsHermitian.linkProductRight [NonUnitalCommSemiring R] [StarRing R]
    {A : Matrix (α × β) (α × β) R} {B : Matrix β β R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.linkProductRight A B).IsHermitian := by
  change (Matrix.linkProductRight A B)ᴴ = Matrix.linkProductRight A B
  rw [conjTranspose_linkProductRight, hA.eq, hB.eq]

private lemma posSemidef_linkProduct_of_finite {𝕜 : Type*} [RCLike 𝕜] [Finite α] [Finite γ]
    {A : Matrix (α × β) (α × β) 𝕜} {B : Matrix (β × γ) (β × γ) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.linkProduct A B).PosSemidef := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite γ
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  let Z : Matrix ((α × β) × (β × γ)) (α × γ) 𝕜 :=
    Matrix.of fun p q ↦ ∑ b : β, X p.1 (q.1, b) * Y p.2 (b, q.2)
  have hZ : Matrix.linkProduct A B = Zᴴ * Z := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    have hA' (b₁ b₂ : β) :
        A (a₁, b₂) (a₂, b₁) = ∑ r : α × β, star (X r (a₁, b₂)) * X r (a₂, b₁) := by
      simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply] using
        congrArg (fun M : Matrix (α × β) (α × β) 𝕜 ↦ M (a₁, b₂) (a₂, b₁)) hX
    have hB' (b₁ b₂ : β) :
        B (b₂, c₁) (b₁, c₂) = ∑ s : β × γ, star (Y s (b₂, c₁)) * Y s (b₁, c₂) := by
      simpa only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply] using
        congrArg (fun M : Matrix (β × γ) (β × γ) 𝕜 ↦ M (b₂, c₁) (b₁, c₂)) hY
    rw [linkProduct_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    conv_lhs => simp only [hA', hB']; simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
    conv_rhs =>
      simp only [conjTranspose_apply, Z, Matrix.of_apply, star_sum, star_mul]
      simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
    have hinner (b₁ : β) :
        ∑ b₂ : β, ∑ r : α × β, ∑ s : β × γ,
          star (X r (a₁, b₂)) * X r (a₂, b₁) * (star (Y s (b₂, c₁)) * Y s (b₁, c₂)) =
        ∑ r : α × β, ∑ s : β × γ, ∑ b₂ : β,
          star (Y s (b₂, c₁)) * star (X r (a₁, b₂)) * (X r (a₂, b₁) * Y s (b₁, c₂)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  exact hZ ▸ posSemidef_conjTranspose_mul_self Z

/-- The link product preserves positive semidefiniteness over any `RCLike` scalar field. -/
theorem PosSemidef.linkProduct {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (α × β) (α × β) 𝕜} {B : Matrix (β × γ) (β × γ) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.linkProduct A B).PosSemidef := by
  classical
  refine ⟨hA.isHermitian.linkProduct hB.isHermitian, fun x ↦ ?_⟩
  let sA : Finset α := x.support.image Prod.fst
  let sC : Finset γ := x.support.image Prod.snd
  let A' : Matrix (sA × β) (sA × β) 𝕜 :=
    A.submatrix (fun p ↦ (p.1.val, p.2)) (fun p ↦ (p.1.val, p.2))
  let B' : Matrix (β × sC) (β × sC) 𝕜 :=
    B.submatrix (fun p ↦ (p.1, p.2.val)) (fun p ↦ (p.1, p.2.val))
  let y : (sA × sC) → 𝕜 := fun p ↦ x (p.1.val, p.2.val)
  have hAB' : (Matrix.linkProduct A' B').PosSemidef :=
    posSemidef_linkProduct_of_finite (hA.submatrix _) (hB.submatrix _)
  have heq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.linkProduct A B i j * xj) =
        star y ⬝ᵥ (Matrix.linkProduct A' B' *ᵥ y) := by
    have hsub : x.support ⊆ sA ×ˢ sC := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hinner (p : α × γ) :
        (∑ q ∈ x.support, star (x p) * Matrix.linkProduct A B p q * x q) =
          ∑ q ∈ sA ×ˢ sC, star (x p) * Matrix.linkProduct A B p q * x q :=
      Finset.sum_subset hsub (fun q _ hq ↦ by simp [Finsupp.notMem_support_iff.mp hq])
    have hAB'_entry (a₁ : sA) (c₁ : sC) (a₂ : sA) (c₂ : sC) :
        Matrix.linkProduct A' B' (a₁, c₁) (a₂, c₂) =
          Matrix.linkProduct A B (a₁.val, c₁.val) (a₂.val, c₂.val) := rfl
    conv_lhs =>
      simp only [Finsupp.sum]
      rw [Finset.sum_subset hsub (fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp])]
      simp only [hinner, Finset.sum_product]
    conv_rhs =>
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, ← mul_assoc,
        Fintype.sum_prod_type, y, hAB'_entry, Finset.univ_eq_attach]
    let term (a₁ : α) (c₁ : γ) (a₂ : α) (c₂ : γ) : 𝕜 :=
      star (x (a₁, c₁)) * Matrix.linkProduct A B (a₁, c₁) (a₂, c₂) * x (a₂, c₂)
    symm
    refine (Finset.sum_congr rfl fun a₁ _ ↦
      (Finset.sum_congr rfl fun c₁ _ ↦
        (Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_attach sC (term a₁.val c₁.val a₂.val)).trans
          (Finset.sum_attach sA (fun a₂ ↦ ∑ c₂ ∈ sC, term a₁.val c₁.val a₂ c₂))).trans
        (Finset.sum_attach sC (fun c₁ ↦ ∑ a₂ ∈ sA, ∑ c₂ ∈ sC, term a₁.val c₁ a₂ c₂))).trans
      (Finset.sum_attach sA (fun a₁ ↦ ∑ c₁ ∈ sC, ∑ a₂ ∈ sA, ∑ c₂ ∈ sC, term a₁ c₁ a₂ c₂))
  exact heq ▸ hAB'.dotProduct_mulVec_nonneg y

/-- The left-contracted link product preserves positive semidefiniteness over `RCLike` scalars. -/
theorem PosSemidef.linkProductLeft {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix β β 𝕜} {B : Matrix (β × γ) (β × γ) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.linkProductLeft A B).PosSemidef := by
  have h : Matrix.linkProductLeft A B =
      (Matrix.linkProduct (A.submatrix Prod.snd Prod.snd : Matrix (Unit × β) (Unit × β) 𝕜)
        B).submatrix ((), ·) ((), ·) := rfl
  exact h ▸ ((hA.submatrix Prod.snd).linkProduct hB).submatrix _

/-- The right-contracted link product preserves positive semidefiniteness over `RCLike` scalars. -/
theorem PosSemidef.linkProductRight {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (α × β) (α × β) 𝕜} {B : Matrix β β 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.linkProductRight A B).PosSemidef := by
  have h : Matrix.linkProductRight A B =
      (Matrix.linkProduct A (B.submatrix Prod.fst Prod.fst : Matrix (β × Unit) (β × Unit) 𝕜)
        ).submatrix (·, ()) (·, ()) := rfl
  exact h ▸ (hA.linkProduct (hB.submatrix Prod.fst)).submatrix _

end HermiticityAndPositivity

end LinkProduct

/-! ### Non-degenerate `Fin 2` matrix witnesses -/

section MatrixWitnesses

/-- Sharpness witness on `Fin 2`: partial transpose does not preserve positive semidefiniteness,
witnessed by the Bell matrix `choiRankOne 1` whose right partial transpose takes value `-2` on the
singlet vector. -/
theorem exists_posSemidef_not_posSemidef_partialTransposeSnd_fin_two :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M.PosSemidef ∧ ¬ M.partialTransposeSnd.PosSemidef := by
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := choiRankOne (1 : Matrix (Fin 2) (Fin 2) ℂ)
  refine ⟨M, posSemidef_choiRankOne 1, fun h ↦ ?_⟩
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hnonneg := h.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (M.partialTransposeSnd *ᵥ v) = (-2 : ℂ) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
      partialTransposeSnd_apply, M, choiRankOne_apply, v]
    norm_num
  rw [hval] at hnonneg
  have hre := (Complex.nonneg_iff.mp hnonneg).1
  norm_num at hre

/-- Non-vacuity witness on `Fin 2`: two non-diagonal, non-commuting positive semidefinite
bipartite matrices have a nonzero positive semidefinite link product. -/
theorem exists_noncomm_posSemidef_linkProduct_fin_two :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
        (linkProduct A B).PosSemidef ∧ linkProduct A B ≠ 0 := by
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  let A := choiRankOne K₁; let B := choiRankOne K₂
  have hA : A.PosSemidef := posSemidef_choiRankOne K₁
  have hB : B.PosSemidef := posSemidef_choiRankOne K₂
  refine ⟨A, B, hA, hB, ?_, hA.linkProduct hB, ?_⟩
  · intro hcomm
    have hent := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M (0, 1) (0, 0)) hcomm
    have hL : (A * B) (0, 1) (0, 0) = 1 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, A, B,
        choiRankOne_apply, K₁, K₂, Matrix.of_apply]; norm_num
    have hR : (B * A) (0, 1) (0, 0) = 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, A, B,
        choiRankOne_apply, K₁, K₂, Matrix.of_apply]; norm_num
    rw [hL, hR] at hent; exact one_ne_zero hent
  · intro hzero
    have hent := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M (0, 0) (0, 0)) hzero
    have hL : linkProduct A B (0, 0) (0, 0) = 1 := by
      simp only [linkProduct_apply, Fin.sum_univ_two, A, B, choiRankOne_apply, K₁, K₂,
        Matrix.of_apply]; norm_num
    rw [hL] at hent; exact one_ne_zero hent

end MatrixWitnesses

end Matrix

/-! ### Flat-matrix Choi operator bridge and channel composition -/

namespace QuantumInformation

section ChoiOperator

/-- Flat-matrix Choi operator of a complex linear map `Φ` on matrix C⋆-algebras, with entry
`(i, a), (j, b)` equal to `Φ (CStarMatrix.stdBasis i j) a b`. -/
def choiOperator {n k : Type*} [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) : Matrix (n × k) (n × k) ℂ :=
  Matrix.of fun p q ↦ CStarMatrix.choiMatrix Φ p.1 q.1 p.2 q.2

/-- Definitional unfolding of `QuantumInformation.choiOperator`. -/
theorem choiOperator_def {n k : Type*} [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    choiOperator Φ = Matrix.of fun p q ↦ CStarMatrix.choiMatrix Φ p.1 q.1 p.2 q.2 := rfl

/-- On finite index types, `choiOperator Φ` coincides definitionally with the block-flattened
`CStarMatrix.choiMatrix Φ`. -/
theorem choiOperator_eq_blockNonUnitalStarAlgEquiv {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    choiOperator Φ =
      CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) := rfl

@[simp, grind =] theorem choiOperator_apply {n k : Type*} [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) (p q : n × k) :
    choiOperator Φ p q = Φ (CStarMatrix.stdBasis p.1 q.1) p.2 q.2 := rfl

@[simp] theorem choiOperator_zero {n k : Type*} [DecidableEq n] :
    choiOperator (0 : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) = 0 := rfl

@[simp] theorem choiOperator_add {n k : Type*} [DecidableEq n]
    (Φ Ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    choiOperator (Φ + Ψ) = choiOperator Φ + choiOperator Ψ := rfl

@[simp] theorem choiOperator_smul {n k : Type*} [DecidableEq n] (c : ℂ)
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    choiOperator (c • Φ) = c • choiOperator Φ := rfl

/-- The Choi operator of the identity map is `Matrix.choiRankOne 1`. -/
theorem choiOperator_id {n : Type*} [DecidableEq n] :
    choiOperator (LinearMap.id : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) =
      Matrix.choiRankOne (1 : Matrix n n ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hi : i = a <;> by_cases hj : j = b <;> simp [eq_comm, hi, hj]

/-- The Choi operator of a Schrödinger-picture Kraus map is the sum of the rank-one Choi
operators of its Kraus matrices. -/
theorem choiOperator_schrodingerKrausLinearMap {ι n k : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (K : ι → CStarMatrix k n ℂ) :
    choiOperator (CStarMatrix.schrodingerKrausLinearMap K) =
      ∑ s, Matrix.choiRankOne (CStarMatrix.ofMatrix.symm (K s)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiOperator_apply, CStarMatrix.schrodingerKrausLinearMap_apply,
    CStarMatrix.sum_apply, Matrix.sum_apply, Matrix.choiRankOne_apply,
    CStarMatrix.ofMatrix_symm_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change (∑ u : n, (∑ v : n, K s a v * CStarMatrix.stdBasis i j v u) *
    star (K s b u)) = K s a i * star (K s b j)
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · intro u _ hu; rw [Finset.sum_eq_zero fun v _ ↦ by simp [Ne.symm hu], zero_mul]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- **Choi's Theorem** on flat matrices: `choiOperator Φ` is positive semidefinite iff `Φ` is
the underlying linear map of a completely positive map. -/
theorem choiOperator_posSemidef_iff_exists_cp {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    (choiOperator Φ).PosSemidef ↔
      ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix k k ℂ, φ.toLinearMap = Φ := by
  rw [choiOperator_eq_blockNonUnitalStarAlgEquiv, ← CStarMatrix.nonneg_iff_posSemidef,
    CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    ← CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg]

/-- Every quantum channel has a positive semidefinite Choi operator. -/
theorem QuantumChannel.choiOperator_posSemidef {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : QuantumChannel n k) :
    (choiOperator Φ.toCP.toLinearMap).PosSemidef :=
  (choiOperator_posSemidef_iff_exists_cp Φ.toCP.toLinearMap).mpr ⟨Φ.toCP, rfl⟩

/-- A linear map `Φ` is trace-preserving iff `(choiOperator Φ).partialTraceRight = 1`. -/
theorem isTracePreserving_iff_partialTraceRight_choiOperator_eq_one {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    IsTracePreserving Φ ↔ (choiOperator Φ).partialTraceRight = 1 := by
  rw [isTracePreserving_iff, ← Matrix.ext_iff]
  constructor
  · intro h i j
    have htr := h (CStarMatrix.stdBasis i j)
    rw [CStarMatrix.trace_stdBasis] at htr
    simpa [Matrix.partialTraceRight_apply, CStarMatrix.trace_def, Matrix.trace, Matrix.one_apply]
      using htr
  · intro h X
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [map_sum, map_smul, CStarMatrix.trace_sum, CStarMatrix.trace_smul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [CStarMatrix.trace_stdBasis]
    simpa [Matrix.partialTraceRight_apply, CStarMatrix.trace_def, Matrix.trace, Matrix.one_apply]
      using h i j

/-- The right partial trace of the Choi operator of any quantum channel equals `1`. -/
theorem QuantumChannel.partialTraceRight_choiOperator {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (Φ : QuantumChannel n k) :
    (choiOperator Φ.toCP.toLinearMap).partialTraceRight = 1 :=
  (isTracePreserving_iff_partialTraceRight_choiOperator_eq_one Φ.toCP.toLinearMap).mp
    Φ.isTracePreserving

/-- Evaluating `Φ` on `X` is the left-contracted link product of `X` with `choiOperator Φ`. -/
theorem apply_eq_linkProductLeft_choiOperator {n k : Type*} [Fintype n] [DecidableEq n]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) (X : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (Φ X) =
      Matrix.linkProductLeft (CStarMatrix.ofMatrix.symm X) (choiOperator Φ) := by
  ext a b
  rw [CStarMatrix.apply_eq_sum_choiMatrix Φ X]
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    smul_eq_mul, CStarMatrix.choiMatrix_apply, Matrix.linkProductLeft_apply, choiOperator_apply]
  exact Finset.sum_comm

/-- Input-output formula in terms of partial trace: `Φ(X) = Tr₁((Xᵀ ⊗ 1) * choiOperator Φ)`. -/
theorem apply_eq_partialTraceLeft_choiOperator {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ)
    (X : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (Φ X) =
      (((CStarMatrix.ofMatrix.symm X)ᵀ ⊗ₖ (1 : Matrix k k ℂ)) *
        choiOperator Φ).partialTraceLeft := by
  rw [apply_eq_linkProductLeft_choiOperator, Matrix.linkProductLeft_eq_partialTraceLeft]

/-- The flat-matrix Choi correspondence `choiOperator` is injective on linear maps. -/
theorem choiOperator_injective {n k : Type*} [Finite n] [DecidableEq n] :
    Function.Injective (choiOperator (n := n) (k := k)) := by
  have := Fintype.ofFinite n
  intro Φ Ψ h
  ext X a b
  exact congrArg (fun M : Matrix k k ℂ ↦ M a b)
    ((apply_eq_linkProductLeft_choiOperator Φ X).trans
      ((congrArg (Matrix.linkProductLeft (CStarMatrix.ofMatrix.symm X)) h).trans
        (apply_eq_linkProductLeft_choiOperator Ψ X).symm))

/-- Sequential composition of linear maps corresponds to the link product of their Choi
operators: `choiOperator (Ψ.comp Φ) = Matrix.linkProduct (choiOperator Φ) (choiOperator Ψ)`. -/
theorem choiOperator_comp {n k m : Type*} [Fintype k] [DecidableEq n] [DecidableEq k]
    (Ψ : CStarMatrix k k ℂ →ₗ[ℂ] CStarMatrix m m ℂ)
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix k k ℂ) :
    choiOperator (Ψ.comp Φ) = Matrix.linkProduct (choiOperator Φ) (choiOperator Ψ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [choiOperator_apply, LinearMap.comp_apply, Matrix.linkProduct_apply]
  rw [CStarMatrix.apply_eq_sum_choiMatrix Ψ (Φ (CStarMatrix.stdBasis i j))]
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.choiMatrix_apply]
  exact Finset.sum_comm

/-- Sequential composition of quantum channels corresponds to the link product of their Choi
operators. -/
theorem QuantumChannel.choiOperator_comp {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq n] [DecidableEq k] (Ψ : QuantumChannel k m) (Φ : QuantumChannel n k) :
    choiOperator (Ψ.comp Φ).toCP.toLinearMap =
      Matrix.linkProduct (choiOperator Φ.toCP.toLinearMap) (choiOperator Ψ.toCP.toLinearMap) :=
  QuantumInformation.choiOperator_comp Ψ.toCP.toLinearMap Φ.toCP.toLinearMap

end ChoiOperator

/-! ### Non-degenerate `Fin 2` channel-composition witness -/

section ChannelWitnesses

/-- Non-vacuity witness on `Fin 2`: the Pauli-X unitary conjugation channel is distinct from the
identity channel, yet linking its Choi operator with itself yields the Choi operator of the
identity channel. -/
theorem exists_nonid_quantumChannel_linkProduct_self_eq_choi_id_fin_two :
    ∃ Φ : QuantumChannel (Fin 2) (Fin 2),
      Φ ≠ QuantumChannel.id (Fin 2) ∧
        Matrix.linkProduct (choiOperator Φ.toCP.toLinearMap)
            (choiOperator Φ.toCP.toLinearMap) =
          choiOperator (QuantumChannel.id (Fin 2)).toCP.toLinearMap := by
  let X : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = j then 0 else 1)
  have hXadj : X.conjTranspose = X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hXsq : X * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, CStarMatrix.mul_apply]
  let Φ : QuantumChannel (Fin 2) (Fin 2) :=
    QuantumChannel.ofSchrodingerKraus (fun _ : Unit ↦ X) (by
      rw [Fintype.sum_unique, hXadj, hXsq])
  refine ⟨Φ, ?_, ?_⟩
  · intro h
    have hval := congrArg (fun Λ : QuantumChannel (Fin 2) (Fin 2) ↦
      Λ (CStarMatrix.stdBasis 0 0) 0 0) h
    have hL : Φ (CStarMatrix.stdBasis 0 0) 0 0 = 0 := by simp [Φ, X, CStarMatrix.mul_apply]
    have hR : QuantumChannel.id (Fin 2) (CStarMatrix.stdBasis 0 0) 0 0 = 1 := by simp
    rw [hL, hR] at hval; exact zero_ne_one hval
  · have hcomp : Φ.comp Φ = QuantumChannel.id (Fin 2) := by
      refine QuantumChannel.ext fun M ↦ ?_
      change (∑ _ : Unit, X * (∑ _ : Unit, X * M * X.conjTranspose) * X.conjTranspose) = M
      rw [Fintype.sum_unique, Fintype.sum_unique, hXadj]
      calc X * (X * M * X) * X = (X * X) * M * (X * X) := by noncomm_ring
        _ = 1 * M * 1 := by rw [hXsq]
        _ = M := by rw [one_mul, mul_one]
    rw [← QuantumChannel.choiOperator_comp, hcomp]

end ChannelWitnesses

end QuantumInformation

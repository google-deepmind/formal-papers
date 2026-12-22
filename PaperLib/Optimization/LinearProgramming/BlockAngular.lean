module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Block-Angular Linear Systems, Linear Programs, and Matrix Block Partitioning

Block-angular linear systems and Schur complement reduction, primal-dual block-angular linear
programs and two-stage stochastic linear programs, and matrix-support block partitioning into
linking versus local columns and rows inside `namespace LinearProgramming`.

## Main declarations

- **Block-angular linear systems & Schur complement**: `LinearProgramming.IsBlockAngularSol`,
  `LinearProgramming.IsBlockInvertible`, `LinearProgramming.schurComplement`,
  `LinearProgramming.schurRhs`, `LinearProgramming.blockBackSub`,
  `LinearProgramming.IsBlockAngularSol.eq_blockBackSub`,
  `LinearProgramming.IsBlockAngularSol.mulVec_schurComplement_eq_schurRhs`,
  `LinearProgramming.isBlockAngularSol_of_mulVec_schurComplement_eq_schurRhs`,
  `LinearProgramming.schurComplement_system_iff`, `LinearProgramming.isSymm_schurComplement`,
  `LinearProgramming.schurComplement_zero_linking`, `LinearProgramming.schurRhs_zero_linking`,
  `LinearProgramming.blockBackSub_zero_linking`,
  `LinearProgramming.isBlockAngularSol_zero_linking_iff`.
- **Block-angular LPs & two-stage stochastic LPs**: `LinearProgramming.blockAngularPrimalObj`,
  `LinearProgramming.blockAngularDualObj`, `LinearProgramming.IsBlockAngularPrimalFeasible`,
  `LinearProgramming.IsBlockAngularDualFeasible`, `LinearProgramming.blockAngularLinkingDualSlack`,
  `LinearProgramming.blockAngularBlockDualSlack`, `LinearProgramming.IsBlockAngularPrimalOptimal`,
  `LinearProgramming.IsBlockAngularDualOptimal`,
  `LinearProgramming.blockAngularPrimalObj_sub_dualObj_eq`,
  `LinearProgramming.blockAngular_weak_duality`,
  `LinearProgramming.blockAngular_complementary_slackness_iff`,
  `LinearProgramming.isBlockAngularPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isBlockAngularDualOptimal_of_complementary_slackness`,
  `LinearProgramming.isBlockAngularPrimalFeasible_zero_linking_iff`,
  `LinearProgramming.isBlockAngularDualFeasible_zero_linking_iff`,
  `LinearProgramming.TwoStageStochasticLP`, `LinearProgramming.TwoStageStochasticLP.expectedObj`,
  `LinearProgramming.TwoStageStochasticLP.IsPrimalFeasible`, `LinearProgramming.twoStageExtVars`,
  `LinearProgramming.twoStageExtConstraints`, `LinearProgramming.twoStageExtVars_const`,
  `LinearProgramming.twoStageExtConstraints_const`.
- **Matrix-support block partitioning**: `LinearProgramming.colBlockSpan`,
  `LinearProgramming.rowBlockSpan`, `LinearProgramming.IsLinkingCol`,
  `LinearProgramming.IsLocalBlockCol`, `LinearProgramming.IsLinkingRow`,
  `LinearProgramming.IsLocalBlockRow`, `LinearProgramming.not_isLinkingCol_of_isLocalBlockCol`,
  `LinearProgramming.not_isLinkingRow_of_isLocalBlockRow`,
  `LinearProgramming.not_isLinkingCol_iff_exists_local`,
  `LinearProgramming.not_isLinkingRow_iff_exists_local`.

## References

* Kaizhao Sun, Mou Sun, Wotao Yin, *Decomposition Methods for Global Solution of Mixed-Integer
  Linear Programs*, arXiv:2102.11980 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearProgramming

open Matrix

/-! ### 1. Block-angular linear systems and Schur complement reduction -/

section BlockAngularSol
variable {κ m₀ R : Type*} {m : κ → Type*} [Fintype κ] [∀ k, Fintype (m k)] [Fintype m₀]
  [Semiring R]

/-- Solution predicate for a symmetric-border block-angular linear system
`M k *ᵥ y k + B k *ᵥ y₀ = r k` and `(∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀ = r₀`. -/
def IsBlockAngularSol (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R)
    (M₀ : Matrix m₀ m₀ R) (r : ∀ k, m k → R) (r₀ : m₀ → R)
    (y : ∀ k, m k → R) (y₀ : m₀ → R) : Prop :=
  (∀ k, M k *ᵥ y k + B k *ᵥ y₀ = r k) ∧ (∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀ = r₀

theorem isBlockAngularSol_def (M : ∀ k, Matrix (m k) (m k) R) (B : ∀ k, Matrix (m k) m₀ R)
    (M₀ : Matrix m₀ m₀ R) (r : ∀ k, m k → R) (r₀ : m₀ → R)
    (y : ∀ k, m k → R) (y₀ : m₀ → R) :
    IsBlockAngularSol M B M₀ r r₀ y y₀ =
      ((∀ k, M k *ᵥ y k + B k *ᵥ y₀ = r k) ∧ (∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀ = r₀) := rfl

section
variable {M : ∀ k, Matrix (m k) (m k) R} {B : ∀ k, Matrix (m k) m₀ R} {M₀ : Matrix m₀ m₀ R}
  {r : ∀ k, m k → R} {r₀ : m₀ → R} {y : ∀ k, m k → R} {y₀ : m₀ → R}

@[simp, grind =] theorem isBlockAngularSol_iff :
    IsBlockAngularSol M B M₀ r r₀ y y₀ ↔
      (∀ k, M k *ᵥ y k + B k *ᵥ y₀ = r k) ∧ (∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀ = r₀ := Iff.rfl

theorem IsBlockAngularSol.block_eq (h : IsBlockAngularSol M B M₀ r r₀ y y₀) (k : κ) :
    M k *ᵥ y k + B k *ᵥ y₀ = r k := h.1 k

theorem IsBlockAngularSol.linking_eq (h : IsBlockAngularSol M B M₀ r r₀ y y₀) :
    (∑ k, (B k)ᵀ *ᵥ y k) + M₀ *ᵥ y₀ = r₀ := h.2

/-- When `B = 0`, the block-angular linear system decouples into independent equations. -/
theorem isBlockAngularSol_zero_linking_iff :
    IsBlockAngularSol M (0 : ∀ k, Matrix (m k) m₀ R) M₀ r r₀ y y₀ ↔
      (∀ k, M k *ᵥ y k = r k) ∧ M₀ *ᵥ y₀ = r₀ := by simp

end
end BlockAngularSol

section BlockInvertible
variable {κ R : Type*} {m : κ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [Semiring R]

/-- Blockwise two-sided invertibility: `MInv k` is a two-sided inverse of `M k` for each `k`. -/
def IsBlockInvertible (M MInv : ∀ k, Matrix (m k) (m k) R) : Prop :=
  ∀ k, M k * MInv k = 1 ∧ MInv k * M k = 1

theorem isBlockInvertible_def (M MInv : ∀ k, Matrix (m k) (m k) R) :
    IsBlockInvertible M MInv = (∀ k, M k * MInv k = 1 ∧ MInv k * M k = 1) := rfl

section
variable {M MInv : ∀ k, Matrix (m k) (m k) R}

@[simp, grind =] theorem isBlockInvertible_iff :
    IsBlockInvertible M MInv ↔ ∀ k, M k * MInv k = 1 ∧ MInv k * M k = 1 := Iff.rfl

theorem IsBlockInvertible.mul_inv (h : IsBlockInvertible M MInv) (k : κ) : M k * MInv k = 1 :=
  (h k).1

theorem IsBlockInvertible.inv_mul (h : IsBlockInvertible M MInv) (k : κ) : MInv k * M k = 1 :=
  (h k).2

theorem IsBlockInvertible.symm (h : IsBlockInvertible M MInv) : IsBlockInvertible MInv M :=
  fun k ↦ ⟨(h k).2, (h k).1⟩

end
end BlockInvertible

section SchurDefs
variable {κ m₀ R : Type*} {m : κ → Type*} [Fintype κ] [∀ k, Fintype (m k)] [Ring R]
variable (M₀ : Matrix m₀ m₀ R) (B : ∀ k, Matrix (m k) m₀ R) (MInv : ∀ k, Matrix (m k) (m k) R)
  (r : ∀ k, m k → R) (r₀ : m₀ → R)

/-- Schur complement matrix `M₀ - ∑ k, (B k)ᵀ * MInv k * B k`. -/
def schurComplement : Matrix m₀ m₀ R := M₀ - ∑ k, (B k)ᵀ * MInv k * B k

theorem schurComplement_def : schurComplement M₀ B MInv = M₀ - ∑ k, (B k)ᵀ * MInv k * B k := rfl

@[simp, grind =] theorem schurComplement_apply (i j : m₀) :
    schurComplement M₀ B MInv i j = M₀ i j - ∑ k, ((B k)ᵀ * MInv k * B k) i j := by
  simp [schurComplement_def, Matrix.sum_apply]

/-- When all linking blocks vanish (`B = 0`), the Schur complement equals `M₀`. -/
@[simp] theorem schurComplement_zero_linking :
    schurComplement M₀ (0 : ∀ k, Matrix (m k) m₀ R) MInv = M₀ := by simp [schurComplement_def]

/-- Reduced Schur complement right-hand side `r₀ - ∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k)`. -/
def schurRhs : m₀ → R := r₀ - ∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k)

theorem schurRhs_def : schurRhs B MInv r r₀ = r₀ - ∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k) := rfl

@[simp, grind =] theorem schurRhs_apply (i : m₀) :
    schurRhs B MInv r r₀ i = r₀ i - ∑ k, ((B k)ᵀ *ᵥ (MInv k *ᵥ r k)) i := by simp [schurRhs_def]

/-- When all linking blocks vanish (`B = 0`), the Schur right-hand side equals `r₀`. -/
@[simp] theorem schurRhs_zero_linking :
    schurRhs (0 : ∀ k, Matrix (m k) m₀ R) MInv r r₀ = r₀ := by simp [schurRhs_def]

end SchurDefs

section BlockBackSub
variable {κ m₀ R : Type*} {m : κ → Type*} [∀ k, Fintype (m k)] [Fintype m₀] [Ring R]
variable (B : ∀ k, Matrix (m k) m₀ R) (MInv : ∀ k, Matrix (m k) (m k) R)
  (r : ∀ k, m k → R) (y₀ : m₀ → R)

/-- Block back-substitution `MInv k *ᵥ (r k - B k *ᵥ y₀)` recovering `y k` from `y₀`. -/
def blockBackSub (k : κ) : m k → R := MInv k *ᵥ (r k - B k *ᵥ y₀)

theorem blockBackSub_def (k : κ) : blockBackSub B MInv r y₀ k = MInv k *ᵥ (r k - B k *ᵥ y₀) := rfl

@[simp, grind =] theorem blockBackSub_apply (k : κ) (i : m k) :
    blockBackSub B MInv r y₀ k i = (MInv k *ᵥ (r k - B k *ᵥ y₀)) i := rfl

/-- When all linking blocks vanish (`B = 0`), block back-substitution reduces to `MInv k *ᵥ r k`. -/
@[simp] theorem blockBackSub_zero_linking (k : κ) :
    blockBackSub (0 : ∀ k, Matrix (m k) m₀ R) MInv r y₀ k = MInv k *ᵥ r k := by
  simp [blockBackSub_def]

end BlockBackSub

private lemma sum_mulVec_eq {ι p q S : Type*} [Fintype ι] [Fintype q] [Semiring S]
    (A : ι → Matrix p q S) (v : q → S) : (∑ k, A k) *ᵥ v = ∑ k, A k *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma sum_transpose_mulVec_blockBackSub {κ m₀ R : Type*} {m : κ → Type*}
    [Fintype κ] [∀ k, Fintype (m k)] [Fintype m₀] [Ring R]
    (B : ∀ k, Matrix (m k) m₀ R) (MInv : ∀ k, Matrix (m k) (m k) R)
    (r : ∀ k, m k → R) (y₀ : m₀ → R) :
    ∑ k, (B k)ᵀ *ᵥ blockBackSub B MInv r y₀ k =
      (∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k)) - (∑ k, (B k)ᵀ * MInv k * B k) *ᵥ y₀ := by
  rw [sum_mulVec_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [blockBackSub_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]

section SchurEquiv
variable {κ m₀ R : Type*} {m : κ → Type*} [Fintype κ] [∀ k, Fintype (m k)]
  [∀ k, DecidableEq (m k)] [Fintype m₀] [Ring R]
variable {M MInv : ∀ k, Matrix (m k) (m k) R} {B : ∀ k, Matrix (m k) m₀ R} {M₀ : Matrix m₀ m₀ R}
  {r : ∀ k, m k → R} {r₀ : m₀ → R} {y : ∀ k, m k → R} {y₀ : m₀ → R}

/-- Any solution `(y, y₀)` of a block-angular linear system with block-invertible diagonal blocks
satisfies `y = blockBackSub B MInv r y₀`. -/
theorem IsBlockAngularSol.eq_blockBackSub (hsol : IsBlockAngularSol M B M₀ r r₀ y y₀)
    (hinv : IsBlockInvertible M MInv) : y = blockBackSub B MInv r y₀ := by
  funext k
  have hk : M k *ᵥ y k = r k - B k *ᵥ y₀ := eq_sub_of_add_eq (hsol.block_eq k)
  calc y k = (MInv k * M k) *ᵥ y k := by rw [hinv.inv_mul k, Matrix.one_mulVec]
    _ = MInv k *ᵥ (M k *ᵥ y k) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = blockBackSub B MInv r y₀ k := by rw [hk, blockBackSub_def]

/-- Eliminating diagonal blocks yields `schurComplement M₀ B MInv *ᵥ y₀ = schurRhs B MInv r r₀`. -/
theorem IsBlockAngularSol.mulVec_schurComplement_eq_schurRhs
    (hsol : IsBlockAngularSol M B M₀ r r₀ y y₀) (hinv : IsBlockInvertible M MInv) :
    schurComplement M₀ B MInv *ᵥ y₀ = schurRhs B MInv r r₀ := by
  have hlink := hsol.linking_eq
  rw [hsol.eq_blockBackSub hinv, sum_transpose_mulVec_blockBackSub] at hlink
  rw [schurComplement_def, schurRhs_def, Matrix.sub_mulVec, ← hlink]
  abel

/-- Any solution `y₀` of the Schur complement system lifts via `blockBackSub` to a full solution. -/
theorem isBlockAngularSol_of_mulVec_schurComplement_eq_schurRhs (hinv : IsBlockInvertible M MInv)
    (hS : schurComplement M₀ B MInv *ᵥ y₀ = schurRhs B MInv r r₀) :
    IsBlockAngularSol M B M₀ r r₀ (blockBackSub B MInv r y₀) y₀ := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [blockBackSub_def, Matrix.mulVec_mulVec, hinv.mul_inv k, Matrix.one_mulVec, sub_add_cancel]
  · rw [schurComplement_def, schurRhs_def, Matrix.sub_mulVec] at hS
    rw [sum_transpose_mulVec_blockBackSub]
    have hrearr :
        (∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k)) - (∑ k, (B k)ᵀ * MInv k * B k) *ᵥ y₀ + M₀ *ᵥ y₀ =
          (M₀ *ᵥ y₀ - (∑ k, (B k)ᵀ * MInv k * B k) *ᵥ y₀) +
            ∑ k, (B k)ᵀ *ᵥ (MInv k *ᵥ r k) := by abel
    rw [hrearr, hS, sub_add_cancel]

/-- Exact equivalence between the block-angular linear system and its Schur complement reduction. -/
theorem schurComplement_system_iff (hinv : IsBlockInvertible M MInv) :
    IsBlockAngularSol M B M₀ r r₀ y y₀ ↔
      schurComplement M₀ B MInv *ᵥ y₀ = schurRhs B MInv r r₀ ∧ y = blockBackSub B MInv r y₀ :=
  ⟨fun h ↦ ⟨h.mulVec_schurComplement_eq_schurRhs hinv, h.eq_blockBackSub hinv⟩,
   fun ⟨hS, hy⟩ ↦ hy ▸ isBlockAngularSol_of_mulVec_schurComplement_eq_schurRhs hinv hS⟩

end SchurEquiv

/-- Over a commutative ring, if `M₀` and every `MInv k` are symmetric, then
`schurComplement M₀ B MInv` is symmetric. -/
theorem isSymm_schurComplement {κ m₀ R : Type*} {m : κ → Type*} [Fintype κ] [∀ k, Fintype (m k)]
    [CommRing R] {M₀ : Matrix m₀ m₀ R} {B : ∀ k, Matrix (m k) m₀ R}
    {MInv : ∀ k, Matrix (m k) (m k) R} (hM₀ : M₀.IsSymm) (hMInv : ∀ k, (MInv k).IsSymm) :
    (schurComplement M₀ B MInv).IsSymm := by
  rw [Matrix.IsSymm, schurComplement_def, Matrix.transpose_sub, hM₀.eq, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (hMInv k).eq,
    Matrix.mul_assoc]

/-- Non-vacuity witness on `Fin 2` for `IsBlockInvertible`. -/
theorem exists_isBlockInvertible_fin_two (R : Type*) [Semiring R] :
    ∃ M MInv : Fin 2 → Matrix (Fin 2) (Fin 2) R, IsBlockInvertible M MInv :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩⟩

/-- Non-tautology witness on `Fin 2` for `IsBlockInvertible`. -/
theorem exists_not_isBlockInvertible_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ M MInv : Fin 2 → Matrix (Fin 2) (Fin 2) R, ¬ IsBlockInvertible M MInv := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have h01 := congr_fun (congr_fun (h 0).1 0) 0; simp at h01

/-- Non-vacuity witness on `Fin 2` for `IsBlockAngularSol`. -/
theorem exists_isBlockAngularSol_fin_two (R : Type*) [Semiring R] :
    ∃ (M B : Fin 2 → Matrix (Fin 2) (Fin 2) R) (M₀ : Matrix (Fin 2) (Fin 2) R)
      (r : Fin 2 → Fin 2 → R) (r₀ : Fin 2 → R) (y : Fin 2 → Fin 2 → R) (y₀ : Fin 2 → R),
      IsBlockAngularSol M B M₀ r r₀ y y₀ :=
  ⟨fun _ ↦ 1, 0, 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, by simp⟩

/-- Non-tautology witness on `Fin 2` for `IsBlockAngularSol`. -/
theorem exists_not_isBlockAngularSol_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (M B : Fin 2 → Matrix (Fin 2) (Fin 2) R) (M₀ : Matrix (Fin 2) (Fin 2) R)
      (r : Fin 2 → Fin 2 → R) (r₀ : Fin 2 → R) (y : Fin 2 → Fin 2 → R) (y₀ : Fin 2 → R),
      ¬ IsBlockAngularSol M B M₀ r r₀ y y₀ := by
  refine ⟨fun _ ↦ 0, 0, 0, fun _ _ ↦ 1, 0, 0, 0, fun h ↦ ?_⟩
  have h01 := congr_fun (h.block_eq 0) 0; simp at h01

/-! ### 2. Block-angular linear programs and two-stage stochastic LPs -/

section BlockAngularPrimalDefs
variable {κ m₀ n₀ R : Type*} {m n : κ → Type*} [Fintype κ] [Fintype n₀] [∀ k, Fintype (n k)]
  [Semiring R]

/-- Primal objective `c₀ ⬝ᵥ x₀ + ∑ k, c k ⬝ᵥ x k` of a doubly-bordered block-angular LP. -/
def blockAngularPrimalObj (c₀ : n₀ → R) (c : ∀ k, n k → R) (x₀ : n₀ → R) (x : ∀ k, n k → R) : R :=
  c₀ ⬝ᵥ x₀ + ∑ k, c k ⬝ᵥ x k

theorem blockAngularPrimalObj_def (c₀ : n₀ → R) (c : ∀ k, n k → R) (x₀ : n₀ → R)
    (x : ∀ k, n k → R) : blockAngularPrimalObj c₀ c x₀ x = c₀ ⬝ᵥ x₀ + ∑ k, c k ⬝ᵥ x k := rfl

section
variable [LE R]
variable (A : ∀ k, Matrix (m k) (n k) R) (B : ∀ k, Matrix (m k) n₀ R)
  (D : ∀ k, Matrix m₀ (n k) R) (D₀ : Matrix m₀ n₀ R) (b₀ : m₀ → R) (b : ∀ k, m k → R)
  (c₀ : n₀ → R) (c : ∀ k, n k → R) (x₀ : n₀ → R) (x : ∀ k, n k → R)

/-- Primal feasibility for a doubly-bordered block-angular LP in standard form. -/
def IsBlockAngularPrimalFeasible : Prop :=
  D₀ *ᵥ x₀ + (∑ k, D k *ᵥ x k) = b₀ ∧ (∀ k, B k *ᵥ x₀ + A k *ᵥ x k = b k) ∧
    (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j)

theorem isBlockAngularPrimalFeasible_def :
    IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x =
      (D₀ *ᵥ x₀ + (∑ k, D k *ᵥ x k) = b₀ ∧ (∀ k, B k *ᵥ x₀ + A k *ᵥ x k = b k) ∧
        (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j)) := rfl

/-- Primal optimality for a doubly-bordered block-angular LP (minimization). -/
def IsBlockAngularPrimalOptimal : Prop :=
  IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x ∧
    ∀ x₀' x', IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀' x' →
      blockAngularPrimalObj c₀ c x₀ x ≤ blockAngularPrimalObj c₀ c x₀' x'

theorem isBlockAngularPrimalOptimal_def :
    IsBlockAngularPrimalOptimal A B D D₀ b₀ b c₀ c x₀ x =
      (IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x ∧
        ∀ x₀' x', IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀' x' →
          blockAngularPrimalObj c₀ c x₀ x ≤ blockAngularPrimalObj c₀ c x₀' x') := rfl

end

section
variable [LE R] {A : ∀ k, Matrix (m k) (n k) R} {B : ∀ k, Matrix (m k) n₀ R}
  {D : ∀ k, Matrix m₀ (n k) R} {D₀ : Matrix m₀ n₀ R} {b₀ : m₀ → R} {b : ∀ k, m k → R}
  {c₀ : n₀ → R} {c : ∀ k, n k → R} {x₀ x₀' : n₀ → R} {x x' : ∀ k, n k → R}

@[simp, grind =] theorem isBlockAngularPrimalFeasible_iff :
    IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x ↔
      D₀ *ᵥ x₀ + (∑ k, D k *ᵥ x k) = b₀ ∧ (∀ k, B k *ᵥ x₀ + A k *ᵥ x k = b k) ∧
        (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j) := Iff.rfl

theorem IsBlockAngularPrimalFeasible.linking_eq
    (h : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x) :
    D₀ *ᵥ x₀ + (∑ k, D k *ᵥ x k) = b₀ := h.1

theorem IsBlockAngularPrimalFeasible.block_eq
    (h : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x) (k : κ) :
    B k *ᵥ x₀ + A k *ᵥ x k = b k := h.2.1 k

theorem IsBlockAngularPrimalFeasible.nonneg_linking
    (h : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x) (j : n₀) : 0 ≤ x₀ j := h.2.2.1 j

theorem IsBlockAngularPrimalFeasible.nonneg_block
    (h : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x) (k : κ) (j : n k) :
    0 ≤ x k j := h.2.2.2 k j

/-- When `B = 0` and `D = 0`, block-angular primal feasibility decouples by block. -/
theorem isBlockAngularPrimalFeasible_zero_linking_iff :
    IsBlockAngularPrimalFeasible A (0 : ∀ k, Matrix (m k) n₀ R) (0 : ∀ k, Matrix m₀ (n k) R)
      D₀ b₀ b x₀ x ↔
      (D₀ *ᵥ x₀ = b₀ ∧ ∀ j, 0 ≤ x₀ j) ∧ ∀ k, A k *ᵥ x k = b k ∧ ∀ j, 0 ≤ x k j := by
  simp only [isBlockAngularPrimalFeasible_iff, Pi.zero_apply, Matrix.zero_mulVec,
    Finset.sum_const_zero, add_zero, zero_add]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h3⟩, fun k ↦ ⟨h2 k, h4 k⟩⟩,
    fun ⟨⟨h1, h3⟩, hk⟩ ↦ ⟨h1, fun k ↦ (hk k).1, h3, fun k ↦ (hk k).2⟩⟩

theorem isBlockAngularPrimalOptimal_iff :
    IsBlockAngularPrimalOptimal A B D D₀ b₀ b c₀ c x₀ x ↔
      IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x ∧
        ∀ x₀' x', IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀' x' →
          blockAngularPrimalObj c₀ c x₀ x ≤ blockAngularPrimalObj c₀ c x₀' x' := Iff.rfl

theorem IsBlockAngularPrimalOptimal.feasible
    (h : IsBlockAngularPrimalOptimal A B D D₀ b₀ b c₀ c x₀ x) :
    IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x := h.1

theorem IsBlockAngularPrimalOptimal.le_of_feasible
    (h : IsBlockAngularPrimalOptimal A B D D₀ b₀ b c₀ c x₀ x)
    (hx' : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀' x') :
    blockAngularPrimalObj c₀ c x₀ x ≤ blockAngularPrimalObj c₀ c x₀' x' := h.2 x₀' x' hx'

end
end BlockAngularPrimalDefs

section BlockAngularDualDefs
variable {κ m₀ n₀ R : Type*} {m n : κ → Type*} [Fintype κ] [Fintype m₀] [∀ k, Fintype (m k)]
  [Semiring R]

/-- Dual objective `b₀ ⬝ᵥ y₀ + ∑ k, b k ⬝ᵥ y k` of a doubly-bordered block-angular LP. -/
def blockAngularDualObj (b₀ : m₀ → R) (b : ∀ k, m k → R) (y₀ : m₀ → R) (y : ∀ k, m k → R) : R :=
  b₀ ⬝ᵥ y₀ + ∑ k, b k ⬝ᵥ y k

theorem blockAngularDualObj_def (b₀ : m₀ → R) (b : ∀ k, m k → R) (y₀ : m₀ → R)
    (y : ∀ k, m k → R) : blockAngularDualObj b₀ b y₀ y = b₀ ⬝ᵥ y₀ + ∑ k, b k ⬝ᵥ y k := rfl

section
variable [LE R]
variable (A : ∀ k, Matrix (m k) (n k) R) (B : ∀ k, Matrix (m k) n₀ R)
  (D : ∀ k, Matrix m₀ (n k) R) (D₀ : Matrix m₀ n₀ R) (b₀ : m₀ → R) (b : ∀ k, m k → R)
  (c₀ : n₀ → R) (c : ∀ k, n k → R) (y₀ : m₀ → R) (y : ∀ k, m k → R)

/-- Dual feasibility for a doubly-bordered block-angular LP. -/
def IsBlockAngularDualFeasible : Prop :=
  (∀ j, (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k) j ≤ c₀ j) ∧
    (∀ k j, ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k) j ≤ c k j)

theorem isBlockAngularDualFeasible_def :
    IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y =
      ((∀ j, (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k) j ≤ c₀ j) ∧
        (∀ k j, ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k) j ≤ c k j)) := rfl

/-- Dual optimality for a doubly-bordered block-angular LP (maximization). -/
def IsBlockAngularDualOptimal : Prop :=
  IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y ∧
    ∀ y₀' y', IsBlockAngularDualFeasible A B D D₀ c₀ c y₀' y' →
      blockAngularDualObj b₀ b y₀' y' ≤ blockAngularDualObj b₀ b y₀ y

theorem isBlockAngularDualOptimal_def :
    IsBlockAngularDualOptimal A B D D₀ b₀ b c₀ c y₀ y =
      (IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y ∧
        ∀ y₀' y', IsBlockAngularDualFeasible A B D D₀ c₀ c y₀' y' →
          blockAngularDualObj b₀ b y₀' y' ≤ blockAngularDualObj b₀ b y₀ y) := rfl

end

section
variable [LE R] {A : ∀ k, Matrix (m k) (n k) R} {B : ∀ k, Matrix (m k) n₀ R}
  {D : ∀ k, Matrix m₀ (n k) R} {D₀ : Matrix m₀ n₀ R} {b₀ : m₀ → R} {b : ∀ k, m k → R}
  {c₀ : n₀ → R} {c : ∀ k, n k → R} {y₀ y₀' : m₀ → R} {y y' : ∀ k, m k → R}

@[simp, grind =] theorem isBlockAngularDualFeasible_iff :
    IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y ↔
      (∀ j, (D₀ᵀ *ᵥ y₀) j + ∑ k, ((B k)ᵀ *ᵥ y k) j ≤ c₀ j) ∧
        (∀ k j, ((D k)ᵀ *ᵥ y₀) j + ((A k)ᵀ *ᵥ y k) j ≤ c k j) := by
  simp [isBlockAngularDualFeasible_def]

theorem IsBlockAngularDualFeasible.linking_le
    (h : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) (j : n₀) :
    (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k) j ≤ c₀ j := h.1 j

theorem IsBlockAngularDualFeasible.block_le
    (h : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) (k : κ) (j : n k) :
    ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k) j ≤ c k j := h.2 k j

/-- When `B = 0` and `D = 0`, block-angular dual feasibility decouples by block. -/
theorem isBlockAngularDualFeasible_zero_linking_iff :
    IsBlockAngularDualFeasible A (0 : ∀ k, Matrix (m k) n₀ R) (0 : ∀ k, Matrix m₀ (n k) R)
      D₀ c₀ c y₀ y ↔
      (∀ j, (D₀ᵀ *ᵥ y₀) j ≤ c₀ j) ∧ ∀ k j, ((A k)ᵀ *ᵥ y k) j ≤ c k j := by simp

theorem isBlockAngularDualOptimal_iff :
    IsBlockAngularDualOptimal A B D D₀ b₀ b c₀ c y₀ y ↔
      IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y ∧
        ∀ y₀' y', IsBlockAngularDualFeasible A B D D₀ c₀ c y₀' y' →
          blockAngularDualObj b₀ b y₀' y' ≤ blockAngularDualObj b₀ b y₀ y := Iff.rfl

theorem IsBlockAngularDualOptimal.feasible
    (h : IsBlockAngularDualOptimal A B D D₀ b₀ b c₀ c y₀ y) :
    IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y := h.1

theorem IsBlockAngularDualOptimal.ge_of_feasible
    (h : IsBlockAngularDualOptimal A B D D₀ b₀ b c₀ c y₀ y)
    (hy' : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀' y') :
    blockAngularDualObj b₀ b y₀' y' ≤ blockAngularDualObj b₀ b y₀ y := h.2 y₀' y' hy'

end
end BlockAngularDualDefs

section BlockAngularDualSlacks
variable {κ m₀ n₀ R : Type*} {m n : κ → Type*} [Fintype m₀] [∀ k, Fintype (m k)] [Ring R]

section
variable (A : ∀ k, Matrix (m k) (n k) R) (B : ∀ k, Matrix (m k) n₀ R)
  (D : ∀ k, Matrix m₀ (n k) R) (D₀ : Matrix m₀ n₀ R)
  (c₀ : n₀ → R) (c : ∀ k, n k → R) (y₀ : m₀ → R) (y : ∀ k, m k → R)

/-- Dual slack vector `c₀ - (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k)` for linking variables. -/
def blockAngularLinkingDualSlack [Fintype κ] : n₀ → R :=
  c₀ - (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k)

theorem blockAngularLinkingDualSlack_def [Fintype κ] :
    blockAngularLinkingDualSlack B D₀ c₀ y₀ y = c₀ - (D₀ᵀ *ᵥ y₀ + ∑ k, (B k)ᵀ *ᵥ y k) := rfl

@[simp, grind =] theorem blockAngularLinkingDualSlack_apply [Fintype κ] (j : n₀) :
    blockAngularLinkingDualSlack B D₀ c₀ y₀ y j =
      c₀ j - ((D₀ᵀ *ᵥ y₀) j + ∑ k, ((B k)ᵀ *ᵥ y k) j) := by
  simp [blockAngularLinkingDualSlack_def]

/-- Dual slack vector `c k - ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k)` for local variables in block `k`. -/
def blockAngularBlockDualSlack (k : κ) : n k → R := c k - ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k)

theorem blockAngularBlockDualSlack_def (k : κ) :
    blockAngularBlockDualSlack A D c y₀ y k = c k - ((D k)ᵀ *ᵥ y₀ + (A k)ᵀ *ᵥ y k) := rfl

@[simp, grind =] theorem blockAngularBlockDualSlack_apply (k : κ) (j : n k) :
    blockAngularBlockDualSlack A D c y₀ y k j =
      c k j - (((D k)ᵀ *ᵥ y₀) j + ((A k)ᵀ *ᵥ y k) j) := by
  simp [blockAngularBlockDualSlack_def]

end

section
variable [Fintype κ] [PartialOrder R] [IsOrderedAddMonoid R]
  {A : ∀ k, Matrix (m k) (n k) R} {B : ∀ k, Matrix (m k) n₀ R}
  {D : ∀ k, Matrix m₀ (n k) R} {D₀ : Matrix m₀ n₀ R}
  {c₀ : n₀ → R} {c : ∀ k, n k → R} {y₀ : m₀ → R} {y : ∀ k, m k → R}

theorem IsBlockAngularDualFeasible.linkingDualSlack_nonneg
    (h : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) (j : n₀) :
    0 ≤ blockAngularLinkingDualSlack B D₀ c₀ y₀ y j := sub_nonneg.mpr (h.linking_le j)

theorem IsBlockAngularDualFeasible.blockDualSlack_nonneg
    (h : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) (k : κ) (j : n k) :
    0 ≤ blockAngularBlockDualSlack A D c y₀ y k j := sub_nonneg.mpr (h.block_le k j)

end
end BlockAngularDualSlacks

section BlockAngularDuality
variable {κ m₀ n₀ R : Type*} {m n : κ → Type*} [Fintype κ] [Fintype m₀] [Fintype n₀]
  [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
variable {A : ∀ k, Matrix (m k) (n k) R} {B : ∀ k, Matrix (m k) n₀ R}
  {D : ∀ k, Matrix m₀ (n k) R} {D₀ : Matrix m₀ n₀ R} {b₀ : m₀ → R} {b : ∀ k, m k → R}
  {c₀ : n₀ → R} {c : ∀ k, n k → R} {x₀ : n₀ → R} {x : ∀ k, n k → R}
  {y₀ : m₀ → R} {y : ∀ k, m k → R}

private lemma mulVec_dotProduct_eq_transpose {p q S : Type*} [Fintype p] [Fintype q]
    [CommSemiring S] (M : Matrix p q S) (u : q → S) (v : p → S) :
    (M *ᵥ u) ⬝ᵥ v = (Mᵀ *ᵥ v) ⬝ᵥ u := by
  calc (M *ᵥ u) ⬝ᵥ v = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
    _ = (v ᵥ* M) ⬝ᵥ u := Matrix.dotProduct_mulVec v M u
    _ = (Mᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]

/-- Duality gap identity for a primal-feasible point `(x₀, x)` and any dual pair `(y₀, y)`. -/
theorem blockAngularPrimalObj_sub_dualObj_eq [CommRing R] [PartialOrder R]
    (hx : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x) :
    blockAngularPrimalObj c₀ c x₀ x - blockAngularDualObj b₀ b y₀ y =
      blockAngularLinkingDualSlack B D₀ c₀ y₀ y ⬝ᵥ x₀ +
        ∑ k, blockAngularBlockDualSlack A D c y₀ y k ⬝ᵥ x k := by
  have hb₀ : b₀ ⬝ᵥ y₀ = (D₀ᵀ *ᵥ y₀) ⬝ᵥ x₀ + ∑ k, ((D k)ᵀ *ᵥ y₀) ⬝ᵥ x k := by
    rw [← hx.linking_eq, add_dotProduct, sum_dotProduct, mulVec_dotProduct_eq_transpose]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mulVec_dotProduct_eq_transpose (D k) (x k) y₀
  have hb :
      ∑ k, b k ⬝ᵥ y k = (∑ k, (B k)ᵀ *ᵥ y k) ⬝ᵥ x₀ + ∑ k, ((A k)ᵀ *ᵥ y k) ⬝ᵥ x k := by
    rw [sum_dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hx.block_eq k, add_dotProduct, mulVec_dotProduct_eq_transpose (B k),
      mulVec_dotProduct_eq_transpose (A k)]
  rw [blockAngularPrimalObj_def, blockAngularDualObj_def, hb₀, hb,
    blockAngularLinkingDualSlack_def, sub_dotProduct, add_dotProduct]
  have hblocks :
      ∑ k, blockAngularBlockDualSlack A D c y₀ y k ⬝ᵥ x k =
        (∑ k, c k ⬝ᵥ x k) -
          ((∑ k, ((D k)ᵀ *ᵥ y₀) ⬝ᵥ x k) + ∑ k, ((A k)ᵀ *ᵥ y k) ⬝ᵥ x k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [blockAngularBlockDualSlack_def, sub_dotProduct, add_dotProduct]
  rw [hblocks]; abel

/-- Weak duality for doubly-bordered block-angular LPs over any ordered commutative ring. -/
theorem blockAngular_weak_duality [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (hx : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x)
    (hy : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) :
    blockAngularDualObj b₀ b y₀ y ≤ blockAngularPrimalObj c₀ c x₀ x := by
  rw [← sub_nonneg, blockAngularPrimalObj_sub_dualObj_eq hx]
  refine add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.linkingDualSlack_nonneg j) (hx.nonneg_linking j))
    (Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.blockDualSlack_nonneg k j) (hx.nonneg_block k j))

section StrictOrdered
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Complementary slackness characterization of zero duality gap for block-angular LPs. -/
theorem blockAngular_complementary_slackness_iff
    (hx : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x)
    (hy : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y) :
    blockAngularPrimalObj c₀ c x₀ x = blockAngularDualObj b₀ b y₀ y ↔
      (∀ j, blockAngularLinkingDualSlack B D₀ c₀ y₀ y j * x₀ j = 0) ∧
        (∀ k j, blockAngularBlockDualSlack A D c y₀ y k j * x k j = 0) := by
  have h0_nn : 0 ≤ blockAngularLinkingDualSlack B D₀ c₀ y₀ y ⬝ᵥ x₀ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.linkingDualSlack_nonneg j) (hx.nonneg_linking j)
  have hk_nn : ∀ k ∈ (Finset.univ : Finset κ),
      0 ≤ blockAngularBlockDualSlack A D c y₀ y k ⬝ᵥ x k := fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy.blockDualSlack_nonneg k j) (hx.nonneg_block k j)
  rw [← sub_eq_zero, blockAngularPrimalObj_sub_dualObj_eq hx,
    add_eq_zero_iff_of_nonneg h0_nn (Finset.sum_nonneg hk_nn)]
  constructor
  · rintro ⟨h0, hsum⟩
    refine ⟨fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (hy.linkingDualSlack_nonneg j') (hx.nonneg_linking j')).mp h0 j
        (Finset.mem_univ j), fun k j ↦ ?_⟩
    have hk0 : blockAngularBlockDualSlack A D c y₀ y k ⬝ᵥ x k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hk_nn).mp hsum k (Finset.mem_univ k)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hy.blockDualSlack_nonneg k j') (hx.nonneg_block k j')).mp hk0 j
      (Finset.mem_univ j)
  · rintro ⟨h0, hk⟩
    exact ⟨Finset.sum_eq_zero fun j _ ↦ h0 j,
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ hk k j⟩

/-- Complementary slackness certifies primal optimality for a block-angular LP. -/
theorem isBlockAngularPrimalOptimal_of_complementary_slackness
    (hx : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x)
    (hy : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y)
    (hcs₀ : ∀ j, blockAngularLinkingDualSlack B D₀ c₀ y₀ y j * x₀ j = 0)
    (hcs : ∀ k j, blockAngularBlockDualSlack A D c y₀ y k j * x k j = 0) :
    IsBlockAngularPrimalOptimal A B D D₀ b₀ b c₀ c x₀ x := by
  refine ⟨hx, fun x₀' x' hx' ↦ ?_⟩
  rw [(blockAngular_complementary_slackness_iff hx hy).mpr ⟨hcs₀, hcs⟩]
  exact blockAngular_weak_duality hx' hy

/-- Complementary slackness certifies dual optimality for a block-angular LP. -/
theorem isBlockAngularDualOptimal_of_complementary_slackness
    (hx : IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x)
    (hy : IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y)
    (hcs₀ : ∀ j, blockAngularLinkingDualSlack B D₀ c₀ y₀ y j * x₀ j = 0)
    (hcs : ∀ k j, blockAngularBlockDualSlack A D c y₀ y k j * x k j = 0) :
    IsBlockAngularDualOptimal A B D D₀ b₀ b c₀ c y₀ y := by
  refine ⟨hy, fun y₀' y' hy' ↦ ?_⟩
  rw [← (blockAngular_complementary_slackness_iff hx hy).mpr ⟨hcs₀, hcs⟩]
  exact blockAngular_weak_duality hx hy'

end StrictOrdered
end BlockAngularDuality

/-- Non-vacuity witness on `Fin 2` for `IsBlockAngularPrimalFeasible`. -/
theorem exists_isBlockAngularPrimalFeasible_fin_two (R : Type*) [Semiring R] [Preorder R] :
    ∃ (A B D : Fin 2 → Matrix (Fin 2) (Fin 2) R) (D₀ : Matrix (Fin 2) (Fin 2) R)
      (b₀ : Fin 2 → R) (b : Fin 2 → Fin 2 → R) (x₀ : Fin 2 → R) (x : Fin 2 → Fin 2 → R),
      IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x :=
  ⟨fun _ ↦ 1, 0, 0, 1, 0, 0, 0, 0, by simp⟩

/-- Non-tautology witness on `Fin 2` for `IsBlockAngularPrimalFeasible`. -/
theorem exists_not_isBlockAngularPrimalFeasible_fin_two (R : Type*) [Semiring R] [Preorder R]
    [Nontrivial R] :
    ∃ (A B D : Fin 2 → Matrix (Fin 2) (Fin 2) R) (D₀ : Matrix (Fin 2) (Fin 2) R)
      (b₀ : Fin 2 → R) (b : Fin 2 → Fin 2 → R) (x₀ : Fin 2 → R) (x : Fin 2 → Fin 2 → R),
      ¬ IsBlockAngularPrimalFeasible A B D D₀ b₀ b x₀ x := by
  refine ⟨0, 0, 0, 0, fun _ ↦ 1, 0, 0, 0, fun h ↦ ?_⟩
  have h01 := congr_fun h.linking_eq 0; simp at h01

/-- Non-vacuity witness on `Fin 2` for `IsBlockAngularDualFeasible`. -/
theorem exists_isBlockAngularDualFeasible_fin_two (R : Type*) [Semiring R] [Preorder R] :
    ∃ (A B D : Fin 2 → Matrix (Fin 2) (Fin 2) R) (D₀ : Matrix (Fin 2) (Fin 2) R)
      (c₀ : Fin 2 → R) (c : Fin 2 → Fin 2 → R) (y₀ : Fin 2 → R) (y : Fin 2 → Fin 2 → R),
      IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, by simp⟩

/-- Non-tautology witness on `Fin 2` for `IsBlockAngularDualFeasible`. -/
theorem exists_not_isBlockAngularDualFeasible_fin_two (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Nontrivial R] :
    ∃ (A B D : Fin 2 → Matrix (Fin 2) (Fin 2) R) (D₀ : Matrix (Fin 2) (Fin 2) R)
      (c₀ : Fin 2 → R) (c : Fin 2 → Fin 2 → R) (y₀ : Fin 2 → R) (y : Fin 2 → Fin 2 → R),
      ¬ IsBlockAngularDualFeasible A B D D₀ c₀ c y₀ y := by
  refine ⟨0, 0, 0, 1, 0, 0, fun _ ↦ 1, 0, fun h ↦ ?_⟩
  have hle : (1 : R) ≤ 0 := by simpa using h.linking_le 0
  exact one_ne_zero (le_antisymm hle zero_le_one)

/-- A two-stage stochastic linear program with scenario index `κ`, first-stage constraints
`A₀ x₀ = b₀` (`x₀ ≥ 0`), and scenario recourse constraints `T k x₀ + W k x k = b k` (`x k ≥ 0`)
weighted by scenario probabilities `prob k`. -/
@[ext]
structure TwoStageStochasticLP (κ m₀ n₀ : Type*) (m n : κ → Type*) (R : Type*) where
  /-- First-stage cost vector. -/
  c₀ : n₀ → R
  /-- First-stage right-hand side vector. -/
  b₀ : m₀ → R
  /-- First-stage constraint matrix. -/
  A₀ : Matrix m₀ n₀ R
  /-- Scenario probability weights. -/
  prob : κ → R
  /-- Second-stage recourse cost vectors. -/
  c : ∀ k, n k → R
  /-- Second-stage right-hand side vectors. -/
  b : ∀ k, m k → R
  /-- Technology matrices linking first-stage decisions into each scenario. -/
  T : ∀ k, Matrix (m k) n₀ R
  /-- Recourse matrices acting on second-stage variables in each scenario. -/
  W : ∀ k, Matrix (m k) (n k) R

namespace TwoStageStochasticLP
variable {κ m₀ n₀ R : Type*} {m n : κ → Type*} [Fintype n₀] [∀ k, Fintype (n k)] [Semiring R]

/-- Expected objective `c₀ ⬝ᵥ x₀ + ∑ k, prob k * (c k ⬝ᵥ x k)` of a two-stage stochastic LP. -/
def expectedObj [Fintype κ] (P : TwoStageStochasticLP κ m₀ n₀ m n R)
    (x₀ : n₀ → R) (x : ∀ k, n k → R) : R :=
  P.c₀ ⬝ᵥ x₀ + ∑ k, P.prob k * (P.c k ⬝ᵥ x k)

theorem expectedObj_def [Fintype κ] (P : TwoStageStochasticLP κ m₀ n₀ m n R)
    (x₀ : n₀ → R) (x : ∀ k, n k → R) :
    P.expectedObj x₀ x = P.c₀ ⬝ᵥ x₀ + ∑ k, P.prob k * (P.c k ⬝ᵥ x k) := rfl

/-- The expected objective matches `blockAngularPrimalObj` with scaled recourse costs. -/
theorem expectedObj_eq_blockAngularPrimalObj [Fintype κ] (P : TwoStageStochasticLP κ m₀ n₀ m n R)
    (x₀ : n₀ → R) (x : ∀ k, n k → R) :
    P.expectedObj x₀ x = blockAngularPrimalObj P.c₀ (fun k ↦ P.prob k • P.c k) x₀ x := by
  simp [expectedObj_def, blockAngularPrimalObj_def, smul_dotProduct, smul_eq_mul]

/-- Primal feasibility of `(x₀, x)` for a two-stage stochastic linear program. -/
def IsPrimalFeasible [LE R] (P : TwoStageStochasticLP κ m₀ n₀ m n R)
    (x₀ : n₀ → R) (x : ∀ k, n k → R) : Prop :=
  P.A₀ *ᵥ x₀ = P.b₀ ∧ (∀ k, P.T k *ᵥ x₀ + P.W k *ᵥ x k = P.b k) ∧
    (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j)

theorem isPrimalFeasible_def [LE R] (P : TwoStageStochasticLP κ m₀ n₀ m n R)
    (x₀ : n₀ → R) (x : ∀ k, n k → R) :
    P.IsPrimalFeasible x₀ x =
      (P.A₀ *ᵥ x₀ = P.b₀ ∧ (∀ k, P.T k *ᵥ x₀ + P.W k *ᵥ x k = P.b k) ∧
        (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j)) := rfl

@[simp, grind =] theorem isPrimalFeasible_iff [LE R] {P : TwoStageStochasticLP κ m₀ n₀ m n R}
    {x₀ : n₀ → R} {x : ∀ k, n k → R} :
    P.IsPrimalFeasible x₀ x ↔
      P.A₀ *ᵥ x₀ = P.b₀ ∧ (∀ k, P.T k *ᵥ x₀ + P.W k *ᵥ x k = P.b k) ∧
        (∀ j, 0 ≤ x₀ j) ∧ (∀ k j, 0 ≤ x k j) := Iff.rfl

/-- Extensive-form equivalence between two-stage and block-angular primal feasibility. -/
theorem isPrimalFeasible_iff_blockAngular [Fintype κ] [LE R]
    (P : TwoStageStochasticLP κ m₀ n₀ m n R) (x₀ : n₀ → R) (x : ∀ k, n k → R) :
    P.IsPrimalFeasible x₀ x ↔
      IsBlockAngularPrimalFeasible P.W P.T (0 : ∀ k, Matrix m₀ (n k) R) P.A₀ P.b₀ P.b x₀ x := by
  simp

end TwoStageStochasticLP

/-- Total number of variables `|n₀| + ∑ k, |n k|` in the extensive form of a two-stage LP. -/
def twoStageExtVars (κ n₀ : Type*) (n : κ → Type*)
    [Fintype κ] [Fintype n₀] [∀ k, Fintype (n k)] : ℕ :=
  Fintype.card n₀ + ∑ k, Fintype.card (n k)

theorem twoStageExtVars_def (κ n₀ : Type*) (n : κ → Type*)
    [Fintype κ] [Fintype n₀] [∀ k, Fintype (n k)] :
    twoStageExtVars κ n₀ n = Fintype.card n₀ + ∑ k, Fintype.card (n k) := rfl

/-- For uniform second-stage spaces `n₁`, `twoStageExtVars` equals `|n₀| + |κ| * |n₁|`. -/
@[simp] theorem twoStageExtVars_const (κ n₀ n₁ : Type*) [Fintype κ] [Fintype n₀] [Fintype n₁] :
    twoStageExtVars κ n₀ (fun _ ↦ n₁) = Fintype.card n₀ + Fintype.card κ * Fintype.card n₁ := by
  simp [twoStageExtVars_def]

/-- Total number of constraints `|m₀| + ∑ k, |m k|` in the extensive form of a two-stage LP. -/
def twoStageExtConstraints (κ m₀ : Type*) (m : κ → Type*)
    [Fintype κ] [Fintype m₀] [∀ k, Fintype (m k)] : ℕ :=
  Fintype.card m₀ + ∑ k, Fintype.card (m k)

theorem twoStageExtConstraints_def (κ m₀ : Type*) (m : κ → Type*)
    [Fintype κ] [Fintype m₀] [∀ k, Fintype (m k)] :
    twoStageExtConstraints κ m₀ m = Fintype.card m₀ + ∑ k, Fintype.card (m k) := rfl

/-- For uniform second-stage spaces `m₁`, `twoStageExtConstraints` equals `|m₀| + |κ| * |m₁|`. -/
@[simp] theorem twoStageExtConstraints_const (κ m₀ m₁ : Type*) [Fintype κ] [Fintype m₀]
    [Fintype m₁] :
    twoStageExtConstraints κ m₀ (fun _ ↦ m₁) =
      Fintype.card m₀ + Fintype.card κ * Fintype.card m₁ := by
  simp [twoStageExtConstraints_def]

/-! ### 3. Matrix-support block partitioning and linking variables/constraints -/

section MatrixBlockPartition
variable {m n κ R : Type*} [Zero R]

/-- Row blocks touched by nonzero entries of column `j` of `A` under `rowPart : m → κ`. -/
def colBlockSpan (A : Matrix m n R) (rowPart : m → κ) (j : n) : Set κ :=
  rowPart '' {i | (i, j) ∈ A.sparsityPattern}

theorem colBlockSpan_def (A : Matrix m n R) (rowPart : m → κ) (j : n) :
    colBlockSpan A rowPart j = rowPart '' {i | (i, j) ∈ A.sparsityPattern} := rfl

@[simp, grind =] theorem mem_colBlockSpan_iff {A : Matrix m n R} {rowPart : m → κ}
    {j : n} {k : κ} : k ∈ colBlockSpan A rowPart j ↔ ∃ i, A i j ≠ 0 ∧ rowPart i = k := by
  simp [colBlockSpan_def]

/-- Column blocks touched by nonzero entries of row `i` of `A` under `colPart : n → κ`. -/
def rowBlockSpan (A : Matrix m n R) (colPart : n → κ) (i : m) : Set κ :=
  colPart '' {j | (i, j) ∈ A.sparsityPattern}

theorem rowBlockSpan_def (A : Matrix m n R) (colPart : n → κ) (i : m) :
    rowBlockSpan A colPart i = colPart '' {j | (i, j) ∈ A.sparsityPattern} := rfl

@[simp, grind =] theorem mem_rowBlockSpan_iff {A : Matrix m n R} {colPart : n → κ}
    {i : m} {k : κ} : k ∈ rowBlockSpan A colPart i ↔ ∃ j, A i j ≠ 0 ∧ colPart j = k := by
  simp [rowBlockSpan_def]

@[simp, grind =] theorem colBlockSpan_zero (rowPart : m → κ) (j : n) :
    colBlockSpan (0 : Matrix m n R) rowPart j = ∅ := by ext k; simp

@[simp, grind =] theorem rowBlockSpan_zero (colPart : n → κ) (i : m) :
    rowBlockSpan (0 : Matrix m n R) colPart i = ∅ := by ext k; simp

@[simp, grind =] theorem rowBlockSpan_transpose (A : Matrix m n R) (rowPart : m → κ) (j : n) :
    rowBlockSpan Aᵀ rowPart j = colBlockSpan A rowPart j := by ext k; simp

@[simp, grind =] theorem colBlockSpan_transpose (A : Matrix m n R) (colPart : n → κ) (i : m) :
    colBlockSpan Aᵀ colPart i = rowBlockSpan A colPart i := by ext k; simp

/-- Column `j` is a linking column under `rowPart` if it touches at least two distinct blocks. -/
def IsLinkingCol (A : Matrix m n R) (rowPart : m → κ) (j : n) : Prop :=
  ∃ k₁ k₂, k₁ ∈ colBlockSpan A rowPart j ∧ k₂ ∈ colBlockSpan A rowPart j ∧ k₁ ≠ k₂

theorem isLinkingCol_def (A : Matrix m n R) (rowPart : m → κ) (j : n) :
    IsLinkingCol A rowPart j =
      (∃ k₁ k₂, k₁ ∈ colBlockSpan A rowPart j ∧ k₂ ∈ colBlockSpan A rowPart j ∧ k₁ ≠ k₂) := rfl

/-- Column `j` is local to block `k` under `rowPart` if all its nonzeros lie in block `k`. -/
def IsLocalBlockCol (A : Matrix m n R) (rowPart : m → κ) (j : n) (k : κ) : Prop :=
  colBlockSpan A rowPart j ⊆ {k}

theorem isLocalBlockCol_def (A : Matrix m n R) (rowPart : m → κ) (j : n) (k : κ) :
    IsLocalBlockCol A rowPart j k = (colBlockSpan A rowPart j ⊆ {k}) := rfl

/-- Row `i` is a linking row under `colPart` if it touches at least two distinct blocks. -/
def IsLinkingRow (A : Matrix m n R) (colPart : n → κ) (i : m) : Prop :=
  ∃ k₁ k₂, k₁ ∈ rowBlockSpan A colPart i ∧ k₂ ∈ rowBlockSpan A colPart i ∧ k₁ ≠ k₂

theorem isLinkingRow_def (A : Matrix m n R) (colPart : n → κ) (i : m) :
    IsLinkingRow A colPart i =
      (∃ k₁ k₂, k₁ ∈ rowBlockSpan A colPart i ∧ k₂ ∈ rowBlockSpan A colPart i ∧ k₁ ≠ k₂) := rfl

/-- Row `i` is local to block `k` under `colPart` if all its nonzeros lie in block `k`. -/
def IsLocalBlockRow (A : Matrix m n R) (colPart : n → κ) (i : m) (k : κ) : Prop :=
  rowBlockSpan A colPart i ⊆ {k}

theorem isLocalBlockRow_def (A : Matrix m n R) (colPart : n → κ) (i : m) (k : κ) :
    IsLocalBlockRow A colPart i k = (rowBlockSpan A colPart i ⊆ {k}) := rfl

section
variable {A : Matrix m n R} {rowPart : m → κ} {colPart : n → κ} {i : m} {j : n} {k : κ}

@[simp, grind =] theorem isLinkingCol_iff :
    IsLinkingCol A rowPart j ↔ ∃ i₁ i₂, A i₁ j ≠ 0 ∧ A i₂ j ≠ 0 ∧ rowPart i₁ ≠ rowPart i₂ := by
  rw [isLinkingCol_def]
  exact ⟨fun ⟨_, _, hk₁, hk₂, hne⟩ ↦ by
      rcases mem_colBlockSpan_iff.mp hk₁ with ⟨i₁, hi₁, rfl⟩
      rcases mem_colBlockSpan_iff.mp hk₂ with ⟨i₂, hi₂, rfl⟩
      exact ⟨i₁, i₂, hi₁, hi₂, hne⟩,
    fun ⟨i₁, i₂, hi₁, hi₂, hne⟩ ↦ ⟨rowPart i₁, rowPart i₂,
      mem_colBlockSpan_iff.mpr ⟨i₁, hi₁, rfl⟩, mem_colBlockSpan_iff.mpr ⟨i₂, hi₂, rfl⟩, hne⟩⟩

@[simp, grind =] theorem isLocalBlockCol_iff :
    IsLocalBlockCol A rowPart j k ↔ ∀ i, A i j ≠ 0 → rowPart i = k := by
  rw [isLocalBlockCol_def, Set.subset_singleton_iff]
  exact ⟨fun h i hi ↦ h (rowPart i) (mem_colBlockSpan_iff.mpr ⟨i, hi, rfl⟩),
    fun h _ hk' ↦ by rcases mem_colBlockSpan_iff.mp hk' with ⟨i, hi, rfl⟩; exact h i hi⟩

@[simp, grind =] theorem isLinkingRow_iff :
    IsLinkingRow A colPart i ↔ ∃ j₁ j₂, A i j₁ ≠ 0 ∧ A i j₂ ≠ 0 ∧ colPart j₁ ≠ colPart j₂ := by
  rw [isLinkingRow_def]
  exact ⟨fun ⟨_, _, hk₁, hk₂, hne⟩ ↦ by
      rcases mem_rowBlockSpan_iff.mp hk₁ with ⟨j₁, hj₁, rfl⟩
      rcases mem_rowBlockSpan_iff.mp hk₂ with ⟨j₂, hj₂, rfl⟩
      exact ⟨j₁, j₂, hj₁, hj₂, hne⟩,
    fun ⟨j₁, j₂, hj₁, hj₂, hne⟩ ↦ ⟨colPart j₁, colPart j₂,
      mem_rowBlockSpan_iff.mpr ⟨j₁, hj₁, rfl⟩, mem_rowBlockSpan_iff.mpr ⟨j₂, hj₂, rfl⟩, hne⟩⟩

@[simp, grind =] theorem isLocalBlockRow_iff :
    IsLocalBlockRow A colPart i k ↔ ∀ j, A i j ≠ 0 → colPart j = k := by
  rw [isLocalBlockRow_def, Set.subset_singleton_iff]
  exact ⟨fun h j hj ↦ h (colPart j) (mem_rowBlockSpan_iff.mpr ⟨j, hj, rfl⟩),
    fun h _ hk' ↦ by rcases mem_rowBlockSpan_iff.mp hk' with ⟨j, hj, rfl⟩; exact h j hj⟩

/-- Any column local to a single block is not a linking column. -/
theorem not_isLinkingCol_of_isLocalBlockCol (h : IsLocalBlockCol A rowPart j k) :
    ¬ IsLinkingCol A rowPart j := by
  rw [isLocalBlockCol_iff] at h
  rintro ⟨_, _, hk₁, hk₂, hne⟩
  rcases mem_colBlockSpan_iff.mp hk₁ with ⟨i₁, hi₁, rfl⟩
  rcases mem_colBlockSpan_iff.mp hk₂ with ⟨i₂, hi₂, rfl⟩
  exact hne ((h i₁ hi₁).trans (h i₂ hi₂).symm)

/-- Any row local to a single block is not a linking row. -/
theorem not_isLinkingRow_of_isLocalBlockRow (h : IsLocalBlockRow A colPart i k) :
    ¬ IsLinkingRow A colPart i := by
  have h' : IsLocalBlockCol Aᵀ colPart i k := by simpa using h
  simpa using not_isLinkingCol_of_isLocalBlockCol h'

/-- Over a nonempty block index `κ`, a column is non-linking iff it is local to some block `k`. -/
theorem not_isLinkingCol_iff_exists_local [Nonempty κ] :
    ¬ IsLinkingCol A rowPart j ↔ ∃ k, IsLocalBlockCol A rowPart j k := by
  constructor
  · intro h
    by_cases hne : (colBlockSpan A rowPart j).Nonempty
    · rcases hne with ⟨k, hk⟩
      exact ⟨k, fun k' hk' ↦ by_contra fun hne' ↦ h ⟨k', k, hk', hk, hne'⟩⟩
    · obtain ⟨k⟩ := ‹Nonempty κ›
      exact ⟨k, fun k' hk' ↦ False.elim (hne ⟨k', hk'⟩)⟩
  · rintro ⟨k, hk⟩; exact not_isLinkingCol_of_isLocalBlockCol hk

/-- Over a nonempty block index `κ`, a row is non-linking iff it is local to some block `k`. -/
theorem not_isLinkingRow_iff_exists_local [Nonempty κ] :
    ¬ IsLinkingRow A colPart i ↔ ∃ k, IsLocalBlockRow A colPart i k := by
  have h := not_isLinkingCol_iff_exists_local (A := Aᵀ) (rowPart := colPart) (j := i)
  simpa using h

end
end MatrixBlockPartition

/-- Non-vacuity witness on `Fin 2` for `IsLinkingCol`. -/
theorem exists_isLinkingCol_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (rowPart : Fin 2 → Fin 2) (j : Fin 2),
      IsLinkingCol A rowPart j :=
  ⟨Matrix.of fun _ _ ↦ (1 : R), id, 0,
    isLinkingCol_iff.mpr ⟨0, 1, one_ne_zero, one_ne_zero, Fin.zero_ne_one⟩⟩

/-- Non-tautology witness on `Fin 2` for `IsLinkingCol`. -/
theorem exists_not_isLinkingCol_fin_two (R : Type*) [Zero R] [One R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (rowPart : Fin 2 → Fin 2) (j : Fin 2),
      ¬ IsLinkingCol A rowPart j :=
  ⟨1, id, 0, not_isLinkingCol_of_isLocalBlockCol (k := 0) <|
    isLocalBlockCol_iff.mpr fun i hi ↦ by_contra fun hne ↦ hi (Matrix.one_apply_ne (i := i) hne)⟩

/-- Non-vacuity witness on `Fin 2` for `IsLocalBlockCol`. -/
theorem exists_isLocalBlockCol_fin_two (R : Type*) [Zero R] [One R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (rowPart : Fin 2 → Fin 2) (j k : Fin 2),
      IsLocalBlockCol A rowPart j k :=
  ⟨1, id, 0, 0,
    isLocalBlockCol_iff.mpr fun i hi ↦ by_contra fun hne ↦ hi (Matrix.one_apply_ne (i := i) hne)⟩

/-- Non-tautology witness on `Fin 2` for `IsLocalBlockCol`. -/
theorem exists_not_isLocalBlockCol_fin_two (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (rowPart : Fin 2 → Fin 2) (j k : Fin 2),
      ¬ IsLocalBlockCol A rowPart j k :=
  ⟨1, id, 0, 1, fun h ↦ Fin.zero_ne_one (isLocalBlockCol_iff.mp h 0 (by simp))⟩

end LinearProgramming

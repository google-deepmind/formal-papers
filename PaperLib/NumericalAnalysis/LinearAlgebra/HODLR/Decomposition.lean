module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HODLR.ClusterTree
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# HODLR Matrix Decomposition and Algebraic Rank Characterization

Reusable foundations for Hierarchically Off-Diagonal Low-Rank (HODLR) matrices relative to a
binary cluster tree `Matrix.ClusterTree N L`:

1. **Off-diagonal rank and HODLR predicate (`ClusterTree.maxOffDiagRank`,
   `ClusterTree.IsHODLRMatrix`)**: exact maximum algebraic rank across all `2 ^ (L + 1) - 2`
   sibling off-diagonal blocks `T.offDiagBlock A hℓ α (siblingNode α)` over a field `K`.
2. **Factorized HODLR representation (`Matrix.HODLRFactors`)**: leaf diagonal blocks `leafDiag α`,
   left low-rank bases `leftBasis ℓ α`, and right low-rank bases `rightBasis ℓ α`, with
   uniform-rank constructor `HODLRFactors.ofUniform`, off-diagonal representation predicate
   `HODLRFactors.RepresentsOffDiag`, recursive assembly `HODLRFactors.toMatrix`, block-recovery
   theorems, uniqueness (`eq_toMatrix_of_representsOffDiag`), and the rank-bound existence and
   characterization theorems `Matrix.exists_hodlrFactors_of_isHODLRMatrix` and
   `Matrix.HODLRFactors.isHODLRMatrix_toMatrix_uniform`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Matrix.ClusterTree.maxOffDiagRank`, `Matrix.ClusterTree.IsHODLRMatrix`,
  `Matrix.ClusterTree.isHODLRMatrix_iff_maxOffDiagRank_le`.
- `Matrix.HODLRFactors`, `Matrix.HODLRFactors.ofUniform`, `Matrix.HODLRFactors.RepresentsOffDiag`,
  `Matrix.HODLRFactors.siblingOffDiagFactor`, `Matrix.HODLRFactors.toMatrixNode`,
  `Matrix.HODLRFactors.toMatrix`, `Matrix.HODLRFactors.nodeSubmatrix_toMatrix`,
  `Matrix.HODLRFactors.leafBlock_toMatrix`, `Matrix.HODLRFactors.offDiagBlock_toMatrix`,
  `Matrix.HODLRFactors.representsOffDiag_toMatrix`,
  `Matrix.HODLRFactors.eq_toMatrix_of_representsOffDiag`,
  `Matrix.exists_hodlrFactors_of_isHODLRMatrix`,
  `Matrix.HODLRFactors.isHODLRMatrix_toMatrix_uniform`.

## References

* Chao Chen, Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with Hierarchically
  Off-Diagonal Low-Rank Approximations*, arXiv:2208.06290 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Off-diagonal rank and HODLR predicate -/

namespace ClusterTree

section RankPredicate

variable {N L : ℕ} (T : ClusterTree N L)

/-- Maximum algebraic rank across all `2 ^ (L + 1) - 2` sibling off-diagonal blocks of `A`
relative to `T` (or `0` when `L = 0`). -/
noncomputable def maxOffDiagRank {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K) : ℕ :=
  Finset.univ.sup fun p : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1)) ↦
    (T.offDiagBlock A p.1.isLt p.2 (siblingNode p.2)).rank

theorem maxOffDiagRank_def {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K) :
    T.maxOffDiagRank A =
      Finset.univ.sup (fun p : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1)) ↦
        (T.offDiagBlock A p.1.isLt p.2 (siblingNode p.2)).rank) := by rfl

/-- Every sibling off-diagonal block has rank bounded by `T.maxOffDiagRank A`. -/
theorem rank_offDiagBlock_le_maxOffDiagRank {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K)
    {ℓ : ℕ} (hℓ : ℓ < L) (α : Fin (2 ^ (ℓ + 1))) :
    (T.offDiagBlock A hℓ α (siblingNode α)).rank ≤ T.maxOffDiagRank A := by
  exact Finset.le_sup (f := fun p : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1)) ↦
    (T.offDiagBlock A p.1.isLt p.2 (siblingNode p.2)).rank) (Finset.mem_univ ⟨⟨ℓ, hℓ⟩, α⟩)

/-- A matrix `A` is a HODLR matrix of rank at most `r` relative to `T` if every sibling
off-diagonal block `A(I_α, I_{sibling α})` has rank at most `r`. -/
def IsHODLRMatrix {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K) (r : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ < L) (α : Fin (2 ^ (ℓ + 1))),
    (T.offDiagBlock A hℓ α (siblingNode α)).rank ≤ r

theorem isHODLRMatrix_def {K : Type*} [Field K] (A : Matrix (Fin N) (Fin N) K) (r : ℕ) :
    T.IsHODLRMatrix A r ↔
      ∀ (ℓ : ℕ) (hℓ : ℓ < L) (α : Fin (2 ^ (ℓ + 1))),
        (T.offDiagBlock A hℓ α (siblingNode α)).rank ≤ r :=
  by rfl

/-- `A` is a HODLR matrix of rank at most `r` if and only if `T.maxOffDiagRank A ≤ r`. -/
@[simp, grind =]
theorem isHODLRMatrix_iff_maxOffDiagRank_le {K : Type*} [Field K]
    (A : Matrix (Fin N) (Fin N) K) (r : ℕ) :
    T.IsHODLRMatrix A r ↔ T.maxOffDiagRank A ≤ r := by
  constructor
  · intro h
    rw [maxOffDiagRank_def]
    exact Finset.sup_le fun p _ ↦ h p.1.val p.1.isLt p.2
  · intro h ℓ hℓ α
    exact le_trans (T.rank_offDiagBlock_le_maxOffDiagRank A hℓ α) h

end RankPredicate

end ClusterTree

/-! ### 2. Factorized HODLR representation and matrix assembly -/

section FactorizedHODLR

/-- Explicit factorized HODLR representation relative to `T : ClusterTree N L` with rank profile
`rk ℓ α`: stores the `2 ^ L` leaf diagonal blocks `leafDiag α`, and for each node `(ℓ, α)` at
level `ℓ + 1`, the left basis `leftBasis ℓ α` on `I_α` and right basis `rightBasis ℓ α` on
`I_{siblingNode α}` factoring `A(I_α, I_{siblingNode α}) = leftBasis ℓ α * (rightBasis ℓ α)ᴴ`. -/
@[ext]
structure HODLRFactors {N L : ℕ} (T : ClusterTree N L)
    (rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ) (R : Type*) where
  /-- Leaf diagonal block `D_α = A(I_α, I_α)` for each leaf `α` at level `L`. -/
  leafDiag : (α : Fin (2 ^ L)) →
    Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R
  /-- Left low-rank basis `U_α` on `I_α` for the off-diagonal block `A(I_α, I_{sibling α})`. -/
  leftBasis : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
    Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin (rk ℓ α)) R
  /-- Right low-rank basis `V_{sibling α}` on `I_{sibling α}` for `A(I_α, I_{sibling α})`. -/
  rightBasis : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
    Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (siblingNode α)) (Fin (rk ℓ α)) R

namespace HODLRFactors

/-- Construct uniform-rank `HODLRFactors` from node-indexed `(U_α, V_α)` matrices, matching
`A(I_α, I_{sibling α}) = U_α * (V_{sibling α})ᴴ`. -/
def ofUniform {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (D : (α : Fin (2 ^ L)) →
      Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R)
    (U V : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) R) :
    HODLRFactors T (fun _ _ ↦ r) R where
  leafDiag := D
  leftBasis := U
  rightBasis ℓ α := V ℓ (siblingNode α)

@[simp, grind =]
theorem ofUniform_leafDiag {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (D : (α : Fin (2 ^ L)) →
      Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R)
    (U V : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) R)
    (α : Fin (2 ^ L)) :
    (ofUniform D U V).leafDiag α = D α := by rfl

@[simp, grind =]
theorem ofUniform_leftBasis {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (D : (α : Fin (2 ^ L)) →
      Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R)
    (U V : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) R)
    (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    (ofUniform D U V).leftBasis ℓ α = U ℓ α := by rfl

@[simp, grind =]
theorem ofUniform_rightBasis {N L r : ℕ} {T : ClusterTree N L} {R : Type*}
    (D : (α : Fin (2 ^ L)) →
      Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R)
    (U V : (ℓ : Fin L) → (α : Fin (2 ^ (ℓ.val + 1))) →
      Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) R)
    (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    (ofUniform D U V).rightBasis ℓ α = V ℓ (siblingNode α) := by rfl

/-- Predicate stating that `F : HODLRFactors T rk R` represents all leaf diagonal blocks and
sibling off-diagonal blocks of `A : Matrix (Fin N) (Fin N) R`. -/
def RepresentsOffDiag {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (A : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ α : Fin (2 ^ L), T.leafBlock A α = F.leafDiag α) ∧
    (∀ (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))),
      T.offDiagBlock A ℓ.isLt α (siblingNode α) = F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ)

theorem representsOffDiag_def {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (A : Matrix (Fin N) (Fin N) R) :
    F.RepresentsOffDiag A ↔
      (∀ α : Fin (2 ^ L), T.leafBlock A α = F.leafDiag α) ∧
        (∀ (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))),
          T.offDiagBlock A ℓ.isLt α (siblingNode α) = F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ) :=
  by rfl

/-- Sibling-aligned off-diagonal block `U_α * (V_{sibling α})ᴴ` cast from `siblingNode` to an
explicit sibling `β`. -/
def siblingOffDiagFactor {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (ℓ : Fin L) (α β : Fin (2 ^ (ℓ.val + 1)))
    (hβ : siblingNode α = β) :
    Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α)
      (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β) R :=
  (F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ).submatrix id
    (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k)) hβ.symm))

@[simp]
theorem siblingOffDiagFactor_apply {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (ℓ : Fin L) (α β : Fin (2 ^ (ℓ.val + 1)))
    (hβ : siblingNode α = β)
    (x : T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α)
    (y : T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ β) :
    F.siblingOffDiagFactor ℓ α β hβ x y =
      (F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ) x
        (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k))
          hβ.symm) y) := by rfl

private def castLeafEquiv {N L : ℕ} (T : ClusterTree N L)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (hL : ℓ = L) (j : Fin (2 ^ ℓ)) :
    T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j ≃
      T.nodes ⟨L, Nat.lt_succ_self L⟩ (Fin.cast (congrArg (fun t ↦ 2 ^ t) hL) j) :=
  Equiv.cast (by subst hL; rfl)

@[simp]
private lemma castLeafEquiv_val {N L : ℕ} (T : ClusterTree N L)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (hL : ℓ = L) (j : Fin (2 ^ ℓ))
    (x : T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j) :
    (castLeafEquiv T hℓ hL j x).val = x.val := by
  subst hL; rfl

private noncomputable def toMatrixNodeAux {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) :
    ∀ (d ℓ : ℕ) (hℓ : ℓ ≤ L), L - ℓ = d → ∀ (j : Fin (2 ^ ℓ)),
      Matrix (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j) (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j) R
  | 0, ℓ, hℓ, hd, j =>
      have hL : ℓ = L := by omega
      let e := castLeafEquiv T hℓ hL j
      (F.leafDiag (Fin.cast (congrArg (fun t ↦ 2 ^ t) hL) j)).submatrix e e
  | d + 1, ℓ, hℓ, hd, j =>
      have hlt : ℓ < L := by omega
      have hℓ1 : ℓ + 1 ≤ L := hlt
      have hd1 : L - (ℓ + 1) = d := by omega
      let A₁ := F.toMatrixNodeAux d (ℓ + 1) hℓ1 hd1 (leftChild j)
      let A₂ := F.toMatrixNodeAux d (ℓ + 1) hℓ1 hd1 (rightChild j)
      let B₁₂ := F.siblingOffDiagFactor ⟨ℓ, hlt⟩ (leftChild j) (rightChild j)
        (siblingNode_leftChild j)
      let B₂₁ := F.siblingOffDiagFactor ⟨ℓ, hlt⟩ (rightChild j) (leftChild j)
        (siblingNode_rightChild j)
      (fromBlocks A₁ B₁₂ B₂₁ A₂).submatrix
        (T.childrenEquiv hlt j).symm (T.childrenEquiv hlt j).symm

/-- Recursive assembly of the node submatrix at level `ℓ ≤ L` and node `j : Fin (2 ^ ℓ)`. -/
noncomputable def toMatrixNode {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (ℓ : ℕ) (hℓ : ℓ ≤ L) (j : Fin (2 ^ ℓ)) :
    Matrix (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j) (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j) R :=
  F.toMatrixNodeAux (L - ℓ) ℓ hℓ rfl j

/-- At leaf level `L`, `toMatrixNode` recovers the leaf diagonal block `F.leafDiag α`. -/
theorem toMatrixNode_eq_leaf {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (α : Fin (2 ^ L)) :
    F.toMatrixNode L le_rfl α = F.leafDiag α := by
  have haux : ∀ (d : ℕ) (hd : L - L = d),
      F.toMatrixNodeAux d L le_rfl hd α = F.leafDiag α := by
    intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    ext x y
    simp only [toMatrixNodeAux, submatrix_apply, Fin.cast_eq_self]
    have hx : castLeafEquiv T le_rfl rfl α x = x := Subtype.ext (castLeafEquiv_val T le_rfl rfl α x)
    have hy : castLeafEquiv T le_rfl rfl α y = y := Subtype.ext (castLeafEquiv_val T le_rfl rfl α y)
    rw [hx, hy]
  exact haux (L - L) rfl

/-- At any internal node `(ℓ, j)` (`ℓ < L`), reindexing `toMatrixNode` along `childrenEquiv`
gives the `2 × 2` block matrix built from its two children and sibling off-diagonal factors. -/
theorem toMatrixNode_eq_children {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)) :
    (F.toMatrixNode ℓ hℓ.le j).submatrix (T.childrenEquiv hℓ j) (T.childrenEquiv hℓ j) =
      fromBlocks
        (F.toMatrixNode (ℓ + 1) hℓ (leftChild j))
        (F.siblingOffDiagFactor ⟨ℓ, hℓ⟩ (leftChild j) (rightChild j) (siblingNode_leftChild j))
        (F.siblingOffDiagFactor ⟨ℓ, hℓ⟩ (rightChild j) (leftChild j)
          (siblingNode_rightChild j))
        (F.toMatrixNode (ℓ + 1) hℓ (rightChild j)) := by
  have haux : ∀ (d : ℕ) (hd : L - ℓ = d),
      (F.toMatrixNodeAux d ℓ hℓ.le hd j).submatrix (T.childrenEquiv hℓ j) (T.childrenEquiv hℓ j) =
        fromBlocks
          (F.toMatrixNode (ℓ + 1) hℓ (leftChild j))
          (F.siblingOffDiagFactor ⟨ℓ, hℓ⟩ (leftChild j) (rightChild j) (siblingNode_leftChild j))
          (F.siblingOffDiagFactor ⟨ℓ, hℓ⟩ (rightChild j) (leftChild j)
            (siblingNode_rightChild j))
          (F.toMatrixNode (ℓ + 1) hℓ (rightChild j)) := by
    intro d hd
    have hd' : d = (L - (ℓ + 1)) + 1 := by omega
    subst hd'
    ext (x | x) (y | y) <;> simp [toMatrixNodeAux, toMatrixNode]
  exact haux (L - ℓ) rfl

/-- Full `N × N` matrix assembled from `F : HODLRFactors T rk R`. -/
noncomputable def toMatrix {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) : Matrix (Fin N) (Fin N) R :=
  (F.toMatrixNode 0 (Nat.zero_le L) 0).submatrix T.rootEquiv.symm T.rootEquiv.symm

/-- Every node submatrix of `F.toMatrix` equals `F.toMatrixNode`. -/
theorem nodeSubmatrix_toMatrix {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (j : Fin (2 ^ ℓ)),
      T.nodeSubmatrix F.toMatrix ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ j = F.toMatrixNode ℓ hℓ j
  | 0, hℓ, j => by
      have hj : j = 0 := by ext; have := j.isLt; simp at this; omega
      subst hj
      have h0 : (⟨0, Nat.lt_succ_of_le hℓ⟩ : Fin (L + 1)) = 0 := rfl
      ext x y
      rw [ClusterTree.nodeSubmatrix_apply]
      change (F.toMatrixNode 0 (Nat.zero_le L) 0) (T.rootEquiv.symm x.val)
        (T.rootEquiv.symm y.val) = F.toMatrixNode 0 hℓ 0 x y
      have hx : T.rootEquiv.symm x.val = x := Subtype.ext (T.rootEquiv_symm_val x.val)
      have hy : T.rootEquiv.symm y.val = y := Subtype.ext (T.rootEquiv_symm_val y.val)
      rw [hx, hy]
  | ℓ + 1, hℓ, j => by
      have hℓ_lt : ℓ < L := hℓ
      have ih := nodeSubmatrix_toMatrix F ℓ hℓ_lt.le (parentNode j)
      have hsub := T.nodeSubmatrix_submatrix_childrenEquiv F.toMatrix hℓ_lt (parentNode j)
      rw [ih, toMatrixNode_eq_children] at hsub
      rcases eq_leftChild_or_rightChild j with hj | hj
      · rw [hj]
        have h11 := congrArg Matrix.toBlocks₁₁ hsub
        simpa using h11.symm
      · rw [hj]
        have h22 := congrArg Matrix.toBlocks₂₂ hsub
        simpa using h22.symm

/-- Every leaf diagonal block of `F.toMatrix` equals `F.leafDiag α`. -/
@[simp, grind =]
theorem leafBlock_toMatrix {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (α : Fin (2 ^ L)) :
    T.leafBlock F.toMatrix α = F.leafDiag α := by
  rw [ClusterTree.leafBlock_def, nodeSubmatrix_toMatrix F L le_rfl α, toMatrixNode_eq_leaf]

/-- Every sibling off-diagonal block of `F.toMatrix` equals
`F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ`. -/
@[simp, grind =]
theorem offDiagBlock_toMatrix {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))) :
    T.offDiagBlock F.toMatrix ℓ.isLt α (siblingNode α) =
      F.leftBasis ℓ α * (F.rightBasis ℓ α)ᴴ := by
  have hval_cast : ∀ {a b : Fin (2 ^ (ℓ.val + 1))} (hab : a = b)
      (z : T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ a),
      (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k)) hab)
        z).val = z.val := by
    intro a b hab z; cases hab; rfl
  have hchild : ∀ (p : Fin (2 ^ ℓ.val)),
      T.offDiagBlock F.toMatrix ℓ.isLt (leftChild p) (siblingNode (leftChild p)) =
        F.leftBasis ℓ (leftChild p) * (F.rightBasis ℓ (leftChild p))ᴴ ∧
      T.offDiagBlock F.toMatrix ℓ.isLt (rightChild p) (siblingNode (rightChild p)) =
        F.leftBasis ℓ (rightChild p) * (F.rightBasis ℓ (rightChild p))ᴴ := by
    intro p
    have ih := nodeSubmatrix_toMatrix F ℓ.val ℓ.isLt.le p
    have hsub := T.nodeSubmatrix_submatrix_childrenEquiv F.toMatrix ℓ.isLt p
    rw [ih, toMatrixNode_eq_children] at hsub
    constructor
    · have h12 : T.offDiagBlock F.toMatrix ℓ.isLt (leftChild p) (rightChild p) =
          F.siblingOffDiagFactor ℓ (leftChild p) (rightChild p) (siblingNode_leftChild p) := by
        simpa using (congrArg Matrix.toBlocks₁₂ hsub).symm
      ext x y
      have hy' := siblingNode_leftChild p
      rw [ClusterTree.offDiagBlock_apply]
      have hxy := congrFun (congrFun h12 x)
        (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k)) hy') y)
      rw [ClusterTree.offDiagBlock_apply, siblingOffDiagFactor_apply, hval_cast hy' y] at hxy
      simpa using hxy
    · have h21 : T.offDiagBlock F.toMatrix ℓ.isLt (rightChild p) (leftChild p) =
          F.siblingOffDiagFactor ℓ (rightChild p) (leftChild p) (siblingNode_rightChild p) := by
        simpa using (congrArg Matrix.toBlocks₂₁ hsub).symm
      ext x y
      have hy' := siblingNode_rightChild p
      rw [ClusterTree.offDiagBlock_apply]
      have hxy := congrFun (congrFun h21 x)
        (Equiv.cast (congrArg (fun k ↦ ↥(T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ k)) hy') y)
      rw [ClusterTree.offDiagBlock_apply, siblingOffDiagFactor_apply, hval_cast hy' y] at hxy
      simpa using hxy
  rcases eq_leftChild_or_rightChild α with hα | hα
  · rw [hα]; exact (hchild (parentNode α)).1
  · rw [hα]; exact (hchild (parentNode α)).2

/-- `F` faithfully represents all leaf diagonal and sibling off-diagonal blocks of `F.toMatrix`. -/
theorem representsOffDiag_toMatrix {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    (F : HODLRFactors T rk R) : F.RepresentsOffDiag F.toMatrix := by
  exact ⟨F.leafBlock_toMatrix, F.offDiagBlock_toMatrix⟩

/-- Uniqueness: any matrix `A` represented by `F` equals `F.toMatrix`. -/
theorem eq_toMatrix_of_representsOffDiag {N L : ℕ} {T : ClusterTree N L}
    {rk : (ℓ : Fin L) → Fin (2 ^ (ℓ.val + 1)) → ℕ} {R : Type*} [Semiring R] [Star R]
    {F : HODLRFactors T rk R} {A : Matrix (Fin N) (Fin N) R}
    (hF : F.RepresentsOffDiag A) : A = F.toMatrix := by
  ext i j
  rcases T.tessellation_dichotomy i j with ⟨⟨α, ⟨hi, hj⟩, _⟩, _⟩ |
      ⟨⟨⟨ℓ, α⟩, ⟨hi, hj⟩, _⟩, _⟩
  · have hleaf := congrFun (congrFun (hF.1 α) ⟨i, hi⟩) ⟨j, hj⟩
    have hleaf' := congrFun (congrFun (F.leafBlock_toMatrix α) ⟨i, hi⟩) ⟨j, hj⟩
    simpa [ClusterTree.leafBlock_apply] using hleaf.trans hleaf'.symm
  · have hoff := congrFun (congrFun (hF.2 ℓ α) ⟨i, hi⟩) ⟨j, hj⟩
    have hoff' := congrFun (congrFun (F.offDiagBlock_toMatrix ℓ α) ⟨i, hi⟩) ⟨j, hj⟩
    simpa [ClusterTree.offDiagBlock_apply] using hoff.trans hoff'.symm

end HODLRFactors

/-- **Exact rank-factorization existence for HODLR matrices**: over any star field `K`, a
matrix `A` that is a HODLR matrix of rank at most `r` relative to `T` admits a uniform-rank
`HODLRFactors T (fun _ _ ↦ r) K` factorization `A = F.toMatrix`. -/
theorem exists_hodlrFactors_of_isHODLRMatrix {N L r : ℕ} {T : ClusterTree N L}
    {K : Type*} [Field K] [StarRing K] {A : Matrix (Fin N) (Fin N) K}
    (hA : T.IsHODLRMatrix A r) :
    ∃ F : HODLRFactors T (fun _ _ ↦ r) K, F.RepresentsOffDiag A ∧ A = F.toMatrix := by
  classical
  have hfac : ∀ (ℓ : Fin L) (α : Fin (2 ^ (ℓ.val + 1))),
      ∃ (U : Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ α) (Fin r) K)
        (V : Matrix (T.nodes ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (siblingNode α)) (Fin r) K),
        T.offDiagBlock A ℓ.isLt α (siblingNode α) = U * Vᴴ := by
    intro ℓ α
    obtain ⟨U, R', hUR⟩ :=
      Matrix.exists_eq_mul_of_rank_le (T.offDiagBlock A ℓ.isLt α (siblingNode α))
        (hA ℓ.val ℓ.isLt α)
    refine ⟨U, R'ᴴ, ?_⟩
    simpa [conjTranspose_conjTranspose] using hUR
  let F : HODLRFactors T (fun _ _ ↦ r) K :=
    { leafDiag := fun α ↦ T.leafBlock A α
      leftBasis := fun ℓ α ↦ Classical.choose (hfac ℓ α)
      rightBasis := fun ℓ α ↦ Classical.choose (Classical.choose_spec (hfac ℓ α)) }
  have hrep : F.RepresentsOffDiag A := by
    refine ⟨fun _ ↦ rfl, fun ℓ α ↦ ?_⟩
    exact Classical.choose_spec (Classical.choose_spec (hfac ℓ α))
  exact ⟨F, hrep, HODLRFactors.eq_toMatrix_of_representsOffDiag hrep⟩

/-- Every matrix assembled from a uniform-rank `HODLRFactors T (fun _ _ ↦ r) K` is a HODLR
matrix of rank at most `r` relative to `T`. -/
theorem HODLRFactors.isHODLRMatrix_toMatrix_uniform {N L r : ℕ} {T : ClusterTree N L}
    {K : Type*} [Field K] [StarRing K] (F : HODLRFactors T (fun _ _ ↦ r) K) :
    T.IsHODLRMatrix F.toMatrix r := by
  intro ℓ hℓ α
  have h := F.offDiagBlock_toMatrix ⟨ℓ, hℓ⟩ α
  change (T.offDiagBlock F.toMatrix hℓ α (siblingNode α)).rank ≤ r
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa [Fintype.card_fin] using (F.leftBasis ⟨ℓ, hℓ⟩ α).rank_le_card_width)

end FactorizedHODLR

end Matrix

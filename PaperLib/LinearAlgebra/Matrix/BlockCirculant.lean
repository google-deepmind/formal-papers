/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantBlock
public import PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra

/-!
# Block-Row-Circulant Matrices and Compactification

This module factors the block-row-circulant carrier, subalgebra, and
decompactification/compactification algebra isomorphism onto the canonical `MCB` carrier
`Matrix.IsCirculantBlock`, subalgebra `Matrix.circulantBlockSubalgebra`, and isomorphism
`Matrix.circulantBlockAlgEquiv` from `PaperLib.LinearAlgebra.Matrix.CirculantBlock`, bridged to
the row-circulant convention of `PaperLib.LinearAlgebra.Matrix.RowCirculantAlgebra` via the
root-inversion involution `X ↦ X ^ (n - 1)` on `AdjoinRoot (X ^ n - 1 : R[X])`.

## Main declarations

- `Matrix.IsBlockRowCirculant`: predicate characterizing matrices in
  `Matrix (Fin m × Fin n) (Fin m × Fin n) R` whose `(r, s)`-blocks are row-circulant, defined
  directly as `Matrix.IsCirculantBlock`, together with
  `Matrix.isBlockRowCirculant_iff_isCirculantBlock`, `Matrix.isBlockRowCirculant_iff`, and
  `Matrix.isBlockRowCirculant_iff_row_zero`.
- `Matrix.blockRowCirculantSubalgebra`: the `R`-subalgebra of block-row-circulant matrices,
  coinciding with `Matrix.circulantBlockSubalgebra R n m` when `[NeZero n]`
  (`Matrix.blockRowCirculantSubalgebra_eq_circulantBlockSubalgebra`).
- `Matrix.blockDecompactifyHom`, `Matrix.blockDecompactifyEquiv`: `R`-algebra homomorphism and
  isomorphism from `Matrix (Fin m) (Fin m) (AdjoinRoot (X ^ n - 1 : R[X]))` onto
  `Matrix.blockRowCirculantSubalgebra R m n`, factored through `Matrix.circulantBlockAlgEquiv`,
  together with all-ones and `evalOne` identities
  (`Matrix.blockDecompactifyHom_const_adjoinRootSumOne`, `Matrix.blockDecompactifyHom_allOnes`,
  `Matrix.mul_adjoinRootSumOne_allOnes`, `Matrix.adjoinRootSumOne_allOnes_mul`).
- `Matrix.not_isBlockRowCirculant_single_finTwo_finThree`: negative `2 × 3` witness.

## References

- Robert M. Gray, *Toeplitz and Circulant Matrices: A Review*, Foundations and Trends in
  Communications and Information Theory (2006), DOI `10.1561/0100000006`.
- Dario A. Bini and Victor Ya. Pan, *Polynomial and Matrix Computations*, Birkhäuser (1994),
  DOI `10.1007/978-1-4612-0265-3`.
- Serge Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer (2002),
  DOI `10.1007/978-1-4613-0041-0`.
* Viktor A. Byzov, Igor A. Pushkarev, *On an infinite sequence of strongly regular digraphs with
  parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, arXiv:2603.07707 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Polynomial

namespace Matrix

/-! ### 1. Block-row-circulant matrices, compactification, and decompactification -/

section BlockCirculant

/-- A block matrix `M : Matrix (Fin m × Fin n) (Fin m × Fin n) R` is block-row-circulant if every
`(br, bc)`-block `(i, j) ↦ M (br, i) (bc, j)` is a row-circulant matrix. Since every row-circulant
block is column-circulant with reversed generator vector, this coincides with
`Matrix.IsCirculantBlock`. -/
@[expose]
def IsBlockRowCirculant {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) : Prop :=
  IsCirculantBlock M

/-- `Matrix.IsBlockRowCirculant` coincides with the canonical predicate
`Matrix.IsCirculantBlock`. -/
theorem isBlockRowCirculant_iff_isCirculantBlock {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M ↔ IsCirculantBlock M :=
  Iff.rfl

/-- Characterization of `Matrix.IsBlockRowCirculant` as each `(br, bc)`-block equaling
`rowCirculant a`. -/
@[grind =]
theorem isBlockRowCirculant_iff {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M ↔
      ∀ br bc : Fin m, ∃ a : Fin n → R,
        (fun i j : Fin n ↦ M (br, i) (bc, j)) = rowCirculant a := by
  constructor
  · rintro ⟨c, rfl⟩ br bc
    refine ⟨fun k ↦ c br bc (-k), ?_⟩
    ext i j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact i.elim0
    · have : NeZero n := ⟨hn.ne'⟩
      simp [rowCirculant_apply, circulantBlock_apply, neg_sub]
  · intro h
    choose a ha using h
    refine ⟨fun br bc k ↦ a br bc (-k), ?_⟩
    ext ⟨br, i⟩ ⟨bc, j⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact i.elim0
    · have : NeZero n := ⟨hn.ne'⟩
      have hij := congrFun (congrFun (ha br bc) i) j
      simpa [rowCirculant_apply, circulantBlock_apply, neg_sub] using hij

/-- Equational characterization of `Matrix.IsBlockRowCirculant`. -/
theorem isBlockRowCirculant_def {R : Type*} {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M =
      ∀ br bc : Fin m, ∃ a : Fin n → R,
        (fun i j : Fin n ↦ M (br, i) (bc, j)) = rowCirculant a :=
  propext (isBlockRowCirculant_iff M)

/-- When `[NeZero n]`, a block matrix `M` is block-row-circulant iff every `(br, bc)`-block is
determined by its zeroth row `j ↦ M (br, 0) (bc, j)`. -/
theorem isBlockRowCirculant_iff_row_zero {R : Type*} {m n : ℕ} [NeZero n]
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    IsBlockRowCirculant M ↔
      ∀ br bc : Fin m, (fun i j : Fin n ↦ M (br, i) (bc, j)) =
        rowCirculant (fun j : Fin n ↦ M (br, 0) (bc, j)) := by
  constructor
  · rintro ⟨c, rfl⟩ br bc
    ext i j
    simp [rowCirculant_apply, circulantBlock_apply]
  · intro h
    rw [isBlockRowCirculant_iff]
    exact fun br bc ↦ ⟨_, h br bc⟩

/-- The `R`-subalgebra of block-row-circulant matrices inside
`Matrix (Fin m × Fin n) (Fin m × Fin n) R`, factored onto `Matrix.IsCirculantBlock` and
`Matrix.circulantBlockSubalgebra`. -/
@[expose]
def blockRowCirculantSubalgebra (R : Type*) [CommRing R] (m n : ℕ) :
    Subalgebra R (Matrix (Fin m × Fin n) (Fin m × Fin n) R) where
  carrier := {M | IsCirculantBlock M}
  mul_mem' := isCirculantBlock_mul
  one_mem' := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Matrix.ext fun ⟨_, i⟩ _ ↦ i.elim0⟩
    · have : NeZero n := ⟨hn.ne'⟩
      exact (circulantBlockSubalgebra R n m).one_mem
  add_mem' := isCirculantBlock_add
  zero_mem' := isCirculantBlock_zero
  algebraMap_mem' r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Matrix.ext fun ⟨_, i⟩ _ ↦ i.elim0⟩
    · have : NeZero n := ⟨hn.ne'⟩
      exact (circulantBlockSubalgebra R n m).algebraMap_mem r

/-- Membership in `Matrix.blockRowCirculantSubalgebra R m n` holds iff `M` satisfies
`Matrix.IsBlockRowCirculant`. -/
@[simp, grind =]
theorem mem_blockRowCirculantSubalgebra_iff {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m × Fin n) (Fin m × Fin n) R) :
    M ∈ blockRowCirculantSubalgebra R m n ↔ IsBlockRowCirculant M :=
  Iff.rfl

/-- When `[NeZero n]`, `Matrix.blockRowCirculantSubalgebra R m n` coincides with
`Matrix.circulantBlockSubalgebra R n m`. -/
theorem blockRowCirculantSubalgebra_eq_circulantBlockSubalgebra (R : Type*) [CommRing R]
    (m n : ℕ) [NeZero n] :
    blockRowCirculantSubalgebra R m n = circulantBlockSubalgebra R n m :=
  Subalgebra.ext fun _ ↦ Iff.rfl

private lemma adjoinRoot_root_pow_self (R : Type*) [CommRing R] (n : ℕ) :
    (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) ^ n = 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ n - 1 : R[X])
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
    sub_eq_zero] at h
  exact h

private noncomputable def adjoinRootInvRootHom (R : Type*) [CommRing R] (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) →ₐ[R]
      AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) :=
  AdjoinRoot.liftAlgHom (Polynomial.X ^ n - 1 : R[X]) (Algebra.ofId R _)
    ((AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) ^ (n - 1)) <| by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
        ← pow_mul, mul_comm (n - 1) n, pow_mul, adjoinRoot_root_pow_self, one_pow, sub_self]

private noncomputable def adjoinRootInvRootEquiv (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) ≃ₐ[R]
      AdjoinRoot (Polynomial.X ^ n - 1 : R[X]) :=
  have hcomp : (adjoinRootInvRootHom R n).comp (adjoinRootInvRootHom R n) = AlgHom.id R _ := by
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, adjoinRootInvRootHom,
      AdjoinRoot.liftAlgHom_root, map_pow, ← pow_mul]
    have hpos : 0 < n := NeZero.pos n
    rcases Nat.eq_or_lt_of_le hpos with rfl | hgt
    · simpa using (adjoinRoot_root_pow_self R 1).symm
    · have hmul : (n - 1) * (n - 1) = n * (n - 2) + 1 := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
        ring
      rw [hmul, pow_add, pow_mul, adjoinRoot_root_pow_self, one_pow, one_mul, pow_one]
  AlgEquiv.ofAlgHom (adjoinRootInvRootHom R n) (adjoinRootInvRootHom R n) hcomp hcomp

private lemma adjoinRootInvRootEquiv_mk_circulantPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) :
    adjoinRootInvRootEquiv R n
        (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (Matrix.circulantPoly a)) =
      AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (Matrix.circulantPoly (fun k ↦ a (-k))) := by
  have hpow : ∀ k : Fin n,
      ((AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) ^ (n - 1)) ^ (k : ℕ) =
        (AdjoinRoot.root (Polynomial.X ^ n - 1 : R[X])) ^ ((-k : Fin n) : ℕ) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have hk_pos : 0 < (k : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
      have hk_lt : (k : ℕ) < n := k.isLt
      have hneg : ((-k : Fin n) : ℕ) = n - (k : ℕ) := by
        rw [Fin.val_neg']
        exact Nat.mod_eq_of_lt (by omega)
      have hexp : (n - 1) * (k : ℕ) = n * ((k : ℕ) - 1) + (n - (k : ℕ)) := by
        zify [show 1 ≤ n by omega, show 1 ≤ (k : ℕ) by omega, hk_lt.le]
        ring
      rw [← pow_mul, hexp, pow_add, pow_mul, adjoinRoot_root_pow_self, one_pow, one_mul, hneg]
  change adjoinRootInvRootHom R n
      (AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (Matrix.circulantPoly a)) = _
  simp only [Matrix.circulantPoly_def, map_sum, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, adjoinRootInvRootHom, AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_of]
  refine Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun k ↦ ?_
  simp only [Equiv.neg_apply, neg_neg, hpow k]
  rfl

/-- Canonical `R`-algebra isomorphism between `Matrix (Fin m) (Fin m) (AdjoinRoot (X ^ n - 1))`
and `Matrix.blockRowCirculantSubalgebra R m n`, factored through `Matrix.circulantBlockAlgEquiv`
via the root-inversion involution `X ↦ X ^ (n - 1)`. Its inverse performs matrix compactification.
-/
noncomputable def blockDecompactifyEquiv (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) ≃ₐ[R]
      blockRowCirculantSubalgebra R m n :=
  ((adjoinRootInvRootEquiv R n).mapMatrix.trans
    (circulantBlockAlgEquiv R n m)).trans
    (Subalgebra.equivOfEq _ _ (blockRowCirculantSubalgebra_eq_circulantBlockSubalgebra R m n).symm)

/-- Decompactification of an `m × m` matrix `B` over `AdjoinRoot (X ^ n - 1 : R[X])` into the
`m n × m n` block-row-circulant matrix in `Matrix (Fin m × Fin n) (Fin m × Fin n) R`, bundled
as an `R`-algebra homomorphism. -/
noncomputable def blockDecompactifyHom (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])) →ₐ[R]
      Matrix (Fin m × Fin n) (Fin m × Fin n) R :=
  (blockRowCirculantSubalgebra R m n).val.comp (blockDecompactifyEquiv R m n).toAlgHom

/-- Coercion of `Matrix.blockDecompactifyEquiv R m n B` to a matrix coincides with
`Matrix.blockDecompactifyHom R m n B`. -/
@[simp]
theorem coe_blockDecompactifyEquiv {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    (blockDecompactifyEquiv R m n B).val = blockDecompactifyHom R m n B := by
  rfl

/-- Every decompactified matrix `blockDecompactifyHom R m n B` lies in
`Matrix.blockRowCirculantSubalgebra R m n`. -/
theorem blockDecompactifyHom_mem_subalgebra {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    blockDecompactifyHom R m n B ∈ blockRowCirculantSubalgebra R m n :=
  (blockDecompactifyEquiv R m n B).property

/-- `blockDecompactifyHom` is injective. -/
theorem blockDecompactifyHom_injective (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    Function.Injective (blockDecompactifyHom R m n) :=
  Subtype.val_injective.comp (blockDecompactifyEquiv R m n).injective

/-- Entrywise formula for `Matrix.blockDecompactifyHom`: entry `((br, i), (bc, j))` is the
`(i, j)`-entry of the row-circulant image of the `(br, bc)`-block. -/
@[simp, grind =]
theorem blockDecompactifyHom_apply {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X])))
    (p q : Fin m × Fin n) :
    blockDecompactifyHom R m n B p q =
      (adjoinRootEquivRowCirculant R n (B p.1 q.1)).val p.2 q.2 := by
  let a : Fin m → Fin m → Fin n → R := fun br bc j ↦
    (adjoinRootEquivRowCirculant R n (B br bc)).val 0 j
  have hrow : ∀ br bc : Fin m,
      (adjoinRootEquivRowCirculant R n (B br bc)).val = rowCirculant (a br bc) := fun br bc ↦
    (mem_rowCirculantSubalgebra_iff_row_zero _).mp
      (adjoinRootEquivRowCirculant R n (B br bc)).property
  have hB : ∀ br bc : Fin m,
      B br bc = AdjoinRoot.mk (Polynomial.X ^ n - 1 : R[X]) (Matrix.circulantPoly (a br bc)) := by
    intro br bc
    apply (adjoinRootEquivRowCirculant R n).injective
    apply Subtype.ext
    rw [hrow br bc, adjoinRootEquivRowCirculant_mk_circulantPoly]
  have hmap : (adjoinRootInvRootEquiv R n).mapMatrix B =
      circulantBlockPoly (fun br bc k ↦ a br bc (-k)) := by
    ext br bc
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, circulantBlockPoly_apply, hB br bc]
    exact adjoinRootInvRootEquiv_mk_circulantPoly (a br bc)
  have hmat : blockDecompactifyHom R m n B = circulantBlock (fun br bc k ↦ a br bc (-k)) := by
    change ((circulantBlockAlgEquiv R n m ((adjoinRootInvRootEquiv R n).mapMatrix B)) :
      Matrix (Fin m × Fin n) (Fin m × Fin n) R) = _
    rw [hmap, coe_circulantBlockAlgEquiv_circulantBlockPoly]
  rcases p with ⟨br, i⟩
  rcases q with ⟨bc, j⟩
  rw [hmat, hrow br bc, circulantBlock_apply, rowCirculant_apply, neg_sub]

/-- Blockwise inverse formula for `Matrix.blockDecompactifyEquiv`, compactifying each `(br, bc)`
row-circulant block via `(adjoinRootEquivRowCirculant R n).symm`. -/
@[simp]
theorem blockDecompactifyEquiv_symm_apply {R : Type*} [CommRing R] {m n : ℕ} [NeZero n]
    (M : blockRowCirculantSubalgebra R m n) (br bc : Fin m) :
    (blockDecompactifyEquiv R m n).symm M br bc =
      (adjoinRootEquivRowCirculant R n).symm
        ⟨fun i j ↦ M.val (br, i) (bc, j),
          (isBlockRowCirculant_iff M.val).mp M.property br bc⟩ := by
  apply (adjoinRootEquivRowCirculant R n).injective
  ext i j
  have h := congrFun (congrFun (congrArg Subtype.val
    ((blockDecompactifyEquiv R m n).apply_symm_apply M)) (br, i)) (bc, j)
  rw [coe_blockDecompactifyEquiv, blockDecompactifyHom_apply] at h
  rw [AlgEquiv.apply_symm_apply]
  exact h

/-- Decompactification sends the constant `adjoinRootSumOne R n` matrix to the `(m * n) × (m * n)`
all-ones matrix. -/
@[simp]
theorem blockDecompactifyHom_const_adjoinRootSumOne (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    blockDecompactifyHom R m n (Matrix.of (fun _ _ : Fin m ↦ adjoinRootSumOne R n)) =
      Matrix.of (fun _ _ : Fin m × Fin n ↦ (1 : R)) := by
  ext ⟨br, i⟩ ⟨bc, j⟩
  simp [blockDecompactifyHom_apply]

/-- Decompactification sends `adjoinRootSumOne R n • J_m` to the `(m * n) × (m * n)` all-ones
matrix. -/
theorem blockDecompactifyHom_allOnes (R : Type*) [CommRing R] (m n : ℕ) [NeZero n] :
    blockDecompactifyHom R m n
      (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) =
      Matrix.of (fun _ _ : Fin m × Fin n ↦ (1 : R)) := by
  ext ⟨br, i⟩ ⟨bc, j⟩
  simp [blockDecompactifyHom_apply]

/-- Right-multiplying a compactified matrix `B` by `q_n • J_m` reduces to entrywise evaluation at
`1`: `B * (q_n • J_m) = q_n • (ev₁(B) * J_m)`. -/
theorem mul_adjoinRootSumOne_allOnes {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    B * (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) =
      adjoinRootSumOne R n •
        ((adjoinRootEvalOneHom R n).mapMatrix B * Matrix.of (fun _ _ : Fin m ↦ (1 : R))).map
          (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    AlgHom.mapMatrix_apply, smul_eq_mul, mul_one, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_adjoinRootSumOne, Algebra.smul_def, mul_comm]

/-- Left-multiplying `q_n • J_m` by a compactified matrix `B` reduces to entrywise evaluation at
`1`: `(q_n • J_m) * B = q_n • (J_m * ev₁(B))`. -/
theorem adjoinRootSumOne_allOnes_mul {R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin m) (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) :
    (adjoinRootSumOne R n • Matrix.of (fun _ _ : Fin m ↦ (1 : AdjoinRoot _))) * B =
      adjoinRootSumOne R n •
        (Matrix.of (fun _ _ : Fin m ↦ (1 : R)) * (adjoinRootEvalOneHom R n).mapMatrix B).map
          (algebraMap R (AdjoinRoot (Polynomial.X ^ n - 1 : R[X]))) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply,
    AlgHom.mapMatrix_apply, smul_eq_mul, mul_one, one_mul, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (adjoinRootSumOne R n), mul_adjoinRootSumOne, Algebra.smul_def, mul_comm]

end BlockCirculant

/-! ### 2. Concrete witnesses -/

section Witnesses

/-- Positive `2 × 2` block-circulant witness of order `3` over `ℤ`: squaring in
`M_2(ℤ[X] / (X^3 - 1))` matches squaring of the `6 × 6` decompactified matrix. -/
private theorem blockDecompactifyHom_finTwo_finThree_witness :
    let B : Matrix (Fin 2) (Fin 2) (AdjoinRoot (Polynomial.X ^ 3 - 1 : ℤ[X])) :=
      Matrix.of fun r s ↦
        if r = s then AdjoinRoot.root _ else AdjoinRoot.mk _ (Polynomial.X ^ 2 + 1)
    let M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℤ := blockDecompactifyHom ℤ 2 3 B
    IsBlockRowCirculant M ∧ blockDecompactifyHom ℤ 2 3 (B * B) = M * M ∧ M (0, 0) (0, 1) = 1 := by
  intro B M
  refine ⟨blockDecompactifyHom_mem_subalgebra B, map_mul (blockDecompactifyHom ℤ 2 3) B B, ?_⟩
  simp [M, B, blockDecompactifyHom_apply]

/-- Negative witness: a single-entry `6 × 6` matrix on `Fin 2 × Fin 3` over `ℤ` is not
block-row-circulant. -/
theorem not_isBlockRowCirculant_single_finTwo_finThree :
    ¬ IsBlockRowCirculant (Matrix.of fun p q : Fin 2 × Fin 3 ↦
      if p = (0, 0) ∧ q = (0, 0) then (1 : ℤ) else 0) := by
  intro h
  have h0 := (isBlockRowCirculant_iff_row_zero _).mp h 0 0
  have h1 := congrFun (congrFun h0 1) 1
  simp at h1

end Witnesses

end Matrix

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bounded-Rank Matrix Subspaces and Rank-at-Most-One Classification

This module defines compression subspaces, the top-left $3 \times 3$ skew-symmetric matrix
subspace, and left-right $\mathrm{GL}_n \times \mathrm{GL}_n$-equivalence of matrix subspaces,
establishes the classification of subspaces of square matrices of bounded rank at most $1$
(Westwick; Atkinson--Lloyd), and proves that the $3 \times 3$ skew-symmetric subspace is not
equivalent to a subspace of any rank-$2$ compression subspace, using standard Lean axioms.

## Main declarations

* `Matrix.compressionSubspace`: the $(a, b)$-compression subspace of $n \times n$ matrices over a
  semiring $R$ supported on the first $a$ rows and first $b$ columns, with definitional API
  `Matrix.compressionSubspace_def`, `Matrix.mem_compressionSubspace_iff`,
  `Matrix.compressionSubspace_mono`, `Matrix.compressionSubspace_zero_zero`, and
  `Matrix.rank_le_add_of_mem_compressionSubspace`.
* `Matrix.skewThreeSubspace`: the subspace of $n \times n$ matrices over a ring $R$ supported on
  the top-left $3 \times 3$ block as a zero-diagonal skew-symmetric matrix, with
  `Matrix.skewThreeSubspace_def`, `Matrix.mem_skewThreeSubspace_iff`,
  `Matrix.rank_le_two_of_mem_skewThreeSubspace`, and `Matrix.finrank_skewThreeSubspace`.
* `Matrix.leftRightActionLinearEquiv` and `Matrix.AreSubspaceEquiv`: left-right
  $\mathrm{GL}_n \times \mathrm{GL}_n$-equivalence of matrix subspaces, with definitional API
  `Matrix.leftRightActionLinearEquiv_def`, `Matrix.leftRightActionLinearEquiv_apply`,
  `Matrix.areSubspaceEquiv_def`, `Matrix.areSubspaceEquiv_iff`, and equivalence/invariance lemmas
  `Matrix.AreSubspaceEquiv.refl`, `Matrix.AreSubspaceEquiv.symm`,
  `Matrix.AreSubspaceEquiv.trans`, `Matrix.AreSubspaceEquiv.finrank_eq`, and
  `Matrix.AreSubspaceEquiv.forall_rank_le`.
* `Matrix.exists_areSubspaceEquiv_le_compressionSubspace_of_rank_le_one`: over any field $K$,
  every subspace of $M_n(K)$ of rank at most $1$ is equivalent to a subspace of
  `compressionSubspace K n 1 0` or `compressionSubspace K n 0 1`.
* `Matrix.rank_eq_two_of_mem_skewThreeSubspace_of_ne_zero`,
  `Matrix.not_areSubspaceEquiv_skewThreeSubspace_le_compression`, and
  `Matrix.not_areSubspaceEquiv_le_compression_of_skewThreeSubspace_rat`: separation witnesses
  showing that `skewThreeSubspace K 3` (and in particular over `ℚ`) is not equivalent to a
  subspace of any $(2, 0)$-, $(0, 2)$-, or $(1, 1)$-compression subspace.

## References

* Annika Holtrup, Jeroen Zuiddam, *Concise tensors with maximal symmetries*, arXiv:2609.17280
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Module

/-! ### Compression subspaces -/

/-- The `(a, b)`-compression subspace of `n × n` matrices over `R`, consisting of all matrices
`M` whose `(i, j)`-entry vanishes whenever `a ≤ i` and `b ≤ j` (supported on the union of the
first `a` rows and the first `b` columns). -/
def compressionSubspace (R : Type*) [Semiring R] (n a b : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∀ i j : Fin n, a ≤ (i : ℕ) → b ≤ (j : ℕ) → M i j = 0}
  add_mem' {A B} hA hB i j hi hj := by simp [hA i j hi hj, hB i j hi hj]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c {A} hA i j hi hj := by simp [hA i j hi hj]

/-- Definitional unfolding of `Matrix.compressionSubspace`. -/
theorem compressionSubspace_def (R : Type*) [Semiring R] (n a b : ℕ) :
    compressionSubspace R n a b =
      { carrier := {M | ∀ i j : Fin n, a ≤ (i : ℕ) → b ≤ (j : ℕ) → M i j = 0}
        add_mem' := fun {A B} hA hB i j hi hj ↦ by simp [hA i j hi hj, hB i j hi hj]
        zero_mem' := fun _ _ _ _ ↦ rfl
        smul_mem' := fun c {A} hA i j hi hj ↦ by simp [hA i j hi hj] } := by rfl

/-- Membership characterization for `Matrix.compressionSubspace`. -/
@[simp, grind =]
theorem mem_compressionSubspace_iff {R : Type*} [Semiring R] {n a b : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ compressionSubspace R n a b ↔
      ∀ i j : Fin n, a ≤ (i : ℕ) → b ≤ (j : ℕ) → M i j = 0 := by rfl

/-- `Matrix.compressionSubspace` is monotone in the row and column compression bounds. -/
theorem compressionSubspace_mono {R : Type*} [Semiring R] {n a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    compressionSubspace R n a₁ b₁ ≤ compressionSubspace R n a₂ b₂ :=
  fun _ hM i j hi hj ↦ hM i j (le_trans ha hi) (le_trans hb hj)

/-- The `(0, 0)`-compression subspace is the zero subspace. -/
@[simp]
theorem compressionSubspace_zero_zero (R : Type*) [Semiring R] (n : ℕ) :
    compressionSubspace R n 0 0 = ⊥ := by
  ext M
  simp only [mem_compressionSubspace_iff, Nat.zero_le, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

private lemma card_filter_lt_le {n k : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card ≤ k := by
  let s := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k
  have hinj : Set.InjOn (fun i : Fin n ↦ (i : ℕ)) (s : Set (Fin n)) :=
    fun _ _ _ _ h ↦ Fin.ext h
  have hsub : s.image (fun i : Fin n ↦ (i : ℕ)) ⊆ Finset.range k := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc s.card
      = (s.image (fun i : Fin n ↦ (i : ℕ))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := Finset.card_range k

/-- Every matrix in the `(a, b)`-compression subspace has rank at most `a + b`. -/
theorem rank_le_add_of_mem_compressionSubspace {K : Type*} [Field K] {n a b : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ∈ compressionSubspace K n a b) :
    M.rank ≤ a + b := by
  let Mr : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ if (i : ℕ) < a then M i j else 0
  let Mc : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ if (i : ℕ) < a then 0 else M i j
  have hsplit : M = Mr + Mc := by
    ext i j; by_cases hi : (i : ℕ) < a <;> simp [Mr, Mc, hi]
  have hMr : Mr.rank ≤ a := by
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < a
    have hsupp : Function.support Mr.row ⊆ (s : Set (Fin n)) := by
      intro i hi; simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot; apply hi; ext j; simp [Mr, hnot]
    exact (Matrix.rank_le_card_of_support_subset Mr s hsupp).trans card_filter_lt_le
  have hMc : Mc.rank ≤ b := by
    rw [← Matrix.rank_transpose]
    let t : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < b
    have hsupp : Function.support Mcᵀ.row ⊆ (t : Set (Fin n)) := by
      intro j hj; simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot; apply hj; ext i
      simp only [row_apply, transpose_apply, Mc, of_apply, Pi.zero_apply]
      split_ifs with hi
      · rfl
      · exact hM i j (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hnot)
    exact (Matrix.rank_le_card_of_support_subset Mcᵀ t hsupp).trans card_filter_lt_le
  rw [hsplit]
  exact (Matrix.rank_add_le Mr Mc).trans (Nat.add_le_add hMr hMc)

/-! ### Top-left `3 × 3` skew-symmetric subspace -/

/-- The subspace of `n × n` matrices over `R` supported on the top-left `3 × 3` block as a
skew-symmetric matrix with zero diagonal (`Mᵀ = -M`, `M i i = 0`, and `M i j = 0` whenever
`3 ≤ i` or `3 ≤ j`). -/
def skewThreeSubspace (R : Type*) [Ring R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier :=
    {M | (∀ i : Fin n, M i i = 0) ∧ (∀ i j : Fin n, M j i = -M i j) ∧
         (∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → M i j = 0)}
  add_mem' {A B} hA hB :=
    ⟨fun i ↦ by simp [hA.1 i, hB.1 i],
     fun i j ↦ by
       change A j i + B j i = -(A i j + B i j); rw [hA.2.1 i j, hB.2.1 i j]; abel,
     fun i j hij ↦ by simp [hA.2.2 i j hij, hB.2.2 i j hij]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  smul_mem' c {A} hA :=
    ⟨fun i ↦ by simp [hA.1 i], fun i j ↦ by simp [hA.2.1 i j],
     fun i j hij ↦ by simp [hA.2.2 i j hij]⟩

/-- Definitional unfolding of `Matrix.skewThreeSubspace`. -/
theorem skewThreeSubspace_def (R : Type*) [Ring R] (n : ℕ) :
    skewThreeSubspace R n =
      { carrier :=
          {M | (∀ i : Fin n, M i i = 0) ∧ (∀ i j : Fin n, M j i = -M i j) ∧
               (∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → M i j = 0)}
        add_mem' := fun {A B} hA hB ↦
          ⟨fun i ↦ by simp [hA.1 i, hB.1 i],
           fun i j ↦ by
             change A j i + B j i = -(A i j + B i j); rw [hA.2.1 i j, hB.2.1 i j]; abel,
           fun i j hij ↦ by simp [hA.2.2 i j hij, hB.2.2 i j hij]⟩
        zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
        smul_mem' := fun c {A} hA ↦
          ⟨fun i ↦ by simp [hA.1 i], fun i j ↦ by simp [hA.2.1 i j],
           fun i j hij ↦ by simp [hA.2.2 i j hij]⟩ } := by rfl

/-- Membership characterization for `Matrix.skewThreeSubspace`. -/
@[simp, grind =]
theorem mem_skewThreeSubspace_iff {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ skewThreeSubspace R n ↔
      (∀ i : Fin n, M i i = 0) ∧ (∀ i j : Fin n, M j i = -M i j) ∧
      (∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → M i j = 0) := by rfl

/-- Every matrix in `Matrix.skewThreeSubspace` has rank at most `2`, over any field (including
characteristic `2`). -/
theorem rank_le_two_of_mem_skewThreeSubspace {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ∈ skewThreeSubspace K n) :
    M.rank ≤ 2 := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro r c
  by_cases hrc : (∃ k : Fin 3, 3 ≤ (r k : ℕ)) ∨ (∃ k : Fin 3, 3 ≤ (c k : ℕ))
  · rcases hrc with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Matrix.det_eq_zero_of_row_eq_zero k fun l ↦ hM.2.2 (r k) (c l) (Or.inl hk)
    · exact Matrix.det_eq_zero_of_column_eq_zero k fun l ↦ hM.2.2 (r l) (c k) (Or.inr hk)
  · push Not at hrc
    have hn : 3 ≤ n := by
      by_contra hlt
      have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective r r.inj'
      simp only [Fintype.card_fin] at hcard; omega
    let pR := Equiv.ofBijective (fun k : Fin 3 ↦ (⟨(r k : ℕ), hrc.1 k⟩ : Fin 3))
      (Finite.injective_iff_bijective.mp fun a b h ↦ r.inj' (Fin.ext (Fin.mk.inj h)))
    let pC := Equiv.ofBijective (fun k : Fin 3 ↦ (⟨(c k : ℕ), hrc.2 k⟩ : Fin 3))
      (Finite.injective_iff_bijective.mp fun a b h ↦ c.inj' (Fin.ext (Fin.mk.inj h)))
    let M3 : Matrix (Fin 3) (Fin 3) K := M.submatrix (Fin.castLE hn) (Fin.castLE hn)
    have hsub : M.submatrix r c = (M3.submatrix pR id).submatrix id pC := by ext a b; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute, Matrix.det_fin_three]
    have h00 : M3 0 0 = 0 := hM.1 ⟨0, by omega⟩
    have h11 : M3 1 1 = 0 := hM.1 ⟨1, by omega⟩
    have h22 : M3 2 2 = 0 := hM.1 ⟨2, by omega⟩
    have h10 : M3 1 0 = -M3 0 1 := hM.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩
    have h20 : M3 2 0 = -M3 0 2 := hM.2.1 ⟨0, by omega⟩ ⟨2, by omega⟩
    have h21 : M3 2 1 = -M3 1 2 := hM.2.1 ⟨1, by omega⟩ ⟨2, by omega⟩
    rw [h00, h11, h22, h10, h20, h21]; ring

private def skewThreeElem {R : Type*} [Ring R] (n : ℕ) (v : Fin 3 → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then v 0
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -v 0
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then v 1
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then -v 1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then v 2
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then -v 2
    else 0

private lemma skewThreeElem_mem {R : Type*} [Ring R] (n : ℕ) (v : Fin 3 → R) :
    skewThreeElem n v ∈ skewThreeSubspace R n := by
  have hsupp : ∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → skewThreeElem n v i j = 0 := by
    intro i j hij; simp only [skewThreeElem, of_apply]; split_ifs <;> first | rfl | omega
  rw [mem_skewThreeSubspace_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, hsupp⟩
  · simp only [skewThreeElem, of_apply]; split_ifs <;> first | rfl | omega
  · by_cases h3 : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)
    · rw [hsupp i j h3, hsupp j i h3.symm, neg_zero]
    · push Not at h3
      have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
      have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
      simp only [skewThreeElem, of_apply]
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> simp [hi, hj]

/-- For `n ≥ 3` and any field `K`, `Matrix.skewThreeSubspace K n` has dimension `3`. -/
theorem finrank_skewThreeSubspace {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank K (skewThreeSubspace K n) = 3 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let φ : skewThreeSubspace K n ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun M ↦ ![M.val i0 i1, M.val i0 i2, M.val i1 i2]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      invFun := fun v ↦ ⟨skewThreeElem n v, skewThreeElem_mem n v⟩
      left_inv := fun ⟨M, hM⟩ ↦ by
        rcases mem_skewThreeSubspace_iff.mp hM with ⟨hdiag, hskew, hsupp⟩
        ext i j; change skewThreeElem n ![M i0 i1, M i0 i2, M i1 i2] i j = M i j
        simp only [skewThreeElem, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        by_cases hij : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)
        · rw [hsupp i j hij]; split_ifs <;> first | rfl | omega
        · push Not at hij
          have hi : i = i0 ∨ i = i1 ∨ i = i2 := by
            have := hij.1; simp only [Fin.ext_iff, i0, i1, i2]; omega
          have hj : j = i0 ∨ j = i1 ∨ j = i2 := by
            have := hij.2; simp only [Fin.ext_iff, i0, i1, i2]; omega
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            simp [i0, i1, i2, hdiag, hskew i0 i1, hskew i0 i2, hskew i1 i2]
      right_inv := fun v ↦ by ext k; fin_cases k <;> simp [skewThreeElem, i0, i1, i2] }
  rw [φ.finrank_eq, Module.finrank_fin_fun]

/-! ### Left-right equivalence of matrix subspaces -/

private def rectLeftRightEquiv {R : Type*} [CommRing R] {m n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin m) R) (Q : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun M := P.val * M * Q.val
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
  invFun M := (P⁻¹).val * M * (Q⁻¹).val
  left_inv M := by
    calc (P⁻¹).val * (P.val * M * Q.val) * (Q⁻¹).val
        = ((P⁻¹).val * P.val) * M * (Q.val * (Q⁻¹).val) := by simp [Matrix.mul_assoc]
      _ = M := by
        rw [show (P⁻¹).val * P.val = 1 from Units.inv_mul P,
          show Q.val * (Q⁻¹).val = 1 from Units.mul_inv Q, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    calc P.val * ((P⁻¹).val * M * (Q⁻¹).val) * Q.val
        = (P.val * (P⁻¹).val) * M * ((Q⁻¹).val * Q.val) := by simp [Matrix.mul_assoc]
      _ = M := by
        rw [show P.val * (P⁻¹).val = 1 from Units.mul_inv P,
          show (Q⁻¹).val * Q.val = 1 from Units.inv_mul Q, Matrix.one_mul, Matrix.mul_one]

/-- The `R`-linear automorphism `M ↦ P * M * Q` of `Matrix (Fin n) (Fin n) R` induced by
`P, Q ∈ GL (Fin n) R`. -/
def leftRightActionLinearEquiv {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R :=
  rectLeftRightEquiv P Q

/-- Definitional unfolding of `Matrix.leftRightActionLinearEquiv`. -/
theorem leftRightActionLinearEquiv_def {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Matrix.GeneralLinearGroup (Fin n) R) :
    (leftRightActionLinearEquiv P Q : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R) =
      fun M ↦ (P : Matrix (Fin n) (Fin n) R) * M * (Q : Matrix (Fin n) (Fin n) R) := by rfl

/-- Evaluation of `Matrix.leftRightActionLinearEquiv`. -/
@[simp, grind =]
theorem leftRightActionLinearEquiv_apply {R : Type*} [CommRing R] {n : ℕ}
    (P Q : Matrix.GeneralLinearGroup (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    leftRightActionLinearEquiv P Q M =
      (P : Matrix (Fin n) (Fin n) R) * M * (Q : Matrix (Fin n) (Fin n) R) := by rfl

/-- Left-right `GL_n`-equivalence of matrix subspaces: `AreSubspaceEquiv V W` holds if
`W = V.map (leftRightActionLinearEquiv P Q).toLinearMap` for some
`P Q : Matrix.GeneralLinearGroup (Fin n) R`, i.e., `W = {P * M * Q | M ∈ V}`. -/
def AreSubspaceEquiv {R : Type*} [CommRing R] {n : ℕ}
    (V W : Submodule R (Matrix (Fin n) (Fin n) R)) : Prop :=
  ∃ P Q : Matrix.GeneralLinearGroup (Fin n) R,
    W = V.map (leftRightActionLinearEquiv P Q).toLinearMap

/-- Definitional unfolding of `Matrix.AreSubspaceEquiv`. -/
theorem areSubspaceEquiv_def {R : Type*} [CommRing R] {n : ℕ}
    (V W : Submodule R (Matrix (Fin n) (Fin n) R)) :
    AreSubspaceEquiv V W =
      ∃ P Q : Matrix.GeneralLinearGroup (Fin n) R,
        W = V.map (leftRightActionLinearEquiv P Q).toLinearMap := by rfl

/-- Characterization of `Matrix.AreSubspaceEquiv`. -/
@[simp]
theorem areSubspaceEquiv_iff {R : Type*} [CommRing R] {n : ℕ}
    {V W : Submodule R (Matrix (Fin n) (Fin n) R)} :
    AreSubspaceEquiv V W ↔
      ∃ P Q : Matrix.GeneralLinearGroup (Fin n) R,
        W = V.map (leftRightActionLinearEquiv P Q).toLinearMap := by rfl

/-- `Matrix.AreSubspaceEquiv` is reflexive. -/
theorem AreSubspaceEquiv.refl {R : Type*} [CommRing R] {n : ℕ}
    (V : Submodule R (Matrix (Fin n) (Fin n) R)) : AreSubspaceEquiv V V := by
  refine ⟨1, 1, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply,
    Units.val_one, Matrix.one_mul, Matrix.mul_one, exists_eq_right]

/-- `Matrix.AreSubspaceEquiv` is symmetric. -/
theorem AreSubspaceEquiv.symm {R : Type*} [CommRing R] {n : ℕ}
    {V W : Submodule R (Matrix (Fin n) (Fin n) R)} (h : AreSubspaceEquiv V W) :
    AreSubspaceEquiv W V := by
  rcases h with ⟨P, Q, rfl⟩
  refine ⟨P⁻¹, Q⁻¹, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply]
  constructor
  · intro hM
    refine ⟨P.val * M * Q.val, ⟨M, hM, rfl⟩, ?_⟩
    exact (leftRightActionLinearEquiv P Q).left_inv M
  · rintro ⟨_, ⟨N, hN, rfl⟩, rfl⟩
    have hinv : (P⁻¹).val * (P.val * N * Q.val) * (Q⁻¹).val = N :=
      (leftRightActionLinearEquiv P Q).left_inv N
    rwa [hinv]

/-- `Matrix.AreSubspaceEquiv` is transitive. -/
theorem AreSubspaceEquiv.trans {R : Type*} [CommRing R] {n : ℕ}
    {U V W : Submodule R (Matrix (Fin n) (Fin n) R)}
    (h1 : AreSubspaceEquiv U V) (h2 : AreSubspaceEquiv V W) : AreSubspaceEquiv U W := by
  rcases h1 with ⟨P₁, Q₁, rfl⟩
  rcases h2 with ⟨P₂, Q₂, rfl⟩
  refine ⟨P₂ * P₁, Q₁ * Q₂, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply,
    Units.val_mul]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, by simp [Matrix.mul_assoc]⟩
  · rintro ⟨A, hA, rfl⟩; exact ⟨P₁.val * A * Q₁.val, ⟨A, hA, rfl⟩, by simp [Matrix.mul_assoc]⟩

/-- Left-right equivalent matrix subspaces have the same `Module.finrank`. -/
theorem AreSubspaceEquiv.finrank_eq {K : Type*} [Field K] {n : ℕ}
    {V W : Submodule K (Matrix (Fin n) (Fin n) K)} (h : AreSubspaceEquiv V W) :
    Module.finrank K W = Module.finrank K V := by
  rcases h with ⟨P, Q, rfl⟩
  exact LinearEquiv.finrank_map_eq (leftRightActionLinearEquiv P Q) V

/-- Left-right equivalence preserves uniform upper bounds on matrix rank. -/
theorem AreSubspaceEquiv.forall_rank_le {K : Type*} [Field K] {n r : ℕ}
    {V W : Submodule K (Matrix (Fin n) (Fin n) K)} (h : AreSubspaceEquiv V W)
    (hV : ∀ M ∈ V, M.rank ≤ r) : ∀ M ∈ W, M.rank ≤ r := by
  rcases h with ⟨P, Q, rfl⟩
  rintro _ ⟨M, hM, rfl⟩
  simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply]
  rw [Matrix.rank_mul_right_of_isUnit _ Q.isUnit, Matrix.rank_mul_left_of_isUnit P.isUnit]
  exact hV M hM

/-! ### Bounded rank at most `1` classification -/

private lemma det_two_minor_eq_zero_of_rank_le_one {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hA : A.rank ≤ 1)
    {i₀ i₁ : Fin m} {j₀ j₁ : Fin n} (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁) :
    A i₀ j₀ * A i₁ j₁ - A i₀ j₁ * A i₁ j₀ = 0 := by
  let r : Fin 2 ↪ Fin m :=
    ⟨![i₀, i₁], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  let c : Fin 2 ↪ Fin n :=
    ⟨![j₀, j₁], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hdet := (Matrix.rank_le_iff_forall_det_submatrix_eq_zero (p := 1)).mp hA r c
  rwa [Matrix.det_fin_two] at hdet

private lemma exists_rect_equiv_of_rank_le_one {K : Type*} [Field K] {m n : ℕ}
    (V : Submodule K (Matrix (Fin m) (Fin n) K)) (hrank : ∀ M ∈ V, M.rank ≤ 1) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin m) K) (Q : Matrix.GeneralLinearGroup (Fin n) K),
      (∀ M ∈ V.map (rectLeftRightEquiv P Q).toLinearMap,
        ∀ i : Fin m, ∀ j : Fin n, 1 ≤ (i : ℕ) → M i j = 0) ∨
      (∀ M ∈ V.map (rectLeftRightEquiv P Q).toLinearMap,
        ∀ i : Fin m, ∀ j : Fin n, 1 ≤ (j : ℕ) → M i j = 0) := by
  by_cases hzero : ∀ M ∈ V, M = 0
  · refine ⟨1, 1, Or.inl ?_⟩
    rintro _ ⟨M, hM, rfl⟩ i j _; simp [rectLeftRightEquiv, hzero M hM]
  · push Not at hzero
    rcases hzero with ⟨M₀, hM₀_mem, hM₀_ne⟩
    have hm_pos : 1 ≤ m := by
      by_contra h; obtain rfl : m = 0 := by omega
      exact hM₀_ne (Matrix.ext fun i ↦ i.elim0)
    have hn_pos : 1 ≤ n := by
      by_contra h; obtain rfl : n = 0 := by omega
      exact hM₀_ne (Matrix.ext fun _ j ↦ j.elim0)
    have hM₀_rank : M₀.rank = 1 := by
      have hle := hrank M₀ hM₀_mem
      have hne0 : M₀.rank ≠ 0 := by
        intro hr0
        have hd := (Matrix.rank_le_iff_forall_det_submatrix_eq_zero (p := 0)).mp hr0.le
        apply hM₀_ne; ext i j
        have h0 := hd ⟨fun _ ↦ i, fun a b _ ↦ Fin.ext (by omega)⟩
          ⟨fun _ ↦ j, fun a b _ ↦ Fin.ext (by omega)⟩
        rwa [Matrix.det_fin_one] at h0
      omega
    obtain ⟨X, Y, hX, hY, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm M₀
    rw [hM₀_rank] at hXY
    let P : Matrix.GeneralLinearGroup (Fin m) K := hX.unit
    let Q : Matrix.GeneralLinearGroup (Fin n) K := hY.unit
    refine ⟨P, Q, ?_⟩
    let W := V.map (rectLeftRightEquiv P Q).toLinearMap
    have hW_rank : ∀ A ∈ W, A.rank ≤ 1 := by
      rintro _ ⟨M, hM, rfl⟩; change (P.val * M * Q.val).rank ≤ 1
      rw [Matrix.rank_mul_right_of_isUnit _ Q.isUnit, Matrix.rank_mul_left_of_isUnit P.isUnit]
      exact hrank M hM
    let E₀ : Matrix (Fin m) (Fin n) K := Matrix.rankNormalForm K m n 1
    have hE₀_mem : E₀ ∈ W := ⟨M₀, hM₀_mem, hXY⟩
    let i0 : Fin m := ⟨0, hm_pos⟩
    let j0 : Fin n := ⟨0, hn_pos⟩
    have hW_vanish11 : ∀ A ∈ W, ∀ i : Fin m, ∀ j : Fin n,
        1 ≤ (i : ℕ) → 1 ≤ (j : ℕ) → A i j = 0 := by
      intro A hA i j hi hj
      have hi_ne : i0 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i0] at this; omega
      have hj_ne : j0 ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [j0] at this; omega
      have h1 := det_two_minor_eq_zero_of_rank_le_one (hW_rank A hA) hi_ne hj_ne
      have h2 := det_two_minor_eq_zero_of_rank_le_one (hW_rank (E₀ + A) (W.add_mem hE₀_mem hA))
        hi_ne hj_ne
      have e00 : (E₀ + A) i0 j0 = 1 + A i0 j0 := by simp [E₀, i0, j0]
      have e0j : (E₀ + A) i0 j = A i0 j := by
        change E₀ i0 j + A i0 j = _; simp [E₀, i0, show 0 ≠ (j : ℕ) by omega]
      have ei0 : (E₀ + A) i j0 = A i j0 := by
        change E₀ i j0 + A i j0 = _; simp [E₀, j0, show (i : ℕ) ≠ 0 by omega]
      have eij : (E₀ + A) i j = A i j := by
        change E₀ i j + A i j = _; simp [E₀, show ¬ (i : ℕ) < 1 by omega]
      rw [e00, e0j, ei0, eij] at h2
      linear_combination h2 - h1
    by_cases hrow : ∀ A ∈ W, ∀ i : Fin m, ∀ j : Fin n, 1 ≤ (i : ℕ) → A i j = 0
    · exact Or.inl hrow
    · right; push Not at hrow
      rcases hrow with ⟨C, hC_mem, i₁, j₁, hi₁, hCij₁⟩
      have hj₁_eq : j₁ = j0 := Fin.ext (by
        by_contra hj₁_ne
        exact hCij₁ (hW_vanish11 C hC_mem i₁ j₁ hi₁ (by dsimp [j0] at hj₁_ne; omega)))
      subst hj₁_eq
      intro B hB_mem i j hj
      by_cases hi : 1 ≤ (i : ℕ)
      · exact hW_vanish11 B hB_mem i j hi hj
      · obtain rfl : i = i0 := Fin.ext (by dsimp [i0]; omega)
        by_contra hB0j
        have hi₁_ne : i0 ≠ i₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [i0] at this; omega
        have hj_ne : j0 ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp [j0] at this; omega
        have hBm := det_two_minor_eq_zero_of_rank_le_one (hW_rank B hB_mem) hi₁_ne hj_ne
        rw [hW_vanish11 B hB_mem i₁ j hi₁ hj, mul_zero, zero_sub, neg_eq_zero,
          mul_eq_zero] at hBm
        have hBi₁0 : B i₁ j0 = 0 := hBm.resolve_left hB0j
        have hCm := det_two_minor_eq_zero_of_rank_le_one (hW_rank C hC_mem) hi₁_ne hj_ne
        rw [hW_vanish11 C hC_mem i₁ j hi₁ hj, mul_zero, zero_sub, neg_eq_zero,
          mul_eq_zero] at hCm
        have hC0j : C i0 j = 0 := hCm.resolve_right hCij₁
        let D : Matrix (Fin m) (Fin n) K :=
          (1 - (B i0 j0 + C i0 j0)) • E₀ + B + C
        have hD_mem : D ∈ W :=
          W.add_mem (W.add_mem (W.smul_mem _ hE₀_mem) hB_mem) hC_mem
        have hDm := det_two_minor_eq_zero_of_rank_le_one (hW_rank D hD_mem) hi₁_ne hj_ne
        have hD00 : D i0 j0 = 1 := by
          change (1 - (B i0 j0 + C i0 j0)) * E₀ i0 j0 + B i0 j0 + C i0 j0 = 1
          simp [E₀, i0, j0]; ring
        have hD0j : D i0 j = B i0 j := by
          change (1 - (B i0 j0 + C i0 j0)) * E₀ i0 j + B i0 j + C i0 j = _
          simp [E₀, i0, hC0j, show 0 ≠ (j : ℕ) by omega]
        have hDi₁0 : D i₁ j0 = C i₁ j0 := by
          change (1 - (B i0 j0 + C i0 j0)) * E₀ i₁ j0 + B i₁ j0 + C i₁ j0 = _
          simp [E₀, j0, hBi₁0, show (i₁ : ℕ) ≠ 0 by omega]
        have hDi₁j : D i₁ j = 0 := by
          change (1 - (B i0 j0 + C i0 j0)) * E₀ i₁ j + B i₁ j + C i₁ j = 0
          simp [E₀, hW_vanish11 B hB_mem i₁ j hi₁ hj, hW_vanish11 C hC_mem i₁ j hi₁ hj,
            show ¬ (i₁ : ℕ) < 1 by omega]
        rw [hD00, hD0j, hDi₁0, hDi₁j, mul_zero, zero_sub, neg_eq_zero] at hDm
        exact mul_ne_zero hB0j hCij₁ hDm

/-- Classification of linear subspaces of matrices of rank at most `1` (Westwick; Atkinson–Lloyd):
over any field `K`, every subspace `V ≤ Matrix (Fin n) (Fin n) K` all of whose elements have rank
at most `1` is `GL_n × GL_n`-equivalent to a subspace of `compressionSubspace K n 1 0` or of
`compressionSubspace K n 0 1`. -/
theorem exists_areSubspaceEquiv_le_compressionSubspace_of_rank_le_one
    {K : Type*} [Field K] {n : ℕ} (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 1) :
    ∃ W : Submodule K (Matrix (Fin n) (Fin n) K),
      AreSubspaceEquiv V W ∧
        (W ≤ compressionSubspace K n 1 0 ∨ W ≤ compressionSubspace K n 0 1) := by
  obtain ⟨P, Q, hPQ⟩ := exists_rect_equiv_of_rank_le_one V hrank
  refine ⟨V.map (leftRightActionLinearEquiv P Q).toLinearMap, ⟨P, Q, rfl⟩, ?_⟩
  change V.map (rectLeftRightEquiv P Q).toLinearMap ≤ _ ∨
    V.map (rectLeftRightEquiv P Q).toLinearMap ≤ _
  rcases hPQ with h1 | h2
  · exact Or.inl fun M hM i j hi _ ↦ h1 M hM i j hi
  · exact Or.inr fun M hM i j _ hj ↦ h2 M hM i j hj

/-! ### Non-vacuity and sharpness separation witnesses -/

/-- Every nonzero matrix in `Matrix.skewThreeSubspace K 3` has exact rank `2` over any field
`K`. -/
theorem rank_eq_two_of_mem_skewThreeSubspace_of_ne_zero {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hM : M ∈ skewThreeSubspace K 3) (hM_ne : M ≠ 0) :
    M.rank = 2 := by
  have hle : M.rank ≤ 2 := rank_le_two_of_mem_skewThreeSubspace hM
  rcases mem_skewThreeSubspace_iff.mp hM with ⟨hdiag, hskew, _⟩
  have hge : 2 ≤ M.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    by_cases h01 : M 0 1 ≠ 0
    · refine ⟨⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩,
        ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩, ?_⟩
      rw [Matrix.det_fin_two]; change M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0
      rw [hdiag 0, hdiag 1, hskew 0 1]; ring_nf; exact pow_ne_zero 2 h01
    · by_cases h02 : M 0 2 ≠ 0
      · refine ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩,
          ⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩, ?_⟩
        rw [Matrix.det_fin_two]; change M 0 0 * M 2 2 - M 0 2 * M 2 0 ≠ 0
        rw [hdiag 0, hdiag 2, hskew 0 2]; ring_nf; exact pow_ne_zero 2 h02
      · push Not at h01 h02
        have h12 : M 1 2 ≠ 0 := by
          intro h12; apply hM_ne; ext i j
          fin_cases i <;> fin_cases j <;>
            simp [hdiag 0, hdiag 1, hdiag 2, h01, h02, h12, hskew 0 1, hskew 0 2, hskew 1 2]
        refine ⟨⟨![1, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩,
          ⟨![1, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩, ?_⟩
        rw [Matrix.det_fin_two]; change M 1 1 * M 2 2 - M 1 2 * M 2 1 ≠ 0
        rw [hdiag 1, hdiag 2, hskew 1 2]; ring_nf; exact pow_ne_zero 2 h12
  omega

/-- Over any field `K`, `Matrix.skewThreeSubspace K 3` is not `GL_3 × GL_3`-equivalent to a
subspace of `compressionSubspace K 3 2 0`, `compressionSubspace K 3 0 2`, or
`compressionSubspace K 3 1 1`. -/
theorem not_areSubspaceEquiv_skewThreeSubspace_le_compression {K : Type*} [Field K]
    {W : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (hEq : AreSubspaceEquiv (skewThreeSubspace K 3) W) :
    ¬ W ≤ compressionSubspace K 3 2 0 ∧
    ¬ W ≤ compressionSubspace K 3 0 2 ∧
    ¬ W ≤ compressionSubspace K 3 1 1 := by
  have hdimW : Module.finrank K W = 3 :=
    hEq.finrank_eq.trans (finrank_skewThreeSubspace (by omega))
  have hrankW : ∀ M ∈ W, M ≠ 0 → M.rank = 2 := by
    rcases hEq with ⟨P, Q, rfl⟩
    rintro _ ⟨A, hA, rfl⟩ hne
    have hAne : A ≠ 0 := fun h0 ↦ hne (by simp [h0])
    simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply]
    rw [Matrix.rank_mul_right_of_isUnit _ Q.isUnit, Matrix.rank_mul_left_of_isUnit P.isUnit]
    exact rank_eq_two_of_mem_skewThreeSubspace_of_ne_zero hA hAne
  rcases hEq with ⟨P, Q, hW_eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hsub
    have hu : (Pi.single (2 : Fin 3) (1 : K) ᵥ* P.val) ≠ 0 := fun h0 ↦ by
      have h1 : (Pi.single (2 : Fin 3) (1 : K) ᵥ* P.val) ᵥ* (P⁻¹).val = 0 := by
        rw [h0, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, show P.val * (P⁻¹).val = 1 from Units.mul_inv P,
        Matrix.vecMul_one] at h1
      have h2 := congrFun h1 (2 : Fin 3); simp at h2
    have hA_vecMul : ∀ A ∈ skewThreeSubspace K 3,
        (Pi.single (2 : Fin 3) (1 : K) ᵥ* P.val) ᵥ* A = 0 := by
      intro A hA
      have hM : P.val * A * Q.val ∈ compressionSubspace K 3 2 0 :=
        hsub (by rw [hW_eq]; exact ⟨A, hA, rfl⟩)
      have hrow2 : Pi.single (2 : Fin 3) (1 : K) ᵥ* (P.val * A * Q.val) = 0 := by
        ext j
        simp [Matrix.vecMul, dotProduct, Pi.single_apply, hM 2 j (by simp) (Nat.zero_le _)]
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hrow2
      have hq := congrArg (fun v ↦ v ᵥ* (Q⁻¹).val) hrow2
      rw [Matrix.vecMul_vecMul, show Q.val * (Q⁻¹).val = 1 from Units.mul_inv Q,
        Matrix.vecMul_one, Matrix.zero_vecMul] at hq
      exact hq
    let u := Pi.single (2 : Fin 3) (1 : K) ᵥ* P.val
    have h01 := hA_vecMul _ (skewThreeElem_mem 3 ![1, 0, 0])
    have h02 := hA_vecMul _ (skewThreeElem_mem 3 ![0, 1, 0])
    have hu0 : u 0 = 0 := by
      have := congrFun h01 1
      simpa [u, Matrix.vecMul, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    have hu1 : u 1 = 0 := by
      have := congrFun h01 0
      simpa [u, Matrix.vecMul, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    have hu2 : u 2 = 0 := by
      have := congrFun h02 0
      simpa [u, Matrix.vecMul, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    exact hu (funext fun i ↦ by fin_cases i <;> assumption)
  · intro hsub
    have hv : (Q.val *ᵥ Pi.single (2 : Fin 3) (1 : K)) ≠ 0 := fun h0 ↦ by
      have h1 : (Q⁻¹).val *ᵥ (Q.val *ᵥ Pi.single (2 : Fin 3) (1 : K)) = 0 := by
        rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, show (Q⁻¹).val * Q.val = 1 from Units.inv_mul Q,
        Matrix.one_mulVec] at h1
      have h2 := congrFun h1 (2 : Fin 3); simp at h2
    have hA_mulVec : ∀ A ∈ skewThreeSubspace K 3,
        A *ᵥ (Q.val *ᵥ Pi.single (2 : Fin 3) (1 : K)) = 0 := by
      intro A hA
      have hM : P.val * A * Q.val ∈ compressionSubspace K 3 0 2 :=
        hsub (by rw [hW_eq]; exact ⟨A, hA, rfl⟩)
      have hcol2 : (P.val * A * Q.val) *ᵥ Pi.single (2 : Fin 3) (1 : K) = 0 := by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, hM i 2 (Nat.zero_le _) (by simp)]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hcol2
      have hp := congrArg (fun v ↦ (P⁻¹).val *ᵥ v) hcol2
      rw [Matrix.mulVec_mulVec, show (P⁻¹).val * P.val = 1 from Units.inv_mul P,
        Matrix.one_mulVec, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec] at hp
      exact hp
    let v := Q.val *ᵥ Pi.single (2 : Fin 3) (1 : K)
    have h01 := hA_mulVec _ (skewThreeElem_mem 3 ![1, 0, 0])
    have h02 := hA_mulVec _ (skewThreeElem_mem 3 ![0, 1, 0])
    have hv0 : v 0 = 0 := by
      have := congrFun h01 1
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    have hv1 : v 1 = 0 := by
      have := congrFun h01 0
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    have hv2 : v 2 = 0 := by
      have := congrFun h02 0
      simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, skewThreeElem] using this
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · intro hsub
    let φ : W →ₗ[K] (Fin 2 → K) :=
      { toFun := fun M ↦ ![M.val 0 1, M.val 0 2]
        map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
        map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl }
    have hker : LinearMap.ker φ ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [hdimW, Module.finrank_fin_fun]; omega
    obtain ⟨⟨M, hM⟩, hM_ker, hM_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hM0 : M ≠ 0 := fun h0 ↦ hM_ne (Subtype.ext h0)
    have hM_comp : M ∈ compressionSubspace K 3 0 1 := by
      have hM11 := hsub hM
      have h01 : M 0 1 = 0 := congrFun (LinearMap.mem_ker.mp hM_ker) 0
      have h02 : M 0 2 = 0 := congrFun (LinearMap.mem_ker.mp hM_ker) 1
      intro i j _ hj
      by_cases hi0 : (i : ℕ) = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        rcases show j = 1 ∨ j = 2 by simp only [Fin.ext_iff]; omega with rfl | rfl
        · exact h01
        · exact h02
      · exact hM11 i j (by omega) hj
    have hle1 : M.rank ≤ 1 := (rank_le_add_of_mem_compressionSubspace hM_comp).trans (by omega)
    have heq2 : M.rank = 2 := hrankW M hM hM0
    omega

/-- Separation witness over `ℚ`: `Matrix.skewThreeSubspace ℚ 3` cannot be transformed by
`GL_3(ℚ) × GL_3(ℚ)` into a subspace of `compressionSubspace ℚ 3 2 0`,
`compressionSubspace ℚ 3 0 2`, or `compressionSubspace ℚ 3 1 1`. -/
theorem not_areSubspaceEquiv_le_compression_of_skewThreeSubspace_rat
    {W : Submodule ℚ (Matrix (Fin 3) (Fin 3) ℚ)}
    (hEq : AreSubspaceEquiv (skewThreeSubspace ℚ 3) W) :
    ¬ W ≤ compressionSubspace ℚ 3 2 0 ∧
    ¬ W ≤ compressionSubspace ℚ 3 0 2 ∧
    ¬ W ≤ compressionSubspace ℚ 3 1 1 :=
  not_areSubspaceEquiv_skewThreeSubspace_le_compression hEq

end Matrix

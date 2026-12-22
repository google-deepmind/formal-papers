module

public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inclusion Matrices and Gottlieb's Full-Rank Theorem

This module develops the theory of subset inclusion matrices on Johnson slices `Johnson.Slice α r`
and proves Gottlieb's full-rank theorem over fields of characteristic zero, together with Kneser
complement invertibility and concrete sharpness witnesses:

1. **Inclusion matrices and composition law**: `Finset.inclusionMatrix α R r l` (whose `(S, A)`
   entry is `1` if `S ⊆ A` and `0` otherwise), ring-homomorphism functoriality, vanishing for
   `l < r`, identity on the diagonal `r = l`, and the multiplicative composition identity
   `inclusionMatrix α R s r * inclusionMatrix α R r l = ((l - s).choose (r - s) : R) •
   inclusionMatrix α R s l`.
2. **Complement bijection and transpose symmetry**: `Finset.sliceComplEquiv` identifying `r`-subsets
   with `(n - r)`-subsets via `A ↦ Aᶜ`, showing that reindexing `inclusionMatrix α R r l` by
   complements yields `(inclusionMatrix α R (n - l) (n - r))ᵀ` and preserves matrix rank over any
   field.
3. **Kneser matrix invertibility**: `Finset.kneserMatrix α R r` (disjointness indicator on
   `r`-subsets), spectral injectivity of `Johnson.kneserOp r` via `Johnson.harmonicProj` for
   `1 ≤ r` and `2 * r ≤ n`, determinant nonvanishing over `ℝ` and `ℚ`, and transfer to
   invertibility of both `kneserMatrix α F r` and the complementary inclusion matrix
   `inclusionMatrix α F r (n - r)` over any `[Field F] [CharZero F]`.
4. **Gottlieb's full-rank theorem**: row linear independence
   (`Finset.linearIndependent_inclusionMatrix_rows`) for `r ≤ l` with `r + l ≤ n` by induction on
   `n` via Pascal splitting on `Fin (m + 1)`, yielding the exact rank formula
   `Finset.inclusionMatrix_rank` (`min (n.choose r) (n.choose l)`) for all `r ≤ l ≤ n` over any
   `[Field F] [CharZero F]`.
5. **Non-vacuity and characteristic-zero sharpness witnesses**: concrete rank evaluations over `ℚ`
   (`n = 4, r = 1, l = 2`, rank `4`) and over `ZMod 2` (`n = 3, r = 1, l = 2`, rank `2 < 3`).

All results are proved under standard Lean axioms.

## Main declarations

- `Finset.inclusionMatrix`, `Finset.inclusionMatrix_def`, `Finset.inclusionMatrix_apply`,
  `Finset.inclusionMatrix_map`, `Finset.inclusionMatrix_eq_zero_of_lt`,
  `Finset.inclusionMatrix_self`, `Finset.inclusionMatrix_mul_inclusionMatrix`: inclusion matrices
  and their basic algebraic identities.
- `Finset.sliceComplEquiv`, `Finset.coe_sliceComplEquiv`, `Finset.coe_sliceComplEquiv_symm`,
  `Finset.inclusionMatrix_compl_submatrix`, `Finset.inclusionMatrix_rank_compl`: complement
  symmetry and rank invariance.
- `Finset.kneserMatrix`, `Finset.kneserMatrix_def`, `Finset.kneserMatrix_apply`,
  `Finset.kneserMatrix_map`, `Finset.inclusionMatrix_compl_submatrix_eq_kneserMatrix`,
  `Finset.isUnit_kneserMatrix`, `Finset.isUnit_inclusionMatrix_compl`,
  `Finset.linearIndependent_inclusionMatrix_compl_rows`: Kneser matrix and complementary
  invertibility over characteristic-zero fields.
- `Finset.linearIndependent_inclusionMatrix_rows`, `Finset.inclusionMatrix_rank_eq_of_le`,
  `Finset.inclusionMatrix_rank`, `Finset.finrank_span_inclusionMatrix_rows`: Gottlieb's full-rank
  theorem.
- `Finset.inclusionMatrix_rank_fin_four_rat`, `Finset.inclusionMatrix_rank_fin_three_zmod_two`,
  `Finset.inclusionMatrix_rank_fin_three_zmod_two_lt`: non-vacuity and sharpness witnesses.

## References

* Omran Ahmadi, Hassan Norouzi, *A Polynomial Improvement of Naslund--Sawin Bound for
  Sunflower-Free Families Using Triangular Tensors*, arXiv:2606.30593 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Finset

open Johnson
open scoped Matrix

/-! ### 1. Inclusion matrices and algebraic identities -/

section InclusionMatrix

/-- The `(r, l)`-inclusion matrix of `α` over `R`, indexed by `r`-element and `l`-element
subsets of `α`, with `(S, A)` entry `1` if `S ⊆ A` and `0` otherwise. -/
def inclusionMatrix (α R : Type*) [DecidableEq α] [Zero R] [One R] (r l : ℕ) :
    Matrix (Johnson.Slice α r) (Johnson.Slice α l) R :=
  Matrix.of fun S A ↦ if S.val ⊆ A.val then 1 else 0

/-- Definitional unfolding of `Finset.inclusionMatrix`. -/
theorem inclusionMatrix_def (α R : Type*) [DecidableEq α] [Zero R] [One R] (r l : ℕ) :
    inclusionMatrix α R r l = Matrix.of fun S A ↦ if S.val ⊆ A.val then (1 : R) else 0 := by rfl

/-- Entrywise evaluation of `Finset.inclusionMatrix`. -/
@[simp]
theorem inclusionMatrix_apply {α R : Type*} [DecidableEq α] [Zero R] [One R] {r l : ℕ}
    (S : Johnson.Slice α r) (A : Johnson.Slice α l) :
    inclusionMatrix α R r l S A = if S.val ⊆ A.val then 1 else 0 := by rfl

/-- Mapping a ring homomorphism entrywise across `Finset.inclusionMatrix` yields the inclusion
matrix over the target ring. -/
@[simp]
theorem inclusionMatrix_map {α R S : Type*} [DecidableEq α]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (r l : ℕ) :
    (inclusionMatrix α R r l).map f = inclusionMatrix α S r l := by
  ext A B
  simp only [Matrix.map_apply, inclusionMatrix_apply]
  split_ifs <;> simp

/-- When `l < r`, no `r`-subset can be contained in an `l`-subset, so `inclusionMatrix α R r l`
is the zero matrix. -/
theorem inclusionMatrix_eq_zero_of_lt {α R : Type*} [DecidableEq α] [Zero R] [One R]
    {r l : ℕ} (hlr : l < r) :
    inclusionMatrix α R r l = 0 := by
  ext S A
  simp only [inclusionMatrix_apply, Matrix.zero_apply]
  have hnot : ¬ S.val ⊆ A.val := fun hSA ↦ by
    have hcard := card_le_card hSA
    rw [S.property, A.property] at hcard
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- On the diagonal `r = l`, `inclusionMatrix α R r r` is the identity matrix. -/
@[simp]
theorem inclusionMatrix_self (α R : Type*) [DecidableEq α] [Zero R] [One R] (r : ℕ) :
    inclusionMatrix α R r r = 1 := by
  ext S A
  simp only [inclusionMatrix_apply, Matrix.one_apply]
  by_cases hSA : S = A
  · subst hSA
    simp
  · have hnot : ¬ S.val ⊆ A.val := fun hsub ↦
      hSA (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [S.property, A.property])))
    simp [hSA, hnot]

/-- Composition law for inclusion matrices: for `s ≤ r`,
`inclusionMatrix α R s r * inclusionMatrix α R r l = ((l - s).choose (r - s) : R) •
inclusionMatrix α R s l`. -/
theorem inclusionMatrix_mul_inclusionMatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [Semiring R] {s r l : ℕ} (hsr : s ≤ r) :
    inclusionMatrix α R s r * inclusionMatrix α R r l =
      ((l - s).choose (r - s) : R) • inclusionMatrix α R s l := by
  ext S A
  simp only [Matrix.mul_apply, inclusionMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ B : Johnson.Slice α r,
      (if S.val ⊆ B.val then (1 : R) else 0) * (if B.val ⊆ A.val then (1 : R) else 0) =
        if S.val ⊆ B.val ∧ B.val ⊆ A.val then 1 else 0 := fun B ↦ by
    by_cases hSB : S.val ⊆ B.val <;> by_cases hBA : B.val ⊆ A.val <;> simp [hSB, hBA]
  simp_rw [hterm]
  by_cases hSA : S.val ⊆ A.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hSA h), mul_one, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
    have hcard := Johnson.card_slice_filter_subset hSA r
    rw [S.property, A.property, ite_eq_left_iff.mpr (fun h ↦ absurd hsr h)] at hcard
    rw [hcard]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSA), mul_zero]
    exact sum_eq_zero fun B _ ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans h.2) hSA)

end InclusionMatrix

/-! ### 2. Complement bijection and transpose symmetry -/

section ComplementSymmetry

/-- Complement bijection between `k`-subsets and `(Fintype.card α - k)`-subsets of `α`,
defined when `k ≤ Fintype.card α`. -/
def sliceComplEquiv (α : Type*) [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : k ≤ Fintype.card α) :
    Johnson.Slice α k ≃ Johnson.Slice α (Fintype.card α - k) where
  toFun A := ⟨A.valᶜ, by rw [card_compl, A.property]⟩
  invFun B := ⟨B.valᶜ, by rw [card_compl, B.property]; omega⟩
  left_inv A := Subtype.ext (compl_compl A.val)
  right_inv B := Subtype.ext (compl_compl B.val)

/-- The underlying `Finset` of `sliceComplEquiv α hk A` is `A.1ᶜ`. -/
@[simp]
theorem coe_sliceComplEquiv {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : k ≤ Fintype.card α) (A : Johnson.Slice α k) :
    (sliceComplEquiv α hk A).val = A.valᶜ := by rfl

/-- The underlying `Finset` of `(sliceComplEquiv α hk).symm B` is `B.1ᶜ`. -/
@[simp]
theorem coe_sliceComplEquiv_symm {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : k ≤ Fintype.card α) (B : Johnson.Slice α (Fintype.card α - k)) :
    ((sliceComplEquiv α hk).symm B).val = B.valᶜ := by rfl

/-- Complementing both row and column indices identifies `inclusionMatrix α R r l` with the
transpose of `inclusionMatrix α R (n - l) (n - r)`. -/
theorem inclusionMatrix_compl_submatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [Zero R] [One R] {r l : ℕ} (hr : r ≤ Fintype.card α) (hl : l ≤ Fintype.card α) :
    (inclusionMatrix α R r l).submatrix
        (sliceComplEquiv α hr).symm (sliceComplEquiv α hl).symm =
      (inclusionMatrix α R (Fintype.card α - l) (Fintype.card α - r))ᵀ := by
  ext S A
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, inclusionMatrix_apply,
    coe_sliceComplEquiv_symm, compl_subset_compl]

/-- Over any field, `inclusionMatrix α F r l` and `inclusionMatrix α F (n - l) (n - r)` have the
same rank whenever `r ≤ n` and `l ≤ n`. -/
theorem inclusionMatrix_rank_compl {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    {r l : ℕ} (hr : r ≤ Fintype.card α) (hl : l ≤ Fintype.card α) :
    (inclusionMatrix α F r l).rank =
      (inclusionMatrix α F (Fintype.card α - l) (Fintype.card α - r)).rank := by
  rw [← Matrix.rank_transpose (inclusionMatrix α F (Fintype.card α - l) (Fintype.card α - r)),
    ← inclusionMatrix_compl_submatrix hr hl, Matrix.rank_submatrix]

end ComplementSymmetry

/-! ### 3. Kneser matrix and complementary invertibility -/

section KneserInvertibility

/-- The Kneser disjointness matrix on `Johnson.Slice α r` over `R`, with `(A, B)` entry `1` if
`Disjoint A B` and `0` otherwise. -/
def kneserMatrix (α R : Type*) [DecidableEq α] [Zero R] [One R] (r : ℕ) :
    Matrix (Johnson.Slice α r) (Johnson.Slice α r) R :=
  Matrix.of fun A B ↦ if Disjoint A.val B.val then 1 else 0

/-- Definitional unfolding of `Finset.kneserMatrix`. -/
theorem kneserMatrix_def (α R : Type*) [DecidableEq α] [Zero R] [One R] (r : ℕ) :
    kneserMatrix α R r = Matrix.of fun A B ↦ if Disjoint A.val B.val then (1 : R) else 0 := by rfl

/-- Entrywise evaluation of `Finset.kneserMatrix`. -/
@[simp]
theorem kneserMatrix_apply {α R : Type*} [DecidableEq α] [Zero R] [One R] {r : ℕ}
    (A B : Johnson.Slice α r) :
    kneserMatrix α R r A B = if Disjoint A.val B.val then 1 else 0 := by rfl

/-- Mapping a ring homomorphism entrywise across `Finset.kneserMatrix` yields the Kneser matrix
over the target ring. -/
@[simp]
theorem kneserMatrix_map {α R S : Type*} [DecidableEq α]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (r : ℕ) :
    (kneserMatrix α R r).map f = kneserMatrix α S r := by
  ext A B
  simp only [Matrix.map_apply, kneserMatrix_apply]
  split_ifs <;> simp

/-- Reindexing the columns of `inclusionMatrix α R r (n - r)` by `sliceComplEquiv` yields
`kneserMatrix α R r`. -/
theorem inclusionMatrix_compl_submatrix_eq_kneserMatrix {α R : Type*} [Fintype α] [DecidableEq α]
    [Zero R] [One R] {r : ℕ} (hr : r ≤ Fintype.card α) :
    (inclusionMatrix α R r (Fintype.card α - r)).submatrix id (sliceComplEquiv α hr) =
      kneserMatrix α R r := by
  ext S A
  simp only [Matrix.submatrix_apply, id_eq, inclusionMatrix_apply, coe_sliceComplEquiv,
    kneserMatrix_apply, subset_compl_iff_disjoint_right]

section SpectralInjectivity

open scoped RealInnerProductSpace

private lemma kneserOp_injective {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    Function.Injective (Johnson.kneserOp (α := α) r) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hproj_zero : ∀ j ≤ r, Johnson.harmonicProj r j v = 0 := by
    intro j hj
    have hinner : ⟪Johnson.harmonicProj r j v, Johnson.kneserOp r v⟫ = 0 := by
      rw [hv, inner_zero_right]
    have hexp : ⟪Johnson.harmonicProj r j v, Johnson.kneserOp r v⟫ =
        (-1 : ℝ) ^ j * ((Fintype.card α - r - j).choose (r - j) : ℝ) *
          ‖Johnson.harmonicProj r j v‖ ^ 2 := by
      conv_lhs => rhs; rw [← Johnson.sum_harmonicProj_eq r v]
      rw [map_sum, inner_sum, sum_eq_single j]
      · rw [Johnson.kneserOp_apply_of_mem_harmonicSubspace hr h2r hj
            (Johnson.harmonicProj_mem r j v),
          inner_smul_right, real_inner_self_eq_norm_sq]
      · intro i hi hij
        have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [Johnson.kneserOp_apply_of_mem_harmonicSubspace hr h2r hir
            (Johnson.harmonicProj_mem r i v),
          inner_smul_right,
          Johnson.harmonicSubspace_orthogonal hj hir (Ne.symm hij)
            (Johnson.harmonicProj_mem r j v) (Johnson.harmonicProj_mem r i v),
          mul_zero]
      · intro hjmem
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem
    rw [hexp] at hinner
    have hbinom_pos : (0 : ℝ) < ((Fintype.card α - r - j).choose (r - j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r - j ≤ Fintype.card α - r - j)
    have hcoeff_ne : (-1 : ℝ) ^ j * ((Fintype.card α - r - j).choose (r - j) : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero j (by norm_num)) hbinom_pos.ne'
    have hnorm_sq : ‖Johnson.harmonicProj r j v‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hinner).resolve_left hcoeff_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  rw [← Johnson.sum_harmonicProj_eq r v]
  exact sum_eq_zero fun j hj ↦ hproj_zero j (Nat.lt_succ_iff.mp (mem_range.mp hj))

private lemma kneserMatrix_det_ne_zero_real {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    (kneserMatrix α ℝ r).det ≠ 0 := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hvne, hvmul⟩
  apply hvne
  let w : Johnson.Space α r := WithLp.toLp 2 v
  have hw0 : Johnson.kneserOp r w = 0 := by
    ext A
    rw [Johnson.kneserOp_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hsum : ∑ B : Johnson.Slice α r,
          (if A ≠ B ∧ Disjoint A.val B.val then w B else 0) =
        ((kneserMatrix α ℝ r) *ᵥ v) A := by
      rw [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun B _ ↦ ?_
      rw [kneserMatrix_apply]
      by_cases hd : Disjoint A.val B.val
      · have hne : A ≠ B := by
          rintro rfl
          have hemp : A.val = ∅ := disjoint_self.mp hd
          have hcard := A.property
          rw [hemp, card_empty] at hcard
          omega
        simp [hne, hd, w]
      · simp [hd]
    rw [hsum, hvmul, Pi.zero_apply]
  have hw_zero : w = 0 := kneserOp_injective hr h2r (hw0.trans (map_zero _).symm)
  ext A
  exact congr_fun (congrArg WithLp.ofLp hw_zero) A

end SpectralInjectivity

private lemma kneserMatrix_det_ne_zero_rat {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    (kneserMatrix α ℚ r).det ≠ 0 := by
  intro hdet
  have hreal := congrArg (Rat.castHom ℝ) hdet
  rw [RingHom.map_det, RingHom.mapMatrix_apply, kneserMatrix_map, map_zero] at hreal
  exact kneserMatrix_det_ne_zero_real hr h2r hreal

/-- Over any field `F` of characteristic zero, the Kneser disjointness matrix `kneserMatrix α F r`
is invertible whenever `1 ≤ r` and `2 * r ≤ Fintype.card α`. -/
theorem isUnit_kneserMatrix {α F : Type*} [Fintype α] [DecidableEq α] [Field F] [CharZero F]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    IsUnit (kneserMatrix α F r) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hmap : kneserMatrix α F r = (kneserMatrix α ℚ r).map (Rat.castHom F) :=
    (kneserMatrix_map (Rat.castHom F) r).symm
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Rat.coe_castHom]
  exact Rat.cast_ne_zero.mpr (kneserMatrix_det_ne_zero_rat hr h2r)

/-- Over any field `F` of characteristic zero, the complementary inclusion matrix
`inclusionMatrix α F r (n - r)` reindexed on columns by `sliceComplEquiv` is invertible whenever
`1 ≤ r` and `2 * r ≤ n`. -/
theorem isUnit_inclusionMatrix_compl {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    IsUnit ((inclusionMatrix α F r (Fintype.card α - r)).submatrix id
      (sliceComplEquiv α (by omega))) := by
  rw [inclusionMatrix_compl_submatrix_eq_kneserMatrix]
  exact isUnit_kneserMatrix hr h2r

/-- Over any field `F` of characteristic zero, the rows of the complementary inclusion matrix
`inclusionMatrix α F r (n - r)` are linearly independent whenever `1 ≤ r` and `2 * r ≤ n`. -/
theorem linearIndependent_inclusionMatrix_compl_rows {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    LinearIndependent F (inclusionMatrix α F r (Fintype.card α - r)).row := by
  have hunit : IsUnit ((inclusionMatrix α F r (Fintype.card α - r)).submatrix id
      (sliceComplEquiv α (by omega))) := isUnit_inclusionMatrix_compl hr h2r
  have hli := Matrix.linearIndependent_rows_of_isUnit hunit
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc S
  apply hli c _ S
  ext A
  have hA := congr_fun hc (sliceComplEquiv α (by omega) A)
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply,
    Matrix.submatrix_apply, id_eq] using hA

end KneserInvertibility

/-! ### 4. Gottlieb's full-rank theorem -/

section Gottlieb

private lemma linearIndependent_inclusionMatrix_submatrix {α β F : Type*}
    [DecidableEq α] [DecidableEq β] [Field F] {r l : ℕ} (e : α ≃ β)
    (hli : LinearIndependent F (inclusionMatrix β F r l).row) :
    LinearIndependent F (inclusionMatrix α F r l).row := by
  let er : Johnson.Slice α r ≃ Johnson.Slice β r :=
    { toFun := fun S ↦ ⟨S.val.map e.toEmbedding, by simp [S.property]⟩
      invFun := fun S ↦ ⟨S.val.map e.symm.toEmbedding, by simp [S.property]⟩
      left_inv := fun S ↦ Subtype.ext (by ext x; simp)
      right_inv := fun S ↦ Subtype.ext (by ext x; simp) }
  let el : Johnson.Slice α l ≃ Johnson.Slice β l :=
    { toFun := fun A ↦ ⟨A.val.map e.toEmbedding, by simp [A.property]⟩
      invFun := fun A ↦ ⟨A.val.map e.symm.toEmbedding, by simp [A.property]⟩
      left_inv := fun A ↦ Subtype.ext (by ext x; simp)
      right_inv := fun A ↦ Subtype.ext (by ext x; simp) }
  have hsub : inclusionMatrix α F r l = (inclusionMatrix β F r l).submatrix er el := by
    ext S A
    simp [er, el, inclusionMatrix_apply, map_subset_map]
  rw [hsub]
  have hcomp : LinearIndependent F
      (fun S : Johnson.Slice α r ↦ (inclusionMatrix β F r l).row (er S)) :=
    hli.comp er er.injective
  let Φ : (Johnson.Slice β l → F) ≃ₗ[F] (Johnson.Slice α l → F) :=
    LinearEquiv.funCongrLeft F F el
  have hmap := hcomp.map' Φ.toLinearMap Φ.ker
  convert hmap using 1
  ext S A
  simp [Φ]

private lemma linearIndependent_inclusionMatrix_zero {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] {l : ℕ} (hl : l ≤ Fintype.card α) :
    LinearIndependent F (inclusionMatrix α F 0 l).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have hS : S = ⟨∅, card_empty⟩ := Subtype.ext (card_eq_zero.mp S.property)
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (by simpa using hl)
  let A₀ : Johnson.Slice α l := ⟨A, hA⟩
  have hsum := congr_fun hc A₀
  rw [Finset.sum_apply, Fintype.sum_eq_single (⟨∅, card_empty⟩ : Johnson.Slice α 0)
    (fun T hT ↦ by
      have hTeq : T = ⟨∅, card_empty⟩ := Subtype.ext (card_eq_zero.mp T.property)
      exact absurd hTeq hT)] at hsum
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.row_apply, inclusionMatrix_apply,
    empty_subset, ↓reduceIte, mul_one] at hsum
  rwa [hS]

private lemma finset_not_mem_last_eq_map {m : ℕ} {S : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ S) :
    ∃ T : Finset (Fin m), #T = #S ∧ S = T.map Fin.castSuccEmb := by
  refine ⟨S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn, ?_, ?_⟩
  · have hmap : (S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn).map
        Fin.castSuccEmb = S := by
      ext x
      simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hne : x ≠ Fin.last m := fun heq ↦ hlast (heq ▸ hx)
        exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred] using hx,
          Fin.castSucc_castPred x hne⟩
    rw [← card_map Fin.castSuccEmb, hmap]
  · ext x
    simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
    constructor
    · intro hx
      have hne : x ≠ Fin.last m := fun heq ↦ hlast (heq ▸ hx)
      exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred] using hx,
        Fin.castSucc_castPred x hne⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy

private lemma last_not_mem_map_castSuccEmb {m : ℕ} (T : Finset (Fin m)) :
    Fin.last m ∉ T.map Fin.castSuccEmb := by
  simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro x _ hx
  exact Fin.castSucc_lt_last x |>.ne hx

private lemma linearIndependent_inclusionMatrix_fin {F : Type*} [Field F] [CharZero F] :
    ∀ (n r l : ℕ), r ≤ l → r + l ≤ n →
      LinearIndependent F (inclusionMatrix (Fin n) F r l).row := by
  intro n
  induction n with
  | zero =>
    intro r l hrl hrln
    have hr0 : r = 0 := by omega
    subst hr0
    exact linearIndependent_inclusionMatrix_zero (by simp; omega)
  | succ m ih =>
    intro r l hrl hrln
    by_cases hr0 : r = 0
    · subst hr0
      exact linearIndependent_inclusionMatrix_zero (by simpa using hrln)
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      by_cases heq : r + l = m + 1
      · have hl_eq : l = Fintype.card (Fin (m + 1)) - r := by
          rw [Fintype.card_fin]
          omega
        rw [hl_eq]
        exact linearIndependent_inclusionMatrix_compl_rows hr1
          (by rw [Fintype.card_fin]; omega)
      · have hrln' : r + l ≤ m := by omega
        have hl1 : 1 ≤ l := le_trans hr1 hrl
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let emb₀ : ∀ {k : ℕ}, Johnson.Slice (Fin m) k → Johnson.Slice (Fin (m + 1)) k :=
          fun S ↦ ⟨S.val.map Fin.castSuccEmb, by rw [card_map, S.property]⟩
        let emb₁ : ∀ {k : ℕ}, 1 ≤ k →
            Johnson.Slice (Fin m) (k - 1) → Johnson.Slice (Fin (m + 1)) k :=
          fun hk S ↦ ⟨insert (Fin.last m) (S.val.map Fin.castSuccEmb), by
            rw [card_insert_of_notMem (last_not_mem_map_castSuccEmb S.val), card_map, S.property]
            omega⟩
        have hc0 : ∀ S' : Johnson.Slice (Fin m) r, c (emb₀ S') = 0 := by
          have ih0 := ih r l hrl hrln'
          rw [Fintype.linearIndependent_iff] at ih0
          apply ih0
          ext A'
          have hA := congr_fun hc (emb₀ A')
          rw [Finset.sum_apply, Pi.zero_apply] at hA ⊢
          have hfilter : ∑ S : Johnson.Slice (Fin (m + 1)) r,
                (c S • (inclusionMatrix (Fin (m + 1)) F r l).row S) (emb₀ A') =
              ∑ S' : Johnson.Slice (Fin m) r,
                (c (emb₀ S') • (inclusionMatrix (Fin m) F r l).row S') A' := by
            rw [← sum_filter_add_sum_filter_not univ (fun S : Johnson.Slice (Fin (m + 1)) r ↦
              Fin.last m ∈ S.val)]
            have hzero : ∑ S ∈ univ.filter (fun S : Johnson.Slice (Fin (m + 1)) r ↦
                Fin.last m ∈ S.val),
                (c S • (inclusionMatrix (Fin (m + 1)) F r l).row S) (emb₀ A') = 0 := by
              refine sum_eq_zero fun S hS ↦ ?_
              have hmem : Fin.last m ∈ S.val := (mem_filter.mp hS).2
              have hnot : ¬ S.val ⊆ (emb₀ A').val := fun hsub ↦
                last_not_mem_map_castSuccEmb A'.val (hsub hmem)
              simp [Matrix.row_apply, inclusionMatrix_apply, hnot]
            rw [hzero, zero_add]
            refine (Finset.sum_bij (fun S' _ ↦ emb₀ S') ?_ ?_ ?_ ?_).symm
            · intro S' _
              exact mem_filter.mpr ⟨mem_univ _, last_not_mem_map_castSuccEmb S'.val⟩
            · intro S₁ _ S₂ _ h
              exact Subtype.ext (Finset.map_injective Fin.castSuccEmb (congrArg Subtype.val h))
            · intro S hS
              have hnotmem : Fin.last m ∉ S.val := (mem_filter.mp hS).2
              obtain ⟨T, hTcard, hTeq⟩ := finset_not_mem_last_eq_map hnotmem
              exact ⟨⟨T, hTcard.trans S.property⟩, mem_univ _, Subtype.ext hTeq.symm⟩
            · intro S' _
              simp [emb₀, Matrix.row_apply, inclusionMatrix_apply, map_subset_map]
          rwa [← hfilter]
        have hnotmem_zero : ∀ S : Johnson.Slice (Fin (m + 1)) r,
            Fin.last m ∉ S.val → c S = 0 := by
          intro S hnotmem
          obtain ⟨T, hTcard, hTeq⟩ := finset_not_mem_last_eq_map hnotmem
          have hSeq : S = emb₀ ⟨T, hTcard.trans S.property⟩ := Subtype.ext hTeq
          rw [hSeq]
          exact hc0 ⟨T, hTcard.trans S.property⟩
        have hc1 : ∀ S' : Johnson.Slice (Fin m) (r - 1), c (emb₁ hr1 S') = 0 := by
          have ih1 := ih (r - 1) (l - 1) (by omega) (by omega)
          rw [Fintype.linearIndependent_iff] at ih1
          apply ih1
          ext A'
          have hA := congr_fun hc (emb₁ hl1 A')
          rw [Finset.sum_apply, Pi.zero_apply] at hA ⊢
          have hfilter : ∑ S : Johnson.Slice (Fin (m + 1)) r,
                (c S • (inclusionMatrix (Fin (m + 1)) F r l).row S) (emb₁ hl1 A') =
              ∑ S' : Johnson.Slice (Fin m) (r - 1),
                (c (emb₁ hr1 S') •
                  (inclusionMatrix (Fin m) F (r - 1) (l - 1)).row S') A' := by
            rw [← sum_filter_add_sum_filter_not univ (fun S : Johnson.Slice (Fin (m + 1)) r ↦
              Fin.last m ∈ S.val)]
            have hzero : ∑ S ∈ univ.filter (fun S : Johnson.Slice (Fin (m + 1)) r ↦
                Fin.last m ∉ S.val),
                (c S • (inclusionMatrix (Fin (m + 1)) F r l).row S) (emb₁ hl1 A') = 0 :=
              sum_eq_zero fun S hS ↦ by
                rw [Pi.smul_apply, smul_eq_mul, hnotmem_zero S (mem_filter.mp hS).2, zero_mul]
            rw [hzero, add_zero]
            refine (Finset.sum_bij (fun S' _ ↦ emb₁ hr1 S') ?_ ?_ ?_ ?_).symm
            · intro S' _
              exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩
            · intro S₁ _ S₂ _ h
              have hval := congrArg (fun X ↦ (X.val).erase (Fin.last m)) h
              simp only [emb₁, erase_insert (last_not_mem_map_castSuccEmb _)] at hval
              exact Subtype.ext (Finset.map_injective Fin.castSuccEmb hval)
            · intro S hS
              have hmem : Fin.last m ∈ S.val := (mem_filter.mp hS).2
              have hnotmem : Fin.last m ∉ S.val.erase (Fin.last m) := notMem_erase _ _
              obtain ⟨T, hTcard, hTeq⟩ := finset_not_mem_last_eq_map hnotmem
              have hT : #T = r - 1 := by
                rw [hTcard, card_erase_of_mem hmem, S.property]
              refine ⟨⟨T, hT⟩, mem_univ _, Subtype.ext ?_⟩
              simp only [emb₁, ← hTeq, insert_erase hmem]
            · intro S' _
              have hsub_iff : (emb₁ hr1 S').val ⊆ (emb₁ hl1 A').val ↔ S'.val ⊆ A'.val := by
                simp only [emb₁, insert_subset_iff, mem_insert_self, true_and]
                constructor
                · intro h
                  have h' : S'.val.map Fin.castSuccEmb ⊆ A'.val.map Fin.castSuccEmb := by
                    intro x hx
                    rcases mem_insert.mp (h hx) with rfl | hxA
                    · exact absurd hx (last_not_mem_map_castSuccEmb S'.val)
                    · exact hxA
                  exact map_subset_map.mp h'
                · intro h x hx
                  exact mem_insert_of_mem (map_subset_map.mpr h hx)
              simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, inclusionMatrix_apply,
                hsub_iff]
          rwa [← hfilter]
        intro S
        by_cases hmem : Fin.last m ∈ S.val
        · have hnotmem : Fin.last m ∉ S.val.erase (Fin.last m) := notMem_erase _ _
          obtain ⟨T, hTcard, hTeq⟩ := finset_not_mem_last_eq_map hnotmem
          have hT : #T = r - 1 := by
            rw [hTcard, card_erase_of_mem hmem, S.property]
          have hSeq : S = emb₁ hr1 ⟨T, hT⟩ :=
            Subtype.ext (by simp [emb₁, ← hTeq, insert_erase hmem])
          rw [hSeq]
          exact hc1 ⟨T, hT⟩
        · exact hnotmem_zero S hmem

/-- **Gottlieb's full-rank theorem (row independence)**: over any field `F` of characteristic zero,
if `r ≤ l` and `r + l ≤ Fintype.card α`, then the rows of `inclusionMatrix α F r l` are linearly
independent over `F`. -/
theorem linearIndependent_inclusionMatrix_rows {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r l : ℕ} (hrl : r ≤ l) (hrln : r + l ≤ Fintype.card α) :
    LinearIndependent F (inclusionMatrix α F r l).row :=
  linearIndependent_inclusionMatrix_submatrix (Fintype.equivFin α)
    (linearIndependent_inclusionMatrix_fin (Fintype.card α) r l hrl hrln)

/-- When `r ≤ l` and `r + l ≤ Fintype.card α` over a characteristic-zero field `F`, the rank of
`inclusionMatrix α F r l` equals `(Fintype.card α).choose r`. -/
theorem inclusionMatrix_rank_eq_of_le {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r l : ℕ} (hrl : r ≤ l) (hrln : r + l ≤ Fintype.card α) :
    (inclusionMatrix α F r l).rank = (Fintype.card α).choose r := by
  have hli := linearIndependent_inclusionMatrix_rows (F := F) hrl hrln
  rw [hli.rank_matrix, Johnson.card_slice]

private lemma choose_le_of_le_half {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_le_choose_of_add_le {n r l : ℕ} (hrl : r ≤ l) (hrln : r + l ≤ n) :
    n.choose r ≤ n.choose l := by
  by_cases hl : l ≤ n / 2
  · exact choose_le_of_le_half hrl hl
  · rw [← Nat.choose_symm (by omega : l ≤ n)]
    exact choose_le_of_le_half (by omega) (by omega)

/-- **Gottlieb's full-rank theorem**: over any field `F` of characteristic zero, for `r ≤ l` and
`l ≤ Fintype.card α`,
`(inclusionMatrix α F r l).rank = min ((Fintype.card α).choose r) ((Fintype.card α).choose l)`. -/
theorem inclusionMatrix_rank {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r l : ℕ} (hrl : r ≤ l) (hln : l ≤ Fintype.card α) :
    (inclusionMatrix α F r l).rank =
      min ((Fintype.card α).choose r) ((Fintype.card α).choose l) := by
  by_cases hrln : r + l ≤ Fintype.card α
  · rw [inclusionMatrix_rank_eq_of_le hrl hrln,
      min_eq_left (choose_le_choose_of_add_le hrl hrln)]
  · have hrn : r ≤ Fintype.card α := le_trans hrl hln
    rw [inclusionMatrix_rank_compl hrn hln,
      inclusionMatrix_rank_eq_of_le (by omega : Fintype.card α - l ≤ Fintype.card α - r)
        (by omega),
      Nat.choose_symm hln,
      min_eq_right (by
        rw [← Nat.choose_symm hln, ← Nat.choose_symm hrn]
        exact choose_le_choose_of_add_le (by omega) (by omega))]

/-- Row-space dimension form of Gottlieb's full-rank theorem: over any field `F` of characteristic
zero, for `r ≤ l ≤ Fintype.card α`, the dimension of the span of the rows of
`inclusionMatrix α F r l` equals `min ((Fintype.card α).choose r) ((Fintype.card α).choose l)`. -/
theorem finrank_span_inclusionMatrix_rows {α F : Type*} [Fintype α] [DecidableEq α]
    [Field F] [CharZero F] {r l : ℕ} (hrl : r ≤ l) (hln : l ≤ Fintype.card α) :
    Module.finrank F (Submodule.span F (Set.range (inclusionMatrix α F r l).row)) =
      min ((Fintype.card α).choose r) ((Fintype.card α).choose l) := by
  rw [Matrix.finrank_span_range_row (inclusionMatrix α F r l), inclusionMatrix_rank hrl hln]

end Gottlieb

/-! ### 5. Non-vacuity and characteristic-zero sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness over `ℚ`: on a 4-element ground set,
`inclusionMatrix (Fin 4) ℚ 1 2` has full rank `4`. -/
theorem inclusionMatrix_rank_fin_four_rat :
    (inclusionMatrix (Fin 4) ℚ 1 2).rank = 4 := by
  rw [inclusionMatrix_rank (by decide) (by simp)]
  decide

/-- Concrete characteristic-zero sharpness witness over `ZMod 2`: on a 3-element ground set, the
rows of `inclusionMatrix (Fin 3) (ZMod 2) 1 2` sum to `0` over `ZMod 2`, giving rank `2`. -/
theorem inclusionMatrix_rank_fin_three_zmod_two :
    (inclusionMatrix (Fin 3) (ZMod 2) 1 2).rank = 2 := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M := inclusionMatrix (Fin 3) (ZMod 2) 1 2
  let S₀ : Johnson.Slice (Fin 3) 1 := ⟨{0}, rfl⟩
  let S₁ : Johnson.Slice (Fin 3) 1 := ⟨{1}, rfl⟩
  let S₂ : Johnson.Slice (Fin 3) 1 := ⟨{2}, rfl⟩
  let v : Fin 2 → (Johnson.Slice (Fin 3) 2 → ZMod 2) := ![M.row S₀, M.row S₁]
  have hsum : M.row S₀ + M.row S₁ + M.row S₂ = 0 := by
    ext A
    have hbij : ∑ S : Johnson.Slice (Fin 3) 1, M.row S A =
        ∑ x : Fin 3, if x ∈ A.val then (1 : ZMod 2) else 0 := by
      refine (Finset.sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) ?_ ?_ ?_ ?_).symm
      · intro x _; exact mem_univ _
      · intro x₁ _ x₂ _ h; exact singleton_injective (congrArg Subtype.val h)
      · intro S _
        rcases card_eq_one.mp S.property with ⟨x, hx⟩
        exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩
      · intro x _
        simp [M, Matrix.row_apply, inclusionMatrix_apply]
    have hsum_all : ∑ S : Johnson.Slice (Fin 3) 1, M.row S A = 0 := by
      rw [hbij, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
        A.property]
      exact ZMod.natCast_self 2
    have hsplit : ∑ S : Johnson.Slice (Fin 3) 1, M.row S A =
        M.row S₀ A + M.row S₁ A + M.row S₂ A := by
      rw [hbij, Fin.sum_univ_three]
      simp [M, Matrix.row_apply, inclusionMatrix_apply, S₀, S₁, S₂, add_assoc]
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, ← hsplit]
    exact hsum_all
  have hS₂_eq : M.row S₂ = -(M.row S₀ + M.row S₁) := eq_neg_of_add_eq_zero_right hsum
  have hspan : Submodule.span (ZMod 2) (Set.range M.row) =
      Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨S, rfl⟩
      rcases card_eq_one.mp S.property with ⟨x, hx⟩
      have hv0 : v 0 = M.row S₀ := rfl
      have hv1 : v 1 = M.row S₁ := rfl
      fin_cases x
      · have hS : S = S₀ := Subtype.ext hx
        rw [hS, ← hv0]
        exact Submodule.subset_span ⟨0, rfl⟩
      · have hS : S = S₁ := Subtype.ext hx
        rw [hS, ← hv1]
        exact Submodule.subset_span ⟨1, rfl⟩
      · have hS : S = S₂ := Subtype.ext hx
        rw [hS, hS₂_eq, ← hv0, ← hv1]
        exact Submodule.neg_mem _
          (Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
            (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨S₀, rfl⟩
      · exact Submodule.subset_span ⟨S₁, rfl⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let A₀ : Johnson.Slice (Fin 3) 2 := ⟨{0, 2}, by decide⟩
    let A₁ : Johnson.Slice (Fin 3) 2 := ⟨{1, 2}, by decide⟩
    have hc0 := congr_fun hc A₀
    have hc1 := congr_fun hc A₁
    rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.zero_apply] at hc0 hc1
    have hv00 : v 0 A₀ = 1 := by simp [v, M, Matrix.row_apply, inclusionMatrix_apply, S₀, A₀]
    have hv10 : v 1 A₀ = 0 := by simp [v, M, Matrix.row_apply, inclusionMatrix_apply, S₁, A₀]
    have hv01 : v 0 A₁ = 0 := by simp [v, M, Matrix.row_apply, inclusionMatrix_apply, S₀, A₁]
    have hv11 : v 1 A₁ = 1 := by simp [v, M, Matrix.row_apply, inclusionMatrix_apply, S₁, A₁]
    fin_cases i
    · rw [hv00, hv10, mul_one, mul_zero, add_zero] at hc0
      exact hc0
    · rw [hv01, hv11, mul_zero, mul_one, zero_add] at hc1
      exact hc1
  rw [← Matrix.finrank_span_range_row, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Sharpness witness for `[CharZero F]`: over `ZMod 2`, Gottlieb's full-rank equality fails on
`Fin 3` with `r = 1` and `l = 2` (`2 < min 3 3 = 3`). -/
theorem inclusionMatrix_rank_fin_three_zmod_two_lt :
    (inclusionMatrix (Fin 3) (ZMod 2) 1 2).rank < min ((3 : ℕ).choose 1) ((3 : ℕ).choose 2) := by
  rw [inclusionMatrix_rank_fin_three_zmod_two]
  decide

end Witnesses

end Finset

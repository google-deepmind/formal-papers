module

public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.Ring.GeomSum

/-!
# Strictly Block-Triangular Matrices, Nilpotency Bounds, and Triangular Invertibility

This module develops ring-theoretic nilpotency and invertibility theory for strictly
block-triangular, strictly upper-triangular, and block-triangular square matrices over arbitrary
(not necessarily commutative) semirings and rings, building on Mathlib's
`Matrix.StrictBlockTriangular` / `Matrix.IsStrictlyUpperTriangular`
(`Mathlib.LinearAlgebra.Matrix.Block`), `TauCeti.LinearAlgebra.Matrix.Triangular`, and
`TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift`.

## Main declarations

* `Matrix.strictBlockTriangular_single`, `Matrix.StrictBlockTriangular.lt_of_ne_zero`,
  `Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag`,
  `Matrix.isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular`,
  `Matrix.IsStrictlyUpperTriangular.submatrix_of_strictMono`,
  `Matrix.exists_isStrictlyUpperTriangular_fin_two_int`,
  `Matrix.exists_not_isStrictlyUpperTriangular_fin_two_int`: helper characterizations, the bridge
  `(M - 1).IsStrictlyUpperTriangular ↔ M.IsUpperUnitriangular`, and concrete nontrivial positive
  and negative witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.
* `Matrix.isStrictlyUpperTriangular_superdiagonalShift`,
  `Matrix.nilpotencyClass_superdiagonalShift`: strict upper triangularity and sharpness
  `nilpotencyClass (TauCeti.superdiagonalShift (A := R) N) = N` over any nontrivial semiring for
  `0 < N`.
* `Matrix.StrictBlockTriangular.exists_lt_of_mul_apply_ne_zero`,
  `Matrix.StrictBlockTriangular.exists_strictChain_of_pow_apply_ne_zero`,
  `Matrix.StrictBlockTriangular.nilpotencyClass_le_card`: strict chain propagation for nonzero
  entries of powers and the sharp cardinality bound `nilpotencyClass M ≤ Fintype.card n`.
* `Matrix.BlockTriangular.isNilpotent_iff_forall_diag` (building on
  `Matrix.pow_apply_diag_of_isUpperTriangular` from `TauCeti.LinearAlgebra.Matrix.Triangular`):
  over any (possibly noncommutative) semiring, an upper-triangular matrix `M` is nilpotent if and
  only if each diagonal entry `M i i` is nilpotent.
* `Matrix.BlockTriangular.isNilpotent_sub_one_of_diag`,
  `Matrix.BlockTriangular.isUnit_of_isNilpotent_diag_sub_one`,
  `Matrix.IsUpperUnitriangular.isUnit`,
  `Matrix.BlockTriangular.exists_blockTriangular_inv_iff_forall_diag`,
  `Matrix.BlockTriangular.isUnit_of_forall_isUnit_diag`,
  `Matrix.BlockTriangular.isUnit_iff_forall_isUnit_diag`: unipotent invertibility, two-sided
  upper-triangular inverse characterization over arbitrary rings, and the full diagonal unit
  criterion over commutative rings.
-/

public section

open Finset

namespace Matrix

/-! ### Helper characterizations for strictly block- and upper-triangular matrices -/

section StrictlyBlockTriangular

variable {m n α R : Type*}

/-- A single-entry matrix `Matrix.single i j c` with `b i < b j` is strictly block-triangular. -/
theorem strictBlockTriangular_single [Preorder α] [Zero R] [DecidableEq n] {b : n → α} {i j : n}
    (hij : b i < b j) (c : R) :
    (single i j c).StrictBlockTriangular b := by
  intro r s hrs
  apply single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact not_le_of_gt hij hrs

/-- Over a linear order, every nonzero entry of a strictly block-triangular matrix strictly
increases the block rank. -/
theorem StrictBlockTriangular.lt_of_ne_zero [LinearOrder α] [Zero R] {M : Matrix n n R}
    {b : n → α} (hM : M.StrictBlockTriangular b) {i j : n} (hne : M i j ≠ 0) :
    b i < b j :=
  not_le.mp fun hle ↦ hne (hM hle)

/-- Over a partial order, `M` is strictly upper-triangular iff `M` is upper-triangular and every
diagonal entry vanishes. -/
theorem isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag [PartialOrder n] [Zero R]
    {M : Matrix n n R} :
    M.IsStrictlyUpperTriangular ↔ M.IsUpperTriangular ∧ ∀ i : n, M i i = 0 := by
  rw [IsStrictlyUpperTriangular, strictBlockTriangular_iff_blockTriangular_and_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ h rfl, fun h i j hij ↦ ?_⟩
  cases hij
  exact h i

/-- Over a partial order, `M - 1` is strictly upper-triangular if and only if `M` is
upper-unitriangular. -/
theorem isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular [PartialOrder n]
    [DecidableEq n] [AddGroupWithOne R] {M : Matrix n n R} :
    (M - 1).IsStrictlyUpperTriangular ↔ M.IsUpperUnitriangular := by
  rw [isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
  refine ⟨fun ⟨htri, hdiag⟩ ↦ (isUpperUnitriangular_def M).mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩,
    fun hM ↦ ⟨hM.isUpperTriangular_sub_one, hM.sub_one_apply_diag⟩⟩
  · have hij : (M - 1) i j = 0 := htri hji
    have hne : i ≠ j := ne_of_gt hji
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at hij
  · have hi := hdiag i
    rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at hi

/-- Selecting rows and columns along a strictly monotone map preserves strict upper
triangularity. -/
theorem IsStrictlyUpperTriangular.submatrix_of_strictMono [PartialOrder m] [Preorder n] [Zero R]
    {M : Matrix n n R} (hM : M.IsStrictlyUpperTriangular) {f : m → n} (hf : StrictMono f) :
    (M.submatrix f f).IsStrictlyUpperTriangular :=
  fun _ _ hij ↦ hM (hf.monotone hij)

/-- Nonzero strictly upper-triangular witness on the nontrivial carrier
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_isStrictlyUpperTriangular_fin_two_int :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M ≠ 0 ∧ M.IsStrictlyUpperTriangular := by
  refine ⟨single 0 1 1, ?_, strictBlockTriangular_single (by decide : (0 : Fin 2) < 1) 1⟩
  intro hzero
  have h01 := congrFun (congrFun hzero 0) 1
  simp at h01

/-- Non-strictly-upper-triangular witness (with nonzero diagonal) on the nontrivial carrier
`Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_not_isStrictlyUpperTriangular_fin_two_int :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.IsUpperTriangular ∧ ¬ M.IsStrictlyUpperTriangular := by
  refine ⟨1, blockTriangular_one, fun h ↦ ?_⟩
  have h00 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := h le_rfl
  simp at h00

end StrictlyBlockTriangular

/-! ### Strict chain propagation, nilpotency bounds, sharpness, and diagonal criterion -/

section NilpotencyBounds

/-- The superdiagonal shift matrix `TauCeti.superdiagonalShift N` is strictly upper-triangular. -/
theorem isStrictlyUpperTriangular_superdiagonalShift (R : Type*) [Zero R] [One R] (N : ℕ) :
    (TauCeti.superdiagonalShift (A := R) N).IsStrictlyUpperTriangular := by
  intro i j hji
  rw [TauCeti.superdiagonalShift_apply, ite_eq_right_iff]
  have hle : j.val ≤ i.val := hji
  omega

/-- **Sharpness of the cardinality bound on `nilpotencyClass`.** Over any nontrivial semiring `R`
and any `0 < N`, the `N × N` superdiagonal shift matrix has
`nilpotencyClass (TauCeti.superdiagonalShift (A := R) N) = N`. -/
theorem nilpotencyClass_superdiagonalShift (R : Type*) [Semiring R] [Nontrivial R] {N : ℕ}
    (hN : 0 < N) :
    nilpotencyClass (TauCeti.superdiagonalShift (A := R) N) = N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [nilpotencyClass_eq_succ_iff]
  exact ⟨TauCeti.superdiagonalShift_pow_self (m + 1),
    TauCeti.superdiagonalShift_pow_ne_zero (Nat.lt_succ_self m)⟩

/-- One-step strict rank increase for products: if `M` is strictly block-triangular over a linear
order and `(M * N) i j ≠ 0`, there is an intermediate index `l` with `b i < b l`, `M i l ≠ 0`, and
`N l j ≠ 0`. -/
theorem StrictBlockTriangular.exists_lt_of_mul_apply_ne_zero
    {n α R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] [LinearOrder α]
    {M N : Matrix n n R} {b : n → α} (hM : M.StrictBlockTriangular b) {i j : n}
    (hne : (M * N) i j ≠ 0) :
    ∃ l : n, b i < b l ∧ M i l ≠ 0 ∧ N l j ≠ 0 := by
  rw [Matrix.mul_apply] at hne
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨l, hM.lt_of_ne_zero (left_ne_zero_of_mul hl),
    left_ne_zero_of_mul hl, right_ne_zero_of_mul hl⟩

/-- **Strict chain propagation for matrix powers.** Over any semiring `R` and any linear order `α`,
if `M` is strictly block-triangular with respect to `b` and `(M ^ k) i j ≠ 0` for `1 ≤ k`, there
exists a chain `c : Fin (k + 1) → n` from `i` to `j` along which `b ∘ c` strictly increases at
every step. -/
theorem StrictBlockTriangular.exists_strictChain_of_pow_apply_ne_zero
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [LinearOrder α]
    {M : Matrix n n R} {b : n → α} (hM : M.StrictBlockTriangular b)
    {k : ℕ} (hk : 1 ≤ k) {i j : n} (hne : (M ^ k) i j ≠ 0) :
    ∃ c : Fin (k + 1) → n, c 0 = i ∧ c (Fin.last k) = j ∧
      ∀ t : Fin k, b (c t.castSucc) < b (c t.succ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing i j with
  | zero =>
    rw [pow_one] at hne
    have hlt : b i < b j := hM.lt_of_ne_zero hne
    refine ⟨fun s ↦ if s.val = 0 then i else j, rfl, rfl, ?_⟩
    intro t
    have ht0 : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    simpa [Fin.val_castSucc, Fin.val_succ, ht0] using hlt
  | succ m ih =>
    rw [pow_succ'] at hne
    obtain ⟨l, hbil, _, hpow⟩ := hM.exists_lt_of_mul_apply_ne_zero hne
    obtain ⟨c', hc0, hclast, hstep⟩ := ih (Nat.le_add_left 1 m) hpow
    refine ⟨Fin.cons i c', rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hclast]
    · intro t
      refine Fin.cases ?_ ?_ t
      · simpa [hc0] using hbil
      · intro s
        simpa [Fin.cons_succ, Fin.castSucc_succ] using hstep s

/-- The nilpotency class of a strictly block-triangular matrix on a finite index type `n`
is at most `Fintype.card n`. -/
theorem StrictBlockTriangular.nilpotencyClass_le_card
    {n α R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [LinearOrder α]
    {M : Matrix n n R} {b : n → α} (hM : M.StrictBlockTriangular b) :
    nilpotencyClass M ≤ Fintype.card n :=
  Nat.sInf_le (pow_card_eq_zero_of_apply_eq_zero_of_le (M := M) fun _ _ h ↦ hM h)

/-- **Noncommutative diagonal nilpotency criterion.** Over any (possibly noncommutative) semiring
`R`, an upper-triangular matrix `M` is nilpotent if and only if every diagonal entry `M i i` is
nilpotent in `R`. -/
theorem BlockTriangular.isNilpotent_iff_forall_diag
    {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] [Semiring R]
    {M : Matrix n n R} (hM : M.BlockTriangular id) :
    IsNilpotent M ↔ ∀ i : n, IsNilpotent (M i i) := by
  have hpow (q : ℕ) (i : n) : (M ^ q) i i = (M i i) ^ q := by
    convert pow_apply_diag_of_isUpperTriangular hM q i
  refine ⟨fun ⟨k, hk⟩ i ↦ ⟨k, ?_⟩, fun hdiag ↦ ?_⟩
  · rw [← hpow k i, hk, Matrix.zero_apply]
  · classical
    choose f hf using hdiag
    let m : ℕ := Finset.univ.sup f + 1
    have hdiag_pow : ∀ i : n, (M ^ m) i i = 0 := fun i ↦ by
      rw [hpow m i]
      have hfi : f i ≤ m := Nat.le_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
      exact pow_eq_zero_of_le hfi (hf i)
    have hstrict : (M ^ m).IsStrictlyUpperTriangular :=
      isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag.mpr ⟨hM.pow m, hdiag_pow⟩
    obtain ⟨q, hq⟩ := isNilpotent_of_apply_eq_zero_of_le (M := M ^ m) fun _ _ h ↦ hstrict h
    exact ⟨m * q, by rw [pow_mul, hq]⟩

end NilpotencyBounds

/-! ### Unipotent and triangular invertibility -/

section TriangularInvertibility

variable {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

section Ring

variable [Ring R]

/-- If `U` is upper-triangular over an arbitrary ring `R` and each diagonal perturbation
`U i i - 1` is nilpotent, then `U - 1` is nilpotent. -/
theorem BlockTriangular.isNilpotent_sub_one_of_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id)
    (hdiag : ∀ i : n, IsNilpotent (U i i - 1)) :
    IsNilpotent (U - 1) := by
  have htri : (U - 1).BlockTriangular id := hU.sub blockTriangular_one
  rw [htri.isNilpotent_iff_forall_diag]
  intro i
  simpa using hdiag i

/-- If `U` is upper-triangular over an arbitrary ring `R` and each `U i i - 1` is nilpotent, then
`U` is a two-sided unit in `Matrix n n R`. -/
theorem BlockTriangular.isUnit_of_isNilpotent_diag_sub_one
    {U : Matrix n n R} (hU : U.BlockTriangular id)
    (hdiag : ∀ i : n, IsNilpotent (U i i - 1)) :
    IsUnit U := by
  have hnil : IsNilpotent (U - 1) := hU.isNilpotent_sub_one_of_diag hdiag
  simpa only [sub_add_cancel] using hnil.isUnit_add_one

/-- Every upper-unitriangular matrix over any ring is a two-sided unit. -/
theorem IsUpperUnitriangular.isUnit {U : Matrix n n R} (hU : U.IsUpperUnitriangular) :
    IsUnit U :=
  hU.isUpperTriangular.isUnit_of_isNilpotent_diag_sub_one fun i ↦ by simp [hU.apply_diag i]

/-- **Triangular inverse characterization over arbitrary rings.** Over any (possibly
noncommutative) ring `R`, an upper-triangular matrix `U` admits a two-sided upper-triangular
inverse `V` if and only if every diagonal entry `U i i` is a two-sided unit in `R`. -/
theorem BlockTriangular.exists_blockTriangular_inv_iff_forall_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) :
    (∃ V : Matrix n n R, V.BlockTriangular id ∧ U * V = 1 ∧ V * U = 1) ↔
      ∀ i : n, IsUnit (U i i) := by
  refine ⟨fun ⟨V, hV, hUV, hVU⟩ i ↦ ?_, fun hdiag ↦ ?_⟩
  · refine ⟨⟨U i i, V i i, ?_, ?_⟩, rfl⟩
    · rw [← mul_apply_diag_of_isUpperTriangular hU hV i, hUV, Matrix.one_apply_eq]
    · rw [← mul_apply_diag_of_isUpperTriangular hV hU i, hVU, Matrix.one_apply_eq]
  · let Dinv : Matrix n n R := Matrix.diagonal fun i ↦ ↑(hdiag i).unit⁻¹
    have hDinv_tri : Dinv.BlockTriangular id := blockTriangular_diagonal _
    have hUD_tri : (U * Dinv).BlockTriangular id := hU.mul hDinv_tri
    have hUD_diag : ∀ i : n, (U * Dinv) i i = 1 := by
      intro i
      rw [Matrix.mul_diagonal, (hdiag i).mul_val_inv]
    have hUD_unitri : (U * Dinv).IsUpperUnitriangular :=
      (isUpperUnitriangular_def (U * Dinv)).mpr ⟨hUD_tri, hUD_diag⟩
    have hUD_sub_nil : IsNilpotent (U * Dinv - 1) := by
      convert hUD_unitri.isNilpotent_sub_one
    let N : Matrix n n R := 1 - U * Dinv
    have hN_tri : N.BlockTriangular id := blockTriangular_one.sub hUD_tri
    have hN_nil : IsNilpotent N := by
      simpa [N, neg_sub] using hUD_sub_nil.neg
    obtain ⟨m, hm⟩ := hN_nil
    let S : Matrix n n R := ∑ r ∈ Finset.range m, N ^ r
    have hS_tri : S.BlockTriangular id := by
      intro i j hji
      simp only [S, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (hN_tri.pow r) hji
    have hUDS : (U * Dinv) * S = 1 := by
      have heq : U * Dinv = 1 - N := by simp [N]
      rw [heq, mul_neg_geom_sum, hm, sub_zero]
    have hSUD : S * (U * Dinv) = 1 := by
      have heq : U * Dinv = 1 - N := by simp [N]
      rw [heq, geom_sum_mul_neg, hm, sub_zero]
    let D : Matrix n n R := Matrix.diagonal fun i ↦ (hdiag i).unit.val
    have hDinvD : Dinv * D = 1 := by
      simp [D, Dinv, Matrix.diagonal_mul_diagonal]
    refine ⟨Dinv * S, hDinv_tri.mul hS_tri, ?_, ?_⟩
    · rwa [← Matrix.mul_assoc]
    · calc
        (Dinv * S) * U = Dinv * S * (U * (Dinv * D)) := by rw [hDinvD, Matrix.mul_one]
        _ = Dinv * (S * (U * Dinv)) * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * 1 * D := by rw [hSUD]
        _ = 1 := by rw [Matrix.mul_one, hDinvD]

/-- Over any ring `R`, an upper-triangular matrix whose diagonal entries are units in `R` is a
unit in `Matrix n n R`. -/
theorem BlockTriangular.isUnit_of_forall_isUnit_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) (hdiag : ∀ i : n, IsUnit (U i i)) :
    IsUnit U := by
  obtain ⟨V, -, hUV, hVU⟩ := hU.exists_blockTriangular_inv_iff_forall_diag.mpr hdiag
  exact ⟨⟨U, V, hUV, hVU⟩, rfl⟩

end Ring

section CommRing

variable [CommRing R]

/-- Over a commutative ring `R`, an upper-triangular matrix `U` is invertible if and only if every
diagonal entry `U i i` is a unit in `R`. -/
theorem BlockTriangular.isUnit_iff_forall_isUnit_diag
    {U : Matrix n n R} (hU : U.BlockTriangular id) :
    IsUnit U ↔ ∀ i : n, IsUnit (U i i) := by
  refine ⟨fun h i ↦ ?_, hU.isUnit_of_forall_isUnit_diag⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU, IsUnit.prod_univ_iff] at h
  exact h i

end CommRing

end TriangularInvertibility

end Matrix

module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Higher-Dimensional Hadamard Arrays and Proper Layers

This module develops reusable infrastructure for $n$-dimensional Hadamard matrices over $\mathbb{Z}$
(Schlichta 1971/1979, Yang 1986, Yang–Niu–Xu 2010) on top of `Matrix.IsHadamard` in
`namespace Matrix`:

- **Coordinate insertion, hyperplane slices, and layers**: `Matrix.insertCoord` and its bundled
  splitting equivalence `Matrix.insertCoordEquiv`, `(n - 1)`-dimensional hyperplane slices
  `Matrix.hyperplaneSlice`, general $k$-dimensional layers `Matrix.arrayLayer` along an embedding
  `Fin k ↪ Fin n`, and `2`-dimensional matrix layers `Matrix.twoDimLayer` with transpose-swap and
  explicit `Fin 3` evaluations (`Matrix.twoDimLayer_fin_three_01` through `_21`).
- **$n$-dimensional and proper $n$-dimensional Hadamard arrays**: `Matrix.IsHadamardArray` (defined
  without `[DecidableEq ι]`), entry unitarity and Kronecker-delta orthogonality
  (`Matrix.IsHadamardArray.sum_insertCoord_mul`, `Matrix.isHadamardArray_iff_kronecker`), and proper
  $n$-dimensional Hadamard arrays `Matrix.IsProperHadamardArray`.
- **Low-dimensional criteria, symmetries, and obstructions**: bridges in dimension `2` to
  `Matrix.IsHadamard` (`Matrix.isHadamardArray_fin_two_iff`,
  `Matrix.isProperHadamardArray_fin_two_iff`), explicit `Fin 3` coordinate and cyclic-invariance
  criteria (`Matrix.isHadamardArray_fin_three_iff`, `Matrix.isHadamardArray_fin_three_of_cyclic`),
  coordinate-permutation, index-equivalence, and negation symmetries, `1`-dimensional nonexistence
  (`Matrix.not_isHadamardArray_fin_one`), and the even-order and multiple-of-four divisibility
  obstructions (`Matrix.IsHadamardArray.even_card`, `Matrix.IsProperHadamardArray.four_dvd_card`).
- **Propriety sufficiency, order-$v^2$ reshaping, and concrete `Fin 2` witnesses**: sufficiency of
  `2`-dimensional layer Hadamardness for `2 ≤ n` (`Matrix.isProperHadamardArray_of_twoDimLayer`,
  `Matrix.isProperHadamardArray_iff_lt`) with `n = 1` sharpness on `Fin 2`, reshaping a Hadamard
  matrix of square order `v²` into a `4`-dimensional Hadamard array of order `v`
  (`Matrix.fourDimOfSqOrder`, `Matrix.isHadamardArray_fourDimOfSqOrder`), and an explicit proper
  `3`-dimensional Hadamard array of order `2` (`Matrix.properThreeDimFinTwo`).

## Main declarations

- `Matrix.insertCoord`, `Matrix.insertCoordEquiv`, `Matrix.hyperplaneSlice`, `Matrix.arrayLayer`,
  `Matrix.twoDimLayer`, `Matrix.twoDimLayer_swap`
- `Matrix.IsHadamardArray`, `Matrix.IsHadamardArray.sum_insertCoord_mul`,
  `Matrix.isHadamardArray_iff_kronecker`, `Matrix.IsProperHadamardArray`
- `Matrix.isHadamardArray_fin_two_iff`, `Matrix.isProperHadamardArray_fin_two_iff`,
  `Matrix.isHadamardArray_fin_three_iff`, `Matrix.isHadamardArray_fin_three_of_cyclic`
- `Matrix.IsHadamardArray.comp_perm`, `Matrix.IsProperHadamardArray.comp_perm`,
  `Matrix.IsHadamardArray.comp_pi_equiv`, `Matrix.IsProperHadamardArray.comp_pi_equiv`,
  `Matrix.IsHadamardArray.comp_equiv`, `Matrix.IsProperHadamardArray.comp_equiv`,
  `Matrix.IsHadamardArray.neg`, `Matrix.IsProperHadamardArray.neg`
- `Matrix.not_isHadamardArray_fin_one`, `Matrix.IsHadamardArray.even_card`,
  `Matrix.IsProperHadamardArray.four_dvd_card`
- `Matrix.isProperHadamardArray_of_twoDimLayer`, `Matrix.isProperHadamardArray_iff_lt`,
  `Matrix.fourDimOfSqOrder`, `Matrix.isHadamardArray_fourDimOfSqOrder`,
  `Matrix.isHadamardArray_fourDimOfSqOrder_submatrix`, `Matrix.isHadamardArray_fourDimOfEquiv`,
  `Matrix.twoDimLayer_isHadamard_and_not_isHadamardArray_fin_one`, `Matrix.properThreeDimFinTwo`,
  `Matrix.isProperHadamardArray_properThreeDimFinTwo`

## References

* Vedran Krčadinac, Mario Osvin Pavčević, Kristijan Tabak, *Three-dimensional Hadamard matrices
  of Paley type*, arXiv:2305.12415 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Coordinate Insertion, Slices, and Lower-Dimensional Layers -/

section Layers

/-- Insert value `a` at coordinate `j : Fin n` and fill all remaining coordinates from
`x : {k : Fin n // k ≠ j} → ι`. -/
def insertCoord {n : ℕ} {ι : Type*} (j : Fin n) (a : ι)
    (x : {k : Fin n // k ≠ j} → ι) : Fin n → ι :=
  fun k ↦ if h : k = j then a else x ⟨k, h⟩

/-- Definitional unfolding of `Matrix.insertCoord`. -/
theorem insertCoord_def {n : ℕ} {ι : Type*} (j : Fin n) (a : ι)
    (x : {k : Fin n // k ≠ j} → ι) :
    insertCoord j a x = fun k ↦ if h : k = j then a else x ⟨k, h⟩ :=
  rfl

@[simp, grind =]
theorem insertCoord_self {n : ℕ} {ι : Type*} (j : Fin n) (a : ι)
    (x : {k : Fin n // k ≠ j} → ι) :
    insertCoord j a x j = a := by
  simp [insertCoord]

@[simp, grind =]
theorem insertCoord_ne {n : ℕ} {ι : Type*} (j : Fin n) (a : ι)
    (x : {k : Fin n // k ≠ j} → ι) {k : Fin n} (hk : k ≠ j) :
    insertCoord j a x k = x ⟨k, hk⟩ := by
  simp [insertCoord, hk]

/-- Reconstructing `y : Fin n → ι` from its `j`-th coordinate and complementary restriction. -/
@[simp]
theorem insertCoord_eta {n : ℕ} {ι : Type*} (j : Fin n) (y : Fin n → ι) :
    insertCoord j (y j) (fun k ↦ y k.val) = y := by
  ext k; by_cases hk : k = j <;> simp [hk]

/-- Updating the `j`-th coordinate of `insertCoord j a x` replaces `a` by `b`. -/
@[simp]
theorem update_insertCoord_self {n : ℕ} {ι : Type*} (j : Fin n) (a b : ι)
    (x : {k : Fin n // k ≠ j} → ι) :
    Function.update (insertCoord j a x) j b = insertCoord j b x := by
  ext k; by_cases hk : k = j <;> simp [hk]

/-- Bundled bijection splitting `Fin n → ι` into coordinate `j` and the complementary coordinates
`{k : Fin n // k ≠ j} → ι`. -/
def insertCoordEquiv (n : ℕ) (ι : Type*) (j : Fin n) :
    ι × ({k : Fin n // k ≠ j} → ι) ≃ (Fin n → ι) where
  toFun p := insertCoord j p.1 p.2
  invFun y := (y j, fun k ↦ y k.val)
  left_inv := fun ⟨a, x⟩ ↦ by
    ext1
    · simp
    · ext k; exact insertCoord_ne j a x k.property
  right_inv y := insertCoord_eta j y

@[simp, grind =]
theorem insertCoordEquiv_apply {n : ℕ} {ι : Type*} (j : Fin n)
    (p : ι × ({k : Fin n // k ≠ j} → ι)) :
    insertCoordEquiv n ι j p = insertCoord j p.1 p.2 :=
  rfl

@[simp, grind =]
theorem insertCoordEquiv_symm_apply {n : ℕ} {ι : Type*} (j : Fin n) (y : Fin n → ι) :
    (insertCoordEquiv n ι j).symm y = (y j, fun k ↦ y k.val) :=
  rfl

/-- The `(n - 1)`-dimensional hyperplane slice of an `n`-dimensional array `H` obtained by fixing
coordinate `j : Fin n` to `a : ι`. -/
def hyperplaneSlice {n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S) (j : Fin n) (a : ι) :
    ({k : Fin n // k ≠ j} → ι) → S :=
  fun x ↦ H (insertCoord j a x)

/-- Definitional unfolding of `Matrix.hyperplaneSlice`. -/
theorem hyperplaneSlice_def {n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S) (j : Fin n) (a : ι) :
    hyperplaneSlice H j a = fun x ↦ H (insertCoord j a x) :=
  rfl

@[simp, grind =]
theorem hyperplaneSlice_apply {n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S) (j : Fin n) (a : ι)
    (x : {k : Fin n // k ≠ j} → ι) :
    hyperplaneSlice H j a x = H (insertCoord j a x) :=
  rfl

/-- General `k`-dimensional layer of an `n`-dimensional array `H` obtained by varying coordinates
along an embedding `e : Fin k ↪ Fin n` while holding coordinates outside `Set.range e` fixed at
`c : Fin n → ι`. -/
noncomputable def arrayLayer {k n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S)
    (e : Fin k ↪ Fin n) (c : Fin n → ι) (y : Fin k → ι) : S :=
  H (Function.extend e y c)

/-- Definitional unfolding of `Matrix.arrayLayer`. -/
theorem arrayLayer_def {k n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S)
    (e : Fin k ↪ Fin n) (c : Fin n → ι) :
    arrayLayer H e c = fun y ↦ H (Function.extend e y c) :=
  rfl

@[simp, grind =]
theorem arrayLayer_apply {k n : ℕ} {ι S : Type*} (H : (Fin n → ι) → S)
    (e : Fin k ↪ Fin n) (c : Fin n → ι) (y : Fin k → ι) :
    arrayLayer H e c y = H (Function.extend e y c) :=
  rfl

/-- Along an embedded coordinate `e r`, the underlying tuple of `Matrix.arrayLayer` evaluates to
`y r`. -/
theorem arrayLayer_proj_apply {k n : ℕ} {ι : Type*} (e : Fin k ↪ Fin n) (c : Fin n → ι)
    (y : Fin k → ι) (r : Fin k) :
    arrayLayer (fun x ↦ x (e r)) e c y = y r :=
  e.injective.extend_apply y c r

/-- Outside `Set.range e`, the underlying tuple of `Matrix.arrayLayer` retains the fixed coordinate
`c j`. -/
theorem arrayLayer_proj_of_notMem_range {k n : ℕ} {ι : Type*} (e : Fin k ↪ Fin n)
    (c : Fin n → ι) (y : Fin k → ι) {j : Fin n} (hj : j ∉ Set.range e) :
    arrayLayer (fun x ↦ x j) e c y = c j :=
  Function.extend_apply' y c j hj

/-- The `2`-dimensional matrix layer of an `n`-dimensional array `H` obtained by varying
coordinates `j₁` and `j₂` while holding all other coordinates fixed at `c : Fin n → ι`. -/
def twoDimLayer {n : ℕ} {ι R : Type*} (H : (Fin n → ι) → R) (j₁ j₂ : Fin n)
    (c : Fin n → ι) : Matrix ι ι R :=
  Matrix.of fun x y ↦ H (Function.update (Function.update c j₁ x) j₂ y)

/-- Definitional unfolding of `Matrix.twoDimLayer`. -/
theorem twoDimLayer_def {n : ℕ} {ι R : Type*} (H : (Fin n → ι) → R) (j₁ j₂ : Fin n)
    (c : Fin n → ι) :
    twoDimLayer H j₁ j₂ c =
      Matrix.of fun x y ↦ H (Function.update (Function.update c j₁ x) j₂ y) :=
  rfl

@[simp, grind =]
theorem twoDimLayer_apply {n : ℕ} {ι R : Type*} (H : (Fin n → ι) → R) (j₁ j₂ : Fin n)
    (c : Fin n → ι) (x y : ι) :
    twoDimLayer H j₁ j₂ c x y = H (Function.update (Function.update c j₁ x) j₂ y) :=
  rfl

/-- Swapping two distinct layer coordinates `j₁ ≠ j₂` transposes the `2`-dimensional layer. -/
@[simp]
theorem twoDimLayer_swap {n : ℕ} {ι R : Type*} {H : (Fin n → ι) → R} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) (c : Fin n → ι) :
    (twoDimLayer H j₂ j₁ c)ᵀ = twoDimLayer H j₁ j₂ c := by
  ext x y
  simp [Function.update_comm hne.symm]

/-- A `2`-element coordinate embedding `Fin 2 ↪ Fin n` recovers `Matrix.twoDimLayer`. -/
theorem arrayLayer_fin_two {n : ℕ} {ι R : Type*} (H : (Fin n → ι) → R)
    (e : Fin 2 ↪ Fin n) (c : Fin n → ι) (x y : ι) :
    arrayLayer H e c ![x, y] = twoDimLayer H (e 0) (e 1) c x y := by
  rw [arrayLayer_apply, twoDimLayer_apply]
  congr 1
  ext j
  by_cases hj1 : j = e 1
  · subst hj1; simpa using e.injective.extend_apply ![x, y] c 1
  · by_cases hj0 : j = e 0
    · subst hj0
      rw [Function.update_of_ne hj1, Function.update_self]
      simpa using e.injective.extend_apply ![x, y] c 0
    · rw [Function.update_of_ne hj1, Function.update_of_ne hj0]
      refine Function.extend_apply' ![x, y] c j ?_
      rintro ⟨r, rfl⟩
      fin_cases r <;> dsimp only at *
      · exact hj0 rfl
      · exact hj1 rfl

/-- Explicit entry formula for `twoDimLayer H 0 1 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_01 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 0 1 c x y = H ![x, y, c 2] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit entry formula for `twoDimLayer H 0 2 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_02 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 0 2 c x y = H ![x, c 1, y] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit entry formula for `twoDimLayer H 1 2 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_12 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 1 2 c x y = H ![c 0, x, y] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit entry formula for `twoDimLayer H 1 0 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_10 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 1 0 c x y = H ![y, x, c 2] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit entry formula for `twoDimLayer H 2 0 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_20 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 2 0 c x y = H ![y, c 1, x] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit entry formula for `twoDimLayer H 2 1 c` in dimension `3`. -/
theorem twoDimLayer_fin_three_21 {ι R : Type*} (H : (Fin 3 → ι) → R) (c : Fin 3 → ι)
    (x y : ι) : twoDimLayer H 2 1 c x y = H ![c 0, y, x] := by
  rw [twoDimLayer_apply]; congr 1; ext i; fin_cases i <;> rfl

end Layers

/-! ### Higher-Dimensional Hadamard Arrays and Proper Hadamard Arrays -/

section Defs

/-- An `n`-dimensional Hadamard array over `ℤ` indexed by `ι` (Schlichta 1971/1979): every entry
belongs to `unitary ℤ` (`{1, -1}`) and distinct parallel `(n - 1)`-dimensional hyperplane slices
along every coordinate `j : Fin n` are orthogonal. -/
@[mk_iff]
structure IsHadamardArray {n : ℕ} {ι : Type*} [Fintype ι] (H : (Fin n → ι) → ℤ) : Prop where
  /-- Every entry of `H` lies in `unitary ℤ`. -/
  apply_mem (x : Fin n → ι) : H x ∈ unitary ℤ
  /-- Distinct parallel `(n - 1)`-dimensional slices along coordinate `j` have inner product `0`. -/
  orthog_ne (j : Fin n) ⦃a b : ι⦄ (hab : a ≠ b) :
    ∑ x : {k : Fin n // k ≠ j} → ι, H (insertCoord j a x) * H (insertCoord j b x) = 0

/-- Every entry of an `n`-dimensional Hadamard array is `1` or `-1`. -/
theorem IsHadamardArray.apply_eq_one_or_neg_one {n : ℕ} {ι : Type*} [Fintype ι]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (x : Fin n → ι) :
    H x = 1 ∨ H x = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem x)

@[simp]
theorem IsHadamardArray.apply_mul_self {n : ℕ} {ι : Type*} [Fintype ι]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (x : Fin n → ι) :
    H x * H x = 1 := by
  obtain hx | hx := hH.apply_eq_one_or_neg_one x <;> simp [hx]

/-- The self-inner product of any `(n - 1)`-dimensional hyperplane slice of an `n`-dimensional
Hadamard array equals `(Fintype.card ι : ℤ) ^ (n - 1)`. -/
theorem IsHadamardArray.sum_insertCoord_mul_self {n : ℕ} {ι : Type*} [Fintype ι]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (j : Fin n) (a : ι) :
    ∑ x : {k : Fin n // k ≠ j} → ι, H (insertCoord j a x) * H (insertCoord j a x) =
      (Fintype.card ι : ℤ) ^ (n - 1) := by
  simp [hH.apply_mul_self]

/-- Schlichta's Kronecker-delta slice orthogonality identity: parallel `(n - 1)`-dimensional slices
have inner product `(Fintype.card ι : ℤ) ^ (n - 1)` when `a = b` and `0` when `a ≠ b`. -/
theorem IsHadamardArray.sum_insertCoord_mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (j : Fin n) (a b : ι) :
    ∑ x : {k : Fin n // k ≠ j} → ι, H (insertCoord j a x) * H (insertCoord j b x) =
      if a = b then (Fintype.card ι : ℤ) ^ (n - 1) else 0 := by
  split_ifs with hab
  · subst hab; exact hH.sum_insertCoord_mul_self j a
  · exact hH.orthog_ne j hab

/-- Characterization of `Matrix.IsHadamardArray` by `±1` entries together with Schlichta's
Kronecker-delta hyperplane-slice identity. -/
theorem isHadamardArray_iff_kronecker {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} :
    IsHadamardArray H ↔
      (∀ x, H x ∈ unitary ℤ) ∧
        ∀ (j : Fin n) (a b : ι),
          ∑ x : {k : Fin n // k ≠ j} → ι, H (insertCoord j a x) * H (insertCoord j b x) =
            if a = b then (Fintype.card ι : ℤ) ^ (n - 1) else 0 :=
  ⟨fun hH ↦ ⟨hH.apply_mem, hH.sum_insertCoord_mul⟩,
    fun ⟨hmem, hkron⟩ ↦ ⟨hmem, fun j a b hab ↦ by simpa [hab] using hkron j a b⟩⟩

/-- A proper `n`-dimensional Hadamard array over `ℤ` (Schlichta 1971/1979): an `n`-dimensional
Hadamard array every `2`-dimensional layer of which is a Hadamard matrix. -/
@[mk_iff]
structure IsProperHadamardArray {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (Fin n → ι) → ℤ) : Prop where
  /-- The underlying array is an `n`-dimensional Hadamard array. -/
  isHadamardArray : IsHadamardArray H
  /-- Every `2`-dimensional layer along distinct coordinates `j₁ ≠ j₂` is Hadamard. -/
  twoDimLayer_isHadamard ⦃j₁ j₂ : Fin n⦄ (hne : j₁ ≠ j₂) (c : Fin n → ι) :
    (twoDimLayer H j₁ j₂ c).IsHadamard

end Defs

/-! ### Dimension 2 and 3 Bridges, Symmetries, and Order Obstructions -/

section BasicProperties

private def finTwoComplEquiv (ι : Type*) (j : Fin 2) : ι ≃ ({k : Fin 2 // k ≠ j} → ι) where
  toFun y _ := y
  invFun f := f ⟨j.succAbove 0, Fin.succAbove_ne j 0⟩
  left_inv _ := rfl
  right_inv f := by
    ext ⟨k, hk⟩
    match j, k with
    | 0, 0 | 1, 1 => exact False.elim (hk rfl)
    | 0, 1 | 1, 0 => rfl

/-- A `2`-dimensional array `(x 0, x 1) ↦ A (x 0) (x 1)` is a Hadamard array if and only if `A` is
a Hadamard matrix. -/
@[simp]
theorem isHadamardArray_fin_two_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} :
    IsHadamardArray (fun x : Fin 2 → ι ↦ A (x 0) (x 1)) ↔ A.IsHadamard := by
  constructor
  · intro hH
    have hmul_self : ∀ i j : ι, A i j * A i j = 1 := fun i j ↦ hH.apply_mul_self ![i, j]
    refine ⟨fun i j ↦ hH.apply_mem ![i, j], ?_, ?_⟩ <;> ext a b <;> by_cases hab : a = b
    · subst hab; simp [Matrix.mul_apply, hmul_self]
    · have h0 := hH.orthog_ne 0 hab
      rw [← (finTwoComplEquiv ι 0).sum_comp] at h0
      simpa [Matrix.mul_apply, hab, finTwoComplEquiv, insertCoord_def] using h0
    · subst hab; simp [Matrix.mul_apply, hmul_self]
    · have h1 := hH.orthog_ne 1 hab
      rw [← (finTwoComplEquiv ι 1).sum_comp] at h1
      simpa [Matrix.mul_apply, hab, finTwoComplEquiv, insertCoord_def] using h1
  · intro hA
    refine ⟨fun x ↦ hA.apply_mem (x 0) (x 1), fun j a b hab ↦ ?_⟩
    match j with
    | 0 =>
      rw [← (finTwoComplEquiv ι 0).sum_comp]
      simpa [Matrix.mul_apply, hab, finTwoComplEquiv, insertCoord_def] using
        congr($hA.mul_conjTranspose a b)
    | 1 =>
      rw [← (finTwoComplEquiv ι 1).sum_comp]
      simpa [Matrix.mul_apply, hab, finTwoComplEquiv, insertCoord_def] using
        congr($hA.conjTranspose_mul a b)

/-- In dimension `2`, proper Hadamard arrays coincide with Hadamard matrices. -/
@[simp]
theorem isProperHadamardArray_fin_two_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} :
    IsProperHadamardArray (fun x : Fin 2 → ι ↦ A (x 0) (x 1)) ↔ A.IsHadamard := by
  refine ⟨fun hH ↦ isHadamardArray_fin_two_iff.mp hH.isHadamardArray, fun hA ↦ ?_⟩
  refine ⟨isHadamardArray_fin_two_iff.mpr hA, fun j₁ j₂ hne c ↦ ?_⟩
  match j₁, j₂ with
  | 0, 0 | 1, 1 => exact False.elim (hne rfl)
  | 0, 1 =>
    have hlayer : twoDimLayer (fun x : Fin 2 → ι ↦ A (x 0) (x 1)) 0 1 c = A := by ext; rfl
    rwa [hlayer]
  | 1, 0 =>
    have hlayer : twoDimLayer (fun x : Fin 2 → ι ↦ A (x 0) (x 1)) 1 0 c = Aᵀ := by ext; rfl
    rw [hlayer]; exact hA.transpose

private def finThreeComplEquiv (ι : Type*) (j : Fin 3) :
    (ι × ι) ≃ ({k : Fin 3 // k ≠ j} → ι) where
  toFun p k := if k.val = j.succAbove 0 then p.1 else p.2
  invFun f :=
    (f ⟨j.succAbove 0, Fin.succAbove_ne j 0⟩, f ⟨j.succAbove 1, Fin.succAbove_ne j 1⟩)
  left_inv := fun ⟨x, y⟩ ↦ by
    have hne : j.succAbove 1 ≠ j.succAbove 0 :=
      fun h ↦ by simpa using j.succAbove_right_injective h
    simp [hne]
  right_inv f := by
    ext ⟨k, hk⟩
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 => exact False.elim (hk rfl)
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => rfl

/-- Explicit coordinate criterion for `3`-dimensional Hadamard arrays: `±1` entries together with
orthogonality of parallel `2`-dimensional slices along each of the three axes. -/
theorem isHadamardArray_fin_three_iff {ι : Type*} [Fintype ι] {H : (Fin 3 → ι) → ℤ} :
    IsHadamardArray H ↔
      (∀ x y z : ι, H ![x, y, z] ∈ unitary ℤ) ∧
        (∀ ⦃a b : ι⦄, a ≠ b → ∑ x : ι, ∑ y : ι, H ![a, x, y] * H ![b, x, y] = 0) ∧
        (∀ ⦃a b : ι⦄, a ≠ b → ∑ x : ι, ∑ y : ι, H ![x, a, y] * H ![x, b, y] = 0) ∧
        (∀ ⦃a b : ι⦄, a ≠ b → ∑ x : ι, ∑ y : ι, H ![x, y, a] * H ![x, y, b] = 0) := by
  have heta : ∀ v : Fin 3 → ι, ![v 0, v 1, v 2] = v := fun v ↦ by ext i; fin_cases i <;> rfl
  have h0 : ∀ (a : ι) (p : ι × ι),
      insertCoord 0 a (finThreeComplEquiv ι 0 p) = ![a, p.1, p.2] := fun _ ⟨_, _⟩ ↦ by
    ext i; fin_cases i <;> rfl
  have h1 : ∀ (a : ι) (p : ι × ι),
      insertCoord 1 a (finThreeComplEquiv ι 1 p) = ![p.1, a, p.2] := fun _ ⟨_, _⟩ ↦ by
    ext i; fin_cases i <;> rfl
  have h2 : ∀ (a : ι) (p : ι × ι),
      insertCoord 2 a (finThreeComplEquiv ι 2 p) = ![p.1, p.2, a] := fun _ ⟨_, _⟩ ↦ by
    ext i; fin_cases i <;> rfl
  constructor
  · intro hH
    refine ⟨fun x y z ↦ hH.apply_mem ![x, y, z], fun a b hab ↦ ?_, fun a b hab ↦ ?_,
      fun a b hab ↦ ?_⟩
    · have hs := hH.orthog_ne 0 hab
      rw [← (finThreeComplEquiv ι 0).sum_comp, Fintype.sum_prod_type] at hs
      simpa only [h0] using hs
    · have hs := hH.orthog_ne 1 hab
      rw [← (finThreeComplEquiv ι 1).sum_comp, Fintype.sum_prod_type] at hs
      simpa only [h1] using hs
    · have hs := hH.orthog_ne 2 hab
      rw [← (finThreeComplEquiv ι 2).sum_comp, Fintype.sum_prod_type] at hs
      simpa only [h2] using hs
  · rintro ⟨hmem, hs0, hs1, hs2⟩
    refine ⟨fun v ↦ by rw [← heta v]; exact hmem (v 0) (v 1) (v 2), fun j a b hab ↦ ?_⟩
    match j with
    | 0 =>
      rw [← (finThreeComplEquiv ι 0).sum_comp, Fintype.sum_prod_type]; simpa only [h0] using hs0 hab
    | 1 =>
      rw [← (finThreeComplEquiv ι 1).sum_comp, Fintype.sum_prod_type]; simpa only [h1] using hs1 hab
    | 2 =>
      rw [← (finThreeComplEquiv ι 2).sum_comp, Fintype.sum_prod_type]; simpa only [h2] using hs2 hab

/-- A cyclically invariant `3`-dimensional `±1` array whose parallel slices along the last
coordinate are orthogonal is a `3`-dimensional Hadamard array. -/
theorem isHadamardArray_fin_three_of_cyclic {ι : Type*} [Fintype ι] {H : (Fin 3 → ι) → ℤ}
    (hcyc : ∀ x y z : ι, H ![x, y, z] = H ![y, z, x])
    (hmem : ∀ x y z : ι, H ![x, y, z] ∈ unitary ℤ)
    (horth : ∀ ⦃a b : ι⦄, a ≠ b → ∑ x : ι, ∑ y : ι, H ![x, y, a] * H ![x, y, b] = 0) :
    IsHadamardArray H := by
  rw [isHadamardArray_fin_three_iff]
  refine ⟨hmem, fun a b hab ↦ ?_, fun a b hab ↦ ?_, horth⟩
  · simp_rw [hcyc a, hcyc b]; exact horth hab
  · have hshift : ∀ x y : ι, H ![x, a, y] * H ![x, b, y] = H ![y, x, a] * H ![y, x, b] :=
      fun x y ↦ by rw [hcyc x a y, hcyc a y x, hcyc x b y, hcyc b y x]
    simp_rw [hshift]; rw [Finset.sum_comm]; exact horth hab

/-- Permuting the `n` coordinate axes of an `n`-dimensional Hadamard array yields a Hadamard
array. -/
theorem IsHadamardArray.comp_perm {n : ℕ} {ι : Type*} [Fintype ι] {H : (Fin n → ι) → ℤ}
    (hH : IsHadamardArray H) (σ : Equiv.Perm (Fin n)) :
    IsHadamardArray (fun x ↦ H (x ∘ σ)) := by
  refine ⟨fun x ↦ hH.apply_mem (x ∘ σ), fun j a b hab ↦ ?_⟩
  let eSub : {r : Fin n // r ≠ σ.symm j} ≃ {k : Fin n // k ≠ j} :=
    { toFun := fun r ↦ ⟨σ r.val, fun h ↦ r.property (by simpa using congrArg σ.symm h)⟩
      invFun := fun k ↦ ⟨σ.symm k.val, fun h ↦ k.property (by simpa using congrArg σ h)⟩
      left_inv := fun r ↦ Subtype.ext (σ.symm_apply_apply r.val)
      right_inv := fun k ↦ Subtype.ext (σ.apply_symm_apply k.val) }
  let ePi : ({k : Fin n // k ≠ j} → ι) ≃ ({r : Fin n // r ≠ σ.symm j} → ι) :=
    Equiv.arrowCongr eSub.symm (Equiv.refl ι)
  have hcomp : ∀ (c : ι) (x : {k : Fin n // k ≠ j} → ι),
      insertCoord j c x ∘ σ = insertCoord (σ.symm j) c (ePi x) := fun c x ↦ by
    ext r
    by_cases hr : r = σ.symm j
    · subst hr; simp [Function.comp_apply]
    · have hσr : σ r ≠ j := fun h ↦ hr (by simpa using congrArg σ.symm h)
      simp [Function.comp_apply, hr, hσr, ePi, eSub]
  simp_rw [hcomp]
  rw [ePi.sum_comp (fun y ↦ H (insertCoord (σ.symm j) a y) * H (insertCoord (σ.symm j) b y))]
  exact hH.orthog_ne (σ.symm j) hab

@[simp]
theorem isHadamardArray_comp_perm_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {H : (Fin n → ι) → ℤ} (σ : Equiv.Perm (Fin n)) :
    IsHadamardArray (fun x ↦ H (x ∘ σ)) ↔ IsHadamardArray H :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_perm σ.symm, fun h ↦ h.comp_perm σ⟩

@[simp]
theorem twoDimLayer_comp_perm {n : ℕ} {ι R : Type*} (H : (Fin n → ι) → R)
    (σ : Equiv.Perm (Fin n)) (j₁ j₂ : Fin n) (c : Fin n → ι) :
    twoDimLayer (fun x ↦ H (x ∘ σ)) j₁ j₂ c =
      twoDimLayer H (σ.symm j₁) (σ.symm j₂) (c ∘ σ) := by
  have hupd : ∀ (f : Fin n → ι) (j : Fin n) (v : ι),
      Function.update f j v ∘ σ = Function.update (f ∘ σ) (σ.symm j) v := fun f j v ↦ by
    ext r
    by_cases hr : r = σ.symm j
    · subst hr; simp
    · have hσr : σ r ≠ j := fun h ↦ hr (by simpa using congrArg σ.symm h)
      simp [hr, hσr]
  ext x y; simp [hupd]

/-- Permuting the `n` coordinate axes preserves proper Hadamard arrays. -/
theorem IsProperHadamardArray.comp_perm {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hH : IsProperHadamardArray H) (σ : Equiv.Perm (Fin n)) :
    IsProperHadamardArray (fun x ↦ H (x ∘ σ)) :=
  ⟨hH.isHadamardArray.comp_perm σ, fun _ _ hne c ↦ by
    rw [twoDimLayer_comp_perm]
    exact hH.twoDimLayer_isHadamard (σ.symm.injective.ne hne) (c ∘ σ)⟩

@[simp]
theorem isProperHadamardArray_comp_perm_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (σ : Equiv.Perm (Fin n)) :
    IsProperHadamardArray (fun x ↦ H (x ∘ σ)) ↔ IsProperHadamardArray H :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_perm σ.symm, fun h ↦ h.comp_perm σ⟩

/-- Reindexing each coordinate axis `i : Fin n` independently along a family of bijections
`e : Fin n → (κ ≃ ι)` preserves `n`-dimensional Hadamard arrays. -/
theorem IsHadamardArray.comp_pi_equiv {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (e : Fin n → κ ≃ ι) :
    IsHadamardArray (fun x ↦ H (fun i ↦ e i (x i))) := by
  refine ⟨fun x ↦ hH.apply_mem (fun i ↦ e i (x i)), fun j a b hab ↦ ?_⟩
  let ePi : ({k : Fin n // k ≠ j} → κ) ≃ ({k : Fin n // k ≠ j} → ι) :=
    { toFun := fun x k ↦ e k.val (x k)
      invFun := fun y k ↦ (e k.val).symm (y k)
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun y ↦ by ext k; simp }
  have hcomp : ∀ (c : κ) (x : {k : Fin n // k ≠ j} → κ),
      (fun i ↦ e i (insertCoord j c x i)) = insertCoord j (e j c) (ePi x) := fun c x ↦ by
    ext i; by_cases hi : i = j <;> simp [hi, ePi]
  simp_rw [hcomp]
  rw [ePi.sum_comp (fun y ↦ H (insertCoord j (e j a) y) * H (insertCoord j (e j b) y))]
  exact hH.orthog_ne j ((e j).injective.ne hab)

/-- Pulling back an array along coordinate bijections `e : Fin n → (κ ≃ ι)` preserves
`Matrix.IsHadamardArray`. -/
@[simp]
theorem isHadamardArray_comp_pi_equiv_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : (Fin n → ι) → ℤ} (e : Fin n → κ ≃ ι) :
    IsHadamardArray (fun x ↦ H (fun i ↦ e i (x i))) ↔ IsHadamardArray H :=
  ⟨fun h ↦ by simpa using h.comp_pi_equiv (fun i ↦ (e i).symm), fun h ↦ h.comp_pi_equiv e⟩

/-- Reindexing the symbol alphabet along `e : κ ≃ ι` preserves `n`-dimensional Hadamard arrays. -/
theorem IsHadamardArray.comp_equiv {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : (Fin n → ι) → ℤ} (hH : IsHadamardArray H) (e : κ ≃ ι) :
    IsHadamardArray (fun x ↦ H (e ∘ x)) :=
  hH.comp_pi_equiv fun _ ↦ e

/-- Reindexing the symbol alphabet along `e : κ ≃ ι` preserves `Matrix.IsHadamardArray`. -/
theorem isHadamardArray_comp_equiv_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : (Fin n → ι) → ℤ} (e : κ ≃ ι) :
    IsHadamardArray (fun x ↦ H (e ∘ x)) ↔ IsHadamardArray H :=
  isHadamardArray_comp_pi_equiv_iff fun _ ↦ e

@[simp]
theorem twoDimLayer_comp_pi_equiv {n : ℕ} {ι κ R : Type*} (H : (Fin n → ι) → R)
    (e : Fin n → κ ≃ ι) (j₁ j₂ : Fin n) (c : Fin n → κ) :
    twoDimLayer (fun x ↦ H (fun i ↦ e i (x i))) j₁ j₂ c =
      (twoDimLayer H j₁ j₂ (fun i ↦ e i (c i))).submatrix (e j₁) (e j₂) := by
  ext x y
  simp only [twoDimLayer_apply, submatrix_apply]
  congr 1; ext k
  by_cases hk2 : k = j₂
  · subst hk2; simp
  · by_cases hk1 : k = j₁
    · subst hk1; simp [hk2]
    · simp [hk1, hk2]

/-- Reindexing each coordinate axis `i : Fin n` independently along a family of bijections
`e : Fin n → (κ ≃ ι)` preserves proper `n`-dimensional Hadamard arrays. -/
theorem IsProperHadamardArray.comp_pi_equiv {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : (Fin n → ι) → ℤ}
    (hH : IsProperHadamardArray H) (e : Fin n → κ ≃ ι) :
    IsProperHadamardArray (fun x ↦ H (fun i ↦ e i (x i))) :=
  ⟨hH.isHadamardArray.comp_pi_equiv e, fun j₁ j₂ hne c ↦ by
    rw [twoDimLayer_comp_pi_equiv, isHadamard_submatrix_equiv_iff]
    exact hH.twoDimLayer_isHadamard hne (fun i ↦ e i (c i))⟩

/-- Pulling back an array along coordinate bijections `e : Fin n → (κ ≃ ι)` preserves
`Matrix.IsProperHadamardArray`. -/
@[simp]
theorem isProperHadamardArray_comp_pi_equiv_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : (Fin n → ι) → ℤ} (e : Fin n → κ ≃ ι) :
    IsProperHadamardArray (fun x ↦ H (fun i ↦ e i (x i))) ↔ IsProperHadamardArray H :=
  ⟨fun h ↦ by simpa using h.comp_pi_equiv (fun i ↦ (e i).symm), fun h ↦ h.comp_pi_equiv e⟩

/-- Reindexing the symbol alphabet along `e : κ ≃ ι` preserves proper Hadamard arrays. -/
theorem IsProperHadamardArray.comp_equiv {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : (Fin n → ι) → ℤ}
    (hH : IsProperHadamardArray H) (e : κ ≃ ι) :
    IsProperHadamardArray (fun x ↦ H (e ∘ x)) :=
  hH.comp_pi_equiv fun _ ↦ e

/-- Reindexing the symbol alphabet along `e : κ ≃ ι` preserves `Matrix.IsProperHadamardArray`. -/
theorem isProperHadamardArray_comp_equiv_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : (Fin n → ι) → ℤ} (e : κ ≃ ι) :
    IsProperHadamardArray (fun x ↦ H (e ∘ x)) ↔ IsProperHadamardArray H :=
  isProperHadamardArray_comp_pi_equiv_iff fun _ ↦ e

/-- Negating an `n`-dimensional Hadamard array gives an `n`-dimensional Hadamard array. -/
theorem IsHadamardArray.neg {n : ℕ} {ι : Type*} [Fintype ι] {H : (Fin n → ι) → ℤ}
    (hH : IsHadamardArray H) : IsHadamardArray (-H) :=
  ⟨fun x ↦ by simpa [Unitary.mem_iff] using hH.apply_mem x,
    fun j a b hab ↦ by simpa using hH.orthog_ne j hab⟩

@[simp]
theorem isHadamardArray_neg_iff {n : ℕ} {ι : Type*} [Fintype ι] {H : (Fin n → ι) → ℤ} :
    IsHadamardArray (-H) ↔ IsHadamardArray H :=
  ⟨fun h ↦ by simpa using h.neg, IsHadamardArray.neg⟩

@[simp]
theorem twoDimLayer_neg {n : ℕ} {ι R : Type*} [Neg R] (H : (Fin n → ι) → R) (j₁ j₂ : Fin n)
    (c : Fin n → ι) :
    twoDimLayer (-H) j₁ j₂ c = -twoDimLayer H j₁ j₂ c := by
  ext x y; rfl

/-- Negating a proper `n`-dimensional Hadamard array gives a proper Hadamard array. -/
theorem IsProperHadamardArray.neg {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hH : IsProperHadamardArray H) : IsProperHadamardArray (-H) :=
  ⟨hH.isHadamardArray.neg, fun _ _ hne c ↦ by
    rw [twoDimLayer_neg]; exact (hH.twoDimLayer_isHadamard hne c).neg⟩

@[simp]
theorem isProperHadamardArray_neg_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} :
    IsProperHadamardArray (-H) ↔ IsProperHadamardArray H :=
  ⟨fun h ↦ by simpa using h.neg, IsProperHadamardArray.neg⟩

/-- No `1`-dimensional Hadamard array exists of order strictly greater than `1`. -/
theorem not_isHadamardArray_fin_one {ι : Type*} [Fintype ι] (hcard : 1 < Fintype.card ι)
    (H : (Fin 1 → ι) → ℤ) : ¬ IsHadamardArray H := by
  intro hH
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  let x₀ : {k : Fin 1 // k ≠ 0} → ι := fun ⟨k, hk⟩ ↦ False.elim (hk (Subsingleton.elim k 0))
  have hsingle : (Finset.univ : Finset ({k : Fin 1 // k ≠ 0} → ι)) = {x₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ x₀, fun x _ ↦ by
      ext ⟨k, hk⟩; exact False.elim (hk (Subsingleton.elim k 0))⟩
  have horth := hH.orthog_ne 0 hab
  rw [hsingle, Finset.sum_singleton] at horth
  rcases hH.apply_eq_one_or_neg_one (insertCoord 0 a x₀) with ha | ha <;>
    rcases hH.apply_eq_one_or_neg_one (insertCoord 0 b x₀) with hb | hb <;>
    simp [ha, hb] at horth

/-- Every `n`-dimensional Hadamard array of dimension `2 ≤ n` and order `1 < Fintype.card ι` has
even order. -/
theorem IsHadamardArray.even_card {n : ℕ} {ι : Type*} [Fintype ι] {H : (Fin n → ι) → ℤ}
    (hn : 2 ≤ n) (hcard : 1 < Fintype.card ι) (hH : IsHadamardArray H) :
    Even (Fintype.card ι) := by
  let j : Fin n := ⟨0, by omega⟩
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  have hdvd_term : ∀ x : {k : Fin n // k ≠ j} → ι,
      (2 : ℤ) ∣ H (insertCoord j a x) * H (insertCoord j b x) + 1 := fun x ↦ by
    rcases hH.apply_eq_one_or_neg_one (insertCoord j a x) with ha | ha <;>
      rcases hH.apply_eq_one_or_neg_one (insertCoord j b x) with hb | hb <;>
      simp [ha, hb]
  have hsum : ∑ x : {k : Fin n // k ≠ j} → ι,
      (H (insertCoord j a x) * H (insertCoord j b x) + 1) =
        (Fintype.card ι : ℤ) ^ (n - 1) := by
    rw [Finset.sum_add_distrib, hH.orthog_ne j hab, zero_add]; simp
  have hdvd_pow_int : (2 : ℤ) ∣ (Fintype.card ι : ℤ) ^ (n - 1) := by
    rw [← hsum]; exact Finset.dvd_sum fun x _ ↦ hdvd_term x
  have hdvd_pow : 2 ∣ Fintype.card ι ^ (n - 1) := by exact_mod_cast hdvd_pow_int
  exact even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hdvd_pow)

/-- Every proper `n`-dimensional Hadamard array of dimension `2 ≤ n` and order `2 < Fintype.card ι`
has order divisible by `4`. -/
theorem IsProperHadamardArray.four_dvd_card {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hn : 2 ≤ n) (hcard : 2 < Fintype.card ι)
    (hH : IsProperHadamardArray H) :
    4 ∣ Fintype.card ι := by
  obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let j₁ : Fin n := ⟨0, by omega⟩
  let j₂ : Fin n := ⟨1, by omega⟩
  have hne : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
  exact (hH.twoDimLayer_isHadamard hne (fun _ ↦ a)).four_dvd_card hcard

end BasicProperties

/-! ### Propriety Sufficiency, 4D Square-Order Reshaping, and Concrete `Fin 2` Witnesses -/

section ProperAndReshape

private def subtypeInsertEquiv {α ι : Type*} [DecidableEq α] (m₀ : α) :
    (ι × ({r : α // r ≠ m₀} → ι)) ≃ (α → ι) where
  toFun p r := if h : r = m₀ then p.1 else p.2 ⟨r, h⟩
  invFun f := (f m₀, fun r ↦ f r.val)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · simp
    · ext ⟨r, hr⟩; simp [hr]
  right_inv f := by ext r; by_cases hr : r = m₀ <;> simp [hr]

/-- For dimension `2 ≤ n`, an array over `ℤ` whose `2`-dimensional layers with `j₁ < j₂` are all
Hadamard matrices is automatically a proper `n`-dimensional Hadamard array. -/
theorem isProperHadamardArray_of_twoDimLayer {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hn : 2 ≤ n)
    (h2 : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ < j₂ → ∀ c : Fin n → ι, (twoDimLayer H j₁ j₂ c).IsHadamard) :
    IsProperHadamardArray H := by
  have h2_ne : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≠ j₂ → ∀ c : Fin n → ι,
      (twoDimLayer H j₁ j₂ c).IsHadamard := by
    intro j₁ j₂ hne c
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 hlt c
    · rw [← twoDimLayer_swap hne c]; exact (h2 hgt c).transpose
  refine ⟨⟨fun x ↦ ?_, fun j a b hab ↦ ?_⟩, h2_ne⟩
  · let j₁ : Fin n := ⟨0, by omega⟩
    let j₂ : Fin n := ⟨1, by omega⟩
    have hlt : j₁ < j₂ := by simp [j₁, j₂, Fin.lt_def]
    simpa [twoDimLayer_apply] using (h2 hlt x).apply_mem (x j₁) (x j₂)
  · have ⟨m, hm⟩ : ∃ m : Fin n, m ≠ j := by
      by_cases hj : j.val = 0
      · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, hj]⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩
    let m₀ : {k : Fin n // k ≠ j} := ⟨m, hm⟩
    let e := subtypeInsertEquiv (ι := ι) m₀
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    let cz : Fin n → ι := insertCoord j a (e (a, z))
    have hslice : ∀ u y : ι,
        insertCoord j u (e (y, z)) = Function.update (Function.update cz j u) m y := by
      intro u y; ext k
      by_cases hkj : k = j
      · subst hkj; simp [cz, hm.symm]
      · by_cases hkm : k = m
        · subst hkm; simp [hkj, m₀, e, subtypeInsertEquiv]
        · have hsub : (⟨k, hkj⟩ : {r : Fin n // r ≠ j}) ≠ m₀ :=
            fun h ↦ hkm (congrArg Subtype.val h)
          simp [cz, e, subtypeInsertEquiv, hkj, hkm, hsub]
    have hlayerHad : (twoDimLayer H j m cz).IsHadamard := h2_ne hm.symm cz
    have hrow : ∑ y : ι, twoDimLayer H j m cz a y * twoDimLayer H j m cz b y = 0 := by
      simpa [Matrix.mul_apply, hab] using congr($hlayerHad.mul_conjTranspose a b)
    simpa only [hslice, twoDimLayer_apply] using hrow

@[simp low]
theorem isProperHadamardArray_iff_lt {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (Fin n → ι) → ℤ} (hn : 2 ≤ n) :
    IsProperHadamardArray H ↔
      ∀ ⦃j₁ j₂ : Fin n⦄, j₁ < j₂ → ∀ c : Fin n → ι, (twoDimLayer H j₁ j₂ c).IsHadamard :=
  ⟨fun hH _ _ hlt c ↦ hH.twoDimLayer_isHadamard hlt.ne c,
    isProperHadamardArray_of_twoDimLayer hn⟩

/-- Reshape a `2`-dimensional matrix of square order `v²` indexed by `ι × ι` into a
`4`-dimensional array of order `v` indexed by `Fin 4 → ι` (Yang–Niu–Xu). -/
def fourDimOfSqOrder {ι : Type*} (h : Matrix (ι × ι) (ι × ι) ℤ) : (Fin 4 → ι) → ℤ :=
  fun x ↦ h (x 0, x 1) (x 2, x 3)

/-- Definitional unfolding of `Matrix.fourDimOfSqOrder`. -/
theorem fourDimOfSqOrder_def {ι : Type*} (h : Matrix (ι × ι) (ι × ι) ℤ) :
    fourDimOfSqOrder h = fun x ↦ h (x 0, x 1) (x 2, x 3) :=
  rfl

@[simp, grind =]
theorem fourDimOfSqOrder_apply {ι : Type*} (h : Matrix (ι × ι) (ι × ι) ℤ) (x : Fin 4 → ι) :
    fourDimOfSqOrder h x = h (x 0, x 1) (x 2, x 3) :=
  rfl

private def finFourComplEquiv (ι : Type*) (j : Fin 4) :
    (ι × (ι × ι)) ≃ ({k : Fin 4 // k ≠ j} → ι) where
  toFun p k :=
    if k.val = j.succAbove 0 then p.1
    else if k.val = j.succAbove 1 then p.2.1
    else p.2.2
  invFun f :=
    (f ⟨j.succAbove 0, Fin.succAbove_ne j 0⟩,
      (f ⟨j.succAbove 1, Fin.succAbove_ne j 1⟩, f ⟨j.succAbove 2, Fin.succAbove_ne j 2⟩))
  left_inv := fun ⟨_, _, _⟩ ↦ by match j with | 0 | 1 | 2 | 3 => rfl
  right_inv f := by
    ext ⟨k, hk⟩
    match j, k with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hk rfl)
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl

/-- Reshaping a `2`-dimensional Hadamard matrix of square order `v²` indexed by `ι × ι` produces a
`4`-dimensional Hadamard array of order `v` indexed by `Fin 4 → ι` (Yang–Niu–Xu). -/
theorem isHadamardArray_fourDimOfSqOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix (ι × ι) (ι × ι) ℤ} (hh : h.IsHadamard) :
    IsHadamardArray (fourDimOfSqOrder h) := by
  have hrow : ∀ ⦃p q : ι × ι⦄, p ≠ q → ∑ r : ι × ι, h p r * h q r = 0 := fun p q hpq ↦ by
    simpa [Matrix.mul_apply, hpq] using congr($hh.mul_conjTranspose p q)
  have hcol : ∀ ⦃p q : ι × ι⦄, p ≠ q → ∑ r : ι × ι, h r p * h r q = 0 := fun p q hpq ↦ by
    simpa [Matrix.mul_apply, hpq] using congr($hh.conjTranspose_mul p q)
  refine ⟨fun x ↦ hh.apply_mem (x 0, x 1) (x 2, x 3), fun j a b hab ↦ ?_⟩
  match j with
  | 0 =>
    rw [← (finFourComplEquiv ι 0).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hcoords : ∀ (c : ι) (r : ι × ι),
        fourDimOfSqOrder h (insertCoord 0 c (finFourComplEquiv ι 0 (u, r))) = h (c, u) r :=
      fun _ _ ↦ rfl
    simpa only [hcoords] using hrow (fun hc ↦ hab (Prod.mk.inj hc).1)
  | 1 =>
    rw [← (finFourComplEquiv ι 1).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hcoords : ∀ (c : ι) (r : ι × ι),
        fourDimOfSqOrder h (insertCoord 1 c (finFourComplEquiv ι 1 (u, r))) = h (u, c) r :=
      fun _ _ ↦ rfl
    simpa only [hcoords] using hrow (fun hc ↦ hab (Prod.mk.inj hc).2)
  | 2 =>
    rw [← (finFourComplEquiv ι 2).sum_comp, Fintype.sum_prod_type]
    have hcoords : ∀ (c u : ι) (r : ι × ι),
        fourDimOfSqOrder h (insertCoord 2 c (finFourComplEquiv ι 2 (u, r))) =
          h (u, r.1) (c, r.2) := fun _ _ _ ↦ rfl
    simp_rw [hcoords, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simpa only [Fintype.sum_prod_type] using hcol (fun hc ↦ hab (Prod.mk.inj hc).1)
  | 3 =>
    rw [← (finFourComplEquiv ι 3).sum_comp, Fintype.sum_prod_type]
    have hcoords : ∀ (c u : ι) (r : ι × ι),
        fourDimOfSqOrder h (insertCoord 3 c (finFourComplEquiv ι 3 (u, r))) =
          h (u, r.1) (r.2, c) := fun _ _ _ ↦ rfl
    simp_rw [hcoords, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simpa only [Fintype.sum_prod_type] using hcol (fun hc ↦ hab (Prod.mk.inj hc).2)

/-- Reshaping a `2`-dimensional Hadamard matrix `h : Matrix κ κ ℤ` along a square-order bijection
`ϕ : ι × ι ≃ κ` produces a `4`-dimensional Hadamard array `fourDimOfSqOrder (h.submatrix ϕ ϕ)` of
order `Fintype.card ι`. -/
theorem isHadamardArray_fourDimOfSqOrder_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (ϕ : ι × ι ≃ κ) {h : Matrix κ κ ℤ} (hh : h.IsHadamard) :
    IsHadamardArray (fourDimOfSqOrder (h.submatrix ϕ ϕ)) := by
  classical
  exact isHadamardArray_fourDimOfSqOrder ((isHadamard_submatrix_equiv_iff ϕ ϕ).mpr hh)

/-- If `h : Matrix κ κ ℤ` is a Hadamard matrix and `ϕ : ι × ι ≃ κ` is a bijection, then
`fun x : Fin 4 → ι ↦ h (ϕ (x 0, x 1)) (ϕ (x 2, x 3))` is a `4`-dimensional Hadamard array of order
`Fintype.card ι`. -/
theorem isHadamardArray_fourDimOfEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ϕ : ι × ι ≃ κ) {h : Matrix κ κ ℤ} (hh : h.IsHadamard) :
    IsHadamardArray (fun x : Fin 4 → ι ↦ h (ϕ (x 0, x 1)) (ϕ (x 2, x 3))) :=
  isHadamardArray_fourDimOfSqOrder_submatrix ϕ hh

/-- Sharpness of `2 ≤ n` in `Matrix.isProperHadamardArray_of_twoDimLayer`: the `1`-dimensional
all-ones array on `Fin 2` vacuously has every `j₁ < j₂` `2`-dimensional layer Hadamard, yet is not
a `1`-dimensional Hadamard array. -/
theorem twoDimLayer_isHadamard_and_not_isHadamardArray_fin_one :
    (∀ ⦃j₁ j₂ : Fin 1⦄, j₁ < j₂ → ∀ c : Fin 1 → Fin 2,
      (twoDimLayer (fun _ : Fin 1 → Fin 2 ↦ (1 : ℤ)) j₁ j₂ c).IsHadamard) ∧
      ¬ IsHadamardArray (fun _ : Fin 1 → Fin 2 ↦ (1 : ℤ)) :=
  ⟨fun j₁ j₂ hlt ↦ False.elim (lt_irrefl j₁ (Subsingleton.elim j₂ j₁ ▸ hlt)),
    not_isHadamardArray_fin_one (by simp) _⟩

/-- Concrete proper `3`-dimensional Hadamard array of order `2` on `Fin 2`, taking value `-1` when
at least two coordinates equal `1` and `1` otherwise. -/
def properThreeDimFinTwo (x : Fin 3 → Fin 2) : ℤ :=
  if 2 ≤ (x 0).val + (x 1).val + (x 2).val then -1 else 1

/-- Definitional unfolding of `Matrix.properThreeDimFinTwo`. -/
theorem properThreeDimFinTwo_def :
    properThreeDimFinTwo =
      fun x : Fin 3 → Fin 2 ↦ if 2 ≤ (x 0).val + (x 1).val + (x 2).val then -1 else 1 :=
  rfl

@[simp, grind =]
theorem properThreeDimFinTwo_apply (x : Fin 3 → Fin 2) :
    properThreeDimFinTwo x = if 2 ≤ (x 0).val + (x 1).val + (x 2).val then -1 else 1 :=
  rfl

private lemma isHadamard_layer_fin_two (b : Fin 2) :
    (Matrix.of fun x y : Fin 2 ↦
      if 2 ≤ x.val + y.val + b.val then (-1 : ℤ) else 1).IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
  · ext i j; fin_cases b <;> fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases b <;> fin_cases i <;> fin_cases j <;> decide

/-- `Matrix.properThreeDimFinTwo` is a proper `3`-dimensional Hadamard array of order `2`. -/
theorem isProperHadamardArray_properThreeDimFinTwo :
    IsProperHadamardArray properThreeDimFinTwo := by
  refine isProperHadamardArray_of_twoDimLayer (by decide) fun j₁ j₂ hlt c ↦ ?_
  match j₁, j₂ with
  | 0, 1 =>
    have hl : twoDimLayer properThreeDimFinTwo 0 1 c =
        Matrix.of fun x y : Fin 2 ↦ if 2 ≤ x.val + y.val + (c 2).val then (-1 : ℤ) else 1 := by
      ext x y; rw [twoDimLayer_fin_three_01]; rfl
    rw [hl]; exact isHadamard_layer_fin_two (c 2)
  | 0, 2 =>
    have hl : twoDimLayer properThreeDimFinTwo 0 2 c =
        Matrix.of fun x y : Fin 2 ↦ if 2 ≤ x.val + y.val + (c 1).val then (-1 : ℤ) else 1 := by
      ext x y; rw [twoDimLayer_fin_three_02, properThreeDimFinTwo_apply]; simp [Nat.add_right_comm]
    rw [hl]; exact isHadamard_layer_fin_two (c 1)
  | 1, 2 =>
    have hl : twoDimLayer properThreeDimFinTwo 1 2 c =
        Matrix.of fun x y : Fin 2 ↦ if 2 ≤ x.val + y.val + (c 0).val then (-1 : ℤ) else 1 := by
      ext x y; rw [twoDimLayer_fin_three_12, properThreeDimFinTwo_apply]
      simp [Nat.add_comm ((c 0).val), Nat.add_assoc]
    rw [hl]; exact isHadamard_layer_fin_two (c 0)
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 =>
    exact absurd hlt (by decide)

/-- `Matrix.properThreeDimFinTwo` is a `3`-dimensional Hadamard array of order `2`. -/
theorem isHadamardArray_properThreeDimFinTwo :
    IsHadamardArray properThreeDimFinTwo :=
  isProperHadamardArray_properThreeDimFinTwo.isHadamardArray

end ProperAndReshape

end Matrix

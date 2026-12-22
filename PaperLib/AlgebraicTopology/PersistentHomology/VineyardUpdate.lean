module

public import PaperLib.AlgebraicTopology.PersistentHomology.RUDecomposition
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Adjacent Swap Conjugation and the Vineyard $RU$ Update Operator

This module develops swap permutation conjugation (using Mathlib's `Equiv.Perm.permMatrix`),
elementary transvection involutions, adjacent conjugation of strictly upper-triangular square-zero
differential matrices, pivot-column lookup, and the algebraic properties of the
Cohen-Steiner--Edelsbrunner--Morozov four-case vineyard $RU$ update operator over `ZMod 2` under
standard Lean axioms.

Given an `n × n` strictly upper-triangular square-zero differential matrix `D` over a field `F`
with an $RU$ decomposition `D = R * U` and `D k ⟨k.val + 1, hk⟩ = 0`, conjugating `D` by the
adjacent swap permutation matrix `P = (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix F` preserves strict
upper-triangularity and square-zero, and forces the `2 × 2` principal block of `R` on
`{k, ⟨k.val + 1, hk⟩}` to vanish. Over `ZMod 2`, the operators `Matrix.vineyardUpdateR` and
`Matrix.vineyardUpdateU` satisfy `R' * U' = P * (R * U) * P`, preserve unit upper-triangularity
of `U`, and factor through at most two elementary column additions on `P * R * P` and at most two
elementary row additions on `P * U * P`.

## Main declarations

* `Matrix.permMatrix_swap_mul_apply`, `Matrix.mul_permMatrix_swap_apply`,
  `Matrix.permMatrix_swap_mul_self`, `Matrix.conj_permMatrix_swap_apply`: swap permutation matrix
  multiplication and conjugation helpers over `Equiv.Perm.permMatrix`.
* `Matrix.mul_one_add_single_apply_same`, `Matrix.mul_one_add_single_apply_of_ne`,
  `Matrix.one_add_single_mul_apply_same`, `Matrix.one_add_single_mul_apply_of_ne`,
  `Matrix.isUpperUnitriangular_one_add_single`, `Matrix.one_add_single_mul_self`,
  `Matrix.isUnit_one_add_single`: elementary transvections and `ZMod 2` involutions.
* `Matrix.conj_permMatrix_swap_mul_self_eq_zero`,
  `Matrix.isStrictlyUpperTriangular_conj_permMatrix_swap_iff`,
  `Matrix.isStrictlyUpperTriangular_conj_permMatrix_swap`,
  `Matrix.IsRUDecomposition.apply_adj_eq_zero`, `Matrix.IsRUDecomposition.adj_block_eq_zero`:
  adjacent conjugation of differential matrices and vanishing of the `2 × 2` block of `R`.
* `Matrix.pivotCol`, `Matrix.pivotCol_def`, `Matrix.pivotCol_eq_none_iff`,
  `Matrix.colLow_of_pivotCol_eq_some`, `Matrix.IsLowReduced.pivotCol_eq_some_iff`,
  `Matrix.vineyardUpdateR`, `Matrix.vineyardUpdateR_def`, `Matrix.vineyardUpdateU`,
  `Matrix.vineyardUpdateU_def`, `Matrix.vineyardUpdateR_of_none_none`,
  `Matrix.vineyardUpdateR_of_some_some`, `Matrix.vineyardUpdateR_of_none_some`,
  `Matrix.vineyardUpdateR_of_some_none`: pivot-column lookup and the four-case vineyard $RU$
  update.
* `Matrix.vineyardUpdateR_mul_vineyardUpdateU`, `Matrix.IsUpperUnitriangular.vineyardUpdateU`,
  `Matrix.exists_elementary_vineyardUpdate`: algebraic factorization, preservation of unit
  upper-triangularity, and bounded-rank elementary factorization.

## References

* Abigail Hickok, *Computing Persistence Diagram Bundles*, arXiv:2210.06424 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Swap permutation matrices and elementary transvection involutions -/

section SwapPerm

private lemma permMatrixHom_swap {n : ℕ} (R₀ : Type*) [NonAssocSemiring R₀] (i j : Fin n) :
    Matrix.permMatrixHom (R := R₀) (Equiv.swap i j) = (Equiv.swap i j).permMatrix R₀ := by
  rw [Matrix.permMatrixHom_apply, Equiv.Perm.inv_def, Equiv.symm_swap]

/-- Left multiplication by `(Equiv.swap i j).permMatrix R₀` permutes rows by `Equiv.swap i j`. -/
@[simp, grind =]
theorem permMatrix_swap_mul_apply {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀] (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) R₀) (r s : Fin n) :
    ((Equiv.swap i j).permMatrix R₀ * A) r s = A (Equiv.swap i j r) s := by
  rw [← permMatrixHom_swap, Matrix.permMatrixHom_mul_apply, Equiv.symm_swap]

/-- Right multiplication by `(Equiv.swap i j).permMatrix R₀` permutes columns by `Equiv.swap i j`.
-/
@[simp, grind =]
theorem mul_permMatrix_swap_apply {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀] (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) R₀) (r s : Fin n) :
    (A * (Equiv.swap i j).permMatrix R₀) r s = A r (Equiv.swap i j s) := by
  rw [← permMatrixHom_swap, Matrix.mul_permMatrixHom_apply]

/-- Every swap permutation matrix is an involution (`P * P = 1`). -/
@[simp]
theorem permMatrix_swap_mul_self {n : ℕ} (R₀ : Type*) [NonAssocSemiring R₀] (i j : Fin n) :
    (Equiv.swap i j).permMatrix R₀ * (Equiv.swap i j).permMatrix R₀ = 1 := by
  rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

/-- Conjugating `A` by `(Equiv.swap i j).permMatrix R₀` permutes both rows and columns by
`Equiv.swap i j`. -/
@[grind =]
theorem conj_permMatrix_swap_apply {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀] (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) R₀) (r s : Fin n) :
    ((Equiv.swap i j).permMatrix R₀ * A * (Equiv.swap i j).permMatrix R₀) r s =
      A (Equiv.swap i j r) (Equiv.swap i j s) := by
  simp

end SwapPerm

section Elementary

/-- Right multiplication by `1 + Matrix.single p q c` adds `c` times column `p` to column `q`. -/
theorem mul_one_add_single_apply_same {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀]
    (M : Matrix (Fin n) (Fin n) R₀) (p q r : Fin n) (c : R₀) :
    (M * (1 + Matrix.single p q c)) r q = M r q + M r p * c := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_single_apply_same]

/-- Right multiplication by `1 + Matrix.single p q c` leaves every column `s ≠ q` unchanged. -/
theorem mul_one_add_single_apply_of_ne {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀]
    (M : Matrix (Fin n) (Fin n) R₀) (p q r s : Fin n) (c : R₀) (hsq : s ≠ q) :
    (M * (1 + Matrix.single p q c)) r s = M r s := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    Matrix.mul_single_apply_of_ne c p q r s hsq M, add_zero]

/-- Left multiplication by `1 + Matrix.single p q c` adds `c` times row `q` to row `p`. -/
theorem one_add_single_mul_apply_same {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀]
    (M : Matrix (Fin n) (Fin n) R₀) (p q s : Fin n) (c : R₀) :
    ((1 + Matrix.single p q c) * M) p s = M p s + c * M q s := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.single_mul_apply_same]

/-- Left multiplication by `1 + Matrix.single p q c` leaves every row `r ≠ p` unchanged. -/
theorem one_add_single_mul_apply_of_ne {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀]
    (M : Matrix (Fin n) (Fin n) R₀) (p q r s : Fin n) (c : R₀) (hrp : r ≠ p) :
    ((1 + Matrix.single p q c) * M) r s = M r s := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.single_mul_apply_of_ne c p q r s hrp M, add_zero]

/-- Whenever `p < q`, the elementary transvection `1 + Matrix.single p q a` is unit
upper-triangular. -/
theorem isUpperUnitriangular_one_add_single {n : ℕ} {R₀ : Type*} [AddCommGroupWithOne R₀]
    {p q : Fin n} (hpq : p < q) (a : R₀) :
    (1 + Matrix.single p q a).IsUpperUnitriangular := by
  rw [← isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular, add_sub_cancel_left]
  exact strictBlockTriangular_single (b := id) hpq a

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma zmod_two_ne_one_iff {x : ZMod 2} : x ≠ 1 ↔ x = 0 := by revert x; decide

/-- Over `ZMod 2`, every off-diagonal elementary transvection `1 + Matrix.single p q 1` (`p ≠ q`)
is an involution. -/
theorem one_add_single_mul_self {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    (1 + Matrix.single p q (1 : ZMod 2)) * (1 + Matrix.single p q (1 : ZMod 2)) = 1 := by
  have hsq0 : Matrix.single p q (1 : ZMod 2) * Matrix.single p q 1 = 0 := by
    ext r s
    by_cases hsq : s = q
    · subst s
      rw [Matrix.mul_single_apply_same,
        Matrix.single_apply_of_ne p q (1 : ZMod 2) r p (fun h ↦ hpq h.2.symm),
        zero_mul, Matrix.zero_apply]
    · rw [Matrix.mul_single_apply_of_ne (1 : ZMod 2) p q r s hsq, Matrix.zero_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq0, add_zero]
  ext r s
  simp only [Matrix.add_apply]
  rw [add_assoc, zmod_two_add_self, add_zero]

/-- Over `ZMod 2`, every off-diagonal elementary transvection `1 + Matrix.single p q 1` (`p ≠ q`)
is a unit. -/
theorem isUnit_one_add_single {n : ℕ} {p q : Fin n} (hpq : p ≠ q) :
    IsUnit (1 + Matrix.single p q (1 : ZMod 2)) :=
  ⟨⟨_, _, one_add_single_mul_self hpq, one_add_single_mul_self hpq⟩, rfl⟩

end Elementary

/-! ### Adjacent conjugation of differential matrices and vanishing $2 \times 2$ block -/

section AdjacentConjugation

private lemma adjSwap_val {n : ℕ} {k : Fin n} (hk : k.val + 1 < n) (x : Fin n) :
    (Equiv.swap k ⟨k.val + 1, hk⟩ x).val =
      if x.val = k.val then k.val + 1 else if x.val = k.val + 1 then k.val else x.val := by
  by_cases hxk : x = k
  · subst x; simp
  · have hxk_val : x.val ≠ k.val := Fin.val_ne_of_ne hxk
    by_cases hxk' : x = ⟨k.val + 1, hk⟩
    · subst x; simp
    · have hxk'_val : x.val ≠ k.val + 1 := fun hv ↦ hxk' (Fin.ext hv)
      rw [Equiv.swap_apply_of_ne_of_ne hxk hxk']
      simp [hxk_val, hxk'_val]

private lemma adjSwap_lt_of_lt {n : ℕ} {k : Fin n} (hk : k.val + 1 < n) {s r : Fin n}
    (hsr : s < r) (hne : ¬ (s = k ∧ r = ⟨k.val + 1, hk⟩)) :
    Equiv.swap k ⟨k.val + 1, hk⟩ s < Equiv.swap k ⟨k.val + 1, hk⟩ r := by
  have hne_val : ¬ (s.val = k.val ∧ r.val = k.val + 1) :=
    fun ⟨h1, h2⟩ ↦ hne ⟨Fin.ext h1, Fin.ext h2⟩
  have hsr_val : s.val < r.val := hsr
  rw [Fin.lt_def, adjSwap_val hk s, adjSwap_val hk r]
  split_ifs <;> omega

/-- Conjugating a square-zero matrix `D` by any swap permutation matrix preserves square-zero. -/
theorem conj_permMatrix_swap_mul_self_eq_zero {n : ℕ} {R₀ : Type*} [Semiring R₀]
    {D : Matrix (Fin n) (Fin n) R₀} (hD_sq : D * D = 0) (i j : Fin n) :
    ((Equiv.swap i j).permMatrix R₀ * D * (Equiv.swap i j).permMatrix R₀) *
      ((Equiv.swap i j).permMatrix R₀ * D * (Equiv.swap i j).permMatrix R₀) = 0 := by
  let P := (Equiv.swap i j).permMatrix R₀
  calc
    (P * D * P) * (P * D * P) = P * D * (P * P) * D * P := by simp only [Matrix.mul_assoc]
    _ = P * (D * D) * P := by
        rw [permMatrix_swap_mul_self, Matrix.mul_one, Matrix.mul_assoc P D D]
    _ = 0 := by rw [hD_sq, Matrix.mul_zero, Matrix.zero_mul]

/-- For a strictly upper-triangular matrix `D`, the adjacent swap conjugate `P * D * P` at
`(k, ⟨k.val + 1, hk⟩)` is strictly upper-triangular if and only if `D k ⟨k.val + 1, hk⟩ = 0`. -/
theorem isStrictlyUpperTriangular_conj_permMatrix_swap_iff {n : ℕ} {R₀ : Type*}
    [NonAssocSemiring R₀] {D : Matrix (Fin n) (Fin n) R₀}
    (hD_strict : D.IsStrictlyUpperTriangular) (k : Fin n) (hk : k.val + 1 < n) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix R₀ * D *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix R₀).IsStrictlyUpperTriangular ↔
      D k ⟨k.val + 1, hk⟩ = 0 := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let P := (Equiv.swap k k').permMatrix R₀
  refine ⟨fun hconj ↦ ?_, fun hD_adj r s hsr ↦ ?_⟩
  · have h0 : (P * D * P) k' k = 0 :=
      hconj (Fin.le_def.mpr (Nat.le_succ k.val))
    simpa [P, k'] using h0
  · simp only [conj_permMatrix_swap_apply]
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · exact hD_strict le_rfl
    · by_cases hpair : s = k ∧ r = k'
      · rcases hpair with ⟨rfl, rfl⟩; simpa [k'] using hD_adj
      · exact hD_strict (le_of_lt (adjSwap_lt_of_lt hk hlt hpair))

/-- Conjugating a strictly upper-triangular matrix `D` by the adjacent swap permutation matrix at
`(k, ⟨k.val + 1, hk⟩)` preserves strict upper-triangularity when `D k ⟨k.val + 1, hk⟩ = 0`. -/
theorem isStrictlyUpperTriangular_conj_permMatrix_swap {n : ℕ} {R₀ : Type*} [NonAssocSemiring R₀]
    {D : Matrix (Fin n) (Fin n) R₀} {k : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix R₀ * D *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix R₀).IsStrictlyUpperTriangular :=
  (isStrictlyUpperTriangular_conj_permMatrix_swap_iff hD_strict k hk).mpr hD_adj

/-- If `D` is strictly upper-triangular, `D = R * U` is an $RU$ decomposition over a field `F`,
and `D k ⟨k.val + 1, hk⟩ = 0`, then `R k ⟨k.val + 1, hk⟩ = 0`. -/
theorem IsRUDecomposition.apply_adj_eq_zero {n : ℕ} {F : Type*} [Field F]
    {D R U : Matrix (Fin n) (Fin n) F} (hRU : D.IsRUDecomposition R U)
    (hD_strict : D.IsStrictlyUpperTriangular) {k : Fin n} {hk : k.val + 1 < n}
    (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    R k ⟨k.val + 1, hk⟩ = 0 := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hR_strict : R.IsStrictlyUpperTriangular := hRU.isStrictlyUpperTriangular_left hD_strict
  have hexp : D k k' = R k k' * U k' k' := by
    rw [hRU.eq_mul, Matrix.mul_apply, Finset.sum_eq_single k']
    · intro s _ hsk'
      rcases lt_or_gt_of_ne hsk' with hlt | hgt
      · rw [hR_strict (Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt)), zero_mul]
      · rw [hRU.isUpperTriangular hgt, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hD_adj] at hexp
  exact (mul_eq_zero.mp hexp.symm).resolve_right
    ((isUnit_iff_forall_diag_ne_zero hRU.isUpperTriangular).mp hRU.isUnit k')

/-- **Vanishing principal $2 \times 2$ block of `R`.** If `D` is strictly upper-triangular,
`D = R * U` is an $RU$ decomposition over a field `F`, and `D k ⟨k.val + 1, hk⟩ = 0`, then all four
entries of `R` on `{k, ⟨k.val + 1, hk⟩} × {k, ⟨k.val + 1, hk⟩}` vanish. -/
theorem IsRUDecomposition.adj_block_eq_zero {n : ℕ} {F : Type*} [Field F]
    {D R U : Matrix (Fin n) (Fin n) F} (hRU : D.IsRUDecomposition R U)
    (hD_strict : D.IsStrictlyUpperTriangular) {k : Fin n} {hk : k.val + 1 < n}
    (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    R k k = 0 ∧ R k ⟨k.val + 1, hk⟩ = 0 ∧
      R ⟨k.val + 1, hk⟩ k = 0 ∧ R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = 0 := by
  have hR_strict : R.IsStrictlyUpperTriangular := hRU.isStrictlyUpperTriangular_left hD_strict
  exact ⟨hR_strict le_rfl, hRU.apply_adj_eq_zero hD_strict hD_adj,
    hR_strict (Fin.le_def.mpr (Nat.le_succ k.val)), hR_strict le_rfl⟩

end AdjacentConjugation

/-! ### Pivot-column lookup and the four-case vineyard $RU$ update -/

section PivotCol

/-- For an `n × n` matrix `R` and row index `i : Fin n`, `R.pivotCol i` is the least column index
`c : Fin n` satisfying `R.colLow c = some i`, or `none` when no column has lowest nonzero row `i`.
When `R` is column-reduced, `R.pivotCol i` is the unique column with `R.colLow c = some i`. -/
noncomputable def pivotCol {n : ℕ} {F : Type*} [Zero F]
    (R : Matrix (Fin n) (Fin n) F) (i : Fin n) : Option (Fin n) :=
  let S := (Set.toFinite {c : Fin n | R.colLow c = some i}).toFinset
  if h : S.Nonempty then some (S.min' h) else none

/-- Definitional unfolding of `Matrix.pivotCol`. -/
theorem pivotCol_def {n : ℕ} {F : Type*} [Zero F] (R : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    R.pivotCol i =
      let S := (Set.toFinite {c : Fin n | R.colLow c = some i}).toFinset
      if h : S.Nonempty then some (S.min' h) else none := by
  rfl

/-- `R.pivotCol i = none` if and only if no column `c` of `R` satisfies `R.colLow c = some i`. -/
@[grind =]
theorem pivotCol_eq_none_iff {n : ℕ} {F : Type*} [Zero F] {R : Matrix (Fin n) (Fin n) F}
    {i : Fin n} :
    R.pivotCol i = none ↔ ∀ c : Fin n, R.colLow c ≠ some i := by
  rw [pivotCol_def]; dsimp only
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    exact ⟨fun hnone ↦ hnone.elim,
      fun hall ↦ absurd ((Set.Finite.mem_toFinset _).mp hc) (hall c)⟩
  · exact ⟨fun _ c hc ↦ h ⟨c, (Set.Finite.mem_toFinset _).mpr hc⟩, fun _ ↦ rfl⟩

/-- If `R.pivotCol i = some c`, then `R.colLow c = some i`. -/
theorem colLow_of_pivotCol_eq_some {n : ℕ} {F : Type*} [Zero F] {R : Matrix (Fin n) (Fin n) F}
    {i c : Fin n} (h : R.pivotCol i = some c) :
    R.colLow c = some i := by
  rw [pivotCol_def] at h; dsimp only at h
  split_ifs at h with hne
  rw [← Option.some.inj h]
  exact (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ hne)

/-- When `R` is column-reduced, `R.pivotCol i = some c` holds if and only if
`R.colLow c = some i`. -/
@[grind =]
theorem IsLowReduced.pivotCol_eq_some_iff {n : ℕ} {F : Type*} [Zero F]
    {R : Matrix (Fin n) (Fin n) F} (hR : R.IsLowReduced) {i c : Fin n} :
    R.pivotCol i = some c ↔ R.colLow c = some i := by
  refine ⟨colLow_of_pivotCol_eq_some, fun hc ↦ ?_⟩
  rw [pivotCol_def]; dsimp only
  have hne : (Set.toFinite {d : Fin n | R.colLow d = some i}).toFinset.Nonempty :=
    ⟨c, (Set.Finite.mem_toFinset _).mpr hc⟩
  split_ifs
  exact congrArg some
    (isLowReduced_iff.mp hR ((Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ hne)) hc)

end PivotCol

section VineyardDefs

/-- The Cohen-Steiner--Edelsbrunner--Morozov four-case vineyard updated reduced factor `R'` over
`ZMod 2` for the adjacent transposition `k ↔ ⟨k.val + 1, hk⟩`. -/
noncomputable def vineyardUpdateR {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  match R.colLow k, R.colLow k' with
  | none, none =>
    match R.pivotCol k, R.pivotCol k' with
    | some l, some m =>
      if k' < l ∧ k' < m ∧ R k m = 1 then (P * R * P) * (1 + Matrix.single (min l m) (max l m) 1)
      else P * R * P
    | _, _ => P * R * P
  | some i₀, some i₁ =>
    if U k k' = 1 then if i₀ < i₁ then (P * R * P) * L else (P * R * P) * L * T else P * R * P
  | none, some _ => P * R * P
  | some _, none => if U k k' = 1 then (P * R * P) * L * T else P * R * P

/-- Definitional unfolding of `Matrix.vineyardUpdateR`. -/
theorem vineyardUpdateR_def {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    vineyardUpdateR R U k hk =
      let k' : Fin n := ⟨k.val + 1, hk⟩
      let P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
      let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
      let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
      match R.colLow k, R.colLow k' with
      | none, none =>
        match R.pivotCol k, R.pivotCol k' with
        | some l, some m =>
          if k' < l ∧ k' < m ∧ R k m = 1 then
            (P * R * P) * (1 + Matrix.single (min l m) (max l m) 1)
          else P * R * P
        | _, _ => P * R * P
      | some i₀, some i₁ =>
        if U k k' = 1 then if i₀ < i₁ then (P * R * P) * L else (P * R * P) * L * T else P * R * P
      | none, some _ => P * R * P
      | some _, none => if U k k' = 1 then (P * R * P) * L * T else P * R * P := by
  rfl

/-- The Cohen-Steiner--Edelsbrunner--Morozov four-case vineyard updated unit upper-triangular
factor `U'` over `ZMod 2` for the adjacent transposition `k ↔ ⟨k.val + 1, hk⟩`. -/
noncomputable def vineyardUpdateU {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  let U₁ : Matrix (Fin n) (Fin n) (ZMod 2) :=
    if U k k' = 1 then L * (P * U * P) else P * U * P
  match R.colLow k, R.colLow k' with
  | none, none =>
    match R.pivotCol k, R.pivotCol k' with
    | some l, some m =>
      if k' < l ∧ k' < m ∧ R k m = 1 then (1 + Matrix.single (min l m) (max l m) 1) * U₁ else U₁
    | _, _ => U₁
  | some i₀, some i₁ =>
    if U k k' = 1 then if i₀ < i₁ then L * (P * U * P) else T * (L * (P * U * P)) else P * U * P
  | none, some _ => U₁
  | some _, none => if U k k' = 1 then T * (L * (P * U * P)) else P * U * P

/-- Definitional unfolding of `Matrix.vineyardUpdateU`. -/
theorem vineyardUpdateU_def {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    vineyardUpdateU R U k hk =
      let k' : Fin n := ⟨k.val + 1, hk⟩
      let P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
      let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
      let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
      let U₁ : Matrix (Fin n) (Fin n) (ZMod 2) :=
        if U k k' = 1 then L * (P * U * P) else P * U * P
      match R.colLow k, R.colLow k' with
      | none, none =>
        match R.pivotCol k, R.pivotCol k' with
        | some l, some m =>
          if k' < l ∧ k' < m ∧ R k m = 1 then
            (1 + Matrix.single (min l m) (max l m) 1) * U₁
          else U₁
        | _, _ => U₁
      | some i₀, some i₁ =>
        if U k k' = 1 then if i₀ < i₁ then L * (P * U * P) else T * (L * (P * U * P))
        else P * U * P
      | none, some _ => U₁
      | some _, none => if U k k' = 1 then T * (L * (P * U * P)) else P * U * P := by
  rfl

/-- Evaluation of `Matrix.vineyardUpdateR` in the positive--positive case
(`R.colLow k = none` and `R.colLow ⟨k.val + 1, hk⟩ = none`). -/
theorem vineyardUpdateR_of_none_none {n : ℕ} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n} (hk0 : R.colLow k = none)
    (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    vineyardUpdateR R U k hk =
      let P := (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)
      match R.pivotCol k, R.pivotCol ⟨k.val + 1, hk⟩ with
      | some l, some m =>
        if ⟨k.val + 1, hk⟩ < l ∧ ⟨k.val + 1, hk⟩ < m ∧ R k m = 1 then
          (P * R * P) * (1 + Matrix.single (min l m) (max l m) 1)
        else P * R * P
      | _, _ => P * R * P := by
  rw [vineyardUpdateR_def]; simp only [hk0, hk1]

/-- Evaluation of `Matrix.vineyardUpdateR` in the negative--negative case
(`R.colLow k = some i₀` and `R.colLow ⟨k.val + 1, hk⟩ = some i₁`). -/
theorem vineyardUpdateR_of_some_some {n : ℕ} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₀ i₁ : Fin n} {hk : k.val + 1 < n} (hk0 : R.colLow k = some i₀)
    (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    vineyardUpdateR R U k hk =
      let P := (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)
      if U k ⟨k.val + 1, hk⟩ = 1 then
        if i₀ < i₁ then (P * R * P) * (1 + Matrix.single ⟨k.val + 1, hk⟩ k 1)
        else (P * R * P) * (1 + Matrix.single ⟨k.val + 1, hk⟩ k 1) *
          (1 + Matrix.single k ⟨k.val + 1, hk⟩ 1)
      else P * R * P := by
  rw [vineyardUpdateR_def]; simp only [hk0, hk1]

/-- Evaluation of `Matrix.vineyardUpdateR` in the positive--negative case
(`R.colLow k = none` and `R.colLow ⟨k.val + 1, hk⟩ = some i₁`). -/
theorem vineyardUpdateR_of_none_some {n : ℕ} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₁ : Fin n} {hk : k.val + 1 < n} (hk0 : R.colLow k = none)
    (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    vineyardUpdateR R U k hk =
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) := by
  rw [vineyardUpdateR_def]; simp only [hk0, hk1]

/-- Evaluation of `Matrix.vineyardUpdateR` in the negative--positive case
(`R.colLow k = some i₀` and `R.colLow ⟨k.val + 1, hk⟩ = none`). -/
theorem vineyardUpdateR_of_some_none {n : ℕ} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₀ : Fin n} {hk : k.val + 1 < n} (hk0 : R.colLow k = some i₀)
    (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    vineyardUpdateR R U k hk =
      let P := (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)
      if U k ⟨k.val + 1, hk⟩ = 1 then
        (P * R * P) * (1 + Matrix.single ⟨k.val + 1, hk⟩ k 1) *
          (1 + Matrix.single k ⟨k.val + 1, hk⟩ 1)
      else P * R * P := by
  rw [vineyardUpdateR_def]; simp only [hk0, hk1]

end VineyardDefs

/-! ### Factorization, unit upper-triangularity, and bounded elementary rank -/

section VineyardAlgebraic

private lemma adj_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) : k ≠ ⟨k.val + 1, hk⟩ :=
  fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k.val) (congrArg Fin.val h)

private lemma adj_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) : k < ⟨k.val + 1, hk⟩ :=
  Fin.lt_def.mpr (Nat.lt_succ_self k.val)

private lemma vineyardUpdate_branches {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let P := (Equiv.swap k k').permMatrix (ZMod 2)
    let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
    let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
    let U₁ := if U k k' = 1 then L * (P * U * P) else P * U * P
    (R.colLow k = none ∧ vineyardUpdateR R U k hk = P * R * P ∧
      vineyardUpdateU R U k hk = U₁) ∨
    (R.colLow k = none ∧ ∃ p q : Fin n, p < q ∧
      vineyardUpdateR R U k hk = (P * R * P) * (1 + Matrix.single p q 1) ∧
      vineyardUpdateU R U k hk = (1 + Matrix.single p q 1) * U₁) ∨
    (vineyardUpdateR R U k hk = P * R * P ∧ vineyardUpdateU R U k hk = P * U * P) ∨
    (vineyardUpdateR R U k hk = (P * R * P) * L ∧ vineyardUpdateU R U k hk = L * (P * U * P)) ∨
    (vineyardUpdateR R U k hk = (P * R * P) * L * T ∧
      vineyardUpdateU R U k hk = T * (L * (P * U * P))) := by
  dsimp only
  rw [vineyardUpdateR_def, vineyardUpdateU_def]; dsimp only
  set k' : Fin n := ⟨k.val + 1, hk⟩
  cases hk0 : R.colLow k with
  | none =>
    cases R.colLow k' with
    | none =>
      dsimp only
      cases hp0 : R.pivotCol k with
      | none => exact Or.inl ⟨rfl, rfl, rfl⟩
      | some l =>
        cases hp1 : R.pivotCol k' with
        | none => exact Or.inl ⟨rfl, rfl, rfl⟩
        | some m =>
          dsimp only
          by_cases hcond : k' < l ∧ k' < m ∧ R k m = 1
          · have hlm : l ≠ m := fun heq ↦ adj_ne k hk (Option.some.inj
              (((heq ▸ colLow_of_pivotCol_eq_some hp0).symm).trans
                (colLow_of_pivotCol_eq_some hp1)))
            exact Or.inr (Or.inl ⟨rfl, min l m, max l m, min_lt_max.mpr hlm,
              ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)⟩)
          · exact Or.inl ⟨rfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)⟩
    | some _ => exact Or.inl ⟨rfl, rfl, rfl⟩
  | some _ =>
    cases R.colLow k' with
    | none =>
      dsimp only; split_ifs
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | some _ =>
      dsimp only; split_ifs
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma conj_mul_L_eq_of_colLow_eq_none {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n} (hk0 : R.colLow k = none) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)) *
      (1 + Matrix.single ⟨k.val + 1, hk⟩ k 1) =
    (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) := by
  ext r s
  by_cases hsk : s = k
  · subst s
    rw [mul_one_add_single_apply_same]
    have hR0 : ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)) r ⟨k.val + 1, hk⟩ = 0 := by
      simp [colLow_eq_none_iff.mp hk0]
    rw [hR0, zero_mul, add_zero]
  · exact mul_one_add_single_apply_of_ne _ _ _ _ _ _ hsk

private lemma conj_mul_conj_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    ((Equiv.swap i j).permMatrix (ZMod 2) * A * (Equiv.swap i j).permMatrix (ZMod 2)) *
      ((Equiv.swap i j).permMatrix (ZMod 2) * B * (Equiv.swap i j).permMatrix (ZMod 2)) =
    (Equiv.swap i j).permMatrix (ZMod 2) * (A * B) * (Equiv.swap i j).permMatrix (ZMod 2) := by
  let P := (Equiv.swap i j).permMatrix (ZMod 2)
  calc
    (P * A * P) * (P * B * P) = P * A * (P * P) * B * P := by simp only [Matrix.mul_assoc]
    _ = P * (A * B) * P := by rw [permMatrix_swap_mul_self, Matrix.mul_one, Matrix.mul_assoc P A B]

/-- For all `R, U` over `ZMod 2`, the product `vineyardUpdateR R U k hk * vineyardUpdateU R U k hk`
equals the conjugated product `P * (R * U) * P`. -/
theorem vineyardUpdateR_mul_vineyardUpdateU {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    vineyardUpdateR R U k hk * vineyardUpdateU R U k hk =
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * (R * U) *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) := by
  have hbr := vineyardUpdate_branches R U k hk
  dsimp only at hbr
  set k' : Fin n := ⟨k.val + 1, hk⟩
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  set L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  set T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  have hL_sq : L * L = 1 := one_add_single_mul_self (adj_ne k hk).symm
  have hT_sq : T * T = 1 := one_add_single_mul_self (adj_ne k hk)
  have hU₁_mul : R.colLow k = none →
      (P * R * P) * (if U k k' = 1 then L * (P * U * P) else P * U * P) = P * (R * U) * P := by
    intro hk0; split_ifs
    · calc
        (P * R * P) * (L * (P * U * P))
            = ((P * R * P) * L) * (L * (P * U * P)) := by
                rw [conj_mul_L_eq_of_colLow_eq_none hk0]
        _ = (P * R * P) * (L * L) * (P * U * P) := by simp only [Matrix.mul_assoc]
        _ = P * (R * U) * P := by rw [hL_sq, Matrix.mul_one, conj_mul_conj_eq]
    · exact conj_mul_conj_eq R U k k'
  rcases hbr with ⟨hk0, hR', hU'⟩ | ⟨hk0, p, q, hpq, hR', hU'⟩ | ⟨hR', hU'⟩ | ⟨hR', hU'⟩ |
      ⟨hR', hU'⟩
  · rw [hR', hU']; exact hU₁_mul hk0
  · rw [hR', hU']
    calc
      ((P * R * P) * (1 + Matrix.single p q 1)) *
          ((1 + Matrix.single p q 1) * (if U k k' = 1 then L * (P * U * P) else P * U * P))
          = (P * R * P) * ((1 + Matrix.single p q 1) * (1 + Matrix.single p q 1)) *
              (if U k k' = 1 then L * (P * U * P) else P * U * P) := by simp only [Matrix.mul_assoc]
      _ = P * (R * U) * P := by
          rw [one_add_single_mul_self (ne_of_lt hpq), Matrix.mul_one, hU₁_mul hk0]
  · rw [hR', hU']; exact conj_mul_conj_eq R U k k'
  · rw [hR', hU']
    calc
      ((P * R * P) * L) * (L * (P * U * P))
          = (P * R * P) * (L * L) * (P * U * P) := by simp only [Matrix.mul_assoc]
      _ = P * (R * U) * P := by rw [hL_sq, Matrix.mul_one, conj_mul_conj_eq]
  · rw [hR', hU']
    calc
      ((P * R * P) * L * T) * (T * (L * (P * U * P)))
          = (P * R * P) * L * (T * T) * L * (P * U * P) := by simp only [Matrix.mul_assoc]
      _ = (P * R * P) * (L * L) * (P * U * P) := by
          rw [hT_sq, Matrix.mul_one, Matrix.mul_assoc (P * R * P) L L]
      _ = P * (R * U) * P := by rw [hL_sq, Matrix.mul_one, conj_mul_conj_eq]

private lemma isUpperUnitriangular_vineyardU1 {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : U.IsUpperUnitriangular) (k : Fin n) (hk : k.val + 1 < n) :
    (if U k ⟨k.val + 1, hk⟩ = 1 then
      (1 + Matrix.single ⟨k.val + 1, hk⟩ k 1) *
        ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * U *
          (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2))
    else
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * U *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)).IsUpperUnitriangular := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  split_ifs with hu
  · rw [isUpperUnitriangular_def]
    refine ⟨fun r s hsr ↦ ?_, fun r ↦ ?_⟩
    · by_cases hrk' : r = k'
      · subst r
        rw [one_add_single_mul_apply_same, one_mul]
        by_cases hsk : s = k
        · subst s
          have h1 : (P * U * P) k' k = 1 := by simpa [P] using hu
          have h2 : (P * U * P) k k = 1 := by simpa [P] using hU.apply_diag k'
          rw [h1, h2, zmod_two_add_self]
        · have hsk_lt : s < k :=
            Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hsr) (Fin.val_ne_of_ne hsk))
          have h1 : (P * U * P) k' s = 0 := by
            simp only [P, conj_permMatrix_swap_apply]
            exact hU.isUpperTriangular (adjSwap_lt_of_lt hk hsr (fun ⟨h, _⟩ ↦ hsk h))
          have h2 : (P * U * P) k s = 0 := by
            simp only [P, conj_permMatrix_swap_apply]
            exact hU.isUpperTriangular (adjSwap_lt_of_lt hk hsk_lt (fun ⟨_, h⟩ ↦ adj_ne k hk h))
          rw [h1, h2, add_zero]
      · rw [one_add_single_mul_apply_of_ne _ _ _ _ _ _ hrk']
        simp only [P, conj_permMatrix_swap_apply]
        exact hU.isUpperTriangular (adjSwap_lt_of_lt hk hsr (fun ⟨_, hr⟩ ↦ hrk' hr))
    · by_cases hrk' : r = k'
      · subst r
        rw [one_add_single_mul_apply_same, one_mul]
        have h1 : (P * U * P) k' k' = 1 := by simpa [P] using hU.apply_diag k
        have h2 : (P * U * P) k k' = 0 := by
          have hklt : k < k' := adj_lt k hk
          simpa [P] using hU.isUpperTriangular hklt
        rw [h1, h2, add_zero]
      · rw [one_add_single_mul_apply_of_ne _ _ _ _ _ _ hrk']
        simpa [P] using hU.apply_diag (Equiv.swap k k' r)
  · have hu0 : U k k' = 0 := zmod_two_ne_one_iff.mp hu
    rw [isUpperUnitriangular_def]
    refine ⟨fun r s hsr ↦ ?_, fun r ↦ by simpa [P] using hU.apply_diag (Equiv.swap k k' r)⟩
    simp only [P, conj_permMatrix_swap_apply]
    by_cases hpair : s = k ∧ r = k'
    · rcases hpair with ⟨rfl, rfl⟩; simpa using hu0
    · exact hU.isUpperTriangular (adjSwap_lt_of_lt hk hsr hpair)

/-- Whenever `U` is unit upper-triangular over `ZMod 2`, `vineyardUpdateU R U k hk` is unit
upper-triangular for any matrix `R`. -/
theorem IsUpperUnitriangular.vineyardUpdateU {n : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hU : U.IsUpperUnitriangular) (R : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    (Matrix.vineyardUpdateU R U k hk).IsUpperUnitriangular := by
  have hU₁ := isUpperUnitriangular_vineyardU1 hU k hk
  have hT : (1 + Matrix.single k ⟨k.val + 1, hk⟩ (1 : ZMod 2)).IsUpperUnitriangular :=
    isUpperUnitriangular_one_add_single (adj_lt k hk) 1
  rw [vineyardUpdateU_def]; dsimp only
  set k' : Fin n := ⟨k.val + 1, hk⟩
  cases R.colLow k with
  | none =>
    cases R.colLow k' with
    | none =>
      dsimp only
      cases hp0 : R.pivotCol k with
      | none => exact hU₁
      | some l =>
        cases hp1 : R.pivotCol k' with
        | none => exact hU₁
        | some m =>
          dsimp only
          by_cases hcond : k' < l ∧ k' < m ∧ R k m = 1
          · simp only [hcond]
            have hlm : l ≠ m := fun heq ↦ adj_ne k hk (Option.some.inj
              (((heq ▸ colLow_of_pivotCol_eq_some hp0).symm).trans
                (colLow_of_pivotCol_eq_some hp1)))
            exact (isUpperUnitriangular_one_add_single (min_lt_max.mpr hlm) 1).mul hU₁
          · simp only [hcond, ↓reduceIte]; exact hU₁
    | some _ => exact hU₁
  | some _ =>
    cases R.colLow k' with
    | none =>
      dsimp only; split_ifs with hu
      · exact hT.mul (by simpa only [hu, ↓reduceIte] using hU₁)
      · simpa only [hu, ↓reduceIte] using hU₁
    | some _ =>
      dsimp only; split_ifs with hu
      · simpa only [hu, ↓reduceIte] using hU₁
      · exact hT.mul (by simpa only [hu, ↓reduceIte] using hU₁)
      · simpa only [hu, ↓reduceIte] using hU₁

/-- **Bounded-rank elementary factorization of the vineyard update.** For all `R, U` over `ZMod 2`,
`vineyardUpdateR R U k hk` and `vineyardUpdateU R U k hk` are obtained from `P * R * P` and
`P * U * P` by at most two elementary column additions and at most two elementary row additions. -/
theorem exists_elementary_vineyardUpdate {n : ℕ} (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (k : Fin n) (hk : k.val + 1 < n) :
    let P := (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)
    ∃ E₁ E₂ F₁ F₂ : Matrix (Fin n) (Fin n) (ZMod 2),
      (E₁ = 1 ∨ ∃ p q : Fin n, p ≠ q ∧ E₁ = 1 + Matrix.single p q 1) ∧
      (E₂ = 1 ∨ ∃ p q : Fin n, p ≠ q ∧ E₂ = 1 + Matrix.single p q 1) ∧
      (F₁ = 1 ∨ ∃ p q : Fin n, p ≠ q ∧ F₁ = 1 + Matrix.single p q 1) ∧
      (F₂ = 1 ∨ ∃ p q : Fin n, p ≠ q ∧ F₂ = 1 + Matrix.single p q 1) ∧
      vineyardUpdateR R U k hk = (P * R * P) * E₁ * E₂ ∧
      vineyardUpdateU R U k hk = F₂ * F₁ * (P * U * P) := by
  dsimp only
  have hbr := vineyardUpdate_branches R U k hk
  dsimp only at hbr
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  let L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  let T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  let IsElem : Matrix (Fin n) (Fin n) (ZMod 2) → Prop :=
    fun M ↦ M = 1 ∨ ∃ p q : Fin n, p ≠ q ∧ M = 1 + Matrix.single p q 1
  have h1 : IsElem 1 := Or.inl rfl
  have hL : IsElem L := Or.inr ⟨k', k, (adj_ne k hk).symm, rfl⟩
  have hT : IsElem T := Or.inr ⟨k, k', adj_ne k hk, rfl⟩
  have hu1 : ∃ F₁, IsElem F₁ ∧
      (if U k k' = 1 then L * (P * U * P) else P * U * P) = F₁ * (P * U * P) := by
    split_ifs
    · exact ⟨L, hL, rfl⟩
    · exact ⟨1, h1, (Matrix.one_mul _).symm⟩
  obtain ⟨F₁, hF₁, hF₁_eq⟩ := hu1
  rcases hbr with ⟨-, hR', hU'⟩ | ⟨-, p, q, hpq, hR', hU'⟩ | ⟨hR', hU'⟩ | ⟨hR', hU'⟩ | ⟨hR', hU'⟩
  · exact ⟨1, 1, F₁, 1, h1, h1, hF₁, h1, by simp [hR'],
      by rw [hU', Matrix.one_mul]; exact hF₁_eq⟩
  · have hS : IsElem (1 + Matrix.single p q 1) := Or.inr ⟨p, q, ne_of_lt hpq, rfl⟩
    exact ⟨1 + Matrix.single p q 1, 1, F₁, 1 + Matrix.single p q 1, hS, h1, hF₁, hS,
      by simp [hR'], by
        rw [hU', Matrix.mul_assoc (1 + Matrix.single p q 1) F₁ (P * U * P)]
        exact congrArg _ hF₁_eq⟩
  · exact ⟨1, 1, 1, 1, h1, h1, h1, h1, by simp [hR'], by simp [hU']⟩
  · exact ⟨L, 1, L, 1, hL, h1, hL, h1, by simp [hR', L, k'], by simp [hU', L, k']⟩
  · exact ⟨L, T, L, T, hL, hT, hL, hT, hR', by rw [hU', ← Matrix.mul_assoc]⟩

end VineyardAlgebraic

end Matrix

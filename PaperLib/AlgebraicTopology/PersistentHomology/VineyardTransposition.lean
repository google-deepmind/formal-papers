/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.VineyardUpdate

/-!
# Vineyard Transposition Update Theorem and Bounded Pair Change

This module establishes the main Cohen-Steiner--Edelsbrunner--Morozov vineyard transposition update
theorem and its bounded pair-change corollaries over `ZMod 2`, building on
`PaperLib.AlgebraicTopology.PersistentHomology.VineyardUpdate`.

Given an `n × n` strictly upper-triangular square-zero differential matrix `D` over `ZMod 2` with
an $RU$ decomposition `D = R * U` and vanishing adjacent entry `D k ⟨k.val + 1, hk⟩ = 0`, we derive
explicit four-case `colLow` formulas for `Matrix.vineyardUpdateR R U k hk`, prove that
`(Matrix.vineyardUpdateR R U k hk, Matrix.vineyardUpdateU R U k hk)` is a valid $RU$ decomposition
of `P * D * P`, show that all `(birth, death)` pairs disjoint from `{k, ⟨k.val + 1, hk⟩}` are
preserved with at most two active pairs touching `{k, ⟨k.val + 1, hk⟩}`, and construct explicit
`Fin 3` and `Fin 4` witnesses exercising the nontrivial swap branches.

## Main results

* `Matrix.colLow_vineyardUpdateR_pos_pos`, `Matrix.colLow_vineyardUpdateR_neg_neg`,
  `Matrix.colLow_vineyardUpdateR_pos_neg`, `Matrix.colLow_vineyardUpdateR_neg_pos`,
  `Matrix.isLowReduced_vineyardUpdateR`, `Matrix.isRUDecomposition_vineyardUpdate`: the Vineyard
  Transposition Update Theorem and explicit four-case `colLow` formulas.
* `Matrix.colLow_vineyardUpdateR_of_ne`, `Matrix.colLow_vineyardUpdateR_eq_some_iff_of_ne`,
  `Matrix.IsRUDecomposition.card_adj_pairs_le_two`,
  `Matrix.card_adj_pairs_vineyardUpdateR_le_two`, `Matrix.exists_vineyardUpdate_fin_three`,
  `Matrix.exists_vineyardUpdate_pos_pos_swap_fin_four`,
  `Matrix.exists_vineyardUpdate_neg_neg_swap_fin_four`: bounded pair change and `Fin 3` / `Fin 4`
  update witnesses.

## References

* D. Cohen-Steiner, H. Edelsbrunner, and D. Morozov, *Vines and vineyards by updating persistence
  in linear time*, Proc. 22nd Annual Symposium on Computational Geometry (SoCG 2006), ACM, 2006,
  pp. 119–126, doi:10.1145/1137856.1137877.
* H. Edelsbrunner and J. L. Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, Providence, RI, 2010, Ch. VII.
* Abigail Hickok, *Computing Persistence Diagram Bundles*, arXiv:2210.06424 (2022) (source
  licensed under CC BY 4.0).

## Tags

persistent homology, vineyard algorithm, RU decomposition, adjacent transposition
-/

public section

namespace Matrix

/-! ### Casewise `colLow` characterizations and the Main Vineyard Update Theorem -/

section VineyardMain

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private lemma zmod_two_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by revert x; decide

private lemma zmod_two_ne_one_iff {x : ZMod 2} : x ≠ 1 ↔ x = 0 := by revert x; decide

private lemma zmod_two_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

private lemma adj_ne {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) : k ≠ ⟨k.val + 1, hk⟩ :=
  fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k.val) (congrArg Fin.val h)

private lemma adj_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) : k < ⟨k.val + 1, hk⟩ :=
  Fin.lt_def.mpr (Nat.lt_succ_self k.val)

private lemma eq_min_or_eq_max {α : Type*} [LinearOrder α] {c l m : α} (h : c = l ∨ c = m) :
    c = min l m ∨ c = max l m := by
  rcases le_total l m with hle | hle <;> rcases h with rfl | rfl
  · exact Or.inl (min_eq_left hle).symm
  · exact Or.inr (max_eq_right hle).symm
  · exact Or.inr (max_eq_left hle).symm
  · exact Or.inl (min_eq_right hle).symm

private lemma conj_col_adj_left {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n}
    (hkk' : R k ⟨k.val + 1, hk⟩ = 0) (hk'k' : R ⟨k.val + 1, hk⟩ ⟨k.val + 1, hk⟩ = 0) (r : Fin n) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)) r k = R r ⟨k.val + 1, hk⟩ := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_left]
  by_cases hrk : r = k
  · subst r; rw [Equiv.swap_apply_left, hk'k', hkk']
  · by_cases hrk' : r = k'
    · subst r; rw [Equiv.swap_apply_right, hkk', hk'k']
    · rw [Equiv.swap_apply_of_ne_of_ne hrk hrk']

private lemma conj_col_adj_right {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n}
    (hkk : R k k = 0) (hk'k : R ⟨k.val + 1, hk⟩ k = 0) (r : Fin n) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)) r ⟨k.val + 1, hk⟩ = R r k := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_right]
  by_cases hrk : r = k
  · subst r; rw [Equiv.swap_apply_left, hk'k, hkk]
  · by_cases hrk' : r = k'
    · subst r; rw [Equiv.swap_apply_right, hkk, hk'k]
    · rw [Equiv.swap_apply_of_ne_of_ne hrk hrk']

private lemma colLow_conj_of_ne_adj {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k c : Fin n} {hk : k.val + 1 < n} (hck : c ≠ k) (hck' : c ≠ ⟨k.val + 1, hk⟩)
    (hlowk : R.colLow c ≠ some k) (hlowk' : R.colLow c ≠ some ⟨k.val + 1, hk⟩) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)).colLow c = R.colLow c := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  cases hlow : R.colLow c with
  | none =>
    exact colLow_eq_none_iff.mpr fun r ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne hck hck', colLow_eq_none_iff.mp hlow]
  | some r₀ =>
    have hr₀k : r₀ ≠ k := fun h ↦ hlowk (h ▸ hlow)
    have hr₀k' : r₀ ≠ k' := fun h ↦ hlowk' (h ▸ hlow)
    obtain ⟨hne0, hgt⟩ := colLow_eq_some_iff.mp hlow
    refine colLow_eq_some_iff.mpr ⟨?_, fun r hr ↦ ?_⟩
    · simpa [Equiv.swap_apply_of_ne_of_ne hck hck',
        Equiv.swap_apply_of_ne_of_ne hr₀k hr₀k'] using hne0
    · simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_of_ne_of_ne hck hck']
      have h : r₀ < Equiv.swap k k' r := by
        by_cases hrk : r = k
        · subst r; rw [Equiv.swap_apply_left]; exact lt_trans hr (adj_lt k hk)
        · by_cases hrk' : r = k'
          · subst r; rw [Equiv.swap_apply_right]
            exact Fin.lt_def.mpr
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) (Fin.val_ne_of_ne hr₀k))
          · rwa [Equiv.swap_apply_of_ne_of_ne hrk hrk']
      exact hgt _ h

private lemma colLow_conj_of_eq_some_left {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k c : Fin n} {hk : k.val + 1 < n} (hck : c ≠ k) (hck' : c ≠ ⟨k.val + 1, hk⟩)
    (hlow : R.colLow c = some k) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)).colLow c = some ⟨k.val + 1, hk⟩ := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  obtain ⟨hne0, hgt⟩ := colLow_eq_some_iff.mp hlow
  refine colLow_eq_some_iff.mpr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne hck hck'] using hne0,
    fun r hr ↦ ?_⟩
  simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_of_ne_of_ne hck hck',
    Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans (adj_lt k hk) hr)) (ne_of_gt hr)]
  exact hgt r (lt_trans (adj_lt k hk) hr)

private lemma colLow_conj_of_eq_some_right {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k c : Fin n} {hk : k.val + 1 < n} (hck : c ≠ k) (hck' : c ≠ ⟨k.val + 1, hk⟩)
    (hlow : R.colLow c = some ⟨k.val + 1, hk⟩) :
    ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * R *
      (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)).colLow c =
      if R k c = 1 then some ⟨k.val + 1, hk⟩ else some k := by
  set k' : Fin n := ⟨k.val + 1, hk⟩
  obtain ⟨hne0, hgt⟩ := colLow_eq_some_iff.mp hlow
  split_ifs with hRkc
  · refine colLow_eq_some_iff.mpr ⟨by simp [Equiv.swap_apply_of_ne_of_ne hck hck', hRkc],
      fun r hr ↦ ?_⟩
    simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_of_ne_of_ne hck hck',
      Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans (adj_lt k hk) hr)) (ne_of_gt hr)]
    exact hgt r hr
  · have hRkc0 : R k c = 0 := zmod_two_ne_one_iff.mp hRkc
    refine colLow_eq_some_iff.mpr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne hck hck'] using hne0,
      fun r hr ↦ ?_⟩
    simp only [conj_permMatrix_swap_apply, Equiv.swap_apply_of_ne_of_ne hck hck']
    by_cases hrk' : r = k'
    · subst r; simpa using hRkc0
    · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hr) hrk']
      exact hgt r (Fin.lt_def.mpr
        (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hr) (Fin.val_ne_of_ne hrk').symm))

private lemma colLow_mul_one_add_single_of_ne {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p q c : Fin n) (hcq : c ≠ q) :
    (M * (1 + Matrix.single p q 1)).colLow c = M.colLow c := by
  simp only [colLow_apply]
  exact congrArg vecLow (funext fun r ↦ mul_one_add_single_apply_of_ne _ _ _ _ _ _ hcq)

/-- **Positive--positive case `colLow` characterization.** When `R.colLow k = none` and
`R.colLow ⟨k.val + 1, hk⟩ = none`, `vineyardUpdateR R U k hk` keeps columns `k` and
`⟨k.val + 1, hk⟩` zero, assigns `(some ⟨k.val + 1, hk⟩, some k)` to `(min l m, max l m)` when both
pivot columns `l, m` exist with `R k m = 1`, maps `l ↦ some ⟨k.val + 1, hk⟩` and
`m ↦ if R k m = 1 then some ⟨k.val + 1, hk⟩ else some k` otherwise, and fixes all other columns. -/
theorem colLow_vineyardUpdateR_pos_pos {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hRU : D.IsRUDecomposition R U) (hk0 : R.colLow k = none)
    (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    ((vineyardUpdateR R U k hk).colLow k = none ∧
      (vineyardUpdateR R U k hk).colLow ⟨k.val + 1, hk⟩ = none) ∧
    (∀ l m : Fin n, R.colLow l = some k → R.colLow m = some ⟨k.val + 1, hk⟩ → R k m = 1 →
      (vineyardUpdateR R U k hk).colLow (min l m) = some ⟨k.val + 1, hk⟩ ∧
      (vineyardUpdateR R U k hk).colLow (max l m) = some k) ∧
    ((¬ ∃ l m : Fin n, R.colLow l = some k ∧ R.colLow m = some ⟨k.val + 1, hk⟩ ∧ R k m = 1) →
      (∀ l : Fin n, R.colLow l = some k →
        (vineyardUpdateR R U k hk).colLow l = some ⟨k.val + 1, hk⟩) ∧
      (∀ m : Fin n, R.colLow m = some ⟨k.val + 1, hk⟩ →
        (vineyardUpdateR R U k hk).colLow m =
          if R k m = 1 then some ⟨k.val + 1, hk⟩ else some k)) ∧
    (∀ c : Fin n, c ≠ k → c ≠ ⟨k.val + 1, hk⟩ → R.colLow c ≠ some k →
      R.colLow c ≠ some ⟨k.val + 1, hk⟩ →
      (vineyardUpdateR R U k hk).colLow c = R.colLow c) := by
  rw [vineyardUpdateR_of_none_none hk0 hk1]; dsimp only
  set k' : Fin n := ⟨k.val + 1, hk⟩
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  have hR_red := hRU.isLowReduced
  have hRk0 : ∀ r, R r k = 0 := colLow_eq_none_iff.mp hk0
  have hRk'0 : ∀ r, R r k' = 0 := colLow_eq_none_iff.mp hk1
  have hP_colk : (P * R * P).colLow k = none := colLow_eq_none_iff.mpr fun r ↦ by
    rw [conj_col_adj_left (hRk'0 k) (hRk'0 k') r, hRk'0]
  have hP_colk' : (P * R * P).colLow k' = none := colLow_eq_none_iff.mpr fun r ↦ by
    rw [conj_col_adj_right (hRk0 k) (hRk0 k') r, hRk0]
  have hl_gt : ∀ l : Fin n, R.colLow l = some k → k' < l := fun l hl ↦
    Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (hRU.colLow_lt hD_strict hl))
      (Fin.val_ne_of_ne fun h ↦ by rw [h, hk1] at hl; cases hl).symm)
  have hm_gt : ∀ m : Fin n, R.colLow m = some k' → k' < m :=
    fun m hm ↦ hRU.colLow_lt hD_strict hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hp0 : R.pivotCol k with
    | none => exact ⟨hP_colk, hP_colk'⟩
    | some l =>
      cases hp1 : R.pivotCol k' with
      | none => exact ⟨hP_colk, hP_colk'⟩
      | some m =>
        dsimp only; split_ifs with hcond
        · have hmax_gt : k' < max l m := lt_of_lt_of_le hcond.1 (le_max_left l m)
          rw [colLow_mul_one_add_single_of_ne _ _ _ k (ne_of_lt (lt_trans (adj_lt k hk) hmax_gt)),
            colLow_mul_one_add_single_of_ne _ _ _ k' (ne_of_lt hmax_gt)]
          exact ⟨hP_colk, hP_colk'⟩
        · exact ⟨hP_colk, hP_colk'⟩
  · intro l m hl hm hRkm
    have hp0 : R.pivotCol k = some l := hR_red.pivotCol_eq_some_iff.mpr hl
    have hp1 : R.pivotCol k' = some m := hR_red.pivotCol_eq_some_iff.mpr hm
    have hkl' : k' < l := hl_gt l hl
    have hkm' : k' < m := hm_gt m hm
    have hlm : l ≠ m := fun heq ↦ adj_ne k hk (Option.some.inj ((heq ▸ hl).symm.trans hm))
    have hpq_lt : min l m < max l m := min_lt_max.mpr hlm
    have hcond : k' < l ∧ k' < m ∧ R k m = 1 := ⟨hkl', hkm', hRkm⟩
    simp only [hp0, hp1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    have hl_ne_k : l ≠ k := ne_of_gt (lt_trans (adj_lt k hk) hkl')
    have hl_ne_k' : l ≠ k' := ne_of_gt hkl'
    have hm_ne_k : m ≠ k := ne_of_gt (lt_trans (adj_lt k hk) hkm')
    have hm_ne_k' : m ≠ k' := ne_of_gt hkm'
    have hP_l : (P * R * P).colLow l = some k' := colLow_conj_of_eq_some_left hl_ne_k hl_ne_k' hl
    have hP_m : (P * R * P).colLow m = some k' := by
      have h := colLow_conj_of_eq_some_right hm_ne_k hm_ne_k' hm
      simpa only [P, hRkm, ↓reduceIte] using h
    refine ⟨?_, ?_⟩
    · rw [colLow_mul_one_add_single_of_ne _ _ _ (min l m) (ne_of_lt hpq_lt)]
      rcases min_choice l m with hmin | hmin <;> rw [hmin]
      · exact hP_l
      · exact hP_m
    · rw [colLow_eq_some_iff]
      let M' := (P * R * P) * (1 + Matrix.single (min l m) (max l m) (1 : ZMod 2))
      have hadd_col : ∀ r : Fin n, M' r (max l m) = (P * R * P) r l + (P * R * P) r m := by
        intro r; dsimp only [M']; rw [mul_one_add_single_apply_same, mul_one]
        rcases le_total l m with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, add_comm]
        · rw [min_eq_right hle, max_eq_left hle]
      have hRkl : R k l = 1 := zmod_two_ne_zero_iff.mp (colLow_eq_some_iff.mp hl).1
      have hRk'l : R k' l = 0 := (colLow_eq_some_iff.mp hl).2 k' (adj_lt k hk)
      have hRk'm : R k' m = 1 := zmod_two_ne_zero_iff.mp (colLow_eq_some_iff.mp hm).1
      refine ⟨?_, fun r hr ↦ ?_⟩
      · change M' k (max l m) ≠ 0; rw [hadd_col k]
        simp [P, Equiv.swap_apply_of_ne_of_ne hl_ne_k hl_ne_k',
          Equiv.swap_apply_of_ne_of_ne hm_ne_k hm_ne_k', hRk'l, hRk'm]
      · change M' r (max l m) = 0; rw [hadd_col r]
        by_cases hrk' : r = k'
        · subst r
          simp [P, Equiv.swap_apply_of_ne_of_ne hl_ne_k hl_ne_k',
            Equiv.swap_apply_of_ne_of_ne hm_ne_k hm_ne_k', hRkl, hRkm, zmod_two_add_self]
        · have hrk : r ≠ k := ne_of_gt hr
          have hk'r : k' < r := Fin.lt_def.mpr
            (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hr) (Fin.val_ne_of_ne hrk').symm)
          simp [P, Equiv.swap_apply_of_ne_of_ne hl_ne_k hl_ne_k',
            Equiv.swap_apply_of_ne_of_ne hm_ne_k hm_ne_k',
            Equiv.swap_apply_of_ne_of_ne hrk hrk',
            (colLow_eq_some_iff.mp hl).2 r (lt_trans (adj_lt k hk) hk'r),
            (colLow_eq_some_iff.mp hm).2 r hk'r]
  · intro hno
    have hbranch : (match R.pivotCol k, R.pivotCol k' with
        | some l, some m =>
          if k' < l ∧ k' < m ∧ R k m = 1 then
            (P * R * P) * (1 + Matrix.single (min l m) (max l m) 1)
          else P * R * P
        | _, _ => P * R * P) = P * R * P := by
      cases hp0 : R.pivotCol k with
      | none => rfl
      | some l =>
        cases hp1 : R.pivotCol k' with
        | none => rfl
        | some m =>
          dsimp only
          exact ite_eq_right_iff.mpr fun ⟨_, _, h1⟩ ↦ absurd ⟨l, m,
            colLow_of_pivotCol_eq_some hp0, colLow_of_pivotCol_eq_some hp1, h1⟩ hno
    have hEq : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M = P * R * P →
        (∀ l : Fin n, R.colLow l = some k → M.colLow l = some k') ∧
        (∀ m : Fin n, R.colLow m = some k' →
          M.colLow m = if R k m = 1 then some k' else some k) := by
      rintro _ rfl
      exact ⟨fun l hl ↦ colLow_conj_of_eq_some_left
          (ne_of_gt (lt_trans (adj_lt k hk) (hl_gt l hl))) (ne_of_gt (hl_gt l hl)) hl,
        fun m hm ↦ colLow_conj_of_eq_some_right
          (ne_of_gt (lt_trans (adj_lt k hk) (hm_gt m hm))) (ne_of_gt (hm_gt m hm)) hm⟩
    exact hEq _ hbranch
  · intro c hck hck' hlowk hlowk'
    cases hp0 : R.pivotCol k with
    | none => exact colLow_conj_of_ne_adj hck hck' hlowk hlowk'
    | some l =>
      cases hp1 : R.pivotCol k' with
      | none => exact colLow_conj_of_ne_adj hck hck' hlowk hlowk'
      | some m =>
        dsimp only; split_ifs
        · have hcmax : c ≠ max l m := by
            rcases max_choice l m with hmax | hmax <;> rw [hmax]
            · exact fun h ↦ hlowk (h ▸ colLow_of_pivotCol_eq_some hp0)
            · exact fun h ↦ hlowk' (h ▸ colLow_of_pivotCol_eq_some hp1)
          rw [colLow_mul_one_add_single_of_ne _ _ _ c hcmax]
          exact colLow_conj_of_ne_adj hck hck' hlowk hlowk'
        · exact colLow_conj_of_ne_adj hck hck' hlowk hlowk'

/-- **Negative--negative case `colLow` characterization.** When `R.colLow k = some i₀` and
`R.colLow ⟨k.val + 1, hk⟩ = some i₁`, both `i₀` and `i₁` are strictly less than `k`, columns `k`
and `⟨k.val + 1, hk⟩` have `colLow` equal to `(some i₀, some i₁)` if `U k ⟨k.val + 1, hk⟩ = 1` and
`i₁ < i₀` and `(some i₁, some i₀)` otherwise, and every column `c ∉ {k, ⟨k.val + 1, hk⟩}` preserves
`colLow`. -/
theorem colLow_vineyardUpdateR_neg_neg {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₀ i₁ : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hk0 : R.colLow k = some i₀) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    (i₀ < k ∧ i₁ < k ∧ i₀ ≠ i₁) ∧
    (vineyardUpdateR R U k hk).colLow k =
      (if U k ⟨k.val + 1, hk⟩ = 1 ∧ i₁ < i₀ then some i₀ else some i₁) ∧
    (vineyardUpdateR R U k hk).colLow ⟨k.val + 1, hk⟩ =
      (if U k ⟨k.val + 1, hk⟩ = 1 ∧ i₁ < i₀ then some i₁ else some i₀) ∧
    (∀ c : Fin n, c ≠ k → c ≠ ⟨k.val + 1, hk⟩ →
      (vineyardUpdateR R U k hk).colLow c = R.colLow c) := by
  rw [vineyardUpdateR_of_some_some hk0 hk1]; dsimp only
  set k' : Fin n := ⟨k.val + 1, hk⟩
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  set L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  set T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  obtain ⟨hRkk, hRkk', hRk'k, hRk'k'⟩ := hRU.adj_block_eq_zero hD_strict hD_adj
  have hi₀_lt : i₀ < k := hRU.colLow_lt hD_strict hk0
  have hi₁_lt : i₁ < k := Fin.lt_def.mpr
    (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hRU.colLow_lt hD_strict hk1))
      (Fin.val_ne_of_ne fun h ↦ (colLow_eq_some_iff.mp hk1).1 (h ▸ hRkk')))
  have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦
    adj_ne k hk (isLowReduced_iff.mp hRU.isLowReduced hk0 (h ▸ hk1))
  have hP_colk : (P * R * P).colLow k = some i₁ := by
    rw [colLow_apply, funext (conj_col_adj_left hRkk' hRk'k'), ← colLow_apply, hk1]
  have hP_colk' : (P * R * P).colLow k' = some i₀ := by
    rw [colLow_apply, funext (conj_col_adj_right hRkk hRk'k), ← colLow_apply, hk0]
  have hPL_colk_apply : ∀ r, ((P * R * P) * L) r k = R r k' + R r k := fun r ↦ by
    rw [mul_one_add_single_apply_same, mul_one, conj_col_adj_left hRkk' hRk'k',
      conj_col_adj_right hRkk hRk'k]
  have hPL_colk : ((P * R * P) * L).colLow k = some (max i₁ i₀) := by
    rw [colLow_apply, funext hPL_colk_apply]
    exact hRU.isLowReduced.vecLow_add_cols hk1 hk0 (adj_ne k hk).symm
  have hno_k : ∀ c : Fin n, R.colLow c ≠ some k := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk0] at hnone; cases hnone
  have hno_k' : ∀ c : Fin n, R.colLow c ≠ some k' := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk1] at hnone; cases hnone
  refine ⟨⟨hi₀_lt, hi₁_lt, hi₀_ne_i₁⟩, ?_⟩
  by_cases hu : U k k' = 1
  · by_cases hlt : i₀ < i₁
    · simp only [hu, hlt, lt_asymm hlt, and_false, ↓reduceIte]
      refine ⟨by rw [hPL_colk, max_eq_left (le_of_lt hlt)],
        by rw [colLow_mul_one_add_single_of_ne _ _ _ k' (adj_ne k hk).symm, hP_colk'],
        fun c hck hck' ↦ ?_⟩
      rw [colLow_mul_one_add_single_of_ne _ _ _ c hck]
      exact colLow_conj_of_ne_adj hck hck' (hno_k c) (hno_k' c)
    · have hi₁_lt_i₀ : i₁ < i₀ := lt_of_le_of_ne (not_lt.mp hlt) hi₀_ne_i₁.symm
      simp only [hu, hlt, hi₁_lt_i₀, and_self, ↓reduceIte]
      refine ⟨by rw [colLow_mul_one_add_single_of_ne _ _ _ k (adj_ne k hk), hPL_colk,
        max_eq_right (le_of_lt hi₁_lt_i₀)], ?_, fun c hck hck' ↦ ?_⟩
      · have hPLT_vec : ∀ r, ((P * R * P) * L * T) r k' = R r k' := fun r ↦ by
          rw [mul_one_add_single_apply_same, mul_one,
            mul_one_add_single_apply_of_ne _ _ _ _ k' _ (adj_ne k hk).symm,
            conj_col_adj_right hRkk hRk'k, hPL_colk_apply r]
          calc
            R r k + (R r k' + R r k) = R r k' + (R r k + R r k) := by ring
            _ = R r k' := by rw [zmod_two_add_self, add_zero]
        rw [colLow_apply, funext hPLT_vec, ← colLow_apply, hk1]
      · rw [colLow_mul_one_add_single_of_ne _ _ _ c hck',
          colLow_mul_one_add_single_of_ne _ _ _ c hck]
        exact colLow_conj_of_ne_adj hck hck' (hno_k c) (hno_k' c)
  · simp only [hu, false_and, ↓reduceIte]
    exact ⟨hP_colk, hP_colk', fun c hck hck' ↦ colLow_conj_of_ne_adj hck hck' (hno_k c) (hno_k' c)⟩

/-- **Positive--negative case `colLow` characterization.** When `R.colLow k = none` and
`R.colLow ⟨k.val + 1, hk⟩ = some i₁`, one has `i₁ < k`, `R'.colLow k = some i₁`,
`R'.colLow ⟨k.val + 1, hk⟩ = none`, every `l` with `R.colLow l = some k` maps to
`some ⟨k.val + 1, hk⟩`, and all other columns preserve `colLow`. -/
theorem colLow_vineyardUpdateR_pos_neg {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₁ : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hk0 : R.colLow k = none) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let R' := vineyardUpdateR R U k hk
    i₁ < k ∧ R'.colLow k = some i₁ ∧ R'.colLow k' = none ∧
    (∀ l : Fin n, R.colLow l = some k → R'.colLow l = some k') ∧
    (∀ c : Fin n, c ≠ k → c ≠ k' → R.colLow c ≠ some k → R'.colLow c = R.colLow c) := by
  dsimp only; rw [vineyardUpdateR_of_none_some hk0 hk1]
  set k' : Fin n := ⟨k.val + 1, hk⟩
  obtain ⟨hRkk, hRkk', hRk'k, hRk'k'⟩ := hRU.adj_block_eq_zero hD_strict hD_adj
  have hi₁_lt : i₁ < k := Fin.lt_def.mpr
    (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hRU.colLow_lt hD_strict hk1))
      (Fin.val_ne_of_ne fun h ↦ (colLow_eq_some_iff.mp hk1).1 (h ▸ hRkk')))
  have hno_k' : ∀ c : Fin n, R.colLow c ≠ some k' := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk1] at hnone; cases hnone
  refine ⟨hi₁_lt, ?_, ?_, fun l hl ↦ ?_, fun c hck hck' hlowk ↦ ?_⟩
  · rw [colLow_apply, funext (conj_col_adj_left hRkk' hRk'k'), ← colLow_apply, hk1]
  · rw [colLow_apply, funext (conj_col_adj_right hRkk hRk'k), ← colLow_apply, hk0]
  · exact colLow_conj_of_eq_some_left (ne_of_gt (hRU.colLow_lt hD_strict hl))
      (fun h ↦ ne_of_lt hi₁_lt (Option.some.inj
        (hk1.symm.trans (by change l = k' at h; rwa [← h])))) hl
  · exact colLow_conj_of_ne_adj hck hck' hlowk (hno_k' c)

/-- **Negative--positive case `colLow` characterization.** When `R.colLow k = some i₀` and
`R.colLow ⟨k.val + 1, hk⟩ = none`, one has `i₀ < k`, every `m` with
`R.colLow m = some ⟨k.val + 1, hk⟩` satisfies `R k m = U k ⟨k.val + 1, hk⟩` with updated `colLow`
equal to `some ⟨k.val + 1, hk⟩` if `U k ⟨k.val + 1, hk⟩ = 1` and `some k` otherwise, columns `k`
and `⟨k.val + 1, hk⟩` exchange `(some i₀, none)` vs `(none, some i₀)` according to
`U k ⟨k.val + 1, hk⟩`, and all other columns preserve `colLow`. -/
theorem colLow_vineyardUpdateR_neg_pos {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k i₀ : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U)
    (hk0 : R.colLow k = some i₀) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    let k' : Fin n := ⟨k.val + 1, hk⟩
    let R' := vineyardUpdateR R U k hk
    i₀ < k ∧
    R'.colLow k = (if U k k' = 1 then some i₀ else none) ∧
    R'.colLow k' = (if U k k' = 1 then none else some i₀) ∧
    (∀ m : Fin n, R.colLow m = some k' →
      R k m = U k k' ∧ R'.colLow m = if U k k' = 1 then some k' else some k) ∧
    (∀ c : Fin n, c ≠ k → c ≠ k' → R.colLow c ≠ some k' → R'.colLow c = R.colLow c) := by
  dsimp only; rw [vineyardUpdateR_of_some_none hk0 hk1]; dsimp only
  set k' : Fin n := ⟨k.val + 1, hk⟩
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := (Equiv.swap k k').permMatrix (ZMod 2)
  set L : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k' k 1
  set T : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single k k' 1
  have hR_strict : R.IsStrictlyUpperTriangular := hRU.isStrictlyUpperTriangular_left hD_strict
  have hU_uni : U.IsUpperUnitriangular := (isRUDecomposition_zmodTwo_iff.mp hRU).2.1
  have hi₀_lt : i₀ < k := hRU.colLow_lt hD_strict hk0
  have hRkk : R k k = 0 := hR_strict le_rfl
  have hRk'k : R k' k = 0 := hR_strict (Fin.le_def.mpr (Nat.le_succ k.val))
  have hRk'0 : ∀ r, R r k' = 0 := colLow_eq_none_iff.mp hk1
  have hP_colk_zero : ∀ r, (P * R * P) r k = 0 := fun r ↦ by
    rw [conj_col_adj_left (hRk'0 k) (hRk'0 k'), hRk'0]
  have hP_colk'_vec : ∀ r, (P * R * P) r k' = R r k := conj_col_adj_right hRkk hRk'k
  have hno_k : ∀ c : Fin n, R.colLow c ≠ some k := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk0] at hnone; cases hnone
  have hRkm_eq : ∀ m : Fin n, R.colLow m = some k' → R k m = U k k' := by
    intro m hm
    let w : Fin n → ZMod 2 := fun s ↦ (U * R) s m
    have hw_sum : ∀ r : Fin n, ∑ s : Fin n, R r s * w s = 0 := fun r ↦ by
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hRU.mul_mul_left_eq_zero hD_sq, Matrix.zero_apply]
    have hwk0 : w k = 0 := hRU.isLowReduced.eq_zero_of_sum_mul_eq_zero hw_sum (by simp [hk0])
    have hwk_exp : w k = R k m + U k k' := by
      dsimp only [w]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨(adj_ne k hk).symm, Finset.mem_univ k'⟩)]
      have hrest : ∑ s ∈ (Finset.univ.erase k).erase k', U k s * R s m = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hsk' : s ≠ k' := (Finset.mem_erase.mp hs).1
        have hsk : s ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        by_cases hlt : s < k
        · rw [hU_uni.isUpperTriangular hlt, zero_mul]
        · have hk's : k' < s := Fin.lt_def.mpr
            (Nat.lt_of_le_of_ne
              (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hsk).symm))
              (Fin.val_ne_of_ne hsk').symm)
          rw [(colLow_eq_some_iff.mp hm).2 s hk's, mul_zero]
      have hRk'm : R k' m = 1 := zmod_two_ne_zero_iff.mp (colLow_eq_some_iff.mp hm).1
      rw [hrest, add_zero, hU_uni.apply_diag k, one_mul, hRk'm, mul_one]
    exact zmod_two_eq_of_add_eq_zero (hwk_exp.symm.trans hwk0)
  refine ⟨hi₀_lt, ?_⟩
  by_cases hu : U k k' = 1
  · simp only [hu, ↓reduceIte]
    have hPL_colk : ∀ r, ((P * R * P) * L) r k = R r k := fun r ↦ by
      rw [mul_one_add_single_apply_same, mul_one, hP_colk_zero, hP_colk'_vec, zero_add]
    refine ⟨?_, ?_, fun m hm ↦ ?_, fun c hck hck' hlowk' ↦ ?_⟩
    · rw [colLow_mul_one_add_single_of_ne _ _ _ k (adj_ne k hk), colLow_apply, funext hPL_colk,
        ← colLow_apply, hk0]
    · refine colLow_eq_none_iff.mpr fun r ↦ ?_
      rw [mul_one_add_single_apply_same, mul_one,
        mul_one_add_single_apply_of_ne _ _ _ _ k' _ (adj_ne k hk).symm,
        hP_colk'_vec, hPL_colk, zmod_two_add_self]
    · have hkm' : k' < m := hRU.colLow_lt hD_strict hm
      have hm_ne_k : m ≠ k := ne_of_gt (lt_trans (adj_lt k hk) hkm')
      have hm_ne_k' : m ≠ k' := ne_of_gt hkm'
      have hRkm1 : R k m = 1 := (hRkm_eq m hm).trans hu
      refine ⟨hRkm1, ?_⟩
      rw [colLow_mul_one_add_single_of_ne _ _ _ m hm_ne_k',
        colLow_mul_one_add_single_of_ne _ _ _ m hm_ne_k]
      have hc := colLow_conj_of_eq_some_right hm_ne_k hm_ne_k' hm
      simpa only [P, hRkm1, ↓reduceIte] using hc
    · rw [colLow_mul_one_add_single_of_ne _ _ _ c hck',
        colLow_mul_one_add_single_of_ne _ _ _ c hck]
      exact colLow_conj_of_ne_adj hck hck' (hno_k c) hlowk'
  · simp only [hu, ↓reduceIte]
    refine ⟨colLow_eq_none_iff.mpr hP_colk_zero,
      by rw [colLow_apply, funext hP_colk'_vec, ← colLow_apply, hk0],
      fun m hm ↦ ?_, fun c hck hck' hlowk' ↦ colLow_conj_of_ne_adj hck hck' (hno_k c) hlowk'⟩
    have hkm' : k' < m := hRU.colLow_lt hD_strict hm
    have hm_ne_k : m ≠ k := ne_of_gt (lt_trans (adj_lt k hk) hkm')
    have hm_ne_k' : m ≠ k' := ne_of_gt hkm'
    have hRkm := hRkm_eq m hm
    refine ⟨hRkm, ?_⟩
    have hc := colLow_conj_of_eq_some_right hm_ne_k hm_ne_k' hm
    simpa only [P, hRkm, hu, ↓reduceIte] using hc

private lemma isLowReduced_of_active_set {n : ℕ}
    {R R' : Matrix (Fin n) (Fin n) (ZMod 2)} (hR : R.IsLowReduced)
    (S T : Finset (Fin n))
    (hS_inj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, ∀ r₀ : Fin n,
      R'.colLow j₁ = some r₀ → R'.colLow j₂ = some r₀ → j₁ = j₂)
    (hS_in_T : ∀ j ∈ S, ∀ r₀ : Fin n, R'.colLow j = some r₀ → r₀ ∈ T)
    (hout_eq : ∀ j : Fin n, j ∉ S → R'.colLow j = R.colLow j)
    (hout_not_T : ∀ j : Fin n, j ∉ S → ∀ r₀ : Fin n, R.colLow j = some r₀ → r₀ ∉ T) :
    R'.IsLowReduced := by
  rw [isLowReduced_iff]
  intro j₁ j₂ r₀ h₁ h₂
  by_cases hj₁ : j₁ ∈ S <;> by_cases hj₂ : j₂ ∈ S
  · exact hS_inj j₁ hj₁ j₂ hj₂ r₀ h₁ h₂
  · exact absurd (hS_in_T j₁ hj₁ r₀ h₁) (hout_not_T j₂ hj₂ r₀ ((hout_eq j₂ hj₂).symm.trans h₂))
  · exact absurd (hS_in_T j₂ hj₂ r₀ h₂) (hout_not_T j₁ hj₁ r₀ ((hout_eq j₁ hj₁).symm.trans h₁))
  · exact isLowReduced_iff.mp hR
      ((hout_eq j₁ hj₁).symm.trans h₁) ((hout_eq j₂ hj₂).symm.trans h₂)

private lemma isLowReduced_vineyardUpdateR_pos_pos {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hRU : D.IsRUDecomposition R U)
    (hk0 : R.colLow k = none) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    (vineyardUpdateR R U k hk).IsLowReduced := by
  have hR_red := hRU.isLowReduced
  have hR_inj := isLowReduced_iff.mp hR_red
  have hkk' : k ≠ ⟨k.val + 1, hk⟩ := adj_ne k hk
  obtain ⟨⟨hR'k, hR'k'⟩, hswap, hnoswap, hout⟩ :=
    colLow_vineyardUpdateR_pos_pos hD_strict hRU hk0 hk1
  set k' : Fin n := ⟨k.val + 1, hk⟩
  let S : Finset (Fin n) := Finset.univ.filter fun c ↦
    c = k ∨ c = k' ∨ R.colLow c = some k ∨ R.colLow c = some k'
  refine isLowReduced_of_active_set hR_red S {k, k'} ?_ ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ r₀ h₁ h₂
    have h1_nk : j₁ ≠ k := fun h ↦ by rw [h, hR'k] at h₁; cases h₁
    have h1_nk' : j₁ ≠ k' := fun h ↦ by rw [h, hR'k'] at h₁; cases h₁
    have h2_nk : j₂ ≠ k := fun h ↦ by rw [h, hR'k] at h₂; cases h₂
    have h2_nk' : j₂ ≠ k' := fun h ↦ by rw [h, hR'k'] at h₂; cases h₂
    have h1_low : R.colLow j₁ = some k ∨ R.colLow j₁ = some k' := by
      simpa [S, h1_nk, h1_nk'] using hj₁
    have h2_low : R.colLow j₂ = some k ∨ R.colLow j₂ = some k' := by
      simpa [S, h2_nk, h2_nk'] using hj₂
    by_cases hex : ∃ l m : Fin n, R.colLow l = some k ∧ R.colLow m = some k' ∧ R k m = 1
    · obtain ⟨l, m, hl, hm, hRkm⟩ := hex
      obtain ⟨hmin, hmax⟩ := hswap l m hl hm hRkm
      have h1m := eq_min_or_eq_max (h1_low.imp (fun h ↦ hR_inj h hl) (fun h ↦ hR_inj h hm))
      have h2m := eq_min_or_eq_max (h2_low.imp (fun h ↦ hR_inj h hl) (fun h ↦ hR_inj h hm))
      rcases h1m with hj₁m | hj₁m <;> rcases h2m with hj₂m | hj₂m
      · exact hj₁m.trans hj₂m.symm
      · rw [hj₁m, hmin] at h₁; rw [hj₂m, hmax] at h₂
        exact absurd (Option.some.inj (h₂.trans h₁.symm)) hkk'
      · rw [hj₁m, hmax] at h₁; rw [hj₂m, hmin] at h₂
        exact absurd (Option.some.inj (h₁.trans h₂.symm)) hkk'
      · exact hj₁m.trans hj₂m.symm
    · obtain ⟨hl_map, hm_map⟩ := hnoswap hex
      rcases h1_low with h1k | h1k' <;> rcases h2_low with h2k | h2k'
      · exact hR_inj h1k h2k
      · have hne1 : R k j₂ ≠ 1 := fun h ↦ hex ⟨j₁, j₂, h1k, h2k', h⟩
        have hr1 : r₀ = k' := Option.some.inj (h₁.symm.trans (hl_map j₁ h1k))
        have hm2 := hm_map j₂ h2k'
        simp only [hne1, ↓reduceIte, h₂] at hm2
        exact absurd ((Option.some.inj hm2).symm.trans hr1) hkk'
      · have hne1 : R k j₁ ≠ 1 := fun h ↦ hex ⟨j₂, j₁, h2k, h1k', h⟩
        have hr2 : r₀ = k' := Option.some.inj (h₂.symm.trans (hl_map j₂ h2k))
        have hm1 := hm_map j₁ h1k'
        simp only [hne1, ↓reduceIte, h₁] at hm1
        exact absurd ((Option.some.inj hm1).symm.trans hr2) hkk'
      · exact hR_inj h1k' h2k'
  · intro j hj r₀ hr₀
    have hjk : j ≠ k := fun h ↦ by rw [h, hR'k] at hr₀; cases hr₀
    have hjk' : j ≠ k' := fun h ↦ by rw [h, hR'k'] at hr₀; cases hr₀
    have hj_low : R.colLow j = some k ∨ R.colLow j = some k' := by
      simpa [S, hjk, hjk'] using hj
    by_cases hex : ∃ l m : Fin n, R.colLow l = some k ∧ R.colLow m = some k' ∧ R k m = 1
    · obtain ⟨l, m, hl, hm, hRkm⟩ := hex
      obtain ⟨hmin, hmax⟩ := hswap l m hl hm hRkm
      rcases eq_min_or_eq_max (hj_low.imp (fun h ↦ hR_inj h hl) (fun h ↦ hR_inj h hm)) with
        hjm | hjm <;> rw [hjm] at hr₀
      · rw [hmin] at hr₀; simp [Option.some.inj hr₀.symm]
      · rw [hmax] at hr₀; simp [Option.some.inj hr₀.symm]
    · obtain ⟨hl_map, hm_map⟩ := hnoswap hex
      rcases hj_low with hjk0 | hjk1
      · rw [hl_map j hjk0] at hr₀; simp [Option.some.inj hr₀.symm]
      · have hm1 := hm_map j hjk1; rw [hr₀] at hm1
        split_ifs at hm1 <;> simp [Option.some.inj hm1]
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    exact hout j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
  · intro j hj r₀ hr₀
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hj.2.2.1 (h ▸ hr₀), fun h ↦ hj.2.2.2 (h ▸ hr₀)⟩

private lemma isLowReduced_vineyardUpdateR_pos_neg {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k i₁ : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_sq : D * D = 0)
    (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hk0 : R.colLow k = none) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    (vineyardUpdateR R U k hk).IsLowReduced := by
  have hR_red := hRU.isLowReduced
  have hR_inj := isLowReduced_iff.mp hR_red
  obtain ⟨hi₁_lt, hR'k, hR'k', hl_map, hout⟩ :=
    colLow_vineyardUpdateR_pos_neg hD_strict hD_sq hRU hD_adj hk0 hk1
  set k' : Fin n := ⟨k.val + 1, hk⟩
  have hi₁_nk' : i₁ ≠ k' := ne_of_lt (lt_trans hi₁_lt (adj_lt k hk))
  have hno_k' : ∀ c : Fin n, R.colLow c ≠ some k' := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk1] at hnone; cases hnone
  let S : Finset (Fin n) := Finset.univ.filter fun c ↦ c = k ∨ c = k' ∨ R.colLow c = some k
  refine isLowReduced_of_active_set hR_red S {i₁, k, k'} ?_ ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ r₀ h₁ h₂
    have hj₁_nk' : j₁ ≠ k' := fun h ↦ by rw [h, hR'k'] at h₁; cases h₁
    have hj₂_nk' : j₂ ≠ k' := fun h ↦ by rw [h, hR'k'] at h₂; cases h₂
    have c1 : j₁ = k ∨ R.colLow j₁ = some k := by simpa [S, hj₁_nk'] using hj₁
    have c2 : j₂ = k ∨ R.colLow j₂ = some k := by simpa [S, hj₂_nk'] using hj₂
    rcases c1 with rfl | h1k <;> rcases c2 with rfl | h2k
    · rfl
    · rw [hR'k] at h₁; rw [hl_map j₂ h2k] at h₂
      exact absurd (Option.some.inj (h₁.trans h₂.symm)) hi₁_nk'
    · rw [hl_map j₁ h1k] at h₁; rw [hR'k] at h₂
      exact absurd (Option.some.inj (h₂.trans h₁.symm)) hi₁_nk'
    · exact hR_inj h1k h2k
  · intro j hj r₀ hr₀
    have hj_nk' : j ≠ k' := fun h ↦ by rw [h, hR'k'] at hr₀; cases hr₀
    have cj : j = k ∨ R.colLow j = some k := by simpa [S, hj_nk'] using hj
    rcases cj with rfl | hjk
    · rw [hR'k] at hr₀; simp [Option.some.inj hr₀.symm]
    · rw [hl_map j hjk] at hr₀; simp [Option.some.inj hr₀.symm]
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    exact hout j hj.1 hj.2.1 hj.2.2
  · intro j hj r₀ hr₀
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hj.2.1 (hR_inj (h ▸ hr₀) hk1), fun h ↦ hj.2.2 (h ▸ hr₀),
      fun h ↦ hno_k' j (h ▸ hr₀)⟩

private lemma isLowReduced_vineyardUpdateR_neg_pos {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k i₀ : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_sq : D * D = 0)
    (hRU : D.IsRUDecomposition R U)
    (hk0 : R.colLow k = some i₀) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = none) :
    (vineyardUpdateR R U k hk).IsLowReduced := by
  have hR_red := hRU.isLowReduced
  have hR_inj := isLowReduced_iff.mp hR_red
  obtain ⟨hi₀_lt, hR'k, hR'k', hm_map, hout⟩ :=
    colLow_vineyardUpdateR_neg_pos hD_strict hD_sq hRU hk0 hk1
  set k' : Fin n := ⟨k.val + 1, hk⟩
  have hi₀_nk : i₀ ≠ k := ne_of_lt hi₀_lt
  have hi₀_nk' : i₀ ≠ k' := ne_of_lt (lt_trans hi₀_lt (adj_lt k hk))
  have hno_k : ∀ c : Fin n, R.colLow c ≠ some k := fun c hc ↦ by
    have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hc; rw [hk0] at hnone; cases hnone
  let S : Finset (Fin n) := Finset.univ.filter fun c ↦ c = k ∨ c = k' ∨ R.colLow c = some k'
  refine isLowReduced_of_active_set hR_red S {i₀, k, k'} ?_ ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ r₀ h₁ h₂
    let c₀ : Fin n := if U k k' = 1 then k else k'
    have active_case : ∀ j ∈ S, ∀ r₁ : Fin n,
        (vineyardUpdateR R U k hk).colLow j = some r₁ →
        (j = c₀ ∧ r₁ = i₀) ∨ (R.colLow j = some k' ∧ (r₁ = k ∨ r₁ = k')) := by
      intro j hj r₁ hj_eq
      by_cases hjk : j = k
      · subst j; rw [hR'k] at hj_eq
        by_cases hu : U k k' = 1
        · simp only [hu, ↓reduceIte] at hj_eq
          exact Or.inl ⟨by simp [c₀, hu], (Option.some.inj hj_eq).symm⟩
        · simp only [hu, ↓reduceIte] at hj_eq; cases hj_eq
      · by_cases hjk' : j = k'
        · subst j; rw [hR'k'] at hj_eq
          by_cases hu : U k k' = 1
          · simp only [hu, ↓reduceIte] at hj_eq; cases hj_eq
          · simp only [hu, ↓reduceIte] at hj_eq
            exact Or.inl ⟨by simp [c₀, hu], (Option.some.inj hj_eq).symm⟩
        · have hj_low : R.colLow j = some k' := by simpa [S, hjk, hjk'] using hj
          have hmj := (hm_map j hj_low).2; rw [hj_eq] at hmj
          split_ifs at hmj
          · exact Or.inr ⟨hj_low, Or.inr (Option.some.inj hmj)⟩
          · exact Or.inr ⟨hj_low, Or.inl (Option.some.inj hmj)⟩
    rcases active_case j₁ hj₁ r₀ h₁ with ⟨hc1, hr1⟩ | ⟨h1k', hr1⟩ <;>
      rcases active_case j₂ hj₂ r₀ h₂ with ⟨hc2, hr2⟩ | ⟨h2k', hr2⟩
    · exact hc1.trans hc2.symm
    · exact hr2.elim (fun h ↦ absurd (hr1.symm.trans h) hi₀_nk)
        (fun h ↦ absurd (hr1.symm.trans h) hi₀_nk')
    · exact hr1.elim (fun h ↦ absurd (hr2.symm.trans h) hi₀_nk)
        (fun h ↦ absurd (hr2.symm.trans h) hi₀_nk')
    · exact hR_inj h1k' h2k'
  · intro j hj r₀ hr₀
    by_cases hjk : j = k
    · subst j; rw [hR'k] at hr₀
      by_cases hu : U k k' = 1
      · simp only [hu, ↓reduceIte] at hr₀; simp [Option.some.inj hr₀.symm]
      · simp only [hu, ↓reduceIte] at hr₀; cases hr₀
    · by_cases hjk' : j = k'
      · subst j; rw [hR'k'] at hr₀
        by_cases hu : U k k' = 1
        · simp only [hu, ↓reduceIte] at hr₀; cases hr₀
        · simp only [hu, ↓reduceIte] at hr₀; simp [Option.some.inj hr₀.symm]
      · have hj_low : R.colLow j = some k' := by simpa [S, hjk, hjk'] using hj
        have hmj := (hm_map j hj_low).2; rw [hr₀] at hmj
        split_ifs at hmj <;> simp [Option.some.inj hmj]
  · intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    exact hout j hj.1 hj.2.1 hj.2.2
  · intro j hj r₀ hr₀
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hj.1 (hR_inj (h ▸ hr₀) hk0), fun h ↦ hno_k j (h ▸ hr₀),
      fun h ↦ hj.2.2 (h ▸ hr₀)⟩

private lemma isLowReduced_vineyardUpdateR_neg_neg {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k i₀ i₁ : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_sq : D * D = 0)
    (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hk0 : R.colLow k = some i₀) (hk1 : R.colLow ⟨k.val + 1, hk⟩ = some i₁) :
    (vineyardUpdateR R U k hk).IsLowReduced := by
  have hR_red := hRU.isLowReduced
  have hR_inj := isLowReduced_iff.mp hR_red
  obtain ⟨⟨_, _, hi₀_ne_i₁⟩, hR'k, hR'k', hout⟩ :=
    colLow_vineyardUpdateR_neg_neg hD_strict hD_sq hRU hD_adj hk0 hk1
  set k' : Fin n := ⟨k.val + 1, hk⟩
  refine isLowReduced_of_active_set hR_red {k, k'} {i₀, i₁} ?_ ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ r₀ h₁ h₂
    rcases Finset.mem_insert.mp hj₁ with rfl | hj₁' <;>
      rcases Finset.mem_insert.mp hj₂ with rfl | hj₂'
    · rfl
    · rw [Finset.mem_singleton.mp hj₂'] at h₂ ⊢
      rw [hR'k] at h₁; rw [hR'k'] at h₂; split_ifs at h₁ h₂
      · exact absurd (Option.some.inj (h₁.trans h₂.symm)) hi₀_ne_i₁
      · exact absurd (Option.some.inj (h₁.trans h₂.symm)) hi₀_ne_i₁.symm
    · rw [Finset.mem_singleton.mp hj₁'] at h₁ ⊢
      rw [hR'k'] at h₁; rw [hR'k] at h₂; split_ifs at h₁ h₂
      · exact absurd (Option.some.inj (h₁.trans h₂.symm)) hi₀_ne_i₁.symm
      · exact absurd (Option.some.inj (h₁.trans h₂.symm)) hi₀_ne_i₁
    · exact (Finset.mem_singleton.mp hj₁').trans (Finset.mem_singleton.mp hj₂').symm
  · intro j hj r₀ hr₀
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [hR'k] at hr₀; split_ifs at hr₀ <;> simp [Option.some.inj hr₀.symm]
    · rw [Finset.mem_singleton.mp hj', hR'k'] at hr₀
      split_ifs at hr₀ <;> simp [Option.some.inj hr₀.symm]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hout j hj.1 hj.2
  · intro j hj r₀ hr₀
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    exact ⟨fun h ↦ hj.1 (hR_inj (h ▸ hr₀) hk0), fun h ↦ hj.2 (hR_inj (h ▸ hr₀) hk1)⟩

/-- Under the adjacent-transposition hypotheses (`D` strictly upper-triangular, `D * D = 0`,
`D.IsRUDecomposition R U`, and `D k ⟨k.val + 1, hk⟩ = 0`), `vineyardUpdateR R U k hk` is
column-reduced. -/
theorem isLowReduced_vineyardUpdateR {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    (vineyardUpdateR R U k hk).IsLowReduced := by
  cases hk0 : R.colLow k with
  | none =>
    cases hk1 : R.colLow ⟨k.val + 1, hk⟩ with
    | none => exact isLowReduced_vineyardUpdateR_pos_pos hD_strict hRU hk0 hk1
    | some _ => exact isLowReduced_vineyardUpdateR_pos_neg hD_strict hD_sq hRU hD_adj hk0 hk1
  | some _ =>
    cases hk1 : R.colLow ⟨k.val + 1, hk⟩ with
    | none => exact isLowReduced_vineyardUpdateR_neg_pos hD_strict hD_sq hRU hk0 hk1
    | some _ => exact isLowReduced_vineyardUpdateR_neg_neg hD_strict hD_sq hRU hD_adj hk0 hk1

/-- **Cohen-Steiner--Edelsbrunner--Morozov Vineyard Transposition Update Theorem.** Given an
`n × n` strictly upper-triangular square-zero matrix `D` over `ZMod 2` with an $RU$ decomposition
`D.IsRUDecomposition R U` and a vanishing adjacent entry `D k ⟨k.val + 1, hk⟩ = 0`, the pair
`(vineyardUpdateR R U k hk, vineyardUpdateU R U k hk)` is an $RU$ decomposition of the conjugated
differential matrix `P * D * P` with unit upper-triangular right factor. -/
theorem isRUDecomposition_vineyardUpdate {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    (vineyardUpdateU R U k hk).IsUpperUnitriangular ∧
      ((Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2) * D *
        (Equiv.swap k ⟨k.val + 1, hk⟩).permMatrix (ZMod 2)).IsRUDecomposition
        (vineyardUpdateR R U k hk) (vineyardUpdateU R U k hk) := by
  have hU'_uni : (vineyardUpdateU R U k hk).IsUpperUnitriangular :=
    (isRUDecomposition_zmodTwo_iff.mp hRU).2.1.vineyardUpdateU R k hk
  refine ⟨hU'_uni, isRUDecomposition_zmodTwo_iff.mpr
    ⟨isLowReduced_vineyardUpdateR hD_strict hD_sq hRU hD_adj, hU'_uni, ?_⟩⟩
  rw [vineyardUpdateR_mul_vineyardUpdateU, ← hRU.eq_mul]

end VineyardMain

/-! ### Bounded change of `(birth, death)` pairs and concrete low-dimensional witnesses -/

section BoundedChangeAndExamples

/-- **Bounded-change column corollary.** Outside `{k, ⟨k.val + 1, hk⟩}` and the columns whose
`R.colLow` lies in `{some k, some ⟨k.val + 1, hk⟩}`, `vineyardUpdateR R U k hk` leaves `colLow`
unchanged. -/
theorem colLow_vineyardUpdateR_of_ne {n : ℕ} {D R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    {k c : Fin n} {hk : k.val + 1 < n} (hD_strict : D.IsStrictlyUpperTriangular)
    (hD_sq : D * D = 0) (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hck : c ≠ k) (hck' : c ≠ ⟨k.val + 1, hk⟩) (hlowk : R.colLow c ≠ some k)
    (hlowk' : R.colLow c ≠ some ⟨k.val + 1, hk⟩) :
    (vineyardUpdateR R U k hk).colLow c = R.colLow c := by
  cases hk0 : R.colLow k with
  | none =>
    cases hk1 : R.colLow ⟨k.val + 1, hk⟩ with
    | none =>
      exact (colLow_vineyardUpdateR_pos_pos hD_strict hRU hk0 hk1).2.2.2 c hck hck' hlowk hlowk'
    | some _ =>
      exact (colLow_vineyardUpdateR_pos_neg hD_strict hD_sq hRU hD_adj hk0 hk1).2.2.2.2 c hck
        hck' hlowk
  | some _ =>
    cases hk1 : R.colLow ⟨k.val + 1, hk⟩ with
    | none =>
      exact (colLow_vineyardUpdateR_neg_pos hD_strict hD_sq hRU hk0 hk1).2.2.2.2 c hck hck' hlowk'
    | some _ =>
      exact (colLow_vineyardUpdateR_neg_neg hD_strict hD_sq hRU hD_adj hk0 hk1).2.2.2 c hck hck'

/-- **Preservation of disjoint `(birth, death)` pairs.** For all indices `i, j` outside
`{k, ⟨k.val + 1, hk⟩}`, `(vineyardUpdateR R U k hk).colLow j = some i` holds if and only if
`R.colLow j = some i`. -/
theorem colLow_vineyardUpdateR_eq_some_iff_of_ne {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k i j : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_sq : D * D = 0)
    (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0)
    (hik : i ≠ k) (hik' : i ≠ ⟨k.val + 1, hk⟩) (hjk : j ≠ k) (hjk' : j ≠ ⟨k.val + 1, hk⟩) :
    (vineyardUpdateR R U k hk).colLow j = some i ↔ R.colLow j = some i := by
  have hR_inj := isLowReduced_iff.mp hRU.isLowReduced
  set k' : Fin n := ⟨k.val + 1, hk⟩
  by_cases hlow : R.colLow j = some k ∨ R.colLow j = some k'
  · have hrhs : R.colLow j ≠ some i :=
      hlow.elim (fun hj h ↦ hik (Option.some.inj (hj.symm.trans h)).symm)
        (fun hj h ↦ hik' (Option.some.inj (hj.symm.trans h)).symm)
    have hlhs : (vineyardUpdateR R U k hk).colLow j ≠ some i := by
      cases hk0 : R.colLow k with
      | none =>
        cases hk1 : R.colLow k' with
        | none =>
          obtain ⟨-, hswap, hnoswap, -⟩ := colLow_vineyardUpdateR_pos_pos hD_strict hRU hk0 hk1
          by_cases hex : ∃ l m : Fin n, R.colLow l = some k ∧ R.colLow m = some k' ∧ R k m = 1
          · obtain ⟨l, m, hl, hm, hRkm⟩ := hex
            obtain ⟨hmin_low, hmax_low⟩ := hswap l m hl hm hRkm
            rcases eq_min_or_eq_max (hlow.imp (fun hj ↦ hR_inj hj hl) (fun hj ↦ hR_inj hj hm)) with
              hj | hj <;> rw [hj]
            · rw [hmin_low]; exact fun h ↦ hik' (Option.some.inj h).symm
            · rw [hmax_low]; exact fun h ↦ hik (Option.some.inj h).symm
          · obtain ⟨hl_map, hm_map⟩ := hnoswap hex
            rcases hlow with hj | hj
            · rw [hl_map j hj]; exact fun h ↦ hik' (Option.some.inj h).symm
            · rw [hm_map j hj]; split_ifs
              · exact fun h ↦ hik' (Option.some.inj h).symm
              · exact fun h ↦ hik (Option.some.inj h).symm
        | some _ =>
          obtain ⟨-, -, -, hl_map, -⟩ :=
            colLow_vineyardUpdateR_pos_neg hD_strict hD_sq hRU hD_adj hk0 hk1
          rcases hlow with hj | hj
          · rw [hl_map j hj]; exact fun h ↦ hik' (Option.some.inj h).symm
          · have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hj
            rw [hk1] at hnone; cases hnone
      | some _ =>
        cases hk1 : R.colLow k' with
        | none =>
          obtain ⟨-, -, -, hm_map, -⟩ :=
            colLow_vineyardUpdateR_neg_pos hD_strict hD_sq hRU hk0 hk1
          rcases hlow with hj | hj
          · have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hj
            rw [hk0] at hnone; cases hnone
          · rw [(hm_map j hj).2]; split_ifs
            · exact fun h ↦ hik' (Option.some.inj h).symm
            · exact fun h ↦ hik (Option.some.inj h).symm
        | some _ =>
          rcases hlow with hj | hj
          · have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hj
            rw [hk0] at hnone; cases hnone
          · have hnone := hRU.colLow_eq_none_of_colLow_eq_some hD_sq hj
            rw [hk1] at hnone; cases hnone
    exact ⟨fun h ↦ absurd h hlhs, fun h ↦ absurd h hrhs⟩
  · push Not at hlow
    rw [colLow_vineyardUpdateR_of_ne hD_strict hD_sq hRU hD_adj hjk hjk' hlow.1 hlow.2]

/-- In any $RU$ decomposition of a square-zero matrix `A` over a field `F`, at most two
`(birth, death)` pairs `(i, j)` with `R.colLow j = some i` touch any two-element index set
`{x, y}`. -/
theorem IsRUDecomposition.card_adj_pairs_le_two {n : ℕ} {F : Type*} [Field F]
    {A R U : Matrix (Fin n) (Fin n) F} (hRU : A.IsRUDecomposition R U) (hAsq : A * A = 0)
    (x y : Fin n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      R.colLow p.2 = some p.1 ∧ (p.1 = x ∨ p.1 = y ∨ p.2 = x ∨ p.2 = y)).card ≤ 2 := by
  have hR_inj := isLowReduced_iff.mp hRU.isLowReduced
  have hsingle : ∀ z : Fin n,
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        R.colLow p.2 = some p.1 ∧ (p.1 = z ∨ p.2 = z)).card ≤ 1 := by
    intro z; rw [Finset.card_le_one]; intro p hp q hq
    obtain ⟨-, hp_low, hp_mem⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hq_low, hq_mem⟩ := Finset.mem_filter.mp hq
    cases hz : R.colLow z with
    | none =>
      have hp1 : p.1 = z := hp_mem.resolve_right fun h2 ↦ by rw [h2, hz] at hp_low; cases hp_low
      have hq1 : q.1 = z := hq_mem.resolve_right fun h2 ↦ by rw [h2, hz] at hq_low; cases hq_low
      exact Prod.ext (hp1.trans hq1.symm) (hR_inj (hp1 ▸ hp_low) (hq1 ▸ hq_low))
    | some _ =>
      have hno : ∀ c : Fin n, R.colLow c ≠ some z := fun c hc ↦ by
        have hnone := hRU.colLow_eq_none_of_colLow_eq_some hAsq hc; rw [hz] at hnone; cases hnone
      have hp2 : p.2 = z := hp_mem.resolve_left fun h1 ↦ hno p.2 (h1 ▸ hp_low)
      have hq2 : q.2 = z := hq_mem.resolve_left fun h1 ↦ hno q.2 (h1 ▸ hq_low)
      rw [hp2] at hp_low; rw [hq2] at hq_low
      exact Prod.ext (Option.some.inj (hp_low.symm.trans hq_low)) (hp2.trans hq2.symm)
  let Sx := Finset.univ.filter fun p : Fin n × Fin n ↦
    R.colLow p.2 = some p.1 ∧ (p.1 = x ∨ p.2 = x)
  let Sy := Finset.univ.filter fun p : Fin n × Fin n ↦
    R.colLow p.2 = some p.1 ∧ (p.1 = y ∨ p.2 = y)
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦
      R.colLow p.2 = some p.1 ∧ (p.1 = x ∨ p.1 = y ∨ p.2 = x ∨ p.2 = y)) ⊆ Sx ∪ Sy := by
    intro p hp
    obtain ⟨-, hlow, hmem⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_union]
    rcases hmem with h | h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlow, Or.inl h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlow, Or.inl h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlow, Or.inr h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlow, Or.inr h⟩)
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Finset.card_union_le Sx Sy) (Nat.add_le_add (hsingle x) (hsingle y)))

/-- At most two `(birth, death)` pairs in `vineyardUpdateR R U k hk` touch
`{k, ⟨k.val + 1, hk⟩}`. -/
theorem card_adj_pairs_vineyardUpdateR_le_two {n : ℕ}
    {D R U : Matrix (Fin n) (Fin n) (ZMod 2)} {k : Fin n} {hk : k.val + 1 < n}
    (hD_strict : D.IsStrictlyUpperTriangular) (hD_sq : D * D = 0)
    (hRU : D.IsRUDecomposition R U) (hD_adj : D k ⟨k.val + 1, hk⟩ = 0) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      (vineyardUpdateR R U k hk).colLow p.2 = some p.1 ∧
        (p.1 = k ∨ p.1 = ⟨k.val + 1, hk⟩ ∨ p.2 = k ∨ p.2 = ⟨k.val + 1, hk⟩)).card ≤ 2 :=
  (isRUDecomposition_vineyardUpdate hD_strict hD_sq hRU hD_adj).2.card_adj_pairs_le_two
    (conj_permMatrix_swap_mul_self_eq_zero hD_sq k ⟨k.val + 1, hk⟩) k ⟨k.val + 1, hk⟩

private lemma isLowReduced_of_injOn_colLow {n : ℕ} {R : Matrix (Fin n) (Fin n) (ZMod 2)}
    (f : Fin n → Option (Fin n)) (hf : ∀ j, R.colLow j = f j)
    (hinj : ∀ j₁ j₂ i, f j₁ = some i → f j₂ = some i → j₁ = j₂) :
    R.IsLowReduced :=
  isLowReduced_iff.mpr fun j₁ j₂ i h₁ h₂ ↦ hinj j₁ j₂ i (hf j₁ ▸ h₁) (hf j₂ ▸ h₂)

/-- **Concrete `Fin 3` positive--positive vineyard update witness.** On `Fin 3` over `ZMod 2`,
`D = single 0 2 1 + single 1 2 1` is strictly upper-triangular and square-zero with `D 0 1 = 0`,
and `vineyardUpdateR D 1 0 _` preserves `colLow 2 = some 1`. -/
theorem exists_vineyardUpdate_fin_three :
    ∃ (D : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hk : (0 : Fin 3).val + 1 < 3),
      D.IsStrictlyUpperTriangular ∧ D * D = 0 ∧ D 0 ⟨0 + 1, hk⟩ = 0 ∧
      D.IsRUDecomposition D 1 ∧
      (vineyardUpdateR D 1 0 hk).colLow 0 = none ∧
      (vineyardUpdateR D 1 0 hk).colLow 1 = none ∧
      (vineyardUpdateR D 1 0 hk).colLow 2 = some 1 := by
  let D : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.single 0 2 1 + Matrix.single 1 2 1
  have hk : (0 : Fin 3).val + 1 < 3 := by decide
  have hD_strict : D.IsStrictlyUpperTriangular := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D]
  have hD_sq : D * D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hD_adj : D 0 ⟨0 + 1, hk⟩ = 0 := by simp [D]
  have hlow0 : D.colLow 0 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [D]
  have hlow1 : D.colLow 1 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [D]
  have hlow2 : D.colLow 2 = some 1 :=
    colLow_eq_some_iff.mpr ⟨by simp [D], fun r hr ↦ by fin_cases r <;> simp_all [D]⟩
  have hD_red : D.IsLowReduced :=
    isLowReduced_of_injOn_colLow ![none, none, some 1]
      (fun j ↦ by fin_cases j <;> simp [hlow0, hlow1, hlow2]) (by decide)
  have hRU : D.IsRUDecomposition D 1 :=
    isRUDecomposition_zmodTwo_iff.mpr ⟨hD_red, isUpperUnitriangular_one, (Matrix.mul_one D).symm⟩
  obtain ⟨⟨hR'0, hR'1⟩, -, hnoswap, -⟩ := colLow_vineyardUpdateR_pos_pos hD_strict hRU hlow0 hlow1
  have hno : ¬ ∃ l m : Fin 3, D.colLow l = some 0 ∧ D.colLow m = some 1 ∧ D 0 m = 1 := by
    rintro ⟨l, -, hl, -, -⟩; fin_cases l <;> simp [hlow0, hlow1, hlow2] at hl
  have hR'2 : (vineyardUpdateR D 1 0 hk).colLow 2 = some 1 := by
    have hm := (hnoswap hno).2 2 hlow2
    have hD02 : D 0 2 = 1 := by simp [D]
    simpa [hD02] using hm
  exact ⟨D, hk, hD_strict, hD_sq, hD_adj, hRU, hR'0, hR'1, hR'2⟩

/-- **Concrete `Fin 4` positive--positive swap witness.** On `Fin 4` over `ZMod 2`, there exists a
strictly upper-triangular square-zero matrix `D` (`D 0 1 = 0`) whose conjugated reduced factor
`P * D * P` has colliding pivots (`colLow 2 = colLow 3 = some 1`) and is not column-reduced, while
`(vineyardUpdateR D 1 0 _, vineyardUpdateU D 1 0 _)` applies the elementary column/row addition
`1 + single 2 3 1` to restore column-reducedness with swapped death partners. -/
theorem exists_vineyardUpdate_pos_pos_swap_fin_four :
    ∃ (D : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hk : (0 : Fin 4).val + 1 < 4),
      let P := (Equiv.swap (0 : Fin 4) ⟨0 + 1, hk⟩).permMatrix (ZMod 2)
      D.IsStrictlyUpperTriangular ∧ D * D = 0 ∧ D 0 ⟨0 + 1, hk⟩ = 0 ∧
      D.IsRUDecomposition D 1 ∧
      ¬ (P * D * P).IsLowReduced ∧
      vineyardUpdateU D 1 0 hk = 1 + Matrix.single 2 3 1 ∧
      (vineyardUpdateR D 1 0 hk).colLow 2 = some 1 ∧
      (vineyardUpdateR D 1 0 hk).colLow 3 = some 0 := by
  let D : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.single 0 2 1 + Matrix.single 0 3 1 + Matrix.single 1 2 1
  have hk : (0 : Fin 4).val + 1 < 4 := by decide
  let P := (Equiv.swap (0 : Fin 4) ⟨0 + 1, hk⟩).permMatrix (ZMod 2)
  have hD_strict : D.IsStrictlyUpperTriangular := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D]
  have hD_sq : D * D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_four]
  have hD_adj : D 0 ⟨0 + 1, hk⟩ = 0 := by simp [D]
  have hlow0 : D.colLow 0 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [D]
  have hlow1 : D.colLow 1 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [D]
  have hlow2 : D.colLow 2 = some 1 :=
    colLow_eq_some_iff.mpr ⟨by simp [D], fun r hr ↦ by fin_cases r <;> simp_all [D]⟩
  have hlow3 : D.colLow 3 = some 0 :=
    colLow_eq_some_iff.mpr ⟨by simp [D], fun r hr ↦ by fin_cases r <;> simp_all [D]⟩
  have hD_red : D.IsLowReduced :=
    isLowReduced_of_injOn_colLow ![none, none, some 1, some 0]
      (fun j ↦ by fin_cases j <;> simp [hlow0, hlow1, hlow2, hlow3]) (by decide)
  have hRU : D.IsRUDecomposition D 1 :=
    isRUDecomposition_zmodTwo_iff.mpr ⟨hD_red, isUpperUnitriangular_one, (Matrix.mul_one D).symm⟩
  have hD02 : D 0 2 = 1 := by simp [D]
  have hP_not_red : ¬ (P * D * P).IsLowReduced := fun hred ↦ by
    have h2 : (P * D * P).colLow 2 = some 1 := by
      simpa [P, hD02] using colLow_conj_of_eq_some_right (k := 0) (hk := hk)
        (by decide) (Fin.ne_of_val_ne (by simp)) hlow2
    have h3 : (P * D * P).colLow 3 = some 1 :=
      colLow_conj_of_eq_some_left (k := 0) (hk := hk) (by decide)
        (Fin.ne_of_val_ne (by simp)) hlow3
    exact absurd (isLowReduced_iff.mp hred h2 h3) (by decide)
  have hp0 : D.pivotCol 0 = some 3 := hD_red.pivotCol_eq_some_iff.mpr hlow3
  have hp1 : D.pivotCol 1 = some 2 := hD_red.pivotCol_eq_some_iff.mpr hlow2
  have hU'_eq : vineyardUpdateU D 1 0 hk = 1 + Matrix.single 2 3 1 := by
    rw [vineyardUpdateU_def]; dsimp only
    have hk'1 : (⟨(0 : Fin 4).val + 1, hk⟩ : Fin 4) = 1 := rfl
    simp only [hk'1, hlow0, hlow1, hp0, hp1, Matrix.mul_one, permMatrix_swap_mul_self]
    simp only [hD02]
    have hcond : (1 : Fin 4) < 3 ∧ (1 : Fin 4) < 2 := by decide
    simp [hcond]
  obtain ⟨-, hswap, -, -⟩ := colLow_vineyardUpdateR_pos_pos hD_strict hRU hlow0 hlow1
  obtain ⟨hmin_low, hmax_low⟩ := hswap 3 2 hlow3 hlow2 hD02
  exact ⟨D, hk, hD_strict, hD_sq, hD_adj, hRU, hP_not_red, hU'_eq, hmin_low, hmax_low⟩

/-- **Concrete `Fin 4` negative--negative two-step swap witness.** On `Fin 4` over `ZMod 2` at
`k = 2`, `R = single 1 2 1 + single 0 3 1` and `U = 1 + single 2 3 1` form an $RU$ decomposition
of a strictly upper-triangular square-zero matrix `D` with `D 2 3 = 0`, `U 2 3 = 1`, and
`R.colLow 3 = some 0 < some 1 = R.colLow 2`, exercising the two-step `(P * R * P) * L * T` branch
and swapping birth partners to `colLow 2 = some 1` and `colLow 3 = some 0`. -/
theorem exists_vineyardUpdate_neg_neg_swap_fin_four :
    ∃ (D R U : Matrix (Fin 4) (Fin 4) (ZMod 2)) (hk : (2 : Fin 4).val + 1 < 4),
      D.IsStrictlyUpperTriangular ∧ D * D = 0 ∧ D 2 ⟨2 + 1, hk⟩ = 0 ∧
      D.IsRUDecomposition R U ∧ U 2 ⟨2 + 1, hk⟩ = 1 ∧
      R.colLow 2 = some 1 ∧ R.colLow 3 = some 0 ∧
      (vineyardUpdateR R U 2 hk).colLow 2 = some 1 ∧
      (vineyardUpdateR R U 2 hk).colLow 3 = some 0 := by
  let R : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.single 1 2 1 + Matrix.single 0 3 1
  let U : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1 + Matrix.single 2 3 1
  let D : Matrix (Fin 4) (Fin 4) (ZMod 2) := R * U
  have hk : (2 : Fin 4).val + 1 < 4 := by decide
  have hD_strict : D.IsStrictlyUpperTriangular := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D, R, U, Matrix.mul_apply, Fin.sum_univ_four]
  have hD_sq : D * D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, R, U, Matrix.mul_apply, Fin.sum_univ_four]
  have hD_adj : D 2 ⟨2 + 1, hk⟩ = 0 := by simp [D, R, U, Matrix.mul_apply]
  have hlow0 : R.colLow 0 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [R]
  have hlow1 : R.colLow 1 = none := colLow_eq_none_iff.mpr fun r ↦ by fin_cases r <;> simp [R]
  have hlow2 : R.colLow 2 = some 1 :=
    colLow_eq_some_iff.mpr ⟨by simp [R], fun r hr ↦ by fin_cases r <;> simp_all [R]⟩
  have hlow3 : R.colLow 3 = some 0 :=
    colLow_eq_some_iff.mpr ⟨by simp [R], fun r hr ↦ by fin_cases r <;> simp_all [R]⟩
  have hR_red : R.IsLowReduced :=
    isLowReduced_of_injOn_colLow ![none, none, some 1, some 0]
      (fun j ↦ by fin_cases j <;> simp [hlow0, hlow1, hlow2, hlow3]) (by decide)
  have hU_uni : U.IsUpperUnitriangular :=
    isUpperUnitriangular_one_add_single (by decide : (2 : Fin 4) < 3) 1
  have hRU : D.IsRUDecomposition R U := isRUDecomposition_zmodTwo_iff.mpr ⟨hR_red, hU_uni, rfl⟩
  have hU23 : U 2 ⟨2 + 1, hk⟩ = 1 := by simp [U]
  obtain ⟨-, hR'2, hR'3, -⟩ :=
    colLow_vineyardUpdateR_neg_neg hD_strict hD_sq hRU hD_adj hlow2 hlow3
  have h01 : (0 : Fin 4) < 1 := by decide
  have hU23' : U 2 ⟨(2 : Fin 4).val + 1, hk⟩ = 1 := hU23
  simp only [hU23', h01, and_self, ↓reduceIte] at hR'2 hR'3
  exact ⟨D, R, U, hk, hD_strict, hD_sq, hD_adj, hRU, hU23, hlow2, hlow3, hR'2, hR'3⟩

end BoundedChangeAndExamples

end Matrix

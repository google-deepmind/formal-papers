/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.ZeroCornerObstruction

/-!
# Bordered Block-Diagonal Determinants and $S_8$ Shrinking

This module provides determinant formulas and gluing/shrinking lemmas for zero-corner bordered
block-diagonal matrices used in Step 3a of Gerards's (1989) proof of Tutte's excluded-minor
characterization of regular matrices.

## Main results

- `Matrix.s8Block` and `Matrix.fanoBlock_minor_S8`: the `4 × 4` binary matrix $S_8$ contains
  `fanoBlock` as a binary matrix minor.
- `Matrix.det_update_zero_corner`, `Matrix.det_zero_corner_balanced`, and
  `Matrix.det_zero_corner_imbalanced_mem_signRange`: determinant formulas for bordered
  block-diagonal matrices with zero `(0, 0)` corner.
- `Matrix.lift_bipReach_of_closed`, `Matrix.exists_sign_scaling_eq_off_corner`, and
  `Matrix.shrink_third_component_to_fano`: component lifting, gluing, and inductive shrinking to
  `s8Block` (hence `fanoBlock`).
-/

open Matrix Function

@[expose] public section

namespace Matrix

/-! ### 1. The `s8Block` Matrix and Its `fanoBlock` Minor -/

section S8Minor

/-- The `4 × 4` binary matrix $S_8$ arising from three disconnected zero-corner components. -/
def s8Block : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![0, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]

/-- `fanoBlock` is a binary matrix minor of `s8Block` via a single pivot on `(1, 0)`. -/
lemma fanoBlock_minor_S8 : IsBinaryMatrixMinor fanoBlock s8Block := by
  have h10 : s8Block 1 0 = 1 := by decide
  have hsub : (s8Block.binPivot 1 0).submatrix ![0, 2, 3] ![0, 2, 3, 1] = fanoBlock := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hf : Injective (![0, 2, 3] : Fin 3 → Fin 4) := by decide
  have hg : Injective (![0, 2, 3, 1] : Fin 4 → Fin 4) := by decide
  rw [← hsub]
  exact .trans (.submatrix _ _ _ hf hg) (.equiv (.pivot s8Block 1 0 h10))

end S8Minor

/-! ### 2. Bordered Block-Diagonal Determinant Formulas -/

section BorderedBlockDet

/-- Modifying only the `(0, 0)` entry of a `(k + 1) × (k + 1)` matrix with `M 0 0 = 0` to `δ`
adds `δ * det(M[1.., 1..])` to the determinant. -/
lemma det_update_zero_corner {k : ℕ}
    {M M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} {δ : ℤ}
    (h00 : M 0 0 = 0) (h00' : M' 0 0 = δ)
    (heq : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → M' i j = M i j) :
    M'.det = δ * (M.submatrix Fin.succ Fin.succ).det + M.det := by
  have hM' : M' = M.updateRow 0 (Pi.single 0 δ + M 0) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [h00, h00']
      | succ j' => simp [heq 0 j'.succ (Or.inr (Fin.succ_ne_zero j'))]
    | succ i' =>
      simp [Fin.succ_ne_zero i', heq i'.succ j (Or.inl (Fin.succ_ne_zero i'))]
  rw [hM', det_updateRow_add, updateRow_eq_self]
  congr 1
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin k, (-1 : ℤ) ^ j.succ.val *
      (M.updateRow 0 (Pi.single 0 δ)) 0 j.succ *
      ((M.updateRow 0 (Pi.single 0 δ)).submatrix Fin.succ j.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Fin.succ_ne_zero j]
  rw [hrest, add_zero]
  have hsub : (M.updateRow 0 (Pi.single 0 δ)).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
      M.submatrix Fin.succ Fin.succ := by
    ext i j; simp [Fin.succ_ne_zero i]
  rw [hsub]
  simp

/-- Splitting a zero-corner bordered block-diagonal matrix into two disjoint block sets `α` and `β`
satisfies `det S = det N_α * det M_β + det M_α * det N_β` and `det M = det M_α * det M_β`. -/
private lemma det_zero_corner_split {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (S : Matrix (Unit ⊕ (α ⊕ β)) (Unit ⊕ (α ⊕ β)) ℤ)
    (h00 : S (.inl ()) (.inl ()) = 0)
    (h12 : ∀ a b, S (.inr (.inl a)) (.inr (.inr b)) = 0)
    (h21 : ∀ b a, S (.inr (.inr b)) (.inr (.inl a)) = 0) :
    let N_α : Matrix (Unit ⊕ α) (Unit ⊕ α) ℤ :=
      S.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)
    let M_α : Matrix α α ℤ := S.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    let N_β : Matrix (Unit ⊕ β) (Unit ⊕ β) ℤ :=
      S.submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr)
    let M_β : Matrix β β ℤ := S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)
    (S.submatrix Sum.inr Sum.inr).det = M_α.det * M_β.det ∧
      S.det = N_α.det * M_β.det + M_α.det * N_β.det := by
  intro N_α M_α N_β M_β
  constructor
  · have hM : S.submatrix Sum.inr Sum.inr = fromBlocks M_α 0 0 M_β := by
      ext x y
      cases x <;> cases y <;> simp [M_α, M_β, h12, h21]
    rw [hM, det_fromBlocks_zero₁₂]
  · let r1 : Unit ⊕ (α ⊕ β) → ℤ := fun x ↦
      match x with
      | .inr (.inl a) => S (.inl ()) (.inr (.inl a))
      | _ => 0
    let r2 : Unit ⊕ (α ⊕ β) → ℤ := fun x ↦
      match x with
      | .inr (.inr b) => S (.inl ()) (.inr (.inr b))
      | _ => 0
    have hS : S = S.updateRow (.inl ()) (r1 + r2) := by
      ext x y
      cases x with
      | inl u =>
        cases u
        cases y with
        | inl v => cases v; simp [r1, r2, h00]
        | inr z => cases z <;> simp [r1, r2]
      | inr z => simp
    rw [hS, det_updateRow_add]
    have h1 : (S.updateRow (.inl ()) r1).det = N_α.det * M_β.det := by
      let e₁ : (Unit ⊕ α) ⊕ β ≃ Unit ⊕ (α ⊕ β) := Equiv.sumAssoc Unit α β
      rw [← det_submatrix_equiv_self e₁]
      have hblk : (S.updateRow (.inl ()) r1).submatrix e₁ e₁ =
          fromBlocks N_α 0
            (S.submatrix (Sum.inr ∘ Sum.inr) (Sum.map id Sum.inl)) M_β := by
        ext x y
        rcases x with (u | a) | b <;> rcases y with (v | a') | b'
        · cases u; cases v; simp [e₁, N_α, r1, h00]
        · cases u; simp [e₁, N_α, r1]
        · cases u; simp [e₁, r1]
        · cases v; simp [e₁, N_α]
        · simp [e₁, N_α]
        · simp [e₁, h12]
        · cases v; simp [e₁]
        · simp [e₁, h21]
        · simp [e₁, M_β]
      rw [hblk, det_fromBlocks_zero₁₂]
    have h2 : (S.updateRow (.inl ()) r2).det = M_α.det * N_β.det := by
      let e₂ : (Unit ⊕ β) ⊕ α ≃ Unit ⊕ (α ⊕ β) :=
        (Equiv.sumAssoc Unit β α).trans (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm β α))
      rw [← det_submatrix_equiv_self e₂]
      have hblk : (S.updateRow (.inl ()) r2).submatrix e₂ e₂ =
          fromBlocks N_β 0
            (S.submatrix (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)) M_α := by
        ext x y
        rcases x with (u | b) | a <;> rcases y with (v | b') | a'
        · cases u; cases v; simp [e₂, N_β, r2, h00]
        · cases u; simp [e₂, N_β, r2]
        · cases u; simp [e₂, r2]
        · cases v; simp [e₂, N_β]
        · simp [e₂, N_β]
        · simp [e₂, h21]
        · cases v; simp [e₂]
        · simp [e₂, h12]
        · simp [e₂, M_α]
      rw [hblk, det_fromBlocks_zero₁₂, mul_comm]
    rw [h1, h2]

/-- Balanced bordered block-diagonal determinant formula by induction on the set of active
components `T`. -/
lemma det_zero_corner_balanced {ι : Type*} [DecidableEq ι]
    (T : Finset ι) :
    ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      (S : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℤ) (lbl : σ → ι),
      S (.inl ()) (.inl ()) = 0 →
      (∀ a b : σ, lbl a ≠ lbl b → S (.inr a) (.inr b) = 0) →
      (∀ a : σ, lbl a ∈ T) →
      (S.submatrix Sum.inr Sum.inr).det =
        ∏ t ∈ T, (S.submatrix (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)
          (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)).det ∧
      S.det = ∑ t ∈ T,
        (S.submatrix (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))
          (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))).det *
        ∏ t' ∈ T.erase t, (S.submatrix (fun x : {a : σ // lbl a = t'} ↦ Sum.inr x.val)
          (fun x : {a : σ // lbl a = t'} ↦ Sum.inr x.val)).det := by
  induction T using Finset.induction_on with
  | empty =>
    intro σ _ _ S lbl h00 _ hT
    have hempty : IsEmpty σ := ⟨fun a ↦ Finset.notMem_empty _ (hT a)⟩
    constructor
    · simp [det_isEmpty]
    · let e : Unit ≃ Unit ⊕ σ :=
        ⟨Sum.inl, fun x ↦ match x with | .inl u => u | .inr a => hempty.elim a,
          fun u ↦ rfl, fun x ↦ by cases x with | inl u => rfl | inr a => exact hempty.elim a⟩
      rw [← det_submatrix_equiv_self e, det_unique]
      simpa [e] using h00
  | insert t₀ T' ht₀ ih =>
    intro σ _ _ S lbl h00 hblock hT
    let α := {a : σ // lbl a = t₀}
    let β := {a : σ // lbl a ∈ T'}
    let e : α ⊕ β ≃ σ :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun a ↦
          if h : lbl a = t₀ then .inl ⟨a, h⟩
          else .inr ⟨a, (Finset.mem_insert.mp (hT a)).resolve_left h⟩
        left_inv := fun x ↦ by
          cases x with
          | inl a => simp [a.property]
          | inr b =>
            have hne : lbl b.val ≠ t₀ := fun h ↦ ht₀ (h ▸ b.property)
            simp [hne]
        right_inv := fun a ↦ by
          by_cases h : lbl a = t₀ <;> simp [h] }
    let eU : Unit ⊕ (α ⊕ β) ≃ Unit ⊕ σ := Equiv.sumCongr (Equiv.refl Unit) e
    let S' : Matrix (Unit ⊕ (α ⊕ β)) (Unit ⊕ (α ⊕ β)) ℤ := S.submatrix eU eU
    have hsplit := det_zero_corner_split S' (by simpa [S', eU] using h00)
      (fun a b ↦ hblock a.val b.val (fun h ↦ ht₀ (a.property ▸ h ▸ b.property)))
      (fun b a ↦ hblock b.val a.val (fun h ↦ ht₀ (a.property ▸ h.symm ▸ b.property)))
    have hM_eq : (S'.submatrix Sum.inr Sum.inr).det = (S.submatrix Sum.inr Sum.inr).det := by
      have : S'.submatrix Sum.inr Sum.inr = (S.submatrix Sum.inr Sum.inr).submatrix e e := by
        ext x y; rfl
      rw [this, det_submatrix_equiv_self]
    have hS_eq : S'.det = S.det := det_submatrix_equiv_self eU S
    let N_β : Matrix (Unit ⊕ β) (Unit ⊕ β) ℤ :=
      S'.submatrix (Sum.map id Sum.inr) (Sum.map id Sum.inr)
    have hih := ih N_β (fun b : β ↦ lbl b.val) (by simpa [N_β, S', eU] using h00)
      (fun a b hab ↦ hblock a.val b.val hab) (fun b ↦ b.property)
    have hM_sub : ∀ t ∈ T',
        (N_β.submatrix (fun x : {b : β // lbl b.val = t} ↦ Sum.inr x.val)
          (fun x : {b : β // lbl b.val = t} ↦ Sum.inr x.val)).det =
        (S.submatrix (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)
          (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)).det := by
      intro t ht
      let et : {b : β // lbl b.val = t} ≃ {a : σ // lbl a = t} :=
        ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, y.property.symm ▸ ht⟩, y.property⟩,
          fun x ↦ rfl, fun y ↦ rfl⟩
      have hmat : N_β.submatrix (fun x : {b : β // lbl b.val = t} ↦ Sum.inr x.val)
            (fun x : {b : β // lbl b.val = t} ↦ Sum.inr x.val) =
          (S.submatrix (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)
            (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)).submatrix et et := by
        ext x y; rfl
      rw [hmat, det_submatrix_equiv_self]
    have hN_sub : ∀ t ∈ T',
        (N_β.submatrix (Sum.map id (Subtype.val : {b : β // lbl b.val = t} → β))
          (Sum.map id (Subtype.val : {b : β // lbl b.val = t} → β))).det =
        (S.submatrix (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))
          (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))).det := by
      intro t ht
      let et : {b : β // lbl b.val = t} ≃ {a : σ // lbl a = t} :=
        ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, y.property.symm ▸ ht⟩, y.property⟩,
          fun x ↦ rfl, fun y ↦ rfl⟩
      have hmat : N_β.submatrix (Sum.map id (Subtype.val : {b : β // lbl b.val = t} → β))
            (Sum.map id (Subtype.val : {b : β // lbl b.val = t} → β)) =
          (S.submatrix (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))
            (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))).submatrix
            (Equiv.sumCongr (Equiv.refl Unit) et) (Equiv.sumCongr (Equiv.refl Unit) et) := by
        ext x y; cases x <;> cases y <;> rfl
      rw [hmat, det_submatrix_equiv_self]
    have hMβ_det : (S'.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)).det =
        ∏ t ∈ T', (S.submatrix (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)
          (fun x : {a : σ // lbl a = t} ↦ Sum.inr x.val)).det := by
      have : S'.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) =
          N_β.submatrix Sum.inr Sum.inr := rfl
      rw [this, hih.1]
      exact Finset.prod_congr rfl fun t ht ↦ hM_sub t ht
    have hNβ_det : N_β.det = ∑ t ∈ T',
        (S.submatrix (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))
          (Sum.map id (Subtype.val : {a : σ // lbl a = t} → σ))).det *
        ∏ t' ∈ T'.erase t, (S.submatrix (fun x : {a : σ // lbl a = t'} ↦ Sum.inr x.val)
          (fun x : {a : σ // lbl a = t'} ↦ Sum.inr x.val)).det := by
      rw [hih.2]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hN_sub t ht]
      congr 1
      exact Finset.prod_congr rfl fun t' ht' ↦ hM_sub t' (Finset.mem_of_mem_erase ht')
    have hMα_eq : S'.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) =
        S.submatrix (fun x : α ↦ Sum.inr x.val) (fun x : α ↦ Sum.inr x.val) := rfl
    have hNα_eq : S'.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl) =
        S.submatrix (Sum.map id (Subtype.val : α → σ)) (Sum.map id (Subtype.val : α → σ)) := by
      ext x y; cases x <;> cases y <;> rfl
    constructor
    · rw [← hM_eq, hsplit.1, hMα_eq, hMβ_det, Finset.prod_insert ht₀]
    · rw [← hS_eq, hsplit.2, hNα_eq, hMα_eq, hMβ_det, hNβ_det, Finset.sum_insert ht₀]
      have herase0 : (insert t₀ T').erase t₀ = T' := Finset.erase_insert ht₀
      rw [herase0]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_ne : t ≠ t₀ := fun h ↦ ht₀ (h ▸ ht)
      have herase_t : (insert t₀ T').erase t = insert t₀ (T'.erase t) :=
        Finset.erase_insert_of_ne ht_ne.symm
      rw [herase_t, Finset.prod_insert (fun h ↦ ht₀ (Finset.mem_of_mem_erase h))]
      ring

/-- If a zero-corner bordered block-diagonal matrix has TU row-0-deleted and col-0-deleted
submatrices and imbalanced row/column component counts, its determinant lies in `{-1, 0, 1}`. -/
lemma det_zero_corner_imbalanced_mem_signRange {k : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℤ) (rL cL : Fin k → ι)
    (h00 : S (.inl ()) (.inl ()) = 0)
    (hblock : ∀ a b : Fin k, rL a ≠ cL b → S (.inr a) (.inr b) = 0)
    (hRowTU : (S.submatrix Sum.inr id).IsTotallyUnimodular)
    (hColTU : (S.submatrix id Sum.inr).IsTotallyUnimodular)
    (himb : ∃ t : ι, (Finset.univ.filter fun a ↦ rL a = t).card ≠
      (Finset.univ.filter fun b ↦ cL b = t).card) :
    S.det ∈ Set.range (SignType.cast : SignType → ℤ) := by
  let rc : ι → ℕ := fun t ↦ (Finset.univ.filter fun a : Fin k ↦ rL a = t).card
  let cc : ι → ℕ := fun t ↦ (Finset.univ.filter fun b : Fin k ↦ cL b = t).card
  by_cases hpair : ∃ t₀ t₁ : ι, t₀ ≠ t₁ ∧ cc t₀ = rc t₀ + 1 ∧ rc t₁ = cc t₁ + 1 ∧
      ∀ t : ι, t ≠ t₀ → t ≠ t₁ → rc t = cc t
  · obtain ⟨t₀, t₁, hne, hcc0, hrc1, hother⟩ := hpair
    let U := Unit ⊕ {a : Fin k // rL a = t₀}
    let V := {a : Fin k // rL a ≠ t₀ ∧ rL a ≠ t₁}
    let W := {a : Fin k // rL a = t₁}
    let X := {b : Fin k // cL b = t₀}
    let Y := {b : Fin k // cL b ≠ t₀ ∧ cL b ≠ t₁}
    let Z := Unit ⊕ {b : Fin k // cL b = t₁}
    have hcard_UX : Fintype.card U = Fintype.card X := by
      simp only [U, X, Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype]
      change 1 + rc t₀ = cc t₀; omega
    have hcard_WZ : Fintype.card W = Fintype.card Z := by
      simp only [W, Z, Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype]
      change rc t₁ = 1 + cc t₁; omega
    have hcard_VY : Fintype.card V = Fintype.card Y := by
      have htotR : Fintype.card {a : Fin k // rL a = t₀} +
          Fintype.card V + Fintype.card W = k := by
        have h1 : Fintype.card (({a : Fin k // rL a = t₀} ⊕ V) ⊕ W) = k := by
          refine (Fintype.card_congr
            { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
              invFun := fun a ↦
                if h0 : rL a = t₀ then .inl (.inl ⟨a, h0⟩)
                else if h1 : rL a = t₁ then .inr ⟨a, h1⟩
                else .inl (.inr ⟨a, h0, h1⟩)
              left_inv := fun x ↦ by
                rcases x with (a | a) | a
                · simp [a.property]
                · simp [a.property.1, a.property.2]
                · simp [hne.symm, a.property]
              right_inv := fun a ↦ by
                by_cases h0 : rL a = t₀
                · simp [h0]
                · by_cases h1 : rL a = t₁
                  · simp [h1, hne.symm]
                  · simp [h0, h1] }).trans (Fintype.card_fin k)
        simpa [Fintype.card_sum, add_assoc] using h1
      have htotC : Fintype.card X + Fintype.card Y +
          Fintype.card {b : Fin k // cL b = t₁} = k := by
        have h1 : Fintype.card ((X ⊕ Y) ⊕ {b : Fin k // cL b = t₁}) = k := by
          refine (Fintype.card_congr
            { toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
              invFun := fun b ↦
                if h0 : cL b = t₀ then .inl (.inl ⟨b, h0⟩)
                else if h1 : cL b = t₁ then .inr ⟨b, h1⟩
                else .inl (.inr ⟨b, h0, h1⟩)
              left_inv := fun x ↦ by
                rcases x with (b | b) | b
                · simp [b.property]
                · simp [b.property.1, b.property.2]
                · simp [hne.symm, b.property]
              right_inv := fun b ↦ by
                by_cases h0 : cL b = t₀
                · simp [h0]
                · by_cases h1 : cL b = t₁
                  · simp [h1, hne.symm]
                  · simp [h0, h1] }).trans (Fintype.card_fin k)
        simpa [Fintype.card_sum, add_assoc] using h1
      have hr0 : Fintype.card {a : Fin k // rL a = t₀} = rc t₀ := Fintype.card_subtype _
      have hr1 : Fintype.card W = rc t₁ := Fintype.card_subtype _
      have hc0 : Fintype.card X = cc t₀ := Fintype.card_subtype _
      have hc1 : Fintype.card {b : Fin k // cL b = t₁} = cc t₁ := Fintype.card_subtype _
      omega
    let eUX : U ≃ X := Fintype.equivOfCardEq hcard_UX
    let eVY : V ≃ Y := Fintype.equivOfCardEq hcard_VY
    let eWZ : W ≃ Z := Fintype.equivOfCardEq hcard_WZ
    let eR : U ⊕ (V ⊕ W) ≃ Unit ⊕ Fin k :=
      { toFun := fun x ↦ match x with
          | .inl (.inl u) => .inl u
          | .inl (.inr a) => .inr a.val
          | .inr (.inl a) => .inr a.val
          | .inr (.inr a) => .inr a.val
        invFun := fun x ↦ match x with
          | .inl u => .inl (.inl u)
          | .inr a =>
            if h0 : rL a = t₀ then .inl (.inr ⟨a, h0⟩)
            else if h1 : rL a = t₁ then .inr (.inr ⟨a, h1⟩)
            else .inr (.inl ⟨a, h0, h1⟩)
        left_inv := fun x ↦ by
          rcases x with (u | a) | (a | a)
          · rfl
          · simp [a.property]
          · simp [a.property.1, a.property.2]
          · simp [hne.symm, a.property]
        right_inv := fun x ↦ by
          cases x with
          | inl u => rfl
          | inr a =>
            by_cases h0 : rL a = t₀
            · simp [h0]
            · by_cases h1 : rL a = t₁
              · simp [h1, hne.symm]
              · simp [h0, h1] }
    let eC0 : X ⊕ (Y ⊕ Z) ≃ Unit ⊕ Fin k :=
      { toFun := fun x ↦ match x with
          | .inl b => .inr b.val
          | .inr (.inl b) => .inr b.val
          | .inr (.inr (.inl u)) => .inl u
          | .inr (.inr (.inr b)) => .inr b.val
        invFun := fun x ↦ match x with
          | .inl u => .inr (.inr (.inl u))
          | .inr b =>
            if h0 : cL b = t₀ then .inl ⟨b, h0⟩
            else if h1 : cL b = t₁ then .inr (.inr (.inr ⟨b, h1⟩))
            else .inr (.inl ⟨b, h0, h1⟩)
        left_inv := fun x ↦ by
          rcases x with b | (b | (u | b))
          · simp [b.property]
          · simp [b.property.1, b.property.2]
          · rfl
          · simp [hne.symm, b.property]
        right_inv := fun x ↦ by
          cases x with
          | inl u => rfl
          | inr b =>
            by_cases h0 : cL b = t₀
            · simp [h0]
            · by_cases h1 : cL b = t₁
              · simp [h1, hne.symm]
              · simp [h0, h1] }
    let eC : U ⊕ (V ⊕ W) ≃ Unit ⊕ Fin k :=
      (Equiv.sumCongr eUX (Equiv.sumCongr eVY eWZ)).trans eC0
    let S' : Matrix (U ⊕ (V ⊕ W)) (U ⊕ (V ⊕ W)) ℤ := S.submatrix eR eC
    have hdet_abs : |S'.det| = |S.det| := by
      let σ : Equiv.Perm (Unit ⊕ Fin k) := eR.symm.trans eC
      have hsub : S' = (S.submatrix id σ).submatrix eR eR := by
        ext x y; simp [S', σ]
      rw [hsub, det_submatrix_equiv_self, det_permute', abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
      simp [hsign]
    have hS'_tri1 : S' = fromBlocks
        (S'.submatrix Sum.inl Sum.inl)
        (S'.submatrix Sum.inl Sum.inr) 0
        (S'.submatrix Sum.inr Sum.inr) := by
      ext x y
      rcases x with u | (v | w) <;> rcases y with u' | vw'
      · rfl
      · rfl
      · exact hblock v.val (eUX u').val (by rw [(eUX u').property]; exact v.property.1)
      · rfl
      · exact hblock w.val (eUX u').val (by rw [w.property, (eUX u').property]; exact hne.symm)
      · rfl
    let T2 : Matrix (V ⊕ W) (V ⊕ W) ℤ := S'.submatrix Sum.inr Sum.inr
    have hT2_tri : T2 = fromBlocks
        (T2.submatrix Sum.inl Sum.inl)
        (T2.submatrix Sum.inl Sum.inr) 0
        (T2.submatrix Sum.inr Sum.inr) := by
      ext x y
      rcases x with v | w <;> rcases y with v' | w'
      · rfl
      · rfl
      · exact hblock w.val (eVY v').val (by rw [w.property]; exact (eVY v').property.2.symm)
      · rfl
    have hdet_prod : S'.det =
        (S'.submatrix Sum.inl Sum.inl).det *
        ((T2.submatrix Sum.inl Sum.inl).det * (T2.submatrix Sum.inr Sum.inr).det) := by
      conv_lhs => rw [hS'_tri1, det_fromBlocks_zero₂₁]
      change (S'.submatrix Sum.inl Sum.inl).det * T2.det = _
      conv_lhs => rw [hT2_tri, det_fromBlocks_zero₂₁]
    have hm1 : (S'.submatrix Sum.inl Sum.inl).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
      let eU_fin : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
      rw [← det_submatrix_equiv_self eU_fin]
      have hsub : (S'.submatrix Sum.inl Sum.inl).submatrix eU_fin eU_fin =
          (S.submatrix id Sum.inr).submatrix (fun i ↦ eR (.inl (eU_fin i)))
            (fun j ↦ (eUX (eU_fin j)).val) := by
        ext i j; rfl
      rw [hsub]
      exact (isTotallyUnimodular_iff _).mp hColTU (Fintype.card U) _ _
    have hm2 : (T2.submatrix Sum.inl Sum.inl).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
      let eV_fin : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      rw [← det_submatrix_equiv_self eV_fin]
      have hsub : (T2.submatrix Sum.inl Sum.inl).submatrix eV_fin eV_fin =
          (S.submatrix Sum.inr id).submatrix (fun i ↦ (eV_fin i).val)
            (fun j ↦ Sum.inr (eVY (eV_fin j)).val) := by
        ext i j; rfl
      rw [hsub]
      exact (isTotallyUnimodular_iff _).mp hRowTU (Fintype.card V) _ _
    have hm3 : (T2.submatrix Sum.inr Sum.inr).det ∈ Set.range (SignType.cast : SignType → ℤ) := by
      let eW_fin : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      rw [← det_submatrix_equiv_self eW_fin]
      have hsub : (T2.submatrix Sum.inr Sum.inr).submatrix eW_fin eW_fin =
          (S.submatrix Sum.inr id).submatrix (fun i ↦ (eW_fin i).val)
            (fun j ↦ eC (.inr (.inr (eW_fin j)))) := by
        ext i j; rfl
      rw [hsub]
      exact (isTotallyUnimodular_iff _).mp hRowTU (Fintype.card W) _ _
    rw [mem_signRange_iff_abs_le_one, ← hdet_abs, hdet_prod, abs_mul, abs_mul]
    rw [mem_signRange_iff_abs_le_one] at hm1 hm2 hm3
    have hbc : |(T2.submatrix Sum.inl Sum.inl).det| * |(T2.submatrix Sum.inr Sum.inr).det| ≤ 1 := by
      nlinarith [abs_nonneg (T2.submatrix Sum.inl Sum.inl).det,
        abs_nonneg (T2.submatrix Sum.inr Sum.inr).det]
    have hbc_nn :
        0 ≤ |(T2.submatrix Sum.inl Sum.inl).det| * |(T2.submatrix Sum.inr Sum.inr).det| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [abs_nonneg (S'.submatrix Sum.inl Sum.inl).det]
  · have hdet0 : S.det = 0 := by
      rw [det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      by_contra hterm
      have hprod_ne : ∏ i : Unit ⊕ Fin k, S (σ i) i ≠ 0 := by
        intro h0; exact hterm (by simp [h0])
      have hentry : ∀ i, S (σ i) i ≠ 0 := fun i h0 ↦
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hσ0 : σ (.inl ()) ≠ .inl () := fun h ↦ hentry (.inl ()) (by rw [h, h00])
      have hσinv0 : σ.symm (.inl ()) ≠ .inl () := fun h ↦
        hσ0 (by simpa [h] using σ.apply_symm_apply (.inl ()))
      cases ha : σ (.inl ()) with
      | inl u => cases u; exact (hσ0 ha).elim
      | inr a₀ =>
        cases hb : σ.symm (.inl ()) with
        | inl u => cases u; exact (hσinv0 hb).elim
        | inr b₀ =>
          have hσb0 : σ (.inr b₀) = .inl () := by rw [← hb, σ.apply_symm_apply]
          have hpres : ∀ b : Fin k, b ≠ b₀ →
              ∃ a : Fin k, a ≠ a₀ ∧ σ (.inr b) = .inr a ∧ rL a = cL b := by
            intro b hbb
            cases hσb : σ (.inr b) with
            | inl u =>
              cases u
              exact (hbb (Sum.inr.inj (σ.injective (hσb.trans hσb0.symm)))).elim
            | inr a =>
              refine ⟨a, fun haa ↦ ?_, rfl, ?_⟩
              · have : (Sum.inr b : Unit ⊕ Fin k) = .inl () :=
                  σ.injective (hσb.trans (haa.symm ▸ ha.symm))
                exact Sum.inr_ne_inl this
              · by_contra hne_lbl
                exact hentry (.inr b) (by rw [hσb]; exact hblock a b hne_lbl)
          have hcnt : ∀ t : ι,
              ((Finset.univ.filter fun b : Fin k ↦ cL b = t).erase b₀).card =
              ((Finset.univ.filter fun a : Fin k ↦ rL a = t).erase a₀).card := by
            intro t
            refine Finset.card_bij
              (fun b hb ↦ (hpres b (Finset.ne_of_mem_erase hb)).choose)
              (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_) (fun a ha' ↦ ?_)
            · have hspec := (hpres b (Finset.ne_of_mem_erase hb)).choose_spec
              have hcb : cL b = t := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
              exact Finset.mem_erase.mpr ⟨hspec.1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.2.trans hcb⟩⟩
            · have hs1 := (hpres b₁ (Finset.ne_of_mem_erase hb₁)).choose_spec
              have hs2 := (hpres b₂ (Finset.ne_of_mem_erase hb₂)).choose_spec
              exact Sum.inr.inj (σ.injective (hs1.2.1.trans (heq ▸ hs2.2.1.symm)))
            · have ha_ne : a ≠ a₀ := Finset.ne_of_mem_erase ha'
              have hra : rL a = t := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha')).2
              cases hinv : σ.symm (.inr a) with
              | inl u =>
                cases u
                have : σ (.inl ()) = .inr a := by rw [← hinv, σ.apply_symm_apply]
                exact (ha_ne (Sum.inr.inj (this.symm.trans ha))).elim
              | inr b =>
                have hσb : σ (.inr b) = .inr a := by rw [← hinv, σ.apply_symm_apply]
                have hbb : b ≠ b₀ := fun h ↦ by
                  rw [h, hσb0] at hσb; exact Sum.inl_ne_inr hσb
                have hs := (hpres b hbb).choose_spec
                have hch : (hpres b hbb).choose = a := Sum.inr.inj (hs.2.1.symm.trans hσb)
                refine ⟨b, Finset.mem_erase.mpr ⟨hbb,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hch⟩
                rw [← hs.2.2, hch, hra]
          have hrel : ∀ t : ι,
              cc t - (if cL b₀ = t then 1 else 0) = rc t - (if rL a₀ = t then 1 else 0) := by
            intro t
            have h1 := hcnt t
            by_cases hcb : cL b₀ = t
            · have hmb : b₀ ∈ Finset.univ.filter fun b : Fin k ↦ cL b = t :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hcb⟩
              rw [Finset.card_erase_of_mem hmb] at h1
              by_cases hra : rL a₀ = t
              · have hma : a₀ ∈ Finset.univ.filter fun a : Fin k ↦ rL a = t :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hra⟩
                rw [Finset.card_erase_of_mem hma] at h1
                simpa [cc, rc, hcb, hra] using h1
              · rw [Finset.erase_eq_of_notMem (by simp [hra])] at h1
                simpa [cc, rc, hcb, hra] using h1
            · rw [Finset.erase_eq_of_notMem (by simp [hcb])] at h1
              by_cases hra : rL a₀ = t
              · have hma : a₀ ∈ Finset.univ.filter fun a : Fin k ↦ rL a = t :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hra⟩
                rw [Finset.card_erase_of_mem hma] at h1
                simpa [cc, rc, hcb, hra] using h1
              · rw [Finset.erase_eq_of_notMem (by simp [hra])] at h1
                simpa [cc, rc, hcb, hra] using h1
          have hcb_pos : 1 ≤ cc (cL b₀) :=
            Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have hra_pos : 1 ≤ rc (rL a₀) :=
            Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          by_cases heq_lbl : cL b₀ = rL a₀
          · obtain ⟨t, ht⟩ := himb
            have hr := hrel t
            by_cases hct : cL b₀ = t
            · have hrt : rL a₀ = t := heq_lbl.symm.trans hct
              simp only [hct, hrt, ↓reduceIte] at hr
              rw [hct] at hcb_pos; rw [hrt] at hra_pos
              dsimp only [cc, rc] at hr hcb_pos hra_pos
              exact ht (by omega)
            · have hrt : rL a₀ ≠ t := fun h ↦ hct (heq_lbl.trans h)
              simp only [hct, hrt, ↓reduceIte, Nat.sub_zero] at hr
              exact ht hr.symm
          · refine hpair ⟨cL b₀, rL a₀, heq_lbl, ?_, ?_, fun t ht0 ht1 ↦ ?_⟩
            · have hr := hrel (cL b₀)
              simp only [↓reduceIte, Ne.symm heq_lbl, Nat.sub_zero] at hr
              omega
            · have hr := hrel (rL a₀)
              simp only [↓reduceIte, heq_lbl, Nat.sub_zero] at hr
              omega
            · have hr := hrel t
              simp only [Ne.symm ht0, Ne.symm ht1, ↓reduceIte, Nat.sub_zero] at hr
              exact hr.symm
    rw [hdet0, mem_signRange_iff]; left; rfl

end BorderedBlockDet

/-! ### 3. Gluing and Component Lifting Helpers -/

section ComponentHelpers

/-- Lifting `BipReach` to a union of connected components embedded injectively via `rEmb, cEmb`. -/
lemma lift_bipReach_of_closed {m n r c : ℕ}
    {D : Matrix (Fin m) (Fin n) (ZMod 2)}
    {rEmb : Fin r → Fin m} {cEmb : Fin c → Fin n}
    (hr : Injective rEmb) (hc : Injective cEmb)
    (hclosed : ∀ u v, BipAdj D u v →
      u ∈ Set.range (Sum.map rEmb cEmb) → v ∈ Set.range (Sum.map rEmb cEmb))
    {u v : Fin r ⊕ Fin c}
    (hreach : BipReach D (Sum.map rEmb cEmb u) (Sum.map rEmb cEmb v)) :
    BipReach (D.submatrix rEmb cEmb) u v := by
  have hemb_inj : Injective (Sum.map rEmb cEmb) := hr.sumMap hc
  obtain ⟨L, hW, hh, hl⟩ := hreach
  induction L generalizing u with
  | nil => simp at hh
  | cons a rest ih =>
    have ha : a = Sum.map rEmb cEmb u := Option.some.inj (by simpa using hh)
    subst ha
    cases rest with
    | nil =>
      have hv : Sum.map rEmb cEmb u = Sum.map rEmb cEmb v := Option.some.inj (by simpa using hl)
      rw [hemb_inj hv]
      exact bipReach_refl _ _
    | cons b rest' =>
      have hab : BipAdj D (Sum.map rEmb cEmb u) b := hW.1
      obtain ⟨w, hw⟩ := hclosed _ _ hab ⟨u, rfl⟩
      have hadj : BipAdj (D.submatrix rEmb cEmb) u w := by
        cases u <;> cases w
        · simp [← hw] at hab
        · simpa [← hw] using hab
        · simpa [← hw] using hab
        · simp [← hw] at hab
      have hrest : BipReach (D.submatrix rEmb cEmb) w v :=
        ih hW.2 (by simp [hw]) (by simpa using hl)
      exact bipReach_trans _ ⟨[u, w], ⟨hadj, trivial⟩, rfl, rfl⟩ hrest

/-- Gluing lemma: if `A₁, A₂` agree outside `(0, 0)` and `A₁[1.., 1..]` is bipartite-connected,
then any TU signing `B₂` of `A₂` can be sign-scaled to a TU signing `B₂'` of `A₂` that agrees
with an almost-TU signing `B₁` of `A₁` everywhere outside `(0, 0)`. -/
lemma exists_sign_scaling_eq_off_corner {r c : ℕ} (hr : 0 < r)
    {A₁ A₂ : Matrix (Fin (r + 1)) (Fin (c + 1)) (ZMod 2)}
    {B₁ B₂ : Matrix (Fin (r + 1)) (Fin (c + 1)) ℤ}
    (hA_eq : ∀ i j, (i ≠ 0 ∨ j ≠ 0) → A₁ i j = A₂ i j)
    (hS₁ : B₁.IsSigning A₁) (hS₂ : B₂.IsSigning A₂)
    (hRow₁ : (B₁.submatrix Fin.succ id).IsTotallyUnimodular)
    (hCol₁ : (B₁.submatrix id Fin.succ).IsTotallyUnimodular)
    (hTU₂ : B₂.IsTotallyUnimodular)
    (hconn : ∀ u v : Fin r ⊕ Fin c, BipReach (A₁.submatrix Fin.succ Fin.succ) u v) :
    ∃ (B₂' : Matrix (Fin (r + 1)) (Fin (c + 1)) ℤ),
      B₂'.IsTotallyUnimodular ∧ B₂'.IsSigning A₂ ∧
      ∀ i j, (i ≠ 0 ∨ j ≠ 0) → B₂' i j = B₁ i j := by
  have hARow : A₁.submatrix Fin.succ id = A₂.submatrix Fin.succ id := by
    ext i j; exact hA_eq i.succ j (Or.inl (Fin.succ_ne_zero i))
  have hACol : A₁.submatrix id Fin.succ = A₂.submatrix id Fin.succ := by
    ext i j; exact hA_eq i j.succ (Or.inr (Fin.succ_ne_zero j))
  obtain ⟨rR, cR, hrR, hcR, hR⟩ := tu_signing_unique hRow₁ (hS₁.submatrix Fin.succ id)
    (hTU₂.submatrix Fin.succ id) (hARow ▸ hS₂.submatrix Fin.succ id)
  obtain ⟨rC, cC, hrC, hcC, hC⟩ := tu_signing_unique hCol₁ (hS₁.submatrix id Fin.succ)
    (hTU₂.submatrix id Fin.succ) (hACol ▸ hS₂.submatrix id Fin.succ)
  let i₀ : Fin r := ⟨0, hr⟩
  let δ : SignType := rR i₀ * rC i₀.succ
  have hsign_sq : ∀ s : SignType, s ≠ 0 → (s : ℤ) * (s : ℤ) = 1 := fun s hs ↦ by
    cases s with | zero => exact (hs rfl).elim | pos => simp | neg => simp
  have hδ_ne : δ ≠ 0 := by
    have h1 := hrR i₀; have h2 := hrC i₀.succ
    cases h1' : rR i₀ <;> cases h2' : rC i₀.succ <;> simp [δ, h1', h2'] at h1 h2 ⊢
  have hδ_val : (δ : ℤ) = (rR i₀ : ℤ) * (rC i₀.succ : ℤ) := by
    simp [δ]
  have hratio_row : ∀ i : Fin r, (rR i : ℤ) * (rC i.succ : ℤ) = (δ : ℤ) := fun i ↦ by
    rw [hδ_val]
    exact (sign_scaling_ratio_const_of_bipReach (hS₁.submatrix Fin.succ Fin.succ)
      (fun j ↦ hrC j.succ) (fun j ↦ hcR j.succ)
      (fun a b ↦ hR a b.succ) (fun a b ↦ hC a.succ b)
      (hconn (.inl i₀) (.inl i))).symm
  let rS : Fin (r + 1) → SignType := rC
  let cS : Fin (c + 1) → SignType := Fin.cases (δ * cR 0) cC
  have hrS : ∀ i, rS i ≠ 0 := hrC
  have hcS : ∀ j, cS j ≠ 0 := fun j ↦ by
    cases j using Fin.cases with
    | zero =>
      change δ * cR 0 ≠ 0
      have h2 := hcR 0
      cases h1' : δ <;> cases h2' : cR 0 <;> simp [h1', h2'] at hδ_ne h2 ⊢
    | succ j' => exact hcC j'
  let B₂' : Matrix (Fin (r + 1)) (Fin (c + 1)) ℤ :=
    of fun i j ↦ (rS i : ℤ) * B₂ i j * (cS j : ℤ)
  refine ⟨B₂', hTU₂.mul_row_col_sign rS cS, hS₂.mul_row_col_sign rS cS hrS hcS, fun i j hij ↦ ?_⟩
  cases j using Fin.cases with
  | succ j' =>
    have h := hC i j'
    simp only [submatrix_apply, id_eq] at h
    have hr_sq := hsign_sq (rC i) (hrC i)
    have hc_sq := hsign_sq (cC j') (hcC j')
    change (rC i : ℤ) * B₂ i j'.succ * (cC j' : ℤ) = B₁ i j'.succ
    rw [h]
    calc
      (rC i : ℤ) * ((rC i : ℤ) * B₁ i j'.succ * (cC j' : ℤ)) * (cC j' : ℤ) =
          ((rC i : ℤ) * (rC i : ℤ)) * B₁ i j'.succ * ((cC j' : ℤ) * (cC j' : ℤ)) := by ring
      _ = B₁ i j'.succ := by rw [hr_sq, hc_sq, one_mul, mul_one]
  | zero =>
    cases i using Fin.cases with
    | zero => exact (hij.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim
    | succ i' =>
      have h := hR i' 0
      simp only [submatrix_apply, id_eq] at h
      have hδ_sq := hsign_sq δ hδ_ne
      have hc0_sq := hsign_sq (cR 0) (hcR 0)
      have hrr := hratio_row i'
      change (rC i'.succ : ℤ) * B₂ i'.succ 0 * ((δ * cR 0 : SignType) : ℤ) = B₁ i'.succ 0
      rw [h, SignType.coe_mul]
      calc
        (rC i'.succ : ℤ) * ((rR i' : ℤ) * B₁ i'.succ 0 * (cR 0 : ℤ)) *
            ((δ : ℤ) * (cR 0 : ℤ)) =
            ((rR i' : ℤ) * (rC i'.succ : ℤ)) * (δ : ℤ) *
              ((cR 0 : ℤ) * (cR 0 : ℤ)) * B₁ i'.succ 0 := by ring
        _ = (δ : ℤ) * (δ : ℤ) * 1 * B₁ i'.succ 0 := by rw [hrr, hc0_sq]
        _ = B₁ i'.succ 0 := by rw [hδ_sq, mul_one, one_mul]

/-- Extract an `s8Block` (hence `fanoBlock`) minor from a single third-component entry `(p, q)`
with `B p q ≠ 0`, `B 0 q ≠ 0`, `B p 0 ≠ 0`, and zero overlap with rows/cols `1, 2`. -/
private lemma fanoBlock_minor_of_zeroCorner_entry {m n : ℕ}
    {A₀ A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)}
    (heq : IsBinaryMatrixEquiv A₀ A) (cfg : ZeroCornerConfig A)
    {p : Fin (m + 3)} {q : Fin (n + 3)}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2)
    (hBpq : cfg.B p q ≠ 0) (h0q : cfg.B 0 q ≠ 0) (hBp0 : cfg.B p 0 ≠ 0)
    (hAp1 : A p 1 = 0) (hAp2 : A p 2 = 0) (hA1q : A 1 q = 0) (hA2q : A 2 q = 0) :
    IsBinaryMatrixMinor fanoBlock A₀ := by
  have hApq : A p q = 1 := (cfg.hSign.ne_zero_iff p q).mp hBpq
  have hA0q : A 0 q = 1 := (cfg.hSign.ne_zero_iff 0 q).mp h0q
  have hAp0 : A p 0 = 1 := (cfg.hSign.ne_zero_iff p 0).mp hBp0
  have hA00 : A 0 0 = 0 := (cfg.hSign.eq_zero_iff 0 0).mp cfg.h00
  have hA01 : A 0 1 = 1 := (cfg.hSign.ne_zero_iff 0 1).mp (by rw [cfg.h01]; decide)
  have hA02 : A 0 2 = 1 := (cfg.hSign.ne_zero_iff 0 2).mp (by rw [cfg.h02]; decide)
  have hA10 : A 1 0 = 1 := (cfg.hSign.ne_zero_iff 1 0).mp (by rw [cfg.h10]; decide)
  have hA11 : A 1 1 = 1 := (cfg.hSign.ne_zero_iff 1 1).mp (by rw [cfg.h11]; decide)
  have hA12 : A 1 2 = 0 := (cfg.hSign.eq_zero_iff 1 2).mp cfg.h12
  have hA20 : A 2 0 = 1 := (cfg.hSign.ne_zero_iff 2 0).mp (by rw [cfg.h20]; decide)
  have hA21 : A 2 1 = 0 := (cfg.hSign.eq_zero_iff 2 1).mp cfg.h21
  have hA22 : A 2 2 = 1 := (cfg.hSign.ne_zero_iff 2 2).mp (by rw [cfg.h22]; decide)
  have h0ne2 : (0 : Fin (m + 3)) ≠ 2 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv
  have h1ne2 : (1 : Fin (m + 3)) ≠ 2 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at hv
  have h0ne2' : (0 : Fin (n + 3)) ≠ 2 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hv
  have h1ne2' : (1 : Fin (n + 3)) ≠ 2 := by
    intro h; have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < n + 3)] at hv
  have hf4 : Injective (![0, 1, 2, p] : Fin 4 → Fin (m + 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    all_goals
      first
      | rfl
      | exact (Fin.zero_ne_one hij).elim
      | exact (Fin.zero_ne_one hij.symm).elim
      | exact (h0ne2 hij).elim
      | exact (h0ne2 hij.symm).elim
      | exact (h1ne2 hij).elim
      | exact (h1ne2 hij.symm).elim
      | exact (hp0 hij.symm).elim
      | exact (hp0 hij).elim
      | exact (hp1 hij.symm).elim
      | exact (hp1 hij).elim
      | exact (hp2 hij.symm).elim
      | exact (hp2 hij).elim
  have hg4 : Injective (![0, 1, 2, q] : Fin 4 → Fin (n + 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    all_goals
      first
      | rfl
      | exact (Fin.zero_ne_one hij).elim
      | exact (Fin.zero_ne_one hij.symm).elim
      | exact (h0ne2' hij).elim
      | exact (h0ne2' hij.symm).elim
      | exact (h1ne2' hij).elim
      | exact (h1ne2' hij.symm).elim
      | exact (hq0 hij.symm).elim
      | exact (hq0 hij).elim
      | exact (hq1 hij.symm).elim
      | exact (hq1 hij).elim
      | exact (hq2 hij.symm).elim
      | exact (hq2 hij).elim
  have hS8 : A.submatrix ![0, 1, 2, p] ![0, 1, 2, q] = s8Block := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s8Block, hA00, hA01, hA02, hA0q, hA10, hA11, hA12, hA20, hA21, hA22,
        hAp0, hApq, hAp1, hAp2, hA1q, hA2q]
  have hminor : IsBinaryMatrixMinor s8Block A := by
    rw [← hS8]; exact .submatrix A _ _ hf4 hg4
  exact (fanoBlock_minor_S8.trans hminor).of_equiv_right heq

/-- Inductive shrinking of a third-component nonzero-bordered block to extract an `s8Block`
(hence `fanoBlock`) minor. -/
lemma shrink_third_component_to_fano {m n : ℕ}
    {A₀ : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)} :
    ∀ (k : ℕ) {A : Matrix (Fin (m + 3)) (Fin (n + 3)) (ZMod 2)},
      IsBinaryMatrixEquiv A₀ A → ∀ (cfg : ZeroCornerConfig A)
      (f : Fin (k + 1) → Fin (m + 2)) (g : Fin (k + 1) → Fin (n + 2)),
      Injective f → Injective g →
      (∀ a, f a ≠ 0 ∧ f a ≠ 1) →
      (∀ b, g b ≠ 0 ∧ g b ≠ 1) →
      (∀ a, A (f a).succ 1 = 0 ∧ A (f a).succ 2 = 0) →
      (∀ b, A 1 (g b).succ = 0 ∧ A 2 (g b).succ = 0) →
      |((cfg.B.submatrix Fin.succ Fin.succ).submatrix f g).det| = 1 →
      (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ f))
        (Fin.cons 0 (Fin.succ ∘ g))).det ≠ 0 →
      IsBinaryMatrixMinor fanoBlock A₀ := by
  intro k
  induction k with
  | zero =>
    intro A heq cfg f g _ _ hf01 hg01 hArow hAcol hMdet hNdet
    let p : Fin (m + 3) := (f 0).succ
    let q : Fin (n + 3) := (g 0).succ
    have hBpq : cfg.B p q ≠ 0 := by
      have h1 : ((cfg.B.submatrix Fin.succ Fin.succ).submatrix f g).det = cfg.B p q := by
        rw [det_fin_one]; rfl
      rw [h1] at hMdet
      intro hz; rw [hz] at hMdet; norm_num at hMdet
    have hN2 : (cfg.B.submatrix (Fin.cons 0 (Fin.succ ∘ f))
        (Fin.cons 0 (Fin.succ ∘ g))).det = -(cfg.B 0 q * cfg.B p 0) := by
      rw [det_fin_two]; simp [cfg.h00, p, q]
    rw [hN2] at hNdet
    have h0q : cfg.B 0 q ≠ 0 := fun h ↦ hNdet (by simp [h])
    have hp0 : cfg.B p 0 ≠ 0 := fun h ↦ hNdet (by simp [h])
    exact fanoBlock_minor_of_zeroCorner_entry heq cfg
      (Fin.succ_ne_zero _) (fun h ↦ (hf01 0).1 (Fin.succ_injective _ h))
      (fun h ↦ (hf01 0).2 (Fin.succ_injective _ h))
      (Fin.succ_ne_zero _) (fun h ↦ (hg01 0).1 (Fin.succ_injective _ h))
      (fun h ↦ (hg01 0).2 (Fin.succ_injective _ h))
      hBpq h0q hp0 (hArow 0).1 (hArow 0).2 (hAcol 0).1 (hAcol 0).2
  | succ k' ih =>
    intro A heq cfg f g hf hg hf01 hg01 hArow hAcol hMdet hNdet
    by_cases hgood : ∃ (a₀ b₀ : Fin (k' + 2)),
        cfg.B (f a₀).succ (g b₀).succ ≠ 0 ∧ cfg.B 0 (g b₀).succ ≠ 0 ∧ cfg.B (f a₀).succ 0 ≠ 0
    · obtain ⟨a₀, b₀, hBpq, h0q, hp0⟩ := hgood
      exact fanoBlock_minor_of_zeroCorner_entry heq cfg
        (Fin.succ_ne_zero _) (fun h ↦ (hf01 a₀).1 (Fin.succ_injective _ h))
        (fun h ↦ (hf01 a₀).2 (Fin.succ_injective _ h))
        (Fin.succ_ne_zero _) (fun h ↦ (hg01 b₀).1 (Fin.succ_injective _ h))
        (fun h ↦ (hg01 b₀).2 (Fin.succ_injective _ h))
        hBpq h0q hp0 (hArow a₀).1 (hArow a₀).2 (hAcol b₀).1 (hAcol b₀).2
    · push Not at hgood
      have hex_nz : ∃ b₀ : Fin (k' + 2), cfg.B (f 0).succ (g b₀).succ ≠ 0 := by
        by_contra h0; push Not at h0
        have hd0 : ((cfg.B.submatrix Fin.succ Fin.succ).submatrix f g).det = 0 :=
          det_eq_zero_of_row_eq_zero 0 (fun b ↦ h0 b)
        rw [hd0] at hMdet; norm_num at hMdet
      obtain ⟨b₀, hBpq⟩ := hex_nz
      let a₀ : Fin (k' + 2) := 0
      let p : Fin (m + 3) := (f a₀).succ
      let q : Fin (n + 3) := (g b₀).succ
      have hApq : A p q = 1 := (cfg.hSign.ne_zero_iff p q).mp hBpq
      have hsq : cfg.B p q * cfg.B p q = 1 := cfg.hSign.1.sq_eq_one_of_ne_zero hBpq
      have h0q_or_p0 : cfg.B 0 q = 0 ∨ cfg.B p 0 = 0 := by
        by_cases h0q : cfg.B 0 q = 0
        · exact Or.inl h0q
        · exact Or.inr (hgood a₀ b₀ hBpq h0q)
      have hp_ne0 : p ≠ 0 := Fin.succ_ne_zero (f a₀)
      have hp_ne1 : p ≠ 1 := fun h ↦ (hf01 a₀).1 (Fin.succ_injective _ h)
      have hp_ne2 : p ≠ 2 := fun h ↦ (hf01 a₀).2 (Fin.succ_injective _ h)
      have hq_ne0 : q ≠ 0 := Fin.succ_ne_zero (g b₀)
      have hq_ne1 : q ≠ 1 := fun h ↦ (hg01 b₀).1 (Fin.succ_injective _ h)
      have hq_ne2 : q ≠ 2 := fun h ↦ (hg01 b₀).2 (Fin.succ_injective _ h)
      have hB1q : cfg.B 1 q = 0 := (cfg.hSign.eq_zero_iff 1 q).mpr (hAcol b₀).1
      have hB2q : cfg.B 2 q = 0 := (cfg.hSign.eq_zero_iff 2 q).mpr (hAcol b₀).2
      have hBp1 : cfg.B p 1 = 0 := (cfg.hSign.eq_zero_iff p 1).mpr (hArow a₀).1
      have hBp2 : cfg.B p 2 = 0 := (cfg.hSign.eq_zero_iff p 2).mpr (hArow a₀).2
      let A' := A.binPivot p q
      let B' := cfg.B.realPivot p q
      have hB'Row : (B'.submatrix Fin.succ id).IsTotallyUnimodular := by
        have hsub : B'.submatrix Fin.succ id =
            (cfg.B.submatrix Fin.succ id).realPivot (f a₀) q := by
          simpa [B', p] using realPivot_submatrix cfg.B Fin.succ id
            (Fin.succ_injective _) injective_id (f a₀) q
        rw [hsub]
        exact cfg.hRowTU.realPivot (by simpa [p] using hBpq)
      have hB'Col : (B'.submatrix id Fin.succ).IsTotallyUnimodular := by
        have hsub : B'.submatrix id Fin.succ =
            (cfg.B.submatrix id Fin.succ).realPivot p (g b₀) := by
          simpa [B', q] using realPivot_submatrix cfg.B id Fin.succ
            injective_id (Fin.succ_injective _) p (g b₀)
        rw [hsub]
        exact cfg.hColTU.realPivot (by simpa [q] using hBpq)
      have hB'00 : B' 0 0 = 0 := by
        rw [show B' 0 0 = cfg.B.realPivot p q 0 0 from rfl,
          realPivot_apply_ne _ hp_ne0.symm hq_ne0.symm, cfg.h00]
        rcases h0q_or_p0 with h | h <;> simp [h]
      have hB'Sign : B'.IsSigning A' := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ realPivot_mod_two cfg.hSign hBpq i j⟩
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rw [hB'00, mem_signRange_iff]; left; rfl
          | succ j' => exact hB'Col.isSignMatrix 0 j'
        | succ i' => exact hB'Row.isSignMatrix i' j
      have hB'01 : B' 0 1 = 1 := by
        rw [show B' 0 1 = cfg.B.realPivot p q 0 1 from rfl,
          realPivot_apply_ne _ hp_ne0.symm hq_ne1.symm, hBp1, cfg.h01]; ring
      have hB'02 : B' 0 2 = 1 := by
        rw [show B' 0 2 = cfg.B.realPivot p q 0 2 from rfl,
          realPivot_apply_ne _ hp_ne0.symm hq_ne2.symm, hBp2, cfg.h02]; ring
      have hB'10 : B' 1 0 = 1 := by
        rw [show B' 1 0 = cfg.B.realPivot p q 1 0 from rfl,
          realPivot_apply_ne _ hp_ne1.symm hq_ne0.symm, hB1q, cfg.h10]; ring
      have hB'11 : B' 1 1 = 1 := by
        rw [show B' 1 1 = cfg.B.realPivot p q 1 1 from rfl,
          realPivot_apply_ne _ hp_ne1.symm hq_ne1.symm, hB1q, cfg.h11]; ring
      have hB'12 : B' 1 2 = 0 := by
        rw [show B' 1 2 = cfg.B.realPivot p q 1 2 from rfl,
          realPivot_apply_ne _ hp_ne1.symm hq_ne2.symm, hB1q, cfg.h12]; ring
      have hB'20 : B' 2 0 = 1 := by
        rw [show B' 2 0 = cfg.B.realPivot p q 2 0 from rfl,
          realPivot_apply_ne _ hp_ne2.symm hq_ne0.symm, hB2q, cfg.h20]; ring
      have hB'21 : B' 2 1 = 0 := by
        rw [show B' 2 1 = cfg.B.realPivot p q 2 1 from rfl,
          realPivot_apply_ne _ hp_ne2.symm hq_ne1.symm, hB2q, cfg.h21]; ring
      have hB'22 : B' 2 2 = 1 := by
        rw [show B' 2 2 = cfg.B.realPivot p q 2 2 from rfl,
          realPivot_apply_ne _ hp_ne2.symm hq_ne2.symm, hB2q, cfg.h22]; ring
      let cfg' : ZeroCornerConfig A' :=
        ⟨B', hB'Sign, hB'Row, hB'Col, hB'00, hB'01, hB'02, hB'10, hB'11, hB'12, hB'20, hB'21, hB'22⟩
      let f' : Fin (k' + 1) → Fin (m + 2) := f ∘ a₀.succAbove
      let g' : Fin (k' + 1) → Fin (n + 2) := g ∘ b₀.succAbove
      have hf' : Injective f' := hf.comp Fin.succAbove_right_injective
      have hg' : Injective g' := hg.comp Fin.succAbove_right_injective
      have hf'_avoid : ∀ a, (f' a).succ ≠ p := fun a h ↦
        Fin.succAbove_ne a₀ a (hf (Fin.succ_injective _ h))
      have hg'_avoid : ∀ b, (g' b).succ ≠ q := fun b h ↦
        Fin.succAbove_ne b₀ b (hg (Fin.succ_injective _ h))
      have hM'_det : |((B'.submatrix Fin.succ Fin.succ).submatrix f' g').det| = 1 := by
        have hsub : (B'.submatrix Fin.succ Fin.succ).submatrix f' g' =
            B'.submatrix (Fin.succ ∘ f') (Fin.succ ∘ g') := rfl
        rw [hsub, show B' = cfg.B.realPivot p q from rfl,
          det_submatrix_realPivot_avoid cfg.B hsq (Fin.succ ∘ f') (Fin.succ ∘ g')
            hf'_avoid hg'_avoid]
        have hcons_f : Injective (Fin.cons p (Fin.succ ∘ f')) := fun i j hij ↦ by
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' => exact (hf'_avoid j' hij.symm).elim
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact (hf'_avoid i' hij).elim
            | succ j' => exact congrArg Fin.succ (hf' (Fin.succ_injective _ hij))
        have hcons_g : Injective (Fin.cons q (Fin.succ ∘ g')) := fun i j hij ↦ by
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' => exact (hg'_avoid j' hij.symm).elim
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact (hg'_avoid i' hij).elim
            | succ j' => exact congrArg Fin.succ (hg' (Fin.succ_injective _ hij))
        have hrf : Set.range (Fin.cons p (Fin.succ ∘ f')) = Set.range (Fin.succ ∘ f) := by
          ext x; simp only [Set.mem_range]; constructor
          · rintro ⟨i, rfl⟩
            cases i using Fin.cases with
            | zero => exact ⟨a₀, rfl⟩
            | succ i' => exact ⟨a₀.succAbove i', rfl⟩
          · rintro ⟨i, rfl⟩
            by_cases hi : i = a₀
            · exact ⟨0, by simp [hi, p]⟩
            · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hi
              exact ⟨i'.succ, by simp [f', hi']⟩
        have hrg : Set.range (Fin.cons q (Fin.succ ∘ g')) = Set.range (Fin.succ ∘ g) := by
          ext x; simp only [Set.mem_range]; constructor
          · rintro ⟨j, rfl⟩
            cases j using Fin.cases with
            | zero => exact ⟨b₀, rfl⟩
            | succ j' => exact ⟨b₀.succAbove j', rfl⟩
          · rintro ⟨j, rfl⟩
            by_cases hj : j = b₀
            · exact ⟨0, by simp [hj, q]⟩
            · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
              exact ⟨j'.succ, by simp [g', hj']⟩
        have habs := abs_det_submatrix_eq_of_range_eq cfg.B hcons_f hcons_g hrf hrg
        rw [abs_mul]
        have hbpq_abs : |cfg.B p q| = 1 := by
          rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]
        rw [hbpq_abs, one_mul, habs]
        exact hMdet
      have hN'_det : (B'.submatrix (Fin.cons 0 (Fin.succ ∘ f'))
          (Fin.cons 0 (Fin.succ ∘ g'))).det ≠ 0 := by
        have hfa : ∀ i : Fin (k' + 2),
            (Fin.cons (0 : Fin (m + 3)) (Fin.succ ∘ f') : Fin (k' + 2) → Fin (m + 3)) i ≠ p := by
          intro i
          cases i using Fin.cases with
          | zero => simp only [Fin.cons_zero]; exact hp_ne0.symm
          | succ i' => simp only [Fin.cons_succ]; exact hf'_avoid i'
        have hga : ∀ j : Fin (k' + 2),
            (Fin.cons (0 : Fin (n + 3)) (Fin.succ ∘ g') : Fin (k' + 2) → Fin (n + 3)) j ≠ q := by
          intro j
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero]; exact hq_ne0.symm
          | succ j' => simp only [Fin.cons_succ]; exact hg'_avoid j'
        rw [show B' = cfg.B.realPivot p q from rfl,
          det_submatrix_realPivot_avoid cfg.B hsq _ _ hfa hga]
        have hcons_f : Injective (Fin.cons p (Fin.cons 0 (Fin.succ ∘ f'))) := fun i j hij ↦ by
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' => exact (hfa j' hij.symm).elim
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact (hfa i' hij).elim
            | succ j' =>
              apply congrArg Fin.succ
              cases i' using Fin.cases <;> cases j' using Fin.cases
              · rfl
              · exact (Fin.succ_ne_zero _ hij.symm).elim
              · exact (Fin.succ_ne_zero _ hij).elim
              · exact congrArg Fin.succ (hf' (Fin.succ_injective _ hij))
        have hcons_g : Injective (Fin.cons q (Fin.cons 0 (Fin.succ ∘ g'))) := fun i j hij ↦ by
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' => exact (hga j' hij.symm).elim
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact (hga i' hij).elim
            | succ j' =>
              apply congrArg Fin.succ
              cases i' using Fin.cases <;> cases j' using Fin.cases
              · rfl
              · exact (Fin.succ_ne_zero _ hij.symm).elim
              · exact (Fin.succ_ne_zero _ hij).elim
              · exact congrArg Fin.succ (hg' (Fin.succ_injective _ hij))
        have hrf : Set.range (Fin.cons p (Fin.cons 0 (Fin.succ ∘ f'))) =
            Set.range (Fin.cons 0 (Fin.succ ∘ f)) := by
          ext x; simp only [Set.mem_range]; constructor
          · rintro ⟨i, rfl⟩
            cases i using Fin.cases with
            | zero => exact ⟨a₀.succ, rfl⟩
            | succ i' =>
              cases i' using Fin.cases with
              | zero => exact ⟨0, rfl⟩
              | succ i'' => exact ⟨(a₀.succAbove i'').succ, rfl⟩
          · rintro ⟨i, rfl⟩
            cases i using Fin.cases with
            | zero => exact ⟨1, rfl⟩
            | succ i' =>
              by_cases hi : i' = a₀
              · exact ⟨0, by simp [hi, p]⟩
              · obtain ⟨i'', hi''⟩ := Fin.exists_succAbove_eq hi
                exact ⟨i''.succ.succ, by simp [f', hi'']⟩
        have hrg : Set.range (Fin.cons q (Fin.cons 0 (Fin.succ ∘ g'))) =
            Set.range (Fin.cons 0 (Fin.succ ∘ g)) := by
          ext x; simp only [Set.mem_range]; constructor
          · rintro ⟨j, rfl⟩
            cases j using Fin.cases with
            | zero => exact ⟨b₀.succ, rfl⟩
            | succ j' =>
              cases j' using Fin.cases with
              | zero => exact ⟨0, rfl⟩
              | succ j'' => exact ⟨(b₀.succAbove j'').succ, rfl⟩
          · rintro ⟨j, rfl⟩
            cases j using Fin.cases with
            | zero => exact ⟨1, rfl⟩
            | succ j' =>
              by_cases hj : j' = b₀
              · exact ⟨0, by simp [hj, q]⟩
              · obtain ⟨j'', hj''⟩ := Fin.exists_succAbove_eq hj
                exact ⟨j''.succ.succ, by simp [g', hj'']⟩
        have habs := abs_det_submatrix_eq_of_range_eq cfg.B hcons_f hcons_g hrf hrg
        intro h0
        have hmul0 : cfg.B p q = 0 ∨
            (cfg.B.submatrix (Fin.cons p (Fin.cons 0 (Fin.succ ∘ f')))
              (Fin.cons q (Fin.cons 0 (Fin.succ ∘ g')))).det = 0 := mul_eq_zero.mp h0
        rcases hmul0 with h | h
        · exact hBpq h
        · rw [h, abs_zero] at habs
          exact hNdet (abs_eq_zero.mp habs.symm)
      have hA'row : ∀ a, A' (f' a).succ 1 = 0 ∧ A' (f' a).succ 2 = 0 := fun a ↦ by
        constructor
        · rw [show A' (f' a).succ 1 = A.binPivot p q (f' a).succ 1 from rfl,
            binPivot_apply_ne _ (hf'_avoid a) hq_ne1.symm]
          simp only [p, (hArow a₀).1, mul_zero, add_zero]
          exact (hArow (a₀.succAbove a)).1
        · rw [show A' (f' a).succ 2 = A.binPivot p q (f' a).succ 2 from rfl,
            binPivot_apply_ne _ (hf'_avoid a) hq_ne2.symm]
          simp only [p, (hArow a₀).2, mul_zero, add_zero]
          exact (hArow (a₀.succAbove a)).2
      have hA'col : ∀ b, A' 1 (g' b).succ = 0 ∧ A' 2 (g' b).succ = 0 := fun b ↦ by
        constructor
        · rw [show A' 1 (g' b).succ = A.binPivot p q 1 (g' b).succ from rfl,
            binPivot_apply_ne _ hp_ne1.symm (hg'_avoid b)]
          simp only [q, (hAcol b₀).1, zero_mul, add_zero]
          exact (hAcol (b₀.succAbove b)).1
        · rw [show A' 2 (g' b).succ = A.binPivot p q 2 (g' b).succ from rfl,
            binPivot_apply_ne _ hp_ne2.symm (hg'_avoid b)]
          simp only [q, (hAcol b₀).2, zero_mul, add_zero]
          exact (hAcol (b₀.succAbove b)).2
      exact ih (.trans heq (.pivot A p q hApq)) cfg' f' g' hf' hg'
        (fun a ↦ hf01 (a₀.succAbove a)) (fun b ↦ hg01 (b₀.succAbove b))
        hA'row hA'col hM'_det hN'_det

end ComponentHelpers

end Matrix

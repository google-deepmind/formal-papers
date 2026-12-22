/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.CamionSigning

/-!
# Uniqueness of Totally Unimodular Signings

This module proves Camion's uniqueness theorem for totally unimodular signings of binary matrices:
any two totally unimodular `{0, ±1}` signings `B₁, B₂` of the same binary matrix `A` differ by
multiplying rows and columns by `{±1}` signs, and the scaling is unique up to simultaneous global
negation on each connected component of the bipartite support graph of `A`.

## Main results

- `Matrix.BipAdj`, `Matrix.IsWalk`, `Matrix.walkProd`, `Matrix.BipReach`: bipartite support graph
  walks and edge-ratio products.
- `Matrix.tu_signing_unique`: any two TU signings of `A` differ by row/column sign scalings.
- `Matrix.sign_scaling_ratio_const_of_bipReach`: scaling uniqueness up to sign per connected
  component.
-/

@[expose] public section

open Set Function Matrix

namespace Matrix

section TUSigningUniqueness

variable {m n : Type*}

/-- Bipartite adjacency relation on `m ⊕ n` associated to a binary matrix `A : Matrix m n (ZMod 2)`:
row `i` is adjacent to column `j` if and only if `A i j = 1`. -/
def BipAdj (A : Matrix m n (ZMod 2)) : m ⊕ n → m ⊕ n → Prop
  | .inl i, .inr j => A i j = 1
  | .inr j, .inl i => A i j = 1
  | _, _ => False

@[simp] lemma bipAdj_inl_inr (A : Matrix m n (ZMod 2)) (i : m) (j : n) :
    BipAdj A (.inl i) (.inr j) ↔ A i j = 1 := Iff.rfl

@[simp] lemma bipAdj_inr_inl (A : Matrix m n (ZMod 2)) (j : n) (i : m) :
    BipAdj A (.inr j) (.inl i) ↔ A i j = 1 := Iff.rfl

@[simp] lemma bipAdj_inl_inl (A : Matrix m n (ZMod 2)) (i₁ i₂ : m) :
    ¬ BipAdj A (.inl i₁) (.inl i₂) := id

@[simp] lemma bipAdj_inr_inr (A : Matrix m n (ZMod 2)) (j₁ j₂ : n) :
    ¬ BipAdj A (.inr j₁) (.inr j₂) := id

lemma bipAdj_symm (A : Matrix m n (ZMod 2)) {u v : m ⊕ n} :
    BipAdj A u v ↔ BipAdj A v u := by
  cases u <;> cases v <;> simp

lemma bipAdj_irrefl (A : Matrix m n (ZMod 2)) (u : m ⊕ n) : ¬ BipAdj A u u := by
  cases u <;> simp

lemma bipAdj_isLeft_ne (A : Matrix m n (ZMod 2)) {u v : m ⊕ n} (h : BipAdj A u v) :
    u.isLeft ≠ v.isLeft := by
  cases u <;> cases v <;> simp at h ⊢

/-- `IsWalk R L` means every consecutive pair of elements in `L` satisfies `R`. -/
def IsWalk {V : Type*} (R : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => R u v ∧ IsWalk R (v :: rest)

/-- Product of edge weights `w` along consecutive pairs of a list `L`. -/
def walkProd {V : Type*} (w : V → V → ℤ) : List V → ℤ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => w u v * walkProd w (v :: rest)

lemma isWalk_iff_getElem {V : Type*} {R : V → V → Prop} :
    ∀ L : List V, IsWalk R L ↔ ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1]
  | [] => by simp [IsWalk]
  | [_] => by simp [IsWalk]
  | u :: v :: rest => by
    rw [IsWalk, isWalk_iff_getElem (v :: rest)]
    constructor
    · rintro ⟨huv, hrest⟩ i hi
      cases i with
      | zero => exact huv
      | succ k => exact hrest k (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun k hk ↦ h (k + 1) (by simpa using hk)⟩

lemma walkProd_append_cons {V : Type*} (w : V → V → ℤ) (L₁ : List V) (v : V) (L₂ : List V) :
    walkProd w (L₁ ++ v :: L₂) = walkProd w (L₁ ++ [v]) * walkProd w (v :: L₂) := by
  induction L₁ with
  | nil => simp [walkProd]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkProd]
    | cons b rest' =>
      simp only [List.cons_append, walkProd] at ih ⊢
      rw [ih, mul_assoc]

lemma walkProd_append_nonempty {V : Type*} (w : V → V → ℤ) :
    ∀ (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      walkProd w (L₁ ++ L₂) =
        walkProd w L₁ * w (L₁.getLast h₁) (L₂.head h₂) * walkProd w L₂
  | [], _, h₁, _ => (h₁ rfl).elim
  | _, [], _, h₂ => (h₂ rfl).elim
  | [a], b :: L₂, _, _ => by simp [walkProd]
  | a :: b :: rest, c :: L₂, _, _ => by
    have ih := walkProd_append_nonempty w (b :: rest) (c :: L₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
    simp only [List.cons_append, walkProd, List.getLast_cons (List.cons_ne_nil _ _),
      List.head_cons] at ih ⊢
    rw [ih]; ring

lemma isWalk_append_nonempty {V : Type*} {R : V → V → Prop} :
    ∀ (L₁ L₂ : List V) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      IsWalk R (L₁ ++ L₂) ↔
        IsWalk R L₁ ∧ R (L₁.getLast h₁) (L₂.head h₂) ∧ IsWalk R L₂
  | [], _, h₁, _ => (h₁ rfl).elim
  | _, [], _, h₂ => (h₂ rfl).elim
  | [a], b :: L₂, _, _ => by simp [IsWalk]
  | a :: b :: rest, c :: L₂, _, _ => by
    have ih := isWalk_append_nonempty (R := R) (b :: rest) (c :: L₂) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _)
    simp only [List.cons_append, IsWalk, List.getLast_cons (List.cons_ne_nil _ _),
      List.head_cons] at ih ⊢
    rw [ih]; tauto

lemma isWalk_reverse {V : Type*} {R : V → V → Prop} (hsym : ∀ x y, R x y → R y x) :
    ∀ {L : List V}, IsWalk R L → IsWalk R L.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := isWalk_reverse hsym hrest
    rw [List.reverse_cons]
    have hne : (b :: rest).reverse ≠ [] := by simp
    rw [isWalk_append_nonempty _ _ hne (List.cons_ne_nil _ _)]
    refine ⟨ih, ?_, trivial⟩
    simpa [List.getLast_reverse] using hsym a b hab

lemma walkProd_reverse {V : Type*} {w : V → V → ℤ} (hsym : ∀ x y, w x y = w y x) :
    ∀ L : List V, walkProd w L.reverse = walkProd w L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := walkProd_reverse hsym (b :: rest)
    rw [List.reverse_cons]
    have hne : (b :: rest).reverse ≠ [] := by simp
    rw [walkProd_append_nonempty w _ _ hne (List.cons_ne_nil _ _)]
    simp only [List.getLast_reverse, List.head_cons, walkProd, mul_one, ih, hsym b a]
    ring

lemma walkProd_sq_eq_one {V : Type*} {R : V → V → Prop} {w : V → V → ℤ}
    (hw : ∀ x y, R x y → w x y * w x y = 1) :
    ∀ {L : List V}, IsWalk R L → walkProd w L * walkProd w L = 1
  | [], _ => by simp [walkProd]
  | [_], _ => by simp [walkProd]
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have h1 := hw a b hab
    have h2 := walkProd_sq_eq_one hw hrest
    simp only [walkProd]
    calc
      w a b * walkProd w (b :: rest) * (w a b * walkProd w (b :: rest)) =
          (w a b * w a b) * (walkProd w (b :: rest) * walkProd w (b :: rest)) := by ring
      _ = 1 := by rw [h1, h2, mul_one]

lemma walkProd_take_drop {V : Type*} (w : V → V → ℤ) (L : List V) {a : ℕ} (ha : a < L.length) :
    walkProd w L = walkProd w (L.take (a + 1)) * walkProd w (L.drop a) := by
  have h1 : L = L.take a ++ L[a] :: L.drop (a + 1) := by
    rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]
  have h2 : L.take (a + 1) = L.take a ++ [L[a]] := List.take_succ_eq_append_getElem ha
  have h3 : L.drop a = L[a] :: L.drop (a + 1) := List.drop_eq_getElem_cons ha
  conv_lhs => rw [h1]
  rw [walkProd_append_cons, ← h2, ← h3]

/-- Determinant of a bidiagonal cyclic matrix (the submatrix induced by a chordless cycle of
length `2(k + 2)`). -/
private lemma det_chordless_cycle {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ)
    (hsupp : ∀ i j : Fin (k + 2), M i j ≠ 0 → j = i ∨ j + 1 = i) :
    M.det = (∏ i : Fin (k + 2), M i i) +
      (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2))) : ℤ) *
        ∏ i : Fin (k + 2), M (i + 1) i := by
  let shift : Equiv.Perm (Fin (k + 2)) := Equiv.addRight (1 : Fin (k + 2))
  have hshift_ne : shift ≠ 1 := fun h ↦ by
    have h0 : shift 0 = (1 : Equiv.Perm (Fin (k + 2))) 0 := congrArg (fun f ↦ f 0) h
    simp only [shift, Equiv.coe_addRight, zero_add, Equiv.Perm.coe_one, id_eq] at h0
    exact Fin.zero_ne_one h0.symm
  rw [det_apply']
  have hzero : ∀ σ : Equiv.Perm (Fin (k + 2)), σ ≠ 1 → σ ≠ shift →
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin (k + 2), M (σ i) i = 0 := by
    intro σ hσ1 hσs
    suffices hprod : ∏ i : Fin (k + 2), M (σ i) i = 0 by simp [hprod]
    by_contra hne
    have hall : ∀ i : Fin (k + 2), σ i = i ∨ σ i = i + 1 := fun i ↦ by
      have hi : M (σ i) i ≠ 0 := fun hz ↦
        hne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      rcases hsupp (σ i) i hi with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    by_cases hfix : ∃ i₀ : Fin (k + 2), σ i₀ = i₀
    · obtain ⟨i₀, hi₀⟩ := hfix
      have hstep : ∀ d : ℕ, σ (i₀ - d • (1 : Fin (k + 2))) = i₀ - d • (1 : Fin (k + 2)) := by
        intro d
        induction d with
        | zero => simpa using hi₀
        | succ d ih =>
          let x : Fin (k + 2) := i₀ - d • (1 : Fin (k + 2))
          let y : Fin (k + 2) := i₀ - (d + 1) • (1 : Fin (k + 2))
          have hyx : y + 1 = x := by
            simp only [x, y, add_nsmul, one_nsmul]; abel
          have hy_ne_x : y ≠ x := fun h ↦ by
            have : (1 : Fin (k + 2)) = 0 := by
              have h1 := hyx; rw [h] at h1; exact add_left_cancel (h1.trans (add_zero x).symm)
            exact Fin.zero_ne_one this.symm
          rcases hall y with h | h
          · exact h
          · rw [hyx] at h
            exact (hy_ne_x (σ.injective (h.trans ih.symm))).elim
      apply hσ1
      refine Equiv.ext fun j ↦ ?_
      have hj := hstep (i₀ - j).val
      have hcast : (i₀ - j).val • (1 : Fin (k + 2)) = i₀ - j := by
        have hns : ∀ a : ℕ, (a • (1 : Fin (k + 2))).val = a % (k + 2) := fun a ↦ by
          induction a with
          | zero => simp
          | succ a iha =>
            rw [add_nsmul, one_nsmul, Fin.val_add, iha]
            simp [Nat.add_mod]
        apply Fin.ext
        rw [hns, Nat.mod_eq_of_lt (i₀ - j).isLt]
      rw [hcast, sub_sub_cancel] at hj
      exact hj
    · push Not at hfix
      apply hσs
      refine Equiv.ext fun j ↦ ?_
      exact (hall j).resolve_left (hfix j)
  refine (Finset.sum_eq_add (1 : Equiv.Perm (Fin (k + 2))) shift hshift_ne.symm
    (fun σ _ ⟨h1, hs⟩ ↦ by simpa using hzero σ h1 hs)
    (fun h ↦ (h (Finset.mem_univ _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
  simp [shift]

private lemma chordless_cycle_prod_eq {k : ℕ} {M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ}
    (hTU : M.IsTotallyUnimodular)
    (hdiag : ∀ i : Fin (k + 2), M i i ≠ 0)
    (hsub : ∀ i : Fin (k + 2), M (i + 1) i ≠ 0)
    (hsupp : ∀ i j : Fin (k + 2), M i j ≠ 0 → j = i ∨ j + 1 = i) :
    (∏ i : Fin (k + 2), M i i) * (∏ i : Fin (k + 2), M (i + 1) i) =
      -(Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2))) : ℤ) := by
  have hdet := det_chordless_cycle M hsupp
  have hdet_tu : M.det = 0 ∨ M.det = 1 ∨ M.det = -1 :=
    (mem_signRange_iff _).mp (by
      have h := (isTotallyUnimodular_iff M).mp hTU (k + 2) id id
      simpa [submatrix_id_id] using h)
  have hp1_sq : (∏ i : Fin (k + 2), M i i) * (∏ i : Fin (k + 2), M i i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hTU.isSignMatrix.sq_eq_one_of_ne_zero (hdiag i)
  have hp2_sq : (∏ i : Fin (k + 2), M (i + 1) i) * (∏ i : Fin (k + 2), M (i + 1) i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hTU.isSignMatrix.sq_eq_one_of_ne_zero (hsub i)
  set p1 := ∏ i : Fin (k + 2), M i i
  set p2 := ∏ i : Fin (k + 2), M (i + 1) i
  set s := (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2))) : ℤ)
  have hs_pm : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2)))) with h | h <;>
      simp [s, h]
  rcases mul_self_eq_one_iff.mp hp1_sq with h1 | h1 <;>
    rcases mul_self_eq_one_iff.mp hp2_sq with h2 | h2 <;>
    rcases hs_pm with h3 | h3 <;>
    simp [h1, h2, h3] at hdet ⊢ <;> omega

/-- Edge sign ratio between two signings `B₁, B₂` of the same binary matrix `A`. -/
def edgeRatio (B₁ B₂ : Matrix m n ℤ) : m ⊕ n → m ⊕ n → ℤ
  | .inl i, .inr j => B₁ i j * B₂ i j
  | .inr j, .inl i => B₁ i j * B₂ i j
  | _, _ => 0

lemma edgeRatio_symm (B₁ B₂ : Matrix m n ℤ) (u v : m ⊕ n) :
    edgeRatio B₁ B₂ u v = edgeRatio B₁ B₂ v u := by
  cases u <;> cases v <;> rfl

lemma edgeRatio_sq_eq_one {A : Matrix m n (ZMod 2)} {B₁ B₂ : Matrix m n ℤ}
    (hS₁ : B₁.IsSigning A) (hS₂ : B₂.IsSigning A) {u v : m ⊕ n} (h : BipAdj A u v) :
    edgeRatio B₁ B₂ u v * edgeRatio B₁ B₂ u v = 1 := by
  cases u with
  | inl i =>
    cases v with
    | inl _ => exact h.elim
    | inr j =>
      have h1 := hS₁.1.sq_eq_one_of_ne_zero ((hS₁.ne_zero_iff i j).mpr h)
      have h2 := hS₂.1.sq_eq_one_of_ne_zero ((hS₂.ne_zero_iff i j).mpr h)
      simp only [edgeRatio]
      calc B₁ i j * B₂ i j * (B₁ i j * B₂ i j) = (B₁ i j * B₁ i j) * (B₂ i j * B₂ i j) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
  | inr j =>
    cases v with
    | inr _ => exact h.elim
    | inl i =>
      have h1 := hS₁.1.sq_eq_one_of_ne_zero ((hS₁.ne_zero_iff i j).mpr h)
      have h2 := hS₂.1.sq_eq_one_of_ne_zero ((hS₂.ne_zero_iff i j).mpr h)
      simp only [edgeRatio]
      calc B₁ i j * B₂ i j * (B₁ i j * B₂ i j) = (B₁ i j * B₁ i j) * (B₂ i j * B₂ i j) := by ring
        _ = 1 := by rw [h1, h2, mul_one]

private lemma walkProd_eq_prod_fin {V : Type*} (w : V → V → ℤ) :
    ∀ (L : List V) (hL : 1 ≤ L.length),
      walkProd w L = ∏ i : Fin (L.length - 1),
        w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))
  | [], hL => by simp at hL
  | [_], _ => by simp [walkProd]
  | a :: b :: rest, _ => by
    have ih := walkProd_eq_prod_fin w (b :: rest) (by simp)
    change w a b * walkProd w (b :: rest) =
      ∏ i : Fin (rest.length + 1),
        w ((a :: b :: rest)[i.val]'(by dsimp; omega)) ((a :: b :: rest)[i.val +
            1]'(by dsimp; omega))
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, zero_add, List.getElem_cons_succ,
      Fin.val_succ]
    congr 1

private lemma isLeft_xor_step {A : Matrix m n (ZMod 2)} {L : List (m ⊕ n)}
    (hW : IsWalk (BipAdj A) L) :
    ∀ (k : ℕ) (hk : k < L.length),
      L[k].isLeft =
        (if Even k then (L[0]'(by omega)).isLeft else !(L[0]'(by omega)).isLeft) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hstep := (isWalk_iff_getElem L).mp hW k hk
    have hne := bipAdj_isLeft_ne A hstep
    have hprev := ih (by omega)
    by_cases he : Even k
    · have ho : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [he, ↓reduceIte] at hprev
      simp only [ho, ↓reduceIte]
      cases h0 : (L[0]'(by omega)).isLeft <;> cases h1 : L[k + 1].isLeft <;>
        simp_all
    · have he' : Even (k + 1) := Nat.even_add_one.mpr he
      simp only [he, ↓reduceIte] at hprev
      simp only [he', ↓reduceIte]
      cases h0 : (L[0]'(by omega)).isLeft <;> cases h1 : L[k + 1].isLeft <;>
        simp_all

/-- Core chordless-cycle case: a chordless simple cycle starting with a row vertex has
`edgeRatio` product equal to `1`. -/
private lemma walkProd_chordless_cycle_isLeft {A : Matrix m n (ZMod 2)} {B₁ B₂ : Matrix m n ℤ}
    (hTU₁ : B₁.IsTotallyUnimodular) (hS₁ : B₁.IsSigning A)
    (hTU₂ : B₂.IsTotallyUnimodular) (hS₂ : B₂.IsSigning A)
    {k : ℕ} (L : List (m ⊕ n)) (hlen : L.length = 2 * (k + 2) + 1)
    (hW : IsWalk (BipAdj A) L)
    (hclosed : L[0]'(by omega) = L[2 * (k + 2)]'(by omega))
    (hleft0 : (L[0]'(by omega)).isLeft = true)
    (hchord : ∀ (a b : ℕ) (ha : a < b) (hb : b < 2 * (k + 2)),
      BipAdj A (L[a]'(by omega)) (L[b]'(by omega)) →
        b = a + 1 ∨ (a = 0 ∧ b = 2 * (k + 2) - 1)) :
    walkProd (edgeRatio B₁ B₂) L = 1 := by
  have heven_left : ∀ i : Fin (k + 2), ∃ r : m, L[2 * i.val]'(by omega) = .inl r := fun i ↦ by
    have h := isLeft_xor_step hW (2 * i.val) (by omega)
    simp only [even_two_mul, ↓reduceIte, hleft0] at h
    cases hx : L[2 * i.val]'(by omega) with
    | inl r => exact ⟨r, rfl⟩
    | inr _ => simp [hx] at h
  have hodd_right : ∀ j : Fin (k + 2), ∃ c : n, L[2 * j.val + 1]'(by omega) = .inr c := fun j ↦ by
    have h := isLeft_xor_step hW (2 * j.val + 1) (by omega)
    have hodd : ¬ Even (2 * j.val + 1) := by
      rw [Nat.even_add_one, not_not]; exact even_two_mul _
    simp only [hodd, ↓reduceIte, hleft0, Bool.not_true] at h
    cases hx : L[2 * j.val + 1]'(by omega) with
    | inl _ => simp [hx] at h
    | inr c => exact ⟨c, rfl⟩
  let r : Fin (k + 2) → m := fun i ↦ Classical.choose (heven_left i)
  let c : Fin (k + 2) → n := fun j ↦ Classical.choose (hodd_right j)
  have hr : ∀ i : Fin (k + 2), L[2 * i.val]'(by omega) = .inl (r i) := fun i ↦
    Classical.choose_spec (heven_left i)
  have hc : ∀ j : Fin (k + 2), L[2 * j.val + 1]'(by omega) = .inr (c j) := fun j ↦
    Classical.choose_spec (hodd_right j)
  have hnext : ∀ i : Fin (k + 2), L[2 * i.val + 2]'(by omega) = .inl (r (i + 1)) := by
    intro i
    by_cases hlast : i.val + 1 < k + 2
    · have hval : (i + 1).val = i.val + 1 :=
        Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp; omega))
      have hidx : 2 * i.val + 2 = 2 * (i + 1).val := by omega
      simpa [hidx] using hr (i + 1)
    · have hlast' : i.val = k + 1 := by omega
      have h0 : i + 1 = 0 := by ext; simp [Fin.val_add, hlast']
      have hidx : 2 * i.val + 2 = 2 * (k + 2) := by omega
      have h1 : L[2 * i.val + 2]'(by omega) = L[0]'(by omega) := by
        simpa [hidx] using hclosed.symm
      rw [h1, h0]
      simpa using hr 0
  have hAdiag : ∀ i : Fin (k + 2), A (r i) (c i) = 1 := fun i ↦ by
    have h := (isWalk_iff_getElem L).mp hW (2 * i.val) (by omega)
    rw [hr i, hc i] at h
    exact h
  have hAsub : ∀ i : Fin (k + 2), A (r (i + 1)) (c i) = 1 := fun i ↦ by
    have h := (isWalk_iff_getElem L).mp hW (2 * i.val + 1) (by omega)
    rw [hc i, hnext i] at h
    exact h
  have hAsupp : ∀ i j : Fin (k + 2), A (r i) (c j) = 1 → j = i ∨ j + 1 = i := by
    intro i j hij
    have hadj : BipAdj A (L[2 * i.val]'(by omega)) (L[2 * j.val + 1]'(by omega)) := by
      rw [hr i, hc j]; exact hij
    by_cases hlt : 2 * i.val < 2 * j.val + 1
    · rcases hchord (2 * i.val) (2 * j.val + 1) hlt (by omega) hadj with h | ⟨h1, h2⟩
      · left; ext; omega
      · right; ext
        have hi0 : i.val = 0 := by omega
        have hj1 : j.val = k + 1 := by omega
        simp [Fin.val_add, hi0, hj1]
    · have hlt' : 2 * j.val + 1 < 2 * i.val := by omega
      rcases hchord (2 * j.val + 1) (2 * i.val) hlt' (by omega)
          ((bipAdj_symm A).mp hadj) with h | ⟨h1, _⟩
      · right; ext
        have hltj : j < Fin.last (k + 1) := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.val_add_one_of_lt hltj]; omega
      · omega
  have hprod_B : ∀ {B : Matrix m n ℤ}, B.IsTotallyUnimodular → B.IsSigning A →
      (∏ i : Fin (k + 2), B (r i) (c i)) * (∏ i : Fin (k + 2), B (r (i + 1)) (c i)) =
        -(Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2))) : ℤ) := by
    intro B hTU hS
    exact chordless_cycle_prod_eq (hTU.submatrix r c)
      (fun i ↦ (hS.ne_zero_iff (r i) (c i)).mpr (hAdiag i))
      (fun i ↦ (hS.ne_zero_iff (r (i + 1)) (c i)).mpr (hAsub i))
      (fun i j h ↦ hAsupp i j ((hS.ne_zero_iff (r i) (c j)).mp h))
  have hwp : walkProd (edgeRatio B₁ B₂) L =
      (∏ i : Fin (k + 2), edgeRatio B₁ B₂ (.inl (r i)) (.inr (c i))) *
        (∏ i : Fin (k + 2), edgeRatio B₁ B₂ (.inr (c i)) (.inl (r (i + 1)))) := by
    rw [walkProd_eq_prod_fin _ L (by omega)]
    let w := edgeRatio B₁ B₂
    have hsplit : ∀ t : ℕ, (ht : t ≤ k + 2) →
        (∏ i : Fin (2 * t), w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) =
          (∏ i : Fin t, w (L[2 * i.val]'(by omega)) (L[2 * i.val + 1]'(by omega))) *
          (∏ i : Fin t, w (L[2 * i.val + 1]'(by omega)) (L[2 * i.val + 2]'(by omega))) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hLprod : (∏ i : Fin (2 * (t + 1)),
            w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) =
            (∏ i : Fin (2 * t), w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) *
            w (L[2 * t]'(by omega)) (L[2 * t + 1]'(by omega)) *
            w (L[2 * t + 1]'(by omega)) (L[2 * t + 2]'(by omega)) := by
          have hcast : ∀ n₁ n₂ (heq : n₁ = n₂) (f : ∀ i : ℕ, i < n₂ → ℤ),
              (∏ i : Fin n₁, f i.val (by omega)) = ∏ i : Fin n₂, f i.val i.isLt := by
            intro n₁ n₂ heq; subst heq; intro f; rfl
          rw [hcast (2 * (t + 1)) ((2 * t + 1) + 1) h2 (fun i hi ↦
            w (L[i]'(by omega)) (L[i + 1]'(by omega)))]
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          simp [mul_assoc]
        rw [hLprod, ih (by omega)]
        simp only [Fin.val_castSucc, Fin.val_last]
        ring
    have hlen' : L.length - 1 = 2 * (k + 2) := by omega
    have hcast : (∏ i : Fin (L.length - 1), w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) =
        ∏ i : Fin (2 * (k + 2)), w (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) := by
      generalize_proofs hp1 hp2 hp3 hp4
      refine Finset.prod_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcast, hsplit (k + 2) le_rfl]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hr i, hc i]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hc i, hnext i]
  rw [hwp]
  simp only [edgeRatio, Finset.prod_mul_distrib]
  have h1 := hprod_B hTU₁ hS₁
  have h2 := hprod_B hTU₂ hS₂
  set s := (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2))) : ℤ)
  have hs_sq : s * s = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 2)))) with h | h <;>
      simp [s, h]
  calc
    (∏ i, B₁ (r i) (c i)) * (∏ i, B₂ (r i) (c i)) *
        ((∏ i, B₁ (r (i + 1)) (c i)) * (∏ i, B₂ (r (i + 1)) (c i))) =
      ((∏ i, B₁ (r i) (c i)) * (∏ i, B₁ (r (i + 1)) (c i))) *
        ((∏ i, B₂ (r i) (c i)) * (∏ i, B₂ (r (i + 1)) (c i))) := by ring
    _ = (-s) * (-s) := by rw [h1, h2]
    _ = s * s := by ring
    _ = 1 := hs_sq

/-- Every closed walk in `BipAdj A` has `edgeRatio B₁ B₂` product equal to `1`. -/
private lemma walkProd_closed_eq_one {A : Matrix m n (ZMod 2)} {B₁ B₂ : Matrix m n ℤ}
    (hTU₁ : B₁.IsTotallyUnimodular) (hS₁ : B₁.IsSigning A)
    (hTU₂ : B₂.IsTotallyUnimodular) (hS₂ : B₂.IsSigning A) :
    ∀ (len : ℕ) (L : List (m ⊕ n)) (_ : L.length = len) (hge : 2 ≤ L.length),
      IsWalk (BipAdj A) L → L[0]'(by omega) = L[L.length - 1]'(by omega) →
      walkProd (edgeRatio B₁ B₂) L = 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro L hlen hge hW hclosed
    let w := edgeRatio B₁ B₂
    by_cases h2 : L.length = 2
    · exfalso
      have hadj := (isWalk_iff_getElem L).mp hW 0 (by omega)
      have heq : L[0]'(by omega) = L[1]'(by omega) := by simpa [h2] using hclosed
      rw [heq] at hadj
      exact bipAdj_irrefl A _ hadj
    by_cases h3 : L.length = 3
    · rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · simp at h3
      · simp at h3
      · simp at h3
      · have hca : a = c := by simpa using hclosed
        subst hca
        simp only [IsWalk] at hW
        have hsq := edgeRatio_sq_eq_one hS₁ hS₂ hW.1
        simpa [walkProd, w, edgeRatio_symm B₁ B₂ b a] using hsq
      · simp at h3
    have hMge : 3 ≤ L.length - 1 := by omega
    by_cases hdup : ∃ (a b : ℕ) (hab : a < b) (hb : b < L.length - 1),
        L[a]'(by omega) = L[b]'(by omega)
    · obtain ⟨a, b, hab, hb, heq⟩ := hdup
      let Lmid : List (m ⊕ n) := (L.drop a).take (b - a + 1)
      let Lout : List (m ⊕ n) := L.take a ++ L.drop b
      have hmid_len : Lmid.length = b - a + 1 := by simp [Lmid]; omega
      have hout_len : Lout.length = a + (L.length - b) := by simp [Lout]; omega
      have hmid_walk : IsWalk (BipAdj A) Lmid := by
        rw [isWalk_iff_getElem]
        intro i hi
        simp only [Lmid, List.getElem_take, List.getElem_drop]
        have h := (isWalk_iff_getElem L).mp hW (a + i) (by omega)
        simpa [Nat.add_assoc] using h
      have hmid_closed : Lmid[0]'(by omega) = Lmid[Lmid.length - 1]'(by omega) := by
        simp only [Lmid, List.getElem_take, List.getElem_drop, Nat.add_zero]
        convert heq using 2
        rw [hmid_len]; omega
      have hout_walk : IsWalk (BipAdj A) Lout := by
        by_cases ha0 : a = 0
        · subst ha0
          simp only [Lout, List.take_zero, List.nil_append]
          rw [isWalk_iff_getElem]
          intro i hi
          simp only [List.getElem_drop]
          have h := (isWalk_iff_getElem L).mp hW (b + i) (by simp at hi; omega)
          simpa [Nat.add_assoc] using h
        · have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
          have htake_ne : L.take a ≠ [] := by simp [ha0, hLne]
          have hdrop_ne : L.drop b ≠ [] := by simp; omega
          rw [isWalk_append_nonempty _ _ htake_ne hdrop_ne]
          refine ⟨?_, ?_, ?_⟩
          · rw [isWalk_iff_getElem]; intro i hi
            simp only [List.getElem_take]
            exact (isWalk_iff_getElem L).mp hW i (by simp at hi; omega)
          · have hlast : (L.take a).getLast htake_ne = L[a - 1]'(by omega) := by
              rw [List.getLast_eq_getElem]; simp only [List.getElem_take, List.length_take]
              congr 1; omega
            have hhead : (L.drop b).head hdrop_ne = L[b]'(by omega) := by
              rw [List.head_eq_getElem]; simp [List.getElem_drop]
            rw [hlast, hhead, ← heq]
            have h := (isWalk_iff_getElem L).mp hW (a - 1) (by omega)
            have ha1 : a - 1 + 1 = a := by omega
            simpa [ha1] using h
          · rw [isWalk_iff_getElem]; intro i hi
            simp only [List.getElem_drop]
            have h := (isWalk_iff_getElem L).mp hW (b + i) (by simp at hi; omega)
            simpa [Nat.add_assoc] using h
      have hout_closed : Lout[0]'(by omega) = Lout[Lout.length - 1]'(by omega) := by
        have h0 : Lout[0]'(by omega) = L[0]'(by omega) := by
          by_cases ha0 : a = 0
          · subst ha0; simp [Lout, heq]
          · have hlt : 0 < (L.take a).length := by simp; omega
            simp only [Lout, List.getElem_append_left hlt, List.getElem_take]
        have hlast : Lout[Lout.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
          have hidx : (L.take a).length ≤ Lout.length - 1 := by simp; omega
          simp only [Lout, List.getElem_append_right hidx, List.getElem_drop, List.length_take]
          congr 1; rw [hout_len]; omega
        rw [h0, hlast, hclosed]
      have hprod_split : walkProd w L = walkProd w Lmid * walkProd w Lout := by
        have hstep1 := walkProd_take_drop w L (a := a) (by omega)
        have hstep2 := walkProd_take_drop w (L.drop a) (a := b - a) (by simp; omega)
        have hdrop_eq : (L.drop a).drop (b - a) = L.drop b := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop_eq] at hstep2
        have hout_eq : walkProd w Lout = walkProd w (L.take (a + 1)) * walkProd w (L.drop b) := by
          have hdb : L.drop b = L[b]'(by omega) :: L.drop (b + 1) :=
            List.drop_eq_getElem_cons (by omega)
          have hta : L.take (a + 1) = L.take a ++ [L[a]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          simp only [Lout]
          rw [hdb, walkProd_append_cons]
          have hfirst : L.take a ++ [L[b]'(by omega)] = L.take (a + 1) := by
            rw [← heq, ← hta]
          rw [hfirst, ← hdb]
        rw [hstep1, hstep2, hout_eq]
        ring
      have hmid_one := ih Lmid.length (by omega) Lmid rfl (by omega) hmid_walk hmid_closed
      have hout_one := ih Lout.length (by omega) Lout rfl (by omega) hout_walk hout_closed
      rw [hprod_split, hmid_one, hout_one, mul_one]
    by_cases hchord : ∃ (a b : ℕ) (hab : a < b) (hb : b < L.length - 1),
        BipAdj A (L[a]'(by omega)) (L[b]'(by omega)) ∧
          ¬ (b = a + 1 ∨ (a = 0 ∧ b = L.length - 1 - 1))
    · obtain ⟨a, b, hab, hb, hadj, hnotadj⟩ := hchord
      let Lmid : List (m ⊕ n) := (L.drop a).take (b - a + 1)
      let L1 : List (m ⊕ n) := Lmid ++ [L[a]'(by omega)]
      let L2 : List (m ⊕ n) := L.take (a + 1) ++ L.drop b
      have hmid_len : Lmid.length = b - a + 1 := by simp [Lmid]; omega
      have h1_len : L1.length = b - a + 2 := by simp [L1, hmid_len]
      have h2_len : L2.length = a + 1 + (L.length - b) := by simp [L2]; omega
      have hmid_walk : IsWalk (BipAdj A) Lmid := by
        rw [isWalk_iff_getElem]; intro i hi
        simp only [Lmid, List.getElem_take, List.getElem_drop]
        have h := (isWalk_iff_getElem L).mp hW (a + i) (by omega)
        simpa [Nat.add_assoc] using h
      have hmid_ne : Lmid ≠ [] := by intro h; simp [h] at hmid_len
      have hmid_last : Lmid.getLast hmid_ne = L[b]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp only [Lmid, List.getElem_take, List.getElem_drop]
        congr 1; rw [hmid_len]; omega
      have h1_walk : IsWalk (BipAdj A) L1 := by
        rw [isWalk_append_nonempty _ _ hmid_ne (List.cons_ne_nil _ _), hmid_last]
        exact ⟨hmid_walk, (bipAdj_symm A).mp hadj, trivial⟩
      have h1_closed : L1[0]'(by omega) = L1[L1.length - 1]'(by omega) := by
        have h0 : L1[0]'(by omega) = L[a]'(by omega) := by
          simp [L1, Lmid, List.getElem_append_left, hmid_len]
        have hlast : L1[L1.length - 1]'(by omega) = L[a]'(by omega) := by
          simp [L1, hmid_len]
        rw [h0, hlast]
      have hta_ne : L.take (a + 1) ≠ [] := by
        simp [List.ne_nil_of_length_pos (by omega : 0 < L.length)]
      have hdb_ne : L.drop b ≠ [] := by simp; omega
      have h2_walk : IsWalk (BipAdj A) L2 := by
        rw [isWalk_append_nonempty _ _ hta_ne hdb_ne]
        refine ⟨?_, ?_, ?_⟩
        · rw [isWalk_iff_getElem]; intro i hi
          simp only [List.getElem_take]
          exact (isWalk_iff_getElem L).mp hW i (by simp at hi; omega)
        · have hlast : (L.take (a + 1)).getLast hta_ne = L[a]'(by omega) := by
            rw [List.getLast_eq_getElem]; simp [List.getElem_take]; congr 1; omega
          have hhead : (L.drop b).head hdb_ne = L[b]'(by omega) := by
            rw [List.head_eq_getElem]; simp [List.getElem_drop]
          rw [hlast, hhead]; exact hadj
        · rw [isWalk_iff_getElem]; intro i hi
          simp only [List.getElem_drop]
          have h := (isWalk_iff_getElem L).mp hW (b + i) (by simp at hi; omega)
          simpa [Nat.add_assoc] using h
      have h2_closed : L2[0]'(by omega) = L2[L2.length - 1]'(by omega) := by
        have h0 : L2[0]'(by omega) = L[0]'(by omega) := by
          have hlt : 0 < (L.take (a + 1)).length := by simp; omega
          simp only [L2, List.getElem_append_left hlt, List.getElem_take]
        have hlast : L2[L2.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
          have hge' : (L.take (a + 1)).length ≤ L2.length - 1 := by simp; omega
          simp only [L2, List.getElem_append_right hge', List.getElem_drop, List.length_take]
          congr 1; rw [h2_len]; omega
        rw [h0, hlast, hclosed]
      have h1_one := ih L1.length (by omega) L1 rfl (by omega) h1_walk h1_closed
      have h2_one := ih L2.length (by omega) L2 rfl (by omega) h2_walk h2_closed
      have hprod1 : walkProd w L1 = walkProd w Lmid * w (L[b]'(by omega)) (L[a]'(by omega)) := by
        simp only [L1]
        rw [walkProd_append_nonempty w _ _ hmid_ne (List.cons_ne_nil _ _), hmid_last]
        simp [walkProd]
      have hprod2 : walkProd w L2 =
          walkProd w (L.take (a + 1)) * w (L[a]'(by omega)) (L[b]'(by omega)) *
            walkProd w (L.drop b) := by
        simp only [L2]
        rw [walkProd_append_nonempty w _ _ hta_ne hdb_ne]
        have hlast : (L.take (a + 1)).getLast hta_ne = L[a]'(by omega) := by
          rw [List.getLast_eq_getElem]; simp [List.getElem_take]; congr 1; omega
        have hhead : (L.drop b).head hdb_ne = L[b]'(by omega) := by
          rw [List.head_eq_getElem]; simp [List.getElem_drop]
        rw [hlast, hhead]
      have hprodL : walkProd w L =
          walkProd w (L.take (a + 1)) * walkProd w Lmid * walkProd w (L.drop b) := by
        have hstep1 := walkProd_take_drop w L (a := a) (by omega)
        have hstep2 := walkProd_take_drop w (L.drop a) (a := b - a) (by simp; omega)
        have hdrop_eq : (L.drop a).drop (b - a) = L.drop b := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop_eq] at hstep2
        rw [hstep1, hstep2]; ring
      have hsq : w (L[a]'(by omega)) (L[b]'(by omega)) *
          w (L[b]'(by omega)) (L[a]'(by omega)) = 1 := by
        simp only [w]
        rw [edgeRatio_symm B₁ B₂ (L[b]'(by omega)) (L[a]'(by omega))]
        exact edgeRatio_sq_eq_one hS₁ hS₂ hadj
      calc
        walkProd w L = walkProd w L * 1 := (mul_one _).symm
        _ = walkProd w L * (w (L[a]'(by omega)) (L[b]'(by omega)) *
              w (L[b]'(by omega)) (L[a]'(by omega))) := by rw [hsq]
        _ = walkProd w L1 * walkProd w L2 := by rw [hprod1, hprod2, hprodL]; ring
        _ = 1 * 1 := by rw [h1_one, h2_one]
        _ = 1 := one_mul 1
    push Not at hchord
    have heven_m : Even (L.length - 1) := by
      have h := isLeft_xor_step hW (L.length - 1) (by omega)
      rw [← hclosed] at h
      by_contra hodd
      simp only [hodd, ↓reduceIte] at h
      cases h0 : (L[0]'(by omega)).isLeft <;> simp [h0] at h
    obtain ⟨t, ht⟩ := heven_m
    have ht2 : 2 ≤ t := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, t = k + 2 := ⟨t - 2, by omega⟩
    have hlen' : L.length = 2 * (k + 2) + 1 := by omega
    by_cases hleft0 : (L[0]'(by omega)).isLeft = true
    · exact walkProd_chordless_cycle_isLeft hTU₁ hS₁ hTU₂ hS₂ L hlen' hW
        (by simpa [hlen'] using hclosed) hleft0 (fun a b hab hb hadj ↦ by
          simpa [hlen'] using hchord a b hab (by omega) hadj)
    · let L' : List (m ⊕ n) := L.tail ++ [L[1]'(by omega)]
      have hL'_len : L'.length = 2 * (k + 2) + 1 := by simp [L', hlen']
      have htail_ne : L.tail ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen'] at this
      have htail_get : ∀ (i : ℕ) (hi : i < 2 * (k + 2)),
          L'[i]'(by omega) = L[i + 1]'(by omega) := fun i hi ↦ by
        have hlt : i < L.tail.length := by simp [hlen']; omega
        simp [L', List.getElem_append_left hlt]
      have hL'_last : L'[2 * (k + 2)]'(by omega) = L[1]'(by omega) := by
        have hge' : L.tail.length ≤ 2 * (k + 2) := by simp [hlen']
        simp [L', List.getElem_append_right hge', hlen']
      have hL'_closed : L'[0]'(by omega) = L'[2 * (k + 2)]'(by omega) := by
        rw [htail_get 0 (by omega), hL'_last]
      have hL'_left : (L'[0]'(by omega)).isLeft = true := by
        rw [htail_get 0 (by omega)]
        have hne := bipAdj_isLeft_ne A ((isWalk_iff_getElem L).mp hW 0 (by omega))
        cases h0 : (L[0]'(by omega)).isLeft <;> cases h1 : (L[1]'(by omega)).isLeft <;>
          simp_all
      have hL'_walk : IsWalk (BipAdj A) L' := by
        rw [isWalk_append_nonempty _ _ htail_ne (List.cons_ne_nil _ _)]
        refine ⟨?_, ?_, trivial⟩
        · rw [isWalk_iff_getElem]; intro i hi
          simp only [List.getElem_tail]
          exact (isWalk_iff_getElem L).mp hW (i + 1) (by simp at hi; omega)
        · have hlast : L.tail.getLast htail_ne = L[0]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_tail, List.length_tail]
            have hidx : L.length - 1 - 1 + 1 = L.length - 1 := by omega
            simpa [hidx] using hclosed.symm
          rw [hlast]
          exact (isWalk_iff_getElem L).mp hW 0 (by omega)
      have hL'_chord : ∀ (a b : ℕ) (ha : a < b) (hb : b < 2 * (k + 2)),
          BipAdj A (L'[a]'(by omega)) (L'[b]'(by omega)) →
            b = a + 1 ∨ (a = 0 ∧ b = 2 * (k + 2) - 1) := by
        intro a b hab hb hadj
        rw [htail_get a (by omega), htail_get b hb] at hadj
        by_cases hblast : b + 1 < 2 * (k + 2)
        · rcases hchord (a + 1) (b + 1) (by omega) (by omega) hadj with h | ⟨h1, _⟩
          · left; omega
          · omega
        · have hbval : b = 2 * (k + 2) - 1 := by omega
          have hLb : L[b + 1]'(by omega) = L[0]'(by omega) := by
            have hidx : b + 1 = L.length - 1 := by omega
            simpa [hidx] using hclosed.symm
          rw [hLb] at hadj
          rcases hchord 0 (a + 1) (by omega) (by omega) ((bipAdj_symm A).mp hadj) with
              h | ⟨_, h2⟩
          · right; omega
          · left; omega
      have hL'_one := walkProd_chordless_cycle_isLeft hTU₁ hS₁ hTU₂ hS₂ L' hL'_len hL'_walk
        hL'_closed hL'_left hL'_chord
      have hwp_eq : walkProd w L' = walkProd w L := by
        have h1 : walkProd w L' = walkProd w L.tail * w (L[0]'(by omega)) (L[1]'(by omega)) := by
          simp only [L']
          rw [walkProd_append_nonempty w _ _ htail_ne (List.cons_ne_nil _ _)]
          have hlast : L.tail.getLast htail_ne = L[0]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_tail, List.length_tail]
            have hidx : L.length - 1 - 1 + 1 = L.length - 1 := by omega
            simpa [hidx] using hclosed.symm
          rw [hlast]; simp [walkProd]
        have h2 : walkProd w L = w (L[0]'(by omega)) (L[1]'(by omega)) * walkProd w L.tail := by
          rcases L with _ | ⟨x, _ | ⟨y, xs⟩⟩
          · simp at hlen'
          · simp at hlen'
          · simp [walkProd]
        rw [h1, h2, mul_comm]
      exact hwp_eq.symm.trans hL'_one

/-- Reachability in the bipartite graph `BipAdj A` of a binary matrix `A`. -/
def BipReach (A : Matrix m n (ZMod 2)) (u v : m ⊕ n) : Prop :=
  ∃ L : List (m ⊕ n), IsWalk (BipAdj A) L ∧ L.head? = some u ∧ L.getLast? = some v

lemma bipReach_refl (A : Matrix m n (ZMod 2)) (u : m ⊕ n) : BipReach A u u :=
  ⟨[u], trivial, rfl, rfl⟩

lemma bipReach_symm (A : Matrix m n (ZMod 2)) {u v : m ⊕ n} (h : BipReach A u v) :
    BipReach A v u := by
  obtain ⟨L, hW, hhead, hlast⟩ := h
  exact ⟨L.reverse, isWalk_reverse (fun _ _ h ↦ (bipAdj_symm A).mp h) hW,
    by simpa [List.head?_reverse] using hlast,
    by simpa [List.getLast?_reverse] using hhead⟩

lemma bipReach_trans (A : Matrix m n (ZMod 2)) {u v w : m ⊕ n}
    (h1 : BipReach A u v) (h2 : BipReach A v w) : BipReach A u w := by
  obtain ⟨L1, hW1, hh1, hl1⟩ := h1
  obtain ⟨L2, hW2, hh2, hl2⟩ := h2
  cases L2 with
  | nil => simp at hh2
  | cons x xs =>
    have hxv : x = v := by simpa using hh2
    subst x
    cases L1 with
    | nil => simp at hh1
    | cons y ys =>
      have hyv : y = u := by simpa using hh1
      subst y
      have hne1 : (u :: ys) ≠ [] := List.cons_ne_nil _ _
      have hlast1 : (u :: ys).getLast hne1 = v := by
        rw [List.getLast?_eq_some_getLast hne1] at hl1; exact Option.some.inj hl1
      cases xs with
      | nil =>
        have hvw : v = w := by simpa using hl2
        exact ⟨u :: ys, hW1, rfl, hvw ▸ hl1⟩
      | cons z zs =>
        refine ⟨(u :: ys) ++ (z :: zs), ?_, ?_, ?_⟩
        · rw [isWalk_append_nonempty _ _ hne1 (List.cons_ne_nil _ _), hlast1]
          exact ⟨hW1, hW2.1, hW2.2⟩
        · simp
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact hl2

/-- **Uniqueness of Totally Unimodular Signings**: any two totally unimodular signings `B₁, B₂`
of the same binary matrix `A` differ by multiplying rows and columns by `{±1}` signs. -/
theorem tu_signing_unique {A : Matrix m n (ZMod 2)} {B₁ B₂ : Matrix m n ℤ}
    (hTU₁ : B₁.IsTotallyUnimodular) (hS₁ : B₁.IsSigning A)
    (hTU₂ : B₂.IsTotallyUnimodular) (hS₂ : B₂.IsSigning A) :
    ∃ (r : m → SignType) (c : n → SignType),
      (∀ i, r i ≠ 0) ∧ (∀ j, c j ≠ 0) ∧
      ∀ i j, B₂ i j = (r i : ℤ) * B₁ i j * (c j : ℤ) := by
  classical
  let s : Setoid (m ⊕ n) := ⟨BipReach A, bipReach_refl A,
    fun h ↦ bipReach_symm A h, fun h1 h2 ↦ bipReach_trans A h1 h2⟩
  let root : m ⊕ n → m ⊕ n := fun u ↦ Quotient.out (Quotient.mk s u)
  have hroot_reach : ∀ u : m ⊕ n, BipReach A (root u) u := fun u ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk s u))
  have hroot_eq : ∀ {u v : m ⊕ n}, BipReach A u v → root u = root v := fun h ↦
    congrArg Quotient.out (Quotient.sound h)
  let pot : m ⊕ n → ℤ := fun u ↦ walkProd (edgeRatio B₁ B₂) (Classical.choose (hroot_reach u))
  have hpot_sq : ∀ u : m ⊕ n, pot u * pot u = 1 := fun u ↦
    walkProd_sq_eq_one (fun _ _ h ↦ edgeRatio_sq_eq_one hS₁ hS₂ h)
      (Classical.choose_spec (hroot_reach u)).1
  have hpot_edge : ∀ {u v : m ⊕ n}, BipAdj A u v →
      edgeRatio B₁ B₂ u v = pot u * pot v := by
    intro u v huv
    have hreach_uv : BipReach A u v := ⟨[u, v], ⟨huv, trivial⟩, rfl, rfl⟩
    have hr_eq : root u = root v := hroot_eq hreach_uv
    let P1 : List (m ⊕ n) := Classical.choose (hroot_reach u)
    let P2 : List (m ⊕ n) := Classical.choose (hroot_reach v)
    have hspec1 : IsWalk (BipAdj A) P1 ∧ P1.head? = some (root u) ∧ P1.getLast? = some u :=
      Classical.choose_spec (hroot_reach u)
    have hspec2 : IsWalk (BipAdj A) P2 ∧ P2.head? = some (root v) ∧ P2.getLast? = some v :=
      Classical.choose_spec (hroot_reach v)
    obtain ⟨hW1, hh1, hl1⟩ := hspec1
    obtain ⟨hW2, hh2, hl2⟩ := hspec2
    have hne1 : P1 ≠ [] := by intro h; rw [h] at hh1; simp at hh1
    have hne2 : P2 ≠ [] := by intro h; rw [h] at hh2; simp at hh2
    have hne2r : P2.reverse ≠ [] := by simp [hne2]
    let L := P1 ++ P2.reverse
    have hL_len : 2 ≤ L.length := by
      have : 1 ≤ P1.length := List.length_pos_of_ne_nil hne1
      have : 1 ≤ P2.reverse.length := List.length_pos_of_ne_nil hne2r
      simp only [L, List.length_append]; omega
    have hP1_last : P1.getLast hne1 = u := by
      rw [List.getLast?_eq_some_getLast hne1] at hl1; exact Option.some.inj hl1
    have hP2r_head : P2.reverse.head hne2r = v := by
      have h : P2.reverse.head? = some v := by simpa [List.head?_reverse] using hl2
      rw [List.head?_eq_some_head hne2r] at h; exact Option.some.inj h
    have hL_walk : IsWalk (BipAdj A) L := by
      rw [isWalk_append_nonempty _ _ hne1 hne2r, hP1_last, hP2r_head]
      exact ⟨hW1, huv, isWalk_reverse (fun _ _ h ↦ (bipAdj_symm A).mp h) hW2⟩
    have hL_closed : L[0]'(by omega) = L[L.length - 1]'(by omega) := by
      have h0 : L[0]'(by omega) = root u := by
        have hlt : 0 < P1.length := List.length_pos_of_ne_nil hne1
        rw [List.getElem_append_left hlt]
        have h : P1.head? = some (root u) := hh1
        rw [List.head?_eq_some_head hne1] at h
        rw [← List.head_eq_getElem hne1]; exact Option.some.inj h
      have hlast : L[L.length - 1]'(by omega) = root v := by
        have hge' : P1.length ≤ L.length - 1 := by
          have : 1 ≤ P2.reverse.length := List.length_pos_of_ne_nil hne2r
          simp only [L, List.length_append]; omega
        rw [List.getElem_append_right hge']
        have hidx : L.length - 1 - P1.length = P2.reverse.length - 1 := by
          simp only [L, List.length_append]; omega
        simp only [hidx]
        rw [← List.getLast_eq_getElem hne2r]
        have h : P2.reverse.getLast? = some (root v) := by
          simpa [List.getLast?_reverse] using hh2
        rw [List.getLast?_eq_some_getLast hne2r] at h
        exact Option.some.inj h
      rw [h0, hlast, hr_eq]
    have hL_one := walkProd_closed_eq_one hTU₁ hS₁ hTU₂ hS₂ L.length L rfl hL_len hL_walk hL_closed
    have hL_prod : walkProd (edgeRatio B₁ B₂) L = pot u * edgeRatio B₁ B₂ u v * pot v := by
      simp only [L]
      rw [walkProd_append_nonempty _ _ _ hne1 hne2r, hP1_last, hP2r_head,
        walkProd_reverse (edgeRatio_symm B₁ B₂)]
    rw [hL_prod] at hL_one
    have hpu := hpot_sq u
    have hpv := hpot_sq v
    calc
      edgeRatio B₁ B₂ u v = (pot u * pot u) * edgeRatio B₁ B₂ u v * (pot v * pot v) := by
        rw [hpu, hpv, one_mul, mul_one]
      _ = pot u * (pot u * edgeRatio B₁ B₂ u v * pot v) * pot v := by ring
      _ = pot u * pot v := by rw [hL_one, mul_one]
  let r : m → SignType := fun i ↦ if pot (.inl i) = 1 then 1 else -1
  let c : n → SignType := fun j ↦ if pot (.inr j) = 1 then 1 else -1
  have hr_val : ∀ i, (r i : ℤ) = pot (.inl i) := fun i ↦ by
    rcases mul_self_eq_one_iff.mp (hpot_sq (.inl i)) with h | h <;> simp [r, h]
  have hc_val : ∀ j, (c j : ℤ) = pot (.inr j) := fun j ↦ by
    rcases mul_self_eq_one_iff.mp (hpot_sq (.inr j)) with h | h <;> simp [c, h]
  refine ⟨r, c, fun i ↦ by dsimp only [r]; split_ifs <;> decide,
    fun j ↦ by dsimp only [c]; split_ifs <;> decide, fun i j ↦ ?_⟩
  rw [hr_val i, hc_val j]
  by_cases hij : A i j = 1
  · have hB1 : B₁ i j * B₁ i j = 1 :=
      hS₁.1.sq_eq_one_of_ne_zero ((hS₁.ne_zero_iff i j).mpr hij)
    have hedge : B₁ i j * B₂ i j = pot (.inl i) * pot (.inr j) :=
      hpot_edge (u := .inl i) (v := .inr j) hij
    calc
      B₂ i j = (B₁ i j * B₁ i j) * B₂ i j := by rw [hB1, one_mul]
      _ = B₁ i j * (B₁ i j * B₂ i j) := by ring
      _ = B₁ i j * (pot (.inl i) * pot (.inr j)) := by rw [hedge]
      _ = pot (.inl i) * B₁ i j * pot (.inr j) := by ring
  · have hA0 : A i j = 0 := by
      generalize hx : A i j = x
      fin_cases x
      · rfl
      · exact (hij hx).elim
    rw [(hS₁.eq_zero_iff i j).mpr hA0, (hS₂.eq_zero_iff i j).mpr hA0]
    ring

/-- If two row/column sign scalings relate the same pair of signings `B₁, B₂` of `A`, then the
ratio between the two scalings is constant on every connected component of `BipAdj A`. -/
theorem sign_scaling_ratio_const_of_bipReach {A : Matrix m n (ZMod 2)} {B₁ B₂ : Matrix m n ℤ}
    (hS₁ : B₁.IsSigning A) {r₁ r₂ : m → SignType} {c₁ c₂ : n → SignType}
    (hr₂ : ∀ i, r₂ i ≠ 0) (hc₁ : ∀ j, c₁ j ≠ 0)
    (h1 : ∀ i j, B₂ i j = (r₁ i : ℤ) * B₁ i j * (c₁ j : ℤ))
    (h2 : ∀ i j, B₂ i j = (r₂ i : ℤ) * B₁ i j * (c₂ j : ℤ)) :
    let δ : m ⊕ n → ℤ := Sum.elim (fun i ↦ (r₁ i : ℤ) * (r₂ i : ℤ))
      (fun j ↦ (c₁ j : ℤ) * (c₂ j : ℤ))
    ∀ {u v : m ⊕ n}, BipReach A u v → δ u = δ v := by
  intro δ u v ⟨L, hW, hh, hl⟩
  have hsign_sq : ∀ (s : SignType), s ≠ 0 → (s : ℤ) * (s : ℤ) = 1 := by
    intro s hs; cases s with | zero => exact (hs rfl).elim | pos => simp | neg => simp
  have hedge : ∀ {x y : m ⊕ n}, BipAdj A x y → δ x = δ y := by
    intro x y hxy
    have hstep : ∀ i j, A i j = 1 → (r₁ i : ℤ) * (r₂ i : ℤ) = (c₁ j : ℤ) * (c₂ j : ℤ) := by
      intro i j hij
      have hB1 : B₁ i j ≠ 0 := (hS₁.ne_zero_iff i j).mpr hij
      have heq : (r₁ i : ℤ) * B₁ i j * (c₁ j : ℤ) = (r₂ i : ℤ) * B₁ i j * (c₂ j : ℤ) :=
        (h1 i j).symm.trans (h2 i j)
      have hmul : (r₁ i : ℤ) * (c₁ j : ℤ) = (r₂ i : ℤ) * (c₂ j : ℤ) := by
        apply mul_right_cancel₀ hB1
        linarith
      have hr2_sq := hsign_sq (r₂ i) (hr₂ i)
      have hc1_sq := hsign_sq (c₁ j) (hc₁ j)
      calc
        (r₁ i : ℤ) * (r₂ i : ℤ) = ((r₁ i : ℤ) * (c₁ j : ℤ)) * (r₂ i : ℤ) * (c₁ j : ℤ) := by
          calc (r₁ i : ℤ) * (r₂ i : ℤ) =
                (r₁ i : ℤ) * (r₂ i : ℤ) * ((c₁ j : ℤ) * (c₁ j : ℤ)) := by rw [hc1_sq, mul_one]
            _ = _ := by ring
        _ = ((r₂ i : ℤ) * (c₂ j : ℤ)) * (r₂ i : ℤ) * (c₁ j : ℤ) := by rw [hmul]
        _ = ((r₂ i : ℤ) * (r₂ i : ℤ)) * ((c₁ j : ℤ) * (c₂ j : ℤ)) := by ring
        _ = (c₁ j : ℤ) * (c₂ j : ℤ) := by rw [hr2_sq, one_mul]
    cases x with
    | inl i =>
      cases y with
      | inl _ => exact hxy.elim
      | inr j => exact hstep i j hxy
    | inr j =>
      cases y with
      | inr _ => exact hxy.elim
      | inl i => exact (hstep i j hxy).symm
  have hwalk_eq : ∀ (K : List (m ⊕ n)) (x y : m ⊕ n),
      IsWalk (BipAdj A) K → K.head? = some x → K.getLast? = some y → δ x = δ y := by
    intro K
    induction K with
    | nil => intro x y _ hx _; simp at hx
    | cons a rest ih =>
      intro x y hWK hx hy
      have hax : a = x := Option.some.inj (by simpa using hx)
      subst hax
      cases rest with
      | nil =>
        have hxy : a = y := Option.some.inj (by simpa using hy)
        rw [hxy]
      | cons b rest' =>
        have h1' : δ a = δ b := hedge hWK.1
        have h2' : δ b = δ y := ih b y hWK.2 rfl (by simpa using hy)
        exact h1'.trans h2'
  exact hwalk_eq L u v hW hh hl

end TUSigningUniqueness

end Matrix

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finsupp.Notation
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram

/-!
# Cell Modules of the Temperley–Lieb Algebra

Constructs the canonical cell modules `TemperleyLiebRep.CellModule R δ n k` of
`TauCeti.TemperleyLieb R δ n` over any commutative semiring `R`, indexed by `HalfDiagram n k`.

## Main declarations

* `TemperleyLiebRep.isEmpty_halfDiagram_of_lt`, `TemperleyLiebRep.isEmpty_halfDiagram_of_odd`,
  `TemperleyLiebRep.trivialHalfDiagram`, `TemperleyLiebRep.exists_eq_succ_of_lt`: half-diagram
  emptiness, `k = n` uniqueness, and innermost arc existence.
* `TemperleyLiebRep.capHalfDiagram`: capping surgery at adjacent sites `(i, i + 1)`.
* `TemperleyLiebRep.cellGenMatrix`, `TemperleyLiebRep.cellRep`, `TemperleyLiebRep.cellRep_self`:
  generator matrices, Temperley–Lieb relations, algebra homomorphism, and `k = n` augmentation.
* `TemperleyLiebRep.CellModule`, `TemperleyLiebRep.cellModuleEquiv`, `TemperleyLiebRep.cellBasis`,
  `TemperleyLiebRep.finrank_cellModule`: cell module, standard basis, and dimension `halfCount n
    k`.
* `TemperleyLiebRep.cellRep_jonesWenzl_eq_zero`: vanishing of `jonesWenzl δ n` for `k < n`.
* `TemperleyLiebRep.IsLastPaired`, `TemperleyLiebRep.lastPairedEquiv`,
  `TemperleyLiebRep.lastPairedSubmodule`, `TemperleyLiebRep.lastPairedIncl`,
  `TemperleyLiebRep.exists_mem_twoSidedIdeal_e_last_smul_eq`: last-pair subspace, intertwining,
  and deterministic shift-right generation.

## References

* Jarmo Hietarinta, Paul Martin, Eric C. Rowell, *Solutions to the constant Yang-Baxter
  equation: additive charge conservation in three dimensions*, arXiv:2310.03816 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace TemperleyLiebRep

open Equiv Finset Matrix Module TauCeti TauCeti.TemperleyLieb

/-! ### 1. Combinatorics of half-diagrams: emptiness, `k = n`, and innermost arcs -/

section Combinatorics

theorem isEmpty_halfDiagram_of_lt {n k : ℕ} (h : n < k) : IsEmpty (HalfDiagram n k) :=
  ⟨fun D ↦ absurd D.defects_le (not_le.mpr h)⟩

theorem isEmpty_halfDiagram_of_odd {n k : ℕ} (h : Odd (n + k)) : IsEmpty (HalfDiagram n k) :=
  Fintype.card_eq_zero_iff.mp (by rw [card_halfDiagram, halfCount_eq_zero_of_odd h])

/-- The unique half-diagram on `n` points with `n` defects, in which every point is a defect. -/
def trivialHalfDiagram (n : ℕ) : HalfDiagram n n :=
  ⟨1, Perm.isHalfDiagram_iff.mpr ⟨fun _ ↦ rfl, Perm.isNoncrossingMatching_one, fun _ _ hab hbx ↦
    by simp only [Perm.one_apply] at hbx; exact absurd (hab.trans hbx) (lt_irrefl _)⟩, by simp⟩

@[simp] theorem trivialHalfDiagram_val (n : ℕ) : (trivialHalfDiagram n).val = 1 := by rfl

/-- Unique `HalfDiagram n n` instance scoped to `TemperleyLiebRep`. -/
scoped instance instUniqueHalfDiagramSelf (n : ℕ) : Unique (HalfDiagram n n) where
  default := trivialHalfDiagram n
  uniq D := Subtype.ext <| Perm.ext fun x ↦ by
    have hu : ({y : Fin n | D.val y = y} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [D.property.2])
    simpa using (Finset.ext_iff.mp hu x).mpr (mem_univ x)

theorem exists_eq_succ_of_lt {n k : ℕ} (hk : k < n) (D : HalfDiagram n k) :
    ∃ i : Fin (n - 1), (D.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1 := by
  have hhd := Perm.isHalfDiagram_iff.mp D.property.1
  have hne : D.val ≠ 1 := fun h1 ↦ by have hc := D.property.2; simp [h1] at hc; omega
  obtain ⟨a, ha, hmin⟩ := Perm.IsNoncrossingMatching.exists_forall_apply_eq_self hhd.2.1 hhd.1 hne
  have hadj : (D.val a : ℕ) = a.val + 1 := by
    by_contra hns
    have hlt : a.val + 1 < (D.val a : ℕ) := by have : a.val < (D.val a : ℕ) := ha; omega
    let x : Fin n := ⟨a.val + 1, by have := (D.val a).isLt; omega⟩
    have h1 : a < x := Fin.lt_def.mpr (by simp [x])
    have h2 : x < D.val a := Fin.lt_def.mpr (by simpa [x] using hlt)
    exact hhd.2.2 h1 h2 (hmin x h1 h2)
  refine ⟨⟨a.val, by have := (D.val a).isLt; omega⟩, by simpa using hadj⟩

end Combinatorics

/-! ### 2. Capping adjacent points in a half-diagram -/

section Capping
private theorem halfDiagram_involutive {n k : ℕ} (D : HalfDiagram n k) :
    Function.Involutive D.val := (Perm.isHalfDiagram_iff.mp D.property.1).1
private theorem apply_ne_of_mem_uIoo {n : ℕ} {σ : Perm (Fin n)} (hσ : σ.IsHalfDiagram)
    {p x : Fin n} (hx : x ∈ Set.uIoo p (σ p)) : σ x ≠ x := by
  have hhd := Perm.isHalfDiagram_iff.mp hσ
  rcases lt_trichotomy p (σ p) with h | h | h
  · rw [Set.uIoo_of_lt h] at hx; exact hhd.2.2 hx.1 hx.2
  · simp [← h] at hx
  · rw [Set.uIoo_of_gt h] at hx; exact hhd.2.2 hx.1 (by rw [hhd.1 p]; exact hx.2)
private theorem mem_uIoo_adj_iff {n : ℕ} {a b p q : Fin n} (hab : (b : ℕ) = a.val + 1)
    (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    a ∈ Set.uIoo p q ↔ b ∈ Set.uIoo p q := by
  simp only [Set.uIoo, Set.mem_Ioo, Fin.lt_def]
  have := Fin.val_ne_of_ne hpa; have := Fin.val_ne_of_ne hpb
  have := Fin.val_ne_of_ne hqa; have := Fin.val_ne_of_ne hqb
  rcases le_total p q with hpq | hqp <;>
    simp only [inf_of_le_left, sup_of_le_right, inf_of_le_right, sup_of_le_left, *] <;> omega
private theorem mem_uIoo_xor_iff {n : ℕ} {x a b u v : Fin n} (hab : (b : ℕ) = a.val + 1)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ Set.uIoo u v ↔ (x ∈ Set.uIoo a u ↔ x ∉ Set.uIoo b v) := by
  simp only [Set.uIoo, Set.mem_Ioo, Fin.lt_def]
  have := Fin.val_ne_of_ne hxa; have := Fin.val_ne_of_ne hxb
  have := Fin.val_ne_of_ne hxu; have := Fin.val_ne_of_ne hxv
  rcases le_total u v with huv | hvu <;> rcases le_total a u with hau | hua <;>
    rcases le_total b v with hbv | hvb
  all_goals simp only [inf_of_le_left, sup_of_le_right, inf_of_le_right, sup_of_le_left, *]; omega
private def capSwap {n : ℕ} (σ : Fin n → Fin n) (a b : Fin n) : Perm (Fin n) :=
  if σ a ≠ a then Equiv.swap b (σ a) else Equiv.swap a (σ b)
private theorem capSwap_mul_self {n : ℕ} (σ : Fin n → Fin n) (a b x : Fin n) :
    capSwap σ a b (capSwap σ a b x) = x := by dsimp only [capSwap]; split_ifs <;> simp
private def capPerm {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) : Perm (Fin n) :=
  capSwap σ a b * σ * capSwap σ a b
private theorem capPerm_involutive {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    (a b : Fin n) : Function.Involutive (capPerm σ a b) := fun x ↦ by
  simp only [capPerm, Perm.mul_apply, capSwap_mul_self, hσ _]
private theorem capPerm_left {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b : Fin n} (hab : a ≠ b) (hzero : ¬ (σ a = a ∧ σ b = b)) : capPerm σ a b a = b := by
  simp only [capPerm, Perm.mul_apply, capSwap]; by_cases ha : σ a = a
  · rw [ite_eq_right (not_not.mpr ha), swap_apply_left, hσ b,
      swap_apply_of_ne_of_ne hab.symm (fun h ↦ hzero ⟨ha, h.symm⟩)]
  · rw [ite_eq_left ha, swap_apply_of_ne_of_ne hab (Ne.symm ha), swap_apply_right]
private theorem capPerm_right {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b : Fin n} (hab : a ≠ b) (hzero : ¬ (σ a = a ∧ σ b = b)) : capPerm σ a b b = a := by
  have hc := capPerm_left hσ hab hzero; conv_lhs => arg 2; rw [← hc]
  exact capPerm_involutive hσ a b a
private theorem capPerm_partner_left {n : ℕ} {σ : Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (ha : σ a ≠ a) : capPerm σ a b (σ a) = if σ b = b then σ a else σ b := by
  simp only [capPerm, Perm.mul_apply, capSwap, ite_eq_left ha, swap_apply_right]
  by_cases hb : σ b = b
  · rw [ite_eq_left hb, hb, swap_apply_left]
  · rw [ite_eq_right hb, swap_apply_of_ne_of_ne hb (fun h ↦ hab (σ.injective h).symm)]
private theorem capPerm_partner_right {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b : Fin n} (hab : a ≠ b) (hb : σ b ≠ b) :
    capPerm σ a b (σ b) = if σ a = a then σ b else σ a := by
  simp only [capPerm, Perm.mul_apply, capSwap]; by_cases ha : σ a = a
  · rw [ite_eq_right (not_not.mpr ha), ite_eq_left ha, swap_apply_right, ha, swap_apply_left]
  · rw [ite_eq_left ha, ite_eq_right ha,
      swap_apply_of_ne_of_ne hb (fun h ↦ hab (σ.injective h).symm), hσ b, swap_apply_left]
private theorem capPerm_of_not_mem {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) (hxu : x ≠ σ a) (hxv : x ≠ σ b) :
    capPerm σ a b x = σ x := by
  have hσxa : σ x ≠ a := fun h ↦ hxu (by rw [← h, hσ x])
  have hσxb : σ x ≠ b := fun h ↦ hxv (by rw [← h, hσ x])
  simp only [capPerm, Perm.mul_apply, capSwap]; split_ifs
  · rw [swap_apply_of_ne_of_ne hxb hxu, swap_apply_of_ne_of_ne hσxb (fun h ↦ hxa (σ.injective h))]
  · rw [swap_apply_of_ne_of_ne hxa hxv, swap_apply_of_ne_of_ne hσxa (fun h ↦ hxb (σ.injective h))]
private theorem capPerm_apply {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b : Fin n} (hab : a ≠ b) (hzero : ¬ (σ a = a ∧ σ b = b)) (x : Fin n) :
    capPerm σ a b x = if x = a then b else if x = b then a
      else if σ x = a then if σ b = b then x else σ b
      else if σ x = b then if σ a = a then x else σ a else σ x := by
  by_cases hxa : x = a
  · rw [ite_eq_left hxa, hxa]; exact capPerm_left hσ hab hzero
  by_cases hxb : x = b
  · rw [ite_eq_right hxa, ite_eq_left hxb, hxb]; exact capPerm_right hσ hab hzero
  have h1 : σ x = a ↔ x = σ a := ⟨fun h ↦ by rw [← h, hσ x], fun h ↦ by rw [h, hσ a]⟩
  have h2 : σ x = b ↔ x = σ b := ⟨fun h ↦ by rw [← h, hσ x], fun h ↦ by rw [h, hσ b]⟩
  rw [ite_eq_right hxa, ite_eq_right hxb]; by_cases hxu : x = σ a
  · rw [ite_eq_left (h1.mpr hxu), hxu, capPerm_partner_left hab (fun h ↦ hxa (hxu.trans h))]
  · rw [ite_eq_right (fun h ↦ hxu (h1.mp h))]; by_cases hxv : x = σ b
    · rw [ite_eq_left (h2.mpr hxv), hxv, capPerm_partner_right hσ hab (fun h ↦ hxb (hxv.trans h))]
    · rw [ite_eq_right (fun h ↦ hxv (h2.mp h)), capPerm_of_not_mem hσ hxa hxb hxu hxv]
private theorem capPerm_swap_endpoints {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b : Fin n} (hab : a ≠ b) (hzero : ¬ (σ a = a ∧ σ b = b)) :
    capPerm σ a b = capPerm σ b a := by
  ext x; rw [capPerm_apply hσ hab hzero, capPerm_apply hσ hab.symm (fun h ↦ hzero ⟨h.2, h.1⟩)]
  split_ifs <;> simp_all
private theorem capPerm_card_fixed {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    #{x : Fin n | capPerm σ a b x = x} = #{x : Fin n | σ x = x} :=
  Finset.card_bij (fun x _ ↦ capSwap σ a b x) (fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢; have h := congrArg (capSwap σ a b) hx
      simpa [capPerm, Perm.mul_apply, capSwap_mul_self] using h)
    (fun _ _ _ _ h ↦ (capSwap σ a b).injective h)
    (fun y hy ↦ ⟨capSwap σ a b y, by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      simp [capPerm, Perm.mul_apply, capSwap_mul_self, hy], capSwap_mul_self σ a b y⟩)
private theorem isHalfDiagram_of_uIoo_and_ne {n : ℕ} {τ : Perm (Fin n)}
    (hinv : Function.Involutive τ)
    (hboth : ∀ p y, y ∈ Set.uIoo p (τ p) → τ y ∈ Set.uIoo p (τ p) ∧ τ y ≠ y) :
    τ.IsHalfDiagram := Perm.isHalfDiagram_iff.mpr
  ⟨hinv, Perm.isNoncrossingMatching_of_forall_apply_mem_uIoo fun p y hy ↦ (hboth p y hy).1,
    fun _ _ hpy hyp ↦ (hboth _ _ (Set.mem_uIoo_of_lt hpy hyp)).2⟩
private theorem isHalfDiagram_capPerm_of_defect {n : ℕ} {σ : Perm (Fin n)} (hσ : σ.IsHalfDiagram)
    {a' b' : Fin n} (hab : a' ≠ b') (hadj : ∀ {p q : Fin n}, p ≠ a' → p ≠ b' → q ≠ a' → q ≠ b' →
      (a' ∈ Set.uIoo p q ↔ b' ∈ Set.uIoo p q))
    (hempty : Set.uIoo a' b' = ∅) (ha' : σ a' = a') (hb' : σ b' ≠ b') :
    (capPerm σ a' b').IsHalfDiagram := by
  obtain ⟨hinv, hnc, _⟩ := Perm.isHalfDiagram_iff.mp hσ
  have hzero : ¬ (σ a' = a' ∧ σ b' = b') := fun h ↦ hb' h.2
  refine isHalfDiagram_of_uIoo_and_ne (capPerm_involutive hinv a' b') fun p y hy ↦ ?_
  by_cases hpa : p = a'
  · subst hpa; rw [capPerm_left hinv hab hzero, hempty] at hy; simp at hy
  by_cases hpb : p = b'
  · subst hpb; rw [capPerm_right hinv hab hzero, Set.uIoo_comm, hempty] at hy; simp at hy
  by_cases hpu : p = σ b'
  · rw [show capPerm σ a' b' p = p by rw [hpu, capPerm_partner_right hinv hab hb', ite_eq_left
    ha']] at hy; simp at hy
  · have hσpa : σ p ≠ a' := fun h ↦ hpa (by have := congrArg σ h; rwa [hinv p, ha'] at this)
    have hσpb : σ p ≠ b' := fun h ↦ hpu (by rw [← h, hinv p])
    rw [capPerm_of_not_mem hinv hpa hpb (by rw [ha']; exact hpa) hpu] at hy ⊢
    have hna : a' ∉ Set.uIoo p (σ p) := fun h ↦ apply_ne_of_mem_uIoo hσ h ha'
    have hnb : b' ∉ Set.uIoo p (σ p) := fun h ↦ hna ((hadj hpa hpb hσpa hσpb).mpr h)
    have hnu : σ b' ∉ Set.uIoo p (σ p) := fun h ↦ hnb ((hnc.apply_mem_uIoo_iff hinv p b').mp h)
    rw [capPerm_of_not_mem hinv (fun h ↦ hna (by rwa [← h])) (fun h ↦ hnb (by rwa [← h]))
      (fun h ↦ hna (by rwa [← ha', ← h])) (fun h ↦ hnu (by rwa [← h]))]
    exact ⟨(hnc.apply_mem_uIoo_iff hinv p y).mpr hy, apply_ne_of_mem_uIoo hσ hy⟩
private theorem isHalfDiagram_capPerm {n : ℕ} {σ : Perm (Fin n)} (hσ : σ.IsHalfDiagram)
    {a b : Fin n} (hab_adj : (b : ℕ) = a.val + 1) (hloop : σ a ≠ b)
    (hzero : ¬ (σ a = a ∧ σ b = b)) : (capPerm σ a b).IsHalfDiagram := by
  have hab : a ≠ b := Fin.ne_of_lt (Fin.lt_def.mpr (by omega))
  have hempty : Set.uIoo a b = ∅ := by
    ext x; simp only [Set.uIoo, Set.mem_Ioo, Fin.lt_def, Set.mem_empty_iff_false, iff_false]
    rw [inf_of_le_left (by omega), sup_of_le_right (by omega)]; omega
  by_cases ha : σ a = a
  · exact isHalfDiagram_capPerm_of_defect hσ hab (mem_uIoo_adj_iff hab_adj) hempty ha
      (fun h ↦ hzero ⟨ha, h⟩)
  by_cases hb : σ b = b
  · rw [capPerm_swap_endpoints (Perm.isHalfDiagram_iff.mp hσ).1 hab hzero]
    exact isHalfDiagram_capPerm_of_defect hσ hab.symm
      (fun hpb hpa hqb hqa ↦ (mem_uIoo_adj_iff hab_adj hpa hpb hqa hqb).symm)
      (by rw [Set.uIoo_comm]; exact hempty) hb ha
  obtain ⟨hinv, hnc, _⟩ := Perm.isHalfDiagram_iff.mp hσ
  have hba_loop : σ b ≠ a := fun h ↦ hloop (by rw [← h, hinv b])
  refine isHalfDiagram_of_uIoo_and_ne (capPerm_involutive hinv a b) fun p y hy ↦ ?_
  by_cases hpa : p = a
  · subst hpa; rw [capPerm_left hinv hab hzero, hempty] at hy; simp at hy
  by_cases hpb : p = b
  · subst hpb; rw [capPerm_right hinv hab hzero, Set.uIoo_comm, hempty] at hy; simp at hy
  have htau_uv : y ∈ Set.uIoo (σ a) (σ b) →
      capPerm σ a b y ∈ Set.uIoo (σ a) (σ b) ∧ capPerm σ a b y ≠ y := fun hy' ↦ by
    have hyu : y ≠ σ a := fun h ↦ Set.left_notMem_uIoo (h ▸ hy')
    have hyv : y ≠ σ b := fun h ↦ Set.right_notMem_uIoo (h ▸ hy')
    by_cases hya : y = a
    · subst hya; rw [capPerm_left hinv hab hzero]
      exact ⟨(mem_uIoo_adj_iff hab_adj ha hloop hba_loop hb).mp hy', hab.symm⟩
    by_cases hyb : y = b
    · subst hyb; rw [capPerm_right hinv hab hzero]
      exact ⟨(mem_uIoo_adj_iff hab_adj ha hloop hba_loop hb).mpr hy', hab⟩
    rw [capPerm_of_not_mem hinv hya hyb hyu hyv]
    have hσyu : σ y ≠ σ a := fun h ↦ hya (σ.injective h)
    have hσyv : σ y ≠ σ b := fun h ↦ hyb (σ.injective h)
    have hσya : σ y ≠ a := fun h ↦ hyu (by rw [← h, hinv y])
    have hσyb : σ y ≠ b := fun h ↦ hyv (by rw [← h, hinv y])
    rw [mem_uIoo_xor_iff hab_adj hya hyb hyu hyv] at hy'
    refine ⟨?_, ?_⟩
    · rw [mem_uIoo_xor_iff hab_adj hσya hσyb hσyu hσyv]
      have ha_iff := hnc.apply_mem_uIoo_iff hinv a y
      have hb_iff := hnc.apply_mem_uIoo_iff hinv b y; tauto
    · by_cases h1 : y ∈ Set.uIoo a (σ a)
      · exact apply_ne_of_mem_uIoo hσ h1
      · exact apply_ne_of_mem_uIoo hσ (p := b) (hy'.not_left.mp h1)
  by_cases hpu : p = σ a
  · rw [show capPerm σ a b p = σ b by rw [hpu, capPerm_partner_left hab ha, ite_eq_right hb],
      hpu] at hy ⊢; exact htau_uv hy
  by_cases hpv : p = σ b
  · rw [show capPerm σ a b p = σ a by
      rw [hpv, capPerm_partner_right hinv hab hb, ite_eq_right ha], hpv, Set.uIoo_comm] at hy ⊢
    exact htau_uv hy
  have hσpa : σ p ≠ a := fun h ↦ hpu (by rw [← h, hinv p])
  have hσpb : σ p ≠ b := fun h ↦ hpv (by rw [← h, hinv p])
  rw [capPerm_of_not_mem hinv hpa hpb hpu hpv] at hy ⊢
  by_cases hya : y = a
  · subst hya; rw [capPerm_left hinv hab hzero]
    exact ⟨(mem_uIoo_adj_iff hab_adj hpa hpb hσpa hσpb).mp hy, hab.symm⟩
  by_cases hyb : y = b
  · subst hyb; rw [capPerm_right hinv hab hzero]
    exact ⟨(mem_uIoo_adj_iff hab_adj hpa hpb hσpa hσpb).mpr hy, hab⟩
  by_cases hyu : y = σ a
  · have ha_in : a ∈ Set.uIoo p (σ p) := by
      have := (hnc.apply_mem_uIoo_iff hinv p y).mpr hy; rwa [hyu, hinv a] at this
    rw [hyu, capPerm_partner_left hab ha, ite_eq_right hb]
    exact ⟨(hnc.apply_mem_uIoo_iff hinv p b).mpr
      ((mem_uIoo_adj_iff hab_adj hpa hpb hσpa hσpb).mp ha_in), fun h ↦ hab (σ.injective h).symm⟩
  by_cases hyv : y = σ b
  · have hb_in : b ∈ Set.uIoo p (σ p) := by
      have := (hnc.apply_mem_uIoo_iff hinv p y).mpr hy; rwa [hyv, hinv b] at this
    rw [hyv, capPerm_partner_right hinv hab hb, ite_eq_right ha]
    exact ⟨(hnc.apply_mem_uIoo_iff hinv p a).mpr
      ((mem_uIoo_adj_iff hab_adj hpa hpb hσpa hσpb).mpr hb_in), fun h ↦ hab (σ.injective h)⟩
  rw [capPerm_of_not_mem hinv hya hyb hyu hyv]
  exact ⟨(hnc.apply_mem_uIoo_iff hinv p y).mpr hy, apply_ne_of_mem_uIoo hσ hy⟩

/-- Capping surgery on a half-diagram `D : HalfDiagram n k` at adjacent sites `i` and `i + 1`,
valid whenever `(i, i + 1)` is neither already an arc nor a pair of defects. -/
def capHalfDiagram {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) : HalfDiagram n k :=
  ⟨capPerm D.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩,
    isHalfDiagram_capPerm D.property.1 rfl hloop hzero, by rw [capPerm_card_fixed D.val,
      D.property.2]⟩

@[simp] theorem capHalfDiagram_val_left {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    (capHalfDiagram i D hloop hzero).val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
  capPerm_left (halfDiagram_involutive D) (by simp [Fin.ext_iff]) hzero

@[simp] theorem capHalfDiagram_val_right {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    (capHalfDiagram i D hloop hzero).val ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ :=
  capPerm_right (halfDiagram_involutive D) (by simp [Fin.ext_iff]) hzero

@[simp] theorem capHalfDiagram_val_partner_left {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩))
    (ha : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val, by omega⟩) :
    (capHalfDiagram i D hloop hzero).val (D.val ⟨i.val, by omega⟩) =
      if D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ then D.val ⟨i.val, by omega⟩
      else D.val ⟨i.val + 1, by omega⟩ := capPerm_partner_left (by simp [Fin.ext_iff]) ha

@[simp] theorem capHalfDiagram_val_partner_right {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩))
    (hb : D.val ⟨i.val + 1, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) :
    (capHalfDiagram i D hloop hzero).val (D.val ⟨i.val + 1, by omega⟩) =
      if D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ then D.val ⟨i.val + 1, by omega⟩
      else D.val ⟨i.val, by omega⟩ :=
  capPerm_partner_right (halfDiagram_involutive D) (by simp [Fin.ext_iff]) hb

theorem capHalfDiagram_val_of_not_mem {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩))
    {x : Fin n} (hxa : x ≠ ⟨i.val, by omega⟩) (hxb : x ≠ ⟨i.val + 1, by omega⟩)
    (hxu : x ≠ D.val ⟨i.val, by omega⟩) (hxv : x ≠ D.val ⟨i.val + 1, by omega⟩) :
    (capHalfDiagram i D hloop hzero).val x = D.val x :=
  capPerm_of_not_mem (halfDiagram_involutive D) hxa hxb hxu hxv

theorem capHalfDiagram_val_apply {n k : ℕ} (i : Fin (n - 1)) (D : HalfDiagram n k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) (x : Fin n) :
    (capHalfDiagram i D hloop hzero).val x = if x = ⟨i.val, by omega⟩ then ⟨i.val + 1, by omega⟩
      else if x = ⟨i.val + 1, by omega⟩ then ⟨i.val, by omega⟩
      else if D.val x = ⟨i.val, by omega⟩ then
        if D.val ⟨i.val + 1, by omega⟩ =
          ⟨i.val + 1, by omega⟩ then x else D.val ⟨i.val + 1, by omega⟩
      else if D.val x = ⟨i.val + 1, by omega⟩ then
        if D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ then x else D.val ⟨i.val, by omega⟩
      else D.val x := capPerm_apply (halfDiagram_involutive D) (by simp [Fin.ext_iff]) hzero x

end Capping

/-! ### 3. Cell generator matrices, Temperley–Lieb relations, and `cellRep` -/

section GeneratorMatrices

universe u

/-- Matrix representing the Temperley–Lieb generator `e δ i` on `HalfDiagram n k`. -/
def cellGenMatrix (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ)
    (i : Fin (n - 1)) : Matrix (HalfDiagram n k) (HalfDiagram n k) R :=
  Matrix.of fun D' D ↦
    let a : Fin n := ⟨i.val, by omega⟩; let b : Fin n := ⟨i.val + 1, by omega⟩
    if hloop : D.val a = b then if D' = D then δ else 0
    else if hzero : D.val a = a ∧ D.val b = b then 0
    else if D' = capHalfDiagram i D hloop hzero then 1 else 0

theorem cellGenMatrix_def (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) (i : Fin (n - 1)) :
    cellGenMatrix R δ n k i = Matrix.of fun D' D ↦
      let a : Fin n := ⟨i.val, by omega⟩; let b : Fin n := ⟨i.val + 1, by omega⟩
      if hloop : D.val a = b then if D' = D then δ else 0
      else if hzero : D.val a = a ∧ D.val b = b then 0
      else if D' = capHalfDiagram i D hloop hzero then 1 else 0 := by rfl

@[simp] theorem cellGenMatrix_apply_eq_loop {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D' D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    cellGenMatrix R δ n k i D' D = if D' = D then δ else 0 := by
  rw [cellGenMatrix_def]; simp [hloop]

@[simp] theorem cellGenMatrix_apply_zero {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D' D : HalfDiagram n k} (hzero : D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    cellGenMatrix R δ n k i D' D = 0 := by
  rw [cellGenMatrix_def]
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  simp [hzero.1, hzero.2, hne]

@[simp] theorem cellGenMatrix_apply_move {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D' D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    cellGenMatrix R δ n k i D' D = if D' = capHalfDiagram i D hloop hzero then 1 else 0 := by
  rw [cellGenMatrix_def]; simp [hloop, hzero]
private theorem matrix_eq_of_mulVec_single {R : Type u} [CommSemiring R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}
    (h : ∀ x, A *ᵥ Pi.single x 1 = B *ᵥ Pi.single x 1) : A = B := by
  ext y x; simpa [Matrix.mulVec_single] using congrFun (h x) y
private theorem cellGenMatrix_mulVec_single_of_loop {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} (i : Fin (n - 1)) {D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    cellGenMatrix R δ n k i *ᵥ Pi.single D 1 = δ • Pi.single D 1 := by
  ext D'; simp [Matrix.mulVec_single, hloop, Pi.single_apply]
private theorem cellGenMatrix_mulVec_single_of_zero {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} (i : Fin (n - 1)) {D : HalfDiagram n k} (hzero : D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    cellGenMatrix R δ n k i *ᵥ Pi.single D 1 = 0 := by
  ext D'; simp [Matrix.mulVec_single, hzero]
private theorem cellGenMatrix_mulVec_single_of_move {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} (i : Fin (n - 1)) {D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩) (hzero : ¬ (D.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧ D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    cellGenMatrix R δ n k i *ᵥ Pi.single D 1 = Pi.single (capHalfDiagram i D hloop hzero) 1 := by
  ext D'; simp [Matrix.mulVec_single, hloop, hzero, Pi.single_apply]

theorem cellGenMatrix_mul_self (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) (i : Fin (n - 1)) :
    cellGenMatrix R δ n k i * cellGenMatrix R δ n k i = δ • cellGenMatrix R δ n k i := by
  refine matrix_eq_of_mulVec_single fun D ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  by_cases hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩
  · rw [cellGenMatrix_mulVec_single_of_loop δ i hloop, Matrix.mulVec_smul,
      cellGenMatrix_mulVec_single_of_loop δ i hloop]
  · by_cases hzero : D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩
    · simp [cellGenMatrix_mulVec_single_of_zero δ i hzero]
    · rw [cellGenMatrix_mulVec_single_of_move δ i hloop hzero,
        cellGenMatrix_mulVec_single_of_loop δ i (capHalfDiagram_val_left i D hloop hzero)]
private theorem capPerm_adj_eq {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hloop : σ a = b)
    (hbz : ¬ (σ b = b ∧ σ c = c))
    (hτz : ¬ (capPerm σ b c a = a ∧ capPerm σ b c b = b)) :
    capPerm (capPerm σ b c) a b = σ := by
  have hσb : σ b = a := by rw [← hloop, hσ a]
  have hca : σ c ≠ a := fun h ↦ hbc.symm (by rw [← hloop, ← h, hσ c])
  have hτinv := capPerm_involutive hσ b c
  have hτa_val : capPerm σ b c a = if σ c = c then a else σ c := by
    rw [capPerm_apply hσ hbc hbz a, ite_eq_right hab, ite_eq_right hac, ite_eq_left hloop]
  have hτb_val : capPerm σ b c b = c := capPerm_left hσ hbc hbz
  have hτc_val : capPerm σ b c c = b := capPerm_right hσ hbc hbz
  ext x; rw [capPerm_apply hτinv hab hτz]
  by_cases hxa : x = a
  · simp [hxa, hloop]
  by_cases hxb : x = b
  · rw [ite_eq_right hxa, ite_eq_left hxb, hxb, hσb]
  by_cases hxc : x = c
  · rw [hxc, ite_eq_right (fun h ↦ hxa (hxc.trans h)), ite_eq_right (fun h ↦ hxb (hxc.trans h)),
      ite_eq_right (by rw [hτc_val]; exact hab.symm), ite_eq_left hτc_val]
    by_cases hcc : σ c = c
    · rw [ite_eq_left (by simp [hτa_val, hcc]), hcc]
    · rw [ite_eq_right (by rw [hτa_val, ite_eq_right hcc]; exact hca), hτa_val, ite_eq_right hcc]
  · by_cases hxsc : x = σ c
    · have hcc : σ c ≠ c := fun h ↦ hxc (hxsc.trans h)
      have hτx : capPerm σ b c x = a := by
        rw [hxsc, ← show capPerm σ b c a = σ c by simp [hτa_val, hcc], hτinv a]
      rw [ite_eq_right hxa, ite_eq_right hxb, ite_eq_left hτx,
        ite_eq_right (by rw [hτb_val]; exact hbc.symm), hτb_val, hxsc, hσ c]
    · have hτx : capPerm σ b c x = σ x :=
        capPerm_of_not_mem hσ hxb hxc (by rw [hσb]; exact hxa) hxsc
      have hσxa : σ x ≠ a := fun h ↦ hxb (by rw [← hσ x, h, hloop])
      have hσxb : σ x ≠ b := fun h ↦ hxa (by rw [← hσ x, h, hσb])
      rw [ite_eq_right hxa, ite_eq_right hxb, ite_eq_right (by rw [hτx]; exact hσxa),
        ite_eq_right (by rw [hτx]; exact hσxb), hτx]
private theorem cap_cap_adj_of_loop {n k : ℕ} {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) {D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    ∃ (hjl : D.val ⟨j.val, by omega⟩ ≠ ⟨j.val + 1, by omega⟩)
      (hjz : ¬ (D.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        D.val ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩))
      (hil : (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩)
      (hiz : ¬ ((capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        (capHalfDiagram j D hjl hjz).val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)),
      capHalfDiagram i (capHalfDiagram j D hjl hjz) hil hiz = D := by
  have hinv := halfDiagram_involutive D
  have hloop' : D.val ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by rw [← hloop, hinv]
  rcases hadj with hij | hji
  · have hj_eq : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
    have hD_j : D.val ⟨j.val, by omega⟩ = ⟨i.val, by omega⟩ := by rw [hj_eq]; exact hloop'
    have hjl : D.val ⟨j.val, by omega⟩ ≠ ⟨j.val + 1, by omega⟩ := by
      rw [hD_j]; simp [Fin.ext_iff]; omega
    have hjz : ¬ (D.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        D.val ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩) := by
      rintro ⟨h1, _⟩; rw [hD_j] at h1; exact absurd (congrArg Fin.val h1) (by simp; omega)
    have hDj_b : (capHalfDiagram j D hjl hjz).val ⟨i.val + 1, by omega⟩ =
      ⟨j.val + 1, by omega⟩ := by
      rw [← hj_eq]; exact capHalfDiagram_val_left j D hjl hjz
    have hil : (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg (capHalfDiagram j D hjl hjz).val h
      rw [halfDiagram_involutive _, hDj_b] at this; exact absurd (congrArg Fin.val this) (by
        simp; omega)
    have hiz : ¬ ((capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        (capHalfDiagram j D hjl hjz).val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) := by
      rintro ⟨_, h2⟩; rw [hDj_b] at h2; exact absurd (congrArg Fin.val h2) (by simp; omega)
    refine ⟨hjl, hjz, hil, hiz, Subtype.ext ?_⟩
    have hτ : (capHalfDiagram j D hjl hjz).val =
        capPerm D.val ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by dsimp [capHalfDiagram]; rw
          [hj_eq]
    have hcap := capPerm_adj_eq hinv ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      hloop (by rwa [← hj_eq]) (by rwa [← hτ])
    change capPerm (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = D.val
    rw [hτ]; exact hcap
  · have hj1_eq : (⟨j.val + 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := Fin.ext hji
    have hD_j1 : D.val ⟨j.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by rw [hj1_eq]; exact hloop
    have hjl : D.val ⟨j.val, by omega⟩ ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; have := congrArg D.val h; rw [hinv, hD_j1] at this
      exact absurd (congrArg Fin.val this) (by simp; omega)
    have hjz : ¬ (D.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        D.val ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩) := by
      rintro ⟨_, h2⟩; rw [hD_j1] at h2; exact absurd (congrArg Fin.val h2) (by simp; omega)
    have hDj_a : (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ := by
      rw [← hj1_eq]; exact capHalfDiagram_val_right j D hjl hjz
    have hil : (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩ := by
      rw [hDj_a]; simp [Fin.ext_iff]; omega
    have hiz : ¬ ((capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        (capHalfDiagram j D hjl hjz).val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) := by
      rintro ⟨h1, _⟩; rw [hDj_a] at h1; exact absurd (congrArg Fin.val h1) (by simp; omega)
    refine ⟨hjl, hjz, hil, hiz, Subtype.ext ?_⟩
    have hab_j : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hab_i : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hτ : (capHalfDiagram j D hjl hjz).val =
        capPerm D.val ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
      dsimp [capHalfDiagram]; rw [capPerm_swap_endpoints hinv hab_j hjz, hj1_eq]
    have hcap := capPerm_adj_eq hinv ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      hab_i.symm (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hloop'
      (fun ⟨h1, _⟩ ↦ hab_i (h1.symm.trans hloop)) (by rw [← hτ]; exact fun ⟨h1, h2⟩ ↦ hiz ⟨h2,
        h1⟩)
    change capPerm (capHalfDiagram j D hjl hjz).val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = D.val
    rw [capPerm_swap_endpoints (halfDiagram_involutive _) hab_i hiz, hτ]; exact hcap
private theorem cellGenMatrix_mul_adj_mulVec_single_of_loop {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} {i j : Fin (n - 1)} (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    {D : HalfDiagram n k} (hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    cellGenMatrix R δ n k i *ᵥ (cellGenMatrix R δ n k j *ᵥ Pi.single D 1) = Pi.single D 1 := by
  obtain ⟨hjl, hjz, hil, hiz, hcap⟩ := cap_cap_adj_of_loop hadj hloop
  rw [cellGenMatrix_mulVec_single_of_move δ j hjl hjz,
    cellGenMatrix_mulVec_single_of_move δ i hil hiz, hcap]

theorem cellGenMatrix_mul_adj (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ)
    {i j : Fin (n - 1)} (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    cellGenMatrix R δ n k i * cellGenMatrix R δ n k j * cellGenMatrix R δ n k i =
      cellGenMatrix R δ n k i := by
  refine matrix_eq_of_mulVec_single fun D ↦ ?_
  rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩
  · rw [cellGenMatrix_mulVec_single_of_loop δ i hloop, Matrix.mulVec_smul, Matrix.mulVec_smul,
      cellGenMatrix_mul_adj_mulVec_single_of_loop δ hadj hloop]
  · by_cases hzero : D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩
    · simp [cellGenMatrix_mulVec_single_of_zero δ i hzero]
    · rw [cellGenMatrix_mulVec_single_of_move δ i hloop hzero]
      exact cellGenMatrix_mul_adj_mulVec_single_of_loop δ hadj
        (capHalfDiagram_val_left i D hloop hzero)
private theorem capPerm_eq_self_of_ne {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a b x : Fin n} (hab : a ≠ b) (hzero : ¬ (σ a = a ∧ σ b = b)) (hxa : x ≠ a) (hxb : x ≠ b) :
    capPerm σ a b x = x ↔ σ x = x ∨ (σ x = a ∧ σ b = b) ∨ (σ x = b ∧ σ a = a) := by
  rw [capPerm_apply hσ hab hzero x, ite_eq_right hxa, ite_eq_right hxb]
  by_cases h1 : σ x = a
  · rw [ite_eq_left h1]; by_cases hb : σ b = b
    · rw [ite_eq_left hb]; simp [h1, hb]
    · rw [ite_eq_right hb]
      refine ⟨fun h ↦ absurd (by rw [← h1, ← h, hσ b]) hab, fun h ↦ ?_⟩
      rcases h with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd (h.symm.trans h1) hxa
      · exact absurd h hb
      · exact absurd (h1.symm.trans h) hab
  · rw [ite_eq_right h1]; by_cases h2 : σ x = b
    · rw [ite_eq_left h2]; by_cases ha : σ a = a
      · rw [ite_eq_left ha]; simp [h2, ha]
      · rw [ite_eq_right ha]
        refine ⟨fun h ↦ absurd (by rw [← h2, ← h, hσ a]) hab.symm, fun h ↦ ?_⟩
        rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (h.symm.trans h2) hxb
        · exact absurd (h.symm.trans h2) hab
        · exact absurd h ha
    · rw [ite_eq_right h2]; simp [h1, h2]
private theorem capPerm_eq_pair_of_ne {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (h12a : a₁ ≠ a₂)
    (h12b : a₁ ≠ b₂) (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂)
    (hz₁ : ¬ (σ a₁ = a₁ ∧ σ b₁ = b₁)) (hl₂ : σ a₂ ≠ b₂) :
    capPerm σ a₁ b₁ a₂ = b₂ ↔ (σ a₂ = a₁ ∧ σ b₂ = b₁) ∨ (σ a₂ = b₁ ∧ σ b₂ = a₁) := by
  rw [capPerm_apply hσ hab₁ hz₁ a₂, ite_eq_right h12a.symm, ite_eq_right h22a.symm]
  by_cases h1 : σ a₂ = a₁
  · rw [ite_eq_left h1]; by_cases hb : σ b₁ = b₁
    · rw [ite_eq_left hb]; refine ⟨fun h ↦ absurd h hab₂, fun h ↦ ?_⟩
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd (by rw [← hb, ← h, hσ b₂]) h22b.symm
      · exact absurd (h1.symm.trans h) hab₁
    · rw [ite_eq_right hb]
      refine ⟨fun h ↦ Or.inl ⟨h1, by rw [← h, hσ b₁]⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · rw [← h, hσ b₂]
      · exact absurd (h1.symm.trans h) hab₁
  · rw [ite_eq_right h1]; by_cases h2 : σ a₂ = b₁
    · rw [ite_eq_left h2]; by_cases ha : σ a₁ = a₁
      · rw [ite_eq_left ha]; refine ⟨fun h ↦ absurd h hab₂, fun h ↦ ?_⟩
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (h2.symm.trans h) hab₁.symm
        · exact absurd (by rw [← ha, ← h, hσ b₂]) h12b.symm
      · rw [ite_eq_right ha]
        refine ⟨fun h ↦ Or.inr ⟨h2, by rw [← h, hσ a₁]⟩, fun h ↦ ?_⟩
        rcases h with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (h2.symm.trans h) hab₁.symm
        · rw [← h, hσ b₂]
    · rw [ite_eq_right h2]; simp [hl₂, h1, h2]
private theorem capPerm_zero_symm {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂)
    (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂) (hz₁ : ¬ (σ a₁ = a₁ ∧ σ b₁ = b₁))
    (hz₂ : ¬ (σ a₂ = a₂ ∧ σ b₂ = b₂))
    (hz : capPerm σ a₁ b₁ a₂ = a₂ ∧ capPerm σ a₁ b₁ b₂ = b₂) :
    capPerm σ a₂ b₂ a₁ = a₁ ∧ capPerm σ a₂ b₂ b₁ = b₁ := by
  obtain ⟨hza, hzb⟩ := hz
  rw [capPerm_eq_self_of_ne hσ hab₁ hz₁ h12a.symm h22a.symm] at hza
  rw [capPerm_eq_self_of_ne hσ hab₁ hz₁ h12b.symm h22b.symm] at hzb
  rw [capPerm_eq_self_of_ne hσ hab₂ hz₂ h12a h12b, capPerm_eq_self_of_ne hσ hab₂ hz₂ h22a h22b]
  rcases hza with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hzb with g | ⟨g, g'⟩ | ⟨g, g'⟩
  · exact absurd ⟨h, g⟩ hz₂
  · exact ⟨Or.inr (Or.inr ⟨by rw [← g, hσ], h⟩), Or.inl g'⟩
  · exact ⟨Or.inl g', Or.inr (Or.inr ⟨by rw [← g, hσ], h⟩)⟩
  · exact ⟨Or.inr (Or.inl ⟨by rw [← h, hσ], g⟩), Or.inl h'⟩
  · exact absurd (σ.injective (h.trans g.symm)) hab₂
  · exact absurd (σ.injective (h.trans g'.symm)) h12a.symm
  · exact ⟨Or.inl h', Or.inr (Or.inl ⟨by rw [← h, hσ], g⟩)⟩
  · exact absurd (σ.injective (g.trans h'.symm)) h12b.symm
  · exact absurd (σ.injective (h.trans g.symm)) hab₂
private theorem capPerm_comm_partner_cross {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a₁ b₁ a₂ b₂ x : Fin n} (hab₂ : a₂ ≠ b₂) (h12b : a₁ ≠ b₂) (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂)
    (hx3 : x ≠ a₂) (hx4 : x ≠ b₂) (hx_eq : x = σ a₁) (hτ₁x : capPerm σ a₁ b₁ x = σ b₁)
    (hba₂ : σ b₁ = a₂) : capPerm (capPerm σ a₁ b₁) a₂ b₂ x =
      if capPerm σ a₂ b₂ b₁ = b₁ then x else capPerm σ a₂ b₂ b₁ := by
  have hτ₁ := capPerm_involutive hσ a₁ b₁
  have hτ₁a₂ : capPerm σ a₁ b₁ a₂ = x := by rw [← hba₂, ← hτ₁x, hτ₁ x]
  have hL : capPerm (capPerm σ a₁ b₁) a₂ b₂ x =
      if capPerm σ a₁ b₁ b₂ = b₂ then x else capPerm σ a₁ b₁ b₂ := by
    conv_lhs => rw [← hτ₁a₂, capPerm_partner_left hab₂ (fun h ↦ hx3 (hτ₁a₂.symm.trans h))]
    rw [hτ₁a₂]
  have hτ₁b₂ : capPerm σ a₁ b₁ b₂ = σ b₂ := capPerm_of_not_mem hσ h12b.symm h22b.symm
    (fun h ↦ hx4 (by rw [hx_eq, ← h])) (fun h ↦ hab₂ (by rw [← hba₂, h]))
  have hτ₂b₁ : capPerm σ a₂ b₂ b₁ = if σ b₂ = b₂ then b₁ else σ b₂ := by
    conv_lhs => rw [show b₁ = σ a₂ by rw [← hba₂, hσ b₁], capPerm_partner_left hab₂
      (fun h ↦ h22a (by have g := congrArg σ hba₂; rwa [hσ b₁, h] at g))]
    rw [← hba₂, hσ b₁]
  have hne : σ b₂ ≠ b₁ := fun g ↦ hab₂ (by
    have g' := congrArg σ g; rw [hσ b₂, hba₂] at g'; exact g'.symm)
  rw [hL, hτ₁b₂, hτ₂b₁]; by_cases h : σ b₂ = b₂ <;> simp [h, hne]
private theorem capPerm_comm_partner {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    (a₁ b₁ a₂ b₂ x : Fin n) (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂)
    (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂) (hx1 : x ≠ a₁) (hx3 : x ≠ a₂) (hx4 : x ≠ b₂)
    (hxa1 : σ x = a₁) (hz₂ : ¬ (σ a₂ = a₂ ∧ σ b₂ = b₂))
    (hz₁₂ : ¬ (capPerm σ a₁ b₁ a₂ = a₂ ∧ capPerm σ a₁ b₁ b₂ = b₂)) :
    capPerm (capPerm σ a₁ b₁) a₂ b₂ x = capPerm (capPerm σ a₂ b₂) a₁ b₁ x := by
  have hx_eq : x = σ a₁ := by rw [← hxa1, hσ x]
  have ha₁_ne : σ a₁ ≠ a₁ := fun h ↦ hx1 (hx_eq.trans h)
  have hτ₁ := capPerm_involutive hσ a₁ b₁
  have hτ₂a₁ : capPerm σ a₂ b₂ a₁ = x := by
    rw [capPerm_of_not_mem hσ h12a h12b (fun h ↦ hx3 (by rw [hx_eq, h, hσ a₂]))
      (fun h ↦ hx4 (by rw [hx_eq, h, hσ b₂])), hx_eq]
  have hR : capPerm (capPerm σ a₂ b₂) a₁ b₁ x =
      if capPerm σ a₂ b₂ b₁ = b₁ then x else capPerm σ a₂ b₂ b₁ := by
    conv_lhs => rw [← hτ₂a₁, capPerm_partner_left hab₁ (fun h ↦ hx1 (hτ₂a₁.symm.trans h))]
    rw [hτ₂a₁]
  rw [hR]; by_cases hbb₁ : σ b₁ = b₁
  · have hτ₁x : capPerm σ a₁ b₁ x = x := by
      rw [hx_eq, capPerm_partner_left hab₁ ha₁_ne, ite_eq_left hbb₁]
    have hτ₂b₁ : capPerm σ a₂ b₂ b₁ = b₁ := by
      rw [capPerm_of_not_mem hσ h22a h22b
        (fun h ↦ h22a (by have := congrArg σ h; rwa [hbb₁, hσ a₂] at this))
        (fun h ↦ h22b (by have := congrArg σ h; rwa [hbb₁, hσ b₂] at this)), hbb₁]
    rw [capPerm_of_not_mem hτ₁ hx3 hx4 (fun h ↦ hx3 (by rw [← hτ₁x, h, hτ₁ a₂]))
      (fun h ↦ hx4 (by rw [← hτ₁x, h, hτ₁ b₂])), hτ₁x, ite_eq_left hτ₂b₁]
  · have hτ₁x : capPerm σ a₁ b₁ x = σ b₁ := by
      rw [hx_eq, capPerm_partner_left hab₁ ha₁_ne, ite_eq_right hbb₁]
    by_cases hba₂ : σ b₁ = a₂
    · exact capPerm_comm_partner_cross hσ hab₂ h12b h22a h22b hx3 hx4 hx_eq hτ₁x hba₂
    · by_cases hbb₂ : σ b₁ = b₂
      · rw [capPerm_swap_endpoints hτ₁ hab₂ hz₁₂, capPerm_swap_endpoints hσ hab₂ hz₂]
        exact capPerm_comm_partner_cross hσ hab₂.symm h12a h22b h22a hx4 hx3 hx_eq hτ₁x hbb₂
      · have hτ₂b₁ : capPerm σ a₂ b₂ b₁ = σ b₁ := capPerm_of_not_mem hσ h22a h22b
          (fun h ↦ hba₂ (by rw [h, hσ a₂])) (fun h ↦ hbb₂ (by rw [h, hσ b₂]))
        rw [capPerm_of_not_mem hτ₁ hx3 hx4 (fun h ↦ hba₂ (by rw [← hτ₁x, h, hτ₁ a₂]))
          (fun h ↦ hbb₂ (by rw [← hτ₁x, h, hτ₁ b₂])), hτ₁x, hτ₂b₁, ite_eq_right hbb₁]
private theorem capPerm_comm_end {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h22a : b₁ ≠ a₂)
    (h22b : b₁ ≠ b₂) (hz₁ : ¬ (σ a₁ = a₁ ∧ σ b₁ = b₁))
    (hz₂₁ : ¬ (capPerm σ a₂ b₂ a₁ = a₁ ∧ capPerm σ a₂ b₂ b₁ = b₁)) :
    capPerm (capPerm σ a₁ b₁) a₂ b₂ a₁ = capPerm (capPerm σ a₂ b₂) a₁ b₁ a₁ := by
  have hτ₁ := capPerm_involutive hσ a₁ b₁; have h := capPerm_left hσ hab₁ hz₁
  rw [capPerm_left (capPerm_involutive hσ a₂ b₂) hab₁ hz₂₁, capPerm_of_not_mem hτ₁ h12a h12b
    (fun h' ↦ h22a (by have := congrArg (capPerm σ a₁ b₁) h'; rwa [h, hτ₁] at this))
    (fun h' ↦ h22b (by have := congrArg (capPerm σ a₁ b₁) h'; rwa [h, hτ₁] at this)), h]
private theorem capPerm_comm {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    (a₁ b₁ a₂ b₂ : Fin n) (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂)
    (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂) (hz₁ : ¬ (σ a₁ = a₁ ∧ σ b₁ = b₁))
    (hz₂ : ¬ (σ a₂ = a₂ ∧ σ b₂ = b₂))
    (hz₁₂ : ¬ (capPerm σ a₁ b₁ a₂ = a₂ ∧ capPerm σ a₁ b₁ b₂ = b₂))
    (hz₂₁ : ¬ (capPerm σ a₂ b₂ a₁ = a₁ ∧ capPerm σ a₂ b₂ b₁ = b₁)) :
    capPerm (capPerm σ a₁ b₁) a₂ b₂ = capPerm (capPerm σ a₂ b₂) a₁ b₁ := by
  have hτ₁ := capPerm_involutive hσ a₁ b₁; have hτ₂ := capPerm_involutive hσ a₂ b₂
  refine Perm.ext fun x ↦ ?_
  by_cases hx1 : x = a₁; · subst hx1; exact capPerm_comm_end hσ hab₁ h12a h12b h22a h22b hz₁ hz₂₁
  by_cases hx2 : x = b₁
  · subst hx2; rw [capPerm_swap_endpoints hσ hab₁ hz₁, capPerm_swap_endpoints hτ₂ hab₁ hz₂₁]
    exact capPerm_comm_end hσ hab₁.symm h22a h22b h12a h12b
      (fun h ↦ hz₁ ⟨h.2, h.1⟩) (fun h ↦ hz₂₁ ⟨h.2, h.1⟩)
  by_cases hx3 : x = a₂
  · subst hx3; exact (capPerm_comm_end hσ hab₂ h12a.symm h22a.symm h12b.symm h22b.symm hz₂
    hz₁₂).symm
  by_cases hx4 : x = b₂
  · subst hx4; rw [capPerm_swap_endpoints hσ hab₂ hz₂, capPerm_swap_endpoints hτ₁ hab₂ hz₁₂]
    exact (capPerm_comm_end hσ hab₂.symm h12b.symm h22b.symm h12a.symm h22a.symm
      (fun h ↦ hz₂ ⟨h.2, h.1⟩) (fun h ↦ hz₁₂ ⟨h.2, h.1⟩)).symm
  by_cases hxa1 : σ x = a₁
  · exact capPerm_comm_partner hσ a₁ b₁ a₂ b₂ x hab₁ hab₂ h12a h12b h22a h22b hx1 hx3 hx4 hxa1
      hz₂ hz₁₂
  by_cases hxb1 : σ x = b₁
  · rw [capPerm_swap_endpoints hσ hab₁ hz₁, capPerm_swap_endpoints hτ₂ hab₁ hz₂₁]
    exact capPerm_comm_partner hσ b₁ a₁ a₂ b₂ x hab₁.symm hab₂ h22a h22b h12a h12b
      hx2 hx3 hx4 hxb1 hz₂ (by rw [← capPerm_swap_endpoints hσ hab₁ hz₁]; exact hz₁₂)
  by_cases hxa2 : σ x = a₂
  · exact (capPerm_comm_partner hσ a₂ b₂ a₁ b₁ x hab₂ hab₁ h12a.symm h22a.symm h12b.symm h22b.symm
      hx3 hx1 hx2 hxa2 hz₁ hz₂₁).symm
  by_cases hxb2 : σ x = b₂
  · rw [capPerm_swap_endpoints hσ hab₂ hz₂, capPerm_swap_endpoints hτ₁ hab₂ hz₁₂]
    exact (capPerm_comm_partner hσ b₂ a₂ a₁ b₁ x hab₂.symm hab₁ h12b.symm h22b.symm h12a.symm
      h22a.symm hx4 hx1 hx2 hxb2 hz₁
      (by rw [← capPerm_swap_endpoints hσ hab₂ hz₂]; exact hz₂₁)).symm
  · have hτ₁x : capPerm σ a₁ b₁ x = σ x := capPerm_of_not_mem hσ hx1 hx2
      (fun h ↦ hxa1 (by rw [h, hσ a₁])) (fun h ↦ hxb1 (by rw [h, hσ b₁]))
    have hτ₂x : capPerm σ a₂ b₂ x = σ x := capPerm_of_not_mem hσ hx3 hx4
      (fun h ↦ hxa2 (by rw [h, hσ a₂])) (fun h ↦ hxb2 (by rw [h, hσ b₂]))
    rw [capPerm_of_not_mem hτ₁ hx3 hx4 (fun h ↦ hxa2 (by rw [← hτ₁ a₂, ← h, hτ₁x]))
        (fun h ↦ hxb2 (by rw [← hτ₁ b₂, ← h, hτ₁x])),
      capPerm_of_not_mem hτ₂ hx1 hx2 (fun h ↦ hxa1 (by rw [← hτ₂ a₁, ← h, hτ₂x]))
        (fun h ↦ hxb1 (by rw [← hτ₂ b₁, ← h, hτ₂x])), hτ₁x, hτ₂x]
private theorem cap_comm_mulVec_single_of_loop {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} {i j : Fin (n - 1)} {a₁ b₁ a₂ b₂ : Fin n}
    (ha₁ : a₁ = ⟨i.val, by omega⟩) (hb₁ : b₁ = ⟨i.val + 1, by omega⟩)
    (ha₂ : a₂ = ⟨j.val, by omega⟩) (hb₂ : b₂ = ⟨j.val + 1, by omega⟩)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂)
    {D : HalfDiagram n k} (hi_loop : D.val a₁ = b₁) :
    cellGenMatrix R δ n k i *ᵥ (cellGenMatrix R δ n k j *ᵥ Pi.single D 1) =
      cellGenMatrix R δ n k j *ᵥ (cellGenMatrix R δ n k i *ᵥ Pi.single D 1) := by
  subst ha₁ hb₁ ha₂ hb₂; have hinv := halfDiagram_involutive D
  by_cases hj_loop : D.val ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩
  · simp [cellGenMatrix_mulVec_single_of_loop δ j hj_loop,
      cellGenMatrix_mulVec_single_of_loop δ i hi_loop, Matrix.mulVec_smul]
  · by_cases hj_zero : D.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        D.val ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩
    · simp [cellGenMatrix_mulVec_single_of_zero δ j hj_zero,
        cellGenMatrix_mulVec_single_of_loop δ i hi_loop, Matrix.mulVec_smul]
    · have hDj : (capHalfDiagram j D hj_loop hj_zero).val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩
      := by
        rw [capHalfDiagram_val_of_not_mem j D hj_loop hj_zero h12a h12b
          (fun h ↦ h22a (by have := congrArg D.val h; rwa [hi_loop, hinv] at this))
          (fun h ↦ h22b (by have := congrArg D.val h; rwa [hi_loop, hinv] at this)), hi_loop]
      rw [cellGenMatrix_mulVec_single_of_move δ j hj_loop hj_zero,
        cellGenMatrix_mulVec_single_of_loop δ i hi_loop, Matrix.mulVec_smul,
        cellGenMatrix_mulVec_single_of_loop δ i hDj,
        cellGenMatrix_mulVec_single_of_move δ j hj_loop hj_zero]
private theorem cap_comm_mulVec_single_of_zero {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} {i j : Fin (n - 1)} {a₁ b₁ a₂ b₂ : Fin n}
    (ha₁ : a₁ = ⟨i.val, by omega⟩) (hb₁ : b₁ = ⟨i.val + 1, by omega⟩)
    (ha₂ : a₂ = ⟨j.val, by omega⟩) (hb₂ : b₂ = ⟨j.val + 1, by omega⟩)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h22a : b₁ ≠ a₂) (h22b : b₁ ≠ b₂)
    {D : HalfDiagram n k} (hi_zero : D.val a₁ = a₁ ∧ D.val b₁ = b₁) :
    cellGenMatrix R δ n k i *ᵥ (cellGenMatrix R δ n k j *ᵥ Pi.single D 1) =
      cellGenMatrix R δ n k j *ᵥ (cellGenMatrix R δ n k i *ᵥ Pi.single D 1) := by
  subst ha₁ hb₁ ha₂ hb₂; have hinv := halfDiagram_involutive D
  rw [cellGenMatrix_mulVec_single_of_zero δ i hi_zero, Matrix.mulVec_zero]
  by_cases hj_loop : D.val ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩
  · simp [cellGenMatrix_mulVec_single_of_loop δ j hj_loop, Matrix.mulVec_smul,
      cellGenMatrix_mulVec_single_of_zero δ i hi_zero]
  · by_cases hj_zero : D.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        D.val ⟨j.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩
    · simp [cellGenMatrix_mulVec_single_of_zero δ j hj_zero]
    · have hDj : (capHalfDiagram j D hj_loop hj_zero).val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
          (capHalfDiagram j D hj_loop hj_zero).val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
        ⟨by rw [capHalfDiagram_val_of_not_mem j D hj_loop hj_zero h12a h12b
            (fun h ↦ h12a (by have := congrArg D.val h; rwa [hi_zero.1, hinv] at this))
            (fun h ↦ h12b (by have := congrArg D.val h; rwa [hi_zero.1, hinv] at this)),
              hi_zero.1],
         by rw [capHalfDiagram_val_of_not_mem j D hj_loop hj_zero h22a h22b
            (fun h ↦ h22a (by have := congrArg D.val h; rwa [hi_zero.2, hinv] at this))
            (fun h ↦ h22b (by have := congrArg D.val h; rwa [hi_zero.2, hinv] at this)),
              hi_zero.2]⟩
      rw [cellGenMatrix_mulVec_single_of_move δ j hj_loop hj_zero,
        cellGenMatrix_mulVec_single_of_zero δ i hDj]
private theorem capPerm_eq_of_pair {n : ℕ} {σ : Perm (Fin n)} (hσ : Function.Involutive σ)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂) (h12a : a₁ ≠ a₂) (h22b : b₁ ≠ b₂)
    (hz₁ : ¬ (σ a₁ = a₁ ∧ σ b₁ = b₁)) (hz₂ : ¬ (σ a₂ = a₂ ∧ σ b₂ = b₂))
    (h1 : σ a₂ = a₁) (h2 : σ b₂ = b₁) : capPerm σ a₁ b₁ = capPerm σ a₂ b₂ := by
  have h1' : σ a₁ = a₂ := by rw [← h1, hσ a₂]
  have h2' : σ b₁ = b₂ := by rw [← h2, hσ b₂]
  have ha₁ : σ a₁ ≠ a₁ := fun h ↦ h12a.symm (h1'.symm.trans h)
  have hb₁ : σ b₁ ≠ b₁ := fun h ↦ h22b.symm (h2'.symm.trans h)
  have ha₂ : σ a₂ ≠ a₂ := fun h ↦ h12a (h1.symm.trans h)
  have hb₂ : σ b₂ ≠ b₂ := fun h ↦ h22b (h2.symm.trans h)
  ext x; by_cases hx1 : x = a₁
  · rw [hx1, capPerm_left hσ hab₁ hz₁, ← h1, capPerm_partner_left hab₂ ha₂, ite_eq_right hb₂, h2]
  by_cases hx2 : x = b₁
  · rw [hx2, capPerm_right hσ hab₁ hz₁, ← h2, capPerm_partner_right hσ hab₂ hb₂, ite_eq_right
    ha₂, h1]
  by_cases hx3 : x = a₂
  · rw [hx3, capPerm_left hσ hab₂ hz₂, ← h1', capPerm_partner_left hab₁ ha₁, ite_eq_right hb₁,
    h2']
  by_cases hx4 : x = b₂
  · rw [hx4, capPerm_right hσ hab₂ hz₂, ← h2', capPerm_partner_right hσ hab₁ hb₁, ite_eq_right
    ha₁, h1']
  · rw [capPerm_of_not_mem hσ hx1 hx2 (by rw [h1']; exact hx3) (by rw [h2']; exact hx4),
      capPerm_of_not_mem hσ hx3 hx4 (by rw [h1]; exact hx1) (by rw [h2]; exact hx2)]
private theorem cap_comm_mulVec_single_of_lt {R : Type u} [CommSemiring R] (δ : R)
    {n k : ℕ} {i j : Fin (n - 1)} (hdist : (i : ℕ) + 2 ≤ j) (D : HalfDiagram n k) :
    cellGenMatrix R δ n k i *ᵥ (cellGenMatrix R δ n k j *ᵥ Pi.single D 1) =
      cellGenMatrix R δ n k j *ᵥ (cellGenMatrix R δ n k i *ᵥ Pi.single D 1) := by
  let a₁ : Fin n := ⟨i.val, by omega⟩; let b₁ : Fin n := ⟨i.val + 1, by omega⟩
  let a₂ : Fin n := ⟨j.val, by omega⟩; let b₂ : Fin n := ⟨j.val + 1, by omega⟩
  have hab₁ : a₁ ≠ b₁ := by simp [a₁, b₁, Fin.ext_iff]
  have hab₂ : a₂ ≠ b₂ := by simp [a₂, b₂, Fin.ext_iff]
  have h12a : a₁ ≠ a₂ := by simp [a₁, a₂, Fin.ext_iff]; omega
  have h12b : a₁ ≠ b₂ := by simp [a₁, b₂, Fin.ext_iff]; omega
  have h22a : b₁ ≠ a₂ := by simp [b₁, a₂, Fin.ext_iff]; omega
  have h22b : b₁ ≠ b₂ := by simp [b₁, b₂, Fin.ext_iff]; omega
  have hinv := halfDiagram_involutive D
  by_cases hi_loop : D.val a₁ = b₁
  · exact cap_comm_mulVec_single_of_loop δ rfl rfl rfl rfl h12a h12b h22a h22b hi_loop
  by_cases hi_zero : D.val a₁ = a₁ ∧ D.val b₁ = b₁
  · exact cap_comm_mulVec_single_of_zero δ rfl rfl rfl rfl h12a h12b h22a h22b hi_zero
  by_cases hj_loop : D.val a₂ = b₂
  · exact (cap_comm_mulVec_single_of_loop δ rfl rfl rfl rfl h12a.symm h22a.symm h12b.symm
    h22b.symm hj_loop).symm
  by_cases hj_zero : D.val a₂ = a₂ ∧ D.val b₂ = b₂
  · exact (cap_comm_mulVec_single_of_zero δ rfl rfl rfl rfl h12a.symm h22a.symm h12b.symm
    h22b.symm hj_zero).symm
  rw [cellGenMatrix_mulVec_single_of_move δ j hj_loop hj_zero,
    cellGenMatrix_mulVec_single_of_move δ i hi_loop hi_zero]
  have hloop_iff : (capHalfDiagram i D hi_loop hi_zero).val a₂ = b₂ ↔
      (capHalfDiagram j D hj_loop hj_zero).val a₁ = b₁ := by
    simp only [capHalfDiagram]
    rw [capPerm_eq_pair_of_ne hinv hab₁ hab₂ h12a h12b h22a h22b hi_zero hj_loop,
      capPerm_eq_pair_of_ne hinv hab₂ hab₁ h12a.symm h22a.symm h12b.symm h22b.symm hj_zero
        hi_loop]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [← h1, hinv], by rw [← h2, hinv]⟩
    · exact Or.inr ⟨by rw [← h2, hinv], by rw [← h1, hinv]⟩
    · exact Or.inl ⟨by rw [← h1, hinv], by rw [← h2, hinv]⟩
    · exact Or.inr ⟨by rw [← h2, hinv], by rw [← h1, hinv]⟩
  by_cases hDi_loop : (capHalfDiagram i D hi_loop hi_zero).val a₂ = b₂
  · have hDj_loop : (capHalfDiagram j D hj_loop hj_zero).val a₁ = b₁ := hloop_iff.mp hDi_loop
    have hp1 : (D.val a₂ = a₁ ∧ D.val b₂ = b₁) ∨ (D.val a₂ = b₁ ∧ D.val b₂ = a₁) :=
      (capPerm_eq_pair_of_ne hinv hab₁ hab₂ h12a h12b h22a h22b hi_zero hj_loop).mp hDi_loop
    have hDi_eq_Dj : capHalfDiagram i D hi_loop hi_zero = capHalfDiagram j D hj_loop hj_zero := by
      refine Subtype.ext ?_; rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact capPerm_eq_of_pair hinv hab₁ hab₂ h12a h22b hi_zero hj_zero h1 h2
      · rw [show (capHalfDiagram i D hi_loop hi_zero).val = capPerm D.val a₁ b₁ from rfl,
          capPerm_swap_endpoints hinv hab₁ hi_zero]
        exact capPerm_eq_of_pair hinv hab₁.symm hab₂ h22a h12b
          (fun h ↦ hi_zero ⟨h.2, h.1⟩) hj_zero h1 h2
    rw [cellGenMatrix_mulVec_single_of_loop δ i hDj_loop,
      cellGenMatrix_mulVec_single_of_loop δ j hDi_loop, hDi_eq_Dj]
  · have hDj_loop : (capHalfDiagram j D hj_loop hj_zero).val a₁ ≠ b₁ :=
      fun h ↦ hDi_loop (hloop_iff.mpr h)
    by_cases hDi_zero : (capHalfDiagram i D hi_loop hi_zero).val a₂ = a₂ ∧
        (capHalfDiagram i D hi_loop hi_zero).val b₂ = b₂
    · have hDj_zero :=
        capPerm_zero_symm hinv hab₁ hab₂ h12a h12b h22a h22b hi_zero hj_zero hDi_zero
      rw [cellGenMatrix_mulVec_single_of_zero δ j hDi_zero,
        cellGenMatrix_mulVec_single_of_zero δ i hDj_zero]
    · have hDj_zero : ¬ ((capHalfDiagram j D hj_loop hj_zero).val a₁ = a₁ ∧
          (capHalfDiagram j D hj_loop hj_zero).val b₁ = b₁) := fun h ↦
        hDi_zero (capPerm_zero_symm hinv hab₂ hab₁ h12a.symm h22a.symm h12b.symm h22b.symm
          hj_zero hi_zero h)
      rw [cellGenMatrix_mulVec_single_of_move δ i hDj_loop hDj_zero,
        cellGenMatrix_mulVec_single_of_move δ j hDi_loop hDi_zero]
      congr 1; refine Subtype.ext ?_
      exact (capPerm_comm hinv a₁ b₁ a₂ b₂ hab₁ hab₂ h12a h12b h22a h22b
        hi_zero hj_zero hDi_zero hDj_zero).symm

theorem commute_cellGenMatrix (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ)
    {i j : Fin (n - 1)} (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (cellGenMatrix R δ n k i) (cellGenMatrix R δ n k j) := by
  rw [commute_iff_eq]; refine matrix_eq_of_mulVec_single fun D ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rcases hdist with h | h
  · exact cap_comm_mulVec_single_of_lt δ h D
  · exact (cap_comm_mulVec_single_of_lt δ h D).symm

/-- The canonical `R`-algebra representation `TemperleyLieb R δ n →ₐ[R] End(CellModule R δ n k)`
in matrix form on `HalfDiagram n k`. -/
def cellRep (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    TemperleyLieb R δ n →ₐ[R] Matrix (HalfDiagram n k) (HalfDiagram n k) R :=
  TemperleyLieb.lift (cellGenMatrix R δ n k) (cellGenMatrix_mul_self R δ n k)
    (fun h ↦ cellGenMatrix_mul_adj R δ n k h) (fun h ↦ (commute_cellGenMatrix R δ n k h).eq)

theorem cellRep_def (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    cellRep R δ n k = TemperleyLieb.lift (cellGenMatrix R δ n k) (cellGenMatrix_mul_self R δ n k)
      (fun h ↦ cellGenMatrix_mul_adj R δ n k h)
      (fun h ↦ (commute_cellGenMatrix R δ n k h).eq) := by rfl

@[simp] theorem cellRep_e (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) (i : Fin (n - 1)) :
    cellRep R δ n k (e δ i) = cellGenMatrix R δ n k i := by
  rw [cellRep_def]; exact TemperleyLieb.lift_e _ _ _ _ i

theorem cellRep_self (R : Type u) [CommSemiring R] (δ : R) (n : ℕ) (x : TemperleyLieb R δ n) :
    cellRep R δ n n x = aug x • (1 : Matrix (HalfDiagram n n) (HalfDiagram n n) R) := by
  induction x using TemperleyLieb.induction with
  | e i =>
    rw [cellRep_e, aug_e, zero_smul]; ext D' D
    let _ := instUniqueHalfDiagramSelf n; rw [Subsingleton.elim D (trivialHalfDiagram n)]
    have hz : (trivialHalfDiagram n).val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
        (trivialHalfDiagram n).val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := by simp
    rw [cellGenMatrix_apply_zero _ _ hz]; simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp [hx, hy, add_smul]
  | mul x y hx hy => rw [map_mul, hx, hy, map_mul, smul_mul_smul_comm, mul_one]

end GeneratorMatrices

/-! ### 4. The cell module `CellModule R δ n k`, basis, and dimension -/

section CellModule

universe u

/-- The cell module `CellModule R δ n k` of `TemperleyLieb R δ n` over `R`, with standard basis
indexed by `HalfDiagram n k`. -/
structure CellModule (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) : Type u where
  /-- Coordinate function on half-diagrams with `k` defects on `n` points. -/
  toFun : HalfDiagram n k → R

@[ext] theorem CellModule.ext {R : Type u} [CommSemiring R] {δ : R} {n k : ℕ}
    {x y : CellModule R δ n k} (h : ∀ D, x.toFun D = y.toFun D) : x = y := by
  cases x; cases y; congr 1; exact funext h

section Instances

variable {R : Type u}

instance instZeroCellModule [CommSemiring R] (δ : R) (n k : ℕ) : Zero (CellModule R δ n k) :=
  ⟨⟨0⟩⟩
instance instInhabitedCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    Inhabited (CellModule R δ n k) := ⟨0⟩
instance instAddCellModule [CommSemiring R] (δ : R) (n k : ℕ) : Add (CellModule R δ n k) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instSMulNatCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    SMul ℕ (CellModule R δ n k) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp] theorem CellModule.toFun_zero [CommSemiring R] {δ : R} {n k : ℕ} :
    (0 : CellModule R δ n k).toFun = 0 := by rfl

@[simp] theorem CellModule.toFun_add [CommSemiring R] {δ : R} {n k : ℕ}
    (x y : CellModule R δ n k) : (x + y).toFun = x.toFun + y.toFun := by rfl

instance instAddCommMonoidCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    AddCommMonoid (CellModule R δ n k) :=
  Function.Injective.addCommMonoid CellModule.toFun (fun _ _ h ↦ CellModule.ext (congrFun h))
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNegCellModule [CommRing R] (δ : R) (n k : ℕ) : Neg (CellModule R δ n k) :=
  ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSubCellModule [CommRing R] (δ : R) (n k : ℕ) : Sub (CellModule R δ n k) :=
  ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMulIntCellModule [CommRing R] (δ : R) (n k : ℕ) :
    SMul ℤ (CellModule R δ n k) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp] theorem CellModule.toFun_neg [CommRing R] {δ : R} {n k : ℕ}
    (x : CellModule R δ n k) : (-x).toFun = -x.toFun := by rfl

@[simp] theorem CellModule.toFun_sub [CommRing R] {δ : R} {n k : ℕ}
    (x y : CellModule R δ n k) : (x - y).toFun = x.toFun - y.toFun := by rfl

instance instAddCommGroupCellModule [CommRing R] (δ : R) (n k : ℕ) :
    AddCommGroup (CellModule R δ n k) :=
  Function.Injective.addCommGroup CellModule.toFun (fun _ _ h ↦ CellModule.ext (congrFun h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMulCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    SMul R (CellModule R δ n k) := ⟨fun r x ↦ ⟨r • x.toFun⟩⟩

@[simp] theorem CellModule.toFun_smul [CommSemiring R] {δ : R} {n k : ℕ}
    (r : R) (x : CellModule R δ n k) : (r • x).toFun = r • x.toFun := by rfl

instance instModuleRCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    Module R (CellModule R δ n k) :=
  Function.Injective.module R
    { toFun := CellModule.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CellModule.ext (congrFun h)) (fun _ _ ↦ rfl)

instance instSMulTemperleyLiebCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    SMul (TemperleyLieb R δ n) (CellModule R δ n k) :=
  ⟨fun x v ↦ ⟨cellRep R δ n k x *ᵥ v.toFun⟩⟩

@[simp] theorem CellModule.toFun_tl_smul [CommSemiring R] {δ : R} {n k : ℕ}
    (x : TemperleyLieb R δ n) (v : CellModule R δ n k) :
    (x • v).toFun = cellRep R δ n k x *ᵥ v.toFun := by rfl

instance instModuleTemperleyLiebCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    Module (TemperleyLieb R δ n) (CellModule R δ n k) where
  one_smul _ := CellModule.ext fun _ ↦ by simp
  mul_smul _ _ _ := CellModule.ext fun _ ↦ by simp [Matrix.mulVec_mulVec]
  smul_zero _ := CellModule.ext fun _ ↦ by simp
  smul_add _ _ _ := CellModule.ext fun _ ↦ by simp [Matrix.mulVec_add]
  add_smul _ _ _ := CellModule.ext fun _ ↦ by simp [Matrix.add_mulVec]
  zero_smul _ := CellModule.ext fun _ ↦ by simp

instance instIsScalarTowerCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    IsScalarTower R (TemperleyLieb R δ n) (CellModule R δ n k) where
  smul_assoc _ _ _ := CellModule.ext fun _ ↦ by simp [Matrix.smul_mulVec]

instance instSMulCommClassCellModule [CommSemiring R] (δ : R) (n k : ℕ) :
    SMulCommClass R (TemperleyLieb R δ n) (CellModule R δ n k) where
  smul_comm _ _ _ := CellModule.ext fun _ ↦ by simp [Matrix.mulVec_smul]

end Instances

@[simp] theorem CellModule.toFun_sum {R : Type u} [CommSemiring R] {δ : R} {n k : ℕ} {ι : Type*}
    (f : ι → CellModule R δ n k) (s : Finset ι) :
    (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun :=
  map_sum ({ toFun := CellModule.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    CellModule R δ n k →+ (HalfDiagram n k → R)) f s

/-- Canonical `R`-linear equivalence `CellModule R δ n k ≃ₗ[R] (HalfDiagram n k → R)`. -/
def cellModuleEquiv (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    CellModule R δ n k ≃ₗ[R] (HalfDiagram n k → R) where
  toFun := CellModule.toFun; invFun f := ⟨f⟩; left_inv x := by cases x; rfl
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem cellModuleEquiv_def (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    cellModuleEquiv R δ n k =
      { toFun := CellModule.toFun, invFun := fun f ↦ ⟨f⟩,
        left_inv := fun x ↦ by cases x; rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

@[simp] theorem cellModuleEquiv_apply {R : Type u} [CommSemiring R] (δ : R) (n k : ℕ)
    (v : CellModule R δ n k) : cellModuleEquiv R δ n k v = v.toFun := by rfl

@[simp] theorem cellModuleEquiv_symm_apply_toFun {R : Type u} [CommSemiring R] (δ : R) (n k : ℕ)
    (f : HalfDiagram n k → R) : ((cellModuleEquiv R δ n k).symm f).toFun = f := by rfl

/-- The standard `R`-basis of `CellModule R δ n k` indexed by `HalfDiagram n k`. -/
noncomputable def cellBasis (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    Basis (HalfDiagram n k) R (CellModule R δ n k) := Basis.ofEquivFun (cellModuleEquiv R δ n k)

theorem cellBasis_def (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    cellBasis R δ n k = Basis.ofEquivFun (cellModuleEquiv R δ n k) := by rfl

@[simp] theorem toFun_cellBasis {R : Type u} [CommSemiring R] (δ : R) (n k : ℕ)
    (D : HalfDiagram n k) : (cellBasis R δ n k D).toFun = Pi.single D 1 := by
  rw [cellBasis_def, Basis.coe_ofEquivFun, cellModuleEquiv_symm_apply_toFun]

@[simp] theorem cellBasis_repr_apply {R : Type u} [CommSemiring R] (δ : R) (n k : ℕ)
    (v : CellModule R δ n k) (D : HalfDiagram n k) :
    (cellBasis R δ n k).repr v D = v.toFun D := by
  rw [cellBasis_def, Basis.ofEquivFun_repr_apply, cellModuleEquiv_apply]

instance instModuleFreeCellModule (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    Module.Free R (CellModule R δ n k) := Module.Free.of_basis (cellBasis R δ n k)

instance instModuleFiniteCellModule (R : Type u) [CommSemiring R] (δ : R) (n k : ℕ) :
    Module.Finite R (CellModule R δ n k) := Module.Finite.of_basis (cellBasis R δ n k)

theorem finrank_cellModule (K : Type u) [Field K] (δ : K) (n k : ℕ) :
    Module.finrank K (CellModule K δ n k) = halfCount n k := by
  rw [Module.finrank_eq_card_basis (cellBasis K δ n k), card_halfDiagram]

theorem e_smul_cellBasis_of_loop {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    e (n := n) δ i • cellBasis R δ n k D = δ • cellBasis R δ n k D :=
  CellModule.ext fun _ ↦ by simp [cellGenMatrix_mulVec_single_of_loop δ i hloop]

theorem e_smul_cellBasis_of_zero {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D : HalfDiagram n k}
    (hzero : D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
      D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) :
    e (n := n) δ i • cellBasis R δ n k D = 0 :=
  CellModule.ext fun _ ↦ by simp [cellGenMatrix_mulVec_single_of_zero δ i hzero]

theorem e_smul_cellBasis_of_move {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (i : Fin (n - 1)) {D : HalfDiagram n k}
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩)
    (hzero : ¬ (D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
      D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    e (n := n) δ i • cellBasis R δ n k D = cellBasis R δ n k (capHalfDiagram i D hloop hzero) :=
  CellModule.ext fun _ ↦ by simp [cellGenMatrix_mulVec_single_of_move δ i hloop hzero]

theorem tl_smul_cellBasis {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (x : TemperleyLieb R δ n) (D : HalfDiagram n k) :
    x • cellBasis R δ n k D = ∑ D', cellRep R δ n k x D' D • cellBasis R δ n k D' :=
  CellModule.ext fun _ ↦ by simp [Matrix.mulVec_single, Pi.single_apply, Finset.sum_apply]

end CellModule

/-! ### 5. Vanishing of the Jones–Wenzl projection on proper cell modules -/

section JonesWenzl

universe u

theorem cellRep_jonesWenzl_eq_zero {R : Type u} [CommRing R] {δ : R} {n k : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, IsUnit (qInt R δ m)) (hk : k < n) :
    cellRep R δ n k (jonesWenzl δ n) = 0 := by
  refine matrix_eq_of_mulVec_single fun D ↦ ?_
  obtain ⟨m, hm⟩ := D.even_sub; have hn2 : 2 ≤ n := by omega
  have huδ : IsUnit δ := by simpa [qInt_two] using hδ 2 (Finset.mem_Icc.mpr ⟨by omega, hn2⟩)
  obtain ⟨i, hi⟩ := exists_eq_succ_of_lt hk D
  have hjw : cellRep R δ n k (jonesWenzl δ n) * cellGenMatrix R δ n k i = 0 := by
    rw [← cellRep_e, ← map_mul, jonesWenzl_mul_e hδ i, map_zero]
  have hmul := congrArg (fun M ↦ M *ᵥ Pi.single D 1) hjw
  rw [← Matrix.mulVec_mulVec, cellGenMatrix_mulVec_single_of_loop δ i (Fin.ext hi),
    Matrix.mulVec_smul, Matrix.zero_mulVec] at hmul
  have hinv := congrArg (fun v ↦ (↑huδ.unit⁻¹ : R) • v) hmul
  have hunit : (↑huδ.unit⁻¹ : R) * δ = 1 :=
    (congrArg (fun z ↦ (↑huδ.unit⁻¹ : R) * z) huδ.unit_spec.symm).trans huδ.unit.inv_mul
  rw [smul_smul, hunit, one_smul, smul_zero] at hinv
  ext D'; simpa using congrFun hinv D'

theorem jonesWenzl_smul_eq_zero {R : Type u} [CommRing R] {δ : R} {n k : ℕ}
    (hδ : ∀ m ∈ Finset.Icc 1 n, IsUnit (qInt R δ m)) (hk : k < n)
    (v : CellModule R δ n k) : jonesWenzl δ n • v = 0 :=
  CellModule.ext fun _ ↦ by simp [cellRep_jonesWenzl_eq_zero hδ hk]

end JonesWenzl

/-! ### 6. Last-pair subspace, strand-inclusion intertwining, and shift-right generation -/

section LastPaired

universe u

/-- Predicate asserting that the last two sites `m` and `m + 1` of a half-diagram on `m + 2`
points are joined by an arc. -/
def IsLastPaired {m k : ℕ} (D : HalfDiagram (m + 2) k) : Prop := (D.val ⟨m, by omega⟩ : ℕ) = m + 1

theorem isLastPaired_iff {m k : ℕ} {D : HalfDiagram (m + 2) k} :
    IsLastPaired D ↔ (D.val ⟨m, by omega⟩ : ℕ) = m + 1 := Iff.rfl

theorem isLastPaired_iff_val_eq {m k : ℕ} {D : HalfDiagram (m + 2) k} :
    IsLastPaired D ↔ D.val ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  rw [isLastPaired_iff, Fin.ext_iff]

instance instDecidableIsLastPaired {m k : ℕ} : DecidablePred (IsLastPaired (m := m) (k := k)) :=
  fun D ↦ inferInstanceAs (Decidable ((D.val ⟨m, by omega⟩ : ℕ) = m + 1))
private theorem isLastPaired_val_last {m k : ℕ} {D : HalfDiagram (m + 2) k}
    (h : IsLastPaired D) : D.val (Fin.last (m + 1)) = ⟨m, by omega⟩ := by
  have h1 : D.val ⟨m, by omega⟩ = Fin.last (m + 1) := (isLastPaired_iff_val_eq.mp h).trans rfl
  rw [← h1, halfDiagram_involutive D]

/-- Branching bijection between `IsLastPaired` diagrams on `m + 2` points and diagrams on `m`
points with `k` defects. -/
def lastPairedEquiv (m k : ℕ) :
    {D : HalfDiagram (m + 2) k // IsLastPaired D} ≃ HalfDiagram m k where
  toFun D :=
    have hne : D.val.val (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
      rw [isLastPaired_val_last D.property]; simp [Fin.ext_iff]
    let D₁ := HalfDiagram.lastArcEquiv (m + 1) k ⟨D.val, hne⟩
    have hlast : D₁.val (Fin.last m) = Fin.last m := by
      have hcast : (D.val.val (Fin.last (m + 1))).castPred hne = Fin.last m :=
        Fin.ext (by simp [isLastPaired_val_last D.property])
      simpa [D₁, hcast] using HalfDiagram.lastArcEquiv_apply_castPred ⟨D.val, hne⟩
    HalfDiagram.lastDefectEquiv m k ⟨D₁, hlast⟩
  invFun D := let D₁ := (HalfDiagram.lastDefectEquiv m k).symm D
    let D₂ := (HalfDiagram.lastArcEquiv (m + 1) k).symm D₁.val
    have hrm : HalfDiagram.rightmostDefect D₁.val = Fin.last m :=
      (HalfDiagram.eq_rightmostDefect D₁.val D₁.property fun i _ ↦ Fin.le_last i).symm
    ⟨D₂.val, by
      rw [isLastPaired_iff_val_eq]
      have hlast : D₂.val.val (Fin.last (m + 1)) = ⟨m, by omega⟩ := by
        have h := HalfDiagram.lastArcEquiv_symm_apply_last D₁.val; rw [hrm] at h; exact h.trans rfl
      have :=
        congrArg D₂.val.val hlast; rw [halfDiagram_involutive D₂.val] at this; exact this.symm⟩
  left_inv D := Subtype.ext <| by
    dsimp only; rw [Equiv.symm_apply_apply (HalfDiagram.lastDefectEquiv m k) _]
    exact congrArg Subtype.val ((HalfDiagram.lastArcEquiv (m + 1) k).left_inv _)
  right_inv D := by
    dsimp only; have h2 : ∀ h, (⟨HalfDiagram.lastArcEquiv (m + 1) k
        ((HalfDiagram.lastArcEquiv (m + 1) k).symm ((HalfDiagram.lastDefectEquiv m k).symm D).val),
        h⟩ : {E : HalfDiagram (m + 1) (k + 1) // E.val (Fin.last m) = Fin.last m}) =
        (HalfDiagram.lastDefectEquiv m k).symm D :=
      fun _ ↦ Subtype.ext ((HalfDiagram.lastArcEquiv (m + 1) k).apply_symm_apply _)
    rw [h2, Equiv.apply_symm_apply]

theorem lastPairedEquiv_apply_val {m k : ℕ}
    (D : {D : HalfDiagram (m + 2) k // IsLastPaired D}) (i : Fin m) :
    ((lastPairedEquiv m k D).val i : ℕ) = (D.val.val ⟨i.val, by omega⟩ : ℕ) := by
  have hne : D.val.val (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
    rw [isLastPaired_val_last D.property]; simp [Fin.ext_iff]
  have hlast : (HalfDiagram.lastArcEquiv (m + 1) k ⟨D.val, hne⟩).val (Fin.last m) = Fin.last m := by
    have hcast : (D.val.val (Fin.last (m + 1))).castPred hne = Fin.last m :=
      Fin.ext (by simp [isLastPaired_val_last D.property])
    simpa [hcast] using HalfDiagram.lastArcEquiv_apply_castPred ⟨D.val, hne⟩
  have h1 := congrArg Fin.val (HalfDiagram.lastDefectEquiv_apply_castSucc
    ⟨HalfDiagram.lastArcEquiv (m + 1) k ⟨D.val, hne⟩, hlast⟩ i)
  have hi_ne : D.val.val i.castSucc.castSucc ≠ Fin.last (m + 1) := fun h ↦ by
    have := congrArg D.val.val h; rw [halfDiagram_involutive D.val,
      isLastPaired_val_last D.property] at this
    exact absurd (congrArg Fin.val this) (by simp; omega)
  have h2 := congrArg Fin.val (HalfDiagram.lastArcEquiv_apply_castSucc ⟨D.val, hne⟩ hi_ne)
  change ((HalfDiagram.lastDefectEquiv m k
    ⟨HalfDiagram.lastArcEquiv (m + 1) k ⟨D.val, hne⟩, hlast⟩).val i : ℕ) = _
  rw [Fin.val_castSucc] at h1 h2; exact h1.trans h2

@[simp] theorem lastPairedEquiv_symm_isLastPaired {m k : ℕ} (D : HalfDiagram m k) :
    IsLastPaired ((lastPairedEquiv m k).symm D).val := ((lastPairedEquiv m k).symm D).property

@[simp] theorem lastPairedEquiv_symm_apply_val_castAdd {m k : ℕ} (D : HalfDiagram m k) (i : Fin
  m) :
    ((lastPairedEquiv m k).symm D).val.val ⟨i.val, by omega⟩ = ⟨(D.val i).val, by omega⟩ := by
  have h := lastPairedEquiv_apply_val ((lastPairedEquiv m k).symm D) i
  rw [(lastPairedEquiv m k).apply_symm_apply D] at h; exact Fin.ext h.symm

@[simp] theorem lastPairedEquiv_symm_apply_m {m k : ℕ} (D : HalfDiagram m k) :
    ((lastPairedEquiv m k).symm D).val.val ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ :=
  isLastPaired_iff_val_eq.mp ((lastPairedEquiv m k).symm D).property

@[simp] theorem lastPairedEquiv_symm_apply_last {m k : ℕ} (D : HalfDiagram m k) :
    ((lastPairedEquiv m k).symm D).val.val ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
  have h := congrArg ((lastPairedEquiv m k).symm D).val.val (lastPairedEquiv_symm_apply_m D)
  rw [halfDiagram_involutive ((lastPairedEquiv m k).symm D).val] at h; exact h.symm

/-- The `R`-submodule of `CellModule R δ (m + 2) k` spanned by `cellBasis D₀` with
`IsLastPaired D₀`. -/
noncomputable def lastPairedSubmodule (R : Type u) [CommSemiring R] (δ : R) (m k : ℕ) :
    Submodule R (CellModule R δ (m + 2) k) :=
  Submodule.span R (cellBasis R δ (m + 2) k '' {D₀ | IsLastPaired D₀})

theorem lastPairedSubmodule_def (R : Type u) [CommSemiring R] (δ : R) (m k : ℕ) :
    lastPairedSubmodule R δ m k =
      Submodule.span R (cellBasis R δ (m + 2) k '' {D₀ | IsLastPaired D₀}) := by rfl

theorem mem_lastPairedSubmodule_iff {R : Type u} [CommSemiring R] {δ : R} {m k : ℕ}
    {v : CellModule R δ (m + 2) k} :
    v ∈ lastPairedSubmodule R δ m k ↔ ∀ D, ¬ IsLastPaired D → v.toFun D = 0 := by
  rw [lastPairedSubmodule_def, (cellBasis R δ (m + 2) k).mem_span_image]
  simp [Finsupp.support_subset_iff]

@[simp] theorem cellBasis_mem_lastPairedSubmodule_iff {R : Type u} [CommSemiring R] [Nontrivial R]
    (δ : R) {m k : ℕ} (D : HalfDiagram (m + 2) k) :
    cellBasis R δ (m + 2) k D ∈ lastPairedSubmodule R δ m k ↔ IsLastPaired D := by
  rw [mem_lastPairedSubmodule_iff]
  refine ⟨fun h ↦ by by_contra hnot; have h0 := h D hnot; simp at h0, fun h D' hnot ↦ ?_⟩
  have hne : D ≠ D' := fun heq ↦ hnot (heq ▸ h); simp [hne]

theorem e_last_smul_cellBasis_of_isLastPaired {R : Type u} [CommSemiring R] (δ : R) {m k : ℕ}
    {D : HalfDiagram (m + 2) k} (hD : IsLastPaired D) :
    e (n := m + 2) δ (Fin.last m) • cellBasis R δ (m + 2) k D = δ • cellBasis R δ (m + 2) k D :=
  e_smul_cellBasis_of_loop (n := m + 2) δ (Fin.last m) (isLastPaired_iff_val_eq.mp hD)

theorem cellRep_e_last_mem_span (R : Type u) [CommSemiring R] (δ : R) {m k : ℕ}
    (D : HalfDiagram (m + 2) k) :
    e (n := m + 2) δ (Fin.last m) • cellBasis R δ (m + 2) k D ∈
      Submodule.span R (cellBasis R δ (m + 2) k '' {D₀ | IsLastPaired D₀}) := by
  by_cases hloop : D.val ⟨m, by omega⟩ = ⟨m + 1, by omega⟩
  · have hD : IsLastPaired D := isLastPaired_iff_val_eq.mpr hloop
    rw [e_last_smul_cellBasis_of_isLastPaired δ hD]
    exact Submodule.smul_mem _ δ (Submodule.subset_span ⟨D, hD, rfl⟩)
  · by_cases hzero : D.val ⟨m, by omega⟩ = ⟨m, by omega⟩ ∧
        D.val ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩
    · rw [e_smul_cellBasis_of_zero (n := m + 2) δ (Fin.last m) hzero]; exact Submodule.zero_mem _
    · rw [e_smul_cellBasis_of_move (n := m + 2) δ (Fin.last m) hloop hzero]
      exact Submodule.subset_span ⟨_, isLastPaired_iff_val_eq.mpr
        (capHalfDiagram_val_left (n := m + 2) (Fin.last m) D hloop hzero), rfl⟩
private theorem eq_sum_toFun_smul_cellBasis {R : Type u} [CommSemiring R] (δ : R) {n k : ℕ}
    (v : CellModule R δ n k) : v = ∑ D : HalfDiagram n k, v.toFun D • cellBasis R δ n k D :=
  CellModule.ext fun _ ↦ by simp [Pi.single_apply]

theorem e_last_smul_mem_lastPairedSubmodule (R : Type u) [CommSemiring R] (δ : R) {m k : ℕ}
    (v : CellModule R δ (m + 2) k) :
    e (n := m + 2) δ (Fin.last m) • v ∈ lastPairedSubmodule R δ m k := by
  rw [eq_sum_toFun_smul_cellBasis δ v, Finset.smul_sum]; refine Submodule.sum_mem _ fun D₀ _ ↦ ?_
  rw [smul_comm]; exact Submodule.smul_mem _ _
    (by rw [lastPairedSubmodule_def]; exact cellRep_e_last_mem_span R δ D₀)

/-- Canonical `R`-linear embedding `CellModule R δ m k →ₗ[R] CellModule R δ (m + 2) k` onto the
last-paired subspace. -/
def lastPairedIncl (R : Type u) [CommSemiring R] (δ : R) (m k : ℕ) :
    CellModule R δ m k →ₗ[R] CellModule R δ (m + 2) k where
  toFun v := ⟨fun D ↦ if h : IsLastPaired D then v.toFun (lastPairedEquiv m k ⟨D, h⟩) else 0⟩
  map_add' _ _ := CellModule.ext fun D ↦ by dsimp only; by_cases h : IsLastPaired D <;> simp [h]
  map_smul' _ _ := CellModule.ext fun D ↦ by dsimp only; by_cases h : IsLastPaired D <;> simp [h]

@[simp] theorem lastPairedIncl_apply_toFun {R : Type u} [CommSemiring R] (δ : R) (m k : ℕ)
    (v : CellModule R δ m k) (D : HalfDiagram (m + 2) k) :
    (lastPairedIncl R δ m k v).toFun D =
      if h : IsLastPaired D then v.toFun (lastPairedEquiv m k ⟨D, h⟩) else 0 := by rfl

@[simp] theorem lastPairedIncl_cellBasis {R : Type u} [CommSemiring R] (δ : R) {m k : ℕ}
    (D : HalfDiagram m k) :
    lastPairedIncl R δ m k (cellBasis R δ m k D) =
      cellBasis R δ (m + 2) k ((lastPairedEquiv m k).symm D).val := by
  refine CellModule.ext fun D' ↦ ?_
  rw [lastPairedIncl_apply_toFun, toFun_cellBasis, toFun_cellBasis]; split_ifs with h
  · simp only [Pi.single_apply, ← Equiv.eq_symm_apply, Subtype.ext_iff]
  · simp only [Pi.single_apply]
    exact (ite_eq_right_iff.mpr fun (heq : D' = ((lastPairedEquiv m k).symm D).val) ↦
      False.elim (h (heq ▸ ((lastPairedEquiv m k).symm D).property))).symm

theorem lastPairedIncl_injective {R : Type u} [CommSemiring R] (δ : R) (m k : ℕ) :
    Function.Injective (lastPairedIncl R δ m k) := fun _ _ hvw ↦ CellModule.ext fun D ↦ by
  simpa using congrArg
    (fun u : CellModule R δ (m + 2) k ↦ u.toFun ((lastPairedEquiv m k).symm D).val) hvw

theorem range_lastPairedIncl (R : Type u) [CommSemiring R] (δ : R) (m k : ℕ) :
    LinearMap.range (lastPairedIncl R δ m k) = lastPairedSubmodule R δ m k := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; rw [mem_lastPairedSubmodule_iff]; intro D hnot; simp [hnot]
  · rw [lastPairedSubmodule_def, Submodule.span_le]; rintro _ ⟨D₀, hD₀, rfl⟩
    refine ⟨cellBasis R δ m k (lastPairedEquiv m k ⟨D₀, hD₀⟩), ?_⟩
    rw [lastPairedIncl_cellBasis]; congr 1
    exact congrArg Subtype.val ((lastPairedEquiv m k).left_inv ⟨D₀, hD₀⟩)
private theorem cap_lastPairedEquiv_symm {m k : ℕ} (i : Fin m) (D : HalfDiagram (m + 1) k)
    (hloop : D.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩)
    (hzero : ¬ (D.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
      D.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩))
    (hloop' : ((lastPairedEquiv (m + 1) k).symm D).val.val ⟨i.val, by omega⟩ ≠
      ⟨i.val + 1, by omega⟩)
    (hzero' : ¬ (((lastPairedEquiv (m + 1) k).symm D).val.val ⟨i.val, by omega⟩ =
      ⟨i.val, by omega⟩ ∧
      ((lastPairedEquiv (m + 1) k).symm D).val.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩)) :
    ((lastPairedEquiv (m + 1) k).symm (capHalfDiagram (n := m + 1) i D hloop hzero)).val =
      capHalfDiagram (n := m + 3) i.castSucc.castSucc ((lastPairedEquiv (m + 1) k).symm D).val
        hloop' hzero' := by
  let D₀ := ((lastPairedEquiv (m + 1) k).symm D).val
  have hD₀ : ∀ y : Fin (m + 1), (D₀.val ⟨y.val, by omega⟩ : ℕ) = (D.val y : ℕ) :=
    fun y ↦ congrArg Fin.val (lastPairedEquiv_symm_apply_val_castAdd D y)
  refine Subtype.ext <| Perm.ext fun x ↦ Fin.ext ?_
  have hxt : x.val < m + 3 := x.isLt; by_cases hx : x.val < m + 1
  · let x' : Fin (m + 1) := ⟨x.val, hx⟩; have hx_eq : x = ⟨x'.val, by omega⟩ := Fin.ext rfl
    have hL : (((lastPairedEquiv (m + 1) k).symm
          (capHalfDiagram (n := m + 1) i D hloop hzero)).val.val x : ℕ) =
        ((capHalfDiagram (n := m + 1) i D hloop hzero).val x' : ℕ) := by
      rw [hx_eq]; exact congrArg Fin.val
        (lastPairedEquiv_symm_apply_val_castAdd (capHalfDiagram (n := m + 1) i D hloop hzero) x')
    rw [hL, capHalfDiagram_val_apply, capHalfDiagram_val_apply]
    simp only [apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc]
    rw [show (D₀.val x : ℕ) = (D.val x' : ℕ) by rw [hx_eq]; exact hD₀ x',
      hD₀ ⟨i.val, by omega⟩, hD₀ ⟨i.val + 1, by omega⟩]
  · have hne_lt : ∀ {z : Fin (m + 3)}, z.val < m + 1 → x ≠ z := fun hz h ↦ hx (h ▸ hz)
    have hlt1 : (D₀.val ⟨i.castSucc.castSucc.val, by omega⟩).val < m + 1 := by
      simp only [Fin.val_castSucc]; rw [hD₀ ⟨i.val, by omega⟩]; exact (D.val _).isLt
    have hlt2 : (D₀.val ⟨i.castSucc.castSucc.val + 1, by omega⟩).val < m + 1 := by
      simp only [Fin.val_castSucc]; rw [hD₀ ⟨i.val + 1, by omega⟩]; exact (D.val _).isLt
    rw [capHalfDiagram_val_of_not_mem (n := m + 3) i.castSucc.castSucc D₀ hloop' hzero'
      (hne_lt (by simp)) (hne_lt (by simp)) (hne_lt hlt1) (hne_lt hlt2)]
    rcases show x.val = m + 1 ∨ x.val = m + 2 by omega with hxm | hxm
    · rw [show x = ⟨m + 1, by omega⟩ from Fin.ext hxm,
        congrArg Fin.val (lastPairedEquiv_symm_apply_m _),
        congrArg Fin.val (lastPairedEquiv_symm_apply_m D)]
    · rw [show x = ⟨m + 2, by omega⟩ from Fin.ext hxm,
        congrArg Fin.val (lastPairedEquiv_symm_apply_last _),
        congrArg Fin.val (lastPairedEquiv_symm_apply_last D)]

theorem lastPairedIncl_smul (R : Type u) [CommSemiring R] (δ : R) {m k : ℕ}
    (x : TemperleyLieb R δ (m + 1)) (v : CellModule R δ (m + 1) k) :
    lastPairedIncl R δ (m + 1) k (x • v) =
      strandIncl (strandIncl x) • lastPairedIncl R δ (m + 1) k v := by
  have hlin : ∀ (y : TemperleyLieb R δ (m + 1)), (∀ D : HalfDiagram (m + 1) k,
        lastPairedIncl R δ (m + 1) k (y • cellBasis R δ (m + 1) k D) =
          strandIncl (strandIncl y) • lastPairedIncl R δ (m + 1) k (cellBasis R δ (m + 1) k D)) →
      ∀ w : CellModule R δ (m + 1) k, lastPairedIncl R δ (m + 1) k (y • w) =
          strandIncl (strandIncl y) • lastPairedIncl R δ (m + 1) k w := fun y hy w ↦ by
    conv_lhs => rw [eq_sum_toFun_smul_cellBasis δ w, Finset.smul_sum]
    conv_rhs => rw [eq_sum_toFun_smul_cellBasis δ w]
    simp only [smul_comm y, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [map_smul, hy D, map_smul, smul_comm]
  refine hlin x ?_ v; induction x using TemperleyLieb.induction with
  | e i =>
    intro D; rw [strandIncl_e, strandIncl_e, lastPairedIncl_cellBasis]
    let a : Fin (m + 1) := ⟨i.val, by omega⟩; let b : Fin (m + 1) := ⟨i.val + 1, by omega⟩
    let D₀ := ((lastPairedEquiv (m + 1) k).symm D).val
    have ha_val : (D₀.val ⟨i.val, by omega⟩ : ℕ) = (D.val a : ℕ) :=
      congrArg Fin.val (lastPairedEquiv_symm_apply_val_castAdd D a)
    have hb_val : (D₀.val ⟨i.val + 1, by omega⟩ : ℕ) = (D.val b : ℕ) :=
      congrArg Fin.val (lastPairedEquiv_symm_apply_val_castAdd D b)
    by_cases hloop : D.val a = b
    · have hloop₀ : D₀.val ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := Fin.ext (by rw [ha_val,
      hloop])
      rw [e_smul_cellBasis_of_loop δ i hloop, map_smul, lastPairedIncl_cellBasis,
        e_smul_cellBasis_of_loop (n := m + 3) δ i.castSucc.castSucc hloop₀]
    · by_cases hzero : D.val a = a ∧ D.val b = b
      · have hzero₀ : D₀.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
            D₀.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
          ⟨Fin.ext (by rw [ha_val, hzero.1]), Fin.ext (by rw [hb_val, hzero.2])⟩
        rw [e_smul_cellBasis_of_zero δ i hzero, map_zero,
          e_smul_cellBasis_of_zero (n := m + 3) δ i.castSucc.castSucc hzero₀]
      · have hloop₀ : D₀.val ⟨i.val, by omega⟩ ≠ ⟨i.val + 1, by omega⟩ :=
          fun h ↦ hloop (Fin.ext (by rw [← ha_val, congrArg Fin.val h]))
        have hzero₀ : ¬ (D₀.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ ∧
            D₀.val ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, by omega⟩) := fun ⟨h1, h2⟩ ↦
          hzero ⟨Fin.ext (by rw [← ha_val, congrArg Fin.val h1]),
            Fin.ext (by rw [← hb_val, congrArg Fin.val h2])⟩
        rw [e_smul_cellBasis_of_move δ i hloop hzero, lastPairedIncl_cellBasis,
          e_smul_cellBasis_of_move (n := m + 3) δ i.castSucc.castSucc hloop₀ hzero₀]
        congr 1; exact cap_lastPairedEquiv_symm i D hloop hzero hloop₀ hzero₀
  | algebraMap r => intro D; simp
  | add x y hx hy => intro D; simp [add_smul, map_add, hx D, hy D]
  | mul x y hx hy => intro D; rw [mul_smul, map_mul, map_mul, mul_smul, ← hy D]; exact hlin x hx _

theorem strandIncl_strandIncl_smul_mem_lastPairedSubmodule (R : Type u) [CommSemiring R] (δ : R)
    {m k : ℕ} (x : TemperleyLieb R δ (m + 1)) {v : CellModule R δ (m + 3) k}
    (hv : v ∈ lastPairedSubmodule R δ (m + 1) k) :
    strandIncl (strandIncl x) • v ∈ lastPairedSubmodule R δ (m + 1) k := by
  rw [← range_lastPairedIncl] at hv ⊢; obtain ⟨w, rfl⟩ := hv
  exact ⟨x • w, lastPairedIncl_smul R δ x w⟩
private def maxAdj {m k : ℕ} (D : HalfDiagram (m + 2) k) : ℕ :=
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun j ↦ (D.val ⟨j.val, by omega⟩ : ℕ) = j.val + 1
  if hS : S.Nonempty then m - (S.max' hS).val else m + 1
private theorem maxAdj_le {m k : ℕ} {E : HalfDiagram (m + 2) k} {j : Fin (m + 1)}
    (hj : (E.val ⟨j.val, by omega⟩ : ℕ) = j.val + 1) : maxAdj E ≤ m - j.val := by
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun p ↦ (E.val ⟨p.val, by omega⟩ : ℕ) = p.val + 1
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hle : j.val ≤ (S.max' hS).val := Finset.le_max' S j (Finset.mem_filter.mpr ⟨mem_univ _, hj⟩)
  change (if h : S.Nonempty then m - (S.max' h).val else m + 1) ≤ m - j.val; split_ifs; omega

theorem exists_list_prod_smul_cellBasis_eq (R : Type u) [CommSemiring R] (δ : R) {m k : ℕ}
    (hk : k ≤ m) (D : HalfDiagram (m + 2) k) :
    ∃ (l : List (Fin (m + 1))) (D₀ : HalfDiagram (m + 2) k), IsLastPaired D₀ ∧
      (l.map (e (n := m + 2) δ)).prod • cellBasis R δ (m + 2) k D₀ =
        cellBasis R δ (m + 2) k D := by
  suffices h : ∀ N (E : HalfDiagram (m + 2) k), maxAdj E = N →
      ∃ (l : List (Fin (m + 1))) (D₀ : HalfDiagram (m + 2) k), IsLastPaired D₀ ∧
        (l.map (e (n := m + 2) δ)).prod • cellBasis R δ (m + 2) k D₀ =
          cellBasis R δ (m + 2) k E from h (maxAdj D) D rfl
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro E hE; by_cases hlast : IsLastPaired E
    · exact ⟨[], E, hlast, by simp⟩
    · let SE := Finset.univ.filter fun j : Fin (m + 1) ↦ (E.val ⟨j.val, by omega⟩ : ℕ) = j.val + 1
      have hSE : SE.Nonempty := by
        obtain ⟨j, hj⟩ := exists_eq_succ_of_lt (n := m + 2) (k := k) (by omega) E
        exact ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      let i := SE.max' hSE
      have hi_eq : (E.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1 :=
        (Finset.mem_filter.mp (max'_mem SE hSE)).2
      have hi_lt : i.val < m := by
        by_contra hge; apply hlast; rw [isLastPaired_iff]
        simpa [show i.val = m by omega] using hi_eq
      let j : Fin (m + 1) := ⟨i.val + 1, by omega⟩
      obtain ⟨hjl, hjz, hil, hiz, hcap⟩ :=
        cap_cap_adj_of_loop (n := m + 2) (k := k) (i := i) (j := j) (Or.inl rfl) (Fin.ext hi_eq)
      let E' : HalfDiagram (m + 2) k := capHalfDiagram (n := m + 2) j E hjl hjz
      have hsucc : (E'.val ⟨j.val, by omega⟩ : ℕ) = j.val + 1 :=
        congrArg Fin.val (capHalfDiagram_val_left (n := m + 2) j E hjl hjz)
      have hN_eq : N = m - i.val := by rw [← hE]; simp [maxAdj, SE, hSE, i]
      have hlt_N : maxAdj E' < N := by
        have hmax := maxAdj_le hsucc; have hj_val : j.val = i.val + 1 := rfl; rw [hj_val] at hmax;
          omega
      obtain ⟨l', D₀, hD₀, hl'⟩ := ih (maxAdj E') hlt_N E' rfl
      refine ⟨i :: l', D₀, hD₀, ?_⟩
      rw [List.map_cons, List.prod_cons, mul_smul, hl',
        e_smul_cellBasis_of_move (n := m + 2) δ i hil hiz, hcap]

theorem exists_list_prod_mul_e_last_smul_cellBasis_eq (R : Type u) [CommSemiring R] (δ : R)
    {m k : ℕ} (hk : k ≤ m) (D : HalfDiagram (m + 2) k) :
    ∃ (l : List (Fin (m + 1))) (D₀ : HalfDiagram (m + 2) k), IsLastPaired D₀ ∧
      ((l.map (e (n := m + 2) δ)).prod * e (n := m + 2) δ (Fin.last m)) •
        cellBasis R δ (m + 2) k D₀ = δ • cellBasis R δ (m + 2) k D := by
  obtain ⟨l, D₀, hD₀, hl⟩ := exists_list_prod_smul_cellBasis_eq R δ hk D
  exact ⟨l, D₀, hD₀, by rw [mul_smul, e_last_smul_cellBasis_of_isLastPaired δ hD₀, smul_comm, hl]⟩

theorem exists_mem_twoSidedIdeal_e_last_smul_eq_smul (R : Type u) [CommRing R] (δ : R)
    {m k : ℕ} (hk : k ≤ m) (D : HalfDiagram (m + 2) k) :
    ∃ (w : TemperleyLieb R δ (m + 2)) (D₀ : HalfDiagram (m + 2) k),
      w ∈ TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} ∧ IsLastPaired D₀ ∧
      w • cellBasis R δ (m + 2) k D₀ = δ • cellBasis R δ (m + 2) k D := by
  obtain ⟨l, D₀, hD₀, hl⟩ := exists_list_prod_mul_e_last_smul_cellBasis_eq R δ hk D
  exact ⟨(l.map (e (n := m + 2) δ)).prod * e (n := m + 2) δ (Fin.last m), D₀,
    TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl), hD₀, hl⟩

theorem exists_mem_twoSidedIdeal_e_last_smul_eq (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ)
    {m k : ℕ} (hk : k ≤ m) (D : HalfDiagram (m + 2) k) :
    ∃ (w : TemperleyLieb R δ (m + 2)) (D₀ : HalfDiagram (m + 2) k),
      w ∈ TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} ∧ IsLastPaired D₀ ∧
      w • cellBasis R δ (m + 2) k D₀ = cellBasis R δ (m + 2) k D := by
  obtain ⟨w, D₀, hw, hD₀, hsmul⟩ := exists_mem_twoSidedIdeal_e_last_smul_eq_smul R δ hk D
  refine ⟨(↑hδ.unit⁻¹ : R) • w, D₀, ?_, hD₀, ?_⟩
  · rw [Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ hw
  · have hunit : (↑hδ.unit⁻¹ : R) * δ = 1 :=
      (congrArg (fun z ↦ (↑hδ.unit⁻¹ : R) * z) hδ.unit_spec.symm).trans hδ.unit.inv_mul
    rw [smul_assoc, hsmul, smul_smul, hunit, one_smul]

end LastPaired

end TemperleyLiebRep

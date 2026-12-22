/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Sigma
public import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder

import Mathlib.Tactic.FinCases

/-!
# Isomorphism Classes of Interval Orders and Self-Dual Interval Orders

Canonical representation of finite posets on `Fin n`, order-isomorphism classes of finite
$(2+2)$-free posets (`PaperLib.Order.IntervalOrderClass`), reduced size of a finite $(2+2)$-free
poset, cardinality bounds for self-dual interval orders, and isomorphism classes of self-dual
interval orders of fixed reduced size (`PaperLib.Order.SelfDualIntervalOrder`).

## Main definitions

- `PaperLib.Order.reducedSize`: reduced size `#{x | level x + uplevel x + 1 ≤ magnitude α}` of
  a finite $(2+2)$-free poset.
- `PaperLib.Order.FinPoset`, `PaperLib.Order.FinPoset.Elem`: bundled partial order on `Fin n`
  with wrapper carrier `Elem` avoiding typeclass collisions with `Fin.instPartialOrder`, equipped
  with `Fintype`, `PartialOrder`, `PaperLib.Order.FinPoset.ofOrder`, and
  `PaperLib.Order.FinPoset.dual`.
- `PaperLib.Order.FinIntervalOrder`, `PaperLib.Order.IntervalOrderClass`: bundled finite
  interval orders on `Fin n` and their quotient by order isomorphism.
- `PaperLib.Order.SelfDualIntervalOrder`: structure packaging isomorphism classes of self-dual
  interval orders of reduced size `n` (with size bounded by `2 * n`), together with `Fintype`.

## Main results

- `PaperLib.Order.reducedSize_eq_of_orderIso`: invariance of `reducedSize` under order isomorphism.
- `PaperLib.Order.IsSelfDualPoset.card_add_antiDiag_eq_two_mul_reducedSize`,
  `PaperLib.Order.IsSelfDualPoset.card_le_two_mul_reducedSize`: self-dual identity
  `|P| + |{x | level x + uplevel x + 1 = magnitude P}| = 2 * reducedSize P` and cardinality bound
  `|P| ≤ 2 * reducedSize P`.
- `PaperLib.Order.FinPoset.isIntervalOrder_dual_iff`: interval-order invariance under duals.
- `PaperLib.Order.IntervalOrderClass.isSelfDual_iff_dual_eq`: self-duality equals fixed point of
  order duality on isomorphism classes.
- `PaperLib.Order.SelfDualIntervalOrder.ext`,
  `PaperLib.Order.SelfDualIntervalOrder.ofFinIntervalOrder_eq_iff`: extensionality and
  quotient-level equality characterization for self-dual interval orders.

## References

- P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
  J. Math. Psych. **7** (1970), 144–149, doi:10.1016/0022-2496(70)90062-3.
- M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *$(2+2)$-free posets, ascent
  sequences and pattern avoiding permutations*, J. Combin. Theory Ser. A **117** (2010),
  884–909, doi:10.1016/j.jcta.2009.12.007.
- V. Jelínek, *Counting general and self-dual interval orders*, J. Combin. Theory Ser. A **119**
  (2012), 599–614, doi:10.1016/j.jcta.2011.11.010.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
- W. T. Trotter, *Combinatorics and Partially Ordered Sets*, Johns Hopkins University Press,
  Baltimore, MD, 2001, doi:10.56021/9780801844256.
* Sherry H. F. Yan, Yuexiao Xu, *Self-dual interval orders and row-Fishburn matrices*,
  arXiv:1111.4723 (2011) (source licensed under CC BY 3.0).
-/

public section

open Finset OrderDual

namespace PaperLib.Order

section ReducedSize

/-- The **reduced size** of a finite $(2+2)$-free poset `α` is the number of elements `x : α`
satisfying `(level α x).val + (uplevel hα x).val + 1 ≤ magnitude α`. -/
noncomputable def reducedSize {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] (hα : IsTwoPlusTwoFree α) : ℕ :=
  (Finset.univ.filter fun x : α ↦ (level α x).val + (uplevel hα x).val + 1 ≤ magnitude α).card

theorem reducedSize_def {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α]
    (hα : IsTwoPlusTwoFree α) :
    reducedSize hα =
      (Finset.univ.filter
        fun x : α ↦ (level α x).val + (uplevel hα x).val + 1 ≤ magnitude α).card := by
  rfl

/-- Order isomorphism preserves `PaperLib.Order.reducedSize`. -/
theorem reducedSize_eq_of_orderIso {α β : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) (hα : IsTwoPlusTwoFree α) :
    reducedSize ((isTwoPlusTwoFree_iff_of_orderIso e).mp hα) = reducedSize hα := by
  rw [reducedSize_def, reducedSize_def]
  have hmag : magnitude β = magnitude α := (magnitude_eq_of_orderIso e).symm
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hl : (level α (e.symm y)).val = (level β y).val := by
      simpa using (level_orderIso e (e.symm y)).symm
    have hu : (uplevel hα (e.symm y)).val =
        (uplevel ((isTwoPlusTwoFree_iff_of_orderIso e).mp hα) y).val := by
      simpa using (uplevel_orderIso e hα (e.symm y)).symm
    rw [hl, hu, ← hmag]
    exact hy.2
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply x⟩
    rw [level_orderIso e x, uplevel_orderIso e hα x, hmag]
    exact hx.2

/-- In a self-dual $(2+2)$-free poset, `Fintype.card α` plus the number of antidiagonal elements
equals `2 * reducedSize hα`. -/
theorem IsSelfDualPoset.card_add_antiDiag_eq_two_mul_reducedSize {α : Type*} [Fintype α]
    [DecidableEq α] [PartialOrder α] [DecidableLT α]
    (hα : IsTwoPlusTwoFree α) (hsd : IsSelfDualPoset α) :
    Fintype.card α +
      (Finset.univ.filter fun x : α ↦
        (level α x).val + (uplevel hα x).val + 1 = magnitude α).card =
      2 * reducedSize hα := by
  rw [isSelfDualPoset_iff] at hsd
  obtain ⟨e⟩ := hsd
  let φ : α ≃ α :=
    { toFun := fun x ↦ ofDual (e x)
      invFun := fun y ↦ e.symm (toDual y)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  have hφ_sum : ∀ x : α,
      (level α (φ x)).val + (uplevel hα (φ x)).val + 1 =
        2 * magnitude α - ((level α x).val + (uplevel hα x).val + 1) := by
    intro x
    have hlx : (level α x).val < magnitude α := (level α x).isLt
    have hux : (uplevel hα x).val < magnitude α := (uplevel hα x).isLt
    have hl_eq : (level α x).val = (uplevel hα (φ x)).rev.val := by
      calc (level α x).val = (level αᵒᵈ (e x)).val := (level_orderIso e x).symm
        _ = (uplevel hα (φ x)).rev.val := level_toDual hα (φ x)
    have hu_eq : (uplevel hα x).val = (level α (φ x)).rev.val := by
      calc (uplevel hα x).val =
            (uplevel ((isTwoPlusTwoFree_iff_of_orderIso e).mp hα) (e x)).val :=
            (uplevel_orderIso e hα x).symm
        _ = (level α (φ x)).rev.val := uplevel_toDual hα (φ x)
    have hlφ : (level α (φ x)).val < magnitude α := (level α (φ x)).isLt
    have huφ : (uplevel hα (φ x)).val < magnitude α := (uplevel hα (φ x)).isLt
    rw [Fin.val_rev] at hl_eq hu_eq
    omega
  let nw : Finset α :=
    Finset.univ.filter fun x : α ↦ (level α x).val + (uplevel hα x).val + 1 < magnitude α
  let ad : Finset α :=
    Finset.univ.filter fun x : α ↦ (level α x).val + (uplevel hα x).val + 1 = magnitude α
  let se : Finset α :=
    Finset.univ.filter fun x : α ↦ magnitude α < (level α x).val + (uplevel hα x).val + 1
  have hse_nw : se.card = nw.card := by
    refine Finset.card_bij (fun x _ ↦ φ x) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hs := hφ_sum x
      omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
      have hs := hφ_sum (φ.symm y)
      rw [φ.apply_symm_apply] at hs
      omega
  have hred_eq : reducedSize hα = nw.card + ad.card := by
    rw [reducedSize_def]
    have hdisj : Disjoint nw ad := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    have hunion : nw ∪ ad =
        Finset.univ.filter fun x : α ↦ (level α x).val + (uplevel hα x).val + 1 ≤ magnitude α := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, nw, ad]
      exact ⟨fun h ↦ h.elim Nat.le_of_lt le_of_eq, Nat.lt_or_eq_of_le⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hdisj_all : Disjoint (nw ∪ ad) se := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, nw, ad, se] at h1 h2
    omega
  have hunion_all : (nw ∪ ad) ∪ se = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, nw, ad, se]
    refine iff_of_true ?_ trivial
    rcases Nat.lt_trichotomy ((level α x).val + (uplevel hα x).val + 1) (magnitude α) with
      h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hdisj_nw_ad : Disjoint nw ad := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    omega
  have hcard_univ : Fintype.card α = nw.card + ad.card + se.card := by
    rw [← Finset.card_univ, ← hunion_all, Finset.card_union_of_disjoint hdisj_all,
      Finset.card_union_of_disjoint hdisj_nw_ad]
  change Fintype.card α + ad.card = 2 * reducedSize hα
  rw [hcard_univ, hred_eq, hse_nw]
  omega

/-- Any finite self-dual $(2+2)$-free poset satisfies `Fintype.card α ≤ 2 * reducedSize hα`. -/
theorem IsSelfDualPoset.card_le_two_mul_reducedSize {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLT α] (hα : IsTwoPlusTwoFree α) (hsd : IsSelfDualPoset α) :
    Fintype.card α ≤ 2 * reducedSize hα := by
  have h := hsd.card_add_antiDiag_eq_two_mul_reducedSize hα
  omega

end ReducedSize

section FinPoset

/-- A finite partial order on `Fin n`. -/
@[ext]
structure FinPoset (n : ℕ) where
  /-- The underlying `PartialOrder` structure on `Fin n`. -/
  toPartialOrder : PartialOrder (Fin n)

/-- Extensionality of `FinPoset n` by pointwise comparison of `≤`. -/
theorem FinPoset.ext_le {n : ℕ} {P Q : FinPoset n}
    (h : ∀ i j : Fin n, P.toPartialOrder.le i j ↔ Q.toPartialOrder.le i j) : P = Q :=
  FinPoset.ext (PartialOrder.ext h)

instance instFiniteFinPoset (n : ℕ) : Finite (FinPoset n) :=
  Finite.of_injective (fun P (i j : Fin n) ↦ P.toPartialOrder.le i j) fun _ _ h ↦
    FinPoset.ext_le fun i j ↦ iff_of_eq (congrFun (congrFun h i) j)

noncomputable instance instFintypeFinPoset (n : ℕ) : Fintype (FinPoset n) :=
  Fintype.ofFinite _

/-- Wrapper element type for `P : FinPoset n`, avoiding typeclass collision with the standard
linear order on `Fin n`. -/
@[ext]
structure FinPoset.Elem {n : ℕ} (P : FinPoset n) where
  /-- Index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

instance FinPoset.instFintypeElem {n : ℕ} (P : FinPoset n) : Fintype P.Elem :=
  Fintype.ofEquiv (Fin n)
    { toFun := FinPoset.Elem.mk
      invFun := FinPoset.Elem.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem FinPoset.card_elem {n : ℕ} (P : FinPoset n) : Fintype.card P.Elem = n := by
  rw [Fintype.card_congr
      { toFun := FinPoset.Elem.val
        invFun := FinPoset.Elem.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl },
    Fintype.card_fin]

instance FinPoset.instPartialOrderElem {n : ℕ} (P : FinPoset n) : PartialOrder P.Elem where
  le a b := P.toPartialOrder.le a.val b.val
  lt a b := P.toPartialOrder.lt a.val b.val
  le_refl a := P.toPartialOrder.le_refl a.val
  le_trans a b c := P.toPartialOrder.le_trans a.val b.val c.val
  lt_iff_le_not_ge a b := P.toPartialOrder.lt_iff_le_not_ge a.val b.val
  le_antisymm a b h1 h2 := FinPoset.Elem.ext (P.toPartialOrder.le_antisymm a.val b.val h1 h2)

noncomputable instance FinPoset.instDecidableRelLeElem {n : ℕ} (P : FinPoset n) :
    DecidableRel (α := P.Elem) (· ≤ ·) :=
  Classical.decRel _

noncomputable instance FinPoset.instDecidableRelLtElem {n : ℕ} (P : FinPoset n) :
    DecidableRel (α := P.Elem) (· < ·) :=
  Classical.decRel _

@[simp, grind =]
theorem FinPoset.elem_le_iff {n : ℕ} (P : FinPoset n) (a b : P.Elem) :
    a ≤ b ↔ P.toPartialOrder.le a.val b.val :=
  Iff.rfl

@[simp, grind =]
theorem FinPoset.elem_lt_iff {n : ℕ} (P : FinPoset n) (a b : P.Elem) :
    a < b ↔ P.toPartialOrder.lt a.val b.val :=
  Iff.rfl

/-- Transport a `PartialOrder α` across a bijection `e : α ≃ Fin n` into a `FinPoset n`. -/
@[expose]
def FinPoset.ofOrder {α : Type*} {n : ℕ} (po : PartialOrder α) (e : α ≃ Fin n) : FinPoset n where
  toPartialOrder :=
    { le := fun i j ↦ po.le (e.symm i) (e.symm j)
      lt := fun i j ↦ po.lt (e.symm i) (e.symm j)
      le_refl := fun i ↦ po.le_refl (e.symm i)
      le_trans := fun _ _ _ h1 h2 ↦ po.le_trans _ _ _ h1 h2
      lt_iff_le_not_ge := fun i j ↦ po.lt_iff_le_not_ge (e.symm i) (e.symm j)
      le_antisymm := fun _ _ h1 h2 ↦ e.symm.injective (po.le_antisymm _ _ h1 h2) }

/-- Canonical order isomorphism `(FinPoset.ofOrder po e).Elem ≃o α`. -/
@[expose]
def FinPoset.ofOrderIso {α : Type*} {n : ℕ} (po : PartialOrder α) (e : α ≃ Fin n) :
    let _ := po
    (FinPoset.ofOrder po e).Elem ≃o α where
  toFun a := e.symm a.val
  invFun x := ⟨e x⟩
  left_inv a := by simp
  right_inv x := e.symm_apply_apply x
  map_rel_iff' := Iff.rfl

/-- Order dual of a `FinPoset n`. -/
@[expose]
def FinPoset.dual {n : ℕ} (P : FinPoset n) : FinPoset n where
  toPartialOrder :=
    { le := fun i j ↦ P.toPartialOrder.le j i
      lt := fun i j ↦ P.toPartialOrder.lt j i
      le_refl := fun i ↦ P.toPartialOrder.le_refl i
      le_trans := fun _ _ _ h1 h2 ↦ P.toPartialOrder.le_trans _ _ _ h2 h1
      lt_iff_le_not_ge := fun i j ↦ P.toPartialOrder.lt_iff_le_not_ge j i
      le_antisymm := fun _ _ h1 h2 ↦ P.toPartialOrder.le_antisymm _ _ h2 h1 }

@[simp]
theorem FinPoset.dual_le_iff {n : ℕ} (P : FinPoset n) (i j : Fin n) :
    P.dual.toPartialOrder.le i j ↔ P.toPartialOrder.le j i :=
  Iff.rfl

@[simp]
theorem FinPoset.dual_dual {n : ℕ} (P : FinPoset n) : P.dual.dual = P :=
  FinPoset.ext_le fun _ _ ↦ Iff.rfl

/-- Canonical order isomorphism `P.dual.Elem ≃o (P.Elem)ᵒᵈ`. -/
@[expose]
def FinPoset.elemDualOrderIso {n : ℕ} (P : FinPoset n) : P.dual.Elem ≃o (P.Elem)ᵒᵈ where
  toFun a := toDual ⟨a.val⟩
  invFun a := ⟨(ofDual a).val⟩
  left_inv a := by cases a; rfl
  right_inv a := rfl
  map_rel_iff' := Iff.rfl

theorem FinPoset.isIntervalOrder_dual_iff {n : ℕ} (P : FinPoset n) :
    IsIntervalOrder P.dual.Elem ↔ IsIntervalOrder P.Elem := by
  have he : P.dual.Elem ≃o (P.Elem)ᵒᵈ := P.elemDualOrderIso
  rw [isIntervalOrder_iff_isTwoPlusTwoFree, isIntervalOrder_iff_isTwoPlusTwoFree,
    isTwoPlusTwoFree_iff_of_orderIso he, isTwoPlusTwoFree_dual_iff]

end FinPoset

section Classes

/-- Bundled finite interval orders on `Fin n`. -/
abbrev FinIntervalOrder (n : ℕ) : Type :=
  { P : FinPoset n // IsIntervalOrder P.Elem }

/-- The order-isomorphism setoid on `FinIntervalOrder n`. -/
instance finIntervalOrderSetoid (n : ℕ) : Setoid (FinIntervalOrder n) where
  r P Q := Nonempty (P.val.Elem ≃o Q.val.Elem)
  iseqv :=
    ⟨fun _ ↦ ⟨OrderIso.refl _⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of finite interval orders on `n` elements. -/
@[expose]
def IntervalOrderClass (n : ℕ) : Type :=
  Quotient (finIntervalOrderSetoid n)

instance instFiniteIntervalOrderClass (n : ℕ) : Finite (IntervalOrderClass n) :=
  Quotient.finite (finIntervalOrderSetoid n)

noncomputable instance instFintypeIntervalOrderClass (n : ℕ) : Fintype (IntervalOrderClass n) :=
  Fintype.ofFinite _

/-- Canonical quotient map from `FinIntervalOrder n` to `IntervalOrderClass n`. -/
@[expose]
def IntervalOrderClass.mk {n : ℕ} (P : FinIntervalOrder n) : IntervalOrderClass n :=
  Quotient.mk (finIntervalOrderSetoid n) P

@[simp]
theorem IntervalOrderClass.mk_eq_mk_iff {n : ℕ} (P Q : FinIntervalOrder n) :
    IntervalOrderClass.mk P = IntervalOrderClass.mk Q ↔ Nonempty (P.val.Elem ≃o Q.val.Elem) :=
  Quotient.eq (r := finIntervalOrderSetoid n)

/-- Order-duality involution on `IntervalOrderClass n`. -/
@[expose]
def IntervalOrderClass.dual {n : ℕ} (C : IntervalOrderClass n) : IntervalOrderClass n :=
  Quotient.liftOn C
    (fun P ↦ IntervalOrderClass.mk ⟨P.val.dual, (P.val.isIntervalOrder_dual_iff).mpr P.property⟩)
    fun P Q ⟨e⟩ ↦ by
      rw [IntervalOrderClass.mk_eq_mk_iff]
      exact ⟨(P.val.elemDualOrderIso.trans e.dual).trans Q.val.elemDualOrderIso.symm⟩

@[simp]
theorem IntervalOrderClass.dual_mk {n : ℕ} (P : FinIntervalOrder n) :
    (IntervalOrderClass.mk P).dual =
      IntervalOrderClass.mk ⟨P.val.dual, (P.val.isIntervalOrder_dual_iff).mpr P.property⟩ := by
  rfl

@[simp]
theorem IntervalOrderClass.dual_dual {n : ℕ} (C : IntervalOrderClass n) : C.dual.dual = C := by
  induction C using Quotient.ind with
  | _ P =>
    change (IntervalOrderClass.mk P).dual.dual = IntervalOrderClass.mk P
    rw [IntervalOrderClass.dual_mk, IntervalOrderClass.dual_mk, IntervalOrderClass.mk_eq_mk_iff]
    exact ⟨⟨⟨fun a ↦ ⟨a.val⟩, fun a ↦ ⟨a.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩⟩

/-- Self-duality predicate on `IntervalOrderClass n`. -/
@[expose]
def IntervalOrderClass.IsSelfDual {n : ℕ} (C : IntervalOrderClass n) : Prop :=
  Quotient.liftOn C (fun P ↦ IsSelfDualPoset P.val.Elem) fun _ _ ⟨e⟩ ↦
    propext (isSelfDualPoset_iff_of_orderIso e)

@[simp]
theorem IntervalOrderClass.isSelfDual_mk {n : ℕ} (P : FinIntervalOrder n) :
    (IntervalOrderClass.mk P).IsSelfDual ↔ IsSelfDualPoset P.val.Elem := by
  rfl

theorem IntervalOrderClass.isSelfDual_iff_dual_eq {n : ℕ} (C : IntervalOrderClass n) :
    C.IsSelfDual ↔ C.dual = C := by
  induction C using Quotient.ind with
  | _ P =>
    change (IntervalOrderClass.mk P).IsSelfDual ↔ (IntervalOrderClass.mk P).dual =
      IntervalOrderClass.mk P
    rw [IntervalOrderClass.isSelfDual_mk, IntervalOrderClass.dual_mk,
      IntervalOrderClass.mk_eq_mk_iff, isSelfDualPoset_iff]
    exact ⟨fun ⟨e⟩ ↦ ⟨P.val.elemDualOrderIso.trans e.symm⟩,
      fun ⟨e⟩ ↦ ⟨e.symm.trans P.val.elemDualOrderIso⟩⟩

/-- Magnitude of an interval order isomorphism class. -/
@[expose]
noncomputable def IntervalOrderClass.magnitude {n : ℕ} (C : IntervalOrderClass n) : ℕ :=
  Quotient.liftOn C (fun P ↦ PaperLib.Order.magnitude P.val.Elem) fun _ _ ⟨e⟩ ↦
    magnitude_eq_of_orderIso e

@[simp]
theorem IntervalOrderClass.magnitude_mk {n : ℕ} (P : FinIntervalOrder n) :
    (IntervalOrderClass.mk P).magnitude = PaperLib.Order.magnitude P.val.Elem := by
  rfl

/-- Reduced size of an interval order isomorphism class. -/
@[expose]
noncomputable def IntervalOrderClass.reducedSize {n : ℕ} (C : IntervalOrderClass n) : ℕ :=
  Quotient.liftOn C (fun P ↦ PaperLib.Order.reducedSize P.property.isTwoPlusTwoFree) fun P _ ⟨e⟩ ↦
    (reducedSize_eq_of_orderIso e P.property.isTwoPlusTwoFree).symm

@[simp]
theorem IntervalOrderClass.reducedSize_mk {n : ℕ} (P : FinIntervalOrder n) :
    (IntervalOrderClass.mk P).reducedSize =
      PaperLib.Order.reducedSize P.property.isTwoPlusTwoFree := by
  rfl

/-- Isomorphism classes of self-dual interval orders of reduced size `n`: realized as classes of
self-dual finite interval orders of size `k ≤ 2 * n`. -/
structure SelfDualIntervalOrder (n : ℕ) where
  /-- Size of the finite interval order (bounded by `2 * n`). -/
  size : Fin (2 * n + 1)
  /-- Order-isomorphism class of size `size.1`. -/
  isoClass : IntervalOrderClass size.val
  /-- The isomorphism class is self-dual. -/
  isSelfDual : isoClass.IsSelfDual
  /-- The reduced size equals `n`. -/
  reducedSize_eq : isoClass.reducedSize = n

/-- Extensionality for `SelfDualIntervalOrder n` ignoring proof fields. -/
@[ext]
theorem SelfDualIntervalOrder.ext {n : ℕ} {A B : SelfDualIntervalOrder n}
    (hsize : A.size = B.size) (hclass : HEq A.isoClass B.isoClass) : A = B := by
  cases A
  cases B
  cases hsize
  cases hclass
  rfl

/-- Equivalence identifying `SelfDualIntervalOrder n` with the sigma-subtype representation. -/
@[expose]
def selfDualIntervalOrderEquivSigma (n : ℕ) :
    SelfDualIntervalOrder n ≃
      { C : Σ k : Fin (2 * n + 1), IntervalOrderClass k.val //
        C.2.IsSelfDual ∧ C.2.reducedSize = n } where
  toFun A := ⟨⟨A.size, A.isoClass⟩, A.isSelfDual, A.reducedSize_eq⟩
  invFun C := ⟨C.val.1, C.val.2, C.property.1, C.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem selfDualIntervalOrderEquivSigma_apply (n : ℕ) (A : SelfDualIntervalOrder n) :
    selfDualIntervalOrderEquivSigma n A =
      ⟨⟨A.size, A.isoClass⟩, A.isSelfDual, A.reducedSize_eq⟩ := by
  rfl

@[simp]
theorem selfDualIntervalOrderEquivSigma_symm_apply (n : ℕ)
    (C : { C : Σ k : Fin (2 * n + 1), IntervalOrderClass k.val //
      C.2.IsSelfDual ∧ C.2.reducedSize = n }) :
    (selfDualIntervalOrderEquivSigma n).symm C =
        ⟨C.val.1, C.val.2, C.property.1, C.property.2⟩ := by
  rfl

noncomputable instance instFintypeSelfDualIntervalOrder (n : ℕ) :
    Fintype (SelfDualIntervalOrder n) := by
  classical
  exact Fintype.ofEquiv _ (selfDualIntervalOrderEquivSigma n).symm

/-- Construct a `SelfDualIntervalOrder n` from any `FinIntervalOrder k` that is self-dual and
has reduced size `n`. -/
@[expose]
noncomputable def SelfDualIntervalOrder.ofFinIntervalOrder {k n : ℕ} (P : FinIntervalOrder k)
    (hsd : IsSelfDualPoset P.val.Elem)
    (hred : PaperLib.Order.reducedSize P.property.isTwoPlusTwoFree = n) :
    SelfDualIntervalOrder n :=
  have hk : k < 2 * n + 1 := by
    have hle := hsd.card_le_two_mul_reducedSize P.property.isTwoPlusTwoFree
    rw [FinPoset.card_elem, hred] at hle
    omega
  ⟨⟨k, hk⟩, IntervalOrderClass.mk P, hsd, hred⟩

@[simp]
theorem SelfDualIntervalOrder.ofFinIntervalOrder_eq_iff {k₁ k₂ n : ℕ}
    (P₁ : FinIntervalOrder k₁) (hsd₁ : IsSelfDualPoset P₁.val.Elem)
    (hred₁ : PaperLib.Order.reducedSize P₁.property.isTwoPlusTwoFree = n)
    (P₂ : FinIntervalOrder k₂) (hsd₂ : IsSelfDualPoset P₂.val.Elem)
    (hred₂ : PaperLib.Order.reducedSize P₂.property.isTwoPlusTwoFree = n) :
    SelfDualIntervalOrder.ofFinIntervalOrder P₁ hsd₁ hred₁ =
        SelfDualIntervalOrder.ofFinIntervalOrder P₂ hsd₂ hred₂ ↔
      Nonempty (P₁.val.Elem ≃o P₂.val.Elem) := by
  constructor
  · intro h
    have h1 : k₁ = k₂ := by
      have hs := congrArg (fun x : SelfDualIntervalOrder n ↦ x.size.val) h
      simpa [SelfDualIntervalOrder.ofFinIntervalOrder] using hs
    subst h1
    have h2 : IntervalOrderClass.mk P₁ = IntervalOrderClass.mk P₂ := by
      have hc := (SelfDualIntervalOrder.ext_iff.mp h).2
      simpa [SelfDualIntervalOrder.ofFinIntervalOrder] using eq_of_heq hc
    exact (IntervalOrderClass.mk_eq_mk_iff P₁ P₂).mp h2
  · rintro ⟨e⟩
    have hcard : k₁ = k₂ := by
      have hc := Fintype.card_congr e.toEquiv
      simpa [FinPoset.card_elem] using hc
    subst hcard
    refine SelfDualIntervalOrder.ext rfl ?_
    simp only [SelfDualIntervalOrder.ofFinIntervalOrder]
    exact heq_of_eq ((IntervalOrderClass.mk_eq_mk_iff P₁ P₂).mpr ⟨e⟩)

end Classes

section Witnesses

/-- Standard linear order on `Fin n` as a `FinPoset n`. -/
@[expose]
def finChainPoset (n : ℕ) : FinPoset n where
  toPartialOrder := inferInstance

/-- The finite linear chain `finChainPoset n` is an interval order. -/
theorem finChainPoset_isIntervalOrder (n : ℕ) : IsIntervalOrder (finChainPoset n).Elem := by
  rw [isIntervalOrder_iff_isTwoPlusTwoFree, isTwoPlusTwoFree_iff_forall]
  intro a b c d hab hcd
  rcases le_total a.val d.val with had | hda
  · exact Or.inl had
  · exact Or.inr ((hcd.le.trans hda).trans hab.le)

/-- The finite linear chain `finChainPoset n` is self-dual under order reversal. -/
theorem finChainPoset_isSelfDual (n : ℕ) : IsSelfDualPoset (finChainPoset n).Elem := by
  rw [isSelfDualPoset_iff]
  refine ⟨⟨⟨fun a ↦ toDual ⟨a.val.rev⟩, fun a ↦ ⟨(ofDual a).val.rev⟩,
    fun a ↦ by dsimp; simp,
    fun a ↦ by dsimp; simp; rfl⟩, ?_⟩⟩
  intro a b
  change (ofDual (toDual (⟨b.val.rev⟩ : (finChainPoset n).Elem))).val ≤
    (ofDual (toDual (⟨a.val.rev⟩ : (finChainPoset n).Elem))).val ↔ a.val ≤ b.val
  simp [Fin.rev_le_rev]

/-- Canonical `FinPoset 3` for the `1 + 2` V-poset (`0 < 2`, `1 < 2`, with `0` and `1`
incomparable). -/
@[expose]
def vPoset3 : FinPoset 3 where
  toPartialOrder :=
    { le := fun i j ↦ i = j ∨ j = 2
      lt := fun i j ↦ i ≠ 2 ∧ j = 2
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with rfl | rfl
        · exact hbc
        · rcases hbc with rfl | rfl <;> exact Or.inr rfl
      lt_iff_le_not_ge := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> decide
      le_antisymm := fun a b hab hba ↦ by
        fin_cases a <;> fin_cases b <;> simp_all }

/-- `vPoset3` is a $(2+2)$-free interval order. -/
theorem vPoset3_isIntervalOrder : IsIntervalOrder vPoset3.Elem := by
  rw [isIntervalOrder_iff_isTwoPlusTwoFree, isTwoPlusTwoFree_iff_forall]
  intro _ _ _ d _ hcd
  exact Or.inl (Or.inr hcd.2)

/-- `vPoset3` is NOT self-dual (it has two minimal elements and one maximal element). -/
theorem vPoset3_not_isSelfDual : ¬ IsSelfDualPoset vPoset3.Elem := by
  rw [isSelfDualPoset_iff]
  rintro ⟨e⟩
  let m : vPoset3.Elem := ofDual (e ⟨2⟩)
  have hbot : ∀ x : vPoset3.Elem, m ≤ x := by
    intro x
    have hx : e.symm (toDual x) ≤ ⟨2⟩ := Or.inr rfl
    have hx' : toDual x ≤ e ⟨2⟩ := by simpa using e.le_iff_le.mpr hx
    exact hx'
  have h0 : m.val = (0 : Fin 3) ∨ (0 : Fin 3) = 2 := hbot ⟨0⟩
  have h1 : m.val = (1 : Fin 3) ∨ (1 : Fin 3) = 2 := hbot ⟨1⟩
  have h0' : m.val.val = 0 := by
    rcases h0 with h | h
    · exact congrArg Fin.val h
    · exact absurd (congrArg Fin.val h) (by decide)
  have h1' : m.val.val = 1 := by
    rcases h1 with h | h
    · exact congrArg Fin.val h
    · exact absurd (congrArg Fin.val h) (by decide)
  omega

end Witnesses

end PaperLib.Order

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import PaperLib.SetTheory.Cardinal.EndExtensionTree

/-!
# Lexicographic Linear Order on End-Extension Sequence Trees

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module equips the
end-extension sequence tree `Order.EndExtensionTree α β` with its canonical lexicographic linear
order `Order.EndExtensionLex α β`, where a proper initial segment precedes its extensions and
tree-incompatible sequences are ordered by their least differing coordinate, and analyzes the dense
bounded-length subtree of `Order.EndExtensionLex (WithTop α) β`.

## Main definitions

* `Order.EndExtensionLex`: type synonym for `Order.EndExtensionTree α β` carrying the
  lexicographic linear order and order topology, with equivalences `Order.toEndExtensionLex` and
  `Order.ofEndExtensionLex`.
* `Order.EndExtensionLex.FirstDiffLt`: strict first-difference relation on
  `Order.EndExtensionTree α β` ordering tree-incompatible sequences at their least differing
  coordinate.
* `Order.EndExtensionLex.ofIio`, `Order.EndExtensionLex.ofTop`: canonical embeddings of
  bounded-length sequences `Set.Iio a → β` and full-length sequences `α → β` into
  `Order.EndExtensionLex (WithTop α) β`.
* `Order.EndExtensionLex.boundedSubtree`, `Order.EndExtensionLex.boundedSubtreeEquivSigma`: the
  bounded-length subtree `{t | (ofEndExtensionLex t).len ≠ ⊤}` and its canonical decomposition
  `boundedSubtree α β ≃ Σ a : α, (Set.Iio a → β)`.

## Main results

* `Order.EndExtensionLex.instLinearOrder`, `Order.EndExtensionLex.instTopologicalSpace`,
  `Order.EndExtensionLex.instOrderTopology`: lexicographic linear order and intrinsic order
  topology on `Order.EndExtensionLex α β` when `α` is a well-ordered linear order and `β` is a
  linear order.
* `Order.EndExtensionLex.ofTop_lt_ofTop_iff`, `Order.EndExtensionLex.ofTop_lt_ofIio_iff`,
  `Order.EndExtensionLex.ofIio_lt_ofTop_iff`, `Order.EndExtensionLex.ofIio_lt_ofIio_iff`: exact
  lexicographic order characterizations for bounded-length and full-length sequences in
  `Order.EndExtensionLex (WithTop α) β`.
* `Order.EndExtensionLex.exists_mem_boundedSubtree_between_ofTop`,
  `Order.EndExtensionLex.dense_boundedSubtree`: order-betweenness and topological density of
  `Order.EndExtensionLex.boundedSubtree α β` in `Order.EndExtensionLex (WithTop α) β`.
* `Order.EndExtensionLex.mk_le_Ioo_inter_boundedSubtree`: every nonempty open interval
  `Set.Ioo (ofTop f) (ofTop g)` meets `boundedSubtree α β` in cardinality at least `#β` when `α`
  and `β` have no maximum.

## References

* J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics, vol. 98, Academic Press,
  New York, 1982, `doi:10.1016/s0079-8169(08)x6040-4`, ISBN `978-0-12-597680-0`.
* S. Todorčević, *Trees and linearly ordered sets*, in *Handbook of Set-Theoretic Topology*
  (K. Kunen and J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 235–293,
  `doi:10.1016/b978-0-444-86580-9.50009-4`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics, vol. 263,
  Birkhäuser, Basel, 2007, `doi:10.1007/978-3-7643-8529-3`, ISBN `978-3-7643-8528-6`.
* John Ginsburg, Bill Sands, *Cutsets in ${\mathcal P}(X)$*, arXiv:2508.10221 (2025) (source
  licensed under CC BY 4.0).

## Tags

lexicographic order, end-extension tree, sequence tree, dense subtree, order topology
-/

public section

universe u v

open Cardinal

namespace Order

/-! ### 1. Carrier Type and Equivalence with `EndExtensionTree` -/

/-- Type synonym for `Order.EndExtensionTree α β` equipped with the lexicographic linear order. -/
@[expose] def EndExtensionLex (α : Type u) [Preorder α] (β : Type v) : Type (max u v) :=
  Order.EndExtensionTree α β

/-- Canonical equivalence from `Order.EndExtensionTree α β` to `Order.EndExtensionLex α β`. -/
@[expose] def toEndExtensionLex {α : Type u} [Preorder α] {β : Type v} :
    Order.EndExtensionTree α β ≃ Order.EndExtensionLex α β where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence from `Order.EndExtensionLex α β` to `Order.EndExtensionTree α β`. -/
@[expose] def ofEndExtensionLex {α : Type u} [Preorder α] {β : Type v} :
    Order.EndExtensionLex α β ≃ Order.EndExtensionTree α β where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `toEndExtensionLex` after `ofEndExtensionLex` yields the identity. -/
@[simp, grind =] theorem toEndExtensionLex_ofEndExtensionLex {α : Type u} [Preorder α]
    {β : Type v} (s : EndExtensionLex α β) : toEndExtensionLex (ofEndExtensionLex s) = s := rfl

/-- Applying `ofEndExtensionLex` after `toEndExtensionLex` yields the identity. -/
@[simp, grind =] theorem ofEndExtensionLex_toEndExtensionLex {α : Type u} [Preorder α]
    {β : Type v} (s : Order.EndExtensionTree α β) :
    ofEndExtensionLex (toEndExtensionLex s) = s := rfl

/-- The inverse of `toEndExtensionLex` is `ofEndExtensionLex`. -/
theorem toEndExtensionLex_symm_eq {α : Type u} [Preorder α] {β : Type v} :
    (toEndExtensionLex (α := α) (β := β)).symm = ofEndExtensionLex := rfl

/-- The inverse of `ofEndExtensionLex` is `toEndExtensionLex`. -/
theorem ofEndExtensionLex_symm_eq {α : Type u} [Preorder α] {β : Type v} :
    (ofEndExtensionLex (α := α) (β := β)).symm = toEndExtensionLex := rfl

/-- `toEndExtensionLex` is injective. -/
theorem toEndExtensionLex_injective {α : Type u} [Preorder α] {β : Type v} :
    Function.Injective (toEndExtensionLex (α := α) (β := β)) :=
  toEndExtensionLex.injective

/-- `ofEndExtensionLex` is injective. -/
theorem ofEndExtensionLex_injective {α : Type u} [Preorder α] {β : Type v} :
    Function.Injective (ofEndExtensionLex (α := α) (β := β)) :=
  ofEndExtensionLex.injective

namespace EndExtensionLex

section Core
variable {α : Type u} [Preorder α] {β : Type v}

/-- Extensionality for `EndExtensionLex`: equality holds iff lengths and entries agree. -/
@[ext (iff := false)]
theorem ext {s t : EndExtensionLex α β}
    (hlen : (ofEndExtensionLex s).len = (ofEndExtensionLex t).len)
    (hval : ∀ (i : α) (hs : i < (ofEndExtensionLex s).len),
      (ofEndExtensionLex s).val ⟨i, hs⟩ = (ofEndExtensionLex t).val ⟨i, hlen ▸ hs⟩) :
    s = t :=
  ofEndExtensionLex_injective (EndExtensionTree.ext hlen hval)

/-- Extensionality equivalence for `EndExtensionLex`. -/
theorem ext_iff {s t : EndExtensionLex α β} :
    s = t ↔ ∃ h : (ofEndExtensionLex s).len = (ofEndExtensionLex t).len,
      ∀ (i : α) (hs : i < (ofEndExtensionLex s).len),
        (ofEndExtensionLex s).val ⟨i, hs⟩ = (ofEndExtensionLex t).val ⟨i, h ▸ hs⟩ :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨h, hval⟩ ↦ ext h hval⟩

/-- `EndExtensionLex α β` is nonempty whenever both `α` and `β` are nonempty. -/
instance instNonempty [Nonempty α] [Nonempty β] : Nonempty (EndExtensionLex α β) :=
  inferInstanceAs (Nonempty (EndExtensionTree α β))

/-- `EndExtensionLex α β` is nontrivial whenever `α` is nontrivial and `β` is nonempty. -/
instance instNontrivial [Nontrivial α] [Nonempty β] : Nontrivial (EndExtensionLex α β) :=
  inferInstanceAs (Nontrivial (EndExtensionTree α β))

end Core

/-! ### 2. First-Difference Relation and Lexicographic Linear Order -/

section FirstDiff
variable {α : Type u} [Preorder α] {β : Type v} [LT β]

/-- `FirstDiffLt s t` holds when `s` and `t` agree strictly below some common coordinate `γ`
and satisfy `s.val γ < t.val γ`. -/
@[expose] def FirstDiffLt (s t : Order.EndExtensionTree α β) : Prop :=
  ∃ (γ : α) (hs : γ < s.len) (ht : γ < t.len),
    (∀ (i : α) (hi : i < γ), s.val ⟨i, hi.trans hs⟩ = t.val ⟨i, hi.trans ht⟩) ∧
      s.val ⟨γ, hs⟩ < t.val ⟨γ, ht⟩

/-- Definitional equation for `FirstDiffLt`. -/
theorem firstDiffLt_def (s t : Order.EndExtensionTree α β) :
    FirstDiffLt s t =
      (∃ (γ : α) (hs : γ < s.len) (ht : γ < t.len),
        (∀ (i : α) (hi : i < γ), s.val ⟨i, hi.trans hs⟩ = t.val ⟨i, hi.trans ht⟩) ∧
          s.val ⟨γ, hs⟩ < t.val ⟨γ, ht⟩) := rfl

/-- Characterization of `FirstDiffLt` in terms of a least differing coordinate. -/
theorem firstDiffLt_iff {s t : Order.EndExtensionTree α β} :
    FirstDiffLt s t ↔
      ∃ (γ : α) (hs : γ < s.len) (ht : γ < t.len),
        (∀ (i : α) (hi : i < γ), s.val ⟨i, hi.trans hs⟩ = t.val ⟨i, hi.trans ht⟩) ∧
          s.val ⟨γ, hs⟩ < t.val ⟨γ, ht⟩ := Iff.rfl

end FirstDiff

section LinearOrderSection

private lemma not_firstDiffLt_of_ge {α : Type u} [PartialOrder α] {β : Type v} [Preorder β]
    {s t : EndExtensionTree α β} (hts : t ≤ s) : ¬ FirstDiffLt s t := by
  rintro ⟨γ, _, ht, _, hlt⟩
  exact hlt.ne (EndExtensionTree.val_eq_of_le hts ht).symm

private lemma firstDiffLt_asymm {α : Type u} [LinearOrder α] {β : Type v} [Preorder β]
    {s t : EndExtensionTree α β} (hst : FirstDiffLt s t) (hts : FirstDiffLt t s) : False := by
  obtain ⟨γ₁, hs₁, ht₁, hag₁, hlt₁⟩ := hst
  obtain ⟨γ₂, ht₂, hs₂, hag₂, hlt₂⟩ := hts
  rcases lt_trichotomy γ₁ γ₂ with h12 | rfl | h21
  · exact hlt₁.ne (hag₂ γ₁ h12).symm
  · exact (hlt₁.trans hlt₂).false
  · exact hlt₂.ne (hag₁ γ₂ h21).symm

private lemma firstDiffLt_trans {α : Type u} [LinearOrder α] {β : Type v} [Preorder β]
    {s t u : EndExtensionTree α β} (hst : FirstDiffLt s t) (htu : FirstDiffLt t u) :
    FirstDiffLt s u := by
  obtain ⟨γ₁, hs₁, ht₁, hag₁, hlt₁⟩ := hst
  obtain ⟨γ₂, ht₂, hu₂, hag₂, hlt₂⟩ := htu
  rcases lt_trichotomy γ₁ γ₂ with h12 | rfl | h21
  · refine ⟨γ₁, hs₁, h12.trans hu₂, fun i hi ↦ (hag₁ i hi).trans (hag₂ i (hi.trans h12)), ?_⟩
    exact (hag₂ γ₁ h12) ▸ hlt₁
  · exact ⟨γ₁, hs₁, hu₂, fun i hi ↦ (hag₁ i hi).trans (hag₂ i hi), hlt₁.trans hlt₂⟩
  · refine ⟨γ₂, h21.trans hs₁, hu₂, fun i hi ↦ (hag₁ i (hi.trans h21)).trans (hag₂ i hi), ?_⟩
    exact (hag₁ γ₂ h21).symm ▸ hlt₂

private lemma lt_or_firstDiffLt_trans {α : Type u} [LinearOrder α] {β : Type v} [Preorder β]
    {s t u : EndExtensionTree α β} (hst : s < t ∨ FirstDiffLt s t)
    (htu : t < u ∨ FirstDiffLt t u) : s < u ∨ FirstDiffLt s u := by
  rcases hst with hst | hst <;> rcases htu with htu | htu
  · exact Or.inl (hst.trans htu)
  · obtain ⟨γ, ht, hu, hag, hlt⟩ := htu
    rcases lt_or_ge γ s.len with hγs | hsγ
    · refine Or.inr ⟨γ, hγs, hu, fun i hi ↦
        (EndExtensionTree.val_eq_of_le hst.le (hi.trans hγs)).trans (hag i hi), ?_⟩
      exact (EndExtensionTree.val_eq_of_le hst.le hγs).symm ▸ hlt
    · refine Or.inl (EndExtensionTree.lt_iff.mpr ⟨hsγ.trans_lt hu, fun i hi ↦ ?_⟩)
      exact (EndExtensionTree.val_eq_of_le hst.le hi).trans (hag i (hi.trans_le hsγ))
  · obtain ⟨γ, hs, ht, hag, hlt⟩ := hst
    refine Or.inr ⟨γ, hs, ht.trans (EndExtensionTree.len_lt_of_lt htu), fun i hi ↦
      (hag i hi).trans (EndExtensionTree.val_eq_of_le htu.le (hi.trans ht)), ?_⟩
    exact (EndExtensionTree.val_eq_of_le htu.le ht) ▸ hlt
  · exact Or.inr (firstDiffLt_trans hst htu)

private lemma le_or_firstDiffLt_total {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {β : Type v} [LinearOrder β] (s t : EndExtensionTree α β) :
    (s ≤ t ∨ FirstDiffLt s t) ∨ (t ≤ s ∨ FirstDiffLt t s) := by
  by_cases hst : s ≤ t
  · exact Or.inl (Or.inl hst)
  · by_cases hts : t ≤ s
    · exact Or.inr (Or.inl hts)
    · obtain ⟨γ, hs, ht, hdiff, hag, _⟩ :=
        EndExtensionTree.exists_min_diff_of_isTreeIncompatible ⟨hst, hts⟩
      rcases lt_trichotomy (s.val ⟨γ, hs⟩) (t.val ⟨γ, ht⟩) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨γ, hs, ht, hag, hlt⟩)
      · exact (hdiff heq).elim
      · exact Or.inr (Or.inr ⟨γ, ht, hs, fun i hi ↦ (hag i hi).symm, hgt⟩)

private lemma lt_or_firstDiffLt_of_ne {α : Type u} [PartialOrder α] {β : Type v} [LT β]
    {s t : EndExtensionTree α β} (hne : s ≠ t) (hle : s ≤ t ∨ FirstDiffLt s t) :
    s < t ∨ FirstDiffLt s t := by
  rcases hle with hle | hfd
  · exact Or.inl (lt_of_le_of_ne hle hne)
  · exact Or.inr hfd

/-- Lexicographic linear order on `EndExtensionLex α β`. -/
noncomputable instance instLinearOrder {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {β : Type v} [LinearOrder β] : LinearOrder (EndExtensionLex α β) where
  le s t := ofEndExtensionLex s ≤ ofEndExtensionLex t ∨
    FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t)
  lt s t := ofEndExtensionLex s < ofEndExtensionLex t ∨
    FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t)
  le_refl _ := Or.inl le_rfl
  le_trans s t u hst htu := by
    -- Step 1: Discharge equality cases so strict comparability passes to `lt_or_firstDiffLt_trans`.
    rcases eq_or_ne s t with rfl | hst_ne
    · exact htu
    rcases eq_or_ne t u with rfl | htu_ne
    · exact hst
    have hst' := lt_or_firstDiffLt_of_ne (ofEndExtensionLex_injective.ne hst_ne) hst
    have htu' := lt_or_firstDiffLt_of_ne (ofEndExtensionLex_injective.ne htu_ne) htu
    exact (lt_or_firstDiffLt_trans hst' htu').imp le_of_lt id
  le_antisymm s t hst hts := by
    -- Step 2: Combine tree antisymmetry with incompatibility of `≤` and `FirstDiffLt`.
    apply ofEndExtensionLex_injective
    rcases hst with hst | hst <;> rcases hts with hts | hts
    · exact le_antisymm hst hts
    · exact False.elim (not_firstDiffLt_of_ge hst hts)
    · exact False.elim (not_firstDiffLt_of_ge hts hst)
    · exact False.elim (firstDiffLt_asymm hst hts)
  le_total s t := by
    -- Step 3: Resolve totality via tree comparability or least-difference trichotomy.
    exact le_or_firstDiffLt_total (ofEndExtensionLex s) (ofEndExtensionLex t)
  lt_iff_le_not_ge s t := by
    -- Step 4: Verify `<` equals `≤ ∧ ¬ ≥` using asymmetry and prefix incompatibility.
    constructor
    · rintro (hlt | hfd)
      · refine ⟨Or.inl hlt.le, ?_⟩
        rintro (hle | hfd')
        · exact hlt.not_ge hle
        · exact not_firstDiffLt_of_ge hlt.le hfd'
      · refine ⟨Or.inr hfd, ?_⟩
        rintro (hle | hfd')
        · exact not_firstDiffLt_of_ge hle hfd
        · exact firstDiffLt_asymm hfd hfd'
    · rintro ⟨hle | hfd, hnot⟩
      · exact Or.inl (lt_of_le_not_ge hle fun h ↦ hnot (Or.inl h))
      · exact Or.inr hfd
  toDecidableLE := Classical.decRel _

/-- Definitional equation for `≤` on `EndExtensionLex`. -/
theorem le_def {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v} [LinearOrder β]
    (s t : EndExtensionLex α β) :
    (s ≤ t) = (ofEndExtensionLex s ≤ ofEndExtensionLex t ∨
      FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t)) := rfl

/-- Definitional equation for `<` on `EndExtensionLex`. -/
theorem lt_def {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v} [LinearOrder β]
    (s t : EndExtensionLex α β) :
    (s < t) = (ofEndExtensionLex s < ofEndExtensionLex t ∨
      FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t)) := rfl

/-- Characterization of `≤` on `EndExtensionLex`. -/
theorem le_iff {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v} [LinearOrder β]
    {s t : EndExtensionLex α β} :
    s ≤ t ↔ ofEndExtensionLex s ≤ ofEndExtensionLex t ∨
      FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t) := Iff.rfl

/-- Characterization of `<` on `EndExtensionLex`. -/
theorem lt_iff {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v} [LinearOrder β]
    {s t : EndExtensionLex α β} :
    s < t ↔ ofEndExtensionLex s < ofEndExtensionLex t ∨
      FirstDiffLt (ofEndExtensionLex s) (ofEndExtensionLex t) := Iff.rfl

/-- Intrinsic order topology on `EndExtensionLex α β`. -/
noncomputable instance instTopologicalSpace {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {β : Type v} [LinearOrder β] : TopologicalSpace (EndExtensionLex α β) :=
  Preorder.topology (EndExtensionLex α β)

/-- `EndExtensionLex α β` carries its intrinsic `OrderTopology`. -/
instance instOrderTopology {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v}
    [LinearOrder β] : OrderTopology (EndExtensionLex α β) := ⟨rfl⟩

end LinearOrderSection

/-! ### 3. Sequences Indexed by `WithTop α` and Bounded Subtree -/

section WithTopConstructors
variable {α : Type u} [Preorder α] {β : Type v}

/-- Embeds a bounded-length sequence `f : Set.Iio a → β` into `EndExtensionLex (WithTop α) β`. -/
@[expose] def ofIio (a : α) (f : Set.Iio a → β) : EndExtensionLex (WithTop α) β :=
  toEndExtensionLex ⟨(a : WithTop α), fun i ↦
    f ⟨i.val.untop (ne_top_of_lt i.property),
      WithTop.coe_lt_coe.mp ((WithTop.coe_untop i.val
          (ne_top_of_lt i.property)).symm ▸ i.property)⟩⟩

/-- Definitional equation for `ofIio`. -/
theorem ofIio_def (a : α) (f : Set.Iio a → β) :
    ofIio a f = toEndExtensionLex ⟨(a : WithTop α), fun i ↦
      f ⟨i.val.untop (ne_top_of_lt i.property),
        WithTop.coe_lt_coe.mp ((WithTop.coe_untop i.val
            (ne_top_of_lt i.property)).symm ▸ i.property)⟩⟩ := rfl

/-- The underlying sequence length of `ofIio a f` is `(a : WithTop α)`. -/
@[simp, grind =] theorem len_ofIio (a : α) (f : Set.Iio a → β) :
    (ofEndExtensionLex (ofIio a f)).len = (a : WithTop α) := rfl

/-- Evaluating `ofIio a f` at a coerced index `(i : WithTop α)` (`i < a`) recovers `f ⟨i, hi⟩`. -/
@[simp, grind =] theorem val_ofIio (a : α) (f : Set.Iio a → β) (i : α) (hi : i < a) :
    (ofEndExtensionLex (ofIio a f)).val ⟨(i : WithTop α), WithTop.coe_lt_coe.mpr hi⟩ =
      f ⟨i, hi⟩ := rfl

/-- `ofIio a` is injective for every `a : α`. -/
theorem ofIio_injective (a : α) : Function.Injective (ofIio (α := α) (β := β) a) := by
  intro f g h
  obtain ⟨_, hval⟩ := EndExtensionTree.ext_iff.mp (congrArg ofEndExtensionLex h)
  funext ⟨i, hi⟩
  exact hval (i : WithTop α) (WithTop.coe_lt_coe.mpr hi)

/-- Embeds a full-length sequence `f : α → β` at length `⊤` into
`EndExtensionLex (WithTop α) β`. -/
@[expose] def ofTop (f : α → β) : EndExtensionLex (WithTop α) β :=
  toEndExtensionLex ⟨⊤, fun i ↦ f (i.val.untop (ne_top_of_lt i.property))⟩

/-- Definitional equation for `ofTop`. -/
theorem ofTop_def (f : α → β) :
    ofTop f = toEndExtensionLex ⟨⊤, fun i ↦ f (i.val.untop (ne_top_of_lt i.property))⟩ := rfl

/-- The underlying sequence length of `ofTop f` is `⊤`. -/
@[simp, grind =] theorem len_ofTop (f : α → β) :
    (ofEndExtensionLex (ofTop f)).len = ⊤ := rfl

/-- Evaluating `ofTop f` at a coerced index `(i : WithTop α)` recovers `f i`. -/
@[simp, grind =] theorem val_ofTop (f : α → β) (i : α) :
    (ofEndExtensionLex (ofTop f)).val ⟨(i : WithTop α), WithTop.coe_lt_top i⟩ = f i := rfl

/-- `ofTop` is injective. -/
theorem ofTop_injective : Function.Injective (ofTop (α := α) (β := β)) := by
  intro f g h
  obtain ⟨_, hval⟩ := EndExtensionTree.ext_iff.mp (congrArg ofEndExtensionLex h)
  funext i
  exact hval (i : WithTop α) (WithTop.coe_lt_top i)

end WithTopConstructors

/-- The bounded-length subtree `{t | (ofEndExtensionLex t).len ≠ ⊤}` of
`EndExtensionLex (WithTop α) β`. -/
@[expose] def boundedSubtree (α : Type u) [Preorder α] (β : Type v) :
    Set (EndExtensionLex (WithTop α) β) :=
  {t | (ofEndExtensionLex t).len ≠ ⊤}

/-- Definitional equation for `boundedSubtree`. -/
theorem boundedSubtree_def (α : Type u) [Preorder α] (β : Type v) :
    boundedSubtree α β = {t | (ofEndExtensionLex t).len ≠ ⊤} := rfl

section WithTopBoundedSubtree
variable {α : Type u} [Preorder α] {β : Type v}

/-- Membership in `boundedSubtree α β` means having length distinct from `⊤`. -/
@[simp, grind =] theorem mem_boundedSubtree_iff {t : EndExtensionLex (WithTop α) β} :
    t ∈ boundedSubtree α β ↔ (ofEndExtensionLex t).len ≠ ⊤ := Iff.rfl

/-- Every bounded-length embedding `ofIio a f` belongs to `boundedSubtree α β`. -/
theorem ofIio_mem_boundedSubtree (a : α) (f : Set.Iio a → β) :
    ofIio a f ∈ boundedSubtree α β := by
  simp [boundedSubtree]

/-- No full-length embedding `ofTop f` belongs to `boundedSubtree α β`. -/
theorem ofTop_notMem_boundedSubtree (f : α → β) :
    ofTop f ∉ boundedSubtree α β := by
  simp [boundedSubtree]

end WithTopBoundedSubtree

/-- Equivalence between `boundedSubtree α β` and the dependent sum `Σ a : α, (Set.Iio a → β)`. -/
@[expose] def boundedSubtreeEquivSigma (α : Type u) [Preorder α] (β : Type v) :
    boundedSubtree α β ≃ Σ a : α, (Set.Iio a → β) where
  toFun t :=
    ⟨(ofEndExtensionLex t.val).len.untop t.property, fun i ↦
      (ofEndExtensionLex t.val).val
        ⟨(i.val : WithTop α), (WithTop.coe_lt_coe.mpr i.property).trans_eq
            (WithTop.coe_untop _ t.property)⟩⟩
  invFun p := ⟨ofIio p.1 p.2, ofIio_mem_boundedSubtree p.1 p.2⟩
  left_inv t := by
    apply Subtype.ext
    refine ext (WithTop.coe_untop _ t.property) fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hx)
    rfl
  right_inv _ := rfl

section WithTopBoundedSubtreeSimp
variable {α : Type u} [Preorder α] {β : Type v}

/-- First component of `boundedSubtreeEquivSigma α β t` is the un-topped length of `t`. -/
@[simp, grind =] theorem boundedSubtreeEquivSigma_apply_fst (t : boundedSubtree α β) :
    (boundedSubtreeEquivSigma α β t).1 = (ofEndExtensionLex t.val).len.untop t.property := rfl

/-- Second component of `boundedSubtreeEquivSigma α β t` reads the entries of `t` below its
un-topped length. -/
@[simp, grind =] theorem boundedSubtreeEquivSigma_apply_snd (t : boundedSubtree α β)
    (i : Set.Iio (boundedSubtreeEquivSigma α β t).1) :
    (boundedSubtreeEquivSigma α β t).2 i =
      (ofEndExtensionLex t.val).val
        ⟨(i.val : WithTop α),
          (WithTop.coe_lt_coe.mpr i.property).trans_eq
            ((congrArg ((↑) : α → WithTop α) (boundedSubtreeEquivSigma_apply_fst t)).trans
              (WithTop.coe_untop _ t.property))⟩ := rfl

/-- The inverse map `(boundedSubtreeEquivSigma α β).symm` sends `p` to `⟨ofIio p.1 p.2, ...⟩`. -/
@[simp, grind =] theorem boundedSubtreeEquivSigma_symm_apply (p : Σ a : α, (Set.Iio a → β)) :
    (boundedSubtreeEquivSigma α β).symm p =
      ⟨ofIio p.1 p.2, ofIio_mem_boundedSubtree p.1 p.2⟩ := rfl

private lemma eq_ofIio_of_mem_boundedSubtree {t : EndExtensionLex (WithTop α) β}
    (ht : t ∈ boundedSubtree α β) :
    ∃ (a : α) (f : Set.Iio a → β), t = ofIio a f :=
  ⟨(boundedSubtreeEquivSigma α β ⟨t, ht⟩).1, (boundedSubtreeEquivSigma α β ⟨t, ht⟩).2,
    (congrArg Subtype.val ((boundedSubtreeEquivSigma α β).symm_apply_apply ⟨t, ht⟩)).symm⟩

private lemma eq_ofTop_of_notMem_boundedSubtree {t : EndExtensionLex (WithTop α) β}
    (ht : t ∉ boundedSubtree α β) :
    ∃ f : α → β, t = ofTop f := by
  have hlen : (ofEndExtensionLex t).len = ⊤ := not_not.mp ht
  refine ⟨fun i ↦ (ofEndExtensionLex t).val ⟨(i : WithTop α), hlen ▸ WithTop.coe_lt_top i⟩, ?_⟩
  refine ext hlen fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hx)
  rfl

end WithTopBoundedSubtreeSimp

section WithTopOrder
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] {β : Type v} [LinearOrder β]

omit [WellFoundedLT α] in
private lemma forall_lt_coe_of_forall {c : α}
    {P : (x : WithTop α) → x < (c : WithTop α) → Prop}
    (hP : ∀ (j : α) (hj : j < c), P (j : WithTop α) (WithTop.coe_lt_coe.mpr hj)) :
    ∀ (x : WithTop α) (hx : x < (c : WithTop α)), P x hx := by
  intro x hx
  obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hx)
  exact hP j (WithTop.coe_lt_coe.mp hx)

/-- Strict lexicographic comparison of two full-length sequences `ofTop f < ofTop g`. -/
theorem ofTop_lt_ofTop_iff {f g : α → β} :
    ofTop f < ofTop g ↔ ∃ c : α, (∀ j < c, f j = g j) ∧ f c < g c := by
  rw [lt_iff]
  constructor
  · rintro (hlt | ⟨γ, hs, _, hag, hlt⟩)
    · exact False.elim ((EndExtensionTree.len_lt_of_lt hlt).ne rfl)
    · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hs)
      exact ⟨c, fun j hj ↦ hag (j : WithTop α) (WithTop.coe_lt_coe.mpr hj), hlt⟩
  · rintro ⟨c, hag, hlt⟩
    refine Or.inr ⟨(c : WithTop α), WithTop.coe_lt_top c, WithTop.coe_lt_top c, ?_, hlt⟩
    exact forall_lt_coe_of_forall hag

/-- Strict lexicographic comparison `ofTop f < ofIio a g`. -/
theorem ofTop_lt_ofIio_iff {f : α → β} {a : α} {g : Set.Iio a → β} :
    ofTop f < ofIio a g ↔
      ∃ (c : α) (hc : c < a),
        (∀ (j : α) (hj : j < c), f j = g ⟨j, hj.trans hc⟩) ∧ f c < g ⟨c, hc⟩ := by
  rw [lt_iff]
  constructor
  · rintro (hlt | ⟨γ, _, ht, hag, hlt⟩)
    · exact False.elim (not_top_lt (EndExtensionTree.len_lt_of_lt hlt))
    · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ht)
      have hc : c < a := WithTop.coe_lt_coe.mp ht
      exact ⟨c, hc, fun j hj ↦ hag (j : WithTop α) (WithTop.coe_lt_coe.mpr hj), hlt⟩
  · rintro ⟨c, hc, hag, hlt⟩
    refine Or.inr ⟨(c : WithTop α), WithTop.coe_lt_top c, WithTop.coe_lt_coe.mpr hc, ?_, hlt⟩
    exact forall_lt_coe_of_forall fun j hj ↦ hag j hj

/-- Strict lexicographic comparison `ofIio a f < ofTop g`. -/
theorem ofIio_lt_ofTop_iff {a : α} {f : Set.Iio a → β} {g : α → β} :
    ofIio a f < ofTop g ↔
      (∀ (j : α) (hj : j < a), f ⟨j, hj⟩ = g j) ∨
        ∃ (c : α) (hc : c < a),
          (∀ (j : α) (hj : j < c), f ⟨j, hj.trans hc⟩ = g j) ∧ f ⟨c, hc⟩ < g c := by
  rw [lt_iff]
  constructor
  · rintro (hlt | ⟨γ, hs, _, hag, hlt⟩)
    · exact Or.inl fun j hj ↦ EndExtensionTree.val_eq_of_le hlt.le (WithTop.coe_lt_coe.mpr hj)
    · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hs)
      have hc : c < a := WithTop.coe_lt_coe.mp hs
      exact Or.inr ⟨c, hc, fun j hj ↦ hag (j : WithTop α) (WithTop.coe_lt_coe.mpr hj), hlt⟩
  · rintro (hpref | ⟨c, hc, hag, hlt⟩)
    · exact Or.inl (EndExtensionTree.lt_iff.mpr
        ⟨WithTop.coe_lt_top a, forall_lt_coe_of_forall fun j hj ↦ hpref j hj⟩)
    · exact Or.inr ⟨(c : WithTop α), WithTop.coe_lt_coe.mpr hc, WithTop.coe_lt_top c,
        forall_lt_coe_of_forall fun j hj ↦ hag j hj, hlt⟩

/-- Strict lexicographic comparison `ofIio a f < ofIio b g`. -/
theorem ofIio_lt_ofIio_iff {a b : α} {f : Set.Iio a → β} {g : Set.Iio b → β} :
    ofIio a f < ofIio b g ↔
      (∃ hab : a < b, ∀ (j : α) (hj : j < a), f ⟨j, hj⟩ = g ⟨j, hj.trans hab⟩) ∨
        ∃ (c : α) (ha : c < a) (hb : c < b),
          (∀ (j : α) (hj : j < c), f ⟨j, hj.trans ha⟩ = g ⟨j, hj.trans hb⟩) ∧
            f ⟨c, ha⟩ < g ⟨c, hb⟩ := by
  rw [lt_iff]
  constructor
  · rintro (hlt | ⟨γ, hs, ht, hag, hlt⟩)
    · refine Or.inl ⟨WithTop.coe_lt_coe.mp (EndExtensionTree.len_lt_of_lt hlt), fun j hj ↦ ?_⟩
      exact EndExtensionTree.val_eq_of_le hlt.le (WithTop.coe_lt_coe.mpr hj)
    · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hs)
      exact Or.inr ⟨c, WithTop.coe_lt_coe.mp hs, WithTop.coe_lt_coe.mp ht,
        fun j hj ↦ hag (j : WithTop α) (WithTop.coe_lt_coe.mpr hj), hlt⟩
  · rintro (⟨hab, hpref⟩ | ⟨c, ha, hb, hag, hlt⟩)
    · exact Or.inl (EndExtensionTree.lt_iff.mpr
        ⟨WithTop.coe_lt_coe.mpr hab, forall_lt_coe_of_forall fun j hj ↦ hpref j hj⟩)
    · exact Or.inr ⟨(c : WithTop α), WithTop.coe_lt_coe.mpr ha, WithTop.coe_lt_coe.mpr hb,
        forall_lt_coe_of_forall fun j hj ↦ hag j hj, hlt⟩

/-- Between any two distinct full-length sequences `ofTop f < ofTop g`, when `α` has no maximum,
there exists an element of `boundedSubtree α β` strictly between them. -/
theorem exists_mem_boundedSubtree_between_ofTop [NoMaxOrder α] {f g : α → β}
    (hfg : ofTop f < ofTop g) :
    ∃ d ∈ boundedSubtree α β, ofTop f < d ∧ d < ofTop g := by
  obtain ⟨c, hag, hlt⟩ := ofTop_lt_ofTop_iff.mp hfg
  obtain ⟨a, hca⟩ := exists_gt c
  refine ⟨ofIio a (fun j ↦ g j.val), ofIio_mem_boundedSubtree a _, ?_, ?_⟩
  · exact ofTop_lt_ofIio_iff.mpr ⟨c, hca, hag, hlt⟩
  · exact ofIio_lt_ofTop_iff.mpr (Or.inl fun _ _ ↦ rfl)

private lemma exists_mem_boundedSubtree_lt_ofTop [NoMaxOrder α]
    (l : EndExtensionLex (WithTop α) β) (g : α → β) (hlg : l < ofTop g) :
    ∃ d ∈ boundedSubtree α β, l < d ∧ d < ofTop g := by
  by_cases hl : l ∈ boundedSubtree α β
  · obtain ⟨a, f, rfl⟩ := eq_ofIio_of_mem_boundedSubtree hl
    obtain ⟨a', ha'⟩ := exists_gt a
    refine ⟨ofIio a' (fun j ↦ g j.val), ofIio_mem_boundedSubtree a' _, ?_,
      ofIio_lt_ofTop_iff.mpr (Or.inl fun _ _ ↦ rfl)⟩
    rcases ofIio_lt_ofTop_iff.mp hlg with hpref | ⟨c, hc, hag, hlt⟩
    · exact ofIio_lt_ofIio_iff.mpr (Or.inl ⟨ha', hpref⟩)
    · exact ofIio_lt_ofIio_iff.mpr (Or.inr ⟨c, hc, hc.trans ha', hag, hlt⟩)
  · obtain ⟨f, rfl⟩ := eq_ofTop_of_notMem_boundedSubtree hl
    exact exists_mem_boundedSubtree_between_ofTop hlg

/-- When `α` is well-ordered, nonempty, and has no maximum, `boundedSubtree α β` is dense
in `EndExtensionLex (WithTop α) β` with respect to the order topology. -/
theorem dense_boundedSubtree [NoMaxOrder α] [Nonempty α] :
    Dense (boundedSubtree α β) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  -- Step 1: Points already in `boundedSubtree α β` witness the intersection directly.
  by_cases hx : x ∈ boundedSubtree α β
  · exact ⟨x, hxU, hx⟩
  · -- Step 2: Otherwise `x = ofTop g` has a strictly smaller bounded-length initial segment `l₀`.
    obtain ⟨g, rfl⟩ := eq_ofTop_of_notMem_boundedSubtree hx
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hl₀ : ofIio a₀ (fun j ↦ g j.val) < ofTop g :=
      ofIio_lt_ofTop_iff.mpr (Or.inl fun _ _ ↦ rfl)
    -- Step 3: Find `(l, ofTop g] ⊆ U` in the order topology and place `d ∈ boundedSubtree` inside.
    obtain ⟨l, hl, hIoc⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hxU) ⟨_, hl₀⟩
    obtain ⟨d, hd, hld, hdg⟩ := exists_mem_boundedSubtree_lt_ofTop l g hl
    exact ⟨d, hIoc ⟨hld, hdg.le⟩, hd⟩

/-- Whenever `ofTop f < ofTop g` in `EndExtensionLex (WithTop α) β` (with `α` a successor
order without maximum and `β` a linear order without maximum), the open interval
`Set.Ioo (ofTop f) (ofTop g)` meets `boundedSubtree α β` in a set of cardinality at least `#β`. -/
theorem mk_le_Ioo_inter_boundedSubtree [SuccOrder α] [NoMaxOrder α] [NoMaxOrder β]
    {f g : α → β} (hfg : ofTop f < ofTop g) :
    Cardinal.lift.{u, v} #β ≤
      Cardinal.lift.{v, max u v} #{d : EndExtensionLex (WithTop α) β |
        d ∈ boundedSubtree α β ∧ ofTop f < d ∧ d < ofTop g} := by
  classical
  -- Step 1: Fix the least differing index `c` of `f` and `g`, plus three successors `c₁, c₂, a`.
  obtain ⟨c, hag, hlt⟩ := ofTop_lt_ofTop_iff.mp hfg
  let c₁ : α := Order.succ c
  let c₂ : α := Order.succ c₁
  let a : α := Order.succ c₂
  have hcc₁ : c < c₁ := Order.lt_succ c
  have hc₁c₂ : c₁ < c₂ := Order.lt_succ c₁
  have hc₂a : c₂ < a := Order.lt_succ c₂
  have hca : c < a := hcc₁.trans (hc₁c₂.trans hc₂a)
  -- Step 2: Embed `b : β` via length-`a` sequences branching strictly above `f c₁` at `c₁`.
  obtain ⟨u, hu⟩ := exists_gt (f c₁)
  let h : β → Set.Iio a → β := fun b j ↦
    if j.val ≤ c then f j.val else if j.val = c₁ then u else b
  let φ : β → {d : EndExtensionLex (WithTop α) β |
      d ∈ boundedSubtree α β ∧ ofTop f < d ∧ d < ofTop g} := fun b ↦
    ⟨ofIio a (h b), ofIio_mem_boundedSubtree a (h b), by
      refine ofTop_lt_ofIio_iff.mpr ⟨c₁, hc₁c₂.trans hc₂a, fun j hj ↦ ?_, ?_⟩
      · have hjc : j ≤ c := Order.lt_succ_iff.mp hj
        simp only [h, hjc, ↓reduceIte]
      · simp only [h, hcc₁.not_ge, ↓reduceIte]
        exact hu, by
      refine ofIio_lt_ofTop_iff.mpr (Or.inr ⟨c, hca, fun j hj ↦ ?_, ?_⟩)
      · simp only [h, hj.le, ↓reduceIte]
        exact hag j hj
      · simp only [h, le_rfl, ↓reduceIte]
        exact hlt⟩
  -- Step 3: Recover `b` at coordinate `c₂` to prove injectivity and lift the cardinality bound.
  have hφ : Function.Injective φ := by
    intro b₁ b₂ heq
    have hfun : h b₁ = h b₂ := ofIio_injective a (congrArg Subtype.val heq)
    have hnot1 : ¬ c₂ ≤ c := (hcc₁.trans hc₁c₂).not_ge
    simpa only [h, hnot1, ↓reduceIte, hc₁c₂.ne'] using congrFun hfun ⟨c₂, hc₂a⟩
  have hle := Cardinal.lift_mk_le.{max u v, v, max u v}.mpr ⟨⟨φ, hφ⟩⟩
  rw [Cardinal.lift_id'.{max u v, max u v}, congrFun Cardinal.lift_umax.{v, u} #β] at hle
  rwa [Cardinal.lift_id'.{v, max u v}]

end WithTopOrder

end EndExtensionLex

end Order

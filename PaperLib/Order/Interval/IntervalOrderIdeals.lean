/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# Interval Orders, Finite Order Ideals, Frontiers, and Chain-Partition Bounds

Order-theoretic infrastructure for strict interval orders and finite order ideals (downward-closed
subsets) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Strict intervals and interval orders (`PaperLib.IntervalOrder`)**:
   `PaperLib.IntervalOrder.StrictInterval`, `PaperLib.IntervalOrder.precedes`, and Fishburn's
   `(2 + 2)`-free interval-order property `PaperLib.IntervalOrder.isIntervalOrder_precedes`.
2. **Finite order ideals, maximal-element frontiers, and covering edges**:
   `PaperLib.IntervalOrder.IsFinsetIdeal`, `PaperLib.IntervalOrder.idealsFinset`,
   `PaperLib.IntervalOrder.frontierOf`, `PaperLib.IntervalOrder.idealEdges`, and the injectivity
   of the frontier map `PaperLib.IntervalOrder.ideal_eq_of_frontierOf_eq`.
3. **Parameterized ideal and covering-edge bounds for chain-partitioned interval orders**:
   when a finite set `S` of `n` intervals is partitioned by a map `chain : α → P` into `k` chains
   of pairwise non-overlapping intervals (`PaperLib.IntervalOrder.IsChainDisjoint`), the number of
   order ideals of `S` is at most `1 + n * 2 ^ (k - 1)`
   (`PaperLib.IntervalOrder.card_idealsFinset_le`) and the number of covering edges is at most
   `n * k * 2 ^ (k - 1)` (`PaperLib.IntervalOrder.card_idealEdges_le`).

## Main definitions

* `PaperLib.IntervalOrder.StrictInterval`: closed interval `[lo, hi]` with `lo < hi`.
* `PaperLib.IntervalOrder.precedes`: strict precedence `(iv x).hi < (iv y).lo`.
* `PaperLib.IntervalOrder.IsFinsetIdeal`: downward-closed subset of a finite poset carrier `S`.
* `PaperLib.IntervalOrder.idealsFinset`: finset of all order ideals of `(S, r)`.
* `PaperLib.IntervalOrder.frontierOf`: maximal elements of a finite set under `r`.
* `PaperLib.IntervalOrder.idealEdges`: covering transitions `(I₁, x, I₂)` with `I₂ = I₁ ∪ {x}`.
* `PaperLib.IntervalOrder.IsChainDisjoint`: intervals with equal chain label are strictly ordered.

## Main results

* `PaperLib.IntervalOrder.isIntervalOrder_precedes`: `precedes iv` satisfies
  `PaperLib.IntervalOrder.IsIntervalOrder`.
* `PaperLib.IntervalOrder.ideal_eq_of_frontierOf_eq` and
  `PaperLib.IntervalOrder.card_frontiers_eq_card_ideals`: ideals of a finite strict partial order
  are uniquely determined by their frontiers.
* `PaperLib.IntervalOrder.card_frontierOf_le_chains`: every frontier of a chain-disjoint interval
  set has cardinality at most `k`.
* `PaperLib.IntervalOrder.card_idealsFinset_le`: `|Ideals(S)| ≤ 1 + n * 2 ^ (k - 1)`.
* `PaperLib.IntervalOrder.card_idealEdges_le`: `|Edges(S)| ≤ n * k * 2 ^ (k - 1)`.

## References

* P. C. Fishburn, *Interval Orders and Interval Graphs: A Study of Partially Ordered Sets* (1985),
  John Wiley & Sons, ISBN 978-0-471-81284-5.
* M. T. Keller and W. T. Trotter, *Applied Combinatorics* (2017), Sections 6.6–6.7.
-/

public section

namespace PaperLib

namespace IntervalOrder

section StrictIntervals

variable {α T : Type*}

/-- A strict interval `[lo, hi]` in a preordered type `T` with `lo < hi`. -/
@[ext]
structure StrictInterval (T : Type*) [Preorder T] where
  /-- Left endpoint of the interval. -/
  lo : T
  /-- Right endpoint of the interval. -/
  hi : T
  /-- Strict non-degeneracy `lo < hi`. -/
  lo_lt_hi : lo < hi

instance instInhabitedStrictIntervalNat : Inhabited (StrictInterval ℕ) :=
  ⟨⟨0, 1, Nat.zero_lt_one⟩⟩

/-- Strict interval precedence: `x` strictly precedes `y` iff `(iv x).hi < (iv y).lo`. -/
def precedes [Preorder T] (iv : α → StrictInterval T) (x y : α) : Prop :=
  (iv x).hi < (iv y).lo

/-- Characterization of `precedes` in terms of endpoints. -/
theorem precedes_iff [Preorder T] {iv : α → StrictInterval T} {x y : α} :
    precedes iv x y ↔ (iv x).hi < (iv y).lo :=
  Iff.rfl

/-- Strict interval precedence is irreflexive. -/
theorem precedes_irrefl [Preorder T] (iv : α → StrictInterval T) (x : α) :
    ¬ precedes iv x x :=
  fun h ↦ lt_irrefl (iv x).lo ((iv x).lo_lt_hi.trans h)

/-- Strict interval precedence is transitive. -/
theorem precedes_trans [Preorder T] {iv : α → StrictInterval T} {x y z : α}
    (hxy : precedes iv x y) (hyz : precedes iv y z) : precedes iv x z :=
  (hxy.trans (iv y).lo_lt_hi).trans hyz

/-- Strict interval precedence is asymmetric. -/
theorem precedes_asymm [Preorder T] {iv : α → StrictInterval T} {x y : α}
    (hxy : precedes iv x y) : ¬ precedes iv y x :=
  fun hyx ↦ precedes_irrefl iv x (precedes_trans hxy hyx)

/-- Fishburn's strict interval order condition: a strict partial order satisfying the
`(2 + 2)`-free property `r a1 b1 ∧ r a2 b2 → r a1 b2 ∨ r a2 b1`. -/
def IsIntervalOrder (r : α → α → Prop) : Prop :=
  IsStrictOrder α r ∧ ∀ a1 b1 a2 b2, r a1 b1 ∧ r a2 b2 → r a1 b2 ∨ r a2 b1

/-- Over any linearly ordered endpoint domain, `precedes iv` is an interval order in the sense of
Fishburn (`PaperLib.IntervalOrder.IsIntervalOrder`). -/
theorem isIntervalOrder_precedes [LinearOrder T] (iv : α → StrictInterval T) :
    IsIntervalOrder (precedes iv) := by
  refine ⟨{ irrefl := precedes_irrefl iv, trans := fun _ _ _ ↦ precedes_trans }, ?_⟩
  intro a1 b1 a2 b2 ⟨h1, h2⟩
  rcases le_or_gt (iv a2).hi (iv a1).hi with hle | hlt
  · exact Or.inr (lt_of_le_of_lt hle h1)
  · exact Or.inl (hlt.trans h2)

end StrictIntervals

section IdealsAndFrontiers

variable {α : Type*}

/-- A subset `I ⊆ S` is an order ideal (downward-closed subset) of `(S, r)` if whenever `y ∈ I`,
`x ∈ S`, and `r x y`, we have `x ∈ I`. -/
def IsFinsetIdeal (r : α → α → Prop) (S I : Finset α) : Prop :=
  I ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ I, r x y → x ∈ I

/-- Characterization of `IsFinsetIdeal`. -/
theorem isFinsetIdeal_iff {r : α → α → Prop} {S I : Finset α} :
    IsFinsetIdeal r S I ↔ I ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ I, r x y → x ∈ I :=
  Iff.rfl

/-- The empty finset is always an order ideal of `(S, r)`. -/
@[simp]
theorem isFinsetIdeal_empty (r : α → α → Prop) (S : Finset α) :
    IsFinsetIdeal r S ∅ :=
  ⟨Finset.empty_subset S, fun _ _ _ hy ↦ absurd hy (Finset.notMem_empty _)⟩

/-- The full carrier `S` is always an order ideal of `(S, r)`. -/
@[simp]
theorem isFinsetIdeal_self (r : α → α → Prop) (S : Finset α) :
    IsFinsetIdeal r S S :=
  ⟨Finset.Subset.refl S, fun _ hx _ _ _ ↦ hx⟩

/-- Order ideals of `(S, r)` are closed under binary union. -/
theorem IsFinsetIdeal.union [DecidableEq α] {r : α → α → Prop} {S I₁ I₂ : Finset α}
    (h₁ : IsFinsetIdeal r S I₁) (h₂ : IsFinsetIdeal r S I₂) :
    IsFinsetIdeal r S (I₁ ∪ I₂) := by
  refine ⟨Finset.union_subset h₁.1 h₂.1, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_union.mp hy with hy₁ | hy₂
  · exact Finset.mem_union_left _ (h₁.2 x hx y hy₁ hxy)
  · exact Finset.mem_union_right _ (h₂.2 x hx y hy₂ hxy)

/-- Order ideals of `(S, r)` are closed under binary intersection. -/
theorem IsFinsetIdeal.inter [DecidableEq α] {r : α → α → Prop} {S I₁ I₂ : Finset α}
    (h₁ : IsFinsetIdeal r S I₁) (h₂ : IsFinsetIdeal r S I₂) :
    IsFinsetIdeal r S (I₁ ∩ I₂) := by
  refine ⟨(Finset.inter_subset_left).trans h₁.1, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_inter.mp hy with ⟨hy₁, hy₂⟩
  exact Finset.mem_inter.mpr ⟨h₁.2 x hx y hy₁ hxy, h₂.2 x hx y hy₂ hxy⟩

/-- The finset of all order ideals of `(S, r)`. -/
noncomputable def idealsFinset (r : α → α → Prop) (S : Finset α) : Finset (Finset α) := by
  classical exact S.powerset.filter (IsFinsetIdeal r S)

/-- Membership in `idealsFinset r S` holds iff `IsFinsetIdeal r S I`. -/
@[simp]
theorem mem_idealsFinset {r : α → α → Prop} {S I : Finset α} :
    I ∈ idealsFinset r S ↔ IsFinsetIdeal r S I := by
  classical
  simp only [idealsFinset, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The empty finset belongs to `idealsFinset r S`. -/
theorem empty_mem_idealsFinset (r : α → α → Prop) (S : Finset α) :
    ∅ ∈ idealsFinset r S :=
  mem_idealsFinset.mpr (isFinsetIdeal_empty r S)

/-- The full carrier `S` belongs to `idealsFinset r S`. -/
theorem self_mem_idealsFinset (r : α → α → Prop) (S : Finset α) :
    S ∈ idealsFinset r S :=
  mem_idealsFinset.mpr (isFinsetIdeal_self r S)

/-- The frontier (finset of `r`-maximal elements) of a finset `I`. -/
noncomputable def frontierOf (r : α → α → Prop) (I : Finset α) : Finset α := by
  classical exact I.filter fun x ↦ ∀ y ∈ I, ¬ r x y

/-- Membership in `frontierOf r I` holds iff `x ∈ I` has no strict `r`-successor in `I`. -/
@[simp]
theorem mem_frontierOf {r : α → α → Prop} {I : Finset α} {x : α} :
    x ∈ frontierOf r I ↔ x ∈ I ∧ ∀ y ∈ I, ¬ r x y := by
  classical simp [frontierOf]

/-- Every frontier is a subset of its underlying finset `I`. -/
theorem frontierOf_subset (r : α → α → Prop) (I : Finset α) :
    frontierOf r I ⊆ I := by
  intro x hx
  exact (mem_frontierOf.mp hx).1

/-- The frontier of the empty finset is empty. -/
@[simp]
theorem frontierOf_empty (r : α → α → Prop) :
    frontierOf r (∅ : Finset α) = ∅ := by
  ext x
  simp

/-- In any finite set under a strict partial order on `I`, every element of `I` is either maximal
or strictly precedes some maximal element of `I`. -/
theorem exists_mem_frontierOf_eq_or_rel {r : α → α → Prop} {I : Finset α}
    (hirr : ∀ x ∈ I, ¬ r x x)
    (htrans : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, r x y → r y z → r x z) :
    ∀ x ∈ I, ∃ m ∈ frontierOf r I, x = m ∨ r x m := by
  classical
  let upperCount (x : α) : ℕ := (I.filter (r x ·)).card
  suffices ∀ n, ∀ x ∈ I, upperCount x = n → ∃ m ∈ frontierOf r I, x = m ∨ r x m by
    intro x hx
    exact this (upperCount x) x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hcard
    by_cases hmax : ∀ y ∈ I, ¬ r x y
    · exact ⟨x, mem_frontierOf.mpr ⟨hx, hmax⟩, Or.inl rfl⟩
    · push Not at hmax
      obtain ⟨y, hy, hxy⟩ := hmax
      have hsub : I.filter (r y ·) ⊂ I.filter (r x ·) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, htrans x hx y hy z hz.1 hxy hz.2⟩
        · have hy_in : y ∈ I.filter (r x ·) := Finset.mem_filter.mpr ⟨hy, hxy⟩
          rw [← heq, Finset.mem_filter] at hy_in
          exact hirr y hy hy_in.2
      have hlt : upperCount y < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨m, hm, hym⟩ := ih (upperCount y) hlt y hy rfl
      refine ⟨m, hm, ?_⟩
      rcases hym with rfl | hym
      · exact Or.inr hxy
      · exact Or.inr (htrans x hx y hy m (frontierOf_subset r I hm) hxy hym)

/-- Two order ideals of a finite strict partial order `(S, r)` with equal frontiers are equal. -/
theorem ideal_eq_of_frontierOf_eq {r : α → α → Prop} {S I₁ I₂ : Finset α}
    (hirr : ∀ x ∈ S, ¬ r x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z)
    (hI₁ : IsFinsetIdeal r S I₁) (hI₂ : IsFinsetIdeal r S I₂)
    (hf : frontierOf r I₁ = frontierOf r I₂) : I₁ = I₂ := by
  have hsub : ∀ {A B : Finset α}, IsFinsetIdeal r S A → IsFinsetIdeal r S B →
      frontierOf r A ⊆ frontierOf r B → A ⊆ B := by
    intro A B hA hB hAB x hx
    obtain ⟨m, hm, hxm⟩ := exists_mem_frontierOf_eq_or_rel
      (fun u hu ↦ hirr u (hA.1 hu))
      (fun u hu v hv w hw ↦ htrans u (hA.1 hu) v (hA.1 hv) w (hA.1 hw))
      x hx
    have hmB : m ∈ B := (mem_frontierOf.mp (hAB hm)).1
    rcases hxm with rfl | hxm
    · exact hmB
    · exact hB.2 x (hA.1 hx) m hmB hxm
  exact Finset.Subset.antisymm (hsub hI₁ hI₂ hf.subset) (hsub hI₂ hI₁ hf.symm.subset)

/-- The image of `idealsFinset r S` under `frontierOf r` has the same cardinality as
`idealsFinset r S` whenever `r` is a strict partial order on `S`. -/
theorem card_frontiers_eq_card_ideals [DecidableEq α] {r : α → α → Prop} {S : Finset α}
    (hirr : ∀ x ∈ S, ¬ r x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → r x z) :
    ((idealsFinset r S).image (frontierOf r)).card = (idealsFinset r S).card := by
  refine Finset.card_image_of_injOn fun I₁ h₁ I₂ h₂ hf ↦ ?_
  exact ideal_eq_of_frontierOf_eq hirr htrans
    (mem_idealsFinset.mp h₁) (mem_idealsFinset.mp h₂) hf

/-- Covering edges `(I₁, x, I₂)` between order ideals of `(S, r)` where `x ∉ I₁` and
`I₂ = insert x I₁`. -/
noncomputable def idealEdges (r : α → α → Prop) (S : Finset α) :
    Finset (Finset α × α × Finset α) := by
  classical
  exact ((idealsFinset r S).biUnion fun I₁ ↦
    (S \ I₁).biUnion fun x ↦
      if insert x I₁ ∈ idealsFinset r S then {(I₁, x, insert x I₁)} else ∅)

/-- Membership in `idealEdges r S` holds iff `e.1` and `e.2.2` are order ideals and `e.2.2` adds
the single fresh element `e.2.1` to `e.1`. -/
@[simp]
theorem mem_idealEdges {r : α → α → Prop} {S : Finset α}
    {e : Finset α × α × Finset α} :
    e ∈ idealEdges r S ↔
      IsFinsetIdeal r S e.1 ∧ IsFinsetIdeal r S e.2.2 ∧
        e.2.1 ∉ e.1 ∧ ∀ z, z ∈ e.2.2 ↔ z = e.2.1 ∨ z ∈ e.1 := by
  classical
  rcases e with ⟨I₁, x, I₂⟩
  simp only [idealEdges, Finset.mem_biUnion, Finset.mem_sdiff, mem_idealsFinset]
  constructor
  · rintro ⟨J₁, hJ₁, y, ⟨_, hyJ₁⟩, hmem⟩
    split_ifs at hmem with hJ₂
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2, h3⟩
      subst h1 h2
      refine ⟨hJ₁, h3 ▸ hJ₂, hyJ₁, fun z ↦ ?_⟩
      rw [h3, Finset.mem_insert]
    · exact absurd hmem (Finset.notMem_empty _)
  · rintro ⟨hI₁, hI₂, hxI₁, hmem_iff⟩
    have hI₂_eq : I₂ = insert x I₁ := by
      ext z
      rw [Finset.mem_insert]
      exact hmem_iff z
    have hxS : x ∈ S := hI₂.1 ((hmem_iff x).mpr (Or.inl rfl))
    have hJ₂ : IsFinsetIdeal r S (insert x I₁) := hI₂_eq ▸ hI₂
    refine ⟨I₁, hI₁, x, ⟨hxS, hxI₁⟩, ?_⟩
    simp only [hJ₂, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, true_and]
    exact hI₂_eq

/-- In any covering edge `(I₁, x, I₂)` of `(S, r)` with `r` irreflexive on `S`, the added element
`x` belongs to `frontierOf r I₂`. -/
theorem mem_frontierOf_of_mem_idealEdges {r : α → α → Prop} {S I₁ I₂ : Finset α} {x : α}
    (hirr : ∀ u ∈ S, ¬ r u u)
    (he : (I₁, x, I₂) ∈ idealEdges r S) : x ∈ frontierOf r I₂ := by
  obtain ⟨hI₁, hI₂, hxI₁, hmem_iff⟩ := mem_idealEdges.mp he
  rw [mem_frontierOf]
  have hxI₂ : x ∈ I₂ := (hmem_iff x).mpr (Or.inl rfl)
  refine ⟨hxI₂, fun y hy hxy ↦ ?_⟩
  rcases (hmem_iff y).mp hy with hyx | hyI₁
  · rw [hyx] at hxy
    exact hirr x (hI₂.1 hxI₂) hxy
  · exact hxI₁ (hI₁.2 x (hI₂.1 hxI₂) y hyI₁ hxy)

end IdealsAndFrontiers

section ChainBounds

variable {α P T : Type*} [LinearOrder T]

/-- A finset `S` of intervals is chain-disjoint with respect to a process/chain coloring
`chain : α → P` if any two distinct elements of `S` with the same chain label are strictly ordered
under `precedes iv`. -/
def IsChainDisjoint (iv : α → StrictInterval T) (chain : α → P) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → chain x = chain y → precedes iv x y ∨ precedes iv y x

/-- Characterization of `IsChainDisjoint`. -/
theorem isChainDisjoint_iff {iv : α → StrictInterval T} {chain : α → P} {S : Finset α} :
    IsChainDisjoint iv chain S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → chain x = chain y → precedes iv x y ∨ precedes iv y x :=
  Iff.rfl

/-- Every frontier of `I ⊆ S` under `precedes iv` injects into `S.image chain` whenever `S` is
chain-disjoint, bounding the frontier size by the number of active chains `k`. -/
theorem card_frontierOf_le_chains [DecidableEq P] {iv : α → StrictInterval T} {chain : α → P}
    {S I : Finset α} (hdisj : IsChainDisjoint iv chain S) (hIS : I ⊆ S) :
    (frontierOf (precedes iv) I).card ≤ (S.image chain).card := by
  have hinj : Set.InjOn chain (frontierOf (precedes iv) I) := by
    intro x hx y hy hchain
    by_contra hne
    rw [Finset.mem_coe, mem_frontierOf] at hx hy
    rcases hdisj x (hIS hx.1) y (hIS hy.1) hne hchain with hxy | hyx
    · exact hx.2 y hy.1 hxy
    · exact hy.2 x hx.1 hyx
  calc
    (frontierOf (precedes iv) I).card =
        ((frontierOf (precedes iv) I).image chain).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.image chain).card :=
        Finset.card_le_card (Finset.image_subset_image ((frontierOf_subset _ I).trans hIS))

/-- **Interval-order ideal bound**: for any finite set `S` of `n = S.card` strict intervals
partitioned into `k = (S.image chain).card` pairwise-ordered chains, the number of order ideals of
`(S, precedes iv)` is at most `1 + n * 2 ^ (k - 1)`. -/
theorem card_idealsFinset_le [DecidableEq P] {iv : α → StrictInterval T} {chain : α → P}
    {S : Finset α} (hdisj : IsChainDisjoint iv chain S) :
    (idealsFinset (precedes iv) S).card ≤ 1 + S.card * 2 ^ ((S.image chain).card - 1) := by
  classical
  let nonEmptyIdeals : Finset (Finset α) := (idealsFinset (precedes iv) S).erase ∅
  have hcard_split : (idealsFinset (precedes iv) S).card = nonEmptyIdeals.card + 1 :=
    (Finset.card_erase_add_one (empty_mem_idealsFinset (precedes iv) S)).symm
  rw [hcard_split, Nat.add_comm 1]
  refine Nat.add_le_add_right ?_ 1
  -- Lexicographic key `((iv x).lo, S.toList.idxOf x)` orders `S`.
  let key (x : α) : T ×ₗ ℕ := toLex ((iv x).lo, S.toList.idxOf x)
  have hkey_lo_le : ∀ {x y : α}, key x ≤ key y → (iv x).lo ≤ (iv y).lo := by
    intro x y hle
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  -- Group nonempty ideals by their `key`-maximum element `xStar ∈ S`.
  let fiber (xStar : α) : Finset (Finset α) :=
    nonEmptyIdeals.filter fun I ↦ xStar ∈ I ∧ ∀ y ∈ I, key y ≤ key xStar
  have hcover : nonEmptyIdeals ⊆ S.biUnion fiber := by
    intro I hI
    have hI_mem : I ∈ idealsFinset (precedes iv) S := Finset.mem_of_mem_erase hI
    have hI_ne : I.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hI)
    have hI_ideal : IsFinsetIdeal (precedes iv) S I := mem_idealsFinset.mp hI_mem
    let m : T ×ₗ ℕ := (I.image key).max' (hI_ne.image key)
    have hm_mem : m ∈ I.image key := Finset.max'_mem (I.image key) (hI_ne.image key)
    obtain ⟨xStar, hxStarI, hxStarKey⟩ := Finset.mem_image.mp hm_mem
    refine Finset.mem_biUnion.mpr
      ⟨xStar, hI_ideal.1 hxStarI, Finset.mem_filter.mpr ⟨hI, hxStarI, ?_⟩⟩
    intro y hyI
    rw [hxStarKey]
    exact Finset.le_max' (I.image key) (key y) (Finset.mem_image_of_mem key hyI)
  -- Bound each fiber over `xStar ∈ S` by `2 ^ (k - 1)` via active straddling chains.
  have hfiber_le : ∀ xStar ∈ S, (fiber xStar).card ≤ 2 ^ ((S.image chain).card - 1) := by
    intro xStar hxStarS
    let otherChains : Finset P := (S.image chain).erase (chain xStar)
    let sig (I : Finset α) : Finset P :=
      otherChains.filter fun p ↦
        ∃ y ∈ I, chain y = p ∧ (iv y).lo ≤ (iv xStar).lo ∧ (iv xStar).lo ≤ (iv y).hi
    have hsig_sub : ∀ I ∈ fiber xStar, sig I ∈ otherChains.powerset :=
      fun I _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hsig_inj : Set.InjOn sig (fiber xStar) := by
      intro I₁ hI₁ I₂ hI₂ hsig
      rw [Finset.mem_coe, Finset.mem_filter] at hI₁ hI₂
      rcases hI₁ with ⟨hI₁_ne, hx₁, hmax₁⟩
      rcases hI₂ with ⟨hI₂_ne, hx₂, hmax₂⟩
      have hId₁ : IsFinsetIdeal (precedes iv) S I₁ :=
        mem_idealsFinset.mp (Finset.mem_of_mem_erase hI₁_ne)
      have hId₂ : IsFinsetIdeal (precedes iv) S I₂ :=
        mem_idealsFinset.mp (Finset.mem_of_mem_erase hI₂_ne)
      have hmem_iff : ∀ {A B : Finset α},
          IsFinsetIdeal (precedes iv) S A → IsFinsetIdeal (precedes iv) S B →
          xStar ∈ A → xStar ∈ B →
          (∀ z ∈ A, key z ≤ key xStar) → (∀ z ∈ B, key z ≤ key xStar) →
          sig A ⊆ sig B → A ⊆ B := by
        intro A B hA hB hxA hxB hmA hmB hsigAB y hyA
        have hyS : y ∈ S := hA.1 hyA
        by_cases hyx : y = xStar
        · exact hyx ▸ hxB
        have hlo : (iv y).lo ≤ (iv xStar).lo := hkey_lo_le (hmA y hyA)
        rcases lt_or_ge (iv y).hi (iv xStar).lo with hprec | hstrad
        · exact hB.2 y hyS xStar hxB hprec
        · have hchain_ne : chain y ≠ chain xStar := by
            intro hch
            rcases hdisj y hyS xStar hxStarS hyx hch with h1 | h2
            · exact not_lt_of_ge hstrad h1
            · exact not_lt_of_ge hlo ((iv xStar).lo_lt_hi.trans h2)
          have hchain_mem : chain y ∈ sig A := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hchain_ne,
              Finset.mem_image_of_mem chain hyS⟩, y, hyA, rfl, hlo, hstrad⟩
          obtain ⟨_, ⟨z, hzB, hzch, hzlo, hzhi⟩⟩ := Finset.mem_filter.mp (hsigAB hchain_mem)
          by_cases hzy : z = y
          · exact hzy ▸ hzB
          · rcases hdisj z (hB.1 hzB) y hyS hzy hzch with h1 | h2
            · exact False.elim (not_lt_of_ge hzhi (h1.trans_le hlo))
            · exact False.elim (not_lt_of_ge hstrad (h2.trans_le hzlo))
      exact Finset.Subset.antisymm
        (hmem_iff hId₁ hId₂ hx₁ hx₂ hmax₁ hmax₂ hsig.subset)
        (hmem_iff hId₂ hId₁ hx₂ hx₁ hmax₂ hmax₁ hsig.symm.subset)
    calc
      (fiber xStar).card = ((fiber xStar).image sig).card :=
        (Finset.card_image_of_injOn hsig_inj).symm
      _ ≤ otherChains.powerset.card :=
        Finset.card_le_card (fun Q hQ ↦ by
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hQ
          exact hsig_sub I hI)
      _ = 2 ^ otherChains.card := Finset.card_powerset otherChains
      _ = 2 ^ ((S.image chain).card - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem chain hxStarS)]
  have hbiUnion_mul : ∀ (A : Finset α) (M : ℕ),
      (∀ a ∈ A, (fiber a).card ≤ M) → (A.biUnion fiber).card ≤ A.card * M := by
    intro A M hM
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul]
      have h1 : (fiber a).card ≤ M := hM a (Finset.mem_insert_self a s)
      have h2 : (s.biUnion fiber).card ≤ s.card * M :=
        ih (fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))
      exact (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_le_card hcover).trans
    (hbiUnion_mul S (2 ^ ((S.image chain).card - 1)) hfiber_le)

/-- **Interval-order covering-edge bound**: for any finite set `S` of `n = S.card` strict intervals
partitioned into `k = (S.image chain).card` pairwise-ordered chains, the number of covering edges
between order ideals of `(S, precedes iv)` is at most `n * k * 2 ^ (k - 1)`. -/
theorem card_idealEdges_le [DecidableEq P] {iv : α → StrictInterval T} {chain : α → P}
    {S : Finset α} (hdisj : IsChainDisjoint iv chain S) :
    (idealEdges (precedes iv) S).card ≤
      S.card * (S.image chain).card * 2 ^ ((S.image chain).card - 1) := by
  classical
  let nonEmptyIdeals : Finset (Finset α) := (idealsFinset (precedes iv) S).erase ∅
  let targetProd : Finset (Finset α × P) := nonEmptyIdeals ×ˢ (S.image chain)
  let toPair (e : Finset α × α × Finset α) : Finset α × P := (e.2.2, chain e.2.1)
  have hmaps : ∀ e ∈ idealEdges (precedes iv) S, toPair e ∈ targetProd := by
    intro e he
    have hfront : e.2.1 ∈ frontierOf (precedes iv) e.2.2 :=
      mem_frontierOf_of_mem_idealEdges (fun u _ ↦ precedes_irrefl iv u) he
    obtain ⟨_, hI₂, _, _⟩ := mem_idealEdges.mp he
    have hxI₂ : e.2.1 ∈ e.2.2 := frontierOf_subset _ _ hfront
    have hne : e.2.2 ≠ ∅ := by
      intro hemp
      rw [hemp] at hxI₂
      exact Finset.notMem_empty _ hxI₂
    exact Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, mem_idealsFinset.mpr hI₂⟩,
        Finset.mem_image_of_mem chain (hI₂.1 hxI₂)⟩
  have hinj : Set.InjOn toPair (idealEdges (precedes iv) S) := by
    intro e₁ he₁ e₂ he₂ heq
    rcases e₁ with ⟨I₁, x₁, J₁⟩
    rcases e₂ with ⟨I₂, x₂, J₂⟩
    obtain ⟨hj, hch⟩ := Prod.mk.inj heq
    subst hj
    have hf₁ : x₁ ∈ frontierOf (precedes iv) J₁ :=
      mem_frontierOf_of_mem_idealEdges (fun u _ ↦ precedes_irrefl iv u) he₁
    have hf₂ : x₂ ∈ frontierOf (precedes iv) J₁ :=
      mem_frontierOf_of_mem_idealEdges (fun u _ ↦ precedes_irrefl iv u) he₂
    obtain ⟨_, hJ₁, hxI₁, hmem₁⟩ := mem_idealEdges.mp he₁
    obtain ⟨_, _, hxI₂, hmem₂⟩ := mem_idealEdges.mp he₂
    dsimp only at hJ₁ hxI₁ hmem₁ hxI₂ hmem₂
    have hx : x₁ = x₂ := by
      by_contra hne
      rw [mem_frontierOf] at hf₁ hf₂
      rcases hdisj x₁ (hJ₁.1 hf₁.1) x₂ (hJ₁.1 hf₂.1) hne hch with h12 | h21
      · exact hf₁.2 x₂ hf₂.1 h12
      · exact hf₂.2 x₁ hf₁.1 h21
    subst hx
    have hI₁_eq : I₁ = I₂ := by
      ext z
      have h1 := hmem₁ z
      have h2 := hmem₂ z
      by_cases hzx : z = x₁
      · subst hzx
        exact ⟨fun h ↦ False.elim (hxI₁ h), fun h ↦ False.elim (hxI₂ h)⟩
      · exact ⟨fun h ↦ ((h2.mp (h1.mpr (Or.inr h))).resolve_left hzx),
          fun h ↦ ((h1.mp (h2.mpr (Or.inr h))).resolve_left hzx)⟩
    rw [hI₁_eq]
  have hnonEmpty_le : nonEmptyIdeals.card ≤ S.card * 2 ^ ((S.image chain).card - 1) := by
    have htotal := card_idealsFinset_le hdisj
    have hsplit : (idealsFinset (precedes iv) S).card = nonEmptyIdeals.card + 1 :=
      (Finset.card_erase_add_one (empty_mem_idealsFinset (precedes iv) S)).symm
    omega
  calc
    (idealEdges (precedes iv) S).card =
        ((idealEdges (precedes iv) S).image toPair).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ targetProd.card := Finset.card_le_card (fun p hp ↦ by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
          exact hmaps e he)
    _ = nonEmptyIdeals.card * (S.image chain).card := Finset.card_product _ _
    _ ≤ (S.card * 2 ^ ((S.image chain).card - 1)) * (S.image chain).card :=
          Nat.mul_le_mul_right _ hnonEmpty_le
    _ = S.card * (S.image chain).card * 2 ^ ((S.image chain).card - 1) := by
          ac_rfl

-- Concrete non-vacuity and sharpness sanity check on two overlapping intervals (`n = 2, k = 2`):
-- all 4 subsets are ideals (`4 ≤ 1 + 2 * 2^1 = 5`) and there are 4 covering edges (`4 ≤ 8`).
example :
    let iv : Fin 2 → StrictInterval ℕ := fun _ ↦ ⟨0, 1, Nat.zero_lt_one⟩
    let S : Finset (Fin 2) := {0, 1}
    IsChainDisjoint iv id S ∧ (idealsFinset (precedes iv) S).card = 4 := by
  refine ⟨fun x _ y _ hne hch ↦ False.elim (hne hch), ?_⟩
  have hsub : ∀ I ∈ ({0, 1} : Finset (Fin 2)).powerset,
      I ∈ idealsFinset (precedes (fun _ : Fin 2 ↦ (⟨0, 1, Nat.zero_lt_one⟩ : StrictInterval ℕ)))
        {0, 1} := by
    intro I hI
    rw [mem_idealsFinset]
    refine ⟨Finset.mem_powerset.mp hI, fun _ _ _ _ hxy ↦ ?_⟩
    exact False.elim (Nat.not_lt_zero 1 hxy)
  have heq :
      idealsFinset (precedes (fun _ : Fin 2 ↦ (⟨0, 1, Nat.zero_lt_one⟩ : StrictInterval ℕ)))
        {0, 1} = ({0, 1} : Finset (Fin 2)).powerset :=
    Finset.Subset.antisymm (fun I hI ↦ Finset.mem_powerset.mpr (mem_idealsFinset.mp hI).1) hsub
  rw [heq, Finset.card_powerset]
  decide

end ChainBounds

end IntervalOrder

end PaperLib

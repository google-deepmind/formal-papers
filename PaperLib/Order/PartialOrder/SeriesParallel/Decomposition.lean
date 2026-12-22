module

public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation
public import Mathlib.Order.Sigma

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Fin

/-!
# Gordon's Lemma, Iterated Ordinal-Sum Decompositions, and Comparability Components

Canonical decomposition theory for partially ordered sets, building on
`PaperLib.Order.PartialOrder.SeriesParallel.Basic`: Gordon's Lemma
(`PaperLib.Order.IsUniqueLowerSetCard`, `PaperLib.Order.forall_le_of_unique_lowerSet_card`,
`PaperLib.Order.isOrdinalSumDecomposable_iff_exists_unique_lowerSet_card`), unique-cardinality
lower-set chains and indecomposable consecutive intervals, existence and uniqueness of iterated
ordinal-sum decompositions (`PaperLib.Order.IsOrdinalCut`,
`PaperLib.Order.ordinalSumDecompOrderIso`, `PaperLib.Order.ordinalSumDecomp_unique`), and
comparability-connected components (`PaperLib.Order.CompConnected`,
`PaperLib.Order.CompComponent`, `PaperLib.Order.compComponentOrderIso`,
`PaperLib.Order.sumDecomp_unique`).

## Main definitions

- `PaperLib.Order.IsUniqueLowerSetCard`: unique-cardinality lower sets in a partial order.
- `PaperLib.Order.orderIsoSumLexOfUniqueLowerSetCard`: ordinal-sum decomposition induced by a
  unique-cardinality lower set.
- `PaperLib.Order.IsOrdinalCut`, `PaperLib.Order.IsOrdinalCut.orderIsoImage`: ordinal cuts and
  transport along order isomorphisms.
- `PaperLib.Order.uniqueLowerSetCards`, `PaperLib.Order.uniqueLowerSetChain`,
  `PaperLib.Order.OrdinalSumFactor`, `PaperLib.Order.chainHitFinset`,
  `PaperLib.Order.ordinalSumFactorIndex`, `PaperLib.Order.ordinalSumDecompOrderIso`: canonical
  iterated ordinal-sum decomposition of a finite partial order into indecomposable intervals.
- `PaperLib.Order.ComparableRel`, `PaperLib.Order.CompConnected`, `PaperLib.Order.compSetoid`,
  `PaperLib.Order.CompComponent`, `PaperLib.Order.compComponentMk`, `PaperLib.Order.CompFiber`,
  `PaperLib.Order.compComponentOrderIso`: comparability-connectedness equivalence relation and
  canonical disjoint-union decomposition.

## Main results

- `PaperLib.Order.forall_le_of_unique_lowerSet_card`,
  `PaperLib.Order.isOrdinalSumDecomposable_iff_exists_unique_lowerSet_natCard`,
  `PaperLib.Order.isOrdinalSumDecomposable_iff_exists_unique_lowerSet_card`,
  `PaperLib.Order.le_of_isUniqueLowerSetCard`, `PaperLib.Order.lt_of_isUniqueLowerSetCard`,
  `PaperLib.Order.isChain_isUniqueLowerSetCard`, `PaperLib.Order.sdiff_nonempty_of_lt`,
  `PaperLib.Order.not_isOrdinalSumDecomposable_sdiff_of_consecutive`,
  `PaperLib.Order.not_isOrdinalSumDecomposable_sdiff_of_no_unique_card_between`.
- `PaperLib.Order.natCard_ordinalSumFactor_add`, `PaperLib.Order.exists_ordinalSumDecomp_finite`,
  `PaperLib.Order.ordinalSumDecomp_length_eq`, `PaperLib.Order.ordinalSumDecomp_unique`.
- `PaperLib.Order.not_isSumDecomposable_iff_forall_compConnected`,
  `PaperLib.Order.isSumDecomposable_iff_exists_not_compConnected`,
  `PaperLib.Order.nonempty_compFiber`, `PaperLib.Order.not_isSumDecomposable_compFiber`,
  `PaperLib.Order.compComponent_unique`, `PaperLib.Order.sumDecomp_unique`.

## References

- R. H. Möhring, *Computationally Tractable Classes of Ordered Sets*, in: I. Rival (ed.),
  *Algorithms and Order*, NATO ASI Series C 255, Kluwer, 1989, pp. 105–193.
  DOI: `10.1007/978-94-009-2639-4_4`.
- M. Habib and R. Jégou, *$N$-free posets as generalizations of series-parallel posets*,
  Discrete Appl. Math. 12 (1985), 279–291. DOI: `10.1016/0166-218x(85)90030-7`.
- A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*,
  SIAM Monographs on Discrete Mathematics and Applications, 1999.
  DOI: `10.1137/1.9780898719796`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012.
-/

public section

universe u v w

open Set

namespace PaperLib.Order

private lemma lowerSet_natCard_eq {P : Type*} [PartialOrder P] (I : LowerSet P) :
    Nat.card I = (I : Set P).ncard := Nat.card_coe_set_eq (I : Set P)

private lemma lowerSet_natCard_lt_of_lt {P : Type*} [PartialOrder P] [Finite P]
    {A B : LowerSet P} (h : A < B) : Nat.card A < Nat.card B := by
  rw [lowerSet_natCard_eq, lowerSet_natCard_eq]
  exact Set.ncard_lt_ncard (LowerSet.coe_ssubset_coe.mpr h) (Set.toFinite _)

/-! ### 1. Gordon's Lemma and Unique-Cardinality Lower-Set Chain -/

section GordonLemma

/-- A lower set `I : LowerSet P` has *unique cardinality* if it is the sole lower set in `P` of
cardinality `Nat.card I`. -/
@[expose] def IsUniqueLowerSetCard {P : Type*} [PartialOrder P] (I : LowerSet P) : Prop :=
  ∀ J : LowerSet P, Nat.card J = Nat.card I → J = I

theorem isUniqueLowerSetCard_def {P : Type*} [PartialOrder P] (I : LowerSet P) :
    IsUniqueLowerSetCard I = ∀ J : LowerSet P, Nat.card J = Nat.card I → J = I := rfl

theorem isUniqueLowerSetCard_iff {P : Type*} [PartialOrder P] {I : LowerSet P} :
    IsUniqueLowerSetCard I ↔ ∀ J : LowerSet P, Nat.card J = Nat.card I → J = I := Iff.rfl

/-- `⊥ : LowerSet P` is unique of cardinality `0` in any finite partial order. -/
theorem isUniqueLowerSetCard_bot (P : Type*) [PartialOrder P] [Finite P] :
    IsUniqueLowerSetCard (⊥ : LowerSet P) := fun J hJ ↦ by
  rw [lowerSet_natCard_eq, lowerSet_natCard_eq, LowerSet.coe_bot, Set.ncard_empty] at hJ
  exact LowerSet.coe_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite (J : Set P))).mp hJ)

/-- `⊤ : LowerSet P` is unique of cardinality `Nat.card P` in any finite partial order. -/
theorem isUniqueLowerSetCard_top (P : Type*) [PartialOrder P] [Finite P] :
    IsUniqueLowerSetCard (⊤ : LowerSet P) := fun J hJ ↦ by
  rw [lowerSet_natCard_eq, lowerSet_natCard_eq, LowerSet.coe_top, Set.ncard_univ] at hJ
  exact LowerSet.coe_eq_univ.mp (Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ, hJ]) Set.finite_univ)

/-- **Gordon's Lemma (cut direction)**: if a lower set `I` in a finite partial order is the unique
lower set of its cardinality, then every element of `I` lies below every element of `Iᶜ`. -/
theorem forall_le_of_unique_lowerSet_card {P : Type*} [PartialOrder P] [Finite P]
    {I : LowerSet P} (huniq : IsUniqueLowerSetCard I) : ∀ a ∈ I, ∀ b ∉ I, a ≤ b := by
  intro a ha b hb; by_contra hnab
  obtain ⟨m, ham, hmMax⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ (I : Set P)) a ha
  obtain ⟨n, hnb, hnMin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ (I : Set P)ᶜ) b hb
  have hmn : ¬ (m ≤ n) := fun h ↦ hnab (ham.trans (h.trans hnb))
  let S : Set P := insert n ((I : Set P) \ {m})
  have hS : IsLowerSet S := fun y x hxy hy ↦ by
    rcases hy with hyn | ⟨hyI, hym⟩
    · subst y; by_cases hxI : x ∈ (I : Set P)
      · exact Or.inr ⟨hxI, fun hxm ↦ hmn (hxm ▸ hxy)⟩
      · exact Or.inl (le_antisymm hxy (hnMin.2 hxI hxy))
    · refine Or.inr ⟨I.lower hxy hyI, fun hxm ↦ hym ?_⟩
      exact le_antisymm (hmMax.2 hyI (hxm ▸ hxy)) (hxm ▸ hxy)
  let J : LowerSet P := ⟨S, hS⟩
  let e : ↥(I : Set P) ≃ ↥(J : Set P) :=
    { toFun := fun ⟨x, hx⟩ ↦ by
        classical exact if hxm : x = m then ⟨n, Or.inl rfl⟩ else ⟨x, Or.inr ⟨hx, hxm⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ by
        classical exact if hyn : y = n then ⟨m, hmMax.prop⟩ else ⟨y, (hy.resolve_left hyn).1⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        classical dsimp only; by_cases hxm : x = m <;> [simp [hxm];
          (have hxn : x ≠ n := fun h ↦ hnMin.prop (h ▸ hx); simp [hxm, hxn])]
      right_inv := fun ⟨y, hy⟩ ↦ by
        classical dsimp only; by_cases hyn : y = n <;> [simp [hyn];
          (have hym : y ≠ m := (hy.resolve_left hyn).2; simp [hyn, hym])] }
  exact hnMin.prop (huniq J (Nat.card_congr e).symm ▸ (Or.inl rfl : n ∈ (J : Set P)))

/-- Given a unique-cardinality lower set `I` in a finite partial order `P`, `P` is
order-isomorphic to `↥I ⊕ₗ ↥Iᶜ`. -/
@[expose] noncomputable def orderIsoSumLexOfUniqueLowerSetCard {P : Type*} [PartialOrder P]
    [Finite P] (I : LowerSet P) (huniq : IsUniqueLowerSetCard I) :
    P ≃o I ⊕ₗ ((I : Set P)ᶜ : Set P) :=
  orderIsoSumLexOfCut (I : Set P) (forall_le_of_unique_lowerSet_card huniq)

theorem orderIsoSumLexOfUniqueLowerSetCard_def {P : Type*} [PartialOrder P] [Finite P]
    (I : LowerSet P) (huniq : IsUniqueLowerSetCard I) :
    orderIsoSumLexOfUniqueLowerSetCard I huniq =
      orderIsoSumLexOfCut (I : Set P) (forall_le_of_unique_lowerSet_card huniq) := rfl

@[simp, grind =] lemma orderIsoSumLexOfUniqueLowerSetCard_apply_mem {P : Type*} [PartialOrder P]
    [Finite P] {I : LowerSet P} (huniq : IsUniqueLowerSetCard I) {x : P} (hx : x ∈ I) :
    orderIsoSumLexOfUniqueLowerSetCard I huniq x = toLex (Sum.inl ⟨x, hx⟩) :=
  orderIsoSumLexOfCut_apply_mem _ hx

@[simp, grind =] lemma orderIsoSumLexOfUniqueLowerSetCard_apply_notMem {P : Type*} [PartialOrder P]
    [Finite P] {I : LowerSet P} (huniq : IsUniqueLowerSetCard I) {x : P} (hx : x ∉ I) :
    orderIsoSumLexOfUniqueLowerSetCard I huniq x = toLex (Sum.inr ⟨x, hx⟩) :=
  orderIsoSumLexOfCut_apply_notMem _ hx

/-- **Gordon's Lemma (`Nat.card` form)**: a finite partial order `P` is ordinal-sum decomposable
iff there exists `0 < k < Nat.card P` admitting a unique lower set of cardinality `k`. -/
theorem isOrdinalSumDecomposable_iff_exists_unique_lowerSet_natCard
    {P : Type*} [PartialOrder P] [Finite P] :
    IsOrdinalSumDecomposable P ↔
      ∃ k : ℕ, 0 < k ∧ k < Nat.card P ∧ ∃! I : LowerSet P, Nat.card I = k := by
  rw [isOrdinalSumDecomposable_iff]; constructor
  · rintro ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hcut⟩
    let I : LowerSet P := ⟨s, isLowerSet_of_forall_le_compl hcut⟩
    refine ⟨Nat.card I, Nat.card_pos_iff.mpr ⟨⟨a, ha⟩, inferInstance⟩, ?_, I, rfl, fun J hJ ↦ ?_⟩
    · rw [lowerSet_natCard_eq, ← Set.ncard_univ P]
      exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun htop ↦
        hb (show b ∈ (I : Set P) by rw [htop]; exact Set.mem_univ b)) Set.finite_univ
    · have hJI : J ≤ I := fun x hxJ ↦ by_contra fun hxI ↦ (lowerSet_natCard_lt_of_lt
        (LowerSet.coe_ssubset_coe.mp ⟨fun y hy ↦ J.lower (hcut y hy x hxI) hxJ,
          fun hsub ↦ hxI (hsub hxJ)⟩)).ne hJ.symm
      by_contra hne; exact (lowerSet_natCard_lt_of_lt (lt_of_le_of_ne hJI hne)).ne hJ
  · rintro ⟨k, hkpos, hklt, I, hIk, huniq⟩
    have hnec : (I : Set P)ᶜ.Nonempty := by_contra fun hce ↦ by
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hce
      exact hklt.ne (hIk ▸ by rw [lowerSet_natCard_eq, hce, Set.ncard_univ])
    exact ⟨(I : Set P), Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp (hIk ▸ hkpos)).1, hnec,
      forall_le_of_unique_lowerSet_card (fun J hJ ↦ huniq J (hJ.trans hIk))⟩

/-- **Gordon's Lemma (`Fintype.card` form)**: a finite partial order `P` is ordinal-sum
decomposable iff there exists `0 < k < Fintype.card P` admitting a unique lower set of cardinality
`k`. -/
theorem isOrdinalSumDecomposable_iff_exists_unique_lowerSet_card
    {P : Type*} [PartialOrder P] [Fintype P] :
    IsOrdinalSumDecomposable P ↔
      ∃ k : ℕ, 0 < k ∧ k < Fintype.card P ∧ ∃! I : LowerSet P, Nat.card I = k := by
  simpa only [Nat.card_eq_fintype_card] using
    (isOrdinalSumDecomposable_iff_exists_unique_lowerSet_natCard (P := P))

/-- If `I₁` is unique of its cardinality and `Nat.card I₁ ≤ Nat.card I₂`, then `I₁ ≤ I₂`. -/
theorem le_of_isUniqueLowerSetCard {P : Type*} [PartialOrder P] [Finite P]
    {I₁ I₂ : LowerSet P} (h₁ : IsUniqueLowerSetCard I₁) (hcard : Nat.card I₁ ≤ Nat.card I₂) :
    I₁ ≤ I₂ := by
  by_contra hnot; obtain ⟨a, ha₁, ha₂⟩ := Set.not_subset.mp hnot
  exact ((lowerSet_natCard_lt_of_lt (LowerSet.coe_ssubset_coe.mp ⟨fun b hb₂ ↦ by_contra fun hb₁ ↦
    ha₂ (I₂.lower (forall_le_of_unique_lowerSet_card h₁ a ha₁ b hb₁) hb₂),
    fun hsub ↦ ha₂ (hsub ha₁)⟩)).not_ge hcard).elim

/-- If `I₂` is unique of its cardinality and `Nat.card I₁ ≤ Nat.card I₂`, then `I₁ ≤ I₂`. -/
theorem le_of_isUniqueLowerSetCard_right {P : Type*} [PartialOrder P] [Finite P]
    {I₁ I₂ : LowerSet P} (h₂ : IsUniqueLowerSetCard I₂) (hcard : Nat.card I₁ ≤ Nat.card I₂) :
    I₁ ≤ I₂ := by
  by_contra hnot; obtain ⟨a, ha₁, ha₂⟩ := Set.not_subset.mp hnot
  exact ((lowerSet_natCard_lt_of_lt (LowerSet.coe_ssubset_coe.mp ⟨fun b hb₂ ↦
    I₁.lower (forall_le_of_unique_lowerSet_card h₂ b hb₂ a ha₂) ha₁,
    fun hsub ↦ ha₂ (hsub ha₁)⟩)).not_ge hcard).elim

/-- If `I₁` is unique of its cardinality and `Nat.card I₁ < Nat.card I₂`, then `I₁ < I₂`. -/
theorem lt_of_isUniqueLowerSetCard {P : Type*} [PartialOrder P] [Finite P]
    {I₁ I₂ : LowerSet P} (h₁ : IsUniqueLowerSetCard I₁) (hcard : Nat.card I₁ < Nat.card I₂) :
    I₁ < I₂ :=
  lt_of_le_of_ne (le_of_isUniqueLowerSetCard h₁ hcard.le)
    fun heq ↦ hcard.ne (congrArg (fun I : LowerSet P ↦ Nat.card I) heq)

/-- Unique-cardinality lower sets in a finite partial order form a chain under inclusion. -/
theorem isChain_isUniqueLowerSetCard (P : Type*) [PartialOrder P] [Finite P] :
    IsChain (· ≤ ·) {I : LowerSet P | IsUniqueLowerSetCard I} := fun _ h₁ _ h₂ _ ↦
  (le_total (Nat.card _) (Nat.card _)).elim
    (fun hle ↦ Or.inl (le_of_isUniqueLowerSetCard h₁ hle))
    fun hle ↦ Or.inr (le_of_isUniqueLowerSetCard h₂ hle)

/-- Whenever `I₁ < I₂` as lower sets, `(I₂ : Set P) \ (I₁ : Set P)` is nonempty. -/
theorem sdiff_nonempty_of_lt {P : Type*} [PartialOrder P] {I₁ I₂ : LowerSet P}
    (hlt : I₁ < I₂) : ((I₂ : Set P) \ (I₁ : Set P)).Nonempty :=
  Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hlt)

/-- Consecutive unique-cardinality lower sets enclose an ordinal-sum indecomposable interval. -/
theorem not_isOrdinalSumDecomposable_sdiff_of_consecutive
    {P : Type*} [PartialOrder P] [Finite P] {I₁ I₂ : LowerSet P}
    (h₁ : IsUniqueLowerSetCard I₁) (h₂ : IsUniqueLowerSetCard I₂) (hlt : I₁ < I₂)
    (hconsec : ∀ J : LowerSet P, I₁ < J → J < I₂ → ¬ IsUniqueLowerSetCard J) :
    ¬ IsOrdinalSumDecomposable ((I₂ : Set P) \ (I₁ : Set P) : Set P) := by
  rw [isOrdinalSumDecomposable_iff]; rintro ⟨C, ⟨a, haC⟩, ⟨b, hbC⟩, hcut⟩
  let S : Set P := (I₂ : Set P) \ (I₁ : Set P)
  let K : LowerSet P := ⟨(I₁ : Set P) ∪ Subtype.val '' C, fun y x hxy hy ↦ by
    rcases hy with hy₁ | ⟨⟨z, hzS⟩, hzC, rfl⟩
    · exact Or.inl (I₁.lower hxy hy₁)
    · exact (Classical.em (x ∈ (I₁ : Set P))).elim Or.inl fun hx₁ ↦
        Or.inr ⟨⟨x, I₂.lower hxy hzS.1, hx₁⟩, isLowerSet_of_forall_le_compl hcut hxy hzC, rfl⟩⟩
  have hI₁ltK : I₁ < K := LowerSet.coe_ssubset_coe.mp
    ⟨Set.subset_union_left, fun hsub ↦ a.property.2 (hsub (Or.inr ⟨a, haC, rfl⟩))⟩
  have hKltI₂ : K < I₂ := LowerSet.coe_ssubset_coe.mp
    ⟨Set.union_subset hlt.le fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.property.1, fun hsub ↦
      (hsub b.property.1).elim b.property.2 fun ⟨z, hzC, hzb⟩ ↦ hbC (Subtype.ext hzb ▸ hzC)⟩
  refine hconsec K hI₁ltK hKltI₂ fun J hJcard ↦ LowerSet.ext_iff.mpr ?_
  have hI₁J := le_of_isUniqueLowerSetCard h₁ (hJcard ▸ (lowerSet_natCard_lt_of_lt hI₁ltK).le)
  have hJI₂ := le_of_isUniqueLowerSetCard_right h₂ (hJcard ▸ (lowerSet_natCard_lt_of_lt hKltI₂).le)
  refine Set.Subset.antisymm (fun x hxJ ↦ by_contra fun hxK ↦ ?_)
    (fun y hyK ↦ by_contra fun hyJ ↦ ?_)
  · have hxnC : (⟨x, hJI₂ hxJ, fun h ↦ hxK (Or.inl h)⟩ : ↥S) ∉ C := fun h ↦ hxK (Or.inr ⟨_, h, rfl⟩)
    exact (lowerSet_natCard_lt_of_lt (LowerSet.coe_ssubset_coe.mp ⟨by
      rintro y (hy₁ | ⟨⟨z, hzS⟩, hzC, rfl⟩)
      · exact hI₁J hy₁
      · exact J.lower (hcut ⟨z, hzS⟩ hzC ⟨x, hJI₂ hxJ, fun h ↦ hxK (Or.inl h)⟩ hxnC) hxJ,
      fun hsub ↦ hxK (hsub hxJ)⟩)).ne hJcard.symm
  · obtain ⟨⟨y, hyS⟩, hyC', rfl⟩ : ∃ z ∈ C, z.val = y :=
      hyK.elim (fun hy₁ ↦ (hyJ (hI₁J hy₁)).elim) id
    exact (lowerSet_natCard_lt_of_lt (LowerSet.coe_ssubset_coe.mp ⟨fun x hxJ ↦
      (Classical.em (x ∈ (I₁ : Set P))).elim Or.inl fun hx₁ ↦ Or.inr ⟨⟨x, hJI₂ hxJ, hx₁⟩,
        by_contra fun hxnC ↦ hyJ (J.lower (hcut ⟨y, hyS⟩ hyC' ⟨x, hJI₂ hxJ, hx₁⟩ hxnC) hxJ), rfl⟩,
      fun hsub ↦ hyJ (hsub (Or.inr ⟨⟨y, hyS⟩, hyC', rfl⟩))⟩)).ne hJcard

/-- Cardinality-gap form of consecutive interval indecomposability. -/
theorem not_isOrdinalSumDecomposable_sdiff_of_no_unique_card_between
    {P : Type*} [PartialOrder P] [Finite P] {I₁ I₂ : LowerSet P}
    (h₁ : IsUniqueLowerSetCard I₁) (h₂ : IsUniqueLowerSetCard I₂)
    (hlt : Nat.card I₁ < Nat.card I₂)
    (hno : ∀ k : ℕ, Nat.card I₁ < k → k < Nat.card I₂ → ¬ ∃! J : LowerSet P, Nat.card J = k) :
    ¬ IsOrdinalSumDecomposable ((I₂ : Set P) \ (I₁ : Set P) : Set P) :=
  not_isOrdinalSumDecomposable_sdiff_of_consecutive h₁ h₂ (lt_of_isUniqueLowerSetCard h₁ hlt)
    fun J h₁J hJ₂ hJ ↦ hno (Nat.card J) (lowerSet_natCard_lt_of_lt h₁J)
      (lowerSet_natCard_lt_of_lt hJ₂) ⟨J, rfl, fun J' hJ' ↦ hJ J' hJ'⟩

end GordonLemma

/-! ### 2. Iterated Ordinal-Sum Decompositions and Uniqueness -/

section IteratedOrdinalSum

/-- An *ordinal cut* of `P` is a subset `s : Set P` such that `∀ a ∈ s, ∀ b ∉ s, a ≤ b`. -/
@[expose] def IsOrdinalCut {P : Type*} [LE P] (s : Set P) : Prop :=
  ∀ a ∈ s, ∀ b ∉ s, a ≤ b

theorem isOrdinalCut_def {P : Type*} [LE P] (s : Set P) :
    IsOrdinalCut s = ∀ a ∈ s, ∀ b ∉ s, a ≤ b := rfl

theorem isOrdinalCut_iff {P : Type*} [LE P] {s : Set P} :
    IsOrdinalCut s ↔ ∀ a ∈ s, ∀ b ∉ s, a ≤ b := Iff.rfl

@[simp] theorem isOrdinalCut_empty (P : Type*) [LE P] :
    IsOrdinalCut (∅ : Set P) := fun _ ha ↦ ha.elim

@[simp] theorem isOrdinalCut_univ (P : Type*) [LE P] :
    IsOrdinalCut (Set.univ : Set P) := fun _ _ _ hb ↦ (hb (Set.mem_univ _)).elim

/-- Every ordinal cut of a partial order is a lower set. -/
theorem IsOrdinalCut.isLowerSet {P : Type*} [PartialOrder P] {s : Set P} (hs : IsOrdinalCut s) :
    IsLowerSet s := isLowerSet_of_forall_le_compl hs

/-- Any two ordinal cuts of a partial order are comparable under inclusion. -/
theorem IsOrdinalCut.subset_or_subset {P : Type*} [PartialOrder P] {s₁ s₂ : Set P}
    (hs₁ : IsOrdinalCut s₁) (hs₂ : IsOrdinalCut s₂) : s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ := by
  by_cases h : s₁ ⊆ s₂
  · exact Or.inl h
  · obtain ⟨a, ha₁, ha₂⟩ := Set.not_subset.mp h
    exact Or.inr fun b hb₂ ↦ by_contra fun hb₁ ↦ ha₂
      ((le_antisymm (hs₁ a ha₁ b hb₁) (hs₂ b hb₂ a ha₂)) ▸ hb₂)

/-- Transport of ordinal cuts along an order isomorphism `e : P ≃o Q`. -/
@[expose] def IsOrdinalCut.orderIsoImage {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    {s : Set P // IsOrdinalCut s} ≃o {t : Set Q // IsOrdinalCut t} where
  toFun s := ⟨e '' s.val, fun y ⟨x, hx, hxy⟩ y' hy' ↦ by
    have hnot : e.symm y' ∉ s.val := fun hmem ↦ hy' ⟨e.symm y', hmem, e.apply_symm_apply y'⟩
    rw [← hxy, ← e.symm_apply_apply x, ← e.symm.map_rel_iff]
    simpa only [OrderIso.symm_apply_apply] using s.property x hx (e.symm y') hnot⟩
  invFun t := ⟨e.symm '' t.val, fun x ⟨y, hy, hyx⟩ x' hx' ↦ by
    have hnot : e x' ∉ t.val := fun hmem ↦ hx' ⟨e x', hmem, e.symm_apply_apply x'⟩
    rw [← hyx, ← e.map_rel_iff, e.apply_symm_apply]; exact t.property y hy (e x') hnot⟩
  left_inv s := Subtype.ext (e.toEquiv.symm_image_image s.val)
  right_inv t := Subtype.ext (e.toEquiv.image_symm_image t.val)
  map_rel_iff' := Set.image_subset_image_iff e.injective

section FiniteExistence

/-- Finset of all cardinalities `k ≤ Nat.card P` admitting a unique lower set of size `k`. -/
@[expose] noncomputable def uniqueLowerSetCards (P : Type*) [PartialOrder P] [Finite P] :
    Finset ℕ := by
  classical
  exact (Finset.range (@Fintype.card P (Fintype.ofFinite P) + 1)).filter fun k ↦
    ∃! I : LowerSet P, Nat.card I = k

theorem mem_uniqueLowerSetCards {P : Type*} [PartialOrder P] [Finite P] {k : ℕ} :
    k ∈ uniqueLowerSetCards P ↔ k ≤ Nat.card P ∧ ∃! I : LowerSet P, Nat.card I = k := by
  classical
  simp only [uniqueLowerSetCards, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    @Nat.card_eq_fintype_card P (Fintype.ofFinite P)]

@[simp] theorem zero_mem_uniqueLowerSetCards (P : Type*) [PartialOrder P] [Finite P] :
    0 ∈ uniqueLowerSetCards P := mem_uniqueLowerSetCards.mpr ⟨Nat.zero_le _, ⊥,
  by dsimp only; rw [lowerSet_natCard_eq, LowerSet.coe_bot, Set.ncard_empty],
  fun J hJ ↦ isUniqueLowerSetCard_bot P J <| by
    dsimp only at hJ; rw [hJ, lowerSet_natCard_eq, LowerSet.coe_bot, Set.ncard_empty]⟩

@[simp] theorem card_mem_uniqueLowerSetCards (P : Type*) [PartialOrder P] [Finite P] :
    Nat.card P ∈ uniqueLowerSetCards P := mem_uniqueLowerSetCards.mpr ⟨le_rfl, ⊤,
  by dsimp only; rw [lowerSet_natCard_eq, LowerSet.coe_top, Set.ncard_univ],
  fun J hJ ↦ isUniqueLowerSetCard_top P J <| by
    dsimp only at hJ; rw [hJ, lowerSet_natCard_eq, LowerSet.coe_top, Set.ncard_univ]⟩

/-- The finset of unique lower-set cardinalities is nonempty (it always contains `0`). -/
theorem uniqueLowerSetCards_card_pos (P : Type*) [PartialOrder P] [Finite P] :
    0 < (uniqueLowerSetCards P).card := Finset.card_pos.mpr ⟨0, zero_mem_uniqueLowerSetCards P⟩

/-- Rewrites `(uniqueLowerSetCards P).card` in the successor form `(card - 1) + 1`. -/
theorem uniqueLowerSetCards_card_eq (P : Type*) [PartialOrder P] [Finite P] :
    (uniqueLowerSetCards P).card = (uniqueLowerSetCards P).card - 1 + 1 :=
  (Nat.sub_add_cancel (uniqueLowerSetCards_card_pos P)).symm

/-- Canonical strictly increasing chain of all unique-cardinality lower sets in `P`. -/
@[expose] noncomputable def uniqueLowerSetChain (P : Type*) [PartialOrder P] [Finite P] :
    Fin ((uniqueLowerSetCards P).card - 1 + 1) → LowerSet P := fun i ↦
  have hk := (uniqueLowerSetCards P).orderEmbOfFin_mem (uniqueLowerSetCards_card_eq P) i
  Classical.choose (mem_uniqueLowerSetCards.mp hk).2.exists

/-- The `i`-th lower set in `uniqueLowerSetChain P` has cardinality equal to the `i`-th entry of
`uniqueLowerSetCards P`. -/
theorem uniqueLowerSetChain_natCard {P : Type*} [PartialOrder P] [Finite P]
    (i : Fin ((uniqueLowerSetCards P).card - 1 + 1)) :
    Nat.card (uniqueLowerSetChain P i) =
      (uniqueLowerSetCards P).orderEmbOfFin (uniqueLowerSetCards_card_eq P) i :=
  Classical.choose_spec (mem_uniqueLowerSetCards.mp
    ((uniqueLowerSetCards P).orderEmbOfFin_mem (uniqueLowerSetCards_card_eq P) i)).2.exists

/-- Every entry of `uniqueLowerSetChain P` is the unique lower set of its cardinality. -/
theorem uniqueLowerSetChain_isUniqueLowerSetCard {P : Type*} [PartialOrder P] [Finite P]
    (i : Fin ((uniqueLowerSetCards P).card - 1 + 1)) :
    IsUniqueLowerSetCard (uniqueLowerSetChain P i) := fun J hJ ↦ by
  obtain ⟨_, _, huniq⟩ := (mem_uniqueLowerSetCards.mp
    ((uniqueLowerSetCards P).orderEmbOfFin_mem (uniqueLowerSetCards_card_eq P) i)).2
  exact (huniq J (hJ.trans (uniqueLowerSetChain_natCard i))).trans
    (huniq _ (uniqueLowerSetChain_natCard i)).symm

/-- `uniqueLowerSetChain P` is strictly monotone under inclusion. -/
theorem uniqueLowerSetChain_strictMono (P : Type*) [PartialOrder P] [Finite P] :
    StrictMono (uniqueLowerSetChain P) := fun i j hij ↦
  lt_of_isUniqueLowerSetCard (uniqueLowerSetChain_isUniqueLowerSetCard i) <| by
    rw [uniqueLowerSetChain_natCard, uniqueLowerSetChain_natCard]
    exact ((uniqueLowerSetCards P).orderEmbOfFin (uniqueLowerSetCards_card_eq P)).strictMono hij

@[simp] theorem uniqueLowerSetChain_zero (P : Type*) [PartialOrder P] [Finite P] :
    uniqueLowerSetChain P 0 = ⊥ := isUniqueLowerSetCard_bot P _ <| by
  rw [uniqueLowerSetChain_natCard, lowerSet_natCard_eq, LowerSet.coe_bot, Set.ncard_empty]
  change (uniqueLowerSetCards P).orderEmbOfFin _ ⟨0, Nat.succ_pos _⟩ = 0
  rw [Finset.orderEmbOfFin_zero]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 (zero_mem_uniqueLowerSetCards P))

@[simp] theorem uniqueLowerSetChain_last (P : Type*) [PartialOrder P] [Finite P] :
    uniqueLowerSetChain P (Fin.last ((uniqueLowerSetCards P).card - 1)) = ⊤ :=
  isUniqueLowerSetCard_top P _ <| by
    rw [uniqueLowerSetChain_natCard, lowerSet_natCard_eq, LowerSet.coe_top, Set.ncard_univ]
    change (uniqueLowerSetCards P).orderEmbOfFin _ ⟨_, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩
      = Nat.card P
    rw [Finset.orderEmbOfFin_last (uniqueLowerSetCards_card_eq P) (Nat.succ_pos _)]
    exact le_antisymm (mem_uniqueLowerSetCards.mp (Finset.max'_mem _ _)).1
      (Finset.le_max' _ _ (card_mem_uniqueLowerSetCards P))

/-- No cardinality strictly between consecutive entries of `uniqueLowerSetChain P` is uniquely
realized by a lower set. -/
theorem no_unique_card_between_uniqueLowerSetChain_succ {P : Type*} [PartialOrder P] [Finite P]
    (j : Fin ((uniqueLowerSetCards P).card - 1)) (k : ℕ)
    (hlt₁ : Nat.card (uniqueLowerSetChain P j.castSucc) < k)
    (hlt₂ : k < Nat.card (uniqueLowerSetChain P j.succ)) :
    ¬ ∃! J : LowerSet P, Nat.card J = k := by
  intro hkuniq; rw [uniqueLowerSetChain_natCard] at hlt₁ hlt₂
  have hkmem : k ∈ (uniqueLowerSetCards P : Set ℕ) := mem_uniqueLowerSetCards.mpr ⟨hlt₂.le.trans
    (mem_uniqueLowerSetCards.mp ((uniqueLowerSetCards P).orderEmbOfFin_mem _ j.succ)).1, hkuniq⟩
  rw [← Finset.range_orderEmbOfFin (uniqueLowerSetCards P) (uniqueLowerSetCards_card_eq P)] at hkmem
  obtain ⟨r, hr⟩ := hkmem
  have hmono := ((uniqueLowerSetCards P).orderEmbOfFin (uniqueLowerSetCards_card_eq P)).strictMono
  have h1 := Fin.lt_def.mp (hmono.lt_iff_lt.mp (hr ▸ hlt₁))
  have h2 := Fin.lt_def.mp (hmono.lt_iff_lt.mp (hr ▸ hlt₂))
  rw [Fin.val_castSucc] at h1; rw [Fin.val_succ] at h2; omega

/-- The `j`-th ordinal-sum indecomposable interval factor of a finite partial order `P`. -/
abbrev OrdinalSumFactor (P : Type u) [PartialOrder P] [Finite P]
    (j : Fin ((uniqueLowerSetCards P).card - 1)) : Type u :=
  ↥((uniqueLowerSetChain P j.succ : Set P) \ (uniqueLowerSetChain P j.castSucc : Set P))

/-- Every `PaperLib.Order.OrdinalSumFactor P j` is nonempty. -/
theorem nonempty_ordinalSumFactor {P : Type u} [PartialOrder P] [Finite P]
    (j : Fin ((uniqueLowerSetCards P).card - 1)) : Nonempty (OrdinalSumFactor P j) :=
  let ⟨x, hx⟩ := sdiff_nonempty_of_lt (uniqueLowerSetChain_strictMono P j.castSucc_lt_succ)
  ⟨⟨x, hx⟩⟩

/-- Every `PaperLib.Order.OrdinalSumFactor P j` is ordinal-sum indecomposable. -/
theorem not_isOrdinalSumDecomposable_ordinalSumFactor {P : Type u} [PartialOrder P] [Finite P]
    (j : Fin ((uniqueLowerSetCards P).card - 1)) :
    ¬ IsOrdinalSumDecomposable (OrdinalSumFactor P j) :=
  not_isOrdinalSumDecomposable_sdiff_of_no_unique_card_between
    (uniqueLowerSetChain_isUniqueLowerSetCard j.castSucc)
    (uniqueLowerSetChain_isUniqueLowerSetCard j.succ)
    (lowerSet_natCard_lt_of_lt (uniqueLowerSetChain_strictMono P j.castSucc_lt_succ))
    (no_unique_card_between_uniqueLowerSetChain_succ j)

/-- The cardinality of `PaperLib.Order.OrdinalSumFactor P j` plus the cardinality of the `j`-th
unique lower set equals the cardinality of the `(j + 1)`-th unique lower set. -/
theorem natCard_ordinalSumFactor_add {P : Type u} [PartialOrder P] [Finite P]
    (j : Fin ((uniqueLowerSetCards P).card - 1)) :
    Nat.card (OrdinalSumFactor P j) + Nat.card (uniqueLowerSetChain P j.castSucc) =
      Nat.card (uniqueLowerSetChain P j.succ) := by
  simp only [OrdinalSumFactor, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_add_ncard_of_subset
    (uniqueLowerSetChain_strictMono P j.castSucc_lt_succ).le (Set.toFinite _)

/-- Finset of chain indices `i` whose lower set contains `x`. -/
@[expose] noncomputable def chainHitFinset {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    Finset (Fin ((uniqueLowerSetCards P).card - 1 + 1)) := by
  classical exact Finset.univ.filter fun i ↦ x ∈ uniqueLowerSetChain P i

/-- An index `i` lies in `PaperLib.Order.chainHitFinset x` iff `x` belongs to
`PaperLib.Order.uniqueLowerSetChain P i`. -/
@[simp] theorem mem_chainHitFinset {P : Type*} [PartialOrder P] [Finite P] (x : P)
    {i : Fin ((uniqueLowerSetCards P).card - 1 + 1)} :
    i ∈ chainHitFinset x ↔ x ∈ uniqueLowerSetChain P i := by classical simp [chainHitFinset]

/-- The top chain index always lies in `chainHitFinset x`. -/
theorem last_mem_chainHitFinset {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    Fin.last ((uniqueLowerSetCards P).card - 1) ∈ chainHitFinset x :=
  (mem_chainHitFinset x).mpr (by rw [uniqueLowerSetChain_last]; trivial)

private theorem chainHitFinset_min'_pos {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    0 < ((chainHitFinset x).min' ⟨_, last_mem_chainHitFinset x⟩).val :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have hrx := (mem_chainHitFinset x).mp (Finset.min'_mem _ ⟨_, last_mem_chainHitFinset x⟩)
    have hr0 : (chainHitFinset x).min' ⟨_, last_mem_chainHitFinset x⟩ = 0 := Fin.ext h0
    rw [hr0, uniqueLowerSetChain_zero] at hrx; exact hrx

/-- Index `j` of the canonical interval factor containing `x : P`. -/
@[expose] noncomputable def ordinalSumFactorIndex {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    Fin ((uniqueLowerSetCards P).card - 1) :=
  let r := (chainHitFinset x).min' ⟨_, last_mem_chainHitFinset x⟩
  ⟨r.val - 1, by have := chainHitFinset_min'_pos x; have := r.isLt; omega⟩

/-- Every element `x : P` belongs to the canonical interval factor indexed by
`ordinalSumFactorIndex x`. -/
theorem ordinalSumFactorIndex_mem {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    x ∈ (uniqueLowerSetChain P (ordinalSumFactorIndex x).succ : Set P) \
      (uniqueLowerSetChain P (ordinalSumFactorIndex x).castSucc : Set P) := by
  let r := (chainHitFinset x).min' ⟨_, last_mem_chainHitFinset x⟩
  have hpos := chainHitFinset_min'_pos x
  have hrx := (mem_chainHitFinset x).mp (Finset.min'_mem _ ⟨_, last_mem_chainHitFinset x⟩)
  have hsucc : (ordinalSumFactorIndex x).succ = r := Fin.ext <| by
    dsimp [ordinalSumFactorIndex]; omega
  refine ⟨by change x ∈ uniqueLowerSetChain P _; rwa [hsucc], fun hcast ↦ ?_⟩
  have hlt : (ordinalSumFactorIndex x).castSucc < r :=
    Fin.lt_def.mpr (by dsimp [ordinalSumFactorIndex]; omega)
  exact absurd (Finset.min'_le _ _ ((mem_chainHitFinset x).mpr hcast)) (not_le_of_gt hlt)

private lemma sigma_toLex_mk_le_iff {ι : Type*} [LT ι] {F : ι → Type*} [∀ i, LE (F i)]
    {i j : ι} {a : F i} {b : F j} :
    (toLex (⟨i, a⟩ : Sigma F) : Σₗ k, F k) ≤ toLex ⟨j, b⟩ ↔
      i < j ∨ ∃ h : i = j, (h ▸ a) ≤ b :=
  ⟨fun h ↦ match h with
    | Sigma.Lex.left _ _ hlt => Or.inl hlt
    | Sigma.Lex.right _ _ hle => Or.inr ⟨rfl, hle⟩,
   fun h ↦ h.elim (fun hlt ↦ Sigma.Lex.left _ _ hlt)
     fun ⟨hij, hle⟩ ↦ by subst hij; exact Sigma.Lex.right _ _ hle⟩

/-- Canonical decomposition of any finite partial order `P` as an indexed ordinal sum of
nonempty ordinal-sum-indecomposable intervals. -/
@[expose] noncomputable def ordinalSumDecompOrderIso (P : Type u) [PartialOrder P] [Finite P] :
    P ≃o Σₗ j : Fin ((uniqueLowerSetCards P).card - 1), OrdinalSumFactor P j where
  toFun x := toLex ⟨ordinalSumFactorIndex x, ⟨x, ordinalSumFactorIndex_mem x⟩⟩
  invFun p := (ofLex p).2.val
  left_inv _ := rfl
  right_inv p := by
    induction p using Lex.rec with | h p =>
    obtain ⟨j, ⟨x, hx⟩⟩ := p
    have hij : ordinalSumFactorIndex x = j := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hx.2 ((uniqueLowerSetChain_strictMono P).monotone
        (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))) (ordinalSumFactorIndex_mem x).1))
      fun hlt ↦ (ordinalSumFactorIndex_mem x).2 ((uniqueLowerSetChain_strictMono P).monotone
        (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))) hx.1)
    apply toLex_inj.mpr; subst hij; rfl
  map_rel_iff' {x y} := by
    change (toLex ⟨ordinalSumFactorIndex x, ⟨x, ordinalSumFactorIndex_mem x⟩⟩ :
      Σₗ j, OrdinalSumFactor P j) ≤
        toLex ⟨ordinalSumFactorIndex y, ⟨y, ordinalSumFactorIndex_mem y⟩⟩ ↔ x ≤ y
    have hcast : ∀ {i₁ i₂ : Fin ((uniqueLowerSetCards P).card - 1)} (h : i₁ = i₂)
        (z : OrdinalSumFactor P i₁), (h ▸ z).val = z.val := by rintro _ _ rfl _; rfl
    have hcut_lt : ∀ {a b : P}, ordinalSumFactorIndex a < ordinalSumFactorIndex b → a ≤ b :=
      fun {a b} hlt ↦ forall_le_of_unique_lowerSet_card
        (uniqueLowerSetChain_isUniqueLowerSetCard (ordinalSumFactorIndex b).castSucc) a
        ((uniqueLowerSetChain_strictMono P).monotone
          (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
          (ordinalSumFactorIndex_mem a).1) b (ordinalSumFactorIndex_mem b).2
    rw [sigma_toLex_mk_le_iff]
    refine ⟨fun h ↦ h.elim hcut_lt fun ⟨h', hle⟩ ↦ le_of_eq_of_le
        (hcast h' ⟨x, ordinalSumFactorIndex_mem x⟩).symm (Subtype.coe_le_coe.mp hle), fun hxy ↦ ?_⟩
    rcases lt_trichotomy (ordinalSumFactorIndex x) (ordinalSumFactorIndex y) with hlt | hij | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨hij, show (hij ▸ (⟨x, ordinalSumFactorIndex_mem x⟩ :
        OrdinalSumFactor P _)).val ≤ y by rw [hcast]; exact hxy⟩
    · exact absurd (congrArg ordinalSumFactorIndex (le_antisymm hxy (hcut_lt hgt))) hgt.ne'

/-- Every finite partial order `P : Type u` admits a decomposition `P ≃o Σₗ i : Fin m, Q i` into
nonempty ordinal-sum-indecomposable factors `Q i : Type u`. -/
theorem exists_ordinalSumDecomp_finite (P : Type u) [PartialOrder P] [Finite P] :
    ∃ (m : ℕ) (Q : Fin m → Type u) (_ : ∀ i, PartialOrder (Q i)),
      (∀ i, Nonempty (Q i) ∧ ¬ IsOrdinalSumDecomposable (Q i)) ∧
        Nonempty (P ≃o Σₗ i : Fin m, Q i) :=
  ⟨(uniqueLowerSetCards P).card - 1, OrdinalSumFactor P, fun _ ↦ inferInstance,
    fun j ↦ ⟨nonempty_ordinalSumFactor j, not_isOrdinalSumDecomposable_ordinalSumFactor j⟩,
    ⟨ordinalSumDecompOrderIso P⟩⟩

end FiniteExistence

section OrdinalSumUniqueness

private def finPrefixCut {m : ℕ} (Q : Fin m → Type*) (k : Fin (m + 1)) :
    Set (Σₗ i : Fin m, Q i) := {p | (ofLex p).1.val < k.val}

private lemma finPrefixCut_isOrdinalCut {m : ℕ} (Q : Fin m → Type*) [∀ i, PartialOrder (Q i)]
    (k : Fin (m + 1)) : IsOrdinalCut (finPrefixCut Q k) := fun a ha b hb ↦
  Sigma.Lex.le_def.mpr (Or.inl (Fin.lt_def.mpr (Nat.lt_of_lt_of_le
    (show (ofLex a).1.val < k.val from ha)
    (Nat.le_of_not_lt (show ¬ (ofLex b).1.val < k.val from hb)))))

private theorem isOrdinalCut_sumLex_fin_iff {m : ℕ} (Q : Fin m → Type*)
    [∀ i, PartialOrder (Q i)] (hQ : ∀ i, Nonempty (Q i) ∧ ¬ IsOrdinalSumDecomposable (Q i))
    {s : Set (Σₗ i : Fin m, Q i)} :
    IsOrdinalCut s ↔ ∃ k : Fin (m + 1), s = finPrefixCut Q k := by
  refine ⟨fun hs ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ finPrefixCut_isOrdinalCut Q k⟩; classical
  have hfiber : ∀ i : Fin m, (∀ q : Q i, toLex ⟨i, q⟩ ∈ s) ∨ (∀ q : Q i, toLex ⟨i, q⟩ ∉ s) := by
    intro i; by_contra hnot; push Not at hnot; obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hnot
    refine (hQ i).2 (isOrdinalSumDecomposable_iff.mpr
      ⟨{q : Q i | toLex ⟨i, q⟩ ∈ s}, ⟨q₂, hq₂⟩, ⟨q₁, hq₁⟩, fun a ha b hb ↦ by
        rcases Sigma.Lex.le_def.mp (hs _ ha _ hb) with hlt | ⟨_, hle⟩
        · exact (lt_irrefl i hlt).elim
        · exact hle⟩)
  let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ∃ q : Q i, toLex ⟨i, q⟩ ∈ s
  have hA_down : ∀ {i j : Fin m}, i < j → j ∈ A → i ∈ A := fun hij hj ↦ by
    obtain ⟨qj, hqj⟩ := (Finset.mem_filter.mp hj).2; obtain ⟨qi⟩ := (hQ _).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, qi, by_contra fun hnot ↦
      (Sigma.Lex.le_def.mp (hs _ hqj _ hnot)).elim (fun hlt ↦ hij.asymm hlt)
        fun ⟨heq, _⟩ ↦ hij.ne heq.symm⟩
  refine ⟨⟨A.card, Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin m))⟩,
    Set.ext fun p ↦ ?_⟩
  induction p using Lex.rec with | h p =>
  obtain ⟨i, q⟩ := p
  have hi_mem : toLex ⟨i, q⟩ ∈ s ↔ i ∈ A :=
    ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, q, h⟩, fun h ↦ by
      obtain ⟨q', hq'⟩ := (Finset.mem_filter.mp h).2
      exact (hfiber i).elim (fun hall ↦ hall q) fun hnone ↦ (hnone q' hq').elim⟩
  refine hi_mem.trans ⟨fun hiA ↦ ?_, fun hik ↦ by_contra fun hiA ↦ ?_⟩
  · have hle := Finset.card_le_card (show Finset.Iic i ⊆ A from fun j hj ↦
      (eq_or_lt_of_le (Finset.mem_Iic.mp hj)).elim (fun h ↦ h ▸ hiA) fun hlt ↦ hA_down hlt hiA)
    rw [Fin.card_Iic] at hle; exact Nat.lt_of_succ_le hle
  · have hle := Finset.card_le_card (show A ⊆ Finset.Iio i from fun j hj ↦ Finset.mem_Iio.mpr <|
      by_contra fun hge ↦ (eq_or_lt_of_le (not_lt.mp hge)).elim (fun h ↦ hiA (h ▸ hj))
        fun hlt ↦ hiA (hA_down hlt hj))
    rw [Fin.card_Iio] at hle; exact hik.not_ge hle

private lemma finPrefixCut_not_subset_of_lt {m : ℕ} (Q : Fin m → Type*)
    [∀ i, PartialOrder (Q i)] (hQ : ∀ i, Nonempty (Q i) ∧ ¬ IsOrdinalSumDecomposable (Q i))
    {k₁ k₂ : Fin (m + 1)} (hlt : k₂.val < k₁.val) : ¬ finPrefixCut Q k₁ ⊆ finPrefixCut Q k₂ := by
  intro hsub; obtain ⟨q⟩ := (hQ ⟨k₂.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₁.isLt)⟩).1
  exact Nat.lt_irrefl _ (hsub (show (toLex ⟨⟨k₂.val, _⟩, q⟩ : Σₗ i, Q i) ∈
    finPrefixCut Q k₁ from hlt))

private noncomputable def finOrderIsoOrdinalCut {m : ℕ} (Q : Fin m → Type*)
    [∀ i, PartialOrder (Q i)] (hQ : ∀ i, Nonempty (Q i) ∧ ¬ IsOrdinalSumDecomposable (Q i)) :
    Fin (m + 1) ≃o {s : Set (Σₗ i : Fin m, Q i) // IsOrdinalCut s} where
  toFun k := ⟨finPrefixCut Q k, finPrefixCut_isOrdinalCut Q k⟩
  invFun s := Classical.choose ((isOrdinalCut_sumLex_fin_iff Q hQ).mp s.property)
  left_inv k := by
    have hk := Classical.choose_spec
      ((isOrdinalCut_sumLex_fin_iff Q hQ).mp (finPrefixCut_isOrdinalCut Q k))
    change Classical.choose ((isOrdinalCut_sumLex_fin_iff Q hQ).mp (finPrefixCut_isOrdinalCut Q k))
      = k
    apply Fin.ext; by_contra hne; exact (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ finPrefixCut_not_subset_of_lt Q hQ hlt fun _ hp ↦ hk ▸ hp)
      fun hlt ↦ finPrefixCut_not_subset_of_lt Q hQ hlt fun _ hp ↦ hk.symm ▸ hp
  right_inv s := Subtype.ext
    (Classical.choose_spec ((isOrdinalCut_sumLex_fin_iff Q hQ).mp s.property)).symm
  map_rel_iff' {k₁ k₂} :=
    ⟨fun hsub ↦ by_contra fun hnot ↦
      finPrefixCut_not_subset_of_lt Q hQ (Fin.lt_def.mp (lt_of_not_ge hnot)) hsub,
     fun hle _ hp ↦ Nat.lt_of_lt_of_le hp (Fin.le_def.mp hle)⟩

private theorem orderEmbedding_fin_le {n₁ n₂ : ℕ} (f : Fin n₁ ↪o Fin n₂) :
    ∀ (v : ℕ) (hv : v < n₁), v ≤ (f ⟨v, hv⟩).val
  | 0, _ => Nat.zero_le _
  | v + 1, hv => by
    have hv' := Nat.lt_of_succ_lt hv; have ih := orderEmbedding_fin_le f v hv'
    have hlt := f.strictMono (show (⟨v, hv'⟩ : Fin n₁) < ⟨v + 1, hv⟩ from
      Fin.lt_def.mpr (Nat.lt_succ_self v))
    omega

private theorem orderIso_fin_val_eq {n₁ n₂ : ℕ} (θ : Fin n₁ ≃o Fin n₂) (k : Fin n₁) :
    (θ k).val = k.val := by
  have h₁ := orderEmbedding_fin_le θ.toOrderEmbedding k.val k.isLt
  have h₂ := orderEmbedding_fin_le θ.symm.toOrderEmbedding (θ k).val (θ k).isLt
  simp only [OrderIso.coe_toOrderEmbedding, Fin.eta, OrderIso.symm_apply_apply] at h₂
  exact le_antisymm h₂ h₁

private def lexSndCast {ι : Type*} (Q : ι → Type*) {p : Σₗ i, Q i} {j : ι}
    (h : (ofLex p).1 = j) : Q j := h ▸ (ofLex p).2

private lemma toLex_mk_lexSndCast {ι : Type*} (Q : ι → Type*) {p : Σₗ i, Q i} {j : ι}
    (h : (ofLex p).1 = j) : toLex ⟨j, lexSndCast Q h⟩ = p := by
  induction p using Lex.rec with | h p => rcases p with ⟨i, q⟩; dsimp at h; subst h; rfl

private lemma toLex_mk_inj {ι : Type*} (Q : ι → Type*) {i : ι} {a b : Q i}
    (h : (toLex (⟨i, a⟩ : Sigma Q) : Σₗ k, Q k) = toLex ⟨i, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.mp (toLex_inj.mp h)).2

private lemma lexSndCast_le_iff {ι : Type*} [PartialOrder ι] (Q : ι → Type*) [∀ i, LE (Q i)]
    {p₁ p₂ : Σₗ i, Q i} {j : ι} (h₁ : (ofLex p₁).1 = j) (h₂ : (ofLex p₂).1 = j) :
    lexSndCast Q h₁ ≤ lexSndCast Q h₂ ↔ p₁ ≤ p₂ := by
  have hlex : (toLex (⟨j, lexSndCast Q h₁⟩ : Sigma Q) : Σₗ k, Q k) ≤ toLex ⟨j, lexSndCast Q h₂⟩ ↔
      lexSndCast Q h₁ ≤ lexSndCast Q h₂ := by
    rw [sigma_toLex_mk_le_iff]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl j hlt).elim) (·.2), fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rw [toLex_mk_lexSndCast Q h₁, toLex_mk_lexSndCast Q h₂] at hlex; exact hlex.symm

private lemma mem_eCut_iff {P : Type u} [LE P] {m : ℕ} (Q : Fin m → Type*) [∀ i, PartialOrder (Q i)]
    (hQ : ∀ i, Nonempty (Q i) ∧ ¬ IsOrdinalSumDecomposable (Q i))
    (e : P ≃o Σₗ i : Fin m, Q i) (k : Fin (m + 1)) (x : P) :
    x ∈ (((finOrderIsoOrdinalCut Q hQ).trans (IsOrdinalCut.orderIsoImage e).symm) k).val ↔
      (ofLex (e x)).1.val < k.val := by
  change x ∈ e.symm '' finPrefixCut Q k ↔ e x ∈ finPrefixCut Q k
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (by simpa using hy), fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩⟩

/-- Length uniqueness for iterated ordinal-sum decompositions into nonempty
ordinal-sum-indecomposable factors. -/
theorem ordinalSumDecomp_length_eq {P : Type u} [PartialOrder P]
    {m₁ m₂ : ℕ} {Q₁ : Fin m₁ → Type v} {Q₂ : Fin m₂ → Type w}
    [∀ i, PartialOrder (Q₁ i)] [∀ j, PartialOrder (Q₂ j)]
    (hQ₁ : ∀ i, Nonempty (Q₁ i) ∧ ¬ IsOrdinalSumDecomposable (Q₁ i))
    (hQ₂ : ∀ j, Nonempty (Q₂ j) ∧ ¬ IsOrdinalSumDecomposable (Q₂ j))
    (e₁ : P ≃o Σₗ i : Fin m₁, Q₁ i) (e₂ : P ≃o Σₗ j : Fin m₂, Q₂ j) : m₁ = m₂ := by
  let θ : Fin (m₁ + 1) ≃o Fin (m₂ + 1) :=
    ((finOrderIsoOrdinalCut Q₁ hQ₁).trans (IsOrdinalCut.orderIsoImage e₁).symm).trans
      ((IsOrdinalCut.orderIsoImage e₂).trans (finOrderIsoOrdinalCut Q₂ hQ₂).symm)
  have hcard := Fintype.card_congr θ.toEquiv; simp only [Fintype.card_fin] at hcard; omega

/-- Uniqueness of iterated ordinal-sum decompositions into nonempty ordinal-sum-indecomposable
factors up to length equality and factorwise order isomorphism. -/
theorem ordinalSumDecomp_unique {P : Type u} [PartialOrder P]
    {m₁ m₂ : ℕ} {Q₁ : Fin m₁ → Type v} {Q₂ : Fin m₂ → Type w}
    [∀ i, PartialOrder (Q₁ i)] [∀ j, PartialOrder (Q₂ j)]
    (hQ₁ : ∀ i, Nonempty (Q₁ i) ∧ ¬ IsOrdinalSumDecomposable (Q₁ i))
    (hQ₂ : ∀ j, Nonempty (Q₂ j) ∧ ¬ IsOrdinalSumDecomposable (Q₂ j))
    (e₁ : P ≃o Σₗ i : Fin m₁, Q₁ i) (e₂ : P ≃o Σₗ j : Fin m₂, Q₂ j) :
    ∃ hm : m₁ = m₂, ∀ i : Fin m₁, Nonempty (Q₁ i ≃o Q₂ (Fin.cast hm i)) := by
  let eCut₁ := (finOrderIsoOrdinalCut Q₁ hQ₁).trans (IsOrdinalCut.orderIsoImage e₁).symm
  let eCut₂ := (finOrderIsoOrdinalCut Q₂ hQ₂).trans (IsOrdinalCut.orderIsoImage e₂).symm
  let θ : Fin (m₁ + 1) ≃o Fin (m₂ + 1) := eCut₁.trans eCut₂.symm
  have hm : m₁ = m₂ := ordinalSumDecomp_length_eq hQ₁ hQ₂ e₁ e₂
  have hfst_val : ∀ x : P, (ofLex (e₂ x)).1.val = (ofLex (e₁ x)).1.val := fun x ↦ by
    have hlt_iff : ∀ k : Fin (m₁ + 1),
        (ofLex (e₂ x)).1.val < k.val ↔ (ofLex (e₁ x)).1.val < k.val := fun k ↦ by
      have hmem : x ∈ (eCut₂ (θ k)).val ↔ x ∈ (eCut₁ k).val := by
        have hθ : θ k = eCut₂.symm (eCut₁ k) := rfl; rw [hθ, eCut₂.apply_symm_apply]
      rwa [mem_eCut_iff Q₂ hQ₂ e₂ (θ k) x, mem_eCut_iff Q₁ hQ₁ e₁ k x, orderIso_fin_val_eq θ k]
        at hmem
    have h1 := (hlt_iff ⟨(ofLex (e₁ x)).1.val + 1, Nat.succ_lt_succ (ofLex (e₁ x)).1.isLt⟩).mpr
      (Nat.lt_succ_self _)
    have h0 := (hlt_iff ⟨(ofLex (e₁ x)).1.val, Nat.lt_succ_of_lt (ofLex (e₁ x)).1.isLt⟩).not.mpr
      (Nat.lt_irrefl _)
    dsimp at h1 h0; omega
  let e := e₁.symm.trans e₂
  refine ⟨hm, fun i ↦ ⟨?_⟩⟩
  have hfwd : ∀ q : Q₁ i, (ofLex (e (toLex ⟨i, q⟩))).1 = Fin.cast hm i := fun q ↦
    Fin.ext <| by simpa [e, Fin.val_cast] using hfst_val (e₁.symm (toLex ⟨i, q⟩))
  have hbwd : ∀ q' : Q₂ (Fin.cast hm i),
      (ofLex (e.symm (toLex ⟨Fin.cast hm i, q'⟩))).1 = i := fun q' ↦ Fin.ext <| by
    simpa [e, Fin.val_cast] using (hfst_val (e₂.symm (toLex ⟨Fin.cast hm i, q'⟩))).symm
  exact
    { toFun := fun q ↦ lexSndCast Q₂ (hfwd q), invFun := fun q' ↦ lexSndCast Q₁ (hbwd q')
      left_inv := fun q ↦ toLex_mk_inj Q₁ <| by
        rw [toLex_mk_lexSndCast Q₁ (hbwd _), toLex_mk_lexSndCast Q₂ (hfwd q), e.symm_apply_apply]
      right_inv := fun q' ↦ toLex_mk_inj Q₂ <| by
        rw [toLex_mk_lexSndCast Q₂ (hfwd _), toLex_mk_lexSndCast Q₁ (hbwd q'), e.apply_symm_apply]
      map_rel_iff' := fun {q₁ q₂} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [lexSndCast_le_iff Q₂ (hfwd q₁) (hfwd q₂), e.map_rel_iff, Sigma.Lex.le_def]
        exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl i hlt).elim) (·.2), fun h ↦ Or.inr ⟨rfl, h⟩⟩ }
end OrdinalSumUniqueness
end IteratedOrdinalSum

/-! ### 3. Comparability-Connected Components and Disjoint-Sum Uniqueness -/

section CompConnectedComponents

/-- Symmetric comparability relation on a type with `LE`: `x ≤ y ∨ y ≤ x`. -/
@[expose] def ComparableRel (P : Type*) [LE P] (x y : P) : Prop := x ≤ y ∨ y ≤ x

theorem comparableRel_def (P : Type*) [LE P] (x y : P) :
    ComparableRel P x y = (x ≤ y ∨ y ≤ x) := rfl

theorem comparableRel_iff {P : Type*} [LE P] {x y : P} :
    ComparableRel P x y ↔ x ≤ y ∨ y ≤ x := Iff.rfl

/-- Comparability-connectedness relation: equivalence closure of `PaperLib.Order.ComparableRel`.
-/
@[expose] def CompConnected (P : Type*) [LE P] : P → P → Prop :=
  Relation.EqvGen (ComparableRel P)

theorem compConnected_def (P : Type*) [LE P] :
    CompConnected P = Relation.EqvGen (ComparableRel P) := rfl

theorem compConnected_iff {P : Type*} [LE P] {x y : P} :
    CompConnected P x y ↔ Relation.EqvGen (ComparableRel P) x y := Iff.rfl

/-- Comparability-connectedness is reflexive. -/
theorem compConnected_refl {P : Type*} [LE P] (x : P) :
    CompConnected P x x := Relation.EqvGen.refl x

/-- Comparability-connectedness is symmetric. -/
theorem compConnected_symm {P : Type*} [LE P] {x y : P}
    (h : CompConnected P x y) : CompConnected P y x := Relation.EqvGen.symm x y h

/-- Comparability-connectedness is transitive. -/
theorem compConnected_trans {P : Type*} [LE P] {x y z : P}
    (hxy : CompConnected P x y) (hyz : CompConnected P y z) : CompConnected P x z :=
  Relation.EqvGen.trans x y z hxy hyz

/-- Order-comparable elements are comparability-connected. -/
theorem compConnected_of_le {P : Type*} [LE P] {x y : P} (h : x ≤ y) :
    CompConnected P x y := Relation.EqvGen.rel x y (Or.inl h)

private theorem compConnected_map_rel {P Q : Type*} [LE P] [LE Q] (f : P → Q)
    (hf : ∀ {a b : P}, a ≤ b → f a ≤ f b) {x y : P} (h : CompConnected P x y) :
    CompConnected Q (f x) (f y) := by
  induction h with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ (hab.elim (Or.inl ∘ hf) (Or.inr ∘ hf))
  | refl _ => exact compConnected_refl _
  | symm _ _ _ ih => exact compConnected_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact compConnected_trans ih₁ ih₂

/-- Comparability-connectedness is invariant under order isomorphism. -/
theorem OrderIso.compConnected_iff {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {x y : P} :
    CompConnected P x y ↔ CompConnected Q (e x) (e y) :=
  ⟨compConnected_map_rel e fun h ↦ e.map_rel_iff.mpr h, fun h ↦ by
    simpa [e.symm_apply_apply] using
      compConnected_map_rel e.symm (fun h' ↦ e.symm.map_rel_iff.mpr h') h⟩

/-- Setoid induced by `PaperLib.Order.CompConnected P`. -/
@[expose] def compSetoid (P : Type*) [LE P] : Setoid P :=
  Relation.EqvGen.setoid (ComparableRel P)

/-- Type of comparability-connected components of `P`. -/
@[expose] def CompComponent (P : Type*) [LE P] : Type _ := Quotient (compSetoid P)

/-- Quotient projection of `x : P` onto its comparability-connected component. -/
@[expose] def compComponentMk (P : Type*) [LE P] (x : P) : CompComponent P :=
  Quotient.mk (compSetoid P) x

@[simp, grind =] theorem compComponentMk_eq_iff {P : Type*} [LE P] {x y : P} :
    compComponentMk P x = compComponentMk P y ↔ CompConnected P x y :=
  Quotient.eq (r := compSetoid P)

/-- The quotient projection onto comparability-connected components is surjective. -/
theorem compComponentMk_surjective (P : Type*) [LE P] :
    Function.Surjective (compComponentMk P) := Quotient.exists_rep

/-- Subtype fiber of elements of `P` lying in comparability component `c`. -/
abbrev CompFiber (P : Type*) [LE P] (c : CompComponent P) : Type _ :=
  {x : P // compComponentMk P x = c}

/-- A partial order is disjoint-union indecomposable iff any two elements are
comparability-connected. -/
theorem not_isSumDecomposable_iff_forall_compConnected {P : Type*} [PartialOrder P] :
    ¬ IsSumDecomposable P ↔ ∀ x y : P, CompConnected P x y := by
  rw [isSumDecomposable_iff]; constructor
  · intro h x y
    have hsce : ¬ ({z : P | CompConnected P x z})ᶜ.Nonempty := fun hsc ↦
      h ⟨_, ⟨x, compConnected_refl x⟩, hsc, fun a ha b hb ↦
        ⟨fun hab ↦ hb (compConnected_trans ha (compConnected_of_le hab)),
         fun hba ↦ hb (compConnected_trans ha (compConnected_symm (compConnected_of_le hba)))⟩⟩
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hsce
    exact Set.eq_univ_iff_forall.mp hsce y
  · rintro hall ⟨s, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hcl⟩
    have hle_iff : ∀ {a b : P}, a ≤ b → (a ∈ s ↔ b ∈ s) := fun hab ↦
      ⟨fun ha ↦ by_contra fun hb ↦ (hcl _ ha _ hb).1 hab,
       fun hb ↦ by_contra fun ha ↦ (hcl _ hb _ ha).2 hab⟩
    have hmem : ∀ {a b : P}, CompConnected P a b → (a ∈ s ↔ b ∈ s) := by
      intro a b h; induction h with
      | rel _ _ hab => exact hab.elim hle_iff fun hba ↦ (hle_iff hba).symm
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hy₀ ((hmem (hall x₀ y₀)).mp hx₀)

/-- A partial order is disjoint-union decomposable iff some pair of elements is not
comparability-connected. -/
theorem isSumDecomposable_iff_exists_not_compConnected {P : Type*} [PartialOrder P] :
    IsSumDecomposable P ↔ ∃ x y : P, ¬ CompConnected P x y := by
  have h := (not_isSumDecomposable_iff_forall_compConnected (P := P)).not
  rw [not_not] at h; push Not at h; exact h

/-- Canonical order isomorphism decomposing `P` into its comparability-connected components. -/
@[expose] def compComponentOrderIso (P : Type*) [PartialOrder P] :
    P ≃o Σ c : CompComponent P, CompFiber P c where
  toFun x := ⟨compComponentMk P x, ⟨x, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨_, ⟨x, rfl⟩⟩; rfl
  map_rel_iff' {x y} := by
    have hcast : ∀ {c₁ c₂ : CompComponent P} (h : c₁ = c₂) (z : CompFiber P c₁),
        (h ▸ z).val = z.val := by rintro _ _ rfl _; rfl
    change (⟨compComponentMk P x, ⟨x, rfl⟩⟩ : Σ c, CompFiber P c) ≤
      ⟨compComponentMk P y, ⟨y, rfl⟩⟩ ↔ x ≤ y
    rw [Sigma.le_def]; refine ⟨fun ⟨hc, hle⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · dsimp only at hc hle; exact le_of_eq_of_le (hcast hc ⟨x, rfl⟩).symm hle
    · have hc : compComponentMk P x = compComponentMk P y :=
        compComponentMk_eq_iff.mpr (compConnected_of_le hxy)
      exact ⟨hc, show (hc ▸ (⟨x, rfl⟩ : CompFiber P _)).val ≤ y by rw [hcast]; exact hxy⟩

@[simp, grind =] theorem compComponentOrderIso_apply (P : Type*) [PartialOrder P] (x : P) :
    compComponentOrderIso P x = ⟨compComponentMk P x, ⟨x, rfl⟩⟩ := rfl

@[simp, grind =] theorem compComponentOrderIso_symm_apply (P : Type*) [PartialOrder P]
    (p : Σ c : CompComponent P, CompFiber P c) : (compComponentOrderIso P).symm p = p.2.val := rfl

/-- Every comparability component fiber `PaperLib.Order.CompFiber P c` is nonempty. -/
theorem nonempty_compFiber (P : Type*) [LE P] (c : CompComponent P) :
    Nonempty (CompFiber P c) := Quotient.inductionOn c fun x ↦ ⟨⟨x, rfl⟩⟩

private theorem compConnected_compFiber_of_compConnected {P : Type*} [PartialOrder P]
    {c : CompComponent P} {x y : P} (h : CompConnected P x y)
    (hx : compComponentMk P x = c) (hy : compComponentMk P y = c) :
    CompConnected (CompFiber P c) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ hab
  | refl _ => exact compConnected_refl _
  | symm _ _ _ ih => exact compConnected_symm (ih hy hx)
  | trans a b d h₁ _ ih₁ ih₂ =>
    have hb : compComponentMk P b = c := (compComponentMk_eq_iff.mpr h₁).symm.trans hx
    exact compConnected_trans (ih₁ hx hb) (ih₂ hb hy)

/-- Every comparability component fiber `PaperLib.Order.CompFiber P c` is disjoint-union
indecomposable. -/
theorem not_isSumDecomposable_compFiber (P : Type*) [PartialOrder P] (c : CompComponent P) :
    ¬ IsSumDecomposable (CompFiber P c) := by
  rw [not_isSumDecomposable_iff_forall_compConnected]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact compConnected_compFiber_of_compConnected
    (compComponentMk_eq_iff.mp (hx.trans hy.symm)) hx hy

private theorem compConnected_sigma_iff {ι : Type*} {Q : ι → Type*} [∀ i, PartialOrder (Q i)]
    (hQ : ∀ i, ¬ IsSumDecomposable (Q i)) {i j : ι} {q₁ : Q i} {q₂ : Q j} :
    CompConnected (Σ k, Q k) ⟨i, q₁⟩ ⟨j, q₂⟩ ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun hij ↦ ?_⟩
  · have hrel : ∀ {x y : Σ k, Q k}, CompConnected (Σ k, Q k) x y → x.1 = y.1 := by
      intro x y h'; induction h' with
      | rel _ _ hxy =>
        exact hxy.elim (fun hle ↦ (Sigma.le_def.mp hle).1) fun hle ↦ (Sigma.le_def.mp hle).1.symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hrel h
  · subst hij
    exact compConnected_map_rel (fun q : Q i ↦ (⟨i, q⟩ : Σ k, Q k))
      (fun h ↦ Sigma.mk_le_mk_iff.mpr h)
      ((not_isSumDecomposable_iff_forall_compConnected.mp (hQ i)) q₁ q₂)

private def sigmaSndCast {ι : Type*} (Q : ι → Type*) {p : Σ i, Q i} {j : ι}
    (h : p.1 = j) : Q j := h ▸ p.2

private lemma mk_sigmaSndCast {ι : Type*} (Q : ι → Type*) {p : Σ i, Q i} {j : ι}
    (h : p.1 = j) : (⟨j, sigmaSndCast Q h⟩ : Σ i, Q i) = p := by
  rcases p with ⟨i, q⟩; dsimp only at h; subst h; rfl

private lemma sigma_mk_inj {ι : Type*} (Q : ι → Type*) {i : ι} {a b : Q i}
    (h : (⟨i, a⟩ : Σ k, Q k) = ⟨i, b⟩) : a = b := eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Any disjoint-sum decomposition `P ≃o Σ i : ι, Q i` into nonempty disjoint-union-indecomposable
factors matches `PaperLib.Order.CompComponent P` up to index bijection and fiberwise order
isomorphism. -/
theorem compComponent_unique {P : Type u} [PartialOrder P] {ι : Type v} {Q : ι → Type w}
    [∀ i, PartialOrder (Q i)] (hQ : ∀ i, Nonempty (Q i) ∧ ¬ IsSumDecomposable (Q i))
    (e : P ≃o Σ i : ι, Q i) :
    ∃ φ : ι ≃ CompComponent P, ∀ i : ι, Nonempty (Q i ≃o CompFiber P (φ i)) := by
  classical
  let rep : ∀ i, Q i := fun i ↦ Classical.choice (hQ i).1
  have hinv_wd : ∀ {x y : P}, CompConnected P x y → (e x).1 = (e y).1 := fun hxy ↦
    (compConnected_sigma_iff fun i ↦ (hQ i).2).mp ((OrderIso.compConnected_iff e).mp hxy)
  let φ : ι ≃ CompComponent P :=
    { toFun := fun i ↦ compComponentMk P (e.symm ⟨i, rep i⟩)
      invFun := fun c ↦ Quotient.liftOn c (fun x ↦ (e x).1) fun _ _ h ↦ hinv_wd h
      left_inv := fun i ↦ by dsimp only; change (e (e.symm ⟨i, rep i⟩)).1 = i; simp
      right_inv := fun c ↦ Quotient.inductionOn c fun x ↦ by
        change compComponentMk P (e.symm ⟨(e x).1, rep (e x).1⟩) = compComponentMk P x
        rw [compComponentMk_eq_iff, OrderIso.compConnected_iff e, OrderIso.apply_symm_apply]
        exact (compConnected_sigma_iff fun i ↦ (hQ i).2).mpr rfl }
  refine ⟨φ, fun i ↦ ⟨?_⟩⟩
  have hmem : ∀ q : Q i, compComponentMk P (e.symm ⟨i, q⟩) = φ i := fun q ↦ by
    change compComponentMk P (e.symm ⟨i, q⟩) = compComponentMk P (e.symm ⟨i, rep i⟩)
    rw [compComponentMk_eq_iff, OrderIso.compConnected_iff e, OrderIso.apply_symm_apply,
      OrderIso.apply_symm_apply]
    exact (compConnected_sigma_iff fun k ↦ (hQ k).2).mpr rfl
  have hfirst : ∀ x : CompFiber P (φ i), (e x.val).1 = i := fun ⟨x, hx⟩ ↦ by
    simpa only [OrderIso.apply_symm_apply] using hinv_wd (compComponentMk_eq_iff.mp hx)
  exact
    { toFun := fun q ↦ ⟨e.symm ⟨i, q⟩, hmem q⟩, invFun := fun x ↦ sigmaSndCast Q (hfirst x)
      left_inv := fun q ↦ sigma_mk_inj Q <| by
        rw [mk_sigmaSndCast Q (hfirst ⟨e.symm ⟨i, q⟩, hmem q⟩), e.apply_symm_apply]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; rw [mk_sigmaSndCast Q (hfirst x), e.symm_apply_apply]
      map_rel_iff' := fun {q₁ q₂} ↦ by
        change (e.symm ⟨i, q₁⟩ : P) ≤ e.symm ⟨i, q₂⟩ ↔ q₁ ≤ q₂
        rw [e.symm.map_rel_iff, Sigma.mk_le_mk_iff] }

/-- Uniqueness of disjoint-union decompositions into nonempty connected components up to index
bijection and fiberwise order isomorphism. -/
theorem sumDecomp_unique {P : Type u} [PartialOrder P]
    {ι₁ : Type v} {ι₂ : Type w} {Q₁ : ι₁ → Type v} {Q₂ : ι₂ → Type w}
    [∀ i, PartialOrder (Q₁ i)] [∀ j, PartialOrder (Q₂ j)]
    (hQ₁ : ∀ i, Nonempty (Q₁ i) ∧ ¬ IsSumDecomposable (Q₁ i))
    (hQ₂ : ∀ j, Nonempty (Q₂ j) ∧ ¬ IsSumDecomposable (Q₂ j))
    (e₁ : P ≃o Σ i : ι₁, Q₁ i) (e₂ : P ≃o Σ j : ι₂, Q₂ j) :
    ∃ φ : ι₁ ≃ ι₂, ∀ i : ι₁, Nonempty (Q₁ i ≃o Q₂ (φ i)) := by
  obtain ⟨φ₁, h₁⟩ := compComponent_unique hQ₁ e₁; obtain ⟨φ₂, h₂⟩ := compComponent_unique hQ₂ e₂
  refine ⟨φ₁.trans φ₂.symm, fun i ↦ ?_⟩
  obtain ⟨f₁⟩ := h₁ i; obtain ⟨f₂⟩ := h₂ (φ₂.symm (φ₁ i))
  exact ⟨f₁.trans (f₂.trans (OrderIso.castFiber (CompFiber P) (φ₂.apply_symm_apply (φ₁ i)))).symm⟩
end CompConnectedComponents

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section DecompositionWitnesses
private theorem exists_nontrivial_gordon_witness :
    Nontrivial (Fin 3) ∧ ∃! I : LowerSet (Fin 3), Nat.card I = 1 := by
  refine ⟨inferInstance, ⟨{0}, fun y x hxy hy ↦ ?_⟩, ?_, fun J hJ ↦ ?_⟩
  · subst hy; exact Set.mem_singleton_iff.mpr (Fin.ext (Nat.le_zero.mp hxy))
  · dsimp only; rw [lowerSet_natCard_eq]; exact Set.ncard_singleton _
  · dsimp only at hJ; rw [lowerSet_natCard_eq, Set.ncard_eq_one] at hJ; obtain ⟨a, ha⟩ := hJ
    have h0J : (0 : Fin 3) ∈ J := J.lower (Fin.zero_le a) (ha ▸ Set.mem_singleton a)
    exact LowerSet.ext_iff.mpr
      ((Set.mem_singleton_iff.mp (ha ▸ h0J : (0 : Fin 3) ∈ ({a} : Set (Fin 3)))).symm ▸ ha)

/-- Negative witness showing `PaperLib.Order.AntichainPoset (Fin 2)` has no unique cardinality-`1`
lower set, matching ordinal-sum indecomposability via Gordon's Lemma. -/
theorem exists_nontrivial_not_unique_lowerSet_card :
    Nontrivial (AntichainPoset (Fin 2)) ∧
      ¬ ∃! I : LowerSet (AntichainPoset (Fin 2)), Nat.card I = 1 :=
  ⟨inferInstance, by
    have h := (isOrdinalSumDecomposable_iff_exists_unique_lowerSet_card
      (P := AntichainPoset (Fin 2))).not.mp AntichainPoset.not_isOrdinalSumDecomposable
    push Not at h
    exact h 1 Nat.zero_lt_one (by rw [AntichainPoset.card_eq, Fintype.card_fin]; decide)⟩

private theorem exists_nontrivial_compConnected_witness :
    (Nontrivial NPoset ∧ ∀ x y : NPoset, CompConnected NPoset x y) ∧
      (Nontrivial (AntichainPoset (Fin 2)) ∧
        ∃ x y : AntichainPoset (Fin 2), ¬ CompConnected (AntichainPoset (Fin 2)) x y) :=
  ⟨⟨inferInstance, not_isSumDecomposable_iff_forall_compConnected.mp not_isSumDecomposable_nPoset⟩,
   ⟨inferInstance,
     isSumDecomposable_iff_exists_not_compConnected.mp AntichainPoset.isSumDecomposable⟩⟩
end DecompositionWitnesses
end PaperLib.Order

module

public import PaperLib.SetTheory.CumulativeHierarchy.Ackermann
public import PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.SetTheory.CumulativeHierarchy.MostowskiCollapse
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# The Hereditary Cardinality Hierarchy `H_ κ`

This module formalizes the hereditary cardinality hierarchy `ZFSet.hereditarilyLt κ` (scoped
notation `H_ κ`), consisting of ZFC sets whose transitive closure has cardinality strictly below a
cardinal `κ`. Using the rank-cardinality bound `x.rank.card ≤ x.transitiveClosure.card`, membership
`x ∈ H_ κ ↔ x.transitiveClosure.card < κ` holds unconditionally for every cardinal `κ` (zero,
finite, singular, or regular).

We establish transitivity, exact ordinal rank `(H_ κ).rank = κ.ord`, subset/union/pair/product
closure properties, the `ZFSet.Hereditarily` equivalence at regular cardinals together with its
explicit singular failure at `ℵ_ ω`, indexed-union and powerset characterizations of regular and
strong limit cardinals, the exact cardinality formula `(H_ κ).card = ⨆ μ : Set.Iio κ, 2 ^ μ.1` via
Mostowski's collapse, Ackermann's coding bijection `ℕ ≃ H_ ℵ₀`, countable rank boundedness in
`H_ ℵ₁`, and the exact coincidence criterion `H_ κ = V_ κ.ord`.

## Main declarations

* `ZFSet.hereditarilyLt` (`H_ κ`), `ZFSet.hereditarilyLt_def`, `ZFSet.mem_hereditarilyLt_iff`:
  the set of ZFC sets hereditarily of cardinality strictly below `κ` and its unconditional
  transitive-closure cardinality criterion.
* `ZFSet.hereditarilyLt_subset_vonNeumann_ord`, `ZFSet.isTransitive_hereditarilyLt`,
  `ZFSet.transitiveClosure_hereditarilyLt`, `ZFSet.rank_hereditarilyLt`,
  `ZFSet.hereditarilyLt_mono`, `ZFSet.hereditarilyLt_zero`, `ZFSet.empty_mem_hereditarilyLt_iff`:
  transitivity, exact ordinal rank `κ.ord`, monotonicity, and zero/empty boundary laws.
* `ZFSet.mem_hereditarilyLt_of_subset`, `ZFSet.sep_mem_hereditarilyLt`,
  `ZFSet.inter_mem_hereditarilyLt`, `ZFSet.sdiff_mem_hereditarilyLt`,
  `ZFSet.sUnion_mem_hereditarilyLt`, `ZFSet.empty_mem_hereditarilyLt`,
  `ZFSet.singleton_mem_hereditarilyLt`, `ZFSet.union_mem_hereditarilyLt`,
  `ZFSet.insert_mem_hereditarilyLt`, `ZFSet.upair_mem_hereditarilyLt`,
  `ZFSet.kuratowskiPair_mem_hereditarilyLt`, `ZFSet.prod_mem_hereditarilyLt`: closure properties of
  `H_ κ` for general and infinite cardinals.
* `ZFSet.card_lt_of_mem_hereditarilyLt`, `ZFSet.hereditarily_card_lt_of_mem_hereditarilyLt`,
  `ZFSet.mem_hereditarilyLt_iff_hereditarily`, `ZFSet.mem_hereditarilyLt_iff_forall_mem_insert`,
  `ZFSet.alephOmegaCounterexample`, `ZFSet.hereditarily_card_lt_alephOmegaCounterexample`,
  `ZFSet.not_mem_hereditarilyLt_alephOmegaCounterexample`,
  `ZFSet.exists_hereditarily_card_lt_and_not_mem_hereditarilyLt`: elementwise hereditary bounds,
  regular converse, and the singular counterexample `{ω_ n | n ∈ ℕ}` at `ℵ_ ω`.
* `Cardinal.IsRegular.iUnion_mem_hereditarilyLt`, `ZFSet.iUnion_mem_hereditarilyLt_iff_isRegular`,
  `ZFSet.powerset_mem_hereditarilyLt_iff_isStrongPrelimit`,
  `Cardinal.IsStrongLimit.powerset_mem_hereditarilyLt`,
  `ZFSet.powerset_mem_hereditarilyLt_iff_isStrongLimit`: characterizations of regular cardinals via
  `H_ κ`-indexed unions and strong limit cardinals via powersets.
* `ZFSet.card_hereditarilyLt`, `ZFSet.hereditarilyLt_aleph0`, `ZFSet.card_vonNeumann_omega0`,
  `ZFSet.card_hereditarilyLt_aleph0`, `ZFSet.ackermannHereditarilyLtAleph0Equiv`,
  `ZFSet.card_hereditarilyLt_succ`, `ZFSet.card_hereditarilyLt_aleph_one`,
  `ZFSet.rank_lt_omega_one_of_mem_hereditarilyLt_aleph_one`,
  `ZFSet.exists_lt_omega_one_forall_rank_lt_of_countable_subset_hereditarilyLt_aleph_one`,
  `ZFSet.boundedRankOn_of_countable_subset_hereditarilyLt_aleph_one`,
  `Cardinal.IsStrongLimit.card_hereditarilyLt`: exact cardinality formulas, Ackermann's coding
  bijection onto `H_ ℵ₀`, and countable rank bounds on `H_ ℵ₁`.
* `ZFSet.hereditarilyLt_eq_vonNeumann_ord_iff`, `ZFSet.hereditarilyLt_natCast_eq_vonNeumann_iff`,
  `ZFSet.vonNeumann_three_mem_vonNeumann_four_and_not_mem_hereditarilyLt_four`,
  `ZFSet.iteratedSingleton_three_mem_hereditarilyLt_four_and_not_mem_vonNeumann_three`,
  `ZFSet.hereditarilyLt_eq_vonNeumann_ord_iff_preBeth`,
  `Cardinal.IsInaccessible.hereditarilyLt_eq_vonNeumann_ord`, `ZFSet.hereditarilyLt_univ`,
  `ZFSet.exists_mem_hereditarilyLt_and_exists_not_mem`: exact coincidence criteria with `V_ κ.ord`,
  finite `n ≤ 3` classification and `n = 4` separation witnesses, inaccessible coincidence, and
  nontriviality witnesses.

## Source correspondence

* `def:hereditarily_lt` (`ZFSet.hereditarilyLt`, `ZFSet.hereditarilyLt_def`)
* `thm:hereditarily_lt_structure` (`ZFSet.mem_hereditarilyLt_iff`,
  `ZFSet.hereditarilyLt_subset_vonNeumann_ord`, `ZFSet.isTransitive_hereditarilyLt`,
  `ZFSet.transitiveClosure_hereditarilyLt`, `ZFSet.rank_hereditarilyLt`,
  `ZFSet.hereditarilyLt_mono`, `ZFSet.hereditarilyLt_zero`, `ZFSet.empty_mem_hereditarilyLt_iff`,
  `ZFSet.mem_hereditarilyLt_of_subset`, `ZFSet.sep_mem_hereditarilyLt`,
  `ZFSet.inter_mem_hereditarilyLt`, `ZFSet.sdiff_mem_hereditarilyLt`,
  `ZFSet.sUnion_mem_hereditarilyLt`, `ZFSet.empty_mem_hereditarilyLt`,
  `ZFSet.singleton_mem_hereditarilyLt`, `ZFSet.union_mem_hereditarilyLt`,
  `ZFSet.insert_mem_hereditarilyLt`, `ZFSet.upair_mem_hereditarilyLt`,
  `ZFSet.kuratowskiPair_mem_hereditarilyLt`, `ZFSet.prod_mem_hereditarilyLt`,
  `ZFSet.card_lt_of_mem_hereditarilyLt`, `ZFSet.hereditarily_card_lt_of_mem_hereditarilyLt`,
  `ZFSet.mem_hereditarilyLt_iff_hereditarily`, `ZFSet.mem_hereditarilyLt_iff_forall_mem_insert`,
  `ZFSet.alephOmegaCounterexample`, `ZFSet.alephOmegaCounterexample_def`,
  `ZFSet.mem_alephOmegaCounterexample_iff`, `ZFSet.hereditarily_card_lt_alephOmegaCounterexample`,
  `ZFSet.not_mem_hereditarilyLt_alephOmegaCounterexample`,
  `ZFSet.exists_hereditarily_card_lt_and_not_mem_hereditarilyLt`,
  `Cardinal.IsRegular.iUnion_mem_hereditarilyLt`, `ZFSet.iUnion_mem_hereditarilyLt_iff_isRegular`,
  `ZFSet.powerset_mem_hereditarilyLt_iff_isStrongPrelimit`,
  `Cardinal.IsStrongLimit.powerset_mem_hereditarilyLt`,
  `ZFSet.powerset_mem_hereditarilyLt_iff_isStrongLimit`)
* `thm:hereditarily_lt_cardinality_and_comparison` (`ZFSet.card_hereditarilyLt`,
  `ZFSet.hereditarilyLt_aleph0`, `ZFSet.card_vonNeumann_omega0`, `ZFSet.card_hereditarilyLt_aleph0`,
  `ZFSet.ackermann_mem_hereditarilyLt_aleph0`, `ZFSet.ackermannHereditarilyLtAleph0Equiv`,
  `ZFSet.ackermannHereditarilyLtAleph0Equiv_def`, `ZFSet.ackermannHereditarilyLtAleph0Equiv_apply`,
  `ZFSet.ackermannHereditarilyLtAleph0Equiv_apply_coe`,
  `ZFSet.ackermann_ackermannHereditarilyLtAleph0Equiv_symm`,
  `ZFSet.ackermannHereditarilyLtAleph0Equiv_symm_ackermann`, `ZFSet.card_hereditarilyLt_succ`,
  `ZFSet.card_hereditarilyLt_aleph_one`, `ZFSet.rank_lt_omega_one_of_mem_hereditarilyLt_aleph_one`,
  `ZFSet.exists_lt_omega_one_forall_rank_lt_of_countable_subset_hereditarilyLt_aleph_one`,
  `ZFSet.boundedRankOn_of_countable_subset_hereditarilyLt_aleph_one`,
  `Cardinal.IsStrongLimit.card_hereditarilyLt`, `ZFSet.hereditarilyLt_eq_vonNeumann_ord_iff`,
  `ZFSet.hereditarilyLt_natCast_eq_vonNeumann_iff`,
  `ZFSet.vonNeumann_three_mem_vonNeumann_four_and_not_mem_hereditarilyLt_four`,
  `ZFSet.iteratedSingleton_three_mem_hereditarilyLt_four_and_not_mem_vonNeumann_three`,
  `ZFSet.hereditarilyLt_eq_vonNeumann_ord_iff_preBeth`,
  `Cardinal.IsInaccessible.hereditarilyLt_eq_vonNeumann_ord`, `ZFSet.hereditarilyLt_univ`,
  `ZFSet.exists_mem_hereditarilyLt_and_exists_not_mem`)

## References

* Tomasz Kania, Ziemowit Kostana, *Discrete subgroups of normed spaces are free*,
  arXiv:2408.03226 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace ZFSet

section Basic

/-- The set `H_ κ` of ZFC sets hereditarily of cardinality strictly less than `κ`, defined by
separation inside the von Neumann stage `V_ κ.ord` via `x.transitiveClosure.card < κ`. -/
noncomputable def hereditarilyLt (κ : Cardinal.{u}) : ZFSet.{u} :=
  (V_ κ.ord).sep fun x ↦ x.transitiveClosure.card < κ

@[inherit_doc]
scoped notation "H_ " => hereditarilyLt

/-- Unfolding equation for `ZFSet.hereditarilyLt` (`H_ κ`). -/
theorem hereditarilyLt_def (κ : Cardinal.{u}) :
    H_ κ = (V_ κ.ord).sep fun x ↦ x.transitiveClosure.card < κ := by
  rfl

/-- Unconditional membership characterization of `H_ κ`: for every cardinal `κ` and ZFC set `x`,
`x ∈ H_ κ` if and only if `x.transitiveClosure.card < κ`. -/
@[simp, grind =]
theorem mem_hereditarilyLt_iff {κ : Cardinal.{u}} {x : ZFSet.{u}} :
    x ∈ H_ κ ↔ x.transitiveClosure.card < κ := by
  rw [hereditarilyLt_def, mem_sep, mem_vonNeumann, Cardinal.lt_ord, and_iff_right_iff_imp]
  exact (card_rank_le_card_transitiveClosure x).trans_lt

/-- For every cardinal `κ`, `H_ κ` is a subset of `V_ κ.ord`. -/
theorem hereditarilyLt_subset_vonNeumann_ord (κ : Cardinal.{u}) : H_ κ ⊆ V_ κ.ord := by
  rw [hereditarilyLt_def]
  exact sep_subset

/-- Every element of `H_ κ` has ordinal rank strictly below `κ.ord`. -/
theorem rank_lt_ord_of_mem_hereditarilyLt {κ : Cardinal.{u}} {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    x.rank < κ.ord :=
  mem_vonNeumann.1 (hereditarilyLt_subset_vonNeumann_ord κ hx)

/-- `H_ κ` is downward closed under subset inclusion for every cardinal `κ`. -/
theorem mem_hereditarilyLt_of_subset {κ : Cardinal.{u}} {x y : ZFSet.{u}}
    (h : y ⊆ x) (hx : x ∈ H_ κ) : y ∈ H_ κ :=
  mem_hereditarilyLt_iff.2 <|
    (card_mono (transitiveClosure_mono h)).trans_lt (mem_hereditarilyLt_iff.1 hx)

/-- For every cardinal `κ`, `H_ κ` is a transitive set. -/
theorem isTransitive_hereditarilyLt (κ : Cardinal.{u}) : (H_ κ).IsTransitive :=
  fun _ hx _ hy ↦ mem_hereditarilyLt_iff.2 <|
    (card_mono (transitiveClosure_subset_of_mem hy)).trans_lt (mem_hereditarilyLt_iff.1 hx)

/-- Because `H_ κ` is transitive, it equals its own transitive closure. -/
@[simp]
theorem transitiveClosure_hereditarilyLt (κ : Cardinal.{u}) :
    (H_ κ).transitiveClosure = H_ κ :=
  (isTransitive_hereditarilyLt κ).transitiveClosure_eq

/-- For every cardinal `κ`, `H_ κ` has exact ordinal rank `κ.ord`. -/
@[simp]
theorem rank_hereditarilyLt (κ : Cardinal.{u}) : (H_ κ).rank = κ.ord := by
  refine le_antisymm (subset_vonNeumann.1 (hereditarilyLt_subset_vonNeumann_ord κ)) ?_
  refine le_of_forall_lt fun α hα ↦ ?_
  have hmem : α.toZFSet ∈ H_ κ := by
    simp [Cardinal.lt_ord.1 hα]
  simpa using rank_lt_of_mem hmem

/-- `H_ κ` is monotone with respect to the cardinal bound `κ`. -/
@[gcongr]
theorem hereditarilyLt_mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) : H_ κ₁ ⊆ H_ κ₂ :=
  fun _ hx ↦ mem_hereditarilyLt_iff.2 ((mem_hereditarilyLt_iff.1 hx).trans_le h)

/-- At `κ = 0`, `H_ 0` is the empty set. -/
@[simp]
theorem hereditarilyLt_zero : H_ (0 : Cardinal.{u}) = ∅ :=
  (eq_empty _).2 fun _ hx ↦ by simp at hx

/-- The empty set belongs to `H_ κ` if and only if `0 < κ`. -/
theorem empty_mem_hereditarilyLt_iff {κ : Cardinal.{u}} :
    (∅ : ZFSet.{u}) ∈ H_ κ ↔ 0 < κ := by
  simp

/-- `H_ κ` is closed under separation for every cardinal `κ`. -/
theorem sep_mem_hereditarilyLt {κ : Cardinal.{u}} {x : ZFSet.{u}} (p : ZFSet.{u} → Prop)
    (hx : x ∈ H_ κ) : x.sep p ∈ H_ κ :=
  mem_hereditarilyLt_of_subset sep_subset hx

/-- `H_ κ` is closed under binary intersection on the left for every cardinal `κ`. -/
theorem inter_mem_hereditarilyLt {κ : Cardinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ H_ κ) :
    x ∩ y ∈ H_ κ :=
  sep_mem_hereditarilyLt (· ∈ y) hx

/-- `H_ κ` is closed under set difference for every cardinal `κ`. -/
theorem sdiff_mem_hereditarilyLt {κ : Cardinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ H_ κ) :
    x \ y ∈ H_ κ :=
  sep_mem_hereditarilyLt (· ∉ y) hx

/-- `H_ κ` is closed under arbitrary union `⋃₀` for every cardinal `κ`. -/
theorem sUnion_mem_hereditarilyLt {κ : Cardinal.{u}} {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    ⋃₀ x ∈ H_ κ :=
  mem_hereditarilyLt_iff.2 <|
    (card_mono (transitiveClosure_sUnion_subset x)).trans_lt (mem_hereditarilyLt_iff.1 hx)

/-- When `ℵ₀ ≤ κ`, `H_ κ` contains the empty set. -/
theorem empty_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    (∅ : ZFSet.{u}) ∈ H_ κ :=
  empty_mem_hereditarilyLt_iff.2 (Cardinal.aleph0_pos.trans_le hκ)

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under singletons. -/
theorem singleton_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {x : ZFSet.{u}} (hx : x ∈ H_ κ) : ({x} : ZFSet.{u}) ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_singleton]
  exact card_insert_le.trans_lt
    (Cardinal.add_lt_of_lt hκ (mem_hereditarilyLt_iff.1 hx) (Cardinal.one_lt_aleph0.trans_le hκ))

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under binary unions. -/
theorem union_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {x y : ZFSet.{u}} (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) : x ∪ y ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_union]
  exact card_union_le.trans_lt
    (Cardinal.add_lt_of_lt hκ (mem_hereditarilyLt_iff.1 hx) (mem_hereditarilyLt_iff.1 hy))

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under element insertion `insert a x`. -/
theorem insert_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {a x : ZFSet.{u}} (ha : a ∈ H_ κ) (hx : x ∈ H_ κ) : insert a x ∈ H_ κ := by
  rw [insert_eq]
  exact union_mem_hereditarilyLt hκ (singleton_mem_hereditarilyLt hκ ha) hx

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under unordered pairs `{x, y}`. -/
theorem upair_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {x y : ZFSet.{u}} (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) : ({x, y} : ZFSet.{u}) ∈ H_ κ :=
  insert_mem_hereditarilyLt hκ hx (singleton_mem_hereditarilyLt hκ hy)

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under Kuratowski ordered pairs `ZFSet.pair x y`. -/
theorem kuratowskiPair_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {x y : ZFSet.{u}} (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) : ZFSet.pair x y ∈ H_ κ :=
  upair_mem_hereditarilyLt hκ
    (singleton_mem_hereditarilyLt hκ hx) (upair_mem_hereditarilyLt hκ hx hy)

/-- Every element of `H_ κ` has cardinality strictly below `κ`. -/
theorem card_lt_of_mem_hereditarilyLt {κ : Cardinal.{u}} {x : ZFSet.{u}} (hx : x ∈ H_ κ) :
    x.card < κ :=
  (card_mono (subset_transitiveClosure x)).trans_lt (mem_hereditarilyLt_iff.1 hx)

/-- When `ℵ₀ ≤ κ`, `H_ κ` is closed under ZFC Cartesian products `ZFSet.prod x y`. -/
theorem prod_mem_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    {x y : ZFSet.{u}} (hx : x ∈ H_ κ) (hy : y ∈ H_ κ) : ZFSet.prod x y ∈ H_ κ := by
  let s1 : ZFSet.{u} :=
    ZFSet.range fun a : Shrink.{u} x ↦ ({((equivShrink x).symm a).val} : ZFSet.{u})
  let s2 : ZFSet.{u} := ZFSet.range fun p : Shrink.{u} x × Shrink.{u} y ↦
    ({((equivShrink x).symm p.1).val, ((equivShrink y).symm p.2).val} : ZFSet.{u})
  let S : ZFSet.{u} := ZFSet.prod x y ∪ s1 ∪ s2 ∪ x.transitiveClosure ∪ y.transitiveClosure
  have hS_trans : S.IsTransitive := by
    intro w hw u hu
    rcases mem_union.1 hw with hw | hwy
    · rcases mem_union.1 hw with hw | hwx
      · rcases mem_union.1 hw with hw | hw2
        · rcases mem_union.1 hw with hwp | hw1
          · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hwp
            rcases mem_pair.1 hu with rfl | rfl
            · refine mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl
                (mem_union.2 (Or.inr ?_)))))))
              exact mem_range.2 ⟨equivShrink x ⟨a, ha⟩, by simp⟩
            · refine mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inr ?_)))))
              exact mem_range.2 ⟨(equivShrink x ⟨a, ha⟩, equivShrink y ⟨b, hb⟩), by simp⟩
          · obtain ⟨a, rfl⟩ := mem_range.1 hw1
            rw [mem_singleton.1 hu]
            exact mem_union.2 (Or.inl (mem_union.2 (Or.inr
              (mem_transitiveClosure_of_mem ((equivShrink x).symm a).property))))
        · obtain ⟨p, rfl⟩ := mem_range.1 hw2
          rcases mem_pair.1 hu with rfl | rfl
          · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr
              (mem_transitiveClosure_of_mem ((equivShrink x).symm p.1).property))))
          · exact mem_union.2 (Or.inr
              (mem_transitiveClosure_of_mem ((equivShrink y).symm p.2).property))
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr
          ((isTransitive_transitiveClosure x).mem_trans hu hwx))))
    · exact mem_union.2 (Or.inr ((isTransitive_transitiveClosure y).mem_trans hu hwy))
  have hsub : (ZFSet.prod x y).transitiveClosure ⊆ S :=
    (transitiveClosure_subset_iff hS_trans).2 fun z hz ↦
      mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_union.2 (Or.inl hz)))))))
  have hprod_eq : ZFSet.prod x y = ZFSet.range (fun p : Shrink.{u} x × Shrink.{u} y ↦
      ZFSet.pair ((equivShrink x).symm p.1).val ((equivShrink y).symm p.2).val) := by
    ext z
    simp only [mem_prod, mem_range, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨equivShrink x ⟨a, ha⟩, equivShrink y ⟨b, hb⟩, by simp⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨_, ((equivShrink x).symm a).property, _, ((equivShrink y).symm b).property, rfl⟩
  have hxc : x.card < κ := card_lt_of_mem_hereditarilyLt hx
  have hyc : y.card < κ := card_lt_of_mem_hereditarilyLt hy
  have hmul : Cardinal.mk (Shrink.{u} x × Shrink.{u} y) < κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hκ hxc hyc
  have hp_lt : (ZFSet.prod x y).card < κ := by
    rw [hprod_eq]
    exact (Cardinal.lift_le.1 lift_card_range_le.{u, u}).trans_lt hmul
  have hs1_lt : s1.card < κ := (Cardinal.lift_le.1 lift_card_range_le.{u, u}).trans_lt hxc
  have hs2_lt : s2.card < κ := (Cardinal.lift_le.1 lift_card_range_le.{u, u}).trans_lt hmul
  have hS_lt : S.card < κ := by
    refine card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ ?_ (mem_hereditarilyLt_iff.1 hy))
    refine card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ ?_ (mem_hereditarilyLt_iff.1 hx))
    refine card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ ?_ hs2_lt)
    exact card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ hp_lt hs1_lt)
  exact mem_hereditarilyLt_iff.2 ((card_mono hsub).trans_lt hS_lt)

end Basic

section HereditaryAndSingular

/-- Every element `x ∈ H_ κ` satisfies `z.card < κ` hereditarily (`ZFSet.Hereditarily`). -/
theorem hereditarily_card_lt_of_mem_hereditarilyLt {κ : Cardinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ H_ κ) : x.Hereditarily (fun z ↦ z.card < κ) :=
  hereditarily_iff_transitiveClosure.2 ⟨card_lt_of_mem_hereditarilyLt hx, fun _ hz ↦
    (card_mono ((isTransitive_transitiveClosure x).subset_of_mem hz)).trans_lt
      (mem_hereditarilyLt_iff.1 hx)⟩

/-- When `κ` is a regular cardinal, `x ∈ H_ κ` if and only if `x` satisfies `z.card < κ`
hereditarily. -/
theorem mem_hereditarilyLt_iff_hereditarily {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {x : ZFSet.{u}} : x ∈ H_ κ ↔ x.Hereditarily (fun z ↦ z.card < κ) := by
  refine ⟨hereditarily_card_lt_of_mem_hereditarilyLt, ?_⟩
  refine ZFSet.inductionOn x fun x ih hx ↦ ?_
  rw [mem_hereditarilyLt_iff, transitiveClosure_eq_self_union_iUnion]
  have heq : (⋃ y : x, y.val.transitiveClosure) =
      ⋃ s : Shrink.{u} x, ((equivShrink x).symm s).val.transitiveClosure := by
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨equivShrink x y, by simpa using hy⟩,
      fun ⟨s, hs⟩ ↦ ⟨(equivShrink x).symm s, hs⟩⟩
  rw [heq]
  have hsum_lt : (⋃ s : Shrink.{u} x, ((equivShrink x).symm s).val.transitiveClosure).card < κ := by
    refine (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u}).trans_lt ?_
    exact Cardinal.sum_lt_of_isRegular hκ hx.self fun s ↦
      mem_hereditarilyLt_iff.1
        (ih _ ((equivShrink x).symm s).property (hx.mem ((equivShrink x).symm s).property))
  exact card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le hx.self hsum_lt)

/-- When `κ` is a regular cardinal, `x ∈ H_ κ` if and only if `z.card < κ` holds for every
`z ∈ insert x x.transitiveClosure`. -/
theorem mem_hereditarilyLt_iff_forall_mem_insert {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {x : ZFSet.{u}} :
    x ∈ H_ κ ↔ ∀ z ∈ insert x x.transitiveClosure, z.card < κ := by
  rw [mem_hereditarilyLt_iff_hereditarily hκ, hereditarily_iff_transitiveClosure]
  simp

/-- The countable set `{ω_ n | n ∈ ℕ}` witnessing the failure of the elementwise hereditary
converse at the singular cardinal `ℵ_ ω`. -/
noncomputable def alephOmegaCounterexample : ZFSet.{u} :=
  ZFSet.range fun n : ULift.{u} ℕ ↦ (Ordinal.omega (n.down : Ordinal.{u})).toZFSet

/-- Unfolding equation for `ZFSet.alephOmegaCounterexample`. -/
theorem alephOmegaCounterexample_def :
    alephOmegaCounterexample.{u} =
      ZFSet.range fun n : ULift.{u} ℕ ↦ (Ordinal.omega (n.down : Ordinal.{u})).toZFSet := by
  rfl

/-- Membership in `alephOmegaCounterexample` holds if and only if the element equals
`(ω_ n).toZFSet` for some `n : ℕ`. -/
@[simp, grind =]
theorem mem_alephOmegaCounterexample_iff {z : ZFSet.{u}} :
    z ∈ alephOmegaCounterexample.{u} ↔
      ∃ n : ℕ, (Ordinal.omega (n : Ordinal.{u})).toZFSet = z := by
  rw [alephOmegaCounterexample_def, mem_range]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

/-- Every element in the reflexive-transitive `∈`-closure of `alephOmegaCounterexample` has
cardinality strictly less than `ℵ_ ω`. -/
theorem hereditarily_card_lt_alephOmegaCounterexample :
    alephOmegaCounterexample.{u}.Hereditarily
      (fun z ↦ z.card < Cardinal.aleph Ordinal.omega0) := by
  refine hereditarily_iff_transitiveClosure.2 ⟨?_, fun z hz ↦ ?_⟩
  · have hle : alephOmegaCounterexample.{u}.card ≤ Cardinal.aleph0 :=
      (Cardinal.lift_le.1 lift_card_range_le.{u, u}).trans_eq (by simp)
    exact hle.trans_lt (by simp)
  · rcases mem_transitiveClosure_iff_mem_or.1 hz with hz | ⟨w, hw, hzw⟩
    · obtain ⟨n, rfl⟩ := mem_alephOmegaCounterexample_iff.1 hz
      simp [Ordinal.natCast_lt_omega0 n]
    · obtain ⟨n, rfl⟩ := mem_alephOmegaCounterexample_iff.1 hw
      rw [transitiveClosure_toZFSet] at hzw
      have hsub : z ⊆ (Ordinal.omega (n : Ordinal.{u})).toZFSet :=
        (isOrdinal_toZFSet _).isTransitive.subset_of_mem hzw
      exact (card_mono hsub).trans_lt (by simp [Ordinal.natCast_lt_omega0 n])

/-- Despite satisfying `z.card < ℵ_ ω` hereditarily, `alephOmegaCounterexample` does not belong to
`H_ (ℵ_ ω)` because its transitive closure contains `ω_ ω`. -/
theorem not_mem_hereditarilyLt_alephOmegaCounterexample :
    alephOmegaCounterexample.{u} ∉ H_ (Cardinal.aleph Ordinal.omega0) := by
  intro hmem
  have hsub : (Ordinal.omega Ordinal.omega0).toZFSet ⊆
      alephOmegaCounterexample.{u}.transitiveClosure := by
    intro z hz
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    have hcard : β.card < Cardinal.aleph Ordinal.omega0 :=
      Cardinal.lt_omega_iff_card_lt.1 hβ
    have hlim : Cardinal.aleph Ordinal.omega0 =
        ⨆ i : Set.Iio (Ordinal.omega0 : Ordinal.{u}), Cardinal.aleph i.val :=
      Cardinal.isNormal_aleph.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0
    rw [hlim, lt_ciSup_iff' Cardinal.bddAbove_of_small] at hcard
    obtain ⟨⟨i, hi⟩, hβi⟩ := hcard
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hi
    have hβn : β < Ordinal.omega (n : Ordinal.{u}) :=
      Cardinal.lt_omega_iff_card_lt.2 hβi
    exact (isTransitive_transitiveClosure _).mem_trans
      (Ordinal.toZFSet_mem_toZFSet_iff.2 hβn)
      (mem_transitiveClosure_of_mem (mem_alephOmegaCounterexample_iff.2 ⟨n, rfl⟩))
  have hle := (card_mono hsub).trans_lt (mem_hereditarilyLt_iff.1 hmem)
  simp at hle

/-- At `ℵ_ ω`, there exists a ZFC set satisfying `z.card < ℵ_ ω` hereditarily that does not belong
to `H_ (ℵ_ ω)`. -/
theorem exists_hereditarily_card_lt_and_not_mem_hereditarilyLt :
    ∃ x : ZFSet.{u},
      x.Hereditarily (fun z ↦ z.card < Cardinal.aleph Ordinal.omega0) ∧
        x ∉ H_ (Cardinal.aleph Ordinal.omega0) :=
  ⟨alephOmegaCounterexample.{u},
    hereditarily_card_lt_alephOmegaCounterexample,
    not_mem_hereditarilyLt_alephOmegaCounterexample⟩

end HereditaryAndSingular

section RegularAndStrongLimit

/-- When `κ` is a regular cardinal, `H_ κ` is closed under `H_ κ`-indexed unions. -/
theorem _root_.Cardinal.IsRegular.iUnion_mem_hereditarilyLt {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {I : ZFSet.{u}} (hI : I ∈ H_ κ) (f : ZFSet.{u} → ZFSet.{u})
    (hf : ∀ i ∈ I, f i ∈ H_ κ) : (⋃ i : I, f i.val) ∈ H_ κ := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_iUnion]
  have heq : (⋃ i : I, (f i.val).transitiveClosure) =
      ⋃ s : Shrink.{u} I, (f ((equivShrink I).symm s).val).transitiveClosure := by
    ext z
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨equivShrink I i, by simpa using hi⟩,
      fun ⟨s, hs⟩ ↦ ⟨(equivShrink I).symm s, hs⟩⟩
  rw [heq]
  refine (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u}).trans_lt ?_
  exact Cardinal.sum_lt_of_isRegular hκ (card_lt_of_mem_hereditarilyLt hI) fun s ↦
    mem_hereditarilyLt_iff.1 (hf _ ((equivShrink I).symm s).property)

/-- For any infinite cardinal `κ ≥ ℵ₀`, `H_ κ` is closed under `H_ κ`-indexed unions if and only
if `κ` is regular. -/
theorem iUnion_mem_hereditarilyLt_iff_isRegular {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    (∀ ⦃I : ZFSet.{u}⦄, I ∈ H_ κ → ∀ f : ZFSet.{u} → ZFSet.{u},
      (∀ i ∈ I, f i ∈ H_ κ) → (⋃ i : I, f i.val) ∈ H_ κ) ↔ κ.IsRegular := by
  refine ⟨fun hun ↦ ⟨hκ, ?_⟩, fun hreg _ hI f hf ↦ hreg.iUnion_mem_hereditarilyLt hI f hf⟩
  by_contra! hcof
  classical
  obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hs_card
  let I : ZFSet.{u} := κ.ord.cof.ord.toZFSet
  have hI : I ∈ H_ κ := by simp [I, hcof]
  have heq_card : Cardinal.mk (Shrink.{u} I) = Cardinal.mk s := by
    change I.card = Cardinal.mk s
    simp [I, hs_card]
  obtain ⟨e⟩ := Cardinal.eq.1 heq_card
  let f : ZFSet.{u} → ZFSet.{u} := fun i ↦
    if hi : i ∈ I then
      ((e (equivShrink I ⟨i, hi⟩)).val.toOrd : Ordinal.{u}).toZFSet
    else ∅
  have hf : ∀ i ∈ I, f i ∈ H_ κ := by
    intro i hi
    have hfi : f i = ((e (equivShrink I ⟨i, hi⟩)).val.toOrd : Ordinal.{u}).toZFSet := by
      simp [f, hi]
    rw [hfi]
    have hlt : ((e (equivShrink I ⟨i, hi⟩)).val.toOrd : Ordinal.{u}) < κ.ord :=
      (e (equivShrink I ⟨i, hi⟩)).val.toOrd.property
    simp [Cardinal.lt_ord.1 hlt]
  have hU : (⋃ i : I, f i.val) ∈ H_ κ := hun hI f hf
  have hsub : κ.ord.toZFSet ⊆ ⋃ i : I, f i.val := by
    intro z hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    have hα1 : α + 1 < κ.ord := (Cardinal.isSuccLimit_ord hκ).add_one_lt hα
    obtain ⟨y, hy, hay⟩ := hs_cof (Ordinal.ToType.mk ⟨α + 1, hα1⟩)
    have hle : α + 1 ≤ (y.toOrd : Ordinal.{u}) := by
      have hmono := Ordinal.ToType.mk.symm.monotone hay
      rwa [Subtype.mk_le_mk, Ordinal.ToType.mk.symm_apply_apply] at hmono
    have hlt : α < (y.toOrd : Ordinal.{u}) := (Order.lt_add_one_iff.2 le_rfl).trans_le hle
    let idx : I := (equivShrink I).symm (e.symm ⟨y, hy⟩)
    refine mem_iUnion.2 ⟨idx, ?_⟩
    have hfidx : f idx.val = (y.toOrd : Ordinal.{u}).toZFSet := by
      simp [f, idx, idx.property]
    rw [hfidx]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
  have hlt := (card_mono hsub).trans_lt (card_lt_of_mem_hereditarilyLt hU)
  simp at hlt

/-- For every cardinal `κ` (including `0` and finite cardinals), `H_ κ` is closed under powersets
if and only if `κ` is a strong prelimit cardinal (`∀ μ < κ, 2 ^ μ < κ`). -/
theorem powerset_mem_hereditarilyLt_iff_isStrongPrelimit {κ : Cardinal.{u}} :
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ H_ κ → powerset x ∈ H_ κ) ↔ κ.IsStrongPrelimit := by
  refine ⟨fun hpow μ hμ ↦ ?_, fun hpre x hx ↦ ?_⟩
  · have hx : μ.ord.toZFSet ∈ H_ κ := by simp [hμ]
    simpa using card_lt_of_mem_hereditarilyLt (hpow hx)
  · have hκ0 : κ ≠ 0 := (zero_le.trans_lt (mem_hereditarilyLt_iff.1 hx)).ne'
    have hinf : Cardinal.aleph0 ≤ κ := (Cardinal.IsStrongLimit.mk hκ0 hpre).aleph0_le
    rw [mem_hereditarilyLt_iff, transitiveClosure_powerset]
    refine card_union_le.trans_lt (Cardinal.add_lt_of_lt hinf ?_ (mem_hereditarilyLt_iff.1 hx))
    rw [card_powerset]
    exact hpre (card_lt_of_mem_hereditarilyLt hx)

/-- For every strong limit cardinal `κ` (which automatically satisfies `ℵ₀ ≤ κ` via
`Cardinal.IsStrongLimit.aleph0_le`), `H_ κ` is closed under powersets. -/
theorem _root_.Cardinal.IsStrongLimit.powerset_mem_hereditarilyLt {κ : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) {x : ZFSet.{u}} (hx : x ∈ H_ κ) : powerset x ∈ H_ κ :=
  powerset_mem_hereditarilyLt_iff_isStrongPrelimit.2 hκ.isStrongPrelimit hx

/-- For any infinite cardinal `κ ≥ ℵ₀`, `H_ κ` is closed under powersets if and only if `κ` is a
strong limit cardinal. -/
theorem powerset_mem_hereditarilyLt_iff_isStrongLimit {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) :
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ H_ κ → powerset x ∈ H_ κ) ↔ κ.IsStrongLimit := by
  rw [powerset_mem_hereditarilyLt_iff_isStrongPrelimit, Cardinal.isStrongLimit_iff]
  exact (and_iff_right (Cardinal.aleph0_pos.trans_le hκ).ne').symm

end RegularAndStrongLimit

section Cardinality

/-- For every infinite cardinal `κ ≥ ℵ₀`, the cardinality of `H_ κ` equals
`⨆ μ : Set.Iio κ, 2 ^ μ.1`. -/
theorem card_hereditarilyLt {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    (H_ κ).card = ⨆ μ : Set.Iio κ, (2 : Cardinal.{u}) ^ μ.val := by
  classical
  set Λ : Cardinal.{u} := ⨆ μ : Set.Iio κ, (2 : Cardinal.{u}) ^ μ.val
  have hΛ_ge : ∀ μ < κ, (2 : Cardinal.{u}) ^ μ ≤ Λ := fun μ hμ ↦
    le_ciSup (f := fun ν : Set.Iio κ ↦ (2 : Cardinal.{u}) ^ ν.val)
      Cardinal.bddAbove_of_small ⟨μ, hμ⟩
  have hκΛ : κ ≤ Λ := by
    by_contra! hlt
    exact (Cardinal.cantor Λ).not_ge (hΛ_ge Λ hlt)
  have hΛ0 : Cardinal.aleph0 ≤ Λ := hκ.trans hκΛ
  refine le_antisymm ?_ ?_
  · let Dom : κ.ord.ToType → Type u := fun i ↦ (i.toOrd : Ordinal.{u}).ToType
    let W := Σ i : κ.ord.ToType, Dom i × Set (Dom i × Dom i)
    have hcongr : ∀ (w₁ w₂ : W)
        (wf₁ : WellFounded (fun a b : Dom w₁.1 ↦ (a, b) ∈ w₁.2.2))
        (wf₂ : WellFounded (fun a b : Dom w₂.1 ↦ (a, b) ∈ w₂.2.2)),
        w₁ = w₂ →
          @mostowskiCollapse.{u, u} (Dom w₁.1) (fun a b ↦ (a, b) ∈ w₁.2.2) wf₁
            inferInstance w₁.2.1 =
          @mostowskiCollapse.{u, u} (Dom w₂.1) (fun a b ↦ (a, b) ∈ w₂.2.2) wf₂
            inferInstance w₂.2.1 := by
      rintro w _ _ _ rfl
      rfl
    have hcard_code : ∀ y : Shrink.{u} (H_ κ),
        ∃ w : W,
          ∃ wf : WellFounded (fun a b : Dom w.1 ↦ (a, b) ∈ w.2.2),
            ((equivShrink (H_ κ)).symm y).val =
              @mostowskiCollapse.{u, u} (Dom w.1) (fun a b ↦ (a, b) ∈ w.2.2) wf
                inferInstance w.2.1 := by
      intro y
      let x : ZFSet.{u} := ((equivShrink (H_ κ)).symm y).val
      have hx : x ∈ H_ κ := ((equivShrink (H_ κ)).symm y).property
      let T : ZFSet.{u} := ({x} : ZFSet.{u}).transitiveClosure
      have hxT : x ∈ T := by
        change x ∈ ({x} : ZFSet.{u}).transitiveClosure
        rw [transitiveClosure_singleton]
        exact mem_insert x x.transitiveClosure
      have hT_lt : T.card.ord < κ.ord :=
        Cardinal.ord_lt_ord.2 (mem_hereditarilyLt_iff.1 (singleton_mem_hereditarilyLt hκ hx))
      let i : κ.ord.ToType := Ordinal.ToType.mk ⟨T.card.ord, hT_lt⟩
      have hord_i : (i.toOrd : Ordinal.{u}) = T.card.ord :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨T.card.ord, hT_lt⟩)
      have hmk_eq : Cardinal.mk (Dom i) = Cardinal.mk (Shrink.{u} T) := by
        change Cardinal.mk (i.toOrd : Ordinal.{u}).ToType = T.card
        rw [Cardinal.mk_toType, hord_i, Cardinal.card_ord]
      obtain ⟨e0⟩ := Cardinal.eq.1 hmk_eq
      let σ : Dom i ≃ T := e0.trans (equivShrink T).symm
      let p : Dom i := σ.symm ⟨x, hxT⟩
      let S : Set (Dom i × Dom i) := {q | (σ q.1 : ZFSet.{u}) ∈ (σ q.2 : ZFSet.{u})}
      let r : Dom i → Dom i → Prop := fun a b ↦ (a, b) ∈ S
      have hwf : WellFounded r :=
        InvImage.wf (fun a : Dom i ↦ (σ a : ZFSet.{u})) mem_wf
      let iso : r ≃r Subrel (· ∈ ·) (· ∈ T) :=
        { toEquiv := σ
          map_rel_iff' := Iff.rfl }
      have hcollapse := (@eq_and_set_eq_mostowskiCollapseSet_of_relIso.{u, u}
        (Dom i) r hwf inferInstance T (isTransitive_transitiveClosure {x}) iso).2 p
      have heval : ((iso p : T) : ZFSet.{u}) = x := by
        change (σ (σ.symm ⟨x, hxT⟩) : ZFSet.{u}) = x
        simp
      exact ⟨⟨i, p, S⟩, hwf, heval.symm.trans hcollapse⟩
    choose g hg using hcard_code
    have hinj : Function.Injective g := by
      intro y₁ y₂ hgy
      obtain ⟨wf₁, hy₁⟩ := hg y₁
      obtain ⟨wf₂, hy₂⟩ := hg y₂
      have hx_eq : ((equivShrink (H_ κ)).symm y₁).val = ((equivShrink (H_ κ)).symm y₂).val := by
        rw [hy₁, hy₂]
        exact hcongr (g y₁) (g y₂) wf₁ wf₂ hgy
      exact (equivShrink (H_ κ)).symm.injective (Subtype.ext hx_eq)
    have hle_W : (H_ κ).card ≤ Cardinal.mk W := Cardinal.mk_le_of_injective hinj
    refine hle_W.trans ?_
    rw [Cardinal.mk_sigma]
    have hterm : ∀ i : κ.ord.ToType, Cardinal.mk (Dom i × Set (Dom i × Dom i)) ≤ Λ := by
      intro i
      set o : Ordinal.{u} := i.toOrd.val
      have ho : o < κ.ord := i.toOrd.property
      have hμ : o.card < κ := Cardinal.lt_ord.1 ho
      have hcard_dom : Cardinal.mk (Dom i) = o.card := Cardinal.mk_toType o
      rw [Cardinal.mk_prod, Cardinal.mk_set, Cardinal.mk_prod]
      simp only [Cardinal.lift_id, hcard_dom]
      rcases lt_or_ge o.card Cardinal.aleph0 with hfin | hinf
      · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
        rw [hn]
        have h1 : (n : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
        have h2 : (2 : Cardinal.{u}) ^ ((n : Cardinal.{u}) * n) < Cardinal.aleph0 := by
          have hnn : (n : Cardinal.{u}) * n = ((n * n : ℕ) : Cardinal.{u}) :=
            (Nat.cast_mul n n).symm
          rw [hnn, Cardinal.power_natCast]
          exact mod_cast Cardinal.natCast_lt_aleph0
        exact (Cardinal.mul_lt_aleph0 h1 h2).le.trans hΛ0
      · rw [Cardinal.mul_eq_self hinf]
        have h2inf : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ o.card :=
          hinf.trans (Cardinal.cantor o.card).le
        calc o.card * (2 : Cardinal.{u}) ^ o.card
            ≤ (2 : Cardinal.{u}) ^ o.card * (2 : Cardinal.{u}) ^ o.card :=
              mul_le_mul' (Cardinal.cantor o.card).le le_rfl
          _ = (2 : Cardinal.{u}) ^ o.card := Cardinal.mul_eq_self h2inf
          _ ≤ Λ := hΛ_ge o.card hμ
    have hdom : Cardinal.mk κ.ord.ToType ≤ Λ := by
      rw [Cardinal.mk_toType, Cardinal.card_ord]
      exact hκΛ
    calc (Cardinal.sum fun i : κ.ord.ToType ↦ Cardinal.mk (Dom i × Set (Dom i × Dom i)))
        ≤ Cardinal.sum fun _ : κ.ord.ToType ↦ Λ := Cardinal.sum_le_sum _ _ hterm
      _ = Cardinal.mk κ.ord.ToType * Λ := by simp
      _ ≤ Λ * Λ := mul_le_mul' hdom le_rfl
      _ = Λ := Cardinal.mul_eq_self hΛ0
  · refine ciSup_le' fun μ ↦ ?_
    have hsub : powerset μ.val.ord.toZFSet ⊆ H_ κ := by
      intro A hA
      have htc : A.transitiveClosure ⊆ μ.val.ord.toZFSet :=
        (transitiveClosure_subset_iff (isOrdinal_toZFSet _).isTransitive).2 (mem_powerset.1 hA)
      refine mem_hereditarilyLt_iff.2 ((card_mono htc).trans_lt ?_)
      rw [Ordinal.card_toZFSet, Cardinal.card_ord]
      exact μ.property
    simpa using card_mono hsub

/-- The set `H_ ℵ₀` of hereditarily finite sets coincides with stage `V_ ω` of the von Neumann
cumulative hierarchy. -/
@[simp]
theorem hereditarilyLt_aleph0 :
    H_ (Cardinal.aleph0 : Cardinal.{u}) = V_ Ordinal.omega0 := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h := hereditarilyLt_subset_vonNeumann_ord Cardinal.aleph0 hx
    rwa [Cardinal.ord_aleph0] at h
  · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (mem_vonNeumann.1 hx)
    have hsub : x.transitiveClosure ⊆ V_ (k : Ordinal.{u}) :=
      (transitiveClosure_subset_iff (isTransitive_vonNeumann _)).2
        (hk ▸ subset_vonNeumann_self x)
    refine mem_hereditarilyLt_iff.2 ((card_mono hsub).trans_lt ?_)
    rw [card_vonNeumann, Cardinal.preBeth_natCast]
    exact Cardinal.natCast_lt_aleph0

/-- Stage `V_ ω` has cardinality `ℵ₀`. -/
@[simp]
theorem card_vonNeumann_omega0 :
    (V_ (Ordinal.omega0 : Ordinal.{u})).card = Cardinal.aleph0 := by
  rw [card_vonNeumann, Cardinal.preBeth_omega]

/-- The set `H_ ℵ₀` of hereditarily finite sets has cardinality `ℵ₀`. -/
theorem card_hereditarilyLt_aleph0 :
    (H_ (Cardinal.aleph0 : Cardinal.{u})).card = Cardinal.aleph0 := by
  simp

/-- Every Ackermann code `ackermann n` belongs to `H_ ℵ₀`. -/
theorem ackermann_mem_hereditarilyLt_aleph0 (n : ℕ) :
    ackermann.{u} n ∈ H_ (Cardinal.aleph0 : Cardinal.{u}) := by
  rw [hereditarilyLt_aleph0]
  exact ackermann_mem_vonNeumann_omega0 n

/-- Canonical bijection `ℕ ≃ H_ ℵ₀` given by Ackermann's binary coding map. -/
noncomputable def ackermannHereditarilyLtAleph0Equiv :
    ℕ ≃ H_ (Cardinal.aleph0 : Cardinal.{u}) where
  toFun n := ⟨ackermann.{u} n, ackermann_mem_hereditarilyLt_aleph0 n⟩
  invFun x := ackermannEquiv.{u}.symm ⟨x.val, hereditarilyLt_aleph0.{u} ▸ x.property⟩
  left_inv n := ackermannEquiv_symm_ackermann n
  right_inv x := Subtype.ext
    (ackermann_ackermannEquiv_symm ⟨x.val, hereditarilyLt_aleph0.{u} ▸ x.property⟩)

/-- Definitional characterization of `ackermannHereditarilyLtAleph0Equiv`. -/
theorem ackermannHereditarilyLtAleph0Equiv_def :
    ackermannHereditarilyLtAleph0Equiv.{u} =
      { toFun := fun n ↦ ⟨ackermann.{u} n, ackermann_mem_hereditarilyLt_aleph0 n⟩
        invFun := fun x ↦ ackermannEquiv.{u}.symm ⟨x.val, hereditarilyLt_aleph0.{u} ▸ x.property⟩
        left_inv := fun n ↦ ackermannEquiv_symm_ackermann n
        right_inv := fun x ↦ Subtype.ext
          (ackermann_ackermannEquiv_symm ⟨x.val, hereditarilyLt_aleph0.{u} ▸ x.property⟩) } := by
  rfl

/-- Evaluating `ackermannHereditarilyLtAleph0Equiv` at `n : ℕ` produces `ackermann n` as an element
of `H_ ℵ₀`. -/
theorem ackermannHereditarilyLtAleph0Equiv_apply (n : ℕ) :
    ackermannHereditarilyLtAleph0Equiv.{u} n =
      ⟨ackermann.{u} n, ackermann_mem_hereditarilyLt_aleph0 n⟩ := by
  rfl

/-- Coercing `ackermannHereditarilyLtAleph0Equiv n` to `ZFSet` yields `ackermann n`. -/
@[simp]
theorem ackermannHereditarilyLtAleph0Equiv_apply_coe (n : ℕ) :
    (ackermannHereditarilyLtAleph0Equiv.{u} n : ZFSet.{u}) = ackermann.{u} n := by
  rfl

/-- Applying `ackermann` to `ackermannHereditarilyLtAleph0Equiv.symm x` recovers `x`. -/
@[simp]
theorem ackermann_ackermannHereditarilyLtAleph0Equiv_symm
    (x : H_ (Cardinal.aleph0 : Cardinal.{u})) :
    ackermann.{u} (ackermannHereditarilyLtAleph0Equiv.{u}.symm x) = x := by
  rw [← ackermannHereditarilyLtAleph0Equiv_apply_coe, Equiv.apply_symm_apply]

/-- Inverse evaluation of `ackermannHereditarilyLtAleph0Equiv` on `ackermann n`. -/
@[simp]
theorem ackermannHereditarilyLtAleph0Equiv_symm_ackermann (n : ℕ)
    {h : ackermann.{u} n ∈ H_ (Cardinal.aleph0 : Cardinal.{u})} :
    ackermannHereditarilyLtAleph0Equiv.{u}.symm ⟨ackermann.{u} n, h⟩ = n :=
  ackermannHereditarilyLtAleph0Equiv.{u}.symm_apply_eq.2 rfl

/-- For every infinite cardinal `μ ≥ ℵ₀`, `(H_ (Order.succ μ)).card = 2 ^ μ`. -/
theorem card_hereditarilyLt_succ {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) :
    (H_ (Order.succ μ)).card = 2 ^ μ := by
  rw [card_hereditarilyLt (hμ.trans (Order.le_succ μ))]
  refine le_antisymm
    (ciSup_le' fun ν ↦ Cardinal.power_le_power_left two_ne_zero (Order.lt_succ_iff.1 ν.property)) ?_
  exact le_ciSup Cardinal.bddAbove_of_small (⟨μ, Order.lt_succ μ⟩ : Set.Iio (Order.succ μ))

/-- The set `H_ ℵ₁` of hereditarily countable sets has cardinality `Cardinal.continuum` (`2 ^ ℵ₀`).
-/
theorem card_hereditarilyLt_aleph_one :
    (H_ (Cardinal.aleph 1 : Cardinal.{u})).card = Cardinal.continuum := by
  rw [← Cardinal.succ_aleph0, card_hereditarilyLt_succ le_rfl, Cardinal.two_power_aleph0]

/-- Every hereditarily countable set `x ∈ H_ ℵ₁` has countable ordinal rank `x.rank < ω₁`. -/
theorem rank_lt_omega_one_of_mem_hereditarilyLt_aleph_one {x : ZFSet.{u}}
    (hx : x ∈ H_ (Cardinal.aleph 1)) : x.rank < Ordinal.omega 1 := by
  have h := rank_lt_ord_of_mem_hereditarilyLt hx
  rwa [Cardinal.ord_aleph] at h

/-- Every countable subset `K ⊆ H_ ℵ₁` has ordinal ranks strictly bounded below a single countable
ordinal `β < ω₁`. -/
theorem exists_lt_omega_one_forall_rank_lt_of_countable_subset_hereditarilyLt_aleph_one
    {K : Set ZFSet.{u}} (hK : K.Countable)
    (hsub : K ⊆ (H_ (Cardinal.aleph 1) : Set ZFSet.{u})) :
    ∃ β < Ordinal.omega 1, ∀ x ∈ K, x.rank < β :=
  hK.exists_lt_omega_one_forall_lt fun _ hx ↦
    rank_lt_omega_one_of_mem_hereditarilyLt_aleph_one (hsub hx)

/-- Every countable subset `K ⊆ H_ ℵ₁` satisfies `TauCeti.BoundedRankOn ZFSet.rank K`. -/
theorem boundedRankOn_of_countable_subset_hereditarilyLt_aleph_one
    {K : Set ZFSet.{u}} (hK : K.Countable)
    (hsub : K ⊆ (H_ (Cardinal.aleph 1) : Set ZFSet.{u})) :
    TauCeti.BoundedRankOn ZFSet.rank K :=
  TauCeti.boundedRankOn_iff.2
    (exists_lt_omega_one_forall_rank_lt_of_countable_subset_hereditarilyLt_aleph_one hK hsub)

/-- For every strong limit cardinal `κ` (which is infinite via
`Cardinal.IsStrongLimit.aleph0_le`), `(H_ κ).card = κ`. -/
theorem _root_.Cardinal.IsStrongLimit.card_hereditarilyLt {κ : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) : (H_ κ).card = κ := by
  rw [ZFSet.card_hereditarilyLt hκ.aleph0_le]
  refine le_antisymm (ciSup_le' fun μ ↦ (hκ.isStrongPrelimit μ.property).le) ?_
  by_contra! hlt
  exact (Cardinal.cantor _).not_ge
    (le_ciSup (f := fun μ : Set.Iio κ ↦ (2 : Cardinal.{u}) ^ μ.val)
      Cardinal.bddAbove_of_small ⟨_, hlt⟩)

end Cardinality

section CoincidenceWithVonNeumann

/-- Exact coincidence criterion for all cardinals `κ` (zero, finite, or infinite):
`H_ κ = V_ κ.ord` if and only if `Cardinal.preBeth α < κ` for every `α < κ.ord`. -/
theorem hereditarilyLt_eq_vonNeumann_ord_iff {κ : Cardinal.{u}} :
    H_ κ = V_ κ.ord ↔ ∀ α < κ.ord, Cardinal.preBeth α < κ := by
  rw [subset_antisymm_iff, and_iff_right (hereditarilyLt_subset_vonNeumann_ord κ)]
  refine ⟨fun h α hα ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : V_ α ∈ H_ κ := h (vonNeumann_mem_of_lt hα)
    rw [mem_hereditarilyLt_iff, transitiveClosure_vonNeumann, card_vonNeumann] at hmem
    exact hmem
  · have hrank : x.rank < κ.ord := mem_vonNeumann.1 hx
    have hsub : x.transitiveClosure ⊆ V_ x.rank :=
      (transitiveClosure_subset_iff (isTransitive_vonNeumann x.rank)).2 (subset_vonNeumann_self x)
    refine mem_hereditarilyLt_iff.2 ((card_mono hsub).trans_lt ?_)
    rw [card_vonNeumann]
    exact h x.rank hrank

private lemma le_ackermannTower_pred {n : ℕ} (hn : 4 ≤ n) : n ≤ ackermannTower (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · obtain rfl : m = 3 := by omega
      decide
    · have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hm1, ackermannTower_succ]
      exact (Nat.succ_le_of_lt m.lt_two_pow_self).trans (Nat.pow_le_pow_right (by omega) (ih hm))

/-- For a finite cardinal `n : ℕ`, `H_ n = V_ n` if and only if `n ≤ 3`. -/
theorem hereditarilyLt_natCast_eq_vonNeumann_iff {n : ℕ} :
    H_ (n : Cardinal.{u}) = V_ (n : Ordinal.{u}) ↔ n ≤ 3 := by
  have hord : (n : Cardinal.{u}).ord = (n : Ordinal.{u}) := Cardinal.ord_natCast n
  rw [← hord, hereditarilyLt_eq_vonNeumann_ord_iff, hord]
  refine ⟨fun h ↦ ?_, fun hn α hα ↦ ?_⟩
  · by_contra! hn
    have hk_lt : ((n - 1 : ℕ) : Ordinal.{u}) < (n : Ordinal.{u}) :=
      Nat.cast_lt.2 (by omega)
    have hlt := h ((n - 1 : ℕ) : Ordinal.{u}) hk_lt
    rw [Cardinal.preBeth_natCast, ← ackermannTower_eq_iterate, Nat.cast_lt] at hlt
    exact (le_ackermannTower_pred hn).not_gt hlt
  · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (hα.trans (Ordinal.natCast_lt_omega0 n))
    subst hk
    have hkn : k < n := Nat.cast_lt.1 hα
    rw [Cardinal.preBeth_natCast, ← ackermannTower_eq_iterate, Nat.cast_lt]
    rcases k with _ | _ | _ | k
    · exact Nat.zero_lt_of_lt hkn
    · rw [ackermannTower_one]
      omega
    · rw [ackermannTower_two]
      omega
    · omega

/-- Explicit separation witness at `n = 4`: `V_ 3` belongs to `V_ 4` (since `rank (V_ 3) = 3 < 4`)
but does not belong to `H_ 4` (since `(V_ 3).card = 4`). -/
theorem vonNeumann_three_mem_vonNeumann_four_and_not_mem_hereditarilyLt_four :
    (V_ 3 : ZFSet.{u}) ∈ V_ 4 ∧ (V_ 3 : ZFSet.{u}) ∉ H_ 4 := by
  refine ⟨vonNeumann_mem_vonNeumann_iff.2 ?_, fun h ↦ ?_⟩
  · exact mod_cast (by decide : (3 : ℕ) < 4)
  · rw [mem_hereditarilyLt_iff, transitiveClosure_vonNeumann, card_vonNeumann] at h
    have h3 : (3 : Ordinal.{u}) = ((3 : ℕ) : Ordinal.{u}) := rfl
    have h4 : (4 : Cardinal.{u}) = ((4 : ℕ) : Cardinal.{u}) := rfl
    rw [h3, h4, Cardinal.preBeth_natCast, ← ackermannTower_eq_iterate, Nat.cast_lt] at h
    exact (by decide : ¬ ackermannTower 3 < 4) h

/-- Explicit separation witness at `n = 4`: the nested singleton `{{{∅}}}` belongs to `H_ 4`
(its transitive closure `{∅, {∅}, {{∅}}}` has cardinality `3 < 4`) but does not belong to `V_ 3`
(its rank is `3`). -/
theorem iteratedSingleton_three_mem_hereditarilyLt_four_and_not_mem_vonNeumann_three :
    ({{{(∅ : ZFSet.{u})}}} : ZFSet.{u}) ∈ H_ 4 ∧
      ({{{(∅ : ZFSet.{u})}}} : ZFSet.{u}) ∉ V_ 3 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_hereditarilyLt_iff, transitiveClosure_singleton,
      transitiveClosure_singleton_singleton_empty]
    let a : ZFSet.{u} := ∅
    let b : ZFSet.{u} := {a}
    let c : ZFSet.{u} := {b}
    have hle : (insert c {a, b} : ZFSet.{u}).card ≤ ((3 : ℕ) : Cardinal.{u}) := by
      calc (insert c {a, b} : ZFSet.{u}).card
          ≤ ({a, b} : ZFSet.{u}).card + 1 := card_insert_le
        _ ≤ ({b} : ZFSet.{u}).card + 1 + 1 := add_le_add_left card_insert_le 1
        _ = ((3 : ℕ) : Cardinal.{u}) := by
            rw [card_singleton]
            exact mod_cast (rfl : 1 + 1 + 1 = 3)
    have hlt34 : ((3 : ℕ) : Cardinal.{u}) < (4 : Cardinal.{u}) :=
      mod_cast (by decide : (3 : ℕ) < 4)
    exact hle.trans_lt hlt34
  · rw [mem_vonNeumann, rank_singleton, rank_singleton, rank_singleton, rank_empty] at h
    have hrank : Order.succ (Order.succ (Order.succ (0 : Ordinal.{u}))) = (3 : Ordinal.{u}) := by
      simp only [Order.succ_eq_add_one, zero_add]
      exact mod_cast (rfl : 1 + 1 + 1 = 3)
    rw [hrank] at h
    exact lt_irrefl (3 : Ordinal.{u}) h

/-- For an infinite cardinal `κ ≥ ℵ₀`, `H_ κ = V_ κ.ord` if and only if
`Cardinal.preBeth κ.ord = κ`. -/
theorem hereditarilyLt_eq_vonNeumann_ord_iff_preBeth {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) :
    H_ κ = V_ κ.ord ↔ Cardinal.preBeth κ.ord = κ := by
  rw [hereditarilyLt_eq_vonNeumann_ord_iff]
  refine ⟨fun h ↦ le_antisymm ?_ (Cardinal.le_preBeth_ord κ), fun heq α hα ↦ ?_⟩
  · rw [Cardinal.preBeth_limit (Cardinal.isSuccLimit_ord hκ).isSuccPrelimit]
    exact ciSup_le' fun α ↦ (h α.val α.property).le
  · exact heq ▸ Cardinal.preBeth_strictMono hα

/-- For every strongly inaccessible cardinal `κ`, `H_ κ = V_ κ.ord`. -/
theorem _root_.Cardinal.IsInaccessible.hereditarilyLt_eq_vonNeumann_ord {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : H_ κ = V_ κ.ord :=
  (hereditarilyLt_eq_vonNeumann_ord_iff_preBeth hκ.aleph0_lt.le).2 hκ.preBeth_ord

/-- Lifting one universe level identifies `H_ Cardinal.univ.{u, u + 1}` with
`V_ Ordinal.univ.{u, u + 1}`. -/
@[simp]
theorem hereditarilyLt_univ :
    H_ Cardinal.univ.{u, u + 1} = V_ Ordinal.univ.{u, u + 1} := by
  simpa using Cardinal.IsInaccessible.univ.hereditarilyLt_eq_vonNeumann_ord

/-- Non-vacuity and non-tautology witness on `ZFSet.{u}`: `∅ ∈ H_ ℵ₀` while `V_ ω ∉ H_ ℵ₀`. -/
theorem exists_mem_hereditarilyLt_and_exists_not_mem :
    (∃ x : ZFSet.{u}, x ∈ H_ Cardinal.aleph0) ∧
      (∃ x : ZFSet.{u}, x ∉ H_ Cardinal.aleph0) :=
  ⟨⟨∅, empty_mem_hereditarilyLt le_rfl⟩,
    ⟨V_ Ordinal.omega0, fun h ↦
      mem_irrefl (V_ (Ordinal.omega0 : Ordinal.{u})) (hereditarilyLt_aleph0.{u} ▸ h)⟩⟩

end CoincidenceWithVonNeumann

end ZFSet

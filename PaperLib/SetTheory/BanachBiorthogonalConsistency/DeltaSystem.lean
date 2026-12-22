module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Aleph

import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Shanin's Uncountable Delta-System Lemma

This module develops uncountability pigeonhole principles, Zorn-based maximal pairwise disjoint
extraction, and Shanin's uncountable `Δ`-system (sunflower) root lemma for finite sets over
arbitrary ground types, building directly on `PaperLib.Sunflower.IsSunflowerWithCore` and
`PaperLib.Sunflower.IsSunflower` from `PaperLib.Combinatorics.SetFamily.Sunflower` and `ω₁`-rank
cardinality estimates from `TauCeti.SetTheory.Cardinal.AlephOne`:

1. **Uncountability pigeonhole and `ℵ₁`-subset extraction**:
   a countable bounded or indexed union is uncountable only if some constituent is uncountable,
   any map from an uncountable set into a countable or finite codomain has an uncountable fiber,
   and every uncountable set contains a subset of exact cardinality `ℵ₁`.
2. **Zorn disjoint extraction and Shanin's uncountable `Δ`-system lemma on `Finset`**:
   if an uncountable family of nonempty finite sets has countable point-containers `{A ∈ 𝒮 | x ∈ A}`
   for all `x`, Zorn's lemma extracts an uncountable pairwise disjoint subfamily (a sunflower with
   core `∅`). Induction on uniform set size `k` then yields an uncountable sunflower inside any
   uncountable `k`-uniform family, countable-fiber stratification over `ℕ` extends this to arbitrary
   uncountable `Finset` families (together with `ℵ₁`-sized subfamilies), and preimage selection
   yields uncountable constant-intersection subfamilies for arbitrary maps `F : ι → Finset α`.
3. **Decidability-free finite-subset formulations and nontrivial `ω₁`-witnesses**:
   lifting via `Set.Finite.toFinset` and coercion transfer `iff`s eliminates `[DecidableEq α]` for
   families in `Set (Set α)` and indexed maps `F : ι → Set α` with finite values. Over the
   `[Nontrivial]` ground sum `ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})`, we construct an explicit
   `ℵ₁`-sized `2`-uniform sunflower `Finset.omegaOneSunflower` with nonempty core `{Sum.inl 0}` and
   an explicit uncountable `2`-uniform family `Finset.omegaOneNonSunflower` that fails to be a
   sunflower prior to passing to an uncountable subfamily.

## Main declarations

- `Set.exists_uncountable_mem_of_not_countable_biUnion`,
  `Set.exists_uncountable_of_not_countable_iUnion`,
  `Set.exists_uncountable_fiber_of_countable`,
  `Set.exists_uncountable_fiber_of_finite`,
  `Set.exists_mk_eq_aleph_one_subset_of_not_countable`: uncountability pigeonhole principles and
  `ℵ₁`-subset extraction.
- `Set.IsSunflowerWithCore.image_finset_insert`, `Set.IsSunflower.image_finset_insert`,
  `Set.IsSunflowerWithCore.image_set_insert`, `Set.IsSunflower.image_set_insert`,
  `Finset.isSunflowerWithCore_image_coe_iff`, `Finset.isSunflower_image_coe_iff`: point-insertion
  lifting and `Finset`-to-`Set` coercion transfer `iff`s for sunflowers.
- `Finset.exists_uncountable_pairwiseDisjoint_of_countable_mem`,
  `Finset.exists_uncountable_isSunflowerWithCore_of_card_eq`,
  `Finset.exists_uncountable_isSunflowerWithCore`,
  `Finset.exists_uncountable_isSunflower`,
  `Finset.exists_mk_eq_aleph_one_isSunflowerWithCore`: Zorn disjoint extraction and Shanin's
  uncountable `Δ`-system root lemma on `Finset α`.
- `Finset.exists_uncountable_pairwise_inter_eq`,
  `Finset.exists_mk_eq_aleph_one_pairwise_inter_eq`: indexed uncountable and `ℵ₁`-sized `Finset`
  families with constant pairwise intersection.
- `Set.exists_uncountable_pairwiseDisjoint_of_finite_of_countable_mem`,
  `Set.exists_uncountable_isSunflowerWithCore_of_ncard_eq`,
  `Set.exists_uncountable_isSunflowerWithCore_of_ncard_eq`,
  `Set.exists_uncountable_isSunflowerWithCore_of_finite`,
  `Set.exists_uncountable_isSunflower_of_finite`,
  `Set.exists_mk_eq_aleph_one_isSunflowerWithCore_of_finite`,
  `Set.exists_uncountable_pairwise_inter_eq_of_finite`,
  `Set.exists_mk_eq_aleph_one_pairwise_inter_eq_of_finite`: `[DecidableEq α]`-free finite-subset
  and indexed `Δ`-system theorems on `Set α`.
- `Finset.omegaOnePetal`, `Finset.omegaOnePetal_def`, `Finset.mem_omegaOnePetal`,
  `Finset.card_omegaOnePetal`, `Finset.omegaOnePetal_injective`,
  `Finset.omegaOneSunflower`, `Finset.omegaOneSunflower_def`, `Finset.mem_omegaOneSunflower`,
  `Finset.not_countable_omegaOneSunflower`, `Finset.mk_omegaOneSunflower`,
  `Finset.isSunflowerWithCore_omegaOneSunflower`,
  `Finset.omegaOneNonSunflower`, `Finset.omegaOneNonSunflower_def`,
  `Finset.mem_omegaOneNonSunflower`, `Finset.card_eq_two_of_mem_omegaOneNonSunflower`,
  `Finset.not_countable_omegaOneNonSunflower`, `Finset.not_isSunflower_omegaOneNonSunflower`,
  `Finset.exists_nontrivial_uncountable_sunflower_and_nonSunflower`,
  `Set.exists_nontrivial_uncountable_finite_sunflower_and_nonSunflower`: concrete `[Nontrivial]`
  positive and negative `ω₁`-indexed sunflower witnesses.
-/

public section

open PaperLib

universe u

namespace Set

section Pigeonhole

/-- If a bounded union `⋃ i ∈ t, f i` over a countable index set `t` is uncountable, then at least
one member `f i` with `i ∈ t` is uncountable. -/
theorem exists_uncountable_mem_of_not_countable_biUnion {ι α : Type*} {t : Set ι}
    {f : ι → Set α} (ht : t.Countable) (hs : ¬ (⋃ i ∈ t, f i).Countable) :
    ∃ i ∈ t, ¬ (f i).Countable := by
  by_contra! hall
  exact hs (ht.biUnion hall)

/-- If an indexed union `⋃ i, f i` over a countable type `ι` is uncountable, then at least one
fiber `f i` is uncountable. -/
theorem exists_uncountable_of_not_countable_iUnion {ι α : Type*} [Countable ι] {f : ι → Set α}
    (hs : ¬ (⋃ i, f i).Countable) : ∃ i : ι, ¬ (f i).Countable := by
  by_contra! hall
  exact hs (countable_iUnion hall)

/-- **Uncountable Pigeonhole Principle (Countable Codomain)**: any map `f : α → β` from an
uncountable subset `s ⊆ α` into a countable type `β` admits an uncountable fiber
`{a ∈ s | f a = b}`. -/
theorem exists_uncountable_fiber_of_countable {α β : Type*} [Countable β] {s : Set α}
    (hs : ¬ s.Countable) (f : α → β) : ∃ b : β, ¬ {a ∈ s | f a = b}.Countable := by
  refine exists_uncountable_of_not_countable_iUnion fun hcov ↦ hs (hcov.mono fun a ha ↦ ?_)
  exact mem_iUnion.mpr ⟨f a, ha, rfl⟩

/-- **Uncountable Pigeonhole Principle (Finite Codomain)**: any map `f : α → β` from an uncountable
subset `s ⊆ α` into a finite type `β` admits an uncountable fiber `{a ∈ s | f a = b}`. -/
theorem exists_uncountable_fiber_of_finite {α β : Type*} [Finite β] {s : Set α}
    (hs : ¬ s.Countable) (f : α → β) : ∃ b : β, ¬ {a ∈ s | f a = b}.Countable :=
  exists_uncountable_fiber_of_countable hs f

/-- Every uncountable subset `s` of a type `α` contains an uncountable subset `t ⊆ s` of exact
cardinality `ℵ₁`. -/
theorem exists_mk_eq_aleph_one_subset_of_not_countable {α : Type u} {s : Set α}
    (hs : ¬ s.Countable) : ∃ t ⊆ s, Cardinal.mk t = Cardinal.aleph 1 ∧ ¬ t.Countable := by
  have hlt : Cardinal.aleph0 < Cardinal.mk s :=
    not_le.mp (mt Cardinal.le_aleph0_iff_set_countable.mp hs)
  obtain ⟨t, hts, ht_mk⟩ :=
    Cardinal.le_mk_iff_exists_subset.mp (Cardinal.aleph_one_le_iff.mpr hlt)
  refine ⟨t, hts, ht_mk, fun ht_cnt ↦ ?_⟩
  have hle : Cardinal.mk t ≤ Cardinal.aleph0 := ht_cnt.le_aleph0
  rw [ht_mk] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

end Pigeonhole

section PointInsertionSet

/-- Inserting an element `a` into every member of an arbitrary family `𝒯 : Set (Finset α)` that is
a sunflower with core `r` yields a sunflower with core `insert a r`. -/
theorem IsSunflowerWithCore.image_finset_insert {α : Type*} [DecidableEq α] {a : α}
    {𝒯 : Set (Finset α)} {r : Finset α} (h𝒯 : Sunflower.IsSunflowerWithCore r 𝒯) :
    Sunflower.IsSunflowerWithCore (insert a r) (insert a '' 𝒯) := by
  have hsup : Sunflower.IsSunflowerWithCore ({a} ⊔ r) ((({a} : Finset α) ⊔ ·) '' 𝒯) :=
    h𝒯.image_sup_left {a}
  have hfn : (({a} : Finset α) ⊔ ·) = insert a :=
    funext fun B ↦ Finset.singleton_union a B
  have hcore : ({a} : Finset α) ⊔ r = insert a r := Finset.singleton_union a r
  rwa [hfn, hcore] at hsup

/-- Inserting an element `a` into every member of an arbitrary `Set (Finset α)` sunflower preserves
the sunflower property. -/
theorem IsSunflower.image_finset_insert {α : Type*} [DecidableEq α] {a : α}
    {𝒯 : Set (Finset α)} (h𝒯 : Sunflower.IsSunflower 𝒯) :
    Sunflower.IsSunflower (insert a '' 𝒯) := by
  obtain ⟨r, hr⟩ := Sunflower.isSunflower_iff.mp h𝒯
  exact Sunflower.isSunflower_iff.mpr ⟨insert a r, Sunflower.isSunflowerWithCore_iff.mp
    (IsSunflowerWithCore.image_finset_insert (Sunflower.isSunflowerWithCore_iff.mpr hr))⟩

/-- Inserting an element `a` into every member of a family `𝒯 : Set (Set α)` that is a sunflower
with core `r` yields a sunflower with core `insert a r`. -/
theorem IsSunflowerWithCore.image_set_insert {α : Type*} {a : α} {𝒯 : Set (Set α)} {r : Set α}
    (h𝒯 : Sunflower.IsSunflowerWithCore r 𝒯) :
    Sunflower.IsSunflowerWithCore (insert a r) (insert a '' 𝒯) := by
  have hsup : Sunflower.IsSunflowerWithCore ({a} ⊔ r) ((({a} : Set α) ⊔ ·) '' 𝒯) :=
    h𝒯.image_sup_left {a}
  have hfn : (({a} : Set α) ⊔ ·) = insert a :=
    funext fun B ↦ singleton_union.symm
  have hcore : ({a} : Set α) ⊔ r = insert a r := singleton_union.symm
  rwa [hfn, hcore] at hsup

/-- Inserting an element `a` into every member of a `Set (Set α)` sunflower preserves the sunflower
property. -/
theorem IsSunflower.image_set_insert {α : Type*} {a : α} {𝒯 : Set (Set α)}
    (h𝒯 : Sunflower.IsSunflower 𝒯) : Sunflower.IsSunflower (insert a '' 𝒯) := by
  obtain ⟨r, hr⟩ := Sunflower.isSunflower_iff.mp h𝒯
  exact Sunflower.isSunflower_iff.mpr ⟨insert a r, Sunflower.isSunflowerWithCore_iff.mp
    (IsSunflowerWithCore.image_set_insert (Sunflower.isSunflowerWithCore_iff.mpr hr))⟩

end PointInsertionSet

end Set

namespace Finset

section CoercionTransfer

variable {α : Type*} [DecidableEq α]

/-- Coercing a family `𝒮 : Set (Finset α)` to `Set (Set α)` preserves
`PaperLib.Sunflower.IsSunflowerWithCore` with coerced core `(r : Set α)`. -/
@[simp, grind =]
theorem isSunflowerWithCore_image_coe_iff {𝒮 : Set (Finset α)} {r : Finset α} :
    Sunflower.IsSunflowerWithCore (r : Set α) (((↑) : Finset α → Set α) '' 𝒮) ↔
      Sunflower.IsSunflowerWithCore r 𝒮 := by
  rw [Sunflower.isSunflowerWithCore_iff, Sunflower.isSunflowerWithCore_iff]
  constructor
  · intro h A hA B hB hAB
    have hcap : (A : Set α) ∩ (B : Set α) = (r : Set α) :=
      h (Set.mem_image_of_mem _ hA) (Set.mem_image_of_mem _ hB) (coe_injective.ne hAB)
    exact coe_injective (by simpa only [coe_inter] using hcap)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun hEq ↦ hne (congrArg ((↑) : Finset α → Set α) hEq)
    have hcap : A ∩ B = r := h hA hB hAB
    change (A : Set α) ∩ (B : Set α) = (r : Set α)
    rw [← coe_inter, hcap]

/-- Coercing a family `𝒮 : Set (Finset α)` to `Set (Set α)` preserves
`PaperLib.Sunflower.IsSunflower`. -/
@[simp, grind =]
theorem isSunflower_image_coe_iff {𝒮 : Set (Finset α)} :
    Sunflower.IsSunflower (((↑) : Finset α → Set α) '' 𝒮) ↔ Sunflower.IsSunflower 𝒮 := by
  constructor
  · intro h
    rcases 𝒮.subsingleton_or_nontrivial with hsub | hnt
    · exact Sunflower.isSunflower_iff.mpr ⟨∅, Sunflower.isSunflowerWithCore_iff.mp
        (Sunflower.Subsingleton.isSunflowerWithCore hsub ∅)⟩
    · obtain ⟨c, hc⟩ := Sunflower.isSunflower_iff.mp h
      obtain ⟨A, hA, B, hB, hAB⟩ := hnt
      have hc_eq : (A : Set α) ∩ (B : Set α) = c :=
        hc (Set.mem_image_of_mem _ hA) (Set.mem_image_of_mem _ hB) (coe_injective.ne hAB)
      have hcore :
          Sunflower.IsSunflowerWithCore ((A ∩ B : Finset α) : Set α)
            (((↑) : Finset α → Set α) '' 𝒮) :=
        Sunflower.isSunflowerWithCore_iff.mpr (by rwa [coe_inter, hc_eq])
      exact Sunflower.isSunflower_iff.mpr
        ⟨A ∩ B, Sunflower.isSunflowerWithCore_iff.mp (isSunflowerWithCore_image_coe_iff.mp hcore)⟩
  · intro h
    obtain ⟨r, hr⟩ := Sunflower.isSunflower_iff.mp h
    exact Sunflower.isSunflower_iff.mpr ⟨(r : Set α), Sunflower.isSunflowerWithCore_iff.mp
      (isSunflowerWithCore_image_coe_iff.mpr (Sunflower.isSunflowerWithCore_iff.mpr hr))⟩

end CoercionTransfer

section MaximalDisjoint

/-- Every family `𝒮 : Set (Finset α)` contains a `⊆`-maximal pairwise disjoint subfamily `𝒯 ⊆ 𝒮`,
obtained via Zorn's lemma on `{𝒯 : Set (Finset α) | 𝒯 ⊆ 𝒮 ∧ 𝒯.PairwiseDisjoint id}`. -/
private lemma exists_maximal_pairwiseDisjoint_subset {α : Type*} (𝒮 : Set (Finset α)) :
    ∃ 𝒯 : Set (Finset α),
      Maximal (fun 𝒯 : Set (Finset α) ↦ 𝒯 ⊆ 𝒮 ∧ 𝒯.PairwiseDisjoint id) 𝒯 := by
  refine zorn_subset {𝒯 : Set (Finset α) | 𝒯 ⊆ 𝒮 ∧ 𝒯.PairwiseDisjoint id} fun c hcS hc ↦ ?_
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
  · rintro A ⟨t, htc, hAt⟩
    exact (hcS htc).1 hAt
  · rintro A ⟨t₁, ht₁c, hAt₁⟩ B ⟨t₂, ht₂c, hBt₂⟩ hAB
    rcases hc.total ht₁c ht₂c with hle | hle
    · exact (hcS ht₂c).2 (hle hAt₁) hBt₂ hAB
    · exact (hcS ht₁c).2 hAt₁ (hle hBt₂) hAB

end MaximalDisjoint

section DeltaSystem

variable {α : Type*} [DecidableEq α]

/-- **Zorn Uncountable Disjoint Extraction**: if `𝒮 : Set (Finset α)` is an uncountable family of
nonempty finite sets such that every point `x : α` belongs to only countably many sets in `𝒮`, then
`𝒮` contains an uncountable pairwise disjoint subfamily `𝒯` (equivalently, a sunflower with empty
core `∅`). -/
theorem exists_uncountable_pairwiseDisjoint_of_countable_mem {𝒮 : Set (Finset α)}
    (h𝒮 : ¬ 𝒮.Countable) (hne : ∀ A ∈ 𝒮, A.Nonempty)
    (hpt : ∀ x : α, {A ∈ 𝒮 | x ∈ A}.Countable) :
    ∃ 𝒯 ⊆ 𝒮, ¬ 𝒯.Countable ∧ Sunflower.IsSunflowerWithCore ∅ 𝒯 := by
  obtain ⟨𝒯, h𝒯_max⟩ := exists_maximal_pairwiseDisjoint_subset 𝒮
  have h𝒯_sub : 𝒯 ⊆ 𝒮 := h𝒯_max.prop.1
  have h𝒯_disj : 𝒯.Pairwise Disjoint := h𝒯_max.prop.2
  have h𝒯_sun : Sunflower.IsSunflowerWithCore ∅ 𝒯 := by
    change Sunflower.IsSunflowerWithCore ⊥ 𝒯
    exact Sunflower.isSunflowerWithCore_bot_iff.mpr h𝒯_disj
  refine ⟨𝒯, h𝒯_sub, fun h𝒯_cnt ↦ h𝒮 ?_, h𝒯_sun⟩
  let U : Set α := ⋃ B ∈ 𝒯, (B : Set α)
  have hU_cnt : U.Countable := h𝒯_cnt.biUnion fun B _ ↦ B.finite_toSet.countable
  have hcov : 𝒮 ⊆ ⋃ x ∈ U, {A ∈ 𝒮 | x ∈ A} := by
    intro A hA
    by_cases hA𝒯 : A ∈ 𝒯
    · obtain ⟨x, hxA⟩ := hne A hA
      exact Set.mem_biUnion (Set.mem_biUnion hA𝒯 hxA) ⟨hA, hxA⟩
    · have hnot_disj : ¬ ∀ B ∈ 𝒯, Disjoint A B := by
        intro hall
        have hins_mem : insert A 𝒯 ⊆ 𝒮 ∧ (insert A 𝒯).PairwiseDisjoint id :=
          ⟨Set.insert_subset hA h𝒯_sub,
            Set.pairwise_insert_of_symm.mpr ⟨h𝒯_disj, fun B hB _ ↦ hall B hB⟩⟩
        have hins_le : insert A 𝒯 ⊆ 𝒯 := h𝒯_max.le_of_ge hins_mem (Set.subset_insert A 𝒯)
        exact hA𝒯 (hins_le (Set.mem_insert A 𝒯))
      push Not at hnot_disj
      obtain ⟨B, hB𝒯, hAB⟩ := hnot_disj
      obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp hAB
      exact Set.mem_biUnion (Set.mem_biUnion hB𝒯 hxB) ⟨hA, hxA⟩
  exact (hU_cnt.biUnion fun x _ ↦ hpt x).mono hcov

/-- **Uniform Shanin `Δ`-System Lemma**: every uncountable `k`-uniform family `𝒮 : Set (Finset α)`
contains an uncountable subfamily `𝒯 ⊆ 𝒮` that is a sunflower with some core `r : Finset α`. -/
theorem exists_uncountable_isSunflowerWithCore_of_card_eq (k : ℕ) {𝒮 : Set (Finset α)}
    (h𝒮 : ¬ 𝒮.Countable) (hk : ∀ A ∈ 𝒮, A.card = k) :
    ∃ (r : Finset α) (𝒯 : Set (Finset α)),
      𝒯 ⊆ 𝒮 ∧ ¬ 𝒯.Countable ∧ Sunflower.IsSunflowerWithCore r 𝒯 := by
  induction k generalizing 𝒮 with
  | zero =>
    have hsub : 𝒮 ⊆ {∅} := fun A hA ↦
      Set.mem_singleton_iff.mpr (card_eq_zero.mp (hk A hA))
    exact False.elim (h𝒮 ((Set.countable_singleton ∅).mono hsub))
  | succ k ih =>
    have hne : ∀ A ∈ 𝒮, A.Nonempty := fun A hA ↦
      card_pos.mp (hk A hA ▸ Nat.succ_pos k)
    by_cases hpt : ∀ x : α, {A ∈ 𝒮 | x ∈ A}.Countable
    · obtain ⟨𝒯, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ :=
        exists_uncountable_pairwiseDisjoint_of_countable_mem h𝒮 hne hpt
      exact ⟨∅, 𝒯, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩
    · push Not at hpt
      obtain ⟨x₀, hx₀⟩ := hpt
      let 𝒢 : Set (Finset α) := {A ∈ 𝒮 | x₀ ∈ A}
      let 𝒮' : Set (Finset α) := (·.erase x₀) '' 𝒢
      have h𝒢_inj : Set.InjOn (fun A : Finset α ↦ A.erase x₀) 𝒢 := by
        intro A₁ hA₁ A₂ hA₂ (her : A₁.erase x₀ = A₂.erase x₀)
        rw [← insert_erase hA₁.2, her, insert_erase hA₂.2]
      have h𝒮'_unc : ¬ 𝒮'.Countable := fun hcnt ↦
        hx₀ (Set.countable_of_injective_of_countable_image h𝒢_inj hcnt)
      have h𝒮'_card : ∀ B ∈ 𝒮', B.card = k := by
        rintro B ⟨A, ⟨hA𝒮, hx₀A⟩, rfl⟩
        have hcard : A.card = k + 1 := hk A hA𝒮
        rw [card_erase_of_mem hx₀A, hcard, Nat.add_sub_cancel]
      obtain ⟨r', 𝒯', h𝒯'_sub, h𝒯'_unc, h𝒯'_sun⟩ := ih h𝒮'_unc h𝒮'_card
      refine ⟨insert x₀ r', insert x₀ '' 𝒯', ?_, ?_,
        Set.IsSunflowerWithCore.image_finset_insert h𝒯'_sun⟩
      · rintro C ⟨B, hB𝒯', rfl⟩
        obtain ⟨A, ⟨hA𝒮, hx₀A⟩, rfl⟩ := h𝒯'_sub hB𝒯'
        rwa [insert_erase hx₀A]
      · have h𝒯'_inj : Set.InjOn (insert x₀) 𝒯' := by
          intro B₁ hB₁ B₂ hB₂ hins
          obtain ⟨A₁, -, rfl⟩ := h𝒯'_sub hB₁
          obtain ⟨A₂, -, rfl⟩ := h𝒯'_sub hB₂
          have h₁ : (insert x₀ (A₁.erase x₀)).erase x₀ = A₁.erase x₀ :=
            erase_insert (notMem_erase x₀ A₁)
          have h₂ : (insert x₀ (A₂.erase x₀)).erase x₀ = A₂.erase x₀ :=
            erase_insert (notMem_erase x₀ A₂)
          exact h₁.symm.trans ((congrArg (·.erase x₀) hins).trans h₂)
        exact fun hcnt ↦ h𝒯'_unc (Set.countable_of_injective_of_countable_image h𝒯'_inj hcnt)

/-- **Shanin's Uncountable `Δ`-System Root Lemma**: every uncountable family `ℱ : Set (Finset α)`
of finite subsets of `α` contains an uncountable subfamily `𝒯 ⊆ ℱ` that forms a sunflower with some
root `r : Finset α`. -/
theorem exists_uncountable_isSunflowerWithCore {ℱ : Set (Finset α)} (hℱ : ¬ ℱ.Countable) :
    ∃ (r : Finset α) (𝒯 : Set (Finset α)),
      𝒯 ⊆ ℱ ∧ ¬ 𝒯.Countable ∧ Sunflower.IsSunflowerWithCore r 𝒯 := by
  obtain ⟨k, hk_unc⟩ := Set.exists_uncountable_fiber_of_countable hℱ Finset.card
  obtain ⟨r, 𝒯, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ :=
    exists_uncountable_isSunflowerWithCore_of_card_eq k hk_unc fun _ hA ↦ hA.2
  exact ⟨r, 𝒯, h𝒯_sub.trans (Set.sep_subset _ _), h𝒯_unc, h𝒯_sun⟩

/-- Every uncountable family `ℱ : Set (Finset α)` contains an uncountable sunflower `𝒯 ⊆ ℱ`. -/
theorem exists_uncountable_isSunflower {ℱ : Set (Finset α)} (hℱ : ¬ ℱ.Countable) :
    ∃ 𝒯 ⊆ ℱ, ¬ 𝒯.Countable ∧ Sunflower.IsSunflower 𝒯 := by
  obtain ⟨r, 𝒯, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ := exists_uncountable_isSunflowerWithCore hℱ
  exact ⟨𝒯, h𝒯_sub, h𝒯_unc,
    Sunflower.isSunflower_iff.mpr ⟨r, Sunflower.isSunflowerWithCore_iff.mp h𝒯_sun⟩⟩

end DeltaSystem

section AlephOne

/-- Every uncountable family `ℱ : Set (Finset α)` contains a subfamily `𝒯 ⊆ ℱ` of exact cardinality
`ℵ₁` that forms a sunflower with some root `r : Finset α`. -/
theorem exists_mk_eq_aleph_one_isSunflowerWithCore {α : Type u} [DecidableEq α]
    {ℱ : Set (Finset α)} (hℱ : ¬ ℱ.Countable) :
    ∃ (r : Finset α) (𝒯 : Set (Finset α)),
      𝒯 ⊆ ℱ ∧ Cardinal.mk 𝒯 = Cardinal.aleph 1 ∧ ¬ 𝒯.Countable ∧
        Sunflower.IsSunflowerWithCore r 𝒯 := by
  obtain ⟨r, 𝒯₀, h𝒯₀_sub, h𝒯₀_unc, h𝒯₀_sun⟩ := exists_uncountable_isSunflowerWithCore hℱ
  obtain ⟨𝒯, h𝒯_sub, h𝒯_mk, h𝒯_unc⟩ :=
    Set.exists_mk_eq_aleph_one_subset_of_not_countable h𝒯₀_unc
  exact ⟨r, 𝒯, h𝒯_sub.trans h𝒯₀_sub, h𝒯_mk, h𝒯_unc, h𝒯₀_sun.mono h𝒯_sub⟩

end AlephOne

section Indexed

/-- **Indexed Uncountable `Δ`-System Lemma on `Finset`**: for any uncountable index set `s : Set ι`
and any map `F : ι → Finset α` (not assumed injective), there exist a finite root `r : Finset α`
and an uncountable subset `t ⊆ s` such that `F i ∩ F j = r` for all distinct `i, j ∈ t`. -/
theorem exists_uncountable_pairwise_inter_eq {ι α : Type*} [DecidableEq α] {s : Set ι}
    (hs : ¬ s.Countable) (F : ι → Finset α) :
    ∃ (r : Finset α) (t : Set ι),
      t ⊆ s ∧ ¬ t.Countable ∧ t.Pairwise fun i j ↦ F i ∩ F j = r := by
  by_cases himg : (F '' s).Countable
  · have hcov : ¬ (⋃ A ∈ F '' s, {i ∈ s | F i = A}).Countable := by
      refine fun hcnt ↦ hs (hcnt.mono fun i hi ↦ ?_)
      exact Set.mem_biUnion (Set.mem_image_of_mem F hi) ⟨hi, rfl⟩
    obtain ⟨r, -, hr_unc⟩ := Set.exists_uncountable_mem_of_not_countable_biUnion himg hcov
    refine ⟨r, {i ∈ s | F i = r}, Set.sep_subset _ _, hr_unc, fun i hi j hj _ ↦ ?_⟩
    change F i ∩ F j = r
    rw [hi.2, hj.2, inter_self]
  · obtain ⟨r, 𝒯, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ := exists_uncountable_isSunflowerWithCore himg
    let φ : 𝒯 → ι := fun B ↦ (h𝒯_sub B.property).choose
    have hφ_mem : ∀ B : 𝒯, φ B ∈ s := fun B ↦ (h𝒯_sub B.property).choose_spec.1
    have hφ_eq : ∀ B : 𝒯, F (φ B) = B.val := fun B ↦ (h𝒯_sub B.property).choose_spec.2
    refine ⟨r, Set.range φ, ?_, ?_, ?_⟩
    · rintro _ ⟨B, rfl⟩
      exact hφ_mem B
    · refine fun ht_cnt ↦ h𝒯_unc ((ht_cnt.image F).mono ?_)
      intro A hA
      let B : 𝒯 := ⟨A, hA⟩
      exact ⟨φ B, Set.mem_range_self B, hφ_eq B⟩
    · rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ hne
      have hB_ne : B₁.val ≠ B₂.val := fun hB ↦ hne (congrArg φ (Subtype.ext hB))
      have hcap : B₁.val ⊓ B₂.val = r :=
        Sunflower.isSunflowerWithCore_iff.mp h𝒯_sun B₁.property B₂.property hB_ne
      rw [hφ_eq B₁, hφ_eq B₂]
      exact hcap

/-- **Indexed `ℵ₁`-Sized `Δ`-System Lemma on `Finset`**: for any uncountable index set `s : Set ι`
and any map `F : ι → Finset α`, there exist a root `r : Finset α` and a subset `t ⊆ s` of exact
cardinality `ℵ₁` such that `F i ∩ F j = r` for all distinct `i, j ∈ t`. -/
theorem exists_mk_eq_aleph_one_pairwise_inter_eq {ι : Type u} {α : Type*} [DecidableEq α]
    {s : Set ι} (hs : ¬ s.Countable) (F : ι → Finset α) :
    ∃ (r : Finset α) (t : Set ι),
      t ⊆ s ∧ Cardinal.mk t = Cardinal.aleph 1 ∧ ¬ t.Countable ∧
        t.Pairwise fun i j ↦ F i ∩ F j = r := by
  obtain ⟨r, t₀, ht₀_sub, ht₀_unc, ht₀_pw⟩ := exists_uncountable_pairwise_inter_eq hs F
  obtain ⟨t, ht_sub, ht_mk, ht_unc⟩ :=
    Set.exists_mk_eq_aleph_one_subset_of_not_countable ht₀_unc
  exact ⟨r, t, ht_sub.trans ht₀_sub, ht_mk, ht_unc, ht₀_pw.mono ht_sub⟩

end Indexed

end Finset

namespace Set

section FiniteDeltaSystem

/-- **Zorn Uncountable Disjoint Extraction for Finite Subsets (`DecidableEq`-Free)**: if
`𝒮 : Set (Set α)` is an uncountable family of nonempty finite subsets of `α` such that every
point `x : α` belongs to only countably many sets in `𝒮`, then `𝒮` contains an uncountable
pairwise disjoint subfamily `𝒯` (a sunflower with core `∅`). -/
theorem exists_uncountable_pairwiseDisjoint_of_finite_of_countable_mem {α : Type*}
    {𝒮 : Set (Set α)} (h𝒮 : ¬ 𝒮.Countable) (hfin : ∀ A ∈ 𝒮, A.Finite)
    (hne : ∀ A ∈ 𝒮, A.Nonempty) (hpt : ∀ x : α, {A ∈ 𝒮 | x ∈ A}.Countable) :
    ∃ 𝒯 ⊆ 𝒮, ¬ 𝒯.Countable ∧ 𝒯.Pairwise Disjoint ∧
      Sunflower.IsSunflowerWithCore (∅ : Set α) 𝒯 := by
  classical
  let 𝒮' : Set (Finset α) := {B : Finset α | (B : Set α) ∈ 𝒮}
  have h𝒮_sub : 𝒮 ⊆ ((↑) : Finset α → Set α) '' 𝒮' := fun A hA ↦ by
    have hmem : ((hfin A hA).toFinset : Set α) ∈ 𝒮 := by rwa [(hfin A hA).coe_toFinset]
    exact (Set.mem_image _ _ _).mpr ⟨(hfin A hA).toFinset, hmem, (hfin A hA).coe_toFinset⟩
  have h𝒮'_unc : ¬ 𝒮'.Countable := fun hcnt ↦ h𝒮 ((hcnt.image _).mono h𝒮_sub)
  have hne' : ∀ B ∈ 𝒮', B.Nonempty := fun B hB ↦ Finset.coe_nonempty.mp (hne (B : Set α) hB)
  have hpt' : ∀ x : α, {B ∈ 𝒮' | x ∈ B}.Countable := fun x ↦ by
    refine countable_of_injective_of_countable_image Finset.coe_injective.injOn
      ((hpt x).mono ?_)
    rintro _ ⟨B, ⟨hB𝒮, hxB⟩, rfl⟩
    exact ⟨hB𝒮, Finset.mem_coe.mpr hxB⟩
  obtain ⟨𝒯₀, h𝒯₀_sub, h𝒯₀_unc, h𝒯₀_sun⟩ :=
    Finset.exists_uncountable_pairwiseDisjoint_of_countable_mem h𝒮'_unc hne' hpt'
  have hsun_coe :
      Sunflower.IsSunflowerWithCore (∅ : Set α) (((↑) : Finset α → Set α) '' 𝒯₀) := by
    simpa using Finset.isSunflowerWithCore_image_coe_iff.mpr h𝒯₀_sun
  refine ⟨((↑) : Finset α → Set α) '' 𝒯₀, ?_, ?_,
    Sunflower.isSunflowerWithCore_bot_iff.mp hsun_coe, hsun_coe⟩
  · rintro _ ⟨B, hB𝒯₀, rfl⟩
    exact h𝒯₀_sub hB𝒯₀
  · exact fun hcnt ↦
      h𝒯₀_unc (countable_of_injective_of_countable_image Finset.coe_injective.injOn hcnt)

/-- **Uniform Shanin `Δ`-System Lemma for Finite Subsets (`DecidableEq`-Free)**: every
uncountable `k`-uniform family `𝒮 : Set (Set α)` of finite subsets of `α` (`A.ncard = k`)
contains an uncountable sunflower `𝒯 ⊆ 𝒮` with a finite core `r` satisfying `r.ncard ≤ k`. -/
theorem exists_uncountable_isSunflowerWithCore_of_ncard_eq (k : ℕ) {α : Type*}
    {𝒮 : Set (Set α)} (h𝒮 : ¬ 𝒮.Countable) (hfin : ∀ A ∈ 𝒮, A.Finite)
    (hk : ∀ A ∈ 𝒮, A.ncard = k) :
    ∃ (r : Set α) (𝒯 : Set (Set α)),
      r.Finite ∧ r.ncard ≤ k ∧ 𝒯 ⊆ 𝒮 ∧ ¬ 𝒯.Countable ∧ Sunflower.IsSunflowerWithCore r 𝒯 := by
  classical
  let 𝒮' : Set (Finset α) := {B : Finset α | (B : Set α) ∈ 𝒮}
  have h𝒮_sub : 𝒮 ⊆ ((↑) : Finset α → Set α) '' 𝒮' := fun A hA ↦ by
    have hmem : ((hfin A hA).toFinset : Set α) ∈ 𝒮 := by rwa [(hfin A hA).coe_toFinset]
    exact (Set.mem_image _ _ _).mpr ⟨(hfin A hA).toFinset, hmem, (hfin A hA).coe_toFinset⟩
  have h𝒮'_unc : ¬ 𝒮'.Countable := fun hcnt ↦ h𝒮 ((hcnt.image _).mono h𝒮_sub)
  have hk' : ∀ B ∈ 𝒮', B.card = k := fun B hB ↦ by
    rw [← Set.ncard_coe_finset]
    exact hk (B : Set α) hB
  obtain ⟨r₀, 𝒯₀, h𝒯₀_sub, h𝒯₀_unc, h𝒯₀_sun⟩ :=
    Finset.exists_uncountable_isSunflowerWithCore_of_card_eq k h𝒮'_unc hk'
  have hnt : 𝒯₀.Nontrivial := by
    by_contra hnot
    exact h𝒯₀_unc (Set.not_nontrivial_iff.mp hnot).countable
  obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := hnt
  have hr₀_sub : r₀ ⊆ B₁ :=
    (Sunflower.isSunflowerWithCore_iff.mp h𝒯₀_sun hB₁ hB₂ hB₁₂) ▸ Finset.inter_subset_left
  have hr₀_le : (r₀ : Set α).ncard ≤ k := by
    rw [Set.ncard_coe_finset, ← hk' B₁ (h𝒯₀_sub hB₁)]
    exact Finset.card_le_card hr₀_sub
  refine ⟨(r₀ : Set α), ((↑) : Finset α → Set α) '' 𝒯₀, r₀.finite_toSet, hr₀_le, ?_, ?_,
    Finset.isSunflowerWithCore_image_coe_iff.mpr h𝒯₀_sun⟩
  · rintro _ ⟨B, hB𝒯₀, rfl⟩
    exact h𝒯₀_sub hB𝒯₀
  · exact fun hcnt ↦
      h𝒯₀_unc (countable_of_injective_of_countable_image Finset.coe_injective.injOn hcnt)

/-- **Shanin's Uncountable `Δ`-System Lemma for Finite Subsets (`DecidableEq`-Free)**: every
uncountable family `ℱ : Set (Set α)` consisting of finite subsets of an arbitrary type `α` contains
an uncountable subfamily `𝒯 ⊆ ℱ` that is a sunflower with a finite core `r : Set α`. -/
theorem exists_uncountable_isSunflowerWithCore_of_finite {α : Type*} {ℱ : Set (Set α)}
    (hℱ : ¬ ℱ.Countable) (hfin : ∀ A ∈ ℱ, A.Finite) :
    ∃ (r : Set α) (𝒯 : Set (Set α)),
      r.Finite ∧ 𝒯 ⊆ ℱ ∧ ¬ 𝒯.Countable ∧ Sunflower.IsSunflowerWithCore r 𝒯 := by
  classical
  let ℱ' : Set (Finset α) := {B : Finset α | (B : Set α) ∈ ℱ}
  have hℱ_sub : ℱ ⊆ ((↑) : Finset α → Set α) '' ℱ' := by
    intro A hA
    have hmem : ((hfin A hA).toFinset : Set α) ∈ ℱ := by rwa [(hfin A hA).coe_toFinset]
    exact (Set.mem_image _ _ _).mpr ⟨(hfin A hA).toFinset, hmem, (hfin A hA).coe_toFinset⟩
  have hℱ'_unc : ¬ ℱ'.Countable := fun hcnt ↦ hℱ ((hcnt.image _).mono hℱ_sub)
  obtain ⟨r₀, 𝒯₀, h𝒯₀_sub, h𝒯₀_unc, h𝒯₀_sun⟩ :=
    Finset.exists_uncountable_isSunflowerWithCore hℱ'_unc
  refine ⟨(r₀ : Set α), ((↑) : Finset α → Set α) '' 𝒯₀, r₀.finite_toSet, ?_, ?_,
    Finset.isSunflowerWithCore_image_coe_iff.mpr h𝒯₀_sun⟩
  · rintro _ ⟨B, hB𝒯₀, rfl⟩
    exact h𝒯₀_sub hB𝒯₀
  · exact fun hcnt ↦
      h𝒯₀_unc (countable_of_injective_of_countable_image Finset.coe_injective.injOn hcnt)

/-- Every uncountable family `ℱ : Set (Set α)` of finite subsets of `α` contains an uncountable
sunflower `𝒯 ⊆ ℱ`. -/
theorem exists_uncountable_isSunflower_of_finite {α : Type*} {ℱ : Set (Set α)}
    (hℱ : ¬ ℱ.Countable) (hfin : ∀ A ∈ ℱ, A.Finite) :
    ∃ 𝒯 ⊆ ℱ, ¬ 𝒯.Countable ∧ Sunflower.IsSunflower 𝒯 := by
  obtain ⟨r, 𝒯, -, h𝒯_sub, h𝒯_unc, h𝒯_sun⟩ :=
    exists_uncountable_isSunflowerWithCore_of_finite hℱ hfin
  exact ⟨𝒯, h𝒯_sub, h𝒯_unc,
    Sunflower.isSunflower_iff.mpr ⟨r, Sunflower.isSunflowerWithCore_iff.mp h𝒯_sun⟩⟩

/-- Every uncountable family `ℱ : Set (Set α)` of finite subsets of `α` contains a subfamily
`𝒯 ⊆ ℱ` of exact cardinality `ℵ₁` that is a sunflower with a finite core `r : Set α`. -/
theorem exists_mk_eq_aleph_one_isSunflowerWithCore_of_finite {α : Type u} {ℱ : Set (Set α)}
    (hℱ : ¬ ℱ.Countable) (hfin : ∀ A ∈ ℱ, A.Finite) :
    ∃ (r : Set α) (𝒯 : Set (Set α)),
      r.Finite ∧ 𝒯 ⊆ ℱ ∧ Cardinal.mk 𝒯 = Cardinal.aleph 1 ∧ ¬ 𝒯.Countable ∧
        Sunflower.IsSunflowerWithCore r 𝒯 := by
  obtain ⟨r, 𝒯₀, hr_fin, h𝒯₀_sub, h𝒯₀_unc, h𝒯₀_sun⟩ :=
    exists_uncountable_isSunflowerWithCore_of_finite hℱ hfin
  obtain ⟨𝒯, h𝒯_sub, h𝒯_mk, h𝒯_unc⟩ :=
    exists_mk_eq_aleph_one_subset_of_not_countable h𝒯₀_unc
  exact ⟨r, 𝒯, hr_fin, h𝒯_sub.trans h𝒯₀_sub, h𝒯_mk, h𝒯_unc, h𝒯₀_sun.mono h𝒯_sub⟩

/-- **Indexed Uncountable `Δ`-System Lemma for Finite Subsets (`DecidableEq`-Free)**: for any
uncountable index set `s : Set ι` and any family `F : ι → Set α` whose members `F i` for `i ∈ s`
are finite, there exist a finite root `r : Set α` and an uncountable subset `t ⊆ s` such that
`F i ∩ F j = r` for all distinct `i, j ∈ t`. -/
theorem exists_uncountable_pairwise_inter_eq_of_finite {ι α : Type*} {s : Set ι}
    (hs : ¬ s.Countable) {F : ι → Set α} (hfin : ∀ i ∈ s, (F i).Finite) :
    ∃ (r : Set α) (t : Set ι),
      r.Finite ∧ t ⊆ s ∧ ¬ t.Countable ∧ t.Pairwise fun i j ↦ F i ∩ F j = r := by
  classical
  let G : ι → Finset α := fun i ↦ if hi : i ∈ s then (hfin i hi).toFinset else ∅
  obtain ⟨r₀, t, hts, ht_unc, ht_pw⟩ := Finset.exists_uncountable_pairwise_inter_eq hs G
  refine ⟨(r₀ : Set α), t, r₀.finite_toSet, hts, ht_unc, fun i hi j hj hij ↦ ?_⟩
  have hGi : (G i : Set α) = F i := by
    simp only [G, hts hi, ↓reduceDIte, Finite.coe_toFinset]
  have hGj : (G j : Set α) = F j := by
    simp only [G, hts hj, ↓reduceDIte, Finite.coe_toFinset]
  change F i ∩ F j = (r₀ : Set α)
  rw [← hGi, ← hGj, ← Finset.coe_inter, ht_pw hi hj hij]

/-- **Indexed `ℵ₁`-Sized `Δ`-System Lemma for Finite Subsets (`DecidableEq`-Free)**: for any
uncountable index set `s : Set ι` and any family `F : ι → Set α` with `F i` finite on `s`, there
exist a finite root `r : Set α` and a subset `t ⊆ s` of exact cardinality `ℵ₁` such that
`F i ∩ F j = r` for all distinct `i, j ∈ t`. -/
theorem exists_mk_eq_aleph_one_pairwise_inter_eq_of_finite {ι : Type u} {α : Type*} {s : Set ι}
    (hs : ¬ s.Countable) {F : ι → Set α} (hfin : ∀ i ∈ s, (F i).Finite) :
    ∃ (r : Set α) (t : Set ι),
      r.Finite ∧ t ⊆ s ∧ Cardinal.mk t = Cardinal.aleph 1 ∧ ¬ t.Countable ∧
        t.Pairwise fun i j ↦ F i ∩ F j = r := by
  obtain ⟨r, t₀, hr_fin, ht₀_sub, ht₀_unc, ht₀_pw⟩ :=
    exists_uncountable_pairwise_inter_eq_of_finite hs hfin
  obtain ⟨t, ht_sub, ht_mk, ht_unc⟩ :=
    exists_mk_eq_aleph_one_subset_of_not_countable ht₀_unc
  exact ⟨r, t, hr_fin, ht_sub.trans ht₀_sub, ht_mk, ht_unc, ht₀_pw.mono ht_sub⟩

end FiniteDeltaSystem

end Set

namespace Finset

section Witnesses

/-- The `2`-element `Finset` `{Sum.inl 0, Sum.inr x}` over the `[Nontrivial]` sum
`ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})`, built constructively via `Finset.cons` without
requiring `DecidableEq` by adjoining the shared root `Sum.inl 0` to `{Sum.inr x}`. -/
def omegaOnePetal (x : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
  cons (Sum.inl 0) {Sum.inr x} (by simp)

/-- Definitional equality unfolding `Finset.omegaOnePetal`. -/
theorem omegaOnePetal_def (x : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOnePetal x = cons (Sum.inl 0) {Sum.inr x} (by simp) := by
  rfl

/-- Membership characterization for `Finset.omegaOnePetal x`. -/
@[simp, grind =]
theorem mem_omegaOnePetal {x : Set.Iio (Ordinal.omega 1 : Ordinal.{0})}
    {z : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})} :
    z ∈ omegaOnePetal x ↔ z = Sum.inl 0 ∨ z = Sum.inr x := by
  simp only [omegaOnePetal_def, mem_cons, mem_singleton]

/-- Every petal set `Finset.omegaOnePetal x` has cardinality `2`. -/
@[simp]
theorem card_omegaOnePetal (x : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    (omegaOnePetal x).card = 2 := by
  simp only [omegaOnePetal_def, card_cons, card_singleton]

/-- Each countable ordinal `x < ω₁` is uniquely determined by `Finset.omegaOnePetal x`. -/
theorem omegaOnePetal_injective : Function.Injective omegaOnePetal := by
  intro x y hxy
  have hx : Sum.inr x ∈ omegaOnePetal y := hxy ▸ mem_omegaOnePetal.mpr (Or.inr rfl)
  rcases mem_omegaOnePetal.mp hx with h | h
  · exact False.elim (Sum.inr_ne_inl h)
  · exact Sum.inr_injective h

/-- Explicit `ω₁`-indexed `2`-uniform sunflower `{omegaOnePetal x | x < ω₁}` on
`Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))` with nonempty core `{Sum.inl 0}`. -/
def omegaOneSunflower : Set (Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))) :=
  Set.range omegaOnePetal

/-- Definitional equality unfolding `Finset.omegaOneSunflower`. -/
theorem omegaOneSunflower_def :
    omegaOneSunflower = Set.range omegaOnePetal := by
  rfl

/-- Membership characterization for `Finset.omegaOneSunflower`. -/
@[simp, grind =]
theorem mem_omegaOneSunflower
    {A : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))} :
    A ∈ omegaOneSunflower ↔
      ∃ x : Set.Iio (Ordinal.omega 1 : Ordinal.{0}), omegaOnePetal x = A := by
  rfl

/-- The explicit petal family `Finset.omegaOneSunflower` is uncountable, established via boundedness
of countable subsets of `ω₁` (`Set.Countable.exists_lt_omega_one_forall_lt`). -/
theorem not_countable_omegaOneSunflower : ¬ omegaOneSunflower.Countable := by
  intro hcnt
  have huniv_img : omegaOnePetal '' Set.univ = omegaOneSunflower := by
    rw [omegaOneSunflower_def, Set.image_univ]
  have huniv_cnt : (Set.univ : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))).Countable :=
    Set.countable_of_injective_of_countable_image omegaOnePetal_injective.injOn
      (huniv_img.symm ▸ hcnt)
  obtain ⟨β, hβ, hall⟩ :=
    huniv_cnt.exists_lt_omega_one_forall_lt (r := Subtype.val) fun x _ ↦ x.property
  exact lt_irrefl β (hall ⟨β, hβ⟩ (Set.mem_univ _))

/-- The explicit petal family `Finset.omegaOneSunflower` has exact cardinality `ℵ₁`, established via
`TauCeti.mk_eq_aleph_one_of_countable_preimage`. -/
theorem mk_omegaOneSunflower : Cardinal.mk omegaOneSunflower = Cardinal.aleph 1 := by
  have hunc : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := by
    rw [← Set.not_countable_univ_iff]
    intro huniv_cnt
    exact not_countable_omegaOneSunflower
      (omegaOneSunflower_def ▸ Set.image_univ (f := omegaOnePetal) ▸ huniv_cnt.image omegaOnePetal)
  have hmk_Iio : Cardinal.mk (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) = Cardinal.aleph 1 := by
    refine TauCeti.mk_eq_aleph_one_of_countable_preimage (r := Subtype.val) (fun x ↦ x.property) ?_
    intro o _
    refine Set.Subsingleton.countable fun x hx y hy ↦ ?_
    exact Subtype.ext (hx.trans hy.symm)
  rw [omegaOneSunflower_def,
    ← (Equiv.ofInjective omegaOnePetal omegaOnePetal_injective).cardinal_eq, hmk_Iio]

/-- The explicit uncountable family `Finset.omegaOneSunflower` is a sunflower with nonempty core
`{Sum.inl 0}`. -/
theorem isSunflowerWithCore_omegaOneSunflower
    [DecidableEq (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))] :
    Sunflower.IsSunflowerWithCore ({Sum.inl 0}) omegaOneSunflower := by
  refine Sunflower.isSunflowerWithCore_iff.mpr ?_
  rintro A ⟨x, rfl⟩ B ⟨y, rfl⟩ hAB
  have hxy : x ≠ y := fun h ↦ hAB (congrArg omegaOnePetal h)
  change omegaOnePetal x ∩ omegaOnePetal y = {Sum.inl 0}
  ext z
  simp only [mem_inter, mem_omegaOnePetal, mem_singleton]
  refine ⟨?_, fun hz ↦ ⟨Or.inl hz, Or.inl hz⟩⟩
  rintro ⟨rfl | rfl, h₂⟩
  · rfl
  · rcases h₂ with h | h
    · exact h
    · exact False.elim (hxy (Sum.inr_injective h))

/-- Explicit uncountable `2`-uniform family on
`Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))` obtained by adjoining the disjoint `2`-set
`{Sum.inl 1, Sum.inl 2}` to `Finset.omegaOneSunflower`; this family is not itself a sunflower prior
to passing to an uncountable subfamily. -/
def omegaOneNonSunflower : Set (Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))) :=
  insert (cons (Sum.inl 1) {Sum.inl 2} (by simp)) omegaOneSunflower

/-- Definitional equality unfolding `Finset.omegaOneNonSunflower`. -/
theorem omegaOneNonSunflower_def :
    omegaOneNonSunflower =
      insert (cons (Sum.inl 1) {Sum.inl 2} (by simp)) omegaOneSunflower := by
  rfl

/-- Membership characterization for `Finset.omegaOneNonSunflower`. -/
@[simp, grind =]
theorem mem_omegaOneNonSunflower
    {A : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))} :
    A ∈ omegaOneNonSunflower ↔
      A = cons (Sum.inl 1) {Sum.inl 2} (by simp) ∨ A ∈ omegaOneSunflower := by
  rfl

/-- Every member of `Finset.omegaOneNonSunflower` has cardinality `2`. -/
theorem card_eq_two_of_mem_omegaOneNonSunflower
    {A : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))}
    (hA : A ∈ omegaOneNonSunflower) : A.card = 2 := by
  rcases mem_omegaOneNonSunflower.mp hA with rfl | ⟨x, rfl⟩
  · simp only [card_cons, card_singleton]
  · exact card_omegaOnePetal x

/-- The family `Finset.omegaOneNonSunflower` is uncountable. -/
theorem not_countable_omegaOneNonSunflower : ¬ omegaOneNonSunflower.Countable := by
  rw [omegaOneNonSunflower_def, Set.countable_insert]
  exact not_countable_omegaOneSunflower

/-- Prior to passing to an uncountable subfamily, `Finset.omegaOneNonSunflower` is not a sunflower:
two `ω₁`-petals meet in `{Sum.inl 0}`, whereas either is disjoint from `{Sum.inl 1, Sum.inl 2}`. -/
theorem not_isSunflower_omegaOneNonSunflower
    [DecidableEq (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))] :
    ¬ Sunflower.IsSunflower omegaOneNonSunflower := by
  intro hsun
  obtain ⟨c, hc⟩ := Sunflower.isSunflower_iff.mp hsun
  let o₀ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) := ⟨0, Ordinal.omega_pos 1⟩
  let o₁ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) :=
    ⟨Order.succ 0, (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.omega_pos 1)⟩
  let D : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    cons (Sum.inl 1) {Sum.inl 2} (by simp)
  have hnot_D : (Sum.inl 0 : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) ∉ D := by
    intro hmem
    rcases mem_cons.mp hmem with h01 | h02
    · exact Nat.zero_ne_one (Sum.inl.inj h01)
    · exact OfNat.zero_ne_ofNat 2 (Sum.inl.inj (mem_singleton.mp h02))
  have ho₀₁ : o₀ ≠ o₁ := fun h ↦ (Order.lt_succ (0 : Ordinal.{0})).ne (congrArg Subtype.val h)
  have hA₀₁ : omegaOnePetal o₀ ≠ omegaOnePetal o₁ := omegaOnePetal_injective.ne ho₀₁
  have hA₀D : omegaOnePetal o₀ ≠ D := fun h ↦ hnot_D (h ▸ mem_omegaOnePetal.mpr (Or.inl rfl))
  have hcap₁ : omegaOnePetal o₀ ∩ omegaOnePetal o₁ = c :=
    hc (mem_omegaOneNonSunflower.mpr (Or.inr ⟨o₀, rfl⟩))
      (mem_omegaOneNonSunflower.mpr (Or.inr ⟨o₁, rfl⟩)) hA₀₁
  have hcap₂ : omegaOnePetal o₀ ∩ D = c :=
    hc (mem_omegaOneNonSunflower.mpr (Or.inr ⟨o₀, rfl⟩))
      (mem_omegaOneNonSunflower.mpr (Or.inl rfl)) hA₀D
  have hmem_c : (Sum.inl 0 : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) ∈ c := by
    rw [← hcap₁, mem_inter]
    exact ⟨mem_omegaOnePetal.mpr (Or.inl rfl), mem_omegaOnePetal.mpr (Or.inl rfl)⟩
  rw [← hcap₂, mem_inter] at hmem_c
  exact hnot_D hmem_c.2

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness on
`Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))`: there exist an uncountable `2`-uniform
family `ℱ` that is not itself a sunflower and an `ℵ₁`-sized subfamily `𝒯 ⊆ ℱ` that is a sunflower
with nonempty core `{Sum.inl 0}`. -/
theorem exists_nontrivial_uncountable_sunflower_and_nonSunflower
    [DecidableEq (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))] :
    ∃ (ℱ 𝒯 : Set (Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))))
      (r : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))),
      Nontrivial (Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))) ∧
        ¬ ℱ.Countable ∧ (∀ A ∈ ℱ, A.card = 2) ∧ ¬ Sunflower.IsSunflower ℱ ∧
        𝒯 ⊆ ℱ ∧ Cardinal.mk 𝒯 = Cardinal.aleph 1 ∧ ¬ 𝒯.Countable ∧
        r.Nonempty ∧ r = {Sum.inl 0} ∧ Sunflower.IsSunflowerWithCore r 𝒯 :=
  ⟨omegaOneNonSunflower, omegaOneSunflower, {Sum.inl 0}, inferInstance,
    not_countable_omegaOneNonSunflower, fun _ hA ↦ card_eq_two_of_mem_omegaOneNonSunflower hA,
    not_isSunflower_omegaOneNonSunflower,
    omegaOneNonSunflower_def ▸ Set.subset_insert _ _,
    mk_omegaOneSunflower, not_countable_omegaOneSunflower,
    singleton_nonempty (Sum.inl 0), rfl, isSunflowerWithCore_omegaOneSunflower⟩

end Witnesses

end Finset

/-- Unconditional (`DecidableEq`-free) `[Nontrivial]` non-vacuity and non-tautology witness on
`Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))`: there exist an uncountable family `ℱ` of
finite sets that is not itself a sunflower and an `ℵ₁`-sized subfamily `𝒯 ⊆ ℱ` that is a sunflower
with nonempty core `{Sum.inl 0}`. -/
theorem Set.exists_nontrivial_uncountable_finite_sunflower_and_nonSunflower :
    ∃ (ℱ 𝒯 : Set (Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))))
      (r : Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))),
      Nontrivial (Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))) ∧
        ¬ ℱ.Countable ∧ (∀ A ∈ ℱ, A.Finite) ∧ ¬ Sunflower.IsSunflower ℱ ∧
        𝒯 ⊆ ℱ ∧ Cardinal.mk 𝒯 = Cardinal.aleph 1 ∧ ¬ 𝒯.Countable ∧
        r.Nonempty ∧ r = {Sum.inl 0} ∧ Sunflower.IsSunflowerWithCore r 𝒯 := by
  classical
  let coeSet :
      Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) →
        Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := (↑)
  refine ⟨coeSet '' Finset.omegaOneNonSunflower, coeSet '' Finset.omegaOneSunflower,
    (({Sum.inl 0} : Finset (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}))) : Set _),
    inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp,
    Finset.isSunflowerWithCore_image_coe_iff.mpr Finset.isSunflowerWithCore_omegaOneSunflower⟩
  · exact fun hcnt ↦ Finset.not_countable_omegaOneNonSunflower
      (Set.countable_of_injective_of_countable_image Finset.coe_injective.injOn hcnt)
  · rintro _ ⟨A, -, rfl⟩
    exact A.finite_toSet
  · exact mt Finset.isSunflower_image_coe_iff.mp Finset.not_isSunflower_omegaOneNonSunflower
  · exact Set.image_mono (Finset.omegaOneNonSunflower_def ▸ Set.subset_insert _ _)
  · rw [Cardinal.mk_image_eq Finset.coe_injective, Finset.mk_omegaOneSunflower]
  · exact fun hcnt ↦ Finset.not_countable_omegaOneSunflower
      (Set.countable_of_injective_of_countable_image Finset.coe_injective.injOn hcnt)

end

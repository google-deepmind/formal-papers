/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.SierpinskiSet

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Perfect

/-!
# Outer-Regular `G_δ` Hulls, Non-Measurability, and Transfinite Sierpiński Sets

This module develops outer-regular $G_\delta$ null hulls and characterizations of Sierpiński sets
(`Descriptive.IsSierpinskiSet`), Borel inner measure zero and failure of null measurability for
uncountable Sierpiński sets in Polish spaces, and Sierpiński's transfinite $\omega_1$-recursion
constructing uncountable Sierpiński sets of cardinality $\aleph_1$ under
`Cardinal.ContinuumHypothesis` (`CH`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with `CH` passed as an explicit `Prop`
hypothesis.

## Main results

* `PaperLib.Descriptive.exists_isGDelta_superset_of_measure_zero`,
  `PaperLib.Descriptive.isSierpinskiSet_iff_isGDelta`,
  `PaperLib.Descriptive.card_isGDelta_le_continuum`:
  outer-regular $G_\delta$ null hulls, $G_\delta$ characterization of Sierpiński sets, and continuum
  cardinality bound on $G_\delta$ subsets of second-countable spaces.
* `PaperLib.Descriptive.IsSierpinskiSet.measure_eq_zero_of_measurableSet_of_subset`,
  `PaperLib.Descriptive.IsSierpinskiSet.not_nullMeasurableSet_of_not_countable`,
  `PaperLib.Descriptive.IsSierpinskiSet.countable_of_nullMeasurableSet`: vanishing of `s`-finite
  atomless measures on Borel subsets of Sierpiński sets in Polish spaces and non-null-measurability
  of uncountable Sierpiński sets.
* `PaperLib.Descriptive.exists_isSierpinskiSet_subset_of_continuumHypothesis`,
  `PaperLib.Descriptive.exists_isSierpinskiSet_Icc_of_lt_of_continuumHypothesis`,
  `PaperLib.Descriptive.exists_uncountable_isSierpinskiSet_Icc_of_continuumHypothesis`,
  `PaperLib.Descriptive.exists_uncountable_isSierpinskiSet_of_continuumHypothesis`: Sierpiński's
  transfinite construction of uncountable Sierpiński sets of cardinality $\aleph_1$ under `CH`.

## References

* W. Sierpiński, *Sur l'hypothèse du continu ($2^{\aleph_0} = \aleph_1$)*, Fund. Math. **5** (1924),
  177–187, `doi:10.4064/fm-5-1-177-187`.
* J. C. Oxtoby, *Measure and Category*, Graduate Texts in Mathematics, Vol. 2, Springer, 1971,
  `doi:10.1007/978-1-4615-9964-7`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, Vol. 156,
  Springer, 1995, `doi:10.1007/978-1-4612-4190-4`.
* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).

## Tags

descriptive set theory, Sierpinski set, outer-regular measure, G_delta hull, Polish space,
continuum hypothesis
-/

public section

namespace PaperLib.Descriptive

open _root_.Set MeasureTheory Filter Cardinal _root_.Descriptive
open scoped ENNReal Topology Function

universe u

section OuterRegularGDelta

/-- For an outer-regular measure `μ` on a topological measurable space `X`, every `μ`-null subset
`A ⊆ X` (`μ A = 0`) is contained in a `G_δ` subset `G ⊆ X` satisfying `μ G = 0`. -/
theorem exists_isGDelta_superset_of_measure_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.OuterRegular] {A : Set X} (hA : μ A = 0) :
    ∃ G : Set X, A ⊆ G ∧ IsGδ G ∧ μ G = 0 := by
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hpos : ∀ n : ℕ, μ A < (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by
    rw [hA]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n hhalf_ne)
  choose U hAU hUo hU using fun n : ℕ ↦ A.exists_isOpen_lt_of_lt ((1 / 2 : ℝ≥0∞) ^ n) (hpos n)
  refine ⟨⋂ n : ℕ, U n, subset_iInter hAU, IsGδ.iInter_of_isOpen hUo, ?_⟩
  have hlt1 : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [one_div]
    exact ENNReal.inv_lt_one.mpr (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend fun n ↦
    (measure_mono (iInter_subset U n)).trans (hU n).le)

/-- Outer-regular `G_δ` characterization: for an outer-regular measure `μ` on a topological
measurable space `X`, `S ⊆ X` is `μ`-Sierpiński if and only if `S ∩ G` is countable for every
`G_δ` subset `G ⊆ X` with `μ G = 0`. -/
theorem isSierpinskiSet_iff_isGDelta {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.OuterRegular] {S : Set X} :
    IsSierpinskiSet μ S ↔ ∀ G : Set X, IsGδ G → μ G = 0 → (S ∩ G).Countable := by
  refine ⟨fun hS G _ hG0 ↦ isSierpinskiSet_iff.mp hS G hG0,
    fun h ↦ isSierpinskiSet_iff.mpr fun A hA0 ↦ ?_⟩
  obtain ⟨G, hAG, hG, hG0⟩ := exists_isGDelta_superset_of_measure_zero hA0
  exact (h G hG hG0).mono (inter_subset_inter_right S hAG)

/-- In any second-countable topological space `X`, the collection of `G_δ` subsets of `X` has
cardinality at most the continuum `𝔠 = 2 ^ ℵ₀`. -/
theorem card_isGDelta_le_continuum (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    #{G : Set X | IsGδ G} ≤ 𝔠 := by
  let O := {U : Set X | IsOpen U}
  let Φ : (ULift.{u} ℕ → O) → {G : Set X | IsGδ G} :=
    fun f ↦ ⟨⋂ n : ℕ, (f (ULift.up n)).val, IsGδ.iInter_of_isOpen fun n ↦ (f (ULift.up n)).property⟩
  have hΦ : Function.Surjective Φ := by
    rintro ⟨G, hG⟩
    obtain ⟨U, hUo, rfl⟩ := hG.eq_iInter_nat
    exact ⟨fun k ↦ ⟨U k.down, hUo k.down⟩, Subtype.ext rfl⟩
  calc
    #{G : Set X | IsGδ G} ≤ #(ULift.{u} ℕ → O) := Cardinal.mk_le_of_surjective hΦ
    _ = #O ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = #O ^ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal.{u}) := Cardinal.power_le_power_right (card_isOpen_le_continuum X)
    _ = 𝔠 := Cardinal.continuum_power_aleph0

end OuterRegularGDelta

section PolishNonMeasurability

private lemma not_countable_nat_bool : ¬ (univ : Set (ℕ → Bool)).Countable := by
  intro hcnt
  have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hcnt)
  have hc : #(ℕ → Bool) = 𝔠 := by simp [Cardinal.two_power_aleph0]
  exact not_lt_of_ge hle (hc ▸ Cardinal.aleph0_lt_continuum)

/-- In a Polish space `X` equipped with its Borel `σ`-algebra and an `s`-finite measure `μ`
vanishing on singletons, every Borel subset `B ⊆ S` of a `μ`-Sierpiński set `S` satisfies
`μ B = 0`. -/
theorem IsSierpinskiSet.measure_eq_zero_of_measurableSet_of_subset {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [SFinite μ] [NullSingletonClass μ] {S B : Set X} (hS : IsSierpinskiSet μ S)
    (hBm : MeasurableSet B) (hBS : B ⊆ S) : μ B = 0 := by
  -- Step 1: Suppose `μ B ≠ 0`, so `B` is uncountable and contains a Cantor embedding `f`.
  by_contra hB0
  have hB_unc : ¬ B.Countable := fun hcnt ↦ hB0 (hcnt.measure_zero μ)
  obtain ⟨f, hfB, hf_cont, hf_inj⟩ := hBm.exists_nat_bool_injection_of_not_countable hB_unc
  -- Step 2: Interleave coordinates to split `range f` into `𝔠`-many disjoint compact subsets `K t`.
  let split : (ℕ → Bool) → (ℕ → Bool) → (ℕ → Bool) :=
    fun t z n ↦ if n % 2 = 0 then t (n / 2) else z (n / 2)
  let K : (ℕ → Bool) → Set X := fun t ↦ range (fun z ↦ f (split t z))
  have hsplit_cont : ∀ t, Continuous (fun z ↦ f (split t z)) := fun t ↦
    hf_cont.comp <| continuous_pi fun n ↦ by
      by_cases hn : n % 2 = 0
      · simpa [split, hn] using continuous_const
      · simpa [split, hn] using continuous_apply (n / 2)
  have hsplit_inj : ∀ t, Function.Injective (fun z ↦ f (split t z)) := by
    intro t z₁ z₂ h
    have h1 := hf_inj h
    funext k
    have hk := congrFun h1 (2 * k + 1)
    simpa [split, Nat.add_mod, Nat.mul_add_div] using hk
  have hKm : ∀ t, MeasurableSet (K t) :=
    fun t ↦ (isCompact_range (hsplit_cont t)).isClosed.measurableSet
  have hK_disj : Pairwise (Disjoint on K) := by
    intro t₁ t₂ ht
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z₁, rfl⟩ ⟨z₂, hfeq⟩
    apply ht
    have h1 := hf_inj hfeq.symm
    funext k
    have hk := congrFun h1 (2 * k)
    simpa [split] using hk
  -- Step 3: Since `μ` is `s`-finite, some `K t` has `μ (K t) = 0`, contradicting Sierpiński on `S`.
  have hpos_cnt : {t : ℕ → Bool | 0 < μ (K t)}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion hKm hK_disj
  have hex : ∃ t : ℕ → Bool, ¬ 0 < μ (K t) := by
    by_contra! hall
    have heq : {t : ℕ → Bool | 0 < μ (K t)} = Set.univ := eq_univ_of_forall hall
    exact not_countable_nat_bool (heq ▸ hpos_cnt)
  obtain ⟨t, ht0⟩ := hex
  have hKt0 : μ (K t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht0)
  have hKtS : K t ⊆ S := (range_subset_iff.mpr fun z ↦ hfB ⟨split t z, rfl⟩).trans hBS
  have hKt_cnt : (K t).Countable := hS.countable_of_measure_zero_of_subset hKtS hKt0
  exact not_countable_nat_bool
    ((mapsTo_image (fun z ↦ f (split t z)) Set.univ).countable_of_injOn (hsplit_inj t).injOn
      (by simpa [K] using hKt_cnt))

/-- In a Polish space `X` equipped with its Borel `σ`-algebra and an `s`-finite measure `μ`
vanishing on singletons, no uncountable `μ`-Sierpiński set `S` is `μ`-null-measurable. -/
theorem IsSierpinskiSet.not_nullMeasurableSet_of_not_countable {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [SFinite μ] [NullSingletonClass μ] {S : Set X} (hS : IsSierpinskiSet μ S)
    (hnc : ¬ S.Countable) : ¬ NullMeasurableSet S μ :=
  hS.not_nullMeasurableSet_of_forall_measurable_subset_null hnc fun _ hBm hBS ↦
    IsSierpinskiSet.measure_eq_zero_of_measurableSet_of_subset hS hBm hBS

/-- In a Polish space `X` equipped with its Borel `σ`-algebra and an `s`-finite measure `μ`
vanishing on singletons, every `μ`-null-measurable `μ`-Sierpiński set `S` is countable. -/
theorem IsSierpinskiSet.countable_of_nullMeasurableSet {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [SFinite μ] [NullSingletonClass μ] {S : Set X} (hS : IsSierpinskiSet μ S)
    (hSm : NullMeasurableSet S μ) : S.Countable := by
  by_contra hnc
  exact IsSierpinskiSet.not_nullMeasurableSet_of_not_countable hS hnc hSm

end PolishNonMeasurability

section TransfiniteConstruction

private lemma countable_Iio_aleph_one_ord_toType
    (α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Countable {β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType // β < α} := by
  have hlt : #{β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType // β < α} < Cardinal.aleph 1 :=
    (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  exact Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp hlt)

/-- **Sierpiński's transfinite construction under `CH` (general outer-regular form)**: in any
second-countable topological measurable space `X` equipped with an outer-regular measure `μ`
vanishing on singletons, if `E ⊆ X` has `μ E ≠ 0` and `Cardinal.ContinuumHypothesis` holds, then
there exists an uncountable `μ`-Sierpiński subset `S ⊆ E` of cardinality `ℵ₁`. -/
theorem exists_isSierpinskiSet_subset_of_continuumHypothesis
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    (μ : Measure X) [μ.OuterRegular] [NullSingletonClass μ] {E : Set X} (hE : μ E ≠ 0)
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set X, S ⊆ E ∧ #S = Cardinal.aleph 1 ∧ ¬ S.Countable ∧ IsSierpinskiSet μ S := by
  -- Step 1: Enumerate all `μ`-null `G_δ` subsets of `X` by `ω₁` using `CH`.
  let I : Type u := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hmkI : #I = Cardinal.aleph 1 := Cardinal.mk_ord_toType (Cardinal.aleph 1 : Cardinal.{u})
  let NullGδ : Type u := {G : Set X // IsGδ G ∧ μ G = 0}
  have hne_null : Nonempty NullGδ := ⟨⟨∅, IsGδ.empty, measure_empty⟩⟩
  have hle_null : #NullGδ ≤ #I := by
    let g : NullGδ → {G : Set X | IsGδ G} := fun G ↦ ⟨G.val, G.property.1⟩
    have hg_inj : Function.Injective g :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {G : Set X | IsGδ G} → Set X) h)
    have hch_eq : (𝔠 : Cardinal.{u}) = Cardinal.aleph 1 :=
      Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mp hch
    rw [hmkI, ← hch_eq]
    exact (Cardinal.mk_le_of_injective hg_inj).trans (card_isGDelta_le_continuum X)
  obtain ⟨ι⟩ := (Cardinal.le_def NullGδ I).mp hle_null
  let enum : I → NullGδ := Function.invFun ι
  have henum_surj : Function.Surjective enum := Function.invFun_surjective ι.injective
  -- Step 2: Select `pt α ∈ E \ forb α` by transfinite recursion along `ω₁`.
  let forb : ∀ α : I, (∀ β : I, β < α → X) → Set X :=
    fun α prev ↦ (⋃ β : {β : I // β < α}, (enum β.val).val) ∪
      range (fun β : {β : I // β < α} ↦ prev β.val β.property)
  have hforb_null : ∀ (α : I) (prev : ∀ β : I, β < α → X), μ (forb α prev) = 0 := by
    intro α prev
    have : Countable {β : I // β < α} := countable_Iio_aleph_one_ord_toType α
    have h₁ : μ (⋃ β : {β : I // β < α}, (enum β.val).val) = 0 :=
      measure_iUnion_null fun β ↦ (enum β.val).property.2
    have h₂ : μ (range (fun β : {β : I // β < α} ↦ prev β.val β.property)) = 0 :=
      (countable_range _).measure_zero μ
    exact measure_union_null h₁ h₂
  have hdiff_ne : ∀ (α : I) (prev : ∀ β : I, β < α → X), (E \ forb α prev).Nonempty := by
    intro α prev
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact hE (measure_mono_null hne (hforb_null α prev))
  let step : ∀ α : I, (∀ β : I, β < α → X) → X := fun α prev ↦ (hdiff_ne α prev).some
  let pt : I → X := WellFounded.fix (wellFounded_lt (α := I)) step
  have hpt_mem : ∀ α : I, pt α ∈ E \ forb α (fun β _ ↦ pt β) := by
    intro α
    have heq : pt α = step α (fun β _ ↦ pt β) :=
      WellFounded.fix_eq (wellFounded_lt (α := I)) step α
    rw [heq]
    exact (hdiff_ne α (fun β _ ↦ pt β)).some_mem
  -- Step 3: Verify `pt` is injective, so `S := range pt` has cardinality `ℵ₁` and is uncountable.
  have hpt_inj : Function.Injective pt := by
    intro α₁ α₂ h
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact False.elim ((hpt_mem α₂).2 (Or.inr ⟨⟨α₁, hlt⟩, h⟩))
    · rfl
    · exact False.elim ((hpt_mem α₁).2 (Or.inr ⟨⟨α₂, hgt⟩, h.symm⟩))
  let S : Set X := range pt
  have hSE : S ⊆ E := range_subset_iff.mpr fun α ↦ (hpt_mem α).1
  have hcard : #S = Cardinal.aleph 1 := by
    rw [← Cardinal.lift_id #S, show S = range pt from rfl,
      Cardinal.mk_range_eq_of_injective hpt_inj, Cardinal.lift_id, hmkI]
  have hnc : ¬ S.Countable := by
    intro hcnt
    have hle : #S ≤ ℵ₀ := hcnt.le_aleph0
    rw [hcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  -- Step 4: Verify `IsSierpinskiSet μ S` using the outer-regular `G_δ` characterization.
  have hSierp : IsSierpinskiSet μ S := by
    rw [isSierpinskiSet_iff_isGDelta]
    intro G hG hG0
    obtain ⟨α, hα⟩ := henum_surj ⟨G, hG, hG0⟩
    have hG_eq : (enum α).val = G := congrArg Subtype.val hα
    have hIio : Countable {β : I // β < α} := countable_Iio_aleph_one_ord_toType α
    have hIic_cnt : (Iic α).Countable := by
      have heq : Iic α = Iio α ∪ {α} := by ext β; simp [le_iff_lt_or_eq]
      rw [heq]
      exact (Set.countable_coe_iff.mp hIio).union (countable_singleton α)
    refine (hIic_cnt.image pt).mono ?_
    rintro _ ⟨⟨γ, rfl⟩, hγG⟩
    refine ⟨γ, mem_Iic.mpr (not_lt.mp fun hlt ↦ ?_), rfl⟩
    exact (hpt_mem γ).2 (Or.inl (mem_iUnion.mpr ⟨⟨α, hlt⟩, hG_eq ▸ hγG⟩))
  exact ⟨S, hSE, hcard, hnc, hSierp⟩

/-- Under `Cardinal.ContinuumHypothesis`, every nondegenerate closed interval `[a, b] ⊆ ℝ`
(`a < b`) contains an uncountable Lebesgue Sierpiński set of cardinality `ℵ₁`. -/
theorem exists_isSierpinskiSet_Icc_of_lt_of_continuumHypothesis
    {a b : ℝ} (hab : a < b) (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set ℝ, S ⊆ Icc a b ∧ #S = Cardinal.aleph 1 ∧ ¬ S.Countable ∧
      IsSierpinskiSet volume S := by
  have hvol : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact exists_isSierpinskiSet_subset_of_continuumHypothesis volume hvol hch

/-- **Sierpiński's theorem under `CH` on `[0, 1]`**: assuming `Cardinal.ContinuumHypothesis`,
there exists an uncountable Lebesgue Sierpiński subset `S ⊆ [0, 1]` of cardinality `ℵ₁`. -/
theorem exists_uncountable_isSierpinskiSet_Icc_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set ℝ, S ⊆ Icc (0 : ℝ) 1 ∧ #S = Cardinal.aleph 1 ∧ ¬ S.Countable ∧
      IsSierpinskiSet volume S :=
  exists_isSierpinskiSet_Icc_of_lt_of_continuumHypothesis zero_lt_one hch

/-- **Sierpiński's theorem under `CH` on `ℝ`**: assuming `Cardinal.ContinuumHypothesis`, there
exists an uncountable Lebesgue Sierpiński subset `S ⊆ ℝ` of cardinality `ℵ₁`. -/
theorem exists_uncountable_isSierpinskiSet_of_continuumHypothesis
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set ℝ, #S = Cardinal.aleph 1 ∧ ¬ S.Countable ∧ IsSierpinskiSet volume S := by
  obtain ⟨S, -, hcard, hnc, hS⟩ :=
    exists_uncountable_isSierpinskiSet_Icc_of_continuumHypothesis hch
  exact ⟨S, hcard, hnc, hS⟩

end TransfiniteConstruction

end PaperLib.Descriptive

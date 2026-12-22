/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality

/-!
# Covering Numbers of Null Ideals

This module defines the covering number `PaperLib.MeasureTheory.Measure.covNull` of the null
ideal of an arbitrary measure `μ` on a measurable space `α` in `WithTop Cardinal.{u}`, and the
classical covering number `PaperLib.Cardinal.covLebesgueNull` of the Lebesgue null ideal on `ℝ`
(denoted `cov(𝓝)` in Cichoń's diagram). All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.Measure.covNull μ`: the least cardinality (in `WithTop Cardinal.{u}`)
  of a family `𝒜 : Set (Set α)` of `μ`-null sets whose union is `Set.univ`.
* `PaperLib.Cardinal.covLebesgueNull`: the least cardinality (in `Cardinal.{0}`) of a family of
  Lebesgue null subsets of `ℝ` covering `ℝ`.

## Main results

* `PaperLib.MeasureTheory.Measure.aleph_one_le_covNull`: `ℵ₁ ≤ μ.covNull` whenever
  `μ Set.univ ≠ 0`.
* `PaperLib.MeasureTheory.Measure.covNull_zero` and
  `PaperLib.MeasureTheory.Measure.covNull_of_isEmpty`: exact values of `(0 : Measure α).covNull`
  on nonempty and empty spaces.
* `PaperLib.MeasureTheory.Measure.covNull_dirac`: `(Measure.dirac x).covNull = ⊤`.
* `PaperLib.Cardinal.aleph_one_le_covLebesgueNull` and
  `PaperLib.Cardinal.covLebesgueNull_le_continuum`: `ℵ₁ ≤ covLebesgueNull ≤ 𝔠`.
* `PaperLib.Cardinal.covLebesgueNull_eq_Icc_zero_one`: covering `ℝ` by Lebesgue null sets
  requires the same minimum cardinality as covering `[0, 1]`.

## References

* Tomek Bartoszyński and Haim I. Judah, *Set Theory: On the Structure of the Real Line*,
  A K Peters, Wellesley, MA, 1995, ISBN `1-56881-044-X`, `doi:10.1201/9781439863466`.
* John C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics, vol. 2,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4684-9339-9`.
* Andreas R. Blass, "Combinatorial Cardinal Characteristics of the Continuum", in
  *Handbook of Set Theory*, Springer, Dordrecht, 2009, `doi:10.1007/978-1-4020-5764-9_7`.
* Damian Sobota, *A small remark on small-dimensional normed barrelled spaces*, arXiv:2511.13355
  (2026) (source licensed under CC BY 4.0).

## Tags

cardinal invariant, null ideal, covering number, Lebesgue measure, Cichoń
-/

public section

universe u

namespace PaperLib

open scoped Cardinal

private lemma coe_sInf_card_eq {α : Type u} (P : Set α → Prop) (hne : ∃ 𝒜 : Set α, P 𝒜) :
    ((sInf {(#𝒜 : Cardinal.{u}) | (𝒜 : Set α) (_ : P 𝒜)} : Cardinal.{u}) :
      WithTop Cardinal.{u}) =
      sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set α) (_ : P 𝒜)} := by
  let T : Set Cardinal.{u} := {(#𝒜 : Cardinal.{u}) | (𝒜 : Set α) (_ : P 𝒜)}
  obtain ⟨𝒜₀, h𝒜₀⟩ := hne
  have hT : T.Nonempty := ⟨#𝒜₀, 𝒜₀, h𝒜₀, rfl⟩
  refine le_antisymm (le_sInf ?_) ?_
  · rintro c ⟨𝒜, h𝒜, rfl⟩
    exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow T) ⟨𝒜, h𝒜, rfl⟩)
  · obtain ⟨𝒜, h𝒜, hcard⟩ := csInf_mem hT
    have hle : sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set α) (_ : P 𝒜)} ≤
        (#𝒜 : WithTop Cardinal.{u}) :=
      sInf_le ⟨𝒜, h𝒜, rfl⟩
    rwa [hcard] at hle

section GeneralMeasures

open _root_.MeasureTheory Set

namespace MeasureTheory.Measure

variable {α : Type u} [MeasurableSpace α]

/-- The covering number of the `μ`-null ideal: the infimum in `WithTop Cardinal.{u}` of `#𝒜`
over all families `𝒜 : Set (Set α)` of `μ`-null sets covering `Set.univ`. -/
@[expose] noncomputable def covNull (μ : Measure α) : WithTop Cardinal.{u} :=
  sInf {(#𝒜 : WithTop Cardinal.{u}) |
    (𝒜 : Set (Set α)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ)}

/-- Unfolding lemma for `PaperLib.MeasureTheory.Measure.covNull`. -/
theorem covNull_def (μ : Measure α) :
    covNull μ =
      sInf {(#𝒜 : WithTop Cardinal.{u}) |
        (𝒜 : Set (Set α)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ)} := by
  rfl

/-- Any family of `μ`-null sets covering `Set.univ` bounds `covNull μ` from above. -/
theorem covNull_le_of_null_sUnion_eq_univ {μ : Measure α} {𝒜 : Set (Set α)}
    (hnull : ∀ A ∈ 𝒜, μ A = 0) (huniv : ⋃₀ 𝒜 = Set.univ) :
    covNull μ ≤ (#𝒜 : WithTop Cardinal.{u}) :=
  sInf_le ⟨𝒜, ⟨hnull, huniv⟩, rfl⟩

/-- Any indexed family `N : ι → Set α` of `μ`-null sets covering `Set.univ` bounds `covNull μ`
from above by `#ι`. -/
theorem covNull_le_mk_of_null_iUnion_eq_univ {μ : Measure α} {ι : Type u} {N : ι → Set α}
    (hnull : ∀ i, μ (N i) = 0) (huniv : ⋃ i, N i = Set.univ) :
    covNull μ ≤ (#ι : WithTop Cardinal.{u}) := by
  have hle : covNull μ ≤ (#(Set.range N) : WithTop Cardinal.{u}) :=
    covNull_le_of_null_sUnion_eq_univ
      (by rintro _ ⟨i, rfl⟩; exact hnull i)
      (by rw [Set.sUnion_range, huniv])
  exact hle.trans (WithTop.coe_le_coe.mpr _root_.Cardinal.mk_range_le)

/-- If `μ` vanishes on all singletons, then `covNull μ` is bounded above by `#α`. -/
theorem covNull_le_mk_of_nullSingletonClass {μ : Measure α} [NullSingletonClass μ] :
    covNull μ ≤ (#α : WithTop Cardinal.{u}) :=
  covNull_le_mk_of_null_iUnion_eq_univ (N := fun x : α ↦ ({x} : Set α))
    (fun x ↦ measure_singleton x) (Set.iUnion_of_singleton α)

/-- `covNull μ ≠ ⊤` if and only if `Set.univ` admits a cover by `μ`-null sets. -/
theorem covNull_ne_top_iff {μ : Measure α} :
    covNull μ ≠ ⊤ ↔ ∃ 𝒜 : Set (Set α), (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ := by
  constructor
  · intro hne
    by_contra! hno
    apply hne
    rw [covNull_def]
    have hmem :
        {(#𝒜 : WithTop Cardinal.{u}) |
          (𝒜 : Set (Set α)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ)} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro 𝒜 h𝒜 _
      exact hno 𝒜 h𝒜.1 h𝒜.2
    rw [hmem, WithTop.sInf_empty]
  · rintro ⟨𝒜, hnull, huniv⟩
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := #𝒜))
      (covNull_le_of_null_sUnion_eq_univ hnull huniv)

/-- `covNull μ = ⊤` if and only if no family of `μ`-null sets covers `Set.univ`. -/
theorem covNull_eq_top_iff {μ : Measure α} :
    covNull μ = ⊤ ↔ ¬ ∃ 𝒜 : Set (Set α), (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ := by
  rw [← covNull_ne_top_iff, not_not]

/-- If `μ` vanishes on singletons, then `covNull μ ≠ ⊤`. -/
theorem covNull_ne_top_of_nullSingletonClass {μ : Measure α} [NullSingletonClass μ] :
    covNull μ ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.coe_ne_top (a := #α))
    (covNull_le_mk_of_nullSingletonClass (μ := μ))

/-- Whenever a cover of `Set.univ` by `μ`-null sets exists, the infimum `covNull μ` is
attained by some cover `𝒜`. -/
theorem exists_null_sUnion_eq_univ_card_eq_covNull {μ : Measure α}
    (hcov : ∃ 𝒜 : Set (Set α), (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ) :
    ∃ 𝒜 : Set (Set α),
      (#𝒜 : WithTop Cardinal.{u}) = covNull μ ∧ (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ := by
  let T : Set Cardinal.{u} :=
    {#𝒜 | (𝒜 : Set (Set α)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ)}
  obtain ⟨𝒜₀, h𝒜₀⟩ := hcov
  have hT : T.Nonempty := ⟨#𝒜₀, 𝒜₀, h𝒜₀, rfl⟩
  obtain ⟨𝒜, h𝒜, hcard⟩ := csInf_mem hT
  refine ⟨𝒜, ?_, h𝒜.1, h𝒜.2⟩
  rw [hcard, coe_sInf_card_eq (fun 𝒜 ↦ (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ) ⟨𝒜₀, h𝒜₀⟩,
    ← covNull_def]

/-- When `μ` vanishes on singletons, there is a `μ`-null cover of `Set.univ` of cardinality
`covNull μ`. -/
theorem exists_null_sUnion_eq_univ_card_eq_covNull_of_nullSingletonClass {μ : Measure α}
    [NullSingletonClass μ] :
    ∃ 𝒜 : Set (Set α),
      (#𝒜 : WithTop Cardinal.{u}) = covNull μ ∧ (∀ A ∈ 𝒜, μ A = 0) ∧ ⋃₀ 𝒜 = Set.univ :=
  exists_null_sUnion_eq_univ_card_eq_covNull
    (covNull_ne_top_iff.mp covNull_ne_top_of_nullSingletonClass)

/-- A cardinal `κ` is strictly below `covNull μ` if and only if no family of at most `κ` many
`μ`-null sets covers `Set.univ`. -/
theorem lt_covNull_iff {μ : Measure α} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) < covNull μ ↔
      ∀ 𝒜 : Set (Set α), (∀ A ∈ 𝒜, μ A = 0) → #𝒜 ≤ κ → ⋃₀ 𝒜 ≠ Set.univ := by
  constructor
  · intro hlt 𝒜 hnull hle huniv
    have hcov : covNull μ ≤ (κ : WithTop Cardinal.{u}) :=
      (covNull_le_of_null_sUnion_eq_univ hnull huniv).trans (WithTop.coe_le_coe.mpr hle)
    exact not_le_of_gt hlt hcov
  · intro h
    by_contra! hle
    have hne : covNull μ ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := κ)) hle
    obtain ⟨𝒜, hcard, hnull, huniv⟩ :=
      exists_null_sUnion_eq_univ_card_eq_covNull (covNull_ne_top_iff.mp hne)
    rw [← hcard, WithTop.coe_le_coe] at hle
    exact h 𝒜 hnull hle huniv

/-- Any family of `μ`-null sets of cardinality strictly less than `covNull μ` fails to cover
`Set.univ`. -/
theorem exists_notMem_sUnion_of_card_lt_covNull {μ : Measure α} {𝒜 : Set (Set α)}
    (hnull : ∀ A ∈ 𝒜, μ A = 0) (hlt : (#𝒜 : WithTop Cardinal.{u}) < covNull μ) :
    ∃ x : α, x ∉ ⋃₀ 𝒜 := by
  have huniv : ⋃₀ 𝒜 ≠ Set.univ := lt_covNull_iff.mp hlt 𝒜 hnull le_rfl
  by_contra! h
  exact huniv (Set.eq_univ_iff_forall.mpr h)

/-- Any indexed family `N : ι → Set α` of `μ`-null sets with `#ι < covNull μ` leaves some
point uncovered. -/
theorem exists_notMem_iUnion_of_card_lt_covNull {μ : Measure α} {ι : Type u} {N : ι → Set α}
    (hnull : ∀ i, μ (N i) = 0) (hlt : (#ι : WithTop Cardinal.{u}) < covNull μ) :
    ∃ x : α, x ∉ ⋃ i, N i := by
  have hlt' : (#(Set.range N) : WithTop Cardinal.{u}) < covNull μ :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr _root_.Cardinal.mk_range_le) hlt
  obtain ⟨x, hx⟩ := exists_notMem_sUnion_of_card_lt_covNull
    (by rintro _ ⟨i, rfl⟩; exact hnull i) hlt'
  exact ⟨x, by simpa only [Set.sUnion_range] using hx⟩

/-- For any measure `μ` with `μ Set.univ ≠ 0`, at least `ℵ₁` many `μ`-null sets are required
to cover `Set.univ`. -/
theorem aleph_one_le_covNull {μ : Measure α} (hμ : μ Set.univ ≠ 0) :
    (_root_.Cardinal.aleph 1 : WithTop Cardinal.{u}) ≤ covNull μ := by
  rw [covNull_def]
  refine le_sInf ?_
  rintro c ⟨𝒜, ⟨hnull, huniv⟩, rfl⟩
  rw [WithTop.coe_le_coe, _root_.Cardinal.aleph_one_le_iff]
  by_contra! hle
  have hcount : 𝒜.Countable := _root_.Cardinal.le_aleph0_iff_set_countable.mp hle
  have hzero : μ (⋃₀ 𝒜) = 0 := (measure_sUnion_null_iff hcount).mpr hnull
  rw [huniv] at hzero
  exact hμ hzero

/-- On an empty measurable space, every measure has covering number `0`. -/
theorem covNull_of_isEmpty [IsEmpty α] (μ : Measure α) : covNull μ = 0 := by
  refine le_antisymm ?_ bot_le
  have hle : covNull μ ≤ (#(∅ : Set (Set α)) : WithTop Cardinal.{u}) :=
    covNull_le_of_null_sUnion_eq_univ (fun _ h ↦ False.elim h)
      (by rw [Set.sUnion_empty, Set.univ_eq_empty_iff.mpr ‹IsEmpty α›])
  simpa using hle

/-- On a nonempty measurable space, the zero measure has covering number `1`. -/
theorem covNull_zero [Nonempty α] : covNull (0 : Measure α) = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : covNull (0 : Measure α) ≤ (#({Set.univ} : Set (Set α)) : WithTop Cardinal.{u}) :=
      covNull_le_of_null_sUnion_eq_univ (fun _ _ ↦ rfl) (Set.sUnion_singleton Set.univ)
    simpa using hle
  · rw [covNull_def]
    refine le_sInf ?_
    rintro c ⟨𝒜, ⟨_, huniv⟩, rfl⟩
    obtain ⟨x⟩ := ‹Nonempty α›
    have hx : x ∈ ⋃₀ 𝒜 := huniv ▸ Set.mem_univ x
    obtain ⟨A, hA, _⟩ := Set.mem_sUnion.mp hx
    have hpos : (1 : Cardinal.{u}) ≤ #𝒜 := by
      by_contra! hlt
      rw [_root_.Cardinal.lt_one_iff, _root_.Cardinal.mk_eq_zero_iff] at hlt
      exact hlt.elim ⟨A, hA⟩
    exact WithTop.coe_le_coe.mpr hpos

/-- Every Dirac measure `Measure.dirac x` admits no cover of `Set.univ` by null sets, so its
covering number is `⊤`. -/
theorem covNull_dirac (x : α) : covNull (_root_.MeasureTheory.Measure.dirac x) = ⊤ := by
  rw [covNull_eq_top_iff]
  rintro ⟨𝒜, hnull, huniv⟩
  have hx : x ∈ ⋃₀ 𝒜 := huniv ▸ Set.mem_univ x
  obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp hx
  have hone : _root_.MeasureTheory.Measure.dirac x A = 1 :=
    _root_.MeasureTheory.Measure.dirac_apply_of_mem hxA
  have hzero : _root_.MeasureTheory.Measure.dirac x A = 0 := hnull A hA
  exact one_ne_zero (hone.symm.trans hzero)

/-- If `μ ≤ ν`, then every `ν`-null set is `μ`-null, so `covNull μ ≤ covNull ν`. -/
theorem covNull_mono {μ ν : Measure α} (h : μ ≤ ν) : covNull μ ≤ covNull ν := by
  rw [covNull_def, covNull_def]
  refine sInf_le_sInf ?_
  rintro c ⟨𝒜, ⟨hnull, huniv⟩, rfl⟩
  exact ⟨𝒜, ⟨fun A hA ↦ le_bot_iff.mp ((h A).trans_eq (hnull A hA)), huniv⟩, rfl⟩

end MeasureTheory.Measure

end GeneralMeasures

section LebesgueNull

open _root_.Cardinal _root_.MeasureTheory Set

namespace Cardinal

/-- The covering number of the Lebesgue null ideal on `ℝ`: the smallest cardinality of a
family of Lebesgue null subsets of `ℝ` covering `ℝ`. -/
@[expose] noncomputable def covLebesgueNull : Cardinal.{0} :=
  sInf {#𝒜 | (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ)}

/-- Unfolding lemma for `PaperLib.Cardinal.covLebesgueNull`. -/
theorem covLebesgueNull_def :
    covLebesgueNull =
      sInf {#𝒜 | (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ)} := by
  rfl

/-- Any family of Lebesgue null sets covering `ℝ` bounds `covLebesgueNull` from above. -/
theorem covLebesgueNull_le_of_null_sUnion_eq_univ {𝒜 : Set (Set ℝ)}
    (hnull : ∀ A ∈ 𝒜, volume A = 0) (huniv : ⋃₀ 𝒜 = Set.univ) :
    covLebesgueNull ≤ #𝒜 :=
  csInf_le (OrderBot.bddBelow _) ⟨𝒜, ⟨hnull, huniv⟩, rfl⟩

/-- Any indexed family `N : ι → Set ℝ` of Lebesgue null sets covering `ℝ` bounds
`covLebesgueNull` from above by `#ι`. -/
theorem covLebesgueNull_le_mk_of_null_iUnion_eq_univ {ι : Type u} {N : ι → Set ℝ}
    (hnull : ∀ i, volume (N i) = 0) (huniv : ⋃ i, N i = Set.univ) :
    lift.{u, 0} covLebesgueNull ≤ #ι := by
  have hle : covLebesgueNull ≤ #(Set.range N) :=
    covLebesgueNull_le_of_null_sUnion_eq_univ
      (by rintro _ ⟨i, rfl⟩; exact hnull i)
      (by rw [Set.sUnion_range, huniv])
  have hlift : lift.{u, 0} covLebesgueNull ≤ lift.{u, 0} #(Set.range N) :=
    lift_le.mpr hle
  exact hlift.trans (by simpa using (mk_range_le_lift (f := N)))

private theorem exists_singleton_null_sUnion_eq_univ :
    ∃ 𝒜 : Set (Set ℝ), (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ :=
  ⟨Set.range (fun x : ℝ ↦ ({x} : Set ℝ)),
    by rintro _ ⟨x, rfl⟩; exact Real.volume_singleton,
    by rw [Set.sUnion_range, Set.iUnion_of_singleton]⟩

/-- There exists a family of Lebesgue null sets covering `ℝ` of cardinality `covLebesgueNull`. -/
theorem exists_null_cover_card_eq_covLebesgueNull :
    ∃ 𝒜 : Set (Set ℝ),
      #𝒜 = covLebesgueNull ∧ (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ := by
  let S : Set Cardinal.{0} :=
    {#𝒜 | (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ)}
  obtain ⟨𝒜₀, h𝒜₀⟩ := exists_singleton_null_sUnion_eq_univ
  have hS : S.Nonempty := ⟨#𝒜₀, 𝒜₀, h𝒜₀, rfl⟩
  obtain ⟨𝒜, h𝒜, hcard⟩ := csInf_mem hS
  exact ⟨𝒜, hcard, h𝒜.1, h𝒜.2⟩

/-- Coercing `covLebesgueNull` to `WithTop Cardinal.{0}` agrees with
`PaperLib.MeasureTheory.Measure.covNull` for Lebesgue measure `volume` on `ℝ`. -/
theorem coe_covLebesgueNull_eq_covNull :
    (covLebesgueNull : WithTop Cardinal.{0}) =
      PaperLib.MeasureTheory.Measure.covNull (volume : Measure ℝ) := by
  rw [covLebesgueNull_def, PaperLib.MeasureTheory.Measure.covNull_def]
  exact coe_sInf_card_eq (fun 𝒜 : Set (Set ℝ) ↦ (∀ A ∈ 𝒜, volume A = 0) ∧ ⋃₀ 𝒜 = Set.univ)
    exists_singleton_null_sUnion_eq_univ

/-- A cardinal `κ` is strictly below `covLebesgueNull` if and only if no family of at most `κ`
many Lebesgue null sets covers `ℝ`. -/
theorem lt_covLebesgueNull_iff {κ : Cardinal.{0}} :
    κ < covLebesgueNull ↔
      ∀ 𝒜 : Set (Set ℝ), (∀ A ∈ 𝒜, volume A = 0) → #𝒜 ≤ κ → ⋃₀ 𝒜 ≠ Set.univ := by
  constructor
  · intro hlt 𝒜 hnull hle huniv
    exact not_le_of_gt hlt ((covLebesgueNull_le_of_null_sUnion_eq_univ hnull huniv).trans hle)
  · intro h
    obtain ⟨𝒜, hcard, hnull, huniv⟩ := exists_null_cover_card_eq_covLebesgueNull
    rw [← hcard]
    by_contra! hle
    exact h 𝒜 hnull hle huniv

/-- Any family of Lebesgue null sets of cardinality strictly below `covLebesgueNull` leaves some
real number uncovered. -/
theorem exists_notMem_sUnion_of_card_lt_covLebesgueNull {𝒜 : Set (Set ℝ)}
    (hnull : ∀ A ∈ 𝒜, volume A = 0) (hlt : #𝒜 < covLebesgueNull) :
    ∃ x : ℝ, x ∉ ⋃₀ 𝒜 := by
  have huniv : ⋃₀ 𝒜 ≠ Set.univ := lt_covLebesgueNull_iff.mp hlt 𝒜 hnull le_rfl
  by_contra! h
  exact huniv (Set.eq_univ_iff_forall.mpr h)

/-- Any indexed family `N : ι → Set ℝ` of Lebesgue null sets with `#ι < lift covLebesgueNull`
leaves some real number uncovered. -/
theorem exists_notMem_iUnion_of_card_lt_covLebesgueNull {ι : Type u} {N : ι → Set ℝ}
    (hnull : ∀ i, volume (N i) = 0) (hlt : #ι < lift.{u, 0} covLebesgueNull) :
    ∃ x : ℝ, x ∉ ⋃ i, N i := by
  have hlt' : #(Set.range N) < covLebesgueNull := by
    rw [← lift_lt.{0, u}]
    have hle : lift.{u, 0} #(Set.range N) ≤ #ι := by
      simpa using (mk_range_le_lift (f := N))
    exact lt_of_le_of_lt hle hlt
  obtain ⟨x, hx⟩ := exists_notMem_sUnion_of_card_lt_covLebesgueNull
    (by rintro _ ⟨i, rfl⟩; exact hnull i) hlt'
  exact ⟨x, by simpa only [Set.sUnion_range] using hx⟩

/-- Every cover of `ℝ` by Lebesgue null sets has cardinality at least `ℵ₁`. -/
theorem aleph_one_le_covLebesgueNull : ℵ₁ ≤ covLebesgueNull := by
  have hle : (ℵ₁ : WithTop Cardinal.{0}) ≤
      PaperLib.MeasureTheory.Measure.covNull (volume : Measure ℝ) := by
    apply PaperLib.MeasureTheory.Measure.aleph_one_le_covNull
    rw [Real.volume_univ]
    exact ENNReal.top_ne_zero
  rw [← coe_covLebesgueNull_eq_covNull, WithTop.coe_le_coe] at hle
  exact hle

/-- The covering number of the Lebesgue null ideal is at most the continuum `𝔠`. -/
theorem covLebesgueNull_le_continuum : covLebesgueNull ≤ 𝔠 := by
  have hle : covLebesgueNull ≤ #(Set.range (fun x : ℝ ↦ ({x} : Set ℝ))) :=
    covLebesgueNull_le_of_null_sUnion_eq_univ
      (by rintro _ ⟨x, rfl⟩; exact Real.volume_singleton)
      (by rw [Set.sUnion_range, Set.iUnion_of_singleton])
  exact hle.trans (mk_range_le.trans_eq mk_real)

private theorem volume_image_add_right_eq_zero {A : Set ℝ} (hA : volume A = 0) (c : ℝ) :
    volume ((fun x : ℝ ↦ x + c) '' A) = 0 := by
  have himg : (fun x : ℝ ↦ x + c) '' A = (fun x : ℝ ↦ x + (-c)) ⁻¹' A := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨y + (-c), hy, by simp⟩⟩
  rw [himg, measure_preimage_add_right]
  exact hA

/-- Covering `[0, 1]` by Lebesgue null sets requires the same minimum cardinality as covering
all of `ℝ`. -/
theorem covLebesgueNull_eq_Icc_zero_one :
    covLebesgueNull =
      sInf {#𝒜 |
        (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ Set.Icc (0 : ℝ) 1 ⊆ ⋃₀ 𝒜)} := by
  let S₁ : Set Cardinal.{0} :=
    {#𝒜 | (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ Set.Icc (0 : ℝ) 1 ⊆ ⋃₀ 𝒜)}
  obtain ⟨𝒜₀, h𝒜₀⟩ := exists_singleton_null_sUnion_eq_univ
  have hS₁ : S₁.Nonempty := ⟨#𝒜₀, 𝒜₀, ⟨h𝒜₀.1, h𝒜₀.2 ▸ Set.subset_univ _⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₁ ?_
    rintro c ⟨𝒜, ⟨hnull, hIcc⟩, rfl⟩
    have hunc : ℵ₀ ≤ #𝒜 := by
      by_contra! hlt
      have hcount : 𝒜.Countable := le_aleph0_iff_set_countable.mp hlt.le
      have hzero : volume (⋃₀ 𝒜) = 0 := (measure_sUnion_null_iff hcount).mpr hnull
      have hIcc_zero : volume (Set.Icc (0 : ℝ) 1) = 0 := measure_mono_null hIcc hzero
      rw [Real.volume_Icc] at hIcc_zero
      simp at hIcc_zero
    let N : ℤ × 𝒜 → Set ℝ := fun p ↦ (fun x : ℝ ↦ x + (p.1 : ℝ)) '' p.2.val
    have hN_null : ∀ p : ℤ × 𝒜, volume (N p) = 0 :=
      fun p ↦ volume_image_add_right_eq_zero (hnull p.2.val p.2.property) (p.1 : ℝ)
    have hN_univ : ⋃ p : ℤ × 𝒜, N p = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx0 : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
      have hx1 : x - (⌊x⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one x]
      obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp (hIcc ⟨hx0, hx1⟩)
      refine ⟨(⌊x⌋, ⟨A, hA⟩), x - (⌊x⌋ : ℝ), hxA, ?_⟩
      simp
    have hle : lift.{0, 0} covLebesgueNull ≤ #(ℤ × 𝒜) :=
      covLebesgueNull_le_mk_of_null_iUnion_eq_univ hN_null hN_univ
    rw [lift_id, mk_prod, mk_int] at hle
    simpa [aleph0_mul_eq hunc] using hle
  · obtain ⟨𝒜, hcard, hnull, huniv⟩ := exists_null_cover_card_eq_covLebesgueNull
    rw [← hcard]
    exact csInf_le (OrderBot.bddBelow _) ⟨𝒜, ⟨hnull, huniv ▸ Set.subset_univ _⟩, rfl⟩

/-- Any indexed family `N : ι → Set ℝ` of Lebesgue null sets with `#ι < lift covLebesgueNull`
leaves some point of `[0, 1]` uncovered. -/
theorem exists_notMem_iUnion_Icc_of_card_lt_covLebesgueNull {ι : Type u} {N : ι → Set ℝ}
    (hN : ∀ i, volume (N i) = 0) (hlt : #ι < lift.{u, 0} covLebesgueNull) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t ∉ ⋃ i, N i := by
  have hlt' : #(Set.range N) < covLebesgueNull := by
    rw [← lift_lt.{0, u}]
    have hle : lift.{u, 0} #(Set.range N) ≤ #ι := by
      simpa using (mk_range_le_lift (f := N))
    exact lt_of_le_of_lt hle hlt
  rw [covLebesgueNull_eq_Icc_zero_one] at hlt'
  have hnot : ¬ Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, N i := by
    intro hsub
    have hle : sInf {#𝒜 |
        (𝒜 : Set (Set ℝ)) (_ : (∀ A ∈ 𝒜, volume A = 0) ∧ Set.Icc (0 : ℝ) 1 ⊆ ⋃₀ 𝒜)}
        ≤ #(Set.range N) :=
      csInf_le (OrderBot.bddBelow _)
        ⟨Set.range N, ⟨by rintro _ ⟨i, rfl⟩; exact hN i, by rwa [Set.sUnion_range]⟩, rfl⟩
    exact not_le_of_gt hlt' hle
  exact Set.not_subset.mp hnot

end Cardinal

end LebesgueNull

end PaperLib

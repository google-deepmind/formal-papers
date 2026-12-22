/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Strict Borel Isomorphism of Atomless Standard Borel Measure Spaces

This module establishes the **Royden–Rokhlin Strict Borel Measure Space Isomorphism Theorem** for
atomless standard Borel spaces: any two standard Borel probability spaces (or finite measure spaces
of equal positive total mass) whose measures vanish on singletons (`NullSingletonClass`) admit a
strict everywhere-bijective Borel isomorphism `e : X ≃ᵐ Y` preserving measure in both directions
(`MeasurePreserving e μ ν` and `MeasurePreserving e.symm ν μ`).

Unlike one-way Monge transport (`MeasureTheory.Measure.exists_measurePreserving_of_nullSingleton`)
or almost-everywhere isomorphism modulo null sets
(`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`), the equivalence constructed here is
a genuine pointwise bijection between `X` and `Y` with measurable inverse:

1. **Uncountability and uncountable measurable null fibers**: any nonzero measure vanishing on
   singletons has an uncountable carrier; any pairwise disjoint family of measurable sets in a
   finite measure space has at most countably many positive-mass members; and every uncountable
   standard Borel space with a finite measure admits an uncountable measurable null set obtained by
   splitting Cantor space `ℕ → Bool` along even and odd coordinates.
2. **Strict Kuratowski–Rokhlin upgrade of mod-zero isomorphisms**: given uncountable standard Borel
   finite measure spaces `(X, μ)` and `(Y, ν)` and almost-everywhere mutually inverse
   measure-preserving maps `f : X → Y` and `g : Y → X`, excising uncountable measurable null sets
   from the measurable locus of mutual invertibility and gluing with Kuratowski's Borel isomorphism
   on the uncountable null complements yields a strict `e : X ≃ᵐ Y` agreeing almost everywhere
   with `f` and `g`.
3. **Royden–Rokhlin strict Borel isomorphism and canonical specializations**: strict Borel
   isomorphisms onto `(unitInterval, volume)`, between arbitrary atomless standard Borel probability
   or equal-finite-mass spaces, and onto `I × I` and `ι → I`.
4. **Examples and counterexamples**: a concrete volume-preserving isomorphism `I ≃ᵐ I × I` and
   counterexamples showing that `NullSingletonClass` and `μ Set.univ ≠ 0` cannot be dropped.

## Main results

* `MeasureTheory.Measure.not_countable_of_nullSingleton`,
  `MeasureTheory.Measure.not_countable_of_isProbabilityMeasure_of_nullSingleton`,
  `MeasureTheory.Measure.countable_setOf_measure_pos_of_disjoint`,
  `MeasureTheory.Measure.exists_measurableSet_not_countable_measure_zero`,
  `MeasureTheory.Measure.exists_measurableSet_not_countable_measure_zero_of_nullSingleton`:
  uncountability, countable positive-mass disjoint families, and existence of uncountable
  measurable null sets.
* `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_of_ae_inv`: strict
  Kuratowski–Rokhlin upgrade of almost-everywhere mutually inverse measure-preserving maps.
* `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_unitInterval`,
  `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_of_nullSingleton`,
  `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_of_measure_univ_eq`,
  `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_of_not_countable`,
  `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_unitInterval_prod`,
  `MeasureTheory.Measure.exists_measurableEquiv_measurePreserving_pi_unitInterval`: Royden–Rokhlin
  strict Borel isomorphism theorems and unit-interval/cube specializations.
* `MeasureTheory.Measure.exists_measurableEquiv_volume_unitInterval_prod`,
  `MeasureTheory.Measure.not_exists_measurePreserving_dirac_twoPoint`,
  `MeasureTheory.Measure.not_exists_measurableEquiv_dirac_twoPoint`,
  `MeasureTheory.Measure.not_exists_measurePreserving_dirac_volume_unitInterval`,
  `MeasureTheory.Measure.exists_measurePreserving_and_not_measurableEquiv_unitInterval`,
  `MeasureTheory.Measure.not_exists_measurableEquiv_zero_unit_unitInterval`: concrete isomorphism
  and hypothesis-sharpness counterexamples.

## References

* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York, Chapter
  VIII, Section 41, doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, xviii+402, Theorem 15.6 and Section 17.F (Theorem 17.41),
  doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9, MR1321597.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I: xviii+500 pp., Vol. II: xiv+575, Volume II, Chapter 9, Section 9.2 (Theorem 9.2.2),
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Facundo Mémoli, Tom Needham, *Comparison Results for Gromov-Wasserstein and Gromov-Monge
  Distances*, arXiv:2212.14123 (2022) (source licensed under CC0 1.0).

## Tags

optimal transport, standard Borel space, Borel isomorphism, atomless measure, Royden-Rokhlin
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal unitInterval

namespace MeasureTheory.Measure

/-! ### 1. Uncountability and uncountable measurable null sets -/

section UncountableNull

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  refine cantor_surjective (fun n ↦ {k : ℕ | f n k = true}) fun s ↦ ?_
  classical
  obtain ⟨n, hn⟩ := hf (fun k ↦ decide (k ∈ s))
  exact ⟨n, Set.ext fun k ↦ by simp [congr_fun hn k]⟩

private def natBoolProdMeasurableEquiv : (ℕ → Bool) ≃ᵐ (ℕ → Bool) × (ℕ → Bool) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ ℕ ↦ Bool) Equiv.natSumNatEquivNat.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ℕ ⊕ ℕ ↦ Bool))

/-- Any measure space carrying a measure `μ` that vanishes on singletons (`NullSingletonClass μ`)
and assigns nonzero mass to `Set.univ` is uncountable. -/
theorem not_countable_of_nullSingleton {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NullSingletonClass μ] (hμ : μ Set.univ ≠ 0) :
    ¬ Countable X := by
  intro hX
  exact hμ (Set.countable_univ.measure_zero μ)

/-- Every probability space carrying an atomless probability measure (`NullSingletonClass μ`) is
uncountable. -/
theorem not_countable_of_isProbabilityMeasure_of_nullSingleton {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ¬ Countable X :=
  not_countable_of_nullSingleton μ (by simp)

/-- In a finite measure space, at most countably many members of a pairwise disjoint indexed family
of measurable sets can have strictly positive measure. -/
theorem countable_setOf_measure_pos_of_disjoint {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : ι → Set X}
    (hF_meas : ∀ i, MeasurableSet (F i)) (hF_disj : Pairwise (Disjoint on F)) :
    {i : ι | 0 < μ (F i)}.Countable := by
  have htsum : ∑' i : ι, μ (F i) < ∞ :=
    (MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint μ hF_meas hF_disj).trans_lt
      (measure_lt_top μ _)
  have hsupp : (Function.support fun i : ι ↦ μ (F i)).Countable :=
    Summable.countable_support_ennreal htsum.ne
  convert hsupp using 1
  ext i
  simp [Function.mem_support, pos_iff_ne_zero]

/-- Every uncountable standard Borel space equipped with a finite measure admits an uncountable
measurable set of measure zero. -/
theorem exists_measurableSet_not_countable_measure_zero {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ N : Set X, MeasurableSet N ∧ ¬ N.Countable ∧ μ N = 0 := by
  let Φ : X ≃ᵐ (ℕ → Bool) × (ℕ → Bool) :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable hX).trans natBoolProdMeasurableEquiv
  let F : (ℕ → Bool) → Set X := fun s ↦ (Prod.fst ∘ Φ) ⁻¹' {s}
  have hF_meas : ∀ s, MeasurableSet (F s) := fun s ↦
    (measurable_fst.comp Φ.measurable) (measurableSet_singleton s)
  have hF_disj : Pairwise (Disjoint on F) := fun _ _ hs ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hs (Eq.symm hx₁ |>.trans hx₂)
  have hpos_cnt : {s : ℕ → Bool | 0 < μ (F s)}.Countable :=
    countable_setOf_measure_pos_of_disjoint μ hF_meas hF_disj
  have hex : ∃ s₀ : ℕ → Bool, s₀ ∉ {s : ℕ → Bool | 0 < μ (F s)} := by
    by_contra! hall
    have huniv : ({s : ℕ → Bool | 0 < μ (F s)} : Set (ℕ → Bool)) = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [huniv, Set.countable_univ_iff] at hpos_cnt
    exact not_countable_nat_bool hpos_cnt
  obtain ⟨s₀, hs₀⟩ := hex
  have hμ0 : μ (F s₀) = 0 := by
    simpa [pos_iff_ne_zero] using hs₀
  refine ⟨F s₀, hF_meas s₀, ?_, hμ0⟩
  intro hcnt
  have : Countable ↥(F s₀) := hcnt.to_subtype
  let ι : (ℕ → Bool) → ↥(F s₀) := fun t ↦
    ⟨Φ.symm (s₀, t), by simp [F]⟩
  have hι_inj : Injective ι := by
    intro t₁ t₂ ht
    have hval : Φ.symm (s₀, t₁) = Φ.symm (s₀, t₂) := Subtype.ext_iff.mp ht
    exact (Prod.mk.inj (Φ.symm.injective hval)).2
  exact not_countable_nat_bool hι_inj.countable

/-- Every standard Borel space carrying a nonzero finite measure that vanishes on singletons admits
an uncountable measurable set of measure zero. -/
theorem exists_measurableSet_not_countable_measure_zero_of_nullSingleton {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] (hμ : μ Set.univ ≠ 0) :
    ∃ N : Set X, MeasurableSet N ∧ ¬ N.Countable ∧ μ N = 0 :=
  exists_measurableSet_not_countable_measure_zero (not_countable_of_nullSingleton μ hμ) μ

end UncountableNull

/-! ### 2. Strict Kuratowski–Rokhlin Borel upgrade of mod-zero isomorphisms -/

section StrictUpgrade

private lemma measure_inter_preimage_compl_eq_zero
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {A : Set X} {B : Set Y}
    (hA : μ Aᶜ = 0) (hB_meas : MeasurableSet B) (hB : ν Bᶜ = 0) :
    μ (A ∩ f ⁻¹' B)ᶜ = 0 := by
  rw [Set.compl_inter]
  refine measure_union_null hA ?_
  change μ (f ⁻¹' Bᶜ) = 0
  rw [hf.measure_preimage hB_meas.compl.nullMeasurableSet]
  exact hB

private lemma measure_diff_union_preimage_compl_eq_zero
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {A₁ NX : Set X} {NY : Set Y}
    (hA₁ : μ A₁ᶜ = 0) (hNX : μ NX = 0)
    (hNY_meas : MeasurableSet NY) (hNY : ν NY = 0) :
    μ (A₁ \ (NX ∪ f ⁻¹' NY))ᶜ = 0 := by
  have hfNY : μ (f ⁻¹' NY) = 0 := by
    rw [hf.measure_preimage hNY_meas.nullMeasurableSet]
    exact hNY
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null hA₁ (measure_union_null hNX hfNY))
  by_cases hx₁ : x ∈ A₁
  · exact Or.inr (not_not.mp fun h ↦ hx ⟨hx₁, h⟩)
  · exact Or.inl hx₁

private lemma mem_excised_image {X Y : Type*} (f : X → Y) (g : Y → X)
    (NX : Set X) (NY : Set Y) {x : X}
    (hx : x ∈ ({x : X | g (f x) = x} ∩ f ⁻¹' {y : Y | f (g y) = y}) \ (NX ∪ f ⁻¹' NY)) :
    f x ∈ ({y : Y | f (g y) = y} ∩ g ⁻¹' {x : X | g (f x) = x}) \ (NY ∪ g ⁻¹' NX) := by
  rcases hx with ⟨⟨hxA₀, hxfB₀⟩, hxnot⟩
  have hgf : g (f x) = x := hxA₀
  refine ⟨⟨hxfB₀, ?_⟩, ?_⟩
  · change g (f (g (f x))) = g (f x)
    rw [hgf]
    exact hgf
  · rintro (hfxNY | hgfxNX)
    · exact hxnot (Or.inr hfxNY)
    · change g (f x) ∈ NX at hgfxNX
      rw [hgf] at hgfxNX
      exact hxnot (Or.inl hgfxNX)

private lemma not_countable_compl_of_subset
    {X : Type*} {N A : Set X} (hN_unc : ¬ N.Countable) (hsub : N ⊆ Aᶜ) :
    ¬ Countable ↥Aᶜ := by
  rw [Set.countable_coe_iff]
  exact fun hcnt ↦ hN_unc (Set.Countable.mono hsub hcnt)

/-- **Kuratowski–Rokhlin strict upgrade of almost-everywhere measure space isomorphisms.**
Given uncountable standard Borel spaces `X` and `Y` equipped with finite measures `μ` and `ν`,
any pair of measure-preserving maps `f : X → Y` and `g : Y → X` that are almost-everywhere mutual
inverses can be modified on measurable null sets to produce a strict everywhere-bijective Borel
isomorphism `e : X ≃ᵐ Y` that preserves measure in both directions and agrees almost everywhere
with `f` and `g`. -/
theorem exists_measurableEquiv_measurePreserving_of_ae_inv
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (hX : ¬ Countable X) (hY : ¬ Countable Y)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {f : X → Y} {g : Y → X}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (hfg : ∀ᵐ x ∂μ, g (f x) = x) (hgf : ∀ᵐ y ∂ν, f (g y) = y) :
    ∃ e : X ≃ᵐ Y,
      MeasurePreserving e μ ν ∧
      MeasurePreserving e.symm ν μ ∧
      (∀ᵐ x ∂μ, e x = f x) ∧
      (∀ᵐ y ∂ν, e.symm y = g y) := by
  classical
  -- Step 1: Isolate the measurable conull locus where `f` and `g` are mutually inverse.
  let A₀ : Set X := {x : X | g (f x) = x}
  let B₀ : Set Y := {y : Y | f (g y) = y}
  have hA₀_meas : MeasurableSet A₀ :=
    measurableSet_eq_fun (hg.measurable.comp hf.measurable) measurable_id
  have hB₀_meas : MeasurableSet B₀ :=
    measurableSet_eq_fun (hf.measurable.comp hg.measurable) measurable_id
  have hA₀_null : μ A₀ᶜ = 0 := ae_iff.mp hfg
  have hB₀_null : ν B₀ᶜ = 0 := ae_iff.mp hgf
  let A₁ : Set X := A₀ ∩ f ⁻¹' B₀
  let B₁ : Set Y := B₀ ∩ g ⁻¹' A₀
  have hA₁_meas : MeasurableSet A₁ := hA₀_meas.inter (hf.measurable hB₀_meas)
  have hB₁_meas : MeasurableSet B₁ := hB₀_meas.inter (hg.measurable hA₀_meas)
  have hA₁_null : μ A₁ᶜ = 0 :=
    measure_inter_preimage_compl_eq_zero hf hA₀_null hB₀_meas hB₀_null
  have hB₁_null : ν B₁ᶜ = 0 :=
    measure_inter_preimage_compl_eq_zero hg hB₀_null hA₀_meas hA₀_null
  -- Step 2: Excise uncountable measurable null sets so the complements are uncountable.
  obtain ⟨NX, hNX_meas, hNX_unc, hNX_null⟩ :=
    exists_measurableSet_not_countable_measure_zero hX μ
  obtain ⟨NY, hNY_meas, hNY_unc, hNY_null⟩ :=
    exists_measurableSet_not_countable_measure_zero hY ν
  let A₂ : Set X := A₁ \ (NX ∪ f ⁻¹' NY)
  let B₂ : Set Y := B₁ \ (NY ∪ g ⁻¹' NX)
  have hA₂_meas : MeasurableSet A₂ :=
    hA₁_meas.diff (hNX_meas.union (hf.measurable hNY_meas))
  have hB₂_meas : MeasurableSet B₂ :=
    hB₁_meas.diff (hNY_meas.union (hg.measurable hNX_meas))
  have hA₂_null : μ A₂ᶜ = 0 :=
    measure_diff_union_preimage_compl_eq_zero hf hA₁_null hNX_null hNY_meas hNY_null
  have hB₂_null : ν B₂ᶜ = 0 :=
    measure_diff_union_preimage_compl_eq_zero hg hB₁_null hNY_null hNX_meas hNX_null
  -- Step 3: Restrict `(f, g)` to a Borel isomorphism `eMain : A₂ ≃ᵐ B₂`.
  have hf_maps : ∀ ⦃x : X⦄, x ∈ A₂ → f x ∈ B₂ :=
    fun _ hx ↦ mem_excised_image f g NX NY hx
  have hg_maps : ∀ ⦃y : Y⦄, y ∈ B₂ → g y ∈ A₂ :=
    fun _ hy ↦ mem_excised_image g f NY NX hy
  let eMain : ↥A₂ ≃ᵐ ↥B₂ :=
    { toFun := fun x ↦ ⟨f x.val, hf_maps x.property⟩
      invFun := fun y ↦ ⟨g y.val, hg_maps y.property⟩
      left_inv := fun x ↦ Subtype.ext x.property.1.1
      right_inv := fun y ↦ Subtype.ext y.property.1.1
      measurable_toFun := (hf.measurable.comp measurable_subtypeVal).subtype_mk
      measurable_invFun := (hg.measurable.comp measurable_subtypeVal).subtype_mk }
  -- Step 4: Pair the uncountable Borel complements via Kuratowski's isomorphism `eNull`.
  have hA₂c_sb : StandardBorelSpace ↥A₂ᶜ := hA₂_meas.compl.standardBorel
  have hB₂c_sb : StandardBorelSpace ↥B₂ᶜ := hB₂_meas.compl.standardBorel
  have hA₂c_unc : ¬ Countable ↥A₂ᶜ :=
    not_countable_compl_of_subset hNX_unc fun _ hx hxA₂ ↦ hxA₂.2 (Or.inl hx)
  have hB₂c_unc : ¬ Countable ↥B₂ᶜ :=
    not_countable_compl_of_subset hNY_unc fun _ hy hyB₂ ↦ hyB₂.2 (Or.inl hy)
  let eNull : ↥A₂ᶜ ≃ᵐ ↥B₂ᶜ := PolishSpace.measurableEquivOfNotCountable hA₂c_unc hB₂c_unc
  -- Step 5: Glue `eMain` and `eNull` across `A₂ ⊔ A₂ᶜ` and `B₂ ⊔ B₂ᶜ`.
  let e : X ≃ᵐ Y :=
    (MeasurableEquiv.sumCompl hA₂_meas).symm.trans
      ((eMain.sumCongr eNull).trans (MeasurableEquiv.sumCompl hB₂_meas))
  have he_on_A₂ : ∀ ⦃x : X⦄, x ∈ A₂ → e x = f x := by
    intro x hx
    change (MeasurableEquiv.sumCompl hB₂_meas)
      ((eMain.sumCongr eNull) ((MeasurableEquiv.sumCompl hA₂_meas).symm x)) = f x
    have hsymm : (MeasurableEquiv.sumCompl hA₂_meas).symm x = Sum.inl ⟨x, hx⟩ := by
      apply (MeasurableEquiv.sumCompl hA₂_meas).injective
      rw [MeasurableEquiv.apply_symm_apply]
      rfl
    rw [hsymm]
    rfl
  have he_symm_on_B₂ : ∀ ⦃y : Y⦄, y ∈ B₂ → e.symm y = g y := by
    intro y hy
    have hgy : e (g y) = y := by
      rw [he_on_A₂ (hg_maps hy)]
      exact hy.1.1
    calc
      e.symm y = e.symm (e (g y)) := congrArg e.symm hgy.symm
      _ = g y := e.symm_apply_apply (g y)
  have he_ae : ∀ᵐ x ∂μ, e x = f x :=
    (ae_iff.mpr hA₂_null).mono fun x hx ↦ he_on_A₂ hx
  have he_symm_ae : ∀ᵐ y ∂ν, e.symm y = g y :=
    (ae_iff.mpr hB₂_null).mono fun y hy ↦ he_symm_on_B₂ hy
  have he_mp : MeasurePreserving e μ ν := hf.congr e.measurable (he_ae.mono fun _ h ↦ h.symm)
  exact ⟨e, he_mp, he_mp.symm e, he_ae, he_symm_ae⟩

end StrictUpgrade

/-! ### 3. Royden–Rokhlin strict Borel isomorphism and canonical specializations -/

section RoydenRokhlin

/-- Every atomless standard Borel probability space `(X, μ)` admits a strict measure-preserving
Borel isomorphism `e : X ≃ᵐ I` onto the unit interval `I = [0, 1]` equipped with Lebesgue
measure. -/
theorem exists_measurableEquiv_measurePreserving_unitInterval
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ e : X ≃ᵐ I,
      MeasurePreserving e μ (volume : Measure I) ∧
      MeasurePreserving e.symm (volume : Measure I) μ := by
  have : StandardBorelSpace I := measurableSet_Icc.standardBorel
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := μ.exists_mpModNull_equiv_unitInterval
  obtain ⟨e, he, he_symm, -, -⟩ :=
    exists_measurableEquiv_measurePreserving_of_ae_inv
      (not_countable_of_isProbabilityMeasure_of_nullSingleton μ)
      (not_countable_of_isProbabilityMeasure_of_nullSingleton (volume : Measure I))
      μ (volume : Measure I) hf hg hfg hgf
  exact ⟨e, he, he_symm⟩

/-- **Royden–Rokhlin Strict Borel Measure Space Isomorphism Theorem (probability spaces).**
Any two standard Borel probability spaces `(X, μ)` and `(Y, ν)` whose measures vanish on singletons
(`NullSingletonClass`) admit a strict everywhere-bijective Borel isomorphism `e : X ≃ᵐ Y` such that
`e` pushes `μ` forward to `ν` and `e.symm` pushes `ν` forward to `μ`. -/
theorem exists_measurableEquiv_measurePreserving_of_nullSingleton
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ e : X ≃ᵐ Y, MeasurePreserving e μ ν ∧ MeasurePreserving e.symm ν μ := by
  obtain ⟨eX, heX, -⟩ := exists_measurableEquiv_measurePreserving_unitInterval μ
  obtain ⟨eY, -, heY_symm⟩ := exists_measurableEquiv_measurePreserving_unitInterval ν
  let e : X ≃ᵐ Y := eX.trans eY.symm
  have he : MeasurePreserving e μ ν := heX.trans heY_symm
  exact ⟨e, he, he.symm e⟩

/-- **Royden–Rokhlin Strict Borel Measure Space Isomorphism Theorem (equal finite positive mass).**
Any two standard Borel spaces `(X, μ)` and `(Y, ν)` carrying atomless measures of equal nonzero
finite total mass (`0 < μ Set.univ < ∞` and `μ Set.univ = ν Set.univ`) admit a strict
measure-preserving Borel isomorphism `e : X ≃ᵐ Y`. -/
theorem exists_measurableEquiv_measurePreserving_of_measure_univ_eq
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [NullSingletonClass ν]
    (hμ : μ Set.univ ≠ 0) (hmass : μ Set.univ = ν Set.univ) :
    ∃ e : X ≃ᵐ Y, MeasurePreserving e μ ν ∧ MeasurePreserving e.symm ν μ := by
  have hμtop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  let c : ℝ≥0∞ := (μ Set.univ)⁻¹
  have : IsProbabilityMeasure (c • μ) :=
    ⟨by simp [c, _root_.smul_apply, ENNReal.inv_mul_cancel hμ hμtop]⟩
  have : IsProbabilityMeasure (c • ν) :=
    ⟨by simp [c, _root_.smul_apply, ← hmass, ENNReal.inv_mul_cancel hμ hμtop]⟩
  have : NullSingletonClass (c • μ) := ⟨fun x ↦ by simp [_root_.smul_apply]⟩
  have : NullSingletonClass (c • ν) := ⟨fun y ↦ by simp [_root_.smul_apply]⟩
  obtain ⟨e, he, -⟩ :=
    exists_measurableEquiv_measurePreserving_of_nullSingleton (c • μ) (c • ν)
  have he' : MeasurePreserving e μ ν := by
    simpa [c, smul_smul, ENNReal.mul_inv_cancel hμ hμtop] using he.smul_measure (μ Set.univ)
  exact ⟨e, he', he'.symm e⟩

/-- **Royden–Rokhlin Strict Borel Measure Space Isomorphism Theorem (uncountable carriers).**
On uncountable standard Borel spaces `X` and `Y`, any two atomless finite measures `μ` and `ν` of
equal total mass `μ Set.univ = ν Set.univ` (including `μ = 0` and `ν = 0`) admit a strict
measure-preserving Borel isomorphism `e : X ≃ᵐ Y`. -/
theorem exists_measurableEquiv_measurePreserving_of_not_countable
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (hX : ¬ Countable X) (hY : ¬ Countable Y)
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [NullSingletonClass ν]
    (hmass : μ Set.univ = ν Set.univ) :
    ∃ e : X ≃ᵐ Y, MeasurePreserving e μ ν ∧ MeasurePreserving e.symm ν μ := by
  by_cases hμ : μ Set.univ = 0
  · have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ
    have hν_zero : ν = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hμ)
    subst hμ_zero hν_zero
    let e : X ≃ᵐ Y := PolishSpace.measurableEquivOfNotCountable hX hY
    have he : MeasurePreserving e (0 : Measure X) (0 : Measure Y) := ⟨e.measurable, by simp⟩
    exact ⟨e, he, he.symm e⟩
  · exact exists_measurableEquiv_measurePreserving_of_measure_univ_eq μ ν hμ hmass

/-- Every atomless standard Borel probability space `(X, μ)` admits a strict measure-preserving
Borel isomorphism `e : X ≃ᵐ I × I` onto the unit square `[0, 1] × [0, 1]` equipped with planar
Lebesgue product measure `volume`. -/
theorem exists_measurableEquiv_measurePreserving_unitInterval_prod
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ e : X ≃ᵐ I × I,
      MeasurePreserving e μ (volume : Measure (I × I)) ∧
      MeasurePreserving e.symm (volume : Measure (I × I)) μ := by
  have : StandardBorelSpace I := measurableSet_Icc.standardBorel
  have hnull : NullSingletonClass (volume : Measure (I × I)) := by
    change NullSingletonClass ((volume : Measure I).prod (volume : Measure I))
    infer_instance
  exact exists_measurableEquiv_measurePreserving_of_nullSingleton μ (volume : Measure (I × I))

/-- Every atomless standard Borel probability space `(X, μ)` admits a strict measure-preserving
Borel isomorphism `e : X ≃ᵐ (ι → I)` onto the finite-dimensional unit cube `[0, 1]^ι`
(`[Fintype ι]`, `[Nonempty ι]`) equipped with product Lebesgue measure `volume`. -/
theorem exists_measurableEquiv_measurePreserving_pi_unitInterval
    {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Fintype ι] [Nonempty ι]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ e : X ≃ᵐ (ι → I),
      MeasurePreserving e μ (volume : Measure (ι → I)) ∧
      MeasurePreserving e.symm (volume : Measure (ι → I)) μ := by
  have : StandardBorelSpace I := measurableSet_Icc.standardBorel
  exact exists_measurableEquiv_measurePreserving_of_nullSingleton μ (volume : Measure (ι → I))

end RoydenRokhlin

/-! ### 4. Concrete examples and hypothesis-sharpness counterexamples -/

section Sharpness

/-- The unit interval `(I, volume)` and the unit square `(I × I, volume)` admit a strict
everywhere-bijective volume-preserving Borel isomorphism `e : I ≃ᵐ I × I`. -/
theorem exists_measurableEquiv_volume_unitInterval_prod :
    ∃ e : I ≃ᵐ I × I,
      MeasurePreserving e (volume : Measure I) (volume : Measure (I × I)) ∧
      MeasurePreserving e.symm (volume : Measure (I × I)) (volume : Measure I) := by
  have : StandardBorelSpace I := measurableSet_Icc.standardBorel
  exact exists_measurableEquiv_measurePreserving_unitInterval_prod (volume : Measure I)

/-- Sharpness of `NullSingletonClass`: on the standard Borel space `ℝ`, the probability measures
`Measure.dirac 0` and `(2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)` admit no
measure-preserving map `f : ℝ → ℝ`. -/
theorem not_exists_measurePreserving_dirac_twoPoint :
    ¬ ∃ f : ℝ → ℝ,
      MeasurePreserving f (Measure.dirac (0 : ℝ))
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) := by
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))
  rintro ⟨f, hf⟩
  have h1 : ν {f 0} = 1 := by
    rw [← hf.measure_preimage (measurableSet_singleton (f 0)).nullMeasurableSet]
    exact Measure.dirac_apply_of_mem rfl
  have hle : ν {f 0} ≤ (2 : ℝ≥0∞)⁻¹ := by
    simp only [ν, _root_.smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul]
    by_cases h0 : f 0 = 0
    · rw [h0]
      simp
    · by_cases h1' : f 0 = 1
      · rw [h1']
        simp
      · simp [h0, h1']
  rw [h1] at hle
  norm_num at hle

/-- Sharpness of `NullSingletonClass` for `MeasurableEquiv`: `Measure.dirac (0 : ℝ)` and
`(2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))` admit no measure-preserving
measurable equivalence `ℝ ≃ᵐ ℝ`. -/
theorem not_exists_measurableEquiv_dirac_twoPoint :
    ¬ ∃ e : ℝ ≃ᵐ ℝ,
      MeasurePreserving e (Measure.dirac (0 : ℝ))
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ))) := by
  rintro ⟨e, he⟩
  exact not_exists_measurePreserving_dirac_twoPoint ⟨e, he⟩

/-- Sharpness of source atomlessness on `unitInterval`: no measurable map `f : I → I` pushes
`Measure.dirac 0` forward to `volume`. -/
theorem not_exists_measurePreserving_dirac_volume_unitInterval :
    ¬ ∃ f : I → I, MeasurePreserving f (Measure.dirac 0) (volume : Measure I) := by
  rintro ⟨f, hf⟩
  have h1 : (volume : Measure I) {f 0} = 1 := by
    rw [← hf.measure_preimage (measurableSet_singleton (f 0)).nullMeasurableSet]
    exact Measure.dirac_apply_of_mem rfl
  simp only [measure_singleton, zero_ne_one] at h1

/-- Sharpness of target atomlessness on `unitInterval`: a one-way measure-preserving map
`f : I → I` from `(I, volume)` to `(I, Measure.dirac 0)` exists, yet no measurable equivalence
`e : I ≃ᵐ I` pushes `volume` forward to `Measure.dirac 0`. -/
theorem exists_measurePreserving_and_not_measurableEquiv_unitInterval :
    (∃ f : I → I, MeasurePreserving f (volume : Measure I) (Measure.dirac 0)) ∧
    ¬ ∃ e : I ≃ᵐ I, MeasurePreserving e (volume : Measure I) (Measure.dirac 0) := by
  refine ⟨⟨fun _ ↦ 0, measurable_const, by simp⟩, ?_⟩
  rintro ⟨e, he⟩
  exact not_exists_measurePreserving_dirac_volume_unitInterval ⟨e.symm, he.symm e⟩

/-- Sharpness of `μ Set.univ ≠ 0` in the equal-finite-mass theorem: `(Unit, 0)` and `(I, 0)` are
standard Borel finite measure spaces satisfying `NullSingletonClass` with equal total mass `0 = 0`,
yet admit no measurable equivalence `Unit ≃ᵐ I`. -/
theorem not_exists_measurableEquiv_zero_unit_unitInterval :
    ¬ ∃ e : Unit ≃ᵐ I,
      MeasurePreserving e (0 : Measure Unit) (0 : Measure I) ∧
      MeasurePreserving e.symm (0 : Measure I) (0 : Measure Unit) := by
  rintro ⟨e, -⟩
  have hcnt : Countable I := Countable.of_equiv Unit e.toEquiv
  exact not_countable_of_isProbabilityMeasure_of_nullSingleton (volume : Measure I) hcnt

end Sharpness

end MeasureTheory.Measure

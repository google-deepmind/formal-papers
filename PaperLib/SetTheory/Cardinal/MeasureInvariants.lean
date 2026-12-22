/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measure-Theoretic Cardinal Invariants and Non-Null Numbers

This module introduces the measure-theoretic non-null number `MeasureTheory.Measure.nonNullNumber`
(the uniformity $\mathrm{non}(\mathcal{N}_\mu)$ of the $\mu$-null ideal) together with its general
calculus, singleton-null lower bound $\aleph_1 \le \mathrm{non}(\mathcal{N}_\mu)$, and the
canonical specializations to Lebesgue measure on $\mathbb{R}$ (`Cardinal.lebesgueNonNullNumber`)
and on Euclidean space `EuclideanSpace ℝ (Fin n)` (`Cardinal.euclideanNonNullNumber`). All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.Measure.nonNullNumber`: the minimum cardinality of a subset `S : Set α` with
  nonzero outer measure `μ S ≠ 0` (defaulting to `0` when `μ = 0`).
* `Cardinal.lebesgueNonNullNumber`: the Lebesgue non-null number
  $\mathrm{non}(\mathcal{N}_{\mathbb{R}})$ on `ℝ`.
* `Cardinal.euclideanNonNullNumber`: the $n$-dimensional Euclidean non-null number
  $\mathrm{non}(\mathcal{N}_{\mathbb{R}^n})$ on `EuclideanSpace ℝ (Fin n)`.

## Main results

* `MeasureTheory.Measure.le_nonNullNumber_iff`,
  `MeasureTheory.Measure.exists_measure_ne_zero_card_eq_nonNullNumber`,
  `MeasureTheory.Measure.nonNullNumber_eq_zero_iff`, `MeasureTheory.Measure.nonNullNumber_le_mk`:
  threshold characterization, attainment, zero characterization, and cardinality upper bound.
* `MeasureTheory.Measure.nonNullNumber_le_of_le`, `MeasureTheory.Measure.nonNullNumber_smul`,
  `MeasureTheory.Measure.nonNullNumber_add`, `MeasureTheory.Measure.nonNullNumber_le_restrict`,
  `MeasureTheory.Measure.restrict_nonNullNumber_le`,
  `MeasureTheory.Measure.lift_nonNullNumber_map_measurableEquiv`,
  `MeasureTheory.MeasurePreserving.nonNullNumber_eq`: monotonicity, scalar/additive/restriction
  calculus, and measurable-equivalence invariance.
* `MeasureTheory.Measure.aleph_one_le_nonNullNumber`,
  `MeasureTheory.Measure.aleph_one_le_nonNullNumber_iff`,
  `MeasureTheory.Measure.nonNullNumber_eq_one_iff`,
  `MeasureTheory.Measure.nonNullNumber_eq_one_or_aleph_one_le`,
  `MeasureTheory.Measure.nonNullNumber_dirac`: singleton-null lower bound $\aleph_1 \le
  \mathrm{non}(\mathcal{N}_\mu)$, atomic dichotomy, and Dirac sharpness.
* `Cardinal.aleph_one_le_lebesgueNonNullNumber`, `Cardinal.lebesgueNonNullNumber_le_continuum`,
  `Cardinal.aleph_one_le_euclideanNonNullNumber`, `Cardinal.euclideanNonNullNumber_le_continuum`,
  `Cardinal.euclideanNonNullNumber_zero`, `Cardinal.euclideanNonNullNumber_one`: unconditional
  bounds $\aleph_1 \le \mathrm{non}(\mathcal{N}_{\mathbb{R}^n}) \le \mathfrak{c}$ for `n ≠ 0`,
  boundary identifications, and `ℚ`/`[0, 1]`/`Measure.dirac` witnesses.

## References

* Tomek Bartoszyński and Haim I. Judah, *Set Theory: On the Structure of the Real Line*,
  A K Peters, Wellesley, MA, 1995, ISBN `1-56881-044-X`, `doi:10.1201/9781439863466`.
* John C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics, vol. 2,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4684-9339-9`.
* Andreas R. Blass, "Combinatorial Cardinal Characteristics of the Continuum", in *Handbook of Set
  Theory*, Springer, Dordrecht, 2009, `doi:10.1007/978-1-4020-5764-9_7`.
* Serhii Bardyla, *Extensions of Hindman's theorem via finite colorings of topological groups*,
  arXiv:2608.31088 (2026) (source licensed under CC BY 4.0).

## Tags

cardinal invariant, null ideal, non-null number, Lebesgue measure, Cichoń
-/

public section

open Set
open scoped Cardinal ENNReal Topology

universe u v

/-! ### General non-null number and characterization API -/

namespace MeasureTheory

namespace Measure

section Definitions

/-- The **non-null number** (uniformity of the null ideal) of a measure `μ` on a measurable space
`α`: the minimum cardinality of a subset `S : Set α` with nonzero outer measure `μ S ≠ 0`
(defaulting to `0` when `μ = 0`). -/
@[expose] noncomputable def nonNullNumber {α : Type u} [MeasurableSpace α]
    (μ : Measure α) : Cardinal.{u} :=
  sInf {c : Cardinal.{u} | ∃ S : Set α, #S = c ∧ μ S ≠ 0}

/-- Definitional formula for `MeasureTheory.Measure.nonNullNumber`. -/
theorem nonNullNumber_def {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    μ.nonNullNumber = sInf {c : Cardinal.{u} | ∃ S : Set α, #S = c ∧ μ S ≠ 0} :=
  rfl

end Definitions

section BasicAPI

variable {α : Type u} [MeasurableSpace α]

/-- Any subset `S : Set α` with nonzero measure `μ S ≠ 0` bounds `μ.nonNullNumber ≤ #S`. -/
theorem nonNullNumber_le_of_measure_ne_zero {μ : Measure α} {S : Set α} (hS : μ S ≠ 0) :
    μ.nonNullNumber ≤ #S := by
  rw [nonNullNumber_def]
  exact csInf_le' ⟨S, rfl, hS⟩

/-- Every subset `S : Set α` of cardinality strictly less than `μ.nonNullNumber` has measure
zero. -/
theorem measure_eq_zero_of_card_lt_nonNullNumber {μ : Measure α} {S : Set α}
    (hcard : #S < μ.nonNullNumber) : μ S = 0 := by
  by_contra hS
  exact hcard.not_ge (nonNullNumber_le_of_measure_ne_zero hS)

/-- The zero measure has `nonNullNumber` equal to `0`. -/
theorem nonNullNumber_eq_zero_of_eq_zero {μ : Measure α} (hμ : μ = 0) :
    μ.nonNullNumber = 0 := by
  have hemp : {c : Cardinal.{u} | ∃ S : Set α, #S = c ∧ μ S ≠ 0} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S _
    simp [hμ]
  rw [nonNullNumber_def, hemp, Cardinal.sInf_empty]

/-- The zero measure has `nonNullNumber` equal to `0`. -/
@[simp, grind =]
theorem nonNullNumber_zero : (0 : Measure α).nonNullNumber = 0 :=
  nonNullNumber_eq_zero_of_eq_zero rfl

/-- For every nonzero measure `μ` (`μ Set.univ ≠ 0`), there exists a non-null set `S : Set α` of
cardinality equal to `μ.nonNullNumber`. -/
theorem exists_measure_ne_zero_card_eq_nonNullNumber {μ : Measure α} (hμ : μ Set.univ ≠ 0) :
    ∃ S : Set α, μ S ≠ 0 ∧ #S = μ.nonNullNumber := by
  have hne : {c : Cardinal.{u} | ∃ S : Set α, #S = c ∧ μ S ≠ 0}.Nonempty :=
    ⟨#(Set.univ : Set α), Set.univ, rfl, hμ⟩
  rw [nonNullNumber_def]
  obtain ⟨S, hScard, hS⟩ := csInf_mem hne
  exact ⟨S, hS, hScard⟩

/-- Threshold characterization of lower bounds on `μ.nonNullNumber` when `μ Set.univ ≠ 0`:
`κ ≤ μ.nonNullNumber` if and only if every subset of cardinality strictly less than `κ` has
measure zero. -/
theorem le_nonNullNumber_iff {μ : Measure α} (hμ : μ Set.univ ≠ 0) {κ : Cardinal.{u}} :
    κ ≤ μ.nonNullNumber ↔ ∀ S : Set α, #S < κ → μ S = 0 := by
  refine ⟨fun h S hS ↦ measure_eq_zero_of_card_lt_nonNullNumber (hS.trans_le h), fun h ↦ ?_⟩
  obtain ⟨S, hS, hScard⟩ := exists_measure_ne_zero_card_eq_nonNullNumber hμ
  rw [← hScard]
  by_contra! hlt
  exact hS (h S hlt)

/-- For every nonzero measure `μ`, `μ.nonNullNumber ≤ #α`. -/
theorem nonNullNumber_le_mk {μ : Measure α} (hμ : μ Set.univ ≠ 0) :
    μ.nonNullNumber ≤ #α := by
  simpa only [Cardinal.mk_univ] using nonNullNumber_le_of_measure_ne_zero hμ

/-- Every nonzero measure has `1 ≤ μ.nonNullNumber`. -/
theorem one_le_nonNullNumber {μ : Measure α} (hμ : μ Set.univ ≠ 0) :
    1 ≤ μ.nonNullNumber := by
  rw [le_nonNullNumber_iff hμ]
  intro S hS
  rw [Cardinal.lt_one_iff, Cardinal.mk_eq_zero_iff] at hS
  have hSemp : S = ∅ := Set.eq_empty_of_isEmpty S
  rw [hSemp, measure_empty]

/-- `μ.nonNullNumber = 0` if and only if `μ = 0`. -/
@[simp, grind =]
theorem nonNullNumber_eq_zero_iff {μ : Measure α} : μ.nonNullNumber = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_, nonNullNumber_eq_zero_of_eq_zero⟩
  by_contra hne
  have h1 := one_le_nonNullNumber (measure_univ_ne_zero.mpr hne)
  rw [h] at h1
  exact not_lt_of_ge h1 zero_lt_one

/-- `0 < μ.nonNullNumber` if and only if `μ ≠ 0`. -/
theorem zero_lt_nonNullNumber_iff {μ : Measure α} : 0 < μ.nonNullNumber ↔ μ ≠ 0 := by
  rw [pos_iff_ne_zero, nonNullNumber_eq_zero_iff.ne]

end BasicAPI

/-! ### Calculus of `nonNullNumber` and atomless lower bound -/

section Calculus

/-- Monotonicity of `nonNullNumber` (antitone in the measure among nonzero measures): if `μ ≤ ν`
and `μ Set.univ ≠ 0`, then `ν.nonNullNumber ≤ μ.nonNullNumber`. -/
theorem nonNullNumber_le_of_le {α : Type u} [MeasurableSpace α] {μ ν : Measure α}
    (hle : μ ≤ ν) (hμ : μ Set.univ ≠ 0) : ν.nonNullNumber ≤ μ.nonNullNumber := by
  obtain ⟨S, hS, hScard⟩ := exists_measure_ne_zero_card_eq_nonNullNumber hμ
  rw [← hScard]
  exact nonNullNumber_le_of_measure_ne_zero
    fun hνS ↦ hS (nonpos_iff_eq_zero.mp ((hle S).trans_eq hνS))

/-- Scaling a measure by any nonzero scalar `c : ℝ≥0∞` preserves `nonNullNumber`. -/
@[simp, grind =]
theorem nonNullNumber_smul {α : Type u} [MeasurableSpace α] {c : ℝ≥0∞} (hc : c ≠ 0)
    (μ : Measure α) : (c • μ).nonNullNumber = μ.nonNullNumber := by
  have hset :
      {κ : Cardinal.{u} | ∃ S : Set α, #S = κ ∧ (c • μ) S ≠ 0} =
        {κ : Cardinal.{u} | ∃ S : Set α, #S = κ ∧ μ S ≠ 0} := by
    ext κ
    simp [smul_eq_mul, hc]
  rw [nonNullNumber_def, nonNullNumber_def, hset]

/-- The non-null number of a sum of two nonzero measures equals the minimum of their non-null
numbers. -/
theorem nonNullNumber_add {α : Type u} [MeasurableSpace α] {μ ν : Measure α}
    (hμ : μ Set.univ ≠ 0) (hν : ν Set.univ ≠ 0) :
    (μ + ν).nonNullNumber = min μ.nonNullNumber ν.nonNullNumber := by
  have hμν : (μ + ν) Set.univ ≠ 0 := by
    simp [hμ]
  refine le_antisymm ?_ ?_
  · exact le_min
      (nonNullNumber_le_of_le (Measure.le_add_right le_rfl) hμ)
      (nonNullNumber_le_of_le (Measure.le_add_left le_rfl) hν)
  · obtain ⟨S, hS, hScard⟩ := exists_measure_ne_zero_card_eq_nonNullNumber hμν
    rw [← hScard]
    rcases ne_or_eq (μ S) 0 with hSμ | hSμ
    · exact min_le_of_left_le (nonNullNumber_le_of_measure_ne_zero hSμ)
    · have hSν : ν S ≠ 0 := by
        intro h0
        apply hS
        simp [hSμ, h0]
      exact min_le_of_right_le (nonNullNumber_le_of_measure_ne_zero hSν)

/-- Restricting a measure to a non-null set `s` can only increase `nonNullNumber`. -/
theorem nonNullNumber_le_restrict {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : μ s ≠ 0) : μ.nonNullNumber ≤ (μ.restrict s).nonNullNumber := by
  apply nonNullNumber_le_of_le Measure.restrict_le_self
  rwa [Measure.restrict_apply_univ]

/-- The non-null number of `μ.restrict s` is at most `#s` whenever `μ s ≠ 0`. -/
theorem restrict_nonNullNumber_le {α : Type u} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : μ s ≠ 0) : (μ.restrict s).nonNullNumber ≤ #s := by
  have h1 : (μ.restrict s) s ≠ 0 := by
    rwa [Measure.restrict_apply_self]
  exact nonNullNumber_le_of_measure_ne_zero h1

/-- Cross-universe invariance of `nonNullNumber` under pushforward along a measurable
equivalence `e : α ≃ᵐ β`. -/
theorem lift_nonNullNumber_map_measurableEquiv {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (e : α ≃ᵐ β) :
    Cardinal.lift.{u, v} (μ.map e).nonNullNumber = Cardinal.lift.{v, u} μ.nonNullNumber := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have hμ : μ Set.univ ≠ 0 := measure_univ_ne_zero.mpr hμ0
    have hmap : (μ.map e) Set.univ ≠ 0 := by
      rw [e.map_apply, Set.preimage_univ]
      exact hμ
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS, hScard⟩ := exists_measure_ne_zero_card_eq_nonNullNumber hμ
      have hT : (μ.map e) (e '' S) ≠ 0 := by
        rwa [e.map_apply, e.injective.preimage_image]
      have hle : (μ.map e).nonNullNumber ≤ #(e '' S) :=
        nonNullNumber_le_of_measure_ne_zero hT
      have hcard : Cardinal.lift.{u, v} #(e '' S) = Cardinal.lift.{v, u} #S :=
        Cardinal.lift_mk_eq'.mpr ⟨(e.toEquiv.image S).symm⟩
      rw [← hScard, ← hcard]
      exact Cardinal.lift_le.mpr hle
    · obtain ⟨T, hT, hTcard⟩ := exists_measure_ne_zero_card_eq_nonNullNumber hmap
      have hS : μ (e ⁻¹' T) ≠ 0 := by
        rwa [← e.map_apply]
      have hle : μ.nonNullNumber ≤ #(e ⁻¹' T) :=
        nonNullNumber_le_of_measure_ne_zero hS
      have hpre : e ⁻¹' T = e.symm '' T := (e.toEquiv.image_symm_eq_preimage T).symm
      have hcard : Cardinal.lift.{v, u} #(e ⁻¹' T) = Cardinal.lift.{u, v} #T := by
        rw [hpre]
        exact Cardinal.lift_mk_eq'.mpr ⟨(e.symm.toEquiv.image T).symm⟩
      rw [← hTcard, ← hcard]
      exact Cardinal.lift_le.mpr hle

/-- Invariance of `nonNullNumber` under pushforward along a measurable equivalence within the same
universe. -/
@[simp, grind =]
theorem nonNullNumber_map_measurableEquiv {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) : (μ.map e).nonNullNumber = μ.nonNullNumber := by
  have h := lift_nonNullNumber_map_measurableEquiv μ e
  simpa only [Cardinal.lift_id] using h

/-- For any nonzero measure `μ` vanishing on singletons (`NullSingletonClass μ`), every countable
set has measure zero and hence `ℵ₁ ≤ μ.nonNullNumber`. -/
theorem aleph_one_le_nonNullNumber {α : Type u} [MeasurableSpace α] {μ : Measure α}
    [NullSingletonClass μ] (hμ : μ Set.univ ≠ 0) : ℵ₁ ≤ μ.nonNullNumber := by
  rw [le_nonNullNumber_iff hμ]
  intro S hS
  rw [Cardinal.lt_aleph_one_iff, Cardinal.le_aleph0_iff_set_countable] at hS
  exact hS.measure_zero μ

/-- A nonzero measure `μ` has `ℵ₁ ≤ μ.nonNullNumber` if and only if `μ` vanishes on all
singletons (`NullSingletonClass μ`). -/
theorem aleph_one_le_nonNullNumber_iff {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ ≠ 0) : ℵ₁ ≤ μ.nonNullNumber ↔ NullSingletonClass μ := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ aleph_one_le_nonNullNumber hμ⟩
  refine measure_eq_zero_of_card_lt_nonNullNumber ?_
  rw [Cardinal.mk_singleton]
  exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).trans_le h

/-- A measure `μ` has `μ.nonNullNumber = 1` if and only if some singleton has nonzero measure. -/
theorem nonNullNumber_eq_one_iff {α : Type u} [MeasurableSpace α] {μ : Measure α} :
    μ.nonNullNumber = 1 ↔ ∃ x : α, μ {x} ≠ 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : μ ≠ 0 := fun h0 ↦ one_ne_zero (h.symm.trans (nonNullNumber_eq_zero_of_eq_zero h0))
    obtain ⟨S, hS, hScard⟩ :=
      exists_measure_ne_zero_card_eq_nonNullNumber (measure_univ_ne_zero.mpr hne)
    rw [h, Cardinal.mk_set_eq_one_iff] at hScard
    obtain ⟨x, rfl⟩ := hScard
    exact ⟨x, hS⟩
  · rintro ⟨x, hx⟩
    have hμ : μ Set.univ ≠ 0 := fun h0 ↦ hx (measure_mono_null (Set.subset_univ _) h0)
    refine le_antisymm ?_ (one_le_nonNullNumber hμ)
    simpa only [Cardinal.mk_singleton] using nonNullNumber_le_of_measure_ne_zero hx

/-- Dichotomy for any nonzero measure `μ`: either some singleton has positive measure so
`μ.nonNullNumber = 1`, or `μ` vanishes on all singletons and `ℵ₁ ≤ μ.nonNullNumber`. -/
theorem nonNullNumber_eq_one_or_aleph_one_le {α : Type u} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ Set.univ ≠ 0) : μ.nonNullNumber = 1 ∨ ℵ₁ ≤ μ.nonNullNumber := by
  by_cases h : ∃ x : α, μ {x} ≠ 0
  · exact Or.inl (nonNullNumber_eq_one_iff.mpr h)
  · push Not at h
    have : NullSingletonClass μ := ⟨h⟩
    exact Or.inr (aleph_one_le_nonNullNumber hμ)

/-- Every Dirac point mass `Measure.dirac x` has `nonNullNumber` equal to `1` (showing that
singleton-nullity is essential for `ℵ₁ ≤ μ.nonNullNumber`). -/
@[simp, grind =]
theorem nonNullNumber_dirac {α : Type u} [MeasurableSpace α] (x : α) :
    (Measure.dirac x).nonNullNumber = 1 := by
  refine le_antisymm ?_ (one_le_nonNullNumber ?_)
  · have hsing : Measure.dirac x ({x} : Set α) ≠ 0 := by
      simp [Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    simpa only [Cardinal.mk_singleton] using nonNullNumber_le_of_measure_ne_zero hsing
  · simp [Measure.dirac_apply_of_mem (Set.mem_univ x)]

end Calculus

end Measure

/-- A measure-preserving measurable equivalence preserves `nonNullNumber`. -/
theorem MeasurePreserving.nonNullNumber_eq {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) :
    ν.nonNullNumber = μ.nonNullNumber := by
  rw [← he.map_eq, Measure.nonNullNumber_map_measurableEquiv]

end MeasureTheory

/-! ### Lebesgue and Euclidean non-null numbers and witnesses -/

namespace Cardinal

section LebesgueAndEuclidean

/-- The **Lebesgue non-null number** $\mathrm{non}(\mathcal{N}_{\mathbb{R}})$: the minimum
cardinality of a subset of `ℝ` having nonzero Lebesgue outer measure. -/
@[expose] noncomputable def lebesgueNonNullNumber : Cardinal.{0} :=
  (MeasureTheory.volume : MeasureTheory.Measure ℝ).nonNullNumber

/-- Definitional formula for `Cardinal.lebesgueNonNullNumber`. -/
theorem lebesgueNonNullNumber_def :
    lebesgueNonNullNumber = (MeasureTheory.volume : MeasureTheory.Measure ℝ).nonNullNumber :=
  rfl

/-- The **$n$-dimensional Euclidean non-null number** $\mathrm{non}(\mathcal{N}_{\mathbb{R}^n})$:
the minimum cardinality of a subset of `EuclideanSpace ℝ (Fin n)` having nonzero Lebesgue outer
measure. -/
@[expose] noncomputable def euclideanNonNullNumber (n : ℕ) : Cardinal.{0} :=
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).nonNullNumber

/-- Definitional formula for `Cardinal.euclideanNonNullNumber`. -/
theorem euclideanNonNullNumber_def (n : ℕ) :
    euclideanNonNullNumber n =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).nonNullNumber :=
  rfl

/-- Unconditional lower bound $\aleph_1 \le \mathrm{non}(\mathcal{N}_{\mathbb{R}})$. -/
theorem aleph_one_le_lebesgueNonNullNumber : ℵ₁ ≤ lebesgueNonNullNumber := by
  rw [lebesgueNonNullNumber_def]
  exact MeasureTheory.Measure.aleph_one_le_nonNullNumber (by simp)

/-- Unconditional upper bound $\mathrm{non}(\mathcal{N}_{\mathbb{R}}) \le \mathfrak{c}$. -/
theorem lebesgueNonNullNumber_le_continuum : lebesgueNonNullNumber ≤ 𝔠 := by
  rw [lebesgueNonNullNumber_def]
  exact (MeasureTheory.Measure.nonNullNumber_le_mk (by simp)).trans_eq mk_real

private theorem mk_euclideanSpace_eq_continuum_pow (n : ℕ) :
    #(EuclideanSpace ℝ (Fin n)) = 𝔠 ^ (n : Cardinal.{0}) := by
  rw [(WithLp.equiv 2 (Fin n → ℝ)).cardinal_eq, mk_pi, prod_const, lift_id, mk_real, mk_fintype,
    Fintype.card_fin, lift_natCast]

/-- For every `n : ℕ`, `#(EuclideanSpace ℝ (Fin n)) ≤ 𝔠`. -/
theorem mk_euclideanSpace_le_continuum (n : ℕ) : #(EuclideanSpace ℝ (Fin n)) ≤ 𝔠 := by
  rw [mk_euclideanSpace_eq_continuum_pow]
  have hle : (n : Cardinal.{0}) ≤ ℵ₀ := (natCast_lt_aleph0 (n := n)).le
  exact (power_le_power_left continuum_ne_zero hle).trans_eq continuum_power_aleph0

/-- For every nonzero dimension `[NeZero n]`, `#(EuclideanSpace ℝ (Fin n)) = 𝔠`. -/
theorem mk_euclideanSpace (n : ℕ) [NeZero n] : #(EuclideanSpace ℝ (Fin n)) = 𝔠 := by
  refine le_antisymm (mk_euclideanSpace_le_continuum n) ?_
  rw [mk_euclideanSpace_eq_continuum_pow]
  have hpos : (1 : Cardinal.{0}) ≤ n := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  calc
    𝔠 = 𝔠 ^ (1 : Cardinal.{0}) := (power_one 𝔠).symm
    _ ≤ 𝔠 ^ (n : Cardinal.{0}) := power_le_power_left continuum_ne_zero hpos

/-- For every nonzero dimension `[NeZero n]`, Lebesgue volume on `EuclideanSpace ℝ (Fin n)`
vanishes on singletons. -/
theorem nullSingletonClass_volume_euclideanSpace (n : ℕ) [NeZero n] :
    MeasureTheory.NullSingletonClass
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  infer_instance

/-- For every `n : ℕ`, `EuclideanSpace ℝ (Fin n)` has nonzero total volume. -/
theorem volume_univ_euclideanSpace_ne_zero (n : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) Set.univ ≠ 0 :=
  isOpen_univ.measure_ne_zero MeasureTheory.volume Set.univ_nonempty

/-- Unconditional lower bound $\aleph_1 \le \mathrm{non}(\mathcal{N}_{\mathbb{R}^n})$ for every
nonzero dimension `[NeZero n]`. -/
theorem aleph_one_le_euclideanNonNullNumber (n : ℕ) [NeZero n] :
    ℵ₁ ≤ euclideanNonNullNumber n := by
  have : MeasureTheory.NullSingletonClass
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
    nullSingletonClass_volume_euclideanSpace n
  rw [euclideanNonNullNumber_def]
  exact MeasureTheory.Measure.aleph_one_le_nonNullNumber (volume_univ_euclideanSpace_ne_zero n)

/-- Unconditional upper bound $\mathrm{non}(\mathcal{N}_{\mathbb{R}^n}) \le \mathfrak{c}$ for
every nonzero dimension `[NeZero n]`. -/
theorem euclideanNonNullNumber_le_continuum (n : ℕ) [NeZero n] :
    euclideanNonNullNumber n ≤ 𝔠 := by
  rw [euclideanNonNullNumber_def]
  exact (MeasureTheory.Measure.nonNullNumber_le_mk (volume_univ_euclideanSpace_ne_zero n)).trans_eq
    (mk_euclideanSpace n)

/-- Boundary case `n = 0`: `EuclideanSpace ℝ (Fin 0)` carries a Dirac point mass at `0`, so
`euclideanNonNullNumber 0 = 1` (showing `[NeZero n]` is necessary in
`aleph_one_le_euclideanNonNullNumber`). -/
@[simp, grind =]
theorem euclideanNonNullNumber_zero : euclideanNonNullNumber 0 = 1 := by
  rw [euclideanNonNullNumber_def, volume_euclideanSpace_eq_dirac,
    MeasureTheory.Measure.nonNullNumber_dirac]

/-- Identification `euclideanNonNullNumber 1 = lebesgueNonNullNumber`. -/
@[simp, grind =]
theorem euclideanNonNullNumber_one : euclideanNonNullNumber 1 = lebesgueNonNullNumber := by
  rw [euclideanNonNullNumber_def, lebesgueNonNullNumber_def]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ (Fin 1 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  let e2 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h1 : MeasureTheory.MeasurePreserving e1 MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have h2 : MeasureTheory.MeasurePreserving e2 MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact (h2.nonNullNumber_eq.trans h1.nonNullNumber_eq).symm

end LebesgueAndEuclidean

section Witnesses

/-- The canonical copy of `ℚ` inside `ℝ` has cardinality strictly smaller than
`lebesgueNonNullNumber`. -/
theorem mk_rat_lt_lebesgueNonNullNumber :
    #(Set.range ((↑) : ℚ → ℝ)) < lebesgueNonNullNumber := by
  have hle : #(Set.range ((↑) : ℚ → ℝ)) ≤ ℵ₀ := by
    calc
      #(Set.range ((↑) : ℚ → ℝ)) ≤ #ℚ := mk_range_le
      _ = ℵ₀ := mkRat
  exact hle.trans_lt (aleph0_lt_aleph_one.trans_le aleph_one_le_lebesgueNonNullNumber)

/-- Consequently, `ℚ ⊂ ℝ` has Lebesgue measure zero. -/
theorem volume_rat_eq_zero :
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  MeasureTheory.Measure.measure_eq_zero_of_card_lt_nonNullNumber
    mk_rat_lt_lebesgueNonNullNumber

/-- Combined cardinality-and-nullity witness on `ℚ ⊂ ℝ`. -/
theorem volume_lt_nonNullNumber :
    #(Set.range ((↑) : ℚ → ℝ)) < lebesgueNonNullNumber ∧
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  ⟨mk_rat_lt_lebesgueNonNullNumber, volume_rat_eq_zero⟩

/-- Positive non-null benchmark witness: the closed unit interval `[0, 1] ⊂ ℝ` has nonzero measure
and cardinality $\mathfrak{c}$, directly bounding `lebesgueNonNullNumber ≤ #(Set.Icc (0 : ℝ) 1)`. -/
theorem lebesgueNonNullNumber_le_mk_Icc_zero_one :
    lebesgueNonNullNumber ≤ #(Set.Icc (0 : ℝ) 1) := by
  rw [lebesgueNonNullNumber_def]
  exact MeasureTheory.Measure.nonNullNumber_le_of_measure_ne_zero (by simp)

/-- Sharpness witness on `ℝ`: the Dirac point mass `Measure.dirac x` has
`nonNullNumber (Measure.dirac x) = 1 < ℵ₁`. -/
theorem nonNullNumber_dirac_real_lt_aleph_one (x : ℝ) :
    (MeasureTheory.Measure.dirac x).nonNullNumber < ℵ₁ := by
  rw [MeasureTheory.Measure.nonNullNumber_dirac]
  exact one_lt_aleph0.trans aleph0_lt_aleph_one

end Witnesses

end Cardinal

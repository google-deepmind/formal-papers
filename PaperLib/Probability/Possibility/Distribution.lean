module

public import PaperLib.Probability.Possibility.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.Linarith

/-!
# Point Possibility Distributions, Complete Maxitivity, and Finite-vs-Infinite Representation

This module develops point possibility profiles, generated supremum set functions, complete
maxitivity, finite-space singleton representation, and the infinite-space separation on `ℕ`:

1. **Extended and real supremum set functions**: `ProbabilityTheory.possSet` (`Ω → ℝ≥0∞`) and
   `ProbabilityTheory.possSetReal` (`Ω → ℝ`), complete maxitivity over arbitrary indexed unions
   (`ProbabilityTheory.possSet_iUnion`, `ProbabilityTheory.possSetReal_iUnion`,
   `ProbabilityTheory.possSetReal_sUnion`), `ENNReal.ofReal` bridge
   (`ProbabilityTheory.ennreal_ofReal_possSetReal`), and normalized point possibility distributions
   (`ProbabilityTheory.IsPossibilityDist`, `ProbabilityTheory.IsRealPossibilityDist`).
2. **Complete-maxitivity characterization on arbitrary carriers**: an elementary possibility measure
   `P : Set Ω → ℝ` arises as `possSetReal L` for a normalized real point possibility distribution
   `L` (uniquely given by `L ω = P {ω}`) if and only if `P` is completely maxitive over nonempty
   families of events
   (`ProbabilityTheory.IsPossibilityMeasure.exists_isRealPossibilityDist_eq_iff_iUnion`,
   `ProbabilityTheory.IsPossibilityMeasure.exists_isRealPossibilityDist_eq_iff_sUnion`).
3. **Finite-space singleton bijection and infinite-space separation**: canonical equivalence
   `ProbabilityTheory.PossibilityMeasure.equivRealPossibilityDist` on `[Finite Ω]`, contrasted on
   `ℕ` with `ProbabilityTheory.infiniteSetPossibility`, which vanishes on all singletons, has
   cofinite conjugate necessity, fails countable maxitivity on `ℕ = ⋃ n : ℕ, {n}`, and admits no
   generating real or `ℝ≥0∞` point profile.

## Main declarations

* `ProbabilityTheory.possSet`, `ProbabilityTheory.IsPossibilityDist`,
  `ProbabilityTheory.possSetReal`, `ProbabilityTheory.IsRealPossibilityDist`: extended and real
  supremum set functions and normalized point possibility distributions.
* `ProbabilityTheory.possSet_iUnion`, `ProbabilityTheory.possSetReal_iUnion`,
  `ProbabilityTheory.IsPossibilityMeasure.exists_isRealPossibilityDist_eq_iff_iUnion`: complete
  maxitivity and characterization of distribution-generated possibility measures.
* `ProbabilityTheory.PossibilityMeasure.equivRealPossibilityDist`: canonical bijection between
  bundled possibility measures and normalized real point distributions on finite spaces.
* `ProbabilityTheory.infiniteSetPossibility`,
  `ProbabilityTheory.infiniteSetPossibility_iUnion_singleton_ne_iSup`,
  `ProbabilityTheory.not_exists_possSetReal_eq_infiniteSetPossibility`,
  `ProbabilityTheory.not_exists_possSet_eq_infiniteSetPossibility`: infinite-subset possibility
  measure on `ℕ` separating binary from countable and complete maxitivity.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Point possibility distributions and supremum set functions -/

section PointPossibilityDist
variable {Ω : Type*}

/-- The `ℝ≥0∞`-valued supremum set function `possSet L A := sSup (L '' A)` induced by a point
profile `L : Ω → ℝ≥0∞`. -/
noncomputable def possSet (L : Ω → ℝ≥0∞) (A : Set Ω) : ℝ≥0∞ := sSup (L '' A)

/-- Function-level unfolding of `possSet L`. -/
theorem possSet_def (L : Ω → ℝ≥0∞) : possSet L = fun A ↦ sSup (L '' A) := rfl

/-- Pointwise evaluation formula `possSet L A = sSup (L '' A)`. -/
theorem possSet_apply (L : Ω → ℝ≥0∞) (A : Set Ω) : possSet L A = sSup (L '' A) := rfl

/-- `possSet L` vanishes on the empty event `∅`. -/
@[simp, grind =] theorem possSet_empty (L : Ω → ℝ≥0∞) : possSet L ∅ = 0 := by simp [possSet_apply]

/-- On a singleton `{ω}`, `possSet L {ω}` recovers the point possibility `L ω`. -/
@[simp, grind =] theorem possSet_singleton (L : Ω → ℝ≥0∞) (ω : Ω) : possSet L {ω} = L ω := by
  simp [possSet_apply]

/-- On `Set.univ`, `possSet L Set.univ` equals `sSup (Set.range L)`. -/
theorem possSet_univ (L : Ω → ℝ≥0∞) : possSet L Set.univ = sSup (Set.range L) := by
  rw [possSet_apply, Set.image_univ]

/-- Every point `ω ∈ A` satisfies `L ω ≤ possSet L A`. -/
theorem le_possSet (L : Ω → ℝ≥0∞) {A : Set Ω} {ω : Ω} (hω : ω ∈ A) :
    L ω ≤ possSet L A := le_sSup (Set.mem_image_of_mem L hω)

/-- Upper-bound characterization `possSet L A ≤ c ↔ ∀ ω ∈ A, L ω ≤ c`. -/
@[simp] theorem possSet_le_iff {L : Ω → ℝ≥0∞} {A : Set Ω} {c : ℝ≥0∞} :
    possSet L A ≤ c ↔ ∀ ω ∈ A, L ω ≤ c := by
  rw [possSet_apply, sSup_le_iff, Set.forall_mem_image]

/-- Monotonicity of `possSet L` with respect to set inclusion. -/
theorem possSet_mono (L : Ω → ℝ≥0∞) {A B : Set Ω} (h : A ⊆ B) :
    possSet L A ≤ possSet L B := sSup_le_sSup (Set.image_mono h)

/-- Binary union maxitivity `possSet L (A ∪ B) = max (possSet L A) (possSet L B)`. -/
@[simp, grind =] theorem possSet_union (L : Ω → ℝ≥0∞) (A B : Set Ω) :
    possSet L (A ∪ B) = max (possSet L A) (possSet L B) := by
  apply le_antisymm
  · rw [possSet_le_iff]; rintro ω (hω | hω)
    · exact (le_possSet L hω).trans (le_max_left _ _)
    · exact (le_possSet L hω).trans (le_max_right _ _)
  · exact max_le (possSet_mono L Set.subset_union_left) (possSet_mono L Set.subset_union_right)

/-- Complete maxitivity of `possSet L` over arbitrary indexed unions `⋃ i, A i`. -/
theorem possSet_iUnion {ι : Type*} (L : Ω → ℝ≥0∞) (A : ι → Set Ω) :
    possSet L (⋃ i, A i) = ⨆ i, possSet L (A i) := by
  apply le_antisymm
  · rw [possSet_le_iff]; intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    exact (le_possSet L hi).trans (le_iSup (fun j ↦ possSet L (A j)) i)
  · exact iSup_le fun i ↦ possSet_mono L (Set.subset_iUnion A i)

/-- An `ℝ≥0∞`-valued point possibility distribution on `Ω` is a profile `L : Ω → ℝ≥0∞`
normalized by `sSup (Set.range L) = 1`. -/
def IsPossibilityDist (L : Ω → ℝ≥0∞) : Prop := sSup (Set.range L) = 1

/-- Definitional unfolding of `IsPossibilityDist`. -/
theorem isPossibilityDist_def (L : Ω → ℝ≥0∞) :
    IsPossibilityDist L = (sSup (Set.range L) = 1) := rfl

/-- Characterization of `IsPossibilityDist L` by `sSup (Set.range L) = 1`. -/
@[simp, grind =] theorem isPossibilityDist_iff {L : Ω → ℝ≥0∞} :
    IsPossibilityDist L ↔ sSup (Set.range L) = 1 := Iff.rfl

/-- Existence of a point possibility distribution `L : Ω → ℝ≥0∞` implies `Nonempty Ω`. -/
theorem IsPossibilityDist.nonempty {L : Ω → ℝ≥0∞} (hL : IsPossibilityDist L) : Nonempty Ω := by
  by_contra h
  have h0 : sSup (Set.range L) = 0 := by have := not_nonempty_iff.mp h; simp [Set.range_eq_empty L]
  exact one_ne_zero (hL.symm.trans h0)

/-- Every coordinate `L ω` of a point possibility distribution is at most `1`. -/
theorem IsPossibilityDist.le_one {L : Ω → ℝ≥0∞} (hL : IsPossibilityDist L) (ω : Ω) :
    L ω ≤ 1 := (le_sSup (Set.mem_range_self ω)).trans_eq hL

/-- For any point possibility distribution `L`, `possSet L` is an `ℝ≥0∞`-valued possibility
measure. -/
theorem IsPossibilityDist.isENNRealPossibilityMeasure_possSet {L : Ω → ℝ≥0∞}
    (hL : IsPossibilityDist L) : IsENNRealPossibilityMeasure (possSet L) :=
  ⟨possSet_empty L, (possSet_univ L).trans hL, possSet_union L⟩

/-- A profile `L : Ω → ℝ≥0∞` satisfies `IsPossibilityDist L` if and only if `possSet L`
satisfies `IsENNRealPossibilityMeasure`. -/
theorem isPossibilityDist_iff_isENNRealPossibilityMeasure_possSet {L : Ω → ℝ≥0∞} :
    IsPossibilityDist L ↔ IsENNRealPossibilityMeasure (possSet L) :=
  ⟨fun hL ↦ hL.isENNRealPossibilityMeasure_possSet, fun hP ↦ by
    rw [isPossibilityDist_iff, ← possSet_univ]; exact hP.map_univ⟩

/-- The real-valued supremum set function `possSetReal L A := sSup (L '' A)` induced by
`L : Ω → ℝ`. -/
noncomputable def possSetReal (L : Ω → ℝ) (A : Set Ω) : ℝ := sSup (L '' A)

/-- Function-level unfolding of `possSetReal L`. -/
theorem possSetReal_def (L : Ω → ℝ) : possSetReal L = fun A ↦ sSup (L '' A) := rfl

/-- Pointwise evaluation formula `possSetReal L A = sSup (L '' A)`. -/
theorem possSetReal_apply (L : Ω → ℝ) (A : Set Ω) : possSetReal L A = sSup (L '' A) := rfl

/-- `possSetReal L` vanishes on `∅`. -/
@[simp, grind =] theorem possSetReal_empty (L : Ω → ℝ) : possSetReal L ∅ = 0 := by
  simp [possSetReal_apply]

/-- On a singleton `{ω}`, `possSetReal L {ω}` recovers `L ω`. -/
@[simp, grind =] theorem possSetReal_singleton (L : Ω → ℝ) (ω : Ω) : possSetReal L {ω} = L ω := by
  simp [possSetReal_apply]

/-- On `Set.univ`, `possSetReal L Set.univ` equals `sSup (Set.range L)`. -/
theorem possSetReal_univ (L : Ω → ℝ) : possSetReal L Set.univ = sSup (Set.range L) := by
  rw [possSetReal_apply, Set.image_univ]

/-- Two real profiles induce the same `possSetReal` if and only if they are pointwise equal. -/
theorem possSetReal_inj {L₁ L₂ : Ω → ℝ} : possSetReal L₁ = possSetReal L₂ ↔ L₁ = L₂ :=
  ⟨fun h ↦ funext fun ω ↦ by simpa [possSetReal_singleton] using congrFun h {ω}, fun h ↦ h ▸ rfl⟩

/-- Any profile `L : Ω → ℝ` generating `P = possSetReal L` is uniquely determined on singletons
by `L ω = P {ω}`. -/
theorem eq_singleton_of_eq_possSetReal {P : Set Ω → ℝ} {L : Ω → ℝ}
    (h : P = possSetReal L) : L = fun ω ↦ P {ω} := by ext ω; simp [h]

/-- If `Set.range L` is bounded above, every `ω ∈ A` satisfies `L ω ≤ possSetReal L A`. -/
theorem le_possSetReal {L : Ω → ℝ} (hbdd : BddAbove (Set.range L))
    {A : Set Ω} {ω : Ω} (hω : ω ∈ A) : L ω ≤ possSetReal L A :=
  le_csSup (hbdd.mono (Set.image_subset_range L A)) (Set.mem_image_of_mem L hω)

/-- Nonnegativity `0 ≤ possSetReal L A` for any bounded-above nonnegative profile `L : Ω → ℝ`. -/
theorem possSetReal_nonneg {L : Ω → ℝ} (h0 : ∀ ω, 0 ≤ L ω) (hbdd : BddAbove (Set.range L))
    (A : Set Ω) : 0 ≤ possSetReal L A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨ω, hω⟩
  · simp
  · exact (h0 ω).trans (le_possSetReal hbdd hω)

/-- For bounded-above `L : Ω → ℝ` and nonnegative threshold `0 ≤ c`,
`possSetReal L A ≤ c ↔ ∀ ω ∈ A, L ω ≤ c`. -/
theorem possSetReal_le_iff {L : Ω → ℝ} (hbdd : BddAbove (Set.range L))
    {A : Set Ω} {c : ℝ} (hc : 0 ≤ c) :
    possSetReal L A ≤ c ↔ ∀ ω ∈ A, L ω ≤ c := by
  refine ⟨fun h ω hω ↦ (le_possSetReal hbdd hω).trans h, fun h ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using hc
  · rw [possSetReal_apply]; refine csSup_le (hA.image L) ?_
    rintro x ⟨ω, hω, rfl⟩; exact h ω hω

/-- Monotonicity of `possSetReal L` for bounded-above nonnegative profiles `L : Ω → ℝ`. -/
theorem possSetReal_mono {L : Ω → ℝ} (h0 : ∀ ω, 0 ≤ L ω) (hbdd : BddAbove (Set.range L))
    {A B : Set Ω} (h : A ⊆ B) : possSetReal L A ≤ possSetReal L B := by
  rw [possSetReal_le_iff hbdd (possSetReal_nonneg h0 hbdd B)]
  exact fun ω hω ↦ le_possSetReal hbdd (h hω)

/-- Binary union maxitivity `possSetReal L (A ∪ B) = max (possSetReal L A) (possSetReal L B)`
for bounded-above nonnegative profiles `L : Ω → ℝ`. -/
theorem possSetReal_union {L : Ω → ℝ} (h0 : ∀ ω, 0 ≤ L ω) (hbdd : BddAbove (Set.range L))
    (A B : Set Ω) :
    possSetReal L (A ∪ B) = max (possSetReal L A) (possSetReal L B) := by
  apply le_antisymm
  · rw [possSetReal_le_iff hbdd (le_max_of_le_left (possSetReal_nonneg h0 hbdd A))]
    rintro ω (hω | hω)
    · exact (le_possSetReal hbdd hω).trans (le_max_left _ _)
    · exact (le_possSetReal hbdd hω).trans (le_max_right _ _)
  · exact max_le (possSetReal_mono h0 hbdd Set.subset_union_left)
      (possSetReal_mono h0 hbdd Set.subset_union_right)

/-- Complete maxitivity of `possSetReal L` over nonempty indexed unions `⋃ i, A i` for
bounded-above nonnegative real profiles `L : Ω → ℝ`. -/
theorem possSetReal_iUnion {ι : Type*} [Nonempty ι] {L : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ L ω) (hbdd : BddAbove (Set.range L)) (A : ι → Set Ω) :
    possSetReal L (⋃ i, A i) = ⨆ i, possSetReal L (A i) := by
  obtain ⟨M, hM⟩ := hbdd
  have hfam : BddAbove (Set.range fun i ↦ possSetReal L (A i)) := by
    refine ⟨max M 0, ?_⟩
    rintro y ⟨i, rfl⟩
    exact (possSetReal_le_iff ⟨M, hM⟩ (le_max_right M 0)).mpr fun ω _ ↦
      (hM ⟨ω, rfl⟩).trans (le_max_left M 0)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hsup0 : 0 ≤ ⨆ i, possSetReal L (A i) :=
    (possSetReal_nonneg h0 ⟨M, hM⟩ (A i₀)).trans (le_ciSup hfam i₀)
  apply le_antisymm
  · rw [possSetReal_le_iff ⟨M, hM⟩ hsup0]
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    exact (le_possSetReal ⟨M, hM⟩ hi).trans (le_ciSup hfam i)
  · exact ciSup_le fun i ↦ possSetReal_mono h0 ⟨M, hM⟩ (Set.subset_iUnion A i)

/-- Complete maxitivity of `possSetReal L` over nonempty families `𝒜 : Set (Set Ω)`. -/
theorem possSetReal_sUnion {L : Ω → ℝ} (h0 : ∀ ω, 0 ≤ L ω) (hbdd : BddAbove (Set.range L))
    {𝒜 : Set (Set Ω)} (h𝒜 : 𝒜.Nonempty) :
    possSetReal L (⋃₀ 𝒜) = sSup (possSetReal L '' 𝒜) := by
  have : Nonempty ↥𝒜 := h𝒜.to_subtype
  rw [Set.sUnion_eq_iUnion, possSetReal_iUnion h0 hbdd, iSup, ← Set.image_eq_range]

/-- Bridge identity between `possSetReal` and `possSet` under `ENNReal.ofReal` for any
bounded-above profile `L : Ω → ℝ`. -/
theorem ennreal_ofReal_possSetReal {L : Ω → ℝ} (hbdd : BddAbove (Set.range L)) (A : Set Ω) :
    ENNReal.ofReal (possSetReal L A) = possSet (fun ω ↦ ENNReal.ofReal (L ω)) A := by
  have hle : possSet (fun ω ↦ ENNReal.ofReal (L ω)) A ≤ ENNReal.ofReal (possSetReal L A) :=
    possSet_le_iff.mpr fun ω hω ↦ ENNReal.ofReal_le_ofReal (le_possSetReal hbdd hω)
  apply le_antisymm _ hle
  have hne_top : possSet (fun ω ↦ ENNReal.ofReal (L ω)) A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hne_top, possSetReal_le_iff hbdd ENNReal.toReal_nonneg]
  intro ω hω
  rcases le_or_gt 0 (L ω) with h0ω | hneg
  · rw [← ENNReal.toReal_ofReal h0ω]
    exact ENNReal.toReal_mono hne_top (le_possSet (fun x ↦ ENNReal.ofReal (L x)) hω)
  · exact hneg.le.trans ENNReal.toReal_nonneg

/-- A real-valued point possibility distribution on `Ω` is a nonnegative bounded-above function
`L : Ω → ℝ` satisfying `sSup (Set.range L) = 1`. -/
def IsRealPossibilityDist (L : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ L ω) ∧ BddAbove (Set.range L) ∧ sSup (Set.range L) = 1

/-- Definitional unfolding of `IsRealPossibilityDist`. -/
theorem isRealPossibilityDist_def (L : Ω → ℝ) :
    IsRealPossibilityDist L =
      ((∀ ω, 0 ≤ L ω) ∧ BddAbove (Set.range L) ∧ sSup (Set.range L) = 1) := rfl

/-- Characterization of `IsRealPossibilityDist L` by nonnegativity, upper boundedness, and unit
supremum. -/
@[simp, grind =] theorem isRealPossibilityDist_iff {L : Ω → ℝ} :
    IsRealPossibilityDist L ↔
      (∀ ω, 0 ≤ L ω) ∧ BddAbove (Set.range L) ∧ sSup (Set.range L) = 1 := Iff.rfl

/-- Pointwise nonnegativity `0 ≤ L ω` of a real possibility distribution. -/
theorem IsRealPossibilityDist.nonneg {L : Ω → ℝ} (hL : IsRealPossibilityDist L) (ω : Ω) :
    0 ≤ L ω := hL.1 ω

/-- `Set.range L` is bounded above for any real possibility distribution `L`. -/
theorem IsRealPossibilityDist.bddAbove {L : Ω → ℝ} (hL : IsRealPossibilityDist L) :
    BddAbove (Set.range L) := hL.2.1

/-- Unit supremum `sSup (Set.range L) = 1` of a real possibility distribution. -/
theorem IsRealPossibilityDist.sSup_range {L : Ω → ℝ} (hL : IsRealPossibilityDist L) :
    sSup (Set.range L) = 1 := hL.2.2

/-- Pointwise upper bound `L ω ≤ 1` of a real possibility distribution. -/
theorem IsRealPossibilityDist.le_one {L : Ω → ℝ} (hL : IsRealPossibilityDist L) (ω : Ω) :
    L ω ≤ 1 := (le_csSup hL.bddAbove (Set.mem_range_self ω)).trans_eq hL.sSup_range

/-- Every coordinate `L ω` of a real possibility distribution lies in `Set.Icc 0 1`. -/
theorem IsRealPossibilityDist.mem_Icc {L : Ω → ℝ} (hL : IsRealPossibilityDist L) (ω : Ω) :
    L ω ∈ Set.Icc 0 1 := ⟨hL.nonneg ω, hL.le_one ω⟩

/-- Existence of a real possibility distribution on `Ω` implies `Nonempty Ω`. -/
theorem IsRealPossibilityDist.nonempty {L : Ω → ℝ} (hL : IsRealPossibilityDist L) :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : sSup (Set.range L) = 0 := by simp [Set.range_eq_empty L]
  exact one_ne_zero (hL.sSup_range.symm.trans h0)

/-- Composing a real possibility distribution `L` with `ENNReal.ofReal` yields an
`ℝ≥0∞`-valued point possibility distribution. -/
theorem IsRealPossibilityDist.isPossibilityDist_ofReal {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) :
    IsPossibilityDist (fun ω ↦ ENNReal.ofReal (L ω)) := by
  rw [isPossibilityDist_iff, ← possSet_univ, ← ennreal_ofReal_possSetReal hL.bddAbove,
    possSetReal_univ, hL.sSup_range, ENNReal.ofReal_one]

/-- For any real possibility distribution `L : Ω → ℝ`, `possSetReal L` satisfies
`IsPossibilityMeasure`. -/
theorem IsRealPossibilityDist.isPossibilityMeasure_possSetReal {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) : IsPossibilityMeasure (possSetReal L) :=
  ⟨possSetReal_empty L, (possSetReal_univ L).trans hL.sSup_range,
    possSetReal_union hL.nonneg hL.bddAbove⟩

/-- Bundled `PossibilityMeasure Ω` generated by a real possibility distribution `L : Ω → ℝ`. -/
noncomputable def IsRealPossibilityDist.toPossibilityMeasure {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) : PossibilityMeasure Ω :=
  hL.isPossibilityMeasure_possSetReal.toPossibilityMeasure

/-- Function-level unfolding of `IsRealPossibilityDist.toPossibilityMeasure`. -/
theorem IsRealPossibilityDist.toPossibilityMeasure_def {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) : ⇑hL.toPossibilityMeasure = possSetReal L := rfl

/-- Pointwise evaluation of `IsRealPossibilityDist.toPossibilityMeasure`. -/
@[simp, grind =] theorem IsRealPossibilityDist.toPossibilityMeasure_apply {L : Ω → ℝ}
    (hL : IsRealPossibilityDist L) (A : Set Ω) :
    hL.toPossibilityMeasure A = possSetReal L A := rfl

end PointPossibilityDist

/-! ### 2. Complete-maxitivity characterization, finite bijection, and separation on `ℕ` -/

section FiniteRepAndSeparation

/-- An elementary possibility measure `P : Set Ω → ℝ` on an arbitrary carrier `Ω` arises as
`possSetReal L` for a normalized real point possibility distribution `L` if and only if `P` is
completely maxitive over nonempty set families `𝒜 : Set (Set Ω)`. -/
theorem IsPossibilityMeasure.exists_isRealPossibilityDist_eq_iff_sUnion {Ω : Type*}
    {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) :
    (∃ L : Ω → ℝ, IsRealPossibilityDist L ∧ P = possSetReal L) ↔
      ∀ 𝒜 : Set (Set Ω), 𝒜.Nonempty → P (⋃₀ 𝒜) = sSup (P '' 𝒜) := by
  constructor
  · rintro ⟨L, hL, rfl⟩ 𝒜 h𝒜
    exact possSetReal_sUnion hL.nonneg hL.bddAbove h𝒜
  · intro hcomp
    let L : Ω → ℝ := fun ω ↦ P {ω}
    have h0 : ∀ ω, 0 ≤ L ω := fun ω ↦ hP.nonneg {ω}
    have hbdd : BddAbove (Set.range L) := ⟨1, by rintro _ ⟨ω, rfl⟩; exact hP.le_one {ω}⟩
    have hPeq : P = possSetReal L := by
      ext A
      rcases A.eq_empty_or_nonempty with rfl | hA
      · rw [hP.empty, possSetReal_empty]
      · let 𝒜 : Set (Set Ω) := (fun ω : Ω ↦ ({ω} : Set Ω)) '' A
        have hsU : ⋃₀ 𝒜 = A := by ext ω; simp [𝒜]
        have himg : P '' 𝒜 = L '' A := by ext y; simp [𝒜, L]
        calc P A = P (⋃₀ 𝒜) := by rw [hsU]
          _ = sSup (P '' 𝒜) := hcomp 𝒜 (hA.image _)
          _ = possSetReal L A := by rw [himg, possSetReal_apply]
    refine ⟨L, ⟨h0, hbdd, ?_⟩, hPeq⟩
    rw [← possSetReal_univ, ← hPeq, hP.univ]

/-- Indexed-family complete-maxitivity characterization on an arbitrary carrier `Ω : Type u`: an
elementary possibility measure `P : Set Ω → ℝ` arises from a normalized real point possibility
distribution if and only if `P (⋃ i, A i) = ⨆ i, P (A i)` for every nonempty `ι : Type u`. -/
theorem IsPossibilityMeasure.exists_isRealPossibilityDist_eq_iff_iUnion.{u}
    {Ω : Type u} {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) :
    (∃ L : Ω → ℝ, IsRealPossibilityDist L ∧ P = possSetReal L) ↔
      ∀ (ι : Type u) [Nonempty ι] (A : ι → Set Ω), P (⋃ i, A i) = ⨆ i, P (A i) := by
  constructor
  · rintro ⟨L, hL, rfl⟩ ι _ A
    exact possSetReal_iUnion hL.nonneg hL.bddAbove A
  · intro hcomp
    refine hP.exists_isRealPossibilityDist_eq_iff_sUnion.mpr fun 𝒜 h𝒜 ↦ ?_
    have : Nonempty ↥𝒜 := h𝒜.to_subtype
    rw [Set.sUnion_eq_iUnion, hcomp ↥𝒜 (fun S : ↥𝒜 ↦ S.val), iSup, ← Set.image_eq_range]

private lemma bddAbove_range_of_finite {Ω : Type*} [Finite Ω] (f : Ω → ℝ) :
    BddAbove (Set.range f) := by
  cases nonempty_fintype Ω
  rcases isEmpty_or_nonempty Ω with hE | hNE
  · simp [Set.range_eq_empty f]
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_⟩
    rintro y ⟨ω, rfl⟩
    exact Finset.le_sup' f (Finset.mem_univ ω)

/-- On a finite sample space `[Finite Ω]`, every possibility measure `P` is uniquely recovered
from its singleton values via `P A = possSetReal (fun ω ↦ P {ω}) A`. -/
theorem IsPossibilityMeasure.eq_possSetReal_singleton {Ω : Type*} [Finite Ω]
    {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A : Set Ω) :
    P A = possSetReal (fun ω ↦ P {ω}) A := by
  classical
  cases nonempty_fintype Ω
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [hP.empty, possSetReal_empty]
  · let s : Finset Ω := A.toFinset
    have hs : s.Nonempty := Set.toFinset_nonempty.mpr hA
    have hbi : (⋃ ω ∈ s, ({ω} : Set Ω)) = A := by ext ω; simp [s]
    rw [← hbi, hP.biUnion_finset_eq_sup' hs (fun ω ↦ ({ω} : Set Ω)), hbi]
    have hbdd : BddAbove (Set.range fun ω : Ω ↦ P {ω}) := bddAbove_range_of_finite _
    apply le_antisymm
    · exact Finset.sup'_le hs (fun ω ↦ P {ω}) fun ω hω ↦
        le_possSetReal hbdd (Set.mem_toFinset.mp hω)
    · obtain ⟨ω₀, hω₀⟩ := hA
      have hsup_nonneg : 0 ≤ s.sup' hs (fun ω ↦ P {ω}) :=
        (hP.nonneg {ω₀}).trans (Finset.le_sup' (fun ω ↦ P {ω}) (Set.mem_toFinset.mpr hω₀))
      rw [possSetReal_le_iff hbdd hsup_nonneg]
      exact fun ω hω ↦ Finset.le_sup' (fun x ↦ P {x}) (Set.mem_toFinset.mpr hω)

/-- On `[Finite Ω]`, the singleton trace `ω ↦ P {ω}` of any possibility measure `P` is a real
possibility distribution. -/
theorem IsPossibilityMeasure.isRealPossibilityDist_singleton {Ω : Type*} [Finite Ω]
    {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) :
    IsRealPossibilityDist (fun ω ↦ P {ω}) := by
  refine ⟨fun ω ↦ hP.nonneg {ω}, bddAbove_range_of_finite _, ?_⟩
  rw [← possSetReal_univ, ← hP.eq_possSetReal_singleton Set.univ, hP.univ]

/-- Singleton recovery `P A = possSetReal (fun ω ↦ P {ω}) A` for bundled `P : PossibilityMeasure Ω`
on a finite sample space. -/
theorem PossibilityMeasure.eq_possSetReal_singleton {Ω : Type*} [Finite Ω]
    (P : PossibilityMeasure Ω) (A : Set Ω) :
    P A = possSetReal (fun ω ↦ P {ω}) A :=
  (inferInstance : IsPossibilityMeasure P).eq_possSetReal_singleton A

/-- On `[Finite Ω]`, the singleton trace `ω ↦ P {ω}` of `P : PossibilityMeasure Ω` satisfies
`IsRealPossibilityDist`. -/
theorem PossibilityMeasure.isRealPossibilityDist_singleton {Ω : Type*} [Finite Ω]
    (P : PossibilityMeasure Ω) : IsRealPossibilityDist (fun ω ↦ P {ω}) :=
  (inferInstance : IsPossibilityMeasure P).isRealPossibilityDist_singleton

/-- On a finite sample space `[Finite Ω]`, every real possibility distribution attains its
unit supremum `L ω = 1` at some point `ω : Ω`. -/
theorem IsRealPossibilityDist.exists_eq_one {Ω : Type*} [Finite Ω]
    {L : Ω → ℝ} (hL : IsRealPossibilityDist L) : ∃ ω : Ω, L ω = 1 := by
  cases nonempty_fintype Ω
  have hne : (Finset.univ : Finset Ω).Nonempty := by
    have := hL.nonempty; exact Finset.univ_nonempty
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_eq_sup' hne L
  refine ⟨ω, ?_⟩
  rw [← hL.sSup_range, ← possSetReal_univ, hω.symm]
  apply le_antisymm
  · exact Finset.sup'_le hne L fun x _ ↦ le_possSetReal hL.bddAbove (Set.mem_univ x)
  · obtain ⟨x₀⟩ := hL.nonempty
    have hsup0 : 0 ≤ Finset.univ.sup' hne L :=
      (hL.nonneg x₀).trans (Finset.le_sup' L (Finset.mem_univ x₀))
    rw [possSetReal_le_iff hL.bddAbove hsup0]
    exact fun x _ ↦ Finset.le_sup' L (Finset.mem_univ x)

/-- On `[Finite Ω]`, every possibility measure assigns unit possibility `P {ω} = 1` to at least
one singleton. -/
theorem IsPossibilityMeasure.exists_singleton_eq_one {Ω : Type*} [Finite Ω]
    {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) : ∃ ω : Ω, P {ω} = 1 :=
  hP.isRealPossibilityDist_singleton.exists_eq_one

/-- Canonical bijection on a finite sample space `[Finite Ω]` between bundled possibility measures
`PossibilityMeasure Ω` and real point possibility distributions
`{L : Ω → ℝ // IsRealPossibilityDist L}`. -/
noncomputable def PossibilityMeasure.equivRealPossibilityDist {Ω : Type*} [Finite Ω] :
    PossibilityMeasure Ω ≃ {L : Ω → ℝ // IsRealPossibilityDist L} where
  toFun P := ⟨fun ω ↦ P {ω}, P.isRealPossibilityDist_singleton⟩
  invFun L := L.property.toPossibilityMeasure
  left_inv P := by ext A; exact (P.eq_possSetReal_singleton A).symm
  right_inv L := by ext ω; simp

/-- Forward evaluation of `PossibilityMeasure.equivRealPossibilityDist` at a point `ω : Ω`. -/
@[simp, grind =] theorem PossibilityMeasure.equivRealPossibilityDist_apply {Ω : Type*} [Finite Ω]
    (P : PossibilityMeasure Ω) (ω : Ω) :
    (PossibilityMeasure.equivRealPossibilityDist P).val ω = P {ω} := rfl

/-- Inverse evaluation of `PossibilityMeasure.equivRealPossibilityDist` on an event `A : Set Ω`. -/
@[simp, grind =] theorem PossibilityMeasure.equivRealPossibilityDist_symm_apply
    {Ω : Type*} [Finite Ω] (L : {L : Ω → ℝ // IsRealPossibilityDist L}) (A : Set Ω) :
    PossibilityMeasure.equivRealPossibilityDist.symm L A = possSetReal L.val A := rfl

/-- The `{0, 1}`-valued possibility measure on `ℕ` assigning `1` to infinite subsets and `0` to
finite subsets, witnessing the failure of singleton point-distribution representation without
arbitrary-union maxitivity. -/
noncomputable def infiniteSetPossibility : PossibilityMeasure ℕ where
  toFun A := by classical exact if A.Infinite then 1 else 0
  map_empty' := by classical simp
  map_univ' := by classical simp [Set.infinite_univ]
  map_union' A B := by
    classical
    by_cases hA : A.Infinite <;> by_cases hB : B.Infinite <;>
      simp [Set.infinite_union, hA, hB]

/-- Function-level unfolding of `infiniteSetPossibility`. -/
theorem infiniteSetPossibility_def :
    ⇑infiniteSetPossibility = fun A : Set ℕ ↦ by classical exact if A.Infinite then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `infiniteSetPossibility` under `[Decidable A.Infinite]`. -/
theorem infiniteSetPossibility_apply (A : Set ℕ) [Decidable A.Infinite] :
    infiniteSetPossibility A = if A.Infinite then 1 else 0 := by
  by_cases h : A.Infinite <;> simp [infiniteSetPossibility, h]

/-- Every infinite subset of `ℕ` has `infiniteSetPossibility` equal to `1`. -/
theorem infiniteSetPossibility_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    infiniteSetPossibility A = 1 := by
  classical simp [infiniteSetPossibility_apply, hA]

/-- Every finite subset of `ℕ` has `infiniteSetPossibility` equal to `0`. -/
theorem infiniteSetPossibility_of_finite {A : Set ℕ} (hA : A.Finite) :
    infiniteSetPossibility A = 0 := by
  classical simp [infiniteSetPossibility_apply, hA.not_infinite]

/-- `infiniteSetPossibility` vanishes on every singleton `{n}` in `ℕ`. -/
@[simp, grind =] theorem infiniteSetPossibility_singleton (n : ℕ) :
    infiniteSetPossibility {n} = 0 :=
  infiniteSetPossibility_of_finite (Set.finite_singleton n)

/-- `infiniteSetPossibility` assigns `1` to `Set.univ : Set ℕ`. -/
theorem infiniteSetPossibility_univ : infiniteSetPossibility Set.univ = 1 :=
  infiniteSetPossibility.apply_univ

/-- Every cofinite subset of `ℕ` (`Aᶜ.Finite`) has conjugate necessity `1` under
`infiniteSetPossibility`. -/
theorem necessity_infiniteSetPossibility_of_compl_finite {A : Set ℕ} (hA : Aᶜ.Finite) :
    necessity infiniteSetPossibility A = 1 := by
  rw [necessity_apply, infiniteSetPossibility_of_finite hA, sub_zero]

/-- Every subset of `ℕ` with infinite complement (`Aᶜ.Infinite`) has conjugate necessity `0`
under `infiniteSetPossibility`. -/
theorem necessity_infiniteSetPossibility_of_compl_infinite {A : Set ℕ} (hA : Aᶜ.Infinite) :
    necessity infiniteSetPossibility A = 0 := by
  rw [necessity_apply, infiniteSetPossibility_of_infinite hA, sub_self]

/-- Pointwise evaluation of the cofinite Fréchet necessity `necessity infiniteSetPossibility`. -/
theorem necessity_infiniteSetPossibility_apply (A : Set ℕ) [Decidable Aᶜ.Finite] :
    necessity infiniteSetPossibility A = if Aᶜ.Finite then 1 else 0 := by
  by_cases h : Aᶜ.Finite
  · simp [h, necessity_infiniteSetPossibility_of_compl_finite h]
  · simp [h, necessity_infiniteSetPossibility_of_compl_infinite (Set.not_finite.mp h)]

/-- Strict failure of countable maxitivity for `infiniteSetPossibility` on the singleton
partition `⋃ n : ℕ, {n} = Set.univ`. -/
theorem infiniteSetPossibility_iUnion_singleton_ne_iSup :
    infiniteSetPossibility (⋃ n : ℕ, ({n} : Set ℕ)) = 1 ∧
      (⨆ n : ℕ, infiniteSetPossibility {n}) = 0 := by
  have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
  exact ⟨by rw [huniv, infiniteSetPossibility_univ], by simp⟩

/-- No real profile `L : ℕ → ℝ` generates `infiniteSetPossibility` via `possSetReal`. -/
theorem not_exists_possSetReal_eq_infiniteSetPossibility :
    ¬ ∃ L : ℕ → ℝ, ⇑infiniteSetPossibility = possSetReal L := by
  rintro ⟨L, hL⟩
  have h0 : L = fun _ ↦ 0 := funext fun n ↦ by
    simpa [possSetReal_singleton] using (congrFun hL {n}).symm
  have huniv := congrFun hL Set.univ
  rw [infiniteSetPossibility_univ, h0, possSetReal_univ] at huniv
  norm_num [Set.range_const] at huniv

/-- No extended profile `L : ℕ → ℝ≥0∞` generates `infiniteSetPossibility` via `possSet`. -/
theorem not_exists_possSet_eq_infiniteSetPossibility :
    ¬ ∃ L : ℕ → ℝ≥0∞, (fun A : Set ℕ ↦ ENNReal.ofReal (infiniteSetPossibility A)) = possSet L := by
  rintro ⟨L, hL⟩
  have h0 : L = fun _ ↦ 0 := funext fun n ↦ by
    simpa [possSet_singleton] using (congrFun hL {n}).symm
  have huniv := congrFun hL Set.univ
  rw [infiniteSetPossibility_univ, ENNReal.ofReal_one, h0, possSet_univ] at huniv
  simp [Set.range_const] at huniv

/-- The singleton trace `n ↦ infiniteSetPossibility {n}` on `ℕ` fails to be a real possibility
distribution. -/
theorem not_isRealPossibilityDist_singleton_infiniteSetPossibility :
    ¬ IsRealPossibilityDist (fun n : ℕ ↦ infiniteSetPossibility {n}) := by simp

/-- Infinite-space separation theorem on `ℕ`: there exists an elementary possibility measure
`P : PossibilityMeasure ℕ` that vanishes on every singleton `P {n} = 0` yet disagrees with its
singleton supremum set function on `Set.univ`. -/
theorem exists_possibilityMeasure_nat_not_eq_possSetReal_singleton :
    ∃ P : PossibilityMeasure ℕ,
      (∀ n : ℕ, P {n} = 0) ∧ P Set.univ ≠ possSetReal (fun n ↦ P {n}) Set.univ := by
  refine ⟨infiniteSetPossibility, infiniteSetPossibility_singleton, ?_⟩
  have hzero : (fun n : ℕ ↦ infiniteSetPossibility {n}) = fun _ ↦ (0 : ℝ) :=
    funext infiniteSetPossibility_singleton
  rw [infiniteSetPossibility_univ, hzero, possSetReal_univ]; simp

end FiniteRepAndSeparation
end ProbabilityTheory

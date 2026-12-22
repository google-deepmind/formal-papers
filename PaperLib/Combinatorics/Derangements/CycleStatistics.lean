module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import TauCeti.Data.Finset.Inversions

import PaperLib.Combinatorics.Derangements.DerangementPolynomial
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Cycle Classification, Records, Crossings, Nestings, and the Inversion Formula

This module develops the foundational permutation statistics on `Equiv.Perm (Fin n)` underlying the
De Médicis--Viennot and Sokal--Zeng inversion identities:

1. **Five-way cycle classification**: Every `i : Fin n` is classified as a cycle peak, cycle
   valley, cycle double rise, cycle double fall, or fixed point (`fixedPointFinset`). We prove
   pairwise disjointness, the five-part sum equal to `n`, the excedance/deficiency decompositions,
   and `cyclePeakCount_eq_cycleValleyCount`.
2. **Records and antirecords**: Reusing `PaperLib.Equiv.Perm.leftToRightMaxima`, we define
   `rightToLeftMinima`, `exclusiveRecords`, `exclusiveAntirecords`, `recordAntirecords`, and
   `neitherRecordAntirecords`, proving their weak/strict excedance, deficiency, and fixed-point
   implications.
3. **Crossings, nestings, and pseudo-nestings**: We define index-refined and total upper/lower
   crossings and nestings together with pseudo-nestings, prove fixed-point upper/lower duality,
   vanishing outside strict excedances/deficiencies, and Sokal--Zeng's nesting characterizations of
   records, antirecords, and record-antirecords.
4. **Inversions**: Reusing `Finset.inversions` and `TauCeti.sign_eq_neg_one_pow_card_inversion`, we
   define `inversionCount`, prove `Perm.sign σ = (-1 : ℤˣ) ^ σ.inversionCount`, and establish the
   De Médicis--Viennot / Sokal--Zeng inversion formula `inversionCount_eq_cycle_cross_nest`.
5. **Witnesses**: Non-vacuity and sharpness witnesses on `Perm (Fin 4)` and `Perm (Fin 5)`.

## Main declarations

- `Equiv.Perm.IsCyclePeakAt`, `Equiv.Perm.IsCycleValleyAt`, `Equiv.Perm.IsCycleDoubleRiseAt`,
  `Equiv.Perm.IsCycleDoubleFallAt`, `Equiv.Perm.cyclePeakSet`, `Equiv.Perm.cyclePeakCount`,
  `Equiv.Perm.cycleValleySet`, `Equiv.Perm.cycleValleyCount`, `Equiv.Perm.cycleDoubleRiseSet`,
  `Equiv.Perm.cycleDoubleRiseCount`, `Equiv.Perm.cycleDoubleFallSet`,
  `Equiv.Perm.cycleDoubleFallCount`, `Equiv.Perm.cycleClassification_card_sum`,
  `Equiv.Perm.excedanceSet_eq_cycleValleySet_union_cycleDoubleRiseSet`,
  `Equiv.Perm.deficiencySet_eq_cyclePeakSet_union_cycleDoubleFallSet`,
  `Equiv.Perm.cyclePeakCount_eq_cycleValleyCount`.
- `Equiv.Perm.rightToLeftMinima`, `Equiv.Perm.exclusiveRecords`, `Equiv.Perm.exclusiveAntirecords`,
  `Equiv.Perm.recordAntirecords`, `Equiv.Perm.neitherRecordAntirecords`,
  `Equiv.Perm.le_apply_of_mem_leftToRightMaxima`, `Equiv.Perm.lt_apply_of_mem_exclusiveRecords`,
  `Equiv.Perm.apply_le_of_mem_rightToLeftMinima`, `Equiv.Perm.apply_lt_of_mem_exclusiveAntirecords`,
  `Equiv.Perm.apply_eq_of_mem_recordAntirecords`.
- `Equiv.Perm.upperCrossingsAt`, `Equiv.Perm.upperNestingsAt`, `Equiv.Perm.lowerCrossingsAt`,
  `Equiv.Perm.lowerNestingsAt`, `Equiv.Perm.pseudoNestingsAt`, `Equiv.Perm.upperCrossings`,
  `Equiv.Perm.lowerCrossings`, `Equiv.Perm.upperNestings`, `Equiv.Perm.lowerNestings`,
  `Equiv.Perm.pseudoNestings`, `Equiv.Perm.pseudoNestingsAt_eq_lower`,
  `Equiv.Perm.mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero`,
  `Equiv.Perm.mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero`,
  `Equiv.Perm.mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero`.
- `Equiv.Perm.inversionCount`, `Equiv.Perm.inversionCount_eq_card_filter`,
  `Equiv.Perm.sign_eq_neg_one_pow_inversionCount`, `Equiv.Perm.inversionCount_eq_cycle_cross_nest`.

## References

* Bishal Deb, Alan D. Sokal, *A remark on continued fractions for permutations and
  D-permutations with a weight $-1$ per cycle*, arXiv:2306.11500 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Five-way cycle classification of indices -/

section CycleClassification

variable {n : ℕ}

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a cycle peak at $i$ if $\sigma^{-1}(i) < i$ and
$\sigma(i) < i$. -/
def IsCyclePeakAt (σ : Perm (Fin n)) (i : Fin n) : Prop := σ⁻¹ i < i ∧ σ i < i

/-- Definitional characterization of `IsCyclePeakAt`. -/
@[simp, grind =] theorem isCyclePeakAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCyclePeakAt i ↔ σ⁻¹ i < i ∧ σ i < i := Iff.rfl

/-- Decidability of `IsCyclePeakAt`. -/
@[instance_reducible]
def instDecidablePredIsCyclePeakAt (σ : Perm (Fin n)) : DecidablePred σ.IsCyclePeakAt :=
  fun i ↦ inferInstanceAs (Decidable (σ⁻¹ i < i ∧ σ i < i))

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a cycle valley at $i$ if $i < \sigma^{-1}(i)$ and
$i < \sigma(i)$. -/
def IsCycleValleyAt (σ : Perm (Fin n)) (i : Fin n) : Prop := i < σ⁻¹ i ∧ i < σ i

/-- Definitional characterization of `IsCycleValleyAt`. -/
@[simp, grind =] theorem isCycleValleyAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCycleValleyAt i ↔ i < σ⁻¹ i ∧ i < σ i := Iff.rfl

/-- Decidability of `IsCycleValleyAt`. -/
@[instance_reducible]
def instDecidablePredIsCycleValleyAt (σ : Perm (Fin n)) : DecidablePred σ.IsCycleValleyAt :=
  fun i ↦ inferInstanceAs (Decidable (i < σ⁻¹ i ∧ i < σ i))

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a cycle double rise at $i$ if
$\sigma^{-1}(i) < i < \sigma(i)$. -/
def IsCycleDoubleRiseAt (σ : Perm (Fin n)) (i : Fin n) : Prop := σ⁻¹ i < i ∧ i < σ i

/-- Definitional characterization of `IsCycleDoubleRiseAt`. -/
@[simp, grind =] theorem isCycleDoubleRiseAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCycleDoubleRiseAt i ↔ σ⁻¹ i < i ∧ i < σ i := Iff.rfl

/-- Decidability of `IsCycleDoubleRiseAt`. -/
@[instance_reducible]
def instDecidablePredIsCycleDoubleRiseAt (σ : Perm (Fin n)) :
    DecidablePred σ.IsCycleDoubleRiseAt :=
  fun i ↦ inferInstanceAs (Decidable (σ⁻¹ i < i ∧ i < σ i))

/-- A permutation $\sigma \in \mathfrak{S}_n$ has a cycle double fall at $i$ if
$\sigma(i) < i < \sigma^{-1}(i)$. -/
def IsCycleDoubleFallAt (σ : Perm (Fin n)) (i : Fin n) : Prop := σ i < i ∧ i < σ⁻¹ i

/-- Definitional characterization of `IsCycleDoubleFallAt`. -/
@[simp, grind =] theorem isCycleDoubleFallAt_iff (σ : Perm (Fin n)) (i : Fin n) :
    σ.IsCycleDoubleFallAt i ↔ σ i < i ∧ i < σ⁻¹ i := Iff.rfl

/-- Decidability of `IsCycleDoubleFallAt`. -/
@[instance_reducible]
def instDecidablePredIsCycleDoubleFallAt (σ : Perm (Fin n)) :
    DecidablePred σ.IsCycleDoubleFallAt :=
  fun i ↦ inferInstanceAs (Decidable (σ i < i ∧ i < σ⁻¹ i))

attribute [local instance] instDecidablePredIsCyclePeakAt instDecidablePredIsCycleValleyAt
  instDecidablePredIsCycleDoubleRiseAt instDecidablePredIsCycleDoubleFallAt

/-- The cycle peak finset
$\{i \in \mathrm{Fin}\ n \mid \sigma^{-1}(i) < i \wedge \sigma(i) < i\}$. -/
def cyclePeakSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsCyclePeakAt := instDecidablePredIsCyclePeakAt σ
  Finset.univ.filter σ.IsCyclePeakAt

/-- Filtering representation of `cyclePeakSet`. -/
theorem cyclePeakSet_def (σ : Perm (Fin n)) :
    σ.cyclePeakSet = Finset.univ.filter σ.IsCyclePeakAt := rfl

/-- Membership in `σ.cyclePeakSet` holds if and only if `σ⁻¹ i < i ∧ σ i < i`. -/
@[simp, grind =] theorem mem_cyclePeakSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.cyclePeakSet ↔ σ⁻¹ i < i ∧ σ i < i := by simp [cyclePeakSet_def]

/-- The cycle peak count $\mathrm{cpeak}(\sigma) = \lvert\mathrm{Cpeak}(\sigma)\rvert$. -/
def cyclePeakCount (σ : Perm (Fin n)) : ℕ := σ.cyclePeakSet.card

/-- Definitional equality `σ.cyclePeakCount = σ.cyclePeakSet.card`. -/
theorem cyclePeakCount_def (σ : Perm (Fin n)) : σ.cyclePeakCount = σ.cyclePeakSet.card := rfl

/-- The cycle valley finset
$\{i \in \mathrm{Fin}\ n \mid i < \sigma^{-1}(i) \wedge i < \sigma(i)\}$. -/
def cycleValleySet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsCycleValleyAt := instDecidablePredIsCycleValleyAt σ
  Finset.univ.filter σ.IsCycleValleyAt

/-- Filtering representation of `cycleValleySet`. -/
theorem cycleValleySet_def (σ : Perm (Fin n)) :
    σ.cycleValleySet = Finset.univ.filter σ.IsCycleValleyAt := rfl

/-- Membership in `σ.cycleValleySet` holds if and only if `i < σ⁻¹ i ∧ i < σ i`. -/
@[simp, grind =] theorem mem_cycleValleySet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.cycleValleySet ↔ i < σ⁻¹ i ∧ i < σ i := by simp [cycleValleySet_def]

/-- The cycle valley count $\mathrm{cval}(\sigma) = \lvert\mathrm{Cval}(\sigma)\rvert$. -/
def cycleValleyCount (σ : Perm (Fin n)) : ℕ := σ.cycleValleySet.card

/-- Definitional equality `σ.cycleValleyCount = σ.cycleValleySet.card`. -/
theorem cycleValleyCount_def (σ : Perm (Fin n)) :
    σ.cycleValleyCount = σ.cycleValleySet.card := rfl

/-- The cycle double rise finset $\{i \in \mathrm{Fin}\ n \mid \sigma^{-1}(i) < i < \sigma(i)\}$. -/
def cycleDoubleRiseSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsCycleDoubleRiseAt := instDecidablePredIsCycleDoubleRiseAt σ
  Finset.univ.filter σ.IsCycleDoubleRiseAt

/-- Filtering representation of `cycleDoubleRiseSet`. -/
theorem cycleDoubleRiseSet_def (σ : Perm (Fin n)) :
    σ.cycleDoubleRiseSet = Finset.univ.filter σ.IsCycleDoubleRiseAt := rfl

/-- Membership in `σ.cycleDoubleRiseSet` holds if and only if `σ⁻¹ i < i ∧ i < σ i`. -/
@[simp, grind =] theorem mem_cycleDoubleRiseSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.cycleDoubleRiseSet ↔ σ⁻¹ i < i ∧ i < σ i := by simp [cycleDoubleRiseSet_def]

/-- The cycle double rise count $\mathrm{cdrise}(\sigma) = \lvert\mathrm{Cdrise}(\sigma)\rvert$. -/
def cycleDoubleRiseCount (σ : Perm (Fin n)) : ℕ := σ.cycleDoubleRiseSet.card

/-- Definitional equality `σ.cycleDoubleRiseCount = σ.cycleDoubleRiseSet.card`. -/
theorem cycleDoubleRiseCount_def (σ : Perm (Fin n)) :
    σ.cycleDoubleRiseCount = σ.cycleDoubleRiseSet.card := rfl

/-- The cycle double fall finset $\{i \in \mathrm{Fin}\ n \mid \sigma(i) < i < \sigma^{-1}(i)\}$. -/
def cycleDoubleFallSet (σ : Perm (Fin n)) : Finset (Fin n) :=
  let _ : DecidablePred σ.IsCycleDoubleFallAt := instDecidablePredIsCycleDoubleFallAt σ
  Finset.univ.filter σ.IsCycleDoubleFallAt

/-- Filtering representation of `cycleDoubleFallSet`. -/
theorem cycleDoubleFallSet_def (σ : Perm (Fin n)) :
    σ.cycleDoubleFallSet = Finset.univ.filter σ.IsCycleDoubleFallAt := rfl

/-- Membership in `σ.cycleDoubleFallSet` holds if and only if `σ i < i ∧ i < σ⁻¹ i`. -/
@[simp, grind =] theorem mem_cycleDoubleFallSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.cycleDoubleFallSet ↔ σ i < i ∧ i < σ⁻¹ i := by simp [cycleDoubleFallSet_def]

/-- The cycle double fall count $\mathrm{cdfall}(\sigma) = \lvert\mathrm{Cdfall}(\sigma)\rvert$. -/
def cycleDoubleFallCount (σ : Perm (Fin n)) : ℕ := σ.cycleDoubleFallSet.card

/-- Definitional equality `σ.cycleDoubleFallCount = σ.cycleDoubleFallSet.card`. -/
theorem cycleDoubleFallCount_def (σ : Perm (Fin n)) :
    σ.cycleDoubleFallCount = σ.cycleDoubleFallSet.card := rfl

/-- The cycle peak and cycle valley sets are disjoint. -/
theorem disjoint_cyclePeakSet_cycleValleySet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cyclePeakSet σ.cycleValleySet :=
  Finset.disjoint_left.mpr fun _ hp hv ↦
    lt_asymm ((mem_cyclePeakSet_iff _ _).mp hp).2 ((mem_cycleValleySet_iff _ _).mp hv).2

/-- The cycle peak and cycle double rise sets are disjoint. -/
theorem disjoint_cyclePeakSet_cycleDoubleRiseSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cyclePeakSet σ.cycleDoubleRiseSet :=
  Finset.disjoint_left.mpr fun _ hp hr ↦
    lt_asymm ((mem_cyclePeakSet_iff _ _).mp hp).2 ((mem_cycleDoubleRiseSet_iff _ _).mp hr).2

/-- The cycle peak and cycle double fall sets are disjoint. -/
theorem disjoint_cyclePeakSet_cycleDoubleFallSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cyclePeakSet σ.cycleDoubleFallSet :=
  Finset.disjoint_left.mpr fun _ hp hf ↦
    lt_asymm ((mem_cyclePeakSet_iff _ _).mp hp).1 ((mem_cycleDoubleFallSet_iff _ _).mp hf).2

/-- The cycle peak and fixed-point sets are disjoint. -/
theorem disjoint_cyclePeakSet_fixedPointFinset (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cyclePeakSet σ.fixedPointFinset :=
  Finset.disjoint_left.mpr fun _ hp hfix ↦
    ((mem_cyclePeakSet_iff _ _).mp hp).2.ne ((mem_fixedPointFinset_iff).mp hfix)

/-- The cycle valley and cycle double rise sets are disjoint. -/
theorem disjoint_cycleValleySet_cycleDoubleRiseSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleValleySet σ.cycleDoubleRiseSet :=
  Finset.disjoint_left.mpr fun _ hv hr ↦
    lt_asymm ((mem_cycleValleySet_iff _ _).mp hv).1 ((mem_cycleDoubleRiseSet_iff _ _).mp hr).1

/-- The cycle valley and cycle double fall sets are disjoint. -/
theorem disjoint_cycleValleySet_cycleDoubleFallSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleValleySet σ.cycleDoubleFallSet :=
  Finset.disjoint_left.mpr fun _ hv hf ↦
    lt_asymm ((mem_cycleValleySet_iff _ _).mp hv).2 ((mem_cycleDoubleFallSet_iff _ _).mp hf).1

/-- The cycle valley and fixed-point sets are disjoint. -/
theorem disjoint_cycleValleySet_fixedPointFinset (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleValleySet σ.fixedPointFinset :=
  Finset.disjoint_left.mpr fun _ hv hfix ↦
    ((mem_cycleValleySet_iff _ _).mp hv).2.ne' ((mem_fixedPointFinset_iff).mp hfix)

/-- The cycle double rise and cycle double fall sets are disjoint. -/
theorem disjoint_cycleDoubleRiseSet_cycleDoubleFallSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleDoubleRiseSet σ.cycleDoubleFallSet :=
  Finset.disjoint_left.mpr fun _ hr hf ↦
    lt_asymm ((mem_cycleDoubleRiseSet_iff _ _).mp hr).2 ((mem_cycleDoubleFallSet_iff _ _).mp hf).1

/-- The cycle double rise and fixed-point sets are disjoint. -/
theorem disjoint_cycleDoubleRiseSet_fixedPointFinset (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleDoubleRiseSet σ.fixedPointFinset :=
  Finset.disjoint_left.mpr fun _ hr hfix ↦
    ((mem_cycleDoubleRiseSet_iff _ _).mp hr).2.ne' ((mem_fixedPointFinset_iff).mp hfix)

/-- The cycle double fall and fixed-point sets are disjoint. -/
theorem disjoint_cycleDoubleFallSet_fixedPointFinset (σ : Perm (Fin n)) :
    _root_.Disjoint σ.cycleDoubleFallSet σ.fixedPointFinset :=
  Finset.disjoint_left.mpr fun _ hf hfix ↦
    ((mem_cycleDoubleFallSet_iff _ _).mp hf).1.ne ((mem_fixedPointFinset_iff).mp hfix)

/-- The strict excedance finset partitions into cycle valleys and cycle double rises. -/
theorem excedanceSet_eq_cycleValleySet_union_cycleDoubleRiseSet (σ : Perm (Fin n)) :
    σ.excedanceSet = σ.cycleValleySet ∪ σ.cycleDoubleRiseSet := by
  ext i
  simp only [mem_excedanceSet_iff, Finset.mem_union, mem_cycleValleySet_iff,
    mem_cycleDoubleRiseSet_iff]
  refine ⟨fun hi ↦ ?_, by rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi⟩
  rcases lt_trichotomy i (σ⁻¹ i) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, hi⟩
  · exact absurd (by simpa using congrArg σ heq : σ i = i) hi.ne'
  · exact Or.inr ⟨hgt, hi⟩

/-- The strict excedance count equals `σ.cycleValleyCount + σ.cycleDoubleRiseCount`. -/
theorem excedanceCount_eq_cycleValleyCount_add_cycleDoubleRiseCount (σ : Perm (Fin n)) :
    σ.excedanceCount = σ.cycleValleyCount + σ.cycleDoubleRiseCount := by
  rw [excedanceCount_def, excedanceSet_eq_cycleValleySet_union_cycleDoubleRiseSet,
    Finset.card_union_of_disjoint (disjoint_cycleValleySet_cycleDoubleRiseSet σ),
    ← cycleValleyCount_def, ← cycleDoubleRiseCount_def]

/-- The deficiency finset partitions into cycle peaks and cycle double falls. -/
theorem deficiencySet_eq_cyclePeakSet_union_cycleDoubleFallSet (σ : Perm (Fin n)) :
    σ.deficiencySet = σ.cyclePeakSet ∪ σ.cycleDoubleFallSet := by
  ext i
  simp only [mem_deficiencySet_iff, Finset.mem_union, mem_cyclePeakSet_iff,
    mem_cycleDoubleFallSet_iff]
  refine ⟨fun hi ↦ ?_, by rintro (⟨_, hi⟩ | ⟨hi, _⟩) <;> exact hi⟩
  rcases lt_trichotomy (σ⁻¹ i) i with hlt | heq | hgt
  · exact Or.inl ⟨hlt, hi⟩
  · exact absurd (by simpa using congrArg σ heq : i = σ i) hi.ne'
  · exact Or.inr ⟨hi, hgt⟩

/-- The deficiency count equals `σ.cyclePeakCount + σ.cycleDoubleFallCount`. -/
theorem deficiencyCount_eq_cyclePeakCount_add_cycleDoubleFallCount (σ : Perm (Fin n)) :
    σ.deficiencyCount = σ.cyclePeakCount + σ.cycleDoubleFallCount := by
  rw [deficiencyCount_def, deficiencySet_eq_cyclePeakSet_union_cycleDoubleFallSet,
    Finset.card_union_of_disjoint (disjoint_cyclePeakSet_cycleDoubleFallSet σ),
    ← cyclePeakCount_def, ← cycleDoubleFallCount_def]

/-- Five-way cycle classification partition of `Fin n`:
`cpeak(σ) + cval(σ) + cdrise(σ) + cdfall(σ) + fix(σ) = n`. -/
theorem cycleClassification_card_sum (σ : Perm (Fin n)) :
    σ.cyclePeakCount + σ.cycleValleyCount + σ.cycleDoubleRiseCount + σ.cycleDoubleFallCount +
      σ.fixedPointCount = n := by
  have h := excedanceCount_add_fixedPointCount_add_deficiencyCount σ
  rw [excedanceCount_eq_cycleValleyCount_add_cycleDoubleRiseCount,
    deficiencyCount_eq_cyclePeakCount_add_cycleDoubleFallCount] at h
  omega

/-- Every permutation has the same number of cycle peaks and cycle valleys:
$\mathrm{cpeak}(\sigma) = \mathrm{cval}(\sigma)$. -/
theorem cyclePeakCount_eq_cycleValleyCount (σ : Perm (Fin n)) :
    σ.cyclePeakCount = σ.cycleValleyCount := by
  have hmap : σ.excedanceSet.map σ.toEmbedding = σ.cyclePeakSet ∪ σ.cycleDoubleRiseSet := by
    ext j
    simp only [Finset.mem_map, mem_excedanceSet_iff, Equiv.toEmbedding_apply, Finset.mem_union,
      mem_cyclePeakSet_iff, mem_cycleDoubleRiseSet_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hinv : σ⁻¹ (σ i) < σ i := by simpa using hi
      rcases lt_trichotomy (σ (σ i)) (σ i) with hlt | heq | hgt
      · exact Or.inl ⟨hinv, hlt⟩
      · exact absurd (σ.injective heq) hi.ne'
      · exact Or.inr ⟨hinv, hgt⟩
    · rintro (⟨hinv, _⟩ | ⟨hinv, _⟩) <;> exact ⟨σ⁻¹ j, by simpa using hinv, by simp⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, ← excedanceCount_def,
    excedanceCount_eq_cycleValleyCount_add_cycleDoubleRiseCount,
    Finset.card_union_of_disjoint (disjoint_cyclePeakSet_cycleDoubleRiseSet σ),
    ← cyclePeakCount_def, ← cycleDoubleRiseCount_def] at hcard
  omega

/-- The identity permutation has `0` cycle peaks. -/
@[simp, grind =] theorem cyclePeakCount_one : (1 : Perm (Fin n)).cyclePeakCount = 0 := by
  have h : (1 : Perm (Fin n)).cyclePeakSet = ∅ := by ext i; simp
  rw [cyclePeakCount_def, h, Finset.card_empty]

/-- The identity permutation has `0` cycle valleys. -/
@[simp, grind =] theorem cycleValleyCount_one : (1 : Perm (Fin n)).cycleValleyCount = 0 := by
  rw [← cyclePeakCount_eq_cycleValleyCount, cyclePeakCount_one]

/-- The identity permutation has `0` cycle double rises. -/
@[simp, grind =] theorem cycleDoubleRiseCount_one :
    (1 : Perm (Fin n)).cycleDoubleRiseCount = 0 := by
  have h : (1 : Perm (Fin n)).cycleDoubleRiseSet = ∅ := by ext i; simp
  rw [cycleDoubleRiseCount_def, h, Finset.card_empty]

/-- The identity permutation has `0` cycle double falls. -/
@[simp, grind =] theorem cycleDoubleFallCount_one :
    (1 : Perm (Fin n)).cycleDoubleFallCount = 0 := by
  have h : (1 : Perm (Fin n)).cycleDoubleFallSet = ∅ := by ext i; simp
  rw [cycleDoubleFallCount_def, h, Finset.card_empty]

end CycleClassification

/-! ### Record and antirecord classification -/

section RecordsAndAntirecords

variable {n : ℕ}

/-- Right-to-left minimum (antirecord) positions of $\sigma \in \mathfrak{S}_n$: indices $i$ with
$\sigma(i) < \sigma(j)$ for all $j > i$. -/
def rightToLeftMinima (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∀ j, i < j → σ i < σ j

/-- Definitional equation for `rightToLeftMinima`. -/
theorem rightToLeftMinima_def (σ : Perm (Fin n)) :
    σ.rightToLeftMinima = Finset.univ.filter fun i ↦ ∀ j, i < j → σ i < σ j := rfl

/-- Membership characterization for `rightToLeftMinima`. -/
@[simp, grind =] theorem mem_rightToLeftMinima_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.rightToLeftMinima ↔ ∀ j, i < j → σ i < σ j := by simp [rightToLeftMinima_def]

/-- Exclusive records: left-to-right maxima that are not right-to-left minima. -/
def exclusiveRecords (σ : Perm (Fin n)) : Finset (Fin n) :=
  PaperLib.Equiv.Perm.leftToRightMaxima σ \ σ.rightToLeftMinima

/-- Definitional equation for `exclusiveRecords`. -/
theorem exclusiveRecords_def (σ : Perm (Fin n)) :
    σ.exclusiveRecords = PaperLib.Equiv.Perm.leftToRightMaxima σ \ σ.rightToLeftMinima := rfl

/-- Membership characterization for `exclusiveRecords`. -/
@[simp, grind =] theorem mem_exclusiveRecords_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.exclusiveRecords ↔
      i ∈ PaperLib.Equiv.Perm.leftToRightMaxima σ ∧ i ∉ σ.rightToLeftMinima := by
  simp [exclusiveRecords_def]

/-- Exclusive antirecords: right-to-left minima that are not left-to-right maxima. -/
def exclusiveAntirecords (σ : Perm (Fin n)) : Finset (Fin n) :=
  σ.rightToLeftMinima \ PaperLib.Equiv.Perm.leftToRightMaxima σ

/-- Definitional equation for `exclusiveAntirecords`. -/
theorem exclusiveAntirecords_def (σ : Perm (Fin n)) :
    σ.exclusiveAntirecords =
      σ.rightToLeftMinima \ PaperLib.Equiv.Perm.leftToRightMaxima σ := rfl

/-- Membership characterization for `exclusiveAntirecords`. -/
@[simp, grind =] theorem mem_exclusiveAntirecords_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.exclusiveAntirecords ↔
      i ∈ σ.rightToLeftMinima ∧ i ∉ PaperLib.Equiv.Perm.leftToRightMaxima σ := by
  simp [exclusiveAntirecords_def]

/-- Record-antirecords: positions that are both left-to-right maxima and right-to-left minima. -/
def recordAntirecords (σ : Perm (Fin n)) : Finset (Fin n) :=
  PaperLib.Equiv.Perm.leftToRightMaxima σ ∩ σ.rightToLeftMinima

/-- Definitional equation for `recordAntirecords`. -/
theorem recordAntirecords_def (σ : Perm (Fin n)) :
    σ.recordAntirecords =
      PaperLib.Equiv.Perm.leftToRightMaxima σ ∩ σ.rightToLeftMinima := rfl

/-- Membership characterization for `recordAntirecords`. -/
@[simp, grind =] theorem mem_recordAntirecords_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.recordAntirecords ↔
      i ∈ PaperLib.Equiv.Perm.leftToRightMaxima σ ∧ i ∈ σ.rightToLeftMinima := by
  simp [recordAntirecords_def]

/-- Positions that are neither records nor antirecords. -/
def neitherRecordAntirecords (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (PaperLib.Equiv.Perm.leftToRightMaxima σ ∪ σ.rightToLeftMinima)

/-- Definitional equation for `neitherRecordAntirecords`. -/
theorem neitherRecordAntirecords_def (σ : Perm (Fin n)) :
    σ.neitherRecordAntirecords =
      Finset.univ \ (PaperLib.Equiv.Perm.leftToRightMaxima σ ∪ σ.rightToLeftMinima) := rfl

/-- Membership characterization for `neitherRecordAntirecords`. -/
@[simp, grind =] theorem mem_neitherRecordAntirecords_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.neitherRecordAntirecords ↔
      i ∉ PaperLib.Equiv.Perm.leftToRightMaxima σ ∧ i ∉ σ.rightToLeftMinima := by
  simp [neitherRecordAntirecords_def]

/-- Every record (left-to-right maximum) is a weak excedance: $i \le \sigma(i)$. -/
theorem le_apply_of_mem_leftToRightMaxima {σ : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ PaperLib.Equiv.Perm.leftToRightMaxima σ) : i ≤ σ i := by
  rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima] at hi
  have hsub : (Finset.Iio i).map σ.toEmbedding ⊆ Finset.Iio (σ i) := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_Iio.mpr (hi j (Finset.mem_Iio.mp hj))
  have hcard := Finset.card_le_card hsub
  simpa [Fin.card_Iio] using hcard

/-- Every antirecord (right-to-left minimum) is a weak anti-excedance: $\sigma(i) \le i$. -/
theorem apply_le_of_mem_rightToLeftMinima {σ : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ σ.rightToLeftMinima) : σ i ≤ i := by
  rw [mem_rightToLeftMinima_iff] at hi
  have hsub : (Finset.Ioi i).map σ.toEmbedding ⊆ Finset.Ioi (σ i) := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_Ioi.mpr (hi j (Finset.mem_Ioi.mp hj))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Fin.card_Ioi, Fin.card_Ioi] at hcard
  exact Fin.le_def.mpr (by omega)

/-- Every record-antirecord is a fixed point: $\sigma(i) = i$. -/
theorem apply_eq_of_mem_recordAntirecords {σ : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ σ.recordAntirecords) : σ i = i := by
  rw [mem_recordAntirecords_iff] at hi
  exact le_antisymm (apply_le_of_mem_rightToLeftMinima hi.2)
    (le_apply_of_mem_leftToRightMaxima hi.1)

/-- Every exclusive record is a strict excedance: $i < \sigma(i)$. -/
theorem lt_apply_of_mem_exclusiveRecords {σ : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ σ.exclusiveRecords) : i < σ i := by
  rw [mem_exclusiveRecords_iff] at hi
  refine lt_of_le_of_ne (le_apply_of_mem_leftToRightMaxima hi.1) fun heq ↦ hi.2 ?_
  rw [mem_rightToLeftMinima_iff]
  intro j hij
  by_contra hnot
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hij.ne' (σ.injective h)
  have hsub : (Finset.Iio i).map σ.toEmbedding ⊆ (Finset.Iio (σ i)).erase (σ j) := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨k, hk, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun hkj ↦ (lt_trans (Finset.mem_Iio.mp hk) hij).ne
      (σ.injective hkj), Finset.mem_Iio.mpr
      ((PaperLib.Equiv.Perm.mem_leftToRightMaxima.mp hi.1) k (Finset.mem_Iio.mp hk))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_Iio.mpr hlt), Fin.card_Iio,
    Fin.card_Iio, ← heq] at hcard
  have hpos : 0 < (i : ℕ) := heq ▸ lt_of_le_of_lt (Nat.zero_le _) hlt
  omega

/-- Every exclusive antirecord is a strict anti-excedance (deficiency): $\sigma(i) < i$. -/
theorem apply_lt_of_mem_exclusiveAntirecords {σ : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ σ.exclusiveAntirecords) : σ i < i := by
  rw [mem_exclusiveAntirecords_iff] at hi
  refine lt_of_le_of_ne (apply_le_of_mem_rightToLeftMinima hi.1) fun heq ↦ hi.2 ?_
  rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima]
  intro j hji
  by_contra hnot
  have hgt : σ i < σ j := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hji.ne (σ.injective h.symm)
  have hsub : (Finset.Ioi i).map σ.toEmbedding ⊆ (Finset.Ioi (σ i)).erase (σ j) := fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨k, hk, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun hkj ↦ (lt_trans hji (Finset.mem_Ioi.mp hk)).ne'
      (σ.injective hkj), Finset.mem_Ioi.mpr ((mem_rightToLeftMinima_iff _ _).mp hi.1 k
        (Finset.mem_Ioi.mp hk))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_Ioi.mpr hgt), Fin.card_Ioi,
    Fin.card_Ioi, heq] at hcard
  have hlt1 : (i : ℕ) < (σ j : ℕ) := heq ▸ hgt
  have hlt2 := (σ j).isLt
  omega

end RecordsAndAntirecords

/-! ### Index-refined and total crossings, nestings, and pseudo-nestings -/

section CrossingsAndNestings

variable {n : ℕ}

/-- Upper crossings at $j$:
$\mathrm{ucross}(j, \sigma) = |\{i \mid i < j < \sigma(i) < \sigma(j)\}|$. -/
def upperCrossingsAt (σ : Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ i ∧ σ i < σ j).card

/-- Definitional equation for `upperCrossingsAt`. -/
theorem upperCrossingsAt_def (σ : Perm (Fin n)) (j : Fin n) :
    σ.upperCrossingsAt j =
      (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ i ∧ σ i < σ j).card := rfl

/-- Upper nestings at $j$:
$\mathrm{unest}(j, \sigma) = |\{i \mid i < j < \sigma(j) < \sigma(i)\}|$. -/
def upperNestingsAt (σ : Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ j ∧ σ j < σ i).card

/-- Definitional equation for `upperNestingsAt`. -/
theorem upperNestingsAt_def (σ : Perm (Fin n)) (j : Fin n) :
    σ.upperNestingsAt j =
      (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ j ∧ σ j < σ i).card := rfl

/-- Lower crossings at $k$:
$\mathrm{lcross}(k, \sigma) = |\{l \mid \sigma(k) < \sigma(l) < k < l\}|$. -/
def lowerCrossingsAt (σ : Perm (Fin n)) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun l : Fin n ↦ σ k < σ l ∧ σ l < k ∧ k < l).card

/-- Definitional equation for `lowerCrossingsAt`. -/
theorem lowerCrossingsAt_def (σ : Perm (Fin n)) (k : Fin n) :
    σ.lowerCrossingsAt k =
      (Finset.univ.filter fun l : Fin n ↦ σ k < σ l ∧ σ l < k ∧ k < l).card := rfl

/-- Lower nestings at $k$:
$\mathrm{lnest}(k, \sigma) = |\{l \mid \sigma(l) < \sigma(k) < k < l\}|$. -/
def lowerNestingsAt (σ : Perm (Fin n)) (k : Fin n) : ℕ :=
  (Finset.univ.filter fun l : Fin n ↦ σ l < σ k ∧ σ k < k ∧ k < l).card

/-- Definitional equation for `lowerNestingsAt`. -/
theorem lowerNestingsAt_def (σ : Perm (Fin n)) (k : Fin n) :
    σ.lowerNestingsAt k =
      (Finset.univ.filter fun l : Fin n ↦ σ l < σ k ∧ σ k < k ∧ k < l).card := rfl

/-- Pseudo-nestings at $j$: $\mathrm{psnest}(j, \sigma) = |\{i \mid i < j < \sigma(i)\}|$. -/
def pseudoNestingsAt (σ : Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ i).card

/-- Definitional equation for `pseudoNestingsAt`. -/
theorem pseudoNestingsAt_def (σ : Perm (Fin n)) (j : Fin n) :
    σ.pseudoNestingsAt j = (Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < σ i).card := rfl

/-- Total upper crossing count $\mathrm{ucross}(\sigma) = \sum_j \mathrm{ucross}(j, \sigma)$. -/
def upperCrossings (σ : Perm (Fin n)) : ℕ := ∑ j, σ.upperCrossingsAt j

/-- Definitional equation for `upperCrossings`. -/
theorem upperCrossings_def (σ : Perm (Fin n)) : σ.upperCrossings = ∑ j, σ.upperCrossingsAt j := rfl

/-- Total lower crossing count $\mathrm{lcross}(\sigma) = \sum_k \mathrm{lcross}(k, \sigma)$. -/
def lowerCrossings (σ : Perm (Fin n)) : ℕ := ∑ k, σ.lowerCrossingsAt k

/-- Definitional equation for `lowerCrossings`. -/
theorem lowerCrossings_def (σ : Perm (Fin n)) : σ.lowerCrossings = ∑ k, σ.lowerCrossingsAt k := rfl

/-- Total upper nesting count $\mathrm{unest}(\sigma) = \sum_j \mathrm{unest}(j, \sigma)$. -/
def upperNestings (σ : Perm (Fin n)) : ℕ := ∑ j, σ.upperNestingsAt j

/-- Definitional equation for `upperNestings`. -/
theorem upperNestings_def (σ : Perm (Fin n)) : σ.upperNestings = ∑ j, σ.upperNestingsAt j := rfl

/-- Total lower nesting count $\mathrm{lnest}(\sigma) = \sum_k \mathrm{lnest}(k, \sigma)$. -/
def lowerNestings (σ : Perm (Fin n)) : ℕ := ∑ k, σ.lowerNestingsAt k

/-- Definitional equation for `lowerNestings`. -/
theorem lowerNestings_def (σ : Perm (Fin n)) : σ.lowerNestings = ∑ k, σ.lowerNestingsAt k := rfl

/-- Total pseudo-nesting count $\mathrm{psnest}(\sigma) = \sum_{j \in \mathrm{Fix}(\sigma)}
\mathrm{psnest}(j, \sigma)$. -/
def pseudoNestings (σ : Perm (Fin n)) : ℕ := ∑ j ∈ σ.fixedPointFinset, σ.pseudoNestingsAt j

/-- Definitional equation for `pseudoNestings`. -/
theorem pseudoNestings_def (σ : Perm (Fin n)) :
    σ.pseudoNestings = ∑ j ∈ σ.fixedPointFinset, σ.pseudoNestingsAt j := rfl

/-- `upperCrossingsAt σ j` vanishes whenever `σ j ≤ j`. -/
theorem upperCrossingsAt_eq_zero_of_le {σ : Perm (Fin n)} {j : Fin n} (h : σ j ≤ j) :
    σ.upperCrossingsAt j = 0 := by
  rw [upperCrossingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨_, h1, h2⟩ ↦ not_lt_of_ge h (lt_trans h1 h2)

/-- `upperNestingsAt σ j` vanishes whenever `σ j ≤ j`. -/
theorem upperNestingsAt_eq_zero_of_le {σ : Perm (Fin n)} {j : Fin n} (h : σ j ≤ j) :
    σ.upperNestingsAt j = 0 := by
  rw [upperNestingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨_, h1, _⟩ ↦ not_lt_of_ge h h1

/-- `lowerCrossingsAt σ k` vanishes whenever `k ≤ σ k`. -/
theorem lowerCrossingsAt_eq_zero_of_le {σ : Perm (Fin n)} {k : Fin n} (h : k ≤ σ k) :
    σ.lowerCrossingsAt k = 0 := by
  rw [lowerCrossingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨h1, h2, _⟩ ↦ not_lt_of_ge h (lt_trans h1 h2)

/-- `lowerNestingsAt σ k` vanishes whenever `k ≤ σ k`. -/
theorem lowerNestingsAt_eq_zero_of_le {σ : Perm (Fin n)} {k : Fin n} (h : k ≤ σ k) :
    σ.lowerNestingsAt k = 0 := by
  rw [lowerNestingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨_, h1, _⟩ ↦ not_lt_of_ge h h1

/-- Upper/lower pseudo-nesting duality at a fixed point: if $\sigma(j) = j$, then
$|\{i \mid i < j < \sigma(i)\}| = |\{l \mid j < l \text{ and } \sigma(l) < j\}|$. -/
theorem pseudoNestingsAt_eq_lower {σ : Perm (Fin n)} {j : Fin n} (h : σ j = j) :
    σ.pseudoNestingsAt j = (Finset.univ.filter fun l : Fin n ↦ j < l ∧ σ l < j).card := by
  rw [pseudoNestingsAt_def]
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ i < j ∧ j < σ i
  let B : Finset (Fin n) := Finset.univ.filter fun l ↦ j < l ∧ σ l < j
  let C : Finset (Fin n) := Finset.univ.filter fun i ↦ i < j ∧ σ i < j
  have hAC : A ∪ C = Finset.Iio j := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, A, C]
    refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
    rcases lt_trichotomy (σ i) j with hlt | heq | hgt
    · exact Or.inr ⟨hi, hlt⟩
    · exact absurd (σ.injective (heq.trans h.symm)) hi.ne
    · exact Or.inl ⟨hi, hgt⟩
  have hBC : (B ∪ C).map σ.toEmbedding = Finset.Iio j := by
    ext y
    simp only [Finset.mem_map, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_Iio, B, C]
    refine ⟨by rintro ⟨x, ⟨_, hx⟩ | ⟨_, hx⟩, rfl⟩ <;> exact hx, fun hy ↦ ⟨σ⁻¹ y, ?_, by simp⟩⟩
    rcases lt_trichotomy (σ⁻¹ y) j with hlt | heq | hgt
    · exact Or.inr ⟨hlt, by simpa using hy⟩
    · exact absurd (by simpa [h] using congrArg σ heq : y = j) hy.ne
    · exact Or.inl ⟨hgt, by simpa using hy⟩
  have h1 := congrArg Finset.card hAC
  have h2 := congrArg Finset.card hBC
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hA hC ↦
    lt_asymm (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hC).2.2)] at h1
  rw [Finset.card_map, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hB hC ↦
    lt_asymm (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hC).2.1)] at h2
  change A.card = B.card; omega

/-- Sokal--Zeng nesting characterization of records: for $j < \sigma(j)$,
$j \in \sigma.\mathrm{leftToRightMaxima} \iff \mathrm{unest}(j, \sigma) = 0$. -/
theorem mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero {σ : Perm (Fin n)} {j : Fin n}
    (hj : j < σ j) :
    j ∈ PaperLib.Equiv.Perm.leftToRightMaxima σ ↔ σ.upperNestingsAt j = 0 := by
  rw [PaperLib.Equiv.Perm.mem_leftToRightMaxima, upperNestingsAt_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  refine ⟨fun hrec i _ ⟨hij, _, hgt⟩ ↦ lt_asymm (hrec i hij) hgt, fun hunest i hij ↦ ?_⟩
  by_contra hle
  exact hunest (Finset.mem_univ i)
    ⟨hij, hj, lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hij.ne (σ.injective h.symm)⟩

/-- For $j < \sigma(j)$, $j \in \sigma.\mathrm{exclusiveRecords} \iff
\mathrm{unest}(j, \sigma) = 0$. -/
theorem mem_exclusiveRecords_iff_upperNestingsAt_eq_zero {σ : Perm (Fin n)} {j : Fin n}
    (hj : j < σ j) : j ∈ σ.exclusiveRecords ↔ σ.upperNestingsAt j = 0 := by
  rw [mem_exclusiveRecords_iff, mem_leftToRightMaxima_iff_upperNestingsAt_eq_zero hj]
  exact ⟨And.left,
    fun h ↦ ⟨h, fun hanti ↦ not_lt_of_ge (apply_le_of_mem_rightToLeftMinima hanti) hj⟩⟩

/-- Sokal--Zeng nesting characterization of antirecords: for $\sigma(k) < k$,
$k \in \sigma.\mathrm{rightToLeftMinima} \iff \mathrm{lnest}(k, \sigma) = 0$. -/
theorem mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero {σ : Perm (Fin n)} {k : Fin n}
    (hk : σ k < k) : k ∈ σ.rightToLeftMinima ↔ σ.lowerNestingsAt k = 0 := by
  rw [mem_rightToLeftMinima_iff, lowerNestingsAt_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  refine ⟨fun hanti l _ ⟨hlt, _, hkl⟩ ↦ lt_asymm (hanti l hkl) hlt, fun hlnest l hkl ↦ ?_⟩
  by_contra hle
  exact hlnest (Finset.mem_univ l)
    ⟨lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hkl.ne' (σ.injective h), hk, hkl⟩

/-- For $\sigma(k) < k$, $k \in \sigma.\mathrm{exclusiveAntirecords} \iff
\mathrm{lnest}(k, \sigma) = 0$. -/
theorem mem_exclusiveAntirecords_iff_lowerNestingsAt_eq_zero {σ : Perm (Fin n)} {k : Fin n}
    (hk : σ k < k) : k ∈ σ.exclusiveAntirecords ↔ σ.lowerNestingsAt k = 0 := by
  rw [mem_exclusiveAntirecords_iff, mem_rightToLeftMinima_iff_lowerNestingsAt_eq_zero hk]
  exact ⟨And.left,
    fun h ↦ ⟨h, fun hrec ↦ not_lt_of_ge (le_apply_of_mem_leftToRightMaxima hrec) hk⟩⟩

/-- Sokal--Zeng nesting characterization of record-antirecords: for $\sigma(j) = j$,
$j \in \sigma.\mathrm{recordAntirecords} \iff \mathrm{psnest}(j, \sigma) = 0$. -/
theorem mem_recordAntirecords_iff_pseudoNestingsAt_eq_zero {σ : Perm (Fin n)} {j : Fin n}
    (hj : σ j = j) : j ∈ σ.recordAntirecords ↔ σ.pseudoNestingsAt j = 0 := by
  rw [mem_recordAntirecords_iff, PaperLib.Equiv.Perm.mem_leftToRightMaxima,
    mem_rightToLeftMinima_iff]
  constructor
  · rintro ⟨hrec, _⟩
    rw [pseudoNestingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ⟨hij, hgt⟩ ↦ lt_asymm (hrec i hij) (hj.symm ▸ hgt)
  · intro hps
    have hupper : ∀ i < j, σ i < j := by
      rw [pseudoNestingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hps
      intro i hij; by_contra hle
      exact hps (Finset.mem_univ i) ⟨hij,
        lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hij.ne (σ.injective (h.symm.trans hj.symm))⟩
    have hlower : ∀ l, j < l → j < σ l := by
      rw [pseudoNestingsAt_eq_lower hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hps
      intro l hjl; by_contra hle
      exact hps (Finset.mem_univ l) ⟨hjl,
        lt_of_le_of_ne (not_lt.mp hle) fun h ↦ hjl.ne' (σ.injective (h.trans hj.symm))⟩
    exact ⟨fun i hij ↦ hj.symm ▸ hupper i hij, fun l hjl ↦ hj.symm ▸ hlower l hjl⟩

/-- The identity permutation has `0` upper crossings. -/
@[simp, grind =] theorem upperCrossings_one : (1 : Perm (Fin n)).upperCrossings = 0 := by
  rw [upperCrossings_def]
  exact Finset.sum_eq_zero fun _ _ ↦ upperCrossingsAt_eq_zero_of_le (by simp)

/-- The identity permutation has `0` lower crossings. -/
@[simp, grind =] theorem lowerCrossings_one : (1 : Perm (Fin n)).lowerCrossings = 0 := by
  rw [lowerCrossings_def]
  exact Finset.sum_eq_zero fun _ _ ↦ lowerCrossingsAt_eq_zero_of_le (by simp)

/-- The identity permutation has `0` upper nestings. -/
@[simp, grind =] theorem upperNestings_one : (1 : Perm (Fin n)).upperNestings = 0 := by
  rw [upperNestings_def]; exact Finset.sum_eq_zero fun _ _ ↦ upperNestingsAt_eq_zero_of_le (by simp)

/-- The identity permutation has `0` lower nestings. -/
@[simp, grind =] theorem lowerNestings_one : (1 : Perm (Fin n)).lowerNestings = 0 := by
  rw [lowerNestings_def]; exact Finset.sum_eq_zero fun _ _ ↦ lowerNestingsAt_eq_zero_of_le (by simp)

/-- The identity permutation has `0` pseudo-nestings. -/
@[simp, grind =] theorem pseudoNestings_one : (1 : Perm (Fin n)).pseudoNestings = 0 := by
  rw [pseudoNestings_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pseudoNestingsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨hij, hji⟩ ↦ lt_asymm hij (by simpa using hji)

end CrossingsAndNestings

/-! ### Inversions, the De Médicis--Viennot / Sokal--Zeng formula, and cycle parity -/

section InversionsAndCycleParity

variable {n : ℕ}

/-- The inversion count
$\mathrm{inv}(\sigma) = \lvert\mathrm{univ.inversions}(\sigma)\rvert =
\lvert\{(i, j) \mid i < j \wedge \sigma(j) < \sigma(i)\}\rvert$. -/
def inversionCount (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

/-- Definitional equation for `inversionCount` in terms of `Finset.inversions`. -/
theorem inversionCount_def (σ : Perm (Fin n)) :
    σ.inversionCount = (Finset.univ.inversions σ).card := rfl

/-- Filter characterization of `inversionCount`:
`σ.inversionCount = #{(i, j) : Fin n × Fin n | i < j ∧ σ j < σ i}`. -/
theorem inversionCount_eq_card_filter (σ : Perm (Fin n)) :
    σ.inversionCount =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [inversionCount_def, Finset.inversions_univ]

/-- The identity permutation has `0` inversions. -/
@[simp, grind =] theorem inversionCount_one : (1 : Perm (Fin n)).inversionCount = 0 := by
  rw [inversionCount_def, Equiv.Perm.coe_one, Finset.inversions_id, Finset.card_empty]

/-- Sign-inversion identity: $\mathrm{sgn}(\sigma) = (-1)^{\mathrm{inv}(\sigma)}$. -/
theorem sign_eq_neg_one_pow_inversionCount (σ : Perm (Fin n)) :
    Perm.sign σ = (-1 : ℤˣ) ^ σ.inversionCount := by
  rw [inversionCount_def]
  exact TauCeti.sign_eq_neg_one_pow_card_inversion σ

private lemma sum_deficiencySet_pseudoNestingsAt (τ : Perm (Fin n)) :
    ∑ j ∈ τ.deficiencySet, τ.pseudoNestingsAt j =
      τ.cycleDoubleFallCount + τ.lowerNestings + τ.lowerCrossings := by
  have hpoint : ∀ j ∈ τ.deficiencySet, τ.pseudoNestingsAt j =
      (if j < τ⁻¹ j then 1 else 0) + τ.lowerNestingsAt j + τ.lowerCrossingsAt j := by
    intro j hj
    rw [mem_deficiencySet_iff] at hj
    let A := Finset.univ.filter fun i : Fin n ↦ i < j ∧ j < τ i
    let E := Finset.univ.filter fun i : Fin n ↦ i < j ∧ τ i = j
    let C := Finset.univ.filter fun i : Fin n ↦ i < j ∧ τ i < j
    let B := Finset.univ.filter fun l : Fin n ↦ j < l ∧ τ l < j
    have hAEC : A ∪ E ∪ C = Finset.Iio j := by
      ext i
      simp only [A, E, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Iio]
      refine ⟨by rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
      rcases lt_trichotomy (τ i) j with h | h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl (Or.inr ⟨hi, h⟩)
      · exact Or.inl (Or.inl ⟨hi, h⟩)
    have hdAE : _root_.Disjoint A E := Finset.disjoint_left.mpr fun _ hA hE ↦
      (Finset.mem_filter.mp hA).2.2.ne' (Finset.mem_filter.mp hE).2.2
    have hdAE_C : _root_.Disjoint (A ∪ E) C := by
      rw [Finset.disjoint_left]; intro i hAE hC
      rcases Finset.mem_union.mp hAE with hA | hE
      · exact lt_asymm (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hC).2.2
      · exact (Finset.mem_filter.mp hC).2.2.ne (Finset.mem_filter.mp hE).2.2
    have hBC : (insert j (B ∪ C)).map τ.toEmbedding = Finset.Iio j := by
      ext y
      simp only [B, C, Finset.mem_map, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.toEmbedding_apply, Finset.mem_Iio]
      refine ⟨by rintro ⟨x, rfl | ⟨_, hx⟩ | ⟨_, hx⟩, rfl⟩ <;> [exact hj; exact hx; exact hx],
        fun hy ↦ ⟨τ⁻¹ y, ?_, by simp⟩⟩
      rcases lt_trichotomy (τ⁻¹ y) j with h | h | h
      · exact Or.inr (Or.inr ⟨h, by simpa using hy⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, by simpa using hy⟩)
    have h1 := congrArg Finset.card hAEC
    have h2 := congrArg Finset.card hBC
    rw [Finset.card_union_of_disjoint hdAE_C, Finset.card_union_of_disjoint hdAE] at h1
    rw [Finset.card_map, Finset.card_insert_of_notMem (by simp [B, C]),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hB hC ↦
        lt_asymm (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hC).2.1)] at h2
    have hE_card : E.card = if τ⁻¹ j < j then 1 else 0 := by
      split_ifs with hinv
      · have hEs : E = {τ⁻¹ j} := by
          ext i; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ by rw [← h]; simp, fun h ↦ by subst h; exact ⟨hinv, by simp⟩⟩
        rw [hEs, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ ⟨hi, hτi⟩
        have hinv_eq : τ⁻¹ j = i := by rw [← hτi]; simp
        exact hinv (hinv_eq ▸ hi)
    have hB_card : B.card = τ.lowerNestingsAt j + τ.lowerCrossingsAt j := by
      rw [lowerNestingsAt_def, lowerCrossingsAt_def]
      let B₁ := Finset.univ.filter fun l : Fin n ↦ τ l < τ j ∧ τ j < j ∧ j < l
      let B₂ := Finset.univ.filter fun l : Fin n ↦ τ j < τ l ∧ τ l < j ∧ j < l
      have huB : B = B₁ ∪ B₂ := by
        ext l; simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hjl, hτl⟩ ↦ ?_,
          by rintro (⟨h1, _, h3⟩ | ⟨_, h2, h3⟩) <;> [exact ⟨h3, lt_trans h1 hj⟩; exact ⟨h3, h2⟩]⟩
        rcases lt_trichotomy (τ l) (τ j) with h | h | h
        · exact Or.inl ⟨h, hj, hjl⟩
        · exact absurd (τ.injective h) hjl.ne'
        · exact Or.inr ⟨h, hτl, hjl⟩
      rw [huB, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
    have hne_inv : τ⁻¹ j ≠ j := fun h ↦ hj.ne' (by simpa using congrArg τ h)
    have htrich : (if τ⁻¹ j < j then 1 else 0) + (if j < τ⁻¹ j then 1 else 0) = 1 := by
      rcases lt_or_gt_of_ne hne_inv with h | h
      · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h)]
      · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h]
    rw [pseudoNestingsAt_def]; change A.card = _; omega
  rw [Finset.sum_congr rfl hpoint]; simp_rw [Finset.sum_add_distrib]
  have hcdf : (∑ j ∈ τ.deficiencySet, if j < τ⁻¹ j then 1 else 0) = τ.cycleDoubleFallCount := by
    rw [Finset.sum_boole, Nat.cast_id, cycleDoubleFallCount_def]
    congr 1; ext j; simp [mem_deficiencySet_iff, mem_cycleDoubleFallSet_iff]
  have hln : ∑ j ∈ τ.deficiencySet, τ.lowerNestingsAt j = τ.lowerNestings :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hk ↦
      lowerNestingsAt_eq_zero_of_le (not_lt.mp (mt (mem_deficiencySet_iff _ _).mpr hk))
  have hlc : ∑ j ∈ τ.deficiencySet, τ.lowerCrossingsAt j = τ.lowerCrossings :=
    Finset.sum_subset (Finset.subset_univ _) fun _ _ hk ↦
      lowerCrossingsAt_eq_zero_of_le (not_lt.mp (mt (mem_deficiencySet_iff _ _).mpr hk))
  rw [hcdf, hln, hlc]

/-- **De Médicis--Viennot / Sokal--Zeng inversion formula**: every $\sigma \in \mathfrak{S}_n$
satisfies $\mathrm{inv}(\sigma) = \mathrm{cval}(\sigma) + \mathrm{cdrise}(\sigma) +
\mathrm{cdfall}(\sigma) + \mathrm{ucross}(\sigma) + \mathrm{lcross}(\sigma) +
2(\mathrm{unest}(\sigma) + \mathrm{lnest}(\sigma) + \mathrm{psnest}(\sigma))$. -/
theorem inversionCount_eq_cycle_cross_nest (σ : Perm (Fin n)) :
    σ.inversionCount =
      σ.cycleValleyCount + σ.cycleDoubleRiseCount + σ.cycleDoubleFallCount +
      σ.upperCrossings + σ.lowerCrossings +
      2 * (σ.upperNestings + σ.lowerNestings + σ.pseudoNestings) := by
  let Inv : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  let I₁ := Inv.filter fun p ↦ p.2 < σ p.1 ∧ p.2 < σ p.2
  let I₂ := Inv.filter fun p ↦ p.2 < σ p.1 ∧ σ p.2 = p.2
  let I₃ := Inv.filter fun p ↦ p.2 < σ p.1 ∧ σ p.2 < p.2
  let I₄ := Inv.filter fun p ↦ σ p.1 = p.2
  let I₅ := Inv.filter fun p ↦ σ p.1 < p.2 ∧ σ p.1 < p.1
  let I₆ := Inv.filter fun p ↦ σ p.1 < p.2 ∧ σ p.1 = p.1
  let I₇ := Inv.filter fun p ↦ σ p.1 < p.2 ∧ p.1 < σ p.1
  have hpart : Inv.card = I₁.card + I₂.card + I₃.card + I₄.card + I₅.card + I₆.card + I₇.card := by
    let P_gt := Inv.filter fun p ↦ p.2 < σ p.1
    let P_lt := Inv.filter fun p ↦ σ p.1 < p.2
    have h123 : P_gt.card = I₁.card + I₂.card + I₃.card := by
      have h12 : (I₁ ∪ I₂).card = I₁.card + I₂.card := Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_filter.mp h1).2.2.ne' (Finset.mem_filter.mp h2).2.2)
      have h123' : ((I₁ ∪ I₂) ∪ I₃).card = (I₁ ∪ I₂).card + I₃.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h3).2.2
          · exact (Finset.mem_filter.mp h3).2.2.ne (Finset.mem_filter.mp h2).2.2)
      have hu : P_gt = (I₁ ∪ I₂) ∪ I₃ := by
        ext p; simp only [P_gt, I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hp, hgt⟩ ↦ ?_,
          by rintro ((⟨hp, hgt, _⟩ | ⟨hp, hgt, _⟩) | ⟨hp, hgt, _⟩) <;> exact ⟨hp, hgt⟩⟩
        rcases lt_trichotomy (σ p.2) p.2 with h | h | h
        · exact Or.inr ⟨hp, hgt, h⟩
        · exact Or.inl (Or.inr ⟨hp, hgt, h⟩)
        · exact Or.inl (Or.inl ⟨hp, hgt, h⟩)
      rw [hu, h123', h12]
    have h567 : P_lt.card = I₅.card + I₆.card + I₇.card := by
      have h56 : (I₅ ∪ I₆).card = I₅.card + I₆.card := Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun _ h5 h6 ↦
          (Finset.mem_filter.mp h5).2.2.ne (Finset.mem_filter.mp h6).2.2)
      have h567' : ((I₅ ∪ I₆) ∪ I₇).card = (I₅ ∪ I₆).card + I₇.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h56 h7 ↦ by
          rcases Finset.mem_union.mp h56 with h5 | h6
          · exact lt_asymm (Finset.mem_filter.mp h5).2.2 (Finset.mem_filter.mp h7).2.2
          · exact (Finset.mem_filter.mp h7).2.2.ne' (Finset.mem_filter.mp h6).2.2)
      have hu : P_lt = (I₅ ∪ I₆) ∪ I₇ := by
        ext p; simp only [P_lt, I₅, I₆, I₇, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun ⟨hp, hlt⟩ ↦ ?_,
          by rintro ((⟨hp, hlt, _⟩ | ⟨hp, hlt, _⟩) | ⟨hp, hlt, _⟩) <;> exact ⟨hp, hlt⟩⟩
        rcases lt_trichotomy (σ p.1) p.1 with h | h | h
        · exact Or.inl (Or.inl ⟨hp, hlt, h⟩)
        · exact Or.inl (Or.inr ⟨hp, hlt, h⟩)
        · exact Or.inr ⟨hp, hlt, h⟩
      rw [hu, h567', h56]
    have hu : Inv = (P_gt ∪ I₄) ∪ P_lt := by
      ext p; simp only [P_gt, I₄, P_lt, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, by rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp⟩
      rcases lt_trichotomy (σ p.1) p.2 with h | h | h
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inl (Or.inl ⟨hp, h⟩)
    rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h3).2
        · exact (Finset.mem_filter.mp h3).2.ne (Finset.mem_filter.mp h2).2),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.ne' (Finset.mem_filter.mp h2).2), h123, h567]; omega
  have hI₁ : I₁.card = σ.upperNestings := by
    rw [upperNestings_def]; simp_rw [upperNestingsAt_def]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ by simp_all [I₁, Inv, Finset.mem_sigma])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(j, i), by simp [I₁, Inv, h.1, h.2.1, h.2.2, lt_trans h.2.1 h.2.2], rfl⟩)
  have hI₂ : I₂.card = σ.pseudoNestings := by
    rw [pseudoNestings_def]; simp_rw [pseudoNestingsAt_def]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ by simp_all [I₂, Inv])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨j, i⟩ h ↦ by
        simp only [Finset.mem_sigma, mem_fixedPointFinset_iff, Finset.mem_filter] at h
        exact ⟨(i, j), by simp [I₂, Inv, h.1, h.2.2.1, h.2.2.2], rfl⟩)
  have hI₃ : I₃.card = σ.cycleDoubleFallCount + σ.lowerNestings + σ.lowerCrossings := by
    rw [← sum_deficiencySet_pseudoNestingsAt σ]
    simp_rw [pseudoNestingsAt_def]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ by simp_all [I₃, Inv])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨j, i⟩ h ↦ by
        simp only [Finset.mem_sigma, mem_deficiencySet_iff, Finset.mem_filter] at h
        exact ⟨(i, j), by simp [I₃, Inv, h.1, h.2.2.1, h.2.2.2, lt_trans h.1 h.2.2.2], rfl⟩)
  have hI₄ : I₄.card = σ.cycleValleyCount := by
    rw [← cyclePeakCount_eq_cycleValleyCount, cyclePeakCount_def]
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun ⟨_, _⟩ hp ↦ by
        simp only [I₄, Inv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and] at hp
        rcases hp with ⟨⟨hij, hσji⟩, rfl⟩
        exact (mem_cyclePeakSet_iff _ _).mpr ⟨by simpa using hij, hσji⟩)
      (fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ by
        simp only at h; simp only [I₄, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (σ.injective (hp₁.2.trans (h.trans hp₂.2.symm))) h)
      (fun j hj ↦ by
        rw [mem_cyclePeakSet_iff] at hj
        exact ⟨(σ⁻¹ j, j), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨by simp, hj.1, by simpa using hj.2⟩, by simp⟩, rfl⟩)
  have hI₅ : I₅.card = σ.lowerNestings := by
    rw [lowerNestings_def]; simp_rw [lowerNestingsAt_def]; rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun ⟨_, _⟩ hp ↦ by simp_all [I₅, Inv])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨k, l⟩ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(k, l), by simp [I₅, Inv, h.1, h.2.1, h.2.2, lt_trans h.2.1 h.2.2], rfl⟩)
  have hI₆ : I₆.card = σ.pseudoNestings := by
    rw [pseudoNestings_def, Finset.sum_congr rfl fun i hi ↦
        pseudoNestingsAt_eq_lower ((mem_fixedPointFinset_iff).mp hi), ← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun ⟨_, _⟩ hp ↦ by
        simp only [I₆, Inv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and, Finset.mem_sigma, mem_fixedPointFinset_iff] at hp ⊢
        exact ⟨hp.2.2, hp.1.1, by rw [← hp.2.2]; exact hp.1.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨j, l⟩ h ↦ by
        simp only [Finset.mem_sigma, mem_fixedPointFinset_iff, Finset.mem_filter] at h
        exact ⟨(j, l), by simp [I₆, Inv, h.1, h.2.2.1, h.2.2.2], rfl⟩)
  have hI₇ : I₇.card = σ.cycleDoubleRiseCount + σ.upperNestings + σ.upperCrossings := by
    have hI₇_sum : I₇.card = ∑ j ∈ σ⁻¹.deficiencySet, σ⁻¹.pseudoNestingsAt j := by
      simp_rw [pseudoNestingsAt_def]; rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨σ p.1, σ p.2⟩)
        (fun ⟨_, _⟩ hp ↦ by
          simp only [I₇, Inv, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
            true_and, Finset.mem_sigma, mem_deficiencySet_iff] at hp ⊢
          exact ⟨by simpa using hp.2.2, hp.1.2, by simpa using hp.2.1⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext (σ.injective h.1) (σ.injective h.2))
        (fun ⟨j, i⟩ h ↦ by
          simp only [Finset.mem_sigma, mem_deficiencySet_iff, Finset.mem_filter, Finset.mem_univ,
            true_and] at h
          refine ⟨(σ⁻¹ j, σ⁻¹ i), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨by simp, lt_trans h.1 h.2.2, by simpa using h.2.1⟩,
              by simpa using h.2.2, by simpa using h.1⟩, by simp⟩)
    have hcdf_inv : σ⁻¹.cycleDoubleFallCount = σ.cycleDoubleRiseCount := by
      have hs : σ⁻¹.cycleDoubleFallSet = σ.cycleDoubleRiseSet := by ext i; simp
      rw [cycleDoubleFallCount_def, cycleDoubleRiseCount_def, hs]
    have hln_inv : σ⁻¹.lowerNestings = σ.upperNestings := by
      rw [lowerNestings_def, upperNestings_def]; simp_rw [lowerNestingsAt_def, upperNestingsAt_def]
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun x _ ↦ ⟨σ⁻¹ x.1, σ⁻¹ x.2⟩)
        (fun ⟨_, _⟩ h ↦ by simp_all)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Sigma.ext (σ⁻¹.injective h.1) (heq_of_eq (σ⁻¹.injective h.2)))
        (fun ⟨i, j⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          exact ⟨⟨σ i, σ j⟩, by simp [h.1, h.2.1, h.2.2], by simp⟩)
    have hlc_inv : σ⁻¹.lowerCrossings = σ.upperCrossings := by
      rw [lowerCrossings_def, upperCrossings_def]
      simp_rw [lowerCrossingsAt_def, upperCrossingsAt_def]
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      refine Finset.card_bij (fun x _ ↦ ⟨σ⁻¹ x.2, σ⁻¹ x.1⟩)
        (fun ⟨_, _⟩ h ↦ by simp_all)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Sigma.ext (σ⁻¹.injective h.2) (heq_of_eq (σ⁻¹.injective h.1)))
        (fun ⟨j, i⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          exact ⟨⟨σ i, σ j⟩, by simp [h.1, h.2.1, h.2.2], by simp⟩)
    rw [hI₇_sum, sum_deficiencySet_pseudoNestingsAt σ⁻¹, hcdf_inv, hln_inv, hlc_inv]
  rw [inversionCount_eq_card_filter, ← Finset.univ_product_univ]
  change Inv.card = _
  rw [hpart, hI₁, hI₂, hI₃, hI₄, hI₅, hI₆, hI₇]; omega

end InversionsAndCycleParity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity of all five cycle classes and all four record/antirecord classes on explicit
permutations in `Perm (Fin 4)` and `Perm (Fin 5)`. -/
theorem exists_all_cycle_and_record_classes :
    ∃ (σ₅ : Perm (Fin 5)) (σ₄ : Perm (Fin 4)),
      σ₅.cyclePeakCount = 1 ∧ σ₅.cycleValleyCount = 1 ∧
      σ₅.cycleDoubleRiseCount = 1 ∧ σ₅.cycleDoubleFallCount = 1 ∧
      σ₅.fixedPointCount = 1 ∧ σ₅.pseudoNestings = 1 ∧ σ₅.inversionCount = 5 ∧
      (0 : Fin 5) ∈ σ₅.exclusiveRecords ∧ (1 : Fin 5) ∈ σ₅.exclusiveAntirecords ∧
      (2 : Fin 5) ∈ σ₅.neitherRecordAntirecords ∧
      (2 : Fin 4) ∈ σ₄.recordAntirecords :=
  ⟨Equiv.swap 0 3 * Equiv.swap 3 4 * Equiv.swap 4 1, Equiv.swap 0 1,
    by simp only [inversionCount_eq_card_filter]; decide⟩

/-- Non-vacuity of positive upper/lower crossings and upper/lower nestings on `Perm (Fin 4)`. -/
theorem exists_crossing_and_nesting_witnesses :
    ∃ σ_c σ_n : Perm (Fin 4),
      σ_c.upperCrossings = 1 ∧ σ_c.lowerCrossings = 1 ∧ σ_c.inversionCount = 4 ∧
      σ_n.upperNestings = 1 ∧ σ_n.lowerNestings = 1 ∧ σ_n.inversionCount = 6 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2,
    by simp only [inversionCount_eq_card_filter]; decide⟩

end Witnesses

end Equiv.Perm

module

public import PaperLib.Combinatorics.BohrRank.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.Amenable.Discrete

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Discrete
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Open Conjectures and Questions on Bohr Sets in Sumsets and Partitions

This module defines canonical invariant-mean upper Banach density for subsets of discrete additive
abelian groups via `TauCeti.Mean (Multiplicative G)` and formalizes the central open questions
and conjectures on Bohr sets of bounded rank and radius in sumsets and finite partitions of
abelian groups:

1. **Katznelson--Ruzsa question** (`KatznelsonRuzsaGroupQuestion`, `KatznelsonRuzsaQuestion`):
   whether every finite partition of `ℤ` (or an additive abelian group `G` with a topology)
   contains a cell `A_i` whose difference set `A_i - A_i` contains a Bohr set
   (Katznelson 2001; Ruzsa 2009).
2. **Multi-term endomorphism density and partition conjectures**
   (`BohrEndomorphismDensityConjecture`, `BohrEndomorphismPartitionConjecture`):
   generalizations of Bergelson--Ruzsa (2009), Griesmer (2022), and Le--Lê (2023) to `d ≥ 3`
   finite-index endomorphisms on arbitrary discrete abelian groups.
3. **Noncommuting triple questions, linear rank bounds, and single-element shift questions**
   (`BohrNoncommutingTripleDensityQuestion`, `BohrNoncommutingTriplePartitionQuestion`,
   `BohrSumsetLinearRankBoundQuestion`, `BohrSingleElementPartitionQuestion`).

All open problems are defined purely as `Prop` predicates with definitional `_def`/`_iff`
unfolding lemmas, alongside unconditional theorems under standard Lean axioms establishing base
cases, finite cyclic group resolution of Katznelson--Ruzsa, and sharpness obstructions to naive
reduction from `d ≥ 4` to `d = 3`.

## Main declarations

- `TopologicalAddGroup.invariantMeanIndicator`, `TopologicalAddGroup.invariantMeanDensity`,
  `TopologicalAddGroup.invariantMeanDensity_def`,
  `TopologicalAddGroup.invariantMeanDensity_nonneg`,
  `TopologicalAddGroup.invariantMeanDensity_le_one`,
  `TopologicalAddGroup.invariantMeanDensity_empty`,
  `TopologicalAddGroup.invariantMeanDensity_univ`,
  `TopologicalAddGroup.invariantMeanDensity_mono`,
  `TopologicalAddGroup.invariantMeanDensity_pos_iff`:
  invariant-mean upper Banach density on discrete additive abelian groups.
- `TopologicalAddGroup.KatznelsonRuzsaGroupQuestion`,
  `TopologicalAddGroup.KatznelsonRuzsaQuestion`,
  `TopologicalAddGroup.BohrEndomorphismDensityConjecture`,
  `TopologicalAddGroup.BohrEndomorphismPartitionConjecture`,
  `TopologicalAddGroup.BohrNoncommutingTripleDensityQuestion`,
  `TopologicalAddGroup.BohrNoncommutingTriplePartitionQuestion`,
  `TopologicalAddGroup.BohrSumsetLinearRankBoundQuestion`,
  `TopologicalAddGroup.BohrSingleElementPartitionQuestion` (and `_def`/`_iff` lemmas):
  canonical open conjecture and question `Prop` predicates.
- `TopologicalAddGroup.containsBohrSet_diff_of_cover_fin_one`,
  `TopologicalAddGroup.isBohrSetOfRank_singleton_zero_zmod`,
  `TopologicalAddGroup.katznelsonRuzsaGroupQuestion_zmod`,
  `TopologicalAddGroup.exists_four_endomorphisms_int_sum_zero_not_finiteIndex_pair`:
  unconditional base-case, finite cyclic group, and `d = 4` non-reductibility theorems under
  standard Lean axioms.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Pointwise

namespace TopologicalAddGroup

/-! ### 1. Invariant-mean upper Banach density on discrete abelian groups -/

section InvariantMeanDensity

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- The indicator function of `A : Set G` lifted to `TauCeti.UCB (Multiplicative G)` on a discrete
additive abelian group `G`. -/
def invariantMeanIndicator (A : Set G) : TauCeti.UCB (Multiplicative G) :=
  (TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Multiplicative G ↦ A.indicator (1 : G → ℝ) (Multiplicative.toAdd x))
      continuous_of_discreteTopology 1 fun x ↦ by
        by_cases hx : Multiplicative.toAdd x ∈ A <;> simp [hx])

/-- Evaluation of `invariantMeanIndicator A` as a bounded continuous function. -/
@[simp, grind =]
theorem invariantMeanIndicator_apply (A : Set G) (x : Multiplicative G) :
    ((invariantMeanIndicator A : BoundedContinuousFunction (Multiplicative G) ℝ) x) =
      A.indicator (1 : G → ℝ) (Multiplicative.toAdd x) := by
  change ((TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm _ :
    BoundedContinuousFunction (Multiplicative G) ℝ) x = _
  rw [TauCeti.UCB.coe_discreteAlgEquiv_symm]
  rfl

/-- `invariantMeanIndicator ∅ = 0`. -/
@[simp]
theorem invariantMeanIndicator_empty :
    invariantMeanIndicator (∅ : Set G) = 0 := by
  apply Subtype.ext
  ext x
  simp

/-- `invariantMeanIndicator Set.univ = 1`. -/
@[simp]
theorem invariantMeanIndicator_univ :
    invariantMeanIndicator (Set.univ : Set G) = 1 := by
  apply Subtype.ext
  ext x
  simp

/-- Monotonicity of `invariantMeanIndicator` in the subset `A ⊆ B`. -/
theorem invariantMeanIndicator_mono {A B : Set G} (hAB : A ⊆ B) :
    invariantMeanIndicator A ≤ invariantMeanIndicator B := by
  intro x
  change ((invariantMeanIndicator A : BoundedContinuousFunction (Multiplicative G) ℝ) x) ≤
    ((invariantMeanIndicator B : BoundedContinuousFunction (Multiplicative G) ℝ) x)
  rw [invariantMeanIndicator_apply, invariantMeanIndicator_apply]
  exact Set.indicator_le_indicator_of_subset hAB
    (fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (Multiplicative.toAdd x)

/-- The **invariant-mean upper Banach density** of a subset `A ⊆ G` of a discrete additive abelian
group `G`, defined as the supremum of `m (1_A)` over all left-invariant means
`m : TauCeti.Mean (Multiplicative G)`. -/
def invariantMeanDensity (A : Set G) : ℝ :=
  sSup {r : ℝ | ∃ m : TauCeti.Mean (Multiplicative G),
    m.IsLeftInvariant ∧ r = m (invariantMeanIndicator A)}

/-- Definitional expansion of `TopologicalAddGroup.invariantMeanDensity`. -/
theorem invariantMeanDensity_def (A : Set G) :
    invariantMeanDensity A =
      sSup {r : ℝ | ∃ m : TauCeti.Mean (Multiplicative G),
        m.IsLeftInvariant ∧ r = m (invariantMeanIndicator A)} := by
  rw [invariantMeanDensity]

private lemma invariantMeanDensity_set_nonempty (A : Set G) :
    {r : ℝ | ∃ m : TauCeti.Mean (Multiplicative G),
      m.IsLeftInvariant ∧ r = m (invariantMeanIndicator A)}.Nonempty := by
  obtain ⟨m, hm⟩ :=
    (TauCeti.amenable_iff (G := Multiplicative G)).mp TauCeti.Amenable.of_commGroup
  exact ⟨m (invariantMeanIndicator A), m, hm, rfl⟩

private lemma invariantMeanDensity_set_bddAbove (A : Set G) :
    BddAbove {r : ℝ | ∃ m : TauCeti.Mean (Multiplicative G),
      m.IsLeftInvariant ∧ r = m (invariantMeanIndicator A)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨m, -, rfl⟩
  exact m.apply_le_of_forall_le fun x ↦ by
    rw [invariantMeanIndicator_apply]
    by_cases hx : Multiplicative.toAdd x ∈ A <;> simp [hx]

/-- Every left-invariant mean value of `1_A` is bounded above by `invariantMeanDensity A`. -/
theorem mean_apply_le_invariantMeanDensity {A : Set G} {m : TauCeti.Mean (Multiplicative G)}
    (hm : m.IsLeftInvariant) :
    m (invariantMeanIndicator A) ≤ invariantMeanDensity A :=
  le_csSup (invariantMeanDensity_set_bddAbove A) ⟨m, hm, rfl⟩

/-- `invariantMeanDensity A` is always nonnegative. -/
theorem invariantMeanDensity_nonneg (A : Set G) : 0 ≤ invariantMeanDensity A := by
  obtain ⟨m, hm⟩ :=
    (TauCeti.amenable_iff (G := Multiplicative G)).mp TauCeti.Amenable.of_commGroup
  have h0 : 0 ≤ m (invariantMeanIndicator A) :=
    m.le_apply_of_forall_le fun x ↦ by
      rw [invariantMeanIndicator_apply]
      by_cases hx : Multiplicative.toAdd x ∈ A <;> simp [hx]
  exact h0.trans (mean_apply_le_invariantMeanDensity hm)

/-- `invariantMeanDensity A` is at most `1`. -/
theorem invariantMeanDensity_le_one (A : Set G) : invariantMeanDensity A ≤ 1 := by
  refine csSup_le (invariantMeanDensity_set_nonempty A) ?_
  rintro r ⟨m, -, rfl⟩
  exact m.apply_le_of_forall_le fun x ↦ by
    rw [invariantMeanIndicator_apply]
    by_cases hx : Multiplicative.toAdd x ∈ A <;> simp [hx]

/-- The empty set has invariant-mean upper Banach density `0`. -/
@[simp]
theorem invariantMeanDensity_empty : invariantMeanDensity (∅ : Set G) = 0 := by
  apply le_antisymm _ (invariantMeanDensity_nonneg ∅)
  refine csSup_le (invariantMeanDensity_set_nonempty ∅) ?_
  rintro r ⟨m, -, rfl⟩
  simp

/-- The whole group `Set.univ` has invariant-mean upper Banach density `1`. -/
@[simp]
theorem invariantMeanDensity_univ : invariantMeanDensity (Set.univ : Set G) = 1 := by
  apply le_antisymm (invariantMeanDensity_le_one Set.univ)
  obtain ⟨m, hm⟩ :=
    (TauCeti.amenable_iff (G := Multiplicative G)).mp TauCeti.Amenable.of_commGroup
  have h1 : m (invariantMeanIndicator (Set.univ : Set G)) = 1 := by
    rw [invariantMeanIndicator_univ, TauCeti.Mean.map_one]
  exact h1 ▸ mean_apply_le_invariantMeanDensity hm

/-- `invariantMeanDensity` is monotone with respect to set inclusion. -/
theorem invariantMeanDensity_mono {A B : Set G} (hAB : A ⊆ B) :
    invariantMeanDensity A ≤ invariantMeanDensity B := by
  refine csSup_le (invariantMeanDensity_set_nonempty A) ?_
  rintro r ⟨m, hm, rfl⟩
  exact (OrderHomClass.mono m (invariantMeanIndicator_mono hAB)).trans
    (mean_apply_le_invariantMeanDensity hm)

/-- Positivity of `invariantMeanDensity A` is equivalent to the existence of a left-invariant mean
assigning strictly positive mass to `1_A`. -/
theorem invariantMeanDensity_pos_iff (A : Set G) :
    0 < invariantMeanDensity A ↔
      ∃ m : TauCeti.Mean (Multiplicative G),
        m.IsLeftInvariant ∧ 0 < m (invariantMeanIndicator A) := by
  constructor
  · intro hpos
    obtain ⟨r, ⟨m, hm, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (invariantMeanDensity_set_nonempty A) hpos
    exact ⟨m, hm, hr⟩
  · rintro ⟨m, hm, hpos⟩
    exact hpos.trans_le (mean_apply_le_invariantMeanDensity hm)

end InvariantMeanDensity

/-! ### 2. Open Conjectures and Questions on Bohr Sets in Sumsets -/

section Conjectures

universe u

/-- **Katznelson--Ruzsa question** for an additive abelian group `G` equipped with a topology
(Katznelson 2001; Ruzsa 2009): for every finite cover `G = ⋃ i : Fin r, A i`, must there exist an
index `i : Fin r` such that the difference set `A i - A i` contains a Bohr set? -/
def KatznelsonRuzsaGroupQuestion (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  ∀ (r : ℕ) (A : Fin r → Set G), (⋃ i, A i) = Set.univ → ∃ i : Fin r, ContainsBohrSet (A i - A i)

/-- Definitional expansion of `TopologicalAddGroup.KatznelsonRuzsaGroupQuestion`. -/
theorem katznelsonRuzsaGroupQuestion_def (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    KatznelsonRuzsaGroupQuestion G ↔
      ∀ (r : ℕ) (A : Fin r → Set G),
        (⋃ i, A i) = Set.univ → ∃ i : Fin r, ContainsBohrSet (A i - A i) :=
  Iff.rfl

/-- **Katznelson--Ruzsa question on `ℤ`** (Katznelson 2001; Ruzsa 2009): for every finite cover
`ℤ = ⋃ i : Fin r, A i`, must there exist `i : Fin r` such that `A i - A i` contains a Bohr set? -/
def KatznelsonRuzsaQuestion : Prop :=
  KatznelsonRuzsaGroupQuestion ℤ

/-- Unfolding lemma for `TopologicalAddGroup.KatznelsonRuzsaQuestion`. -/
theorem katznelsonRuzsaQuestion_iff :
    KatznelsonRuzsaQuestion ↔
      ∀ (r : ℕ) (A : Fin r → Set ℤ),
        (⋃ i, A i) = Set.univ → ∃ i : Fin r, ContainsBohrSet (A i - A i) :=
  Iff.rfl

/-- **Multi-term endomorphism density conjecture** (generalizing Bergelson--Ruzsa 2009,
Griesmer 2022, and Le--Lê 2023): for every `d ≥ 3`, density threshold `δ > 0`, and index bounds
`m : Fin d → ℕ`, there exist `k : ℕ` and `η > 0` such that for every discrete additive abelian
group `G : Type u`, every family `φ : Fin d → (G →+ G)` of finite-index endomorphisms with
`(φ j).range.index ≤ m j` and `∑ j, φ j = 0`, and every `A ⊆ G` with `δ ≤ invariantMeanDensity A`,
the sumset `∑ j : Fin d, (φ j) '' A` contains a Bohr-`(k, η)` set. -/
def BohrEndomorphismDensityConjecture : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (δ : ℝ), 0 < δ → ∀ (m : Fin d → ℕ),
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ : Fin d → (G →+ G)),
        (∀ j, (φ j).range.FiniteIndex) →
        (∀ j, (φ j).range.index ≤ m j) →
        (∑ j : Fin d, φ j) = 0 →
        ∀ (A : Set G), δ ≤ invariantMeanDensity A →
          ContainsBohrSetOfRank k η (∑ j : Fin d, (φ j) '' A)

/-- Definitional expansion of `TopologicalAddGroup.BohrEndomorphismDensityConjecture`. -/
theorem bohrEndomorphismDensityConjecture_iff :
    BohrEndomorphismDensityConjecture.{u} ↔
      ∀ (d : ℕ), 3 ≤ d → ∀ (δ : ℝ), 0 < δ → ∀ (m : Fin d → ℕ),
        ∃ (k : ℕ) (η : ℝ), 0 < η ∧
          ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
            (φ : Fin d → (G →+ G)),
            (∀ j, (φ j).range.FiniteIndex) →
            (∀ j, (φ j).range.index ≤ m j) →
            (∑ j : Fin d, φ j) = 0 →
            ∀ (A : Set G), δ ≤ invariantMeanDensity A →
              ContainsBohrSetOfRank k η (∑ j : Fin d, (φ j) '' A) :=
  Iff.rfl

/-- **Multi-term endomorphism partition conjecture** (Rado-type partition analogue of
`BohrEndomorphismDensityConjecture`): for every `d ≥ 3`, color count `r ≥ 1`, and index bounds
`m : Fin d → ℕ`, there exist `k : ℕ` and `η > 0` such that for every discrete additive abelian
group `G : Type u`, every family `φ : Fin d → (G →+ G)` of finite-index endomorphisms with
`(φ j).range.index ≤ m j` admitting a nonempty subset `S ⊆ Fin d` with `∑ j ∈ S, φ j = 0`, and
every finite cover `G = ⋃ i : Fin r, A i`, there exists `i : Fin r` such that
`∑ j : Fin d, (φ j) '' (A i)` contains a Bohr-`(k, η)` set. -/
def BohrEndomorphismPartitionConjecture : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (r : ℕ), 0 < r → ∀ (m : Fin d → ℕ),
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
        (φ : Fin d → (G →+ G)),
        (∀ j, (φ j).range.FiniteIndex) →
        (∀ j, (φ j).range.index ≤ m j) →
        (∃ S : Finset (Fin d), S.Nonempty ∧ (∑ j ∈ S, φ j) = 0) →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (∑ j : Fin d, (φ j) '' (A i))

/-- Definitional expansion of `TopologicalAddGroup.BohrEndomorphismPartitionConjecture`. -/
theorem bohrEndomorphismPartitionConjecture_iff :
    BohrEndomorphismPartitionConjecture.{u} ↔
      ∀ (d : ℕ), 3 ≤ d → ∀ (r : ℕ), 0 < r → ∀ (m : Fin d → ℕ),
        ∃ (k : ℕ) (η : ℝ), 0 < η ∧
          ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
            (φ : Fin d → (G →+ G)),
            (∀ j, (φ j).range.FiniteIndex) →
            (∀ j, (φ j).range.index ≤ m j) →
            (∃ S : Finset (Fin d), S.Nonempty ∧ (∑ j ∈ S, φ j) = 0) →
            ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
              ∃ i : Fin r, ContainsBohrSetOfRank k η (∑ j : Fin d, (φ j) '' (A i)) :=
  Iff.rfl

/-- **Noncommuting triple density question** (Le--Lê 2023): can commutativity of the three
finite-index endomorphisms `φ₁, φ₂, φ₃ : G →+ G` with `φ₁ + φ₂ + φ₃ = 0` be omitted in the
uniform Bohr-set theorem for `φ₁ '' A + φ₂ '' A + φ₃ '' A` on countable discrete abelian groups? -/
def BohrNoncommutingTripleDensityQuestion : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (m₁ m₂ m₃ : ℕ),
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
        (φ₁ φ₂ φ₃ : G →+ G),
        φ₁.range.FiniteIndex → φ₂.range.FiniteIndex → φ₃.range.FiniteIndex →
        φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ → φ₃.range.index ≤ m₃ →
        φ₁ + φ₂ + φ₃ = 0 →
        ∀ (A : Set G), δ ≤ invariantMeanDensity A →
          ContainsBohrSetOfRank k η (φ₁ '' A + φ₂ '' A + φ₃ '' A)

/-- Definitional expansion of `TopologicalAddGroup.BohrNoncommutingTripleDensityQuestion`. -/
theorem bohrNoncommutingTripleDensityQuestion_iff :
    BohrNoncommutingTripleDensityQuestion.{u} ↔
      ∀ (δ : ℝ), 0 < δ → ∀ (m₁ m₂ m₃ : ℕ),
        ∃ (k : ℕ) (η : ℝ), 0 < η ∧
          ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
            (φ₁ φ₂ φ₃ : G →+ G),
            φ₁.range.FiniteIndex → φ₂.range.FiniteIndex → φ₃.range.FiniteIndex →
            φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ → φ₃.range.index ≤ m₃ →
            φ₁ + φ₂ + φ₃ = 0 →
            ∀ (A : Set G), δ ≤ invariantMeanDensity A →
              ContainsBohrSetOfRank k η (φ₁ '' A + φ₂ '' A + φ₃ '' A) :=
  Iff.rfl

/-- **Noncommuting triple partition question** (Le--Lê 2023): can commutativity of `φ₁, φ₂ : G →+ G`
be omitted in the uniform partition Bohr-set theorem for `φ₁ '' A_i + φ₂ '' A_i - φ₂ '' A_i` on
countable discrete abelian groups? -/
def BohrNoncommutingTriplePartitionQuestion : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (m₁ m₂ : ℕ),
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
        (φ₁ φ₂ : G →+ G),
        φ₁.range.FiniteIndex → φ₂.range.FiniteIndex →
        φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ →
        ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' (A i) + φ₂ '' (A i) - φ₂ '' (A i))

/-- Definitional expansion of `TopologicalAddGroup.BohrNoncommutingTriplePartitionQuestion`. -/
theorem bohrNoncommutingTriplePartitionQuestion_iff :
    BohrNoncommutingTriplePartitionQuestion.{u} ↔
      ∀ (r : ℕ), 0 < r → ∀ (m₁ m₂ : ℕ),
        ∃ (k : ℕ) (η : ℝ), 0 < η ∧
          ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
            (φ₁ φ₂ : G →+ G),
            φ₁.range.FiniteIndex → φ₂.range.FiniteIndex →
            φ₁.range.index ≤ m₁ → φ₂.range.index ≤ m₂ →
            ∀ (A : Fin r → Set G), (⋃ i, A i) = Set.univ →
              ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' (A i) + φ₂ '' (A i) - φ₂ '' (A i)) :=
  Iff.rfl

/-- **Linear rank bound question for triple sumsets `B + C + A_i`**: whether there exists an
absolute constant `C₀ > 0` such that for every `δ₁, δ₂ > 0` and `r ≥ 1`, there is a radius
`η > 0` such that for every countable discrete abelian group `G : Type u`, subsets `B, C ⊆ G` with
`invariantMeanDensity B ≥ δ₁` and `invariantMeanDensity C ≥ δ₂`, and finite cover
`G = ⋃ i : Fin r, A i`, some cell `A i` satisfies that `B + C + A i` contains a Bohr-`(k, η)` set
of rank `k ≤ ⌊C₀ * (δ₁ * δ₂ / r)⁻¹⌋₊`. -/
def BohrSumsetLinearRankBoundQuestion : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (δ₁ δ₂ : ℝ), 0 < δ₁ → 0 < δ₂ → ∀ (r : ℕ), 0 < r →
      ∃ η : ℝ, 0 < η ∧
        ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
          (B C : Set G) (A : Fin r → Set G),
          δ₁ ≤ invariantMeanDensity B → δ₂ ≤ invariantMeanDensity C →
          (⋃ i, A i) = Set.univ →
          ∃ i : Fin r,
            ContainsBohrSetOfRank ⌊C₀ * (δ₁ * δ₂ / (r : ℝ))⁻¹⌋₊ η (B + C + A i)

/-- Definitional expansion of `TopologicalAddGroup.BohrSumsetLinearRankBoundQuestion`. -/
theorem bohrSumsetLinearRankBoundQuestion_iff :
    BohrSumsetLinearRankBoundQuestion.{u} ↔
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ (δ₁ δ₂ : ℝ), 0 < δ₁ → 0 < δ₂ → ∀ (r : ℕ), 0 < r →
          ∃ η : ℝ, 0 < η ∧
            ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
              (B C : Set G) (A : Fin r → Set G),
              δ₁ ≤ invariantMeanDensity B → δ₂ ≤ invariantMeanDensity C →
              (⋃ i, A i) = Set.univ →
              ∃ i : Fin r,
                ContainsBohrSetOfRank ⌊C₀ * (δ₁ * δ₂ / (r : ℝ))⁻¹⌋₊ η (B + C + A i) :=
  Iff.rfl

/-- **Single-element shift partition question** (in the spirit of Hegyvári--Ruzsa): if `B, C ⊆ G`
have positive invariant-mean upper Banach density in a countable discrete abelian group `G` and
`G = ⋃ i : Fin r, A i` is a finite cover, must there exist `c ∈ C` and `i : Fin r` such that
`B + {c} + A i` contains a Bohr set? -/
def BohrSingleElementPartitionQuestion : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    (B C : Set G) (r : ℕ) (A : Fin r → Set G),
    0 < invariantMeanDensity B → 0 < invariantMeanDensity C →
    (⋃ i, A i) = Set.univ →
    ∃ c ∈ C, ∃ i : Fin r, ContainsBohrSet (B + {c} + A i)

/-- Definitional expansion of `TopologicalAddGroup.BohrSingleElementPartitionQuestion`. -/
theorem bohrSingleElementPartitionQuestion_iff :
    BohrSingleElementPartitionQuestion.{u} ↔
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
        (B C : Set G) (r : ℕ) (A : Fin r → Set G),
        0 < invariantMeanDensity B → 0 < invariantMeanDensity C →
        (⋃ i, A i) = Set.univ →
        ∃ c ∈ C, ∃ i : Fin r, ContainsBohrSet (B + {c} + A i) :=
  Iff.rfl

end Conjectures

/-! ### 3. Unconditional Base Cases, Finite Cyclic Groups, and Sharpness Obstructions -/

section Unconditional

/-- **Base case `r = 1` of the Katznelson--Ruzsa question**: for any 1-cell cover of an additive
abelian group `G` equipped with a topology, the unique cell satisfies `A 0 - A 0 = Set.univ`, which
contains the Bohr-`(0, 1)` set `bohrSet ∅ 1`. -/
theorem containsBohrSet_diff_of_cover_fin_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (A : Fin 1 → Set G) (hA : (⋃ i, A i) = Set.univ) :
    ContainsBohrSetOfRank 0 1 (A 0 - A 0) := by
  have hA0 : A 0 = Set.univ := by
    ext x
    have hx : x ∈ ⋃ i, A i := hA ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    rw [Fin.eq_zero i] at hi
    exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hi⟩
  refine ⟨zero_lt_one, ∅, le_rfl, ?_⟩
  rw [bohrSet_empty, hA0]
  intro x _
  exact ⟨x, Set.mem_univ x, 0, Set.mem_univ 0, sub_zero x⟩

/-- In the discrete finite cyclic group `ZMod n` (`n ≥ 1`), the singleton `{0}` is a Bohr-`(1, η)`
set for some `η > 0`, cut out by the injective standard character `ZMod.toCircle`. -/
theorem isBohrSetOfRank_singleton_zero_zmod (n : ℕ) [NeZero n] :
    ∃ η : ℝ, 0 < η ∧ IsBohrSetOfRank 1 η ({0} : Set (ZMod n)) := by
  let χ : PontryaginDual (Multiplicative (ZMod n)) :=
    { toFun := fun g ↦ ZMod.toCircle (Multiplicative.toAdd g)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, AddChar.map_add_eq_mul]
      continuous_toFun := continuous_of_discreteTopology }
  have hχ_apply : ∀ x : ZMod n, χ (Multiplicative.ofAdd x) = ZMod.toCircle x := fun _ ↦ rfl
  let S : Finset (ZMod n) := Finset.univ.erase 0
  by_cases hS : S.Nonempty
  · let dists : Finset ℝ := S.image fun x : ZMod n ↦ ‖(ZMod.toCircle x : ℂ) - 1‖
    have hd_ne : dists.Nonempty := hS.image _
    set η : ℝ := dists.min' hd_ne with hη_eq
    have hη_pos : 0 < η := by
      rcases Finset.mem_image.mp (Finset.min'_mem dists hd_ne) with ⟨x, hxS, hx_eq⟩
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
      rw [hη_eq, ← hx_eq]
      refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
      intro heq
      have hcirc : ZMod.toCircle x = ZMod.toCircle (0 : ZMod n) := by
        apply Subtype.ext
        simpa [AddChar.map_zero_eq_one] using heq
      exact hx0 (ZMod.injective_toCircle hcirc)
    refine ⟨η, hη_pos, hη_pos, {χ}, by simp, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, mem_bohrSet, Finset.mem_singleton, forall_eq]
    constructor
    · rintro rfl
      rw [hχ_apply, AddChar.map_zero_eq_one]
      simpa using hη_pos
    · intro hx
      by_contra hx0
      have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
      have hle : η ≤ ‖(ZMod.toCircle x : ℂ) - 1‖ :=
        Finset.min'_le dists _ (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      rw [hχ_apply] at hx
      exact not_lt_of_ge hle hx
  · refine ⟨1, zero_lt_one, zero_lt_one, ∅, by simp, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, bohrSet_empty, Set.mem_univ, iff_true]
    by_contra hx0
    exact hS ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩

/-- **Unconditional resolution of the Katznelson--Ruzsa question on finite cyclic groups `ZMod n`**
(`n ≥ 1`): every finite cover `ZMod n = ⋃ i : Fin r, A i` has a cell `A i` whose difference set
`A i - A i` contains the Bohr set `{0}`. -/
theorem katznelsonRuzsaGroupQuestion_zmod (n : ℕ) [NeZero n] :
    KatznelsonRuzsaGroupQuestion (ZMod n) := by
  intro r A hA
  have h0 : (0 : ZMod n) ∈ ⋃ i, A i := hA ▸ Set.mem_univ (0 : ZMod n)
  rcases Set.mem_iUnion.mp h0 with ⟨i, hi⟩
  obtain ⟨η, -, hbohr⟩ := isBohrSetOfRank_singleton_zero_zmod n
  refine ⟨i, 1, η, containsBohrSetOfRank_iff_exists_subset.mpr ⟨{0}, hbohr, ?_⟩⟩
  rintro x rfl
  exact ⟨0, hi, 0, hi, sub_self 0⟩

/-- **Sharpness obstruction to naive reduction of `d ≥ 4` to `d = 3` in
`BohrEndomorphismDensityConjecture`**: on `ℤ`, the four finite-index endomorphisms
`φ = ![id, -id, id, -id]` each have range index `1` and satisfy `∑ j, φ j = 0`, yet the grouped
pair `φ 2 + φ 3 = 0` does not have finite-index range in `ℤ`. -/
theorem exists_four_endomorphisms_int_sum_zero_not_finiteIndex_pair :
    ∃ φ : Fin 4 → (ℤ →+ ℤ),
      (∀ j, (φ j).range.FiniteIndex) ∧
      (∀ j, (φ j).range.index = 1) ∧
      (∑ j : Fin 4, φ j) = 0 ∧
      ¬ (φ 2 + φ 3).range.FiniteIndex := by
  let φ : Fin 4 → (ℤ →+ ℤ) :=
    ![AddMonoidHom.id ℤ, -AddMonoidHom.id ℤ, AddMonoidHom.id ℤ, -AddMonoidHom.id ℤ]
  have hrange : ∀ j : Fin 4, (φ j).range = ⊤ := by
    intro j
    fin_cases j
    · ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    · ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨-x, by simp [φ]⟩⟩
    · ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    · ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨-x, by simp [φ]⟩⟩
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hrange j]
    infer_instance
  · intro j
    rw [hrange j, AddSubgroup.index_top]
  · ext
    simp [Fin.sum_univ_four, φ]
  · intro hfi
    have hzero : φ 2 + φ 3 = 0 := by
      ext
      simp [φ]
    rw [hzero] at hfi
    have hbot : (0 : ℤ →+ ℤ).range = ⊥ := by
      ext x
      simp
    rw [hbot] at hfi
    have hne : (⊥ : AddSubgroup ℤ).index ≠ 0 := hfi.index_ne_zero
    rw [AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite] at hne
    exact hne rfl

end Unconditional

end TopologicalAddGroup

end

module

public import PaperLib.GroupTheory.Sequenceable.Subset
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.UniformSampling

/-!
# Subset Orderings, Partial-Sum Sequencings, Graham's Conjecture, and Splitting

Foundational infrastructure for subset partial-sum sequencing in additive groups, Graham's
conjecture on cyclic groups of prime order, and balanced 4-partition anti-concentration for
additively dissociated sets, bridging `Finset` orderings and `t`-weak sequencings with the
canonical set-level predicates in `PaperLib.GroupTheory.Sequenceable.Subset`:

1. **Subset orderings (`Finset.IsOrdering`)**: injective enumerations `a : Fin #A → G` of a
   finite subset `A : Finset G`, together with range, image, sum, existence, and
   `Set.range`-equivalence lemmas (`Finset.isOrdering_iff_injective_range`).
2. **Partial-sum sequencing predicates (`SubsetSequencing.*` and `Finset.*`)**: sequence-level
   predicates `SubsetSequencing.HasDistinctPartialSums` (distinctness of `partialSum a` without
   requiring injectivity of `a`, contrasted with `HasDistinctPartialSum`),
   `SubsetSequencing.IsPartialSumSequencing`, `SubsetSequencing.IsWeakPartialSumSequencing`,
   and `SubsetSequencing.IsStrictWeakPartialSumSequencing`, together with subset-level predicates
   `Finset.IsDistinctPartialSumOrdering`, `Finset.HasDistinctPartialSumOrdering`,
   `Finset.IsSequencing`, `Finset.IsSequenceable`, `Finset.IsWeakSequencing`,
   `Finset.IsWeakSequenceable`, `Finset.IsStrictWeakSequencing`, and
   `Finset.IsStrictWeakSequenceable`, and equivalence bridges to `IsAddSubsetSequencing` and
   `IsAddSubsetSequenceable`.
3. **Subinterval sum API and invariance**: telescoping identities expressing partial sums and
   their differences as contiguous subinterval sums, subinterval-nonvanishing characterizations
   (`SubsetSequencing.isWeakPartialSumSequencing_iff_forall_subinterval`,
   `SubsetSequencing.isPartialSumSequencing_iff_forall_subinterval`, and `Finset.Icc` delegation
   `SubsetSequencing.isPartialSumSequencing_iff_forall_Icc`), window-width monotonicity, base
   cases for `t ≤ 1` or `#A ≤ 1`, a strict-`1`-weak non-sequenceability counterexample on
   nonzero residues modulo an odd prime `p` (`ZMod.not_isStrictWeakSequenceable_one_erase_zero`),
   and transport under `AddEquiv` and `(ZMod k)ˣ` dilations.
4. **Graham's conjecture**: canonical valid-ordering formulation `ZMod.GrahamConjectureAt` and
   `ZMod.GrahamConjecture`, bridges from `GrahamSubsetConjectureFor` and
   `GrahamPrimeSubsetConjecture`, the zero-sum equivalence between valid orderings and classical
   sequencings, and the base case `p = 2`.
5. **Dissociated 4-splitting anti-concentration**: `Finset.balancedQuadPartitions`, nonemptiness
   when `4 ∣ #D`, the uniform anti-concentration bound `Finset.addDissociated_splitting_prob_le`
   (and its quarter-size specialization), and `ProbabilityTheory.uniformOn` measure versions.

## Main declarations

- `Finset.IsOrdering`, `Finset.isOrdering_iff_injective_range`: injective enumerations of finite
  sets and their range characterization.
- `SubsetSequencing.HasDistinctPartialSums`,
  `SubsetSequencing.hasDistinctPartialSum_iff_injective_and_hasDistinctPartialSums`,
  `SubsetSequencing.IsPartialSumSequencing`, `SubsetSequencing.IsWeakPartialSumSequencing`,
  `SubsetSequencing.IsStrictWeakPartialSumSequencing`: sequence-level partial-sum conditions.
- `Finset.IsDistinctPartialSumOrdering`, `Finset.HasDistinctPartialSumOrdering`,
  `Finset.IsSequencing`, `Finset.IsSequenceable`,
  `Finset.isSequencing_iff_isAddSubsetSequencing`,
  `Finset.isSequenceable_iff_isAddSubsetSequenceable`,
  `Finset.isDistinctPartialSumOrdering_iff_isSequencing_of_sum_eq_zero`,
  `Finset.IsWeakSequencing`, `Finset.IsWeakSequenceable`, `Finset.IsStrictWeakSequencing`,
  `Finset.IsStrictWeakSequenceable`: subset-level sequencing predicates and `Sequenceable.Subset`
  bridges.
- `SubsetSequencing.partialSum_eq_sum_filter`, `SubsetSequencing.partialSum_sub_partialSum_eq`,
  `SubsetSequencing.isPartialSumSequencing_iff_forall_subinterval`,
  `SubsetSequencing.isPartialSumSequencing_iff_forall_Icc`,
  `SubsetSequencing.isWeakPartialSumSequencing_iff_forall_subinterval`,
  `Finset.IsOrdering.isWeakSequencing_of_le_one`, `Finset.isWeakSequenceable_of_le_one`,
  `Finset.isSequenceable_of_card_le_one`, `ZMod.not_isStrictWeakSequenceable_one_erase_zero`.
- `AddEquiv.isOrdering_comp`, `AddEquiv.isPartialSumSequencing_comp`,
  `AddEquiv.isWeakPartialSumSequencing_comp`, `AddEquiv.isSequenceable_map`,
  `AddEquiv.isWeakSequenceable_map`, `ZMod.isSequenceable_units_smul_iff`,
  `ZMod.isWeakSequenceable_units_smul_iff`: isomorphism and unit-dilation invariance.
- `ZMod.GrahamConjectureAt`, `ZMod.GrahamConjecture`,
  `ZMod.GrahamConjectureAt.of_grahamSubsetConjectureFor`,
  `ZMod.grahamConjecture_of_grahamPrimeSubsetConjecture`, `ZMod.grahamConjectureAt_two`,
  `ZMod.isSequenceable_and_hasDistinctPartialSumOrdering_two`: Graham's conjecture and bridges.
- `Finset.balancedQuadPartitions`, `Finset.balancedQuadPartitions_nonempty`,
  `Finset.addDissociated_splitting_prob_le`, `Finset.addDissociated_splitting_prob_le_quarter`,
  `Finset.uniformOn_addDissociated_splitting_le`,
  `Finset.uniformOn_addDissociated_splitting_toReal_le`: balanced 4-partition anti-concentration.

## References

* Simone Costa, Stefano Della Fiore, *New bounds for (weak) sequenceability in $\mathbb{Z}_k$*,
  arXiv:2602.19989 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

/-! ### 1. Subset Orderings -/

namespace Finset

section IsOrdering

variable {G : Type*}

/-- An ordering of a finite set `A : Finset G` is an injective enumeration `a : Fin #A → G`
taking all values in `A`. -/
@[expose] def IsOrdering (A : Finset G) (a : Fin #A → G) : Prop :=
  Function.Injective a ∧ ∀ i, a i ∈ A

/-- Definitional unfolding of `Finset.IsOrdering`. -/
theorem isOrdering_def (A : Finset G) (a : Fin #A → G) :
    A.IsOrdering a ↔ Function.Injective a ∧ ∀ i, a i ∈ A :=
  Iff.rfl

@[simp, grind =]
theorem isOrdering_iff (A : Finset G) (a : Fin #A → G) :
    A.IsOrdering a ↔ Function.Injective a ∧ ∀ i, a i ∈ A :=
  Iff.rfl

/-- An ordering `a` of `A` is an injective map `Fin #A → G`. -/
lemma IsOrdering.injective {A : Finset G} {a : Fin #A → G} (ha : A.IsOrdering a) :
    Function.Injective a :=
  ha.1

/-- Every entry of an ordering `a` of `A` belongs to `A`. -/
lemma IsOrdering.mem {A : Finset G} {a : Fin #A → G} (ha : A.IsOrdering a) (i : Fin #A) :
    a i ∈ A :=
  ha.2 i

/-- The image of `Finset.univ` under an ordering `a` of `A` equals `A`. -/
theorem IsOrdering.image_univ_eq [DecidableEq G] {A : Finset G} {a : Fin #A → G}
    (ha : A.IsOrdering a) : Finset.univ.image a = A := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact ha.2 i
  · rw [card_image_of_injective _ ha.1, card_fin]

/-- The set-theoretic range of an ordering `a` of `A` equals `(A : Set G)`. -/
theorem IsOrdering.range_eq {A : Finset G} {a : Fin #A → G} (ha : A.IsOrdering a) :
    Set.range a = (A : Set G) := by
  classical
  have himg : (Finset.univ.image a : Set G) = (A : Set G) :=
    congrArg (fun S : Finset G ↦ (S : Set G)) ha.image_univ_eq
  simpa [Set.ext_iff] using himg

/-- Equivalence between `Finset.IsOrdering` and injective enumerations with range `(A : Set G)`. -/
theorem isOrdering_iff_injective_range (A : Finset G) (a : Fin #A → G) :
    A.IsOrdering a ↔ Function.Injective a ∧ Set.range a = (A : Set G) := by
  refine ⟨fun ha ↦ ⟨ha.injective, ha.range_eq⟩, fun ⟨hinj, hrng⟩ ↦ ⟨hinj, fun i ↦ ?_⟩⟩
  exact Finset.mem_coe.mp (hrng ▸ Set.mem_range_self i)

/-- Summing along an ordering `a` of `A` equals summing over `A`. -/
theorem IsOrdering.sum_eq {M : Type*} [AddCommMonoid M] {A : Finset M} {a : Fin #A → M}
    (ha : A.IsOrdering a) : ∑ i : Fin #A, a i = ∑ x ∈ A, x := by
  classical
  conv_rhs => rw [← ha.image_univ_eq]
  rw [sum_image (fun i _ j _ hij ↦ ha.1 hij)]

/-- Every finite set `A : Finset G` admits at least one ordering `a : Fin #A → G`. -/
theorem exists_isOrdering (A : Finset G) : ∃ a : Fin #A → G, A.IsOrdering a := by
  refine ⟨fun i ↦ (A.equivFin.symm i).val, fun i j hij ↦ ?_, fun i ↦ (A.equivFin.symm i).property⟩
  exact A.equivFin.symm.injective (Subtype.ext hij)

end IsOrdering

end Finset

/-! ### 2. Partial-Sum Sequencing Predicates -/

namespace SubsetSequencing

section SequencePredicates

variable {G : Type*} [AddGroup G]

/-- A sequence `a : Fin m → G` has distinct partial sums if `partialSum a` is injective.
Unlike `HasDistinctPartialSum`, this predicate does not require `a` itself to be injective. -/
@[expose] def HasDistinctPartialSums {m : ℕ} (a : Fin m → G) : Prop :=
  Function.Injective (partialSum a)

/-- Definitional unfolding of `SubsetSequencing.HasDistinctPartialSums`. -/
theorem hasDistinctPartialSums_def {m : ℕ} (a : Fin m → G) :
    HasDistinctPartialSums a ↔ Function.Injective (partialSum a) :=
  Iff.rfl

@[simp, grind =]
theorem hasDistinctPartialSums_iff {m : ℕ} (a : Fin m → G) :
    HasDistinctPartialSums a ↔ Function.Injective (partialSum a) :=
  Iff.rfl

/-- Equivalence relating `HasDistinctPartialSum` to `Injective a ∧ HasDistinctPartialSums a`. -/
theorem hasDistinctPartialSum_iff_injective_and_hasDistinctPartialSums {m : ℕ} (a : Fin m → G) :
    HasDistinctPartialSum a ↔ Function.Injective a ∧ HasDistinctPartialSums a :=
  Iff.rfl

/-- A sequence `a : Fin m → G` is a partial-sum sequencing if all its partial sums are distinct
and every proper prefix partial sum `partialSum a i` (`i + 1 < m`) is nonzero. -/
@[expose] def IsPartialSumSequencing {m : ℕ} (a : Fin m → G) : Prop :=
  Function.Injective (partialSum a) ∧ ∀ i : Fin m, i.val + 1 < m → partialSum a i ≠ 0

/-- Definitional unfolding of `SubsetSequencing.IsPartialSumSequencing`. -/
theorem isPartialSumSequencing_def {m : ℕ} (a : Fin m → G) :
    IsPartialSumSequencing a ↔
      Function.Injective (partialSum a) ∧ ∀ i : Fin m, i.val + 1 < m → partialSum a i ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPartialSumSequencing_iff {m : ℕ} (a : Fin m → G) :
    IsPartialSumSequencing a ↔
      Function.Injective (partialSum a) ∧ ∀ i : Fin m, i.val + 1 < m → partialSum a i ≠ 0 :=
  Iff.rfl

/-- A sequence `a : Fin m → G` is a `t`-weak partial-sum sequencing if partial sums within index
distance `≤ t` are distinct and proper prefix partial sums of length `≤ t` are nonzero. -/
@[expose] def IsWeakPartialSumSequencing (t : ℕ) {m : ℕ} (a : Fin m → G) : Prop :=
  (∀ i j : Fin m, i < j → j.val - i.val ≤ t → partialSum a i ≠ partialSum a j) ∧
    (∀ i : Fin m, i.val + 1 < m → i.val + 1 ≤ t → partialSum a i ≠ 0)

/-- Definitional unfolding of `SubsetSequencing.IsWeakPartialSumSequencing`. -/
theorem isWeakPartialSumSequencing_def (t : ℕ) {m : ℕ} (a : Fin m → G) :
    IsWeakPartialSumSequencing t a ↔
      (∀ i j : Fin m, i < j → j.val - i.val ≤ t → partialSum a i ≠ partialSum a j) ∧
        (∀ i : Fin m, i.val + 1 < m → i.val + 1 ≤ t → partialSum a i ≠ 0) :=
  Iff.rfl

@[simp, grind =]
theorem isWeakPartialSumSequencing_iff (t : ℕ) {m : ℕ} (a : Fin m → G) :
    IsWeakPartialSumSequencing t a ↔
      (∀ i j : Fin m, i < j → j.val - i.val ≤ t → partialSum a i ≠ partialSum a j) ∧
        (∀ i : Fin m, i.val + 1 < m → i.val + 1 ≤ t → partialSum a i ≠ 0) :=
  Iff.rfl

/-- A sequence `a : Fin m → G` is a strict `t`-weak partial-sum sequencing if any two distinct
indices at distance at most `t` have nonzero, distinct partial sums. -/
@[expose] def IsStrictWeakPartialSumSequencing (t : ℕ) {m : ℕ} (a : Fin m → G) : Prop :=
  ∀ i j : Fin m, i ≠ j → (i.val : ℤ) - j.val ≤ t → (j.val : ℤ) - i.val ≤ t →
    partialSum a i ≠ 0 ∧ partialSum a j ≠ 0 ∧ partialSum a i ≠ partialSum a j

/-- Definitional unfolding of `SubsetSequencing.IsStrictWeakPartialSumSequencing`. -/
theorem isStrictWeakPartialSumSequencing_def (t : ℕ) {m : ℕ} (a : Fin m → G) :
    IsStrictWeakPartialSumSequencing t a ↔
      ∀ i j : Fin m, i ≠ j → (i.val : ℤ) - j.val ≤ t → (j.val : ℤ) - i.val ≤ t →
        partialSum a i ≠ 0 ∧ partialSum a j ≠ 0 ∧ partialSum a i ≠ partialSum a j :=
  Iff.rfl

@[simp, grind =]
theorem isStrictWeakPartialSumSequencing_iff (t : ℕ) {m : ℕ} (a : Fin m → G) :
    IsStrictWeakPartialSumSequencing t a ↔
      ∀ i j : Fin m, i ≠ j → (i.val : ℤ) - j.val ≤ t → (j.val : ℤ) - i.val ≤ t →
        partialSum a i ≠ 0 ∧ partialSum a j ≠ 0 ∧ partialSum a i ≠ partialSum a j :=
  Iff.rfl

/-- Every strict `t`-weak partial-sum sequencing is a `t`-weak partial-sum sequencing. -/
theorem IsStrictWeakPartialSumSequencing.isWeakPartialSumSequencing {t m : ℕ} {a : Fin m → G}
    (ha : IsStrictWeakPartialSumSequencing t a) : IsWeakPartialSumSequencing t a := by
  refine ⟨fun i j hij hdist ↦ (ha i j hij.ne (by omega) (by omega)).2.2, fun i him hle ↦ ?_⟩
  let j : Fin m := ⟨i.val + 1, him⟩
  have hne_val : i.val ≠ i.val + 1 := by omega
  have hij : i ≠ j := fun h ↦ hne_val (congrArg Fin.val h)
  have h1 : (i.val : ℤ) - j.val ≤ t := by
    change ((i.val : ℕ) : ℤ) - ((i.val + 1 : ℕ) : ℤ) ≤ t
    omega
  have h2 : (j.val : ℤ) - i.val ≤ t := by
    change ((i.val + 1 : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) ≤ t
    omega
  exact (ha i j hij h1 h2).1

end SequencePredicates

end SubsetSequencing

namespace Finset

section SubsetPredicates

open SubsetSequencing


variable {G : Type*} [AddGroup G]

/-- `a : Fin #A → G` is a distinct-partial-sum ordering of `A` if it orders `A` with pairwise
distinct partial sums. -/
@[expose] def IsDistinctPartialSumOrdering (A : Finset G) (a : Fin #A → G) : Prop :=
  A.IsOrdering a ∧ HasDistinctPartialSums a

/-- Definitional unfolding of `Finset.IsDistinctPartialSumOrdering`. -/
theorem isDistinctPartialSumOrdering_def (A : Finset G) (a : Fin #A → G) :
    A.IsDistinctPartialSumOrdering a ↔ A.IsOrdering a ∧ HasDistinctPartialSums a :=
  Iff.rfl

@[simp, grind =]
theorem isDistinctPartialSumOrdering_iff (A : Finset G) (a : Fin #A → G) :
    A.IsDistinctPartialSumOrdering a ↔ A.IsOrdering a ∧ HasDistinctPartialSums a :=
  Iff.rfl

/-- `A : Finset G` admits a distinct-partial-sum ordering if there exists an ordering of `A` with
pairwise distinct partial sums. -/
@[expose] def HasDistinctPartialSumOrdering (A : Finset G) : Prop :=
  ∃ a : Fin #A → G, A.IsDistinctPartialSumOrdering a

/-- Definitional unfolding of `Finset.HasDistinctPartialSumOrdering`. -/
theorem hasDistinctPartialSumOrdering_def (A : Finset G) :
    A.HasDistinctPartialSumOrdering ↔ ∃ a : Fin #A → G, A.IsDistinctPartialSumOrdering a :=
  Iff.rfl

@[simp, grind =]
theorem hasDistinctPartialSumOrdering_iff (A : Finset G) :
    A.HasDistinctPartialSumOrdering ↔ ∃ a : Fin #A → G, A.IsDistinctPartialSumOrdering a :=
  Iff.rfl

/-- Equivalence relating `Finset.IsDistinctPartialSumOrdering` to `HasDistinctPartialSum`. -/
theorem isDistinctPartialSumOrdering_iff_isOrdering_and_hasDistinctPartialSum {A : Finset G}
    {a : Fin #A → G} :
    A.IsDistinctPartialSumOrdering a ↔ A.IsOrdering a ∧ HasDistinctPartialSum a :=
  ⟨fun ⟨ho, hs⟩ ↦ ⟨ho, ho.injective, hs⟩, fun ⟨ho, hd⟩ ↦ ⟨ho, hd.2⟩⟩

/-- `a : Fin #A → G` is a partial-sum sequencing of `A` if it orders `A` and satisfies
`IsPartialSumSequencing a`. -/
@[expose] def IsSequencing (A : Finset G) (a : Fin #A → G) : Prop :=
  A.IsOrdering a ∧ IsPartialSumSequencing a

/-- Definitional unfolding of `Finset.IsSequencing`. -/
theorem isSequencing_def (A : Finset G) (a : Fin #A → G) :
    A.IsSequencing a ↔ A.IsOrdering a ∧ IsPartialSumSequencing a :=
  Iff.rfl

@[simp, grind =]
theorem isSequencing_iff (A : Finset G) (a : Fin #A → G) :
    A.IsSequencing a ↔ A.IsOrdering a ∧ IsPartialSumSequencing a :=
  Iff.rfl

/-- Bridge identifying `Finset.IsSequencing A a` with `IsAddSubsetSequencing (A : Set G) a`. -/
theorem isSequencing_iff_isAddSubsetSequencing (A : Finset G) (a : Fin #A → G) :
    A.IsSequencing a ↔ IsAddSubsetSequencing (A : Set G) a := by
  rw [isSequencing_iff, isPartialSumSequencing_iff, isOrdering_iff_injective_range,
    isAddSubsetSequencing_iff]
  tauto

/-- `A : Finset G` is partial-sum sequenceable if it admits a partial-sum sequencing. -/
@[expose] def IsSequenceable (A : Finset G) : Prop :=
  ∃ a : Fin #A → G, A.IsSequencing a

/-- Definitional unfolding of `Finset.IsSequenceable`. -/
theorem isSequenceable_def (A : Finset G) :
    A.IsSequenceable ↔ ∃ a : Fin #A → G, A.IsSequencing a :=
  Iff.rfl

@[simp, grind =]
theorem isSequenceable_iff (A : Finset G) :
    A.IsSequenceable ↔ ∃ a : Fin #A → G, A.IsSequencing a :=
  Iff.rfl

/-- Bridge identifying `Finset.IsSequenceable A` with `IsAddSubsetSequenceable (A : Set G)`. -/
theorem isSequenceable_iff_isAddSubsetSequenceable (A : Finset G) :
    A.IsSequenceable ↔ IsAddSubsetSequenceable (A : Set G) := by
  rw [isSequenceable_iff, isAddSubsetSequenceable_coe_finset_iff]
  exact exists_congr fun a ↦ isSequencing_iff_isAddSubsetSequencing A a

/-- `a : Fin #A → G` is a `t`-weak sequencing of `A` if it orders `A` and satisfies
`IsWeakPartialSumSequencing t a`. -/
@[expose] def IsWeakSequencing (t : ℕ) (A : Finset G) (a : Fin #A → G) : Prop :=
  A.IsOrdering a ∧ IsWeakPartialSumSequencing t a

/-- Definitional unfolding of `Finset.IsWeakSequencing`. -/
theorem isWeakSequencing_def (t : ℕ) (A : Finset G) (a : Fin #A → G) :
    A.IsWeakSequencing t a ↔ A.IsOrdering a ∧ IsWeakPartialSumSequencing t a :=
  Iff.rfl

@[simp, grind =]
theorem isWeakSequencing_iff (t : ℕ) (A : Finset G) (a : Fin #A → G) :
    A.IsWeakSequencing t a ↔ A.IsOrdering a ∧ IsWeakPartialSumSequencing t a :=
  Iff.rfl

/-- `A : Finset G` is `t`-weakly sequenceable if it admits a `t`-weak sequencing. -/
@[expose] def IsWeakSequenceable (t : ℕ) (A : Finset G) : Prop :=
  ∃ a : Fin #A → G, A.IsWeakSequencing t a

/-- Definitional unfolding of `Finset.IsWeakSequenceable`. -/
theorem isWeakSequenceable_def (t : ℕ) (A : Finset G) :
    A.IsWeakSequenceable t ↔ ∃ a : Fin #A → G, A.IsWeakSequencing t a :=
  Iff.rfl

@[simp, grind =]
theorem isWeakSequenceable_iff (t : ℕ) (A : Finset G) :
    A.IsWeakSequenceable t ↔ ∃ a : Fin #A → G, A.IsWeakSequencing t a :=
  Iff.rfl

/-- `a : Fin #A → G` is a strict `t`-weak sequencing of `A` if it orders `A` and satisfies
`IsStrictWeakPartialSumSequencing t a`. -/
@[expose] def IsStrictWeakSequencing (t : ℕ) (A : Finset G) (a : Fin #A → G) : Prop :=
  A.IsOrdering a ∧ IsStrictWeakPartialSumSequencing t a

/-- Definitional unfolding of `Finset.IsStrictWeakSequencing`. -/
theorem isStrictWeakSequencing_def (t : ℕ) (A : Finset G) (a : Fin #A → G) :
    A.IsStrictWeakSequencing t a ↔ A.IsOrdering a ∧ IsStrictWeakPartialSumSequencing t a :=
  Iff.rfl

@[simp, grind =]
theorem isStrictWeakSequencing_iff (t : ℕ) (A : Finset G) (a : Fin #A → G) :
    A.IsStrictWeakSequencing t a ↔ A.IsOrdering a ∧ IsStrictWeakPartialSumSequencing t a :=
  Iff.rfl

/-- `A : Finset G` is strictly `t`-weakly sequenceable if it admits a strict `t`-weak sequencing.
-/
@[expose] def IsStrictWeakSequenceable (t : ℕ) (A : Finset G) : Prop :=
  ∃ a : Fin #A → G, A.IsStrictWeakSequencing t a

/-- Definitional unfolding of `Finset.IsStrictWeakSequenceable`. -/
theorem isStrictWeakSequenceable_def (t : ℕ) (A : Finset G) :
    A.IsStrictWeakSequenceable t ↔ ∃ a : Fin #A → G, A.IsStrictWeakSequencing t a :=
  Iff.rfl

@[simp, grind =]
theorem isStrictWeakSequenceable_iff (t : ℕ) (A : Finset G) :
    A.IsStrictWeakSequenceable t ↔ ∃ a : Fin #A → G, A.IsStrictWeakSequencing t a :=
  Iff.rfl

/-- Every partial-sum sequenceable finite subset admits a distinct-partial-sum ordering. -/
theorem IsSequenceable.hasDistinctPartialSumOrdering {A : Finset G} (hA : A.IsSequenceable) :
    A.HasDistinctPartialSumOrdering :=
  let ⟨a, ha_ord, ha_seq⟩ := hA
  ⟨a, ha_ord, ha_seq.1⟩

/-- Every strictly `t`-weakly sequenceable finite subset is `t`-weakly sequenceable. -/
theorem IsStrictWeakSequenceable.isWeakSequenceable {t : ℕ} {A : Finset G}
    (hA : A.IsStrictWeakSequenceable t) : A.IsWeakSequenceable t :=
  let ⟨a, ha_ord, ha_strict⟩ := hA
  ⟨a, ha_ord, ha_strict.isWeakPartialSumSequencing⟩

end SubsetPredicates

end Finset

/-! ### 3. Subinterval Sums, Monotonicity, Base Cases, and Dilation Transfer -/

namespace SubsetSequencing

section SubintervalAPI

/-- Express `partialSum a j` as the sum of `a k` over all indices `k ≤ j`. -/
theorem partialSum_eq_sum_filter {G : Type*} [AddCommGroup G] {m : ℕ}
    (a : Fin m → G) (j : Fin m) :
    partialSum a j = ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k ≤ j), a k := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k ≤ ⟨0, hj⟩) = {⟨0, hj⟩} := by
      ext k
      simp [Fin.ext_iff, Fin.le_def]
    rw [hfilt, Finset.sum_singleton, partialSum_mk_zero]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have hnot : (⟨j + 1, hj⟩ : Fin m) ∉
        Finset.univ.filter (fun k : Fin m ↦ k ≤ ⟨j, hj'⟩) := by
      simp [Fin.le_def]
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ k ≤ ⟨j + 1, hj⟩) =
        insert ⟨j + 1, hj⟩ (Finset.univ.filter (fun k : Fin m ↦ k ≤ ⟨j, hj'⟩)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]
      omega
    rw [hfilt, Finset.sum_insert hnot, ← ih hj', partialSum_mk_succ, add_comm]

/-- For `i ≤ j`, `partialSum a j - partialSum a i` equals the sum of `a k` over `i < k ≤ j`. -/
theorem partialSum_sub_partialSum_eq {G : Type*} [AddCommGroup G] {m : ℕ}
    (a : Fin m → G) {i j : Fin m} (hij : i ≤ j) :
    partialSum a j - partialSum a i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i < k ∧ k ≤ j), a k := by
  rw [partialSum_eq_sum_filter a j, partialSum_eq_sum_filter a i]
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin m ↦ k ≤ i))
      (Finset.univ.filter (fun k : Fin m ↦ i < k ∧ k ≤ j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact absurd (hk2.1.trans_le hk1) (lt_irrefl i)
  have hunion : Finset.univ.filter (fun k : Fin m ↦ k ≤ j) =
      Finset.univ.filter (fun k : Fin m ↦ k ≤ i) ∪
        Finset.univ.filter (fun k : Fin m ↦ i < k ∧ k ≤ j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hkj ↦ (le_or_gt k i).imp_right fun hik ↦ ⟨hik, hkj⟩,
      fun h ↦ h.elim (fun hki ↦ hki.trans hij) And.right⟩
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Every partial-sum sequencing is a `t`-weak partial-sum sequencing for every `t`. -/
theorem isWeakPartialSumSequencing_of_isPartialSumSequencing {G : Type*} [AddGroup G]
    (t : ℕ) {m : ℕ} {a : Fin m → G} (ha : IsPartialSumSequencing a) :
    IsWeakPartialSumSequencing t a :=
  ⟨fun _ _ hij _ ↦ ha.1.ne hij.ne, fun i him _ ↦ ha.2 i him⟩

/-- When `m ≤ t`, `IsPartialSumSequencing a` and `IsWeakPartialSumSequencing t a` coincide. -/
theorem isPartialSumSequencing_iff_isWeakPartialSumSequencing_of_le {G : Type*} [AddGroup G]
    {t m : ℕ} (hmt : m ≤ t) (a : Fin m → G) :
    IsPartialSumSequencing a ↔ IsWeakPartialSumSequencing t a := by
  refine ⟨isWeakPartialSumSequencing_of_isPartialSumSequencing t, fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ ?_,
    fun i him ↦ h2 i him (by omega)⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd h (h1 i j hij (by omega))
  · rfl
  · exact absurd h.symm (h1 j i hji (by omega))

/-- `IsWeakPartialSumSequencing t a` is antitone in the window parameter `t`. -/
theorem isWeakPartialSumSequencing_anti {G : Type*} [AddGroup G]
    {s t : ℕ} (hst : s ≤ t) {m : ℕ} {a : Fin m → G}
    (ha : IsWeakPartialSumSequencing t a) :
    IsWeakPartialSumSequencing s a :=
  ⟨fun i j hij hle ↦ ha.1 i j hij (hle.trans hst),
    fun i him hle ↦ ha.2 i him (hle.trans hst)⟩

private lemma sum_subinterval_zero_eq {G : Type*} [AddCommGroup G] {m : ℕ}
    (a : Fin m → G) {r : ℕ} (hr : r < m) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ 0 ≤ k.val ∧ k.val ≤ r), a k =
      partialSum a ⟨r, hr⟩ := by
  rw [partialSum_eq_sum_filter]
  congr 1

private lemma sum_subinterval_succ_eq {G : Type*} [AddCommGroup G] {m : ℕ}
    (a : Fin m → G) {i r : ℕ} (hir : i + 1 ≤ r) (hr : r < m) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i + 1 ≤ k.val ∧ k.val ≤ r), a k =
      partialSum a ⟨r, hr⟩ - partialSum a ⟨i, by omega⟩ := by
  have hi : i < m := by omega
  have hij : (⟨i, hi⟩ : Fin m) ≤ ⟨r, hr⟩ := by simp [Fin.le_def]; omega
  rw [partialSum_sub_partialSum_eq a hij]
  congr 1

/-- A sequence `a : Fin m → G` is a `t`-weak partial-sum sequencing if and only if every proper
nonempty contiguous subinterval of length at most `t` has nonzero sum. -/
theorem isWeakPartialSumSequencing_iff_forall_subinterval {G : Type*} [AddCommGroup G]
    (t : ℕ) {m : ℕ} (a : Fin m → G) :
    IsWeakPartialSumSequencing t a ↔
      ∀ l r : ℕ, l ≤ r → r < m → r - l + 1 < m → r - l + 1 ≤ t →
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ l ≤ k.val ∧ k.val ≤ r), a k ≠ 0 := by
  constructor
  · rintro ⟨h1, h2⟩ l r hlr hr hproper ht
    rcases l with _ | i
    · rw [sum_subinterval_zero_eq a hr]
      exact h2 ⟨r, hr⟩ (by simpa using hproper) (by simpa using ht)
    · rw [sum_subinterval_succ_eq a hlr hr]
      have hi : i < m := by omega
      have hir : (⟨i, hi⟩ : Fin m) < ⟨r, hr⟩ := by simp [Fin.lt_def]; omega
      exact sub_ne_zero.mpr (Ne.symm (h1 ⟨i, hi⟩ ⟨r, hr⟩ hir (by simp; omega)))
  · intro hsub
    refine ⟨fun i j hij hdist ↦ ?_, fun i him hit ↦ ?_⟩
    · have hne := hsub (i.val + 1) j.val hij j.isLt (by omega) (by omega)
      rw [sum_subinterval_succ_eq a hij j.isLt] at hne
      exact fun h ↦ hne (sub_eq_zero.mpr h.symm)
    · have hne := hsub 0 i.val (Nat.zero_le _) i.isLt (by simpa using him) (by simpa using hit)
      rwa [sum_subinterval_zero_eq a i.isLt] at hne

/-- A sequence `a : Fin m → G` is a partial-sum sequencing if and only if every proper nonempty
contiguous subinterval (`Finset.Icc i j`) has nonzero sum, delegating to
`isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero`. -/
theorem isPartialSumSequencing_iff_forall_Icc {G : Type*} [AddCommGroup G]
    {m : ℕ} (a : Fin m → G) :
    IsPartialSumSequencing a ↔
      ∀ i j : Fin m, i ≤ j → ¬(i.val = 0 ∧ j.val + 1 = m) → ∑ l ∈ Finset.Icc i j, a l ≠ 0 :=
  isAddSubsetSequencing_iff_forall_subinterval_sum_ne_zero a

/-- A sequence `a : Fin m → G` is a partial-sum sequencing if and only if every proper nonempty
contiguous subinterval has nonzero sum. -/
theorem isPartialSumSequencing_iff_forall_subinterval {G : Type*} [AddCommGroup G]
    {m : ℕ} (a : Fin m → G) :
    IsPartialSumSequencing a ↔
      ∀ l r : ℕ, l ≤ r → r < m → r - l + 1 < m →
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ l ≤ k.val ∧ k.val ≤ r), a k ≠ 0 := by
  rw [isPartialSumSequencing_iff_forall_Icc]
  constructor
  · intro h l r hlr hr hproper
    have hfilt : Finset.univ.filter (fun k : Fin m ↦ l ≤ k.val ∧ k.val ≤ r) =
        Finset.Icc (⟨l, Nat.lt_of_le_of_lt hlr hr⟩ : Fin m) ⟨r, hr⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    rw [hfilt]
    exact h ⟨l, Nat.lt_of_le_of_lt hlr hr⟩ ⟨r, hr⟩ hlr (by dsimp; omega)
  · intro h i j hij hnot
    have hfilt : Finset.Icc i j =
        Finset.univ.filter (fun k : Fin m ↦ i.val ≤ k.val ∧ k.val ≤ j.val) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rw [hfilt]
    have hlt : j.val - i.val + 1 < m := by
      have hi_le : i.val ≤ j.val := hij
      have hj_lt : j.val < m := j.isLt
      omega
    exact h i.val j.val hij j.isLt hlt

end SubintervalAPI

end SubsetSequencing

namespace Finset

section ZeroSumAndBase

open SubsetSequencing

/-- When the total sum over `A : Finset G` vanishes in an abelian group, a distinct-partial-sum
ordering of `A` is equivalent to a classical partial-sum sequencing of `A`. -/
theorem isDistinctPartialSumOrdering_iff_isSequencing_of_sum_eq_zero {G : Type*} [AddCommGroup G]
    {A : Finset G} (hsum : ∑ x ∈ A, x = 0) (a : Fin #A → G) :
    A.IsDistinctPartialSumOrdering a ↔ A.IsSequencing a := by
  refine ⟨fun ⟨ha_ord, ha_ps⟩ ↦ ⟨ha_ord, ha_ps, fun i him ↦ ?_⟩,
    fun ⟨ha_ord, ha_seq⟩ ↦ ⟨ha_ord, ha_seq.1⟩⟩
  let j : Fin #A := ⟨#A - 1, by omega⟩
  have hij : i ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    omega
  have hj0 : partialSum a j = 0 := by
    rw [partialSum_eq_sum_filter]
    have huniv : Finset.univ.filter (fun k : Fin #A ↦ k ≤ j) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, j]
      omega
    rw [huniv, ha_ord.sum_eq, hsum]
  rw [← hj0]
  exact ha_ps.ne hij

/-- When `∑ x ∈ A, x = 0` in an abelian group, `A` admits a distinct-partial-sum ordering if and
only if `A` is partial-sum sequenceable. -/
theorem hasDistinctPartialSumOrdering_iff_isSequenceable_of_sum_eq_zero {G : Type*} [AddCommGroup G]
    {A : Finset G} (hsum : ∑ x ∈ A, x = 0) :
    A.HasDistinctPartialSumOrdering ↔ A.IsSequenceable :=
  exists_congr fun a ↦ isDistinctPartialSumOrdering_iff_isSequencing_of_sum_eq_zero hsum a

/-- Whenever `(0 : G) ∉ A` and `t ≤ 1`, every ordering of `A` is a `t`-weak sequencing of `A`. -/
theorem IsOrdering.isWeakSequencing_of_le_one {G : Type*} [AddGroup G] {A : Finset G}
    {a : Fin #A → G} (ha : A.IsOrdering a) (h0 : (0 : G) ∉ A) {t : ℕ} (ht : t ≤ 1) :
    A.IsWeakSequencing t a := by
  refine ⟨ha, fun i j hij hdist ↦ ?_, fun i him hit ↦ ?_⟩
  · have hsucc : j.val = i.val + 1 := by omega
    have hjlt : i.val + 1 < #A := by omega
    have hj_eq : j = ⟨i.val + 1, hjlt⟩ := Fin.ext hsucc
    rw [hj_eq, partialSum_mk_succ]
    intro h
    have ha0 : a ⟨i.val + 1, hjlt⟩ = 0 := left_eq_add.mp h
    exact h0 (ha0 ▸ ha.mem _)
  · have hi0 : i.val = 0 := by omega
    have hilt : 0 < #A := by omega
    have hi_eq : i = ⟨0, hilt⟩ := Fin.ext hi0
    rw [hi_eq, partialSum_mk_zero]
    intro h
    exact h0 (h ▸ ha.mem _)

/-- Every finite subset `A` not containing `0` is `t`-weakly sequenceable for all `t ≤ 1`. -/
theorem isWeakSequenceable_of_le_one {G : Type*} [AddGroup G] {A : Finset G}
    (h0 : (0 : G) ∉ A) {t : ℕ} (ht : t ≤ 1) : A.IsWeakSequenceable t :=
  let ⟨a, ha⟩ := A.exists_isOrdering
  ⟨a, ha.isWeakSequencing_of_le_one h0 ht⟩

/-- Every finite subset `A` of cardinality at most `1` is partial-sum sequenceable (via
`isAddSubsetSequenceable_empty` and `isAddSubsetSequenceable_singleton`). -/
theorem isSequenceable_of_card_le_one {G : Type*} [AddGroup G] {A : Finset G}
    (hA : #A ≤ 1) : A.IsSequenceable := by
  rw [isSequenceable_iff_isAddSubsetSequenceable]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty]
    exact isAddSubsetSequenceable_empty
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    rw [hx, Finset.coe_singleton]
    exact isAddSubsetSequenceable_singleton x

/-- Every two-element subset `{x, y} ⊆ G \ {0}` is partial-sum sequenceable (via
`isAddSubsetSequenceable_pair`). -/
theorem isSequenceable_pair {G : Type*} [AddGroup G] [DecidableEq G] {x y : G}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ({x, y} : Finset G).IsSequenceable := by
  rw [isSequenceable_iff_isAddSubsetSequenceable]
  simpa using isAddSubsetSequenceable_pair hx hy hxy

end ZeroSumAndBase

end Finset

namespace ZMod

open SubsetSequencing

/-- For any odd prime `p`, the set `(ZMod p) \ {0}` of nonzero residues is not strictly
`1`-weakly sequenceable, because the total sum of all nonzero elements vanishes in `ZMod p`. -/
theorem not_isStrictWeakSequenceable_one_erase_zero (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
    ¬ Finset.IsStrictWeakSequenceable 1
        ((@Finset.univ (ZMod p) (@ZMod.fintype p ⟨hp.ne_zero⟩)).erase (0 : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨a, ha_ord, ha_strict⟩
  let A : Finset (ZMod p) := Finset.univ.erase (0 : ZMod p)
  have h2le : 2 ≤ #A := by
    have hp2 : p ≠ 2 := fun h ↦ by subst h; exact absurd hodd (by decide)
    have hple : 2 ≤ p := hp.two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
    omega
  have hsum_univ : ∑ x : ZMod p, x = 0 := by
    have hneg : ∑ x : ZMod p, -x = ∑ x : ZMod p, x :=
      Fintype.sum_bijective (-·) neg_injective.bijective_of_finite _ _ fun _ ↦ rfl
    have h2 : (2 : ZMod p) * ∑ x : ZMod p, x = 0 := by
      rw [two_mul]
      calc
        ∑ x : ZMod p, x + ∑ x : ZMod p, x
          = ∑ x : ZMod p, x + ∑ x : ZMod p, -x := by rw [hneg]
        _ = ∑ x : ZMod p, (x + -x) := (Finset.sum_add_distrib).symm
        _ = 0 := by simp
    have hu : IsUnit (2 : ZMod p) :=
      (ZMod.isUnit_iff_coprime 2 p).mpr
        (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat)
    exact hu.mul_right_eq_zero.mp h2
  have hsum_A : ∑ x ∈ A, x = 0 := by
    have hadd : (0 : ZMod p) + ∑ x ∈ A, x = ∑ x : ZMod p, x :=
      Finset.add_sum_erase Finset.univ (fun x : ZMod p ↦ x) (Finset.mem_univ (0 : ZMod p))
    simpa [hsum_univ] using hadd
  let j : Fin #A := ⟨#A - 1, by omega⟩
  let i : Fin #A := ⟨#A - 2, by omega⟩
  have hne_val : #A - 2 ≠ #A - 1 := by omega
  have hij : i ≠ j := fun h ↦ hne_val (congrArg Fin.val h)
  have h1 : (i.val : ℤ) - j.val ≤ 1 := by
    change ((#A - 2 : ℕ) : ℤ) - ((#A - 1 : ℕ) : ℤ) ≤ 1
    omega
  have h2 : (j.val : ℤ) - i.val ≤ 1 := by
    change ((#A - 1 : ℕ) : ℤ) - ((#A - 2 : ℕ) : ℤ) ≤ 1
    omega
  have hlast_ne : partialSum a j ≠ 0 := (ha_strict i j hij h1 h2).2.1
  have hlast_eq : partialSum a j = 0 := by
    rw [partialSum_eq_sum_filter]
    have huniv : Finset.univ.filter (fun k : Fin #A ↦ k ≤ j) = Finset.univ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, j]
      omega
    rw [huniv, ha_ord.sum_eq, hsum_A]
  exact hlast_ne hlast_eq

end ZMod

section IsomorphismAndDilation

open SubsetSequencing

/-- Additive group isomorphisms commute with `partialSum`. -/
theorem AddEquiv.partialSum_comp {G H : Type*} [AddGroup G] [AddGroup H] (e : G ≃+ H)
    {m : ℕ} (a : Fin m → G) (i : Fin m) :
    partialSum (e ∘ a) i = e (partialSum a i) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => simp
  | succ k ih =>
    rw [partialSum_mk_succ, ih (Nat.lt_of_succ_lt hi), Function.comp_apply, ← map_add,
      ← partialSum_mk_succ]

/-- Additive group isomorphisms preserve subset orderings via `Finset.map`. -/
theorem AddEquiv.isOrdering_comp {G H : Type*} [Add G] [Add H] (e : G ≃+ H)
    {A : Finset G} {a : Fin #A → G} (ha : A.IsOrdering a) :
    (A.map e.toEquiv.toEmbedding).IsOrdering
      (e ∘ a ∘ Fin.cast (Finset.card_map (f := e.toEquiv.toEmbedding) (s := A))) :=
  ⟨e.injective.comp (ha.1.comp (Fin.cast_injective _)),
    fun _ ↦ Finset.mem_map_of_mem e.toEquiv.toEmbedding (ha.2 _)⟩

/-- Additive group isomorphisms preserve `SubsetSequencing.IsPartialSumSequencing`. -/
theorem AddEquiv.isPartialSumSequencing_comp {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) {m : ℕ} {a : Fin m → G} (ha : IsPartialSumSequencing a) :
    IsPartialSumSequencing (e ∘ a) := by
  have hp : partialSum (e ∘ a) = e ∘ partialSum a := funext (e.partialSum_comp a)
  refine ⟨hp ▸ e.injective.comp ha.1, fun i him ↦ ?_⟩
  rw [e.partialSum_comp]
  simpa using ha.2 i him

/-- Additive group isomorphisms preserve `SubsetSequencing.IsWeakPartialSumSequencing`. -/
theorem AddEquiv.isWeakPartialSumSequencing_comp {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) {t m : ℕ} {a : Fin m → G} (ha : IsWeakPartialSumSequencing t a) :
    IsWeakPartialSumSequencing t (e ∘ a) := by
  refine ⟨fun i j hij hdist ↦ ?_, fun i him hit ↦ ?_⟩
  · rw [e.partialSum_comp, e.partialSum_comp]
    exact e.injective.ne (ha.1 i j hij hdist)
  · rw [e.partialSum_comp]
    simpa using ha.2 i him hit

private lemma partialSum_comp_finCast {G : Type*} [AddGroup G] {m n : ℕ} (h : m = n)
    (b : Fin n → G) (i : Fin m) :
    partialSum (b ∘ Fin.cast h) i = partialSum b (Fin.cast h i) := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [partialSum_mk_succ, ih (Nat.lt_of_succ_lt hi), Function.comp_apply]
    rfl

private lemma isWeakPartialSumSequencing_comp_finCast {G : Type*} [AddGroup G] {t m n : ℕ}
    (h : m = n) {b : Fin n → G} (hb : IsWeakPartialSumSequencing t b) :
    IsWeakPartialSumSequencing t (b ∘ Fin.cast h) := by
  refine ⟨fun i j hij hdist ↦ ?_, fun i him hit ↦ ?_⟩
  · rw [partialSum_comp_finCast, partialSum_comp_finCast]
    exact hb.1 (Fin.cast h i) (Fin.cast h j) hij hdist
  · rw [partialSum_comp_finCast]
    exact hb.2 (Fin.cast h i) (h ▸ him) hit

/-- Additive group isomorphisms preserve `Finset.IsSequenceable` (delegating to
`AddEquiv.isAddSubsetSequenceable_image`). -/
theorem AddEquiv.isSequenceable_map {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (A : Finset G) :
    (A.map e.toEquiv.toEmbedding).IsSequenceable ↔ A.IsSequenceable := by
  rw [Finset.isSequenceable_iff_isAddSubsetSequenceable,
    Finset.isSequenceable_iff_isAddSubsetSequenceable, Finset.coe_map,
    Equiv.coe_toEmbedding]
  exact e.isAddSubsetSequenceable_image (A : Set G)

/-- Additive group isomorphisms preserve `Finset.IsWeakSequenceable`. -/
theorem AddEquiv.isWeakSequenceable_map {G H : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (t : ℕ) (A : Finset G) :
    (A.map e.toEquiv.toEmbedding).IsWeakSequenceable t ↔ A.IsWeakSequenceable t := by
  refine ⟨fun ⟨b, hb_ord, hb_seq⟩ ↦ ?_, fun ⟨a, ha_ord, ha_seq⟩ ↦ ?_⟩
  · have hcard : #A = #(A.map e.toEquiv.toEmbedding) := (Finset.card_map _).symm
    let a : Fin #A → G := e.symm ∘ b ∘ Fin.cast hcard
    refine ⟨a, ⟨e.symm.injective.comp (hb_ord.1.comp (Fin.cast_injective _)), fun i ↦ ?_⟩,
      isWeakPartialSumSequencing_comp_finCast hcard (e.symm.isWeakPartialSumSequencing_comp hb_seq)⟩
    obtain ⟨x, hxA, hxb⟩ := Finset.mem_map.mp (hb_ord.2 (Fin.cast hcard i))
    change e.symm (b (Fin.cast hcard i)) ∈ A
    rw [← hxb]
    simpa using hxA
  · exact ⟨e ∘ a ∘ Fin.cast (Finset.card_map (f := e.toEquiv.toEmbedding) (s := A)),
      e.isOrdering_comp ha_ord,
      isWeakPartialSumSequencing_comp_finCast _ (e.isWeakPartialSumSequencing_comp ha_seq)⟩

private def unitsMulAddEquiv {k : ℕ} (u : (ZMod k)ˣ) : ZMod k ≃+ ZMod k where
  toFun x := (u : ZMod k) * x
  invFun y := ((u⁻¹ : (ZMod k)ˣ) : ZMod k) * y
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y

private lemma units_smul_finset_eq_map {k : ℕ} (u : (ZMod k)ˣ) (A : Finset (ZMod k)) :
    u • A = A.map (unitsMulAddEquiv u).toEquiv.toEmbedding := by
  ext y
  simp only [Finset.mem_smul_finset, Units.smul_def, Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

/-- Scaling by a unit `u : (ZMod k)ˣ` preserves partial-sum sequenceability. -/
theorem ZMod.isSequenceable_units_smul_iff {k : ℕ} (u : (ZMod k)ˣ) (A : Finset (ZMod k)) :
    (u • A).IsSequenceable ↔ A.IsSequenceable := by
  rw [units_smul_finset_eq_map]
  exact (unitsMulAddEquiv u).isSequenceable_map A

/-- Scaling by a unit `u : (ZMod k)ˣ` preserves `t`-weak partial-sum sequenceability. -/
theorem ZMod.isWeakSequenceable_units_smul_iff (t : ℕ) {k : ℕ} (u : (ZMod k)ˣ)
    (A : Finset (ZMod k)) :
    (u • A).IsWeakSequenceable t ↔ A.IsWeakSequenceable t := by
  rw [units_smul_finset_eq_map]
  exact (unitsMulAddEquiv u).isWeakSequenceable_map t A

end IsomorphismAndDilation

/-! ### 4. Graham's Conjecture -/

namespace ZMod

/-- Graham's conjecture at modulus `p`: every subset `A ⊆ ZMod p` not containing `0` admits
an ordering whose partial sums are pairwise distinct. -/
def GrahamConjectureAt (p : ℕ) : Prop :=
  ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → A.HasDistinctPartialSumOrdering

/-- Definitional unfolding of `ZMod.GrahamConjectureAt`. -/
theorem grahamConjectureAt_def (p : ℕ) :
    GrahamConjectureAt p ↔
      ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → A.HasDistinctPartialSumOrdering :=
  Iff.rfl

@[simp, grind =]
theorem grahamConjectureAt_iff (p : ℕ) :
    GrahamConjectureAt p ↔
      ∀ A : Finset (ZMod p), (0 : ZMod p) ∉ A → A.HasDistinctPartialSumOrdering :=
  Iff.rfl

/-- **Graham's Conjecture** (1971): for every prime `p`, every subset `A ⊆ ZMod p` not
containing `0` admits an ordering whose partial sums are pairwise distinct. -/
def GrahamConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → GrahamConjectureAt p

/-- Definitional unfolding of `ZMod.GrahamConjecture`. -/
theorem grahamConjecture_def :
    GrahamConjecture ↔ ∀ p : ℕ, Nat.Prime p → GrahamConjectureAt p :=
  Iff.rfl

@[simp, grind =]
theorem grahamConjecture_iff :
    GrahamConjecture ↔ ∀ p : ℕ, Nat.Prime p → GrahamConjectureAt p :=
  Iff.rfl

/-- `GrahamSubsetConjectureFor (ZMod p)` (requiring full classical subset sequenceability)
implies Graham's original valid-ordering conjecture `ZMod.GrahamConjectureAt p`. -/
theorem GrahamConjectureAt.of_grahamSubsetConjectureFor {p : ℕ}
    (h : GrahamSubsetConjectureFor (ZMod p)) : GrahamConjectureAt p := by
  intro A h0
  exact ((Finset.isSequenceable_iff_isAddSubsetSequenceable A).mpr
    (h A h0)).hasDistinctPartialSumOrdering

/-- `GrahamPrimeSubsetConjecture` (which asks for classical subset sequenceability of every
nonzero subset of `ZMod p`) implies `ZMod.GrahamConjecture`. -/
theorem grahamConjecture_of_grahamPrimeSubsetConjecture
    (h : GrahamPrimeSubsetConjecture) : GrahamConjecture := by
  intro p hp
  have _ : Fact p.Prime := ⟨hp⟩
  exact GrahamConjectureAt.of_grahamSubsetConjectureFor (h p)

/-- Every subset `A ⊆ ZMod 2` avoiding `0` is classically partial-sum sequenceable. -/
theorem isSequenceable_of_not_mem_zero_two (A : Finset (ZMod 2)) (h0 : (0 : ZMod 2) ∉ A) :
    A.IsSequenceable := by
  have hsub : A ⊆ ({1} : Finset (ZMod 2)) := fun x hx ↦ by
    fin_cases x
    · exact absurd hx h0
    · exact Finset.mem_singleton_self (1 : ZMod 2)
  exact Finset.isSequenceable_of_card_le_one ((Finset.card_le_card hsub).trans (by simp))

/-- Graham's conjecture holds at `p = 2`: any subset of `ZMod 2` avoiding `0` has cardinality at
most `1`. -/
theorem grahamConjectureAt_two : GrahamConjectureAt 2 :=
  fun A h0 ↦ (isSequenceable_of_not_mem_zero_two A h0).hasDistinctPartialSumOrdering

/-- At `p = 2`, every subset `A ⊆ ZMod 2` avoiding `0` is both sequenceable and admits a
distinct-partial-sum ordering. -/
theorem isSequenceable_and_hasDistinctPartialSumOrdering_two (A : Finset (ZMod 2))
    (h0 : (0 : ZMod 2) ∉ A) :
    A.IsSequenceable ∧ A.HasDistinctPartialSumOrdering :=
  ⟨isSequenceable_of_not_mem_zero_two A h0, grahamConjectureAt_two A h0⟩

end ZMod

/-! ### 5. Dissociated 4-Splitting Anti-Concentration Lemma -/

namespace Finset

section SplittingLemma

/-- The finset of balanced 4-partitions of `D : Finset G`, consisting of all maps `f : D → Fin 4`
whose four fibers each have cardinality `#D / 4` (expressed as `card * 4 = #D`). -/
@[expose] def balancedQuadPartitions {G : Type*} [DecidableEq G] (D : Finset G) :
    Finset (D → Fin 4) :=
  Finset.univ.filter (fun f : D → Fin 4 ↦
    ∀ i : Fin 4, (Finset.univ.filter (fun d : D ↦ f d = i)).card * 4 = #D)

/-- Definitional unfolding of `Finset.balancedQuadPartitions`. -/
theorem balancedQuadPartitions_def {G : Type*} [DecidableEq G] (D : Finset G) :
    D.balancedQuadPartitions =
      Finset.univ.filter (fun f : D → Fin 4 ↦
        ∀ i : Fin 4, (Finset.univ.filter (fun d : D ↦ f d = i)).card * 4 = #D) :=
  rfl

@[simp, grind =]
theorem mem_balancedQuadPartitions_iff {G : Type*} [DecidableEq G] (D : Finset G)
    (f : D → Fin 4) :
    f ∈ D.balancedQuadPartitions ↔
      ∀ i : Fin 4, (Finset.univ.filter (fun d : D ↦ f d = i)).card * 4 = #D := by
  rw [balancedQuadPartitions]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Whenever `4 ∣ #D`, the set `D.balancedQuadPartitions` of balanced 4-partitions is nonempty. -/
theorem balancedQuadPartitions_nonempty {G : Type*} [DecidableEq G] {D : Finset G}
    (hD : 4 ∣ #D) : D.balancedQuadPartitions.Nonempty := by
  obtain ⟨k, hk⟩ := hD
  let φ : D ≃ Fin 4 × Fin k := D.equivFin.trans ((finCongr hk).trans finProdFinEquiv.symm)
  refine ⟨fun d ↦ (φ d).1, (mem_balancedQuadPartitions_iff D _).mpr fun i ↦ ?_⟩
  have hcard : (Finset.univ.filter fun d : D ↦ (φ d).1 = i).card = k := by
    conv_rhs => rw [← Fintype.card_fin k]
    refine Finset.card_bij (fun d _ ↦ (φ d).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro d₁ hd₁ d₂ hd₂ h2
      have h1 : (φ d₁).1 = (φ d₂).1 :=
        (Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm
      exact φ.injective (Prod.ext h1 h2)
    · intro j _
      exact ⟨φ.symm (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  rw [hcard, mul_comm, ← hk]

private def quadPreimage {G : Type*} [DecidableEq G] (D : Finset G) (I : Finset (Fin 4))
    (f : D → Fin 4) : Finset G :=
  (D.attach.filter fun d ↦ f d ∈ I).image Subtype.val

private lemma mem_quadPreimage_iff {G : Type*} [DecidableEq G] (D : Finset G)
    (I : Finset (Fin 4)) (f : D → Fin 4) (y : G) :
    y ∈ quadPreimage D I f ↔ ∃ d : D, f d ∈ I ∧ d.val = y := by
  simp [quadPreimage]

private lemma quadPreimage_subset {G : Type*} [DecidableEq G] (D : Finset G)
    (I : Finset (Fin 4)) (f : D → Fin 4) :
    quadPreimage D I f ⊆ D := by
  intro y hy
  rcases (mem_quadPreimage_iff D I f y).mp hy with ⟨d, _, rfl⟩
  exact d.property

private lemma sum_quadPreimage_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (I : Finset (Fin 4)) (f : D → Fin 4) :
    ∑ y ∈ quadPreimage D I f, y =
      ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val := by
  rw [quadPreimage, Finset.sum_image (fun d₁ _ d₂ _ h ↦ Subtype.ext h)]
  have hfib : (∑ i ∈ I, ∑ d ∈ (D.attach.filter fun d ↦ f d ∈ I).filter (fun d ↦ f d = i), d.val) =
      ∑ d ∈ D.attach.filter fun d ↦ f d ∈ I, d.val :=
    Finset.sum_fiberwise_of_maps_to (fun d hd ↦ (Finset.mem_filter.mp hd).2) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_attach, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi, h⟩⟩

private lemma card_quadPreimage_eq {G : Type*} [DecidableEq G] {D : Finset G}
    (hD4 : 4 ∣ #D) (I : Finset (Fin 4)) {f : D → Fin 4} (hf : f ∈ D.balancedQuadPartitions) :
    #(quadPreimage D I f) = #D * #I / 4 := by
  obtain ⟨k, hk⟩ := hD4
  rw [quadPreimage, Finset.card_image_of_injective _ Subtype.coe_injective,
    Finset.card_eq_sum_card_fiberwise (s := D.attach.filter fun d ↦ f d ∈ I) (t := I)
      (f := f) (fun d hd ↦ (Finset.mem_filter.mp hd).2)]
  have hterm : ∀ i ∈ I, ((D.attach.filter fun d ↦ f d ∈ I).filter (fun d ↦ f d = i)).card = k := by
    intro i _
    have hbal : (Finset.univ.filter fun d : D ↦ f d = i).card * 4 = #D :=
      (mem_balancedQuadPartitions_iff D f).mp hf i
    have heq : ((D.attach.filter fun d ↦ f d ∈ I).filter (fun d ↦ f d = i)).card =
        (Finset.univ.filter fun d : D ↦ f d = i).card :=
      Finset.card_bij (fun d _ ↦ d) (fun d hd ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
        (fun _ _ _ _ h ↦ h) (fun d hd ↦
          ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            (Finset.mem_filter.mp hd).2 ▸ ‹i ∈ I›⟩, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hk]
  have hdiv : 4 * k * #I / 4 = #I * k := by
    rw [show 4 * k * #I = 4 * (#I * k) by ring, Nat.mul_div_right _ (by decide)]
  exact hdiv.symm

private lemma card_filter_quadPreimage_eq {G : Type*} [DecidableEq G] (D : Finset G)
    (I : Finset (Fin 4)) {r : ℕ} {S₁ S₂ : Finset G}
    (hS₁ : S₁ ∈ D.powersetCard r) (hS₂ : S₂ ∈ D.powersetCard r) :
    (D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S₁).card =
      (D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S₂).card := by
  obtain ⟨hS₁D, hc₁⟩ := Finset.mem_powersetCard.mp hS₁
  obtain ⟨hS₂D, hc₂⟩ := Finset.mem_powersetCard.mp hS₂
  let T₁ : Finset D := Finset.univ.filter fun d : D ↦ d.val ∈ S₁
  let T₂ : Finset D := Finset.univ.filter fun d : D ↦ d.val ∈ S₂
  have hT₁_card : #T₁ = r := by
    have himg : T₁.image Subtype.val = S₁ := by
      ext x
      simp only [T₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨d, hd, hdx⟩ ↦ hdx ▸ hd, fun hx ↦ ⟨⟨x, hS₁D hx⟩, hx, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.coe_injective] at hc₁
    exact hc₁
  have hT₂_card : #T₂ = r := by
    have himg : T₂.image Subtype.val = S₂ := by
      ext x
      simp only [T₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨d, hd, hdx⟩ ↦ hdx ▸ hd, fun hx ↦ ⟨⟨x, hS₂D hx⟩, hx, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.coe_injective] at hc₂
    exact hc₂
  let C₁ : Finset D := Finset.univ.filter fun d : D ↦ d.val ∉ S₁
  let C₂ : Finset D := Finset.univ.filter fun d : D ↦ d.val ∉ S₂
  have hC₁_card : #C₁ = #D - r := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
      (p := fun d : D ↦ d.val ∈ S₁)
    simp only [Finset.card_univ, Fintype.card_coe] at hadd
    change #T₁ + #C₁ = #D at hadd
    omega
  have hC₂_card : #C₂ = #D - r := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
      (p := fun d : D ↦ d.val ∈ S₂)
    simp only [Finset.card_univ, Fintype.card_coe] at hadd
    change #T₂ + #C₂ = #D at hadd
    omega
  let eT : {d : D // d.val ∈ S₁} ≃ {d : D // d.val ∈ S₂} :=
    (Equiv.subtypeEquivRight (fun d ↦ by simp [T₁])).symm.trans
      (T₁.equivFin.trans ((finCongr (hT₁_card.trans hT₂_card.symm)).trans
        (T₂.equivFin.symm.trans (Equiv.subtypeEquivRight (fun d ↦ by simp [T₂])))))
  let eC : {d : D // d.val ∉ S₁} ≃ {d : D // d.val ∉ S₂} :=
    (Equiv.subtypeEquivRight (fun d ↦ by simp [C₁])).symm.trans
      (C₁.equivFin.trans ((finCongr (hC₁_card.trans hC₂_card.symm)).trans
        (C₂.equivFin.symm.trans (Equiv.subtypeEquivRight (fun d ↦ by simp [C₂])))))
  let σ : Equiv.Perm D :=
    (Equiv.sumCompl (fun d : D ↦ d.val ∈ S₁)).symm.trans
      ((Equiv.sumCongr eT eC).trans (Equiv.sumCompl (fun d : D ↦ d.val ∈ S₂)))
  have hσ_mem : ∀ d : D, (σ d).val ∈ S₂ ↔ d.val ∈ S₁ := by
    intro d
    by_cases hd : d.val ∈ S₁
    · have h1 : (Equiv.sumCompl (fun d : D ↦ d.val ∈ S₁)).symm d = Sum.inl ⟨d, hd⟩ :=
        @Equiv.sumCompl_symm_apply_of_pos D (fun d : D ↦ d.val ∈ S₁) _ d hd
      have hσd : σ d = (eT ⟨d, hd⟩).val := by
        dsimp [σ]
        rw [h1]
        rfl
      rw [hσd]
      exact ⟨fun _ ↦ hd, fun _ ↦ (eT ⟨d, hd⟩).property⟩
    · have h1 : (Equiv.sumCompl (fun d : D ↦ d.val ∈ S₁)).symm d = Sum.inr ⟨d, hd⟩ :=
        @Equiv.sumCompl_symm_apply_of_neg D (fun d : D ↦ d.val ∈ S₁) _ d hd
      have hσd : σ d = (eC ⟨d, hd⟩).val := by
        dsimp [σ]
        rw [h1]
        rfl
      rw [hσd]
      exact ⟨fun h ↦ absurd h (eC ⟨d, hd⟩).property, fun h ↦ absurd h hd⟩
  have hbal_comp : ∀ (τ : Equiv.Perm D) (f : D → Fin 4),
      f ∘ τ ∈ D.balancedQuadPartitions ↔ f ∈ D.balancedQuadPartitions := by
    intro τ f
    simp only [mem_balancedQuadPartitions_iff]
    refine forall_congr' fun i ↦ ?_
    have hcard : (Finset.univ.filter fun d : D ↦ (f ∘ τ) d = i).card =
        (Finset.univ.filter fun d : D ↦ f d = i).card :=
      Finset.card_bij (fun d _ ↦ τ d)
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
        (fun _ _ _ _ h ↦ τ.injective h)
        (fun d hd ↦ ⟨τ.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hd).2⟩, by simp⟩)
    rw [hcard]
  have hpre_comp : ∀ f : D → Fin 4, quadPreimage D I f = S₁ →
      quadPreimage D I (f ∘ σ.symm) = S₂ := by
    intro f hf
    ext y
    rw [mem_quadPreimage_iff]
    constructor
    · rintro ⟨d, hdI, rfl⟩
      have hmem1 : (σ.symm d).val ∈ S₁ :=
        hf ▸ (mem_quadPreimage_iff D I f _).mpr ⟨σ.symm d, hdI, rfl⟩
      simpa using (hσ_mem (σ.symm d)).mpr hmem1
    · intro hy
      have hmem1 : (σ.symm ⟨y, hS₂D hy⟩).val ∈ S₁ := by
        rw [← hσ_mem]
        simpa using hy
      obtain ⟨d', hd'I, hd'eq⟩ := (mem_quadPreimage_iff D I f _).mp (hf ▸ hmem1)
      have hd'eq' : d' = σ.symm ⟨y, hS₂D hy⟩ := Subtype.ext hd'eq
      refine ⟨⟨y, hS₂D hy⟩, ?_, rfl⟩
      simpa [← hd'eq'] using hd'I
  refine Finset.card_bij (fun f _ ↦ f ∘ σ.symm) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ funext fun d ↦ by simpa using congrFun h (σ d)) (fun g hg ↦ ?_)
  · rcases Finset.mem_filter.mp hf with ⟨hf_bal, hf_pre⟩
    exact Finset.mem_filter.mpr ⟨(hbal_comp σ.symm f).mpr hf_bal, hpre_comp f hf_pre⟩
  · rcases Finset.mem_filter.mp hg with ⟨hg_bal, hg_pre⟩
    refine ⟨g ∘ σ, Finset.mem_filter.mpr ⟨(hbal_comp σ g).mpr hg_bal, ?_⟩,
      funext fun d ↦ by simp⟩
    ext y
    rw [mem_quadPreimage_iff]
    constructor
    · rintro ⟨d, hdI, rfl⟩
      have hmem2 : (σ d).val ∈ S₂ :=
        hg_pre ▸ (mem_quadPreimage_iff D I g _).mpr ⟨σ d, hdI, rfl⟩
      exact (hσ_mem d).mp hmem2
    · intro hy
      have hmem2 : (σ ⟨y, hS₁D hy⟩).val ∈ S₂ := (hσ_mem ⟨y, hS₁D hy⟩).mpr hy
      obtain ⟨d', hd'I, hd'eq⟩ := (mem_quadPreimage_iff D I g _).mp (hg_pre ▸ hmem2)
      have hd'eq' : d' = σ ⟨y, hS₁D hy⟩ := Subtype.ext hd'eq
      refine ⟨⟨y, hS₁D hy⟩, ?_, rfl⟩
      simpa [← hd'eq'] using hd'I

/-- **Dissociated 4-Splitting Anti-Concentration Lemma**: for an additively dissociated set
`D : Finset G` with `4 ∣ #D`, any subset `I ⊆ Fin 4`, and any target `x : G`, the fraction of
balanced 4-partitions `f : D → Fin 4` whose `I`-parts sum to `x` is at most
`(Nat.choose #D (#D * #I / 4))⁻¹`. -/
theorem addDissociated_splitting_prob_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D)
    (I : Finset (Fin 4)) (x : G) :
    ((D.balancedQuadPartitions.filter fun f ↦
        ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x).card : ℝ) /
      (D.balancedQuadPartitions.card : ℝ) ≤ (Nat.choose #D (#D * #I / 4) : ℝ)⁻¹ := by
  let r : ℕ := #D * #I / 4
  let P : Finset (Finset G) := D.powersetCard r
  let E : Finset (D → Fin 4) := D.balancedQuadPartitions.filter fun f ↦
    ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x
  have hE_eq : E = D.balancedQuadPartitions.filter fun f ↦ ∑ y ∈ quadPreimage D I f, y = x := by
    ext f
    simp only [E, Finset.mem_filter, sum_quadPreimage_eq]
  by_cases hex : ∃ S₁ ∈ P, ∑ y ∈ S₁, y = x
  · obtain ⟨S₁, hS₁, hS₁_sum⟩ := hex
    have huniq : ∀ S ∈ P, ∑ y ∈ S, y = x → S = S₁ := fun S hS hS_sum ↦
      hD (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS).1)
        (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hS₁).1)
        (hS_sum.trans hS₁_sum.symm)
    have hE_sub : E ⊆ D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S₁ := by
      rw [hE_eq]
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hf_bal, hf_sum⟩
      have hf_mem : quadPreimage D I f ∈ P :=
        Finset.mem_powersetCard.mpr ⟨quadPreimage_subset D I f, card_quadPreimage_eq hD4 I hf_bal⟩
      exact Finset.mem_filter.mpr ⟨hf_bal, huniq _ hf_mem hf_sum⟩
    let c : ℕ := (D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S₁).card
    have hE_le : E.card ≤ c := Finset.card_le_card hE_sub
    have hpart : D.balancedQuadPartitions.card =
        ∑ S ∈ P, (D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S).card :=
      Finset.card_eq_sum_card_fiberwise fun f hf ↦
        Finset.mem_powersetCard.mpr ⟨quadPreimage_subset D I f, card_quadPreimage_eq hD4 I hf⟩
    have hsum_const : (∑ S ∈ P,
        (D.balancedQuadPartitions.filter fun f ↦ quadPreimage D I f = S).card) =
        #P * c :=
      Finset.sum_const_nat fun S hS ↦ card_filter_quadPreimage_eq D I hS hS₁
    have hcard_total : D.balancedQuadPartitions.card = Nat.choose #D r * c := by
      rw [hpart, hsum_const, Finset.card_powersetCard]
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · have hE0 : E.card = 0 := Nat.eq_zero_of_le_zero (hc0 ▸ hE_le)
      simp only [E] at hE0
      rw [hE0, Nat.cast_zero, zero_div]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcpos
      have hcard_pos : (0 : ℝ) < (D.balancedQuadPartitions.card : ℝ) := by
        rw [hcard_total, Nat.cast_mul]
        have hch_pos : 0 < Nat.choose #D r :=
          Nat.choose_pos ((Finset.mem_powersetCard.mp hS₁).2 ▸
            Finset.card_le_card (Finset.mem_powersetCard.mp hS₁).1)
        exact mul_pos (Nat.cast_pos.mpr hch_pos) hcR
      calc
        ((E.card : ℝ) / (D.balancedQuadPartitions.card : ℝ))
          ≤ (c : ℝ) / (D.balancedQuadPartitions.card : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hE_le) hcard_pos.le
        _ = (c : ℝ) / ((Nat.choose #D r : ℝ) * (c : ℝ)) := by
            rw [hcard_total, Nat.cast_mul]
        _ = (Nat.choose #D r : ℝ)⁻¹ := by
            rw [div_mul_cancel_right₀ hcR.ne']
  · push Not at hex
    have hE_empty : E = ∅ := by
      rw [hE_eq, Finset.filter_eq_empty_iff]
      intro f hf_bal hf_sum
      have hf_mem : quadPreimage D I f ∈ P :=
        Finset.mem_powersetCard.mpr ⟨quadPreimage_subset D I f, card_quadPreimage_eq hD4 I hf_bal⟩
      exact hex (quadPreimage D I f) hf_mem hf_sum
    have hE0 : E.card = 0 := by rw [hE_empty, Finset.card_empty]
    simp only [E] at hE0
    rw [hE0, Nat.cast_zero, zero_div]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Quarter-size specialization of `Finset.addDissociated_splitting_prob_le`: when `I ⊆ Fin 4`
is nonempty and proper (`I ≠ Finset.univ`), the splitting probability is at most
`(Nat.choose #D (#D / 4))⁻¹`. -/
theorem addDissociated_splitting_prob_le_quarter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D)
    {I : Finset (Fin 4)} (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ) (x : G) :
    ((D.balancedQuadPartitions.filter fun f ↦
        ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x).card : ℝ) /
      (D.balancedQuadPartitions.card : ℝ) ≤ (Nat.choose #D (#D / 4) : ℝ)⁻¹ := by
  refine (addDissociated_splitting_prob_le hD hD4 I x).trans ?_
  obtain ⟨k, hk⟩ := hD4
  have hI_pos : 1 ≤ #I := hI_ne.card_pos
  have hI_lt : #I < 4 := by
    have hss : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hI_univ
    simpa using Finset.card_lt_card hss
  have hdiv_quarter : #D / 4 = k := by
    rw [hk, Nat.mul_div_right _ (by decide)]
  have hch_pos : 0 < Nat.choose #D (#D / 4) := by
    rw [hdiv_quarter, hk]
    exact Nat.choose_pos (by omega)
  have hch_le : Nat.choose #D (#D / 4) ≤ Nat.choose #D (#D * #I / 4) := by
    rw [hdiv_quarter, hk]
    rcases (by omega : #I = 1 ∨ #I = 2 ∨ #I = 3) with h1 | h2 | h3
    · rw [h1, mul_one, Nat.mul_div_right _ (by decide)]
    · rw [h2, show 4 * k * 2 = 4 * (2 * k) by ring, Nat.mul_div_right _ (by decide)]
      simpa [show (4 * k) / 2 = 2 * k by omega] using Nat.choose_le_middle k (4 * k)
    · rw [h3, show 4 * k * 3 = 4 * (3 * k) by ring, Nat.mul_div_right _ (by decide),
        show 3 * k = 4 * k - k by omega, Nat.choose_symm (by omega)]
  exact inv_anti₀ (Nat.cast_pos.mpr hch_pos) (Nat.cast_le.mpr hch_le)

/-- Real-valued `ProbabilityTheory.uniformOn` formulation of the dissociated 4-splitting
anti-concentration bound. -/
theorem uniformOn_addDissociated_splitting_toReal_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} [MeasurableSpace (D → Fin 4)] [MeasurableSingletonClass (D → Fin 4)]
    (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D) (I : Finset (Fin 4)) (x : G) :
    (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 |
          ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x}).toReal ≤
      (Nat.choose #D (#D * #I / 4) : ℝ)⁻¹ := by
  let E : Finset (D → Fin 4) := D.balancedQuadPartitions.filter fun f ↦
    ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x
  have hset : (D.balancedQuadPartitions : Set (D → Fin 4)) ∩
      {f : D → Fin 4 | ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x} =
      (E : Set (D → Fin 4)) := by
    ext f
    simp [E]
  rw [TauCeti.Probability.uniformOn_toReal, hset,
    Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact addDissociated_splitting_prob_le hD hD4 I x

/-- Measure-theoretic `ProbabilityTheory.uniformOn` formulation of the dissociated 4-splitting
anti-concentration bound. -/
theorem uniformOn_addDissociated_splitting_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} [MeasurableSpace (D → Fin 4)] [MeasurableSingletonClass (D → Fin 4)]
    (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D) (I : Finset (Fin 4)) (x : G) :
    ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 | ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x} ≤
      (Nat.choose #D (#D * #I / 4) : ENNReal)⁻¹ := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      D.balancedQuadPartitions.finite_toSet (balancedQuadPartitions_nonempty hD4)
  have hreal := uniformOn_addDissociated_splitting_toReal_le hD hD4 I x
  have hle : ENNReal.ofReal
      (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 |
          ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x}).toReal ≤
      ENNReal.ofReal ((Nat.choose #D (#D * #I / 4) : ℝ)⁻¹) :=
    ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)] at hle
  obtain ⟨k, hk⟩ := hD4
  have hI_le : #I ≤ 4 := by simpa using Finset.card_le_univ I
  have hch_pos : 0 < Nat.choose #D (#D * #I / 4) := by
    rw [hk, show 4 * k * #I = 4 * (k * #I) by ring, Nat.mul_div_right _ (by decide)]
    exact Nat.choose_pos (by nlinarith)
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hch_pos), ENNReal.ofReal_natCast] at hle
  exact hle

/-- Real-valued `ProbabilityTheory.uniformOn` quarter-size specialization of the dissociated
4-splitting anti-concentration bound. -/
theorem uniformOn_addDissociated_splitting_toReal_le_quarter {G : Type*} [AddCommGroup G]
    [DecidableEq G] {D : Finset G} [MeasurableSpace (D → Fin 4)]
    [MeasurableSingletonClass (D → Fin 4)]
    (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D)
    {I : Finset (Fin 4)} (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ) (x : G) :
    (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 |
          ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x}).toReal ≤
      (Nat.choose #D (#D / 4) : ℝ)⁻¹ := by
  let E : Finset (D → Fin 4) := D.balancedQuadPartitions.filter fun f ↦
    ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x
  have hset : (D.balancedQuadPartitions : Set (D → Fin 4)) ∩
      {f : D → Fin 4 | ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x} =
      (E : Set (D → Fin 4)) := by
    ext f
    simp [E]
  rw [TauCeti.Probability.uniformOn_toReal, hset,
    Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact addDissociated_splitting_prob_le_quarter hD hD4 hI_ne hI_univ x

/-- Measure-theoretic `ProbabilityTheory.uniformOn` quarter-size specialization of the
dissociated 4-splitting anti-concentration bound. -/
theorem uniformOn_addDissociated_splitting_le_quarter {G : Type*} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} [MeasurableSpace (D → Fin 4)] [MeasurableSingletonClass (D → Fin 4)]
    (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D)
    {I : Finset (Fin 4)} (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ) (x : G) :
    ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 | ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x} ≤
      (Nat.choose #D (#D / 4) : ENNReal)⁻¹ := by
  have : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn
      D.balancedQuadPartitions.finite_toSet (balancedQuadPartitions_nonempty hD4)
  have hreal := uniformOn_addDissociated_splitting_toReal_le_quarter hD hD4 hI_ne hI_univ x
  have hle : ENNReal.ofReal
      (ProbabilityTheory.uniformOn (D.balancedQuadPartitions : Set (D → Fin 4))
        {f : D → Fin 4 |
          ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.val = x}).toReal ≤
      ENNReal.ofReal ((Nat.choose #D (#D / 4) : ℝ)⁻¹) :=
    ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)] at hle
  obtain ⟨k, hk⟩ := hD4
  have hch_pos : 0 < Nat.choose #D (#D / 4) := by
    rw [hk, Nat.mul_div_right _ (by decide)]
    exact Nat.choose_pos (by omega)
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hch_pos), ENNReal.ofReal_natCast] at hle
  exact hle

end SplittingLemma

end Finset

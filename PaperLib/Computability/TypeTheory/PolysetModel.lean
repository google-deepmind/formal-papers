/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Bounded

import Mathlib.Logic.Function.Iterate

/-!
# Polyset Structures, Predicative Models, and Semantic Induction

This module develops Geuvers' polyset structures and predicative structures over arbitrary
applicative structures (`Mul A`) and total combinatory algebras (`CombinatoryAlgebra A`),
canonical polyset examples (full, simple, proof-irrelevance, constant-generated, and power
polyset structures), semantic Leibniz equality, and semantic natural-number induction. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CombinatoryAlgebra.depProd`, `CombinatoryAlgebra.arrowSet`: semantic dependent product
  $\prod_{t \in X} F(t)$ and non-dependent function space $X \to Y$ over any magma $(A, \cdot)$.
* `CombinatoryAlgebra.PolysetStructure`: polyset structures $\mathcal{P} \subseteq \wp(A)$ closed
  under $A$, $\emptyset$, arbitrary intersections, and dependent products, equipped with `SetLike`
  and `PartialOrder` instances.
* `CombinatoryAlgebra.PolysetStructure.full`, `CombinatoryAlgebra.PolysetStructure.simple`,
  `CombinatoryAlgebra.PolysetStructure.proofIrrelevance`,
  `CombinatoryAlgebra.PolysetStructure.generated`, `CombinatoryAlgebra.PolysetStructure.power`:
  canonical polyset structures.
* `CombinatoryAlgebra.KindVal`, `CombinatoryAlgebra.ConstructorVal`,
  `CombinatoryAlgebra.KindVal.WellFormed`, `CombinatoryAlgebra.ConstructorVal.Mem`,
  `CombinatoryAlgebra.ConstructorVal.app`, `CombinatoryAlgebra.ConstructorVal.toSet`,
  `CombinatoryAlgebra.KindVal.emptyConst`, `CombinatoryAlgebra.KindVal.univConst`: semantic
  predicative structure of kind values and constructor values over a polyset structure.
* `CombinatoryAlgebra.leibnizSet`, `CombinatoryAlgebra.semIndNat`: semantic Leibniz equality and
  semantic natural-number induction over a polyset structure.

## Main results

* `CombinatoryAlgebra.PolysetStructure.univ_mem`, `CombinatoryAlgebra.PolysetStructure.empty_mem`,
  `CombinatoryAlgebra.PolysetStructure.sInter_mem`,
  `CombinatoryAlgebra.PolysetStructure.iInter_mem`,
  `CombinatoryAlgebra.PolysetStructure.biInter_mem`,
  `CombinatoryAlgebra.PolysetStructure.inter_mem`,
  `CombinatoryAlgebra.PolysetStructure.depProd_mem`,
  `CombinatoryAlgebra.PolysetStructure.arrowSet_mem`: closure operations on polyset structures.
* `CombinatoryAlgebra.PolysetStructure.simple_ne_full`,
  `CombinatoryAlgebra.PolysetStructure.generated_ne_simple`,
  `CombinatoryAlgebra.PolysetStructure.generated_ne_full`,
  `CombinatoryAlgebra.PolysetStructure.power_ne_simple`,
  `CombinatoryAlgebra.PolysetStructure.power_ne_full`,
  `CombinatoryAlgebra.PolysetStructure.exists_power_ne_simple_and_full`: membership
  characterizations and distinctness benchmarks for canonical polyset structures.
* `CombinatoryAlgebra.KindVal.emptyConst_mem`, `CombinatoryAlgebra.KindVal.univConst_mem`,
  `CombinatoryAlgebra.KindVal.exists_mem_of_wellFormed`: every well-formed semantic kind is
  inhabited.
* `CombinatoryAlgebra.leibnizSet_mem`, `CombinatoryAlgebra.leibnizSet_nonempty_iff`: membership
  and characterization of semantic Leibniz equality as equality in a combinatory algebra.
* `CombinatoryAlgebra.semIndNat_mem`, `CombinatoryAlgebra.eq_range_iterate_of_semIndNat_nonempty`,
  `CombinatoryAlgebra.semIndNat_eq_empty_of_mem_generated_not_range`,
  `CombinatoryAlgebra.semIndNat_singleton_nonempty`,
  `CombinatoryAlgebra.exists_generated_semIndNat_eq_empty`: semantic natural-number induction,
  orbit characterization when inhabited, and constant-generated countermodels.

## References

* H. Geuvers, *A short and flexible proof of strong normalization for the calculus of
  constructions*, Types for Proofs and Programs (TYPES '94), Lecture Notes in Computer Science,
  Springer, Berlin, 1995, `doi:10.1007/3-540-60579-7_2`.
* H. Geuvers, *Induction is not derivable in second order dependent type theory*, Typed Lambda
  Calculi and Applications (TLCA 2001), Lecture Notes in Computer Science, 2001,
  Zbl 0981.03023.
* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics 103, North-Holland, Amsterdam, 1984, ISBN 0-444-87508-5.
* M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry-Howard Isomorphism*, Elsevier,
  Amsterdam, 2006, ISBN 978-0-444-52077-7.
* R. Nederpelt and H. Geuvers, *Type Theory and Formal Proof: An Introduction*, Cambridge
  University Press, Cambridge, 2014, `doi:10.1017/cbo9781139567725`.
* Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*,
  arXiv:2603.04014 (2026) (source licensed under CC BY 4.0).

## Tags

polyset model, combinatory algebra, predicative structure, Leibniz equality, semantic induction
-/

public section

universe u

namespace CombinatoryAlgebra

section DependentProducts

variable {A : Type*} [Mul A]

/-- The semantic dependent product
$\prod_{t \in X} F(t) = \{a \in A \mid \forall t \in X,\, a \cdot t \in F(t)\}$
over a subset $X \subseteq A$ and family $F : A \to \mathcal{P}(A)$ in a magma $(A, \cdot)$. -/
@[expose]
def depProd (X : Set A) (F : A → Set A) : Set A :=
  {a : A | ∀ t ∈ X, a * t ∈ F t}

/-- Definitional expansion of `depProd`. -/
lemma depProd_def (X : Set A) (F : A → Set A) :
    depProd X F = {a : A | ∀ t ∈ X, a * t ∈ F t} := rfl

/-- The semantic non-dependent function set
$X \to Y = \{a \in A \mid \forall t \in X,\, a \cdot t \in Y\}$
defined as `depProd X (fun _ ↦ Y)`. -/
@[expose]
def arrowSet (X Y : Set A) : Set A :=
  depProd X (fun _ ↦ Y)

/-- Definitional expansion of `arrowSet`. -/
lemma arrowSet_def (X Y : Set A) :
    arrowSet X Y = depProd X (fun _ ↦ Y) := rfl

/-- Membership characterization for the semantic dependent product `depProd`. -/
@[simp, grind =]
lemma mem_depProd_iff {X : Set A} {F : A → Set A} {a : A} :
    a ∈ depProd X F ↔ ∀ t ∈ X, a * t ∈ F t := Iff.rfl

/-- Membership characterization for the semantic function set `arrowSet`. -/
@[simp, grind =]
lemma mem_arrowSet_iff {X Y : Set A} {a : A} :
    a ∈ arrowSet X Y ↔ ∀ t ∈ X, a * t ∈ Y := Iff.rfl

/-- Congruence of `depProd` when two families agree pointwise on the domain $X$. -/
lemma depProd_congr {X : Set A} {F G : A → Set A} (h : ∀ t ∈ X, F t = G t) :
    depProd X F = depProd X G := by
  ext a
  simp only [mem_depProd_iff]
  exact forall₂_congr fun t ht ↦ by rw [h t ht]

/-- Dependent product over the empty domain is the whole carrier `Set.univ`. -/
@[simp, grind =]
lemma depProd_empty (F : A → Set A) : depProd (∅ : Set A) F = Set.univ := by
  ext a
  simp

/-- Function set out of the empty domain is the whole carrier `Set.univ`. -/
@[simp, grind =]
lemma arrowSet_empty_left (Y : Set A) : arrowSet (∅ : Set A) Y = Set.univ :=
  depProd_empty _

/-- Dependent product into the constant `Set.univ` family is `Set.univ`. -/
@[simp, grind =]
lemma depProd_univ_right (X : Set A) : depProd X (fun _ ↦ Set.univ) = Set.univ := by
  ext a
  simp

/-- Function set into `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma arrowSet_univ_right (X : Set A) : arrowSet X Set.univ = Set.univ :=
  depProd_univ_right X

/-- A dependent product equals `Set.univ` whenever `F t = Set.univ` for every `t ∈ X`. -/
lemma depProd_eq_univ_of_forall {X : Set A} {F : A → Set A} (h : ∀ t ∈ X, F t = Set.univ) :
    depProd X F = Set.univ := by
  rw [depProd_congr h, depProd_univ_right]

end DependentProducts

section PolysetStructureDefs

/-- A polyset structure over a magma $(A, \cdot)$ is a collection $\mathcal{P} \subseteq \wp(A)$
containing $A$ and $\emptyset$ and closed under arbitrary intersections and semantic dependent
products. -/
@[ext]
structure PolysetStructure (A : Type*) [Mul A] where
  /-- The underlying collection of subsets of $A$. -/
  carrier : Set (Set A)
  /-- The full carrier $A$ belongs to the polyset structure. -/
  univ_mem' : Set.univ ∈ carrier
  /-- The empty subset $\emptyset$ belongs to the polyset structure. -/
  empty_mem' : ∅ ∈ carrier
  /-- Closure under arbitrary intersections of subcollections. -/
  sInter_mem' : ∀ S : Set (Set A), S ⊆ carrier → ⋂₀ S ∈ carrier
  /-- Closure under semantic dependent products over polyset domains. -/
  depProd_mem' :
    ∀ X ∈ carrier, ∀ F : A → Set A, (∀ t ∈ X, F t ∈ carrier) → depProd X F ∈ carrier

namespace PolysetStructure

section BasicAPI

variable {A : Type*} [Mul A]

/-- `SetLike` instance viewing a `PolysetStructure A` as a collection of subsets of $A$. -/
instance instSetLike : SetLike (PolysetStructure A) (Set A) where
  coe P := P.carrier
  coe_injective _ _ h := PolysetStructure.ext h

/-- Partial order on `PolysetStructure A` induced by inclusion of polyset collections. -/
instance instPartialOrder : PartialOrder (PolysetStructure A) :=
  .ofSetLike (PolysetStructure A)

/-- Membership in `P.carrier` agrees with `SetLike` membership in `P`. -/
@[simp]
lemma mem_carrier {P : PolysetStructure A} {X : Set A} : X ∈ P.carrier ↔ X ∈ P := Iff.rfl

/-- Two polyset structures are equal if and only if they have the same polysets. -/
lemma ext_iff_mem {P Q : PolysetStructure A} : P = Q ↔ ∀ X : Set A, X ∈ P ↔ X ∈ Q :=
  SetLike.ext_iff

/-- The full set `Set.univ` belongs to every polyset structure `P`. -/
@[simp]
lemma univ_mem (P : PolysetStructure A) : Set.univ ∈ P :=
  P.univ_mem'

/-- The empty set `∅` belongs to every polyset structure `P`. -/
@[simp]
lemma empty_mem (P : PolysetStructure A) : (∅ : Set A) ∈ P :=
  P.empty_mem'

/-- A polyset structure `P` is closed under arbitrary set-indexed intersections `⋂₀ S`. -/
lemma sInter_mem {P : PolysetStructure A} {S : Set (Set A)} (hS : ∀ X ∈ S, X ∈ P) :
    ⋂₀ S ∈ P :=
  P.sInter_mem' S fun _ hX ↦ hS _ hX

/-- A polyset structure `P` is closed under arbitrary family intersections `⋂ i, F i`. -/
lemma iInter_mem {P : PolysetStructure A} {ι : Sort*} {F : ι → Set A} (hF : ∀ i, F i ∈ P) :
    (⋂ i, F i) ∈ P := by
  rw [← Set.sInter_range]
  exact sInter_mem fun _ ⟨i, hi⟩ ↦ hi ▸ hF i

/-- A polyset structure `P` is closed under bounded intersections `⋂ i ∈ s, F i`. -/
lemma biInter_mem {P : PolysetStructure A} {ι : Type*} {s : Set ι} {F : ι → Set A}
    (hF : ∀ i ∈ s, F i ∈ P) : (⋂ i ∈ s, F i) ∈ P :=
  iInter_mem fun i ↦ iInter_mem fun hi ↦ hF i hi

/-- A polyset structure `P` is closed under binary intersections `X ∩ Y`. -/
lemma inter_mem {P : PolysetStructure A} {X Y : Set A} (hX : X ∈ P) (hY : Y ∈ P) :
    X ∩ Y ∈ P := by
  rw [← Set.sInter_pair]
  refine sInter_mem fun Z hZ ↦ ?_
  rcases Set.mem_insert_iff.mp hZ with rfl | hZ'
  · exact hX
  · rw [Set.mem_singleton_iff.mp hZ']
    exact hY

/-- A polyset structure `P` is closed under semantic dependent products `depProd X F`. -/
lemma depProd_mem {P : PolysetStructure A} {X : Set A} {F : A → Set A} (hX : X ∈ P)
    (hF : ∀ t ∈ X, F t ∈ P) : depProd X F ∈ P :=
  P.depProd_mem' X hX F hF

/-- A polyset structure `P` is closed under semantic function sets `arrowSet X Y`. -/
lemma arrowSet_mem {P : PolysetStructure A} {X Y : Set A} (hX : X ∈ P) (hY : Y ∈ P) :
    arrowSet X Y ∈ P :=
  depProd_mem hX fun _ _ ↦ hY

end BasicAPI

section CanonicalExamples

/-- The full polyset structure $\wp(A)$ containing all subsets of $A$. -/
@[expose]
def full (A : Type*) [Mul A] : PolysetStructure A where
  carrier := Set.univ
  univ_mem' := Set.mem_univ _
  empty_mem' := Set.mem_univ _
  sInter_mem' _ _ := Set.mem_univ _
  depProd_mem' _ _ _ _ := Set.mem_univ _

/-- Every subset of `A` belongs to the full polyset structure `PolysetStructure.full`. -/
@[simp]
lemma mem_full {A : Type*} [Mul A] (X : Set A) : X ∈ full A := trivial

/-- Equivalence form of `mem_full`. -/
@[grind =]
lemma mem_full_iff {A : Type*} [Mul A] {X : Set A} : X ∈ full A ↔ True := Iff.rfl

/-- The simple polyset structure $\{\emptyset, A\}$ over any magma $A$. -/
@[expose]
def simple (A : Type*) [Mul A] : PolysetStructure A where
  carrier := {∅, Set.univ}
  univ_mem' := Or.inr rfl
  empty_mem' := Or.inl rfl
  sInter_mem' S hS := by
    by_cases hEmpty : ∅ ∈ S
    · exact Or.inl (Set.eq_empty_of_subset_empty (Set.sInter_subset_of_mem hEmpty))
    · refine Or.inr (Set.sInter_eq_univ.mpr fun X hX ↦ ?_)
      rcases hS hX with rfl | rfl
      · exact False.elim (hEmpty hX)
      · rfl
  depProd_mem' X hX F hF := by
    classical
    rcases hX with rfl | rfl
    · exact Or.inr (depProd_empty F)
    · by_cases hEx : ∃ t : A, F t = ∅
      · rcases hEx with ⟨t, ht⟩
        refine Or.inl (Set.eq_empty_of_forall_notMem fun a ha ↦ ?_)
        have hat : a * t ∈ F t := (mem_depProd_iff.mp ha) t (Set.mem_univ t)
        rw [ht] at hat
        exact hat
      · refine Or.inr (depProd_eq_univ_of_forall fun t ht ↦ ?_)
        rcases hF t ht with hFt | hFt
        · exact False.elim (hEx ⟨t, hFt⟩)
        · exact hFt

/-- Membership characterization for the simple polyset structure `PolysetStructure.simple`. -/
@[simp, grind =]
lemma mem_simple_iff {A : Type*} [Mul A] {X : Set A} :
    X ∈ simple A ↔ X = ∅ ∨ X = Set.univ := by
  change X ∈ ({∅, Set.univ} : Set (Set A)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The proof-irrelevance (PI) polyset structure, given by `simple PUnit` over the one-element
combinatory algebra `PUnit`. -/
@[expose]
def proofIrrelevance : PolysetStructure PUnit :=
  simple PUnit

/-- Definitional unfolding of `proofIrrelevance`. -/
lemma proofIrrelevance_def : proofIrrelevance = simple PUnit := rfl

/-- Membership characterization for the proof-irrelevance polyset structure `proofIrrelevance`. -/
@[simp, grind =]
lemma mem_proofIrrelevance_iff {X : Set PUnit} :
    X ∈ proofIrrelevance ↔ X = ∅ ∨ X = Set.univ :=
  mem_simple_iff

/-- The polyset structure generated by a right-absorptive set $C \subseteq A$ (satisfying
$\forall c \in C, \forall t \in A,\, c \cdot t \in C$), consisting of all subsets $X \subseteq A$
with $X = \emptyset$ or $C \subseteq X$. -/
@[expose]
def generated {A : Type*} [Mul A] (C : Set A) (hC : ∀ c ∈ C, ∀ t : A, c * t ∈ C) :
    PolysetStructure A where
  carrier := {X : Set A | X = ∅ ∨ C ⊆ X}
  univ_mem' := Or.inr (Set.subset_univ C)
  empty_mem' := Or.inl rfl
  sInter_mem' S hS := by
    by_cases hEmpty : ∅ ∈ S
    · exact Or.inl (Set.eq_empty_of_subset_empty (Set.sInter_subset_of_mem hEmpty))
    · refine Or.inr (Set.subset_sInter fun X hX ↦ ?_)
      rcases hS hX with rfl | hCX
      · exact False.elim (hEmpty hX)
      · exact hCX
  depProd_mem' X hX F hF := by
    classical
    rcases hX with rfl | _
    · exact Or.inr (by rw [depProd_empty]; exact Set.subset_univ C)
    · by_cases hEx : ∃ t ∈ X, F t = ∅
      · rcases hEx with ⟨t, ht, hFt⟩
        refine Or.inl (Set.eq_empty_of_forall_notMem fun a ha ↦ ?_)
        have hat : a * t ∈ F t := (mem_depProd_iff.mp ha) t ht
        rw [hFt] at hat
        exact hat
      · refine Or.inr fun c hc ↦ mem_depProd_iff.mpr fun t ht ↦ ?_
        rcases hF t ht with hFt | hCF
        · exact False.elim (hEx ⟨t, ht, hFt⟩)
        · exact hCF (hC c hc t)

/-- Membership characterization for `PolysetStructure.generated`. -/
@[simp, grind =]
lemma mem_generated_iff {A : Type*} [Mul A] {C : Set A}
    {hC : ∀ c ∈ C, ∀ t : A, c * t ∈ C} {X : Set A} :
    X ∈ generated C hC ↔ X = ∅ ∨ C ⊆ X := Iff.rfl

/-- The power polyset structure of a subset $C \subseteq A$ satisfying
$\forall a, b \in A,\, a \cdot b \in C \to a \in C$, consisting of all $X \subseteq A$ with
$X \subseteq C$ or $X = A$. -/
@[expose]
def power {A : Type*} [Mul A] (C : Set A) (hC : ∀ a b : A, a * b ∈ C → a ∈ C) :
    PolysetStructure A where
  carrier := {X : Set A | X ⊆ C ∨ X = Set.univ}
  univ_mem' := Or.inr rfl
  empty_mem' := Or.inl (Set.empty_subset C)
  sInter_mem' S hS := by
    by_cases hSub : ∃ X ∈ S, X ⊆ C
    · rcases hSub with ⟨X, hXS, hXC⟩
      exact Or.inl ((Set.sInter_subset_of_mem hXS).trans hXC)
    · refine Or.inr (Set.sInter_eq_univ.mpr fun X hX ↦ ?_)
      rcases hS hX with hXC | rfl
      · exact False.elim (hSub ⟨X, hX, hXC⟩)
      · rfl
  depProd_mem' X _ F hF := by
    classical
    by_cases hAll : ∀ t ∈ X, F t = Set.univ
    · exact Or.inr (depProd_eq_univ_of_forall hAll)
    · push Not at hAll
      rcases hAll with ⟨t, ht, hne⟩
      have hFtC : F t ⊆ C := (hF t ht).resolve_right hne
      refine Or.inl fun a ha ↦ hC a t (hFtC ((mem_depProd_iff.mp ha) t ht))

/-- Membership characterization for `PolysetStructure.power`. -/
@[simp, grind =]
lemma mem_power_iff {A : Type*} [Mul A] {C : Set A}
    {hC : ∀ a b : A, a * b ∈ C → a ∈ C} {X : Set A} :
    X ∈ power C hC ↔ X ⊆ C ∨ X = Set.univ := Iff.rfl

end CanonicalExamples

section DistinctnessBenchmarks

/-- Whenever the carrier `A` is nonempty, `simple A` contains two distinct polysets, namely `∅`
and `Set.univ`. -/
theorem exists_distinct_mem_simple {A : Type*} [Mul A] [Nonempty A] :
    ∃ X Y : Set A, X ∈ simple A ∧ Y ∈ simple A ∧ X ≠ Y :=
  ⟨∅, Set.univ, empty_mem (simple A), univ_mem (simple A), Set.empty_ne_univ⟩

/-- The proof-irrelevance polyset structure `proofIrrelevance` contains two distinct polysets
`∅` and `Set.univ`. -/
theorem exists_distinct_mem_proofIrrelevance :
    ∃ X Y : Set PUnit, X ∈ proofIrrelevance ∧ Y ∈ proofIrrelevance ∧ X ≠ Y :=
  exists_distinct_mem_simple (A := PUnit)

/-- Whenever `A` is nontrivial, the simple polyset structure differs from the full polyset
structure. -/
theorem simple_ne_full {A : Type*} [Mul A] [Nontrivial A] : simple A ≠ full A := by
  intro hEq
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have hmem : ({a} : Set A) ∈ simple A := hEq ▸ mem_full ({a} : Set A)
  rcases mem_simple_iff.mp hmem with hEmpty | hUniv
  · exact (Set.singleton_nonempty a).ne_empty hEmpty
  · have hb : b ∈ ({a} : Set A) := hUniv.symm ▸ Set.mem_univ b
    exact hab (Set.mem_singleton_iff.mp hb).symm

/-- Whenever `A` is nontrivial, `PolysetStructure A` is itself nontrivial. -/
instance instNontrivial {A : Type*} [Mul A] [Nontrivial A] : Nontrivial (PolysetStructure A) :=
  ⟨⟨simple A, full A, simple_ne_full⟩⟩

/-- Generating a polyset structure from `∅` recovers `full A`. -/
theorem generated_empty {A : Type*} [Mul A]
    (hC : ∀ c ∈ (∅ : Set A), ∀ t : A, c * t ∈ (∅ : Set A)) :
    generated ∅ hC = full A := by
  ext X
  simp

/-- Generating a polyset structure from `Set.univ` recovers `simple A`. -/
theorem generated_univ {A : Type*} [Mul A]
    (hC : ∀ c ∈ (Set.univ : Set A), ∀ t : A, c * t ∈ (Set.univ : Set A)) :
    generated Set.univ hC = simple A := by
  ext X
  simp [Set.univ_subset_iff]

/-- A generated polyset structure `generated C hC` differs from `simple A` whenever `C` is a
nonempty proper subset of `A`. -/
theorem generated_ne_simple {A : Type*} [Mul A] {C : Set A}
    (hC : ∀ c ∈ C, ∀ t : A, c * t ∈ C) (hne : C.Nonempty) (hnu : C ≠ Set.univ) :
    generated C hC ≠ simple A := by
  intro hEq
  have hmem : C ∈ simple A := hEq ▸ (mem_generated_iff.mpr (Or.inr Set.Subset.rfl))
  rcases mem_simple_iff.mp hmem with hEmpty | hUniv
  · exact hne.ne_empty hEmpty
  · exact hnu hUniv

/-- A generated polyset structure `generated C hC` differs from `full A` whenever `C` is a
nonempty proper subset of `A`. -/
theorem generated_ne_full {A : Type*} [Mul A] {C : Set A}
    (hC : ∀ c ∈ C, ∀ t : A, c * t ∈ C) (hne : C.Nonempty) (hnu : C ≠ Set.univ) :
    generated C hC ≠ full A := by
  intro hEq
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem C).mp hnu
  have hmem : ({a} : Set A) ∈ generated C hC := hEq.symm ▸ mem_full ({a} : Set A)
  rcases mem_generated_iff.mp hmem with hEmpty | hSub
  · exact (Set.singleton_nonempty a).ne_empty hEmpty
  · have hca : c = a := Set.mem_singleton_iff.mp (hSub hc)
    exact ha (hca ▸ hc)

/-- The power polyset structure of `∅` coincides with `simple A`. -/
theorem power_empty {A : Type*} [Mul A]
    (hC : ∀ a b : A, a * b ∈ (∅ : Set A) → a ∈ (∅ : Set A)) :
    power ∅ hC = simple A := by
  ext X
  simp

/-- The power polyset structure of `Set.univ` coincides with `full A`. -/
theorem power_univ {A : Type*} [Mul A]
    (hC : ∀ a b : A, a * b ∈ (Set.univ : Set A) → a ∈ (Set.univ : Set A)) :
    power Set.univ hC = full A := by
  ext X
  simp

/-- A power polyset structure `power C hC` differs from `simple A` whenever `C` is a nonempty
proper subset of `A`. -/
theorem power_ne_simple {A : Type*} [Mul A] {C : Set A}
    (hC : ∀ a b : A, a * b ∈ C → a ∈ C) (hne : C.Nonempty) (hnu : C ≠ Set.univ) :
    power C hC ≠ simple A := by
  intro hEq
  have hmem : C ∈ simple A := hEq ▸ (mem_power_iff.mpr (Or.inl Set.Subset.rfl))
  rcases mem_simple_iff.mp hmem with hEmpty | hUniv
  · exact hne.ne_empty hEmpty
  · exact hnu hUniv

/-- A power polyset structure `power C hC` differs from `full A` whenever `C` is a nonempty
proper subset of `A`. -/
theorem power_ne_full {A : Type*} [Mul A] {C : Set A}
    (hC : ∀ a b : A, a * b ∈ C → a ∈ C) (hne : C.Nonempty) (hnu : C ≠ Set.univ) :
    power C hC ≠ full A := by
  intro hEq
  obtain ⟨c, hc⟩ := hne
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem C).mp hnu
  have hmem : ({a} : Set A) ∈ power C hC := hEq.symm ▸ mem_full ({a} : Set A)
  rcases mem_power_iff.mp hmem with hSub | hUniv
  · exact ha (hSub (Set.mem_singleton a))
  · have hca : c ∈ ({a} : Set A) := hUniv.symm ▸ Set.mem_univ c
    exact ha ((Set.mem_singleton_iff.mp hca) ▸ hc)

open scoped EngelerBasis in
/-- Over `Set (EngelerBasis ℕ)`, the collection of nonempty subsets yields a concrete power
polyset structure distinct from both `simple` and `full`. -/
theorem exists_power_ne_simple_and_full :
    ∃ P : PolysetStructure (Set (EngelerBasis ℕ)),
      P ≠ simple (Set (EngelerBasis ℕ)) ∧ P ≠ full (Set (EngelerBasis ℕ)) := by
  let C : Set (Set (EngelerBasis ℕ)) := {X : Set (EngelerBasis ℕ) | X.Nonempty}
  have hC : ∀ a b : Set (EngelerBasis ℕ), a * b ∈ C → a ∈ C := by
    intro a b hab
    rw [Set.mem_ofPred_eq] at hab ⊢
    rcases hab with ⟨d, hd⟩
    rw [EngelerBasis.mul_set_def, EngelerBasis.mem_appSet_iff] at hd
    rcases hd with ⟨u, _, hu⟩
    exact ⟨EngelerBasis.arrow u d, hu⟩
  have hne : C.Nonempty := ⟨Set.univ, Set.univ_nonempty⟩
  have hnu : C ≠ Set.univ := by
    intro hUniv
    have hEmpty : (∅ : Set (EngelerBasis ℕ)) ∈ C := hUniv.symm ▸ Set.mem_univ _
    exact Set.not_nonempty_empty hEmpty
  exact ⟨power C hC, power_ne_simple hC hne hnu, power_ne_full hC hne hnu⟩

end DistinctnessBenchmarks

end PolysetStructure

end PolysetStructureDefs

section PredicativeStructure

/-- Semantic kind values over a carrier `A`, generated inductively by the base kind of polysets
(`star`) and dependent kind products (`pi`). -/
inductive KindVal (A : Type u) : Type u
  /-- The base kind value representing the collection of polysets $\mathcal{P}$. -/
  | star : KindVal A
  /-- Dependent product kind value $\prod_{t \in X} F(t)$. -/
  | pi : Set A → (A → KindVal A) → KindVal A

namespace KindVal

/-- Canonical default kind value `.star`. -/
instance instInhabited {A : Type u} : Inhabited (KindVal A) :=
  ⟨.star⟩

/-- `KindVal A` is nontrivial since `.star` and `.pi ∅ (fun _ ↦ .star)` are distinct. -/
instance instNontrivial {A : Type u} : Nontrivial (KindVal A) :=
  ⟨⟨.star, .pi ∅ (fun _ ↦ .star), fun h ↦ by cases h⟩⟩

/-- Well-formedness of a semantic kind value `KindVal A` over a polyset structure `P`: `.star`
is always well-formed, and `.pi X F` is well-formed when $X \in P$ and every fiber $F(t)$ for
$t \in X$ is well-formed. -/
@[expose]
def WellFormed {A : Type u} [Mul A] (P : PolysetStructure A) : KindVal A → Prop
  | .star => True
  | .pi X F => X ∈ P ∧ ∀ t ∈ X, WellFormed P (F t)

/-- The base kind value `.star` is always well-formed. -/
@[simp]
lemma WellFormed.star {A : Type u} [Mul A] (P : PolysetStructure A) :
    (KindVal.star : KindVal A).WellFormed P := trivial

/-- Equivalence form of `WellFormed.star`. -/
@[grind =]
lemma wellFormed_star {A : Type u} [Mul A] (P : PolysetStructure A) :
    (KindVal.star : KindVal A).WellFormed P ↔ True := Iff.rfl

/-- Well-formedness unfolding for `.pi X F`. -/
@[simp, grind =]
lemma wellFormed_pi {A : Type u} [Mul A] (P : PolysetStructure A) (X : Set A)
    (F : A → KindVal A) :
    (KindVal.pi X F).WellFormed P ↔ X ∈ P ∧ ∀ t ∈ X, (F t).WellFormed P := Iff.rfl

end KindVal

/-- Semantic constructor values over a carrier `A`, representing either a subset (`polyset`) or
a semantic constructor family (`lam`). -/
inductive ConstructorVal (A : Type u) : Type u
  /-- A polyset constructor value representing a subset $X \subseteq A$. -/
  | polyset : Set A → ConstructorVal A
  /-- A semantic constructor-family abstraction $t \mapsto f(t)$. -/
  | lam : (A → ConstructorVal A) → ConstructorVal A

namespace ConstructorVal

/-- Canonical default constructor value `.polyset ∅`. -/
instance instInhabited {A : Type u} : Inhabited (ConstructorVal A) :=
  ⟨.polyset ∅⟩

/-- `ConstructorVal A` is nontrivial since `.polyset ∅` and `.lam (fun _ ↦ .polyset ∅)` are
distinct. -/
instance instNontrivial {A : Type u} : Nontrivial (ConstructorVal A) :=
  ⟨⟨.polyset ∅, .lam (fun _ ↦ .polyset ∅), fun h ↦ by cases h⟩⟩

/-- Membership of a constructor value in a semantic kind value over a polyset structure `P`,
defining the predicative structure $\mathcal{N}$ over $P$. -/
@[expose]
def Mem {A : Type u} [Mul A] (P : PolysetStructure A) : ConstructorVal A → KindVal A → Prop
  | .polyset X, .star => X ∈ P
  | .lam f, .pi X F => ∀ t ∈ X, Mem P (f t) (F t)
  | _, _ => False

/-- Membership of `.polyset X` in `.star` reduces to `X ∈ P`. -/
@[simp, grind =]
lemma mem_polyset_star_iff {A : Type u} [Mul A] (P : PolysetStructure A) (X : Set A) :
    (ConstructorVal.polyset X).Mem P .star ↔ X ∈ P := Iff.rfl

/-- A `.polyset X` never belongs to a `.pi` kind value. -/
@[simp]
lemma not_mem_polyset_pi {A : Type u} [Mul A] (P : PolysetStructure A) (X Y : Set A)
    (F : A → KindVal A) :
    ¬ (ConstructorVal.polyset X).Mem P (.pi Y F) := fun h ↦ h

/-- Equivalence form of `not_mem_polyset_pi`. -/
@[grind =]
lemma mem_polyset_pi_iff {A : Type u} [Mul A] (P : PolysetStructure A) (X Y : Set A)
    (F : A → KindVal A) :
    (ConstructorVal.polyset X).Mem P (.pi Y F) ↔ False := Iff.rfl

/-- A `.lam f` never belongs to `.star`. -/
@[simp]
lemma not_mem_lam_star {A : Type u} [Mul A] (P : PolysetStructure A)
    (f : A → ConstructorVal A) :
    ¬ (ConstructorVal.lam f).Mem P .star := fun h ↦ h

/-- Equivalence form of `not_mem_lam_star`. -/
@[grind =]
lemma mem_lam_star_iff {A : Type u} [Mul A] (P : PolysetStructure A)
    (f : A → ConstructorVal A) :
    (ConstructorVal.lam f).Mem P .star ↔ False := Iff.rfl

/-- Membership of `.lam f` in `.pi X F` reduces to pointwise membership over `X`. -/
@[simp, grind =]
lemma mem_lam_pi_iff {A : Type u} [Mul A] (P : PolysetStructure A)
    (f : A → ConstructorVal A) (X : Set A) (F : A → KindVal A) :
    (ConstructorVal.lam f).Mem P (.pi X F) ↔ ∀ t ∈ X, (f t).Mem P (F t) := Iff.rfl

/-- Characterization of constructor values belonging to `.star`. -/
lemma mem_star_iff {A : Type u} [Mul A] {P : PolysetStructure A} {c : ConstructorVal A} :
    c.Mem P .star ↔ ∃ X ∈ P, c = .polyset X := by
  cases c with
  | polyset X => simp
  | lam f => simp

/-- Characterization of constructor values belonging to `.pi X F`. -/
lemma mem_pi_iff {A : Type u} [Mul A] {P : PolysetStructure A} {c : ConstructorVal A}
    {X : Set A} {F : A → KindVal A} :
    c.Mem P (.pi X F) ↔ ∃ f, c = .lam f ∧ ∀ t ∈ X, (f t).Mem P (F t) := by
  cases c with
  | polyset Y => simp
  | lam f => simp

/-- Semantic constructor application of a constructor value to an element `a : A`. -/
@[expose]
def app {A : Type u} : ConstructorVal A → A → ConstructorVal A
  | .lam f, a => f a
  | .polyset _, _ => .polyset ∅

/-- Applying `.lam f` to `a` yields `f a`. -/
@[simp, grind =]
lemma app_lam {A : Type u} (f : A → ConstructorVal A) (a : A) :
    (ConstructorVal.lam f).app a = f a := rfl

/-- Applying `.polyset X` to `a` returns the default `.polyset ∅`. -/
@[simp, grind =]
lemma app_polyset {A : Type u} (X : Set A) (a : A) :
    (ConstructorVal.polyset X).app a = .polyset ∅ := rfl

/-- Extracts the underlying subset `Set A` from a constructor value (defaulting to `∅` on
constructor-family abstractions). -/
@[expose]
def toSet {A : Type u} : ConstructorVal A → Set A
  | .polyset X => X
  | .lam _ => ∅

/-- Extracting the set of `.polyset X` yields `X`. -/
@[simp, grind =]
lemma toSet_polyset {A : Type u} (X : Set A) :
    (ConstructorVal.polyset X).toSet = X := rfl

/-- Extracting the set of `.lam f` yields `∅`. -/
@[simp, grind =]
lemma toSet_lam {A : Type u} (f : A → ConstructorVal A) :
    (ConstructorVal.lam f).toSet = ∅ := rfl

/-- Any constructor value `c` belonging to `.star` extracts to a polyset `c.toSet ∈ P`. -/
lemma toSet_mem_of_mem_star {A : Type u} [Mul A] {P : PolysetStructure A}
    {c : ConstructorVal A} (hc : c.Mem P .star) : c.toSet ∈ P := by
  rcases mem_star_iff.mp hc with ⟨X, hX, rfl⟩
  exact hX

/-- Any constructor value `c` belonging to `.star` satisfies `.polyset c.toSet = c`. -/
lemma polyset_toSet_of_mem_star {A : Type u} [Mul A] {P : PolysetStructure A}
    {c : ConstructorVal A} (hc : c.Mem P .star) :
    ConstructorVal.polyset c.toSet = c := by
  rcases mem_star_iff.mp hc with ⟨X, _, rfl⟩
  rfl

/-- Applying a constructor value `c` belonging to `.pi X F` at any `t ∈ X` produces a
constructor value belonging to `F t`. -/
lemma app_mem_of_mem_pi {A : Type u} [Mul A] {P : PolysetStructure A}
    {c : ConstructorVal A} {X : Set A} {F : A → KindVal A} {t : A}
    (hc : c.Mem P (.pi X F)) (ht : t ∈ X) : (c.app t).Mem P (F t) := by
  rcases mem_pi_iff.mp hc with ⟨f, rfl, hf⟩
  exact hf t ht

end ConstructorVal

namespace KindVal

/-- Canonical everywhere-empty constructor value inhabiting a semantic kind value. -/
@[expose]
def emptyConst {A : Type u} : KindVal A → ConstructorVal A
  | .star => .polyset ∅
  | .pi _ F => .lam fun t ↦ (F t).emptyConst

/-- The everywhere-empty constructor of `.star` is `.polyset ∅`. -/
@[simp, grind =]
lemma emptyConst_star {A : Type u} :
    (KindVal.star : KindVal A).emptyConst = .polyset ∅ := rfl

/-- Unfolding of `emptyConst` on `.pi X F`. -/
@[simp, grind =]
lemma emptyConst_pi {A : Type u} (X : Set A) (F : A → KindVal A) :
    (KindVal.pi X F).emptyConst = .lam fun t ↦ (F t).emptyConst := rfl

/-- Canonical everywhere-full constructor value inhabiting a semantic kind value. -/
@[expose]
def univConst {A : Type u} : KindVal A → ConstructorVal A
  | .star => .polyset Set.univ
  | .pi _ F => .lam fun t ↦ (F t).univConst

/-- The everywhere-full constructor of `.star` is `.polyset Set.univ`. -/
@[simp, grind =]
lemma univConst_star {A : Type u} :
    (KindVal.star : KindVal A).univConst = .polyset Set.univ := rfl

/-- Unfolding of `univConst` on `.pi X F`. -/
@[simp, grind =]
lemma univConst_pi {A : Type u} (X : Set A) (F : A → KindVal A) :
    (KindVal.pi X F).univConst = .lam fun t ↦ (F t).univConst := rfl

/-- For every well-formed semantic kind value `K`, `K.emptyConst` belongs to `K` in `P`. -/
theorem emptyConst_mem {A : Type u} [Mul A] {P : PolysetStructure A} :
    ∀ {K : KindVal A}, K.WellFormed P → K.emptyConst.Mem P K
  | .star, _ => by simp
  | .pi X F, hWF => by
    simp only [wellFormed_pi] at hWF
    simp only [emptyConst_pi, ConstructorVal.mem_lam_pi_iff]
    exact fun t ht ↦ emptyConst_mem (hWF.2 t ht)

/-- For every well-formed semantic kind value `K`, `K.univConst` belongs to `K` in `P`. -/
theorem univConst_mem {A : Type u} [Mul A] {P : PolysetStructure A} :
    ∀ {K : KindVal A}, K.WellFormed P → K.univConst.Mem P K
  | .star, _ => by simp
  | .pi X F, hWF => by
    simp only [wellFormed_pi] at hWF
    simp only [univConst_pi, ConstructorVal.mem_lam_pi_iff]
    exact fun t ht ↦ univConst_mem (hWF.2 t ht)

/-- Every well-formed semantic kind value in a polyset structure is inhabited. -/
theorem exists_mem_of_wellFormed {A : Type u} [Mul A] {P : PolysetStructure A}
    {K : KindVal A} (hK : K.WellFormed P) :
    ∃ c : ConstructorVal A, c.Mem P K :=
  ⟨K.emptyConst, emptyConst_mem hK⟩

end KindVal

end PredicativeStructure

section LeibnizAndInduction

/-- Semantic Leibniz equality $\llbracket a =_X b \rrbracket_{\mathcal{P}} =
\bigcap_{F : X \to \mathcal{P}} (F(a) \to F(b))$ in a polyset structure `P` over a magma
$(A, \cdot)$. -/
@[expose]
def leibnizSet {A : Type*} [Mul A] (P : PolysetStructure A) (X : Set A) (a b : A) : Set A :=
  ⋂ (F : A → Set A) (_ : ∀ x ∈ X, F x ∈ P), arrowSet (F a) (F b)

/-- Definitional expansion of `leibnizSet`. -/
lemma leibnizSet_def {A : Type*} [Mul A] (P : PolysetStructure A) (X : Set A) (a b : A) :
    leibnizSet P X a b = ⋂ (F : A → Set A) (_ : ∀ x ∈ X, F x ∈ P), arrowSet (F a) (F b) :=
  rfl

/-- Membership characterization for `leibnizSet`. -/
@[simp, grind =]
lemma mem_leibnizSet_iff {A : Type*} [Mul A] {P : PolysetStructure A} {X : Set A}
    {a b q : A} :
    q ∈ leibnizSet P X a b ↔
      ∀ F : A → Set A, (∀ x ∈ X, F x ∈ P) → q ∈ arrowSet (F a) (F b) := by
  simp only [leibnizSet_def, Set.mem_iInter]

/-- Equivalence between `leibnizSet` and the intersection over semantic constructor families
`c : ConstructorVal A` belonging to the kind `.pi X fun _ ↦ .star`. -/
theorem leibnizSet_eq_iInter_constructorVal {A : Type*} [Mul A]
    (P : PolysetStructure A) (X : Set A) (a b : A) :
    leibnizSet P X a b =
      ⋂ (c : ConstructorVal A) (_ : c.Mem P (.pi X fun _ ↦ .star)),
        arrowSet (c.app a).toSet (c.app b).toSet := by
  ext q
  simp only [mem_leibnizSet_iff, Set.mem_iInter]
  constructor
  · intro hq c hc
    exact hq (fun x ↦ (c.app x).toSet) fun x hx ↦
      ConstructorVal.toSet_mem_of_mem_star (ConstructorVal.app_mem_of_mem_pi hc hx)
  · intro hq F hF
    let c : ConstructorVal A := .lam fun x ↦ .polyset (F x)
    have hc : c.Mem P (.pi X fun _ ↦ .star) := by
      simp only [c, ConstructorVal.mem_lam_pi_iff, ConstructorVal.mem_polyset_star_iff]
      exact hF
    simpa [c] using hq c hc

/-- Whenever $a, b \in X$, the semantic Leibniz equality set `leibnizSet P X a b` is itself a
polyset in `P`. -/
theorem leibnizSet_mem {A : Type*} [Mul A] {P : PolysetStructure A} {X : Set A} {a b : A}
    (ha : a ∈ X) (hb : b ∈ X) : leibnizSet P X a b ∈ P :=
  P.iInter_mem fun _ ↦ P.iInter_mem fun hF ↦ P.arrowSet_mem (hF a ha) (hF b hb)

/-- Whenever `a ≠ b`, the semantic Leibniz equality set `leibnizSet P X a b` is empty. -/
lemma leibnizSet_eq_empty_of_ne {A : Type*} [Mul A] (P : PolysetStructure A) (X : Set A)
    {a b : A} (hab : a ≠ b) : leibnizSet P X a b = ∅ := by
  classical
  refine Set.eq_empty_of_forall_notMem fun q hq ↦ ?_
  let F : A → Set A := fun x ↦ if x = a then Set.univ else ∅
  have hF : ∀ x ∈ X, F x ∈ P := fun x _ ↦ by
    by_cases hxa : x = a <;> simp [F, hxa]
  have hqa : q ∈ arrowSet (F a) (F b) := (mem_leibnizSet_iff.mp hq) F hF
  have haMem : a ∈ F a := by simp [F]
  have hqab : q * a ∈ F b := (mem_arrowSet_iff.mp hqa) a haMem
  simp [F, hab.symm] at hqab

/-- When $a \in X$, `leibnizSet P X a a` coincides with $\bigcap_{Y \in P} (Y \to Y)$. -/
theorem leibnizSet_self_eq_iInter {A : Type*} [Mul A] (P : PolysetStructure A) {X : Set A}
    {a : A} (ha : a ∈ X) :
    leibnizSet P X a a = ⋂ (Y : Set A) (_ : Y ∈ P), arrowSet Y Y := by
  ext q
  simp only [mem_leibnizSet_iff, Set.mem_iInter]
  exact ⟨fun hq Y hY ↦ hq (fun _ ↦ Y) (fun _ _ ↦ hY), fun hq F hF ↦ hq (F a) (hF a ha)⟩

/-- In any combinatory algebra `A`, the identity combinator `iComb` realizes semantic Leibniz
reflexivity `leibnizSet P X a a`. -/
theorem iComb_mem_leibnizSet_self {A : Type*} [CombinatoryAlgebra A]
    (P : PolysetStructure A) (X : Set A) (a : A) :
    (iComb : A) ∈ leibnizSet P X a a := by
  rw [mem_leibnizSet_iff]
  intro F _
  rw [mem_arrowSet_iff]
  intro t ht
  rwa [iComb_mul]

/-- Characterization of semantic Leibniz equality: in any polyset structure `P` over a
combinatory algebra `A`, `leibnizSet P X a b` is nonempty if and only if $a = b$. -/
theorem leibnizSet_nonempty_iff {A : Type*} [CombinatoryAlgebra A]
    (P : PolysetStructure A) {X : Set A} {a b : A} :
    (leibnizSet P X a b).Nonempty ↔ a = b := by
  constructor
  · intro hne
    by_contra hab
    rw [leibnizSet_eq_empty_of_ne P X hab] at hne
    exact Set.not_nonempty_empty hne
  · rintro rfl
    exact ⟨iComb, iComb_mem_leibnizSet_self P X a⟩

/-- Semantic natural-number induction principle
$\bigcap_{Q : N \to \mathcal{P}} (Q(z) \to (\prod_{y \in N} (Q(y) \to Q(s \cdot y))) \to
\prod_{x \in N} Q(x))$
for a subset $N \subseteq A$ with zero element $z \in A$ and successor element $s \in A$. -/
@[expose]
def semIndNat {A : Type*} [Mul A] (P : PolysetStructure A) (N : Set A) (z s : A) : Set A :=
  ⋂ (Q : A → Set A) (_ : ∀ x ∈ N, Q x ∈ P),
    arrowSet (Q z) (arrowSet (depProd N fun y ↦ arrowSet (Q y) (Q (s * y))) (depProd N Q))

/-- Definitional expansion of `semIndNat`. -/
lemma semIndNat_def {A : Type*} [Mul A] (P : PolysetStructure A) (N : Set A) (z s : A) :
    semIndNat P N z s =
      ⋂ (Q : A → Set A) (_ : ∀ x ∈ N, Q x ∈ P),
        arrowSet (Q z)
          (arrowSet (depProd N fun y ↦ arrowSet (Q y) (Q (s * y))) (depProd N Q)) := rfl

/-- Membership characterization for `semIndNat`. -/
@[simp, grind =]
lemma mem_semIndNat_iff {A : Type*} [Mul A] {P : PolysetStructure A} {N : Set A}
    {z s q : A} :
    q ∈ semIndNat P N z s ↔
      ∀ Q : A → Set A, (∀ x ∈ N, Q x ∈ P) →
        q ∈ arrowSet (Q z)
          (arrowSet (depProd N fun y ↦ arrowSet (Q y) (Q (s * y))) (depProd N Q)) := by
  simp only [semIndNat_def, Set.mem_iInter]

/-- Equivalence between `semIndNat` and the intersection over semantic constructor families
`c : ConstructorVal A` belonging to the kind `.pi N fun _ ↦ .star`. -/
theorem semIndNat_eq_iInter_constructorVal {A : Type*} [Mul A]
    (P : PolysetStructure A) (N : Set A) (z s : A) :
    semIndNat P N z s =
      ⋂ (c : ConstructorVal A) (_ : c.Mem P (.pi N fun _ ↦ .star)),
        arrowSet (c.app z).toSet
          (arrowSet (depProd N fun y ↦ arrowSet (c.app y).toSet (c.app (s * y)).toSet)
            (depProd N fun x ↦ (c.app x).toSet)) := by
  ext q
  simp only [mem_semIndNat_iff, Set.mem_iInter]
  constructor
  · intro hq c hc
    exact hq (fun x ↦ (c.app x).toSet) fun x hx ↦
      ConstructorVal.toSet_mem_of_mem_star (ConstructorVal.app_mem_of_mem_pi hc hx)
  · intro hq Q hQ
    let c : ConstructorVal A := .lam fun x ↦ .polyset (Q x)
    have hc : c.Mem P (.pi N fun _ ↦ .star) := by
      simp only [c, ConstructorVal.mem_lam_pi_iff, ConstructorVal.mem_polyset_star_iff]
      exact hQ
    simpa [c] using hq c hc

/-- Whenever $N \in P$, $z \in N$, and $s \in N \to N$, the semantic induction set
`semIndNat P N z s` belongs to `P`. -/
theorem semIndNat_mem {A : Type*} [Mul A] {P : PolysetStructure A} {N : Set A} {z s : A}
    (hN : N ∈ P) (hz : z ∈ N) (hs : s ∈ arrowSet N N) : semIndNat P N z s ∈ P := by
  refine P.iInter_mem fun Q ↦ P.iInter_mem fun hQ ↦ ?_
  have hQz : Q z ∈ P := hQ z hz
  have hStep : depProd N (fun y ↦ arrowSet (Q y) (Q (s * y))) ∈ P := by
    refine P.depProd_mem hN fun y hy ↦ ?_
    have hsy : s * y ∈ N := (mem_arrowSet_iff.mp hs) y hy
    exact P.arrowSet_mem (hQ y hy) (hQ (s * y) hsy)
  have hConcl : depProd N Q ∈ P := P.depProd_mem hN hQ
  exact P.arrowSet_mem hQz (P.arrowSet_mem hStep hConcl)

/-- If $z \in N$, $s \in N \to N$, and the semantic natural-number induction set
`semIndNat P N z s` is nonempty, then $N$ equals the exact orbit
$\{s^n(z) \mid n \in \mathbb{N}\}$ of $z$ under left multiplication by $s$. -/
theorem eq_range_iterate_of_semIndNat_nonempty {A : Type*} [Mul A]
    {P : PolysetStructure A} {N : Set A} {z s : A}
    (hz : z ∈ N) (hs : s ∈ arrowSet N N) (hInd : (semIndNat P N z s).Nonempty) :
    N = Set.range (fun n : ℕ ↦ (fun x ↦ s * x)^[n] z) := by
  classical
  let R : Set A := Set.range (fun n : ℕ ↦ (fun x ↦ s * x)^[n] z)
  -- Step 1: Every iterate $s^n(z)$ lies in $N$ by closure under $s \in N \to N$.
  have hR_sub : R ⊆ N := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hz
    | succ k ih =>
      change (fun x ↦ s * x)^[k + 1] z ∈ N
      rw [Function.iterate_succ_apply']
      exact (mem_arrowSet_iff.mp hs) _ ih
  -- Step 2: Test `semIndNat` on the indicator polyset family of the orbit $R$.
  have hN_sub : N ⊆ R := by
    obtain ⟨ind, hind⟩ := hInd
    let Q : A → Set A := fun x ↦ if x ∈ R then Set.univ else ∅
    have hQ : ∀ x ∈ N, Q x ∈ P := fun x _ ↦ by
      by_cases hxR : x ∈ R <;> simp [Q, hxR]
    have hqQ := (mem_semIndNat_iff.mp hind) Q hQ
    have hzR : z ∈ R := ⟨0, rfl⟩
    have hbase : z ∈ Q z := by simp [Q, hzR]
    have hstep : ind ∈ depProd N (fun y ↦ arrowSet (Q y) (Q (s * y))) := by
      rw [mem_depProd_iff]
      intro y _
      rw [mem_arrowSet_iff]
      intro u hu
      by_cases hyR : y ∈ R
      · rcases hyR with ⟨n, rfl⟩
        have hsyR : s * ((fun x ↦ s * x)^[n] z) ∈ R :=
          ⟨n + 1, Function.iterate_succ_apply' (fun x ↦ s * x) n z⟩
        simp [Q, hsyR]
      · simp [Q, hyR] at hu
    have hAll : ind * z * ind ∈ depProd N Q :=
      (mem_arrowSet_iff.mp ((mem_arrowSet_iff.mp hqQ) z hbase)) ind hstep
    intro x hx
    have hxQ : ind * z * ind * x ∈ Q x := (mem_depProd_iff.mp hAll) x hx
    by_contra hxR
    simp [Q, hxR] at hxQ
  exact Set.Subset.antisymm hN_sub hR_sub

/-- In a generated polyset structure `PolysetStructure.generated C hC`, if a carrier `N`
containing `z` and closed under `s` omits at least one element of `C` from the orbit
$\{s^n(z) \mid n \in \mathbb{N}\}$, then `semIndNat` is empty. -/
theorem semIndNat_eq_empty_of_mem_generated_not_range {A : Type*} [Mul A] {C : Set A}
    (hC : ∀ c ∈ C, ∀ t : A, c * t ∈ C) {N : Set A}
    (hN : N ∈ PolysetStructure.generated C hC) {z s c : A}
    (hz : z ∈ N) (hs : s ∈ arrowSet N N) (hc : c ∈ C)
    (hcr : c ∉ Set.range (fun n : ℕ ↦ (fun x ↦ s * x)^[n] z)) :
    semIndNat (PolysetStructure.generated C hC) N z s = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ind hind
  have hNe : N ≠ ∅ := Set.Nonempty.ne_empty ⟨z, hz⟩
  have hCN : C ⊆ N := (PolysetStructure.mem_generated_iff.mp hN).resolve_left hNe
  have hEq := eq_range_iterate_of_semIndNat_nonempty hz hs ⟨ind, hind⟩
  exact hcr (hEq ▸ hCN hc)

/-- Positive benchmark: in any combinatory algebra `A` and any polyset structure `P`,
`semIndNat P {z} z iComb` is nonempty (realized by `bComb * kComb * kComb`). -/
theorem semIndNat_singleton_nonempty {A : Type*} [CombinatoryAlgebra A]
    (P : PolysetStructure A) (z : A) :
    (semIndNat P {z} z iComb).Nonempty := by
  refine ⟨(bComb : A) * kComb * kComb, ?_⟩
  rw [mem_semIndNat_iff]
  intro Q _ a ha f _ x hx
  have hxEq : x = z := Set.mem_singleton_iff.mp hx
  rw [hxEq, bComb_mul, kComb_mul_mul, kComb_mul_mul]
  exact ha

open scoped EngelerBasis in
/-- Negative benchmark over the nontrivial total combinatory algebra `Set (EngelerBasis ℕ)`:
there exist a generated polyset structure `P`, a polyset `N ∈ P`, and `z ∈ N`, `s ∈ arrowSet N N`
for which `semIndNat P N z s` is empty. -/
theorem exists_generated_semIndNat_eq_empty :
    ∃ (P : PolysetStructure (Set (EngelerBasis ℕ))) (N : Set (Set (EngelerBasis ℕ)))
      (z s : Set (EngelerBasis ℕ)),
      N ∈ P ∧ z ∈ N ∧ s ∈ arrowSet N N ∧ semIndNat P N z s = ∅ := by
  -- Step 1: `{Set.univ}` is right-absorbing under Engeler multiplication.
  let C : Set (Set (EngelerBasis ℕ)) := {Set.univ}
  have hC : ∀ c ∈ C, ∀ t : Set (EngelerBasis ℕ), c * t ∈ C := by
    intro c hc t
    rw [Set.mem_singleton_iff] at hc ⊢
    subst hc
    ext b
    simp only [Set.mem_univ, iff_true]
    rw [EngelerBasis.mul_set_def, EngelerBasis.mem_appSet_iff]
    exact ⟨[], (fun _ h ↦ nomatch h), Set.mem_univ _⟩
  -- Step 2: Take `N = Set.univ`, `z = ∅`, and `s = K * ∅`, whose iterates stay `∅`.
  let P := PolysetStructure.generated C hC
  let z : Set (EngelerBasis ℕ) := ∅
  let s : Set (EngelerBasis ℕ) := EngelerBasis.kSet * ∅
  have hz : z ∈ (Set.univ : Set (Set (EngelerBasis ℕ))) := Set.mem_univ _
  have hs : s ∈ arrowSet (Set.univ : Set (Set (EngelerBasis ℕ))) Set.univ :=
    mem_arrowSet_iff.mpr fun _ _ ↦ Set.mem_univ _
  have hIter : ∀ n : ℕ, (fun x : Set (EngelerBasis ℕ) ↦ s * x)^[n] z = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (EngelerBasis.kSet * (∅ : Set (EngelerBasis ℕ))) * ∅ = ∅
      rw [EngelerBasis.mul_set_def, EngelerBasis.mul_set_def, EngelerBasis.appSet_kSet]
  -- Step 3: Since `Set.univ ∈ C` lies outside the orbit, `semIndNat P Set.univ z s` is empty.
  have hcr :
      Set.univ ∉ Set.range (fun n : ℕ ↦ (fun x : Set (EngelerBasis ℕ) ↦ s * x)^[n] z) := by
    rintro ⟨n, hn⟩
    change (fun x : Set (EngelerBasis ℕ) ↦ s * x)^[n] z = Set.univ at hn
    rw [hIter n] at hn
    exact Set.empty_ne_univ (α := EngelerBasis ℕ) hn
  refine ⟨P, Set.univ, z, s, P.univ_mem, hz, hs, ?_⟩
  exact semIndNat_eq_empty_of_mem_generated_not_range hC P.univ_mem hz hs
    (Set.mem_singleton Set.univ) hcr

end LeibnizAndInduction

end CombinatoryAlgebra

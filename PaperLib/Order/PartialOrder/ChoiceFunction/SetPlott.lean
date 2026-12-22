module

public import PaperLib.Combinatorics.SetFamily.ViolatorSpace.Basic
public import PaperLib.Order.PartialOrder.ChoiceFunction.Basic
public import Mathlib.Order.Minimal

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Order.Preorder.Finite

/-!
# Set Choice Functions, Plott Path Independence, and Poset Maximality

This module develops the classical theory of choice functions `C : Set α → Set α` on arbitrary
subsets of a universe-polymorphic type `α`, complementing `PaperLib.Order.ChoiceFunction`
(choice functions on lower sets of an ordered set) and `PaperLib.Finset.IsCoViolatorOp` (finite
co-violator operators). All results are proved under standard Lean axioms.

1. **Choice functions, consistency, substitutability, and Plott functions**: a set operator
   `C : Set α → Set α` is a *choice function* (`PaperLib.Order.SetChoice.IsChoiceFun`) when
   `C A ⊆ A` for all `A`. It satisfies *consistency* (`PaperLib.Order.SetChoice.IsConsistent`,
   outcast / Aizerman) if `C A ⊆ B → B ⊆ A → C A = C B`, *substitutability*
   (`PaperLib.Order.SetChoice.IsSubstitutable`, heredity / Sen's property `α`) if
   `A ⊆ B → C B ∩ A ⊆ C A`, and is a *Plott function* (`PaperLib.Order.SetChoice.IsPlott`) if
   it satisfies all three conditions.
2. **Plott's path independence theorem**: on the Boolean algebra `Set α`,
   `PaperLib.Order.SetChoice.IsPlott C` is equivalent both to `IsChoiceFun C` paired with
   one-sided path independence `C (A ∪ B) = C (C A ∪ B)`
   (`PaperLib.Order.SetChoice.IsPathIndependent`) and to `IsChoiceFun C` paired with symmetric
   path independence `C (A ∪ B) = C (C A ∪ C B)`
   (`PaperLib.Order.SetChoice.IsSymmPathIndependent`), as well as to the single-condition
   Komornik–Komornik–Viauroux criterion (`PaperLib.Order.SetChoice.isPlott_iff_kkv`) and finite
   indexed union path independence (`PaperLib.Order.SetChoice.IsPlott.biUnion_finset`).
3. **Maximal elements of ordered sets**: for a preorder `P`,
   `PaperLib.Order.SetChoice.maximalChoice P A` selects the `≤`-maximal elements of `A`. It is
   always a substitutable choice function, and satisfies consistency (hence is a Plott function)
   whenever `[WellFoundedGT P]` or `[Finite P]`; a counterexample on `ℕ` shows that
   well-foundedness above cannot be dropped.
4. **Canonical bridges**: an order isomorphism `PaperLib.Order.SetChoice.discreteLowerSetEquiv`
   identifies `LowerSet P` with `Set P` for any discrete relation (`∀ x y : P, x ≤ y → x = y`),
   identifying `PaperLib.Order.SetChoice.IsPlott` with
   `PaperLib.Order.ChoiceFunction.IsConservative`, and restricting a consistent choice function
   on `Set α` to subsets of a finite ground set `E : Finset α` yields a co-violator operator
   `PaperLib.Finset.IsCoViolatorOp E`.

## Main definitions

- `PaperLib.Order.SetChoice.IsChoiceFun`, `PaperLib.Order.SetChoice.IsConsistent`,
  `PaperLib.Order.SetChoice.IsSubstitutable`, `PaperLib.Order.SetChoice.IsPathIndependent`,
  `PaperLib.Order.SetChoice.IsSymmPathIndependent`, `PaperLib.Order.SetChoice.IsPlott`: core
  choice-function predicates on `Set α → Set α`.
- `PaperLib.Order.SetChoice.maximalChoice`: maximal-element choice operator on a type with `≤`.
- `PaperLib.Order.SetChoice.discreteLowerSetEquiv`, `PaperLib.Order.SetChoice.ofSetChoice`,
  `PaperLib.Order.SetChoice.toSetChoice`, `PaperLib.Order.SetChoice.finsetRestrict`: canonical
  bridges to `PaperLib.Order.ChoiceFunction` and `PaperLib.Finset.IsCoViolatorOp`.

## Main results

- `PaperLib.Order.SetChoice.IsPlott.isPathIndependent`,
  `PaperLib.Order.SetChoice.IsPlott.isSymmPathIndependent`,
  `PaperLib.Order.SetChoice.IsPathIndependent.isConsistent`,
  `PaperLib.Order.SetChoice.IsPathIndependent.isSubstitutable`,
  `PaperLib.Order.SetChoice.IsSymmPathIndependent.isConsistent`,
  `PaperLib.Order.SetChoice.IsSymmPathIndependent.isSubstitutable`,
  `PaperLib.Order.SetChoice.isPlott_iff_isPathIndependent`,
  `PaperLib.Order.SetChoice.isPlott_iff_isSymmPathIndependent`,
  `PaperLib.Order.SetChoice.isPlott_iff_kkv`,
  `PaperLib.Order.SetChoice.IsPlott.biUnion_finset`: Plott's path independence equivalences and
  finite indexed path independence.
- `PaperLib.Order.SetChoice.isChoiceFun_maximalChoice`,
  `PaperLib.Order.SetChoice.isSubstitutable_maximalChoice`,
  `PaperLib.Order.SetChoice.isConsistent_maximalChoice`,
  `PaperLib.Order.SetChoice.isPlott_maximalChoice`,
  `PaperLib.Order.SetChoice.isPlott_maximalChoice_of_finite`,
  `PaperLib.Order.SetChoice.not_isConsistent_maximalChoice_nat`: maximal-element choice on
  preorders and sharpness on `ℕ`.
- `PaperLib.Order.SetChoice.isConservative_ofSetChoice_iff`,
  `PaperLib.Order.SetChoice.isPlott_toSetChoice_iff`,
  `PaperLib.Order.SetChoice.isCoViolatorOp_finsetRestrict`: equivalences with
  `PaperLib.Order.ChoiceFunction.IsConservative` and `PaperLib.Finset.IsCoViolatorOp`.

## References

- C. R. Plott, *Path Independence, Rationality, and Social Choice*, Econometrica **41** (1973),
  1075–1091, doi:10.2307/1914037.
- V. I. Danilov and G. A. Koshevoy, *Mathematics of Plott choice functions*, Mathematical Social
  Sciences **49** (2005), 245–272, doi:10.1016/j.mathsocsci.2004.09.001.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002.
* V. I. Danilov, *On the existence of stable contract systems*, arXiv:2505.12721 (2025) (source
  licensed under CC0 1.0).
-/

public section

namespace PaperLib.Order.SetChoice

/-! ### Core Choice Function Predicates on `Set α` -/

section Core

variable {α : Type*}

/-- A map `C : Set α → Set α` is a *choice function* if `C A ⊆ A` for every `A : Set α`. -/
def IsChoiceFun (C : Set α → Set α) : Prop :=
  ∀ A : Set α, C A ⊆ A

/-- Definitional equality for `PaperLib.Order.SetChoice.IsChoiceFun`. -/
lemma isChoiceFun_def (C : Set α → Set α) :
    IsChoiceFun C = ∀ A : Set α, C A ⊆ A := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsChoiceFun`. -/
lemma isChoiceFun_iff {C : Set α → Set α} :
    IsChoiceFun C ↔ ∀ A : Set α, C A ⊆ A :=
  Iff.rfl

/-- Dot-notation subset property `C A ⊆ A` for a choice function. -/
lemma IsChoiceFun.subset {C : Set α → Set α} (hC : IsChoiceFun C) (A : Set α) :
    C A ⊆ A :=
  hC A

/-- Any element belonging to `C A` belongs to `A`. -/
lemma IsChoiceFun.mem {C : Set α → Set α} (hC : IsChoiceFun C) {A : Set α} {x : α}
    (hx : x ∈ C A) : x ∈ A :=
  hC A hx

/-- Every choice function maps `∅` to `∅`. -/
lemma IsChoiceFun.apply_empty {C : Set α → Set α} (hC : IsChoiceFun C) : C ∅ = ∅ :=
  Set.subset_empty_iff.mp (hC ∅)

/-- An operator `C : Set α → Set α` satisfies *consistency* (outcast / Aizerman) if
`C A ⊆ B` and `B ⊆ A` imply `C A = C B`. -/
def IsConsistent (C : Set α → Set α) : Prop :=
  ∀ ⦃A B : Set α⦄, C A ⊆ B → B ⊆ A → C A = C B

/-- Definitional equality for `PaperLib.Order.SetChoice.IsConsistent`. -/
lemma isConsistent_def (C : Set α → Set α) :
    IsConsistent C = ∀ ⦃A B : Set α⦄, C A ⊆ B → B ⊆ A → C A = C B := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsConsistent`. -/
lemma isConsistent_iff {C : Set α → Set α} :
    IsConsistent C ↔ ∀ ⦃A B : Set α⦄, C A ⊆ B → B ⊆ A → C A = C B :=
  Iff.rfl

/-- Dot-notation projection from `IsConsistent`: `C A ⊆ B` and `B ⊆ A` yield `C A = C B`. -/
lemma IsConsistent.eq_of_subset {C : Set α → Set α} (hC : IsConsistent C) {A B : Set α}
    (hCA : C A ⊆ B) (hBA : B ⊆ A) : C A = C B :=
  hC hCA hBA

/-- Every consistent choice function is idempotent: `C (C A) = C A`. -/
lemma IsConsistent.idem {C : Set α → Set α} (hCc : IsChoiceFun C) (hCo : IsConsistent C)
    (A : Set α) : C (C A) = C A :=
  (hCo Set.Subset.rfl (hCc A)).symm

/-- An operator `C : Set α → Set α` satisfies *substitutability* (heredity / Chernoff / Sen `α`)
if `A ⊆ B` implies `C B ∩ A ⊆ C A`. -/
def IsSubstitutable (C : Set α → Set α) : Prop :=
  ∀ ⦃A B : Set α⦄, A ⊆ B → C B ∩ A ⊆ C A

/-- Definitional equality for `PaperLib.Order.SetChoice.IsSubstitutable`. -/
lemma isSubstitutable_def (C : Set α → Set α) :
    IsSubstitutable C = ∀ ⦃A B : Set α⦄, A ⊆ B → C B ∩ A ⊆ C A := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsSubstitutable`. -/
lemma isSubstitutable_iff {C : Set α → Set α} :
    IsSubstitutable C ↔ ∀ ⦃A B : Set α⦄, A ⊆ B → C B ∩ A ⊆ C A :=
  Iff.rfl

/-- Dot-notation projection from `IsSubstitutable`: `A ⊆ B` implies `C B ∩ A ⊆ C A`. -/
lemma IsSubstitutable.inter_subset {C : Set α → Set α} (hC : IsSubstitutable C) {A B : Set α}
    (hAB : A ⊆ B) : C B ∩ A ⊆ C A :=
  hC hAB

/-- Elementwise substitutability: `A ⊆ B`, `x ∈ C B`, and `x ∈ A` imply `x ∈ C A`. -/
lemma IsSubstitutable.mem_of_mem_of_subset {C : Set α → Set α} (hC : IsSubstitutable C)
    {A B : Set α} (hAB : A ⊆ B) {x : α} (hxB : x ∈ C B) (hxA : x ∈ A) : x ∈ C A :=
  hC hAB ⟨hxB, hxA⟩

/-- An operator `C : Set α → Set α` satisfies *Plott path independence* if
`C (A ∪ B) = C (C A ∪ B)` for all `A, B : Set α`. -/
def IsPathIndependent (C : Set α → Set α) : Prop :=
  ∀ A B : Set α, C (A ∪ B) = C (C A ∪ B)

/-- Definitional equality for `PaperLib.Order.SetChoice.IsPathIndependent`. -/
lemma isPathIndependent_def (C : Set α → Set α) :
    IsPathIndependent C = ∀ A B : Set α, C (A ∪ B) = C (C A ∪ B) := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsPathIndependent`. -/
lemma isPathIndependent_iff {C : Set α → Set α} :
    IsPathIndependent C ↔ ∀ A B : Set α, C (A ∪ B) = C (C A ∪ B) :=
  Iff.rfl

/-- Dot-notation projection from `IsPathIndependent`: `C (A ∪ B) = C (C A ∪ B)`. -/
lemma IsPathIndependent.apply_union {C : Set α → Set α} (hC : IsPathIndependent C)
    (A B : Set α) : C (A ∪ B) = C (C A ∪ B) :=
  hC A B

/-- Right-hand variant of one-sided path independence: `C (A ∪ B) = C (A ∪ C B)`. -/
lemma IsPathIndependent.apply_union_right {C : Set α → Set α} (hC : IsPathIndependent C)
    (A B : Set α) : C (A ∪ B) = C (A ∪ C B) := by
  rw [Set.union_comm A B, hC B A, Set.union_comm]

/-- A one-sided path-independent operator is idempotent: `C (C A) = C A`. -/
lemma IsPathIndependent.idem {C : Set α → Set α} (hCp : IsPathIndependent C) (A : Set α) :
    C (C A) = C A := by
  have h := hCp A ∅
  rw [Set.union_empty, Set.union_empty] at h
  exact h.symm

/-- An operator `C : Set α → Set α` satisfies *symmetric path independence* if
`C (A ∪ B) = C (C A ∪ C B)` for all `A, B : Set α`. -/
def IsSymmPathIndependent (C : Set α → Set α) : Prop :=
  ∀ A B : Set α, C (A ∪ B) = C (C A ∪ C B)

/-- Definitional equality for `PaperLib.Order.SetChoice.IsSymmPathIndependent`. -/
lemma isSymmPathIndependent_def (C : Set α → Set α) :
    IsSymmPathIndependent C = ∀ A B : Set α, C (A ∪ B) = C (C A ∪ C B) := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsSymmPathIndependent`. -/
lemma isSymmPathIndependent_iff {C : Set α → Set α} :
    IsSymmPathIndependent C ↔ ∀ A B : Set α, C (A ∪ B) = C (C A ∪ C B) :=
  Iff.rfl

/-- Dot-notation projection from `IsSymmPathIndependent`: `C (A ∪ B) = C (C A ∪ C B)`. -/
lemma IsSymmPathIndependent.apply_union {C : Set α → Set α} (hC : IsSymmPathIndependent C)
    (A B : Set α) : C (A ∪ B) = C (C A ∪ C B) :=
  hC A B

/-- A symmetric path-independent choice function is idempotent: `C (C A) = C A`. -/
lemma IsSymmPathIndependent.idem {C : Set α → Set α} (hCc : IsChoiceFun C)
    (hCs : IsSymmPathIndependent C) (A : Set α) : C (C A) = C A := by
  have h := hCs A ∅
  rw [Set.union_empty, hCc.apply_empty, Set.union_empty] at h
  exact h.symm

/-- A *Plott function* on `Set α` is a choice function satisfying both consistency and
substitutability. -/
def IsPlott (C : Set α → Set α) : Prop :=
  IsChoiceFun C ∧ IsConsistent C ∧ IsSubstitutable C

/-- Definitional equality for `PaperLib.Order.SetChoice.IsPlott`. -/
lemma isPlott_def (C : Set α → Set α) :
    IsPlott C = (IsChoiceFun C ∧ IsConsistent C ∧ IsSubstitutable C) := by
  rfl

/-- Characterization of `PaperLib.Order.SetChoice.IsPlott`. -/
@[grind =]
lemma isPlott_iff {C : Set α → Set α} :
    IsPlott C ↔ IsChoiceFun C ∧ IsConsistent C ∧ IsSubstitutable C :=
  Iff.rfl

/-- Choice-function projection from `IsPlott`. -/
lemma IsPlott.isChoiceFun {C : Set α → Set α} (hC : IsPlott C) : IsChoiceFun C :=
  hC.1

/-- Consistency projection from `IsPlott`. -/
lemma IsPlott.isConsistent {C : Set α → Set α} (hC : IsPlott C) : IsConsistent C :=
  hC.2.1

/-- Substitutability projection from `IsPlott`. -/
lemma IsPlott.isSubstitutable {C : Set α → Set α} (hC : IsPlott C) : IsSubstitutable C :=
  hC.2.2

/-- Contraction subset property `C A ⊆ A` for a Plott function. -/
lemma IsPlott.subset {C : Set α → Set α} (hC : IsPlott C) (A : Set α) : C A ⊆ A :=
  hC.1 A

/-- Consistency projection for a Plott function: `C A ⊆ B → B ⊆ A → C A = C B`. -/
lemma IsPlott.eq_of_subset {C : Set α → Set α} (hC : IsPlott C) {A B : Set α}
    (hCA : C A ⊆ B) (hBA : B ⊆ A) : C A = C B :=
  hC.2.1 hCA hBA

/-- Substitutability projection for a Plott function: `A ⊆ B → C B ∩ A ⊆ C A`. -/
lemma IsPlott.inter_subset {C : Set α → Set α} (hC : IsPlott C) {A B : Set α}
    (hAB : A ⊆ B) : C B ∩ A ⊆ C A :=
  hC.2.2 hAB

/-- Every Plott function is idempotent: `C (C A) = C A`. -/
lemma IsPlott.idem {C : Set α → Set α} (hC : IsPlott C) (A : Set α) : C (C A) = C A :=
  hC.isConsistent.idem hC.isChoiceFun A

/-- Every Plott function maps `∅` to `∅`. -/
lemma IsPlott.apply_empty {C : Set α → Set α} (hC : IsPlott C) : C ∅ = ∅ :=
  hC.isChoiceFun.apply_empty

/-! ### Plott's Path Independence Theorem -/

/-- Every Plott function satisfies one-sided path independence `C (A ∪ B) = C (C A ∪ B)`. -/
theorem IsPlott.isPathIndependent {C : Set α → Set α} (hC : IsPlott C) :
    IsPathIndependent C := by
  intro A B
  refine hC.eq_of_subset ?_ (Set.union_subset_union_left B (hC.subset A))
  intro x hx
  rcases hC.subset (A ∪ B) hx with hxA | hxB
  · exact Or.inl (hC.inter_subset Set.subset_union_left ⟨hx, hxA⟩)
  · exact Or.inr hxB

/-- Every Plott function satisfies symmetric path independence `C (A ∪ B) = C (C A ∪ C B)`. -/
theorem IsPlott.isSymmPathIndependent {C : Set α → Set α} (hC : IsPlott C) :
    IsSymmPathIndependent C := by
  intro A B
  have h1 := hC.isPathIndependent A B
  have h2 := hC.isPathIndependent.apply_union_right (C A) B
  exact h1.trans h2

/-- One-sided path independence implies consistency. -/
theorem IsPathIndependent.isConsistent {C : Set α → Set α} (hC : IsPathIndependent C) :
    IsConsistent C := by
  intro A B hCA hBA
  calc
    C A = C (A ∪ B) := by rw [Set.union_eq_left.mpr hBA]
    _ = C (C A ∪ B) := hC A B
    _ = C B := by rw [Set.union_eq_right.mpr hCA]

/-- A one-sided path-independent choice function is substitutable. -/
theorem IsPathIndependent.isSubstitutable {C : Set α → Set α} (hCc : IsChoiceFun C)
    (hCp : IsPathIndependent C) : IsSubstitutable C := by
  intro A B hAB x ⟨hxB, hxA⟩
  have hdecomp : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  have hmem : x ∈ C (C A ∪ (B \ A)) := by
    rw [← hCp A (B \ A), ← hdecomp]
    exact hxB
  rcases hCc (C A ∪ (B \ A)) hmem with hxCA | hxBA
  · exact hxCA
  · exact (hxBA.2 hxA).elim

/-- A symmetric path-independent choice function is substitutable. -/
theorem IsSymmPathIndependent.isSubstitutable {C : Set α → Set α} (hCc : IsChoiceFun C)
    (hCs : IsSymmPathIndependent C) : IsSubstitutable C := by
  intro A B hAB x ⟨hxB, hxA⟩
  have hdecomp : B = A ∪ (B \ A) := (Set.union_sdiff_cancel hAB).symm
  have hmem : x ∈ C (C A ∪ C (B \ A)) := by
    rw [← hCs A (B \ A), ← hdecomp]
    exact hxB
  rcases hCc (C A ∪ C (B \ A)) hmem with hxCA | hxCBA
  · exact hxCA
  · exact ((hCc (B \ A) hxCBA).2 hxA).elim

/-- A symmetric path-independent choice function satisfies consistency. -/
theorem IsSymmPathIndependent.isConsistent {C : Set α → Set α} (hCc : IsChoiceFun C)
    (hCs : IsSymmPathIndependent C) : IsConsistent C := by
  have hsub : IsSubstitutable C := hCs.isSubstitutable hCc
  intro A B hCA hBA
  have h1 : C A ⊆ C B := by
    have h := hsub hBA
    rwa [Set.inter_eq_left.mpr hCA] at h
  calc
    C A = C (A ∪ B) := by rw [Set.union_eq_left.mpr hBA]
    _ = C (C A ∪ C B) := hCs A B
    _ = C (C B) := by rw [Set.union_eq_right.mpr h1]
    _ = C B := hCs.idem hCc B

/-- **Plott's Path Independence Theorem** (one-sided form): `C` is a Plott function if and only
if `C` is a choice function satisfying `C (A ∪ B) = C (C A ∪ B)`. -/
theorem isPlott_iff_isPathIndependent {C : Set α → Set α} :
    IsPlott C ↔ IsChoiceFun C ∧ IsPathIndependent C :=
  ⟨fun h ↦ ⟨h.isChoiceFun, h.isPathIndependent⟩,
    fun ⟨hCc, hCp⟩ ↦ ⟨hCc, hCp.isConsistent, hCp.isSubstitutable hCc⟩⟩

/-- **Plott's Path Independence Theorem** (symmetric form): `C` is a Plott function if and only
if `C` is a choice function satisfying `C (A ∪ B) = C (C A ∪ C B)`. -/
theorem isPlott_iff_isSymmPathIndependent {C : Set α → Set α} :
    IsPlott C ↔ IsChoiceFun C ∧ IsSymmPathIndependent C :=
  ⟨fun h ↦ ⟨h.isChoiceFun, h.isSymmPathIndependent⟩,
    fun ⟨hCc, hCs⟩ ↦ ⟨hCc, hCs.isConsistent hCc, hCs.isSubstitutable hCc⟩⟩

/-- **Komornik–Komornik–Viauroux single-condition characterization** on sets: `C` is a Plott
function iff `C A ⊆ A` and `C A ⊆ B → C B ∩ A ⊆ C A` for all `A, B : Set α`. -/
theorem isPlott_iff_kkv {C : Set α → Set α} :
    IsPlott C ↔ IsChoiceFun C ∧ ∀ ⦃A B : Set α⦄, C A ⊆ B → C B ∩ A ⊆ C A := by
  constructor
  · intro hC
    refine ⟨hC.isChoiceFun, fun A B hAB ↦ ?_⟩
    have hsup : C (A ∪ B) ⊆ B := by
      intro x hx
      rcases hC.subset (A ∪ B) hx with hxA | hxB
      · exact hAB (hC.inter_subset Set.subset_union_left ⟨hx, hxA⟩)
      · exact hxB
    have heq : C B = C (A ∪ B) := (hC.eq_of_subset hsup Set.subset_union_right).symm
    rw [heq]
    exact hC.inter_subset Set.subset_union_left
  · rintro ⟨hCc, hkkv⟩
    refine ⟨hCc, ?_, fun A B hAB ↦ hkkv ((hCc A).trans hAB)⟩
    intro A B hCB hBA
    refine Set.Subset.antisymm ?_ ?_
    · have h := hkkv ((hCc B).trans hBA)
      rwa [Set.inter_eq_left.mpr hCB] at h
    · have h := hkkv hCB
      rwa [Set.inter_eq_left.mpr ((hCc B).trans hBA)] at h

/-- Finite indexed union path independence for Plott functions:
`C (⋃ i ∈ s, A i) = C (⋃ i ∈ s, C (A i))`. -/
theorem IsPlott.biUnion_finset {ι : Type*} {C : Set α → Set α} (hC : IsPlott C)
    (s : Finset ι) (A : ι → Set α) :
    C (⋃ i ∈ s, A i) = C (⋃ i ∈ s, C (A i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _has ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [hC.isSymmPathIndependent, ih, ← hC.isSymmPathIndependent]
    rw [hC.isSymmPathIndependent (C (A a)), hC.idem, ← hC.isSymmPathIndependent]

end Core

/-! ### Maximal-Element Choice Functions on Preorders -/

section MaximalChoice

/-- The choice operator on a type `P` equipped with `≤` selecting the `≤`-maximal elements of
each subset `A : Set P`. -/
def maximalChoice (P : Type*) [LE P] (A : Set P) : Set P :=
  {x : P | Maximal (· ∈ A) x}

/-- Definitional equality for `PaperLib.Order.SetChoice.maximalChoice`. -/
lemma maximalChoice_def (P : Type*) [LE P] (A : Set P) :
    maximalChoice P A = {x : P | Maximal (· ∈ A) x} := by
  rfl

/-- Membership characterization for `PaperLib.Order.SetChoice.maximalChoice`. -/
@[simp, grind =]
lemma mem_maximalChoice_iff {P : Type*} [LE P] {A : Set P} {x : P} :
    x ∈ maximalChoice P A ↔ Maximal (· ∈ A) x :=
  Iff.rfl

/-- `maximalChoice P` is always a choice function on `Set P`. -/
theorem isChoiceFun_maximalChoice (P : Type*) [LE P] : IsChoiceFun (maximalChoice P) :=
  fun _ _ hx ↦ hx.prop

/-- `maximalChoice P` is always substitutable on `Set P`. -/
theorem isSubstitutable_maximalChoice (P : Type*) [LE P] :
    IsSubstitutable (maximalChoice P) :=
  fun _ _ hAB _ ⟨hxB, hxA⟩ ↦ ⟨hxA, fun _ hy hxy ↦ hxB.2 (hAB hy) hxy⟩

/-- On any preorder satisfying `WellFoundedGT`, `maximalChoice P` satisfies consistency. -/
theorem isConsistent_maximalChoice (P : Type*) [Preorder P] [WellFoundedGT P] :
    IsConsistent (maximalChoice P) := by
  intro A B hmaxA hBA
  refine Set.Subset.antisymm ?_ ?_
  · have h := isSubstitutable_maximalChoice P hBA
    rwa [Set.inter_eq_left.mpr hmaxA] at h
  · intro x hxB
    refine ⟨hBA hxB.1, fun y hyA hxy ↦ ?_⟩
    obtain ⟨z, hyz, hzmax⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ A) y hyA
    have hzB : z ∈ B := hmaxA hzmax
    exact hyz.trans (hxB.2 hzB (hxy.trans hyz))

/-- On any preorder satisfying `WellFoundedGT`, `maximalChoice P` is a Plott function. -/
theorem isPlott_maximalChoice (P : Type*) [Preorder P] [WellFoundedGT P] :
    IsPlott (maximalChoice P) :=
  ⟨isChoiceFun_maximalChoice P, isConsistent_maximalChoice P, isSubstitutable_maximalChoice P⟩

/-- On any finite preorder, `maximalChoice P` is a Plott function. -/
theorem isPlott_maximalChoice_of_finite (P : Type*) [Preorder P] [Finite P] :
    IsPlott (maximalChoice P) := by
  refine ⟨isChoiceFun_maximalChoice P, fun A B hmaxA hBA ↦ ?_, isSubstitutable_maximalChoice P⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro x hxA
    exact ⟨hmaxA hxA, fun y hyB hxy ↦ hxA.2 (hBA hyB) hxy⟩
  · intro x hxB
    refine ⟨hBA hxB.1, fun y hyA hxy ↦ ?_⟩
    obtain ⟨z, hyz, hzmax⟩ := (Set.toFinite A).exists_le_maximal hyA
    have hzB : z ∈ B := hmaxA hzmax
    exact hyz.trans (hxB.2 hzB (hxy.trans hyz))

/-- Sharpness witness: on `ℕ` (without `WellFoundedGT`), `maximalChoice ℕ` fails consistency. -/
theorem not_isConsistent_maximalChoice_nat : ¬ IsConsistent (maximalChoice ℕ) := by
  intro hcon
  have hmax_univ : maximalChoice ℕ Set.univ = ∅ := by
    ext n
    simp only [mem_maximalChoice_iff, Set.mem_univ, Maximal, true_imp_iff, Set.mem_empty_iff_false,
      iff_false, true_and, not_forall, not_le]
    exact ⟨n + 1, Nat.le_succ n, Nat.lt_succ_self n⟩
  have hsub : maximalChoice ℕ Set.univ ⊆ ({0} : Set ℕ) := by
    rw [hmax_univ]
    exact Set.empty_subset _
  have heq := hcon hsub (Set.subset_univ {0})
  have h0 : (0 : ℕ) ∈ maximalChoice ℕ {0} :=
    ⟨Set.mem_singleton 0, fun y hy _ ↦ hy ▸ le_rfl⟩
  rw [← heq, hmax_univ] at h0
  exact h0

end MaximalChoice

/-! ### Bridges to `PaperLib.Order.ChoiceFunction` and `PaperLib.Finset.IsCoViolatorOp` -/

section Bridges

/-- For any discrete relation `≤` on `P` (meaning `x ≤ y → x = y`), `LowerSet P` is
order-isomorphic to `Set P`. -/
def discreteLowerSetEquiv (P : Type*) [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y) :
    LowerSet P ≃o Set P where
  toFun L := (L : Set P)
  invFun S := ⟨S, fun _ _ hxy hy ↦ (hdisc hxy) ▸ hy⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Forward evaluation of `discreteLowerSetEquiv`. -/
@[simp]
lemma discreteLowerSetEquiv_apply {P : Type*} [LE P]
    (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y) (L : LowerSet P) :
    discreteLowerSetEquiv P hdisc L = (L : Set P) := by
  rfl

/-- Coercion of `(discreteLowerSetEquiv P hdisc).symm S` back to `Set P` equals `S`. -/
@[simp]
lemma coe_discreteLowerSetEquiv_symm {P : Type*} [LE P]
    (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y) (S : Set P) :
    (((discreteLowerSetEquiv P hdisc).symm S : LowerSet P) : Set P) = S := by
  rfl

/-- Lift a set choice function `C : Set P → Set P` on a discrete order `P` to a
`PaperLib.Order.ChoiceFunction P`. -/
def ofSetChoice {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    {C : Set P → Set P} (hC : IsChoiceFun C) : PaperLib.Order.ChoiceFunction P where
  toFun L := (discreteLowerSetEquiv P hdisc).symm (C (L : Set P))
  choice_le' L _ hx := hC.subset (L : Set P) hx

/-- Definitional presentation of `PaperLib.Order.SetChoice.ofSetChoice`. -/
lemma ofSetChoice_def {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    {C : Set P → Set P} (hC : IsChoiceFun C) :
    ofSetChoice hdisc hC =
      ⟨fun L ↦ (discreteLowerSetEquiv P hdisc).symm (C (L : Set P)), fun L _ hx ↦ by
        rw [coe_discreteLowerSetEquiv_symm] at hx
        exact hC.subset (L : Set P) hx⟩ := by
  rfl

/-- Evaluation of `PaperLib.Order.SetChoice.ofSetChoice` on a lower set `L`. -/
@[simp]
lemma ofSetChoice_apply {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    {C : Set P → Set P} (hC : IsChoiceFun C) (L : LowerSet P) :
    ((ofSetChoice hdisc hC L : LowerSet P) : Set P) = C (L : Set P) := by
  rfl

/-- Project a `PaperLib.Order.ChoiceFunction P` on a discrete order `P` to a set operator
`Set P → Set P`. -/
def toSetChoice {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    (f : PaperLib.Order.ChoiceFunction P) (A : Set P) : Set P :=
  (f ((discreteLowerSetEquiv P hdisc).symm A) : Set P)

/-- Definitional presentation of `PaperLib.Order.SetChoice.toSetChoice`. -/
lemma toSetChoice_def {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    (f : PaperLib.Order.ChoiceFunction P) :
    toSetChoice hdisc f = fun A ↦ (f ((discreteLowerSetEquiv P hdisc).symm A) : Set P) := by
  rfl

/-- Evaluation of `PaperLib.Order.SetChoice.toSetChoice` on a subset `A : Set P`. -/
lemma toSetChoice_apply {P : Type*} [LE P] (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y)
    (f : PaperLib.Order.ChoiceFunction P) (A : Set P) :
    toSetChoice hdisc f A = (f ((discreteLowerSetEquiv P hdisc).symm A) : Set P) := by
  rfl

/-- For a discrete order `P`, a set choice function `C` is Plott if and only if its lifted
`PaperLib.Order.ChoiceFunction` `ofSetChoice hdisc hC` is conservative. -/
theorem isConservative_ofSetChoice_iff {P : Type*} [LE P]
    (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y) {C : Set P → Set P} (hC : IsChoiceFun C) :
    (ofSetChoice hdisc hC).IsConservative ↔ IsPlott C := by
  let e := discreteLowerSetEquiv P hdisc
  rw [PaperLib.Order.ChoiceFunction.isConservative_iff,
    PaperLib.Order.ChoiceFunction.isHereditary_iff,
    PaperLib.Order.ChoiceFunction.isOutcast_iff,
    isPlott_iff, isSubstitutable_iff, isConsistent_iff]
  constructor
  · rintro ⟨hHer, hOut⟩
    refine ⟨hC, fun A B hCA hBA ↦ ?_, fun A B hAB ↦ ?_⟩
    · have h := hOut (A := e.symm B) (B := e.symm A) hCA hBA
      exact (congr_arg (fun L : LowerSet P ↦ (L : Set P)) h).symm
    · exact hHer (A := e.symm A) (B := e.symm B) hAB
  · rintro ⟨_, hCon, hSub⟩
    refine ⟨fun A B hAB ↦ hSub (A := (A : Set P)) (B := (B : Set P)) hAB, fun A B hCB hAB ↦ ?_⟩
    exact SetLike.coe_injective (hCon (A := (B : Set P)) (B := (A : Set P)) hCB hAB).symm

/-- For a discrete order `P`, `toSetChoice hdisc f` is a Plott function if and only if
`f : PaperLib.Order.ChoiceFunction P` is conservative. -/
theorem isPlott_toSetChoice_iff {P : Type*} [LE P]
    (hdisc : ∀ ⦃x y : P⦄, x ≤ y → x = y) (f : PaperLib.Order.ChoiceFunction P) :
    IsPlott (toSetChoice hdisc f) ↔ f.IsConservative := by
  let e := discreteLowerSetEquiv P hdisc
  have hCc : IsChoiceFun (toSetChoice hdisc f) := fun A ↦ f.choice_subset (e.symm A)
  have hof : ofSetChoice hdisc hCc = f := by
    ext L x
    change x ∈ f (e.symm (L : Set P)) ↔ x ∈ f L
    have heq : e.symm (L : Set P) = L := e.symm_apply_apply L
    rw [heq]
  rw [← isConservative_ofSetChoice_iff hdisc hCc, hof]

/-- Restriction of a set operator `C : Set α → Set α` to finite sets `Finset α` via filtering. -/
noncomputable def finsetRestrict {α : Type*} (C : Set α → Set α) (A : Finset α) : Finset α :=
  let _ := Classical.propDecidable
  A.filter fun x ↦ x ∈ C (A : Set α)

/-- Definitional presentation of `PaperLib.Order.SetChoice.finsetRestrict`. -/
lemma finsetRestrict_def {α : Type*} (C : Set α → Set α) :
    finsetRestrict C =
      fun A : Finset α ↦ let _ := Classical.propDecidable; A.filter fun x ↦ x ∈ C (A : Set α) := by
  rfl

/-- Membership criterion for `PaperLib.Order.SetChoice.finsetRestrict`. -/
@[simp, grind =]
lemma mem_finsetRestrict_iff {α : Type*} {C : Set α → Set α} {A : Finset α} {x : α} :
    x ∈ finsetRestrict C A ↔ x ∈ A ∧ x ∈ C (A : Set α) := by
  classical
  simp [finsetRestrict]

/-- If `C : Set α → Set α` is a consistent choice function, then `finsetRestrict C` is a
co-violator operator `PaperLib.Finset.IsCoViolatorOp E` on every finite ground set
`E : Finset α`. -/
theorem isCoViolatorOp_finsetRestrict {α : Type*} (E : Finset α) {C : Set α → Set α}
    (hCc : IsChoiceFun C) (hCo : IsConsistent C) :
    PaperLib.Finset.IsCoViolatorOp E (finsetRestrict C) := by
  refine PaperLib.Finset.isCoViolatorOp_iff.mpr
    ⟨fun A _ x hx ↦ (mem_finsetRestrict_iff.mp hx).1, ?_⟩
  intro A B _ hAB hBA
  have hsub1 : C (A : Set α) ⊆ (B : Set α) := fun x hx ↦ by
    have hxA : x ∈ A := hCc.subset (A : Set α) hx
    have hxR : x ∈ finsetRestrict C A := mem_finsetRestrict_iff.mpr ⟨hxA, hx⟩
    exact hAB hxR
  have heq : C (A : Set α) = C (B : Set α) := hCo.eq_of_subset hsub1 hBA
  ext x
  simp only [mem_finsetRestrict_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨hsub1 hx, heq ▸ hx⟩, fun ⟨_, hx⟩ ↦ ⟨hBA (hCc.subset _ hx), heq.symm ▸ hx⟩⟩

end Bridges

end PaperLib.Order.SetChoice

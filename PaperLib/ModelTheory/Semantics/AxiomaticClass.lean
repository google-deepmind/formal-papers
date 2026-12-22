/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.AbstractLogic.Defs
public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.ModelTheory.Saturation.Frayne

import Mathlib.ModelTheory.Skolem
import PaperLib.ModelTheory.Semantics.Locality

/-!
# Axiomatic Classes (`EC_Δ`) and the Frayne–Morel–Scott Theorem

This module formalizes axiomatic classes (`IsAxiomaticClass`, i.e., classes of first-order
structures defined by a theory `T : L.Theory`), their semantic closure properties under
isomorphisms, ultraproducts, and elementary substructures (including empty-structure semantics),
the Frayne–Morel–Scott characterization theorem, and concrete positive, separation, and sharpness
witnesses, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FirstOrder.Language.IsAxiomaticClass`: predicate characterizing axiomatic classes (`EC_Δ`) of
  `L`-structures in `Type w`.
* `FirstOrder.Language.ClosedUnderEquiv`,
  `FirstOrder.Language.ClosedUnderNonemptyUltraproduct`,
  `FirstOrder.Language.ClosedUnderUltraproduct`,
  `FirstOrder.Language.ClosedUnderElementarySubstructure`: semantic closure predicates.
* `FirstOrder.Language.Equiv.ofIsEmpty`,
  `FirstOrder.Language.Equiv.ofIsEmptyOfElementarilyEquivalent`: `L`-isomorphisms between empty
  structures.
* `FirstOrder.Language.ElementaryEmbedding.equivElemRange`: canonical `L`-isomorphism between the
  domain of an elementary embedding and its elementary range substructure.

## Main results

* `FirstOrder.Language.Ultraproduct.isEmpty_of_exists_isEmpty`,
  `FirstOrder.Language.Ultraproduct.sentence_realize_of_isEmpty`: empty-fiber ultraproduct
  collapse and Łoś's theorem for uniformly empty families.
* `FirstOrder.Language.IsAxiomaticClass.closedUnderEquiv`,
  `FirstOrder.Language.IsAxiomaticClass.closedUnderUltraproduct`,
  `FirstOrder.Language.IsAxiomaticClass.closedUnderNonemptyUltraproduct`,
  `FirstOrder.Language.IsAxiomaticClass.closedUnderRawUltraproduct`,
  `FirstOrder.Language.IsAxiomaticClass.closedUnderElementarySubstructure`: necessity of semantic
  closure conditions for axiomatic classes.
* `FirstOrder.Language.isAxiomaticClass_iff_closed`,
  `FirstOrder.Language.isAxiomaticClass_iff_closed'`,
  `FirstOrder.Language.isAxiomaticClass_iff_closed_of_nonempty`,
  `FirstOrder.Language.isAxiomaticClass_iff_closed_of_isEmpty_relations_zero`: the
  Frayne–Morel–Scott characterization of axiomatic classes.
* `FirstOrder.Language.isAxiomaticClass_models_lattice`,
  `FirstOrder.Language.isAxiomaticClass_infinite_pemptyLanguage`,
  `FirstOrder.Language.not_isElementaryClass_firstOrder_infinite_pemptyLanguage`,
  `FirstOrder.Language.not_closedUnderNonemptyUltraproduct_finite_pemptyLanguage`,
  `FirstOrder.Language.not_isAxiomaticClass_finite_pemptyLanguage`,
  `FirstOrder.Language.not_closedUnderElementarySubstructure_uncountable_pemptyLanguage`,
  `FirstOrder.Language.not_isAxiomaticClass_uncountable_pemptyLanguage`,
  `FirstOrder.Language.exists_isAxiomaticClass_not_closedUnderMixedProduct`,
  `FirstOrder.Language.exists_closedNonemptyUltraproduct_not_isAxiomaticClass`: positive,
  separation (`EC ⊊ EC_Δ`), and sharpness witnesses.

## Implementation notes

In Mathlib, `(U : Filter I).Product M` has an empty carrier whenever any single fiber `M i` is
empty, whereas `0`-ary relation symbols are evaluated `U`-almost everywhere. Consequently, mixed
empty and nonempty fibers can violate Łoś's theorem when `L.Relations 0` is nonempty (witnessed by
`exists_isAxiomaticClass_not_closedUnderMixedProduct`), so `ClosedUnderUltraproduct` separates
uniformly nonempty and uniformly empty families.

## References

* T. Frayne, A. Morel, and D. Scott, *Reduced direct products*, Fund. Math. **51** (1962), no. 3,
  195–228, doi:10.4064/fm-51-3-195-228.
* J. Łoś, *Quelques remarques, théorèmes et problèmes sur les classes définissables d'algèbres*,
  Mathematical Interpretation of Formal Systems, North-Holland, 1955, 98–113,
  doi:10.1016/s0049-237x(09)70306-4.
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics, vol. 73, North-Holland, 1990, doi:10.1016/s0049-237x(08)x7004-1.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993, ISBN 978-0-521-30442-9,
  doi:10.1017/cbo9780511551574.
* [W. Hodges, *A Shorter Model Theory*][Hodges97], Cambridge University Press, 1997,
  ISBN 0-521-58713-1.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler], Lecture Notes in Logic,
  Cambridge University Press, 2012, doi:10.1017/cbo9781139015417.
* Christian Herrmann, Dale R. Worley, *S-Glued sums of lattices*, arXiv:2409.10738 (2024)
  (source licensed under CC BY 4.0).

## Tags

model theory, axiomatic class, ultraproduct, Frayne-Morel-Scott theorem, elementary substructure
-/

public section

open Cardinal Filter FirstOrder

namespace FirstOrder.Language

universe u v w

/-! ### 1. Axiomatic Classes (`EC_Δ`) and Semantic Closure Predicates -/

section Definitions

variable (L : Language.{u, v}) (K : ∀ (M : Type w) [L.Structure M], Prop)

/-- A class `K` of `L`-structures in `Type w` is *axiomatic* (`EC_Δ`) if there exists a theory
`T : L.Theory` whose models in `Type w` are precisely the members of `K`. -/
def IsAxiomaticClass : Prop :=
  ∃ T : L.Theory, ∀ (M : Type w) [L.Structure M], K M ↔ M ⊨ T

/-- Definitional unfolding of `FirstOrder.Language.IsAxiomaticClass`. -/
theorem isAxiomaticClass_def :
    L.IsAxiomaticClass K =
      ∃ T : L.Theory, ∀ (M : Type w) [L.Structure M], K M ↔ M ⊨ T := by
  rfl

/-- Characterization of `FirstOrder.Language.IsAxiomaticClass` via an axiomatizing theory. -/
theorem isAxiomaticClass_iff :
    L.IsAxiomaticClass K ↔
      ∃ T : L.Theory, ∀ (M : Type w) [L.Structure M], K M ↔ M ⊨ T :=
  Iff.rfl

/-- A class `K` of `L`-structures in `Type w` is *closed under isomorphism* if whenever
`M ≃[L] N` and `K M`, we also have `K N`. -/
def ClosedUnderEquiv : Prop :=
  ∀ {M N : Type w} [L.Structure M] [L.Structure N], Nonempty (M ≃[L] N) → K M → K N

/-- Definitional unfolding of `FirstOrder.Language.ClosedUnderEquiv`. -/
theorem closedUnderEquiv_def :
    L.ClosedUnderEquiv K =
      (∀ {M N : Type w} [L.Structure M] [L.Structure N],
        Nonempty (M ≃[L] N) → K M → K N) := by
  rfl

/-- Characterization of `FirstOrder.Language.ClosedUnderEquiv`. -/
theorem closedUnderEquiv_iff :
    L.ClosedUnderEquiv K ↔
      ∀ {M N : Type w} [L.Structure M] [L.Structure N], Nonempty (M ≃[L] N) → K M → K N :=
  Iff.rfl

/-- A class `K` of `L`-structures in `Type w` is *closed under ultraproducts of nonempty
structures* if every ultraproduct `(U : Filter I).Product M` of nonempty `K`-structures in
`Type w` belongs to `K`. -/
def ClosedUnderNonemptyUltraproduct : Prop :=
  ∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
    (∀ i, K (M i)) → K ((U : Filter I).Product M)

/-- Definitional unfolding of `FirstOrder.Language.ClosedUnderNonemptyUltraproduct`. -/
theorem closedUnderNonemptyUltraproduct_def :
    L.ClosedUnderNonemptyUltraproduct K =
      (∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w)
        [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
        (∀ i, K (M i)) → K ((U : Filter I).Product M)) := by
  rfl

/-- Characterization of `FirstOrder.Language.ClosedUnderNonemptyUltraproduct`. -/
theorem closedUnderNonemptyUltraproduct_iff :
    L.ClosedUnderNonemptyUltraproduct K ↔
      ∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w)
        [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
        (∀ i, K (M i)) → K ((U : Filter I).Product M) :=
  Iff.rfl

/-- A class `K` of `L`-structures in `Type w` is *closed under ultraproducts* if every
uniformly nonempty or uniformly empty ultraproduct `(U : Filter I).Product M` of `K`-structures
in `Type w` belongs to `K`. (Because Mathlib's `Filter.Product` has empty carrier whenever any
single fiber is empty while `0`-ary relations evaluate along the ultrafilter, mixed empty and
nonempty fibers violate Łoś's theorem for `0`-ary relation symbols.) -/
def ClosedUnderUltraproduct : Prop :=
  ∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w) [∀ i, L.Structure (M i)],
    ((∀ i, Nonempty (M i)) ∨ (∀ i, IsEmpty (M i))) →
    (∀ i, K (M i)) → K ((U : Filter I).Product M)

/-- Definitional unfolding of `FirstOrder.Language.ClosedUnderUltraproduct`. -/
theorem closedUnderUltraproduct_def :
    L.ClosedUnderUltraproduct K =
      (∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w) [∀ i, L.Structure (M i)],
        ((∀ i, Nonempty (M i)) ∨ (∀ i, IsEmpty (M i))) →
        (∀ i, K (M i)) → K ((U : Filter I).Product M)) := by
  rfl

/-- Characterization of `FirstOrder.Language.ClosedUnderUltraproduct`. -/
theorem closedUnderUltraproduct_iff :
    L.ClosedUnderUltraproduct K ↔
      ∀ {I : Type w} (U : Ultrafilter I) (M : I → Type w) [∀ i, L.Structure (M i)],
        ((∀ i, Nonempty (M i)) ∨ (∀ i, IsEmpty (M i))) →
        (∀ i, K (M i)) → K ((U : Filter I).Product M) :=
  Iff.rfl

/-- A class `K` of `L`-structures in `Type w` is *closed under elementary substructures* if every
elementary substructure `S` of a structure `M` in `K` also belongs to `K`. -/
def ClosedUnderElementarySubstructure : Prop :=
  ∀ {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M), K M → K S

/-- Definitional unfolding of `FirstOrder.Language.ClosedUnderElementarySubstructure`. -/
theorem closedUnderElementarySubstructure_def :
    L.ClosedUnderElementarySubstructure K =
      (∀ {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M), K M → K S) := by
  rfl

/-- Characterization of `FirstOrder.Language.ClosedUnderElementarySubstructure`. -/
theorem closedUnderElementarySubstructure_iff :
    L.ClosedUnderElementarySubstructure K ↔
      ∀ {M : Type w} [L.Structure M] (S : L.ElementarySubstructure M), K M → K S :=
  Iff.rfl

end Definitions

section ClosureAPI

variable {L : Language.{u, v}} {K : ∀ (M : Type w) [L.Structure M], Prop}

/-- The model class of any theory `T : L.Theory` is axiomatic. -/
theorem isAxiomaticClass_model (L : Language.{u, v}) (T : L.Theory) :
    L.IsAxiomaticClass (fun (M : Type w) _ ↦ M ⊨ T) :=
  ⟨T, fun _ _ ↦ Iff.rfl⟩

/-- Every first-order elementary class (`EC`) is axiomatic (`EC_Δ`), via its singleton theory. -/
theorem IsAxiomaticClass.of_isElementaryClass
    (hK : (AbstractLogic.firstOrder.{u, v, w}).IsElementaryClass (L := L) K) :
    L.IsAxiomaticClass K := by
  obtain ⟨φ, hφ⟩ := hK
  let φ' : L.Sentence := φ
  refine ⟨{φ'}, fun M _ ↦ ?_⟩
  have hM : K M ↔ M ⊨ φ' := (hφ M).trans (AbstractLogic.firstOrder_realize M φ')
  exact hM.trans (Theory.model_singleton_iff (M := M) (φ := φ')).symm

/-- Applying `ClosedUnderEquiv` forward along an explicit isomorphism `e : M ≃[L] N`. -/
theorem ClosedUnderEquiv.mp (hK : L.ClosedUnderEquiv K) {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (hM : K M) : K N :=
  hK ⟨e⟩ hM

/-- A class closed under isomorphism is invariant along any `e : M ≃[L] N`. -/
theorem ClosedUnderEquiv.iff (hK : L.ClosedUnderEquiv K) {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) : K M ↔ K N :=
  ⟨ClosedUnderEquiv.mp hK e, ClosedUnderEquiv.mp hK e.symm⟩

/-- `ClosedUnderUltraproduct` implies `ClosedUnderNonemptyUltraproduct`. -/
theorem ClosedUnderUltraproduct.closedUnderNonemptyUltraproduct
    (hK : L.ClosedUnderUltraproduct K) :
    L.ClosedUnderNonemptyUltraproduct K := by
  intro I U M _ _ hM
  exact hK U M (Or.inl inferInstance) hM

/-- Applying `ClosedUnderUltraproduct` to a family of nonempty structures. -/
theorem ClosedUnderUltraproduct.of_nonempty (hK : L.ClosedUnderUltraproduct K)
    {I : Type w} (U : Ultrafilter I) (M : I → Type w)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (hM : ∀ i, K (M i)) : K ((U : Filter I).Product M) :=
  hK U M (Or.inl inferInstance) hM

/-- Applying `ClosedUnderUltraproduct` to a family of empty structures. -/
theorem ClosedUnderUltraproduct.of_isEmpty (hK : L.ClosedUnderUltraproduct K)
    {I : Type w} (U : Ultrafilter I) (M : I → Type w)
    [∀ i, L.Structure (M i)] [∀ i, IsEmpty (M i)]
    (hM : ∀ i, K (M i)) : K ((U : Filter I).Product M) :=
  hK U M (Or.inr inferInstance) hM

/-- Closure under ultraproducts implies closure under ultrapowers over index types in `Type w`,
for both empty and nonempty structures. -/
theorem ClosedUnderUltraproduct.ultrapower (hK : L.ClosedUnderUltraproduct K)
    {I : Type w} (U : Ultrafilter I) (M : Type w) [L.Structure M] (hM : K M) :
    K (Ultrapower U M) := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact hK U (fun _ ↦ M) (Or.inr fun _ ↦ hE) fun _ ↦ hM
  · exact hK U (fun _ ↦ M) (Or.inl fun _ ↦ hNE) fun _ ↦ hM

end ClosureAPI

/-! ### 2. Empty-Fiber Ultraproduct Semantics, Empty Equivalences, and Elementary Ranges -/

namespace Ultraproduct

/-- If some fiber `M i` is empty, then the Mathlib ultraproduct `(U : Filter I).Product M` is
empty. -/
theorem isEmpty_of_exists_isEmpty {I : Type*} (U : Ultrafilter I) (M : I → Type*)
    (h : ∃ i, IsEmpty (M i)) : IsEmpty ((U : Filter I).Product M) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨fun x ↦ Quotient.inductionOn x (fun f ↦ hi.false (f i))⟩

private lemma boundedFormula_realize_of_isEmpty {L : Language.{u, v}} {I : Type*}
    (U : Ultrafilter I) (M : I → Type*) [∀ i, L.Structure (M i)]
    (hE : ∀ i, IsEmpty (M i)) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (v : Empty → (U : Filter I).Product M) (xs : Fin n → (U : Filter I).Product M)
    (vs : ∀ i, Empty → M i) (ys : ∀ i, Fin n → M i) :
    φ.Realize v xs ↔ ∀ᶠ i in U, φ.Realize (vs i) (ys i) := by
  obtain ⟨i₀⟩ := (U.nonempty_of_mem univ_mem).nonempty
  have hEP : IsEmpty ((U : Filter I).Product M) := isEmpty_of_exists_isEmpty U M ⟨i₀, hE i₀⟩
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, eventually_const]
  | equal t₁ _ => exact isEmptyElim (t₁.realize (Sum.elim v xs))
  | @rel _ l R ts =>
    cases l with
    | zero =>
      simp only [BoundedFormula.Realize]
      let f : Fin 0 → ∀ i, M i := finZeroElim
      have hP : (fun k : Fin 0 ↦ (ts k).realize (Sum.elim v xs)) =
          fun k ↦ (f k : (U : Filter I).Product M) :=
        Subsingleton.elim _ _
      rw [hP]
      refine (relMap_quotient_mk' ((U : Filter I).productSetoid M) R f).trans ?_
      refine eventually_congr (Eventually.of_forall fun i ↦ Iff.of_eq ?_)
      exact congrArg (Structure.RelMap R) (Subsingleton.elim _ _)
    | succ _ =>
      exact isEmptyElim ((ts 0).realize (Sum.elim v xs))
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize, ih₁ xs ys, ih₂ xs ys]
    rw [Ultrafilter.eventually_imp]
  | all _ _ =>
    simp only [BoundedFormula.Realize]
    refine ⟨fun _ ↦ Eventually.of_forall fun i x ↦ (hE i).elim x,
      fun _ x ↦ hEP.elim x⟩

/-- **Łoś's Theorem for Empty Fibers**: When every fiber `M i` is empty, a sentence `φ` holds in
`(U : Filter I).Product M` if and only if it holds for `U`-almost all fibers `M i`. -/
theorem sentence_realize_of_isEmpty {L : Language.{u, v}} {I : Type*} (U : Ultrafilter I)
    (M : I → Type*) [∀ i, L.Structure (M i)] (hE : ∀ i, IsEmpty (M i)) (φ : L.Sentence) :
    (U : Filter I).Product M ⊨ φ ↔ ∀ᶠ i in U, M i ⊨ φ :=
  boundedFormula_realize_of_isEmpty U M hE φ default default (fun _ ↦ default) (fun _ ↦ default)

end Ultraproduct

namespace Equiv

/-- Two elementarily equivalent empty `L`-structures are `L`-isomorphic. -/
@[expose] def ofIsEmptyOfElementarilyEquivalent {L : Language.{u, v}} (M N : Type*)
    [L.Structure M] [L.Structure N] [IsEmpty M] [IsEmpty N] (hMN : M ≅[L] N) :
    M ≃[L] N where
  toFun := isEmptyElim
  invFun := isEmptyElim
  left_inv := isEmptyElim
  right_inv := isEmptyElim
  map_fun' {n} f xs := by
    cases n with
    | zero => exact isEmptyElim (Structure.funMap f xs : M)
    | succ _ => exact isEmptyElim (xs 0)
  map_rel' {n} R xs := by
    cases n with
    | zero =>
      have hM : Structure.RelMap (M := M) R xs ↔ M ⊨ R.formula finZeroElim := by
        rw [Sentence.Realize, Formula.realize_rel]
        exact Iff.of_eq (congrArg (Structure.RelMap R) (Subsingleton.elim _ _))
      have hN : Structure.RelMap (M := N) R ((isEmptyElim : M → N) ∘ xs) ↔
          N ⊨ R.formula finZeroElim := by
        rw [Sentence.Realize, Formula.realize_rel]
        exact Iff.of_eq (congrArg (Structure.RelMap R) (Subsingleton.elim _ _))
      exact hN.trans ((hMN.realize_sentence (R.formula finZeroElim)).symm.trans hM.symm)
    | succ _ => exact isEmptyElim (xs 0)

/-- When `L` has no `0`-ary relation symbols, any two empty `L`-structures are `L`-isomorphic. -/
@[expose] def ofIsEmpty {L : Language.{u, v}} [IsEmpty (L.Relations 0)] (M N : Type*)
    [L.Structure M] [L.Structure N] [IsEmpty M] [IsEmpty N] : M ≃[L] N where
  toFun := isEmptyElim
  invFun := isEmptyElim
  left_inv := isEmptyElim
  right_inv := isEmptyElim
  map_fun' {n} f xs := by
    cases n with
    | zero => exact isEmptyElim (Structure.funMap f xs : M)
    | succ _ => exact isEmptyElim (xs 0)
  map_rel' {n} R xs := by
    cases n with
    | zero => exact isEmptyElim R
    | succ _ => exact isEmptyElim (xs 0)

end Equiv

namespace ElementaryEmbedding

/-- Canonical `L`-isomorphism between the domain `M` of an elementary embedding
`f : M ↪ₑ[L] N` and its elementary range substructure `f.elemRange`. -/
noncomputable def equivElemRange {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) :
    M ≃[L] f.elemRange :=
  f.toEmbedding.equivRange

/-- Evaluating `f.equivElemRange` on `x` yields the subtype of `f x` in `f.elemRange`. -/
@[simp, grind =]
theorem equivElemRange_apply {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) (x : M) :
    (f.equivElemRange x : N) = f x :=
  Embedding.equivRange_apply f.toEmbedding x

end ElementaryEmbedding

/-! ### 3. Necessity of Closure Conditions -/

section Necessity

variable {L : Language.{u, v}} {K : ∀ (M : Type w) [L.Structure M], Prop}

/-- Every axiomatic class is closed under `L`-isomorphisms. -/
theorem IsAxiomaticClass.closedUnderEquiv (hK : L.IsAxiomaticClass K) :
    L.ClosedUnderEquiv K := by
  obtain ⟨T, hT⟩ := hK
  intro M N _ _ ⟨e⟩ hM
  rw [hT N]
  have : M ⊨ T := (hT M).mp hM
  exact StrongHomClass.theory_model e

/-- Every axiomatic class is closed under uniformly nonempty or uniformly empty ultraproducts. -/
theorem IsAxiomaticClass.closedUnderUltraproduct (hK : L.IsAxiomaticClass K) :
    L.ClosedUnderUltraproduct K := by
  obtain ⟨T, hT⟩ := hK
  intro I U M _ hDisj hM
  rw [hT ((U : Filter I).Product M), Theory.model_iff]
  intro φ hφ
  have hfib : ∀ i, M i ⊨ φ := fun i ↦ ((hT (M i)).mp (hM i)).realize_of_mem φ hφ
  rcases hDisj with hNE | hE
  · exact (Ultraproduct.sentence_realize (M := M) (u := U) φ).mpr (Eventually.of_forall hfib)
  · exact (Ultraproduct.sentence_realize_of_isEmpty U M hE φ).mpr (Eventually.of_forall hfib)

/-- Every axiomatic class is closed under ultraproducts of nonempty structures. -/
theorem IsAxiomaticClass.closedUnderNonemptyUltraproduct (hK : L.IsAxiomaticClass K) :
    L.ClosedUnderNonemptyUltraproduct K :=
  ClosedUnderUltraproduct.closedUnderNonemptyUltraproduct hK.closedUnderUltraproduct

/-- When `L` has no `0`-ary relation symbols, every axiomatic class is closed under arbitrary
Mathlib `Filter.Product` ultraproducts without nonemptiness or uniformity hypotheses. -/
theorem IsAxiomaticClass.closedUnderRawUltraproduct [IsEmpty (L.Relations 0)]
    (hK : L.IsAxiomaticClass K) {I : Type w} (U : Ultrafilter I) (M : I → Type w)
    [∀ i, L.Structure (M i)] (hM : ∀ i, K (M i)) :
    K ((U : Filter I).Product M) := by
  by_cases hNE : ∀ i, Nonempty (M i)
  · exact ClosedUnderUltraproduct.of_nonempty hK.closedUnderUltraproduct U M hM
  · push Not at hNE
    obtain ⟨i₀, hi₀⟩ := hNE
    have hEP : IsEmpty ((U : Filter I).Product M) :=
      Ultraproduct.isEmpty_of_exists_isEmpty U M ⟨i₀, hi₀⟩
    exact ClosedUnderEquiv.mp hK.closedUnderEquiv
      (Equiv.ofIsEmpty (M i₀) ((U : Filter I).Product M)) (hM i₀)

/-- Every axiomatic class is closed under elementary substructures. -/
theorem IsAxiomaticClass.closedUnderElementarySubstructure (hK : L.IsAxiomaticClass K) :
    L.ClosedUnderElementarySubstructure K := by
  obtain ⟨T, hT⟩ := hK
  intro M _ S hM
  rw [hT S]
  have : M ⊨ T := (hT M).mp hM
  exact ElementarySubstructure.theory_model

end Necessity

/-! ### 4. The Frayne–Morel–Scott Theorem -/

section FrayneMorelScott

private abbrev ModelFinset (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  ULift.{max u v w, max u v} {Φ : Finset L.Sentence // ∀ φ ∈ Φ, M ⊨ φ}

private noncomputable def finsetConj {L : Language.{u, v}} (Φ : Finset L.Sentence) : L.Sentence :=
  Φ.toList.foldr (· ⊓ ·) ⊤

private lemma realize_finsetConj {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (Φ : Finset L.Sentence) : M ⊨ finsetConj Φ ↔ ∀ φ ∈ Φ, M ⊨ φ := by
  simp only [finsetConj, Sentence.Realize, Formula.Realize, BoundedFormula.realize_foldr_inf,
    Finset.mem_toList]

private lemma realize_cardGe_one_iff_nonempty {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : M ⊨ Sentence.cardGe L 1 ↔ Nonempty M := by
  rw [Sentence.realize_cardGe, Nat.cast_one, Cardinal.one_le_iff_ne_zero, Cardinal.mk_ne_zero_iff]

private lemma exists_ultrafilter_of_model {L : Language.{u, v}} {M : Type (max u v w)}
    [L.Structure M] :
    ∃ U : Ultrafilter (ModelFinset L M),
      ∀ σ : L.Sentence, M ⊨ σ → {i : ModelFinset L M | σ ∈ i.down.val} ∈ U := by
  classical
  let T : Type (max u v) := {σ : L.Sentence // M ⊨ σ}
  let B : T → Set (ModelFinset L M) := fun σ ↦ {i : ModelFinset L M | σ.val ∈ i.down.val}
  have hFIP : Ultrafilter.HasFiniteIntersectionProperty (Set.range B) := by
    refine Ultrafilter.hasFiniteIntersectionProperty_range fun s ↦ ?_
    refine ⟨ULift.up ⟨s.image Subtype.val, fun φ hφ ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨_, hσ⟩, _, rfl⟩ := Finset.mem_image.mp hφ
      exact hσ
    · simp only [Set.mem_iInter, B, Set.mem_ofPred_eq]
      exact fun σ hσ ↦ Finset.mem_image_of_mem Subtype.val hσ
  obtain ⟨U, hU⟩ := hFIP.exists_ultrafilter
  exact ⟨U, fun σ hσ ↦ hU _ ⟨⟨σ, hσ⟩, rfl⟩⟩

private lemma false_of_isEmpty_of_all_nonempty {L : Language.{u, v}}
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}
    {M : Type (max u v w)} [L.Structure M] (hEM : IsEmpty M)
    (hMT : M ⊨ {σ : L.Sentence | ∀ (A : Type (max u v w)) [L.Structure A], K A → A ⊨ σ})
    (hAllNE : ∀ (A : Type (max u v w)) [L.Structure A], K A → Nonempty A) : False := by
  have hCard : Sentence.cardGe L 1 ∈
      {σ : L.Sentence | ∀ (A : Type (max u v w)) [L.Structure A], K A → A ⊨ σ} :=
    fun A _ hKA ↦ realize_cardGe_one_iff_nonempty.mpr (hAllNE A hKA)
  have hNE : Nonempty M :=
    realize_cardGe_one_iff_nonempty.mp (hMT.realize_of_mem (Sentence.cardGe L 1) hCard)
  exact not_nonempty_iff.mpr hEM hNE

private lemma elementarilyEquivalent_ultraproduct_of_finset {L : Language.{u, v}}
    {M : Type (max u v w)} [L.Structure M]
    {N : ModelFinset L M → Type (max u v w)} [∀ i, L.Structure (N i)]
    (U : Ultrafilter (ModelFinset L M))
    (hU : ∀ σ : L.Sentence, M ⊨ σ → {i : ModelFinset L M | σ ∈ i.down.val} ∈ U)
    (hNsat : ∀ i : ModelFinset L M, ∀ φ ∈ i.down.val, N i ⊨ φ)
    (hLos : ∀ σ : L.Sentence,
      (U : Filter (ModelFinset L M)).Product N ⊨ σ ↔ ∀ᶠ i in U, N i ⊨ σ) :
    M ≅[L] (U : Filter (ModelFinset L M)).Product N := by
  rw [elementarilyEquivalent_iff]
  intro σ
  constructor
  · intro hMσ
    refine (hLos σ).mpr ?_
    filter_upwards [hU σ hMσ] with i hi
    exact hNsat i σ hi
  · intro hPσ
    by_contra hMnot
    have hPnot : (U : Filter (ModelFinset L M)).Product N ⊨ σ.not := by
      refine (hLos σ.not).mpr ?_
      filter_upwards [hU σ.not ((Sentence.realize_not (M := M)).mpr hMnot)] with i hi
      exact hNsat i σ.not hi
    exact (Sentence.realize_not (M := (U : Filter (ModelFinset L M)).Product N)).mp hPnot hPσ

private theorem axiomatic_of_closed_aux {L : Language.{u, v}}
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}
    (hEquiv : L.ClosedUnderEquiv K)
    (hElem : L.ClosedUnderElementarySubstructure K)
    (hUNonempty : L.ClosedUnderNonemptyUltraproduct K)
    (hEmptyOr : (∀ (M : Type (max u v w)) [L.Structure M], K M → Nonempty M) ∨
      IsEmpty (L.Relations 0) ∨
      (∀ {I : Type (max u v w)} (U : Ultrafilter I) (M : I → Type (max u v w))
        [∀ i, L.Structure (M i)] [∀ i, IsEmpty (M i)],
        (∀ i, K (M i)) → K ((U : Filter I).Product M))) :
    L.IsAxiomaticClass K := by
  -- Step 1: Take `T = Th(K)`; membership in `K` trivially implies `M ⊨ T`.
  let T : L.Theory :=
    {σ : L.Sentence | ∀ (A : Type (max u v w)) [L.Structure A], K A → A ⊨ σ}
  refine ⟨T, fun M _ ↦ ⟨fun hKM ↦ ⟨fun _ hσ ↦ hσ M hKM⟩, fun hMT ↦ ?_⟩⟩
  rcases isEmpty_or_nonempty M with hEM | hNEM
  · -- Step 2 (Empty carrier): eliminate all-nonempty / `Rel₀ = ∅`, or build an empty ultraproduct.
    rcases hEmptyOr with hAllNE | hRel0 | hUEmpty
    · exact (false_of_isEmpty_of_all_nonempty hEM hMT hAllNE).elim
    · by_cases hAllNE : ∀ (A : Type (max u v w)) [L.Structure A], K A → Nonempty A
      · exact (false_of_isEmpty_of_all_nonempty hEM hMT hAllNE).elim
      · push Not at hAllNE
        obtain ⟨A₀, SA₀, hKA₀, hEA₀⟩ := hAllNE
        exact ClosedUnderEquiv.mp hEquiv (Equiv.ofIsEmpty A₀ M) hKA₀
    · have hN : ∀ i : ModelFinset L M, ∃ (N : Type (max u v w)) (SN : L.Structure N),
          IsEmpty N ∧ @K N SN ∧ ∀ φ ∈ i.down.val, @Sentence.Realize L N SN φ := by
        intro i
        by_contra! hno
        let ψ : L.Sentence := (Sentence.cardGe L 1) ⊔ (finsetConj i.down.val).not
        have hψT : ψ ∈ T := by
          intro A SA hKA
          rw [Sentence.realize_sup, Sentence.realize_not, realize_finsetConj]
          rcases isEmpty_or_nonempty A with hEA | hNEA
          · right; push Not; exact hno A SA hEA hKA
          · left; exact realize_cardGe_one_iff_nonempty.mpr hNEA
        have hMψ := hMT.realize_of_mem ψ hψT
        rw [Sentence.realize_sup, Sentence.realize_not, realize_finsetConj] at hMψ
        rcases hMψ with hNE | hNot
        · exact (not_nonempty_iff.mpr hEM (realize_cardGe_one_iff_nonempty.mp hNE)).elim
        · exact hNot i.down.property
      choose N SN hEN hKN hNsat using hN
      let _ := SN
      obtain ⟨U, hU⟩ := exists_ultrafilter_of_model.{u, v, w} (L := L) (M := M)
      let P : Type (max u v w) := (U : Filter (ModelFinset L M)).Product N
      have hEP : IsEmpty P := by
        obtain ⟨i₀⟩ := (U.nonempty_of_mem univ_mem).nonempty
        exact Ultraproduct.isEmpty_of_exists_isEmpty U N ⟨i₀, hEN i₀⟩
      have hKP : K P := hUEmpty U N hKN
      have hMP : M ≅[L] P := elementarilyEquivalent_ultraproduct_of_finset U hU hNsat
        (fun σ ↦ Ultraproduct.sentence_realize_of_isEmpty U N hEN σ)
      exact ClosedUnderEquiv.mp hEquiv
        (Equiv.ofIsEmptyOfElementarilyEquivalent P M hMP.symm) hKP
  · -- Step 3 (Nonempty carrier): realize finite fragments in `K`-models and apply Frayne's theorem.
    have hN : ∀ i : ModelFinset L M, ∃ (N : Type (max u v w)) (SN : L.Structure N),
        Nonempty N ∧ @K N SN ∧ ∀ φ ∈ i.down.val, @Sentence.Realize L N SN φ := by
      intro i
      by_contra! hno
      let ψ : L.Sentence := (Sentence.cardGe L 1).imp (finsetConj i.down.val).not
      have hψT : ψ ∈ T := by
        intro A SA hKA
        rw [Sentence.realize_imp, Sentence.realize_not, realize_finsetConj]
        intro hCard
        push Not
        exact hno A SA (realize_cardGe_one_iff_nonempty.mp hCard) hKA
      have hMψ := hMT.realize_of_mem ψ hψT
      rw [Sentence.realize_imp, Sentence.realize_not, realize_finsetConj] at hMψ
      exact hMψ (realize_cardGe_one_iff_nonempty.mpr hNEM) i.down.property
    choose N SN hNEN hKN hNsat using hN
    let _ := SN
    let _ : ∀ i, Nonempty (N i) := hNEN
    obtain ⟨U, hU⟩ := exists_ultrafilter_of_model.{u, v, w} (L := L) (M := M)
    let P : Type (max u v w) := (U : Filter (ModelFinset L M)).Product N
    have hKP : K P := hUNonempty U N hKN
    have hMP : M ≅[L] P := elementarilyEquivalent_ultraproduct_of_finset U hU hNsat
      (fun σ ↦ Ultraproduct.sentence_realize (M := N) (u := U) σ)
    obtain ⟨J, V, ⟨f⟩⟩ := hMP.exists_ultrapower_elementaryEmbedding
    have hKV : K (Ultrapower V P) := hUNonempty V (fun _ ↦ P) fun _ ↦ hKP
    have hKS : K f.elemRange := hElem f.elemRange hKV
    exact ClosedUnderEquiv.mp hEquiv f.equivElemRange.symm hKS

/-- **Frayne–Morel–Scott Theorem**: A class `K` of `L`-structures in `Type (max u v w)` is
axiomatic (`EC_Δ`) if and only if it is closed under isomorphisms, ultraproducts, and elementary
substructures. -/
theorem isAxiomaticClass_iff_closed {L : Language.{u, v}}
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} :
    L.IsAxiomaticClass K ↔
      L.ClosedUnderEquiv K ∧ L.ClosedUnderUltraproduct K ∧
        L.ClosedUnderElementarySubstructure K := by
  refine ⟨fun h ↦ ⟨h.closedUnderEquiv, h.closedUnderUltraproduct,
      h.closedUnderElementarySubstructure⟩,
    fun ⟨hEquiv, hUltra, hElem⟩ ↦ axiomatic_of_closed_aux hEquiv hElem
      (ClosedUnderUltraproduct.closedUnderNonemptyUltraproduct hUltra)
      (Or.inr (Or.inr fun U M ↦ ClosedUnderUltraproduct.of_isEmpty hUltra U M))⟩

/-- Specialization of the Frayne–Morel–Scott theorem to small languages `L : Language.{0, 0}` and
arbitrary structure universe `Type w`. -/
theorem isAxiomaticClass_iff_closed' {L : Language.{0, 0}}
    {K : ∀ (M : Type w) [L.Structure M], Prop} :
    L.IsAxiomaticClass K ↔
      L.ClosedUnderEquiv K ∧ L.ClosedUnderUltraproduct K ∧
        L.ClosedUnderElementarySubstructure K :=
  isAxiomaticClass_iff_closed.{0, 0, w}

/-- **Frayne–Morel–Scott Theorem (Nonempty Structures)**: A class `K` consisting solely of
nonempty `L`-structures in `Type (max u v w)` is axiomatic if and only if it is closed under
isomorphisms, ultraproducts of nonempty structures, and elementary substructures. -/
theorem isAxiomaticClass_iff_closed_of_nonempty {L : Language.{u, v}}
    {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop}
    (hNE : ∀ (M : Type (max u v w)) [L.Structure M], K M → Nonempty M) :
    L.IsAxiomaticClass K ↔
      L.ClosedUnderEquiv K ∧ L.ClosedUnderNonemptyUltraproduct K ∧
        L.ClosedUnderElementarySubstructure K :=
  ⟨fun h ↦ ⟨h.closedUnderEquiv, h.closedUnderNonemptyUltraproduct,
      h.closedUnderElementarySubstructure⟩,
    fun ⟨hEquiv, hUltra, hElem⟩ ↦ axiomatic_of_closed_aux hEquiv hElem hUltra (Or.inl hNE)⟩

/-- **Frayne–Morel–Scott Theorem (No `0`-ary Relations)**: Over any language `L` without `0`-ary
relation symbols, a class `K` in `Type (max u v w)` is axiomatic if and only if it is closed under
isomorphisms, ultraproducts of nonempty structures, and elementary substructures. -/
theorem isAxiomaticClass_iff_closed_of_isEmpty_relations_zero {L : Language.{u, v}}
    [IsEmpty (L.Relations 0)] {K : ∀ (M : Type (max u v w)) [L.Structure M], Prop} :
    L.IsAxiomaticClass K ↔
      L.ClosedUnderEquiv K ∧ L.ClosedUnderNonemptyUltraproduct K ∧
        L.ClosedUnderElementarySubstructure K :=
  ⟨fun h ↦ ⟨h.closedUnderEquiv, h.closedUnderNonemptyUltraproduct,
      h.closedUnderElementarySubstructure⟩,
    fun ⟨hEquiv, hUltra, hElem⟩ ↦
      axiomatic_of_closed_aux hEquiv hElem hUltra (Or.inr (Or.inl ‹IsEmpty (L.Relations 0)›))⟩

end FrayneMorelScott

/-! ### 5. Positive Witnesses, Separations, and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness: the class of models of `Theory.lattice` over `Language.lattice` is
axiomatic and closed under isomorphisms, ultraproducts, and elementary substructures. -/
theorem isAxiomaticClass_models_lattice :
    Language.lattice.IsAxiomaticClass (fun (M : Type w) _ ↦ M ⊨ Theory.lattice) ∧
      Language.lattice.ClosedUnderEquiv (fun (M : Type w) _ ↦ M ⊨ Theory.lattice) ∧
      Language.lattice.ClosedUnderUltraproduct (fun (M : Type w) _ ↦ M ⊨ Theory.lattice) ∧
      Language.lattice.ClosedUnderElementarySubstructure
        (fun (M : Type w) _ ↦ M ⊨ Theory.lattice) := by
  have hAx := isAxiomaticClass_model.{0, 0, w} Language.lattice Theory.lattice
  exact ⟨hAx, hAx.closedUnderEquiv, hAx.closedUnderUltraproduct,
    hAx.closedUnderElementarySubstructure⟩

/-- Separation `EC ⊊ EC_Δ`: infinite structures over `pemptyLanguage` form an axiomatic class
(via `infiniteTheory`), yet do not form a first-order elementary class (`EC`). -/
theorem isAxiomaticClass_infinite_pemptyLanguage :
    pemptyLanguage.{u, v}.IsAxiomaticClass (fun (M : Type w) _ ↦ Infinite M) :=
  ⟨pemptyLanguage.{u, v}.infiniteTheory,
    fun M _ ↦ (model_infiniteTheory_iff (M := M) pemptyLanguage.{u, v}).symm⟩

/-- Infinite structures over `pemptyLanguage` do not form a first-order elementary class (`EC`). -/
theorem not_isElementaryClass_firstOrder_infinite_pemptyLanguage :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).IsElementaryClass (L := pemptyLanguage.{u, v})
      (fun M _ ↦ Infinite M) := by
  rintro ⟨ψ, hψ⟩
  let ψ' : pemptyLanguage.{u, v}.Sentence := ψ
  refine AbstractLogic.not_isElementaryClass_firstOrder_finite_pemptyLanguage.{u, v, w}
    ⟨ψ'.not, fun M _ ↦ ?_⟩
  rw [AbstractLogic.firstOrder_realize, Sentence.realize_not,
    ← AbstractLogic.firstOrder_realize, ← hψ M, not_infinite_iff_finite]

/-- Necessity of `ClosedUnderUltraproduct`: finite structures over `pemptyLanguage` are closed
under isomorphism and elementary substructures, yet fail closure under ultraproducts of nonempty
structures and therefore fail to be axiomatic. -/
theorem not_closedUnderNonemptyUltraproduct_finite_pemptyLanguage :
    pemptyLanguage.{u, v}.ClosedUnderEquiv (fun (M : Type w) _ ↦ Finite M) ∧
      pemptyLanguage.{u, v}.ClosedUnderElementarySubstructure (fun (M : Type w) _ ↦ Finite M) ∧
      ¬ pemptyLanguage.{u, v}.ClosedUnderNonemptyUltraproduct (fun (M : Type w) _ ↦ Finite M) ∧
      ¬ pemptyLanguage.{u, v}.IsAxiomaticClass (fun (M : Type w) _ ↦ Finite M) := by
  have hNotUltra :
      ¬ pemptyLanguage.{u, v}.ClosedUnderNonemptyUltraproduct (fun (M : Type w) _ ↦ Finite M) := by
    intro hUltra
    let I : Type w := ULift.{w} ℕ
    let U : Ultrafilter I := (Filter.hyperfilter ℕ).map ULift.up
    let M : I → Type w := fun n ↦ ULift.{w} (Fin (n.down + 1))
    let _ : ∀ n, pemptyLanguage.{u, v}.Structure (M n) := fun n ↦ pemptyStructure (M n)
    have hPfin : Finite ((U : Filter I).Product M) :=
      hUltra U M fun n ↦ Finite.of_equiv _ Equiv.ulift.symm
    let _ : Fintype ((U : Filter I).Product M) := Fintype.ofFinite _
    let k := Fintype.card ((U : Filter I).Product M)
    have hSat : (U : Filter I).Product M ⊨ Sentence.cardGe pemptyLanguage.{u, v} (k + 1) := by
      refine (Ultraproduct.sentence_realize (M := M) (u := U) _).mpr ?_
      rw [Filter.Eventually, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      have hge : {n : ℕ | k ≤ n} ∈ Filter.hyperfilter ℕ :=
        Nat.hyperfilter_le_atTop (Filter.Ici_mem_atTop k)
      refine Filter.mem_of_superset hge fun n hn ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sentence.realize_cardGe]
      have hcard : #(M (ULift.up n)) = ((n + 1 : ℕ) : Cardinal.{w}) := by simp [M]
      have hkn : k ≤ n := hn
      rw [hcard, Nat.cast_le]
      omega
    rw [Sentence.realize_cardGe, Cardinal.mk_fintype, Nat.cast_le] at hSat
    omega
  exact ⟨fun {_ _} _ _ ⟨e⟩ _ ↦ Finite.of_equiv _ e.toEquiv,
    fun {_} _ _ _ ↦ Subtype.finite, hNotUltra,
    fun hAx ↦ hNotUltra hAx.closedUnderNonemptyUltraproduct⟩

/-- Finite structures over `pemptyLanguage` do not form an axiomatic class (`EC_Δ`). -/
theorem not_isAxiomaticClass_finite_pemptyLanguage :
    ¬ pemptyLanguage.{u, v}.IsAxiomaticClass (fun (M : Type w) _ ↦ Finite M) :=
  not_closedUnderNonemptyUltraproduct_finite_pemptyLanguage.2.2.2

/-- Necessity of `ClosedUnderElementarySubstructure`: uncountable structures (`ℵ₀ < #M`) over
`pemptyLanguage` are closed under isomorphisms and ultraproducts, yet fail closure under
elementary substructures and therefore fail to be axiomatic. -/
theorem not_closedUnderElementarySubstructure_uncountable_pemptyLanguage :
    pemptyLanguage.{u, v}.ClosedUnderEquiv (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) ∧
      pemptyLanguage.{u, v}.ClosedUnderUltraproduct
        (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) ∧
      ¬ pemptyLanguage.{u, v}.ClosedUnderElementarySubstructure
        (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) ∧
      ¬ pemptyLanguage.{u, v}.IsAxiomaticClass
        (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) := by
  have hEquiv :
      pemptyLanguage.{u, v}.ClosedUnderEquiv (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) := by
    intro M N _ _ ⟨e⟩ hM
    rwa [← Cardinal.mk_congr e.toEquiv]
  have hUltra :
      pemptyLanguage.{u, v}.ClosedUnderUltraproduct
        (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) := by
    intro I U M _ hDisj hM
    rcases hDisj with hNE | hE
    · by_contra! hle
      have hPne : Nonempty ((U : Filter I).Product M) := Ultraproduct.Product.instNonempty
      have hPcnt : Countable ((U : Filter I).Product M) := Cardinal.mk_le_aleph0_iff.mp hle
      obtain ⟨f, hf⟩ := exists_surjective_nat ((U : Filter I).Product M)
      let g : ℕ → ∀ i, M i := fun n ↦ Quotient.out (f n)
      have hy : ∀ i : I, ∃ y : M i, ∀ n : ℕ, y ≠ g n i := by
        intro i
        by_contra! hall
        have hsurj : Function.Surjective (fun n : ℕ ↦ g n i) :=
          fun y ↦ (hall y).imp fun _ hn ↦ hn.symm
        exact (hM i).not_ge (Cardinal.mk_le_aleph0_iff.mpr hsurj.countable)
      let h : ∀ i, M i := fun i ↦ Classical.choose (hy i)
      have hh : ∀ i n, h i ≠ g n i := fun i ↦ Classical.choose_spec (hy i)
      obtain ⟨n, hn⟩ := hf (h : (U : Filter I).Product M)
      have heq : (h : (U : Filter I).Product M) = (g n : (U : Filter I).Product M) :=
        hn.symm.trans (Quotient.out_eq (f n)).symm
      have hev : ∀ᶠ i in U, h i = g n i := Quotient.exact' heq
      obtain ⟨i₀, hi₀⟩ := U.nonempty_of_mem hev
      exact hh i₀ n hi₀
    · obtain ⟨i₀⟩ := (U.nonempty_of_mem univ_mem).nonempty
      have hMle : #(M i₀) ≤ ℵ₀ := by
        have hEi₀ := hE i₀
        simp
      exact False.elim ((hM i₀).not_ge hMle)
  have hNotElem :
      ¬ pemptyLanguage.{u, v}.ClosedUnderElementarySubstructure
        (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) := by
    intro hElem
    let M : Type w := (Cardinal.aleph 1 : Cardinal.{w}).out
    let _ : pemptyLanguage.{u, v}.Structure M := pemptyStructure M
    have hMcard : #M = Cardinal.aleph 1 := Cardinal.mk_out _
    have hMunc : (ℵ₀ : Cardinal.{w}) < #M := hMcard ▸ Cardinal.aleph0_lt_aleph_one
    obtain ⟨S, _, hScard⟩ := exists_elementarySubstructure_card_eq (L := pemptyLanguage.{u, v})
      (M := M) ∅ (ℵ₀ : Cardinal.{w}) le_rfl (by simp)
      (by simp) (by simpa using hMunc.le)
    rw [Cardinal.lift_id', Cardinal.lift_id'] at hScard
    have hK := hElem S hMunc
    dsimp only at hK
    rw [hScard] at hK
    exact lt_irrefl _ hK
  refine ⟨hEquiv, hUltra, hNotElem, fun hAx ↦ hNotElem hAx.closedUnderElementarySubstructure⟩

/-- Uncountable structures over `pemptyLanguage` do not form an axiomatic class (`EC_Δ`). -/
theorem not_isAxiomaticClass_uncountable_pemptyLanguage :
    ¬ pemptyLanguage.{u, v}.IsAxiomaticClass (fun (M : Type w) _ ↦ (ℵ₀ : Cardinal.{w}) < #M) :=
  not_closedUnderElementarySubstructure_uncountable_pemptyLanguage.2.2.2

/-- Necessity of restricting mixed empty/nonempty fibers for Mathlib's `Filter.Product`: over a
language with one `0`-ary relation symbol, there exists an axiomatic class that fails closure under
raw `(U : Filter Bool).Product` when one fiber is nonempty and one is empty. -/
theorem exists_isAxiomaticClass_not_closedUnderMixedProduct :
    ∃ (L : Language.{0, 0}) (K : ∀ (M : Type) [L.Structure M], Prop),
      L.IsAxiomaticClass K ∧
        ∃ (I : Type) (U : Ultrafilter I) (M : I → Type) (_ : ∀ i, L.Structure (M i)),
          (∀ i, K (M i)) ∧ ¬ K ((U : Filter I).Product M) := by
  let L : Language.{0, 0} := ⟨fun _ ↦ Empty, fun n ↦ if n = 0 then PUnit else Empty⟩
  let p : L.Relations 0 := PUnit.unit
  let σ : L.Sentence := (Sentence.cardGe L 1).iff (p.formula finZeroElim)
  let K : ∀ (M : Type) [L.Structure M], Prop := fun M _ ↦ M ⊨ ({σ} : L.Theory)
  let M : Bool → Type := fun b ↦ if b then PUnit else Empty
  let SM : ∀ b, L.Structure (M b) := fun b ↦
    match b with
    | false => ⟨fun f ↦ isEmptyElim f, fun {_} _ _ ↦ False⟩
    | true => ⟨fun f ↦ isEmptyElim f, fun {_} _ _ ↦ True⟩
  let _ := SM
  refine ⟨L, K, isAxiomaticClass_model L {σ}, Bool, pure true, M, SM, ?_, ?_⟩
  · intro b
    cases b with
    | false =>
      dsimp only [K, σ, M]
      rw [Theory.model_singleton_iff, Sentence.realize_iff, realize_cardGe_one_iff_nonempty,
        Sentence.Realize, Formula.realize_rel]
      exact iff_of_false not_nonempty_empty fun h ↦ h
    | true =>
      dsimp only [K, σ, M]
      rw [Theory.model_singleton_iff, Sentence.realize_iff, realize_cardGe_one_iff_nonempty,
        Sentence.Realize, Formula.realize_rel]
      exact iff_of_true ⟨PUnit.unit⟩ trivial
  · intro hP
    dsimp only [K, σ] at hP
    rw [Theory.model_singleton_iff, Sentence.realize_iff, realize_cardGe_one_iff_nonempty] at hP
    have hEmp : IsEmpty (((pure true : Ultrafilter Bool) : Filter Bool).Product M) :=
      Ultraproduct.isEmpty_of_exists_isEmpty _ M ⟨false, ⟨fun x ↦ Empty.elim x⟩⟩
    have hLeft : ¬ Nonempty (((pure true : Ultrafilter Bool) : Filter Bool).Product M) :=
      not_nonempty_iff.mpr hEmp
    have hRight : (((pure true : Ultrafilter Bool) : Filter Bool).Product M) ⊨
        p.formula finZeroElim := by
      rw [Sentence.Realize, Formula.realize_rel]
      let f : Fin 0 → ∀ b : Bool, M b := finZeroElim
      have hRel : Structure.RelMap p (fun i ↦ (f i :
          ((pure true : Ultrafilter Bool) : Filter Bool).Product M)) := by
        refine (@relMap_quotient_mk' L _
          (((pure true : Ultrafilter Bool) : Filter Bool).productSetoid M)
          (Ultraproduct.setoidPrestructure M (pure true)) 0 p f).mpr ?_
        change ∀ᶠ b : Bool in ((pure true : Ultrafilter Bool) : Filter Bool),
          @Structure.RelMap L (M b) (SM b) 0 p (fun i ↦ f i b)
        simp only [Ultrafilter.coe_pure, Filter.eventually_pure]
        exact trivial
      exact Eq.mpr (congrArg (Structure.RelMap p) (Subsingleton.elim _ _)) hRel
    exact hLeft (hP.mpr hRight)

/-- Necessity of `0`-ary-relation / uniform-emptiness / nonemptiness guards in the converse of
Frayne–Morel–Scott: over a language with `ℕ`-indexed `0`-ary relations, there exists a class `K`
closed under isomorphisms, ultraproducts of nonempty structures, and elementary substructures
that is not axiomatic. -/
theorem exists_closedNonemptyUltraproduct_not_isAxiomaticClass :
    ∃ (L : Language.{0, 0}) (K : ∀ (M : Type) [L.Structure M], Prop),
      L.ClosedUnderEquiv K ∧ L.ClosedUnderNonemptyUltraproduct K ∧
        L.ClosedUnderElementarySubstructure K ∧ ¬ L.IsAxiomaticClass K := by
  let L : Language.{0, 0} := ⟨fun _ ↦ Empty, fun n ↦ if n = 0 then ℕ else Empty⟩
  let r : ℕ → L.Relations 0 := fun n ↦ n
  let K : ∀ (M : Type) [L.Structure M], Prop := fun M _ ↦
    Nonempty M ∨ (IsEmpty M ∧ ∃ n : ℕ, ¬ Structure.RelMap (r n) (finZeroElim : Fin 0 → M))
  refine ⟨L, K, ?_, ?_, ?_, ?_⟩
  · intro M N _ _ ⟨e⟩ hM
    rcases hM with hNE | ⟨hE, n, hn⟩
    · exact Or.inl ⟨e hNE.some⟩
    · refine Or.inr ⟨e.symm.toEquiv.isEmpty, n, fun hN ↦ hn ?_⟩
      have hmap := e.map_rel (r n) (finZeroElim : Fin 0 → M)
      rw [show (e ∘ (finZeroElim : Fin 0 → M)) = finZeroElim from Subsingleton.elim _ _] at hmap
      exact hmap.mp hN
  · intro I U M _ hNE _
    exact Or.inl Ultraproduct.Product.instNonempty
  · intro M _ S hM
    rcases hM with hNE | ⟨hE, n, hn⟩
    · exact Or.inl inferInstance
    · refine Or.inr ⟨⟨fun x ↦ hE.false x.val⟩, n, fun hS ↦ hn ?_⟩
      have hmap := S.subtype.map_rel (r n) (finZeroElim : Fin 0 → S)
      rw [show ((S.subtype : S → M) ∘ (finZeroElim : Fin 0 → S)) = finZeroElim from
        Subsingleton.elim _ _] at hmap
      exact hmap.mpr hS
  · rintro ⟨T, hT⟩
    let S_all : L.Structure Empty := ⟨fun f ↦ isEmptyElim f, fun {_} _ _ ↦ True⟩
    have hNotK : ¬ @K Empty S_all := by
      rintro (hNE | ⟨_, n, hn⟩)
      · exact not_nonempty_empty hNE
      · exact hn trivial
    have hNotModel : ¬ @Theory.Model L Empty S_all T := (hT Empty).not.mp hNotK
    rw [Theory.model_iff] at hNotModel
    push Not at hNotModel
    obtain ⟨φ, hφT, hφNot⟩ := hNotModel
    have hfin : φ.relationsIn.Finite := BoundedFormula.finite_relationsIn φ
    let used : Set ℕ := {n : ℕ | (⟨0, r n⟩ : Σ k, L.Relations k) ∈ φ.relationsIn}
    have husedFin : used.Finite := by
      refine hfin.preimage (f := fun n : ℕ ↦ (⟨0, r n⟩ : Σ k, L.Relations k)) ?_
      intro a _ b _ hab
      cases hab
      rfl
    obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset husedFin.toFinset
    have hn₀_not : (⟨0, r n₀⟩ : Σ k, L.Relations k) ∉ φ.relationsIn := by
      simpa [used] using hn₀
    let S' : L.Structure Empty :=
      ⟨fun f ↦ isEmptyElim f, fun {k} rel _ ↦
        match k, rel with
        | 0, m => m ≠ n₀
        | _ + 1, rel => rel.elim⟩
    have hKA' : @K Empty S' := by
      refine Or.inr ⟨inferInstance, n₀, ?_⟩
      change n₀ ≠ n₀ → False
      exact fun h ↦ h rfl
    have hA'φ : @Sentence.Realize L Empty S' φ :=
      (@Theory.realize_sentence_of_mem L Empty S' T ((hT Empty).mp hKA') φ hφT)
    have hCongr : @Sentence.Realize L Empty S_all φ ↔ @Sentence.Realize L Empty S' φ := by
      refine Sentence.realize_congr_of_agreeOn φ S_all S' ?_ ?_
      · intro k f; exact isEmptyElim f
      · intro k rel hrel xs
        cases k with
        | zero =>
          have hne : (rel : ℕ) ≠ n₀ := fun heq ↦ hn₀_not (by simpa [r, heq] using hrel)
          exact (iff_true_intro hne).symm
        | succ _ => exact rel.elim
    exact hφNot (hCongr.mpr hA'φ)

end Witnesses

end FirstOrder.Language

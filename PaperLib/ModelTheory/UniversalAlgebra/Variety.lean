module

public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra

import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Class Operators H, S, P and Birkhoff's Variety Theorem

This module develops the class operators `classH` (homomorphic images), `classS` (isomorphic
copies of substructures), `classP` (isomorphic copies of indexed direct products), and their
composite `classHSP` on classes of bundled `L`-structures `CategoryTheory.Bundled.{w} L.Structure`;
establishes the operator calculus (`SH(K) ⊆ HS(K)`, `PS(K) ⊆ SP(K)`, `PH(K) ⊆ HP(K)`) and closure
operator structure of `classHSP`; proves equational preservation under `H`, `S`, and `P` together
with finitary variable reduction from arbitrary variable sets to `Fin n`; and proves Tarski's
`Mod(Id(K)) = HSP(K)` identity and Birkhoff's Variety Theorem over algebraic first-order languages,
concluding with separation and non-vacuity witnesses over `FirstOrder.Language.ring`.

## Main declarations

- `FirstOrder.Language.classH`, `FirstOrder.Language.classS`, `FirstOrder.Language.classP`,
  `FirstOrder.Language.classHSP`: homomorphic-image, substructure-embedding, indexed-product, and
  composite `HSP` class operators on `Set (CategoryTheory.Bundled.{w} L.Structure)`.
- `FirstOrder.Language.FinEquation`, `FirstOrder.Language.finEquationalTheory`,
  `FirstOrder.Language.modelsFinEquations`, `FirstOrder.Language.IsEquationalVariety`: finitary
  `L`-equations, `Id(K)`, `Mod(E)` with its dual Galois connection, and equational varieties.
- `FirstOrder.Language.classS_classH_subset`, `FirstOrder.Language.classP_classS_subset`,
  `FirstOrder.Language.classP_classH_subset`, `FirstOrder.Language.classHSP_idem`,
  `FirstOrder.Language.hspClosureOperator`: operator commutation inclusions and closure structure.
- `FirstOrder.Language.classHSP_subset_modelsFinEquations_finEquationalTheory`,
  `FirstOrder.Language.forall_finEquationalTheory_iff_forall_equationalCongruence`: preservation of
  identities under `HSP` and finitary variable reduction across arbitrary variable universes.
- `FirstOrder.Language.modelsFinEquations_finEquationalTheory_eq_classHSP`,
  `FirstOrder.Language.isEquationalVariety_iff_eq_classHSP`,
  `FirstOrder.Language.isEquationalVariety_iff_closed`,
  `FirstOrder.Language.isEquationalVariety_tfae`: Tarski's `Mod(Id(K)) = HSP(K)` equality and
  Birkhoff's four-way characterization of equational varieties over algebraic languages.
- `FirstOrder.Language.RingEquationalAxiom`, `FirstOrder.Language.ringFinEquations`,
  `FirstOrder.Language.commRingFinEquations`, `FirstOrder.Language.ringClass`,
  `FirstOrder.Language.commRingClass`, `FirstOrder.Language.nontrivialRingClass`,
  `FirstOrder.Language.isEquationalVariety_commRingClass`,
  `FirstOrder.Language.not_isEquationalVariety_nontrivialRingClass`: separation witnesses over
  `FirstOrder.Language.ring`.

## References

* Sándor Jenei, *Densification in classes of involutive commutative residuated lattices*,
  arXiv:2312.05845 (2023) (source licensed under CC0 1.0).
-/
@[expose] public section

universe u v w w' u'

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Class Operators `H`, `S`, `P`, `HSP` and Equational Varieties -/

section Definitions

variable {L : Language.{u, v}}

/-- Homomorphic-image class operator `H(K)`: bundled `L`-structures admitting a surjective
`L`-homomorphism from some `A ∈ K`. -/
def classH (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∃ A ∈ K, ∃ f : A →[L] B, Function.Surjective f}

/-- Definitional equality for `classH`. -/
theorem classH_def (K : Set (Bundled.{w} L.Structure)) :
    classH K = {B : Bundled.{w} L.Structure | ∃ A ∈ K, ∃ f : A →[L] B, Function.Surjective f} := rfl

/-- Membership characterization of `classH K` via surjective `L`-homomorphisms from `A ∈ K`. -/
@[simp, grind =] theorem mem_classH_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classH K ↔ ∃ A ∈ K, ∃ f : A →[L] B, Function.Surjective f := Iff.rfl

/-- Any surjective `L`-homomorphism out of `A ∈ K` places its codomain in `classH K`. -/
theorem mem_classH_of_surjective {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ K) (f : A →[L] B) (hf : Function.Surjective f) :
    B ∈ classH K := ⟨A, hA, f, hf⟩

/-- The homomorphic-image closure of the empty class is empty. -/
@[simp] theorem classH_empty : classH (∅ : Set (Bundled.{w} L.Structure)) = ∅ := by ext; simp

/-- Substructure class operator `S(K)`: bundled `L`-structures admitting an `L`-embedding into
some `A ∈ K`. -/
def classS (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∃ A ∈ K, Nonempty (B ↪[L] A)}

/-- Definitional equality for `classS`. -/
theorem classS_def (K : Set (Bundled.{w} L.Structure)) :
    classS K = {B : Bundled.{w} L.Structure | ∃ A ∈ K, Nonempty (B ↪[L] A)} := rfl

/-- Membership characterization of `classS K` via `L`-embeddings into `A ∈ K`. -/
@[simp, grind =] theorem mem_classS_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} : B ∈ classS K ↔ ∃ A ∈ K, Nonempty (B ↪[L] A) := Iff.rfl

/-- Any `L`-embedding into `A ∈ K` places its domain in `classS K`. -/
theorem mem_classS_of_embedding {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ K) (e : B ↪[L] A) : B ∈ classS K := ⟨A, hA, ⟨e⟩⟩

/-- `B ∈ classS K` iff `B` is `L`-isomorphic to an `L`-substructure of some `A ∈ K`. -/
theorem mem_classS_iff_exists_substructure {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classS K ↔ ∃ A ∈ K, ∃ S : L.Substructure A, Nonempty (B ≃[L] S) :=
  ⟨fun ⟨A, hA, ⟨e⟩⟩ ↦ ⟨A, hA, e.toHom.range, ⟨e.equivRange⟩⟩,
   fun ⟨A, hA, S, ⟨e⟩⟩ ↦ ⟨A, hA, ⟨S.subtype.comp e.toEmbedding⟩⟩⟩

/-- The substructure closure of the empty class is empty. -/
@[simp] theorem classS_empty : classS (∅ : Set (Bundled.{w} L.Structure)) = ∅ := by ext; simp

/-- Indexed-product class operator `P(K)`: bundled `L`-structures isomorphic to `∀ i : ι, A i`
with `ι : Type w` and `∀ i, A i ∈ K`. -/
def classP (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∃ (ι : Type w) (A : ι → Bundled.{w} L.Structure),
    (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] ∀ i, A i)}

/-- Definitional equality for `classP`. -/
theorem classP_def (K : Set (Bundled.{w} L.Structure)) :
    classP K = {B : Bundled.{w} L.Structure | ∃ (ι : Type w) (A : ι → Bundled.{w} L.Structure),
      (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] ∀ i, A i)} := rfl

/-- Membership characterization of `classP K` via `L`-isomorphisms to indexed products in `K`. -/
@[simp, grind =] theorem mem_classP_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classP K ↔ ∃ (ι : Type w) (A : ι → Bundled.{w} L.Structure),
      (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] ∀ i, A i) := Iff.rfl

/-- Every direct product `∀ i : ι, A i` (`ι : Type w`) of members of `K` lies in `classP K`. -/
theorem pi_mem_classP {K : Set (Bundled.{w} L.Structure)} {ι : Type w}
    {A : ι → Bundled.{w} L.Structure} (hA : ∀ i, A i ∈ K) :
    Bundled.of (c := L.Structure) (∀ i, A i) ∈ classP K := ⟨ι, A, hA, ⟨Equiv.refl L (∀ i, A i)⟩⟩

/-- The terminal structure `PUnit` lies in `classP K` for every `K` via the empty product. -/
theorem punit_mem_classP (K : Set (Bundled.{w} L.Structure)) :
    Bundled.of (c := L.Structure) PUnit.{w + 1} ∈ classP K := by
  let fam : PEmpty.{w + 1} → Bundled.{w} L.Structure := PEmpty.elim
  have e : (∀ i : PEmpty.{w + 1}, fam i) ≃[L] PUnit.{w + 1} :=
    Equiv.piEmpty fun i : PEmpty.{w + 1} ↦ (fam i : Type w)
  exact ⟨PEmpty.{w + 1}, fam, fun i ↦ PEmpty.elim i, ⟨e.symm⟩⟩

/-- Composite class operator `HSP(K) := H(S(P(K)))`. -/
def classHSP (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  classH (classS (classP K))

/-- Definitional equality for `classHSP`. -/
theorem classHSP_def (K : Set (Bundled.{w} L.Structure)) :
    classHSP K = classH (classS (classP K)) := rfl

/-- Membership characterization of `classHSP K` as `classH (classS (classP K))`. -/
@[grind =] theorem mem_classHSP_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} : B ∈ classHSP K ↔ B ∈ classH (classS (classP K)) := Iff.rfl

/-- A finitary `L`-equation `(n, t₁, t₂)` consisting of `n : ℕ` and two `L`-terms over `Fin n`. -/
abbrev FinEquation (L : Language.{u, v}) : Type u := Σ n : ℕ, L.Term (Fin n) × L.Term (Fin n)

/-- The finitary equational theory `Id(K)` of all finitary equations satisfied by every `A ∈ K`. -/
def finEquationalTheory (K : Set (Bundled.{w} L.Structure)) : Set L.FinEquation :=
  {e : L.FinEquation | ∀ A ∈ K, SatisfiesEquation A e.2.1 e.2.2}

/-- Definitional equality for `finEquationalTheory`. -/
theorem finEquationalTheory_def (K : Set (Bundled.{w} L.Structure)) :
    finEquationalTheory K = {e : L.FinEquation | ∀ A ∈ K, SatisfiesEquation A e.2.1 e.2.2} := rfl

/-- A finitary equation lies in `finEquationalTheory K` iff every `A ∈ K` satisfies it. -/
@[simp, grind =] theorem mem_finEquationalTheory_iff {K : Set (Bundled.{w} L.Structure)}
    {e : L.FinEquation} : e ∈ finEquationalTheory K ↔ ∀ A ∈ K, SatisfiesEquation A e.2.1 e.2.2 :=
  Iff.rfl

/-- `e ∈ finEquationalTheory K` iff `(e.2.1, e.2.2)` lies in `equationalCongruence K (Fin e.1)`. -/
theorem mem_finEquationalTheory_iff_equationalCongruence {K : Set (Bundled.{w} L.Structure)}
    {e : L.FinEquation} :
    e ∈ finEquationalTheory K ↔ equationalCongruence K (Fin e.1) e.2.1 e.2.2 :=
  equationalCongruence_rel.symm

/-- Equational model class `Mod(E)` in universe `w` cut out by a set `E` of finitary equations. -/
def modelsFinEquations (E : Set L.FinEquation) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2}

/-- Definitional equality for `modelsFinEquations`. -/
theorem modelsFinEquations_def (E : Set L.FinEquation) :
    modelsFinEquations.{u, v, w} E =
      {B : Bundled.{w} L.Structure | ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2} := rfl

/-- A bundled structure `B` lies in `modelsFinEquations E` iff `B` satisfies every equation in
`E`. -/
@[simp, grind =] theorem mem_modelsFinEquations_iff {E : Set L.FinEquation}
    {B : Bundled.{w} L.Structure} :
    B ∈ modelsFinEquations E ↔ ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2 := Iff.rfl

/-- `finEquationalTheory` reverses class inclusion. -/
theorem finEquationalTheory_anti {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    finEquationalTheory K₂ ⊆ finEquationalTheory K₁ := fun _ he A hA ↦ he A (h hA)

/-- `modelsFinEquations` reverses equation-set inclusion. -/
theorem modelsFinEquations_anti {E₁ E₂ : Set L.FinEquation} (h : E₁ ⊆ E₂) :
    modelsFinEquations.{u, v, w} E₂ ⊆ modelsFinEquations.{u, v, w} E₁ := fun _ hB e he ↦ hB e (h he)

/-- Every finitary equation holds vacuously in the empty class. -/
@[simp] theorem finEquationalTheory_empty :
    finEquationalTheory (∅ : Set (Bundled.{w} L.Structure)) = Set.univ := by ext; simp

/-- Every bundled `L`-structure models the empty set of finitary equations. -/
@[simp] theorem modelsFinEquations_empty :
    modelsFinEquations.{u, v, w} (∅ : Set L.FinEquation) = Set.univ := by ext; simp

/-- `K ⊆ modelsFinEquations E` iff `E ⊆ finEquationalTheory K`. -/
theorem subset_modelsFinEquations_iff_subset_finEquationalTheory
    {K : Set (Bundled.{w} L.Structure)} {E : Set L.FinEquation} :
    K ⊆ modelsFinEquations E ↔ E ⊆ finEquationalTheory K :=
  ⟨fun h _ he _ hA ↦ h hA _ he, fun h _ hA _ he ↦ h he _ hA⟩

/-- Antitone Galois connection between `finEquationalTheory` and `modelsFinEquations`. -/
theorem gc_finEquationalTheory_modelsFinEquations :
    GaloisConnection (OrderDual.toDual ∘ finEquationalTheory.{u, v, w} (L := L))
      (modelsFinEquations.{u, v, w} (L := L) ∘ OrderDual.ofDual) :=
  fun _ _ ↦ subset_modelsFinEquations_iff_subset_finEquationalTheory.symm

/-- Every class `K` satisfies `K ⊆ modelsFinEquations (finEquationalTheory K)`. -/
theorem subset_modelsFinEquations_finEquationalTheory (K : Set (Bundled.{w} L.Structure)) :
    K ⊆ modelsFinEquations (finEquationalTheory K) :=
  (gc_finEquationalTheory_modelsFinEquations (L := L)).le_u_l K

/-- Every equation set `E` satisfies `E ⊆ finEquationalTheory (modelsFinEquations E)`. -/
theorem subset_finEquationalTheory_modelsFinEquations (E : Set L.FinEquation) :
    E ⊆ finEquationalTheory (modelsFinEquations.{u, v, w} E) :=
  (gc_finEquationalTheory_modelsFinEquations (L := L)).l_u_le (OrderDual.toDual E)

/-- Galois closure identity `Mod(Id(Mod(E))) = Mod(E)` for any equation set `E`. -/
@[simp] theorem modelsFinEquations_finEquationalTheory_modelsFinEquations (E : Set L.FinEquation) :
    modelsFinEquations.{u, v, w} (finEquationalTheory (modelsFinEquations.{u, v, w} E)) =
      modelsFinEquations.{u, v, w} E :=
  (gc_finEquationalTheory_modelsFinEquations (L := L)).u_l_u_eq_u (OrderDual.toDual E)

/-- Galois closure identity `Id(Mod(Id(K))) = Id(K)` for any class `K`. -/
@[simp] theorem finEquationalTheory_modelsFinEquations_finEquationalTheory
    (K : Set (Bundled.{w} L.Structure)) :
    finEquationalTheory (modelsFinEquations.{u, v, w} (finEquationalTheory K)) =
      finEquationalTheory K :=
  congrArg OrderDual.ofDual ((gc_finEquationalTheory_modelsFinEquations (L := L)).l_u_l_eq_l K)

/-- A class `K` is an *equational variety* if `K = Mod(E)` for some set `E` of equations. -/
def IsEquationalVariety (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ E : Set L.FinEquation, K = modelsFinEquations E

/-- Definitional equality for `IsEquationalVariety`. -/
theorem isEquationalVariety_def (K : Set (Bundled.{w} L.Structure)) :
    IsEquationalVariety K = (∃ E : Set L.FinEquation, K = modelsFinEquations E) := rfl

/-- `K` is an equational variety iff `K = modelsFinEquations E` for some `E : Set L.FinEquation`. -/
@[grind =] theorem isEquationalVariety_iff {K : Set (Bundled.{w} L.Structure)} :
    IsEquationalVariety K ↔ ∃ E : Set L.FinEquation, K = modelsFinEquations E := Iff.rfl

/-- Every equational model class `modelsFinEquations E` is an equational variety. -/
@[simp] theorem isEquationalVariety_modelsFinEquations (E : Set L.FinEquation) :
    IsEquationalVariety (modelsFinEquations.{u, v, w} E) := ⟨E, rfl⟩

/-- The class `Set.univ` of all bundled `L`-structures is an equational variety. -/
@[simp] theorem isEquationalVariety_univ :
    IsEquationalVariety (Set.univ : Set (Bundled.{w} L.Structure)) :=
  ⟨∅, modelsFinEquations_empty.symm⟩

/-- `K` is an equational variety iff `K = Mod(Id(K))`. -/
theorem isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory
    {K : Set (Bundled.{w} L.Structure)} :
    IsEquationalVariety K ↔ K = modelsFinEquations (finEquationalTheory K) :=
  ⟨fun ⟨_, hE⟩ ↦ by rw [hE, modelsFinEquations_finEquationalTheory_modelsFinEquations],
   fun hK ↦ ⟨finEquationalTheory K, hK⟩⟩

/-- Semantic equality between `modelsFinEquations E` and models of `equationSentence` over `E`. -/
theorem modelsFinEquations_eq_models_theory (E : Set L.FinEquation) :
    modelsFinEquations.{u, v, w} E =
      {B : Bundled.{w} L.Structure |
        B ⊨ (fun e : L.FinEquation ↦ equationSentence e.2.1 e.2.2) '' E} := by
  ext B
  simp only [mem_modelsFinEquations_iff, Set.mem_ofPred_eq, Theory.model_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, realize_equationSentence]

/-- `K` is an equational variety iff it is cut out by a subset of `Set.range equationSentence`. -/
theorem isEquationalVariety_iff_exists_equational_theory {K : Set (Bundled.{w} L.Structure)} :
    IsEquationalVariety K ↔ ∃ T : L.Theory,
      T ⊆ Set.range (fun e : L.FinEquation ↦ equationSentence e.2.1 e.2.2) ∧
        K = {B : Bundled.{w} L.Structure | B ⊨ T} := by
  refine ⟨fun ⟨E, hE⟩ ↦ ⟨(fun e : L.FinEquation ↦ equationSentence e.2.1 e.2.2) '' E,
    Set.image_subset_range _ _, hE.trans (modelsFinEquations_eq_models_theory E)⟩, ?_⟩
  rintro ⟨T, hT, rfl⟩
  refine ⟨(fun e : L.FinEquation ↦ equationSentence e.2.1 e.2.2) ⁻¹' T, ?_⟩
  ext B
  simp only [Set.mem_ofPred_eq, Theory.model_iff, mem_modelsFinEquations_iff, Set.mem_preimage]
  refine ⟨fun hB e he ↦ (realize_equationSentence e.2.1 e.2.2).mp (hB _ he), fun hB φ hφ ↦ ?_⟩
  obtain ⟨e, rfl⟩ := hT hφ; exact (realize_equationSentence e.2.1 e.2.2).mpr (hB e hφ)

/-- `K` is an equational variety iff `K` is the model class of a set of universally closed atomic
equations `equationSentence t₁ t₂`. -/
theorem isEquationalVariety_iff_exists_theory {K : Set (Bundled.{w} L.Structure)} :
    IsEquationalVariety K ↔ ∃ T : L.Theory,
      (∀ φ ∈ T, ∃ (n : ℕ) (t₁ t₂ : L.Term (Fin n)), φ = equationSentence t₁ t₂) ∧
        K = {B : Bundled.{w} L.Structure | B ⊨ T} := by
  rw [isEquationalVariety_iff_exists_equational_theory]
  refine exists_congr fun T ↦ and_congr ?_ Iff.rfl
  exact ⟨fun hT φ hφ ↦ let ⟨⟨n, t₁, t₂⟩, hEq⟩ := hT hφ; ⟨n, t₁, t₂, hEq.symm⟩,
    fun hT φ hφ ↦ let ⟨n, t₁, t₂, hEq⟩ := hT φ hφ; ⟨⟨n, t₁, t₂⟩, hEq.symm⟩⟩

end Definitions

/-! ### Operator Inclusion Laws and Closure Calculus of `HSP` -/

section HSPCalculus

variable {L : Language.{u, v}}

/-- `classH` is extensive: `K ⊆ classH K`. -/
theorem subset_classH (K : Set (Bundled.{w} L.Structure)) : K ⊆ classH K :=
  fun A hA ↦ ⟨A, hA, Hom.id L A, Function.surjective_id⟩

/-- `classS` is extensive: `K ⊆ classS K`. -/
theorem subset_classS (K : Set (Bundled.{w} L.Structure)) : K ⊆ classS K :=
  fun A hA ↦ ⟨A, hA, ⟨Embedding.refl L A⟩⟩

/-- `classP` is extensive: `K ⊆ classP K`, witnessed by `1`-indexed direct products over `PUnit`. -/
theorem subset_classP (K : Set (Bundled.{w} L.Structure)) : K ⊆ classP K :=
  fun A hA ↦ ⟨PUnit.{w + 1}, fun _ ↦ A, fun _ ↦ hA, ⟨(Equiv.piUnique fun _ ↦ (A : Type w)).symm⟩⟩

/-- `classHSP` is extensive: `K ⊆ classHSP K`. -/
theorem subset_classHSP (K : Set (Bundled.{w} L.Structure)) : K ⊆ classHSP K :=
  (subset_classP K).trans ((subset_classS _).trans (subset_classH _))

/-- The terminal structure `PUnit` belongs to `classHSP K` for every class `K`. -/
theorem punit_mem_classHSP (K : Set (Bundled.{w} L.Structure)) :
    Bundled.of (c := L.Structure) PUnit.{w + 1} ∈ classHSP K :=
  subset_classH _ (subset_classS _ (punit_mem_classP K))

/-- `classH` is monotone with respect to class inclusion. -/
theorem classH_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classH K₁ ⊆ classH K₂ := fun _ ⟨A, hA, f, hf⟩ ↦ ⟨A, h hA, f, hf⟩

/-- `classS` is monotone with respect to class inclusion. -/
theorem classS_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classS K₁ ⊆ classS K₂ := fun _ ⟨A, hA, e⟩ ↦ ⟨A, h hA, e⟩

/-- `classP` is monotone with respect to class inclusion. -/
theorem classP_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classP K₁ ⊆ classP K₂ := fun _ ⟨ι, A, hA, e⟩ ↦ ⟨ι, A, fun i ↦ h (hA i), e⟩

/-- `classHSP` is monotone with respect to class inclusion. -/
theorem classHSP_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classHSP K₁ ⊆ classHSP K₂ := classH_mono (classS_mono (classP_mono h))

/-- `classH K` is closed under `L`-isomorphisms. -/
theorem mem_classH_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classH K) (e : A ≃[L] B) : B ∈ classH K :=
  let ⟨C, hC, f, hf⟩ := hA; ⟨C, hC, e.toHom.comp f, e.surjective.comp hf⟩

/-- `classS K` is closed under `L`-isomorphisms. -/
theorem mem_classS_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classS K) (e : A ≃[L] B) : B ∈ classS K :=
  let ⟨C, hC, ⟨g⟩⟩ := hA; ⟨C, hC, ⟨g.comp e.symm.toEmbedding⟩⟩

/-- `classP K` is closed under `L`-isomorphisms. -/
theorem mem_classP_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classP K) (e : A ≃[L] B) : B ∈ classP K :=
  let ⟨ι, C, hC, ⟨g⟩⟩ := hA; ⟨ι, C, hC, ⟨g.comp e.symm⟩⟩

/-- `classHSP K` is closed under `L`-isomorphisms. -/
theorem mem_classHSP_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classHSP K) (e : A ≃[L] B) : B ∈ classHSP K :=
  mem_classH_of_equiv hA e

/-- Membership in `classH K` is invariant under `L`-isomorphism. -/
theorem mem_classH_congr {K : Set (Bundled.{w} L.Structure)} {A B : Bundled.{w} L.Structure}
    (e : A ≃[L] B) : A ∈ classH K ↔ B ∈ classH K :=
  ⟨fun h ↦ mem_classH_of_equiv h e, fun h ↦ mem_classH_of_equiv h e.symm⟩

/-- Membership in `classS K` is invariant under `L`-isomorphism. -/
theorem mem_classS_congr {K : Set (Bundled.{w} L.Structure)} {A B : Bundled.{w} L.Structure}
    (e : A ≃[L] B) : A ∈ classS K ↔ B ∈ classS K :=
  ⟨fun h ↦ mem_classS_of_equiv h e, fun h ↦ mem_classS_of_equiv h e.symm⟩

/-- Membership in `classP K` is invariant under `L`-isomorphism. -/
theorem mem_classP_congr {K : Set (Bundled.{w} L.Structure)} {A B : Bundled.{w} L.Structure}
    (e : A ≃[L] B) : A ∈ classP K ↔ B ∈ classP K :=
  ⟨fun h ↦ mem_classP_of_equiv h e, fun h ↦ mem_classP_of_equiv h e.symm⟩

/-- Membership in `classHSP K` is invariant under `L`-isomorphism. -/
theorem mem_classHSP_congr {K : Set (Bundled.{w} L.Structure)} {A B : Bundled.{w} L.Structure}
    (e : A ≃[L] B) : A ∈ classHSP K ↔ B ∈ classHSP K :=
  ⟨fun h ↦ mem_classHSP_of_equiv h e, fun h ↦ mem_classHSP_of_equiv h e.symm⟩

/-- `classH` is idempotent: `H(H(K)) = H(K)`. -/
@[simp] theorem classH_idem (K : Set (Bundled.{w} L.Structure)) : classH (classH K) = classH K :=
  Set.Subset.antisymm
    (fun _ ⟨_, ⟨A, hA, f, hf⟩, g, hg⟩ ↦ ⟨A, hA, g.comp f, hg.comp hf⟩) (subset_classH _)

/-- `classS` is idempotent: `S(S(K)) = S(K)`. -/
@[simp] theorem classS_idem (K : Set (Bundled.{w} L.Structure)) : classS (classS K) = classS K :=
  Set.Subset.antisymm
    (fun _ ⟨_, ⟨A, hA, ⟨e₁⟩⟩, ⟨e₂⟩⟩ ↦ ⟨A, hA, ⟨e₁.comp e₂⟩⟩) (subset_classS _)

/-- `classP` is idempotent: `P(P(K)) = P(K)` via `Equiv.piSigma` over `Σ i, κ i`. -/
@[simp] theorem classP_idem (K : Set (Bundled.{w} L.Structure)) : classP (classP K) = classP K := by
  refine Set.Subset.antisymm ?_ (subset_classP _)
  rintro B ⟨ι, C, hC, ⟨eB⟩⟩
  choose κ A hA eC using fun i ↦ mem_classP_iff.mp (hC i)
  let eC' : ∀ i, C i ≃[L] ∀ j, A i j := fun i ↦ Classical.choice (eC i)
  let fam : (Σ i, κ i) → Bundled.{w} L.Structure := fun p ↦ A p.1 p.2
  have eProd : B ≃[L] ∀ p : Σ i, κ i, fam p :=
    (Equiv.piSigma fun i j ↦ (A i j : Type w)).symm.comp ((Equiv.piCongrRight eC').comp eB)
  exact ⟨Σ i, κ i, fam, fun p ↦ hA p.1 p.2, ⟨eProd⟩⟩

/-- Substructures of homomorphic images lie in homomorphic images of substructures:
`S(H(K)) ⊆ H(S(K))`. -/
theorem classS_classH_subset (K : Set (Bundled.{w} L.Structure)) :
    classS (classH K) ⊆ classH (classS K) := by
  rintro B ⟨C, ⟨A, hA, g, hg⟩, ⟨e⟩⟩
  let R : L.Substructure C := e.toHom.range
  let U : L.Substructure A := R.comap g
  let gRes : U →[L] R := (g.domRestrict U).codRestrict R fun u ↦ u.property
  have hgRes : Function.Surjective gRes := by
    rintro ⟨y, hy⟩; obtain ⟨a, rfl⟩ := hg y; exact ⟨⟨a, hy⟩, rfl⟩
  exact ⟨Bundled.of (c := L.Structure) U, ⟨A, hA, ⟨U.subtype⟩⟩,
    e.equivRange.symm.toHom.comp gRes, e.equivRange.symm.surjective.comp hgRes⟩

/-- Direct products of substructures embed into direct products: `P(S(K)) ⊆ S(P(K))`. -/
theorem classP_classS_subset (K : Set (Bundled.{w} L.Structure)) :
    classP (classS K) ⊆ classS (classP K) := by
  rintro B ⟨ι, C, hC, ⟨eB⟩⟩
  choose A hA e using fun i ↦ mem_classS_iff.mp (hC i)
  let e' : ∀ i, C i ↪[L] A i := fun i ↦ Classical.choice (e i)
  exact ⟨Bundled.of (c := L.Structure) (∀ i, A i), pi_mem_classP hA,
    ⟨(Embedding.piMap e').comp eB.toEmbedding⟩⟩

/-- Direct products of homomorphic images lie in homomorphic images of direct products:
`P(H(K)) ⊆ H(P(K))`. -/
theorem classP_classH_subset (K : Set (Bundled.{w} L.Structure)) :
    classP (classH K) ⊆ classH (classP K) := by
  rintro B ⟨ι, C, hC, ⟨eB⟩⟩
  choose A hA g hg using fun i ↦ mem_classH_iff.mp (hC i)
  exact ⟨Bundled.of (c := L.Structure) (∀ i, A i), pi_mem_classP hA,
    eB.symm.toHom.comp (Hom.piMap g), eB.symm.surjective.comp (Hom.piMap_surjective hg)⟩

/-- `classHSP K` is closed under `classH`: `H(HSP(K)) = HSP(K)`. -/
@[simp] theorem classH_classHSP (K : Set (Bundled.{w} L.Structure)) :
    classH (classHSP K) = classHSP K := classH_idem (classS (classP K))

/-- `classHSP K` is closed under `classS`: `S(HSP(K)) = HSP(K)`. -/
@[simp] theorem classS_classHSP (K : Set (Bundled.{w} L.Structure)) :
    classS (classHSP K) = classHSP K := by
  refine Set.Subset.antisymm ?_ (subset_classS _)
  calc
    classS (classH (classS (classP K))) ⊆ classH (classS (classS (classP K))) :=
      classS_classH_subset _
    _ = classHSP K := by rw [classS_idem, classHSP_def]

/-- `classHSP K` is closed under `classP`: `P(HSP(K)) = HSP(K)`. -/
@[simp] theorem classP_classHSP (K : Set (Bundled.{w} L.Structure)) :
    classP (classHSP K) = classHSP K := by
  refine Set.Subset.antisymm ?_ (subset_classP _)
  calc
    classP (classH (classS (classP K))) ⊆ classH (classP (classS (classP K))) :=
      classP_classH_subset _
    _ ⊆ classH (classS (classP (classP K))) := classH_mono (classP_classS_subset _)
    _ = classHSP K := by rw [classP_idem, classHSP_def]

/-- `classHSP` is idempotent: `HSP(HSP(K)) = HSP(K)`. -/
@[simp] theorem classHSP_idem (K : Set (Bundled.{w} L.Structure)) :
    classHSP (classHSP K) = classHSP K := by
  rw [classHSP_def, classP_classHSP, classS_classHSP, classH_classHSP]

/-- `classHSP K` is contained in any class `M ⊇ K` closed under `H`, `S`, and `P`. -/
theorem classHSP_subset {K M : Set (Bundled.{w} L.Structure)}
    (hKM : K ⊆ M) (hH : classH M ⊆ M) (hS : classS M ⊆ M) (hP : classP M ⊆ M) : classHSP K ⊆ M :=
  (classHSP_mono hKM).trans ((classH_mono (classS_mono hP)).trans ((classH_mono hS).trans hH))

/-- Minimality of `classHSP K` as the least class containing `K` closed under `H`, `S`, and `P`. -/
theorem classHSP_subset_iff {K M : Set (Bundled.{w} L.Structure)}
    (hH : classH M ⊆ M) (hS : classS M ⊆ M) (hP : classP M ⊆ M) : classHSP K ⊆ M ↔ K ⊆ M :=
  ⟨(subset_classHSP K).trans, fun hKM ↦ classHSP_subset hKM hH hS hP⟩

/-- `K = HSP(K)` iff `K` is closed under `H`, `S`, and `P`. -/
theorem eq_classHSP_iff {K : Set (Bundled.{w} L.Structure)} :
    K = classHSP K ↔ classH K ⊆ K ∧ classS K ⊆ K ∧ classP K ⊆ K := by
  refine ⟨fun hK ↦ ⟨?_, ?_, ?_⟩, fun ⟨hH, hS, hP⟩ ↦
    Set.Subset.antisymm (subset_classHSP K) (classHSP_subset Set.Subset.rfl hH hS hP)⟩
  · conv_lhs => rw [hK]
    rw [classH_classHSP, ← hK]
  · conv_lhs => rw [hK]
    rw [classS_classHSP, ← hK]
  · conv_lhs => rw [hK]
    rw [classP_classHSP, ← hK]

/-- Bundled `ClosureOperator` on `Set (Bundled.{w} L.Structure)` induced by `classHSP`. -/
def hspClosureOperator (L : Language.{u, v}) : ClosureOperator (Set (Bundled.{w} L.Structure)) :=
  ClosureOperator.mk' classHSP (fun _ _ ↦ classHSP_mono) subset_classHSP
    fun K ↦ (classHSP_idem K).le

/-- Definitional equality for `hspClosureOperator`. -/
theorem hspClosureOperator_def (L : Language.{u, v}) :
    (hspClosureOperator L : ClosureOperator (Set (Bundled.{w} L.Structure))) =
      ClosureOperator.mk' classHSP (fun _ _ ↦ classHSP_mono) subset_classHSP
        (fun K ↦ (classHSP_idem K).le) := rfl

/-- Applying `hspClosureOperator L` to a class `K` computes `classHSP K`. -/
@[simp, grind =] theorem hspClosureOperator_apply (K : Set (Bundled.{w} L.Structure)) :
    hspClosureOperator L K = classHSP K := rfl

/-- A class `K` is closed under `hspClosureOperator L` iff `classHSP K = K`. -/
theorem hspClosureOperator_isClosed_iff {K : Set (Bundled.{w} L.Structure)} :
    (hspClosureOperator L).IsClosed K ↔ classHSP K = K := (hspClosureOperator L).isClosed_iff

end HSPCalculus

/-! ### Equational Preservation under `H`, `S`, `P` and Finitary Variable Reduction -/

section PreservationAndReduction

variable {L : Language.{u, v}}

/-- Homomorphic images preserve satisfaction of finitary equational theories. -/
theorem classH_subset_modelsFinEquations {K : Set (Bundled.{w} L.Structure)} {E : Set L.FinEquation}
    (h : K ⊆ modelsFinEquations E) : classH K ⊆ modelsFinEquations E :=
  fun _ ⟨_, hA, f, hf⟩ e he ↦ SatisfiesEquation.of_surjective f hf (h hA e he)

/-- Substructures (up to isomorphism) preserve satisfaction of finitary equational theories. -/
theorem classS_subset_modelsFinEquations {K : Set (Bundled.{w} L.Structure)} {E : Set L.FinEquation}
    (h : K ⊆ modelsFinEquations E) : classS K ⊆ modelsFinEquations E :=
  fun _ ⟨_, hA, ⟨g⟩⟩ e he ↦ g.satisfiesEquation (h hA e he)

/-- Indexed direct products preserve satisfaction of finitary equational theories. -/
theorem classP_subset_modelsFinEquations {K : Set (Bundled.{w} L.Structure)} {E : Set L.FinEquation}
    (h : K ⊆ modelsFinEquations E) : classP K ⊆ modelsFinEquations E :=
  fun _ ⟨_, _, hA, ⟨g⟩⟩ e he ↦
    g.satisfiesEquation_iff.mpr (SatisfiesEquation.pi fun i ↦ h (hA i) e he)

/-- `classHSP` preserves satisfaction of finitary equational theories. -/
theorem classHSP_subset_modelsFinEquations {K : Set (Bundled.{w} L.Structure)}
    {E : Set L.FinEquation} (h : K ⊆ modelsFinEquations E) : classHSP K ⊆ modelsFinEquations E :=
  classH_subset_modelsFinEquations
    (classS_subset_modelsFinEquations (classP_subset_modelsFinEquations h))

/-- Equational model classes are fixed by `classH`. -/
@[simp] theorem classH_modelsFinEquations (E : Set L.FinEquation) :
    classH (modelsFinEquations.{u, v, w} E) = modelsFinEquations.{u, v, w} E :=
  Set.Subset.antisymm (classH_subset_modelsFinEquations Set.Subset.rfl) (subset_classH _)

/-- Equational model classes are fixed by `classS`. -/
@[simp] theorem classS_modelsFinEquations (E : Set L.FinEquation) :
    classS (modelsFinEquations.{u, v, w} E) = modelsFinEquations.{u, v, w} E :=
  Set.Subset.antisymm (classS_subset_modelsFinEquations Set.Subset.rfl) (subset_classS _)

/-- Equational model classes are fixed by `classP`. -/
@[simp] theorem classP_modelsFinEquations (E : Set L.FinEquation) :
    classP (modelsFinEquations.{u, v, w} E) = modelsFinEquations.{u, v, w} E :=
  Set.Subset.antisymm (classP_subset_modelsFinEquations Set.Subset.rfl) (subset_classP _)

/-- Equational model classes are fixed by `classHSP`. -/
@[simp] theorem classHSP_modelsFinEquations (E : Set L.FinEquation) :
    classHSP (modelsFinEquations.{u, v, w} E) = modelsFinEquations.{u, v, w} E :=
  Set.Subset.antisymm (classHSP_subset_modelsFinEquations Set.Subset.rfl) (subset_classHSP _)

/-- Every member of `HSP(K)` satisfies `Id(K)`: `HSP(K) ⊆ Mod(Id(K))` over any language `L`. -/
theorem classHSP_subset_modelsFinEquations_finEquationalTheory (K : Set (Bundled.{w} L.Structure)) :
    classHSP K ⊆ modelsFinEquations (finEquationalTheory K) :=
  classHSP_subset_modelsFinEquations (subset_modelsFinEquations_finEquationalTheory K)

/-- Finitary variable reduction (forward implication): if `B` satisfies `finEquationalTheory K`,
then `B` satisfies every `α`-identity in `equationalCongruence K α`. -/
theorem satisfiesEquation_of_finEquationalTheory {K : Set (Bundled.{w} L.Structure)}
    {B : Type w'} [L.Structure B]
    (hB : ∀ e ∈ finEquationalTheory K, SatisfiesEquation B e.2.1 e.2.2)
    {α : Type*} {t₁ t₂ : L.Term α} (ht : equationalCongruence K α t₁ t₂) :
    SatisfiesEquation B t₁ t₂ := by
  rw [satisfiesEquation_iff]; intro v
  classical
  let F : Finset α := t₁.varFinset ∪ t₂.varFinset
  let β : F ≃ Fin F.card := F.equivFin
  let f₁ : t₁.varFinset → Fin F.card := fun x ↦ β ⟨x.val, Finset.mem_union_left _ x.property⟩
  let f₂ : t₂.varFinset → Fin F.card := fun x ↦ β ⟨x.val, Finset.mem_union_right _ x.property⟩
  let s₁ : L.Term (Fin F.card) := t₁.restrictVar f₁
  let s₂ : L.Term (Fin F.card) := t₂.restrictVar f₂
  have hs : (⟨F.card, s₁, s₂⟩ : L.FinEquation) ∈ finEquationalTheory K := by
    rw [mem_finEquationalTheory_iff]; intro A hA; rw [satisfiesEquation_iff]; intro u
    let a₀ : A := s₁.realize u
    let w : α → A := fun x ↦ if hx : x ∈ F then u (β ⟨x, hx⟩) else a₀
    have hw₁ : s₁.realize u = t₁.realize w := Term.realize_restrictVar w fun a ↦ by
      dsimp only [w, f₁]; split_ifs with hx
      · rfl
      · exact False.elim (hx (Finset.mem_union_left _ a.property))
    have hw₂ : s₂.realize u = t₂.realize w := Term.realize_restrictVar w fun a ↦ by
      dsimp only [w, f₂]; split_ifs with hx
      · rfl
      · exact False.elim (hx (Finset.mem_union_right _ a.property))
    rw [hw₁, hw₂]; exact (satisfiesEquation_iff.mp ((equationalCongruence_rel.mp ht) A hA)) w
  let uB : Fin F.card → B := fun i ↦ v (β.symm i)
  have hv₁ : s₁.realize uB = t₁.realize v :=
    Term.realize_restrictVar v fun a ↦ by simp only [uB, f₁, _root_.Equiv.symm_apply_apply]
  have hv₂ : s₂.realize uB = t₂.realize v :=
    Term.realize_restrictVar v fun a ↦ by simp only [uB, f₂, _root_.Equiv.symm_apply_apply]
  rw [← hv₁, ← hv₂]; exact satisfiesEquation_iff.mp (hB ⟨F.card, s₁, s₂⟩ hs) uB

/-- **Finitary variable reduction**: `B` satisfies every finitary identity in
`finEquationalTheory K` iff for every variable type `α` (in any universe `u'`) and every pair
`t₁, t₂ : L.Term α` in `equationalCongruence K α`, `B` satisfies `t₁ ≈ t₂`. -/
theorem forall_finEquationalTheory_iff_forall_equationalCongruence
    (K : Set (Bundled.{w} L.Structure)) (B : Type w') [L.Structure B] :
    (∀ e ∈ finEquationalTheory K, SatisfiesEquation B e.2.1 e.2.2) ↔
      ∀ (α : Type u') (t₁ t₂ : L.Term α),
        equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂ := by
  refine ⟨fun hB α t₁ t₂ ht ↦ satisfiesEquation_of_finEquationalTheory hB ht,
    fun h ⟨n, s₁, s₂⟩ he ↦ ?_⟩
  have hup : equationalCongruence K (ULift.{u'} (Fin n))
      (s₁.relabel ULift.up) (s₂.relabel ULift.up) := by
    rw [equationalCongruence_rel]; exact fun A hA ↦ (he A hA).relabel ULift.up
  have hsat := (h (ULift.{u'} (Fin n)) _ _ hup).relabel ULift.down
  simpa only [Term.relabel_relabel, show (ULift.down ∘ ULift.up : Fin n → Fin n) = id from rfl,
    Term.relabel_id] using hsat

/-- Bundled specialization of finitary variable reduction: `B ∈ Mod(Id(K))` iff `B` satisfies all
`α`-identities in `equationalCongruence K α` across every `α : Type u'`. -/
theorem mem_modelsFinEquations_finEquationalTheory_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ modelsFinEquations (finEquationalTheory K) ↔
      ∀ (α : Type u') (t₁ t₂ : L.Term α),
        equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂ :=
  mem_modelsFinEquations_iff.trans (forall_finEquationalTheory_iff_forall_equationalCongruence K B)

end PreservationAndReduction

/-! ### Tarski's `HSP` Identity and Birkhoff's Variety Theorem -/

section Birkhoff

variable {L : Language.{u, v}} [L.IsAlgebraic]

/-- **Tarski's `HSP` Identity**: over an algebraic first-order language `L` and carrier universe
`max u w` closed under `L`-term formation, `Mod(Id(K)) = HSP(K)` for every class `K`. -/
theorem modelsFinEquations_finEquationalTheory_eq_classHSP
    (K : Set (Bundled.{max u w} L.Structure)) :
    modelsFinEquations (finEquationalTheory K) = classHSP K := by
  refine Set.Subset.antisymm ?_ (classHSP_subset_modelsFinEquations_finEquationalTheory K)
  intro B hB
  have hB' : ∀ ⦃t₁ t₂ : L.Term B⦄,
      equationalCongruence K B t₁ t₂ → SatisfiesEquation B t₁ t₂ :=
    fun _ _ ht ↦ satisfiesEquation_of_finEquationalTheory (mem_modelsFinEquations_iff.mp hB) ht
  let FB : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (FreeAlgebra K B)
  let P : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure)
    (∀ j : FreeAlgebra.SeparatingIdx K B, FreeAlgebra.separatingStruct K B j)
  have hFB : FB ∈ classS (classP K) :=
    ⟨P, pi_mem_classP (FreeAlgebra.separatingStruct_mem K B), ⟨FreeAlgebra.residualEmbedding K B⟩⟩
  exact ⟨FB, hFB, FreeAlgebra.lift hB' id, FreeAlgebra.lift_surjective hB' Function.surjective_id⟩

/-- Over an algebraic language `L`, `classHSP K` is an equational variety for every class `K`. -/
theorem isEquationalVariety_classHSP (K : Set (Bundled.{max u w} L.Structure)) :
    IsEquationalVariety (classHSP K) :=
  ⟨finEquationalTheory K, (modelsFinEquations_finEquationalTheory_eq_classHSP K).symm⟩

/-- **Birkhoff's Variety Theorem (`K = HSP(K)` form)**: over an algebraic language `L`, `K` is an
equational variety iff `K = classHSP K`. -/
theorem isEquationalVariety_iff_eq_classHSP {K : Set (Bundled.{max u w} L.Structure)} :
    IsEquationalVariety K ↔ K = classHSP K := by
  rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory,
    modelsFinEquations_finEquationalTheory_eq_classHSP]

/-- **Birkhoff's Variety Theorem (closure form)**: over an algebraic language `L`, `K` is an
equational variety iff `K` is closed under `H`, `S`, and `P`. -/
theorem isEquationalVariety_iff_closed {K : Set (Bundled.{max u w} L.Structure)} :
    IsEquationalVariety K ↔ classH K ⊆ K ∧ classS K ⊆ K ∧ classP K ⊆ K :=
  isEquationalVariety_iff_eq_classHSP.trans eq_classHSP_iff

/-- **Birkhoff's Variety Theorem (`TFAE` form)**: over an algebraic first-order language `L`, for
any class `K` of bundled `L`-structures in universe `max u w`, the following are equivalent:
(1) `IsEquationalVariety K`; (2) `K` is the model class of a set of universally closed atomic
`L`-equations; (3) `K = HSP(K)`; (4) `K` is closed under `H`, `S`, and `P`. -/
theorem isEquationalVariety_tfae (K : Set (Bundled.{max u w} L.Structure)) :
    List.TFAE
      [IsEquationalVariety K,
       ∃ T : L.Theory,
         (∀ φ ∈ T, ∃ (n : ℕ) (t₁ t₂ : L.Term (Fin n)), φ = equationSentence t₁ t₂) ∧
           K = {B : Bundled.{max u w} L.Structure | B ⊨ T},
       K = classHSP K,
       classH K ⊆ K ∧ classS K ⊆ K ∧ classP K ⊆ K] := by
  tfae_have 1 ↔ 2 := isEquationalVariety_iff_exists_theory
  tfae_have 1 ↔ 3 := isEquationalVariety_iff_eq_classHSP
  tfae_have 3 ↔ 4 := eq_classHSP_iff
  tfae_finish

end Birkhoff

/-! ### Separation and Non-Vacuity Witnesses over `Language.ring` -/

section RingWitnesses

/-- Enumeration of the eight minimal finitary equational axioms defining associative unital rings
over `FirstOrder.Language.ring`. -/
inductive RingEquationalAxiom : Type
  /-- Associativity of addition `(x₀ + x₁) + x₂ ≈ x₀ + (x₁ + x₂)`. -/ | addAssoc
  /-- Left additive identity `0 + x₀ ≈ x₀`. -/ | zeroAdd
  /-- Left additive inverse `-x₀ + x₀ ≈ 0`. -/ | negAddCancel
  /-- Associativity of multiplication `(x₀ * x₁) * x₂ ≈ x₀ * (x₁ * x₂)`. -/ | mulAssoc
  /-- Left multiplicative identity `1 * x₀ ≈ x₀`. -/ | oneMul
  /-- Right multiplicative identity `x₀ * 1 ≈ x₀`. -/ | mulOne
  /-- Left distributivity `x₀ * (x₁ + x₂) ≈ x₀ * x₁ + x₀ * x₂`. -/ | leftDistrib
  /-- Right distributivity `(x₀ + x₁) * x₂ ≈ x₀ * x₂ + x₁ * x₂`. -/ | rightDistrib

/-- The finitary `Language.ring` equation associated to each `RingEquationalAxiom`. -/
def RingEquationalAxiom.toFinEquation : RingEquationalAxiom → Language.ring.FinEquation
  | .addAssoc => ⟨3, (Term.var 0 + Term.var 1) + Term.var 2, Term.var 0 + (Term.var 1 + Term.var 2)⟩
  | .zeroAdd => ⟨1, 0 + Term.var 0, Term.var 0⟩
  | .negAddCancel => ⟨1, -Term.var 0 + Term.var 0, 0⟩
  | .mulAssoc => ⟨3, (Term.var 0 * Term.var 1) * Term.var 2, Term.var 0 * (Term.var 1 * Term.var 2)⟩
  | .oneMul => ⟨1, 1 * Term.var 0, Term.var 0⟩
  | .mulOne => ⟨1, Term.var 0 * 1, Term.var 0⟩
  | .leftDistrib =>
    ⟨3, Term.var 0 * (Term.var 1 + Term.var 2), Term.var 0 * Term.var 1 + Term.var 0 * Term.var 2⟩
  | .rightDistrib =>
    ⟨3, (Term.var 0 + Term.var 1) * Term.var 2, Term.var 0 * Term.var 2 + Term.var 1 * Term.var 2⟩

/-- Explicit finitary equational axioms cutting out associative unital rings in `Language.ring`. -/
def ringFinEquations : Set Language.ring.FinEquation := Set.range RingEquationalAxiom.toFinEquation

/-- Definitional equality for `ringFinEquations`. -/
theorem ringFinEquations_def :
    ringFinEquations = Set.range RingEquationalAxiom.toFinEquation := rfl

/-- Explicit finitary equational axioms cutting out commutative rings in `Language.ring`. -/
def commRingFinEquations : Set Language.ring.FinEquation :=
  insert ⟨2, ringMulCommLHS, ringMulCommRHS⟩ ringFinEquations

/-- Definitional equality for `commRingFinEquations`. -/
theorem commRingFinEquations_def :
    commRingFinEquations = insert ⟨2, ringMulCommLHS, ringMulCommRHS⟩ ringFinEquations := rfl

/-- The class of associative unital rings in `Bundled.{w} Language.ring.Structure`. -/
def ringClass : Set (Bundled.{w} Language.ring.Structure) := modelsFinEquations ringFinEquations

/-- Definitional equality for `ringClass`. -/
theorem ringClass_def : ringClass.{w} = modelsFinEquations ringFinEquations := rfl

/-- The class of commutative rings in `Bundled.{w} Language.ring.Structure`. -/
def commRingClass : Set (Bundled.{w} Language.ring.Structure) :=
  modelsFinEquations commRingFinEquations

/-- Definitional equality for `commRingClass`. -/
theorem commRingClass_def : commRingClass.{w} = modelsFinEquations commRingFinEquations := rfl

/-- Every commutative ring in `commRingClass` belongs to `ringClass`. -/
theorem commRingClass_subset_ringClass : commRingClass.{w} ⊆ ringClass.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- The class `ringClass` of associative unital rings is an equational variety. -/
theorem isEquationalVariety_ringClass : IsEquationalVariety ringClass.{w} := ⟨ringFinEquations, rfl⟩

/-- **Separation witness (positive)**: `commRingClass` over `Language.ring` is an equational
variety. -/
theorem isEquationalVariety_commRingClass : IsEquationalVariety commRingClass.{w} :=
  ⟨commRingFinEquations, rfl⟩

private lemma compatibleRing_toStructure_eq {R : Type w} [Add R] [Mul R] [Neg R] [One R] [Zero R]
    (c₁ c₂ : FirstOrder.Ring.CompatibleRing R) : c₁.toStructure = c₂.toStructure := by
  apply Language.Structure.ext
  · funext _ f x
    cases f
    · exact (c₁.funMap_add x).trans (c₂.funMap_add x).symm
    · exact (c₁.funMap_mul x).trans (c₂.funMap_mul x).symm
    · exact (c₁.funMap_neg x).trans (c₂.funMap_neg x).symm
    · exact (c₁.funMap_zero x).trans (c₂.funMap_zero x).symm
    · exact (c₁.funMap_one x).trans (c₂.funMap_one x).symm
  · funext _ r
    exact Empty.elim r

private lemma satisfies_ringEquationalAxiom_of_ring (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] (ax : RingEquationalAxiom) :
    SatisfiesEquation R (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 := by
  cases ax <;> rw [RingEquationalAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;>
    simp [add_assoc, mul_assoc, left_distrib, right_distrib]

private lemma satisfies_mulComm_of_commRing (R : Type w) [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] : SatisfiesEquation R ringMulCommLHS ringMulCommRHS := by
  rw [satisfiesEquation_iff, ringMulCommLHS_def, ringMulCommRHS_def]; intro v; simp [mul_comm]

private lemma realize_zero_ne_realize_one (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] [Nontrivial R] :
    (0 : Language.ring.Term Empty).realize (Empty.elim : Empty → R) ≠
      (1 : Language.ring.Term Empty).realize (Empty.elim : Empty → R) := by simp

private lemma nontrivial_of_realize_zero_ne_realize_one (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R]
    (h : (0 : Language.ring.Term Empty).realize (Empty.elim : Empty → R) ≠
      (1 : Language.ring.Term Empty).realize (Empty.elim : Empty → R)) : Nontrivial R := by
  simp only [FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one] at h; exact ⟨⟨0, 1, h⟩⟩

private abbrev IsRingStruct {R : Type w} (inst : Ring R) (s : Language.ring.Structure R) : Prop :=
  (@FirstOrder.Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = s

section RingStructureLocalInstances

attribute [local instance] FirstOrder.Ring.addOfRingStructure FirstOrder.Ring.mulOfRingStructure
  FirstOrder.Ring.negOfRingStructure FirstOrder.Ring.zeroOfRingStructure
  FirstOrder.Ring.oneOfRingStructure FirstOrder.Ring.compatibleRingOfRingStructure
@[instance_reducible]
private def ringOfSatisfiesRingAxioms (R : Type w) [Language.ring.Structure R]
    (h : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation R (ax.toFinEquation).2.1 (ax.toFinEquation).2.2) : Ring R :=
  let h' (ax) := satisfiesEquation_iff.mp (h ax)
  Ring.ofMinimalAxioms
    (fun a b c ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .addAssoc ![a, b, c])
    (fun a ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .zeroAdd ![a])
    (fun a ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .negAddCancel ![a])
    (fun a b c ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .mulAssoc ![a, b, c])
    (fun a ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .oneMul ![a])
    (fun a ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .mulOne ![a])
    (fun a b c ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .leftDistrib ![a, b, c])
    (fun a b c ↦ by simpa [RingEquationalAxiom.toFinEquation] using h' .rightDistrib ![a, b, c])

@[instance_reducible]
private def commRingOfSatisfiesCommRingAxioms (R : Type w) [Language.ring.Structure R]
    (h : ∀ ax : RingEquationalAxiom,
      SatisfiesEquation R (ax.toFinEquation).2.1 (ax.toFinEquation).2.2)
    (hcomm : SatisfiesEquation R ringMulCommLHS ringMulCommRHS) : CommRing R :=
  { ringOfSatisfiesRingAxioms R h with
    mul_comm := fun a b ↦ by
      have hab := satisfiesEquation_iff.mp hcomm ![a, b]
      rw [ringMulCommLHS_def, ringMulCommRHS_def] at hab; simpa using hab }

private lemma compatible_of_ringStructure (R : Type w) [hR : Language.ring.Structure R] :
    (@FirstOrder.Ring.compatibleRingOfRing R _ _ _ _ _).toStructure = hR :=
  compatibleRing_toStructure_eq (FirstOrder.Ring.compatibleRingOfRing R)
    (FirstOrder.Ring.compatibleRingOfRingStructure R)

end RingStructureLocalInstances
/-- A bundled `Language.ring`-structure `A` belongs to `ringClass` iff `A` carries a `Ring`
structure whose induced `Language.ring.Structure` equals `A.str`. -/
theorem mem_ringClass_iff {A : Bundled.{w} Language.ring.Structure} :
    A ∈ ringClass.{w} ↔
      ∃ inst : Ring A,
        (@FirstOrder.Ring.compatibleRingOfRing A
          inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = A.str := by
  rcases A with ⟨R, str⟩
  change Bundled.mk R str ∈ ringClass.{w} ↔ ∃ inst : Ring R, IsRingStruct inst str
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · have hax : ∀ ax : RingEquationalAxiom,
        @SatisfiesEquation Language.ring R str _ (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 :=
      fun ax ↦ hA ax.toFinEquation ⟨ax, rfl⟩
    exact ⟨@ringOfSatisfiesRingAxioms R str hax, @compatible_of_ringStructure R str⟩
  · subst hstr; rw [ringClass_def, mem_modelsFinEquations_iff, ringFinEquations_def]
    rintro _ ⟨ax, rfl⟩
    exact @satisfies_ringEquationalAxiom_of_ring R inst
      (@FirstOrder.Ring.compatibleRingOfRing R
        inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero) ax

/-- A bundled `Language.ring`-structure `A` belongs to `commRingClass` iff `A` carries a `CommRing`
structure whose induced `Language.ring.Structure` equals `A.str`. -/
theorem mem_commRingClass_iff {A : Bundled.{w} Language.ring.Structure} :
    A ∈ commRingClass.{w} ↔
      ∃ inst : CommRing A,
        (@FirstOrder.Ring.compatibleRingOfRing A
          inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = A.str := by
  rcases A with ⟨R, str⟩
  change Bundled.mk R str ∈ commRingClass.{w} ↔ ∃ inst : CommRing R, IsRingStruct inst.toRing str
  refine ⟨fun hA ↦ ?_, fun ⟨inst, hstr⟩ ↦ ?_⟩
  · rw [commRingClass_def, mem_modelsFinEquations_iff, commRingFinEquations_def] at hA
    have hcomm := hA ⟨2, ringMulCommLHS, ringMulCommRHS⟩ (Set.mem_insert _ _)
    have hax : ∀ ax : RingEquationalAxiom,
        @SatisfiesEquation Language.ring R str _ (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 :=
      fun ax ↦ hA ax.toFinEquation (Set.mem_insert_of_mem _ ⟨ax, rfl⟩)
    exact ⟨@commRingOfSatisfiesCommRingAxioms R str hax hcomm,
      @compatible_of_ringStructure R str⟩
  · subst hstr; rw [commRingClass_def, mem_modelsFinEquations_iff, commRingFinEquations_def]
    rintro e (rfl | ⟨ax, rfl⟩)
    · exact @satisfies_mulComm_of_commRing R inst (@FirstOrder.Ring.compatibleRingOfRing R
        inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero)
    · exact @satisfies_ringEquationalAxiom_of_ring R inst.toRing
        (@FirstOrder.Ring.compatibleRingOfRing R
          inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero) ax

/-- The class of nontrivial associative unital rings (`0 ≠ 1`) in
`Bundled.{w} Language.ring.Structure`. -/
def nontrivialRingClass : Set (Bundled.{w} Language.ring.Structure) :=
  {A : Bundled.{w} Language.ring.Structure | A ∈ ringClass.{w} ∧
    (0 : Language.ring.Term Empty).realize (Empty.elim : Empty → A) ≠
      (1 : Language.ring.Term Empty).realize (Empty.elim : Empty → A)}

/-- Definitional equality for `nontrivialRingClass`. -/
theorem nontrivialRingClass_def :
    nontrivialRingClass.{w} =
      {A : Bundled.{w} Language.ring.Structure | A ∈ ringClass.{w} ∧
        (0 : Language.ring.Term Empty).realize (Empty.elim : Empty → A) ≠
          (1 : Language.ring.Term Empty).realize (Empty.elim : Empty → A)} := rfl

/-- `A ∈ nontrivialRingClass` iff `A` carries a compatible `Ring` structure and is `Nontrivial`. -/
theorem mem_nontrivialRingClass_iff {A : Bundled.{w} Language.ring.Structure} :
    A ∈ nontrivialRingClass.{w} ↔
      ∃ inst : Ring A,
        (@FirstOrder.Ring.compatibleRingOfRing A
          inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = A.str ∧
          Nontrivial A := by
  rw [nontrivialRingClass_def, Set.mem_ofPred_eq, mem_ringClass_iff]
  rcases A with ⟨R, str⟩
  change ((∃ inst : Ring R, IsRingStruct inst str) ∧
    @Term.realize Language.ring R str Empty Empty.elim 0 ≠
      @Term.realize Language.ring R str Empty Empty.elim 1) ↔
    ∃ inst : Ring R, IsRingStruct inst str ∧ Nontrivial R
  refine ⟨fun ⟨⟨inst, hstr⟩, hne⟩ ↦ ?_, fun ⟨inst, hstr, hnt⟩ ↦ ?_⟩
  · subst hstr
    exact ⟨inst, rfl, @nontrivial_of_realize_zero_ne_realize_one R inst
      (@FirstOrder.Ring.compatibleRingOfRing R
        inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero) hne⟩
  · subst hstr
    exact ⟨⟨inst, rfl⟩, @realize_zero_ne_realize_one R inst
      (@FirstOrder.Ring.compatibleRingOfRing R
        inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero) hnt⟩

/-- Universe-lifted ring of integers `ULift.{w} ℤ` as a bundled `Language.ring`-structure. -/
def uliftIntBundled : Bundled.{w} Language.ring.Structure :=
  ⟨ULift.{w} ℤ, (FirstOrder.Ring.compatibleRingOfRing (ULift.{w} ℤ)).toStructure⟩

/-- Definitional equality for `uliftIntBundled`. -/
theorem uliftIntBundled_def :
    uliftIntBundled.{w} =
      ⟨ULift.{w} ℤ, (FirstOrder.Ring.compatibleRingOfRing (ULift.{w} ℤ)).toStructure⟩ := rfl

/-- `ULift.{w} ℤ` belongs to `commRingClass`. -/
theorem uliftIntBundled_mem_commRingClass : uliftIntBundled.{w} ∈ commRingClass.{w} :=
  mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing (ULift.{w} ℤ)), rfl⟩

/-- `ULift.{w} ℤ` belongs to `nontrivialRingClass`. -/
theorem uliftIntBundled_mem_nontrivialRingClass : uliftIntBundled.{w} ∈ nontrivialRingClass.{w} :=
  mem_nontrivialRingClass_iff.mpr
    ⟨(inferInstance : Ring (ULift.{w} ℤ)), rfl, ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ by cases h⟩⟩⟩

/-- Bundled `Language.ring`-structure on `2 × 2` matrices over `ULift.{w} ℤ`. -/
def matrixUliftIntBundled : Bundled.{w} Language.ring.Structure :=
  ⟨Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ),
    (FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ))).toStructure⟩

/-- Definitional equality for `matrixUliftIntBundled`. -/
theorem matrixUliftIntBundled_def :
    matrixUliftIntBundled.{w} = ⟨Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ),
      (FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ))).toStructure⟩ :=
  rfl

/-- `Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ)` belongs to `ringClass`. -/
theorem matrixUliftIntBundled_mem_ringClass : matrixUliftIntBundled.{w} ∈ ringClass.{w} :=
  mem_ringClass_iff.mpr ⟨(inferInstance : Ring (Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ))), rfl⟩

/-- `Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ)` does not belong to `commRingClass`. -/
theorem matrixUliftIntBundled_notMem_commRingClass :
    matrixUliftIntBundled.{w} ∉ commRingClass.{w} := by
  intro hmem
  let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
  let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ))
  have hsat : SatisfiesEquation (Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ))
      ringMulCommLHS ringMulCommRHS :=
    mem_modelsFinEquations_iff.mp hmem ⟨2, ringMulCommLHS, ringMulCommRHS⟩ (Set.mem_insert _ _)
  let iso : Matrix (Fin 2) (Fin 2) ℤ ≃[Language.ring] Matrix (Fin 2) (Fin 2) (ULift.{w} ℤ) :=
    FirstOrder.Ring.languageEquivEquivRingEquiv.symm
      ((ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).symm.mapMatrix)
  exact not_matrix_int_satisfiesEquation_mul_comm (iso.satisfiesEquation_iff.mpr hsat)

/-- The terminal structure `PUnit` does not belong to `nontrivialRingClass` (`0 = 1`). -/
theorem punit_notMem_nontrivialRingClass :
    Bundled.of (c := Language.ring.Structure) PUnit.{w + 1} ∉ nontrivialRingClass.{w} :=
  fun h ↦ h.2 (@Subsingleton.elim PUnit.{w + 1} inferInstance _ _)

/-- The terminal structure `PUnit` belongs to `classP nontrivialRingClass` via the empty product. -/
theorem punit_mem_classP_nontrivialRingClass :
    Bundled.of (c := Language.ring.Structure) PUnit.{w + 1} ∈ classP nontrivialRingClass.{w} :=
  punit_mem_classP nontrivialRingClass.{w}

/-- Over any algebraic language `L`, the quotient `R / ⊤` of a nonempty `L`-structure `R` modulo
`⊤` is `L`-isomorphic to `PUnit`. -/
noncomputable def topQuotientEquivPUnit {L : Language.{u, v}} [L.IsAlgebraic]
    (R : Type w) [L.Structure R] [Nonempty R] :
    (⊤ : L.Congruence R).Quotient ≃[L] PUnit.{w' + 1} where
  toFun _ := PUnit.unit
  invFun _ := (⊤ : L.Congruence R).toQuotient (Classical.arbitrary R)
  left_inv q := by
    induction q using Congruence.induction_on with | h _ =>
    exact Congruence.toQuotient_eq_iff.mpr (Congruence.top_rel _ _)
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' {_} r := isEmptyElim r

/-- Applying `topQuotientEquivPUnit R` maps every quotient element to `PUnit.unit`. -/
@[simp] theorem topQuotientEquivPUnit_apply {L : Language.{u, v}} [L.IsAlgebraic]
    (R : Type w) [L.Structure R] [Nonempty R] (q : (⊤ : L.Congruence R).Quotient) :
    (topQuotientEquivPUnit R : (⊤ : L.Congruence R).Quotient ≃[L] PUnit.{w' + 1}) q =
      PUnit.unit := rfl

/-- The inverse of `topQuotientEquivPUnit R` sends `u : PUnit` to the class of
`Classical.arbitrary R`. -/
@[simp] theorem topQuotientEquivPUnit_symm_apply {L : Language.{u, v}} [L.IsAlgebraic]
    (R : Type w) [L.Structure R] [Nonempty R] (u : PUnit.{w' + 1}) :
    (topQuotientEquivPUnit R : (⊤ : L.Congruence R).Quotient ≃[L] PUnit.{w' + 1}).symm u =
      (⊤ : L.Congruence R).toQuotient (Classical.arbitrary R) := rfl

/-- `PUnit` belongs to `classH nontrivialRingClass` via `Hom.terminal` out of `ULift ℤ`. -/
theorem punit_mem_classH_nontrivialRingClass :
    Bundled.of (c := Language.ring.Structure) PUnit.{w + 1} ∈ classH nontrivialRingClass.{w} :=
  ⟨uliftIntBundled.{w}, uliftIntBundled_mem_nontrivialRingClass,
    Hom.terminal Language.ring uliftIntBundled.{w}, fun ⟨⟩ ↦ ⟨ULift.up 0, rfl⟩⟩

/-- `nontrivialRingClass` fails closure under indexed direct products `classP`. -/
theorem not_classP_nontrivialRingClass_subset :
    ¬ classP nontrivialRingClass.{w} ⊆ nontrivialRingClass.{w} :=
  fun hP ↦ punit_notMem_nontrivialRingClass (hP punit_mem_classP_nontrivialRingClass)

/-- `nontrivialRingClass` fails closure under homomorphic images `classH`. -/
theorem not_classH_nontrivialRingClass_subset :
    ¬ classH nontrivialRingClass.{w} ⊆ nontrivialRingClass.{w} :=
  fun hH ↦ punit_notMem_nontrivialRingClass (hH punit_mem_classH_nontrivialRingClass)

/-- **Separation witness (negative)**: `nontrivialRingClass` over `Language.ring` is not an
equational variety. -/
theorem not_isEquationalVariety_nontrivialRingClass :
    ¬ IsEquationalVariety nontrivialRingClass.{w} :=
  fun hvar ↦ not_classP_nontrivialRingClass_subset
    ((isEquationalVariety_iff_closed.mp hvar).2.2)

/-- Non-vacuity witness: `commRingClass` is a proper, nonempty equational variety. -/
theorem exists_isEquationalVariety_nontrivial :
    ∃ K : Set (Bundled.{w} Language.ring.Structure),
      uliftIntBundled.{w} ∈ K ∧ matrixUliftIntBundled.{w} ∉ K ∧ IsEquationalVariety K :=
  ⟨commRingClass.{w}, uliftIntBundled_mem_commRingClass,
    matrixUliftIntBundled_notMem_commRingClass, isEquationalVariety_commRingClass⟩

/-- Non-tautology witness: `nontrivialRingClass` is a nonempty class that is not a variety. -/
theorem exists_not_isEquationalVariety_nontrivial :
    ∃ K : Set (Bundled.{w} Language.ring.Structure),
      uliftIntBundled.{w} ∈ K ∧ ¬ IsEquationalVariety K :=
  ⟨nontrivialRingClass.{w}, uliftIntBundled_mem_nontrivialRingClass,
    not_isEquationalVariety_nontrivialRingClass⟩

end RingWitnesses

end FirstOrder.Language

module

public import PaperLib.Algebra.Universal.Modularity.Basic
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect

import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn

/-!
# Nonempty Algebra Classes, Ultraproducts, Finite Subdirect Irreducibility, and Jónsson's Lemma

This module develops nonempty universal-algebraic class operators, ultraproduct closures, finite
ultrapower rigidity, finitely subdirectly irreducible structures, and Jónsson's Lemma over
`FirstOrder.Language` under standard Lean axioms:

- **Nonempty algebra classes, subalgebras, and varieties**: `IsAlgebraClass`, `algClassS`,
  `algVariety`, and `Variety.algClass`, with closure under `classH`, `algClassS`, `classP`, and
  binary products, collapse to `classHSP` under `[Nonempty L.Constants]`, and equational
  characterization over algebraic languages.
- **Ultraproducts and finite ultrapower rigidity**: `classPu` (`classPu K ⊆ classH (classP K)`),
  the canonical `L`-isomorphism `ultraproductEquivOfFinite` identifying any finite `L`-structure
  `M` with `(u : Filter ι).Product (fun _ : ι ↦ M)` (with no finiteness restriction on `L`), and
  singleton collapse `classPu {A}` for finite `A`.
- **Finitely subdirectly irreducible structures and Jónsson's Lemma**:
  `IsFinitelySubdirectlyIrreducible` (`InfIrred (⊥ : L.Congruence M)`), `classFSI`, quotient
  correspondence, **Jónsson's Lemma** (`jonsson_lemma`) proving
  `classFSI (classHSP K) ⊆ classH (algClassS (classPu K))` for congruence-distributive varieties,
  and the finite-generator corollary `classFSI_classHSP_singleton_subset`.
- **Ring separation witnesses (`FirstOrder.Language.ring`)**: `ZMod 2` and every domain (including
  `ℤ`) are finitely subdirectly irreducible, `ℤ` is not subdirectly irreducible, and `ZMod 6` is
  not finitely subdirectly irreducible.

## Main definitions

- `PaperLib.FirstOrder.Language.IsAlgebraClass`, `PaperLib.FirstOrder.Language.algClassS`,
  `PaperLib.FirstOrder.Language.algVariety`, `PaperLib.FirstOrder.Language.Variety.algClass`:
  nonempty algebra classes, nonempty subalgebra operator `S⁺`, and nonempty varieties.
- `PaperLib.FirstOrder.Language.classPu`,
  `PaperLib.FirstOrder.Language.ultraproductDiagEmbedding`,
  `PaperLib.FirstOrder.Language.ultraproductPureEquiv`,
  `PaperLib.FirstOrder.Language.ultraproductEquivOfFinite`: ultraproduct class operator `P_u`,
  diagonal embedding, principal ultrapower isomorphism, and finite ultrapower rigidity isomorphism.
- `PaperLib.FirstOrder.Language.IsFinitelySubdirectlyIrreducible`,
  `PaperLib.FirstOrder.Language.classFSI`: finitely subdirectly irreducible structures and the
  `FSI` subclass operator.

## Main results

- `PaperLib.FirstOrder.Language.mem_algVariety_iff_modelsFinEquations`,
  `PaperLib.FirstOrder.Language.algVariety_eq_variety_algClass`: equational characterization of
  nonempty varieties over algebraic languages.
- `PaperLib.FirstOrder.Language.classPu_singleton_of_finite`,
  `PaperLib.FirstOrder.Language.classH_algClassS_classPu_singleton_of_finite`,
  `PaperLib.FirstOrder.Language.classH_classS_classPu_singleton_of_finite`: finite ultrapower
  singleton collapse.
- `PaperLib.FirstOrder.Language.Congruence.isFinitelySubdirectlyIrreducible_quotient_iff`,
  `PaperLib.FirstOrder.Language.jonsson_lemma`,
  `PaperLib.FirstOrder.Language.jonsson_lemma_classS`,
  `PaperLib.FirstOrder.Language.classFSI_classHSP_singleton_subset`: quotient correspondence for
  `FSI`, Jónsson's Lemma, and its finite-generator corollary.
- `PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_of_isDomain`,
  `PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_zmod2`,
  `PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_int`,
  `PaperLib.FirstOrder.Language.not_isSubdirectlyIrreducible_int`,
  `PaperLib.FirstOrder.Language.not_isFinitelySubdirectlyIrreducible_zmod6`: ring separation
  witnesses.

## References

- B. Jónsson, *Algebras whose congruence lattices are distributive*, Mathematica Scandinavica
  **21** (1967), 110–121, `doi:10.7146/math.scand.a-10850`.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics
  **78**, Springer-Verlag, New York, 1981, `doi:10.1007/978-1-4613-8130-3`.
* Wesley Fussner, Andrew Tedder, *Revisiting Interpolation in Relevant Logics*, arXiv:2511.22495
  (2025) (source licensed under CC BY 4.0).

## Tags

universal algebra, ultraproduct, finitely subdirectly irreducible, Jónsson's lemma
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder
open Filter
open CategoryTheory (Bundled)

/-! ### Nonempty Algebra Classes, Nonempty Subalgebras, and Nonempty Varieties -/

section NonemptyAlgebraClasses

variable {L : Language.{u, v}}

/-- A class `K` of bundled `L`-structures is an *algebra class* (in the classical universal-algebra
sense requiring nonempty carriers) if every `A ∈ K` is `Nonempty`. -/
@[expose] def IsAlgebraClass (K : Set (Bundled.{w} L.Structure)) : Prop := ∀ A ∈ K, Nonempty A

/-- Definitional equality for `IsAlgebraClass`. -/
theorem isAlgebraClass_def (K : Set (Bundled.{w} L.Structure)) :
    IsAlgebraClass K = ∀ A ∈ K, Nonempty A := rfl

/-- Pointwise characterization of `IsAlgebraClass K`. -/
@[grind =] theorem isAlgebraClass_iff {K : Set (Bundled.{w} L.Structure)} :
    IsAlgebraClass K ↔ ∀ A ∈ K, Nonempty A := Iff.rfl

/-- The empty class vacuously satisfies `IsAlgebraClass`. -/
@[simp] theorem isAlgebraClass_empty : IsAlgebraClass (∅ : Set (Bundled.{w} L.Structure)) :=
  fun _ h ↦ False.elim h

/-- A singleton class `{A}` satisfies `IsAlgebraClass` iff `Nonempty A`. -/
@[simp] theorem isAlgebraClass_singleton {A : Bundled.{w} L.Structure} :
    IsAlgebraClass ({A} : Set (Bundled.{w} L.Structure)) ↔ Nonempty A := by simp [IsAlgebraClass]

/-- `IsAlgebraClass` is downward closed under class inclusion. -/
theorem IsAlgebraClass.mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂)
    (hK₂ : IsAlgebraClass K₂) : IsAlgebraClass K₁ := fun A hA ↦ hK₂ A (h hA)

/-- Over a language with at least one constant symbol, every class of `L`-structures is an algebra
class because constant interpretations inhabit every carrier. -/
theorem isAlgebraClass_of_nonempty_constants [Nonempty L.Constants]
    (K : Set (Bundled.{w} L.Structure)) : IsAlgebraClass K :=
  fun A _ ↦ ⟨(Classical.arbitrary L.Constants : A)⟩

/-- Homomorphic images of nonempty structures are nonempty: `IsAlgebraClass` is preserved by
`classH`. -/
theorem IsAlgebraClass.classH {K : Set (Bundled.{w} L.Structure)} (hK : IsAlgebraClass K) :
    IsAlgebraClass (classH K) := fun _ ⟨A, hA, f, _⟩ ↦ (hK A hA).map f

/-- Indexed direct products of nonempty structures are nonempty (even over an empty index type):
`IsAlgebraClass` is preserved by `classP`. -/
theorem IsAlgebraClass.classP {K : Set (Bundled.{w} L.Structure)} (hK : IsAlgebraClass K) :
    IsAlgebraClass (classP K) := by
  rintro B ⟨ι, A, hA, ⟨e⟩⟩
  exact (Classical.nonempty_pi.mpr fun i ↦ hK (A i) (hA i)).map e.symm

/-- Binary Cartesian products of members of `K` belong to `classP K` via `ULift Bool`-indexed
products. -/
theorem prod_mem_classP {K : Set (Bundled.{w} L.Structure)} {A₁ A₂ : Bundled.{w} L.Structure}
    (h₁ : A₁ ∈ K) (h₂ : A₂ ∈ K) :
    Bundled.of (c := L.Structure) (A₁ × A₂) ∈ classP K := by
  let fam : ULift.{w} Bool → Bundled.{w} L.Structure := fun b ↦ bif b.down then A₁ else A₂
  have hfam : ∀ b, fam b ∈ K := fun ⟨b⟩ ↦ by cases b; exacts [h₂, h₁]
  let e : (A₁ × A₂) ≃[L] ∀ b : ULift.{w} Bool, fam b :=
    { toFun := fun p b ↦ match b with | ⟨true⟩ => p.1 | ⟨false⟩ => p.2
      invFun := fun g ↦ (g ⟨true⟩, g ⟨false⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun g ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl
      map_fun' := fun _ _ ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl
      map_rel' := fun _ _ ↦ by
        rw [pi_relMap, prod_relMap]
        exact ⟨fun h ↦ ⟨h ⟨true⟩, h ⟨false⟩⟩, fun h ⟨b⟩ ↦ by cases b; exacts [h.2, h.1]⟩ }
  exact ⟨ULift.{w} Bool, fam, hfam, ⟨e⟩⟩

/-- Nonempty subalgebra class operator `S⁺(K)`: bundled `L`-structures that are `Nonempty` and
embed into some `A ∈ K`. -/
@[expose] def algClassS (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure | Nonempty B ∧ B ∈ classS K}

/-- Definitional equality for `algClassS`. -/
theorem algClassS_def (K : Set (Bundled.{w} L.Structure)) :
    algClassS K = {B : Bundled.{w} L.Structure | Nonempty B ∧ B ∈ classS K} := rfl

/-- Membership characterization for `algClassS K`. -/
@[simp, grind =] theorem mem_algClassS_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} : B ∈ algClassS K ↔ Nonempty B ∧ B ∈ classS K := Iff.rfl

/-- Every member of `algClassS K` belongs to `classS K`. -/
theorem algClassS_subset_classS (K : Set (Bundled.{w} L.Structure)) :
    algClassS K ⊆ classS K := fun _ h ↦ h.2

/-- `algClassS K` is always an algebra class of nonempty structures. -/
theorem isAlgebraClass_algClassS (K : Set (Bundled.{w} L.Structure)) :
    IsAlgebraClass (algClassS K) := fun _ h ↦ h.1

/-- `algClassS` of the empty class is empty. -/
@[simp] theorem algClassS_empty : algClassS (∅ : Set (Bundled.{w} L.Structure)) = ∅ := by ext; simp

/-- `algClassS` is extensive on any nonempty algebra class `K`. -/
theorem subset_algClassS {K : Set (Bundled.{w} L.Structure)} (hK : IsAlgebraClass K) :
    K ⊆ algClassS K := fun A hA ↦ ⟨hK A hA, subset_classS K hA⟩

/-- `algClassS` is monotone with respect to class inclusion. -/
theorem algClassS_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    algClassS K₁ ⊆ algClassS K₂ := fun _ ⟨hne, hS⟩ ↦ ⟨hne, classS_mono h hS⟩

/-- `algClassS K` is closed under `L`-isomorphisms. -/
theorem mem_algClassS_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ algClassS K) (e : A ≃[L] B) : B ∈ algClassS K :=
  ⟨hA.1.map e, mem_classS_of_equiv hA.2 e⟩

/-- `algClassS` is idempotent: `algClassS (algClassS K) = algClassS K`. -/
@[simp] theorem algClassS_idem (K : Set (Bundled.{w} L.Structure)) :
    algClassS (algClassS K) = algClassS K := by
  refine Set.Subset.antisymm (fun B ⟨hne, hS⟩ ↦ ⟨hne, ?_⟩)
    (subset_algClassS (isAlgebraClass_algClassS K))
  simpa only [classS_idem] using classS_mono (algClassS_subset_classS K) hS

/-- `B ∈ algClassS K` if and only if `B` is `L`-isomorphic to a nonempty `L`-substructure of some
`A ∈ K`. -/
theorem mem_algClassS_iff_exists_nonempty_substructure {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ algClassS K ↔
      ∃ A ∈ K, ∃ S : L.Substructure A, (S : Set A).Nonempty ∧ Nonempty (B ≃[L] S) := by
  rw [mem_algClassS_iff, mem_classS_iff_exists_substructure]
  refine ⟨fun ⟨⟨b⟩, A, hA, S, ⟨e⟩⟩ ↦ ⟨A, hA, S, ⟨(e b).val, (e b).property⟩, ⟨e⟩⟩, ?_⟩
  rintro ⟨A, hA, S, ⟨a, ha⟩, ⟨e⟩⟩
  exact ⟨⟨e.symm ⟨a, ha⟩⟩, A, hA, S, ⟨e⟩⟩

/-- Over a language with at least one constant symbol, `algClassS K = classS K` because every
substructure contains the constant interpretations and is therefore nonempty. -/
theorem algClassS_eq_classS [Nonempty L.Constants] (K : Set (Bundled.{w} L.Structure)) :
    algClassS K = classS K := by
  ext B
  simp only [mem_algClassS_iff, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨(Classical.arbitrary L.Constants : B)⟩

/-- Nonempty substructures of homomorphic images are homomorphic images of nonempty substructures:
`algClassS (classH K) ⊆ classH (algClassS K)`. -/
theorem algClassS_classH_subset (K : Set (Bundled.{w} L.Structure)) :
    algClassS (classH K) ⊆ classH (algClassS K) := by
  rintro B ⟨⟨b₀⟩, C, ⟨A, hA, g, hg⟩, ⟨e⟩⟩
  let R : L.Substructure C := e.toHom.range
  let U : L.Substructure A := R.comap g
  obtain ⟨a₀, ha₀⟩ := hg (e b₀)
  have hU_ne : Nonempty U := ⟨⟨a₀, b₀, ha₀.symm⟩⟩
  let gRes : U →[L] R := (g.domRestrict U).codRestrict R fun u ↦ u.property
  have hgRes : Function.Surjective gRes := by
    rintro ⟨y, hy⟩; obtain ⟨a, rfl⟩ := hg y; exact ⟨⟨a, hy⟩, rfl⟩
  exact ⟨Bundled.of (c := L.Structure) U, ⟨hU_ne, A, hA, ⟨U.subtype⟩⟩,
    e.equivRange.symm.toHom.comp gRes, e.equivRange.symm.surjective.comp hgRes⟩

/-- Nonempty variety generated by `K`: bundled `L`-structures in `classHSP K` whose carrier is
`Nonempty`. -/
@[expose] def algVariety (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B ∈ classHSP K | Nonempty B}

/-- Definitional equality for `algVariety`. -/
theorem algVariety_def (K : Set (Bundled.{w} L.Structure)) :
    algVariety K = {B ∈ classHSP K | Nonempty B} := rfl

/-- Membership characterization for `algVariety K`. -/
@[simp, grind =] theorem mem_algVariety_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} : B ∈ algVariety K ↔ B ∈ classHSP K ∧ Nonempty B := Iff.rfl

/-- Every member of `algVariety K` lies in `classHSP K`. -/
theorem algVariety_subset_classHSP (K : Set (Bundled.{w} L.Structure)) :
    algVariety K ⊆ classHSP K := fun _ h ↦ h.1

/-- `algVariety K` is always an algebra class of nonempty structures. -/
theorem isAlgebraClass_algVariety (K : Set (Bundled.{w} L.Structure)) :
    IsAlgebraClass (algVariety K) := fun _ h ↦ h.2

/-- Every nonempty algebra class `K` is contained in `algVariety K`. -/
theorem subset_algVariety {K : Set (Bundled.{w} L.Structure)} (hK : IsAlgebraClass K) :
    K ⊆ algVariety K := fun A hA ↦ ⟨subset_classHSP K hA, hK A hA⟩

/-- `algVariety` is monotone with respect to class inclusion. -/
theorem algVariety_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    algVariety K₁ ⊆ algVariety K₂ := fun _ ⟨hHSP, hne⟩ ↦ ⟨classHSP_mono h hHSP, hne⟩

/-- `algVariety K` is closed under `L`-isomorphisms. -/
theorem mem_algVariety_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ algVariety K) (e : A ≃[L] B) : B ∈ algVariety K :=
  ⟨mem_classHSP_of_equiv hA.1 e, hA.2.map e⟩

/-- `algVariety K` is closed under homomorphic images `classH`. -/
theorem classH_algVariety_subset (K : Set (Bundled.{w} L.Structure)) :
    classH (algVariety K) ⊆ algVariety K := fun B hB ↦ by
  refine ⟨?_, (isAlgebraClass_algVariety K).classH B hB⟩
  simpa only [classH_classHSP] using classH_mono (algVariety_subset_classHSP K) hB

/-- `algVariety K` is closed under nonempty substructures `algClassS`. -/
theorem algClassS_algVariety_subset (K : Set (Bundled.{w} L.Structure)) :
    algClassS (algVariety K) ⊆ algVariety K := fun _ ⟨hne, hS⟩ ↦ by
  refine ⟨?_, hne⟩
  simpa only [classS_classHSP] using classS_mono (algVariety_subset_classHSP K) hS

/-- `algVariety K` is closed under indexed direct products `classP`. -/
theorem classP_algVariety_subset (K : Set (Bundled.{w} L.Structure)) :
    classP (algVariety K) ⊆ algVariety K := fun B hB ↦ by
  refine ⟨?_, (isAlgebraClass_algVariety K).classP B hB⟩
  simpa only [classP_classHSP] using classP_mono (algVariety_subset_classHSP K) hB

/-- `algVariety` is idempotent: `algVariety (algVariety K) = algVariety K`. -/
@[simp] theorem algVariety_idem (K : Set (Bundled.{w} L.Structure)) :
    algVariety (algVariety K) = algVariety K := by
  refine Set.Subset.antisymm (fun _ ⟨hHSP, hne⟩ ↦ ⟨?_, hne⟩)
    (subset_algVariety (isAlgebraClass_algVariety K))
  simpa only [classHSP_idem] using classHSP_mono (algVariety_subset_classHSP K) hHSP

/-- Every indexed direct product of members of `algVariety K` belongs to `algVariety K`. -/
theorem pi_mem_algVariety {K : Set (Bundled.{w} L.Structure)} {ι : Type w}
    {A : ι → Bundled.{w} L.Structure} (hA : ∀ i, A i ∈ algVariety K) :
    Bundled.of (c := L.Structure) (∀ i, A i) ∈ algVariety K :=
  classP_algVariety_subset K (pi_mem_classP hA)

/-- Binary direct products of members of `algVariety K` belong to `algVariety K`. -/
theorem prod_mem_algVariety {K : Set (Bundled.{w} L.Structure)}
    {A₁ A₂ : Bundled.{w} L.Structure} (h₁ : A₁ ∈ algVariety K) (h₂ : A₂ ∈ algVariety K) :
    Bundled.of (c := L.Structure) (A₁ × A₂) ∈ algVariety K :=
  classP_algVariety_subset K (prod_mem_classP h₁ h₂)

/-- Operator presentation of `algVariety K` as `classH (algClassS (classP K))`. -/
theorem algVariety_eq_classH_algClassS_classP (K : Set (Bundled.{w} L.Structure)) :
    algVariety K = classH (algClassS (classP K)) := by
  ext B
  simp only [mem_algVariety_iff, classHSP_def, mem_classH_iff, mem_algClassS_iff]
  refine ⟨fun ⟨⟨C, hC, f, hf⟩, ⟨b⟩⟩ ↦ ?_,
    fun ⟨C, ⟨hC_ne, hC⟩, f, hf⟩ ↦ ⟨⟨C, hC, f, hf⟩, hC_ne.map f⟩⟩
  obtain ⟨c, _⟩ := hf b
  exact ⟨C, ⟨⟨c⟩, hC⟩, f, hf⟩

/-- Over a language with at least one constant symbol, `algVariety K = classHSP K`. -/
theorem algVariety_eq_classHSP [Nonempty L.Constants] (K : Set (Bundled.{w} L.Structure)) :
    algVariety K = classHSP K := by
  ext B
  simp only [mem_algVariety_iff, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨(Classical.arbitrary L.Constants : B)⟩

/-- Over an algebraic language `L`, membership in `algVariety K` (in carrier universe `max u w`) is
characterized by nonemptiness together with satisfaction of `finEquationalTheory K`. -/
theorem mem_algVariety_iff_modelsFinEquations [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} {B : Bundled.{max u w} L.Structure} :
    B ∈ algVariety K ↔ Nonempty B ∧ B ∈ modelsFinEquations (finEquationalTheory K) := by
  rw [mem_algVariety_iff, modelsFinEquations_finEquationalTheory_eq_classHSP, and_comm]

namespace Variety

/-- The class of nonempty bundled `L`-structures in universe `w` modeling a syntactic variety
`V : L.Variety`. -/
@[expose] def algClass (V : L.Variety) : Set (Bundled.{w} L.Structure) :=
  {B ∈ modelsFinEquations.{u, v, w} V.equations | Nonempty B}

/-- Definitional equality for `Variety.algClass`. -/
theorem algClass_def (V : L.Variety) :
    algClass V = {B ∈ modelsFinEquations.{u, v, w} V.equations | Nonempty B} := rfl

/-- Membership characterization for `Variety.algClass`. -/
@[simp, grind =] theorem mem_algClass_iff {V : L.Variety} {B : Bundled.{w} L.Structure} :
    B ∈ algClass V ↔ B ∈ modelsFinEquations V.equations ∧ Nonempty B := Iff.rfl

/-- `B ∈ Variety.algClass V` iff `V.Models B` and `Nonempty B`. -/
theorem mem_algClass_iff_models {V : L.Variety} {B : Bundled.{w} L.Structure} :
    B ∈ algClass V ↔ V.Models B ∧ Nonempty B := Iff.rfl

/-- `Variety.algClass V` is contained in `modelsFinEquations V.equations`. -/
theorem algClass_subset_modelsFinEquations (V : L.Variety) :
    (algClass V : Set (Bundled.{w} L.Structure)) ⊆ modelsFinEquations V.equations := fun _ h ↦ h.1

/-- `Variety.algClass V` is an algebra class of nonempty structures. -/
theorem isAlgebraClass_algClass (V : L.Variety) :
    IsAlgebraClass (algClass V : Set (Bundled.{w} L.Structure)) := fun _ h ↦ h.2

/-- `Variety.algClass V` is closed under homomorphic images `classH`. -/
theorem classH_algClass_subset (V : L.Variety) :
    classH (algClass V : Set (Bundled.{w} L.Structure)) ⊆ algClass V :=
  fun B hB ↦ ⟨classH_subset_modelsFinEquations (algClass_subset_modelsFinEquations V) hB,
    (isAlgebraClass_algClass V).classH B hB⟩

/-- `Variety.algClass V` is closed under nonempty substructures `algClassS`. -/
theorem algClassS_algClass_subset (V : L.Variety) :
    algClassS (algClass V : Set (Bundled.{w} L.Structure)) ⊆ algClass V :=
  fun _ ⟨hne, hS⟩ ↦
    ⟨classS_subset_modelsFinEquations (algClass_subset_modelsFinEquations V) hS, hne⟩

/-- `Variety.algClass V` is closed under indexed direct products `classP`. -/
theorem classP_algClass_subset (V : L.Variety) :
    classP (algClass V : Set (Bundled.{w} L.Structure)) ⊆ algClass V :=
  fun B hB ↦ ⟨classP_subset_modelsFinEquations (algClass_subset_modelsFinEquations V) hB,
    (isAlgebraClass_algClass V).classP B hB⟩

/-- Binary direct products of members of `Variety.algClass V` belong to `Variety.algClass V`. -/
theorem prod_mem_algClass {V : L.Variety} {A₁ A₂ : Bundled.{w} L.Structure}
    (h₁ : A₁ ∈ algClass V) (h₂ : A₂ ∈ algClass V) :
    Bundled.of (c := L.Structure) (A₁ × A₂) ∈ algClass V :=
  classP_algClass_subset V (prod_mem_classP h₁ h₂)

/-- Over a language with at least one constant symbol, `Variety.algClass V` coincides with
`modelsFinEquations V.equations`. -/
theorem algClass_eq_modelsFinEquations [Nonempty L.Constants] (V : L.Variety) :
    (algClass V : Set (Bundled.{w} L.Structure)) = modelsFinEquations V.equations := by
  ext B
  simp only [mem_algClass_iff, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨(Classical.arbitrary L.Constants : B)⟩

end Variety

/-- Over an algebraic language `L`, the nonempty variety `algVariety K` generated by `K` in
universe `max u w` equals `Variety.algClass (⟨finEquationalTheory K⟩ : L.Variety)`. -/
theorem algVariety_eq_variety_algClass [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    algVariety K =
      PaperLib.FirstOrder.Language.Variety.algClass (⟨finEquationalTheory K⟩ : L.Variety) := by
  ext B
  rw [mem_algVariety_iff_modelsFinEquations,
    PaperLib.FirstOrder.Language.Variety.mem_algClass_iff, and_comm]

end NonemptyAlgebraClasses

/-! ### Ultraproduct Class Operator and Finite Ultraproduct Collapse -/

section Ultraproducts

variable {L : Language.{u, v}}

/-- Ultraproduct class operator `P_u(K)`: bundled `L`-structures `L`-isomorphic to an ultraproduct
`(u : Filter ι).Product (fun i ↦ A i)` over an index type `ι : Type w`, an ultrafilter
`u : Ultrafilter ι`, and factors `A i ∈ K`. -/
@[expose] def classPu (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B : Bundled.{w} L.Structure |
    ∃ (ι : Type w) (u : Ultrafilter ι) (A : ι → Bundled.{w} L.Structure),
      (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] (u : Filter ι).Product (fun i ↦ A i))}

/-- Definitional equality for `classPu`. -/
theorem classPu_def (K : Set (Bundled.{w} L.Structure)) :
    classPu K = {B : Bundled.{w} L.Structure |
      ∃ (ι : Type w) (u : Ultrafilter ι) (A : ι → Bundled.{w} L.Structure),
        (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] (u : Filter ι).Product (fun i ↦ A i))} := rfl

/-- Membership characterization for `classPu K`. -/
@[grind =] theorem mem_classPu_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classPu K ↔
      ∃ (ι : Type w) (u : Ultrafilter ι) (A : ι → Bundled.{w} L.Structure),
        (∀ i, A i ∈ K) ∧ Nonempty (B ≃[L] (u : Filter ι).Product (fun i ↦ A i)) := Iff.rfl

/-- Every ultraproduct `(u : Filter ι).Product (fun i ↦ A i)` of members of `K` (`ι : Type w`)
lies in `classPu K`. -/
theorem ultraproduct_mem_classPu {K : Set (Bundled.{w} L.Structure)} {ι : Type w}
    (u : Ultrafilter ι) {A : ι → Bundled.{w} L.Structure} (hA : ∀ i, A i ∈ K) :
    Bundled.of (c := L.Structure) ((u : Filter ι).Product (fun i ↦ A i)) ∈ classPu K :=
  ⟨ι, u, A, hA, ⟨_root_.FirstOrder.Language.Equiv.refl L _⟩⟩

/-- Canonical diagonal `L`-embedding `M ↪[L] (u : Filter ι).Product (fun _ : ι ↦ M)` of an
`L`-structure `M` into any ultrapower of `M`, sending `m` to the class of `fun _ ↦ m`. -/
@[expose] def ultraproductDiagEmbedding (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {ι : Type*} (u : Ultrafilter ι) :
    M ↪[L] (u : Filter ι).Product (fun _ : ι ↦ M) where
  toFun m := ((fun _ : ι ↦ m) : (u : Filter ι).Product (fun _ : ι ↦ M))
  inj' m₁ m₂ h := by
    have hev : ∀ᶠ _ : ι in (u : Filter ι), m₁ = m₂ := Quotient.eq''.mp h
    exact eventually_const.mp hev
  map_fun' f x := (Ultraproduct.funMap_cast f fun j _ ↦ x j).symm
  map_rel' r x := by
    erw [ReducedProduct.relMap_cast (L := L) (M := fun _ : ι ↦ M) (F := (u : Filter ι)) r
      (fun j _ ↦ x j)]
    exact eventually_const

/-- Applying `ultraproductDiagEmbedding L M u` to `m : M` yields the constant equivalence class
`fun _ ↦ m`. -/
@[simp, grind =] theorem ultraproductDiagEmbedding_apply (L : Language.{u, v}) (M : Type w)
    [L.Structure M] {ι : Type*} (u : Ultrafilter ι) (m : M) :
    ultraproductDiagEmbedding L M u m =
      ((fun _ : ι ↦ m) : (u : Filter ι).Product (fun _ : ι ↦ M)) := rfl

/-- Canonical `L`-isomorphism between `M` and the principal ultrapower modulo `pure i₀`. -/
@[expose] def ultraproductPureEquiv (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {ι : Type*} (i₀ : ι) :
    M ≃[L] ((pure i₀ : Ultrafilter ι) : Filter ι).Product (fun _ : ι ↦ M) where
  toFun := ultraproductDiagEmbedding L M (pure i₀)
  invFun q := Quotient.liftOn' q (fun x ↦ x i₀) fun _ _ h ↦ h
  left_inv _ := rfl
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ x => exact Quotient.eq''.mpr rfl
  map_fun' := (ultraproductDiagEmbedding L M (pure i₀)).map_fun'
  map_rel' := (ultraproductDiagEmbedding L M (pure i₀)).map_rel'

/-- `classPu` is extensive: `K ⊆ classPu K`, witnessed by principal ultrapowers over `PUnit`. -/
theorem subset_classPu (K : Set (Bundled.{w} L.Structure)) : K ⊆ classPu K :=
  fun A hA ↦ ⟨PUnit.{w + 1}, pure PUnit.unit, fun _ ↦ A, fun _ ↦ hA,
    ⟨ultraproductPureEquiv L A PUnit.unit⟩⟩

/-- `classPu` is monotone with respect to class inclusion. -/
theorem classPu_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classPu K₁ ⊆ classPu K₂ := fun _ ⟨ι, u, A, hA, e⟩ ↦ ⟨ι, u, A, fun i ↦ h (hA i), e⟩

/-- `classPu K` is closed under `L`-isomorphisms. -/
theorem mem_classPu_of_equiv {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classPu K) (e : A ≃[L] B) : B ∈ classPu K :=
  let ⟨ι, u, F, hF, ⟨g⟩⟩ := hA; ⟨ι, u, F, hF, ⟨g.comp e.symm⟩⟩

/-- Membership in `classPu K` is invariant under `L`-isomorphisms. -/
theorem mem_classPu_congr {K : Set (Bundled.{w} L.Structure)} {A B : Bundled.{w} L.Structure}
    (e : A ≃[L] B) : A ∈ classPu K ↔ B ∈ classPu K :=
  ⟨fun h ↦ mem_classPu_of_equiv h e, fun h ↦ mem_classPu_of_equiv h e.symm⟩

/-- Every ultraproduct of members of `K` is a homomorphic image of their direct product:
`classPu K ⊆ classH (classP K)`. -/
theorem classPu_subset_classH_classP (K : Set (Bundled.{w} L.Structure)) :
    classPu K ⊆ classH (classP K) := by
  rintro B ⟨ι, u, A, hA, ⟨e⟩⟩
  exact ⟨Bundled.of (c := L.Structure) (∀ i, A i), pi_mem_classP hA,
    e.symm.toHom.comp (ReducedProduct.mk L (fun i ↦ A i) (u : Filter ι)),
    e.symm.surjective.comp (ReducedProduct.mk_surjective L (fun i ↦ A i) (u : Filter ι))⟩

/-- Every ultraproduct of members of `K` lies in `classHSP K`. -/
theorem classPu_subset_classHSP (K : Set (Bundled.{w} L.Structure)) :
    classPu K ⊆ classHSP K :=
  (classPu_subset_classH_classP K).trans (classH_mono (subset_classS (classP K)))

/-- Ultraproducts of nonempty structures are nonempty: `classPu` preserves `IsAlgebraClass`. -/
theorem isAlgebraClass_classPu {K : Set (Bundled.{w} L.Structure)} (hK : IsAlgebraClass K) :
    IsAlgebraClass (classPu K) :=
  (hK.classP.classH).mono (classPu_subset_classH_classP K)

/-- Ultraproducts preserve satisfaction of finitary equational theories. -/
theorem classPu_subset_modelsFinEquations {K : Set (Bundled.{w} L.Structure)}
    {E : Set L.FinEquation} (h : K ⊆ modelsFinEquations E) :
    classPu K ⊆ modelsFinEquations E :=
  (classPu_subset_classH_classP K).trans
    (classH_subset_modelsFinEquations (classP_subset_modelsFinEquations h))

/-- `algVariety K` is closed under ultraproducts `classPu`. -/
theorem classPu_algVariety_subset (K : Set (Bundled.{w} L.Structure)) :
    classPu (algVariety K) ⊆ algVariety K :=
  (classPu_subset_classH_classP (algVariety K)).trans
    ((classH_mono (classP_algVariety_subset K)).trans (classH_algVariety_subset K))

/-- For any syntactic variety `V : L.Variety`, `Variety.algClass V` is closed under ultraproducts
`classPu`. -/
theorem Variety.classPu_algClass_subset (V : L.Variety) :
    classPu (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) ⊆
      PaperLib.FirstOrder.Language.Variety.algClass V :=
  (classPu_subset_classH_classP (PaperLib.FirstOrder.Language.Variety.algClass V)).trans
    ((classH_mono (PaperLib.FirstOrder.Language.Variety.classP_algClass_subset V)).trans
      (PaperLib.FirstOrder.Language.Variety.classH_algClass_subset V))

/-- For a finite `L`-structure `M`, the diagonal embedding `ultraproductDiagEmbedding L M u` into
any ultrapower `(u : Filter ι).Product (fun _ : ι ↦ M)` is surjective (by ultrafilter finite-union
primality, with no finiteness restriction on the language `L`). -/
theorem ultraproductDiagEmbedding_surjective (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Finite M] {ι : Type*} (u : Ultrafilter ι) :
    Function.Surjective (ultraproductDiagEmbedding L M u) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    have hex : ∀ᶠ i in u, ∃ m : M, m = x i := Eventually.of_forall fun i ↦ ⟨x i, rfl⟩
    obtain ⟨m, hm⟩ := Ultrafilter.eventually_exists_iff.mp hex
    exact ⟨m, Quotient.eq''.mpr hm⟩

/-- **Finite Ultrapower Rigidity**: every finite `L`-structure `M` (over any first-order language
`L`, finite or infinite) is canonically `L`-isomorphic to any ultrapower
`(u : Filter ι).Product (fun _ : ι ↦ M)` via the constant-tuple diagonal map `m ↦ ⟦fun _ ↦ m⟧`. -/
@[expose] noncomputable def ultraproductEquivOfFinite (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Finite M] {ι : Type*} (u : Ultrafilter ι) :
    M ≃[L] (u : Filter ι).Product (fun _ : ι ↦ M) where
  toEquiv := _root_.Equiv.ofBijective (ultraproductDiagEmbedding L M u)
    ⟨(ultraproductDiagEmbedding L M u).injective, ultraproductDiagEmbedding_surjective L M u⟩
  map_fun' := (ultraproductDiagEmbedding L M u).map_fun'
  map_rel' := (ultraproductDiagEmbedding L M u).map_rel'

/-- Definitional equality for the underlying equivalence of `ultraproductEquivOfFinite`. -/
theorem ultraproductEquivOfFinite_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Finite M] {ι : Type*} (u : Ultrafilter ι) :
    (ultraproductEquivOfFinite L M u).toEquiv =
      _root_.Equiv.ofBijective (ultraproductDiagEmbedding L M u)
        ⟨(ultraproductDiagEmbedding L M u).injective,
          ultraproductDiagEmbedding_surjective L M u⟩ := rfl

/-- Applying `ultraproductEquivOfFinite L M u` to `m : M` returns the equivalence class of
`fun _ ↦ m`. -/
@[simp, grind =] theorem ultraproductEquivOfFinite_apply (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Finite M] {ι : Type*} (u : Ultrafilter ι) (m : M) :
    ultraproductEquivOfFinite L M u m =
      ((fun _ : ι ↦ m) : (u : Filter ι).Product (fun _ : ι ↦ M)) := rfl

/-- Left-inverse cancellation of `(ultraproductEquivOfFinite L M u).symm` on constant classes. -/
@[simp] theorem ultraproductEquivOfFinite_symm_cast (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Finite M] {ι : Type*} (u : Ultrafilter ι) (m : M) :
    (ultraproductEquivOfFinite L M u).symm
      ((fun _ : ι ↦ m) : (u : Filter ι).Product (fun _ : ι ↦ M)) = m :=
  (ultraproductEquivOfFinite L M u).symm_apply_apply m

/-- For a finite bundled `L`-structure `A`, the ultraproduct closure `classPu {A}` consists
precisely of the bundled `L`-structures `L`-isomorphic to `A`. -/
theorem classPu_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A] :
    classPu {A} = {B : Bundled.{w} L.Structure | Nonempty (B ≃[L] A)} := by
  ext B
  simp only [mem_classPu_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨e⟩ ↦ mem_classPu_of_equiv (subset_classPu {A} rfl) e.symm⟩
  rintro ⟨ι, u, F, hF, ⟨eB⟩⟩
  have hEq : F = fun _ ↦ A := funext hF
  subst hEq
  exact ⟨(ultraproductEquivOfFinite L A u).symm.comp eB⟩

/-- For a finite bundled `L`-structure `A`, `classS (classPu {A}) = classS {A}`. -/
@[simp] theorem classS_classPu_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A] :
    classS (classPu {A}) = classS {A} := by
  refine Set.Subset.antisymm ?_ (classS_mono (subset_classPu {A}))
  rintro C ⟨B, hB, ⟨eCB⟩⟩
  rw [classPu_singleton_of_finite] at hB
  obtain ⟨eBA⟩ := hB
  exact ⟨A, rfl, ⟨eBA.toEmbedding.comp eCB⟩⟩

/-- For a finite bundled `L`-structure `A`, `algClassS (classPu {A}) = algClassS {A}`. -/
@[simp] theorem algClassS_classPu_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A] :
    algClassS (classPu {A}) = algClassS {A} := by
  ext C; rw [mem_algClassS_iff, mem_algClassS_iff, classS_classPu_singleton_of_finite]

/-- For a finite bundled `L`-structure `A`,
`classH (algClassS (classPu {A})) = classH (algClassS {A})`. -/
theorem classH_algClassS_classPu_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A] :
    classH (algClassS (classPu {A})) = classH (algClassS {A}) := by
  rw [algClassS_classPu_singleton_of_finite]

/-- For a finite bundled `L`-structure `A`,
`classH (classS (classPu {A})) = classH (classS {A})`. -/
theorem classH_classS_classPu_singleton_of_finite (A : Bundled.{w} L.Structure) [Finite A] :
    classH (classS (classPu {A})) = classH (classS {A}) := by
  rw [classS_classPu_singleton_of_finite]

end Ultraproducts

/-! ### Finitely Subdirectly Irreducible Structures and Jónsson's Lemma -/

section FSIAndJonsson

private lemma orderIso_infIrred_map {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (f : α ≃o β) {a : α} (ha : InfIrred a) : InfIrred (f a) := by
  refine ⟨fun hmax ↦ ha.1 fun x hx ↦ ?_, fun b c hbc ↦ ?_⟩
  · exact f.le_iff_le.mp (hmax (f.le_iff_le.mpr hx))
  · have hEq : f.symm b ⊓ f.symm c = a := by rw [← f.symm.map_inf, hbc, f.symm_apply_apply]
    rcases ha.2 hEq with h₁ | h₂
    · exact .inl (f.symm_apply_eq.mp h₁)
    · exact .inr (f.symm_apply_eq.mp h₂)

private lemma orderIso_infIrred_iff {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (f : α ≃o β) {a : α} : InfIrred (f a) ↔ InfIrred a :=
  ⟨fun h ↦ f.symm_apply_apply a ▸ orderIso_infIrred_map f.symm h, orderIso_infIrred_map f⟩

/-- An `L`-structure `M` is *finitely subdirectly irreducible* if the equality congruence
`⊥ : L.Congruence M` is finitely meet-irreducible (`InfIrred`). -/
@[expose] def IsFinitelySubdirectlyIrreducible (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Prop :=
  InfIrred (⊥ : L.Congruence M)

/-- Definitional equality for `IsFinitelySubdirectlyIrreducible`. -/
theorem isFinitelySubdirectlyIrreducible_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsFinitelySubdirectlyIrreducible L M = InfIrred (⊥ : L.Congruence M) := rfl

/-- Unfolding characterization of `IsFinitelySubdirectlyIrreducible L M`. -/
@[simp, grind =] theorem isFinitelySubdirectlyIrreducible_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsFinitelySubdirectlyIrreducible L M ↔ InfIrred (⊥ : L.Congruence M) := Iff.rfl

/-- Every finitely subdirectly irreducible `L`-structure has a nontrivial carrier. -/
theorem IsFinitelySubdirectlyIrreducible.nontrivial {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsFinitelySubdirectlyIrreducible L M) : Nontrivial M :=
  (Congruence.bot_ne_top_iff (L := L)).mp h.ne_top

/-- An `L`-structure `M` is finitely subdirectly irreducible if and only if `M` is nontrivial and
for all congruences `c₁, c₂ : L.Congruence M`, `c₁ ⊓ c₂ = ⊥` implies `c₁ = ⊥` or `c₂ = ⊥`. -/
theorem isFinitelySubdirectlyIrreducible_iff_nontrivial_and_inf_eq_bot {L : Language.{u, v}}
    {M : Type w} [L.Structure M] :
    IsFinitelySubdirectlyIrreducible L M ↔
      Nontrivial M ∧ ∀ c₁ c₂ : L.Congruence M, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥ := by
  rw [isFinitelySubdirectlyIrreducible_iff, InfIrred, isMax_iff_eq_top, ← ne_eq,
    Congruence.bot_ne_top_iff]

/-- Every subdirectly irreducible `L`-structure is finitely subdirectly irreducible. -/
theorem IsSubdirectlyIrreducible.isFinitelySubdirectlyIrreducible {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (h : IsSubdirectlyIrreducible L M) :
    IsFinitelySubdirectlyIrreducible L M :=
  (isSubdirectlyIrreducible_iff.mp h).infIrred

/-- Every simple `L`-structure is finitely subdirectly irreducible. -/
theorem IsSimpleStructure.isFinitelySubdirectlyIrreducible {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (h : IsSimpleStructure L M) :
    IsFinitelySubdirectlyIrreducible L M :=
  PaperLib.FirstOrder.Language.IsSubdirectlyIrreducible.isFinitelySubdirectlyIrreducible
    h.isSubdirectlyIrreducible

/-- On a finite `L`-structure `M`, finite subdirect irreducibility is equivalent to subdirect
irreducibility because `L.Congruence M` is finite. -/
theorem isFinitelySubdirectlyIrreducible_iff_isSubdirectlyIrreducible_of_finite
    {L : Language.{u, v}} {M : Type w} [L.Structure M] [Finite M] :
    IsFinitelySubdirectlyIrreducible L M ↔ IsSubdirectlyIrreducible L M := by
  refine ⟨fun h ↦ ?_,
    PaperLib.FirstOrder.Language.IsSubdirectlyIrreducible.isFinitelySubdirectlyIrreducible⟩
  have : Finite (L.Congruence M) :=
    Finite.of_injective (fun c : L.Congruence M ↦ (⇑c : M → M → Prop)) DFunLike.coe_injective
  rw [isSubdirectlyIrreducible_iff, isCompletelyMeetIrred_iff]
  intro S hS
  have hfin : S.Finite := Set.toFinite S
  lift S to Finset (L.Congruence M) using hfin
  have hinf : S.inf id = (⊥ : L.Congruence M) :=
    le_antisymm ((le_sInf fun c hc ↦ Finset.inf_le hc).trans_eq hS) bot_le
  obtain ⟨c, hcS, rfl⟩ := h.finset_inf_eq hinf
  exact hcS

/-- Finite subdirect irreducibility is invariant under `L`-isomorphisms. -/
theorem Equiv.isFinitelySubdirectlyIrreducible_iff {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsFinitelySubdirectlyIrreducible L M ↔ IsFinitelySubdirectlyIrreducible L N := by
  rw [Language.isFinitelySubdirectlyIrreducible_iff, Language.isFinitelySubdirectlyIrreducible_iff,
    ← orderIso_infIrred_iff e.congruenceOrderIso, OrderIso.map_bot]

/-- Over any first-order language `L`, the quotient `c.Quotient` modulo `c : L.Congruence M` is
finitely subdirectly irreducible if and only if `c` is finitely meet-irreducible (`InfIrred`) in
`L.Congruence M`. -/
theorem Congruence.isFinitelySubdirectlyIrreducible_quotient_iff {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {c : L.Congruence M} :
    IsFinitelySubdirectlyIrreducible L c.Quotient ↔ InfIrred c := by
  rw [isFinitelySubdirectlyIrreducible_iff]
  refine ⟨fun hq ↦ ⟨fun hmax ↦ ?_, fun d₁ d₂ hd ↦ ?_⟩,
    fun hc ↦ ⟨fun hmax ↦ ?_, fun η₁ η₂ hη ↦ ?_⟩⟩
  · have hc_top : c = ⊤ := top_unique (hmax le_top)
    have hbt : (⊥ : L.Congruence c.Quotient) = ⊤ := by
      rw [← c.correspondence_bot, ← c.correspondence_top]
      exact congrArg c.correspondence (Subtype.ext hc_top)
    exact hq.ne_top hbt
  · let η₁ : L.Congruence c.Quotient := c.correspondence ⟨d₁, hd ▸ inf_le_left⟩
    let η₂ : L.Congruence c.Quotient := c.correspondence ⟨d₂, hd ▸ inf_le_right⟩
    have hmeet : η₁ ⊓ η₂ = ⊥ := by
      refine le_bot_iff.mp ?_
      have h₁ : (c.correspondence.symm (η₁ ⊓ η₂)).val ≤ d₁ := by
        have h := c.correspondence.symm.monotone (inf_le_left : η₁ ⊓ η₂ ≤ η₁)
        rwa [OrderIso.symm_apply_apply] at h
      have h₂ : (c.correspondence.symm (η₁ ⊓ η₂)).val ≤ d₂ := by
        have h := c.correspondence.symm.monotone (inf_le_right : η₁ ⊓ η₂ ≤ η₂)
        rwa [OrderIso.symm_apply_apply] at h
      have hle : c.correspondence.symm (η₁ ⊓ η₂) ≤ ⟨c, le_rfl⟩ := (le_inf h₁ h₂).trans_eq hd
      simpa only [OrderIso.apply_symm_apply, c.correspondence_bot] using
        c.correspondence.monotone hle
    rcases hq.2 hmeet with h₁ | h₂
    · exact .inl (congrArg Subtype.val
        (c.correspondence.injective (h₁.trans c.correspondence_bot.symm)))
    · exact .inr (congrArg Subtype.val
        (c.correspondence.injective (h₂.trans c.correspondence_bot.symm)))
  · have hbt : (⊥ : L.Congruence c.Quotient) = ⊤ := top_unique (hmax le_top)
    have hc_top : (⟨c, le_rfl⟩ : {d : L.Congruence M // c ≤ d}) = ⟨⊤, le_top⟩ := by
      rw [← c.correspondence_symm_bot, ← c.correspondence_symm_top, hbt]
    exact hc.ne_top (congrArg Subtype.val hc_top)
  · have hcomap : η₁.comap c.quotMk ⊓ η₂.comap c.quotMk = c := by
      rw [← _root_.FirstOrder.Language.Congruence.comap_inf, hη]; exact c.ker_quotMk
    rcases hc.2 hcomap with h₁ | h₂
    · exact .inl (c.correspondence.symm.injective
        (Subtype.ext (h₁.trans (congrArg Subtype.val c.correspondence_symm_bot).symm)))
    · exact .inr (c.correspondence.symm.injective
        (Subtype.ext (h₂.trans (congrArg Subtype.val c.correspondence_symm_bot).symm)))

/-- No binary direct product `M × N` of two nontrivial `L`-structures is finitely subdirectly
irreducible. -/
theorem not_isFinitelySubdirectlyIrreducible_prod {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nontrivial M] [Nontrivial N] :
    ¬ IsFinitelySubdirectlyIrreducible L (M × N) := by
  intro h
  let c₁ : L.Congruence (M × N) := _root_.FirstOrder.Language.Congruence.ker (Hom.fst L M N)
  let c₂ : L.Congruence (M × N) := _root_.FirstOrder.Language.Congruence.ker (Hom.snd L M N)
  have hmeet : c₁ ⊓ c₂ = ⊥ := by
    rw [← _root_.FirstOrder.Language.Congruence.ker_prod, Hom.prod_fst_snd,
      _root_.FirstOrder.Language.Congruence.ker_eq_bot_iff]
    exact Function.injective_id
  rcases h.2 hmeet with hc₁ | hc₂
  · obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne N
    obtain ⟨x₀, _, _⟩ := exists_pair_ne M
    have hrel : c₁ (x₀, y₁) (x₀, y₂) :=
      (_root_.FirstOrder.Language.Congruence.ker_rel (Hom.fst L M N)).mpr rfl
    rw [hc₁, _root_.FirstOrder.Language.Congruence.bot_rel, Prod.mk.injEq] at hrel
    exact hy hrel.2
  · obtain ⟨x₁, x₂, hx⟩ := exists_pair_ne M
    obtain ⟨y₀, _, _⟩ := exists_pair_ne N
    have hrel : c₂ (x₁, y₀) (x₂, y₀) :=
      (_root_.FirstOrder.Language.Congruence.ker_rel (Hom.snd L M N)).mpr rfl
    rw [hc₂, _root_.FirstOrder.Language.Congruence.bot_rel, Prod.mk.injEq] at hrel
    exact hx hrel.1

section ClassFSIAndJonsson

variable {L : Language.{u, v}}

/-- Subclass operator `FSI(K)` selecting the finitely subdirectly irreducible members of `K`. -/
@[expose] def classFSI (K : Set (Bundled.{w} L.Structure)) : Set (Bundled.{w} L.Structure) :=
  {B ∈ K | IsFinitelySubdirectlyIrreducible L B}

/-- Definitional equality for `classFSI`. -/
theorem classFSI_def (K : Set (Bundled.{w} L.Structure)) :
    classFSI K = {B ∈ K | IsFinitelySubdirectlyIrreducible L B} := rfl

/-- Membership characterization for `classFSI K`. -/
@[simp, grind =] theorem mem_classFSI_iff {K : Set (Bundled.{w} L.Structure)}
    {B : Bundled.{w} L.Structure} :
    B ∈ classFSI K ↔ B ∈ K ∧ IsFinitelySubdirectlyIrreducible L B := Iff.rfl

/-- `classFSI K` is a subclass of `K`. -/
theorem classFSI_subset (K : Set (Bundled.{w} L.Structure)) : classFSI K ⊆ K := fun _ h ↦ h.1

/-- `classFSI` is monotone with respect to class inclusion. -/
theorem classFSI_mono {K₁ K₂ : Set (Bundled.{w} L.Structure)} (h : K₁ ⊆ K₂) :
    classFSI K₁ ⊆ classFSI K₂ := fun _ ⟨hK, hFSI⟩ ↦ ⟨h hK, hFSI⟩

/-- `classFSI` is idempotent: `classFSI (classFSI K) = classFSI K`. -/
@[simp] theorem classFSI_idem (K : Set (Bundled.{w} L.Structure)) :
    classFSI (classFSI K) = classFSI K := by ext; simp

/-- Every member of `classFSI K` is nontrivial and hence nonempty (`IsAlgebraClass`). -/
theorem isAlgebraClass_classFSI (K : Set (Bundled.{w} L.Structure)) :
    IsAlgebraClass (classFSI K) := fun _ h ↦ h.2.nontrivial.to_nonempty

/-- Because every finitely subdirectly irreducible structure is nonempty, `classFSI (algVariety K)`
equals `classFSI (classHSP K)`. -/
@[simp] theorem classFSI_algVariety_eq (K : Set (Bundled.{w} L.Structure)) :
    classFSI (algVariety K) = classFSI (classHSP K) := by
  ext B
  simp only [mem_classFSI_iff, mem_algVariety_iff]
  exact ⟨fun ⟨⟨hHSP, _⟩, hFSI⟩ ↦ ⟨hHSP, hFSI⟩,
    fun ⟨hHSP, hFSI⟩ ↦ ⟨⟨hHSP, hFSI.nontrivial.to_nonempty⟩, hFSI⟩⟩

/-- For any syntactic variety `V : L.Variety`, `classFSI (Variety.algClass V)` equals
`classFSI (modelsFinEquations V.equations)`. -/
@[simp] theorem Variety.classFSI_algClass_eq (V : L.Variety) :
    classFSI (PaperLib.FirstOrder.Language.Variety.algClass V : Set (Bundled.{w} L.Structure)) =
      classFSI (modelsFinEquations V.equations) := by
  ext B
  simp only [mem_classFSI_iff, PaperLib.FirstOrder.Language.Variety.mem_algClass_iff]
  exact ⟨fun ⟨⟨hM, _⟩, hFSI⟩ ↦ ⟨hM, hFSI⟩,
    fun ⟨hM, hFSI⟩ ↦ ⟨⟨hM, hFSI.nontrivial.to_nonempty⟩, hFSI⟩⟩

/-- **Jónsson's Lemma**: over an algebraic language `L`, if the variety `classHSP K` generated by a
class `K` of bundled `L`-structures is congruence-distributive, then every finitely subdirectly
irreducible member of `classHSP K` belongs to `classH (algClassS (classPu K))` (is a homomorphic
image of a nonempty substructure of an ultraproduct of members of `K`). -/
theorem jonsson_lemma [L.IsAlgebraic] {K : Set (Bundled.{w} L.Structure)}
    (hCD : IsCongruenceDistributiveClass (classHSP K)) :
    classFSI (classHSP K) ⊆ classH (algClassS (classPu K)) := by
  rintro B ⟨hB_hsp, hB_fsi⟩
  obtain ⟨C, ⟨D, ⟨ι, A, hA, ⟨eD⟩⟩, ⟨eC⟩⟩, f₀, hf₀⟩ := hB_hsp
  let M : ι → Type w := fun i ↦ A i
  let emb : C ↪[L] ∀ i, M i := eD.toEmbedding.comp eC
  let S : L.Substructure (∀ i, M i) := emb.toHom.range
  let f : S →[L] B := f₀.comp emb.equivRange.symm.toHom
  have hf : Function.Surjective f := hf₀.comp emb.equivRange.symm.surjective
  have hS_hsp : Bundled.of (c := L.Structure) S ∈ classHSP K :=
    subset_classH _ ⟨Bundled.of (c := L.Structure) (∀ i, M i), pi_mem_classP hA, ⟨S.subtype⟩⟩
  let _ : IsDistribLattice (L.Congruence S) := hCD (Bundled.of (c := L.Structure) S) hS_hsp
  let θ : L.Congruence S := _root_.FirstOrder.Language.Congruence.ker f
  have hθ_irred : InfIrred θ :=
    PaperLib.FirstOrder.Language.Congruence.isFinitelySubdirectlyIrreducible_quotient_iff.mp <|
      (PaperLib.FirstOrder.Language.Equiv.isFinitelySubdirectlyIrreducible_iff
        (_root_.FirstOrder.Language.Congruence.quotientKerEquivOfSurjective f hf)).mpr hB_fsi
  have hθ_prime : ∀ {c₁ c₂ : L.Congruence S}, c₁ ⊓ c₂ ≤ θ → c₁ ≤ θ ∨ c₂ ≤ θ := fun {c₁ c₂} hle ↦ by
    have hsup : (θ ⊔ c₁) ⊓ (θ ⊔ c₂) = θ :=
      le_antisymm ((IsDistribLattice.le_sup_inf θ c₁ c₂).trans (sup_le le_rfl hle))
        (le_inf le_sup_left le_sup_left)
    exact (hθ_irred.2 hsup).imp sup_eq_left.mp sup_eq_left.mp
  let ηF : Filter ι → L.Congruence S := fun F ↦
    _root_.FirstOrder.Language.Congruence.ker ((ReducedProduct.mk L M F).comp S.subtype.toHom)
  have hηF_rel : ∀ (F : Filter ι) (x y : S), ηF F x y ↔ ∀ᶠ i in F, x.val i = y.val i :=
    fun F x y ↦
      (_root_.FirstOrder.Language.Congruence.ker_rel _).trans (ReducedProduct.mk_eq_mk_iff (L := L))
  have hηF_top : ηF ⊤ ≤ θ := fun x y hxy ↦
    Subtype.ext (funext ((hηF_rel ⊤ x y).mp hxy)) ▸ θ.refl x
  obtain ⟨F, hF⟩ := zorn_ge₀ {G : Filter ι | ηF G ≤ θ} fun ch hch hchain ↦ by
    rcases ch.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊤, hηF_top, fun _ h ↦ False.elim h⟩
    · refine ⟨sInf ch, fun x y hxy ↦ ?_, fun _ hG ↦ sInf_le hG⟩
      have : Nonempty ch := hne.to_subtype
      rw [hηF_rel, eventually_iff, sInf_eq_iInf',
        mem_iInf_of_directed hchain.directedOn.directed_val] at hxy
      obtain ⟨⟨G, hGch⟩, hGxy⟩ := hxy
      exact hch hGch ((hηF_rel G x y).mpr hGxy)
  have hUltra : ∀ J : Set ι, Jᶜ ∉ F ↔ J ∈ F := fun J ↦ by
    refine ⟨fun hJc ↦ ?_, fun hJ hJc ↦ ?_⟩
    · have hmeet : ηF (F ⊓ 𝓟 J) ⊓ ηF (F ⊓ 𝓟 Jᶜ) ≤ θ := fun x y hxy ↦ by
        obtain ⟨h₁, h₂⟩ := _root_.FirstOrder.Language.Congruence.inf_rel.mp hxy
        rw [hηF_rel, eventually_inf_principal] at h₁ h₂
        refine hF.prop ((hηF_rel F x y).mpr ?_)
        exact (h₁.and h₂).mono fun i ⟨hi₁, hi₂⟩ ↦ (em (i ∈ J)).elim hi₁ hi₂
      rcases hθ_prime hmeet with hle₁ | hle₂
      · exact le_principal_iff.mp ((hF.le_of_le hle₁ inf_le_left).trans inf_le_right)
      · exact False.elim (hJc (le_principal_iff.mp
          ((hF.le_of_le hle₂ inf_le_left).trans inf_le_right)))
    · have hF_bot : F = ⊥ := empty_mem_iff_bot.mp (Set.inter_compl_self J ▸ inter_mem hJ hJc)
      refine hθ_irred.ne_top (top_unique fun x y _ ↦ hF.prop ?_)
      rw [hηF_rel, hF_bot]; exact eventually_bot
  let u : Ultrafilter ι := Ultrafilter.ofComplNotMemIff F hUltra
  let g : S →[L] (u : Filter ι).Product M :=
    (ReducedProduct.mk L M (u : Filter ι)).comp S.subtype.toHom
  have hS_ne : Nonempty S := by
    obtain ⟨b₀⟩ := hB_fsi.nontrivial.to_nonempty; obtain ⟨s₀, _⟩ := hf b₀; exact ⟨s₀⟩
  let Q : Bundled.{w} L.Structure :=
    Bundled.of (c := L.Structure) (_root_.FirstOrder.Language.Congruence.ker g).Quotient
  have hQ_mem : Q ∈ algClassS (classPu K) :=
    ⟨hS_ne.map (_root_.FirstOrder.Language.Congruence.ker g).quotMk,
      Bundled.of (c := L.Structure) ((u : Filter ι).Product M),
      ultraproduct_mem_classPu u hA, ⟨_root_.FirstOrder.Language.Congruence.kerLiftEmbedding g⟩⟩
  exact ⟨Q, hQ_mem, (_root_.FirstOrder.Language.Congruence.ker g).lift f hF.prop,
    (_root_.FirstOrder.Language.Congruence.surjective_lift_iff hF.prop).mpr hf⟩

/-- Variant of **Jónsson's Lemma** with `classS`: over an algebraic language `L`, if `classHSP K`
is congruence-distributive, then `classFSI (classHSP K) ⊆ classH (classS (classPu K))`. -/
theorem jonsson_lemma_classS [L.IsAlgebraic] {K : Set (Bundled.{w} L.Structure)}
    (hCD : IsCongruenceDistributiveClass (classHSP K)) :
    classFSI (classHSP K) ⊆ classH (classS (classPu K)) :=
  (jonsson_lemma hCD).trans (classH_mono (algClassS_subset_classS (classPu K)))

/-- **Jónsson's Lemma for a Finite Generating Algebra**: over an algebraic language `L`, if `A` is
finite and `classHSP {A}` is congruence-distributive, then every finitely subdirectly irreducible
member of `classHSP {A}` is a homomorphic image of a nonempty substructure of `A`. -/
theorem classFSI_classHSP_singleton_subset [L.IsAlgebraic] {A : Bundled.{w} L.Structure}
    [Finite A] (hCD : IsCongruenceDistributiveClass (classHSP {A})) :
    classFSI (classHSP {A}) ⊆ classH (algClassS {A}) := by
  rw [← classH_algClassS_classPu_singleton_of_finite]; exact jonsson_lemma hCD

end ClassFSIAndJonsson
end FSIAndJonsson

/-! ### Domain-Authentic Separation Witnesses over `Language.ring` -/

section RingWitnesses

/-- Local `Ring.CompatibleRing` instance on `ZMod n` for ring FSI/SI witnesses. -/
@[instance_reducible]
local instance instCompatibleRingZModUltraproduct (n : ℕ) : Ring.CompatibleRing (ZMod n) :=
  Ring.compatibleRingOfRing (ZMod n)

/-- Local `Ring.CompatibleRing` instance on `ℤ` for ring FSI/SI witnesses. -/
@[instance_reducible]
local instance instCompatibleRingIntUltraproduct : Ring.CompatibleRing ℤ :=
  Ring.compatibleRingOfRing ℤ

private lemma ring_congruence_sub_zero_iff {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) {x y : R} : c x y ↔ c (x - y) 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := c.fun_equiv Ring.addFunc (x := ![x, -y]) (y := ![y, -y]) fun i ↦ by
      fin_cases i; exacts [h, c.refl (-y)]
    simpa [sub_eq_add_neg] using hadd
  · have hadd := c.fun_equiv Ring.addFunc (x := ![x - y, y]) (y := ![0, y]) fun i ↦ by
      fin_cases i; exacts [h, c.refl y]
    simpa using hadd

private lemma ring_congruence_mul_left_zero {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) {r u : R} (hu : c u 0) : c (r * u) 0 := by
  have hmul := c.fun_equiv Ring.mulFunc (x := ![r, u]) (y := ![r, 0]) fun i ↦ by
    fin_cases i; exacts [c.refl r, hu]
  simpa using hmul

private lemma ring_congruence_mul_right_zero {R : Type*} [Ring R] [Ring.CompatibleRing R]
    (c : Language.ring.Congruence R) {u r : R} (hu : c u 0) : c (u * r) 0 := by
  have hmul := c.fun_equiv Ring.mulFunc (x := ![u, r]) (y := ![0, r]) fun i ↦ by
    fin_cases i; exacts [hu, c.refl r]
  simpa using hmul

private lemma exists_ne_zero_rel_of_ne_bot {R : Type*} [Ring R] [Ring.CompatibleRing R]
    {c : Language.ring.Congruence R} (hc : c ≠ ⊥) : ∃ a : R, a ≠ 0 ∧ c a 0 := by
  by_contra hno; push Not at hno
  refine hc (_root_.FirstOrder.Language.Congruence.ext fun x y ↦ ?_)
  rw [_root_.FirstOrder.Language.Congruence.bot_rel]
  refine ⟨fun hxy ↦ sub_eq_zero.mp (by_contra fun hne ↦ ?_), fun hxy ↦ hxy ▸ c.refl x⟩
  exact hno (x - y) hne ((ring_congruence_sub_zero_iff c).mp hxy)

/-- Every domain `R` (`[Ring R] [IsDomain R]`) equipped with its compatible `Language.ring`
structure is finitely subdirectly irreducible: any two nonzero congruences contain nonzero ideal
elements `a ≠ 0` and `b ≠ 0`, whose product `a * b ≠ 0` lies in their intersection. -/
theorem isFinitelySubdirectlyIrreducible_of_isDomain (R : Type*) [Ring R] [IsDomain R]
    [Ring.CompatibleRing R] : IsFinitelySubdirectlyIrreducible Language.ring R := by
  rw [isFinitelySubdirectlyIrreducible_iff_nontrivial_and_inf_eq_bot]
  refine ⟨inferInstance, fun c₁ c₂ hmeet ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_rel_of_ne_bot hnot.1
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_rel_of_ne_bot hnot.2
  have hab : (c₁ ⊓ c₂) (a * b) 0 :=
    ⟨ring_congruence_mul_right_zero c₁ (r := b) ha,
     ring_congruence_mul_left_zero c₂ (r := a) hb⟩
  rw [hmeet, _root_.FirstOrder.Language.Congruence.bot_rel] at hab
  exact mul_ne_zero ha0 hb0 hab

/-- Over `Language.ring`, the two-element ring `ZMod 2` is finitely subdirectly irreducible. -/
theorem isFinitelySubdirectlyIrreducible_zmod2 :
    IsFinitelySubdirectlyIrreducible Language.ring (ZMod 2) :=
  PaperLib.FirstOrder.Language.IsSimpleStructure.isFinitelySubdirectlyIrreducible
    zmod2_isSimpleStructure

/-- Over `Language.ring`, the ring of integers `ℤ` is finitely subdirectly irreducible. -/
theorem isFinitelySubdirectlyIrreducible_int :
    IsFinitelySubdirectlyIrreducible Language.ring ℤ :=
  isFinitelySubdirectlyIrreducible_of_isDomain ℤ

private def intModPowTwoCongruence (n : ℕ) : Language.ring.Congruence ℤ :=
  _root_.FirstOrder.Language.Congruence.ker
    { toFun := Int.castRingHom (ZMod (2 ^ (n + 1)))
      map_fun' := fun {_} f _ ↦ by cases f <;> simp
      map_rel' := fun {_} r ↦ Empty.elim r }

private lemma intModPowTwoCongruence_ne_bot (n : ℕ) : intModPowTwoCongruence n ≠ ⊥ := by
  intro hbot
  have hrel : intModPowTwoCongruence n ((2 ^ (n + 1) : ℕ) : ℤ) 0 := by
    change (((2 ^ (n + 1) : ℕ) : ℤ) : ZMod (2 ^ (n + 1))) = ((0 : ℤ) : ZMod (2 ^ (n + 1)))
    rw [Int.cast_natCast, ZMod.natCast_self, Int.cast_zero]
  rw [hbot, _root_.FirstOrder.Language.Congruence.bot_rel] at hrel
  exact Nat.cast_ne_zero.mpr (pow_ne_zero (n + 1) (by decide)) hrel

/-- Over `Language.ring`, the ring of integers `ℤ` is NOT subdirectly irreducible because the
nonzero dyadic congruences modulo `2 ^ (n + 1)` intersect in `⊥`. -/
theorem not_isSubdirectlyIrreducible_int : ¬ IsSubdirectlyIrreducible Language.ring ℤ := by
  intro hSI
  have hsInf : sInf (Set.range intModPowTwoCongruence) = (⊥ : Language.ring.Congruence ℤ) := by
    refine le_antisymm (fun x y hxy ↦ _root_.FirstOrder.Language.Congruence.bot_rel.mpr ?_) bot_le
    let k : ℕ := (x - y).natAbs
    have hk_rel : intModPowTwoCongruence k x y :=
      _root_.FirstOrder.Language.Congruence.sInf_rel.mp hxy (intModPowTwoCongruence k) ⟨k, rfl⟩
    have hcast : ((x - y : ℤ) : ZMod (2 ^ (k + 1))) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]; exact hk_rel
    have hdvd_int : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (x - y) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (2 ^ (k + 1))).mp hcast
    have hdvd_nat : 2 ^ (k + 1) ∣ k := Int.natCast_dvd.mp hdvd_int
    have hk_zero : k = 0 := by
      by_contra hk_ne
      have hle : 2 ^ (k + 1) ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk_ne) hdvd_nat
      have hlt : k < 2 ^ (k + 1) :=
        k.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
      exact hlt.not_ge hle
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hk_zero)
  obtain ⟨n, hn⟩ := isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hSI) _ hsInf
  exact intModPowTwoCongruence_ne_bot n hn

/-- Over `Language.ring`, `ZMod 6` is NOT finitely subdirectly irreducible because
`ZMod 6 ≃[Language.ring] ZMod 2 × ZMod 3` splits as a product of two nontrivial structures. -/
theorem not_isFinitelySubdirectlyIrreducible_zmod6 :
    ¬ IsFinitelySubdirectlyIrreducible Language.ring (ZMod 6) := by
  rw [PaperLib.FirstOrder.Language.Equiv.isFinitelySubdirectlyIrreducible_iff zmod6RingEquivProd]
  exact not_isFinitelySubdirectlyIrreducible_prod

/-- Strict separation witness: `ℤ` over `Language.ring` is finitely subdirectly irreducible yet not
subdirectly irreducible. -/
theorem exists_isFinitelySubdirectlyIrreducible_not_isSubdirectlyIrreducible :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      IsFinitelySubdirectlyIrreducible Language.ring M ∧
        ¬ IsSubdirectlyIrreducible Language.ring M :=
  ⟨ℤ, inferInstance, isFinitelySubdirectlyIrreducible_int, not_isSubdirectlyIrreducible_int⟩

/-- Non-tautology witness: `ZMod 6` over `Language.ring` is a nontrivial structure that is not
finitely subdirectly irreducible. -/
theorem exists_nontrivial_not_isFinitelySubdirectlyIrreducible :
    ∃ (M : Type) (_ : Language.ring.Structure M),
      Nontrivial M ∧ ¬ IsFinitelySubdirectlyIrreducible Language.ring M :=
  ⟨ZMod 6, inferInstance, ⟨⟨0, 1, by decide⟩⟩, not_isFinitelySubdirectlyIrreducible_zmod6⟩

end RingWitnesses

end PaperLib.FirstOrder.Language

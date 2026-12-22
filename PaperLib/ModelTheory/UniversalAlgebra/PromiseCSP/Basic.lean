module

public import PaperLib.ModelTheory.UniversalAlgebra.Product

import Mathlib.Topology.Compactness.Compact

/-!
# Induced Relational Substructures, Homomorphism Compactness, and Promise Polymorphisms

This module develops the foundational model-theoretic and universal-algebraic primitives of promise
constraint satisfaction over first-order languages:

1. **Induced relational substructures and partial homomorphisms**
   (`PaperLib.FirstOrder.Language.Substructure.ofSet`, `PaperLib.FirstOrder.Language.PartialHom`):
   in a relational language `L`, every subset `S : Set M` of an `L`-structure `M` is vacuously
   closed under function symbols and carries a canonical induced substructure
   `Substructure.ofSet L S`, supporting partial homomorphisms `PartialHom L M N S` together with
   subset restriction (`PartialHom.restrict`) and restriction of global homomorphisms
   (`PartialHom.ofGlobal`).
2. **Homomorphism compactness and finite relational targets**
   (`PaperLib.FirstOrder.Language.IsHomCompact`,
   `PaperLib.FirstOrder.Language.isHomCompact_of_finite`,
   `PaperLib.FirstOrder.Language.exists_hom_of_finite_substructures`,
   `PaperLib.FirstOrder.Language.not_isHomCompact_nat_lt`): every finite relational structure `A` is
   homomorphism-compact via Tychonoff compactness of the discrete product space `X → A`, whereas
   the infinite strict linear order `(ℕ, <)` over `PaperLib.FirstOrder.Language.ltLanguage` fails
   homomorphism compactness against `(ℤ, <)`.
3. **Promise templates, direct-power reindexing, and polymorphisms**
   (`PaperLib.FirstOrder.Language.IsPCSPTemplate`, `PaperLib.FirstOrder.Language.Hom.reindexPi`,
   `PaperLib.FirstOrder.Language.Polymorphism`, `PaperLib.FirstOrder.Language.Polymorphism.minor`,
   `PaperLib.FirstOrder.Language.Polymorphism.ofCoord`): homomorphic template pairs `(A, B)`,
   contravariant coordinate-reindexing homomorphisms `(Fin n → A) →[L] (Fin m → A)`, `n`-ary
   polymorphisms `(Fin n → A) →[L] B`, functorial minor operations, and coordinate-projected
   polymorphisms.

## Main declarations

- `PaperLib.FirstOrder.Language.Substructure.ofSet`,
  `PaperLib.FirstOrder.Language.Substructure.coe_ofSet`,
  `PaperLib.FirstOrder.Language.Substructure.mem_ofSet`,
  `PaperLib.FirstOrder.Language.Substructure.relMap_ofSet`,
  `PaperLib.FirstOrder.Language.Substructure.finite_ofSet`.
- `PaperLib.FirstOrder.Language.PartialHom`,
  `PaperLib.FirstOrder.Language.PartialHom.restrict`,
  `PaperLib.FirstOrder.Language.PartialHom.ofGlobal`.
- `PaperLib.FirstOrder.Language.IsHomCompact`,
  `PaperLib.FirstOrder.Language.isHomCompact_of_finite`,
  `PaperLib.FirstOrder.Language.exists_hom_of_finite_substructures`.
- `PaperLib.FirstOrder.Language.ltLanguage`,
  `PaperLib.FirstOrder.Language.instIsRelationalLtLanguage`,
  `PaperLib.FirstOrder.Language.ltStructure`, `PaperLib.FirstOrder.Language.instLtStructureNat`,
  `PaperLib.FirstOrder.Language.instLtStructureInt`,
  `PaperLib.FirstOrder.Language.nonempty_hom_ltLanguage_of_finite`,
  `PaperLib.FirstOrder.Language.instIsEmptyHomIntNatLt`,
  `PaperLib.FirstOrder.Language.not_isHomCompact_nat_lt`.
- `PaperLib.FirstOrder.Language.IsPCSPTemplate`,
  `PaperLib.FirstOrder.Language.Hom.reindexPi`, `PaperLib.FirstOrder.Language.Polymorphism`,
  `PaperLib.FirstOrder.Language.Polymorphism.minor`,
  `PaperLib.FirstOrder.Language.Polymorphism.ofCoord`,
  `PaperLib.FirstOrder.Language.IsPCSPTemplate.nonempty_polymorphism`.

## References

* Lorenzo Ciardo, Stanislav Živný, *Hierarchies of Minion Tests for PCSPs through Tensors*,
  arXiv:2207.02277 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.Structure

/-! ### 1. Induced Relational Substructures and Partial Homomorphisms -/

namespace Substructure
section InducedRelational
universe u v w

/-- The induced `L`-substructure on an arbitrary subset `S : Set M` of a structure over a
relational language `L`. -/
@[expose] def ofSet (L : Language.{u, v}) {M : Type w} [L.Structure M] [L.IsRelational]
    (S : Set M) : L.Substructure M where
  carrier := S
  fun_mem {_} := isEmptyElim

/-- Definitional unfolding of `Substructure.ofSet`. -/
theorem ofSet_def (L : Language.{u, v}) {M : Type w} [L.Structure M] [L.IsRelational]
    (S : Set M) :
    Substructure.ofSet L S = ⟨S, fun {_} ↦ isEmptyElim⟩ := rfl

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [L.IsRelational]

/-- The underlying carrier set of `Substructure.ofSet L S` is `S`. -/
@[simp] theorem coe_ofSet (S : Set M) : (Substructure.ofSet L S : Set M) = S := rfl

/-- Membership in `Substructure.ofSet L S` coincides with membership in `S`. -/
@[simp, grind =] theorem mem_ofSet {S : Set M} {x : M} :
    x ∈ Substructure.ofSet L S ↔ x ∈ S := Iff.rfl

/-- Inclusion of induced relational substructures corresponds to subset inclusion of carriers. -/
@[simp, grind =] theorem ofSet_le_ofSet {S T : Set M} :
    Substructure.ofSet L S ≤ Substructure.ofSet L T ↔ S ⊆ T := Iff.rfl

/-- Rebuilding the induced relational substructure on the carrier of `S : L.Substructure M`
recovers `S`. -/
@[simp] theorem ofSet_coe (S : L.Substructure M) :
    Substructure.ofSet L (S : Set M) = S :=
  _root_.FirstOrder.Language.Substructure.ext fun _ ↦ Iff.rfl

/-- Relation symbols on `Substructure.ofSet L S` are interpreted by restricting the ambient
relation on `M`. -/
@[simp] theorem relMap_ofSet {S : Set M} {n : ℕ} (R : L.Relations n)
    (x : Fin n → Substructure.ofSet L S) :
    Structure.RelMap R x ↔ Structure.RelMap R (fun i ↦ (x i : M)) := Iff.rfl

/-- When `S : Set M` is finite, the induced relational substructure `Substructure.ofSet L S` has
finite carrier type. -/
theorem finite_ofSet {S : Set M} (hS : S.Finite) : Finite (Substructure.ofSet L S) :=
  hS.to_subtype

end InducedRelational
end Substructure

section PartialHom
universe u v w w'

/-- A partial `L`-homomorphism from `M` to `N` with domain `S : Set M` over a relational language
`L`, defined as an `L`-homomorphism out of the induced substructure `Substructure.ofSet L S`. -/
abbrev PartialHom (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] [L.IsRelational] (S : Set M) :=
  Substructure.ofSet L S →[L] N

namespace PartialHom
variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
  [L.Structure M] [L.Structure N] [L.IsRelational]

/-- Restricts a partial `L`-homomorphism `f : PartialHom L M N S` along a subset inclusion
`hVS : V ⊆ S`. -/
@[expose] def restrict {V S : Set M} (hVS : V ⊆ S) (f : PartialHom L M N S) : PartialHom L M N V :=
  f.comp (_root_.FirstOrder.Language.Substructure.inclusion
    (Substructure.ofSet_le_ofSet.mpr hVS)).toHom

/-- Definitional unfolding of `PartialHom.restrict`. -/
theorem restrict_def {V S : Set M} (hVS : V ⊆ S) (f : PartialHom L M N S) :
    PartialHom.restrict hVS f =
      f.comp (_root_.FirstOrder.Language.Substructure.inclusion
        (Substructure.ofSet_le_ofSet.mpr hVS)).toHom := rfl

/-- Pointwise evaluation of `PartialHom.restrict hVS f` at `x : Substructure.ofSet L V`. -/
@[simp, grind =] theorem restrict_apply {V S : Set M} (hVS : V ⊆ S) (f : PartialHom L M N S)
    (x : Substructure.ofSet L V) :
    PartialHom.restrict hVS f x = f ⟨x, hVS x.property⟩ := rfl

/-- Restricting a partial homomorphism along a reflexive inclusion `S ⊆ S` is the identity. -/
@[simp] theorem restrict_refl {S : Set M} {hSS : S ⊆ S} (f : PartialHom L M N S) :
    PartialHom.restrict hSS f = f := rfl

/-- Iterated subset restrictions of a partial homomorphism compose into a single restriction. -/
theorem restrict_restrict {U V S : Set M} (hUV : U ⊆ V) (hVS : V ⊆ S)
    (f : PartialHom L M N S) :
    PartialHom.restrict hUV (PartialHom.restrict hVS f) =
      PartialHom.restrict (hUV.trans hVS) f := rfl

/-- Restricts a global `L`-homomorphism `g : M →[L] N` to a partial homomorphism on `S : Set M`. -/
@[expose] def ofGlobal (g : M →[L] N) (S : Set M) : PartialHom L M N S :=
  g.comp (Substructure.ofSet L S).subtype.toHom

/-- Definitional unfolding of `PartialHom.ofGlobal`. -/
theorem ofGlobal_def (g : M →[L] N) (S : Set M) :
    PartialHom.ofGlobal g S = g.comp (Substructure.ofSet L S).subtype.toHom := rfl

/-- Pointwise evaluation of `PartialHom.ofGlobal g S` at `x : Substructure.ofSet L S`. -/
@[simp, grind =] theorem ofGlobal_apply (g : M →[L] N) (S : Set M)
    (x : Substructure.ofSet L S) :
    PartialHom.ofGlobal g S x = g x := rfl

/-- Restricting `PartialHom.ofGlobal g S` along `hVS : V ⊆ S` yields `PartialHom.ofGlobal g V`. -/
@[simp] theorem restrict_ofGlobal {V S : Set M} (hVS : V ⊆ S) (g : M →[L] N) :
    PartialHom.restrict hVS (PartialHom.ofGlobal g S) = PartialHom.ofGlobal g V := rfl

end PartialHom
end PartialHom

/-! ### 2. Homomorphism Compactness and Finite Relational Targets -/

section HomCompactness

/-- An `L`-structure `A` is homomorphism-compact with respect to input structures in `Type w'` if
every `L`-structure `X : Type w'` whose finite `L`-substructures all map homomorphically into `A`
admits a global `L`-homomorphism `X →[L] A`. -/
@[expose] def IsHomCompact.{u, v, w, w'} (L : Language.{u, v}) (A : Type w)
    [L.Structure A] : Prop :=
  ∀ (X : Type w') [L.Structure X],
    (∀ (S : L.Substructure X), Finite S → Nonempty (S →[L] A)) → Nonempty (X →[L] A)

/-- Definitional unfolding of `IsHomCompact`. -/
theorem isHomCompact_def.{u, v, w, w'} (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsHomCompact.{u, v, w, w'} L A =
      (∀ (X : Type w') [L.Structure X],
        (∀ (S : L.Substructure X), Finite S → Nonempty (S →[L] A)) → Nonempty (X →[L] A)) := rfl

/-- Logical characterization of `IsHomCompact`. -/
@[grind =] theorem isHomCompact_iff.{u, v, w, w'} {L : Language.{u, v}} {A : Type w}
    [L.Structure A] :
    IsHomCompact.{u, v, w, w'} L A ↔
      ∀ (X : Type w') [L.Structure X],
        (∀ (S : L.Substructure X), Finite S → Nonempty (S →[L] A)) → Nonempty (X →[L] A) :=
  Iff.rfl

/-- Every finite structure `A` over a relational first-order language `L` is
homomorphism-compact: if every finite substructure of an `L`-structure `X` admits an
`L`-homomorphism into `A`, then `X` admits a global `L`-homomorphism into `A`. -/
theorem isHomCompact_of_finite.{u, v, w, w'} {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] [Finite A] : IsHomCompact.{u, v, w, w'} L A := by
  intro X _ hfin
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    let Idx := Σ (n : ℕ) (R : L.Relations n), { t : Fin n → X // Structure.RelMap R t }
    let C : Idx → Set (X → A) := fun c ↦ { f : X → A | Structure.RelMap c.2.1 (f ∘ c.2.2.val) }
    have hclosed : ∀ c : Idx, IsClosed (C c) := fun ⟨n, R, ⟨t, _⟩⟩ ↦ by
      have hev : Continuous (fun (f : X → A) (i : Fin n) ↦ f (t i)) :=
        continuous_pi fun i ↦ continuous_apply (t i)
      exact (isClosed_discrete { y : Fin n → A | Structure.RelMap R y }).preimage hev
    have hfip : ∀ s : Finset Idx, (⋂ c ∈ s, C c).Nonempty := fun s ↦ by
      let Sset : Set X := ⋃ c ∈ (s : Set Idx), Set.range c.2.2.val
      have hSfin : Sset.Finite := s.finite_toSet.biUnion fun c _ ↦ Set.finite_range c.2.2.val
      obtain ⟨f₀⟩ := hfin (Substructure.ofSet L Sset) (Substructure.finite_ofSet hSfin)
      classical
      refine ⟨fun x ↦ if hx : x ∈ Sset then f₀ ⟨x, hx⟩ else a₀, Set.mem_iInter₂.mpr ?_⟩
      rintro ⟨n, R, ⟨t, ht⟩⟩ hc
      let t' : Fin n → Substructure.ofSet L Sset :=
        fun i ↦ ⟨t i, Set.mem_biUnion hc ⟨i, rfl⟩⟩
      have ht' : Structure.RelMap R t' := (Substructure.relMap_ofSet R t').mpr ht
      have hmap : Structure.RelMap R (f₀ ∘ t') := f₀.map_rel R t' ht'
      have heq : ((fun x ↦ if hx : x ∈ Sset then f₀ ⟨x, hx⟩ else a₀) ∘ t) = f₀ ∘ t' := by
        ext i
        dsimp only [Function.comp_apply]
        split_ifs with hx
        · rfl
        · exact (hx (Set.mem_biUnion hc ⟨i, rfl⟩)).elim
      change Structure.RelMap R ((fun x ↦ if hx : x ∈ Sset then f₀ ⟨x, hx⟩ else a₀) ∘ t)
      rwa [heq]
    obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hclosed hfip
    exact ⟨⟨f, fun {_} F ↦ isEmptyElim F,
      fun {n} R t ht ↦ Set.mem_iInter.mp hf ⟨n, R, ⟨t, ht⟩⟩⟩⟩
  · have : IsEmpty A := not_nonempty_iff.mp hA
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨f₀⟩ := hfin (Substructure.ofSet L ({x₀} : Set X))
        (Substructure.finite_ofSet (Set.finite_singleton x₀))
      exact isEmptyElim (f₀ ⟨x₀, Set.mem_singleton x₀⟩)
    · have : IsEmpty X := not_nonempty_iff.mp hX
      obtain ⟨f₀⟩ := hfin (Substructure.ofSet L (∅ : Set X))
        (Substructure.finite_ofSet Set.finite_empty)
      refine ⟨⟨isEmptyElim, fun {_} F ↦ isEmptyElim F, fun {n} R x hx ↦ ?_⟩⟩
      cases n with
      | zero =>
        let x' : Fin 0 → Substructure.ofSet L (∅ : Set X) := finZeroElim
        have hx' : Structure.RelMap R x' := by
          rw [Substructure.relMap_ofSet]
          convert hx
        convert f₀.map_rel R x' hx' using 1
      | succ k => exact isEmptyElim (x 0)

/-- Subset-indexed form of homomorphism compactness for finite relational targets: if every finite
subset `S : Set X` supports a partial `L`-homomorphism into a finite structure `A`, then `X` admits
a global `L`-homomorphism `X →[L] A`. -/
theorem exists_hom_of_finite_substructures.{u, v, w, w'} {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A] [Finite A]
    (h : ∀ S : Set X, S.Finite → Nonempty (PartialHom L X A S)) :
    Nonempty (X →[L] A) := by
  refine isHomCompact_of_finite.{u, v, w, w'} A X fun S hS ↦ ?_
  have : Finite S := hS
  obtain ⟨f⟩ := h (S : Set X) (S : Set X).toFinite
  exact ⟨f.comp (_root_.FirstOrder.Language.Substructure.inclusion
    (le_of_eq (Substructure.ofSet_coe S).symm)).toHom⟩

end HomCompactness

/-! ### Sharpness Counterexample: Infinite Strict Linear Order `(ℕ, <)` -/

section StrictOrderCounterexample

/-- The relational first-order language with no function symbols and a single binary relation symbol
`Unit.unit : ltLanguage.Relations 2` representing strict inequality `<`. -/
@[expose] def ltLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- Definitional unfolding of `ltLanguage`. -/
theorem ltLanguage_def :
    ltLanguage =
      ⟨fun _ ↦ Empty, fun
        | 2 => Unit
        | _ => Empty⟩ := rfl

/-- `ltLanguage` has no function symbols and is therefore relational. -/
@[expose] instance instIsRelationalLtLanguage : ltLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `ltLanguage`-structure on any type `α` equipped with `[LT α]`, interpreting the
unique binary relation symbol as `x 0 < x 1`. Kept as a `def` rather than a global instance to
avoid polluting `Structure` synthesis on arbitrary types with `LT`. -/
@[expose, instance_reducible]
def ltStructure (α : Type*) [LT α] : ltLanguage.Structure α where
  funMap {_} := isEmptyElim
  RelMap {n} R x :=
    match n, R with
    | 2, () => x 0 < x 1

/-- Definitional unfolding of `ltStructure`. -/
theorem ltStructure_def (α : Type*) [LT α] :
    ltStructure α =
      ⟨fun {_} ↦ isEmptyElim, fun {n} R x ↦
        match n, R with
        | 2, () => x 0 < x 1⟩ := rfl

/-- Under `ltStructure α`, the binary relation symbol `()` holds on `x : Fin 2 → α` iff
`x 0 < x 1`. -/
theorem ltStructure_relMap {α : Type*} [LT α] (x : Fin 2 → α) :
    @Structure.RelMap ltLanguage α (ltStructure α) 2 () x ↔ x 0 < x 1 := Iff.rfl

/-- Standard strict-order `ltLanguage`-structure on `ℕ`. -/
instance instLtStructureNat : ltLanguage.Structure ℕ := ltStructure ℕ

/-- Standard strict-order `ltLanguage`-structure on `ℤ`. -/
instance instLtStructureInt : ltLanguage.Structure ℤ := ltStructure ℤ

/-- On `ℕ`, the binary relation symbol of `ltLanguage` is strict inequality `<`. -/
@[simp] theorem relMap_ltLanguage_nat (x : Fin 2 → ℕ) :
    Structure.RelMap (L := ltLanguage) (n := 2) () x ↔ x 0 < x 1 := Iff.rfl

/-- On `ℤ`, the binary relation symbol of `ltLanguage` is strict inequality `<`. -/
@[simp] theorem relMap_ltLanguage_int (x : Fin 2 → ℤ) :
    Structure.RelMap (L := ltLanguage) (n := 2) () x ↔ x 0 < x 1 := Iff.rfl

/-- Every finite substructure of `(ℤ, <)` admits an `ltLanguage`-homomorphism into `(ℕ, <)`,
obtained by translating the minimum element of a nonempty carrier to `0`. -/
theorem nonempty_hom_ltLanguage_of_finite (S : ltLanguage.Substructure ℤ) (hS : Finite S) :
    Nonempty (S →[ltLanguage] ℕ) := by
  let _ : Finite S := hS
  by_cases hne : Nonempty S
  · obtain ⟨s₀⟩ := hne
    let F : Finset ℤ := (S : Set ℤ).toFinite.toFinset
    have hF : F.Nonempty := ⟨s₀.val, (S : Set ℤ).toFinite.mem_toFinset.mpr s₀.property⟩
    let m : ℤ := F.min' hF
    refine ⟨⟨fun x ↦ ((x : ℤ) - m).toNat, fun {_} ↦ isEmptyElim, fun {n} R x hx ↦ ?_⟩⟩
    match n, R with
    | 2, () =>
      have hm₀ : m ≤ (x 0 : ℤ) :=
        F.min'_le (x 0 : ℤ) ((S : Set ℤ).toFinite.mem_toFinset.mpr (x 0).property)
      have hlt : (x 0 : ℤ) < (x 1 : ℤ) := hx
      change ((x 0 : ℤ) - m).toNat < ((x 1 : ℤ) - m).toNat
      omega
  · have : IsEmpty S := not_nonempty_iff.mp hne
    exact ⟨⟨isEmptyElim, fun {_} ↦ isEmptyElim, fun {n} R x ↦
      match n, R with
      | 2, () => isEmptyElim (x 0)⟩⟩

/-- No global `ltLanguage`-homomorphism exists from `(ℤ, <)` to `(ℕ, <)`, since an infinite
strictly descending chain below `0` in `ℤ` cannot map strictly monotonically into `ℕ`. -/
instance instIsEmptyHomIntNatLt : IsEmpty (ℤ →[ltLanguage] ℕ) := ⟨fun g ↦ by
  have hbound : ∀ k : ℕ, g (-(k : ℤ)) + k ≤ g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (-(↑(k + 1) : ℤ)) < -(k : ℤ) := by omega
      have hlt : g (-(↑(k + 1) : ℤ)) < g (-(k : ℤ)) :=
        g.map_rel (n := 2) () ![-(↑(k + 1) : ℤ), -(k : ℤ)] hstep
      omega
  have hk := hbound (g 0 + 1)
  omega⟩

/-- The infinite strict linear order `(ℕ, <)` is not homomorphism-compact, demonstrating the
necessity of the `[Finite A]` hypothesis in `isHomCompact_of_finite`. -/
theorem not_isHomCompact_nat_lt : ¬ IsHomCompact.{0, 0, 0, 0} ltLanguage ℕ := fun hc ↦
  let ⟨g⟩ := hc ℤ nonempty_hom_ltLanguage_of_finite
  isEmptyElim g

end StrictOrderCounterexample

/-! ### 3. Promise Templates, Direct Powers, and Polymorphisms -/

section PCSPTemplate
universe u v w w' w''

/-- A pair `(A, B)` of `L`-structures forms a promise constraint satisfaction template when there
exists at least one `L`-homomorphism `A →[L] B`. -/
@[expose] def IsPCSPTemplate (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] : Prop :=
  Nonempty (A →[L] B)

/-- Definitional unfolding of `IsPCSPTemplate`. -/
theorem isPCSPTemplate_def (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] :
    IsPCSPTemplate L A B = Nonempty (A →[L] B) := rfl

/-- `IsPCSPTemplate L A B` holds if and only if `A →[L] B` is nonempty. -/
@[simp, grind =] theorem isPCSPTemplate_iff {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] :
    IsPCSPTemplate L A B ↔ Nonempty (A →[L] B) := Iff.rfl

/-- Every `L`-structure `A` forms a classical CSP template `(A, A)` via `Hom.id L A`. -/
@[refl] theorem IsPCSPTemplate.refl (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    IsPCSPTemplate L A A :=
  ⟨_root_.FirstOrder.Language.Hom.id L A⟩

/-- Promise templates compose transitively along `L`-homomorphisms. -/
@[trans] theorem IsPCSPTemplate.trans {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {C : Type w''} [L.Structure A] [L.Structure B] [L.Structure C]
    (hAB : IsPCSPTemplate L A B) (hBC : IsPCSPTemplate L B C) :
    IsPCSPTemplate L A C :=
  let ⟨f⟩ := hAB
  let ⟨g⟩ := hBC
  ⟨g.comp f⟩

end PCSPTemplate

namespace Hom
section ReindexPi
universe u v w

/-- Contravariant coordinate-reindexing `L`-homomorphism `(Fin n → A) →[L] (Fin m → A)` between
direct powers of `A` induced by an index map `π : Fin m → Fin n`, sending `a ↦ a ∘ π`. -/
@[expose] def reindexPi (L : Language.{u, v}) (A : Type w) [L.Structure A] {m n : ℕ}
    (π : Fin m → Fin n) : (Fin n → A) →[L] (Fin m → A) where
  toFun a := a ∘ π
  map_fun' _ _ := rfl
  map_rel' _ _ h i := h (π i)

/-- Definitional unfolding of `Hom.reindexPi`. -/
theorem reindexPi_def (L : Language.{u, v}) (A : Type w) [L.Structure A] {m n : ℕ}
    (π : Fin m → Fin n) :
    Hom.reindexPi L A π = ⟨fun a ↦ a ∘ π, fun _ _ ↦ rfl, fun _ _ h i ↦ h (π i)⟩ := rfl

/-- Evaluation of `Hom.reindexPi L A π` on a tuple `a : Fin n → A` precomposes `a` with `π`. -/
@[simp, grind =] theorem reindexPi_apply {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {m n : ℕ} (π : Fin m → Fin n) (a : Fin n → A) :
    Hom.reindexPi L A π a = a ∘ π := rfl

/-- Reindexing `Fin n → A` along the identity map `_root_.id` yields `Hom.id`. -/
@[simp] theorem reindexPi_id (L : Language.{u, v}) (A : Type w) [L.Structure A] (n : ℕ) :
    Hom.reindexPi L A (_root_.id : Fin n → Fin n) =
      _root_.FirstOrder.Language.Hom.id L (Fin n → A) := rfl

/-- Contravariant functoriality of `Hom.reindexPi`: reindexing along `σ ∘ π` equals composing
`Hom.reindexPi L A π` with `Hom.reindexPi L A σ`. -/
theorem reindexPi_comp (L : Language.{u, v}) (A : Type w) [L.Structure A] {m n k : ℕ}
    (σ : Fin n → Fin k) (π : Fin m → Fin n) :
    Hom.reindexPi L A (σ ∘ π) = (Hom.reindexPi L A π).comp (Hom.reindexPi L A σ) := rfl

end ReindexPi
end Hom

section Polymorphism
universe u v w w'

/-- An `n`-ary polymorphism of a pair `(A, B)` of `L`-structures is an `L`-homomorphism from the
`n`-th direct power `Fin n → A` into `B`. -/
abbrev Polymorphism (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] (n : ℕ) :=
  (Fin n → A) →[L] B

namespace Polymorphism
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]

/-- The minor `f_{/π}` of an `m`-ary polymorphism `f : Polymorphism L A B m` along an index map
`π : Fin m → Fin n`, obtained by precomposing `f` with `Hom.reindexPi L A π`. -/
@[expose] def minor {m n : ℕ} (π : Fin m → Fin n) (f : Polymorphism L A B m) :
    Polymorphism L A B n :=
  f.comp (Hom.reindexPi L A π)

/-- Definitional unfolding of `Polymorphism.minor`. -/
theorem minor_def {m n : ℕ} (π : Fin m → Fin n) (f : Polymorphism L A B m) :
    Polymorphism.minor π f = f.comp (Hom.reindexPi L A π) := rfl

/-- Evaluation of the minor `Polymorphism.minor π f` on a tuple `a : Fin n → A`. -/
@[simp, grind =] theorem minor_apply {m n : ℕ} (π : Fin m → Fin n) (f : Polymorphism L A B m)
    (a : Fin n → A) :
    Polymorphism.minor π f a = f (a ∘ π) := rfl

/-- Taking the minor of `f` along the identity map `_root_.id` returns `f`. -/
@[simp] theorem minor_id {n : ℕ} (f : Polymorphism L A B n) :
    Polymorphism.minor (_root_.id : Fin n → Fin n) f = f := rfl

/-- Covariant functoriality of `Polymorphism.minor`: the minor along a composite `σ ∘ π` equals
applying `Polymorphism.minor σ` after `Polymorphism.minor π`. -/
theorem minor_comp {m n k : ℕ} (σ : Fin n → Fin k) (π : Fin m → Fin n)
    (f : Polymorphism L A B m) :
    Polymorphism.minor (σ ∘ π) f = Polymorphism.minor σ (Polymorphism.minor π f) := rfl

/-- Iterated minors collapse to a single minor along the composed coordinate map `σ ∘ π`. -/
@[simp] theorem minor_minor {m n k : ℕ} (σ : Fin n → Fin k) (π : Fin m → Fin n)
    (f : Polymorphism L A B m) :
    Polymorphism.minor σ (Polymorphism.minor π f) = Polymorphism.minor (σ ∘ π) f := rfl

/-- Dictator (coordinate-projected) `n`-ary polymorphism evaluating a template homomorphism
`h : A →[L] B` on coordinate `i : Fin n`. -/
@[expose] def ofCoord {n : ℕ} (i : Fin n) (h : A →[L] B) : Polymorphism L A B n :=
  h.comp (_root_.FirstOrder.Language.Hom.proj L (fun _ : Fin n ↦ A) i)

/-- Definitional unfolding of `Polymorphism.ofCoord`. -/
theorem ofCoord_def {n : ℕ} (i : Fin n) (h : A →[L] B) :
    Polymorphism.ofCoord i h =
      h.comp (_root_.FirstOrder.Language.Hom.proj L (fun _ : Fin n ↦ A) i) := rfl

/-- Evaluation of `Polymorphism.ofCoord i h` on `a : Fin n → A` returns `h (a i)`. -/
@[simp, grind =] theorem ofCoord_apply {n : ℕ} (i : Fin n) (h : A →[L] B) (a : Fin n → A) :
    Polymorphism.ofCoord i h a = h (a i) := rfl

/-- Taking the minor of a coordinate-projected polymorphism `Polymorphism.ofCoord i h` along `π`
shifts the active coordinate to `π i`. -/
@[simp] theorem minor_ofCoord {m n : ℕ} (π : Fin m → Fin n) (i : Fin m) (h : A →[L] B) :
    Polymorphism.minor π (Polymorphism.ofCoord i h) = Polymorphism.ofCoord (π i) h := rfl

end Polymorphism

/-- Every promise template `(A, B)` admits at least one `n`-ary polymorphism for every positive
arity `0 < n`, witnessed by projecting onto coordinate `0`. -/
theorem IsPCSPTemplate.nonempty_polymorphism {L : Language.{u, v}} {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {n : ℕ} (hn : 0 < n) (hAB : IsPCSPTemplate L A B) :
    Nonempty (Polymorphism L A B n) :=
  let ⟨h⟩ := hAB
  ⟨Polymorphism.ofCoord ⟨0, hn⟩ h⟩

end Polymorphism

end PaperLib.FirstOrder.Language

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Multi-Sorted First-Order Languages, Structures, Morphisms, and Amalgamation

This module develops multi-sorted first-order languages, language morphisms and equivalences,
the complete Boolean algebra of sublanguages, multi-sorted structures, homomorphisms, strong
embeddings, isomorphisms, substructures, language reducts, and sublanguage amalgamation over an
arbitrary sort type `S : Type w`, allowing empty sort carriers throughout.

## Main declarations

- `FirstOrder.MSLanguage`, `FirstOrder.MSLanguage.LHom`, `FirstOrder.MSLanguage.LEquiv`,
  `FirstOrder.MSLanguage.Sublanguage`: multi-sorted languages, morphisms, equivalences, and the
  complete Boolean algebra of sublanguages over `S` (together with the universe-polymorphic
  sort witness `FirstOrder.MSLanguage.nontrivial_ulift_nat`).
- `FirstOrder.MSLanguage.MSStructure`, `FirstOrder.MSLanguage.Hom`,
  `FirstOrder.MSLanguage.Embedding`, `FirstOrder.MSLanguage.Equiv`,
  `FirstOrder.MSLanguage.Substructure`: multi-sorted structures, morphisms, substructures,
  language reducts, and amalgamation on joins `⨆ i, Lᵢ`.
-/

@[expose] public section

section LanguagesAndSublanguages

/- Explicit universe variables parameterize symbol universes and the sort universe. -/
universe u v u' v' u'' v'' w

open Cardinal

namespace FirstOrder

/-- A multi-sorted first-order language over a sort type `S` consists of `n`-ary function symbol
types `Functions n σ s` for each input sort profile `σ : Fin n → S` and output sort `s : S`, and
`n`-ary relation symbol types `Relations n σ` for each argument sort profile `σ : Fin n → S`. -/
structure MSLanguage (S : Type w) : Type (max u v w + 1) where
  /-- Function symbols of arity `n`, input sorts `σ : Fin n → S`, and output sort `s : S`. -/
  Functions : (n : ℕ) → (Fin n → S) → S → Type u
  /-- Relation symbols of arity `n` and argument sorts `σ : Fin n → S`. -/
  Relations : (n : ℕ) → (Fin n → S) → Type v

namespace MSLanguage

variable {S : Type w}

/-- Constant symbols (`0`-ary function symbols) of sort `s` in `L`. -/
abbrev Constants (L : MSLanguage.{u, v, w} S) (s : S) : Type u := L.Functions 0 Fin.elim0 s

/-- Sum type of all function and relation symbols of `L`. -/
abbrev Symbols (L : MSLanguage.{u, v, w} S) : Type (max u v w) :=
  (Σ (n : ℕ) (σ : Fin n → S) (s : S), L.Functions n σ s) ⊕
    (Σ (n : ℕ) (σ : Fin n → S), L.Relations n σ)

/-- Cardinality of `L`, defined as the cardinality of its symbol type. -/
def card (L : MSLanguage.{u, v, w} S) : Cardinal.{max u v w} := #L.Symbols

/-- A multi-sorted language `L` is relational if it has no function symbols of any signature. -/
def IsRelational (L : MSLanguage.{u, v, w} S) : Prop :=
  ∀ (n : ℕ) (σ : Fin n → S) (s : S), IsEmpty (L.Functions n σ s)

/-- Unfolding characterization of `MSLanguage.IsRelational`. -/
@[grind =] lemma isRelational_iff {L : MSLanguage.{u, v, w} S} :
    L.IsRelational ↔ ∀ (n : ℕ) (σ : Fin n → S) (s : S), IsEmpty (L.Functions n σ s) := Iff.rfl

/-- A multi-sorted language `L` is algebraic if it has no relation symbols of any signature. -/
def IsAlgebraic (L : MSLanguage.{u, v, w} S) : Prop :=
  ∀ (n : ℕ) (σ : Fin n → S), IsEmpty (L.Relations n σ)

/-- Unfolding characterization of `MSLanguage.IsAlgebraic`. -/
@[grind =] lemma isAlgebraic_iff {L : MSLanguage.{u, v, w} S} :
    L.IsAlgebraic ↔ ∀ (n : ℕ) (σ : Fin n → S), IsEmpty (L.Relations n σ) := Iff.rfl

variable (S) in
/-- Empty multi-sorted language over `S`, having no function or relation symbols. -/
protected def empty : MSLanguage.{u, v, w} S := ⟨fun _ _ _ ↦ PEmpty, fun _ _ ↦ PEmpty⟩

/- Global `Inhabited` instance on the newly defined type `MSLanguage S`. -/
/-- `MSLanguage S` is inhabited by the empty language. -/
instance instInhabited : Inhabited (MSLanguage.{u, v, w} S) := ⟨MSLanguage.empty S⟩

/-- Disjoint union of two multi-sorted languages over the same sort type `S`. -/
protected def sum (L : MSLanguage.{u, v, w} S) (L' : MSLanguage.{u', v', w} S) :
    MSLanguage.{max u u', max v v', w} S :=
  ⟨fun n σ s ↦ L.Functions n σ s ⊕ L'.Functions n σ s,
    fun n σ ↦ L.Relations n σ ⊕ L'.Relations n σ⟩

/-- Multi-sorted language with binary relation symbols on every sort pair and no functions. -/
def binaryRelLang (S : Type w) : MSLanguage.{u, v, w} S :=
  ⟨fun _ _ _ ↦ PEmpty, fun n _ ↦ ULift.{v} (PLift (n = 2))⟩

/-- Multi-sorted language with unary function symbols between all sorts and no relations. -/
def unaryFuncLang (S : Type w) : MSLanguage.{u, v, w} S :=
  ⟨fun n _ _ ↦ ULift.{u} (PLift (n = 1)), fun _ _ ↦ PEmpty⟩

/-- Universe-lifted `ℕ` is nontrivial. -/
lemma nontrivial_ulift_nat : Nontrivial (ULift.{w} ℕ) :=
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ Nat.zero_ne_one (ULift.up.inj h)⟩⟩

/-- Positive witness: `binaryRelLang` on `ULift ℕ` is a relational multi-sorted language. -/
theorem exists_isRelational :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S), L.IsRelational :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang _, fun _ _ _ ↦ ⟨PEmpty.elim⟩⟩

/-- Negative witness: `unaryFuncLang` on `ULift ℕ` is not relational. -/
theorem exists_not_isRelational :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S), ¬ L.IsRelational :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, unaryFuncLang _,
    fun h ↦ (h 1 ![ULift.up 0] (ULift.up 1)).false ⟨PLift.up rfl⟩⟩

/-- Positive witness: `unaryFuncLang` on `ULift ℕ` is an algebraic multi-sorted language. -/
theorem exists_isAlgebraic :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S), L.IsAlgebraic :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, unaryFuncLang _, fun _ _ ↦ ⟨PEmpty.elim⟩⟩

/-- Negative witness: `binaryRelLang` on `ULift ℕ` is not algebraic. -/
theorem exists_not_isAlgebraic :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S), ¬ L.IsAlgebraic :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang _,
    fun h ↦ (h 2 ![ULift.up 0, ULift.up 1]).false ⟨PLift.up rfl⟩⟩

/-- Morphism of multi-sorted languages over `S`, preserving symbol signatures. -/
@[ext] structure LHom (L : MSLanguage.{u, v, w} S) (L' : MSLanguage.{u', v', w} S) :
    Type (max u v u' v' w) where
  /-- Mapping on function symbols of each signature `(n, σ, s)`. -/
  onFunction : ∀ {n : ℕ} {σ : Fin n → S} {s : S},
    L.Functions n σ s → L'.Functions n σ s := by exact fun {_ _ _} ↦ isEmptyElim
  /-- Mapping on relation symbols of each signature `(n, σ)`. -/
  onRelation : ∀ {n : ℕ} {σ : Fin n → S},
    L.Relations n σ → L'.Relations n σ := by exact fun {_ _} ↦ isEmptyElim

@[inherit_doc FirstOrder.MSLanguage.LHom]
scoped[FirstOrder.MSLanguage] infixl:10 (name := msLHomNotation) " →ᴸ " =>
  FirstOrder.MSLanguage.LHom

namespace LHom

variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
  {L'' : MSLanguage.{u'', v'', w} S}

variable (L) in
/-- Identity morphism on `L`. -/
@[simps] protected def id : LHom L L := ⟨_root_.id, _root_.id⟩

/- Global `Inhabited` instance on `LHom L L`. -/
/-- `LHom L L` is inhabited by `LHom.id L`. -/
instance instInhabited : Inhabited (LHom L L) := ⟨LHom.id L⟩

/-- Composition of multi-sorted language morphisms. -/
@[simps] def comp (g : LHom L' L'') (f : LHom L L') : LHom L L'' :=
  ⟨fun sym ↦ g.onFunction (f.onFunction sym), fun sym ↦ g.onRelation (f.onRelation sym)⟩

/-- Left identity law for composition of multi-sorted language morphisms. -/
@[simp, grind =] lemma id_comp (f : LHom L L') : (LHom.id L').comp f = f := rfl

/-- Right identity law for composition of multi-sorted language morphisms. -/
@[simp, grind =] lemma comp_id (f : LHom L L') : f.comp (LHom.id L) = f := rfl

/-- Associativity of composition of multi-sorted language morphisms. -/
@[simp, grind =] lemma comp_assoc {L₃ : MSLanguage S} (h : LHom L'' L₃) (g : LHom L' L'')
    (f : LHom L L') : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Left inclusion into `L.sum L'`. -/
@[simps] protected def sumInl : LHom L (L.sum L') := ⟨Sum.inl, Sum.inl⟩

/-- Right inclusion into `L.sum L'`. -/
@[simps] protected def sumInr : LHom L' (L.sum L') := ⟨Sum.inr, Sum.inr⟩

/-- Copairing of two language morphisms out of `L.sum L''`. -/
@[simps] protected def sumElim (f : LHom L L') (g : LHom L'' L') : LHom (L.sum L'') L' :=
  ⟨Sum.elim f.onFunction g.onFunction, Sum.elim f.onRelation g.onRelation⟩

/-- A language morphism is injective when its maps on all symbol signatures are injective. -/
def IsInjective (f : LHom L L') : Prop :=
  (∀ {n : ℕ} {σ : Fin n → S} {s : S}, Function.Injective (@f.onFunction n σ s)) ∧
    (∀ {n : ℕ} {σ : Fin n → S}, Function.Injective (@f.onRelation n σ))

/-- Unfolding characterization of `LHom.IsInjective`. -/
@[grind =] lemma isInjective_iff {f : LHom L L'} : f.IsInjective ↔
      (∀ {n : ℕ} {σ : Fin n → S} {s : S}, Function.Injective (@f.onFunction n σ s)) ∧
        (∀ {n : ℕ} {σ : Fin n → S}, Function.Injective (@f.onRelation n σ)) := Iff.rfl

/-- Positive witness: `LHom.sumInl` into a proper sum language is injective. -/
theorem exists_isInjective :
    ∃ (S : Type w) (_ : Nontrivial S) (L₁ L₂ : MSLanguage.{u, v, w} S) (f : LHom L₁ L₂),
      f.IsInjective := by
  let L₀ := unaryFuncLang.{u, v, w} (ULift.{w} ℕ)
  exact ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, L₀.sum (binaryRelLang _),
    LHom.sumInl, ⟨fun {_ _ _} ↦ Sum.inl_injective, fun {_ _} ↦ Sum.inl_injective⟩⟩

/-- Negative witness: folding `L₀.sum L₀` onto `L₀` is not injective when `L₀` has symbols. -/
theorem exists_not_isInjective :
    ∃ (S : Type w) (_ : Nontrivial S) (L₁ L₂ : MSLanguage.{u, v, w} S) (f : LHom L₁ L₂),
      ¬ f.IsInjective := by
  let L₀ := unaryFuncLang.{u, v, w} (ULift.{w} ℕ)
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀.sum L₀, L₀,
    LHom.sumElim (LHom.id L₀) (LHom.id L₀), fun h ↦ ?_⟩
  exact Sum.inl_ne_inr
    (@h.1 1 ![ULift.up 0] (ULift.up 1) (Sum.inl ⟨PLift.up rfl⟩) (Sum.inr ⟨PLift.up rfl⟩) rfl)

end LHom

/-- Invertible morphism (isomorphism) between multi-sorted languages over `S`. -/
@[ext] structure LEquiv (L : MSLanguage.{u, v, w} S) (L' : MSLanguage.{u', v', w} S) :
    Type (max u v u' v' w) where
  /-- Forward language morphism. -/
  toLHom : LHom L L'
  /-- Inverse language morphism. -/
  invLHom : LHom L' L
  /-- Left inverse law `invLHom ∘ toLHom = id`. -/
  left_inv : invLHom.comp toLHom = LHom.id L
  /-- Right inverse law `toLHom ∘ invLHom = id`. -/
  right_inv : toLHom.comp invLHom = LHom.id L'

@[inherit_doc FirstOrder.MSLanguage.LEquiv]
scoped[FirstOrder.MSLanguage] infixl:10 (name := msLEquivNotation) " ≃ᴸ " =>
  FirstOrder.MSLanguage.LEquiv

namespace LEquiv

variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
  {L'' : MSLanguage.{u'', v'', w} S}

variable (L) in
/-- Identity equivalence on `L`. -/
@[simps] protected def refl : LEquiv L L := ⟨LHom.id L, LHom.id L, rfl, rfl⟩

/- Global `Inhabited` instance on `LEquiv L L`. -/
/-- `LEquiv L L` is inhabited by `LEquiv.refl L`. -/
instance instInhabited : Inhabited (LEquiv L L) := ⟨LEquiv.refl L⟩

/-- Inverse of a language equivalence. -/
@[simps] def symm (e : LEquiv L L') : LEquiv L' L := ⟨e.invLHom, e.toLHom, e.right_inv, e.left_inv⟩

/-- Inverting a language equivalence twice recovers it. -/
@[simp] theorem symm_symm (e : LEquiv L L') : e.symm.symm = e := rfl

/-- Inversion of multi-sorted language equivalences is bijective. -/
theorem symm_bijective : Function.Bijective (symm : LEquiv L L' → LEquiv L' L) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- The inverse of the identity language equivalence is itself. -/
@[simp] theorem symm_refl : (LEquiv.refl L).symm = LEquiv.refl L := rfl

/-- Composition of language equivalences. -/
@[simps] def trans (e₁ : LEquiv L L') (e₂ : LEquiv L' L'') : LEquiv L L'' where
  toLHom := e₂.toLHom.comp e₁.toLHom
  invLHom := e₁.invLHom.comp e₂.invLHom
  left_inv := by
    rw [LHom.comp_assoc, ← LHom.comp_assoc e₂.invLHom, e₂.left_inv, LHom.id_comp, e₁.left_inv]
  right_inv := by
    rw [LHom.comp_assoc, ← LHom.comp_assoc e₁.toLHom, e₁.right_inv, LHom.id_comp, e₂.right_inv]

/-- Left identity law for composition of language equivalences. -/
@[simp] theorem refl_trans (e : LEquiv L L') : (LEquiv.refl L).trans e = e := rfl

/-- Right identity law for composition of language equivalences. -/
@[simp] theorem trans_refl (e : LEquiv L L') : e.trans (LEquiv.refl L') = e := rfl

/-- Composition of multi-sorted language equivalences is associative. -/
theorem trans_assoc {L₃ : MSLanguage S} (e₁ : LEquiv L L') (e₂ : LEquiv L' L'')
    (e₃ : LEquiv L'' L₃) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Composing a language equivalence with its inverse yields the identity equivalence. -/
@[simp] theorem self_trans_symm (e : LEquiv L L') : e.trans e.symm = LEquiv.refl L :=
  LEquiv.ext e.left_inv e.left_inv

/-- Composing the inverse of a language equivalence with itself yields the identity equivalence. -/
@[simp] theorem symm_trans_self (e : LEquiv L L') : e.symm.trans e = LEquiv.refl L' :=
  LEquiv.ext e.right_inv e.right_inv

/-- Inversion distributes contravariantly over composition of language equivalences. -/
@[simp] theorem symm_trans (e₁ : LEquiv L L') (e₂ : LEquiv L' L'') :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

end LEquiv

/-- Sublanguage of `L` over fixed sort type `S`, selecting subsets of symbols in each signature. -/
@[ext] structure Sublanguage (L : MSLanguage.{u, v, w} S) : Type (max u v w) where
  /-- Subset of function symbols of signature `(n, σ, s)` in the sublanguage. -/
  functions : ∀ (n : ℕ) (σ : Fin n → S) (s : S), Set (L.Functions n σ s)
  /-- Subset of relation symbols of signature `(n, σ)` in the sublanguage. -/
  relations : ∀ (n : ℕ) (σ : Fin n → S), Set (L.Relations n σ)

namespace Sublanguage

variable {L : MSLanguage.{u, v, w} S}

/-- Equivalence between `L.Sublanguage` and the product of signature-wise symbol-set lattices. -/
@[simps] def equivProd (L : MSLanguage.{u, v, w} S) : L.Sublanguage ≃
      (∀ (n : ℕ) (σ : Fin n → S) (s : S), Set (L.Functions n σ s)) ×
        (∀ (n : ℕ) (σ : Fin n → S), Set (L.Relations n σ)) :=
  ⟨fun L' ↦ (L'.functions, L'.relations), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/- Global `CompleteBooleanAlgebra` instance on the newly defined type `Sublanguage L`. -/
/-- `L.Sublanguage` forms a complete Boolean algebra under signature-wise set operations. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra L.Sublanguage :=
  (equivProd L).completeBooleanAlgebra

/-- Order characterization on `L.Sublanguage` as signature-wise inclusion of symbol sets. -/
@[simp, grind =] lemma le_iff {L₁ L₂ : L.Sublanguage} :
    L₁ ≤ L₂ ↔ (∀ n σ s, L₁.functions n σ s ⊆ L₂.functions n σ s) ∧
      (∀ n σ, L₁.relations n σ ⊆ L₂.relations n σ) := Iff.rfl

/-- An indexed supremum of sublanguages is bounded by the signature-wise union sublanguage. -/
lemma iSup_le_union {ι : Sort*} (Lᵢ : ι → L.Sublanguage) :
    ⨆ i, Lᵢ i ≤ ⟨fun m τ t ↦ ⋃ j, (Lᵢ j).functions m τ t,
      fun m τ ↦ ⋃ j, (Lᵢ j).relations m τ⟩ :=
  iSup_le fun i ↦ le_iff.mpr
    ⟨fun m τ t ↦ Set.subset_iUnion (fun j ↦ (Lᵢ j).functions m τ t) i,
      fun m τ ↦ Set.subset_iUnion (fun j ↦ (Lᵢ j).relations m τ) i⟩

/-- Function symbols of a supremum of sublanguages are the union of their function symbols. -/
@[simp, grind =] lemma iSup_functions {ι : Sort*} (Lᵢ : ι → L.Sublanguage)
    (n : ℕ) (σ : Fin n → S) (s : S) :
    (⨆ i, Lᵢ i).functions n σ s = ⋃ i, (Lᵢ i).functions n σ s :=
  Set.Subset.antisymm ((le_iff.mp (iSup_le_union Lᵢ)).1 n σ s)
    (Set.iUnion_subset fun i ↦ (le_iff.mp (le_iSup Lᵢ i)).1 n σ s)

/-- Relation symbols of a supremum of sublanguages are the union of their relation symbols. -/
@[simp, grind =] lemma iSup_relations {ι : Sort*} (Lᵢ : ι → L.Sublanguage)
    (n : ℕ) (σ : Fin n → S) :
    (⨆ i, Lᵢ i).relations n σ = ⋃ i, (Lᵢ i).relations n σ :=
  Set.Subset.antisymm ((le_iff.mp (iSup_le_union Lᵢ)).2 n σ)
    (Set.iUnion_subset fun i ↦ (le_iff.mp (le_iSup Lᵢ i)).2 n σ)

/-- Reifies `L' : L.Sublanguage` as a standalone `MSLanguage S` with subtype symbol sets. -/
def toLanguage (L' : L.Sublanguage) : MSLanguage.{u, v, w} S :=
  ⟨fun n σ s ↦ ↥(L'.functions n σ s), fun n σ ↦ ↥(L'.relations n σ)⟩

/-- Inclusion language morphism `L₁.toLanguage →ᴸ L₂.toLanguage` for `h : L₁ ≤ L₂`. -/
@[simps] def inclusion {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂) : LHom L₁.toLanguage L₂.toLanguage :=
  ⟨Set.inclusion ((le_iff.mp h).1 _ _ _), Set.inclusion ((le_iff.mp h).2 _ _)⟩

/-- Every sublanguage inclusion morphism `inclusion h` is injective on all symbol signatures. -/
theorem isInjective_inclusion {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂) : (inclusion h).IsInjective :=
  ⟨fun {n σ s} ↦ Set.inclusion_injective ((le_iff.mp h).1 n σ s),
    fun {n σ} ↦ Set.inclusion_injective ((le_iff.mp h).2 n σ)⟩

/-- Reflexivity of sublanguage inclusion morphisms. -/
@[simp, grind =] theorem inclusion_refl (L₁ : L.Sublanguage) :
    inclusion (le_refl L₁) = LHom.id L₁.toLanguage := rfl

/-- Transitivity (functoriality) of sublanguage inclusion morphisms. -/
@[simp, grind =] theorem inclusion_trans {L₁ L₂ L₃ : L.Sublanguage} (h₁₂ : L₁ ≤ L₂)
    (h₂₃ : L₂ ≤ L₃) : (inclusion h₂₃).comp (inclusion h₁₂) = inclusion (h₁₂.trans h₂₃) := rfl

end Sublanguage

end MSLanguage

end FirstOrder

end LanguagesAndSublanguages

section StructuresAndMorphisms

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v u' v' w w₁ w₂ w₃

namespace FirstOrder

namespace MSLanguage

variable {S : Type w}

/-- Multi-sorted `L`-structure on `M : S → Type w₁` (allowing empty sorts and empty structures). -/
@[ext]
class MSStructure (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) : Type (max u v w w₁) where
  /-- Interpretation of function symbols on sort-indexed tuples. -/
  funMap : ∀ {n : ℕ} {σ : Fin n → S} {s : S},
    L.Functions n σ s → (∀ i, M (σ i)) → M s := by exact fun {_ _ _} ↦ isEmptyElim
  /-- Interpretation of relation symbols as sets of sort-indexed argument tuples. -/
  relMap : ∀ {n : ℕ} {σ : Fin n → S},
    L.Relations n σ → Set (∀ i, M (σ i)) := by exact fun {_ _} ↦ isEmptyElim

/-- Interpretation of a constant symbol `c : L.Constants s` in `M`. -/
def constantMap {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} [L.MSStructure M]
    {s : S} (c : L.Constants s) : M s := MSStructure.funMap c (fun i ↦ i.elim0)

/-- Empty structure on a relational language `L`, assigning `PEmpty` to every sort. -/
@[instance_reducible] def emptyStructure {L : MSLanguage.{u, v, w} S} (hL : L.IsRelational) :
    L.MSStructure (fun _ ↦ PEmpty.{w₁ + 1}) := ⟨fun {n σ s} f ↦ (hL n σ s).elim f, fun _ ↦ ∅⟩

namespace LHom

variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}

/-- Pullback (reduct) of an `L'`-structure on `M` along `ϕ : L →ᴸ L'`. -/
@[instance_reducible]
def reduct (ϕ : L →ᴸ L') (M : S → Type w₁) [S' : L'.MSStructure M] : L.MSStructure M :=
  ⟨fun f x ↦ S'.funMap (ϕ.onFunction f) x, fun r ↦ S'.relMap (ϕ.onRelation r)⟩

/-- Predicate class asserting that an `L'`-structure on `M` expands an `L`-structure along `ϕ`. -/
class IsExpansionOn (ϕ : L →ᴸ L') (M : S → Type w₁)
    [MSStructure L M] [MSStructure L' M] : Prop where
  /-- Compatibility of function interpretations along `ϕ`. -/
  map_onFunction : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (x : ∀ i, M (σ i)),
    MSStructure.funMap (ϕ.onFunction f) x = MSStructure.funMap f x := by intros; rfl
  /-- Compatibility of relation interpretations along `ϕ`. -/
  map_onRelation : ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ),
    MSStructure.relMap (M := M) (ϕ.onRelation r) = MSStructure.relMap (M := M) r := by intros; rfl

/-- Every structure `M` is an expansion of its `ϕ`-reduct along `ϕ`. -/
theorem isExpansionOn_reduct (ϕ : L →ᴸ L') (M : S → Type w₁) [L'.MSStructure M] :
    @IsExpansionOn _ L L' ϕ M (ϕ.reduct M) _ :=
  @IsExpansionOn.mk _ L L' ϕ M (ϕ.reduct M) _ (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Negative witness: over the nontrivial sort type `ULift Bool` and carrier `ULift Bool`, two
distinct interpretations of a unary relation symbol fail `LHom.IsExpansionOn` along `LHom.id`. -/
theorem exists_not_isExpansionOn :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s))
      (str₁ str₂ : L.MSStructure M),
      ¬ @IsExpansionOn _ L L (LHom.id L) M str₁ str₂ := by
  let S₀ : Type w := ULift.{w} Bool
  let L₀ : MSLanguage.{u, v, w} S₀ :=
    ⟨fun _ _ _ ↦ PEmpty, fun n _ ↦ ULift.{v} (PLift (n = 1))⟩
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let str₁ : L₀.MSStructure M₀ := ⟨fun f ↦ f.elim, fun _ ↦ ∅⟩
  let str₂ : L₀.MSStructure M₀ := ⟨fun f ↦ f.elim, fun _ ↦ Set.univ⟩
  refine ⟨S₀, ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩,
    L₀, M₀, fun _ ↦ ⟨⟨ULift.up false, ULift.up true,
      fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩,
    str₁, str₂, fun h ↦ ?_⟩
  have hrel := @IsExpansionOn.map_onRelation _ L₀ L₀ (LHom.id L₀) M₀ str₁ str₂ h
    1 ![ULift.up false] (ULift.up (PLift.up rfl))
  have hmem : (fun _ : Fin 1 ↦ ULift.up.{w₁} false) ∈
      @MSStructure.relMap _ L₀ M₀ str₁ 1 ![ULift.up false] (ULift.up (PLift.up rfl)) :=
    hrel ▸ Set.mem_univ _
  exact hmem

end LHom

/- Global instance on the composite language `L.sum L'`. -/
/-- Canonical `(L.sum L')`-structure on `M` induced by `L`- and `L'`-structures on `M`. -/
instance instMSStructureSum {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
    {M : S → Type w₁} [MSStructure L M] [MSStructure L' M] : (L.sum L').MSStructure M where
  funMap | Sum.inl f, x => MSStructure.funMap f x | Sum.inr f, x => MSStructure.funMap f x
  relMap | Sum.inl r => MSStructure.relMap r | Sum.inr r => MSStructure.relMap r

/-- `L.sum L'` is canonically an expansion of `L` via `LHom.sumInl`. -/
instance instIsExpansionOnSumInl {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
    {M : S → Type w₁} [MSStructure L M] [MSStructure L' M] :
    (LHom.sumInl : L →ᴸ L.sum L').IsExpansionOn M where

/-- `L.sum L'` is canonically an expansion of `L'` via `LHom.sumInr`. -/
instance instIsExpansionOnSumInr {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
    {M : S → Type w₁} [MSStructure L M] [MSStructure L' M] :
    (LHom.sumInr : L' →ᴸ L.sum L').IsExpansionOn M where

namespace Sublanguage

variable {L : MSLanguage.{u, v, w} S}

/-- Reduct of an `L₂.toLanguage`-structure to `L₁.toLanguage` along `h : L₁ ≤ L₂`. -/
@[instance_reducible] def reduct {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂) {M : S → Type w₁}
    (str : L₂.toLanguage.MSStructure M) : L₁.toLanguage.MSStructure M :=
  @LHom.reduct _ _ _ (inclusion h) M str

/-- Transitivity of sublanguage reducts along `L₁ ≤ L₂ ≤ L₃`. -/
lemma reduct_trans {L₁ L₂ L₃ : L.Sublanguage} (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃)
    {M : S → Type w₁} (str : L₃.toLanguage.MSStructure M) :
    reduct h₁₂ (reduct h₂₃ str) = reduct (h₁₂.trans h₂₃) str := rfl

/-- Membership of a function symbol in a supremum of sublanguages. -/
lemma mem_iSup_functions_iff {ι : Type*} (Lᵢ : ι → L.Sublanguage)
    {n : ℕ} {σ : Fin n → S} {s : S} {f : L.Functions n σ s} :
    f ∈ (⨆ i, Lᵢ i).functions n σ s ↔ ∃ i, f ∈ (Lᵢ i).functions n σ s := by
  rw [iSup_functions, Set.mem_iUnion]

/-- Membership of a relation symbol in a supremum of sublanguages. -/
lemma mem_iSup_relations_iff {ι : Type*} (Lᵢ : ι → L.Sublanguage)
    {n : ℕ} {σ : Fin n → S} {r : L.Relations n σ} :
    r ∈ (⨆ i, Lᵢ i).relations n σ ↔ ∃ i, r ∈ (Lᵢ i).relations n σ := by
  rw [iSup_relations, Set.mem_iUnion]

/-- Amalgamates a compatible indexed family of `(Lᵢ i).toLanguage`-structures on `M` into a
`(⨆ i, Lᵢ i).toLanguage`-structure on `M`. -/
@[instance_reducible]
noncomputable def amalgamate {ι : Type*} (Lᵢ : ι → L.Sublanguage) {M : S → Type w₁}
    (str : ∀ i, (Lᵢ i).toLanguage.MSStructure M) :
    (⨆ i, Lᵢ i).toLanguage.MSStructure M where
  funMap f x :=
    let hex := (mem_iSup_functions_iff Lᵢ).mp f.property
    (str hex.choose).funMap ⟨f.val, hex.choose_spec⟩ x
  relMap {n σ} r :=
    { x | ∃ (i : ι) (hi : r.val ∈ (Lᵢ i).relations n σ), x ∈ (str i).relMap ⟨r.val, hi⟩ }

/-- Every compatible family of `(Lᵢ i).toLanguage`-structures agreeing on pairwise intersections
`Lᵢ i ⊓ Lᵢ j` is recovered as the `i`-th reduct of `amalgamate Lᵢ str`. -/
theorem reduct_amalgamate {ι : Type*} (Lᵢ : ι → L.Sublanguage) {M : S → Type w₁}
    (str : ∀ i, (Lᵢ i).toLanguage.MSStructure M)
    (hcompat : ∀ i j,
      reduct (inf_le_left : Lᵢ i ⊓ Lᵢ j ≤ Lᵢ i) (str i) =
        reduct (inf_le_right : Lᵢ i ⊓ Lᵢ j ≤ Lᵢ j) (str j))
    (i : ι) : reduct (le_iSup Lᵢ i) (amalgamate Lᵢ str) = str i := by
  refine MSStructure.ext ?_ ?_
  · funext n σ s f x
    set hex := (mem_iSup_functions_iff Lᵢ).mp ((le_iff.mp (le_iSup Lᵢ i)).1 n σ s f.property)
    have hmem : f.val ∈ (Lᵢ hex.choose ⊓ Lᵢ i).functions n σ s := ⟨hex.choose_spec, f.property⟩
    exact congrArg
      (fun (st : (Lᵢ hex.choose ⊓ Lᵢ i).toLanguage.MSStructure M) ↦ st.funMap ⟨f.val, hmem⟩ x)
      (hcompat hex.choose i)
  · funext n σ r; ext x
    refine ⟨fun ⟨k, hk, hx⟩ ↦ ?_, fun hx ↦ ⟨i, r.property, hx⟩⟩
    have hmem : r.val ∈ (Lᵢ k ⊓ Lᵢ i).relations n σ := ⟨hk, r.property⟩
    exact Eq.mp (congrArg
      (fun (st : (Lᵢ k ⊓ Lᵢ i).toLanguage.MSStructure M) ↦ x ∈ st.relMap ⟨r.val, hmem⟩)
      (hcompat k i)) hx

/-- Uniqueness of structure amalgamation on `⨆ i, Lᵢ i`. -/
theorem amalgamate_unique {ι : Type*} (Lᵢ : ι → L.Sublanguage) {M : S → Type w₁}
    (str : ∀ i, (Lᵢ i).toLanguage.MSStructure M)
    {st : (⨆ i, Lᵢ i).toLanguage.MSStructure M}
    (hst : ∀ i, reduct (le_iSup Lᵢ i) st = str i) : st = amalgamate Lᵢ str := by
  have hcompat : ∀ i j,
      reduct (inf_le_left : Lᵢ i ⊓ Lᵢ j ≤ Lᵢ i) (str i) =
        reduct (inf_le_right : Lᵢ i ⊓ Lᵢ j ≤ Lᵢ j) (str j) := by
    intro i j; rw [← hst i, ← hst j, reduct_trans, reduct_trans]
  refine MSStructure.ext ?_ ?_
  · funext n σ s f x
    obtain ⟨i, hi⟩ := (mem_iSup_functions_iff Lᵢ).mp f.property
    have h₁ := congrArg (fun (s₀ : (Lᵢ i).toLanguage.MSStructure M) ↦ s₀.funMap ⟨f.val, hi⟩ x)
      (hst i)
    have h₂ := congrArg (fun (s₀ : (Lᵢ i).toLanguage.MSStructure M) ↦ s₀.funMap ⟨f.val, hi⟩ x)
      (reduct_amalgamate Lᵢ str hcompat i)
    exact h₁.trans h₂.symm
  · funext n σ r; ext x
    obtain ⟨i, hi⟩ := (mem_iSup_relations_iff Lᵢ).mp r.property
    have h₁ := congrArg (fun (s₀ : (Lᵢ i).toLanguage.MSStructure M) ↦ x ∈ s₀.relMap ⟨r.val, hi⟩)
      (hst i)
    have h₂ := congrArg (fun (s₀ : (Lᵢ i).toLanguage.MSStructure M) ↦ x ∈ s₀.relMap ⟨r.val, hi⟩)
      (reduct_amalgamate Lᵢ str hcompat i)
    exact Iff.of_eq (h₁.trans h₂.symm)

end Sublanguage

/-- Homomorphism `M →[L] N` between multi-sorted `L`-structures. -/
@[ext] structure Hom (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure M] [L.MSStructure N] : Type (max u v w w₁ w₂) where
  /-- Underlying carrier function on each sort `s : S`. -/
  toFun : ∀ s, M s → N s
  /-- Commutation with all function symbol interpretations. -/
  map_fun' : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (x : ∀ i, M (σ i)),
    toFun s (MSStructure.funMap f x) =
      MSStructure.funMap f (fun i ↦ toFun (σ i) (x i)) := by intros; trivial
  /-- Forward preservation of all relation symbol interpretations. -/
  map_rel' : ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ i, M (σ i)),
    x ∈ MSStructure.relMap r →
      (fun i ↦ toFun (σ i) (x i)) ∈ MSStructure.relMap r := by intros; trivial

@[inherit_doc FirstOrder.MSLanguage.Hom]
scoped[FirstOrder.MSLanguage] notation:25 (name := msHomNotation) A " →[" L "] " B =>
  FirstOrder.MSLanguage.Hom L A B

/-- Strong embedding `M ↪[L] N` between multi-sorted `L`-structures. -/
@[ext] structure Embedding (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure M] [L.MSStructure N] : Type (max u v w w₁ w₂) where
  /-- Underlying embedding on each sort `s : S`. -/
  toEmbedding : ∀ s, M s ↪ N s
  /-- Commutation with all function symbol interpretations. -/
  map_fun' : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (x : ∀ i, M (σ i)),
    toEmbedding s (MSStructure.funMap f x) =
      MSStructure.funMap f (fun i ↦ toEmbedding (σ i) (x i)) := by intros; trivial
  /-- Strong preservation and reflection of all relation symbol interpretations. -/
  map_rel' : ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ i, M (σ i)),
    (fun i ↦ toEmbedding (σ i) (x i)) ∈ MSStructure.relMap r ↔
      x ∈ MSStructure.relMap r := by intros; trivial

@[inherit_doc FirstOrder.MSLanguage.Embedding]
scoped[FirstOrder.MSLanguage] notation:25 (name := msEmbeddingNotation) A " ↪[" L "] " B =>
  FirstOrder.MSLanguage.Embedding L A B

/-- Isomorphism `M ≃[L] N` between multi-sorted `L`-structures. -/
@[ext] structure Equiv (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure M] [L.MSStructure N] : Type (max u v w w₁ w₂) where
  /-- Underlying equivalence on each sort `s : S`. -/
  toEquiv : ∀ s, M s ≃ N s
  /-- Commutation with all function symbol interpretations. -/
  map_fun' : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (x : ∀ i, M (σ i)),
    toEquiv s (MSStructure.funMap f x) =
      MSStructure.funMap f (fun i ↦ toEquiv (σ i) (x i)) := by intros; trivial
  /-- Preservation and reflection of all relation symbol interpretations. -/
  map_rel' : ∀ {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) (x : ∀ i, M (σ i)),
    (fun i ↦ toEquiv (σ i) (x i)) ∈ MSStructure.relMap r ↔
      x ∈ MSStructure.relMap r := by intros; trivial

@[inherit_doc FirstOrder.MSLanguage.Equiv]
scoped[FirstOrder.MSLanguage] notation:25 (name := msEquivNotation) A " ≃[" L "] " B =>
  FirstOrder.MSLanguage.Equiv L A B

namespace Hom

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
  [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]

/- Global `CoeFun` instance on `Hom L M N`. -/
/-- Coercion of an `L`-homomorphism to `∀ s, M s → N s`. -/
instance instCoeFun : CoeFun (M →[L] N) (fun _ ↦ ∀ s, M s → N s) := ⟨Hom.toFun⟩

/-- An `L`-homomorphism commutes with function symbol interpretations. -/
@[simp] lemma map_fun (φ : M →[L] N) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (x : ∀ i, M (σ i)) :
    φ s (MSStructure.funMap f x) = MSStructure.funMap f (fun i ↦ φ (σ i) (x i)) := φ.map_fun' f x

/-- An `L`-homomorphism preserves relation symbol interpretations forward. -/
lemma map_rel (φ : M →[L] N) {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (x : ∀ i, M (σ i)) (hx : x ∈ MSStructure.relMap r) :
    (fun i ↦ φ (σ i) (x i)) ∈ MSStructure.relMap r := φ.map_rel' r x hx

variable (L M) in
/-- Identity `L`-homomorphism on `M`. -/
protected def id : M →[L] M := ⟨fun _ ↦ _root_.id, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩

/-- Evaluation of `Hom.id L M` on `x : M s`. -/
@[simp] lemma id_apply (s : S) (x : M s) : Hom.id L M s x = x := rfl

/-- Composition of `L`-homomorphisms. -/
def comp (g : N →[L] P) (f : M →[L] N) : M →[L] P :=
  ⟨fun s x ↦ g s (f s x), fun sym x ↦ by rw [f.map_fun, g.map_fun],
    fun r x hx ↦ g.map_rel r _ (f.map_rel r x hx)⟩

/-- Evaluation of `g.comp f` on `x : M s`. -/
@[simp] lemma comp_apply (g : N →[L] P) (f : M →[L] N) (s : S) (x : M s) :
    g.comp f s x = g s (f s x) := rfl

end Hom

namespace Embedding

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
  [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]

/- Global `CoeFun` instance on `Embedding L M N`. -/
/-- Coercion of an `L`-embedding to `∀ s, M s → N s`. -/
instance instCoeFun : CoeFun (M ↪[L] N) (fun _ ↦ ∀ s, M s → N s) :=
  ⟨fun f s x ↦ f.toEmbedding s x⟩

/-- An `L`-embedding is injective on every sort `s : S`. -/
lemma injective (f : M ↪[L] N) (s : S) : Function.Injective (f s) := (f.toEmbedding s).injective

/-- An `L`-embedding commutes with function symbol interpretations. -/
@[simp] lemma map_fun (φ : M ↪[L] N) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (x : ∀ i, M (σ i)) :
    φ s (MSStructure.funMap f x) = MSStructure.funMap f (fun i ↦ φ (σ i) (x i)) := φ.map_fun' f x

/-- An `L`-embedding preserves and reflects relation symbol interpretations. -/
@[simp] lemma map_rel (φ : M ↪[L] N) {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (x : ∀ i, M (σ i)) :
    (fun i ↦ φ (σ i) (x i)) ∈ MSStructure.relMap r ↔ x ∈ MSStructure.relMap r := φ.map_rel' r x

/-- Underlying `L`-homomorphism of an `L`-embedding. -/
def toHom (f : M ↪[L] N) : M →[L] N :=
  ⟨f, fun sym x ↦ f.map_fun sym x, fun r x hx ↦ (f.map_rel r x).mpr hx⟩

/-- Evaluation of `f.toHom` on `x : M s`. -/
@[simp] lemma toHom_apply (f : M ↪[L] N) (s : S) (x : M s) : f.toHom s x = f s x := rfl

variable (L M) in
/-- Identity `L`-embedding on `M`. -/
protected def refl : M ↪[L] M :=
  ⟨fun _ ↦ Function.Embedding.refl _, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/-- Evaluation of `Embedding.refl L M` on `x : M s`. -/
@[simp] lemma refl_apply (s : S) (x : M s) : Embedding.refl L M s x = x := rfl

/-- Composition of `L`-embeddings. -/
def comp (g : N ↪[L] P) (f : M ↪[L] N) : M ↪[L] P where
  toEmbedding s := (f.toEmbedding s).trans (g.toEmbedding s)
  map_fun' sym x := (congrArg (g _) (f.map_fun sym x)).trans (g.map_fun sym _)
  map_rel' r x := (g.map_rel r (fun i ↦ f _ (x i))).trans (f.map_rel r x)

/-- Evaluation of `g.comp f` on `x : M s`. -/
@[simp] lemma comp_apply (g : N ↪[L] P) (f : M ↪[L] N) (s : S) (x : M s) :
    g.comp f s x = g s (f s x) := rfl

end Embedding

namespace Equiv

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
  [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]

/- Global `CoeFun` instance on `Equiv L M N`. -/
/-- Coercion of an `L`-isomorphism to `∀ s, M s → N s`. -/
instance instCoeFun : CoeFun (M ≃[L] N) (fun _ ↦ ∀ s, M s → N s) := ⟨fun f s x ↦ f.toEquiv s x⟩

/-- An `L`-isomorphism commutes with function symbol interpretations. -/
@[simp] lemma map_fun (φ : M ≃[L] N) {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (x : ∀ i, M (σ i)) :
    φ s (MSStructure.funMap f x) = MSStructure.funMap f (fun i ↦ φ (σ i) (x i)) := φ.map_fun' f x

/-- An `L`-isomorphism preserves interpretations of constant symbols. -/
@[simp] theorem map_constants (φ : M ≃[L] N) {s : S} (c : L.Constants s) :
    φ s (constantMap c) = constantMap c :=
  (φ.map_fun c (fun i ↦ i.elim0)).trans
    (congrArg (MSStructure.funMap c) (funext fun i ↦ i.elim0))

/-- An `L`-isomorphism preserves and reflects relation symbol interpretations. -/
@[simp] lemma map_rel (φ : M ≃[L] N) {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (x : ∀ i, M (σ i)) :
    (fun i ↦ φ (σ i) (x i)) ∈ MSStructure.relMap r ↔ x ∈ MSStructure.relMap r := φ.map_rel' r x

/-- An `L`-isomorphism is bijective on every sort `s : S`. -/
theorem bijective (f : M ≃[L] N) (s : S) : Function.Bijective (f s) := (f.toEquiv s).bijective

/-- An `L`-isomorphism is injective on every sort `s : S`. -/
theorem injective (f : M ≃[L] N) (s : S) : Function.Injective (f s) := (f.toEquiv s).injective

/-- An `L`-isomorphism is surjective on every sort `s : S`. -/
theorem surjective (f : M ≃[L] N) (s : S) : Function.Surjective (f s) := (f.toEquiv s).surjective

/-- Underlying `L`-embedding of an `L`-isomorphism. -/
def toEmbedding (f : M ≃[L] N) : M ↪[L] N :=
  ⟨fun s ↦ (f.toEquiv s).toEmbedding, fun sym x ↦ f.map_fun sym x, fun r x ↦ f.map_rel r x⟩

/-- Evaluation of `f.toEmbedding` on `x : M s`. -/
@[simp] lemma toEmbedding_apply (f : M ≃[L] N) (s : S) (x : M s) :
    f.toEmbedding s x = f s x := rfl

/-- Underlying `L`-homomorphism of an `L`-isomorphism. -/
def toHom (f : M ≃[L] N) : M →[L] N := f.toEmbedding.toHom

/-- Evaluation of `f.toHom` on `x : M s`. -/
@[simp] lemma toHom_apply (f : M ≃[L] N) (s : S) (x : M s) : f.toHom s x = f s x := rfl

/-- Coercing `f.toEmbedding` to a homomorphism yields `f.toHom`. -/
@[simp] theorem toEmbedding_toHom (f : M ≃[L] N) : f.toEmbedding.toHom = f.toHom := rfl

/-- Coercion from `L`-isomorphisms to `L`-embeddings is injective. -/
theorem toEmbedding_injective : Function.Injective (toEmbedding : (M ≃[L] N) → M ↪[L] N) := by
  intro f g h; ext s x; exact congrArg (fun e : M ↪[L] N ↦ e s x) h

/-- Coercion from `L`-isomorphisms to `L`-homomorphisms is injective. -/
theorem toHom_injective : Function.Injective (toHom : (M ≃[L] N) → M →[L] N) := by
  intro f g h; ext s x; exact congrArg (fun e : M →[L] N ↦ e s x) h

variable (L M) in
/-- Identity `L`-isomorphism on `M`. -/
protected def refl : M ≃[L] M := ⟨fun _ ↦ _root_.Equiv.refl _, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/- Global `Inhabited` instance on `Equiv L M M`. -/
/-- `M ≃[L] M` is inhabited by `Equiv.refl L M`. -/
instance instInhabited : Inhabited (M ≃[L] M) := ⟨Equiv.refl L M⟩

/-- Evaluation of `Equiv.refl L M` on `x : M s`. -/
@[simp] lemma refl_apply (s : S) (x : M s) : Equiv.refl L M s x = x := rfl

/-- Underlying embedding of `Equiv.refl L M` is `Embedding.refl L M`. -/
@[simp] theorem refl_toEmbedding : (Equiv.refl L M).toEmbedding = Embedding.refl L M := rfl

/-- Underlying homomorphism of `Equiv.refl L M` is `Hom.id L M`. -/
@[simp] theorem refl_toHom : (Equiv.refl L M).toHom = Hom.id L M := rfl

/-- Inverse of an `L`-isomorphism. -/
def symm (f : M ≃[L] N) : N ≃[L] M where
  toEquiv s := (f.toEquiv s).symm
  map_fun' {n σ s} sym x :=
    (f.toEquiv s).injective <| ((f.toEquiv s).apply_symm_apply _).trans
      (((f.map_fun sym (fun i ↦ (f.toEquiv (σ i)).symm (x i))).trans
        (congrArg (MSStructure.funMap sym)
          (funext fun i ↦ (f.toEquiv (σ i)).apply_symm_apply (x i)))).symm)
  map_rel' {n σ} r x := by
    have hrel := f.map_rel r (fun i ↦ (f.toEquiv (σ i)).symm (x i))
    have hx : (fun i ↦ f (σ i) ((f.toEquiv (σ i)).symm (x i))) = x :=
      funext fun i ↦ (f.toEquiv (σ i)).apply_symm_apply (x i)
    rw [hx] at hrel; exact hrel.symm

/-- Left inverse cancellation for `L`-isomorphisms on sort `s`. -/
@[simp] lemma symm_apply_apply (f : M ≃[L] N) (s : S) (x : M s) : f.symm s (f s x) = x :=
  (f.toEquiv s).symm_apply_apply x

/-- Right inverse cancellation for `L`-isomorphisms on sort `s`. -/
@[simp] lemma apply_symm_apply (f : M ≃[L] N) (s : S) (y : N s) : f s (f.symm s y) = y :=
  (f.toEquiv s).apply_symm_apply y

/-- Inverting an `L`-isomorphism twice recovers it. -/
@[simp] theorem symm_symm (f : M ≃[L] N) : f.symm.symm = f := by ext s x; rfl

/-- Inversion of multi-sorted `L`-isomorphisms is bijective. -/
theorem symm_bijective : Function.Bijective (symm : (M ≃[L] N) → (N ≃[L] M)) :=
  Function.bijective_iff_has_inverse.mpr ⟨symm, symm_symm, symm_symm⟩

/-- The inverse of `Equiv.refl L M` is itself. -/
@[simp] theorem symm_refl : (Equiv.refl L M).symm = Equiv.refl L M := by ext s x; rfl

/-- Composition of `L`-isomorphisms. -/
def comp (g : N ≃[L] P) (f : M ≃[L] N) : M ≃[L] P where
  toEquiv s := (f.toEquiv s).trans (g.toEquiv s)
  map_fun' sym x := (congrArg (g _) (f.map_fun sym x)).trans (g.map_fun sym _)
  map_rel' r x := (g.map_rel r (fun i ↦ f _ (x i))).trans (f.map_rel r x)

/-- Evaluation of `g.comp f` on `x : M s`. -/
@[simp] lemma comp_apply (g : N ≃[L] P) (f : M ≃[L] N) (s : S) (x : M s) :
    g.comp f s x = g s (f s x) := rfl

/-- Right identity law for composition of `L`-isomorphisms. -/
@[simp] theorem comp_refl (f : M ≃[L] N) : f.comp (Equiv.refl L M) = f := by ext s x; rfl

/-- Left identity law for composition of `L`-isomorphisms. -/
@[simp] theorem refl_comp (f : M ≃[L] N) : (Equiv.refl L N).comp f = f := by ext s x; rfl

/-- Composition of multi-sorted `L`-isomorphisms is associative. -/
theorem comp_assoc {Q : S → Type*} [L.MSStructure Q] (h : P ≃[L] Q) (g : N ≃[L] P)
    (f : M ≃[L] N) : (h.comp g).comp f = h.comp (g.comp f) := by ext s x; rfl

/-- Coercion to `L`-homomorphisms commutes with composition. -/
@[simp] theorem comp_toHom (g : N ≃[L] P) (f : M ≃[L] N) :
    (g.comp f).toHom = g.toHom.comp f.toHom := rfl

/-- Coercion to `L`-embeddings commutes with composition. -/
@[simp] theorem comp_toEmbedding (g : N ≃[L] P) (f : M ≃[L] N) :
    (g.comp f).toEmbedding = g.toEmbedding.comp f.toEmbedding := rfl

/-- Composing an `L`-isomorphism with its inverse on the right yields `Equiv.refl`. -/
@[simp] theorem self_comp_symm (f : M ≃[L] N) : f.comp f.symm = Equiv.refl L N := by
  ext s y; exact f.apply_symm_apply s y

/-- Composing an `L`-isomorphism with its inverse on the left yields `Equiv.refl`. -/
@[simp] theorem symm_comp_self (f : M ≃[L] N) : f.symm.comp f = Equiv.refl L M := by
  ext s x; exact f.symm_apply_apply s x

/-- Inversion distributes contravariantly over composition of `L`-isomorphisms. -/
@[simp] theorem comp_symm (g : N ≃[L] P) (f : M ≃[L] N) :
    (g.comp f).symm = f.symm.comp g.symm := by ext s x; rfl

end Equiv

/-- Transports an `L`-structure across a family of equivalences `e : ∀ s, M s ≃ N s`. -/
@[instance_reducible]
def Equiv.inducedStructure {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [MSStructure L M] (e : ∀ s, M s ≃ N s) : L.MSStructure N where
  funMap {_ σ s} f y := e s (MSStructure.funMap f (fun i ↦ (e (σ i)).symm (y i)))
  relMap {_ σ} r := { y | (fun i ↦ (e (σ i)).symm (y i)) ∈ MSStructure.relMap r }

/-- Canonical `L`-isomorphism `M ≃[L] N` when `N` carries `Equiv.inducedStructure e`. -/
def Equiv.ofEquiv {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [MSStructure L M] (e : ∀ s, M s ≃ N s) : @Equiv _ L M N _ (Equiv.inducedStructure e) :=
  let _ : L.MSStructure N := Equiv.inducedStructure e
  { toEquiv := e
    map_fun' := fun {_ σ s} f x ↦
      congrArg (e s) (congrArg (MSStructure.funMap f)
        (funext fun i ↦ ((e (σ i)).symm_apply_apply (x i)).symm))
    map_rel' := fun {_ σ} r x ↦ by
      have hx : (fun i ↦ (e (σ i)).symm (e (σ i) (x i))) = x :=
        funext fun i ↦ (e (σ i)).symm_apply_apply (x i)
      exact Iff.of_eq (congrArg (· ∈ MSStructure.relMap r) hx) }

/-- Substructure of a multi-sorted `L`-structure `M` (allowing empty sort carriers). -/
@[ext] structure Substructure (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :
    Type (max w w₁) where
  /-- Underlying subset of `M s` for each sort `s : S`. -/
  carrier : ∀ s, Set (M s)
  /-- Closure of `carrier` under every function symbol of `L`. -/
  fun_mem : ∀ {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (x : ∀ i, M (σ i)),
    (∀ i, x i ∈ carrier (σ i)) → MSStructure.funMap f x ∈ carrier s

namespace Substructure

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} [L.MSStructure M]

/- Global order/lattice instances on the newly defined type `L.Substructure M`. -/
/-- Substructures of `M` are ordered by sort-wise carrier inclusion. -/
instance instPartialOrder : PartialOrder (L.Substructure M) :=
  PartialOrder.lift Substructure.carrier (fun _ _ h ↦ Substructure.ext h)

/-- Order characterization on `L.Substructure M` as sort-wise carrier inclusion. -/
@[simp, grind =] lemma le_iff {A B : L.Substructure M} :
    A ≤ B ↔ ∀ s, A.carrier s ⊆ B.carrier s := Iff.rfl

variable (L) in
/-- Substructure of `M` generated by `X : ∀ s, Set (M s)`. -/
def closure (X : ∀ s, Set (M s)) : L.Substructure M where
  carrier s := ⋂ (A : L.Substructure M) (_ : X ≤ A.carrier), A.carrier s
  fun_mem f x hx := Set.mem_iInter₂.mpr fun A hA ↦
    A.fun_mem f x fun i ↦ Set.mem_iInter₂.mp (hx i) A hA

/-- Universal property of `Substructure.closure`: `closure L X ≤ A` iff `X ≤ A.carrier`. -/
@[grind =] lemma closure_le {X : ∀ s, Set (M s)} {A : L.Substructure M} :
    closure L X ≤ A ↔ X ≤ A.carrier :=
  ⟨fun h s _ hx ↦ h s (Set.mem_iInter₂.mpr fun _ hB ↦ hB s hx),
    fun h _ _ hx ↦ Set.mem_iInter₂.mp hx A h⟩

/-- Every sort-indexed family of subsets `X` is contained in the carrier of `closure L X`. -/
lemma le_closure (X : ∀ s, Set (M s)) : X ≤ (closure L X).carrier := closure_le.mp le_rfl

variable (L M) in
/-- Galois insertion between `Substructure.closure L` and `Substructure.carrier`. -/
def gi : GaloisInsertion (closure L : (∀ s, Set (M s)) → L.Substructure M)
    Substructure.carrier :=
  ⟨fun X _ ↦ closure L X, fun _ _ ↦ closure_le, fun A ↦ le_closure A.carrier, fun _ _ ↦ rfl⟩

/-- Substructures of `M` form a complete lattice. -/
instance instCompleteLattice : CompleteLattice (L.Substructure M) := (gi L M).liftCompleteLattice

/-- Binary infimum of substructures of `M` has sortwise carrier given by set intersection. -/
@[simp, grind =] theorem inf_carrier (A B : L.Substructure M) (s : S) :
    (A ⊓ B).carrier s = A.carrier s ∩ B.carrier s :=
  congrFun ((gi L M).gc.u_inf (b₁ := A) (b₂ := B)) s

/-- Infimum of a set of substructures of `M` has sortwise carrier given by set intersection. -/
@[simp, grind =] theorem sInf_carrier (𝒜 : Set (L.Substructure M)) (s : S) :
    (sInf 𝒜).carrier s = ⋂ A ∈ 𝒜, A.carrier s := by
  simp only [congrFun ((gi L M).gc.u_sInf (s := 𝒜)) s, iInf_apply, Set.iInf_eq_iInter]

/-- Indexed infimum of substructures of `M` has sortwise carrier given by set intersection. -/
@[simp, grind =] theorem iInf_carrier {ι : Sort*} (A : ι → L.Substructure M) (s : S) :
    (⨅ i, A i).carrier s = ⋂ i, (A i).carrier s := by
  simp only [congrFun ((gi L M).gc.u_iInf (f := A)) s, iInf_apply, Set.iInf_eq_iInter]

/-- `L.Substructure M` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (L.Substructure M) := ⟨⊤⟩

/-- Sort-indexed subtype carrier `fun s ↦ ↥(A.carrier s)` of a substructure `A`. -/
abbrev Carrier (A : L.Substructure M) : S → Type w₁ := fun s ↦ ↥(A.carrier s)

/- Global induced `MSStructure` instance on `fun s ↦ ↥(A.carrier s)`. -/
/-- Induced `L`-structure on the underlying subtype family of a substructure `A`. -/
instance instMSStructureCarrier (A : L.Substructure M) :
    L.MSStructure (fun s ↦ ↥(A.carrier s)) where
  funMap f x := ⟨MSStructure.funMap f (fun i ↦ (x i).val), A.fun_mem f _ (fun i ↦ (x i).property)⟩
  relMap r := { x | (fun i ↦ (x i).val) ∈ MSStructure.relMap r }

/-- Canonical inclusion `L`-embedding `A.Carrier ↪[L] M`. -/
def subtype (A : L.Substructure M) : A.Carrier ↪[L] M :=
  ⟨fun _ ↦ Function.Embedding.subtype _, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

/-- Evaluation of `A.subtype` on `x : A.Carrier s`. -/
@[simp] lemma subtype_apply (A : L.Substructure M) (s : S) (x : A.Carrier s) :
    A.subtype s x = x.val := rfl

/-- Direct image of a substructure along `f : M →[L] N`. -/
def map {N : S → Type w₂} [L.MSStructure N] (f : M →[L] N) (A : L.Substructure M) :
    L.Substructure N where
  carrier s := f s '' A.carrier s
  fun_mem sym y hy := by
    choose x hx hfx using hy
    refine ⟨MSStructure.funMap sym x, A.fun_mem sym x hx, ?_⟩
    rw [f.map_fun]; congr 1; exact funext hfx

end Substructure

end MSLanguage

end FirstOrder

end StructuresAndMorphisms

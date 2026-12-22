module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Substructures
public import TauCeti.ModelTheory.Sublanguage

import Mathlib.Data.Fintype.Option

/-!
# First-Order Reducts of Relation Algebras and the Finite Representation Property

This module develops the first-order model theory of Tarski relation algebra reducts, generalized
proper set representations over equivalence relations (`EquivRelAlgebra s`), square proper
representations (`FullRelAlgebra X`), the Finite Representation Property (FRP), finite first-order
axiomatizability, Cayley right-regular representations of composition-identity reducts, and Šemrl's
Finite Representation Property Conjecture, proved in Lean with standard Lean axioms.

Given the eight-symbol functional signature `PaperLib.RelationAlgebra.Op`
(`0, 1, -, +, ·, 1', ˘, ;`) and its first-order algebraic language
`PaperLib.FirstOrder.Language.relationAlgebra`, every subset
`τ : PaperLib.RelationAlgebra.Signature` defines a symbol sublanguage
`PaperLib.RelationAlgebra.reductLang τ` via `FirstOrder.Language.symbSublang`. Following
Tarski (1941) and Hirsch–Hodkinson (2002, Def. 3.1), a proper `τ`-representation of a
`(reductLang τ)`-structure `M` over a base type `X` and equivalence relation `s : Setoid X` is an
isomorphism onto a `(reductLang τ)`-substructure of `EquivRelAlgebra s`, equivalently an embedding
`M ↪[reductLang τ] EquivRelAlgebra s`.

## Main declarations

- `PaperLib.RelationAlgebra.Op`, `PaperLib.RelationAlgebra.Op.arity`,
  `PaperLib.FirstOrder.Language.relationAlgebra`: the eight operation symbols of relation algebras
  and their full first-order algebraic language.
- `PaperLib.RelationAlgebra.Signature`, `PaperLib.RelationAlgebra.reductSymbols`,
  `PaperLib.RelationAlgebra.reductLang`, `PaperLib.RelationAlgebra.reductIncl`,
  `PaperLib.RelationAlgebra.reductSubIncl`, `PaperLib.RelationAlgebra.instLanguageStructure`,
  `PaperLib.RelationAlgebra.instReductStructure`: reduct sublanguages, language inclusions, and
  canonical structures on relation algebras.
- `PaperLib.RelationAlgebra.map_bot_of_zero_mem` ..
  `PaperLib.RelationAlgebra.map_mul_of_comp_mem`, `PaperLib.RelationAlgebra.mkReductHom`,
  `PaperLib.RelationAlgebra.mkReductEmbedding`, `PaperLib.RelationAlgebra.mkReductEquiv`:
  algebraic bridges for `(reductLang τ)`-morphisms.
- `PaperLib.RelationAlgebra.instRelationAlgebraSubstructure`,
  `PaperLib.RelationAlgebra.substructureReductEmbedding`,
  `PaperLib.FullRelAlgebra.congrReductEquiv`, `PaperLib.EquivRelAlgebra.congrReductEquiv`,
  `PaperLib.EquivRelAlgebra.univReductEquiv`: induced relation algebras on substructures and
  base-bijection / square-inclusion isomorphisms.
- `PaperLib.RelationAlgebra.ProperRepresentation`, `PaperLib.RelationAlgebra.IsRepresentable`,
  `PaperLib.RelationAlgebra.IsFinitelyRepresentable`,
  `PaperLib.RelationAlgebra.SquareProperRepresentation`,
  `PaperLib.RelationAlgebra.IsSquareRepresentable`,
  `PaperLib.RelationAlgebra.exists_relationAlgebra_of_representable`,
  `PaperLib.RelationAlgebra.HasFiniteRepresentationProperty`,
  `PaperLib.RelationAlgebra.IsFinitelyAxiomatizableRepresentable`: generalized and square proper
  representations, representability hierarchy `PRA ⊆ RRA ⊆ RA`, FRP, and finite axiomatizability.
- `PaperLib.RelationAlgebra.cayleyRightRel`,
  `PaperLib.RelationAlgebra.hasFiniteRepresentationProperty_of_subset_id_comp`,
  `PaperLib.RelationAlgebra.not_isSquareRepresentable_top_id_bool_prod`,
  `PaperLib.RelationAlgebra.SemrlFRPConjecture`: Cayley's finite representation theorem for
  `τ ⊆ {.id, .comp}`, non-square-representability of `Bool × Bool` for `{.top, .id}`, and Šemrl's
  Finite Representation Property Conjecture.

## References

- Alfred Tarski, *On the calculus of relations*, Journal of Symbolic Logic 6(3) (1941), 73–89,
  doi:10.2307/2268577.
- Robin Hirsch and Ian Hodkinson, *Relation Algebras by Games*, Studies in Logic and the
  Foundations of Mathematics 147, Elsevier, 2002, ISBN:978-0-444-50932-1.
- Jaš Šemrl, *Finite Representation Property for Relation Algebra Reducts*, 2021,
  arXiv:2111.01213.
-/

public section

universe u v w

open scoped FirstOrder

namespace PaperLib

/-! ### Section 1: Operation Symbols and Canonical First-Order Languages -/

namespace RelationAlgebra

/-- The eight fundamental operation symbols `{0, 1, -, +, ·, 1', ˘, ;}` of the algebraic signature
of Tarski relation algebras. -/
inductive Op : Type
  | zero
  | top
  | compl
  | add
  | meet
  | id
  | conv
  | comp
  deriving DecidableEq, Repr

/-- Enumeration of all eight relation algebra operation symbols as a `Fintype`. -/
instance Op.instFintype : Fintype Op where
  elems := {.zero, .top, .compl, .add, .meet, .id, .conv, .comp}
  complete op := by
    cases op with
    | zero | top | compl | add | meet | id | conv | comp => decide

/-- The full relation algebra signature has `8` operation symbols. -/
@[simp]
theorem card_op : Fintype.card Op = 8 :=
  rfl

/-- Arity of a relation algebra operation symbol (`0`, `1`, or `2`). -/
@[simp, grind =]
abbrev Op.arity : Op → ℕ
  | .zero | .top | .id => 0
  | .compl | .conv => 1
  | .add | .meet | .comp => 2

/-- Every relation algebra operation symbol has arity at most `2`. -/
theorem Op.arity_le_two (op : Op) : op.arity ≤ 2 := by
  cases op with
  | zero | top | compl | add | meet | id | conv | comp => decide

end RelationAlgebra

/-- The full first-order algebraic language of Tarski relation algebras, with `n`-ary function
symbols `{op : RelationAlgebra.Op // op.arity = n}` and no relation symbols. -/
@[expose]
def FirstOrder.Language.relationAlgebra : _root_.FirstOrder.Language.{0, 0} where
  Functions n := {op : RelationAlgebra.Op // op.arity = n}
  Relations _ := Empty

/-- `PaperLib.FirstOrder.Language.relationAlgebra` is purely algebraic (it has no relation
symbols). -/
instance FirstOrder.Language.instIsAlgebraicRelationAlgebra :
    FirstOrder.Language.relationAlgebra.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Finite enumeration of `n`-ary function symbols of
`PaperLib.FirstOrder.Language.relationAlgebra`. -/
instance FirstOrder.Language.instFintypeFunctionsRelationAlgebra (n : ℕ) :
    Fintype (FirstOrder.Language.relationAlgebra.Functions n) :=
  Subtype.fintype (fun op : RelationAlgebra.Op ↦ op.arity = n)

namespace RelationAlgebra

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Package `op : Op` as a function symbol of `PaperLib.FirstOrder.Language.relationAlgebra`. -/
abbrev Op.toFunc (op : Op) :
    PaperLib.FirstOrder.Language.relationAlgebra.Functions op.arity := ⟨op, rfl⟩

/-- A reduct signature of relation algebras is a subset `τ ⊆ Op`. -/
abbrev Signature : Type := Set Op

/-- Arity-tagged function symbols of `PaperLib.FirstOrder.Language.relationAlgebra` belonging to
`τ`. -/
@[expose]
def reductSymbols (τ : Signature) :
    Set (Σ n, PaperLib.FirstOrder.Language.relationAlgebra.Functions n) :=
  {s | s.2.val ∈ τ}

@[simp, grind =]
theorem mem_reductSymbols {τ : Signature}
    {s : Σ n, PaperLib.FirstOrder.Language.relationAlgebra.Functions n} :
    s ∈ reductSymbols τ ↔ s.2.val ∈ τ := Iff.rfl

/-- First-order sublanguage of `PaperLib.FirstOrder.Language.relationAlgebra` retaining symbols
in `τ`. -/
abbrev reductLang (τ : Signature) : Language.{0, 0} :=
  Language.symbSublang (reductSymbols τ) ∅

instance instIsAlgebraicReductLang (τ : Signature) : (reductLang τ).IsAlgebraic :=
  fun _ ↦ ⟨fun r ↦ r.val.elim⟩

/-- Package `op ∈ τ` as a function symbol of `reductLang τ`. -/
abbrev Op.toReductFunc {τ : Signature} (op : Op) (h : op ∈ τ) :
    (reductLang τ).Functions op.arity := ⟨op.toFunc, h⟩

/-- Canonical language inclusion from `reductLang τ` into
`PaperLib.FirstOrder.Language.relationAlgebra`. -/
@[expose]
def reductIncl (τ : Signature) :
    reductLang τ →ᴸ PaperLib.FirstOrder.Language.relationAlgebra :=
  Language.symbSublangIncl (reductSymbols τ) ∅

@[simp]
theorem reductIncl_onFunction {τ : Signature} {n : ℕ} (f : (reductLang τ).Functions n) :
    (reductIncl τ).onFunction f = f.val := by simp [reductIncl]

theorem reductIncl_injective (τ : Signature) : (reductIncl τ).Injective :=
  Language.symbSublangIncl_injective (reductSymbols τ) ∅

/-- Canonical language inclusion `reductLang τ₁ →ᴸ reductLang τ₂` associated to a signature
inclusion `τ₁ ⊆ τ₂`. -/
@[expose]
def reductSubIncl {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) : reductLang τ₁ →ᴸ reductLang τ₂ where
  onFunction _ f := ⟨f.val, h f.property⟩
  onRelation _ r := ⟨r.val, r.property⟩

/-- Action of `reductSubIncl h` on function symbols. -/
@[simp]
theorem reductSubIncl_onFunction {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {n : ℕ}
    (f : (reductLang τ₁).Functions n) :
    (reductSubIncl h).onFunction f = ⟨f.val, h f.property⟩ :=
  rfl

/-- Compatibility of `reductSubIncl` with inclusions into
`PaperLib.FirstOrder.Language.relationAlgebra`. -/
@[simp]
theorem reductIncl_comp_reductSubIncl {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) :
    (reductIncl τ₂).comp (reductSubIncl h) = reductIncl τ₁ := by
  ext n x
  · simp
  · exact x.val.elim

/-- Any sublanguage inclusion `reductSubIncl h` is injective on symbols. -/
theorem reductSubIncl_injective {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) :
    (reductSubIncl h).Injective where
  onFunction hf := Subtype.ext (Subtype.mk.inj hf)
  onRelation {_} r := r.val.elim

/-- Canonical interpretation of `PaperLib.FirstOrder.Language.relationAlgebra` on any
`RelationAlgebra`. -/
instance instLanguageStructure {α : Type u} [RelationAlgebra α] :
    PaperLib.FirstOrder.Language.relationAlgebra.Structure α where
  funMap {n} f xs :=
    match n, f.val, f.property with
    | 0, .zero, _ => ⊥
    | 0, .top, _ => ⊤
    | 1, .compl, _ => (xs 0)ᶜ
    | 2, .add, _ => xs 0 ⊔ xs 1
    | 2, .meet, _ => xs 0 ⊓ xs 1
    | 0, .id, _ => 1
    | 1, .conv, _ => star (xs 0)
    | 2, .comp, _ => xs 0 * xs 1
  RelMap r _ := Empty.elim r

/-- Canonical `(reductLang τ)`-structure on any `RelationAlgebra`, obtained by restricting
`instLanguageStructure` along `reductIncl τ`. -/
instance instReductStructure (τ : Signature) {α : Type u} [RelationAlgebra α] :
    (reductLang τ).Structure α :=
  (reductIncl τ).reduct α

/-- On any `RelationAlgebra`, the `(reductLang τ₂)`-structure expands the `(reductLang τ₁)`
structure along `reductSubIncl h` whenever `τ₁ ⊆ τ₂`. -/
instance instIsExpansionOnReductSubIncl {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {α : Type u}
    [RelationAlgebra α] : (reductSubIncl h).IsExpansionOn α where
  map_onFunction f xs := by
    change Language.Structure.funMap ((reductIncl τ₂).onFunction ⟨f.val, h f.property⟩) xs =
      Language.Structure.funMap ((reductIncl τ₁).onFunction f) xs
    simp
  map_onRelation r _ := r.val.elim

section FunMapSimp

variable {α : Type u} [RelationAlgebra α] {τ : Signature}

@[simp] theorem funMap_toFunc_zero (h : Op.zero.arity = 0) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.zero, h⟩ xs = ⊥ := rfl

@[simp] theorem funMap_toFunc_top (h : Op.top.arity = 0) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.top, h⟩ xs = ⊤ := rfl

@[simp] theorem funMap_toFunc_compl (h : Op.compl.arity = 1) (xs : Fin 1 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.compl, h⟩ xs = (xs 0)ᶜ := rfl

@[simp] theorem funMap_toFunc_add (h : Op.add.arity = 2) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.add, h⟩ xs = xs 0 ⊔ xs 1 := rfl

@[simp] theorem funMap_toFunc_meet (h : Op.meet.arity = 2) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.meet, h⟩ xs = xs 0 ⊓ xs 1 := rfl

@[simp] theorem funMap_toFunc_id (h : Op.id.arity = 0) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.id, h⟩ xs = 1 := rfl

@[simp] theorem funMap_toFunc_conv (h : Op.conv.arity = 1) (xs : Fin 1 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.conv, h⟩ xs = star (xs 0) := rfl

@[simp] theorem funMap_toFunc_comp (h : Op.comp.arity = 2) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := PaperLib.FirstOrder.Language.relationAlgebra)
      ⟨Op.comp, h⟩ xs = xs 0 * xs 1 := rfl

@[simp] theorem funMap_reduct_zero (ha : Op.zero.arity = 0) (h : Op.zero ∈ τ) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.zero, ha⟩, h⟩ xs = ⊥ := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.zero, ha⟩, h⟩) xs = ⊥
  simp

@[simp] theorem funMap_reduct_top (ha : Op.top.arity = 0) (h : Op.top ∈ τ) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.top, ha⟩, h⟩ xs = ⊤ := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.top, ha⟩, h⟩) xs = ⊤
  simp

@[simp] theorem funMap_reduct_compl (ha : Op.compl.arity = 1) (h : Op.compl ∈ τ) (xs : Fin 1 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.compl, ha⟩, h⟩ xs = (xs 0)ᶜ := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.compl, ha⟩, h⟩) xs = (xs 0)ᶜ
  simp

@[simp] theorem funMap_reduct_add (ha : Op.add.arity = 2) (h : Op.add ∈ τ) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.add, ha⟩, h⟩ xs = xs 0 ⊔ xs 1 := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.add, ha⟩, h⟩) xs = xs 0 ⊔ xs 1
  simp

@[simp] theorem funMap_reduct_meet (ha : Op.meet.arity = 2) (h : Op.meet ∈ τ) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.meet, ha⟩, h⟩ xs = xs 0 ⊓ xs 1 := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.meet, ha⟩, h⟩) xs = xs 0 ⊓ xs 1
  simp

@[simp] theorem funMap_reduct_id (ha : Op.id.arity = 0) (h : Op.id ∈ τ) (xs : Fin 0 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.id, ha⟩, h⟩ xs = 1 := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.id, ha⟩, h⟩) xs = 1
  simp

@[simp] theorem funMap_reduct_conv (ha : Op.conv.arity = 1) (h : Op.conv ∈ τ) (xs : Fin 1 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.conv, ha⟩, h⟩ xs = star (xs 0) := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.conv, ha⟩, h⟩) xs = star (xs 0)
  simp

@[simp] theorem funMap_reduct_comp (ha : Op.comp.arity = 2) (h : Op.comp ∈ τ) (xs : Fin 2 → α) :
    Language.Structure.funMap (L := reductLang τ) ⟨⟨Op.comp, ha⟩, h⟩ xs = xs 0 * xs 1 := by
  change Language.Structure.funMap ((reductIncl τ).onFunction ⟨⟨Op.comp, ha⟩, h⟩) xs = xs 0 * xs 1
  simp

end FunMapSimp

/-! ### Section 2: Ergonomic Homomorphism, Embedding, Equivalence, and Substructure Bridges -/

section HomBridges

variable {τ : Signature} {M : Type u} {N : Type v} [RelationAlgebra M] [RelationAlgebra N]

@[simp] theorem map_bot_of_zero_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.zero ∈ τ) : f ⊥ = ⊥ := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .zero h) default

@[simp] theorem map_top_of_top_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.top ∈ τ) : f ⊤ = ⊤ := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .top h) default

@[simp] theorem map_compl_of_compl_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.compl ∈ τ) (x : M) :
    f xᶜ = (f x)ᶜ := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .compl h) ![x]

@[simp] theorem map_sup_of_add_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.add ∈ τ) (x y : M) :
    f (x ⊔ y) = f x ⊔ f y := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .add h) ![x, y]

@[simp] theorem map_inf_of_meet_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.meet ∈ τ) (x y : M) :
    f (x ⊓ y) = f x ⊓ f y := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .meet h) ![x, y]

@[simp] theorem map_one_of_id_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.id ∈ τ) : f 1 = 1 := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .id h) default

@[simp] theorem map_star_of_conv_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.conv ∈ τ) (x : M) :
    f (star x) = star (f x) := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .conv h) ![x]

@[simp] theorem map_mul_of_comp_mem {F : Type*} [FunLike F M N]
    [Language.HomClass (reductLang τ) F M N] (f : F) (h : Op.comp ∈ τ) (x y : M) :
    f (x * y) = f x * f y := by
  simpa using Language.HomClass.map_fun f (Op.toReductFunc .comp h) ![x, y]

namespace Embedding

theorem map_bot_of_zero_mem (e : M ↪[reductLang τ] N) (h : Op.zero ∈ τ) : e ⊥ = ⊥ :=
  RelationAlgebra.map_bot_of_zero_mem e h

theorem map_top_of_top_mem (e : M ↪[reductLang τ] N) (h : Op.top ∈ τ) : e ⊤ = ⊤ :=
  RelationAlgebra.map_top_of_top_mem e h

theorem map_compl_of_compl_mem (e : M ↪[reductLang τ] N) (h : Op.compl ∈ τ) (x : M) :
    e xᶜ = (e x)ᶜ := RelationAlgebra.map_compl_of_compl_mem e h x

theorem map_sup_of_add_mem (e : M ↪[reductLang τ] N) (h : Op.add ∈ τ) (x y : M) :
    e (x ⊔ y) = e x ⊔ e y := RelationAlgebra.map_sup_of_add_mem e h x y

theorem map_inf_of_meet_mem (e : M ↪[reductLang τ] N) (h : Op.meet ∈ τ) (x y : M) :
    e (x ⊓ y) = e x ⊓ e y := RelationAlgebra.map_inf_of_meet_mem e h x y

theorem map_one_of_id_mem (e : M ↪[reductLang τ] N) (h : Op.id ∈ τ) : e 1 = 1 :=
  RelationAlgebra.map_one_of_id_mem e h

theorem map_star_of_conv_mem (e : M ↪[reductLang τ] N) (h : Op.conv ∈ τ) (x : M) :
    e (star x) = star (e x) := RelationAlgebra.map_star_of_conv_mem e h x

theorem map_mul_of_comp_mem (e : M ↪[reductLang τ] N) (h : Op.comp ∈ τ) (x y : M) :
    e (x * y) = e x * e y := RelationAlgebra.map_mul_of_comp_mem e h x y

end Embedding

/-- Case-analysis principle for `PaperLib.FirstOrder.Language.relationAlgebra.Functions n`
preserving the language type without unfolding `PaperLib.FirstOrder.Language.relationAlgebra`. -/
@[elab_as_elim]
theorem Op.casesFunc
    {motive : ∀ {n : ℕ}, PaperLib.FirstOrder.Language.relationAlgebra.Functions n → Prop}
    (zero : motive (Op.toFunc .zero)) (top : motive (Op.toFunc .top))
    (compl : motive (Op.toFunc .compl)) (add : motive (Op.toFunc .add))
    (meet : motive (Op.toFunc .meet)) (id : motive (Op.toFunc .id))
    (conv : motive (Op.toFunc .conv)) (comp : motive (Op.toFunc .comp))
    {n : ℕ} (f : PaperLib.FirstOrder.Language.relationAlgebra.Functions n) : motive f := by
  rcases f with ⟨op, rfl⟩
  cases op with
  | zero => exact zero
  | top => exact top
  | compl => exact compl
  | add => exact add
  | meet => exact meet
  | id => exact id
  | conv => exact conv
  | comp => exact comp

/-- Case-analysis principle for `(reductLang τ).Functions n` preserving the sublanguage type
without unfolding `PaperLib.FirstOrder.Language.relationAlgebra`. -/
@[elab_as_elim]
theorem Op.casesReductFunc {τ : Signature}
    {motive : ∀ {n : ℕ}, (reductLang τ).Functions n → Prop}
    (zero : ∀ h : Op.zero ∈ τ, motive (Op.toReductFunc .zero h))
    (top : ∀ h : Op.top ∈ τ, motive (Op.toReductFunc .top h))
    (compl : ∀ h : Op.compl ∈ τ, motive (Op.toReductFunc .compl h))
    (add : ∀ h : Op.add ∈ τ, motive (Op.toReductFunc .add h))
    (meet : ∀ h : Op.meet ∈ τ, motive (Op.toReductFunc .meet h))
    (id : ∀ h : Op.id ∈ τ, motive (Op.toReductFunc .id h))
    (conv : ∀ h : Op.conv ∈ τ, motive (Op.toReductFunc .conv h))
    (comp : ∀ h : Op.comp ∈ τ, motive (Op.toReductFunc .comp h))
    {n : ℕ} (f : (reductLang τ).Functions n) : motive f := by
  rcases f with ⟨g, hop⟩
  induction g using Op.casesFunc with
  | zero => exact zero hop
  | top => exact top hop
  | compl => exact compl hop
  | add => exact add hop
  | meet => exact meet hop
  | id => exact id hop
  | conv => exact conv hop
  | comp => exact comp hop

/-- Construct a `(reductLang τ)`-homomorphism `α →[reductLang τ] β` between relation algebras from
a function `f : α → β` preserving the operations present in `τ`. -/
@[expose] def mkReductHom (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (f : α → β) (hzero : Op.zero ∈ τ → f ⊥ = ⊥)
    (htop : Op.top ∈ τ → f ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, f xᶜ = (f x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hmeet : Op.meet ∈ τ → ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hid : Op.id ∈ τ → f 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, f (star x) = star (f x))
    (hcomp : Op.comp ∈ τ → ∀ x y, f (x * y) = f x * f y) :
    α →[reductLang τ] β where
  toFun := f
  map_fun' {n} g x := by
    induction g using Op.casesReductFunc with
    | zero hop => simpa using hzero hop
    | top hop => simpa using htop hop
    | compl hop => simpa using hcompl hop (x 0)
    | add hop => simpa using hadd hop (x 0) (x 1)
    | meet hop => simpa using hmeet hop (x 0) (x 1)
    | id hop => simpa using hid hop
    | conv hop => simpa using hconv hop (x 0)
    | comp hop => simpa using hcomp hop (x 0) (x 1)
  map_rel' r _ := r.val.elim

/-- Applying `mkReductHom` evaluates the underlying function. -/
@[simp]
theorem mkReductHom_apply (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (f : α → β) (hzero : Op.zero ∈ τ → f ⊥ = ⊥)
    (htop : Op.top ∈ τ → f ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, f xᶜ = (f x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hmeet : Op.meet ∈ τ → ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hid : Op.id ∈ τ → f 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, f (star x) = star (f x))
    (hcomp : Op.comp ∈ τ → ∀ x y, f (x * y) = f x * f y) (x : α) :
    mkReductHom τ f hzero htop hcompl hadd hmeet hid hconv hcomp x = f x := rfl

/-- Construct a `(reductLang τ)`-embedding `α ↪[reductLang τ] β` between relation algebras from an
injective function `f : α → β` preserving the operations present in `τ`. -/
@[expose] def mkReductEmbedding (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (f : α → β) (hf : Function.Injective f)
    (hzero : Op.zero ∈ τ → f ⊥ = ⊥) (htop : Op.top ∈ τ → f ⊤ = ⊤)
    (hcompl : Op.compl ∈ τ → ∀ x, f xᶜ = (f x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hmeet : Op.meet ∈ τ → ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hid : Op.id ∈ τ → f 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, f (star x) = star (f x))
    (hcomp : Op.comp ∈ τ → ∀ x y, f (x * y) = f x * f y) :
    α ↪[reductLang τ] β :=
  Language.Embedding.ofInjective
    (f := mkReductHom τ f hzero htop hcompl hadd hmeet hid hconv hcomp) hf

/-- Applying `mkReductEmbedding` evaluates the underlying function. -/
@[simp]
theorem mkReductEmbedding_apply (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (f : α → β) (hf : Function.Injective f) (hzero : Op.zero ∈ τ → f ⊥ = ⊥)
    (htop : Op.top ∈ τ → f ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, f xᶜ = (f x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hmeet : Op.meet ∈ τ → ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hid : Op.id ∈ τ → f 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, f (star x) = star (f x))
    (hcomp : Op.comp ∈ τ → ∀ x y, f (x * y) = f x * f y) (x : α) :
    mkReductEmbedding τ f hf hzero htop hcompl hadd hmeet hid hconv hcomp x = f x := rfl

/-- Construct a `(reductLang τ)`-isomorphism `α ≃[reductLang τ] β` between relation algebras from a
bijection `e : α ≃ β` preserving the operations present in `τ`. -/
@[expose] def mkReductEquiv (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (e : α ≃ β) (hzero : Op.zero ∈ τ → e ⊥ = ⊥)
    (htop : Op.top ∈ τ → e ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, e xᶜ = (e x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hmeet : Op.meet ∈ τ → ∀ x y, e (x ⊓ y) = e x ⊓ e y) (hid : Op.id ∈ τ → e 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, e (star x) = star (e x))
    (hcomp : Op.comp ∈ τ → ∀ x y, e (x * y) = e x * e y) :
    α ≃[reductLang τ] β where
  toEquiv := e
  map_fun' := (mkReductHom τ e hzero htop hcompl hadd hmeet hid hconv hcomp).map_fun'
  map_rel' r _ := r.val.elim

/-- Applying `mkReductEquiv` evaluates the underlying equivalence. -/
@[simp]
theorem mkReductEquiv_apply (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (e : α ≃ β) (hzero : Op.zero ∈ τ → e ⊥ = ⊥)
    (htop : Op.top ∈ τ → e ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, e xᶜ = (e x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hmeet : Op.meet ∈ τ → ∀ x y, e (x ⊓ y) = e x ⊓ e y) (hid : Op.id ∈ τ → e 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, e (star x) = star (e x))
    (hcomp : Op.comp ∈ τ → ∀ x y, e (x * y) = e x * e y) (x : α) :
    mkReductEquiv τ e hzero htop hcompl hadd hmeet hid hconv hcomp x = e x := rfl

/-- Applying the inverse of `mkReductEquiv` evaluates `e.symm`. -/
@[simp]
theorem mkReductEquiv_symm_apply (τ : Signature) {α : Type u} {β : Type v} [RelationAlgebra α]
    [RelationAlgebra β] (e : α ≃ β) (hzero : Op.zero ∈ τ → e ⊥ = ⊥)
    (htop : Op.top ∈ τ → e ⊤ = ⊤) (hcompl : Op.compl ∈ τ → ∀ x, e xᶜ = (e x)ᶜ)
    (hadd : Op.add ∈ τ → ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hmeet : Op.meet ∈ τ → ∀ x y, e (x ⊓ y) = e x ⊓ e y) (hid : Op.id ∈ τ → e 1 = 1)
    (hconv : Op.conv ∈ τ → ∀ x, e (star x) = star (e x))
    (hcomp : Op.comp ∈ τ → ∀ x y, e (x * y) = e x * e y) (y : β) :
    (mkReductEquiv τ e hzero htop hcompl hadd hmeet hid hconv hcomp).symm y = e.symm y := rfl

/-- Pull back a `RelationAlgebra` structure along an injective function preserving all operations.
-/
protected abbrev ofInjective {α : Type u} {β : Type v} [Max α] [Min α] [LE α] [LT α] [Top α]
    [Bot α] [Compl α] [SDiff α] [HImp α] [One α] [Mul α] [Star α] [RelationAlgebra β]
    (f : α → β) (hf : Function.Injective f)
    (hle : ∀ {x y : α}, f x ≤ f y ↔ x ≤ y) (hlt : ∀ {x y : α}, f x < f y ↔ x < y)
    (hsup : ∀ x y : α, f (x ⊔ y) = f x ⊔ f y) (hinf : ∀ x y : α, f (x ⊓ y) = f x ⊓ f y)
    (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥) (hcompl : ∀ x : α, f xᶜ = (f x)ᶜ)
    (hsdiff : ∀ x y : α, f (x \ y) = f x \ f y) (hhimp : ∀ x y : α, f (x ⇨ y) = f x ⇨ f y)
    (hone : f 1 = 1) (hmul : ∀ x y : α, f (x * y) = f x * f y)
    (hstar : ∀ x : α, f (star x) = star (f x)) :
    RelationAlgebra α where
  toBooleanAlgebra := hf.booleanAlgebra f hle hlt hsup hinf htop hbot hcompl hsdiff hhimp
  toMonoid :=
    { mul_assoc := fun x y z ↦ hf <| by rw [hmul, hmul, mul_assoc, hmul, hmul]
      one_mul := fun x ↦ hf <| by rw [hmul, hone, one_mul]
      mul_one := fun x ↦ hf <| by rw [hmul, hone, mul_one] }
  toStar := inferInstance
  star_involutive x := hf <| by rw [hstar, hstar, star_star]
  star_mul x y := hf <| by rw [hstar, hmul, star_mul, hmul, hstar, hstar]
  sup_mul x y z := hf <| by rw [hmul, hsup, sup_mul, hsup, hmul, hmul]
  star_sup x y := hf <| by rw [hstar, hsup, star_sup, hsup, hstar, hstar]
  inf_mul_eq_bot_iff x y z := by
    rw [← hf.eq_iff, ← hf.eq_iff, hinf, hmul, hbot, RelationAlgebra.inf_mul_eq_bot_iff,
      hinf, hmul, hstar]

end HomBridges

section Subalgebra

variable {α : Type u} [RelationAlgebra α]
  (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure α)

theorem bot_mem : (⊥ : α) ∈ S := S.fun_mem (Op.toFunc .zero) default finZeroElim

theorem top_mem : (⊤ : α) ∈ S := S.fun_mem (Op.toFunc .top) default finZeroElim

theorem compl_mem {x : α} (hx : x ∈ S) : xᶜ ∈ S := by
  simpa using S.fun_mem (Op.toFunc .compl) ![x] (Fin.forall_fin_one.mpr hx)

theorem sup_mem {x y : α} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := by
  simpa using S.fun_mem (Op.toFunc .add) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem inf_mem {x y : α} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := by
  simpa using S.fun_mem (Op.toFunc .meet) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem one_mem : (1 : α) ∈ S := S.fun_mem (Op.toFunc .id) default finZeroElim

theorem star_mem {x : α} (hx : x ∈ S) : star x ∈ S := by
  simpa using S.fun_mem (Op.toFunc .conv) ![x] (Fin.forall_fin_one.mpr hx)

theorem mul_mem {x y : α} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
  simpa using S.fun_mem (Op.toFunc .comp) ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

theorem sdiff_mem {x y : α} (hx : x ∈ S) (hy : y ∈ S) : x \ y ∈ S := by
  rw [sdiff_eq]
  exact inf_mem S hx (compl_mem S hy)

theorem himp_mem {x y : α} (hx : x ∈ S) (hy : y ∈ S) : x ⇨ y ∈ S := by
  rw [himp_eq]
  exact sup_mem S hy (compl_mem S hx)

/-- Canonical `RelationAlgebra` structure on any `PaperLib.FirstOrder.Language.relationAlgebra`-
substructure `S`. -/
instance instRelationAlgebraSubstructure : RelationAlgebra S :=
  let _ : Top S := ⟨⟨⊤, top_mem S⟩⟩
  let _ : Bot S := ⟨⟨⊥, bot_mem S⟩⟩
  let _ : Compl S := ⟨fun x ↦ ⟨(x : α)ᶜ, compl_mem S x.property⟩⟩
  let _ : Max S := ⟨fun x y ↦ ⟨(x : α) ⊔ y, sup_mem S x.property y.property⟩⟩
  let _ : Min S := ⟨fun x y ↦ ⟨(x : α) ⊓ y, inf_mem S x.property y.property⟩⟩
  let _ : SDiff S := ⟨fun x y ↦ ⟨(x : α) \ y, sdiff_mem S x.property y.property⟩⟩
  let _ : HImp S := ⟨fun x y ↦ ⟨(x : α) ⇨ y, himp_mem S x.property y.property⟩⟩
  let _ : One S := ⟨⟨1, one_mem S⟩⟩
  let _ : Mul S := ⟨fun x y ↦ ⟨(x : α) * y, mul_mem S x.property y.property⟩⟩
  let _ : Star S := ⟨fun x ↦ ⟨star (x : α), star_mem S x.property⟩⟩
  RelationAlgebra.ofInjective (Subtype.val : S → α) Subtype.val_injective
    Iff.rfl Iff.rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)

@[simp, norm_cast] theorem coe_bot_substructure : ((⊥ : S) : α) = ⊥ := rfl

@[simp, norm_cast] theorem coe_top_substructure : ((⊤ : S) : α) = ⊤ := rfl

@[simp, norm_cast] theorem coe_compl_substructure (x : S) : ((xᶜ : S) : α) = (x : α)ᶜ := rfl

@[simp, norm_cast] theorem coe_sup_substructure (x y : S) : ((x ⊔ y : S) : α) = (x : α) ⊔ y := rfl

@[simp, norm_cast] theorem coe_inf_substructure (x y : S) : ((x ⊓ y : S) : α) = (x : α) ⊓ y := rfl

@[simp, norm_cast] theorem coe_one_substructure : ((1 : S) : α) = 1 := rfl

@[simp, norm_cast] theorem coe_star_substructure (x : S) : ((star x : S) : α) = star (x : α) := rfl

@[simp, norm_cast] theorem coe_mul_substructure (x y : S) : ((x * y : S) : α) = (x : α) * y := rfl

/-- The `PaperLib.FirstOrder.Language.relationAlgebra.Structure` on `S` induced by
`instRelationAlgebraSubstructure` coincides with `Substructure.inducedStructure`. -/
theorem instLanguageStructure_substructure_eq :
    (instLanguageStructure (α := S)) = Language.Substructure.inducedStructure := by
  refine Language.Structure.ext (funext fun n ↦ funext fun f ↦ funext fun xs ↦ ?_) rfl
  rcases f with ⟨op, rfl⟩
  cases op with
  | zero | top | compl | add | meet | id | conv | comp => rfl

/-- The `(reductLang τ)`-structure on `S` induced by `instRelationAlgebraSubstructure` agrees with
pulling back `Substructure.inducedStructure` along `reductIncl τ`. -/
theorem instReductStructure_substructure_eq (τ : Signature) :
    instReductStructure τ (α := S) =
      @LHom.reduct _ _ (reductIncl τ) S Language.Substructure.inducedStructure := by
  rw [instReductStructure, instLanguageStructure_substructure_eq]

/-- Canonical `(reductLang τ)`-embedding `S ↪[reductLang τ] α` of a
`PaperLib.FirstOrder.Language.relationAlgebra`-substructure `S` into `α`. -/
@[expose] def substructureReductEmbedding (τ : Signature)
    (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure α) : S ↪[reductLang τ] α :=
  mkReductEmbedding τ Subtype.val Subtype.val_injective
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `substructureReductEmbedding` acts as the subtype coercion `S → α`. -/
@[simp]
theorem substructureReductEmbedding_apply (τ : Signature)
    (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure α) (x : S) :
    substructureReductEmbedding τ S x = (x : α) :=
  rfl

end Subalgebra

end RelationAlgebra

namespace FullRelAlgebra

open _root_.FirstOrder _root_.FirstOrder.Language RelationAlgebra

/-- Transport binary relations along a bijection `e : X ≃ Y` between base types, yielding an
equivalence `FullRelAlgebra X ≃ FullRelAlgebra Y`. -/
@[expose] def mapBaseEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) :
    FullRelAlgebra X ≃ FullRelAlgebra Y where
  toFun R := ofSetRel {q : Y × Y | (e.symm q.1, e.symm q.2) ∈ R}
  invFun S := ofSetRel {p : X × X | (e p.1, e p.2) ∈ S}
  left_inv R := ext_mem fun ⟨x₁, x₂⟩ ↦ by simp
  right_inv S := ext_mem fun ⟨y₁, y₂⟩ ↦ by simp

/-- Membership characterization of `mapBaseEquiv e R`. -/
@[simp, grind =]
theorem mem_mapBaseEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (R : FullRelAlgebra X)
    (q : Y × Y) : q ∈ mapBaseEquiv e R ↔ (e.symm q.1, e.symm q.2) ∈ R :=
  Iff.rfl

/-- `Prod.map e e p` belongs to `mapBaseEquiv e R` if and only if `p ∈ R`. -/
theorem prodMap_mem_mapBaseEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (R : FullRelAlgebra X)
    (p : X × X) : Prod.map e e p ∈ mapBaseEquiv e R ↔ p ∈ R := by
  rcases p with ⟨x₁, x₂⟩
  simp

/-- The underlying set relation of `mapBaseEquiv e R` is the direct image under `Prod.map e e`. -/
theorem toSetRel_mapBaseEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (R : FullRelAlgebra X) :
    (mapBaseEquiv e R).toSetRel = Prod.map e e '' R.toSetRel := by
  ext ⟨y₁, y₂⟩
  simp only [← mem_def, mem_mapBaseEquiv, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨e.symm y₁, e.symm y₂, h, e.apply_symm_apply y₁, e.apply_symm_apply y₂⟩, ?_⟩
  rintro ⟨x₁, x₂, hx, rfl, rfl⟩
  simpa using hx

/-- `(reductLang τ)`-isomorphism `FullRelAlgebra X ≃[reductLang τ] FullRelAlgebra Y` induced by a
bijection `e : X ≃ Y` of base sets. -/
@[expose] def congrReductEquiv (τ : Signature) {X : Type u} {Y : Type v} (e : X ≃ Y) :
    FullRelAlgebra X ≃[reductLang τ] FullRelAlgebra Y :=
  mkReductEquiv τ (mapBaseEquiv e)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun _ ↦ ext_mem fun ⟨y₁, y₂⟩ ↦ by simp)
    (fun _ _ ↦ rfl)
    (fun _ R S ↦ ext_mem fun ⟨y₁, y₂⟩ ↦ by
      simp only [mem_mapBaseEquiv, mem_mul]
      exact ⟨fun ⟨x, hxR, hxS⟩ ↦ ⟨e x, by simpa using hxR, by simpa using hxS⟩,
        fun ⟨y, hyR, hyS⟩ ↦ ⟨e.symm y, hyR, hyS⟩⟩)

/-- Membership in `congrReductEquiv τ e R`. -/
@[simp, grind =]
theorem mem_congrReductEquiv (τ : Signature) {X : Type u} {Y : Type v} (e : X ≃ Y)
    (R : FullRelAlgebra X) (q : Y × Y) :
    q ∈ congrReductEquiv τ e R ↔ (e.symm q.1, e.symm q.2) ∈ R :=
  Iff.rfl

/-- The underlying set relation of `congrReductEquiv τ e R` is `Prod.map e e '' R.toSetRel`. -/
theorem toSetRel_congrReductEquiv (τ : Signature) {X : Type u} {Y : Type v} (e : X ≃ Y)
    (R : FullRelAlgebra X) :
    (congrReductEquiv τ e R).toSetRel = Prod.map e e '' R.toSetRel :=
  toSetRel_mapBaseEquiv e R

/-- Full `PaperLib.FirstOrder.Language.relationAlgebra`-isomorphism
`FullRelAlgebra X ≃[PaperLib.FirstOrder.Language.relationAlgebra] FullRelAlgebra Y` induced by a
bijection `e : X ≃ Y` of base sets. -/
@[expose] def congrEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) :
    FullRelAlgebra X ≃[PaperLib.FirstOrder.Language.relationAlgebra] FullRelAlgebra Y where
  toEquiv := mapBaseEquiv e
  map_fun' {n} f xs := by
    induction f using Op.casesFunc with
    | zero | top | compl | add | meet | conv => rfl
    | id =>
      refine ext_mem fun ⟨y₁, y₂⟩ ↦ ?_
      simp
    | comp =>
      refine ext_mem fun ⟨y₁, y₂⟩ ↦ ?_
      simp only [Equiv.toFun_as_coe, Function.comp_apply, funMap_toFunc_comp, mem_mapBaseEquiv,
        mem_mul]
      exact ⟨fun ⟨x, hxR, hxS⟩ ↦ ⟨e x, by simpa using hxR, by simpa using hxS⟩,
        fun ⟨y, hyR, hyS⟩ ↦ ⟨e.symm y, hyR, hyS⟩⟩
  map_rel' r _ := Empty.elim r

/-- Membership in `congrEquiv e R`. -/
@[simp, grind =]
theorem mem_congrEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (R : FullRelAlgebra X)
    (q : Y × Y) : q ∈ congrEquiv e R ↔ (e.symm q.1, e.symm q.2) ∈ R :=
  Iff.rfl

/-- The underlying set relation of `congrEquiv e R` is `Prod.map e e '' R.toSetRel`. -/
theorem toSetRel_congrEquiv {X : Type u} {Y : Type v} (e : X ≃ Y) (R : FullRelAlgebra X) :
    (congrEquiv e R).toSetRel = Prod.map e e '' R.toSetRel :=
  toSetRel_mapBaseEquiv e R

end FullRelAlgebra

namespace EquivRelAlgebra

open _root_.FirstOrder _root_.FirstOrder.Language RelationAlgebra

/-- Transport binary relations in `EquivRelAlgebra s` along `e : X ≃ Y` onto `comapSetoid e.symm s`.
-/
@[expose] def mapBaseEquiv {X : Type u} {Y : Type v} (s : Setoid X) (e : X ≃ Y) :
    EquivRelAlgebra s ≃ EquivRelAlgebra (comapSetoid e.symm s) where
  toFun R := ofSetRel (comapSetoid e.symm s) {q : Y × Y | (e.symm q.1, e.symm q.2) ∈ R}
  invFun S := ofSetRel s {p : X × X | (e p.1, e p.2) ∈ S}
  left_inv R := ext_mem fun ⟨x₁, x₂⟩ ↦ by
    simp only [mem_ofSetRel, Set.mem_ofPred_eq, comapSetoid_rel, Equiv.symm_apply_apply]
    exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, R.mem_imp_rel h⟩, R.mem_imp_rel h⟩⟩
  right_inv S := ext_mem fun ⟨y₁, y₂⟩ ↦ by
    simp only [mem_ofSetRel, Set.mem_ofPred_eq, comapSetoid_rel, Equiv.apply_symm_apply]
    exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, S.mem_imp_rel h⟩, S.mem_imp_rel h⟩⟩

@[simp, grind =]
theorem mem_mapBaseEquiv {X : Type u} {Y : Type v} (s : Setoid X) (e : X ≃ Y)
    (R : EquivRelAlgebra s) (q : Y × Y) :
    q ∈ mapBaseEquiv s e R ↔ (e.symm q.1, e.symm q.2) ∈ R := by
  simp only [mapBaseEquiv, Equiv.coe_fn_mk, mem_ofSetRel, Set.mem_ofPred_eq, comapSetoid_rel]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, R.mem_imp_rel h⟩⟩

/-- `(reductLang τ)`-isomorphism `EquivRelAlgebra s ≃[reductLang τ] EquivRelAlgebra (comapSetoid
e.symm s)` induced by a bijection `e : X ≃ Y`. -/
@[expose] def congrReductEquiv (τ : Signature) {X : Type u} {Y : Type v} (s : Setoid X)
    (e : X ≃ Y) :
    EquivRelAlgebra s ≃[reductLang τ] EquivRelAlgebra (comapSetoid e.symm s) :=
  mkReductEquiv τ (mapBaseEquiv s e)
    (fun _ ↦ ext_mem fun _ ↦ by simp)
    (fun _ ↦ ext_mem fun _ ↦ by simp)
    (fun _ R ↦ ext_mem fun _ ↦ by simp)
    (fun _ R S ↦ ext_mem fun _ ↦ by simp)
    (fun _ R S ↦ ext_mem fun _ ↦ by simp)
    (fun _ ↦ ext_mem fun ⟨y₁, y₂⟩ ↦ by simp)
    (fun _ R ↦ ext_mem fun _ ↦ by simp)
    (fun _ R S ↦ ext_mem fun ⟨y₁, y₂⟩ ↦ by
      simp only [mem_mapBaseEquiv, mem_mul]
      exact ⟨fun ⟨x, hxR, hxS⟩ ↦ ⟨e x, by simpa using hxR, by simpa using hxS⟩,
        fun ⟨y, hyR, hyS⟩ ↦ ⟨e.symm y, hyR, hyS⟩⟩)

/-- Canonical `(reductLang τ)`-isomorphism `FullRelAlgebra X ≃[reductLang τ]
EquivRelAlgebra (univSetoid X)`. -/
@[expose] def univReductEquiv (τ : Signature) (X : Type u) :
    FullRelAlgebra X ≃[reductLang τ] EquivRelAlgebra (univSetoid X) :=
  mkReductEquiv τ (ofFullRelAlgebra X).toEquiv
    (fun _ ↦ ofFullRelAlgebra_bot)
    (fun _ ↦ ofFullRelAlgebra_top)
    (fun _ ↦ ofFullRelAlgebra_compl)
    (fun _ ↦ ofFullRelAlgebra_sup)
    (fun _ ↦ ofFullRelAlgebra_inf)
    (fun _ ↦ ofFullRelAlgebra_one)
    (fun _ ↦ ofFullRelAlgebra_star)
    (fun _ ↦ ofFullRelAlgebra_mul)

end EquivRelAlgebra

/-! ### Section 3: Proper Representations, Representability, FRP, FA, and Hierarchy -/

namespace RelationAlgebra

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Restrict a `(reductLang τ₂)`-embedding into a relation algebra `β` along `h : τ₁ ⊆ τ₂`. -/
@[expose] def reductEmbeddingOfSubset {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {M : Type u}
    [(reductLang τ₂).Structure M] {β : Type v} [RelationAlgebra β]
    (f : M ↪[reductLang τ₂] β) :
    @Language.Embedding (reductLang τ₁) M β ((reductSubIncl h).reduct M) _ :=
  let _ : (reductLang τ₁).Structure M := (reductSubIncl h).reduct M
  have _ : (reductSubIncl h).IsExpansionOn M := LHom.isExpansionOn_reduct (reductSubIncl h) M
  { toEmbedding := f.toEmbedding
    map_fun' := fun g x ↦ by
      change f (Language.Structure.funMap (L := reductLang τ₁) g x) =
        Language.Structure.funMap (L := reductLang τ₁) g (f ∘ x)
      rw [← (reductSubIncl h).map_onFunction g x, f.map_fun,
        (reductSubIncl h).map_onFunction g (f ∘ x)]
    map_rel' := fun r _ ↦ r.val.elim }

@[simp]
theorem reductEmbeddingOfSubset_apply {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {M : Type u}
    [(reductLang τ₂).Structure M] {β : Type v} [RelationAlgebra β]
    (f : M ↪[reductLang τ₂] β) (x : M) :
    reductEmbeddingOfSubset h f x = f x := rfl

/-- Restrict a `(reductLang τ₂)`-embedding between relation algebras along `h : τ₁ ⊆ τ₂`. -/
@[expose] def reductEmbeddingMono {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {α : Type u} {β : Type v}
    [RelationAlgebra α] [RelationAlgebra β] (f : α ↪[reductLang τ₂] β) :
    α ↪[reductLang τ₁] β where
  toEmbedding := f.toEmbedding
  map_fun' g x := by
    change f (Language.Structure.funMap (L := reductLang τ₁) g x) =
      Language.Structure.funMap (L := reductLang τ₁) g (f ∘ x)
    rw [← (reductSubIncl h).map_onFunction g x, f.map_fun,
      (reductSubIncl h).map_onFunction g (f ∘ x)]
  map_rel' r _ := r.val.elim

@[simp]
theorem reductEmbeddingMono_apply {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {α : Type u} {β : Type v}
    [RelationAlgebra α] [RelationAlgebra β] (f : α ↪[reductLang τ₂] β) (x : α) :
    reductEmbeddingMono h f x = f x := rfl

/-- A *proper `τ`-representation* (Tarski 1941; Hirsch–Hodkinson 2002, Def. 3.1) of a
`(reductLang τ)`-structure `M` over a base type `X` and equivalence relation `s : Setoid X` consists
of a `(reductLang τ)`-substructure of `EquivRelAlgebra s` together with a `(reductLang τ)`
isomorphism from `M` onto that substructure. -/
structure ProperRepresentation (τ : Signature) (M : Type u) [(reductLang τ).Structure M]
    (X : Type v) (s : Setoid X) where
  /-- The proper `(reductLang τ)`-substructure of `EquivRelAlgebra s` representing `M`. -/
  substructure : (reductLang τ).Substructure (EquivRelAlgebra s)
  /-- The `(reductLang τ)`-isomorphism from `M` onto `substructure`. -/
  iso : M ≃[reductLang τ] substructure

/-- Canonical `(reductLang τ)`-embedding `M ↪[reductLang τ] EquivRelAlgebra s` associated to a
proper representation. -/
@[expose] def ProperRepresentation.toEmbedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} {s : Setoid X} (R : ProperRepresentation τ M X s) :
    M ↪[reductLang τ] EquivRelAlgebra s :=
  R.substructure.subtype.comp R.iso.toEmbedding

@[simp]
theorem ProperRepresentation.toEmbedding_apply {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} {s : Setoid X}
    (R : ProperRepresentation τ M X s) (m : M) :
    R.toEmbedding m = (R.iso m : EquivRelAlgebra s) := rfl

/-- Build a `ProperRepresentation` from any `(reductLang τ)`-embedding into `EquivRelAlgebra s`. -/
@[expose] noncomputable def ProperRepresentation.ofEmbedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} {s : Setoid X}
    (f : M ↪[reductLang τ] EquivRelAlgebra s) :
    ProperRepresentation τ M X s where
  substructure := f.toHom.range
  iso := f.equivRange

@[simp]
theorem ProperRepresentation.toEmbedding_ofEmbedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} {s : Setoid X}
    (f : M ↪[reductLang τ] EquivRelAlgebra s) :
    (ProperRepresentation.ofEmbedding f).toEmbedding = f :=
  f.subtype_equivRange

/-- `M` admits a proper representation over `(X, s)` iff it embeds into `EquivRelAlgebra s`. -/
theorem nonempty_properRepresentation_iff_embedding (τ : Signature) (M : Type u)
    [(reductLang τ).Structure M] (X : Type v) (s : Setoid X) :
    Nonempty (ProperRepresentation τ M X s) ↔ Nonempty (M ↪[reductLang τ] EquivRelAlgebra s) :=
  ⟨fun ⟨R⟩ ↦ ⟨R.toEmbedding⟩, fun ⟨f⟩ ↦ ⟨ProperRepresentation.ofEmbedding f⟩⟩

/-- Existence of a proper `τ`-representation over `(X, s)` transports along `e : X ≃ Y`. -/
theorem nonempty_properRepresentation_congr {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} {Y : Type w} (s : Setoid X) (e : X ≃ Y) :
    Nonempty (ProperRepresentation τ M X s) ↔
      Nonempty (ProperRepresentation τ M Y (comapSetoid e.symm s)) := by
  rw [nonempty_properRepresentation_iff_embedding, nonempty_properRepresentation_iff_embedding]
  refine ⟨fun ⟨f⟩ ↦ ⟨(EquivRelAlgebra.congrReductEquiv τ s e).toEmbedding.comp f⟩, fun ⟨g⟩ ↦ ?_⟩
  exact ⟨(EquivRelAlgebra.congrReductEquiv τ s e).symm.toEmbedding.comp g⟩

/-- A `(reductLang τ)`-structure `M` is *`τ`-representable* (`M ∈ R(τ)`) if it admits a proper
`τ`-representation over some base type `X : Type` and equivalence relation `s : Setoid X`. -/
@[expose] def IsRepresentable (τ : Signature) (M : Type u) [(reductLang τ).Structure M] : Prop :=
  ∃ (X : Type) (s : Setoid X), Nonempty (ProperRepresentation τ M X s)

theorem isRepresentable_def (τ : Signature) (M : Type u) [(reductLang τ).Structure M] :
    IsRepresentable τ M ↔
      ∃ (X : Type) (s : Setoid X), Nonempty (ProperRepresentation τ M X s) := Iff.rfl

/-- Embedding characterization of `IsRepresentable τ M`. -/
theorem isRepresentable_iff {τ : Signature} {M : Type u} [(reductLang τ).Structure M] :
    IsRepresentable τ M ↔
      ∃ (X : Type) (s : Setoid X), Nonempty (M ↪[reductLang τ] EquivRelAlgebra s) := by
  simp_rw [IsRepresentable, nonempty_properRepresentation_iff_embedding]

/-- A `(reductLang τ)`-structure `M` is *finitely `τ`-representable* if it admits a proper
`τ`-representation over some finite base type `X : Type` and equivalence relation `s : Setoid X`. -/
@[expose] def IsFinitelyRepresentable (τ : Signature) (M : Type u)
    [(reductLang τ).Structure M] : Prop :=
  ∃ (X : Type) (_ : Finite X) (s : Setoid X), Nonempty (ProperRepresentation τ M X s)

theorem isFinitelyRepresentable_def (τ : Signature) (M : Type u) [(reductLang τ).Structure M] :
    IsFinitelyRepresentable τ M ↔
      ∃ (X : Type) (_ : Finite X) (s : Setoid X), Nonempty (ProperRepresentation τ M X s) := Iff.rfl

/-- Embedding characterization of `IsFinitelyRepresentable τ M`. -/
theorem isFinitelyRepresentable_iff {τ : Signature} {M : Type u} [(reductLang τ).Structure M] :
    IsFinitelyRepresentable τ M ↔
      ∃ (X : Type) (_ : Finite X) (s : Setoid X),
        Nonempty (M ↪[reductLang τ] EquivRelAlgebra s) := by
  simp_rw [IsFinitelyRepresentable, nonempty_properRepresentation_iff_embedding]

/-- Universe-polymorphic criterion for `IsFinitelyRepresentable τ M` from an embedding into
`EquivRelAlgebra s` over any finite `X : Type v`. -/
theorem isFinitelyRepresentable_of_equiv_embedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} [Finite X] {s : Setoid X}
    (f : M ↪[reductLang τ] EquivRelAlgebra s) :
    IsFinitelyRepresentable τ M := by
  rcases Finite.exists_equiv_fin X with ⟨n, ⟨e⟩⟩
  exact isFinitelyRepresentable_iff.mpr
    ⟨Fin n, inferInstance, comapSetoid e.symm s,
      ⟨(EquivRelAlgebra.congrReductEquiv τ s e).toEmbedding.comp f⟩⟩

/-- Universe-polymorphic criterion for `IsFinitelyRepresentable τ M` from a square embedding into
`FullRelAlgebra X` over any finite `X : Type v`. -/
theorem isFinitelyRepresentable_of_embedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} [Finite X]
    (f : M ↪[reductLang τ] FullRelAlgebra X) :
    IsFinitelyRepresentable τ M :=
  isFinitelyRepresentable_of_equiv_embedding
    ((EquivRelAlgebra.univReductEquiv τ X).toEmbedding.comp f)

/-- Every finitely `τ`-representable structure is `τ`-representable. -/
theorem IsFinitelyRepresentable.isRepresentable {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] (h : IsFinitelyRepresentable τ M) :
    IsRepresentable τ M := by
  rcases h with ⟨X, _, s, hR⟩
  exact ⟨X, s, hR⟩

/-- Every generalized proper set relation algebra `EquivRelAlgebra s` (`X : Type`) is
`τ`-representable. -/
theorem isRepresentable_equivRelAlgebra {τ : Signature} {X : Type} (s : Setoid X) :
    IsRepresentable τ (EquivRelAlgebra s) :=
  isRepresentable_iff.mpr ⟨X, s, ⟨Language.Embedding.refl (reductLang τ) (EquivRelAlgebra s)⟩⟩

/-- Over a finite base set `X`, `EquivRelAlgebra s` is finitely `τ`-representable. -/
theorem isFinitelyRepresentable_equivRelAlgebra {τ : Signature} {X : Type v} [Finite X]
    (s : Setoid X) : IsFinitelyRepresentable τ (EquivRelAlgebra s) :=
  isFinitelyRepresentable_of_equiv_embedding
    (Language.Embedding.refl (reductLang τ) (EquivRelAlgebra s))

/-- Every full set relation algebra `FullRelAlgebra X` (`X : Type`) is `τ`-representable. -/
theorem isRepresentable_fullRelAlgebra {τ : Signature} (X : Type) :
    IsRepresentable τ (FullRelAlgebra X) :=
  isRepresentable_iff.mpr
    ⟨X, univSetoid X, ⟨(EquivRelAlgebra.univReductEquiv τ X).toEmbedding⟩⟩

/-- Over a finite base set `X`, `FullRelAlgebra X` is finitely `τ`-representable. -/
theorem isFinitelyRepresentable_fullRelAlgebra {τ : Signature} (X : Type v) [Finite X] :
    IsFinitelyRepresentable τ (FullRelAlgebra X) :=
  isFinitelyRepresentable_of_embedding (Language.Embedding.refl (reductLang τ) (FullRelAlgebra X))

/-- Every `PaperLib.FirstOrder.Language.relationAlgebra`-substructure of `EquivRelAlgebra s`
(`X : Type`) is `τ`-representable. -/
theorem isRepresentable_equivSubstructure {τ : Signature} {X : Type} {s : Setoid X}
    (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure (EquivRelAlgebra s)) :
    IsRepresentable τ S :=
  isRepresentable_iff.mpr ⟨X, s, ⟨substructureReductEmbedding τ S⟩⟩

/-- Every `PaperLib.FirstOrder.Language.relationAlgebra`-substructure of `FullRelAlgebra X`
(`X : Type`) is `τ`-representable. -/
theorem isRepresentable_substructure {τ : Signature} {X : Type}
    (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure (FullRelAlgebra X)) :
    IsRepresentable τ S :=
  isRepresentable_iff.mpr
    ⟨X, univSetoid X,
      ⟨(EquivRelAlgebra.univReductEquiv τ X).toEmbedding.comp (substructureReductEmbedding τ S)⟩⟩

/-- `IsRepresentable τ` is closed downward under `(reductLang τ)`-embeddings. -/
theorem IsRepresentable.of_embedding {τ : Signature} {M : Type u} {N : Type v}
    [(reductLang τ).Structure M] [(reductLang τ).Structure N]
    (e : M ↪[reductLang τ] N) (hN : IsRepresentable τ N) :
    IsRepresentable τ M := by
  rcases isRepresentable_iff.mp hN with ⟨X, s, ⟨f⟩⟩
  exact isRepresentable_iff.mpr ⟨X, s, ⟨f.comp e⟩⟩

/-- `IsFinitelyRepresentable τ` is closed downward under `(reductLang τ)`-embeddings. -/
theorem IsFinitelyRepresentable.of_embedding {τ : Signature} {M : Type u} {N : Type v}
    [(reductLang τ).Structure M] [(reductLang τ).Structure N]
    (e : M ↪[reductLang τ] N) (hN : IsFinitelyRepresentable τ N) :
    IsFinitelyRepresentable τ M := by
  rcases isFinitelyRepresentable_iff.mp hN with ⟨X, hX, s, ⟨f⟩⟩
  exact isFinitelyRepresentable_iff.mpr ⟨X, hX, s, ⟨f.comp e⟩⟩

/-- Reduct restriction for `IsRepresentable` along `τ₁ ⊆ τ₂`. -/
theorem IsRepresentable.reduct {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {M : Type u}
    [(reductLang τ₂).Structure M] (hM : IsRepresentable τ₂ M) :
    @IsRepresentable τ₁ M ((reductSubIncl h).reduct M) := by
  let _ : (reductLang τ₁).Structure M := (reductSubIncl h).reduct M
  rcases isRepresentable_iff.mp hM with ⟨X, s, ⟨f⟩⟩
  exact isRepresentable_iff.mpr ⟨X, s, ⟨reductEmbeddingOfSubset h f⟩⟩

/-- Reduct restriction for `IsFinitelyRepresentable` along `τ₁ ⊆ τ₂`. -/
theorem IsFinitelyRepresentable.reduct {τ₁ τ₂ : Signature} (h : τ₁ ⊆ τ₂) {M : Type u}
    [(reductLang τ₂).Structure M] (hM : IsFinitelyRepresentable τ₂ M) :
    @IsFinitelyRepresentable τ₁ M ((reductSubIncl h).reduct M) := by
  let _ : (reductLang τ₁).Structure M := (reductSubIncl h).reduct M
  rcases isFinitelyRepresentable_iff.mp hM with ⟨X, hX, s, ⟨f⟩⟩
  exact isFinitelyRepresentable_iff.mpr ⟨X, hX, s, ⟨reductEmbeddingOfSubset h f⟩⟩

/-- Monotonicity of `IsRepresentable` on relation algebras along `τ₁ ⊆ τ₂`. -/
theorem IsRepresentable.mono {τ₁ τ₂ : Signature} {α : Type u} [RelationAlgebra α]
    (h : τ₁ ⊆ τ₂) (hα : IsRepresentable τ₂ α) :
    IsRepresentable τ₁ α := by
  rcases isRepresentable_iff.mp hα with ⟨X, s, ⟨f⟩⟩
  exact isRepresentable_iff.mpr ⟨X, s, ⟨reductEmbeddingMono h f⟩⟩

/-- Monotonicity of `IsFinitelyRepresentable` on relation algebras along `τ₁ ⊆ τ₂`. -/
theorem IsFinitelyRepresentable.mono {τ₁ τ₂ : Signature} {α : Type u} [RelationAlgebra α]
    (h : τ₁ ⊆ τ₂) (hα : IsFinitelyRepresentable τ₂ α) :
    IsFinitelyRepresentable τ₁ α := by
  rcases isFinitelyRepresentable_iff.mp hα with ⟨X, hX, s, ⟨f⟩⟩
  exact isFinitelyRepresentable_iff.mpr ⟨X, hX, s, ⟨reductEmbeddingMono h f⟩⟩

/-- Any `PaperLib.FirstOrder.Language.relationAlgebra`-structure `M` admitting an embedding into a
`RelationAlgebra` carries a `RelationAlgebra M` structure inducing the given first-order
structure. -/
theorem exists_relationAlgebra_of_embedding {M : Type u}
    [inst : PaperLib.FirstOrder.Language.relationAlgebra.Structure M] {α : Type v}
    [RelationAlgebra α] (f : M ↪[PaperLib.FirstOrder.Language.relationAlgebra] α) :
    ∃ ra : RelationAlgebra M, @instLanguageStructure M ra = inst := by
  let _ : Top M := ⟨Language.Structure.funMap (Op.toFunc .top) default⟩
  let _ : Bot M := ⟨Language.Structure.funMap (Op.toFunc .zero) default⟩
  let _ : Compl M := ⟨fun x ↦ Language.Structure.funMap (Op.toFunc .compl) ![x]⟩
  let _ : Max M := ⟨fun x y ↦ Language.Structure.funMap (Op.toFunc .add) ![x, y]⟩
  let _ : Min M := ⟨fun x y ↦ Language.Structure.funMap (Op.toFunc .meet) ![x, y]⟩
  let _ : SDiff M := ⟨fun x y ↦ x ⊓ yᶜ⟩
  let _ : HImp M := ⟨fun x y ↦ y ⊔ xᶜ⟩
  let _ : One M := ⟨Language.Structure.funMap (Op.toFunc .id) default⟩
  let _ : Mul M := ⟨fun x y ↦ Language.Structure.funMap (Op.toFunc .comp) ![x, y]⟩
  let _ : Star M := ⟨fun x ↦ Language.Structure.funMap (Op.toFunc .conv) ![x]⟩
  let _ : LE M := ⟨fun x y ↦ f x ≤ f y⟩
  let _ : LT M := ⟨fun x y ↦ f x < f y⟩
  have htop : f ⊤ = ⊤ := (f.map_fun (Op.toFunc .top) default).trans (by simp)
  have hbot : f ⊥ = ⊥ := (f.map_fun (Op.toFunc .zero) default).trans (by simp)
  have hcompl (x : M) : f xᶜ = (f x)ᶜ := (f.map_fun (Op.toFunc .compl) ![x]).trans (by simp)
  have hsup (x y : M) : f (x ⊔ y) = f x ⊔ f y :=
    (f.map_fun (Op.toFunc .add) ![x, y]).trans (by simp)
  have hinf (x y : M) : f (x ⊓ y) = f x ⊓ f y :=
    (f.map_fun (Op.toFunc .meet) ![x, y]).trans (by simp)
  have hsdiff (x y : M) : f (x \ y) = f x \ f y := by
    change f (x ⊓ yᶜ) = f x \ f y
    rw [hinf, hcompl, sdiff_eq]
  have hhimp (x y : M) : f (x ⇨ y) = f x ⇨ f y := by
    change f (y ⊔ xᶜ) = f x ⇨ f y
    rw [hsup, hcompl, himp_eq]
  have hone : f 1 = 1 := (f.map_fun (Op.toFunc .id) default).trans (by simp)
  have hmul (x y : M) : f (x * y) = f x * f y :=
    (f.map_fun (Op.toFunc .comp) ![x, y]).trans (by simp)
  have hstar (x : M) : f (star x) = star (f x) :=
    (f.map_fun (Op.toFunc .conv) ![x]).trans (by simp)
  let ra : RelationAlgebra M :=
    RelationAlgebra.ofInjective f f.injective Iff.rfl Iff.rfl hsup hinf htop hbot hcompl hsdiff
      hhimp hone hmul hstar
  refine ⟨ra, Language.Structure.ext (funext fun n ↦ funext fun g ↦ funext fun xs ↦ ?_) ?_⟩
  · rcases g with ⟨op, rfl⟩
    cases op with
    | zero | top | id =>
      exact congrArg (@Language.Structure.funMap _ M inst 0 _) (Unique.eq_default xs).symm
    | compl | conv =>
      exact congrArg (@Language.Structure.funMap _ M inst 1 _)
        (funext <| Fin.forall_fin_one.mpr rfl)
    | add | meet | comp =>
      exact congrArg (@Language.Structure.funMap _ M inst 2 _)
        (funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · funext n r xs
    exact Empty.elim r

/-- Hierarchy `PRA ⊆ RRA ⊆ RA` (substructure form over `EquivRelAlgebra s`). -/
theorem exists_relationAlgebra_of_equiv_substructure {M : Type u}
    [inst : PaperLib.FirstOrder.Language.relationAlgebra.Structure M] {X : Type v} {s : Setoid X}
    (S : PaperLib.FirstOrder.Language.relationAlgebra.Substructure (EquivRelAlgebra s))
    (iso : M ≃[PaperLib.FirstOrder.Language.relationAlgebra] S) :
    ∃ ra : RelationAlgebra M, @instLanguageStructure M ra = inst :=
  exists_relationAlgebra_of_embedding iso.toEmbedding

/-- Hierarchy `PRA ⊆ RRA ⊆ RA` (`IsRepresentable Set.univ` form): every representable relation
algebra structure carries a `RelationAlgebra` structure inducing `inst`. -/
theorem exists_relationAlgebra_of_representable {M : Type u}
    [inst : PaperLib.FirstOrder.Language.relationAlgebra.Structure M]
    (h : @IsRepresentable Set.univ M ((reductIncl Set.univ).reduct M)) :
    ∃ ra : RelationAlgebra M, @instLanguageStructure M ra = inst := by
  let _ : (reductLang Set.univ).Structure M := (reductIncl Set.univ).reduct M
  have _ : (reductIncl Set.univ).IsExpansionOn M :=
    LHom.isExpansionOn_reduct (reductIncl Set.univ) M
  rcases isRepresentable_iff.mp h with ⟨X, s, ⟨e⟩⟩
  refine exists_relationAlgebra_of_embedding (α := EquivRelAlgebra s)
    { toEmbedding := e.toEmbedding
      map_fun' := fun {n} f xs ↦ by
        have hf : (reductIncl Set.univ).onFunction ⟨f, trivial⟩ = f := by simp
        change e (Language.Structure.funMap f xs) = Language.Structure.funMap f (e ∘ xs)
        rw [← hf, (reductIncl Set.univ).map_onFunction, e.map_fun,
          ← (reductIncl Set.univ).map_onFunction]
      map_rel' := fun r _ ↦ Empty.elim r }

/-- A reduct signature `τ` has the *Finite Representation Property* (*FRP*) if every finite
`τ`-representable structure is finitely `τ`-representable. -/
@[expose] def HasFiniteRepresentationProperty (τ : Signature) : Prop :=
  ∀ (M : Type) [(reductLang τ).Structure M] [Finite M],
    IsRepresentable τ M → IsFinitelyRepresentable τ M

theorem hasFiniteRepresentationProperty_def (τ : Signature) :
    HasFiniteRepresentationProperty τ ↔
      ∀ (M : Type) [(reductLang τ).Structure M] [Finite M],
        IsRepresentable τ M → IsFinitelyRepresentable τ M :=
  Iff.rfl

/-- Embedding characterization of `HasFiniteRepresentationProperty τ`. -/
theorem hasFiniteRepresentationProperty_iff (τ : Signature) :
    HasFiniteRepresentationProperty τ ↔
      ∀ (M : Type) [(reductLang τ).Structure M] [Finite M],
        (∃ (X : Type) (s : Setoid X), Nonempty (M ↪[reductLang τ] EquivRelAlgebra s)) →
          ∃ (X : Type) (_ : Finite X) (s : Setoid X),
            Nonempty (M ↪[reductLang τ] EquivRelAlgebra s) := by
  simp_rw [HasFiniteRepresentationProperty, isRepresentable_iff, isFinitelyRepresentable_iff]

/-- The class `R(τ)` of `τ`-representable structures is *finitely axiomatizable* (*FA*) in
first-order logic if some finite set `T` of `(reductLang τ)`-sentences axiomatizes `R(τ)`. -/
@[expose] def IsFinitelyAxiomatizableRepresentable (τ : Signature) : Prop :=
  ∃ T : Finset (reductLang τ).Sentence,
    ∀ (M : Type) [(reductLang τ).Structure M],
      M ⊨ (T : (reductLang τ).Theory) ↔ IsRepresentable τ M

theorem isFinitelyAxiomatizableRepresentable_def (τ : Signature) :
    IsFinitelyAxiomatizableRepresentable τ ↔
      ∃ T : Finset (reductLang τ).Sentence,
        ∀ (M : Type) [(reductLang τ).Structure M],
          M ⊨ (T : (reductLang τ).Theory) ↔ IsRepresentable τ M :=
  Iff.rfl

/-- Sentence-wise and embedding characterization of `IsFinitelyAxiomatizableRepresentable τ`. -/
theorem isFinitelyAxiomatizableRepresentable_iff (τ : Signature) :
    IsFinitelyAxiomatizableRepresentable τ ↔
      ∃ T : Finset (reductLang τ).Sentence,
        ∀ (M : Type) [(reductLang τ).Structure M],
          (∀ φ ∈ T, M ⊨ φ) ↔
            ∃ (X : Type) (s : Setoid X), Nonempty (M ↪[reductLang τ] EquivRelAlgebra s) := by
  simp_rw [IsFinitelyAxiomatizableRepresentable, Language.Theory.model_iff, Finset.mem_coe,
    isRepresentable_iff]

/-- A *square proper `τ`-representation* of a `(reductLang τ)`-structure `M` over `X` is an
isomorphism onto a `(reductLang τ)`-substructure of the square algebra `FullRelAlgebra X`. -/
structure SquareProperRepresentation (τ : Signature) (M : Type u) [(reductLang τ).Structure M]
    (X : Type v) where
  /-- The `(reductLang τ)`-substructure of `FullRelAlgebra X` representing `M`. -/
  substructure : (reductLang τ).Substructure (FullRelAlgebra X)
  /-- The `(reductLang τ)`-isomorphism from `M` onto `substructure`. -/
  iso : M ≃[reductLang τ] substructure

/-- Canonical `(reductLang τ)`-embedding `M ↪[reductLang τ] FullRelAlgebra X` of a square proper
representation. -/
@[expose] def SquareProperRepresentation.toEmbedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} (R : SquareProperRepresentation τ M X) :
    M ↪[reductLang τ] FullRelAlgebra X :=
  R.substructure.subtype.comp R.iso.toEmbedding

/-- Build a `SquareProperRepresentation` from an embedding into `FullRelAlgebra X`. -/
@[expose] noncomputable def SquareProperRepresentation.ofEmbedding {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] {X : Type v} (f : M ↪[reductLang τ] FullRelAlgebra X) :
    SquareProperRepresentation τ M X where
  substructure := f.toHom.range
  iso := f.equivRange

theorem nonempty_squareProperRepresentation_iff_embedding (τ : Signature) (M : Type u)
    [(reductLang τ).Structure M] (X : Type v) :
    Nonempty (SquareProperRepresentation τ M X) ↔
      Nonempty (M ↪[reductLang τ] FullRelAlgebra X) :=
  ⟨fun ⟨R⟩ ↦ ⟨R.toEmbedding⟩, fun ⟨f⟩ ↦ ⟨SquareProperRepresentation.ofEmbedding f⟩⟩

/-- Square `τ`-representability over `FullRelAlgebra X` for some `X : Type`. -/
@[expose] def IsSquareRepresentable (τ : Signature) (M : Type u)
    [(reductLang τ).Structure M] : Prop :=
  ∃ X : Type, Nonempty (SquareProperRepresentation τ M X)

theorem isSquareRepresentable_iff {τ : Signature} {M : Type u} [(reductLang τ).Structure M] :
    IsSquareRepresentable τ M ↔ ∃ X : Type, Nonempty (M ↪[reductLang τ] FullRelAlgebra X) := by
  simp_rw [IsSquareRepresentable, nonempty_squareProperRepresentation_iff_embedding]

/-- Every square `τ`-representable structure is `τ`-representable. -/
theorem IsSquareRepresentable.isRepresentable {τ : Signature} {M : Type u}
    [(reductLang τ).Structure M] (h : IsSquareRepresentable τ M) :
    IsRepresentable τ M := by
  rcases isSquareRepresentable_iff.mp h with ⟨X, ⟨f⟩⟩
  exact isRepresentable_iff.mpr
    ⟨X, univSetoid X, ⟨(EquivRelAlgebra.univReductEquiv τ X).toEmbedding.comp f⟩⟩

/-! ### Section 4: Cayley Representations and FRP for `τ ⊆ {.id, .comp}` -/

/-- Right regular (Cayley) relation `{(x, x * a) | x ∈ N}` in `FullRelAlgebra N`. -/
@[expose] def cayleyRightRel {N : Type u} [Monoid N] (a : N) : FullRelAlgebra N :=
  FullRelAlgebra.ofSetRel {p : N × N | p.1 * a = p.2}

@[simp, grind =]
theorem mem_cayleyRightRel {N : Type u} [Monoid N] {a : N} {p : N × N} :
    p ∈ cayleyRightRel a ↔ p.1 * a = p.2 :=
  Iff.rfl

@[simp]
theorem cayleyRightRel_one (N : Type u) [Monoid N] :
    cayleyRightRel (1 : N) = 1 :=
  FullRelAlgebra.ext_mem fun ⟨_, _⟩ ↦ by simp

@[simp]
theorem cayleyRightRel_mul {N : Type u} [Monoid N] (a b : N) :
    cayleyRightRel (a * b) = cayleyRightRel a * cayleyRightRel b := by
  refine FullRelAlgebra.ext_mem fun ⟨x, z⟩ ↦ ?_
  simp only [mem_cayleyRightRel, FullRelAlgebra.mem_mul]
  exact ⟨fun h ↦ ⟨x * a, rfl, by rwa [mul_assoc]⟩,
    fun ⟨y, hy, hz⟩ ↦ by rw [← mul_assoc, hy, hz]⟩

theorem cayleyRightRel_injective (N : Type u) [Monoid N] :
    Function.Injective (cayleyRightRel : N → FullRelAlgebra N) := by
  intro a b hab
  have ha : ((1 : N), a) ∈ cayleyRightRel a := by simp
  rw [hab] at ha
  simpa using ha.symm

/-- Cayley semigroup representation `S → FullRelAlgebra (WithOne S)`. -/
@[expose] def cayleySemigroupRel {S : Type u} [Semigroup S] (a : S) : FullRelAlgebra (WithOne S) :=
  cayleyRightRel (a : WithOne S)

@[simp]
theorem cayleySemigroupRel_mul {S : Type u} [Semigroup S] (a b : S) :
    cayleySemigroupRel (a * b) = cayleySemigroupRel a * cayleySemigroupRel b := by
  rw [cayleySemigroupRel, WithOne.coe_mul, cayleyRightRel_mul, cayleySemigroupRel,
    cayleySemigroupRel]

theorem cayleySemigroupRel_injective (S : Type u) [Semigroup S] :
    Function.Injective (cayleySemigroupRel : S → FullRelAlgebra (WithOne S)) :=
  (cayleyRightRel_injective (WithOne S)).comp WithOne.coe_injective

/-- **Cayley's Finite Representation Theorem for Composition-Identity Reducts**: every reduct
signature `τ ⊆ {Op.id, Op.comp}` enjoys the Finite Representation Property. -/
theorem hasFiniteRepresentationProperty_of_subset_id_comp {τ : Signature}
    (hτ : τ ⊆ {Op.id, Op.comp}) : HasFiniteRepresentationProperty τ := by
  intro M _ hfinM hrep
  rcases isRepresentable_iff.mp hrep with ⟨X, s, ⟨e⟩⟩
  by_cases hcomp : Op.comp ∈ τ
  · let _ : Mul M := ⟨fun a b ↦ Language.Structure.funMap (Op.toReductFunc .comp hcomp) ![a, b]⟩
    have he_mul (a b : M) : e (a * b) = e a * e b :=
      (e.map_fun (Op.toReductFunc .comp hcomp) ![a, b]).trans (by simp)
    let semM : Semigroup M :=
      { mul_assoc := fun a b c ↦ e.injective <| by
          rw [he_mul, he_mul, mul_assoc, he_mul, he_mul] }
    by_cases hid : Op.id ∈ τ
    · let _ : One M := ⟨Language.Structure.funMap (Op.toReductFunc .id hid) default⟩
      have he_one : e 1 = 1 :=
        (e.map_fun (Op.toReductFunc .id hid) default).trans (by simp)
      let monM : Monoid M :=
        { semM with
          one_mul := fun a ↦ e.injective <| by rw [he_mul, he_one, one_mul]
          mul_one := fun a ↦ e.injective <| by rw [he_mul, he_one, mul_one] }
      let emb : M ↪[reductLang τ] FullRelAlgebra M :=
        { toFun := @cayleyRightRel M monM
          inj' := @cayleyRightRel_injective M monM
          map_fun' := fun {n} g xs ↦ by
            induction g using Op.casesReductFunc with
            | zero hop | top hop | compl hop | add hop | meet hop | conv hop =>
              exact absurd (hτ hop) (by decide)
            | id hop =>
              rw [funMap_reduct_id, Unique.eq_default xs]
              exact @cayleyRightRel_one M monM
            | comp hop =>
              have hxs : xs = ![xs 0, xs 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
              rw [funMap_reduct_comp, Function.comp_apply, Function.comp_apply]
              conv_lhs => rw [hxs]
              exact @cayleyRightRel_mul M monM (xs 0) (xs 1)
          map_rel' := fun r _ ↦ r.val.elim }
      exact isFinitelyRepresentable_of_embedding emb
    · let equivOpt : Option M ≃ WithOne M :=
        { toFun := fun o ↦ match o with | none => 1 | some a => (a : WithOne M)
          invFun := WithOne.recOneCoe none some
          left_inv := fun o ↦ by
            cases o with
            | none | some _ => rfl
          right_inv := fun w ↦ by
            induction w with
            | one | coe _ => rfl }
      let _ : Finite (WithOne M) := Finite.of_equiv (Option M) equivOpt
      let emb : M ↪[reductLang τ] FullRelAlgebra (WithOne M) :=
        { toFun := @cayleySemigroupRel M semM
          inj' := @cayleySemigroupRel_injective M semM
          map_fun' := fun {n} g xs ↦ by
            induction g using Op.casesReductFunc with
            | zero hop | top hop | compl hop | add hop | meet hop | conv hop =>
              exact absurd (hτ hop) (by decide)
            | id hop => exact (hid hop).elim
            | comp hop =>
              have hxs : xs = ![xs 0, xs 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
              rw [funMap_reduct_comp, Function.comp_apply, Function.comp_apply]
              conv_lhs => rw [hxs]
              exact @cayleySemigroupRel_mul M semM (xs 0) (xs 1)
          map_rel' := fun r _ ↦ r.val.elim }
      exact isFinitelyRepresentable_of_embedding emb
  · classical
    by_cases hid : Op.id ∈ τ
    · let oneM : M := Language.Structure.funMap (Op.toReductFunc .id hid) default
      let θ (m : M) : FullRelAlgebra (Option M) :=
        if m = oneM then 1 else FullRelAlgebra.ofSetRel {(none, some m)}
      have hθ_one : θ oneM = 1 := by simp [θ]
      have hθ_ne_one {m : M} (hm : m ≠ oneM) : θ m ≠ 1 := by
        intro h1
        have hmem : ((none : Option M), (none : Option M)) ∈ θ m :=
          h1.symm ▸ FullRelAlgebra.mem_one.mpr rfl
        simp [θ, hm] at hmem
      have hθ_inj : Function.Injective θ := by
        intro m₁ m₂ hm
        by_cases h₁ : m₁ = oneM
        · subst h₁
          rw [hθ_one] at hm
          by_contra h₂
          exact hθ_ne_one (Ne.symm h₂) hm.symm
        · by_cases h₂ : m₂ = oneM
          · subst h₂
            rw [hθ_one] at hm
            exact (hθ_ne_one h₁ hm).elim
          · have hmem : ((none : Option M), some m₁) ∈ θ m₁ := by simp [θ, h₁]
            rw [hm] at hmem
            simpa [θ, h₂] using hmem
      let emb : M ↪[reductLang τ] FullRelAlgebra (Option M) :=
        { toFun := θ
          inj' := hθ_inj
          map_fun' := fun {n} g xs ↦ by
            induction g using Op.casesReductFunc with
            | zero hop | top hop | compl hop | add hop | meet hop | conv hop =>
              exact absurd (hτ hop) (by decide)
            | id hop =>
              rw [funMap_reduct_id, Unique.eq_default xs]
              exact hθ_one
            | comp hop => exact (hcomp hop).elim
          map_rel' := fun r _ ↦ r.val.elim }
      exact isFinitelyRepresentable_of_embedding emb
    · let θ (m : M) : FullRelAlgebra (Option M) :=
        FullRelAlgebra.ofSetRel {(none, some m)}
      have hθ_inj : Function.Injective θ := by
        intro m₁ m₂ hm
        have hmem : ((none : Option M), some m₁) ∈ θ m₁ := by simp [θ]
        rw [hm] at hmem
        simpa [θ] using hmem
      let emb : M ↪[reductLang τ] FullRelAlgebra (Option M) :=
        { toFun := θ
          inj' := hθ_inj
          map_fun' := fun {n} g _ ↦ by
            induction g using Op.casesReductFunc with
            | zero hop | top hop | compl hop | add hop | meet hop | conv hop =>
              exact absurd (hτ hop) (by decide)
            | id hop => exact (hid hop).elim
            | comp hop => exact (hcomp hop).elim
          map_rel' := fun r _ ↦ r.val.elim }
      exact isFinitelyRepresentable_of_embedding emb

/-- Sharpness of generalized vs. square proper representations: `Bool × Bool` satisfies `1 = ⊤` and
therefore admits no *square* `{Op.top, Op.id}`-representation into `FullRelAlgebra X`. -/
theorem not_isSquareRepresentable_top_id_bool_prod :
    ¬ IsSquareRepresentable {Op.top, Op.id} (Bool × Bool) := by
  intro hrep
  rcases isSquareRepresentable_iff.mp hrep with ⟨X, ⟨e⟩⟩
  have htop : e ⊤ = ⊤ := map_top_of_top_mem e (by simp)
  have hone : e 1 = 1 := map_one_of_id_mem e (by simp)
  have h1top : (1 : FullRelAlgebra X) = ⊤ := by
    rw [← hone, ← htop]
    rfl
  have hsubX : Subsingleton X := ⟨fun x y ↦ by
    have hxy : (x, y) ∈ (1 : FullRelAlgebra X) :=
      h1top.symm ▸ FullRelAlgebra.mem_top.mpr trivial
    exact FullRelAlgebra.mem_one.mp hxy⟩
  have hcard : ∀ R : FullRelAlgebra X, R = ⊥ ∨ R = ⊤ := fun R ↦ by
    by_cases hne : ∃ p : X × X, p ∈ R
    · rcases hne with ⟨⟨x₀, y₀⟩, hp⟩
      refine Or.inr (FullRelAlgebra.ext_mem fun ⟨x, y⟩ ↦ ?_)
      simp only [FullRelAlgebra.mem_top, iff_true]
      rwa [Subsingleton.elim x x₀, Subsingleton.elim y y₀]
    · push Not at hne
      exact Or.inl (FullRelAlgebra.ext_mem fun p ↦ ⟨fun hp ↦ (hne p hp).elim, False.elim⟩)
  have hpair : ∀ x y : Bool × Bool, x ≠ y → e x = ⊥ → e y = ⊤ := by
    intro x y hne hx
    rcases hcard (e y) with hy | hy
    · exact absurd (e.injective (hx.trans hy.symm)) hne
    · exact hy
  rcases hcard (e (false, false)) with h00 | h00
  · have h10 : e (true, false) = ⊤ := hpair _ _ (by decide) h00
    have h01 : e (false, true) = ⊤ := hpair _ _ (by decide) h00
    exact absurd (e.injective (h10.trans h01.symm)) (by decide)
  · rcases hcard (e (true, false)) with h10 | h10
    · have h01 : e (false, true) = ⊤ := hpair _ _ (by decide) h10
      exact absurd (e.injective (h00.trans h01.symm)) (by decide)
    · exact absurd (e.injective (h00.trans h10.symm)) (by decide)

/-! ### Section 5: Šemrl's Finite Representation Property Conjecture -/

/-- **Šemrl's Finite Representation Property Conjecture** (Jaš Šemrl, *Finite Representation
Property for Relation Algebra Reducts*, `arXiv:2111.01213`, 2021): a Relation Algebra reduct
signature `τ ⊆ {0, 1, -, +, ·, 1', ˘, ;}` has the Finite Representation Property if and only if
`{-, ;} ⊈ τ` and `{·, ;} ⊈ τ`. -/
@[expose] def SemrlFRPConjecture : Prop :=
  ∀ τ : Signature,
    HasFiniteRepresentationProperty τ ↔
      ¬ ({Op.compl, Op.comp} ⊆ τ) ∧ ¬ ({Op.meet, Op.comp} ⊆ τ)

theorem semrlFRPConjecture_def :
    SemrlFRPConjecture ↔
      ∀ τ : Signature,
        HasFiniteRepresentationProperty τ ↔
          ¬ ({Op.compl, Op.comp} ⊆ τ) ∧ ¬ ({Op.meet, Op.comp} ⊆ τ) :=
  Iff.rfl

/-- Explicit characterization of `SemrlFRPConjecture`. -/
theorem semrlFRPConjecture_iff :
    SemrlFRPConjecture ↔
      ∀ τ : Signature,
        HasFiniteRepresentationProperty τ ↔
          (Op.compl ∉ τ ∨ Op.comp ∉ τ) ∧ (Op.meet ∉ τ ∨ Op.comp ∉ τ) := by
  simp only [SemrlFRPConjecture, Set.insert_subset_iff, Set.singleton_subset_iff, not_and_or]

/-- Unconditional verification of Šemrl's criterion on all composition-identity subsignatures
`τ ⊆ {Op.id, Op.comp}`. -/
theorem hasFiniteRepresentationProperty_iff_of_subset_id_comp {τ : Signature}
    (hτ : τ ⊆ {Op.id, Op.comp}) :
    HasFiniteRepresentationProperty τ ↔
      ¬ ({Op.compl, Op.comp} ⊆ τ) ∧ ¬ ({Op.meet, Op.comp} ⊆ τ) := by
  refine ⟨fun _ ↦ ⟨fun h ↦ absurd (hτ (h (Set.mem_insert Op.compl _))) (by decide),
    fun h ↦ absurd (hτ (h (Set.mem_insert Op.meet _))) (by decide)⟩,
    fun _ ↦ hasFiniteRepresentationProperty_of_subset_id_comp hτ⟩

end RelationAlgebra

end PaperLib

module

public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.Data.Fin.VecNotation

/-!
# Set-Valued Structures, Substructures, Free Amalgams, and Completions

Set-valued first-order structures for structural Ramsey theory and locally finite subclasses:
set-valued and partial interpretations, homomorphisms, embeddings, equivalences, substructures,
hulls, free amalgams, irreducibility, homomorphism-embeddings, and completions.

## Main declarations

- `PaperLib.FirstOrder.Language.SetValuedStructure`,
  `PaperLib.FirstOrder.Language.SetValuedStructure.svConst`,
  `PaperLib.FirstOrder.Language.SetValuedStructure.IsOrdinary`,
  `PaperLib.FirstOrder.Language.SetValuedStructure.IsPartial`,
  `PaperLib.FirstOrder.Language.Structure.toSetValuedStructure`,
  `PaperLib.FirstOrder.Language.SetValuedStructure.toStructure`,
  `PaperLib.FirstOrder.Language.LHom.reductSetValued`:
  set-valued, ordinary, and partial structures, conversions with `Structure`, and reducts.
- `PaperLib.FirstOrder.Language.SVHom`, `PaperLib.FirstOrder.Language.SVEmbedding`,
  `PaperLib.FirstOrder.Language.SVEquiv`,
  `PaperLib.FirstOrder.Language.Embedding.toSVEmbedding`,
  `PaperLib.FirstOrder.Language.svEmbeddingEquivEmbedding`:
  structure-preserving maps and ordinary embedding equivalence.
- `PaperLib.FirstOrder.Language.SVSubstructure`, `PaperLib.FirstOrder.Language.svHull`,
  `PaperLib.FirstOrder.Language.SVHullMem`,
  `PaperLib.FirstOrder.Language.IsSVFinitelyGenerated`,
  `PaperLib.FirstOrder.Language.IsSVLocallyFinite`:
  substructures (`CompleteLattice`), hulls, inductive closure, and finiteness.
- `PaperLib.FirstOrder.Language.SVSubstructure.IsFreeAmalgamOf`,
  `PaperLib.FirstOrder.Language.SetValuedStructure.IsIrreducible`,
  `PaperLib.FirstOrder.Language.SVSubstructure.IsIrreducible`,
  `PaperLib.FirstOrder.Language.SVHom.IsHomEmbedding`,
  `PaperLib.FirstOrder.Language.IsCompletion`: free amalgams,
  irreducibility criteria/invariance, homomorphism-embeddings, completions, and witnesses.
-/

public section

universe u v u' v' w w' w''

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-! ### Set-valued structures -/

section SetValuedStructure

/-- A set-valued `L`-structure on `M` interprets each `n`-ary function symbol as a set-valued map
`(Fin n → M) → Set M` (with constants interpreted as unique elements) and each `n`-ary relation
symbol as a subset `Set (Fin n → M)`. -/
@[ext]
class SetValuedStructure (L : Language.{u, v}) (M : Type w) where
  /-- Set-valued interpretation of function symbols. -/
  svFunMap : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → Set M := by exact fun {_} ↦ isEmptyElim
  /-- Set-valued interpretation of relation symbols as subsets of `Fin n → M`. -/
  svRelSet : ∀ {n : ℕ}, L.Relations n → Set (Fin n → M) := by exact fun {_} ↦ isEmptyElim
  /-- Every constant symbol (`0`-ary function symbol) denotes a unique element of `M`. -/
  const_unique : ∀ (c : L.Functions 0), ∃! x : M, x ∈ svFunMap c ![] := by exact isEmptyElim

namespace SetValuedStructure
variable {L : Language.{u, v}} {M : Type w} [SetValuedStructure L M]

/-- Relation interpretation predicate of a set-valued `L`-structure: `svRelMap r x` holds iff
`x ∈ svRelSet r`. -/
@[expose] def svRelMap {n : ℕ} (r : L.Relations n) (x : Fin n → M) : Prop :=
  x ∈ svRelSet r

/-- Membership in `svRelSet r` is equivalent to `svRelMap r`. -/
theorem mem_svRelSet_iff {n : ℕ} (r : L.Relations n) (x : Fin n → M) :
    x ∈ svRelSet r ↔ svRelMap r x := Iff.rfl

/-- The unique element of `M` interpreting a constant symbol `c : L.Functions 0`. -/
noncomputable def svConst (c : L.Functions 0) : M :=
  Classical.choose (const_unique (L := L) (M := M) c)

theorem svConst_mem (c : L.Functions 0) : svConst (L := L) (M := M) c ∈ svFunMap c ![] :=
  (Classical.choose_spec (const_unique (L := L) (M := M) c)).1

@[simp] theorem mem_svFunMap_zero_iff (c : L.Functions 0) (x : Fin 0 → M) (y : M) :
    y ∈ svFunMap c x ↔ y = svConst c := by
  have hx : x = ![] := Subsingleton.elim x ![]; subst hx
  exact ⟨(Classical.choose_spec (const_unique (L := L) (M := M) c)).2 y, (· ▸ svConst_mem c)⟩

theorem svFunMap_zero_eq (c : L.Functions 0) (x : Fin 0 → M) : svFunMap c x = {svConst c} :=
  Set.ext fun y ↦ mem_svFunMap_zero_iff c x y

section Predicates
variable (L M)
/-- A set-valued `L`-structure is ordinary if every function symbol takes a unique value. -/
@[expose] def IsOrdinary : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), ∃! y : M, y ∈ svFunMap f x

theorem isOrdinary_def : IsOrdinary L M =
    ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), ∃! y : M, y ∈ svFunMap f x := rfl

@[grind =] theorem isOrdinary_iff : IsOrdinary L M ↔
    ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), ∃! y : M, y ∈ svFunMap f x := Iff.rfl

/-- A set-valued `L`-structure is partial if every function symbol takes at most one value. -/
@[expose] def IsPartial : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (svFunMap f x).Subsingleton

theorem isPartial_def : IsPartial L M =
    ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (svFunMap f x).Subsingleton := rfl

@[grind =] theorem isPartial_iff : IsPartial L M ↔
    ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (svFunMap f x).Subsingleton := Iff.rfl
end Predicates

/-- Every ordinary set-valued structure is partial. -/
theorem IsOrdinary.isPartial (h : IsOrdinary L M) : IsPartial L M := fun f x y hy z hz ↦ by
  obtain ⟨_, _, hw⟩ := h f x; exact (hw y hy).trans (hw z hz).symm

/-- Convert an ordinary set-valued `L`-structure on `M` into a Mathlib `L.Structure M`. -/
@[expose, instance_reducible] noncomputable def toStructure (h : IsOrdinary L M) : L.Structure M :=
  ⟨fun f x ↦ Classical.choose (h f x), fun r x ↦ svRelMap r x⟩

theorem toStructure_funMap_mem (h : IsOrdinary L M) {n : ℕ} (f : L.Functions n) (x : Fin n → M) :
    @Structure.funMap L M (toStructure h) n f x ∈ svFunMap f x := (Classical.choose_spec (h f x)).1

theorem mem_svFunMap_iff_eq_toStructure (h : IsOrdinary L M) {n : ℕ} (f : L.Functions n)
    (x : Fin n → M) (y : M) :
    y ∈ svFunMap f x ↔ y = @Structure.funMap L M (toStructure h) n f x :=
  ⟨(Classical.choose_spec (h f x)).2 y, (· ▸ toStructure_funMap_mem h f x)⟩

@[simp] theorem toStructure_relMap (h : IsOrdinary L M) {n : ℕ} (r : L.Relations n)
    (x : Fin n → M) : @Structure.RelMap L M (toStructure h) n r x ↔ svRelMap r x := Iff.rfl
end SetValuedStructure

section OrdinaryConversion
variable {L : Language.{u, v}} {M : Type w}
/-- Canonical conversion of an ordinary `L.Structure M` into a `SetValuedStructure L M`. -/
@[expose, instance_reducible] def Structure.toSetValuedStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : SetValuedStructure L M :=
  ⟨fun f x ↦ {_root_.FirstOrder.Language.Structure.funMap f x},
    fun r ↦ {x | _root_.FirstOrder.Language.Structure.RelMap r x},
    fun c ↦ ⟨_root_.FirstOrder.Language.Structure.funMap c ![], rfl, fun _ h ↦ h⟩⟩

@[simp] theorem Structure.toSetValuedStructure_svFunMap [L.Structure M] {n : ℕ} (f : L.Functions n)
    (x : Fin n → M) :
    @SetValuedStructure.svFunMap L M (Structure.toSetValuedStructure L M) n f x =
      {_root_.FirstOrder.Language.Structure.funMap f x} := rfl

@[simp] theorem Structure.toSetValuedStructure_svRelMap [L.Structure M] {n : ℕ} (r : L.Relations n)
    (x : Fin n → M) :
    @SetValuedStructure.svRelMap L M (Structure.toSetValuedStructure L M) n r x ↔
      _root_.FirstOrder.Language.Structure.RelMap r x := Iff.rfl

@[simp] theorem Structure.toSetValuedStructure_svConst [L.Structure M] (c : L.Functions 0) :
    @SetValuedStructure.svConst L M (Structure.toSetValuedStructure L M) c =
      _root_.FirstOrder.Language.Structure.funMap c ![] := by
  let _ := Structure.toSetValuedStructure L M
  exact ((SetValuedStructure.mem_svFunMap_zero_iff c ![]
    (_root_.FirstOrder.Language.Structure.funMap c ![])).mp rfl).symm

/-- The set-valued structure associated to any ordinary `L.Structure` is ordinary. -/
theorem Structure.isOrdinary_toSetValuedStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : @SetValuedStructure.IsOrdinary L M (Structure.toSetValuedStructure L M) :=
  fun _ x ↦ ⟨_root_.FirstOrder.Language.Structure.funMap _ x, rfl, fun _ h ↦ h⟩

/-- The set-valued structure associated to any ordinary `L.Structure` is partial. -/
theorem Structure.isPartial_toSetValuedStructure (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : @SetValuedStructure.IsPartial L M (Structure.toSetValuedStructure L M) :=
  @SetValuedStructure.IsOrdinary.isPartial L M (Structure.toSetValuedStructure L M)
    (Structure.isOrdinary_toSetValuedStructure L M)

@[simp] theorem SetValuedStructure.toSetValuedStructure_toStructure [inst : SetValuedStructure L M]
    (h : SetValuedStructure.IsOrdinary L M) :
    @Structure.toSetValuedStructure L M (SetValuedStructure.toStructure h) = inst := by
  ext _ f x y; · exact (SetValuedStructure.mem_svFunMap_iff_eq_toStructure h f x y).symm
  · rfl

@[simp] theorem SetValuedStructure.toStructure_toSetValuedStructure [inst : L.Structure M] :
    @SetValuedStructure.toStructure L M (Structure.toSetValuedStructure L M)
      (Structure.isOrdinary_toSetValuedStructure L M) = inst := by
  ext n f x
  · let _ := Structure.toSetValuedStructure L M
    exact SetValuedStructure.toStructure_funMap_mem
      (Structure.isOrdinary_toSetValuedStructure L M) f x
  · rfl
end OrdinaryConversion

section Reduct
variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} {M : Type w} [SetValuedStructure L₂ M]
variable (M) in
/-- Pull back a set-valued `L₂`-structure along a language homomorphism `φ : L₁ →ᴸ L₂`. -/
@[expose, instance_reducible] def LHom.reductSetValued (φ : L₁ →ᴸ L₂) : SetValuedStructure L₁ M :=
  ⟨fun f x ↦ SetValuedStructure.svFunMap (φ.onFunction f) x,
    fun r ↦ SetValuedStructure.svRelSet (φ.onRelation r),
    fun c ↦ SetValuedStructure.const_unique (φ.onFunction c)⟩

@[simp] theorem LHom.reductSetValued_svFunMap (φ : L₁ →ᴸ L₂) {n : ℕ} (f : L₁.Functions n)
    (x : Fin n → M) : @SetValuedStructure.svFunMap L₁ M (LHom.reductSetValued M φ) n f x =
      SetValuedStructure.svFunMap (φ.onFunction f) x := rfl

@[simp] theorem LHom.reductSetValued_svRelMap (φ : L₁ →ᴸ L₂) {n : ℕ} (r : L₁.Relations n)
    (x : Fin n → M) : @SetValuedStructure.svRelMap L₁ M (LHom.reductSetValued M φ) n r x ↔
      SetValuedStructure.svRelMap (φ.onRelation r) x := Iff.rfl

@[simp] theorem LHom.reductSetValued_svConst (φ : L₁ →ᴸ L₂) (c : L₁.Functions 0) :
    @SetValuedStructure.svConst L₁ M (LHom.reductSetValued M φ) c =
      SetValuedStructure.svConst (φ.onFunction c) := by
  let _ := LHom.reductSetValued M φ
  exact (SetValuedStructure.mem_svFunMap_zero_iff (φ.onFunction c) ![] _).mp
    (SetValuedStructure.svConst_mem (L := L₁) (M := M) c)

/-- Reducts of ordinary set-valued structures remain ordinary. -/
theorem LHom.isOrdinary_reductSetValued (φ : L₁ →ᴸ L₂) (h : SetValuedStructure.IsOrdinary L₂ M) :
    @SetValuedStructure.IsOrdinary L₁ M (LHom.reductSetValued M φ) :=
  fun f x ↦ h (φ.onFunction f) x

/-- Reducts of partial set-valued structures remain partial. -/
theorem LHom.isPartial_reductSetValued (φ : L₁ →ᴸ L₂) (h : SetValuedStructure.IsPartial L₂ M) :
    @SetValuedStructure.IsPartial L₁ M (LHom.reductSetValued M φ) :=
  fun f x ↦ h (φ.onFunction f) x
end Reduct
end SetValuedStructure

/-! ### Structure-preserving maps -/

section Morphisms
open SetValuedStructure

/-- A homomorphism of set-valued `L`-structures preserves relations forward and maps set-valued
function images into target function values. -/
structure SVHom (L : Language.{u, v}) (M : Type w) (N : Type w')
    [SetValuedStructure L M] [SetValuedStructure L N] where
  /-- The underlying map on carriers. -/
  toFun : M → N
  /-- Forward preservation of relations. -/
  map_rel' : ∀ {n : ℕ} (R : L.Relations n) {x : Fin n → M},
    svRelMap R x → svRelMap R (toFun ∘ x) := by intros; trivial
  /-- Forward inclusion of set-valued function images. -/
  map_fun' : ∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M),
    toFun '' svFunMap F x ⊆ svFunMap F (toFun ∘ x) := by intros; trivial

@[inherit_doc] scoped[PaperLib.FirstOrder] notation:25 A " →ˢᵛ[" L "] " B =>
  PaperLib.FirstOrder.Language.SVHom L A B

/-- An embedding of set-valued `L`-structures is an injective map preserving and reflecting all
relations and preserving exact images of all set-valued function symbols. -/
structure SVEmbedding (L : Language.{u, v}) (M : Type w) (N : Type w')
    [SetValuedStructure L M] [SetValuedStructure L N] extends M ↪ N where
  /-- Preservation and reflection of relations. -/
  map_rel_iff' : ∀ {n : ℕ} (R : L.Relations n) {x : Fin n → M},
    svRelMap R (toFun ∘ x) ↔ svRelMap R x := by intros; trivial
  /-- Exact preservation of set-valued function images. -/
  map_fun_image' : ∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M),
    toFun '' svFunMap F x = svFunMap F (toFun ∘ x) := by intros; trivial

@[inherit_doc] scoped[PaperLib.FirstOrder] notation:25 A " ↪ˢᵛ[" L "] " B =>
  PaperLib.FirstOrder.Language.SVEmbedding L A B

/-- An isomorphism of set-valued `L`-structures is a bijection preserving and reflecting all
relations and preserving exact images of all set-valued function symbols. -/
structure SVEquiv (L : Language.{u, v}) (M : Type w) (N : Type w')
    [SetValuedStructure L M] [SetValuedStructure L N] extends M ≃ N where
  /-- Preservation and reflection of relations. -/
  map_rel_iff' : ∀ {n : ℕ} (R : L.Relations n) {x : Fin n → M},
    svRelMap R (toFun ∘ x) ↔ svRelMap R x := by intros; trivial
  /-- Exact preservation of set-valued function images. -/
  map_fun_image' : ∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M),
    toFun '' svFunMap F x = svFunMap F (toFun ∘ x) := by intros; trivial

@[inherit_doc] scoped[PaperLib.FirstOrder] notation:25 A " ≃ˢᵛ[" L "] " B =>
  PaperLib.FirstOrder.Language.SVEquiv L A B

namespace SVHom
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''} {Q : Type*}
variable [SetValuedStructure L M] [SetValuedStructure L N]
variable [SetValuedStructure L P] [SetValuedStructure L Q]

instance instFunLike : FunLike (M →ˢᵛ[L] N) M N :=
  ⟨SVHom.toFun, fun f g h ↦ by cases f; cases g; cases h; rfl⟩

@[simp] theorem toFun_eq_coe (f : M →ˢᵛ[L] N) : f.toFun = (f : M → N) := rfl

@[ext] theorem ext {f g : M →ˢᵛ[L] N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

theorem map_rel (f : M →ˢᵛ[L] N) {n : ℕ} (R : L.Relations n) {x : Fin n → M}
    (hx : svRelMap R x) : svRelMap R (f ∘ x) := f.map_rel' R hx

theorem map_fun (f : M →ˢᵛ[L] N) {n : ℕ} (F : L.Functions n) (x : Fin n → M) :
    f '' svFunMap F x ⊆ svFunMap F (f ∘ x) := f.map_fun' F x

theorem map_fun_mem (f : M →ˢᵛ[L] N) {n : ℕ} (F : L.Functions n) {x : Fin n → M} {y : M}
    (hy : y ∈ svFunMap F x) : f y ∈ svFunMap F (f ∘ x) := f.map_fun F x ⟨y, hy, rfl⟩

@[simp] theorem map_svConst (f : M →ˢᵛ[L] N) (c : L.Functions 0) : f (svConst c) = svConst c :=
  (mem_svFunMap_zero_iff c (f ∘ ![]) (f (svConst c))).mp (f.map_fun_mem c (svConst_mem c))

variable (L M) in
/-- The identity homomorphism of a set-valued `L`-structure. -/
@[expose, refl] def id : M →ˢᵛ[L] M :=
  ⟨_root_.id, fun _ _ h ↦ h, fun _ _ ↦ (Set.image_id _).subset⟩

instance instInhabited : Inhabited (M →ˢᵛ[L] M) := ⟨id L M⟩

@[simp] theorem id_apply (x : M) : id L M x = x := rfl

/-- Composition of homomorphisms of set-valued `L`-structures. -/
@[expose, trans] def comp (g : N →ˢᵛ[L] P) (f : M →ˢᵛ[L] N) : M →ˢᵛ[L] P :=
  ⟨g ∘ f, fun R _ h ↦ g.map_rel R (f.map_rel R h), fun F x ↦ by
    rw [Set.image_comp]; exact (Set.image_mono (f.map_fun F x)).trans (g.map_fun F (f ∘ x))⟩

@[simp] theorem comp_apply (g : N →ˢᵛ[L] P) (f : M →ˢᵛ[L] N) (x : M) : g.comp f x = g (f x) := rfl

theorem comp_assoc (f : M →ˢᵛ[L] N) (g : N →ˢᵛ[L] P) (h : P →ˢᵛ[L] Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : M →ˢᵛ[L] N) : f.comp (id L M) = f := rfl

@[simp] theorem id_comp (f : M →ˢᵛ[L] N) : (id L N).comp f = f := rfl
end SVHom

namespace SVEmbedding
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''} {Q : Type*}
variable [SetValuedStructure L M] [SetValuedStructure L N]
variable [SetValuedStructure L P] [SetValuedStructure L Q]

instance instFunLike : FunLike (M ↪ˢᵛ[L] N) M N :=
  ⟨fun f ↦ f.toFun, fun f g h ↦ by cases f; cases g; congr; exact DFunLike.coe_injective h⟩

instance instEmbeddingLike : EmbeddingLike (M ↪ˢᵛ[L] N) M N :=
  ⟨fun f ↦ f.toEmbedding.injective⟩

@[ext] theorem ext {f g : M ↪ˢᵛ[L] N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

theorem injective (e : M ↪ˢᵛ[L] N) : Function.Injective e := e.toEmbedding.injective

@[simp] theorem map_rel_iff (e : M ↪ˢᵛ[L] N) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    svRelMap R (e ∘ x) ↔ svRelMap R x := e.map_rel_iff' R

@[simp] theorem map_fun_image (e : M ↪ˢᵛ[L] N) {n : ℕ} (F : L.Functions n) (x : Fin n → M) :
    e '' svFunMap F x = svFunMap F (e ∘ x) := e.map_fun_image' F x

theorem mem_svFunMap_iff (e : M ↪ˢᵛ[L] N) {n : ℕ} (F : L.Functions n) (x : Fin n → M) (y : M) :
    e y ∈ svFunMap F (e ∘ x) ↔ y ∈ svFunMap F x := by
  rw [← e.map_fun_image F x]; exact e.injective.mem_set_image

/-- Every embedding of set-valued structures is a homomorphism. -/
@[expose] def toSVHom (e : M ↪ˢᵛ[L] N) : M →ˢᵛ[L] N :=
  ⟨e, fun R _ h ↦ (e.map_rel_iff R _).mpr h, fun F x ↦ (e.map_fun_image F x).subset⟩

@[simp] theorem coe_toSVHom (e : M ↪ˢᵛ[L] N) : (e.toSVHom : M → N) = e := rfl

theorem toSVHom_injective : Function.Injective (toSVHom : (M ↪ˢᵛ[L] N) → M →ˢᵛ[L] N) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[simp] theorem map_svConst (e : M ↪ˢᵛ[L] N) (c : L.Functions 0) : e (svConst c) = svConst c :=
  e.toSVHom.map_svConst c

variable (L M) in
/-- The identity embedding of a set-valued `L`-structure. -/
@[expose, refl] def refl : M ↪ˢᵛ[L] M :=
  ⟨Function.Embedding.refl M, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Set.image_id _⟩

instance instInhabited : Inhabited (M ↪ˢᵛ[L] M) := ⟨refl L M⟩

@[simp] theorem refl_apply (x : M) : refl L M x = x := rfl

/-- Composition of embeddings of set-valued `L`-structures. -/
@[expose, trans] def comp (g : N ↪ˢᵛ[L] P) (f : M ↪ˢᵛ[L] N) : M ↪ˢᵛ[L] P :=
  ⟨f.toEmbedding.trans g.toEmbedding,
    fun R x ↦ by change svRelMap R (g ∘ f ∘ x) ↔ _; rw [g.map_rel_iff, f.map_rel_iff],
    fun F x ↦ by
      change (g ∘ f) '' _ = svFunMap F (g ∘ f ∘ x)
      rw [Set.image_comp, f.map_fun_image, g.map_fun_image]⟩

@[simp] theorem comp_apply (g : N ↪ˢᵛ[L] P) (f : M ↪ˢᵛ[L] N) (x : M) : g.comp f x = g (f x) := rfl

theorem comp_assoc (f : M ↪ˢᵛ[L] N) (g : N ↪ˢᵛ[L] P) (h : P ↪ˢᵛ[L] Q) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_refl (f : M ↪ˢᵛ[L] N) : f.comp (refl L M) = f := ext fun _ ↦ rfl

@[simp] theorem refl_comp (f : M ↪ˢᵛ[L] N) : (refl L N).comp f = f := ext fun _ ↦ rfl

@[simp] theorem comp_toSVHom (g : N ↪ˢᵛ[L] P) (f : M ↪ˢᵛ[L] N) :
    (g.comp f).toSVHom = g.toSVHom.comp f.toSVHom := rfl

@[simp] theorem refl_toSVHom : (refl L M).toSVHom = SVHom.id L M := rfl
end SVEmbedding

section EmbeddingBridge
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Convert an ordinary embedding `M ↪[L] N` to a set-valued embedding on singleton structures. -/
@[expose] def Embedding.toSVEmbedding (e : M ↪[L] N) :
    @SVEmbedding L M N (Structure.toSetValuedStructure L M) (Structure.toSetValuedStructure L N) :=
  @SVEmbedding.mk L M N (Structure.toSetValuedStructure L M) (Structure.toSetValuedStructure L N)
    e.toEmbedding (fun R _ ↦ e.map_rel R _) fun F x ↦ by
      change e '' {_root_.FirstOrder.Language.Structure.funMap F x} =
        {_root_.FirstOrder.Language.Structure.funMap F (e ∘ x)}
      rw [Set.image_singleton, e.map_fun]

@[simp] theorem Embedding.toSVEmbedding_apply (e : M ↪[L] N) (x : M) :
    (@SVEmbedding.toEmbedding L M N (Structure.toSetValuedStructure L M)
      (Structure.toSetValuedStructure L N) (Embedding.toSVEmbedding e)) x = e x := rfl

/-- Canonical equivalence between set-valued embeddings on singleton-valued ordinary structures and
ordinary Mathlib `FirstOrder.Language.Embedding`s. -/
@[expose] def svEmbeddingEquivEmbedding :
    (@SVEmbedding L M N (Structure.toSetValuedStructure L M)
      (Structure.toSetValuedStructure L N)) ≃ (M ↪[L] N) :=
  let _ := Structure.toSetValuedStructure L M; let _ := Structure.toSetValuedStructure L N
  ⟨fun e ↦ ⟨e.toEmbedding, fun F x ↦ by
      have h := e.map_fun_image' F x
      change e '' {_root_.FirstOrder.Language.Structure.funMap F x} =
        {_root_.FirstOrder.Language.Structure.funMap F (e ∘ x)} at h
      rw [Set.image_singleton] at h; exact Set.singleton_eq_singleton_iff.mp h,
      fun R _ ↦ e.map_rel_iff' R⟩,
    Embedding.toSVEmbedding, fun _ ↦ SVEmbedding.ext fun _ ↦ rfl,
    fun _ ↦ _root_.FirstOrder.Language.Embedding.ext fun _ ↦ rfl⟩

@[simp] theorem svEmbeddingEquivEmbedding_apply
    (e : @SVEmbedding L M N (Structure.toSetValuedStructure L M)
      (Structure.toSetValuedStructure L N)) (x : M) : svEmbeddingEquivEmbedding e x =
    (@SVEmbedding.toEmbedding L M N (Structure.toSetValuedStructure L M)
      (Structure.toSetValuedStructure L N) e) x := rfl

@[simp] theorem svEmbeddingEquivEmbedding_symm_apply (e : M ↪[L] N) (x : M) :
    (@SVEmbedding.toEmbedding L M N (Structure.toSetValuedStructure L M)
      (Structure.toSetValuedStructure L N) (svEmbeddingEquivEmbedding.symm e)) x = e x := rfl
end EmbeddingBridge

namespace SVEquiv
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [SetValuedStructure L M] [SetValuedStructure L N] [SetValuedStructure L P]

instance instEquivLike : EquivLike (M ≃ˢᵛ[L] N) M N :=
  ⟨fun f ↦ f.toFun, fun f ↦ f.invFun, fun f ↦ f.left_inv, fun f ↦ f.right_inv,
    fun f g h₁ _ ↦ by cases f; cases g; congr; exact DFunLike.coe_injective h₁⟩

@[ext] theorem ext {f g : M ≃ˢᵛ[L] N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_rel_iff (e : M ≃ˢᵛ[L] N) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    svRelMap R (e ∘ x) ↔ svRelMap R x := e.map_rel_iff' R

@[simp] theorem map_fun_image (e : M ≃ˢᵛ[L] N) {n : ℕ} (F : L.Functions n) (x : Fin n → M) :
    e '' svFunMap F x = svFunMap F (e ∘ x) := e.map_fun_image' F x

/-- View an equivalence of set-valued structures as an embedding. -/
@[expose] def toSVEmbedding (e : M ≃ˢᵛ[L] N) : M ↪ˢᵛ[L] N :=
  ⟨e.toEquiv.toEmbedding, fun R _ ↦ e.map_rel_iff R _, fun F x ↦ e.map_fun_image F x⟩

@[simp] theorem coe_toSVEmbedding (e : M ≃ˢᵛ[L] N) : (e.toSVEmbedding : M → N) = e := rfl

/-- View an equivalence of set-valued structures as a homomorphism. -/
@[expose] def toSVHom (e : M ≃ˢᵛ[L] N) : M →ˢᵛ[L] N := e.toSVEmbedding.toSVHom

@[simp] theorem coe_toSVHom (e : M ≃ˢᵛ[L] N) : (e.toSVHom : M → N) = e := rfl

@[simp] theorem map_svConst (e : M ≃ˢᵛ[L] N) (c : L.Functions 0) : e (svConst c) = svConst c :=
  e.toSVHom.map_svConst c

variable (L M) in
/-- The identity equivalence of a set-valued `L`-structure. -/
@[expose, refl] def refl : M ≃ˢᵛ[L] M :=
  ⟨_root_.Equiv.refl M, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Set.image_id _⟩

instance instInhabited : Inhabited (M ≃ˢᵛ[L] M) := ⟨refl L M⟩

@[simp] theorem refl_apply (x : M) : refl L M x = x := rfl

/-- The inverse of an equivalence of set-valued `L`-structures. -/
@[expose, symm] def symm (e : M ≃ˢᵛ[L] N) : N ≃ˢᵛ[L] M :=
  ⟨e.toEquiv.symm, fun R x ↦ by
    have h := (e.map_rel_iff R (e.toEquiv.symm ∘ x)).symm
    have hc : (e : M → N) ∘ e.toEquiv.symm ∘ x = x := funext fun _ ↦ e.toEquiv.apply_symm_apply _
    rwa [hc] at h,
  fun F x ↦ by
    have h := e.map_fun_image F (e.toEquiv.symm ∘ x)
    have hc : (e : M → N) ∘ e.toEquiv.symm ∘ x = x := funext fun _ ↦ e.toEquiv.apply_symm_apply _
    rw [hc] at h
    change e.toEquiv.symm '' svFunMap F x = _; rw [← h, ← Set.image_comp]
    exact (show e.toEquiv.symm ∘ (e : M → N) = _root_.id from
      funext e.toEquiv.symm_apply_apply).symm ▸ Set.image_id _⟩

@[simp] theorem symm_symm (e : M ≃ˢᵛ[L] N) : e.symm.symm = e := rfl

@[simp] theorem apply_symm_apply (e : M ≃ˢᵛ[L] N) (y : N) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem symm_apply_apply (e : M ≃ˢᵛ[L] N) (x : M) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Composition (transitivity) of equivalences of set-valued `L`-structures. -/
@[expose, trans] def trans (e₁ : M ≃ˢᵛ[L] N) (e₂ : N ≃ˢᵛ[L] P) : M ≃ˢᵛ[L] P :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
    fun R x ↦ by change svRelMap R (e₂ ∘ e₁ ∘ x) ↔ _; rw [e₂.map_rel_iff, e₁.map_rel_iff],
    fun F x ↦ by
      change (e₂ ∘ e₁) '' _ = svFunMap F (e₂ ∘ e₁ ∘ x)
      rw [Set.image_comp, e₁.map_fun_image, e₂.map_fun_image]⟩

@[simp] theorem trans_apply (e₁ : M ≃ˢᵛ[L] N) (e₂ : N ≃ˢᵛ[L] P) (x : M) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem refl_trans (e : M ≃ˢᵛ[L] N) : (refl L M).trans e = e := ext fun _ ↦ rfl

@[simp] theorem trans_refl (e : M ≃ˢᵛ[L] N) : e.trans (refl L N) = e := ext fun _ ↦ rfl

@[simp] theorem symm_trans_self (e : M ≃ˢᵛ[L] N) : e.symm.trans e = refl L N :=
  ext fun y ↦ e.apply_symm_apply y

@[simp] theorem self_trans_symm (e : M ≃ˢᵛ[L] N) : e.trans e.symm = refl L M :=
  ext fun x ↦ e.symm_apply_apply x
end SVEquiv

end Morphisms

/-! ### Substructures and hulls -/

section Substructures
open SetValuedStructure

/-- A substructure of a set-valued `L`-structure `M` is a subset closed under every set-valued
function symbol of `L`. -/
structure SVSubstructure (L : Language.{u, v}) (M : Type w) [SetValuedStructure L M] where
  /-- The underlying carrier set of the substructure. -/
  carrier : Set M
  /-- Closure under all set-valued function symbols of `L`. -/
  fun_closed : ∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M),
    (∀ i, x i ∈ carrier) → svFunMap F x ⊆ carrier

namespace SVSubstructure
variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [SetValuedStructure L M] [SetValuedStructure L N]
attribute [coe] SVSubstructure.carrier

instance instSetLike : SetLike (SVSubstructure L M) M :=
  ⟨SVSubstructure.carrier, fun S T h ↦ by cases S; cases T; congr⟩

instance instPartialOrder : PartialOrder (SVSubstructure L M) :=
  .ofSetLike (SVSubstructure L M)

@[simp] theorem mem_carrier {S : SVSubstructure L M} {x : M} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[ext] theorem ext {S T : SVSubstructure L M} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

theorem svConst_mem (S : SVSubstructure L M) (c : L.Functions 0) : svConst c ∈ S :=
  S.fun_closed c ![] finZeroElim (SetValuedStructure.svConst_mem c)

instance instTop : Top (SVSubstructure L M) :=
  ⟨⟨Set.univ, fun _ _ _ _ _ ↦ Set.mem_univ _⟩⟩

instance instInhabited : Inhabited (SVSubstructure L M) := ⟨⊤⟩

@[simp] theorem mem_top (x : M) : x ∈ (⊤ : SVSubstructure L M) := Set.mem_univ x

@[simp] theorem coe_top : ((⊤ : SVSubstructure L M) : Set M) = Set.univ := rfl

instance instMin : Min (SVSubstructure L M) :=
  ⟨fun S₁ S₂ ↦ ⟨(S₁ : Set M) ∩ (S₂ : Set M), fun F x hx ↦
    Set.subset_inter (S₁.fun_closed F x fun i ↦ (hx i).1) (S₂.fun_closed F x fun i ↦ (hx i).2)⟩⟩

@[simp] theorem coe_inf (S₁ S₂ : SVSubstructure L M) :
    ((S₁ ⊓ S₂ : SVSubstructure L M) : Set M) = (S₁ : Set M) ∩ (S₂ : Set M) := rfl

@[simp] theorem mem_inf {S₁ S₂ : SVSubstructure L M} {x : M} : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ :=
  Iff.rfl

instance instInfSet : InfSet (SVSubstructure L M) :=
  ⟨fun s ↦ ⟨⋂ t ∈ s, (t : Set M), fun F x hx _ hy ↦ Set.mem_iInter₂.mpr fun t ht ↦
    t.fun_closed F x (fun i ↦ Set.mem_iInter₂.mp (hx i) t ht) hy⟩⟩

@[simp, norm_cast] theorem coe_sInf (s : Set (SVSubstructure L M)) :
    ((sInf s : SVSubstructure L M) : Set M) = ⋂ t ∈ s, (t : Set M) := rfl

theorem mem_sInf {s : Set (SVSubstructure L M)} {x : M} : x ∈ sInf s ↔ ∀ t ∈ s, x ∈ t :=
  Set.mem_iInter₂

theorem mem_iInf {ι : Sort*} {S : ι → SVSubstructure L M} {x : M} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} {S : ι → SVSubstructure L M} :
    ((⨅ i, S i : SVSubstructure L M) : Set M) = ⋂ i, (S i : Set M) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Substructures of a set-valued `L`-structure form a `CompleteLattice`. -/
instance instCompleteLattice : CompleteLattice (SVSubstructure L M) :=
  { completeLatticeOfInf (SVSubstructure L M) fun _ ↦ IsGLB.of_image
      (fun {S T : SVSubstructure L M} ↦ show (S : Set M) ≤ T ↔ S ≤ T from SetLike.coe_subset_coe)
      isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), top := ⊤, le_top := fun _ x _ ↦ mem_top x,
    inf := (· ⊓ ·), sInf := InfSet.sInf, le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Every substructure inherits a canonical set-valued `L`-structure. -/
instance inducedSetValuedStructure {S : SVSubstructure L M} : SetValuedStructure L S :=
  ⟨fun F x ↦ ((↑) : S → M) ⁻¹' svFunMap F (fun i ↦ (x i : M)),
    fun R ↦ {x | svRelMap R (fun i ↦ (x i : M))},
    fun c ↦ ⟨⟨svConst c, S.svConst_mem c⟩, (mem_svFunMap_zero_iff c _ _).mpr rfl,
      fun y hy ↦ Subtype.ext ((mem_svFunMap_zero_iff c _ (y : M)).mp hy)⟩⟩

@[simp] theorem mem_svFunMap_subtype_iff {S : SVSubstructure L M} {n : ℕ} (F : L.Functions n)
    (x : Fin n → S) (y : S) :
    y ∈ svFunMap F x ↔ (y : M) ∈ svFunMap F (fun i ↦ (x i : M)) := Iff.rfl

@[simp] theorem svRelMap_subtype_iff {S : SVSubstructure L M} {n : ℕ} (R : L.Relations n)
    (x : Fin n → S) : svRelMap R x ↔ svRelMap R (fun i ↦ (x i : M)) := Iff.rfl

/-- The canonical embedding of a substructure into its ambient set-valued structure. -/
@[expose] def subtype (S : SVSubstructure L M) : S ↪ˢᵛ[L] M :=
  ⟨Function.Embedding.subtype (· ∈ S), fun _ _ ↦ Iff.rfl, fun F x ↦ by
    change ((↑) : S → M) '' (((↑) : S → M) ⁻¹' svFunMap F (fun i ↦ (x i : M))) =
      svFunMap F (fun i ↦ (x i : M))
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact S.fun_closed F (fun i ↦ (x i : M)) (fun i ↦ (x i).property)⟩

@[simp] theorem subtype_apply (S : SVSubstructure L M) (x : S) : S.subtype x = x := rfl

@[simp] theorem coe_subtype (S : SVSubstructure L M) : (S.subtype : S → M) = (↑) := rfl

/-- The canonical inclusion embedding between nested substructures `S ≤ T`. -/
@[expose] def inclusion {S T : SVSubstructure L M} (h : S ≤ T) : S ↪ˢᵛ[L] T :=
  ⟨⟨Set.inclusion h, Set.inclusion_injective h⟩, fun _ _ ↦ Iff.rfl, fun F x ↦ Set.ext fun y ↦
    ⟨by rintro ⟨_, hz, rfl⟩; exact hz, fun hy ↦
      ⟨⟨(y : M), S.fun_closed F (fun i ↦ (x i : M)) (fun i ↦ (x i).property) hy⟩, hy,
        Subtype.ext rfl⟩⟩⟩

@[simp] theorem inclusion_apply {S T : SVSubstructure L M} (h : S ≤ T) (x : S) :
    (inclusion h x : M) = x := rfl

@[simp] theorem subtype_comp_inclusion {S T : SVSubstructure L M} (h : S ≤ T) :
    T.subtype.comp (inclusion h) = S.subtype := SVEmbedding.ext fun _ ↦ rfl

/-- The canonical equivalence between the top substructure `⊤` and the ambient structure `M`. -/
@[expose] def topEquiv : (⊤ : SVSubstructure L M) ≃ˢᵛ[L] M :=
  ⟨_root_.Equiv.Set.univ M, fun _ _ ↦ Iff.rfl, fun F x ↦ by
    change ((↑) : (⊤ : SVSubstructure L M) → M) ''
      (((↑) : (⊤ : SVSubstructure L M) → M) ⁻¹' svFunMap F (fun i ↦ (x i : M))) =
      svFunMap F (fun i ↦ (x i : M))
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact Set.subset_univ _⟩

@[simp] theorem topEquiv_apply (x : (⊤ : SVSubstructure L M)) : topEquiv x = x := rfl

@[simp] theorem topEquiv_symm_apply (x : M) : ((topEquiv (L := L)).symm x : M) = x := rfl

/-- The preimage of a substructure along a homomorphism of set-valued structures. -/
@[expose] def comap (f : M →ˢᵛ[L] N) (T : SVSubstructure L N) : SVSubstructure L M :=
  ⟨f ⁻¹' T, fun F x hx _ hy ↦ T.fun_closed F (f ∘ x) hx (f.map_fun_mem F hy)⟩

@[simp] theorem mem_comap {f : M →ˢᵛ[L] N} {T : SVSubstructure L N} {x : M} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

@[simp] theorem coe_comap (f : M →ˢᵛ[L] N) (T : SVSubstructure L N) :
    (T.comap f : Set M) = f ⁻¹' T := rfl

/-- The image of a substructure along an embedding of set-valued structures. -/
@[expose] def map (e : M ↪ˢᵛ[L] N) (S : SVSubstructure L M) : SVSubstructure L N :=
  ⟨e '' S, fun F x hx _ hy ↦ by
    choose z hz hze using hx
    rw [show x = e ∘ z from funext fun i ↦ (hze i).symm, ← e.map_fun_image F z] at hy
    obtain ⟨w, hw, rfl⟩ := hy; exact ⟨w, S.fun_closed F z hz hw, rfl⟩⟩

@[simp] theorem mem_map {e : M ↪ˢᵛ[L] N} {S : SVSubstructure L M} {y : N} :
    y ∈ S.map e ↔ ∃ x ∈ S, e x = y := Iff.rfl

@[simp] theorem coe_map (e : M ↪ˢᵛ[L] N) (S : SVSubstructure L M) :
    (S.map e : Set N) = e '' S := rfl
end SVSubstructure

namespace SVEmbedding
variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [SetValuedStructure L M] [SetValuedStructure L N]
/-- The range of an embedding of set-valued structures, as a substructure of the codomain. -/
@[expose] def range (e : M ↪ˢᵛ[L] N) : SVSubstructure L N :=
  ⟨Set.range e, fun F x hx _ hy ↦ by
    choose z hze using hx
    rw [show x = e ∘ z from funext fun i ↦ (hze i).symm, ← e.map_fun_image F z] at hy
    obtain ⟨w, _, rfl⟩ := hy; exact ⟨w, rfl⟩⟩

@[simp] theorem coe_range (e : M ↪ˢᵛ[L] N) : (e.range : Set N) = Set.range e := rfl

@[simp] theorem mem_range {e : M ↪ˢᵛ[L] N} {y : N} : y ∈ e.range ↔ ∃ x, e x = y := Iff.rfl

/-- The canonical equivalence between the domain and the range of a set-valued embedding. -/
@[expose] noncomputable def equivRange (e : M ↪ˢᵛ[L] N) : M ≃ˢᵛ[L] e.range :=
  ⟨_root_.Equiv.ofInjective e e.injective, fun R x ↦ e.map_rel_iff R x, fun F x ↦ by
    ext y
    refine ⟨by rintro ⟨w, hw, rfl⟩; change e w ∈ svFunMap F (e ∘ x)
               rw [← e.map_fun_image F x]; exact ⟨w, hw, rfl⟩, fun hy ↦ ?_⟩
    change (y : N) ∈ svFunMap F (e ∘ x) at hy; rw [← e.map_fun_image F x] at hy
    obtain ⟨w, hw, hwy⟩ := hy; exact ⟨w, hw, Subtype.ext hwy⟩⟩

@[simp] theorem equivRange_apply (e : M ↪ˢᵛ[L] N) (x : M) : (e.equivRange x : N) = e x := rfl

@[simp] theorem subtype_comp_equivRange (e : M ↪ˢᵛ[L] N) :
    e.range.subtype.comp e.equivRange.toSVEmbedding = e := SVEmbedding.ext fun _ ↦ rfl
end SVEmbedding

variable (L : Language.{u, v}) (M : Type w) [SetValuedStructure L M]
/-- The hull of `s ⊆ M`, defined as the smallest `SVSubstructure L M` containing `s`. -/
@[expose] def svHull (s : Set M) : SVSubstructure L M := sInf {S : SVSubstructure L M | s ⊆ S}

theorem svHull_def (s : Set M) : svHull L M s = sInf {S : SVSubstructure L M | s ⊆ S} := rfl

/-- Inductive membership characterization of the substructure hull generated by `s`. -/
inductive SVHullMem (s : Set M) : M → Prop
  | base {x : M} (hx : x ∈ s) : SVHullMem s x
  | func {n : ℕ} (F : L.Functions n) (x : Fin n → M)
      (hx : ∀ i, SVHullMem s (x i)) {y : M} (hy : y ∈ svFunMap F x) : SVHullMem s y

/-- A set-valued `L`-structure `M` is finitely generated if it is the hull of a finite subset. -/
@[expose] def IsSVFinitelyGenerated : Prop := ∃ s : Finset M, svHull L M (s : Set M) = ⊤

theorem isSVFinitelyGenerated_def :
    IsSVFinitelyGenerated L M = ∃ s : Finset M, svHull L M (s : Set M) = ⊤ := rfl

@[grind =] theorem isSVFinitelyGenerated_iff :
    IsSVFinitelyGenerated L M ↔ ∃ s : Finset M, svHull L M (s : Set M) = ⊤ := Iff.rfl

/-- A set-valued `L`-structure `M` is locally finite if the hull of every finite set is finite. -/
@[expose] def IsSVLocallyFinite : Prop := ∀ s : Finset M, (svHull L M (s : Set M) : Set M).Finite

theorem isSVLocallyFinite_def :
    IsSVLocallyFinite L M = ∀ s : Finset M, (svHull L M (s : Set M) : Set M).Finite := rfl

@[grind =] theorem isSVLocallyFinite_iff :
    IsSVLocallyFinite L M ↔ ∀ s : Finset M, (svHull L M (s : Set M) : Set M).Finite := Iff.rfl

/-- Every finitely generated, locally finite set-valued structure has finite carrier. -/
theorem finite_of_isSVLocallyFinite_of_isSVFinitelyGenerated
    (hlf : IsSVLocallyFinite L M) (hfg : IsSVFinitelyGenerated L M) : Finite M := by
  obtain ⟨s, hs⟩ := hfg; exact Set.finite_univ_iff.mp (by simpa [hs] using hlf s)

variable {L M}
theorem mem_svHull {s : Set M} {x : M} :
    x ∈ svHull L M s ↔ ∀ S : SVSubstructure L M, s ⊆ S → x ∈ S := SVSubstructure.mem_sInf

@[simp] theorem subset_svHull {s : Set M} : s ⊆ svHull L M s :=
  fun _ hx ↦ mem_svHull.mpr fun _ hS ↦ hS hx

theorem svHull_le {s : Set M} {S : SVSubstructure L M} : svHull L M s ≤ S ↔ s ⊆ S :=
  ⟨fun h ↦ subset_svHull.trans h, fun h ↦ sInf_le h⟩

theorem svHull_mono {s t : Set M} (h : s ⊆ t) : svHull L M s ≤ svHull L M t :=
  svHull_le.mpr (h.trans subset_svHull)

@[simp] theorem svHull_eq_of_closed (S : SVSubstructure L M) : svHull L M (S : Set M) = S :=
  le_antisymm (svHull_le.mpr Set.Subset.rfl) subset_svHull

/-- An element lies in the substructure hull of `s` iff it is derivable inductively from `s` by
applying set-valued function symbols of `L`. -/
theorem mem_svHull_iff_svHullMem {s : Set M} {x : M} : x ∈ svHull L M s ↔ SVHullMem L M s x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let S : SVSubstructure L M := ⟨{y | SVHullMem L M s y}, fun F v hv _ ↦ SVHullMem.func F v hv⟩
    exact (svHull_le (S := S).mpr fun _ ↦ SVHullMem.base) hx
  · induction hx with
    | base hy => exact subset_svHull hy
    | func F v _ hy ih => exact (svHull L M s).fun_closed F v ih hy

end Substructures

/-! ### Free amalgams, irreducibility, homomorphism-embeddings, and completions -/

section IrreducibilityAndCompletion
open SetValuedStructure

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [SetValuedStructure L M] [SetValuedStructure L N] [SetValuedStructure L P]

/-- A substructure `S` is the free amalgam of `S₁` and `S₂` (over `S₁ ⊓ S₂`) if `S = S₁ ∪ S₂`
and every holding relation tuple or nonempty function value in `S` lies entirely in `S₁` or
entirely in `S₂`. -/
@[expose] def SVSubstructure.IsFreeAmalgamOf (S S₁ S₂ : SVSubstructure L M) : Prop :=
  (S : Set M) = (S₁ : Set M) ∪ (S₂ : Set M) ∧
    (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M),
      (∀ i, x i ∈ S) → svRelMap R x → (∀ i, x i ∈ S₁) ∨ (∀ i, x i ∈ S₂)) ∧
    (∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → (svFunMap F x).Nonempty →
      ((∀ i, x i ∈ S₁) ∧ svFunMap F x ⊆ S₁) ∨ ((∀ i, x i ∈ S₂) ∧ svFunMap F x ⊆ S₂))

theorem SVSubstructure.isFreeAmalgamOf_def (S S₁ S₂ : SVSubstructure L M) :
    S.IsFreeAmalgamOf S₁ S₂ = ((S : Set M) = (S₁ : Set M) ∪ (S₂ : Set M) ∧
      (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M),
        (∀ i, x i ∈ S) → svRelMap R x → (∀ i, x i ∈ S₁) ∨ (∀ i, x i ∈ S₂)) ∧
      (∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → (svFunMap F x).Nonempty →
        ((∀ i, x i ∈ S₁) ∧ svFunMap F x ⊆ S₁) ∨ ((∀ i, x i ∈ S₂) ∧ svFunMap F x ⊆ S₂))) := rfl

@[grind =] theorem SVSubstructure.isFreeAmalgamOf_iff (S S₁ S₂ : SVSubstructure L M) :
    S.IsFreeAmalgamOf S₁ S₂ ↔ (S : Set M) = (S₁ : Set M) ∪ (S₂ : Set M) ∧
      (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M),
        (∀ i, x i ∈ S) → svRelMap R x → (∀ i, x i ∈ S₁) ∨ (∀ i, x i ∈ S₂)) ∧
      (∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → (svFunMap F x).Nonempty →
        ((∀ i, x i ∈ S₁) ∧ svFunMap F x ⊆ S₁) ∨ ((∀ i, x i ∈ S₂) ∧ svFunMap F x ⊆ S₂)) := Iff.rfl

theorem SVSubstructure.IsFreeAmalgamOf.symm {S S₁ S₂ : SVSubstructure L M}
    (h : S.IsFreeAmalgamOf S₁ S₂) : S.IsFreeAmalgamOf S₂ S₁ :=
  ⟨h.1.trans (Set.union_comm _ _), fun R x hx hr ↦ (h.2.1 R x hx hr).symm,
    fun F x hx hne ↦ (h.2.2 F x hx hne).symm⟩

section IrreduciblePred
variable (L M)
/-- A set-valued structure is irreducible if it is not a free amalgam of proper substructures. -/
@[expose] def SetValuedStructure.IsIrreducible : Prop :=
  ¬ ∃ S₁ S₂ : SVSubstructure L M, S₁ < ⊤ ∧ S₂ < ⊤ ∧ SVSubstructure.IsFreeAmalgamOf ⊤ S₁ S₂

theorem SetValuedStructure.isIrreducible_def : SetValuedStructure.IsIrreducible L M =
    ¬ ∃ S₁ S₂ : SVSubstructure L M, S₁ < ⊤ ∧ S₂ < ⊤ ∧ SVSubstructure.IsFreeAmalgamOf ⊤ S₁ S₂ := rfl

@[grind =] theorem SetValuedStructure.isIrreducible_iff :
    SetValuedStructure.IsIrreducible L M ↔
      ¬ ∃ S₁ S₂ : SVSubstructure L M, S₁ < ⊤ ∧ S₂ < ⊤ ∧ SVSubstructure.IsFreeAmalgamOf ⊤ S₁ S₂ :=
  Iff.rfl
end IrreduciblePred

/-- A substructure `S` of `M` is irreducible if its induced set-valued structure is irreducible. -/
@[expose] def SVSubstructure.IsIrreducible (S : SVSubstructure L M) : Prop :=
  SetValuedStructure.IsIrreducible L S

theorem SVSubstructure.isIrreducible_def (S : SVSubstructure L M) :
    S.IsIrreducible = SetValuedStructure.IsIrreducible L S := rfl

private theorem exists_notMem_of_lt_top {S : SVSubstructure L M} (hS : S < ⊤) : ∃ a : M, a ∉ S := by
  by_contra h; push Not at h
  exact hS.ne (SVSubstructure.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)

private theorem map_subtype_lt_of_lt_top {S : SVSubstructure L M} {T : SVSubstructure L S}
    (hT : T < ⊤) : T.map S.subtype < S := by
  refine lt_of_le_of_ne (by rintro _ ⟨x, _, rfl⟩; exact x.property) fun heq ↦
    hT.ne (SVSubstructure.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
  obtain ⟨y, hy, hyx⟩ : (x : M) ∈ T.map S.subtype :=
    heq.symm ▸ x.property; exact Subtype.ext hyx ▸ hy

private theorem comap_subtype_lt_top_of_lt {S S₁ : SVSubstructure L M} (hS₁ : S₁ < S) :
    S₁.comap S.subtype.toSVHom < ⊤ :=
  lt_of_le_of_ne le_top fun heq ↦ hS₁.ne (le_antisymm hS₁.le fun x hx ↦
    show (⟨x, hx⟩ : S) ∈ S₁.comap S.subtype.toSVHom by simp [heq])

/-- A substructure `S` is irreducible iff it is not the free amalgam of two proper substructures
`S₁ < S` and `S₂ < S` inside the ambient structure `M`. -/
theorem SVSubstructure.isIrreducible_iff_not_exists_isFreeAmalgamOf (S : SVSubstructure L M) :
    S.IsIrreducible ↔
      ¬ ∃ S₁ S₂ : SVSubstructure L M, S₁ < S ∧ S₂ < S ∧ S.IsFreeAmalgamOf S₁ S₂ := by
  rw [SVSubstructure.isIrreducible_def, SetValuedStructure.isIrreducible_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨T₁, T₂, hT₁, hT₂, hunion, hrel, hfun⟩
    refine ⟨T₁.map S.subtype, T₂.map S.subtype, map_subtype_lt_of_lt_top hT₁,
      map_subtype_lt_of_lt_top hT₂, ?_, ?_, ?_⟩
    · ext x; simp only [SetLike.mem_coe, Set.mem_union, SVSubstructure.mem_map,
        SVSubstructure.subtype_apply]
      refine ⟨fun hx ↦ (show (⟨x, hx⟩ : S) ∈ (T₁ : Set S) ∪ (T₂ : Set S) by
          rw [← hunion]; trivial).elim
        (fun h ↦ Or.inl ⟨⟨x, hx⟩, h, rfl⟩) (fun h ↦ Or.inr ⟨⟨x, hx⟩, h, rfl⟩),
        by rintro (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) <;> exact y.property⟩
    · intro _ R x hx hr
      exact (hrel R (fun i ↦ ⟨x i, hx i⟩) (fun _ ↦ trivial) hr).elim
        (fun h ↦ Or.inl fun i ↦ ⟨⟨x i, hx i⟩, h i, rfl⟩)
        (fun h ↦ Or.inr fun i ↦ ⟨⟨x i, hx i⟩, h i, rfl⟩)
    · intro _ F x hx ⟨y, hy⟩
      rcases hfun F (fun i ↦ ⟨x i, hx i⟩) (fun _ ↦ trivial)
        ⟨⟨y, S.fun_closed F x hx hy⟩, hy⟩ with ⟨h1, hs1⟩ | ⟨h2, hs2⟩
      · exact Or.inl ⟨fun i ↦ ⟨⟨x i, hx i⟩, h1 i, rfl⟩,
          fun z hz ↦ ⟨⟨z, S.fun_closed F x hx hz⟩, hs1 hz, rfl⟩⟩
      · exact Or.inr ⟨fun i ↦ ⟨⟨x i, hx i⟩, h2 i, rfl⟩,
          fun z hz ↦ ⟨⟨z, S.fun_closed F x hx hz⟩, hs2 hz, rfl⟩⟩
  · rintro ⟨S₁, S₂, hS₁, hS₂, hunion, hrel, hfun⟩
    refine ⟨S₁.comap S.subtype.toSVHom, S₂.comap S.subtype.toSVHom,
      comap_subtype_lt_top_of_lt hS₁, comap_subtype_lt_top_of_lt hS₂, ?_,
      fun R x _ hr ↦ hrel R (fun i ↦ (x i : M)) (fun i ↦ (x i).property) hr, ?_⟩
    · ext x; simpa [SVSubstructure.mem_comap] using
        (show (x : M) ∈ (S₁ : Set M) ∪ (S₂ : Set M) by rw [← hunion]; exact x.property)
    · intro _ F x _ ⟨y, hy⟩
      exact (hfun F (fun i ↦ (x i : M)) (fun i ↦ (x i).property) ⟨(y : M), hy⟩).elim
        (fun ⟨h1, hs1⟩ ↦ Or.inl ⟨h1, fun _ hz ↦ hs1 hz⟩)
        (fun ⟨h2, hs2⟩ ↦ Or.inr ⟨h2, fun _ hz ↦ hs2 hz⟩)

/-- Any set-valued structure with a total binary relation (e.g. a linear order) is irreducible. -/
theorem SetValuedStructure.isIrreducible_of_linear_rel (R : L.Relations 2)
    (hR : ∀ a b : M, a ≠ b → svRelMap R ![a, b] ∨ svRelMap R ![b, a]) :
    SetValuedStructure.IsIrreducible L M := fun ⟨S₁, S₂, hS₁, hS₂, hunion, hrel, _⟩ ↦ by
  obtain ⟨a, ha⟩ := exists_notMem_of_lt_top hS₁; obtain ⟨b, hb⟩ := exists_notMem_of_lt_top hS₂
  have hab : a ≠ b := fun h ↦
    (show a ∈ (S₁ : Set M) ∪ (S₂ : Set M) by rw [← hunion]; trivial).elim ha (h ▸ hb)
  rcases hR a b hab with h | h
  · exact (hrel R ![a, b] (fun _ ↦ trivial) h).elim (fun h1 ↦ ha (h1 0)) (fun h2 ↦ hb (h2 1))
  · exact (hrel R ![b, a] (fun _ ↦ trivial) h).elim (fun h1 ↦ ha (h1 1)) (fun h2 ↦ hb (h2 0))

/-- Any set-valued structure on a subsingleton carrier (`|M| ≤ 1`) is irreducible. -/
theorem SetValuedStructure.isIrreducible_of_subsingleton [Subsingleton M] :
    SetValuedStructure.IsIrreducible L M := fun ⟨S₁, S₂, hS₁, hS₂, hunion, _, _⟩ ↦ by
  obtain ⟨a, ha⟩ := exists_notMem_of_lt_top hS₁; obtain ⟨b, hb⟩ := exists_notMem_of_lt_top hS₂
  exact (show a ∈ (S₁ : Set M) ∪ (S₂ : Set M) by rw [← hunion]; trivial).elim
    ha (Subsingleton.elim a b ▸ hb)

private theorem comap_equiv_lt_top {e : M ≃ˢᵛ[L] N} {T : SVSubstructure L N} (hT : T < ⊤) :
    T.comap e.toSVHom < ⊤ :=
  lt_of_le_of_ne le_top fun heq ↦ hT.ne (SVSubstructure.ext fun y ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa using (show e.symm y ∈ T.comap e.toSVHom by simp [heq])⟩)

private theorem isIrreducible_of_equiv {e : M ≃ˢᵛ[L] N}
    (hM : SetValuedStructure.IsIrreducible L M) : SetValuedStructure.IsIrreducible L N := by
  rintro ⟨T₁, T₂, hT₁, hT₂, hunion, hrel, hfun⟩
  refine hM ⟨T₁.comap e.toSVHom, T₂.comap e.toSVHom, comap_equiv_lt_top hT₁,
    comap_equiv_lt_top hT₂, ?_,
    fun R x _ hr ↦ hrel R (e ∘ x) (fun _ ↦ trivial) ((e.map_rel_iff R x).mpr hr), ?_⟩
  · ext x; simpa [SVSubstructure.mem_comap] using
      (show e x ∈ (T₁ : Set N) ∪ (T₂ : Set N) by rw [← hunion]; trivial)
  · intro _ F x _ ⟨y, hy⟩
    exact (hfun F (e ∘ x) (fun _ ↦ trivial) ⟨e y, e.map_fun_image F x ▸ ⟨y, hy, rfl⟩⟩).elim
      (fun ⟨h1, hs1⟩ ↦ Or.inl ⟨h1, fun z hz ↦ hs1 (e.map_fun_image F x ▸ ⟨z, hz, rfl⟩)⟩)
      (fun ⟨h2, hs2⟩ ↦ Or.inr ⟨h2, fun z hz ↦ hs2 (e.map_fun_image F x ▸ ⟨z, hz, rfl⟩)⟩)

/-- Irreducibility is invariant under equivalences of set-valued structures. -/
theorem SetValuedStructure.isIrreducible_congr (e : M ≃ˢᵛ[L] N) :
    SetValuedStructure.IsIrreducible L M ↔ SetValuedStructure.IsIrreducible L N :=
  ⟨isIrreducible_of_equiv (e := e), isIrreducible_of_equiv (e := e.symm)⟩

/-- The range of a set-valued embedding is irreducible iff its domain is irreducible. -/
theorem SVEmbedding.isIrreducible_range_iff (e : M ↪ˢᵛ[L] N) :
    e.range.IsIrreducible ↔ SetValuedStructure.IsIrreducible L M :=
  (SetValuedStructure.isIrreducible_congr e.equivRange).symm

/-- A homomorphism `f : M →ˢᵛ[L] N` is a homomorphism-embedding if its restriction to every
irreducible substructure of `M` is an embedding into `N`. -/
@[expose] def SVHom.IsHomEmbedding (f : M →ˢᵛ[L] N) : Prop :=
  ∀ S : SVSubstructure L M, S.IsIrreducible → ∃ e : S ↪ˢᵛ[L] N, ∀ x : S, e x = f x

theorem SVHom.isHomEmbedding_def (f : M →ˢᵛ[L] N) : f.IsHomEmbedding =
    ∀ S : SVSubstructure L M, S.IsIrreducible → ∃ e : S ↪ˢᵛ[L] N, ∀ x : S, e x = f x := rfl

/-- Explicit elementwise characterization of homomorphism-embeddings: `f` is a
homomorphism-embedding iff on every irreducible substructure `S`, `f` is injective, reflects
relations, and preserves exact images of set-valued functions. -/
theorem SVHom.isHomEmbedding_iff (f : M →ˢᵛ[L] N) :
    f.IsHomEmbedding ↔ ∀ S : SVSubstructure L M, S.IsIrreducible →
      (∀ x y : S, f x = f y → x = y) ∧
      (∀ {n : ℕ} (R : L.Relations n) (x : Fin n → S),
        svRelMap R (fun i ↦ f (x i)) → svRelMap R (fun i ↦ (x i : M))) ∧
      (∀ {n : ℕ} (F : L.Functions n) (x : Fin n → S),
        f '' svFunMap F (fun i ↦ (x i : M)) = svFunMap F (fun i ↦ f (x i))) := by
  refine ⟨fun hf S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨e, he⟩ := hf S hS
    refine ⟨fun x y hxy ↦ e.injective ((he x).trans (hxy.trans (he y).symm)),
      fun R x hr ↦ (e.map_rel_iff R x).mp
        ((show e ∘ x = fun i ↦ f (x i) from funext fun i ↦ he (x i)).symm ▸ hr), fun F x ↦ ?_⟩
    rw [← show e ∘ x = fun i ↦ f (x i) from funext fun i ↦ he (x i), ← e.map_fun_image F x]
    exact Set.ext fun _ ↦
      ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, S.fun_closed F _ (fun i ↦ (x i).property) hw⟩, hw, he _⟩,
        fun ⟨w, hw, hwe⟩ ↦ ⟨(w : M), hw, hwe ▸ (he w).symm⟩⟩
  · obtain ⟨hinj, hrel, hfun⟩ := h S hS
    refine ⟨⟨⟨fun x : S ↦ f x, fun x y hxy ↦ hinj x y hxy⟩,
      fun R x ↦ ⟨fun hr ↦ hrel R x hr, fun hr ↦ f.map_rel R (x := fun i ↦ (x i : M)) hr⟩,
      fun F x ↦ by
        change (fun y : S ↦ f y) '' svFunMap F x = svFunMap F (fun i ↦ f (x i))
        rw [← hfun F x]
        exact Set.ext fun _ ↦ ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨(w : M), hw, rfl⟩,
          by rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, S.fun_closed F _ (fun i ↦ (x i).property) hw⟩, hw,
            rfl⟩⟩⟩,
      fun _ ↦ rfl⟩

/-- Every embedding of set-valued structures is a homomorphism-embedding. -/
theorem SVEmbedding.isHomEmbedding (e : M ↪ˢᵛ[L] N) : e.toSVHom.IsHomEmbedding :=
  fun S _ ↦ ⟨e.comp S.subtype, fun _ ↦ rfl⟩

/-- The composition of two homomorphism-embeddings is a homomorphism-embedding. -/
theorem SVHom.IsHomEmbedding.comp {g : N →ˢᵛ[L] P} {f : M →ˢᵛ[L] N}
    (hg : g.IsHomEmbedding) (hf : f.IsHomEmbedding) : (g.comp f).IsHomEmbedding := fun S hS ↦ by
  obtain ⟨e₁, he₁⟩ := hf S hS; obtain ⟨e₂, he₂⟩ := hg e₁.range (e₁.isIrreducible_range_iff.mpr hS)
  refine ⟨e₂.comp e₁.equivRange.toSVEmbedding, fun x ↦ ?_⟩
  simp only [SVEmbedding.comp_apply, SVEquiv.coe_toSVEmbedding, SVHom.comp_apply]
  rw [he₂ (e₁.equivRange x), SVEmbedding.equivRange_apply, he₁ x]

section CompletionPred
variable (L M N)
/-- `N` is a completion of `M` if there exists a homomorphism-embedding `M →ˢᵛ[L] N`. -/
@[expose] def IsCompletion : Prop := ∃ f : M →ˢᵛ[L] N, f.IsHomEmbedding

theorem isCompletion_def : IsCompletion L M N = ∃ f : M →ˢᵛ[L] N, f.IsHomEmbedding := rfl

@[grind =] theorem isCompletion_iff :
    IsCompletion L M N ↔ ∃ f : M →ˢᵛ[L] N, f.IsHomEmbedding := Iff.rfl
end CompletionPred

/-- Every set-valued structure is a completion of itself. -/
theorem IsCompletion.refl : IsCompletion L M M :=
  ⟨(SVEmbedding.refl L M).toSVHom, (SVEmbedding.refl L M).isHomEmbedding⟩

/-- Completion is transitive. -/
theorem IsCompletion.trans (h₁ : IsCompletion L M N) (h₂ : IsCompletion L N P) :
    IsCompletion L M P := let ⟨f, hf⟩ := h₁; let ⟨g, hg⟩ := h₂; ⟨g.comp f, hg.comp hf⟩

/-- If `M` embeds into `N`, then `N` is a completion of `M`. -/
theorem IsCompletion.of_embedding (e : M ↪ˢᵛ[L] N) : IsCompletion L M N :=
  ⟨e.toSVHom, e.isHomEmbedding⟩
end IrreducibilityAndCompletion

/-! ### Nontrivial witnesses -/

section Witnesses
open SetValuedStructure

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private theorem not_isIrreducible_fin2_of_empty_rels {L : Language.{u, v}}
    [SetValuedStructure L (Fin 2)] (hf : ∀ n, IsEmpty (L.Functions n))
    (hr : ∀ {n} (r : L.Relations n) (x : Fin n → Fin 2), ¬ svRelMap r x) :
    ¬ SetValuedStructure.IsIrreducible L (Fin 2) := fun hirr ↦ hirr <| by
  let S₁ : SVSubstructure L (Fin 2) := ⟨{0}, fun f ↦ (hf _).elim f⟩
  let S₂ : SVSubstructure L (Fin 2) := ⟨{1}, fun f ↦ (hf _).elim f⟩
  refine ⟨S₁, S₂, lt_of_le_of_ne le_top fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_, ?_,
    fun r x _ h ↦ (hr r x h).elim, fun f ↦ (hf _).elim f⟩
  · have h1 : (1 : Fin 2) ∈ S₁ := by rw [h]; trivial
    change (1 : Fin 2) = 0 at h1; exact absurd h1 (by decide)
  · have h0 : (0 : Fin 2) ∈ S₂ := by rw [h]; trivial
    change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide)
  · ext x; simp only [SVSubstructure.coe_top, Set.mem_univ, Set.mem_union, SetLike.mem_coe,
      true_iff]; exact fin2_eq_zero_or_one x

/-- Positive and negative witnesses on the nontrivial carrier `Fin 2` for `IsOrdinary`. -/
theorem exists_isOrdinary_and_not_isOrdinary_fin2 :
    ∃ L : Language.{0, 0},
      (∃ inst : SetValuedStructure L (Fin 2), @SetValuedStructure.IsOrdinary L (Fin 2) inst) ∧
      (∃ inst : SetValuedStructure L (Fin 2), ¬ @SetValuedStructure.IsOrdinary L (Fin 2) inst) := by
  let L : Language.{0, 0} := ⟨fun n ↦ PLift (n = 1), fun _ ↦ PEmpty⟩
  refine ⟨L, ⟨⟨fun {n} f x ↦ {x ⟨0, f.down ▸ Nat.zero_lt_one⟩}, fun r ↦ PEmpty.elim r,
      fun c ↦ absurd c.down (by decide)⟩, fun {n} f x ↦ ⟨x ⟨0, f.down ▸ Nat.zero_lt_one⟩, rfl,
      fun _ h ↦ h⟩⟩,
    ⟨⟨fun _ _ ↦ ∅, fun r ↦ PEmpty.elim r, fun c ↦ absurd c.down (by decide)⟩,
      fun h ↦ let ⟨_, hy, _⟩ := h (n := 1) ⟨rfl⟩ (fun _ ↦ 0); hy⟩⟩

/-- Positive and negative witnesses on the nontrivial carrier `Fin 2` for `IsPartial`. -/
theorem exists_isPartial_and_not_isPartial_fin2 :
    ∃ L : Language.{0, 0},
      (∃ inst : SetValuedStructure L (Fin 2), @SetValuedStructure.IsPartial L (Fin 2) inst) ∧
      (∃ inst : SetValuedStructure L (Fin 2), ¬ @SetValuedStructure.IsPartial L (Fin 2) inst) := by
  let L : Language.{0, 0} := ⟨fun n ↦ PLift (n = 1), fun _ ↦ PEmpty⟩
  refine ⟨L, ⟨⟨fun _ _ ↦ ∅, fun r ↦ PEmpty.elim r, fun c ↦ absurd c.down (by decide)⟩,
      fun _ _ ↦ Set.subsingleton_empty⟩,
    ⟨⟨fun _ _ ↦ Set.univ, fun r ↦ PEmpty.elim r, fun c ↦ absurd c.down (by decide)⟩,
      fun h ↦ absurd (h (n := 1) ⟨rfl⟩ (fun _ ↦ 0) (Set.mem_univ 0) (Set.mem_univ 1))
        (by decide)⟩⟩

/-- Positive and negative witnesses on the nontrivial carrier `Fin 2` for `IsIrreducible`: a linear
order on `Fin 2` is irreducible, whereas the empty-language structure on `Fin 2` is not. -/
theorem exists_isIrreducible_and_not_isIrreducible_fin2 :
    (∃ (L : Language.{0, 0}) (inst : SetValuedStructure L (Fin 2)),
      @SetValuedStructure.IsIrreducible L (Fin 2) inst) ∧
    (∃ inst : SetValuedStructure Language.empty (Fin 2),
      ¬ @SetValuedStructure.IsIrreducible Language.empty (Fin 2) inst) := by
  refine ⟨?_, ?_⟩
  · let L : Language.{0, 0} := ⟨fun _ ↦ PEmpty, fun n ↦ PLift (n = 2)⟩
    let inst : SetValuedStructure L (Fin 2) :=
      ⟨fun f ↦ PEmpty.elim f,
        fun {n} r ↦ {x | x ⟨0, r.down ▸ by decide⟩ < x ⟨1, r.down ▸ by decide⟩},
        fun c ↦ PEmpty.elim c⟩
    exact ⟨L, inst, SetValuedStructure.isIrreducible_of_linear_rel ⟨rfl⟩
      (fun a b hab ↦ lt_or_gt_of_ne hab)⟩
  · let inst : SetValuedStructure Language.empty (Fin 2) :=
      ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r, fun c ↦ Empty.elim c⟩
    exact ⟨inst, not_isIrreducible_fin2_of_empty_rels (fun _ ↦ inferInstance)
      (fun r _ ↦ Empty.elim r)⟩

private theorem completion_witness_aux :
    let L : Language.{0, 0} := ⟨fun _ ↦ PEmpty, fun n ↦ PLift (n = 2)⟩
    ∀ (inst₁ inst₂ : SetValuedStructure L (Fin 2)),
      (∀ {n} (r : L.Relations n) x, ¬ @SetValuedStructure.svRelMap L (Fin 2) inst₁ n r x) →
      (∀ {n} (r : L.Relations n) x, @SetValuedStructure.svRelMap L (Fin 2) inst₂ n r x ↔
        x ⟨0, r.down ▸ by decide⟩ < x ⟨1, r.down ▸ by decide⟩) →
      (@IsCompletion L (Fin 2) (Fin 2) inst₁ inst₂) ∧
      ¬ (@IsCompletion L (Fin 2) (Fin 2) inst₂ inst₁) := fun inst₁ inst₂ h₁ h₂ ↦ by
  let L : Language.{0, 0} := ⟨fun _ ↦ PEmpty, fun n ↦ PLift (n = 2)⟩
  refine ⟨⟨@SVHom.mk L (Fin 2) (Fin 2) inst₁ inst₂ _root_.id
      (fun r x hr ↦ (h₁ r x hr).elim) (fun f ↦ PEmpty.elim f), fun S hS ↦ ?_⟩, ?_⟩
  · have hsub : Subsingleton S := by
      let _ := inst₁; refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
      have hne : (a : Fin 2) ≠ (b : Fin 2) := fun h ↦ hab (Subtype.ext h)
      have h0S : (0 : Fin 2) ∈ S := (fin2_eq_zero_or_one a).elim (· ▸ a.property) fun ha ↦
        (fin2_eq_zero_or_one b).elim (· ▸ b.property) fun hb ↦ absurd (ha.trans hb.symm) hne
      have h1S : (1 : Fin 2) ∈ S := (fin2_eq_zero_or_one a).elim (fun ha ↦
        (fin2_eq_zero_or_one b).elim (fun hb ↦ absurd (ha.trans hb.symm) hne) (· ▸ b.property))
          (· ▸ a.property)
      have hStop : S = ⊤ := SVSubstructure.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ (fin2_eq_zero_or_one x).elim (· ▸ h0S) (· ▸ h1S)⟩
      exact not_isIrreducible_fin2_of_empty_rels (fun _ ↦ inferInstance) h₁
        ((SetValuedStructure.isIrreducible_congr SVSubstructure.topEquiv).mp (hStop ▸ hS))
    refine ⟨@SVEmbedding.mk L S (Fin 2)
      (@SVSubstructure.inducedSetValuedStructure L (Fin 2) inst₁ S) inst₂
      (Function.Embedding.subtype (· ∈ S)) (fun r x ↦ ⟨fun hlt ↦ ?_, fun hr ↦ (h₁ r _ hr).elim⟩)
      (fun f ↦ PEmpty.elim f), fun _ ↦ rfl⟩
    have hlt' : (x ⟨0, r.down ▸ by decide⟩ : Fin 2) < (x ⟨1, r.down ▸ by decide⟩ : Fin 2) :=
      (h₂ r _).mp hlt
    have heq : (x ⟨0, r.down ▸ by decide⟩ : Fin 2) = (x ⟨1, r.down ▸ by decide⟩ : Fin 2) :=
      congrArg Subtype.val (Subsingleton.elim _ _)
    exact absurd (heq ▸ hlt') (lt_irrefl _)
  · rintro ⟨f, _⟩
    exact h₁ ⟨rfl⟩ _ (@SVHom.map_rel' L (Fin 2) (Fin 2) inst₂ inst₁ f 2 ⟨rfl⟩ ![0, 1]
      ((h₂ (n := 2) ⟨rfl⟩ ![0, 1]).mpr (by decide)))

/-- Positive and negative witnesses on `Fin 2` for `IsCompletion`: the linear order on `Fin 2` is a
completion of the edgeless binary-relation structure on `Fin 2`, while the converse fails. -/
theorem exists_isCompletion_and_not_isCompletion_fin2 :
    ∃ (L : Language.{0, 0}) (inst₁ inst₂ : SetValuedStructure L (Fin 2)),
      (@IsCompletion L (Fin 2) (Fin 2) inst₁ inst₂) ∧
      ¬ (@IsCompletion L (Fin 2) (Fin 2) inst₂ inst₁) :=
  ⟨⟨fun _ ↦ PEmpty, fun n ↦ PLift (n = 2)⟩,
    ⟨fun f ↦ PEmpty.elim f, fun _ ↦ ∅, fun c ↦ PEmpty.elim c⟩,
    ⟨fun f ↦ PEmpty.elim f,
      fun {n} r ↦ {x | x ⟨0, r.down ▸ by decide⟩ < x ⟨1, r.down ▸ by decide⟩},
      fun c ↦ PEmpty.elim c⟩,
    completion_witness_aux _ _ (fun _ _ h ↦ h) (fun _ _ ↦ Iff.rfl)⟩
end Witnesses

end PaperLib.FirstOrder.Language

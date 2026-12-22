module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.Order.SupClosed

import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Homogeneous Meet-Semilattices and Filter-Pair Amalgamation

Foundational order-theoretic and model-theoretic structures for homogeneous meet-semilattices:
meet-semilattice embeddings, sub-meet-semilattices and finite generated closures, the algebraic
first-order language of meet-semilattices and equivalence between semilattice homogeneity and
model-theoretic ultrahomogeneity, transitivity, density, and infinitude of nontrivial homogeneous
meet-semilattices, and joint embedding and compatible meet-filter amalgamation for finite
meet-semilattices.

## Main declarations

- `InfEmbedding`, `SubsemilatticeInf`, `InfHom.range`, `InfEmbedding.equivRange`,
  `InfEmbedding.principalIdeal`.
- `FirstOrder.Language.SemilatticeInfFunc`, `FirstOrder.Language.semilatticeInf`,
  `InfEmbedding.equivFirstOrderEmbedding`, `OrderIso.equivFirstOrderEquiv`,
  `SubsemilatticeInf.equivSubstructure`.
- `IsHomogeneousSemilattice`, `isHomogeneousSemilattice_iff_isUltrahomogeneous`,
  `Rat.isHomogeneousSemilattice`.
- `InfEmbedding.inl`, `InfEmbedding.inr`, `InfFilter`, `InfFilter.mapEmbedding`,
  `InfEmbedding.exists_amalgamation_finite`.
-/

@[expose] public section

section SubsemilatticeAndInfEmbedding

open Function Set

/-- A bijection between meet-semilattices preserves `⊓` iff it is an order isomorphism. -/
theorem Equiv.map_inf_iff_map_le_iff {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (e : Y ≃ Z) : (∀ a b : Y, e (a ⊓ b) = e a ⊓ e b) ↔ ∀ {a b : Y}, e a ≤ e b ↔ a ≤ b := by
  refine ⟨fun h a b ↦ by rw [← inf_eq_left, ← inf_eq_left, ← h, e.injective.eq_iff], fun h a b ↦ ?_⟩
  refine le_antisymm (le_inf (h.mpr inf_le_left) (h.mpr inf_le_right)) ?_
  have h1 : e.symm (e a ⊓ e b) ≤ a := h.mp (by rw [e.apply_symm_apply]; exact inf_le_left)
  have h2 : e.symm (e a ⊓ e b) ≤ b := h.mp (by rw [e.apply_symm_apply]; exact inf_le_right)
  simpa using h.mpr (le_inf h1 h2)

/-- Constructs an `OrderIso` between meet-semilattices from an `Equiv` preserving `⊓`. -/
def OrderIso.ofMapInf {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] (e : Y ≃ Z)
    (h : ∀ a b : Y, e (a ⊓ b) = e a ⊓ e b) : Y ≃o Z := ⟨e, e.map_inf_iff_map_le_iff.mp h⟩

/-- Definitional unfolding of `OrderIso.ofMapInf`. -/
lemma OrderIso.ofMapInf_def {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] (e : Y ≃ Z)
    (h : ∀ a b : Y, e (a ⊓ b) = e a ⊓ e b) :
    OrderIso.ofMapInf e h = ⟨e, e.map_inf_iff_map_le_iff.mp h⟩ := rfl

/-- Forward evaluation of `OrderIso.ofMapInf` agrees with the underlying `Equiv`. -/
@[simp, grind =] lemma OrderIso.ofMapInf_apply {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (e : Y ≃ Z) (h : ∀ a b : Y, e (a ⊓ b) = e a ⊓ e b) (a : Y) :
    OrderIso.ofMapInf e h a = e a := rfl

/-- Inverse evaluation of `OrderIso.ofMapInf` agrees with the inverse of the underlying `Equiv`. -/
@[simp, grind =] lemma OrderIso.ofMapInf_symm_apply {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (e : Y ≃ Z) (h : ∀ a b : Y, e (a ⊓ b) = e a ⊓ e b) (b : Z) :
    (OrderIso.ofMapInf e h).symm b = e.symm b := rfl

/-- An injective meet-preserving map between types equipped with binary infima. -/
@[ext]
structure InfEmbedding (α β : Type*) [Min α] [Min β] where
  /-- Underlying function of an `InfEmbedding`. -/
  toFun : α → β
  /-- Preservation of binary infima. -/
  map_inf' : ∀ a b : α, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Injectivity of the underlying function. -/
  inj' : Injective toFun

namespace InfEmbedding

/-- Scoped notation `α ↪ₘ β` for `InfEmbedding α β`. -/
scoped[InfEmbedding] infixr:25 " ↪ₘ " => InfEmbedding

/- `InfEmbedding` is a new morphism bundle; these instances introduce no diamonds. -/
/-- `FunLike` instance for `InfEmbedding`. -/
instance instFunLike {α β : Type*} [Min α] [Min β] : FunLike (α ↪ₘ β) α β :=
  ⟨InfEmbedding.toFun, fun f g h ↦ by cases f; cases g; congr⟩

/-- `EmbeddingLike` instance for `InfEmbedding`. -/
instance instEmbeddingLike {α β : Type*} [Min α] [Min β] : EmbeddingLike (α ↪ₘ β) α β :=
  ⟨InfEmbedding.inj'⟩

/-- `InfHomClass` instance for `InfEmbedding`. -/
instance instInfHomClass {α β : Type*} [Min α] [Min β] : InfHomClass (α ↪ₘ β) α β :=
  ⟨InfEmbedding.map_inf'⟩

/-- Underlying `InfHom` of an `InfEmbedding`. -/
def toInfHom {α β : Type*} [Min α] [Min β] (f : α ↪ₘ β) : InfHom α β := ⟨f, f.map_inf'⟩

/-- Definitional unfolding of `InfEmbedding.toInfHom`. -/
lemma toInfHom_def {α β : Type*} [Min α] [Min β] (f : α ↪ₘ β) : f.toInfHom = ⟨f, f.map_inf'⟩ := rfl

/-- Applying `InfEmbedding.toInfHom` evaluates the underlying meet-embedding. -/
@[simp, grind =] lemma toInfHom_apply {α β : Type*} [Min α] [Min β] (f : α ↪ₘ β) (a : α) :
    f.toInfHom a = f a := rfl

/-- Composition of meet-semilattice embeddings. -/
def trans {α β γ : Type*} [Min α] [Min β] [Min γ] (f : α ↪ₘ β) (g : β ↪ₘ γ) : α ↪ₘ γ :=
  ⟨fun a ↦ g (f a), fun a b ↦ by rw [map_inf, map_inf], g.inj'.comp f.inj'⟩

/-- Definitional unfolding of `InfEmbedding.trans`. -/
lemma trans_def {α β γ : Type*} [Min α] [Min β] [Min γ] (f : α ↪ₘ β) (g : β ↪ₘ γ) :
    f.trans g = ⟨fun a ↦ g (f a), fun a b ↦ by rw [map_inf, map_inf], g.inj'.comp f.inj'⟩ := rfl

/-- Applying `InfEmbedding.trans f g` evaluates `g (f a)`. -/
@[simp, grind =] lemma trans_apply {α β γ : Type*} [Min α] [Min β] [Min γ] (f : α ↪ₘ β)
    (g : β ↪ₘ γ) (a : α) : f.trans g a = g (f a) := rfl

/-- Every `InfEmbedding` between meet-semilattices induces an `OrderEmbedding`. -/
def toOrderEmbedding {α β : Type*} [SemilatticeInf α] [SemilatticeInf β] (f : α ↪ₘ β) : α ↪o β :=
  OrderEmbedding.ofMapLEIff f fun {a b} ↦ by
    rw [← inf_eq_left, ← inf_eq_left, ← map_inf f]; exact ⟨fun h ↦ f.inj' h, congrArg f⟩

/-- Applying `InfEmbedding.toOrderEmbedding` evaluates the underlying meet-embedding. -/
@[simp, grind =] lemma toOrderEmbedding_apply {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (f : α ↪ₘ β) (a : α) : f.toOrderEmbedding a = f a := rfl

/-- Every meet-embedding between meet-semilattices preserves and reflects `≤`. -/
@[simp, grind =] lemma map_le_map_iff {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (f : α ↪ₘ β) {a b : α} : f a ≤ f b ↔ a ≤ b := f.toOrderEmbedding.map_rel_iff

/-- Induced meet-embedding `Finset α ↪ₘ Finset β` from an injection `α ↪ β`. -/
def finsetMap {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) : Finset α ↪ₘ Finset β :=
  ⟨Finset.map f, Finset.map_inter, Finset.map_injective f⟩

/-- Applying `InfEmbedding.finsetMap f` maps a finite set by `Finset.map f`. -/
@[simp, grind =] lemma finsetMap_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (s : Finset α) : finsetMap f s = s.map f := rfl

end InfEmbedding

open scoped InfEmbedding

/-- Every `OrderIso` between meet-semilattices induces an `InfEmbedding`. -/
def OrderIso.toInfEmbedding {α β : Type*} [SemilatticeInf α] [SemilatticeInf β] (e : α ≃o β) :
    α ↪ₘ β := ⟨e, e.map_inf, e.injective⟩

/-- Definitional unfolding of `OrderIso.toInfEmbedding`. -/
lemma OrderIso.toInfEmbedding_def {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (e : α ≃o β) : e.toInfEmbedding = ⟨e, e.map_inf, e.injective⟩ := rfl

/-- Applying `OrderIso.toInfEmbedding` evaluates the underlying order isomorphism. -/
@[simp, grind =] lemma OrderIso.toInfEmbedding_apply {α β : Type*} [SemilatticeInf α]
    [SemilatticeInf β] (e : α ≃o β) (a : α) : e.toInfEmbedding a = e a := rfl

/-- A sub-meet-semilattice of a meet-semilattice `Y`: a subset closed under binary infima `⊓`. -/
@[ext]
structure SubsemilatticeInf (Y : Type*) [SemilatticeInf Y] where
  /-- Carrier set of the sub-meet-semilattice. -/
  carrier : Set Y
  /-- Closure under binary infima. -/
  infClosed' : InfClosed carrier

namespace SubsemilatticeInf

variable {Y : Type*} [SemilatticeInf Y]

/- `SubsemilatticeInf` is a new subobject bundle; its instances introduce no diamonds. -/
/-- `SetLike` instance for `SubsemilatticeInf`. -/
instance instSetLike : SetLike (SubsemilatticeInf Y) Y :=
  ⟨SubsemilatticeInf.carrier, fun S T h ↦ by cases S; cases T; congr⟩

/-- Partial order on `SubsemilatticeInf Y` by set inclusion. -/
instance instPartialOrder : PartialOrder (SubsemilatticeInf Y) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- The underlying set of a `SubsemilatticeInf` is closed under binary infima. -/
@[simp] lemma infClosed (S : SubsemilatticeInf Y) : InfClosed (S : Set Y) := S.infClosed'

/-- Restricted binary infimum on a `SubsemilatticeInf`. -/
instance instMinCoe (S : SubsemilatticeInf Y) : Min S :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val, S.infClosed a.property b.property⟩⟩

/-- Induced `SemilatticeInf` structure on a `SubsemilatticeInf`. -/
instance instSemilatticeInfCoe (S : SubsemilatticeInf Y) : SemilatticeInf S :=
  Subtype.coe_injective.semilatticeInf Subtype.val .rfl .rfl fun _ _ ↦ rfl

/-- Ambient coercion commutes with binary infimum on a `SubsemilatticeInf`. -/
@[simp, norm_cast, grind =] lemma coe_inf {S : SubsemilatticeInf Y} (a b : S) :
    ((a ⊓ b : S) : Y) = (a : Y) ⊓ (b : Y) := rfl

/-- Canonical `InfEmbedding` of a `SubsemilatticeInf` into its ambient meet-semilattice. -/
def subtype (S : SubsemilatticeInf Y) : S ↪ₘ Y :=
  ⟨Subtype.val, fun _ _ ↦ rfl, Subtype.coe_injective⟩

/-- Definitional unfolding of `SubsemilatticeInf.subtype`. -/
lemma subtype_def (S : SubsemilatticeInf Y) :
    S.subtype = ⟨Subtype.val, fun _ _ ↦ rfl, Subtype.coe_injective⟩ := rfl

/-- Applying `SubsemilatticeInf.subtype` coerces an element into the ambient meet-semilattice. -/
@[simp, grind =] lemma subtype_apply (S : SubsemilatticeInf Y) (a : S) :
    S.subtype a = (a : Y) := rfl

/-- Top `SubsemilatticeInf` spanning `Set.univ`. -/
instance instTop : Top (SubsemilatticeInf Y) := ⟨⟨univ, infClosed_univ⟩⟩

/-- Carrier set of `⊤ : SubsemilatticeInf Y` is `Set.univ`. -/
@[simp, norm_cast, grind =] lemma coe_top : ((⊤ : SubsemilatticeInf Y) : Set Y) = univ := rfl

/-- Every element of `Y` belongs to `⊤ : SubsemilatticeInf Y`. -/
@[simp, grind .] lemma mem_top (x : Y) : x ∈ (⊤ : SubsemilatticeInf Y) := trivial

/-- Sub-meet-semilattice generated by `s : Set Y` via `infClosure`. -/
def closure (s : Set Y) : SubsemilatticeInf Y := ⟨infClosure s, infClosed_infClosure⟩

/-- Definitional unfolding of `SubsemilatticeInf.closure`. -/
lemma closure_def (s : Set Y) : closure s = ⟨infClosure s, infClosed_infClosure⟩ := rfl

/-- Carrier set of `SubsemilatticeInf.closure s` is `infClosure s`. -/
@[simp, grind =] lemma coe_closure (s : Set Y) : (closure s : Set Y) = infClosure s := rfl

/-- Membership in `SubsemilatticeInf.closure s` holds iff `x ∈ infClosure s`. -/
@[simp, grind =] lemma mem_closure {s : Set Y} {x : Y} : x ∈ closure s ↔ x ∈ infClosure s :=
  Iff.rfl

/-- Every subset `s : Set Y` is contained in its generated sub-meet-semilattice `closure s`. -/
lemma subset_closure {s : Set Y} : s ⊆ closure s := subset_infClosure

/-- `closure s` is the least `SubsemilatticeInf` containing `s`. -/
@[simp] lemma closure_le {s : Set Y} {S : SubsemilatticeInf Y} : closure s ≤ S ↔ s ⊆ S :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ infClosure_min h S.infClosed⟩

/-- The sub-meet-semilattice generated by the carrier of `S` is `S` itself. -/
@[simp] lemma closure_coe (S : SubsemilatticeInf Y) : closure (S : Set Y) = S :=
  SetLike.coe_injective S.infClosed.infClosure_eq

/-- The sub-meet-semilattice generated by a finite set is finite. -/
theorem finite_closure {F : Set Y} (hF : F.Finite) : Finite (closure F) := hF.infClosure.to_subtype

/-- Explicit cardinality bound `(closure F : Set Y).ncard ≤ 2 ^ F.ncard - 1` for finite `F`. -/
theorem ncard_closure_le {F : Set Y} (hF : F.Finite) :
    (closure F : Set Y).ncard ≤ 2 ^ F.ncard - 1 := by
  classical
  obtain ⟨s, rfl⟩ := hF.exists_finset_coe; rw [coe_closure, Set.ncard_coe_finset]
  let P := {t ∈ s.powerset | t.Nonempty}
  let img := P.attach.image fun t ↦ t.val.inf' (Finset.mem_filter.mp t.property).2 id
  have hsub : infClosure (s : Set Y) ⊆ img := by
    rintro _ ⟨t, ht, hts, rfl⟩; refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    exact ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hts), ht⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  have hP : P = s.powerset.erase ∅ := by ext; simp [P, and_comm]
  calc (infClosure (s : Set Y)).ncard
      ≤ (img : Set Y).ncard := Set.ncard_le_ncard hsub img.finite_toSet
    _ ≤ P.attach.card := (Set.ncard_coe_finset img).le.trans Finset.card_image_le
    _ = 2 ^ s.card - 1 := by
      rw [Finset.card_attach, hP, Finset.card_erase_of_mem (Finset.empty_mem_powerset s),
        Finset.card_powerset]

end SubsemilatticeInf

/-- Range of an `InfHom` as a `SubsemilatticeInf` of the codomain. -/
def InfHom.range {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] (f : InfHom Y Z) :
    SubsemilatticeInf Z :=
  ⟨Set.range f, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, map_inf f a b⟩⟩

/-- Definitional unfolding of `InfHom.range`. -/
lemma InfHom.range_def {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] (f : InfHom Y Z) :
    f.range = ⟨Set.range f, by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, map_inf f a b⟩⟩ := rfl

/-- Carrier set of `InfHom.range f` is `Set.range f`. -/
@[simp, norm_cast, grind =] lemma InfHom.coe_range {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (f : InfHom Y Z) : (f.range : Set Z) = Set.range f := rfl

/-- Membership in `InfHom.range f` holds iff the element lies in the image of `f`. -/
@[simp, grind =] lemma InfHom.mem_range {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    {f : InfHom Y Z} {z : Z} : z ∈ f.range ↔ ∃ y : Y, f y = z := Iff.rfl

/-- Order isomorphism between `Y` and the range of `f : Y ↪ₘ Z`. -/
noncomputable def InfEmbedding.equivRange {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (f : Y ↪ₘ Z) : Y ≃o f.toInfHom.range :=
  OrderIso.ofMapInf (Equiv.ofInjective f f.inj') fun a b ↦ Subtype.ext (map_inf f a b)

/-- Definitional unfolding of `InfEmbedding.equivRange`. -/
lemma InfEmbedding.equivRange_def {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (f : Y ↪ₘ Z) : f.equivRange = OrderIso.ofMapInf (Z := f.toInfHom.range)
      (Equiv.ofInjective f f.inj') fun a b ↦ Subtype.ext (map_inf f a b) := rfl

/-- Coercing `InfEmbedding.equivRange f y` to the codomain yields `f y`. -/
@[simp, grind =] lemma InfEmbedding.coe_equivRange_apply {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (f : Y ↪ₘ Z) (y : Y) : (f.equivRange y : Z) = f y := rfl

/-- Applying `f` to `f.equivRange.symm z` recovers `(z : Z)`. -/
@[simp, grind =] lemma InfEmbedding.apply_equivRange_symm {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (f : Y ↪ₘ Z) (z : f.toInfHom.range) :
    f (f.equivRange.symm z) = (z : Z) :=
  congr_arg Subtype.val (f.equivRange.apply_symm_apply z)

/-- Inverse of `InfEmbedding.equivRange f` on `⟨f y, _⟩` recovers `y`. -/
@[simp, grind =] lemma InfEmbedding.equivRange_symm_apply {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (f : Y ↪ₘ Z) (y : Y) (hy : f y ∈ f.toInfHom.range) :
    f.equivRange.symm ⟨f y, hy⟩ = y := f.equivRange.symm_apply_apply y

/-- Principal-ideal meet-embedding `z ↦ {w : Z | w ≤ z}` into `Finset Z`. -/
def InfEmbedding.principalIdeal (Z : Type*) [SemilatticeInf Z] [Fintype Z] [DecidableEq Z]
    [DecidableLE Z] : Z ↪ₘ Finset Z :=
  ⟨fun z ↦ Finset.univ.filter (· ≤ z), fun _ _ ↦ by ext; simp, fun x y hxy ↦ le_antisymm
    ((Finset.mem_filter.mp ((Finset.ext_iff.mp hxy x).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩))).2)
    ((Finset.mem_filter.mp ((Finset.ext_iff.mp hxy y).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩))).2)⟩

/-- Applying `InfEmbedding.principalIdeal Z` returns the principal order ideal
`{w : Z | w ≤ z}`. -/
@[simp, grind =] lemma InfEmbedding.principalIdeal_apply (Z : Type*) [SemilatticeInf Z] [Fintype Z]
    [DecidableEq Z] [DecidableLE Z] (z : Z) :
    InfEmbedding.principalIdeal Z z = Finset.univ.filter (· ≤ z) := rfl

end SubsemilatticeAndInfEmbedding

section FirstOrderSemilatticeLanguage

open FirstOrder Set
open scoped InfEmbedding

namespace FirstOrder.Language

/-- Single binary function symbol for the first-order language of meet-semilattices. -/
inductive SemilatticeInfFunc : ℕ → Type
  /-- Binary meet symbol. -/
  | inf : SemilatticeInfFunc 2

namespace SemilatticeInfFunc

/- `SemilatticeInfFunc` is a new arity-indexed inductive family. -/
/-- At each arity `n`, `FirstOrder.Language.SemilatticeInfFunc` at `n` is a subsingleton. -/
instance instSubsingleton {n : ℕ} : Subsingleton (SemilatticeInfFunc n) :=
  ⟨fun a b ↦ by cases a; cases b; rfl⟩

/-- Decidable equality on `FirstOrder.Language.SemilatticeInfFunc` at arity `n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (SemilatticeInfFunc n) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

end SemilatticeInfFunc

/-- First-order language of meet-semilattices with one binary function symbol and no relations. -/
protected def semilatticeInf : Language := ⟨SemilatticeInfFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `FirstOrder.Language.semilatticeInf`. -/
lemma semilatticeInf_def : Language.semilatticeInf = ⟨SemilatticeInfFunc, fun _ ↦ Empty⟩ := rfl

namespace semilatticeInf

/- `Language.semilatticeInf` is a new language constant; its instances introduce no diamonds. -/
/-- `FirstOrder.Language.semilatticeInf` has no relation symbols at any arity. -/
instance instIsEmptyRelations {n : ℕ} : IsEmpty (Language.semilatticeInf.Relations n) :=
  inferInstanceAs (IsEmpty Empty)

/-- Each arity of `FirstOrder.Language.semilatticeInf` function symbols is a subsingleton. -/
instance instSubsingletonFunctions {n : ℕ} : Subsingleton (Language.semilatticeInf.Functions n) :=
  SemilatticeInfFunc.instSubsingleton

end semilatticeInf

/- Canonical `Language.semilatticeInf.Structure` on any `SemilatticeInf` type. -/
/-- Canonical structure for `FirstOrder.Language.semilatticeInf` interpreting meet as `⊓`. -/
instance instStructureSemilatticeInf (Y : Type*) [SemilatticeInf Y] :
    Language.semilatticeInf.Structure Y := ⟨fun | .inf, v => v 0 ⊓ v 1, fun r _ ↦ r.elim⟩

/-- Interpretation of the binary meet function symbol `SemilatticeInfFunc.inf` in `Y`. -/
@[simp] lemma funMap_semilatticeInf_inf {Y : Type*} [SemilatticeInf Y] (v : Fin 2 → Y) :
    Structure.funMap (L := Language.semilatticeInf) SemilatticeInfFunc.inf v = v 0 ⊓ v 1 := rfl

end FirstOrder.Language

/-- Equivalence between `Y ↪ₘ Z` and `Y ↪[Language.semilatticeInf] Z`. -/
def InfEmbedding.equivFirstOrderEmbedding {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] :
    (Y ↪ₘ Z) ≃ (Y ↪[Language.semilatticeInf] Z) :=
  ⟨fun f ↦ ⟨⟨f, f.inj'⟩, fun F v ↦ by cases F; exact map_inf f (v 0) (v 1), fun r _ ↦ r.elim⟩,
    fun g ↦ ⟨g, fun a b ↦ by simpa using g.map_fun Language.SemilatticeInfFunc.inf ![a, b],
      g.injective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `InfEmbedding.equivFirstOrderEmbedding` agrees with `f`. -/
@[simp, grind =] lemma InfEmbedding.equivFirstOrderEmbedding_apply {Y Z : Type*}
    [SemilatticeInf Y] [SemilatticeInf Z] (f : Y ↪ₘ Z) (y : Y) :
    InfEmbedding.equivFirstOrderEmbedding f y = f y := rfl

/-- Inverse evaluation of `InfEmbedding.equivFirstOrderEmbedding` agrees with `g`. -/
@[simp, grind =] lemma InfEmbedding.equivFirstOrderEmbedding_symm_apply {Y Z : Type*}
    [SemilatticeInf Y] [SemilatticeInf Z] (g : Y ↪[Language.semilatticeInf] Z) (y : Y) :
    InfEmbedding.equivFirstOrderEmbedding.symm g y = g y := rfl

/-- Equivalence between `Y ≃o Z` and `Y ≃[Language.semilatticeInf] Z` for meet-semilattices. -/
def OrderIso.equivFirstOrderEquiv {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z] :
    (Y ≃o Z) ≃ (Y ≃[Language.semilatticeInf] Z) :=
  ⟨fun e ↦ ⟨e.toEquiv, fun F v ↦ by cases F; exact e.map_inf (v 0) (v 1), fun r _ ↦ r.elim⟩,
    fun g ↦ OrderIso.ofMapInf g.toEquiv fun a b ↦
      g.map_fun Language.SemilatticeInfFunc.inf ![a, b],
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `OrderIso.equivFirstOrderEquiv` agrees with `e`. -/
@[simp, grind =] lemma OrderIso.equivFirstOrderEquiv_apply {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (e : Y ≃o Z) (y : Y) : OrderIso.equivFirstOrderEquiv e y = e y := rfl

/-- Inverse evaluation of `OrderIso.equivFirstOrderEquiv` agrees with `g`. -/
@[simp, grind =] lemma OrderIso.equivFirstOrderEquiv_symm_apply {Y Z : Type*} [SemilatticeInf Y]
    [SemilatticeInf Z] (g : Y ≃[Language.semilatticeInf] Z) (y : Y) :
    OrderIso.equivFirstOrderEquiv.symm g y = g y := rfl

namespace SubsemilatticeInf

variable {Y : Type*} [SemilatticeInf Y]

/-- Order isomorphism of `SubsemilatticeInf` with `FirstOrder.Language.Substructure`. -/
def equivSubstructure : SubsemilatticeInf Y ≃o Language.semilatticeInf.Substructure Y where
  toFun S :=
    { carrier := S
      fun_mem := fun F v hv ↦ by cases F; exact S.infClosed (hv 0) (hv 1) }
  invFun T :=
    { carrier := T
      infClosed' := fun a ha b hb ↦ by
        simpa [Language.funMap_semilatticeInf_inf] using T.fun_mem Language.SemilatticeInfFunc.inf
          ![a, b] (Fin.cases ha (Fin.cases hb fun i ↦ Fin.elim0 i)) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Carrier set of `S.equivSubstructure` coincides with `(S : Set Y)`. -/
@[simp, norm_cast, grind =] lemma coe_equivSubstructure (S : SubsemilatticeInf Y) :
    (S.equivSubstructure : Set Y) = S := rfl

/-- Membership in `S.equivSubstructure` coincides with membership in `S`. -/
@[simp, grind =] lemma mem_equivSubstructure {S : SubsemilatticeInf Y} {y : Y} :
    y ∈ S.equivSubstructure ↔ y ∈ S := Iff.rfl

/-- Carrier set of `SubsemilatticeInf.equivSubstructure.symm T` coincides with `(T : Set Y)`. -/
@[simp, norm_cast, grind =] lemma coe_equivSubstructure_symm
    (T : Language.semilatticeInf.Substructure Y) : (equivSubstructure.symm T : Set Y) = T := rfl

/-- Membership in `SubsemilatticeInf.equivSubstructure.symm T` coincides with membership in
`T`. -/
@[simp, grind =] lemma mem_equivSubstructure_symm {T : Language.semilatticeInf.Substructure Y}
    {y : Y} : y ∈ equivSubstructure.symm T ↔ y ∈ T := Iff.rfl

/-- `SubsemilatticeInf.equivSubstructure` intertwines `SubsemilatticeInf.closure` with
`FirstOrder.Language.Substructure.closure`. -/
@[simp] lemma equivSubstructure_closure (s : Set Y) :
    (closure s).equivSubstructure = Language.Substructure.closure Language.semilatticeInf s := by
  refine le_antisymm ?_ ?_
  · rw [← equivSubstructure.symm.le_iff_le]
    exact closure_le.mpr (Language.Substructure.subset_closure (L := Language.semilatticeInf))
  · rw [Language.Substructure.closure_le, coe_equivSubstructure]; exact subset_closure

/-- A `FirstOrder.Language.semilatticeInf` substructure is finitely generated iff finite. -/
theorem fg_equivSubstructure_iff {S : SubsemilatticeInf Y} :
    S.equivSubstructure.FG ↔ Finite S := by
  refine ⟨fun ⟨F, hF⟩ ↦ equivSubstructure.injective ((equivSubstructure_closure _).trans hF) ▸
    finite_closure F.finite_toSet, fun _ ↦ ?_⟩
  obtain ⟨F, hF⟩ := (Set.toFinite (S : Set Y)).exists_finset_coe
  exact ⟨F, by rw [← equivSubstructure_closure, hF, closure_coe]⟩

end SubsemilatticeInf

/-- Every finite sub-meet-semilattice isomorphism extends to a global automorphism. -/
def IsHomogeneousSemilattice (Y : Type*) [SemilatticeInf Y] : Prop :=
  ∀ (A B : SubsemilatticeInf Y) [Finite A] [Finite B] (φ : A ≃o B),
    ∃ σ : Y ≃o Y, ∀ a : A, σ a = φ a

/-- Definitional unfolding of `IsHomogeneousSemilattice`. -/
@[simp, grind =] lemma isHomogeneousSemilattice_iff {Y : Type*} [SemilatticeInf Y] :
    IsHomogeneousSemilattice Y ↔
      ∀ (A B : SubsemilatticeInf Y) [Finite A] [Finite B] (φ : A ≃o B),
        ∃ σ : Y ≃o Y, ∀ a : A, σ a = φ a := Iff.rfl

private lemma isUltrahomogeneous_of_equiv {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (hM : L.IsUltrahomogeneous M) :
    L.IsUltrahomogeneous N := fun S hS f ↦ by
  let r : S ↪[L] M := e.symm.toEmbedding.comp S.subtype
  have hFG : r.toHom.range.FG :=
    ((Language.Substructure.fg_iff_structure_fg S).mp hS).range r.toHom
  obtain ⟨g, hg⟩ := hM r.toHom.range hFG
    ((e.symm.toEmbedding.comp f).comp r.equivRange.symm.toEmbedding)
  refine ⟨e.comp (g.comp e.symm), Language.Embedding.ext fun x ↦ e.symm.injective ?_⟩
  have hx := DFunLike.congr_fun hg (r.equivRange x)
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
    Language.Equiv.symm_apply_apply, Language.Substructure.coe_subtype,
    Language.Embedding.equivRange_apply, r] at hx
  exact hx.trans (e.symm_apply_apply _).symm

private lemma isUltrahomogeneous_iff_of_equiv {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.IsUltrahomogeneous M ↔ L.IsUltrahomogeneous N :=
  ⟨isUltrahomogeneous_of_equiv e, isUltrahomogeneous_of_equiv e.symm⟩

/-- Equivalence of `IsHomogeneousSemilattice` and `FirstOrder.Language.IsUltrahomogeneous`. -/
theorem isHomogeneousSemilattice_iff_isUltrahomogeneous {Y : Type*} [SemilatticeInf Y] :
    IsHomogeneousSemilattice Y ↔ Language.semilatticeInf.IsUltrahomogeneous Y := by
  refine ⟨fun hHom S hFG f ↦ ?_, fun hUltra A B _ _ φ ↦ ?_⟩
  · let A : SubsemilatticeInf Y := SubsemilatticeInf.equivSubstructure.symm S
    have hEqS : A.equivSubstructure = S := SubsemilatticeInf.equivSubstructure.apply_symm_apply S
    have : Finite A := SubsemilatticeInf.fg_equivSubstructure_iff.mp (hEqS.symm ▸ hFG)
    let eAS : A ↪[Language.semilatticeInf] S :=
      ⟨⟨fun x ↦ ⟨x.val, x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)⟩,
        fun F _ ↦ by cases F; rfl, fun r _ ↦ r.elim⟩
    let fInf : A ↪ₘ Y := InfEmbedding.equivFirstOrderEmbedding.symm (f.comp eAS)
    have : Finite fInf.toInfHom.range := (Set.finite_range fInf).to_subtype
    obtain ⟨σ, hσ⟩ := hHom A fInf.toInfHom.range fInf.equivRange
    exact ⟨OrderIso.equivFirstOrderEquiv σ, Language.Embedding.ext fun x ↦
      (hσ ⟨x.val, x.property⟩).symm⟩
  · have hFG : A.equivSubstructure.FG := SubsemilatticeInf.fg_equivSubstructure_iff.mpr ‹Finite A›
    let eSub : A.equivSubstructure ↪[Language.semilatticeInf] A :=
      ⟨⟨fun x ↦ ⟨x.val, x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)⟩,
        fun F _ ↦ by cases F; rfl, fun r _ ↦ r.elim⟩
    obtain ⟨g, hg⟩ := hUltra A.equivSubstructure hFG
      ((InfEmbedding.equivFirstOrderEmbedding (φ.toInfEmbedding.trans B.subtype)).comp eSub)
    exact ⟨OrderIso.equivFirstOrderEquiv.symm g,
      fun a ↦ (DFunLike.congr_fun hg ⟨a.val, a.property⟩).symm⟩

/-- Order-isomorphic meet-semilattices are homogeneous simultaneously. -/
theorem OrderIso.isHomogeneousSemilattice_iff {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]
    (e : Y ≃o Z) : IsHomogeneousSemilattice Y ↔ IsHomogeneousSemilattice Z :=
  isHomogeneousSemilattice_iff_isUltrahomogeneous.trans
    ((isUltrahomogeneous_iff_of_equiv (OrderIso.equivFirstOrderEquiv e)).trans
      isHomogeneousSemilattice_iff_isUltrahomogeneous.symm)

end FirstOrderSemilatticeLanguage

section HomogeneousSemilatticeProperties

open Set

/-- Countable nonempty dense linear orders without endpoints are homogeneous. -/
theorem isHomogeneousSemilattice_of_countable_denseLinearOrder (M : Type*) [LinearOrder M]
    [Countable M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] :
    IsHomogeneousSemilattice M := by
  rw [isHomogeneousSemilattice_iff]; intro A B _ _ φ; classical
  have : Fintype A := Fintype.ofFinite A; cases nonempty_encodable M
  let p₀ : Order.PartialIso M M := ⟨(Finset.univ : Finset A).image fun a : A ↦ ((a : M), (φ a : M)),
    by rintro _ h₁ _ h₂; obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp h₁
       obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp h₂
       simp only [cmp, cmpUsing, Subtype.coe_lt_coe, φ.lt_iff_lt]⟩
  let tc : M ⊕ M → Order.Cofinal (Order.PartialIso M M) := fun p ↦
    Sum.recOn p (Order.PartialIso.definedAtLeft M) (Order.PartialIso.definedAtRight M)
  let I : Order.Ideal (Order.PartialIso M M) := Order.idealOfCofinals p₀ tc
  let F a := Order.PartialIso.funOfIdeal a I (Order.cofinal_meets_idealOfCofinals p₀ tc (.inl a))
  let G b := Order.PartialIso.invOfIdeal b I (Order.cofinal_meets_idealOfCofinals p₀ tc (.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a ↦ (F a).val) (fun b ↦ (G b).val) (fun a b ↦ by
    rcases (F a).prop with ⟨f, hf, ha⟩; rcases (G b).prop with ⟨g, hg, hb⟩
    rcases I.directed _ hf _ hg with ⟨m, -, fm, gm⟩
    exact m.prop (a, _) (fm ha) (_, b) (gm hb)), fun a ↦ ?_⟩
  rcases (F a.val).prop with ⟨f, hf, ha⟩
  rcases I.directed _ hf _ (Order.mem_idealOfCofinals p₀ tc) with ⟨m, -, fm, p₀m⟩
  have hcmp := m.prop (a.val, (F a.val).val) (fm ha) (a.val, (φ a).val)
    (p₀m (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  rw [cmp_self_eq_eq] at hcmp; dsimp [cmp, cmpUsing] at hcmp; split_ifs at hcmp
  exact le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)

/-- Any countable nonempty dense linear order without endpoints is order-isomorphic to `ℚ`. -/
theorem nonempty_orderIso_rat_of_countable_denseLinearOrder (M : Type*) [LinearOrder M]
    [Countable M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] :
    Nonempty (M ≃o ℚ) := Order.iso_of_countable_dense M ℚ

/-- Positive nontrivial witness: `ℚ` is a homogeneous meet-semilattice. -/
theorem Rat.isHomogeneousSemilattice : IsHomogeneousSemilattice ℚ :=
  isHomogeneousSemilattice_of_countable_denseLinearOrder ℚ

namespace SubsemilatticeInf

/-- Two-element chain `{β, α}` (`β < α`) as a `SubsemilatticeInf`. -/
def ofLt {Y : Type*} [SemilatticeInf Y] {β α : Y} (h : β < α) :
    SubsemilatticeInf Y := ⟨{β, α}, by
  rintro x (rfl | rfl) y (rfl | rfl) <;> simp [inf_eq_left.mpr h.le, inf_eq_right.mpr h.le]⟩

/-- Carrier set of `SubsemilatticeInf.ofLt h` is `{β, α}`. -/
@[simp, norm_cast, grind =] lemma coe_ofLt {Y : Type*} [SemilatticeInf Y]
    {β α : Y} (h : β < α) : (ofLt h : Set Y) = {β, α} := rfl

/-- Membership in `SubsemilatticeInf.ofLt h` holds iff the element equals `β` or `α`. -/
@[simp, grind =] lemma mem_ofLt {Y : Type*} [SemilatticeInf Y] {β α x : Y}
    (h : β < α) : x ∈ ofLt h ↔ x = β ∨ x = α := by
  rw [← SetLike.mem_coe, coe_ofLt, mem_insert_iff, mem_singleton_iff]

/- `SubsemilatticeInf.ofLt` has carrier `{β, α}`, so its `Finite` instance is diamond-free. -/
/-- The two-element chain `SubsemilatticeInf.ofLt h` is finite. -/
instance instFiniteOfLt {Y : Type*} [SemilatticeInf Y] {β α : Y} (h : β < α) :
    Finite (ofLt h) :=
  ((finite_singleton α).insert β).to_subtype

/-- For `β < α`, the chain `SubsemilatticeInf.ofLt h` has cardinality `2`. -/
theorem ncard_ofLt {Y : Type*} [SemilatticeInf Y] {β α : Y} (h : β < α) :
    (ofLt h : Set Y).ncard = 2 :=
  ncard_pair h.ne

/-- Sub-meet-semilattice `{α ⊓ γ, α, γ}` generated by a pair of elements `α, γ : Y`. -/
def ofPair {Y : Type*} [SemilatticeInf Y] (α γ : Y) :
    SubsemilatticeInf Y := ⟨{α ⊓ γ, α, γ}, by
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> simp [inf_comm]⟩

/-- Carrier set of `SubsemilatticeInf.ofPair α γ` is `{α ⊓ γ, α, γ}`. -/
@[simp, norm_cast, grind =] lemma coe_ofPair {Y : Type*} [SemilatticeInf Y]
    (α γ : Y) : (ofPair α γ : Set Y) = {α ⊓ γ, α, γ} := rfl

/-- Membership in `SubsemilatticeInf.ofPair α γ` holds iff `x ∈ {α ⊓ γ, α, γ}`. -/
@[simp, grind =] lemma mem_ofPair {Y : Type*} [SemilatticeInf Y] {α γ x : Y} :
    x ∈ ofPair α γ ↔ x = α ⊓ γ ∨ x = α ∨ x = γ := by
  rw [← SetLike.mem_coe, coe_ofPair, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff]

/- `SubsemilatticeInf.ofPair` has carrier `{α ⊓ γ, α, γ}`, so `Finite` is diamond-free. -/
/-- The pair-generated sub-meet-semilattice `SubsemilatticeInf.ofPair α γ` is finite. -/
instance instFiniteOfPair {Y : Type*} [SemilatticeInf Y] (α γ : Y) :
    Finite (ofPair α γ) :=
  (((finite_singleton γ).insert α).insert (α ⊓ γ)).to_subtype

/-- When `α` and `γ` are incomparable, `SubsemilatticeInf.ofPair α γ` has cardinality `3`. -/
theorem ncard_ofPair_of_incomparable {Y : Type*} [SemilatticeInf Y] {α γ : Y}
    (h₁ : ¬ α ≤ γ) (h₂ : ¬ γ ≤ α) : (ofPair α γ : Set Y).ncard = 3 := by
  rw [coe_ofPair, ncard_insert_of_notMem, ncard_pair fun h ↦ h₁ h.le]
  rintro (h | h)
  · exact h₁ (inf_eq_left.mp h)
  · exact h₂ (inf_eq_right.mp h)

end SubsemilatticeInf

private lemma exists_lt_of_nontrivial (Y : Type*) [SemilatticeInf Y] [Nontrivial Y] :
    ∃ x y : Y, x < y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y; by_cases hle : a ≤ b <;>
    [exact ⟨a, b, lt_of_le_of_ne hle hab⟩;
     exact ⟨a ⊓ b, a, lt_of_le_of_ne inf_le_left fun h ↦ hle (inf_eq_left.mp h)⟩]

namespace IsHomogeneousSemilattice

variable {Y : Type*} [SemilatticeInf Y]

/-- Point transitivity on a homogeneous meet-semilattice. -/
theorem exists_orderIso_apply_eq (hY : IsHomogeneousSemilattice Y) (a b : Y) :
    ∃ σ : Y ≃o Y, σ a = b := by
  let A : SubsemilatticeInf Y := ⟨{a}, infClosed_singleton⟩
  let B : SubsemilatticeInf Y := ⟨{b}, infClosed_singleton⟩
  have : Finite A := (finite_singleton a).to_subtype
  have : Finite B := (finite_singleton b).to_subtype
  let φ : A ≃o B := ⟨⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ ⟨a, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm,
    fun ⟨_, hy⟩ ↦ Subtype.ext hy.symm⟩, fun {x y} ↦ by
      have hx : x.val = a := x.property
      simp [← Subtype.coe_le_coe, hx, show y.val = a from y.property]⟩
  obtain ⟨σ, hσ⟩ := hY A B φ; exact ⟨σ, hσ ⟨a, rfl⟩⟩

/-- Strict 2-chain transitivity on a homogeneous meet-semilattice. -/
theorem exists_orderIso_of_lt_of_lt (hY : IsHomogeneousSemilattice Y) {β₁ α₁ β₂ α₂ : Y}
    (h₁ : β₁ < α₁) (h₂ : β₂ < α₂) : ∃ σ : Y ≃o Y, σ β₁ = β₂ ∧ σ α₁ = α₂ := by
  classical
  let A := SubsemilatticeInf.ofLt h₁; let B := SubsemilatticeInf.ofLt h₂
  let φ : A ≃o B :=
    { toFun := fun x ↦ if x.val = β₁ then ⟨β₂, .inl rfl⟩ else ⟨α₂, .inr rfl⟩
      invFun := fun y ↦ if y.val = β₂ then ⟨β₁, .inl rfl⟩ else ⟨α₁, .inr rfl⟩
      left_inv := by rintro ⟨_, rfl | rfl⟩ <;> simp [h₁.ne', h₂.ne']
      right_inv := by rintro ⟨_, rfl | rfl⟩ <;> simp [h₁.ne', h₂.ne']
      map_rel_iff' := by
        rintro ⟨_, rfl | rfl⟩ ⟨_, rfl | rfl⟩ <;>
          simp [← Subtype.coe_le_coe, h₁.ne', h₁.le, h₂.le, h₁.not_ge, h₂.not_ge] }
  obtain ⟨σ, hσ⟩ := hY A B φ
  exact ⟨σ, by simpa [φ] using hσ ⟨β₁, .inl rfl⟩, by simpa [φ, h₁.ne'] using hσ ⟨α₁, .inr rfl⟩⟩

/-- Incomparable-vee transitivity on a homogeneous meet-semilattice. -/
theorem exists_orderIso_of_incomparable (hY : IsHomogeneousSemilattice Y) {α₁ γ₁ α₂ γ₂ : Y}
    (h₁l : ¬ α₁ ≤ γ₁) (h₁r : ¬ γ₁ ≤ α₁) (h₂l : ¬ α₂ ≤ γ₂) (h₂r : ¬ γ₂ ≤ α₂) :
    ∃ σ : Y ≃o Y, σ α₁ = α₂ ∧ σ γ₁ = γ₂ := by
  classical
  let A := SubsemilatticeInf.ofPair α₁ γ₁
  let B := SubsemilatticeInf.ofPair α₂ γ₂
  have hα₁m : α₁ ≠ α₁ ⊓ γ₁ := fun h ↦ h₁l (inf_eq_left.mp h.symm)
  have hγ₁m : γ₁ ≠ α₁ ⊓ γ₁ := fun h ↦ h₁r (inf_eq_right.mp h.symm)
  have hα₁γ₁ : α₁ ≠ γ₁ := fun h ↦ h₁l h.le; have hα₂γ₂ : α₂ ≠ γ₂ := fun h ↦ h₂l h.le
  have hα₂m : α₂ ≠ α₂ ⊓ γ₂ := fun h ↦ h₂l (inf_eq_left.mp h.symm)
  have hγ₂m : γ₂ ≠ α₂ ⊓ γ₂ := fun h ↦ h₂r (inf_eq_right.mp h.symm)
  have hnα₁ : ¬ α₁ ≤ α₁ ⊓ γ₁ := fun h ↦ h₁l (h.trans inf_le_right)
  have hnγ₁ : ¬ γ₁ ≤ α₁ ⊓ γ₁ := fun h ↦ h₁r (h.trans inf_le_left)
  have hnα₂ : ¬ α₂ ≤ α₂ ⊓ γ₂ := fun h ↦ h₂l (h.trans inf_le_right)
  have hnγ₂ : ¬ γ₂ ≤ α₂ ⊓ γ₂ := fun h ↦ h₂r (h.trans inf_le_left)
  let φ : A ≃o B :=
    { toFun := fun x ↦ if x.val = α₁ then ⟨α₂, .inr (.inl rfl)⟩
        else if x.val = γ₁ then ⟨γ₂, .inr (.inr rfl)⟩ else ⟨α₂ ⊓ γ₂, .inl rfl⟩
      invFun := fun y ↦ if y.val = α₂ then ⟨α₁, .inr (.inl rfl)⟩
        else if y.val = γ₂ then ⟨γ₁, .inr (.inr rfl)⟩ else ⟨α₁ ⊓ γ₁, .inl rfl⟩
      left_inv := by
        rintro ⟨_, rfl | rfl | rfl⟩ <;>
          simp [hα₁m.symm, hγ₁m.symm, hα₁γ₁.symm, hα₂m.symm, hγ₂m.symm, hα₂γ₂.symm]
      right_inv := by
        rintro ⟨_, rfl | rfl | rfl⟩ <;>
          simp [hα₁m.symm, hγ₁m.symm, hα₁γ₁.symm, hα₂m.symm, hγ₂m.symm, hα₂γ₂.symm]
      map_rel_iff' := by
        rintro ⟨_, rfl | rfl | rfl⟩ ⟨_, rfl | rfl | rfl⟩ <;>
          simp [← Subtype.coe_le_coe, hα₁m.symm, hγ₁m.symm, hα₁γ₁.symm,
            h₁l, h₁r, h₂l, h₂r, hnα₁, hnγ₁, hnα₂, hnγ₂] }
  obtain ⟨σ, hσ⟩ := hY A B φ
  exact ⟨σ, by simpa [φ] using hσ ⟨α₁, .inr (.inl rfl)⟩,
    by simpa [φ, hα₁γ₁.symm] using hσ ⟨γ₁, .inr (.inr rfl)⟩⟩

/-- No nontrivial homogeneous meet-semilattice has a maximal element. -/
theorem noMaxOrder [Nontrivial Y] (hY : IsHomogeneousSemilattice Y) : NoMaxOrder Y :=
  ⟨fun a ↦ by
    obtain ⟨x, y, hxy⟩ := exists_lt_of_nontrivial Y
    obtain ⟨σ, rfl⟩ := hY.exists_orderIso_apply_eq x a
    exact ⟨σ y, σ.lt_iff_lt.mpr hxy⟩⟩

/-- No nontrivial homogeneous meet-semilattice has a minimal element. -/
theorem noMinOrder [Nontrivial Y] (hY : IsHomogeneousSemilattice Y) : NoMinOrder Y :=
  ⟨fun a ↦ by
    obtain ⟨x, y, hxy⟩ := exists_lt_of_nontrivial Y
    obtain ⟨σ, rfl⟩ := hY.exists_orderIso_apply_eq y a
    exact ⟨σ x, σ.lt_iff_lt.mpr hxy⟩⟩

/-- Every nontrivial homogeneous meet-semilattice is infinite. -/
theorem infinite [Nontrivial Y] (hY : IsHomogeneousSemilattice Y) : Infinite Y := by
  by_contra hFin; rw [not_infinite_iff_finite] at hFin
  have : NoMaxOrder Y := hY.noMaxOrder; obtain ⟨a⟩ := (inferInstance : Nonempty Y)
  obtain ⟨m, -, hm⟩ := Set.Finite.exists_maximal (Set.toFinite (univ : Set Y)) ⟨a, mem_univ a⟩
  obtain ⟨b, hmb⟩ := exists_gt m; exact hmb.not_ge (hm (mem_univ b) hmb.le)

/-- Every finite homogeneous meet-semilattice is a subsingleton. -/
theorem subsingleton_of_finite [Finite Y] (hY : IsHomogeneousSemilattice Y) : Subsingleton Y := by
  by_contra hN; rw [not_subsingleton_iff_nontrivial] at hN; exact hY.infinite.false

/-- Every nontrivial homogeneous meet-semilattice is densely ordered. -/
theorem denselyOrdered [Nontrivial Y] (hY : IsHomogeneousSemilattice Y) : DenselyOrdered Y :=
  ⟨fun a b hab ↦ by
    have : NoMaxOrder Y := hY.noMaxOrder; obtain ⟨c, hbc⟩ := exists_gt b
    obtain ⟨σ, hσa, hσc⟩ := hY.exists_orderIso_of_lt_of_lt (hab.trans hbc) hab
    exact ⟨σ b, by simpa [hσa] using σ.lt_iff_lt.mpr hab,
      by simpa [hσc] using σ.lt_iff_lt.mpr hbc⟩⟩

end IsHomogeneousSemilattice

/-- Negative nontrivial witness: `Bool` is not a homogeneous meet-semilattice. -/
theorem not_isHomogeneousSemilattice_bool : ¬ IsHomogeneousSemilattice Bool :=
  fun h ↦ Bool.false_ne_true (@Subsingleton.elim Bool h.subsingleton_of_finite false true)

end HomogeneousSemilatticeProperties

section JointEmbeddingAndFilterAmalgamation

open Set
open scoped InfEmbedding

namespace InfEmbedding

/-- Left product meet-embedding `a ↦ (a, b₀)` into `A × B` for a chosen `b₀ : B`. -/
def inl {A B : Type*} [Min A] [SemilatticeInf B] (b₀ : B) : A ↪ₘ A × B :=
  ⟨fun a ↦ (a, b₀), fun _ _ ↦ Prod.ext rfl (inf_idem b₀).symm, fun _ _ ↦ congrArg Prod.fst⟩


/-- Applying `InfEmbedding.inl b₀` maps `a` to `(a, b₀)`. -/
@[simp, grind =] lemma inl_apply {A B : Type*} [Min A] [SemilatticeInf B] (b₀ : B) (a : A) :
    inl b₀ a = (a, b₀) := rfl

/-- Right product meet-embedding `b ↦ (a₀, b)` into `A × B` for a chosen `a₀ : A`. -/
def inr {A B : Type*} [SemilatticeInf A] [Min B] (a₀ : A) : B ↪ₘ A × B :=
  ⟨fun b ↦ (a₀, b), fun _ _ ↦ Prod.ext (inf_idem a₀).symm rfl, fun _ _ ↦ congrArg Prod.snd⟩


/-- Applying `InfEmbedding.inr a₀` maps `b` to `(a₀, b)`. -/
@[simp, grind =] lemma inr_apply {A B : Type*} [SemilatticeInf A] [Min B] (a₀ : A) (b : B) :
    inr a₀ b = (a₀, b) := rfl

/-- Whenever `B` is nonempty, `A` embeds into the product meet-semilattice `A × B`. -/
theorem nonempty_prod_left (A B : Type*) [Min A] [SemilatticeInf B] [Nonempty B] :
    Nonempty (A ↪ₘ A × B) :=
  let ⟨b₀⟩ := ‹Nonempty B›; ⟨inl b₀⟩

/-- Whenever `A` is nonempty, `B` embeds into the product meet-semilattice `A × B`. -/
theorem nonempty_prod_right (A B : Type*) [SemilatticeInf A] [Min B] [Nonempty A] :
    Nonempty (B ↪ₘ A × B) :=
  let ⟨a₀⟩ := ‹Nonempty A›; ⟨inr a₀⟩

end InfEmbedding

/-- A (possibly empty or improper) meet-filter on `Y`: an upward-closed subset closed under `⊓`. -/
@[ext]
structure InfFilter (Y : Type*) [SemilatticeInf Y] where
  /-- Underlying carrier set of the meet-filter. -/
  carrier : Set Y
  /-- Upward closure of the carrier set. -/
  upper' : IsUpperSet carrier
  /-- Closure of the carrier set under binary infima. -/
  infClosed' : InfClosed carrier

namespace InfFilter

variable {Y Z : Type*} [SemilatticeInf Y] [SemilatticeInf Z]

/- `InfFilter` is a new filter bundle; `SetLike` and `Finite` introduce no diamonds. -/
/-- `SetLike` instance identifying a meet-filter with its carrier set. -/
instance instSetLike : SetLike (InfFilter Y) Y :=
  ⟨InfFilter.carrier, fun F G h ↦ by cases F; cases G; congr⟩

/-- On a finite meet-semilattice, `InfFilter Y` is finite. -/
instance instFinite [Finite Y] : Finite (InfFilter Y) :=
  Finite.of_injective (SetLike.coe : InfFilter Y → Set Y) SetLike.coe_injective

/-- Principal meet-filter `Set.Ici x` generated by `x : Y`. -/
def principal (x : Y) : InfFilter Y := ⟨Ici x, IsUpperSet.Ici x, fun _ ha _ hb ↦ le_inf ha hb⟩

/-- Definitional unfolding of `InfFilter.principal`. -/
lemma principal_def (x : Y) :
    principal x = ⟨Ici x, IsUpperSet.Ici x, fun _ ha _ hb ↦ le_inf ha hb⟩ := rfl

/-- Carrier set of `InfFilter.principal x` is `Set.Ici x`. -/
@[simp, norm_cast, grind =] lemma coe_principal (x : Y) : (principal x : Set Y) = Ici x := rfl

/-- Membership in `InfFilter.principal x` holds iff `x ≤ y`. -/
@[simp, grind =] lemma mem_principal {x y : Y} : y ∈ principal x ↔ x ≤ y := Iff.rfl

/-- Preimage of a meet-filter along an `InfHom`. -/
def comap (f : InfHom Y Z) (F : InfFilter Z) : InfFilter Y :=
  ⟨f ⁻¹' F, fun _ _ hab ha ↦ F.upper' (OrderHomClass.mono f hab) ha, F.infClosed'.preimage f⟩


/-- Carrier set of `InfFilter.comap f F` is `f ⁻¹' F`. -/
@[simp, norm_cast, grind =] lemma coe_comap (f : InfHom Y Z) (F : InfFilter Z) :
    (comap f F : Set Y) = f ⁻¹' F := rfl

/-- Membership in `InfFilter.comap f F` holds iff `f y ∈ F`. -/
@[simp, grind =] lemma mem_comap {f : InfHom Y Z} {F : InfFilter Z} {y : Y} :
    y ∈ comap f F ↔ f y ∈ F := Iff.rfl

/-- Pushforward meet-filter `{z : Z | ∃ y ∈ F, e y ≤ z}` along `e : Y ↪ₘ Z`. -/
def mapEmbedding (e : Y ↪ₘ Z) (F : InfFilter Y) : InfFilter Z :=
  ⟨{z : Z | ∃ y ∈ F, e y ≤ z}, fun _ _ hz ⟨y, hy, hyz⟩ ↦ ⟨y, hy, hyz.trans hz⟩,
    fun _ ⟨y₁, hy₁, h₁⟩ _ ⟨y₂, hy₂, h₂⟩ ↦
      ⟨y₁ ⊓ y₂, F.infClosed' hy₁ hy₂, (map_inf e y₁ y₂).le.trans (inf_le_inf h₁ h₂)⟩⟩


/-- Carrier set of `InfFilter.mapEmbedding e F`. -/
@[simp, norm_cast, grind =] lemma coe_mapEmbedding (e : Y ↪ₘ Z) (F : InfFilter Y) :
    (mapEmbedding e F : Set Z) = {z : Z | ∃ y ∈ F, e y ≤ z} := rfl

/-- Membership in `InfFilter.mapEmbedding e F` holds iff some `y ∈ F` satisfies `e y ≤ z`. -/
@[simp, grind =] lemma mem_mapEmbedding {e : Y ↪ₘ Z} {F : InfFilter Y} {z : Z} :
    z ∈ mapEmbedding e F ↔ ∃ y ∈ F, e y ≤ z := Iff.rfl

/-- Pulling back `InfFilter.mapEmbedding e F` along `e` recovers `F`. -/
@[simp] theorem comap_mapEmbedding (e : Y ↪ₘ Z) (F : InfFilter Y) :
    comap e.toInfHom (mapEmbedding e F) = F := by
  ext y; refine ⟨fun h ↦ ?_, fun hy ↦ ⟨y, hy, le_rfl⟩⟩
  rcases h with ⟨w, hw, hwy⟩; exact F.upper' (e.map_le_map_iff.mp hwy) hw

end InfFilter

/- Explicit universe `w` keeps the amalgam `C : Type w` in the same universe as `B₁, B₂`. -/
/-- Amalgamation property for finite meet-semilattices via compatible meet-filter pairs. -/
theorem InfEmbedding.exists_amalgamation_finite.{w} {A : Type*} {B₁ B₂ : Type w}
    [SemilatticeInf A] [SemilatticeInf B₁] [SemilatticeInf B₂] [Finite B₁] [Finite B₂]
    (e₁ : A ↪ₘ B₁) (e₂ : A ↪ₘ B₂) :
    ∃ (C : Type w) (_ : SemilatticeInf C) (_ : Finite C) (_ : Nonempty C)
      (f₁ : B₁ ↪ₘ C) (f₂ : B₂ ↪ₘ C), e₁.trans f₁ = e₂.trans f₂ := by
  let I : Type w := {p : InfFilter B₁ × InfFilter B₂ //
    InfFilter.comap e₁.toInfHom p.1 = InfFilter.comap e₂.toInfHom p.2}
  let mkL : B₁ → I := fun x ↦ ⟨(InfFilter.principal x,
    InfFilter.mapEmbedding e₂ (InfFilter.comap e₁.toInfHom (InfFilter.principal x))),
    (InfFilter.comap_mapEmbedding e₂ _).symm⟩
  let mkR : B₂ → I := fun x ↦ ⟨(InfFilter.mapEmbedding e₁
    (InfFilter.comap e₂.toInfHom (InfFilter.principal x)), InfFilter.principal x),
    InfFilter.comap_mapEmbedding e₁ _⟩
  let f₁ : B₁ ↪ₘ Set I := ⟨fun b₁ ↦ {p : I | b₁ ∈ p.val.1}, fun _ _ ↦ Set.ext fun p ↦
    ⟨fun h ↦ ⟨p.val.1.upper' inf_le_left h, p.val.1.upper' inf_le_right h⟩,
      fun ⟨hx, hy⟩ ↦ p.val.1.infClosed' hx hy⟩, fun x y hxy ↦ le_antisymm
      ((Set.ext_iff.mp hxy (mkL x)).mp le_rfl) ((Set.ext_iff.mp hxy (mkL y)).mpr le_rfl)⟩
  let f₂ : B₂ ↪ₘ Set I := ⟨fun b₂ ↦ {p : I | b₂ ∈ p.val.2}, fun _ _ ↦ Set.ext fun p ↦
    ⟨fun h ↦ ⟨p.val.2.upper' inf_le_left h, p.val.2.upper' inf_le_right h⟩,
      fun ⟨hx, hy⟩ ↦ p.val.2.infClosed' hx hy⟩, fun x y hxy ↦ le_antisymm
      ((Set.ext_iff.mp hxy (mkR x)).mp le_rfl) ((Set.ext_iff.mp hxy (mkR y)).mpr le_rfl)⟩
  exact ⟨Set I, inferInstance, inferInstance, ⟨∅⟩, f₁, f₂,
    InfEmbedding.ext (funext fun a ↦ Set.ext fun p : I ↦ SetLike.ext_iff.mp p.property a)⟩

end JointEmbeddingAndFilterAmalgamation

module

public import PaperLib.CategoryTheory.Sites.HeytingSieve.LawvereTierney
public import Mathlib.CategoryTheory.Subfunctor.Subobject
public import Mathlib.Order.Heyting.Regular

/-!
# Subpresheaf Nuclei, Frames of Subsheaves, and Categorical Subobjects

This module extends sieve closure from representable presheaves to arbitrary presheaves
`F : Cᵒᵖ ⥤ Type w` and constructs the frame of `J`-closed subpresheaves, identifying it with
subsheaves and categorical `Subobject`s when `F` is a `J`-sheaf:

- **Unconditional frame nucleus on `Subfunctor F` and `Subfunctor.ClosedSubfunctor J F`**:
  without assuming `F` is a sheaf or `J`-separated, `Subfunctor.sheafify J` is inflationary,
  monotone (`Subfunctor.sheafify_mono`), idempotent (`Subfunctor.sheafify_idem`), and preserves
  `⊤` and binary `⊓` (`Subfunctor.sheafify_top`, `Subfunctor.sheafify_inf`), assembling into
  `Subfunctor.closureOperator J F`. Closedness (`Subfunctor.IsClosed J`) is stable under `⊤`,
  `⊓`, `sInf`, and Heyting implication (`Subfunctor.IsClosed.himp`), making
  `Subfunctor.ClosedSubfunctor J F` an `Order.Frame` with Galois insertion
  `Subfunctor.giSheafify J F` and surjective frame homomorphism `Subfunctor.sheafifyFrameHom J F`.
  Under `GrothendieckTopology.dense`, `Subfunctor.ClosedSubfunctor` is a `CompleteBooleanAlgebra`
  (`Subfunctor.ClosedSubfunctor.instCompleteBooleanAlgebraDense`).
- **Subsheaves, categorical `Subobject`s, and Yoneda compatibility**:
  for a `J`-sheaf `F`, `Subfunctor.isClosed_iff_isSheaf` equates `G.IsClosed J` with
  `Presieve.IsSheaf J G.toFunctor`. At arbitrary universe `w`, `Sheaf.mono_iff_mono_hom` shows
  that `sheafToPresheaf J (Type w)` preserves and reflects monomorphisms without `HasSheafify`,
  yielding `Subfunctor.ClosedSubfunctor.orderIsoSubobjectSheaf ℱ :
  Subfunctor.ClosedSubfunctor J ℱ.obj ≃o Subobject ℱ`. On `yoneda.obj X`,
  `Sieve.orderIsoSubfunctorYoneda_close` intertwines `J.close` with `Subfunctor.sheafify J` and
  restricts to `GrothendieckTopology.ClosedSieve.orderIsoClosedSubfunctorYoneda J X`.

## Main declarations

- `CategoryTheory.Subfunctor.mem_sheafify_iff`,
  `CategoryTheory.Subfunctor.pullback_sieveOfSection`,
  `CategoryTheory.Subfunctor.sieveOfSection_top`,
  `CategoryTheory.Subfunctor.sieveOfSection_inf`,
  `CategoryTheory.Subfunctor.sheafify_mono`,
  `CategoryTheory.Subfunctor.sheafify_idem`,
  `CategoryTheory.Subfunctor.sheafify_top`,
  `CategoryTheory.Subfunctor.sheafify_inf`,
  `CategoryTheory.Subfunctor.closureOperator`: unconditional frame-nucleus laws on `Subfunctor F`.
- `CategoryTheory.Subfunctor.IsClosed`,
  `CategoryTheory.Subfunctor.IsClosed.himp`,
  `CategoryTheory.Subfunctor.ClosedSubfunctor`,
  `CategoryTheory.Subfunctor.ClosedSubfunctor.instFrame`,
  `CategoryTheory.Subfunctor.giSheafify`,
  `CategoryTheory.Subfunctor.sheafifyFrameHom`,
  `CategoryTheory.Subfunctor.sheafifyFrameHom_surjective`,
  `CategoryTheory.Subfunctor.ClosedSubfunctor.instCompleteBooleanAlgebraDense`: `J`-closed
  subpresheaves, frame structure, surjective sheafification `FrameHom`, and dense Booleanity.
- `CategoryTheory.Subfunctor.isClosed_iff_isSheaf`,
  `CategoryTheory.Sheaf.mono_iff_mono_hom`,
  `CategoryTheory.Subfunctor.ClosedSubfunctor.orderIsoSubobjectSheaf`,
  `CategoryTheory.Sieve.orderIsoSubfunctorYoneda_close`,
  `CategoryTheory.GrothendieckTopology.ClosedSieve.orderIsoClosedSubfunctorYoneda`: subsheaves,
  categorical `Subobject`s in `Sheaf J (Type w)`, and representable compatibility.

## References

* David Pym, Eike Ritter, Edmund Robinson, *Categorical Proof-Theoretic Semantics*,
  arXiv:2302.09031 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

/-! ### 1. Unconditional frame nucleus on `Subfunctor F` and `Subfunctor.ClosedSubfunctor J F` -/

namespace Subfunctor

section Nucleus

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type w}

/-- Membership of `s : F.obj U` in `(G.sheafify J).obj U` is equivalent to
`G.sieveOfSection s ∈ J (unop U)`. -/
@[simp, grind =]
theorem mem_sheafify_iff {G : Subfunctor F} {U : Cᵒᵖ} {s : F.obj U} :
    s ∈ (G.sheafify J).obj U ↔ G.sieveOfSection s ∈ J (unop U) := Iff.rfl

/-- Pulling back `G.sieveOfSection s` along `f : W ⟶ unop U` gives
`G.sieveOfSection (F.map f.op s)`. -/
@[simp]
theorem pullback_sieveOfSection (G : Subfunctor F) {U : Cᵒᵖ} (s : F.obj U) {W : C}
    (f : W ⟶ unop U) :
    (G.sieveOfSection s).pullback f = G.sieveOfSection (F.map f.op s) := by
  ext Z g; simp [op_comp, Functor.map_comp]

/-- The residual sieve of any section with respect to `⊤ : Subfunctor F` is `⊤`. -/
@[simp]
theorem sieveOfSection_top {U : Cᵒᵖ} (s : F.obj U) :
    (⊤ : Subfunctor F).sieveOfSection s = ⊤ := by ext V f; simp

/-- The residual sieve of any section with respect to `⊥ : Subfunctor F` is `⊥`. -/
@[simp]
theorem sieveOfSection_bot {U : Cᵒᵖ} (s : F.obj U) :
    (⊥ : Subfunctor F).sieveOfSection s = ⊥ := by ext V f; simp

/-- Residual sieves commute with binary meets of subpresheaves. -/
@[simp]
theorem sieveOfSection_inf (G₁ G₂ : Subfunctor F) {U : Cᵒᵖ} (s : F.obj U) :
    (G₁ ⊓ G₂).sieveOfSection s = G₁.sieveOfSection s ⊓ G₂.sieveOfSection s := by
  ext V f; rfl

/-- `Subfunctor.sheafify J` is monotone on `Subfunctor F` for any presheaf `F`. -/
@[gcongr]
theorem sheafify_mono {G₁ G₂ : Subfunctor F} (h : G₁ ≤ G₂) :
    G₁.sheafify J ≤ G₂.sheafify J :=
  fun _ _ hs ↦ J.superset_covering (fun _ _ hf ↦ h _ hf) hs

/-- `Subfunctor.sheafify J` is unconditionally idempotent for any presheaf `F`. -/
@[simp]
theorem sheafify_idem (G : Subfunctor F) :
    (G.sheafify J).sheafify J = G.sheafify J := by
  refine le_antisymm (fun U s hs ↦ ?_) ((G.sheafify J).le_sheafify J)
  refine J.transitive hs (G.sieveOfSection s) fun _ f hf ↦ ?_
  rwa [pullback_sieveOfSection]

/-- `Subfunctor.sheafify J` preserves the top subpresheaf `⊤`. -/
@[simp]
theorem sheafify_top (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    (⊤ : Subfunctor F).sheafify J = ⊤ :=
  top_unique ((⊤ : Subfunctor F).le_sheafify J)

/-- `Subfunctor.sheafify J` preserves binary meets `⊓` for any presheaf `F`. -/
@[simp]
theorem sheafify_inf (G₁ G₂ : Subfunctor F) :
    (G₁ ⊓ G₂).sheafify J = G₁.sheafify J ⊓ G₂.sheafify J := by
  ext U s; simp [mem_sheafify_iff, sieveOfSection_inf]

/-- Subpresheaf `J`-closure packaged as `ClosureOperator (Subfunctor F)` for any `F`. -/
def closureOperator (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    ClosureOperator (Subfunctor F) where
  toFun G := G.sheafify J
  monotone' _ _ h := sheafify_mono h
  le_closure' G := G.le_sheafify J
  idempotent' G := G.sheafify_idem

/-- Definitional expansion of `Subfunctor.closureOperator`. -/
theorem closureOperator_def (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    ⇑(closureOperator J F) = fun G : Subfunctor F ↦ G.sheafify J := rfl

/-- Evaluation of `Subfunctor.closureOperator J F` on a subfunctor `G`. -/
@[simp, grind =]
theorem closureOperator_apply (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w)
    (G : Subfunctor F) : closureOperator J F G = G.sheafify J := rfl

/-- A subpresheaf `G : Subfunctor F` of an arbitrary presheaf `F` is `J`-closed if
`G.sheafify J = G`. -/
def IsClosed (J : GrothendieckTopology C) (G : Subfunctor F) : Prop :=
  G.sheafify J = G

/-- Definitional expansion of `Subfunctor.IsClosed`. -/
theorem isClosed_def (J : GrothendieckTopology C) (G : Subfunctor F) :
    G.IsClosed J = (G.sheafify J = G) := rfl

/-- `G` is `J`-closed iff `G.sheafify J = G`. -/
@[simp, grind =]
theorem isClosed_iff {G : Subfunctor F} : G.IsClosed J ↔ G.sheafify J = G := Iff.rfl

/-- A subpresheaf `G` is `J`-closed iff `G.sheafify J ≤ G`. -/
theorem isClosed_iff_sheafify_le {G : Subfunctor F} :
    G.IsClosed J ↔ G.sheafify J ≤ G :=
  ⟨Eq.le, fun h ↦ le_antisymm h (G.le_sheafify J)⟩

/-- If `G₂` is `J`-closed and `G₁ ≤ G₂`, then `G₁.sheafify J ≤ G₂`. -/
theorem sheafify_le_of_isClosed {G₁ G₂ : Subfunctor F} (h : G₁ ≤ G₂)
    (hG₂ : G₂.IsClosed J) : G₁.sheafify J ≤ G₂ :=
  hG₂.symm ▸ sheafify_mono h

/-- `G.sheafify J` is `J`-closed for every subpresheaf `G`. -/
theorem isClosed_sheafify (J : GrothendieckTopology C) (G : Subfunctor F) :
    (G.sheafify J).IsClosed J :=
  G.sheafify_idem

/-- `⊤ : Subfunctor F` is `J`-closed for every Grothendieck topology `J`. -/
theorem IsClosed.top (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    (⊤ : Subfunctor F).IsClosed J :=
  sheafify_top J F

/-- Binary meets of `J`-closed subpresheaves are `J`-closed. -/
theorem IsClosed.inf {G₁ G₂ : Subfunctor F} (h₁ : G₁.IsClosed J) (h₂ : G₂.IsClosed J) :
    (G₁ ⊓ G₂).IsClosed J := by
  have e₁ : G₁.sheafify J = G₁ := h₁
  have e₂ : G₂.sheafify J = G₂ := h₂
  rw [isClosed_iff, sheafify_inf, e₁, e₂]

/-- Arbitrary infima of `J`-closed subpresheaves are `J`-closed. -/
theorem IsClosed.sInf {𝒮 : Set (Subfunctor F)} (h : ∀ G ∈ 𝒮, G.IsClosed J) :
    (sInf 𝒮).IsClosed J :=
  (closureOperator J F).isClosed_iff.1 <|
    (closureOperator J F).sInf_isClosed fun G hG ↦ (closureOperator J F).isClosed_iff.2 (h G hG)

/-- Exponential ideal property: if `G₂` is `J`-closed and `G₁ : Subfunctor F` is arbitrary, then
`G₁ ⇨ G₂` is `J`-closed. -/
theorem IsClosed.himp {G₁ G₂ : Subfunctor F} (h₂ : G₂.IsClosed J) :
    (G₁ ⇨ G₂).IsClosed J := by
  refine isClosed_iff_sheafify_le.2 (le_himp_iff.2 ?_)
  calc (G₁ ⇨ G₂).sheafify J ⊓ G₁
    _ ≤ (G₁ ⇨ G₂).sheafify J ⊓ G₁.sheafify J := inf_le_inf_left _ (G₁.le_sheafify J)
    _ = ((G₁ ⇨ G₂) ⊓ G₁).sheafify J := (sheafify_inf (G₁ ⇨ G₂) G₁).symm
    _ ≤ G₂.sheafify J := sheafify_mono himp_inf_le
    _ = G₂ := h₂

/-- Sheafifying any subpresheaf `G` with respect to the trivial (`⊥`) Grothendieck topology yields
`G`. -/
@[simp]
theorem sheafify_bot_topology (G : Subfunctor F) :
    G.sheafify (⊥ : GrothendieckTopology C) = G := by
  refine le_antisymm (fun U s hs ↦ ?_) (G.le_sheafify ⊥)
  rw [mem_sheafify_iff, GrothendieckTopology.bot_covering, ← Sieve.id_mem_iff_eq_top] at hs
  simpa using hs

/-- Every subpresheaf is closed with respect to the trivial (`⊥`) Grothendieck topology. -/
theorem isClosed_bot_topology (G : Subfunctor F) :
    G.IsClosed (⊥ : GrothendieckTopology C) :=
  sheafify_bot_topology G

/-- Sheafifying any subpresheaf `G` with respect to the discrete (`⊤`) Grothendieck topology
yields `⊤`. -/
@[simp]
theorem sheafify_top_topology (G : Subfunctor F) :
    G.sheafify (⊤ : GrothendieckTopology C) = ⊤ :=
  eq_top_iff.2 fun U _ _ ↦
    (mem_sheafify_iff (J := ⊤)).2 (GrothendieckTopology.top_covering (X := unop U))

/-- Under the discrete (`⊤`) Grothendieck topology, `G` is closed iff `G = ⊤`. -/
theorem isClosed_top_topology_iff {G : Subfunctor F} :
    G.IsClosed (⊤ : GrothendieckTopology C) ↔ G = ⊤ := by
  rw [isClosed_iff, sheafify_top_topology, eq_comm]

/-- The type of `J`-closed subpresheaves of an arbitrary presheaf `F : Cᵒᵖ ⥤ Type w`. -/
def ClosedSubfunctor (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) : Type (max u w) :=
  Subtype (Subfunctor.IsClosed J (F := F))

/-- Definitional expansion of `Subfunctor.ClosedSubfunctor`. -/
theorem ClosedSubfunctor_def (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    ClosedSubfunctor J F = Subtype (Subfunctor.IsClosed J (F := F)) := rfl

/-- Galois insertion between `Subfunctor F` and `ClosedSubfunctor J F`. -/
def giSheafify (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    GaloisInsertion
      (fun G ↦ (⟨G.sheafify J, isClosed_sheafify J G⟩ : ClosedSubfunctor J F))
      Subtype.val where
  choice G hG := ⟨G, isClosed_iff_sheafify_le.2 hG⟩
  gc _ G₂ :=
    ⟨fun h ↦ (Subfunctor.le_sheafify J _).trans h, fun h ↦ sheafify_le_of_isClosed h G₂.property⟩
  le_l_u G := G.val.le_sheafify J
  choice_eq _ hG := Subtype.ext (isClosed_iff_sheafify_le.2 hG).symm

namespace ClosedSubfunctor

/-- Coercion from `ClosedSubfunctor J F` to `Subfunctor F`. -/
instance instCoeOut : CoeOut (ClosedSubfunctor J F) (Subfunctor F) := ⟨Subtype.val⟩

/-- Underlying subpresheaf of `⟨G, hG⟩ : ClosedSubfunctor J F`. -/
@[simp]
theorem coe_mk (G : Subfunctor F) (hG : G.IsClosed J) :
    ((⟨G, hG⟩ : ClosedSubfunctor J F) : Subfunctor F) = G := rfl

/-- Every `G : ClosedSubfunctor J F` has a `J`-closed underlying subpresheaf. -/
theorem isClosed (G : ClosedSubfunctor J F) : (G : Subfunctor F).IsClosed J := G.property

/-- Extensionality for `J`-closed subpresheaves via their underlying subpresheaves. -/
@[ext]
theorem ext {G₁ G₂ : ClosedSubfunctor J F} (h : (G₁ : Subfunctor F) = (G₂ : Subfunctor F)) :
    G₁ = G₂ :=
  Subtype.ext h

/-- Partial order on `ClosedSubfunctor J F` induced by inclusion of subpresheaves. -/
instance instPartialOrder : PartialOrder (ClosedSubfunctor J F) :=
  PartialOrder.lift (fun G : ClosedSubfunctor J F ↦ (G : Subfunctor F)) fun _ _ ↦ ext

/-- The order on `ClosedSubfunctor J F` agrees with the order on underlying subpresheaves. -/
@[simp, norm_cast]
theorem coe_le_coe {G₁ G₂ : ClosedSubfunctor J F} :
    (G₁ : Subfunctor F) ≤ (G₂ : Subfunctor F) ↔ G₁ ≤ G₂ := Iff.rfl

/-- Complete lattice structure on `ClosedSubfunctor J F`. -/
instance instCompleteLattice : CompleteLattice (ClosedSubfunctor J F) where
  __ := (inferInstance : PartialOrder (ClosedSubfunctor J F))
  top := ⟨⊤, IsClosed.top J F⟩
  bot := ⟨(⊥ : Subfunctor F).sheafify J, isClosed_sheafify J ⊥⟩
  inf G₁ G₂ := ⟨G₁.val ⊓ G₂.val, G₁.property.inf G₂.property⟩
  sup G₁ G₂ := ⟨(G₁.val ⊔ G₂.val).sheafify J, isClosed_sheafify J _⟩
  sInf 𝒮 :=
    ⟨sInf (Subtype.val '' 𝒮), IsClosed.sInf (by rintro _ ⟨G, _, rfl⟩; exact G.property)⟩
  sSup 𝒮 := ⟨(sSup (Subtype.val '' 𝒮)).sheafify J, isClosed_sheafify J _⟩
  le_top G := le_top (a := G.val)
  bot_le G := sheafify_le_of_isClosed bot_le G.property
  inf_le_left G₁ G₂ := inf_le_left (a := G₁.val) (b := G₂.val)
  inf_le_right G₁ G₂ := inf_le_right (a := G₁.val) (b := G₂.val)
  le_inf _ _ _ h₁ h₂ := le_inf (α := Subfunctor F) h₁ h₂
  le_sup_left G₁ G₂ := le_sup_left.trans ((G₁.val ⊔ G₂.val).le_sheafify J)
  le_sup_right G₁ G₂ := le_sup_right.trans ((G₁.val ⊔ G₂.val).le_sheafify J)
  sup_le _ _ H h₁ h₂ := sheafify_le_of_isClosed (sup_le h₁ h₂) H.property
  isGLB_sInf 𝒮 := ⟨fun G hG ↦ sInf_le (Set.mem_image_of_mem Subtype.val hG),
    fun _ hH ↦ le_sInf (α := Subfunctor F) (by rintro _ ⟨G, hG, rfl⟩; exact hH hG)⟩
  isLUB_sSup 𝒮 := ⟨fun G hG ↦
      (le_sSup (Set.mem_image_of_mem Subtype.val hG)).trans (Subfunctor.le_sheafify J _),
    fun H hH ↦
      sheafify_le_of_isClosed (sSup_le (by rintro _ ⟨G, hG, rfl⟩; exact hH hG)) H.property⟩

/-- `ClosedSubfunctor J F` is a frame (`Order.Frame`), with Heyting implication inherited
unchanged from `Subfunctor F`. -/
instance instFrame : Order.Frame (ClosedSubfunctor J F) where
  __ := (inferInstance : CompleteLattice (ClosedSubfunctor J F))
  himp G₁ G₂ := ⟨G₁.val ⇨ G₂.val, G₂.property.himp⟩
  compl G := ⟨G.val ⇨ (⊥ : Subfunctor F).sheafify J, (isClosed_sheafify J ⊥).himp⟩
  le_himp_iff _ _ _ := le_himp_iff (α := Subfunctor F)
  himp_bot _ := rfl

/-- Default `J`-closed subpresheaf (`⊤`). -/
instance instInhabited : Inhabited (ClosedSubfunctor J F) := ⟨⊤⟩

/-- Underlying subpresheaf of `⊤ : ClosedSubfunctor J F`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : ClosedSubfunctor J F) : Subfunctor F) = ⊤ := rfl

/-- Underlying subpresheaf of `⊥ : ClosedSubfunctor J F`. -/
@[simp]
theorem coe_bot : ((⊥ : ClosedSubfunctor J F) : Subfunctor F) = (⊥ : Subfunctor F).sheafify J :=
  rfl

/-- Underlying subpresheaf of a binary meet `G₁ ⊓ G₂` in `ClosedSubfunctor J F`. -/
@[simp, norm_cast]
theorem coe_inf (G₁ G₂ : ClosedSubfunctor J F) :
    ((G₁ ⊓ G₂ : ClosedSubfunctor J F) : Subfunctor F) =
      (G₁ : Subfunctor F) ⊓ (G₂ : Subfunctor F) := rfl

/-- Underlying subpresheaf of a binary join `G₁ ⊔ G₂` in `ClosedSubfunctor J F`. -/
@[simp]
theorem coe_sup (G₁ G₂ : ClosedSubfunctor J F) :
    ((G₁ ⊔ G₂ : ClosedSubfunctor J F) : Subfunctor F) =
      ((G₁ : Subfunctor F) ⊔ (G₂ : Subfunctor F)).sheafify J := rfl

/-- Underlying subpresheaf of an arbitrary infimum `sInf 𝒮` in `ClosedSubfunctor J F`. -/
@[simp]
theorem coe_sInf (𝒮 : Set (ClosedSubfunctor J F)) :
    ((sInf 𝒮 : ClosedSubfunctor J F) : Subfunctor F) = sInf (Subtype.val '' 𝒮) := rfl

/-- Underlying subpresheaf of an arbitrary supremum `sSup 𝒮` in `ClosedSubfunctor J F`. -/
@[simp]
theorem coe_sSup (𝒮 : Set (ClosedSubfunctor J F)) :
    ((sSup 𝒮 : ClosedSubfunctor J F) : Subfunctor F) =
      (sSup (Subtype.val '' 𝒮)).sheafify J := rfl

/-- Underlying subpresheaf of a Heyting implication `G₁ ⇨ G₂` in `ClosedSubfunctor J F`. -/
@[simp, norm_cast]
theorem coe_himp (G₁ G₂ : ClosedSubfunctor J F) :
    ((G₁ ⇨ G₂ : ClosedSubfunctor J F) : Subfunctor F) =
      (G₁ : Subfunctor F) ⇨ (G₂ : Subfunctor F) := rfl

/-- Underlying subpresheaf of the Heyting pseudocomplement `Gᶜ` in `ClosedSubfunctor J F`. -/
@[simp]
theorem coe_compl (G : ClosedSubfunctor J F) :
    ((Gᶜ : ClosedSubfunctor J F) : Subfunctor F) =
      (G : Subfunctor F) ⇨ (⊥ : Subfunctor F).sheafify J := rfl

end ClosedSubfunctor

/-- Subpresheaf `J`-closure packaged as `FrameHom (Subfunctor F) (ClosedSubfunctor J F)`. -/
def sheafifyFrameHom (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    FrameHom (Subfunctor F) (ClosedSubfunctor J F) where
  toFun G := ⟨G.sheafify J, isClosed_sheafify J G⟩
  map_inf' G₁ G₂ := ClosedSubfunctor.ext (sheafify_inf G₁ G₂)
  map_top' := ClosedSubfunctor.ext (sheafify_top J F)
  map_sSup' 𝒮 := ClosedSubfunctor.ext <| by
    rw [ClosedSubfunctor.coe_sSup]
    refine le_antisymm
      (sheafify_mono <| sSup_le fun G hG ↦ (G.le_sheafify J).trans <|
        le_sSup ⟨⟨G.sheafify J, isClosed_sheafify J G⟩, ⟨G, hG, rfl⟩, rfl⟩)
      (sheafify_le_of_isClosed (sSup_le <| by
        rintro _ ⟨_, ⟨G, hG, rfl⟩, rfl⟩
        exact sheafify_mono (le_sSup hG)) (isClosed_sheafify J _))

/-- Definitional expansion of `Subfunctor.sheafifyFrameHom`. -/
theorem sheafifyFrameHom_def (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    ⇑(sheafifyFrameHom J F) =
      fun G : Subfunctor F ↦ ⟨G.sheafify J, isClosed_sheafify J G⟩ := rfl

/-- Underlying subpresheaf of `sheafifyFrameHom J F G`. -/
@[simp, grind =]
theorem coe_sheafifyFrameHom_apply (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w)
    (G : Subfunctor F) :
    ((sheafifyFrameHom J F G : ClosedSubfunctor J F) : Subfunctor F) = G.sheafify J := rfl

/-- `Subfunctor.sheafifyFrameHom J F` is surjective onto `ClosedSubfunctor J F`. -/
theorem sheafifyFrameHom_surjective (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    Function.Surjective (sheafifyFrameHom J F) :=
  fun G ↦ ⟨G.val, ClosedSubfunctor.ext G.property⟩

/-- `(⊥ : Subfunctor F)` is closed under `GrothendieckTopology.dense` for any presheaf `F`. -/
theorem isClosed_bot_dense (F : Cᵒᵖ ⥤ Type w) :
    (⊥ : Subfunctor F).IsClosed (GrothendieckTopology.dense (C := C)) := by
  refine isClosed_iff_sheafify_le.2 fun U s hs ↦ ?_
  rw [mem_sheafify_iff, sieveOfSection_bot, GrothendieckTopology.dense_covering] at hs
  obtain ⟨_, _, hg⟩ := hs (𝟙 (unop U))
  exact False.elim hg

/-- Sheafifying `⊥ : Subfunctor F` under `GrothendieckTopology.dense` yields `⊥`. -/
@[simp]
theorem sheafify_bot_dense (F : Cᵒᵖ ⥤ Type w) :
    (⊥ : Subfunctor F).sheafify (GrothendieckTopology.dense (C := C)) = ⊥ :=
  isClosed_bot_dense F

/-- For every presheaf `F` and `G : Subfunctor F`,
`(G ⊔ Gᶜ).sheafify GrothendieckTopology.dense = ⊤`. -/
@[simp]
theorem sheafify_sup_compl_dense (G : Subfunctor F) :
    (G ⊔ Gᶜ).sheafify (GrothendieckTopology.dense (C := C)) = ⊤ := by
  rw [eq_top_iff]
  intro U s _
  rw [mem_sheafify_iff, GrothendieckTopology.dense_covering]
  intro Y f
  by_cases ht : F.map f.op s ∈ Gᶜ.obj (op Y)
  · refine ⟨Y, 𝟙 Y, ?_⟩
    rw [Category.id_comp]; exact Or.inr ht
  · rw [mem_compl_iff] at ht
    push Not at ht
    obtain ⟨V, i, hi⟩ := ht
    refine ⟨unop V, i.unop, ?_⟩
    change F.map (i.unop ≫ f).op s ∈ G.obj (op (unop V)) ∪ Gᶜ.obj (op (unop V))
    rw [op_comp, Functor.map_comp]; exact Or.inl hi

namespace ClosedSubfunctor

/-- Under `GrothendieckTopology.dense`, the bottom element of `ClosedSubfunctor` has underlying
subpresheaf `⊥`. -/
theorem coe_bot_dense (F : Cᵒᵖ ⥤ Type w) :
    ((⊥ : ClosedSubfunctor (GrothendieckTopology.dense (C := C)) F) : Subfunctor F) = ⊥ :=
  sheafify_bot_dense F

/-- Under `GrothendieckTopology.dense`, the Heyting pseudocomplement `Gᶜ` in `ClosedSubfunctor`
coincides on underlying subpresheaves with `(G : Subfunctor F)ᶜ`. -/
theorem coe_compl_dense (G : ClosedSubfunctor (GrothendieckTopology.dense (C := C)) F) :
    ((Gᶜ : ClosedSubfunctor (GrothendieckTopology.dense (C := C)) F) : Subfunctor F) =
      (G : Subfunctor F)ᶜ := by
  rw [coe_compl, sheafify_bot_dense, himp_bot]

/-- Freyd–Barr dense Booleanity: `ClosedSubfunctor GrothendieckTopology.dense F` is a complete
Boolean algebra for every presheaf `F : Cᵒᵖ ⥤ Type w`. -/
instance instCompleteBooleanAlgebraDense (F : Cᵒᵖ ⥤ Type w) :
    CompleteBooleanAlgebra (ClosedSubfunctor (GrothendieckTopology.dense (C := C)) F) where
  __ := (inferInstance :
    CompleteLattice (ClosedSubfunctor (GrothendieckTopology.dense (C := C)) F))
  __ := BooleanAlgebra.ofRegular fun G ↦ by
    have htop : G ⊔ Gᶜ = ⊤ := by
      ext : 1
      rw [coe_sup, coe_compl_dense, sheafify_sup_compl_dense, coe_top]
    change (G ⊔ Gᶜ)ᶜᶜ = G ⊔ Gᶜ
    rw [htop, compl_top, compl_bot]

end ClosedSubfunctor

end Nucleus

section FinTwoWitnesses

/-- Nontriviality of `Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)`. -/
scoped instance instNontrivialConstFinTwoPUnit :
    Nontrivial (Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem :
        PUnit.unit ∈ (⊥ : Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)).obj (op 0) := by
      rw [h]; trivial
    exact hmem⟩⟩

/-- Positive `[Nontrivial]` witness for `Subfunctor.IsClosed` on `Fin 2`. -/
theorem exists_isClosed_finTwo :
    ∃ G : Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit),
      G.IsClosed (⊤ : GrothendieckTopology (Fin 2)) :=
  ⟨⊤, IsClosed.top (⊤ : GrothendieckTopology (Fin 2)) _⟩

/-- Negative `[Nontrivial]` witness for `Subfunctor.IsClosed` on `Fin 2`. -/
theorem exists_not_isClosed_finTwo :
    ∃ G : Subfunctor ((Functor.const (Fin 2)ᵒᵖ).obj PUnit),
      ¬ G.IsClosed (⊤ : GrothendieckTopology (Fin 2)) :=
  ⟨⊥, by rw [isClosed_top_topology_iff]; exact bot_ne_top⟩

namespace ClosedSubfunctor

/-- Nontriviality of `ClosedSubfunctor (⊥ : GrothendieckTopology (Fin 2))` on the terminal
presheaf. -/
scoped instance instNontrivialBotFinTwo :
    Nontrivial (ClosedSubfunctor (⊥ : GrothendieckTopology (Fin 2))
      ((Functor.const (Fin 2)ᵒᵖ).obj PUnit)) :=
  ⟨⟨⟨⊥, isClosed_bot_topology ⊥⟩,
    ⟨⊤, IsClosed.top (⊥ : GrothendieckTopology (Fin 2)) _⟩,
    fun h ↦ bot_ne_top (congrArg Subtype.val h)⟩⟩

end ClosedSubfunctor

end FinTwoWitnesses

end Subfunctor

/-! ### 2. Subsheaves, categorical `Subobject`, and representable compatibility -/

section SubsheafAndSubobject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- When `F : Cᵒᵖ ⥤ Type w` is a `J`-sheaf, `G : Subfunctor F` is `J`-closed iff `G.toFunctor`
is a `J`-sheaf. -/
theorem Subfunctor.isClosed_iff_isSheaf {F : Cᵒᵖ ⥤ Type w} (hF : Presieve.IsSheaf J F)
    {G : Subfunctor F} : G.IsClosed J ↔ Presieve.IsSheaf J G.toFunctor := by
  rw [Subfunctor.isClosed_iff, eq_comm, G.eq_sheafify_iff hF]

namespace Sheaf

/-- At arbitrary universe `w` (without `HasSheafify`), `f : ℱ₁ ⟶ ℱ₂` in `Sheaf J (Type w)`
is a monomorphism iff `f.hom` is a monomorphism. -/
theorem mono_iff_mono_hom {ℱ₁ ℱ₂ : Sheaf J (Type w)} (f : ℱ₁ ⟶ ℱ₂) :
    Mono f ↔ Mono f.hom :=
  ⟨fun _ ↦ (sheafToPresheaf J (Type w)).map_mono f,
   fun _ ↦ (sheafToPresheaf J (Type w)).mono_of_mono_map ‹_›⟩

/-- Underlying presheaf morphisms of monomorphisms in `Sheaf J (Type w)` are monomorphisms. -/
instance instMonoHom {ℱ₁ ℱ₂ : Sheaf J (Type w)} (f : ℱ₁ ⟶ ℱ₂) [Mono f] :
    Mono f.hom :=
  (sheafToPresheaf J (Type w)).map_mono f

end Sheaf

namespace Subfunctor.ClosedSubfunctor

/-- Bundles `G : ClosedSubfunctor J ℱ.obj` as a `J`-sheaf `G.toSheaf : Sheaf J (Type w)`. -/
def toSheaf {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) : Sheaf J (Type w) :=
  ⟨(G : Subfunctor ℱ.obj).toFunctor,
    (isSheaf_iff_isSheaf_of_type J (G : Subfunctor ℱ.obj).toFunctor).2 <|
      (Subfunctor.isClosed_iff_isSheaf
        ((isSheaf_iff_isSheaf_of_type J ℱ.obj).1 ℱ.property)).1 G.isClosed⟩

/-- Underlying functor of `G.toSheaf` is `(G : Subfunctor ℱ.obj).toFunctor`. -/
@[simp, grind =]
theorem toSheaf_obj {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) :
    G.toSheaf.obj = (G : Subfunctor ℱ.obj).toFunctor := rfl

/-- Canonical inclusion `G.toSheaf ⟶ ℱ` in `Sheaf J (Type w)`. -/
def ιSheaf {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) : G.toSheaf ⟶ ℱ :=
  ⟨(G : Subfunctor ℱ.obj).ι⟩

/-- Definitional expansion of `ClosedSubfunctor.ιSheaf`. -/
theorem ιSheaf_def {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) :
    G.ιSheaf = ⟨(G : Subfunctor ℱ.obj).ι⟩ := rfl

/-- Underlying presheaf morphism of `G.ιSheaf` is `(G : Subfunctor ℱ.obj).ι`. -/
@[simp]
theorem ιSheaf_hom {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) :
    G.ιSheaf.hom = (G : Subfunctor ℱ.obj).ι := rfl

/-- `G.ιSheaf : G.toSheaf ⟶ ℱ` is a monomorphism in `Sheaf J (Type w)`. -/
instance instMonoιSheaf {ℱ : Sheaf J (Type w)} (G : ClosedSubfunctor J ℱ.obj) :
    Mono G.ιSheaf :=
  (Sheaf.mono_iff_mono_hom G.ιSheaf).2 (inferInstanceAs (Mono (G : Subfunctor ℱ.obj).ι))

/-- Extracts from `X : Subobject ℱ` the `J`-closed subpresheaf `Subfunctor.range X.arrow.hom`. -/
noncomputable def ofSubobjectSheaf {ℱ : Sheaf J (Type w)}
    (X : Subobject ℱ) : ClosedSubfunctor J ℱ.obj :=
  ⟨Subfunctor.range X.arrow.hom, by
    have hF : Presieve.IsSheaf J ℱ.obj := (isSheaf_iff_isSheaf_of_type J ℱ.obj).1 ℱ.property
    refine (Subfunctor.isClosed_iff_isSheaf hF).2 ?_
    exact Presieve.isSheaf_iso J (asIso (Subfunctor.toRange X.arrow.hom))
      ((isSheaf_iff_isSheaf_of_type J (X : Sheaf J (Type w)).obj).1
        (X : Sheaf J (Type w)).property)⟩

/-- Underlying subpresheaf of `ClosedSubfunctor.ofSubobjectSheaf X`. -/
@[simp, grind =]
theorem coe_ofSubobjectSheaf {ℱ : Sheaf J (Type w)} (X : Subobject ℱ) :
    (ofSubobjectSheaf X : Subfunctor ℱ.obj) = Subfunctor.range X.arrow.hom := rfl

/-- Canonical order isomorphism identifying `J`-closed subpresheaves (subsheaves) of
`ℱ : Sheaf J (Type w)` with `Subobject ℱ` at any universe `w`. -/
noncomputable def orderIsoSubobjectSheaf (ℱ : Sheaf J (Type w)) :
    ClosedSubfunctor J ℱ.obj ≃o Subobject ℱ where
  toFun G := Subobject.mk G.ιSheaf
  invFun := ofSubobjectSheaf
  left_inv G := by
    ext : 1
    rw [coe_ofSubobjectSheaf]
    let u :
        (Subobject.mk G.ιSheaf : Sheaf J (Type w)).obj ⟶ (G : Subfunctor ℱ.obj).toFunctor :=
      (Subobject.underlyingIso G.ιSheaf).hom.hom
    have : IsIso u :=
      inferInstanceAs (IsIso (((sheafToPresheaf J (Type w)).mapIso
        (Subobject.underlyingIso G.ιSheaf)).hom))
    have hfac : u ≫ (G : Subfunctor ℱ.obj).ι = (Subobject.mk G.ιSheaf).arrow.hom :=
      Sheaf.hom_ext_iff.1 (Subobject.underlyingIso_hom_comp_eq_mk G.ιSheaf)
    rw [← hfac, Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
      Subfunctor.range_ι]
  right_inv X := by
    let e₀ : (X : Sheaf J (Type w)).obj ≅ (Subfunctor.range X.arrow.hom).toFunctor :=
      asIso (Subfunctor.toRange X.arrow.hom)
    let e : (sheafToPresheaf J (Type w)).obj (X : Sheaf J (Type w)) ≅
        (sheafToPresheaf J (Type w)).obj (ofSubobjectSheaf X).toSheaf := e₀
    let eS : (X : Sheaf J (Type w)) ≅ (ofSubobjectSheaf X).toSheaf :=
      (fullyFaithfulSheafToPresheaf J (Type w)).preimageIso e
    refine (Subobject.mk_eq_mk_of_comm (ofSubobjectSheaf X).ιSheaf X.arrow eS.symm ?_).trans
      (Subobject.mk_arrow X)
    exact Sheaf.hom_ext ((Iso.inv_comp_eq e₀).2 (Subfunctor.toRange_ι X.arrow.hom).symm)
  map_rel_iff' {G₁ G₂} := by
    constructor
    · intro h
      have hhom' : (G₁ : Subfunctor ℱ.obj).ι =
          (Subobject.ofMkLEMk G₁.ιSheaf G₂.ιSheaf h).hom ≫ (G₂ : Subfunctor ℱ.obj).ι :=
        Sheaf.hom_ext_iff.1 (Subobject.ofMkLEMk_comp h).symm
      change (G₁ : Subfunctor ℱ.obj) ≤ (G₂ : Subfunctor ℱ.obj)
      calc (G₁ : Subfunctor ℱ.obj)
        _ = Subfunctor.range (G₁ : Subfunctor ℱ.obj).ι := (Subfunctor.range_ι _).symm
        _ = Subfunctor.range ((Subobject.ofMkLEMk G₁.ιSheaf G₂.ιSheaf h).hom ≫
              (G₂ : Subfunctor ℱ.obj).ι) :=
          congrArg Subfunctor.range hhom'
        _ ≤ Subfunctor.range (G₂ : Subfunctor ℱ.obj).ι := Subfunctor.range_comp_le _ _
        _ = (G₂ : Subfunctor ℱ.obj) := Subfunctor.range_ι _
    · intro h
      exact Subobject.mk_le_mk_of_comm ⟨Subfunctor.homOfLe h⟩
        (Sheaf.hom_ext (Subfunctor.homOfLe_ι h))

/-- Definitional expansion of `ClosedSubfunctor.orderIsoSubobjectSheaf`. -/
theorem orderIsoSubobjectSheaf_def (ℱ : Sheaf J (Type w)) :
    ⇑(orderIsoSubobjectSheaf ℱ) =
      fun G : ClosedSubfunctor J ℱ.obj ↦ Subobject.mk G.ιSheaf := rfl

/-- Forward evaluation of `ClosedSubfunctor.orderIsoSubobjectSheaf`. -/
@[simp, grind =]
theorem orderIsoSubobjectSheaf_apply (ℱ : Sheaf J (Type w)) (G : ClosedSubfunctor J ℱ.obj) :
    orderIsoSubobjectSheaf ℱ G = Subobject.mk G.ιSheaf := rfl

/-- Inverse evaluation of `ClosedSubfunctor.orderIsoSubobjectSheaf`. -/
@[simp, grind =]
theorem orderIsoSubobjectSheaf_symm_apply (ℱ : Sheaf J (Type w)) (X : Subobject ℱ) :
    (orderIsoSubobjectSheaf ℱ).symm X = ofSubobjectSheaf X := rfl

/-- Compatibility of `orderIsoSubobjectSheaf` with `Subfunctor.orderIsoSubobject ℱ.obj`. -/
theorem orderIsoSubobject_coe_eq_mk_arrow_hom (ℱ : Sheaf J (Type w))
    (G : ClosedSubfunctor J ℱ.obj) :
    Subfunctor.orderIsoSubobject ℱ.obj (G : Subfunctor ℱ.obj) =
      Subobject.mk (orderIsoSubobjectSheaf ℱ G).arrow.hom := by
  rw [Subfunctor.orderIsoSubobject_apply, orderIsoSubobjectSheaf_apply]
  refine Subobject.mk_eq_mk_of_comm (G : Subfunctor ℱ.obj).ι (Subobject.mk G.ιSheaf).arrow.hom
    ((sheafToPresheaf J (Type w)).mapIso (Subobject.underlyingIso G.ιSheaf)).symm ?_
  exact Sheaf.hom_ext_iff.1 (Subobject.underlyingIso_arrow G.ιSheaf)

end Subfunctor.ClosedSubfunctor

/-! #### Representable compatibility via `yoneda` -/

/-- Under `Sieve.orderIsoSubfunctorYoneda X`, the residual sieve of `f : (yoneda.obj X).obj Y` is
`S.pullback f`. -/
@[simp]
theorem Sieve.sieveOfSection_orderIsoSubfunctorYoneda {X : C} (S : Sieve X) {Y : Cᵒᵖ}
    (f : (yoneda.obj X).obj Y) :
    (Sieve.orderIsoSubfunctorYoneda X S).sieveOfSection f = S.pullback f := by
  ext Z g; rfl

/-- `Sieve.orderIsoSubfunctorYoneda X` intertwines `J.close` with `Subfunctor.sheafify J`. -/
@[simp]
theorem Sieve.orderIsoSubfunctorYoneda_close (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
    Sieve.orderIsoSubfunctorYoneda X (J.close S) =
      (Sieve.orderIsoSubfunctorYoneda X S).sheafify J := by
  ext Y f; exact Iff.rfl

/-- `Sieve.orderIsoSubfunctorYoneda X S` is `J`-closed iff `S` is `J`-closed. -/
theorem Sieve.isClosed_orderIsoSubfunctorYoneda_iff (J : GrothendieckTopology C) {X : C}
    {S : Sieve X} :
    (Sieve.orderIsoSubfunctorYoneda X S).IsClosed J ↔ J.IsClosed S := by
  rw [Subfunctor.isClosed_iff, ← Sieve.orderIsoSubfunctorYoneda_close,
    (Sieve.orderIsoSubfunctorYoneda X).apply_eq_iff_eq, J.isClosed_iff_close_eq_self]

namespace GrothendieckTopology.ClosedSieve

/-- Canonical order (and frame) isomorphism `J.ClosedSieve X ≃o
Subfunctor.ClosedSubfunctor J (CategoryTheory.yoneda.obj X)`. -/
def orderIsoClosedSubfunctorYoneda (J : GrothendieckTopology C) (X : C) :
    J.ClosedSieve X ≃o Subfunctor.ClosedSubfunctor J (CategoryTheory.yoneda.obj X) where
  toFun S :=
    ⟨Sieve.orderIsoSubfunctorYoneda X (S : Sieve X),
      (Sieve.isClosed_orderIsoSubfunctorYoneda_iff J).2 S.isClosed⟩
  invFun G :=
    ⟨(Sieve.orderIsoSubfunctorYoneda X).symm
        (G : Subfunctor (CategoryTheory.yoneda.obj X)), by
      rw [← Sieve.isClosed_orderIsoSubfunctorYoneda_iff J, OrderIso.apply_symm_apply]
      exact G.isClosed⟩
  left_inv S := ext ((Sieve.orderIsoSubfunctorYoneda X).symm_apply_apply _)
  right_inv G := Subfunctor.ClosedSubfunctor.ext
    ((Sieve.orderIsoSubfunctorYoneda X).apply_symm_apply _)
  map_rel_iff' := (Sieve.orderIsoSubfunctorYoneda X).map_rel_iff'

/-- Underlying subpresheaf of `orderIsoClosedSubfunctorYoneda J X S`. -/
@[simp, grind =]
theorem coe_orderIsoClosedSubfunctorYoneda_apply (J : GrothendieckTopology C) (X : C)
    (S : J.ClosedSieve X) :
    (orderIsoClosedSubfunctorYoneda J X S : Subfunctor (CategoryTheory.yoneda.obj X)) =
      Sieve.orderIsoSubfunctorYoneda X (S : Sieve X) := rfl

/-- Underlying sieve of `(orderIsoClosedSubfunctorYoneda J X).symm G`. -/
@[simp, grind =]
theorem coe_orderIsoClosedSubfunctorYoneda_symm_apply (J : GrothendieckTopology C) (X : C)
    (G : Subfunctor.ClosedSubfunctor J (CategoryTheory.yoneda.obj X)) :
    ((orderIsoClosedSubfunctorYoneda J X).symm G : Sieve X) =
      (Sieve.orderIsoSubfunctorYoneda X).symm
        (G : Subfunctor (CategoryTheory.yoneda.obj X)) := rfl

/-- `orderIsoClosedSubfunctorYoneda J X` preserves Heyting implication `⇨`. -/
theorem orderIsoClosedSubfunctorYoneda_himp (J : GrothendieckTopology C) (X : C)
    (S T : J.ClosedSieve X) :
    orderIsoClosedSubfunctorYoneda J X (S ⇨ T) =
      orderIsoClosedSubfunctorYoneda J X S ⇨ orderIsoClosedSubfunctorYoneda J X T := by
  ext : 1
  rw [coe_orderIsoClosedSubfunctorYoneda_apply, Subfunctor.ClosedSubfunctor.coe_himp,
    coe_himp, Sieve.orderIsoSubfunctorYoneda_himp,
    coe_orderIsoClosedSubfunctorYoneda_apply, coe_orderIsoClosedSubfunctorYoneda_apply]

/-- `orderIsoClosedSubfunctorYoneda J X` preserves Heyting pseudocomplementation `ᶜ`. -/
theorem orderIsoClosedSubfunctorYoneda_compl (J : GrothendieckTopology C) (X : C)
    (S : J.ClosedSieve X) :
    orderIsoClosedSubfunctorYoneda J X Sᶜ = (orderIsoClosedSubfunctorYoneda J X S)ᶜ := by
  rw [← himp_bot, ← himp_bot, orderIsoClosedSubfunctorYoneda_himp, map_bot]

end GrothendieckTopology.ClosedSieve

end SubsheafAndSubobject

end CategoryTheory

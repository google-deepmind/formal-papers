module
public import PaperLib.Algebra.EffectAlgebra.Category
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Bihomomorphisms, Tensor Products, and Monoidal Structure on Effect Algebras

This module constructs the universal tensor product `Order.EATensor E F` of two effect algebras
(following Dvurečenskij and Pulmannová), establishes its universal property classifying effect
algebra bihomomorphisms (`Order.EABihom`), proves finite simple-tensor orthosum generation
(`Order.EATensor.exists_listOrthoSum_tmul`), and equips `Order.EffectCat.{u}` with a
universe-polymorphic monoidal category structure (`Order.EffectCat.instMonoidalCategory`) with
monoidal unit `Order.EffectCat.twoObj.{u}`, proved under standard Lean axioms.

## Main Declarations

- `Order.EABihom`, `Order.EABihom.ofOrthoOadd`, `Order.EABihom.toGEAHomLeft`,
  `Order.EABihom.toGEAHomRight`, `Order.EABihom.toEffectAlgebraHomLeft`,
  `Order.EABihom.toEffectAlgebraHomRight`, `Order.EABihom.postcomp`, `Order.EABihom.precomp`:
  effect algebra bihomomorphisms and their associated partial-sum and unital morphisms.
- `Order.EATensor`, `Order.EATensor.instEffectAlgebra`, `Order.EATensor.tmul`,
  `Order.EATensor.bihom`, `Order.EATensor.exists_listOrthoSum_tmul`:
  canonical quotient-interval construction of the tensor product and finite orthosum span by
  pure tensors.
- `Order.EATensor.lift`, `Order.EATensor.lift_tmul`, `Order.EATensor.lift_unique`,
  `Order.EATensor.hom_ext`, `Order.EATensor.geahom_ext`, `Order.EATensor.homEquivBihom`,
  `Order.EATensor.ext_threefold`, `Order.EATensor.ext_threefold_right`,
  `Order.EATensor.ext_fourfold`:
  universal property and multifold pure-tensor extensionality principles.
- `Order.EATensor.mapHom`, `Order.EATensor.assocHom`, `Order.EATensor.assocInv`,
  `Order.EATensor.leftUnitorHom`, `Order.EATensor.leftUnitorInv`,
  `Order.EATensor.rightUnitorHom`, `Order.EATensor.rightUnitorInv`,
  `Order.EffectCat.instMonoidalCategoryStruct`, `Order.EffectCat.instMonoidalCategory`,
  `Order.EffectCat.oneObjTensorIso`, `Order.EffectCat.tensorOneObjIso`:
  functoriality, associators, unitors, monoidal structure on `Order.EffectCat.{u}`, and
  absorption on the strict terminal object.
## References
* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*,
  arXiv:2503.01365 (2025) (CC BY 4.0). -/

public section

namespace Order

open GeneralizedEffectAlgebra EffectAlgebra

universe u v w u₁ u₂ u₃ v₁ v₂

/-! ### Effect Algebra Bihomomorphisms -/

/-- An *effect algebra bihomomorphism* `β : E → F → G` is a bi-additive map preserving defined
partial sums in each variable separately and normalizing `(1, 1)` to `1`. -/
structure EABihom (E : Type u) (F : Type v) (G : Type w)
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G] where
  /-- Underlying two-variable function `E → F → G`. -/
  toFun : E → F → G
  /-- Preservation of defined partial sums in the first argument. -/
  map_oadd?_left' : ∀ ⦃a₁ a₂ s : E⦄ (b : F),
    oadd? a₁ a₂ = some s → oadd? (toFun a₁ b) (toFun a₂ b) = some (toFun s b)
  /-- Preservation of defined partial sums in the second argument. -/
  map_oadd?_right' : ∀ (a : E) ⦃b₁ b₂ s : F⦄,
    oadd? b₁ b₂ = some s → oadd? (toFun a b₁) (toFun a b₂) = some (toFun a s)
  /-- Normalization on the pair of top units `(1, 1)`. -/
  map_one_one' : toFun 1 1 = 1

namespace EABihom

section Basic

variable {E : Type u} {F : Type v} {G : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]

instance instCoeFun : CoeFun (EABihom E F G) (fun _ ↦ E → F → G) := ⟨EABihom.toFun⟩

@[ext]
theorem ext {β₁ β₂ : EABihom E F G} (h : ∀ (a : E) (b : F), β₁ a b = β₂ a b) : β₁ = β₂ := by
  cases β₁; cases β₂; congr 1; funext a b; exact h a b

@[simp] theorem coe_mk (f : E → F → G) (hL hR h1) : ⇑(EABihom.mk f hL hR h1) = f := by rfl

/-- Construct an `EABihom` from preservation of `Ortho`, `oadd` in each variable, and `1`. -/
def ofOrthoOadd (f : E → F → G)
    (hOrthoL : ∀ ⦃a₁ a₂ : E⦄ (b : F), Ortho a₁ a₂ → Ortho (f a₁ b) (f a₂ b))
    (hOaddL : ∀ ⦃a₁ a₂ : E⦄ (b : F), Ortho a₁ a₂ → f (oadd a₁ a₂) b = oadd (f a₁ b) (f a₂ b))
    (hOrthoR : ∀ (a : E) ⦃b₁ b₂ : F⦄, Ortho b₁ b₂ → Ortho (f a b₁) (f a b₂))
    (hOaddR : ∀ (a : E) ⦃b₁ b₂ : F⦄, Ortho b₁ b₂ → f a (oadd b₁ b₂) = oadd (f a b₁) (f a b₂))
    (hOne : f 1 1 = 1) : EABihom E F G where
  toFun := f
  map_oadd?_left' {_ _ _} b h :=
    let ⟨ho, hs⟩ := oadd?_eq_some_iff.mp h
    hs ▸ oadd?_eq_some_iff.mpr ⟨hOrthoL b ho, (hOaddL b ho).symm⟩
  map_oadd?_right' a {_ _ _} h :=
    let ⟨ho, hs⟩ := oadd?_eq_some_iff.mp h
    hs ▸ oadd?_eq_some_iff.mpr ⟨hOrthoR a ho, (hOaddR a ho).symm⟩
  map_one_one' := hOne

@[simp, grind =] theorem ofOrthoOadd_apply (f : E → F → G) (hOL hAL hOR hAR h1) (a : E) (b : F) :
    ofOrthoOadd f hOL hAL hOR hAR h1 a b = f a b := by rfl

/-- Fix the left argument `a : E` of an `EABihom` to obtain a `GEAHom F G`. -/
def toGEAHomLeft (β : EABihom E F G) (a : E) : GEAHom F G :=
  ⟨β a, fun {_ _ _} h ↦ β.map_oadd?_right' a h⟩

@[simp, grind =] theorem toGEAHomLeft_apply (β : EABihom E F G) (a : E) (b : F) :
    β.toGEAHomLeft a b = β a b := by rfl

/-- Fix the right argument `b : F` of an `EABihom` to obtain a `GEAHom E G`. -/
def toGEAHomRight (β : EABihom E F G) (b : F) : GEAHom E G :=
  ⟨fun a ↦ β a b, fun {_ _ _} h ↦ β.map_oadd?_left' b h⟩

@[simp, grind =] theorem toGEAHomRight_apply (β : EABihom E F G) (b : F) (a : E) :
    β.toGEAHomRight b a = β a b := by rfl

/-- Restrict an `EABihom E F G` at `1 : E` to obtain an `EffectAlgebraHom F G`. -/
def toEffectAlgebraHomLeft (β : EABihom E F G) : EffectAlgebraHom F G :=
  ⟨β.toGEAHomLeft 1, β.map_one_one'⟩

@[simp, grind =] theorem toEffectAlgebraHomLeft_apply (β : EABihom E F G) (b : F) :
    β.toEffectAlgebraHomLeft b = β 1 b := by rfl

/-- Restrict an `EABihom E F G` at `1 : F` to obtain an `EffectAlgebraHom E G`. -/
def toEffectAlgebraHomRight (β : EABihom E F G) : EffectAlgebraHom E G :=
  ⟨β.toGEAHomRight 1, β.map_one_one'⟩

@[simp, grind =] theorem toEffectAlgebraHomRight_apply (β : EABihom E F G) (a : E) :
    β.toEffectAlgebraHomRight a = β a 1 := by rfl

/-- Preservation of defined partial sums in the first argument. -/
theorem map_oadd?_left (β : EABihom E F G) {a₁ a₂ s : E} (b : F) (h : oadd? a₁ a₂ = some s) :
    oadd? (β a₁ b) (β a₂ b) = some (β s b) := β.map_oadd?_left' b h

/-- Preservation of defined partial sums in the second argument. -/
theorem map_oadd?_right (β : EABihom E F G) (a : E) {b₁ b₂ s : F} (h : oadd? b₁ b₂ = some s) :
    oadd? (β a b₁) (β a b₂) = some (β a s) := β.map_oadd?_right' a h

/-- Normalization `β 1 1 = 1`. -/
@[simp, grind =] theorem map_one_one (β : EABihom E F G) : β 1 1 = 1 := β.map_one_one'

/-- Left annihilation `β 0 b = 0`. -/
@[simp, grind =] theorem map_zero_left (β : EABihom E F G) (b : F) : β 0 b = 0 :=
  (β.toGEAHomRight b).map_zero

/-- Right annihilation `β a 0 = 0`. -/
@[simp, grind =] theorem map_zero_right (β : EABihom E F G) (a : E) : β a 0 = 0 :=
  (β.toGEAHomLeft a).map_zero

/-- Preservation of orthogonality in the first argument. -/
theorem map_ortho_left (β : EABihom E F G) {a₁ a₂ : E} (b : F) (h : Ortho a₁ a₂) :
    Ortho (β a₁ b) (β a₂ b) := (β.toGEAHomRight b).map_ortho h

/-- Preservation of orthogonality in the second argument. -/
theorem map_ortho_right (β : EABihom E F G) (a : E) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    Ortho (β a b₁) (β a b₂) := (β.toGEAHomLeft a).map_ortho h

/-- Preservation of orthogonal sums in the first argument. -/
theorem map_oadd_left (β : EABihom E F G) {a₁ a₂ : E} (b : F) (h : Ortho a₁ a₂) :
    β (oadd a₁ a₂) b = oadd (β a₁ b) (β a₂ b) := (β.toGEAHomRight b).map_oadd h

/-- Preservation of orthogonal sums in the second argument. -/
theorem map_oadd_right (β : EABihom E F G) (a : E) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    β a (oadd b₁ b₂) = oadd (β a b₁) (β a b₂) := (β.toGEAHomLeft a).map_oadd h

/-- Monotonicity in the first argument. -/
theorem monotone_left (β : EABihom E F G) (b : F) : Monotone (fun a ↦ β a b) :=
  (β.toGEAHomRight b).monotone

/-- Monotonicity in the second argument. -/
theorem monotone_right (β : EABihom E F G) (a : E) : Monotone (β a) :=
  (β.toGEAHomLeft a).monotone

/-- Postcomposition of an `EABihom` with an `EffectAlgebraHom`. -/
def postcomp {H : Type*} [EffectAlgebra H] (h : EffectAlgebraHom G H) (β : EABihom E F G) :
    EABihom E F H where
  toFun a b := h (β a b)
  map_oadd?_left' {_ _ _} b hsum := h.map_oadd?_eq_some (β.map_oadd?_left b hsum)
  map_oadd?_right' a {_ _ _} hsum := h.map_oadd?_eq_some (β.map_oadd?_right a hsum)
  map_one_one' := by rw [β.map_one_one, h.map_one]

@[simp, grind =] theorem postcomp_apply {H : Type*} [EffectAlgebra H]
    (h : EffectAlgebraHom G H) (β : EABihom E F G) (a : E) (b : F) :
    β.postcomp h a b = h (β a b) := by rfl

/-- Precomposition of an `EABihom` with two `EffectAlgebraHom` morphisms. -/
def precomp {E' : Type*} {F' : Type*} [EffectAlgebra E'] [EffectAlgebra F']
    (β : EABihom E' F' G) (f : EffectAlgebraHom E E') (g : EffectAlgebraHom F F') :
    EABihom E F G where
  toFun a b := β (f a) (g b)
  map_oadd?_left' {_ _ _} b hsum := β.map_oadd?_left (g b) (f.map_oadd?_eq_some hsum)
  map_oadd?_right' a {_ _ _} hsum := β.map_oadd?_right (f a) (g.map_oadd?_eq_some hsum)
  map_one_one' := by rw [f.map_one, g.map_one, β.map_one_one]

@[simp, grind =] theorem precomp_apply {E' : Type*} {F' : Type*} [EffectAlgebra E']
    [EffectAlgebra F'] (β : EABihom E' F' G) (f : EffectAlgebraHom E E')
    (g : EffectAlgebraHom F F') (a : E) (b : F) : β.precomp f g a b = β (f a) (g b) := by rfl

end Basic

end EABihom

/-! ### Canonical Construction of `EATensor E F` -/

section Construction
private def evalList {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]
    (β : EABihom E F H) : List (E × F) → Option H
  | [] => some 0
  | p :: xs => (evalList β xs).bind fun s ↦ oadd? (β p.1 p.2) s
private lemma evalList_nil {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H] (β : EABihom E F H) :
    evalList β [] = some 0 := rfl
private lemma evalList_singleton {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H] (β : EABihom E F H) (p : E × F) :
    evalList β [p] = some (β p.1 p.2) := by
  simp [evalList]
private lemma evalList_eq_some_iff {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]
    (β : EABihom E F H) (xs : List (E × F)) (s : H) :
    evalList β xs = some s ↔ ListOrthoSum (xs.map fun p ↦ β p.1 p.2) s := by
  induction xs generalizing s with
  | nil =>
    rw [evalList_nil, List.map_nil, listOrthoSum_nil_iff, Option.some.injEq, eq_comm]
  | cons p xs ih =>
    rw [List.map_cons, listOrthoSum_cons_iff]
    constructor
    · intro h
      obtain ⟨t, ht, hpt⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ho, rfl⟩ := oadd?_eq_some_iff.mp hpt
      exact ⟨t, (ih t).mp ht, ho, rfl⟩
    · rintro ⟨t, ht, ho, rfl⟩
      exact Option.bind_eq_some_iff.mpr ⟨t, (ih t).mpr ht, oadd?_eq_some ho⟩
private lemma evalList_append {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]
    (β : EABihom E F H) (xs ys : List (E × F)) :
    evalList β (xs ++ ys) =
      (evalList β xs).bind fun s₁ ↦ (evalList β ys).bind fun s₂ ↦ oadd? s₁ s₂ := by
  induction xs with
  | nil =>
    simp only [List.nil_append, evalList_nil, Option.bind_some]
    cases evalList β ys with
    | none => rfl
    | some s₂ => rw [Option.bind_some, zero_oadd?]
  | cons p xs ih =>
    simp only [List.cons_append, evalList, ih, Option.bind_assoc]
    congr 1; funext s₁
    cases evalList β ys with
    | none => cases oadd? (β p.1 p.2) s₁ <;> rfl
    | some s₂ =>
      simp only [Option.bind_some]
      rw [oadd?_assoc (β p.1 p.2) s₁ s₂]
private lemma isSome_of_bind_isSome {α β : Type*} {m : Option α} {f : α → Option β}
    (h : (m.bind f).isSome) : m.isSome := by
  cases m with
  | none => simp at h
  | some _ => rfl

private lemma evalList_partition {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]
    (β : EABihom E F H) (a : E) (b : F) :
    evalList β [(a, b), (a, compl b), (compl a, 1)] = some 1 := by
  have h12 : evalList β [(a, b), (a, compl b)] = some (β a 1) := by
    simp [evalList, β.map_oadd?_right a (oadd?_compl_self b)]
  have h123 :
      evalList β ([(a, b), (a, compl b)] ++ [(compl a, 1)]) = some 1 := by
    rw [evalList_append, h12, evalList_singleton, Option.bind_some, Option.bind_some,
      β.map_oadd?_left 1 (oadd?_compl_self a), β.map_one_one]
  exact h123

private def IsDefined {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (xs : List (E × F)) : Prop :=
  ∀ (G : Type (max u v)) [EffectAlgebra G] (β : EABihom E F G), (evalList β xs).isSome

private abbrev QRep (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    Type (max u v) :=
  { xs : List (E × F) // IsDefined xs }

private def Rel {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (x y : QRep E F) : Prop :=
  ∀ (G : Type (max u v)) [EffectAlgebra G] (β : EABihom E F G), evalList β x.val = evalList β y.val

private lemma rel_equivalence (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    Equivalence (Rel (E := E) (F := F)) where
  refl _ _ _ _ := rfl
  symm h G _ β := (h G β).symm
  trans h₁ h₂ G _ β := (h₁ G β).trans (h₂ G β)

private def qSetoid (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    Setoid (QRep E F) :=
  ⟨Rel, rel_equivalence E F⟩

private abbrev Q (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    Type (max u v) :=
  Quotient (qSetoid E F)

private lemma isDefined_nil {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F] :
    IsDefined (E := E) (F := F) [] :=
  fun _ _ _ ↦ rfl

private lemma isDefined_singleton {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (a : E) (b : F) : IsDefined [(a, b)] :=
  fun _ _ β ↦ by rw [evalList_singleton]; rfl

private lemma isDefined_tail_partition {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] (a : E) (b : F) :
    IsDefined [(a, compl b), (compl a, 1)] := by
  intro G _ β
  have h : ((evalList β [(a, compl b), (compl a, 1)]).bind
      fun s ↦ oadd? (β a b) s).isSome := by
    change (evalList β [(a, b), (a, compl b), (compl a, 1)]).isSome
    rw [evalList_partition]; rfl
  exact isSome_of_bind_isSome h

private lemma evalList_append_of_isDefined {E : Type u} {F : Type v} {H : Type w}
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]
    (β : EABihom E F H) {xs ys : List (E × F)}
    (hx : (evalList β xs).isSome) (hy : (evalList β ys).isSome) :
    evalList β (xs ++ ys) =
      oadd? ((evalList β xs).get hx) ((evalList β ys).get hy) := by
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hy
  have h1 : (evalList β xs).get hx = s₁ := by simp [hs₁]
  have h2 : (evalList β ys).get hy = s₂ := by simp [hs₂]
  rw [h1, h2, evalList_append, hs₁, hs₂, Option.bind_some, Option.bind_some]

private noncomputable def oaddAuxQ {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] (q₁ q₂ : Q E F) : Option (Q E F) :=
  Quotient.liftOn₂ q₁ q₂
    (fun x y ↦ @dite (Option (Q E F)) (IsDefined (x.val ++ y.val)) (Classical.propDecidable _)
      (fun h ↦ some (Quotient.mk (qSetoid E F) ⟨x.val ++ y.val, h⟩)) (fun _ ↦ none))
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      classical
      have heq : ∀ (G : Type (max u v)) [EffectAlgebra G] (β : EABihom E F G),
          evalList β (x₁.val ++ y₁.val) = evalList β (x₂.val ++ y₂.val) := fun G _ β ↦ by
        rw [evalList_append, evalList_append, hx G β, hy G β]
      have hiff : IsDefined (x₁.val ++ y₁.val) ↔ IsDefined (x₂.val ++ y₂.val) :=
        ⟨fun h G _ β ↦ heq G β ▸ h G β, fun h G _ β ↦ heq G β ▸ h G β⟩
      split_ifs with h₁ h₂ h₂
      · exact congrArg some (Quotient.sound fun G _ β ↦ heq G β)
      · exact absurd (hiff.mp h₁) h₂
      · exact absurd (hiff.mpr h₂) h₁
      · rfl

private lemma oaddAuxQ_mk {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (x y : QRep E F) :
    oaddAuxQ (Quotient.mk (qSetoid E F) x) (Quotient.mk (qSetoid E F) y) =
      @dite (Option (Q E F)) (IsDefined (x.val ++ y.val)) (Classical.propDecidable _)
        (fun h ↦ some (Quotient.mk (qSetoid E F) ⟨x.val ++ y.val, h⟩)) (fun _ ↦ none) := rfl

private lemma oaddAuxQ_mk_eq_some_iff {E : Type u} {F : Type v}
    [EffectAlgebra E] [EffectAlgebra F] (x y z : QRep E F) :
    oaddAuxQ (Quotient.mk (qSetoid E F) x) (Quotient.mk (qSetoid E F) y) =
      some (Quotient.mk (qSetoid E F) z) ↔
      ∃ h : IsDefined (x.val ++ y.val), Rel ⟨x.val ++ y.val, h⟩ z := by
  classical
  rw [oaddAuxQ_mk]
  split_ifs with h
  · constructor
    · intro heq; exact ⟨h, Quotient.exact (Option.some.inj heq)⟩
    · rintro ⟨_, hrel⟩; exact congrArg some (Quotient.sound hrel)
  · constructor
    · intro heq; cases heq
    · rintro ⟨h', _⟩; exact (h h').elim

private noncomputable instance instGeneralizedEffectAlgebraQ
    {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F] :
    GeneralizedEffectAlgebra (Q E F) where
  zero := Quotient.mk (qSetoid E F) ⟨[], isDefined_nil⟩
  oadd? := oaddAuxQ
  oadd?_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    classical
    have heq : ∀ (G : Type (max u v)) [EffectAlgebra G] (β : EABihom E F G),
        evalList β (x.val ++ y.val) = evalList β (y.val ++ x.val) := fun G _ β ↦ by
      rw [evalList_append_of_isDefined β (x.property G β) (y.property G β),
        evalList_append_of_isDefined β (y.property G β) (x.property G β), oadd?_comm]
    have hiff : IsDefined (x.val ++ y.val) ↔ IsDefined (y.val ++ x.val) :=
      ⟨fun h G _ β ↦ heq G β ▸ h G β, fun h G _ β ↦ heq G β ▸ h G β⟩
    change oaddAuxQ (Quotient.mk (qSetoid E F) x) (Quotient.mk (qSetoid E F) y) =
      oaddAuxQ (Quotient.mk (qSetoid E F) y) (Quotient.mk (qSetoid E F) x)
    rw [oaddAuxQ_mk, oaddAuxQ_mk]
    split_ifs with h₁ h₂ h₂
    · exact congrArg some (Quotient.sound fun G _ β ↦ heq G β)
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl
  oadd?_assoc q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦ by
    classical
    have heq : ∀ (G : Type (max u v)) [EffectAlgebra G] (β : EABihom E F G),
        evalList β ((x.val ++ y.val) ++ z.val) = evalList β (x.val ++ (y.val ++ z.val)) :=
      fun G _ β ↦ by rw [List.append_assoc]
    have hL_def : IsDefined ((x.val ++ y.val) ++ z.val) → IsDefined (x.val ++ y.val) :=
        fun h G _ β ↦ by
      have hb := h G β; rw [evalList_append] at hb; exact isSome_of_bind_isSome hb
    have hR_def : IsDefined (x.val ++ (y.val ++ z.val)) → IsDefined (y.val ++ z.val) :=
        fun h G _ β ↦ by
      have hb := h G β; rw [evalList_append] at hb
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hb
      obtain ⟨_, _, hrest⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨s₂, hs₂, _⟩ := Option.bind_eq_some_iff.mp hrest
      exact Option.isSome_iff_exists.mpr ⟨s₂, hs₂⟩
    have hiff : IsDefined ((x.val ++ y.val) ++ z.val) ↔ IsDefined (x.val ++ (y.val ++ z.val)) :=
      ⟨fun h G _ β ↦ heq G β ▸ h G β, fun h G _ β ↦ heq G β ▸ h G β⟩
    change (oaddAuxQ (Quotient.mk (qSetoid E F) x) (Quotient.mk (qSetoid E F) y)).bind
        (fun ab ↦ oaddAuxQ ab (Quotient.mk (qSetoid E F) z)) =
      (oaddAuxQ (Quotient.mk (qSetoid E F) y) (Quotient.mk (qSetoid E F) z)).bind
        (fun bc ↦ oaddAuxQ (Quotient.mk (qSetoid E F) x) bc)
    rw [oaddAuxQ_mk, oaddAuxQ_mk]
    split_ifs with hxy hyz
    · rw [Option.bind_some, Option.bind_some, oaddAuxQ_mk, oaddAuxQ_mk]
      split_ifs with hL hR hR
      · exact congrArg some (Quotient.sound fun G _ β ↦ heq G β)
      · exact absurd (hiff.mp hL) hR
      · exact absurd (hiff.mpr hR) hL
      · rfl
    · rw [Option.bind_some, Option.bind_none, oaddAuxQ_mk]
      split_ifs with hL
      · exact absurd (hR_def (hiff.mp hL)) hyz
      · rfl
    · rw [Option.bind_none, Option.bind_some, oaddAuxQ_mk]
      split_ifs with hR
      · exact absurd (hL_def (hiff.mpr hR)) hxy
      · rfl
    · rfl
  zero_oadd? q := Quotient.inductionOn q fun x ↦ by
    classical
    change oaddAuxQ (Quotient.mk (qSetoid E F) ⟨[], isDefined_nil⟩)
      (Quotient.mk (qSetoid E F) x) = _
    rw [oaddAuxQ_mk]
    split_ifs with h
    · exact congrArg some (Quotient.sound fun G _ β ↦ rfl)
    · exact absurd x.property h
  oadd?_cancel {q₁ q₂ q₃ q₄} h12 h13 := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    induction q₃ using Quotient.inductionOn with | h z =>
    induction q₄ using Quotient.inductionOn with | h s =>
    obtain ⟨_, hrel12⟩ := (oaddAuxQ_mk_eq_some_iff x y s).mp h12
    obtain ⟨_, hrel13⟩ := (oaddAuxQ_mk_eq_some_iff x z s).mp h13
    apply Quotient.sound
    intro G _ β
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (x.property G β)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (y.property G β)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (z.property G β)
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (s.property G β)
    have h12G : oadd? u v = some t := by
      have h := hrel12 G β
      rw [evalList_append, hu, hv, Option.bind_some, Option.bind_some, ht] at h
      exact h
    have h13G : oadd? u w = some t := by
      have h := hrel13 G β
      rw [evalList_append, hu, hw, Option.bind_some, Option.bind_some, ht] at h
      exact h
    rw [hv, hw, oadd?_cancel h12G h13G]
  eq_zero_of_oadd?_eq_zero {q₁ q₂} h := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    obtain ⟨_, hrel⟩ := (oaddAuxQ_mk_eq_some_iff x y ⟨[], isDefined_nil⟩).mp h
    apply Quotient.sound
    intro G _ β
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (x.property G β)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (y.property G β)
    have hG : oadd? u v = some 0 := by
      have h0 := hrel G β
      rw [evalList_append, hu, hv, Option.bind_some, Option.bind_some, evalList_nil] at h0
      exact h0
    rw [hu, evalList_nil, eq_zero_of_oadd?_eq_zero hG]

private def unitQ {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F] : Q E F :=
  Quotient.mk (qSetoid E F) ⟨[(1, 1)], isDefined_singleton 1 1⟩

private lemma singleton_le_unitQ {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (a : E) (b : F) :
    Quotient.mk (qSetoid E F) ⟨[(a, b)], isDefined_singleton a b⟩ ≤ unitQ := by
  refine ⟨Quotient.mk (qSetoid E F) ⟨[(a, compl b), (compl a, 1)],
    isDefined_tail_partition a b⟩, ?_⟩
  exact (oaddAuxQ_mk_eq_some_iff _ _ _).mpr ⟨fun G _ β ↦ by
    change (evalList β [(a, b), (a, compl b), (compl a, 1)]).isSome
    rw [evalList_partition]; rfl,
    fun G _ β ↦ by
      change evalList β [(a, b), (a, compl b), (compl a, 1)] = evalList β [(1, 1)]
      rw [evalList_partition, evalList_singleton, β.map_one_one]⟩

end Construction

/-- The canonical tensor product `EATensor E F` of two effect algebras `E : Type u` and
`F : Type v`, defined as the principal lower interval `[0, 1 ⊗ 1]` inside the universal partial
sum quotient of finite lists over `E × F`. -/
inductive EATensor (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    Type (max u v) where
  | private mk (val : GeneralizedEffectAlgebra.Interval (unitQ (E := E) (F := F)))

namespace EATensor

/-- Diagonal inhabitation of `EATensor.noConfusionType`. -/
theorem nonempty_noConfusionType_self {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]
    (x : EATensor E F) : Nonempty (EATensor.noConfusionType (x = x) x x) := by
  cases x; exact ⟨fun k ↦ k HEq.rfl⟩

section Core

variable {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]

private def toInterval (x : EATensor E F) :
    GeneralizedEffectAlgebra.Interval (unitQ (E := E) (F := F)) :=
  match x with | .mk i => i

private lemma interval_zero_eq {A : Type*} [GeneralizedEffectAlgebra A] (a : A) :
    (@Zero.zero _ (Interval.instEffectAlgebra (a := a)).toZero) = (0 : Interval a) :=
  le_antisymm (zero_le _) (Interval.le_iff.mpr (by rw [Interval.coe_zero]; exact zero_le _))

private lemma interval_one_eq {A : Type*} [GeneralizedEffectAlgebra A] (a : A) :
    (@One.one _ (Interval.instEffectAlgebra (a := a)).toOne) = (1 : Interval a) :=
  le_antisymm (Interval.le_iff.mpr (by rw [Interval.coe_one]; exact Interval.coe_le _))
    (EffectAlgebra.le_one _)

private lemma interval_val_one {A : Type*} [GeneralizedEffectAlgebra A] (a : A) :
    (@OfNat.ofNat (Interval a) 1
      (@One.toOfNat1 _ (Interval.instEffectAlgebra (a := a)).toOne)).val = a := by
  change (@One.one _ (Interval.instEffectAlgebra (a := a)).toOne).val = a
  rw [interval_one_eq, Interval.coe_one]

/-- Internal zero element of `Order.EATensor E F`. -/
protected noncomputable def zeroAux : EATensor E F :=
  .mk (@Zero.zero _ GeneralizedEffectAlgebra.Interval.instEffectAlgebra.toZero)

/-- Internal top unit of `Order.EATensor E F`. -/
protected noncomputable def oneAux : EATensor E F :=
  .mk (@One.one _ GeneralizedEffectAlgebra.Interval.instEffectAlgebra.toOne)

/-- Internal partial addition on `Order.EATensor E F`. -/
protected noncomputable def oaddAux (x y : EATensor E F) : Option (EATensor E F) :=
  (oadd? (toInterval x) (toInterval y)).map EATensor.mk

/-- Internal orthocomplementation on `Order.EATensor E F`. -/
protected noncomputable def complAux (x : EATensor E F) : EATensor E F :=
  .mk (EffectAlgebra.compl (toInterval x))

/-- Canonical `EffectAlgebra` instance on `Order.EATensor E F`. -/
noncomputable instance instEffectAlgebra : EffectAlgebra (EATensor E F) where
  zero := EATensor.zeroAux
  one := EATensor.oneAux
  oadd? := EATensor.oaddAux
  compl := EATensor.complAux
  oadd?_comm x y := by
    dsimp only [EATensor.oaddAux]; rw [oadd?_comm (toInterval x) (toInterval y)]
  oadd?_assoc x y z := by
    dsimp only [EATensor.oaddAux]
    have hbind : ∀ {m : Option (Interval (unitQ (E := E) (F := F)))}
        {f : EATensor E F → Option (EATensor E F)},
        (m.map EATensor.mk).bind f = m.bind (fun i ↦ f (EATensor.mk i)) := fun {m _} ↦ by
      cases m <;> rfl
    have hmap : ∀ {m : Option (Interval (unitQ (E := E) (F := F)))}
        {g : Interval (unitQ (E := E) (F := F)) → Option (Interval (unitQ (E := E) (F := F)))},
        m.bind (fun i ↦ (g i).map EATensor.mk) = (m.bind g).map EATensor.mk := fun {m _} ↦ by
      cases m <;> rfl
    rw [hbind, hbind, hmap, hmap]
    exact congrArg (Option.map EATensor.mk)
      (oadd?_assoc (toInterval x) (toInterval y) (toInterval z))
  zero_oadd? x := by
    dsimp only [EATensor.oaddAux, EATensor.zeroAux]
    change (oadd? (@OfNat.ofNat _ 0 (@Zero.toOfNat0 _ Interval.instEffectAlgebra.toZero))
      (toInterval x)).map EATensor.mk = some x
    rw [zero_oadd?]; cases x; rfl
  oadd?_cancel {x y z s} hxy hxz := by
    dsimp only [EATensor.oaddAux] at hxy hxz
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hxy
    obtain ⟨b, hb, hba⟩ := Option.map_eq_some_iff.mp hxz
    have hab : b = a := congrArg toInterval hba
    subst hab; cases y; cases z; congr 1; exact oadd?_cancel ha hb
  eq_zero_of_oadd?_eq_zero {x y} hxy := by
    dsimp only [EATensor.oaddAux, EATensor.zeroAux] at hxy ⊢
    obtain ⟨a, ha, ha0⟩ := Option.map_eq_some_iff.mp hxy
    have ha' : a = @Zero.zero _ Interval.instEffectAlgebra.toZero :=
      congrArg toInterval ha0
    subst ha'; cases x; congr 1; exact eq_zero_of_oadd?_eq_zero ha
  oadd?_eq_one_iff x y := by
    dsimp only [EATensor.oaddAux, EATensor.oneAux, EATensor.complAux]
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨s, hs, hs1⟩
      have hs' : s = @One.one _ Interval.instEffectAlgebra.toOne :=
        congrArg toInterval hs1
      subst hs'; have hy := (oadd?_eq_one_iff (toInterval x) (toInterval y)).mp hs
      cases y; congr 1
    · intro hy
      exact ⟨@One.one _ Interval.instEffectAlgebra.toOne,
        (oadd?_eq_one_iff (toInterval x) (toInterval y)).mpr (congrArg toInterval hy), rfl⟩
  ortho_one_iff x := by
    dsimp only [EATensor.oaddAux, EATensor.oneAux, EATensor.zeroAux]
    change ((oadd? (toInterval x) (@One.one _ Interval.instEffectAlgebra.toOne)).map
        EATensor.mk).isSome = true ↔ _
    rw [Option.isSome_map]
    exact (ortho_one_iff (toInterval x)).trans
      ⟨fun hx ↦ by cases x; subst hx; rfl, fun hx ↦ congrArg toInterval hx⟩

private def valQ (x : EATensor E F) : Q E F := (toInterval x).val

private lemma eaTensor_ext {x y : EATensor E F} (h : valQ x = valQ y) : x = y := by
  have hi : toInterval x = toInterval y := GeneralizedEffectAlgebra.Interval.ext h
  cases x; cases y; congr

private lemma valQ_zero : valQ (0 : EATensor E F) = 0 := by
  change (@Zero.zero _ Interval.instEffectAlgebra.toZero).val = 0
  rw [interval_zero_eq, Interval.coe_zero]

private lemma valQ_one : valQ (1 : EATensor E F) = unitQ := by
  change (@One.one _ Interval.instEffectAlgebra.toOne).val = unitQ
  rw [interval_one_eq, Interval.coe_one]

private lemma valQ_oadd?_eq_some_iff {x y z : EATensor E F} :
    oadd? x y = some z ↔ oadd? (valQ x) (valQ y) = some (valQ z) := by
  change (oadd? (toInterval x) (toInterval y)).map EATensor.mk = some z ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact GeneralizedEffectAlgebra.Interval.oadd?_eq_some_iff.mp hs
  · intro h
    refine ⟨toInterval z, GeneralizedEffectAlgebra.Interval.oadd?_eq_some_iff.mpr h, ?_⟩
    cases z; rfl

/-- Pure (simple) tensor element `tmul a b` (`a ⊗ b`) in `Order.EATensor E F`. -/
noncomputable def tmul (a : E) (b : F) : EATensor E F :=
  .mk ⟨Quotient.mk (qSetoid E F) ⟨[(a, b)], isDefined_singleton a b⟩, singleton_le_unitQ a b⟩

private lemma valQ_tmul (a : E) (b : F) :
    valQ (tmul a b) = Quotient.mk (qSetoid E F) ⟨[(a, b)], isDefined_singleton a b⟩ := rfl

end Core

/-- The universal effect algebra bihomomorphism `E → F → EATensor E F`, `(a, b) ↦ tmul a b`. -/
noncomputable def bihom (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] :
    EABihom E F (EATensor E F) where
  toFun := tmul
  map_oadd?_left' {a₁ a₂ s} b h := valQ_oadd?_eq_some_iff.mpr <| by
    rw [valQ_tmul, valQ_tmul, valQ_tmul]
    exact (oaddAuxQ_mk_eq_some_iff _ _ _).mpr ⟨fun G _ β ↦ by
      change (evalList β [(a₁, b), (a₂, b)]).isSome
      simp [evalList, β.map_oadd?_left b h],
      fun G _ β ↦ by
        change evalList β [(a₁, b), (a₂, b)] = evalList β [(s, b)]
        simp [evalList, β.map_oadd?_left b h]⟩
  map_oadd?_right' a {b₁ b₂ s} h := valQ_oadd?_eq_some_iff.mpr <| by
    rw [valQ_tmul, valQ_tmul, valQ_tmul]
    exact (oaddAuxQ_mk_eq_some_iff _ _ _).mpr ⟨fun G _ β ↦ by
      change (evalList β [(a, b₁), (a, b₂)]).isSome
      simp [evalList, β.map_oadd?_right a h],
      fun G _ β ↦ by
        change evalList β [(a, b₁), (a, b₂)] = evalList β [(a, s)]
        simp [evalList, β.map_oadd?_right a h]⟩
  map_one_one' := eaTensor_ext ((valQ_tmul 1 1).trans valQ_one.symm)

section Core
variable {E : Type u} {F : Type v} [EffectAlgebra E] [EffectAlgebra F]

@[simp, grind =] theorem bihom_apply (a : E) (b : F) : bihom E F a b = tmul a b := by rfl

@[simp, grind =] theorem tmul_one_one : tmul (1 : E) (1 : F) = 1 :=
  (bihom E F).map_one_one

@[simp, grind =] theorem tmul_zero_left (b : F) : tmul (0 : E) b = 0 :=
  (bihom E F).map_zero_left b

@[simp, grind =] theorem tmul_zero_right (a : E) : tmul a (0 : F) = 0 :=
  (bihom E F).map_zero_right a

theorem tmul_oadd?_left {a₁ a₂ s : E} (b : F) (h : oadd? a₁ a₂ = some s) :
    oadd? (tmul a₁ b) (tmul a₂ b) = some (tmul s b) :=
  (bihom E F).map_oadd?_left b h

theorem tmul_oadd?_right (a : E) {b₁ b₂ s : F} (h : oadd? b₁ b₂ = some s) :
    oadd? (tmul a b₁) (tmul a b₂) = some (tmul a s) :=
  (bihom E F).map_oadd?_right a h

theorem tmul_ortho_left {a₁ a₂ : E} (b : F) (h : Ortho a₁ a₂) :
    Ortho (tmul a₁ b) (tmul a₂ b) :=
  (bihom E F).map_ortho_left b h

theorem tmul_ortho_right (a : E) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    Ortho (tmul a b₁) (tmul a b₂) :=
  (bihom E F).map_ortho_right a h

theorem tmul_oadd_left {a₁ a₂ : E} (b : F) (h : Ortho a₁ a₂) :
    tmul (oadd a₁ a₂) b = oadd (tmul a₁ b) (tmul a₂ b) :=
  (bihom E F).map_oadd_left b h

theorem tmul_oadd_right (a : E) {b₁ b₂ : F} (h : Ortho b₁ b₂) :
    tmul a (oadd b₁ b₂) = oadd (tmul a b₁) (tmul a b₂) :=
  (bihom E F).map_oadd_right a h

theorem tmul_monotone_left (b : F) : Monotone (fun a : E ↦ tmul a b) :=
  (bihom E F).monotone_left b

theorem tmul_monotone_right (a : E) : Monotone (fun b : F ↦ tmul a b) :=
  (bihom E F).monotone_right a

private lemma evalList_bihom_eq_some :
    ∀ (xs : List (E × F)) (y : EATensor E F),
      evalList (bihom E F) xs = some y →
      ∃ h : IsDefined xs, valQ y = Quotient.mk (qSetoid E F) ⟨xs, h⟩
  | [], y, h => by
    rw [evalList_nil, Option.some.injEq] at h; subst h; exact ⟨isDefined_nil, valQ_zero⟩
  | p :: xs, y, h => by
    obtain ⟨s, hs, hps⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hxs, hval_s⟩ := evalList_bihom_eq_some xs s hs
    rw [bihom_apply] at hps
    have hq : oaddAuxQ (Quotient.mk (qSetoid E F) ⟨[p], isDefined_singleton p.1 p.2⟩)
        (Quotient.mk (qSetoid E F) ⟨xs, hxs⟩) = some (valQ y) := by
      rw [← valQ_tmul p.1 p.2, ← hval_s]
      exact valQ_oadd?_eq_some_iff.mp hps
    induction hval : valQ y using Quotient.inductionOn with | h z =>
    rw [hval] at hq
    obtain ⟨hpxs, hrel⟩ := (oaddAuxQ_mk_eq_some_iff _ _ z).mp hq
    exact ⟨hpxs, (Quotient.sound (s := qSetoid E F) hrel).symm⟩

/-- Every `y : Order.EATensor E F` is a finite orthogonal sum of pure tensors `tmul a b`. -/
theorem exists_listOrthoSum_tmul (y : EATensor E F) :
    ∃ xs : List (E × F), ListOrthoSum (xs.map fun p ↦ tmul p.1 p.2) y := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep (valQ y)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (x.property (EATensor E F) (bihom E F))
  obtain ⟨_, hval_z⟩ := evalList_bihom_eq_some x.val z hz
  have hyz : z = y := eaTensor_ext (hval_z.trans hx)
  subst hyz
  refine ⟨x.val, ?_⟩
  simpa only [bihom_apply] using (evalList_eq_some_iff (bihom E F) x.val z).mp hz

/-- If `E` is subsingleton, then `Order.EATensor E F` is subsingleton. -/
theorem subsingleton_of_subsingleton_left [Subsingleton E] : Subsingleton (EATensor E F) :=
  EffectAlgebra.subsingleton_iff_zero_eq_one.mpr <| by
    rw [← tmul_one_one (E := E) (F := F), Subsingleton.elim (1 : E) 0, tmul_zero_left]

/-- If `F` is subsingleton, then `Order.EATensor E F` is subsingleton. -/
theorem subsingleton_of_subsingleton_right [Subsingleton F] : Subsingleton (EATensor E F) :=
  EffectAlgebra.subsingleton_iff_zero_eq_one.mpr <| by
    rw [← tmul_one_one (E := E) (F := F), Subsingleton.elim (1 : F) 0, tmul_zero_right]

end Core

/-! ### Arbitrary-Universe Transfer and Universal Property -/

section Universal

section TermModel

variable {E : Type u} {F : Type v} {H : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]

private inductive Term (E : Type u) (F : Type v) : Type (max u v)
  | zero : Term E F | one : Term E F | pure : E → F → Term E F
  | compl : Term E F → Term E F | oadd : Term E F → Term E F → Term E F

private def evalTerm (β : EABihom E F H) : Term E F → H
  | .zero => 0 | .one => 1 | .pure a b => β a b
  | .compl t => EffectAlgebra.compl (evalTerm β t)
  | .oadd t₁ t₂ => GeneralizedEffectAlgebra.oadd (evalTerm β t₁) (evalTerm β t₂)

private def termSetoid (β : EABihom E F H) : Setoid (Term E F) where
  r t₁ t₂ := evalTerm β t₁ = evalTerm β t₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private abbrev TermQuot (β : EABihom E F H) : Type (max u v) := Quotient (termSetoid β)

private def termEval (β : EABihom E F H) : TermQuot β → H :=
  Quotient.lift (evalTerm β) fun _ _ h ↦ h

private lemma termEval_injective (β : EABihom E F H) : Function.Injective (termEval β) :=
  fun u v h ↦ Quotient.inductionOn₂ u v (fun _ _ h' ↦ Quotient.sound h') h

private def termZero (β : EABihom E F H) : TermQuot β := Quotient.mk (termSetoid β) .zero

private def termOne (β : EABihom E F H) : TermQuot β := Quotient.mk (termSetoid β) .one

private def termCompl (β : EABihom E F H) : TermQuot β → TermQuot β :=
  Quotient.map .compl fun _ _ h ↦ congrArg EffectAlgebra.compl h

private def termOaddTotal (β : EABihom E F H) : TermQuot β → TermQuot β → TermQuot β :=
  Quotient.map₂ .oadd fun _ _ h₁ _ _ h₂ ↦ congrArg₂ GeneralizedEffectAlgebra.oadd h₁ h₂

private noncomputable def termOadd? (β : EABihom E F H) (u v : TermQuot β) :
    Option (TermQuot β) :=
  @dite (Option (TermQuot β)) (Ortho (termEval β u) (termEval β v))
    (Classical.propDecidable _) (fun _ ↦ some (termOaddTotal β u v)) (fun _ ↦ none)

private lemma termEval_termOaddTotal (β : EABihom E F H) (u v : TermQuot β) :
    termEval β (termOaddTotal β u v) = oadd (termEval β u) (termEval β v) :=
  Quotient.inductionOn₂ u v fun _ _ ↦ rfl

private lemma termOadd?_map (β : EABihom E F H) (u v : TermQuot β) :
    (termOadd? β u v).map (termEval β) = oadd? (termEval β u) (termEval β v) := by
  classical
  change (@dite (Option (TermQuot β)) (Ortho (termEval β u) (termEval β v)) _ _ _).map _ = _
  split_ifs with h
  · rw [Option.map_some, termEval_termOaddTotal, oadd?_eq_some h]
  · rw [Option.map_none, oadd?_eq_none h]

private lemma option_bind_map_comm {α γ : Type*} (m : Option α) (f : α → Option α)
    (ι : α → γ) (g : γ → Option γ) (h : ∀ x, (f x).map ι = g (ι x)) :
    (m.bind f).map ι = (m.map ι).bind g := by
  cases m with
  | none => rfl
  | some x => exact h x

@[instance_reducible]
private noncomputable def instEffectAlgebraTermQuot (β : EABihom E F H) :
    EffectAlgebra (TermQuot β) :=
  let _ : Zero (TermQuot β) := ⟨termZero β⟩
  let _ : One (TermQuot β) := ⟨termOne β⟩
  EffectAlgebra.ofAxioms (termOadd? β) (termCompl β)
    (fun u v ↦ (Option.map_injective (termEval_injective β)) <| by
      rw [termOadd?_map, termOadd?_map, oadd?_comm])
    (fun u v w ↦ (Option.map_injective (termEval_injective β)) <| by
      rw [option_bind_map_comm _ _ (termEval β) (fun x ↦ oadd? x (termEval β w))
          (fun x ↦ termOadd?_map β x w),
        termOadd?_map,
        option_bind_map_comm _ _ (termEval β) (fun y ↦ oadd? (termEval β u) y)
          (fun y ↦ termOadd?_map β u y),
        termOadd?_map, oadd?_assoc])
    (fun u v ↦ by
      have hc : termEval β (termCompl β u) = EffectAlgebra.compl (termEval β u) :=
        Quotient.inductionOn u fun _ ↦ rfl
      have h1 : termEval β (1 : TermQuot β) = 1 := rfl
      rw [← (Option.map_injective (termEval_injective β)).eq_iff, termOadd?_map, Option.map_some,
        h1, oadd?_eq_one_iff, ← hc, (termEval_injective β).eq_iff])
    (fun u ↦ by
      have h0 : termEval β (0 : TermQuot β) = 0 := rfl
      have h1 : termEval β (1 : TermQuot β) = 1 := rfl
      rw [← Option.isSome_map (f := termEval β), termOadd?_map, h1, ortho_one_iff,
        ← h0, (termEval_injective β).eq_iff])

private lemma termQuot_zero (β : EABihom E F H) :
    @Zero.zero (TermQuot β) (@toZero _ (@toGeneralizedEffectAlgebra _
      (instEffectAlgebraTermQuot β))) = termZero β := by
  let _ : Zero (TermQuot β) := ⟨termZero β⟩
  let _ : One (TermQuot β) := ⟨termOne β⟩
  exact EffectAlgebra.ofAxioms_zero _ _ _ _ _ _

private lemma termQuot_one (β : EABihom E F H) :
    @One.one (TermQuot β) (instEffectAlgebraTermQuot β).toOne = termOne β := by
  let _ : Zero (TermQuot β) := ⟨termZero β⟩
  let _ : One (TermQuot β) := ⟨termOne β⟩
  exact EffectAlgebra.ofAxioms_one _ _ _ _ _ _

private lemma termQuot_oadd? (β : EABihom E F H) (u v : TermQuot β) :
    @oadd? (TermQuot β) (instEffectAlgebraTermQuot β).toGeneralizedEffectAlgebra u v =
      termOadd? β u v := by
  let _ : Zero (TermQuot β) := ⟨termZero β⟩
  let _ : One (TermQuot β) := ⟨termOne β⟩
  exact congrFun (congrFun (EffectAlgebra.ofAxioms_oadd? _ _ _ _ _ _) u) v

private noncomputable def termBihom (β : EABihom E F H) :
    @EABihom E F (TermQuot β) _ _ (instEffectAlgebraTermQuot β) :=
  let _ := instEffectAlgebraTermQuot β
  let hinj := termEval_injective β
  { toFun := fun a b ↦ Quotient.mk (termSetoid β) (.pure a b)
    map_oadd?_left' := fun {a₁ a₂ s} b h ↦ Option.map_injective hinj <| by
      rw [termQuot_oadd?, termOadd?_map, Option.map_some]; exact β.map_oadd?_left b h
    map_oadd?_right' := fun a {b₁ b₂ s} h ↦ Option.map_injective hinj <| by
      rw [termQuot_oadd?, termOadd?_map, Option.map_some]; exact β.map_oadd?_right a h
    map_one_one' := hinj <| by
      rw [show (1 : TermQuot β) = termOne β from termQuot_one β]; exact β.map_one_one }

private lemma evalList_eq_map_termEval (β : EABihom E F H) (xs : List (E × F)) :
    let _ := instEffectAlgebraTermQuot β
    evalList β xs = (evalList (termBihom β) xs).map (termEval β) := by
  let _ := instEffectAlgebraTermQuot β
  induction xs with
  | nil =>
    rw [evalList_nil, evalList_nil, Option.map_some,
      show (0 : TermQuot β) = termZero β from termQuot_zero β]
    rfl
  | cons p xs ih =>
    change (evalList β xs).bind (fun s ↦ oadd? (β p.1 p.2) s) = _
    rw [ih, evalList]
    symm
    refine option_bind_map_comm _ _ (termEval β) (fun s ↦ oadd? (β p.1 p.2) s) fun s ↦ ?_
    rw [termQuot_oadd?]
    exact termOadd?_map β (termBihom β p.1 p.2) s

private lemma isDefined_forall {xs : List (E × F)} (h : IsDefined xs) (β : EABihom E F H) :
    (evalList β xs).isSome := by
  let _ := instEffectAlgebraTermQuot β
  rw [evalList_eq_map_termEval β xs, Option.isSome_map]
  exact h (TermQuot β) (termBihom β)

private lemma rel_forall {x y : QRep E F} (h : Rel x y) (β : EABihom E F H) :
    evalList β x.val = evalList β y.val := by
  let _ := instEffectAlgebraTermQuot β
  rw [evalList_eq_map_termEval β x.val, evalList_eq_map_termEval β y.val]
  exact congrArg (Option.map (termEval β)) (h (TermQuot β) (termBihom β))

private noncomputable def evalQ (β : EABihom E F H) : GEAHom (Q E F) H where
  toFun := Quotient.lift (fun x : QRep E F ↦ (evalList β x.val).get (isDefined_forall x.property β))
    fun x y h ↦ by
      apply Option.some.inj; rw [Option.some_get, Option.some_get]; exact rel_forall h β
  map_oadd?_some' {q₁ q₂ q₃} h := by
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    induction q₃ using Quotient.inductionOn with | h z =>
    obtain ⟨hxy, hrel⟩ := (oaddAuxQ_mk_eq_some_iff x y z).mp h
    have hx := Option.some_get (isDefined_forall x.property β)
    have hy := Option.some_get (isDefined_forall y.property β)
    have hz := Option.some_get (isDefined_forall z.property β)
    have hev : evalList β (x.val ++ y.val) = evalList β z.val := rel_forall hrel β
    rw [evalList_append, ← hx, ← hy, Option.bind_some, Option.bind_some, ← hz] at hev
    exact hev

private lemma evalQ_mk (β : EABihom E F H) (x : QRep E F) :
    some (evalQ β (Quotient.mk (qSetoid E F) x)) = evalList β x.val :=
  Option.some_get (isDefined_forall x.property β)

end TermModel

variable {E : Type u} {F : Type v} {H : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]

/-- Universal property of `Order.EATensor E F`: lift any effect algebra bihomomorphism
`β : EABihom E F H` to a unique unit-preserving morphism `EATensor E F → H`. -/
noncomputable def lift (β : EABihom E F H) : EffectAlgebraHom (EATensor E F) H where
  toFun x := evalQ β (valQ x)
  map_oadd?_some' {_ _ _} h := (evalQ β).map_oadd?_eq_some (valQ_oadd?_eq_some_iff.mp h)
  map_one' := Option.some.inj <| by
    rw [valQ_one]
    exact (evalQ_mk β ⟨[(1, 1)], isDefined_singleton 1 1⟩).trans
      (by rw [evalList_singleton, β.map_one_one])

/-- Evaluation of `EATensor.lift β` on pure tensors `tmul a b`. -/
@[simp, grind =]
theorem lift_tmul (β : EABihom E F H) (a : E) (b : F) :
    lift β (tmul a b) = β a b := by
  apply Option.some.inj
  dsimp only [lift]
  rw [EffectAlgebraHom.coe_mk, GEAHom.coe_mk, valQ_tmul,
    evalQ_mk β ⟨[(a, b)], isDefined_singleton a b⟩, evalList_singleton]

/-- Uniqueness of `GEAHom (EATensor E F) H` determined by values on pure tensors `tmul a b`. -/
theorem geahom_ext {f g : GEAHom (EATensor E F) H}
    (h : ∀ (a : E) (b : F), f (tmul a b) = g (tmul a b)) : f = g := by
  ext y
  obtain ⟨xs, hxs⟩ := exists_listOrthoSum_tmul y
  have hf := f.map_listOrthoSum hxs
  have hg := g.map_listOrthoSum hxs
  have hmap : (xs.map fun p ↦ tmul p.1 p.2).map f = (xs.map fun p ↦ tmul p.1 p.2).map g := by
    simp [List.map_map, Function.comp_def, h]
  rw [hmap] at hf
  exact listOrthoSum_unique hf hg

/-- Uniqueness of `EffectAlgebraHom (EATensor E F) H` determined by values on pure tensors. -/
theorem hom_ext {f g : EffectAlgebraHom (EATensor E F) H}
    (h : ∀ (a : E) (b : F), f (tmul a b) = g (tmul a b)) : f = g := by
  have hgea : f.toGEAHom = g.toGEAHom := geahom_ext h
  exact EffectAlgebraHom.ext fun x ↦ DFunLike.congr_fun hgea x

/-- Uniqueness of the universal lift `EATensor.lift β`. -/
theorem lift_unique (β : EABihom E F H) (f : EffectAlgebraHom (EATensor E F) H)
    (hf : ∀ (a : E) (b : F), f (tmul a b) = β a b) : f = lift β :=
  hom_ext fun a b ↦ (hf a b).trans (lift_tmul β a b).symm

end Universal

/-- Natural bijection between `EffectAlgebraHom (EATensor E F) H` and `EABihom E F H`. -/
noncomputable def homEquivBihom (E : Type u) (F : Type v) (H : Type w)
    [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H] :
    EffectAlgebraHom (EATensor E F) H ≃ EABihom E F H where
  toFun f := (bihom E F).postcomp f
  invFun := lift
  left_inv f := (lift_unique _ f fun a b ↦ by rw [EABihom.postcomp_apply, bihom_apply]).symm
  right_inv β := by ext a b; rw [EABihom.postcomp_apply, bihom_apply, lift_tmul]

section Universal
variable {E : Type u} {F : Type v} {H : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra H]

@[simp, grind =]
theorem homEquivBihom_apply (f : EffectAlgebraHom (EATensor E F) H) (a : E) (b : F) :
    homEquivBihom E F H f a b = f (tmul a b) := by
  dsimp only [homEquivBihom]; rw [Equiv.coe_fn_mk, EABihom.postcomp_apply, bihom_apply]

@[simp, grind =]
theorem homEquivBihom_symm_apply (β : EABihom E F H) :
    (homEquivBihom E F H).symm β = lift β := by dsimp only [homEquivBihom]; rfl

/-- Extensionality on left-associated threefold tensor products `EATensor (EATensor E₁ E₂) E₃`. -/
theorem ext_threefold {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃]
    {f g : EffectAlgebraHom (EATensor (EATensor E₁ E₂) E₃) H}
    (h : ∀ (a : E₁) (b : E₂) (c : E₃),
      f (tmul (tmul a b) c) = g (tmul (tmul a b) c)) : f = g :=
  hom_ext fun x c ↦ by
    have hgea := geahom_ext
      (f := f.toGEAHom.comp ((bihom (EATensor E₁ E₂) E₃).toGEAHomRight c))
      (g := g.toGEAHom.comp ((bihom (EATensor E₁ E₂) E₃).toGEAHomRight c))
      fun a b ↦ by simpa only [GEAHom.comp_apply, EABihom.toGEAHomRight_apply, bihom_apply,
        EffectAlgebraHom.toGEAHom_apply] using h a b c
    simpa only [GEAHom.comp_apply, EABihom.toGEAHomRight_apply, bihom_apply,
      EffectAlgebraHom.toGEAHom_apply] using DFunLike.congr_fun hgea x

/-- Extensionality on right-associated threefold `EATensor E₁ (EATensor E₂ E₃)`. -/
theorem ext_threefold_right {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃]
    {f g : EffectAlgebraHom (EATensor E₁ (EATensor E₂ E₃)) H}
    (h : ∀ (a : E₁) (b : E₂) (c : E₃),
      f (tmul a (tmul b c)) = g (tmul a (tmul b c))) : f = g :=
  hom_ext fun a y ↦ by
    have hgea := geahom_ext
      (f := f.toGEAHom.comp ((bihom E₁ (EATensor E₂ E₃)).toGEAHomLeft a))
      (g := g.toGEAHom.comp ((bihom E₁ (EATensor E₂ E₃)).toGEAHomLeft a))
      fun b c ↦ by simpa only [GEAHom.comp_apply, EABihom.toGEAHomLeft_apply, bihom_apply,
        EffectAlgebraHom.toGEAHom_apply] using h a b c
    simpa only [GEAHom.comp_apply, EABihom.toGEAHomLeft_apply, bihom_apply,
      EffectAlgebraHom.toGEAHom_apply] using DFunLike.congr_fun hgea y

/-- Extensionality on fourfold left-associated tensor products. -/
theorem ext_fourfold {W : Type u₁} {X : Type u₂} {Y : Type u₃} {Z : Type v₁}
    [EffectAlgebra W] [EffectAlgebra X] [EffectAlgebra Y] [EffectAlgebra Z]
    {f g : EffectAlgebraHom (EATensor (EATensor (EATensor W X) Y) Z) H}
    (h : ∀ (w : W) (x : X) (y : Y) (z : Z),
      f (tmul (tmul (tmul w x) y) z) = g (tmul (tmul (tmul w x) y) z)) : f = g :=
  ext_threefold fun wx y z ↦ by
    have hgea := geahom_ext
      (f := f.toGEAHom.comp (((bihom (EATensor (EATensor W X) Y) Z).toGEAHomRight z).comp
        ((bihom (EATensor W X) Y).toGEAHomRight y)))
      (g := g.toGEAHom.comp (((bihom (EATensor (EATensor W X) Y) Z).toGEAHomRight z).comp
        ((bihom (EATensor W X) Y).toGEAHomRight y)))
      fun w x ↦ by simpa only [GEAHom.comp_apply, EABihom.toGEAHomRight_apply, bihom_apply,
        EffectAlgebraHom.toGEAHom_apply] using h w x y z
    simpa only [GEAHom.comp_apply, EABihom.toGEAHomRight_apply, bihom_apply,
      EffectAlgebraHom.toGEAHom_apply] using DFunLike.congr_fun hgea wx

end Universal

/-! ### Functoriality, Associators, and Unitors -/

section FunctorialAndCoherence

/-- Functorial tensor product of effect algebra morphisms. -/
noncomputable def mapHom {E₁ : Type u₁} {E₂ : Type u₂} {F₁ : Type v₁} {F₂ : Type v₂}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra F₁] [EffectAlgebra F₂]
    (f : EffectAlgebraHom E₁ E₂) (g : EffectAlgebraHom F₁ F₂) :
    EffectAlgebraHom (EATensor E₁ F₁) (EATensor E₂ F₂) :=
  lift ((bihom E₂ F₂).precomp f g)

/-- Action of `EATensor.mapHom f g` on pure tensors `tmul a b`. -/
@[simp, grind =]
theorem mapHom_tmul {E₁ : Type u₁} {E₂ : Type u₂} {F₁ : Type v₁} {F₂ : Type v₂}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra F₁] [EffectAlgebra F₂]
    (f : EffectAlgebraHom E₁ E₂) (g : EffectAlgebraHom F₁ F₂) (a : E₁) (b : F₁) :
    mapHom f g (tmul a b) = tmul (f a) (g b) := by
  dsimp only [mapHom]
  rw [lift_tmul, EABihom.precomp_apply, bihom_apply]

private def intervalValGEAHom {E : Type*} [GeneralizedEffectAlgebra E] (a : E) :
    GEAHom (Interval a) E where
  toFun := Interval.val
  map_oadd?_some' {_ _ _} h := Interval.oadd?_eq_some_iff.mp h

private lemma intervalValGEAHom_apply {E : Type*} [GeneralizedEffectAlgebra E] (a : E)
    (x : Interval a) : intervalValGEAHom a x = x.val := rfl

section Assoc

variable {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
  [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃]

private lemma tmul_threefold_right_le (a : E₁) (b : E₂) (c : E₃) :
    tmul a (tmul b c) ≤ tmul (1 : E₁) (tmul (1 : E₂) c) :=
  le_trans (tmul_monotone_right a (tmul_monotone_left c (le_one b)))
    (tmul_monotone_left (tmul (1 : E₂) c) (le_one a))

private noncomputable def assocSliceL (c : E₃) :
    EABihom E₁ E₂ (Interval (tmul (1 : E₁) (tmul (1 : E₂) c))) where
  toFun a b := ⟨tmul a (tmul b c), tmul_threefold_right_le a b c⟩
  map_oadd?_left' {_ _ _} b h := Interval.oadd?_eq_some_iff.mpr (tmul_oadd?_left (tmul b c) h)
  map_oadd?_right' a {_ _ _} h :=
    Interval.oadd?_eq_some_iff.mpr (tmul_oadd?_right a (tmul_oadd?_left c h))
  map_one_one' := Interval.ext (interval_val_one _).symm

private noncomputable def assocLeftGEA (c : E₃) :
    GEAHom (EATensor E₁ E₂) (EATensor E₁ (EATensor E₂ E₃)) :=
  (intervalValGEAHom _).comp (lift (assocSliceL (E₁ := E₁) (E₂ := E₂) c)).toGEAHom

private lemma assocLeftGEA_tmul (a : E₁) (b : E₂) (c : E₃) :
    assocLeftGEA c (tmul a b) = tmul a (tmul b c) := by
  dsimp only [assocLeftGEA]
  rw [GEAHom.comp_apply, intervalValGEAHom_apply, EffectAlgebraHom.toGEAHom_apply, lift_tmul]
  rfl

private lemma assocLeftGEA_le (c : E₃) (x : EATensor E₁ E₂) :
    assocLeftGEA c x ≤ tmul (1 : E₁) (tmul (1 : E₂) c) := by
  dsimp only [assocLeftGEA]; rw [GEAHom.comp_apply, intervalValGEAHom_apply]
  exact Interval.coe_le _

private lemma assocLeftGEA_oadd? {c₁ c₂ c : E₃} (h : oadd? c₁ c₂ = some c) (x : EATensor E₁ E₂) :
    oadd? (assocLeftGEA (E₁ := E₁) (E₂ := E₂) c₁ x) (assocLeftGEA c₂ x) =
      some (assocLeftGEA c x) := by
  have htop_ortho : Ortho (tmul (1 : E₁) (tmul (1 : E₂) c₁))
      (tmul (1 : E₁) (tmul (1 : E₂) c₂)) :=
    (oadd?_eq_some_iff.mp (tmul_oadd?_right (1 : E₁) (tmul_oadd?_right (1 : E₂) h))).1
  have hortho : ∀ y : EATensor E₁ E₂, Ortho (assocLeftGEA c₁ y) (assocLeftGEA c₂ y) := fun y ↦
    ortho_of_ortho_of_le htop_ortho (assocLeftGEA_le c₁ y) (assocLeftGEA_le c₂ y)
  have hGEA : Ortho (assocLeftGEA (E₁ := E₁) (E₂ := E₂) c₁) (assocLeftGEA c₂) :=
    GEAHom.ortho_iff.mpr hortho
  have hsum : oadd (assocLeftGEA (E₁ := E₁) (E₂ := E₂) c₁) (assocLeftGEA c₂) =
      assocLeftGEA c := geahom_ext fun a b ↦ by
    rw [GEAHom.oadd_apply hGEA, assocLeftGEA_tmul, assocLeftGEA_tmul, assocLeftGEA_tmul]
    exact (oadd?_eq_some_iff.mp (tmul_oadd?_right a (tmul_oadd?_right b h))).2
  rw [oadd?_eq_some_iff]; refine ⟨hortho x, ?_⟩; rw [← GEAHom.oadd_apply hGEA x, hsum]

private lemma tmul_threefold_left_le (a : E₁) (b : E₂) (c : E₃) :
    tmul (tmul a b) c ≤ tmul (tmul a (1 : E₂)) (1 : E₃) :=
  le_trans (tmul_monotone_right (tmul a b) (le_one c))
    (tmul_monotone_left (1 : E₃) (tmul_monotone_right a (le_one b)))

private noncomputable def assocSliceR (a : E₁) :
    EABihom E₂ E₃ (Interval (tmul (tmul a (1 : E₂)) (1 : E₃))) where
  toFun b c := ⟨tmul (tmul a b) c, tmul_threefold_left_le a b c⟩
  map_oadd?_left' {_ _ _} c h :=
    Interval.oadd?_eq_some_iff.mpr (tmul_oadd?_left c (tmul_oadd?_right a h))
  map_oadd?_right' b {_ _ _} h := Interval.oadd?_eq_some_iff.mpr (tmul_oadd?_right (tmul a b) h)
  map_one_one' := Interval.ext (interval_val_one _).symm

private noncomputable def assocRightGEA (a : E₁) :
    GEAHom (EATensor E₂ E₃) (EATensor (EATensor E₁ E₂) E₃) :=
  (intervalValGEAHom _).comp (lift (assocSliceR (E₂ := E₂) (E₃ := E₃) a)).toGEAHom

private lemma assocRightGEA_tmul (a : E₁) (b : E₂) (c : E₃) :
    assocRightGEA a (tmul b c) = tmul (tmul a b) c := by
  dsimp only [assocRightGEA]
  rw [GEAHom.comp_apply, intervalValGEAHom_apply, EffectAlgebraHom.toGEAHom_apply, lift_tmul]
  rfl

private lemma assocRightGEA_le (a : E₁) (y : EATensor E₂ E₃) :
    assocRightGEA a y ≤ tmul (tmul a (1 : E₂)) (1 : E₃) := by
  dsimp only [assocRightGEA]; rw [GEAHom.comp_apply, intervalValGEAHom_apply]
  exact Interval.coe_le _

private lemma assocRightGEA_oadd? {a₁ a₂ a : E₁} (h : oadd? a₁ a₂ = some a) (y : EATensor E₂ E₃) :
    oadd? (assocRightGEA (E₂ := E₂) (E₃ := E₃) a₁ y) (assocRightGEA a₂ y) =
      some (assocRightGEA a y) := by
  have htop_ortho : Ortho (tmul (tmul a₁ (1 : E₂)) (1 : E₃))
      (tmul (tmul a₂ (1 : E₂)) (1 : E₃)) :=
    (oadd?_eq_some_iff.mp (tmul_oadd?_left (1 : E₃) (tmul_oadd?_left (1 : E₂) h))).1
  have hortho : ∀ z : EATensor E₂ E₃, Ortho (assocRightGEA a₁ z) (assocRightGEA a₂ z) := fun z ↦
    ortho_of_ortho_of_le htop_ortho (assocRightGEA_le a₁ z) (assocRightGEA_le a₂ z)
  have hGEA : Ortho (assocRightGEA (E₂ := E₂) (E₃ := E₃) a₁) (assocRightGEA a₂) :=
    GEAHom.ortho_iff.mpr hortho
  have hsum : oadd (assocRightGEA (E₂ := E₂) (E₃ := E₃) a₁) (assocRightGEA a₂) =
      assocRightGEA a := geahom_ext fun b c ↦ by
    rw [GEAHom.oadd_apply hGEA, assocRightGEA_tmul, assocRightGEA_tmul, assocRightGEA_tmul]
    exact (oadd?_eq_some_iff.mp (tmul_oadd?_left c (tmul_oadd?_left b h))).2
  rw [oadd?_eq_some_iff]; refine ⟨hortho y, ?_⟩; rw [← GEAHom.oadd_apply hGEA y, hsum]

end Assoc

/-- Forward associator morphism `EATensor (EATensor E₁ E₂) E₃ → EATensor E₁ (EATensor E₂ E₃)`. -/
noncomputable def assocHom (E₁ : Type u₁) (E₂ : Type u₂) (E₃ : Type u₃)
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] :
    EffectAlgebraHom (EATensor (EATensor E₁ E₂) E₃) (EATensor E₁ (EATensor E₂ E₃)) :=
  lift
    { toFun := fun x c ↦ assocLeftGEA c x
      map_oadd?_left' := fun {_ _ _} c h ↦ (assocLeftGEA c).map_oadd?_eq_some h
      map_oadd?_right' := fun x {_ _ _} h ↦ assocLeftGEA_oadd? h x
      map_one_one' := by
        dsimp only [assocLeftGEA]
        rw [GEAHom.comp_apply, intervalValGEAHom_apply, EffectAlgebraHom.toGEAHom_apply,
          EffectAlgebraHom.map_one, interval_val_one, tmul_one_one, tmul_one_one] }

/-- Action of `EATensor.assocHom` on threefold pure tensors. -/
@[simp, grind =] theorem assocHom_tmul {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] (a : E₁) (b : E₂) (c : E₃) :
    assocHom E₁ E₂ E₃ (tmul (tmul a b) c) = tmul a (tmul b c) := by
  dsimp only [assocHom]; rw [lift_tmul, EABihom.coe_mk]; exact assocLeftGEA_tmul a b c

/-- Inverse associator morphism `EATensor E₁ (EATensor E₂ E₃) → EATensor (EATensor E₁ E₂) E₃`. -/
noncomputable def assocInv (E₁ : Type u₁) (E₂ : Type u₂) (E₃ : Type u₃)
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] :
    EffectAlgebraHom (EATensor E₁ (EATensor E₂ E₃)) (EATensor (EATensor E₁ E₂) E₃) :=
  lift
    { toFun := fun a y ↦ assocRightGEA a y
      map_oadd?_left' := fun {_ _ _} y h ↦ assocRightGEA_oadd? h y
      map_oadd?_right' := fun a {_ _ _} h ↦ (assocRightGEA a).map_oadd?_eq_some h
      map_one_one' := by
        dsimp only [assocRightGEA]
        rw [GEAHom.comp_apply, intervalValGEAHom_apply, EffectAlgebraHom.toGEAHom_apply,
          EffectAlgebraHom.map_one, interval_val_one, tmul_one_one, tmul_one_one] }

/-- Action of `EATensor.assocInv` on threefold pure tensors. -/
@[simp, grind =] theorem assocInv_tmul {E₁ : Type u₁} {E₂ : Type u₂} {E₃ : Type u₃}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] (a : E₁) (b : E₂) (c : E₃) :
    assocInv E₁ E₂ E₃ (tmul a (tmul b c)) = tmul (tmul a b) c := by
  dsimp only [assocInv]; rw [lift_tmul, EABihom.coe_mk]; exact assocRightGEA_tmul a b c

section Unitors
open scoped EffectAlgebra.Instances

/-- Forward left unitor morphism `EATensor (ULift.{u} Bool) E → E`. -/
noncomputable def leftUnitorHom (E : Type u) [EffectAlgebra E] :
    EffectAlgebraHom (EATensor (ULift.{u} Bool) E) E :=
  lift
    { toFun := fun b x ↦ if b.down then x else 0
      map_oadd?_left' := fun {b₁ b₂ s} x h ↦ by
        rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩ <;> rcases s with ⟨_ | _⟩ <;>
          simp [uliftBool_oadd?] at h ⊢
      map_oadd?_right' := fun b {x₁ x₂ s} h ↦ by
        rcases b with ⟨_ | _⟩ <;> [exact zero_oadd? 0; exact h]
      map_one_one' := rfl }

/-- Action of `EATensor.leftUnitorHom` on pure tensors. -/
@[simp, grind =] theorem leftUnitorHom_tmul {E : Type u} [EffectAlgebra E]
    (b : ULift.{u} Bool) (x : E) :
    leftUnitorHom E (tmul b x) = if b.down then x else 0 := by
  dsimp only [leftUnitorHom]; rw [lift_tmul, EABihom.coe_mk]

/-- Action of `EATensor.leftUnitorHom` on `tmul ⟨true⟩ x`. -/
theorem leftUnitorHom_true {E : Type u} [EffectAlgebra E] (x : E) :
    leftUnitorHom E (tmul (⟨true⟩ : ULift.{u} Bool) x) = x := by simp

/-- Action of `EATensor.leftUnitorHom` on `tmul ⟨false⟩ x`. -/
theorem leftUnitorHom_false {E : Type u} [EffectAlgebra E] (x : E) :
    leftUnitorHom E (tmul (⟨false⟩ : ULift.{u} Bool) x) = 0 := by simp

/-- Inverse left unitor morphism `E → EATensor (ULift.{u} Bool) E`. -/
noncomputable def leftUnitorInv (E : Type u) [EffectAlgebra E] :
    EffectAlgebraHom E (EATensor (ULift.{u} Bool) E) :=
  (bihom (ULift.{u} Bool) E).toEffectAlgebraHomLeft

/-- Evaluation of `EATensor.leftUnitorInv`. -/
@[simp, grind =] theorem leftUnitorInv_apply {E : Type u} [EffectAlgebra E] (x : E) :
    leftUnitorInv E x = tmul (⟨true⟩ : ULift.{u} Bool) x := by
  dsimp only [leftUnitorInv]
  rw [EABihom.toEffectAlgebraHomLeft_apply, bihom_apply, uliftBool_one]

/-- Forward right unitor morphism `EATensor E (ULift.{u} Bool) → E`. -/
noncomputable def rightUnitorHom (E : Type u) [EffectAlgebra E] :
    EffectAlgebraHom (EATensor E (ULift.{u} Bool)) E :=
  lift
    { toFun := fun x b ↦ if b.down then x else 0
      map_oadd?_left' := fun {x₁ x₂ s} b h ↦ by
        rcases b with ⟨_ | _⟩ <;> [exact zero_oadd? 0; exact h]
      map_oadd?_right' := fun x {b₁ b₂ s} h ↦ by
        rcases b₁ with ⟨_ | _⟩ <;> rcases b₂ with ⟨_ | _⟩ <;> rcases s with ⟨_ | _⟩ <;>
          simp [uliftBool_oadd?] at h ⊢
      map_one_one' := rfl }

/-- Action of `EATensor.rightUnitorHom` on pure tensors. -/
@[simp, grind =] theorem rightUnitorHom_tmul {E : Type u} [EffectAlgebra E]
    (x : E) (b : ULift.{u} Bool) :
    rightUnitorHom E (tmul x b) = if b.down then x else 0 := by
  dsimp only [rightUnitorHom]; rw [lift_tmul, EABihom.coe_mk]

/-- Action of `EATensor.rightUnitorHom` on `tmul x ⟨true⟩`. -/
theorem rightUnitorHom_true {E : Type u} [EffectAlgebra E] (x : E) :
    rightUnitorHom E (tmul x (⟨true⟩ : ULift.{u} Bool)) = x := by simp

/-- Action of `EATensor.rightUnitorHom` on `tmul x ⟨false⟩`. -/
theorem rightUnitorHom_false {E : Type u} [EffectAlgebra E] (x : E) :
    rightUnitorHom E (tmul x (⟨false⟩ : ULift.{u} Bool)) = 0 := by simp

/-- Inverse right unitor morphism `E → EATensor E (ULift.{u} Bool)`. -/
noncomputable def rightUnitorInv (E : Type u) [EffectAlgebra E] :
    EffectAlgebraHom E (EATensor E (ULift.{u} Bool)) :=
  (bihom E (ULift.{u} Bool)).toEffectAlgebraHomRight

/-- Evaluation of `EATensor.rightUnitorInv`. -/
@[simp, grind =] theorem rightUnitorInv_apply {E : Type u} [EffectAlgebra E] (x : E) :
    rightUnitorInv E x = tmul x (⟨true⟩ : ULift.{u} Bool) := by
  dsimp only [rightUnitorInv]
  rw [EABihom.toEffectAlgebraHomRight_apply, bihom_apply, uliftBool_one]

end Unitors

end FunctorialAndCoherence

end EATensor

/-! ### Monoidal Category Structure on `EffectCat` -/

namespace EffectCat

open CategoryTheory EATensor

private lemma ext_tmul {E₁ E₂ : Type u} [EffectAlgebra E₁] [EffectAlgebra E₂]
    {K : EffectCat.{u}} {f g : EffectCat.of (EATensor E₁ E₂) ⟶ K}
    (h : ∀ (a : E₁) (b : E₂), f (tmul a b) = g (tmul a b)) : f = g :=
  hom_ext <| EATensor.hom_ext h

private lemma ext_threefold_cat {E₁ E₂ E₃ : Type u}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] {K : EffectCat.{u}}
    {f g : EffectCat.of (EATensor (EATensor E₁ E₂) E₃) ⟶ K}
    (h : ∀ (a : E₁) (b : E₂) (c : E₃), f (tmul (tmul a b) c) = g (tmul (tmul a b) c)) :
    f = g :=
  hom_ext <| EATensor.ext_threefold h

private lemma ext_threefold_right_cat {E₁ E₂ E₃ : Type u}
    [EffectAlgebra E₁] [EffectAlgebra E₂] [EffectAlgebra E₃] {K : EffectCat.{u}}
    {f g : EffectCat.of (EATensor E₁ (EATensor E₂ E₃)) ⟶ K}
    (h : ∀ (a : E₁) (b : E₂) (c : E₃), f (tmul a (tmul b c)) = g (tmul a (tmul b c))) :
    f = g :=
  hom_ext <| EATensor.ext_threefold_right h

/-- Associator isomorphism `(E ⊗ F) ⊗ G ≅ E ⊗ (F ⊗ G)` in `EffectCat.{u}`. -/
noncomputable def associatorIso (E F G : EffectCat.{u}) :
    EffectCat.of (EATensor (EATensor E F) G) ≅ EffectCat.of (EATensor E (EATensor F G)) where
  hom := ofHom (assocHom E F G)
  inv := ofHom (assocInv E F G)
  hom_inv_id := ext_threefold_cat fun a b c ↦ by
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, ConcreteCategory.hom_ofHom,
      assocHom_tmul, assocInv_tmul]
  inv_hom_id := ext_threefold_right_cat fun a b c ↦ by
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, ConcreteCategory.hom_ofHom,
      assocInv_tmul, assocHom_tmul]

open scoped EffectAlgebra.Instances in
/-- Left unitor isomorphism `twoObj ⊗ E ≅ E` in `EffectCat.{u}`. -/
noncomputable def leftUnitorIso (E : EffectCat.{u}) :
    EffectCat.of (EATensor twoObj.{u} E) ≅ E where
  hom := ofHom (leftUnitorHom E)
  inv := ofHom (leftUnitorInv E)
  hom_inv_id := ext_tmul fun (b : ULift.{u} Bool) x ↦ by
    rcases b with ⟨_ | _⟩
    · simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
        ConcreteCategory.hom_ofHom, leftUnitorHom_tmul, Bool.false_eq_true, ↓reduceIte,
        EffectAlgebraHom.map_zero]
      rw [← uliftBool_zero, tmul_zero_left]
    · simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
        ConcreteCategory.hom_ofHom, leftUnitorHom_tmul, ↓reduceIte, leftUnitorInv_apply]
  inv_hom_id := ext fun x ↦ by
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
      ConcreteCategory.hom_ofHom, leftUnitorInv_apply, leftUnitorHom_tmul, ↓reduceIte]

open scoped EffectAlgebra.Instances in
/-- Right unitor isomorphism `E ⊗ twoObj ≅ E` in `EffectCat.{u}`. -/
noncomputable def rightUnitorIso (E : EffectCat.{u}) :
    EffectCat.of (EATensor E twoObj.{u}) ≅ E where
  hom := ofHom (rightUnitorHom E)
  inv := ofHom (rightUnitorInv E)
  hom_inv_id := ext_tmul fun x (b : ULift.{u} Bool) ↦ by
    rcases b with ⟨_ | _⟩
    · simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
        ConcreteCategory.hom_ofHom, rightUnitorHom_tmul, Bool.false_eq_true, ↓reduceIte,
        EffectAlgebraHom.map_zero]
      rw [← uliftBool_zero, tmul_zero_right]
    · simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
        ConcreteCategory.hom_ofHom, rightUnitorHom_tmul, ↓reduceIte, rightUnitorInv_apply]
  inv_hom_id := ext fun x ↦ by
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
      ConcreteCategory.hom_ofHom, rightUnitorInv_apply, rightUnitorHom_tmul, ↓reduceIte]

/-- Monoidal category data on `EffectCat.{u}` with tensor product `EATensor` and unit
`EffectCat.twoObj.{u}`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct EffectCat.{u} where
  tensorObj E F := EffectCat.of (EATensor E F)
  whiskerLeft _ {_ _} f := ofHom (mapHom EffectAlgebraHom.id f.hom)
  whiskerRight {_ _} f _ := ofHom (mapHom f.hom EffectAlgebraHom.id)
  tensorHom f g := ofHom (mapHom f.hom g.hom)
  tensorUnit := twoObj.{u}
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
open MonoidalCategory
/-- Definitional characterization of the monoidal product `E ⊗ F` in `EffectCat.{u}`. -/
theorem tensorObj_def (E F : EffectCat.{u}) :
    (E ⊗ F : EffectCat.{u}) = EffectCat.of (EATensor E F) := rfl

/-- Definitional characterization of the monoidal unit `𝟙_ EffectCat.{u}`. -/
theorem tensorUnit_def : (𝟙_ EffectCat.{u}) = twoObj.{u} := rfl

/-- Action of `f ⊗ₘ g` on pure tensors in `EffectCat.{u}`. -/
@[simp, grind =] theorem tensorHom_tmul {E₁ E₂ F₁ F₂ : EffectCat.{u}}
    (f : E₁ ⟶ E₂) (g : F₁ ⟶ F₂) (a : E₁) (b : F₁) :
    (f ⊗ₘ g) (tmul a b) = tmul (f a) (g b) :=
  (ofHom_apply (mapHom f.hom g.hom) (tmul a b)).trans (mapHom_tmul f.hom g.hom a b)

/-- Action of left whiskering `E ◁ f` on pure tensors in `EffectCat.{u}`. -/
@[simp, grind =] theorem whiskerLeft_tmul (E : EffectCat.{u}) {F₁ F₂ : EffectCat.{u}}
    (f : F₁ ⟶ F₂) (a : E) (b : F₁) : (E ◁ f) (tmul a b) = tmul a (f b) := by
  dsimp only [MonoidalCategoryStruct.whiskerLeft]
  rw [ofHom_apply, mapHom_tmul, EffectAlgebraHom.id_apply]

/-- Action of right whiskering `f ▷ F` on pure tensors in `EffectCat.{u}`. -/
@[simp, grind =] theorem whiskerRight_tmul {E₁ E₂ : EffectCat.{u}} (f : E₁ ⟶ E₂)
    (F : EffectCat.{u}) (a : E₁) (b : F) : (f ▷ F) (tmul a b) = tmul (f a) b := by
  dsimp only [MonoidalCategoryStruct.whiskerRight]
  rw [ofHom_apply, mapHom_tmul, EffectAlgebraHom.id_apply]

/-- Action of the associator forward morphism `(α_ E F G).hom` on pure tensors. -/
@[simp, grind =] theorem associator_hom_tmul (E F G : EffectCat.{u}) (a : E) (b : F) (c : G) :
    (α_ E F G).hom (tmul (tmul a b) c) = tmul a (tmul b c) := by
  dsimp only [MonoidalCategoryStruct.associator, associatorIso]; rw [ofHom_apply, assocHom_tmul]

/-- Action of the associator inverse morphism `(α_ E F G).inv` on pure tensors. -/
@[simp, grind =] theorem associator_inv_tmul (E F G : EffectCat.{u}) (a : E) (b : F) (c : G) :
    (α_ E F G).inv (tmul a (tmul b c)) = tmul (tmul a b) c := by
  dsimp only [MonoidalCategoryStruct.associator, associatorIso]; rw [ofHom_apply, assocInv_tmul]
section CatUnitorSimp
open scoped EffectAlgebra.Instances
/-- Action of `(λ_ E).hom` on `tmul ⟨true⟩ x`. -/
@[simp, grind =] theorem leftUnitor_hom_true (E : EffectCat.{u}) (x : E) :
    (λ_ E).hom (tmul (⟨true⟩ : ULift.{u} Bool) x) = x :=
  (ofHom_apply (leftUnitorHom E) _).trans (leftUnitorHom_true x)

/-- Action of `(λ_ E).hom` on `tmul ⟨false⟩ x`. -/
@[simp, grind =] theorem leftUnitor_hom_false (E : EffectCat.{u}) (x : E) :
    (λ_ E).hom (tmul (⟨false⟩ : ULift.{u} Bool) x) = 0 :=
  (ofHom_apply (leftUnitorHom E) _).trans (leftUnitorHom_false x)

/-- Action of `(λ_ E).inv` in `EffectCat.{u}`. -/
@[simp, grind =] theorem leftUnitor_inv_apply (E : EffectCat.{u}) (x : E) :
    (λ_ E).inv x = tmul (⟨true⟩ : ULift.{u} Bool) x :=
  (ofHom_apply (leftUnitorInv E) x).trans (leftUnitorInv_apply x)

/-- Action of `(ρ_ E).hom` on `tmul x ⟨true⟩`. -/
@[simp, grind =] theorem rightUnitor_hom_true (E : EffectCat.{u}) (x : E) :
    (ρ_ E).hom (tmul x (⟨true⟩ : ULift.{u} Bool)) = x :=
  (ofHom_apply (rightUnitorHom E) _).trans (rightUnitorHom_true x)

/-- Action of `(ρ_ E).hom` on `tmul x ⟨false⟩`. -/
@[simp, grind =] theorem rightUnitor_hom_false (E : EffectCat.{u}) (x : E) :
    (ρ_ E).hom (tmul x (⟨false⟩ : ULift.{u} Bool)) = 0 :=
  (ofHom_apply (rightUnitorHom E) _).trans (rightUnitorHom_false x)

/-- Action of `(ρ_ E).inv` in `EffectCat.{u}`. -/
@[simp, grind =] theorem rightUnitor_inv_apply (E : EffectCat.{u}) (x : E) :
    (ρ_ E).inv x = tmul x (⟨true⟩ : ULift.{u} Bool) :=
  (ofHom_apply (rightUnitorInv E) x).trans (rightUnitorInv_apply x)
end CatUnitorSimp

private lemma ext_tensor {E₁ E₂ K : EffectCat.{u}} {f g : (E₁ ⊗ E₂) ⟶ K}
    (h : ∀ (a : E₁) (b : E₂), f (tmul a b) = g (tmul a b)) : f = g :=
  hom_ext <| EATensor.hom_ext h

private lemma ext_threefold_tensor {E₁ E₂ E₃ K : EffectCat.{u}} {f g : ((E₁ ⊗ E₂) ⊗ E₃) ⟶ K}
    (h : ∀ (a : E₁) (b : E₂) (c : E₃), f (tmul (tmul a b) c) = g (tmul (tmul a b) c)) : f = g :=
  hom_ext <| EATensor.ext_threefold h

private lemma ext_fourfold_tensor {W X Y Z K : EffectCat.{u}} {f g : (((W ⊗ X) ⊗ Y) ⊗ Z) ⟶ K}
    (h : ∀ (w : W) (x : X) (y : Y) (z : Z),
      f (tmul (tmul (tmul w x) y) z) = g (tmul (tmul (tmul w x) y) z)) : f = g :=
  hom_ext <| EATensor.ext_fourfold h

/-- Universe-polymorphic monoidal category structure on `EffectCat.{u}` with tensor product
`EATensor` and monoidal unit `EffectCat.twoObj.{u}`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory EffectCat.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ by
      exact ext_tensor fun a b ↦ by simp only [tensorHom_tmul, ConcreteCategory.id_apply])
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ by
      exact ext_tensor fun a b ↦ by simp only [ConcreteCategory.comp_apply, tensorHom_tmul])
    (associator_naturality := fun _ _ _ ↦ by
      exact ext_threefold_tensor fun a b c ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, tensorHom_tmul,
          tensorHom_tmul, associator_hom_tmul, associator_hom_tmul, tensorHom_tmul, tensorHom_tmul])
    (leftUnitor_naturality := fun {X Y} f ↦ by
      exact ext_tensor fun (b : ↑(𝟙_ EffectCat.{u})) x ↦ by
        rcases b with ⟨_ | _⟩
        · simp only [ConcreteCategory.comp_apply, tensorHom_tmul, ConcreteCategory.id_apply,
            leftUnitor_hom_false]
          exact f.hom.map_zero.symm
        · simp only [ConcreteCategory.comp_apply, tensorHom_tmul, ConcreteCategory.id_apply,
            leftUnitor_hom_true])
    (rightUnitor_naturality := fun {X Y} f ↦ by
      exact ext_tensor fun x (b : ↑(𝟙_ EffectCat.{u})) ↦ by
        rcases b with ⟨_ | _⟩
        · simp only [ConcreteCategory.comp_apply, tensorHom_tmul, ConcreteCategory.id_apply,
            rightUnitor_hom_false]
          exact f.hom.map_zero.symm
        · simp only [ConcreteCategory.comp_apply, tensorHom_tmul, ConcreteCategory.id_apply,
            rightUnitor_hom_true])
    (pentagon := fun _ _ _ _ ↦ by
      exact ext_fourfold_tensor fun w x y z ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          tensorHom_tmul, ConcreteCategory.id_apply, associator_hom_tmul, associator_hom_tmul,
          tensorHom_tmul, ConcreteCategory.id_apply, associator_hom_tmul, associator_hom_tmul,
          associator_hom_tmul])
    (triangle := fun _ _ ↦ by
      exact ext_threefold_tensor fun x (b : ↑(𝟙_ EffectCat.{u})) y ↦ by
        rcases b with ⟨_ | _⟩
        · rw [ConcreteCategory.comp_apply, associator_hom_tmul, tensorHom_tmul,
            ConcreteCategory.id_apply, leftUnitor_hom_false, tensorHom_tmul, rightUnitor_hom_false,
            ConcreteCategory.id_apply, tmul_zero_right, tmul_zero_left]
        · rw [ConcreteCategory.comp_apply, associator_hom_tmul, tensorHom_tmul,
            ConcreteCategory.id_apply, leftUnitor_hom_true, tensorHom_tmul, rightUnitor_hom_true,
            ConcreteCategory.id_apply])

section OneObjTensor
open scoped EffectAlgebra.Instances
/-- Absorption of the strict terminal object on the left: `oneObj.{u} ⊗ G ≅ oneObj.{u}`. -/
@[expose] noncomputable def oneObjTensorIso (G : EffectCat.{u}) : (oneObj.{u} ⊗ G) ≅ oneObj.{u} :=
  have : Subsingleton (EATensor oneObj.{u} G) := subsingleton_of_subsingleton_left
  isoOneObjOfHom <| ofHom
    ⟨⟨fun _ ↦ (0 : EATensor oneObj.{u} G), fun {_ _ _} _ ↦ zero_oadd? 0⟩, Subsingleton.elim 0 1⟩

/-- Absorption of the strict terminal object on the right: `G ⊗ oneObj.{u} ≅ oneObj.{u}`. -/
@[expose] noncomputable def tensorOneObjIso (G : EffectCat.{u}) : (G ⊗ oneObj.{u}) ≅ oneObj.{u} :=
  have : Subsingleton (EATensor G oneObj.{u}) := subsingleton_of_subsingleton_right
  isoOneObjOfHom <| ofHom
    ⟨⟨fun _ ↦ (0 : EATensor G oneObj.{u}), fun {_ _ _} _ ↦ zero_oadd? 0⟩, Subsingleton.elim 0 1⟩
end OneObjTensor

end EffectCat

end Order

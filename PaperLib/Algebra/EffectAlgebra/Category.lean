module

public import PaperLib.Algebra.EffectAlgebra.Refinement
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.FunLike.Equiv
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Order.Hom.Basic

/-!
# Morphisms, Categories, and Coproducts of Effect Algebras

This module develops morphisms, internal hom generalized effect algebras, bundled concrete
categories, initial and strict terminal objects, the sub-two-element dichotomy, and small
categorical coproducts for generalized effect algebras and effect algebras under standard Lean
axioms.

## Main Declarations

* `Order.GEAHom`, `Order.GEAIso`, and `Order.GEAHom.instGeneralizedEffectAlgebra`: morphisms and
  isomorphisms of generalized effect algebras, with pointwise order and partial subtraction.
* `Order.EffectAlgebraHom`, `Order.EffectAlgebraIso`, and `Order.GEAIso.intervalEffectAlgebraIso`:
  unit-preserving morphisms and isomorphisms of effect algebras, preservation of `compl`, and
  invariance of `Order.HasRieszDecomposition`.
* `Order.GenEffectCat`, `Order.EffectCat`, `Order.EffectCat.twoInitial`,
  `Order.EffectCat.oneTerminal`,
  `Order.EffectCat.iso_oneObj_or_iso_twoObj_of_forall_eq_zero_or_one`,
  `Order.EffectCoprod`, and `Order.EffectCat.instHasCoproducts`: concrete categories, initial and
  strict terminal objects, dichotomy, and small categorical coproducts.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace Order

/-! ### Generalized Effect Algebra Morphisms and Pointwise Structure -/

/-- A morphism of generalized effect algebras `f : E → F` preserves defined partial sums. -/
structure GEAHom (E : Type u) (F : Type v)
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] where
  /-- Underlying function of a generalized effect algebra morphism. -/
  toFun : E → F
  /-- Preservation of defined partial sums. -/
  map_oadd?_some' : ∀ ⦃a b s : E⦄,
    GeneralizedEffectAlgebra.oadd? a b = some s →
      GeneralizedEffectAlgebra.oadd? (toFun a) (toFun b) = some (toFun s)

namespace GEAHom
open GeneralizedEffectAlgebra

section Basic
variable {E : Type u} {F : Type v} {G : Type w}
  [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] [GeneralizedEffectAlgebra G]

instance instFunLike : FunLike (GEAHom E F) E F :=
  ⟨GEAHom.toFun, fun f g h ↦ by cases f; cases g; congr⟩

@[ext] theorem ext {f g : GEAHom E F} (h : ∀ x : E, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : E → F) (hf) : ⇑(GEAHom.mk f hf) = f := by rfl

/-- Defined partial sums are preserved by any `GEAHom`. -/
theorem map_oadd?_eq_some (f : GEAHom E F) {a b s : E} (h : oadd? a b = some s) :
    oadd? (f a) (f b) = some (f s) := f.map_oadd?_some' h

/-- Construct a `GEAHom` from preservation of `Ortho` and `oadd` on orthogonal pairs. -/
def ofOrthoOadd (f : E → F) (hOrtho : ∀ ⦃a b : E⦄, Ortho a b → Ortho (f a) (f b))
    (hOadd : ∀ ⦃a b : E⦄, Ortho a b → f (oadd a b) = oadd (f a) (f b)) : GEAHom E F :=
  ⟨f, fun {_ _ _} h ↦ let ⟨hab, hs⟩ := oadd?_eq_some_iff.mp h
    hs ▸ oadd?_eq_some_iff.mpr ⟨hOrtho hab, (hOadd hab).symm⟩⟩

@[simp, grind =] theorem ofOrthoOadd_apply (f : E → F) (hOrtho) (hOadd) (x : E) :
    ofOrthoOadd f hOrtho hOadd x = f x := by rfl

/-- Every `GEAHom` preserves `0` (proved from `0 ⊕ 0 = 0` and left cancellation). -/
@[simp, grind =] theorem map_zero (f : GEAHom E F) : f 0 = 0 :=
  oadd?_cancel (f.map_oadd?_eq_some (zero_oadd? (0 : E))) (oadd?_zero (f 0))

theorem map_ortho (f : GEAHom E F) {a b : E} (h : Ortho a b) : Ortho (f a) (f b) :=
  (oadd?_eq_some_iff.mp (f.map_oadd?_eq_some (oadd?_eq_some h))).1

theorem map_oadd (f : GEAHom E F) {a b : E} (h : Ortho a b) : f (oadd a b) = oadd (f a) (f b) :=
  (oadd?_eq_some_iff.mp (f.map_oadd?_eq_some (oadd?_eq_some h))).2.symm

theorem map_oadd? (f : GEAHom E F) {a b : E} (h : Ortho a b) :
    oadd? (f a) (f b) = (oadd? a b).map f := by
  rw [oadd?_eq_some h, Option.map_some, f.map_oadd?_eq_some (oadd?_eq_some h)]

theorem monotone (f : GEAHom E F) : Monotone f := fun _ _ hab ↦
  let ⟨c, hc⟩ := le_def.mp hab; le_def.mpr ⟨f c, f.map_oadd?_eq_some hc⟩

theorem map_osub (f : GEAHom E F) {a b : E} (h : b ≤ a) : f (osub a b) = osub (f a) (f b) :=
  oadd?_cancel (f.map_oadd?_eq_some (osub_spec h)) (osub_spec (f.monotone h))

theorem map_listOrthoSum (f : GEAHom E F) {xs : List E} {s : E} (h : ListOrthoSum xs s) :
    ListOrthoSum (xs.map f) (f s) := by
  induction h with
  | nil => rw [List.map_nil, f.map_zero]; exact ListOrthoSum.nil
  | cons hxt _ ih =>
    rw [List.map_cons, f.map_oadd hxt]; exact ListOrthoSum.cons (f.map_ortho hxt) ih

/-- Identity morphism on a generalized effect algebra `E`. -/
def id : GEAHom E E := ⟨fun x ↦ x, fun {_ _ _} h ↦ h⟩

@[simp, grind =] theorem id_apply (x : E) : (GEAHom.id : GEAHom E E) x = x := by rfl

/-- Composition of generalized effect algebra morphisms. -/
def comp (g : GEAHom F G) (f : GEAHom E F) : GEAHom E G :=
  ⟨fun x ↦ g (f x), fun {_ _ _} h ↦ g.map_oadd?_eq_some (f.map_oadd?_eq_some h)⟩

@[simp, grind =] theorem comp_apply (g : GEAHom F G) (f : GEAHom E F) (x : E) :
    g.comp f x = g (f x) := by rfl

@[simp] theorem comp_id (f : GEAHom E F) : f.comp GEAHom.id = f := by ext; rfl

@[simp] theorem id_comp (f : GEAHom E F) : (GEAHom.id : GEAHom F F).comp f = f := by ext; rfl

theorem comp_assoc {H : Type*} [GeneralizedEffectAlgebra H]
    (h : GEAHom G H) (g : GEAHom F G) (f : GEAHom E F) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end Basic

section Pointwise
variable {E : Type u} {F : Type v} [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]

private lemma oadd_interchange {u₁ u₂ v₁ v₂ : F}
    (hu : Ortho u₁ u₂) (hv : Ortho v₁ v₂) (huv : Ortho (oadd u₁ u₂) (oadd v₁ v₂)) :
    Ortho (oadd u₁ v₁) (oadd u₂ v₂) ∧
      oadd (oadd u₁ u₂) (oadd v₁ v₂) = oadd (oadd u₁ v₁) (oadd u₂ v₂) := by
  have h2_v : Ortho u₂ (oadd v₁ v₂) := ortho_right_of_ortho_oadd_left hu huv
  have h1_rest : Ortho u₁ (oadd u₂ (oadd v₁ v₂)) := (ortho_assoc_iff hu h2_v).mp huv
  have eq1 : oadd (oadd u₁ u₂) (oadd v₁ v₂) = oadd u₁ (oadd u₂ (oadd v₁ v₂)) := oadd_assoc hu h2_v
  have h2_v' : Ortho u₂ (oadd v₂ v₁) := oadd_comm v₁ v₂ ▸ h2_v
  have hu2v2 : Ortho u₂ v₂ := ortho_left_of_ortho_oadd_right hv.symm h2_v'
  have hv1_u2v2 : Ortho v₁ (oadd u₂ v₂) := ((ortho_assoc_iff hu2v2 hv.symm).mpr h2_v').symm
  have eq2 : oadd u₂ (oadd v₁ v₂) = oadd v₁ (oadd u₂ v₂) := by
    rw [oadd_comm v₁ v₂, ← oadd_assoc hu2v2 hv.symm, oadd_comm (oadd u₂ v₂) v₁]
  rw [eq2] at h1_rest eq1
  have hu1v1 : Ortho u₁ v₁ := ortho_left_of_ortho_oadd_right hv1_u2v2 h1_rest
  exact ⟨(ortho_assoc_iff hu1v1 hv1_u2v2).mpr h1_rest, eq1.trans (oadd_assoc hu1v1 hv1_u2v2).symm⟩

/-- Pointwise sum of two pointwise-orthogonal morphisms `f, g : GEAHom E F`. -/
@[expose]
protected def pointwiseOadd (f g : GEAHom E F) (hfg : ∀ x : E, Ortho (f x) (g x)) : GEAHom E F :=
  ofOrthoOadd (fun x ↦ oadd (f x) (g x))
    (by
      intro a b hab
      exact (oadd_interchange (f.map_ortho hab) (g.map_ortho hab)
        (f.map_oadd hab ▸ g.map_oadd hab ▸ hfg (oadd a b))).1)
    (by
      intro a b hab
      have hsum : Ortho (oadd (f a) (f b)) (oadd (g a) (g b)) := by
        rw [← f.map_oadd hab, ← g.map_oadd hab]; exact hfg (oadd a b)
      rw [f.map_oadd hab, g.map_oadd hab]
      exact (oadd_interchange (f.map_ortho hab) (g.map_ortho hab) hsum).2)

/-- Partial addition on `GEAHom E F`, defined pointwise when `∀ x, Ortho (f x) (g x)`. -/
protected noncomputable def oaddAux (f g : GEAHom E F) : Option (GEAHom E F) :=
  @dite _ (∀ x : E, Ortho (f x) (g x)) (Classical.propDecidable _)
    (fun h ↦ some (GEAHom.pointwiseOadd f g h)) (fun _ ↦ none)

private lemma oaddAux_eq_some_iff {f g k : GEAHom E F} :
    GEAHom.oaddAux f g = some k ↔
      (∀ x : E, Ortho (f x) (g x)) ∧ ∀ x : E, k x = oadd (f x) (g x) := by
  classical
  unfold GEAHom.oaddAux; split_ifs with h
  · exact ⟨(fun hk ↦ ⟨h, fun x ↦ by rw [← Option.some.inj hk]; rfl⟩),
      (fun ⟨_, hk⟩ ↦ congrArg some (ext fun x ↦ (hk x).symm))⟩
  · exact ⟨(fun hk ↦ by cases hk), (fun ⟨h', _⟩ ↦ (h h').elim)⟩

private lemma oaddAux_comm (f g : GEAHom E F) : GEAHom.oaddAux f g = GEAHom.oaddAux g f :=
  Option.ext fun _ ↦ by simp only [oaddAux_eq_some_iff, ortho_comm (f _), oadd_comm (f _)]

private lemma oaddAux_assoc_imp {f g k m : GEAHom E F}
    (h : (GEAHom.oaddAux f g).bind (fun fg ↦ GEAHom.oaddAux fg k) = some m) :
    (GEAHom.oaddAux g k).bind (fun gk ↦ GEAHom.oaddAux f gk) = some m := by
  simp only [Option.bind_eq_some_iff, oaddAux_eq_some_iff] at h ⊢
  rcases h with ⟨fg, ⟨hfg, hfg_val⟩, hfgk, hm_val⟩
  have hgk : ∀ x : E, Ortho (g x) (k x) := fun x ↦
    ortho_right_of_ortho_oadd_left (hfg x) (hfg_val x ▸ hfgk x)
  refine ⟨GEAHom.pointwiseOadd g k hgk, ⟨hgk, fun _ ↦ rfl⟩,
    fun x ↦ (ortho_assoc_iff (hfg x) (hgk x)).mp (hfg_val x ▸ hfgk x), fun x ↦ ?_⟩
  rw [hm_val x, hfg_val x, oadd_assoc (hfg x) (hgk x)]; rfl

/-- Pointwise `GeneralizedEffectAlgebra` instance on `GEAHom E F`. -/
noncomputable instance instGeneralizedEffectAlgebra :
    GeneralizedEffectAlgebra (GEAHom E F) where
  zero := ⟨fun _ ↦ 0, fun _ _ _ _ ↦ by rw [zero_oadd?]⟩
  oadd? := GEAHom.oaddAux
  oadd?_comm f g := by exact oaddAux_comm f g
  oadd?_assoc f g k := by
    exact Option.ext fun m ↦ ⟨oaddAux_assoc_imp, fun h ↦ by
      have rev (a b c : GEAHom E F) :
          (GEAHom.oaddAux b c).bind (fun bc ↦ GEAHom.oaddAux a bc) =
            (GEAHom.oaddAux c b).bind (fun cb ↦ GEAHom.oaddAux cb a) := by
        rw [oaddAux_comm b c]; congr 1; funext bc; exact oaddAux_comm a bc
      exact (rev k g f).symm.trans (oaddAux_assoc_imp ((rev f g k).symm.trans h))⟩
  zero_oadd? f := by
    exact oaddAux_eq_some_iff.mpr
      ⟨fun x ↦ ortho_zero_left (f x), fun x ↦ (oadd_zero_left (f x)).symm⟩
  oadd?_cancel {f g k s} hfg hfk := by
    rcases oaddAux_eq_some_iff.mp hfg with ⟨hofg, hsfg⟩
    rcases oaddAux_eq_some_iff.mp hfk with ⟨hofk, hsfk⟩
    exact ext fun x ↦ oadd_left_cancel (hofg x) (hofk x) ((hsfg x).symm.trans (hsfk x))
  eq_zero_of_oadd?_eq_zero {f g} hfg := by
    rcases oaddAux_eq_some_iff.mp hfg with ⟨hofg, hs0⟩
    exact ext fun x ↦ eq_zero_of_oadd_eq_zero (hofg x) (hs0 x).symm

@[simp, grind =] theorem zero_apply (x : E) : (0 : GEAHom E F) x = 0 := by rfl

theorem oadd?_eq_some_iff_forall {f g k : GEAHom E F} :
    oadd? f g = some k ↔ (∀ x : E, Ortho (f x) (g x)) ∧ ∀ x : E, k x = oadd (f x) (g x) :=
  oaddAux_eq_some_iff

/-- Orthogonality in `GEAHom E F` holds if and only if it holds pointwise. -/
@[simp, grind =] theorem ortho_iff {f g : GEAHom E F} : Ortho f g ↔ ∀ x : E, Ortho (f x) (g x) := by
  rw [ortho_def, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, hk⟩ ↦ (oadd?_eq_some_iff_forall.mp hk).1,
    fun h ↦ ⟨GEAHom.pointwiseOadd f g h, oadd?_eq_some_iff_forall.mpr ⟨h, fun _ ↦ rfl⟩⟩⟩

/-- Pointwise evaluation of `oadd f g` on orthogonal `GEAHom` morphisms. -/
@[simp, grind =] theorem oadd_apply {f g : GEAHom E F} (h : Ortho f g) (x : E) :
    oadd f g x = oadd (f x) (g x) := (oadd?_eq_some_iff_forall.mp (oadd?_eq_some h)).2 x

/-- Pointwise partial subtraction of two `GEAHom` morphisms `f ≤ g` defines a `GEAHom`. -/
noncomputable def pointwiseOsub (g f : GEAHom E F) (hfg : ∀ x : E, f x ≤ g x) : GEAHom E F :=
  ofOrthoOadd (fun x ↦ osub (g x) (f x))
    (fun {a b} hab ↦ ortho_osub_of_ortho (g.map_ortho hab) (hfg a) (hfg b))
    (fun {a b} hab ↦ by
      rw [g.map_oadd hab, f.map_oadd hab]; exact osub_oadd_osub (g.map_ortho hab) (hfg a) (hfg b))

@[simp, grind =] theorem pointwiseOsub_apply (g f : GEAHom E F) (hfg : ∀ x : E, f x ≤ g x)
    (x : E) : pointwiseOsub g f hfg x = osub (g x) (f x) := by rfl

/-- Algebraic order on `GEAHom E F` coincides with pointwise order: `f ≤ g ↔ ∀ x, f x ≤ g x`. -/
@[simp, grind =] theorem le_iff {f g : GEAHom E F} : f ≤ g ↔ ∀ x : E, f x ≤ g x := by
  refine ⟨fun h x ↦ ?_, fun hfg ↦ le_def.mpr ⟨pointwiseOsub g f hfg, oadd?_eq_some_iff_forall.mpr
    ⟨fun x ↦ (oadd?_eq_some_iff.mp (osub_spec (hfg x))).1,
     fun x ↦ (oadd_osub_of_le (hfg x)).symm⟩⟩⟩
  rcases le_def.mp h with ⟨d, hd⟩
  rcases oadd?_eq_some_iff_forall.mp hd with ⟨hfd, hsum⟩
  exact le_iff_exists_oadd.mpr ⟨d x, hfd x, (hsum x).symm⟩

/-- Pointwise evaluation of partial subtraction `osub g f` when `f ≤ g`. -/
@[simp, grind =] theorem osub_apply {f g : GEAHom E F} (h : f ≤ g) (x : E) :
    osub g f x = osub (g x) (f x) := by
  have hspec : oadd? f (pointwiseOsub g f (le_iff.mp h)) = some g :=
    oadd?_eq_some_iff_forall.mpr
      ⟨fun y ↦ (oadd?_eq_some_iff.mp (osub_spec (le_iff.mp h y))).1,
       fun y ↦ (oadd_osub_of_le (le_iff.mp h y)).symm⟩
  rw [osub_eq_of_oadd hspec]; rfl
end Pointwise
end GEAHom

/-! ### Generalized Effect Algebra Isomorphisms -/

/-- Bundled isomorphism of generalized effect algebras preserving and reflecting `oadd?`. -/
structure GEAIso (E : Type u) (F : Type v)
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] extends E ≃ F where
  /-- Exact preservation and reflection of partial addition. -/
  map_oadd?' : ∀ a b : E,
    (GeneralizedEffectAlgebra.oadd? a b).map toEquiv =
      GeneralizedEffectAlgebra.oadd? (toEquiv a) (toEquiv b)

namespace GEAIso
open GeneralizedEffectAlgebra

/-- Identity isomorphism on a generalized effect algebra `A`. -/
def refl (A : Type u) [GeneralizedEffectAlgebra A] : GEAIso A A :=
  ⟨Equiv.refl A, fun a b ↦ by dsimp; cases oadd? a b <;> rfl⟩

variable {E : Type u} {F : Type v} {G : Type w}
  [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] [GeneralizedEffectAlgebra G]

instance instEquivLike : EquivLike (GEAIso E F) E F where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr; exact EquivLike.coe_injective' _ _ h₁ h₂

@[ext] theorem ext {e₁ e₂ : GEAIso E F} (h : ∀ x : E, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

theorem map_oadd? (e : GEAIso E F) (a b : E) : oadd? (e a) (e b) = (oadd? a b).map e :=
  (e.map_oadd?' a b).symm

/-- Underlying forward `GEAHom` of a `GEAIso`. -/
def toGEAHom (e : GEAIso E F) : GEAHom E F :=
  ⟨e, fun {a b _} h ↦ by rw [e.map_oadd? a b, h, Option.map_some]⟩

@[simp, grind =] theorem toGEAHom_apply (e : GEAIso E F) (x : E) : e.toGEAHom x = e x := by rfl

@[simp, grind =] theorem refl_apply (x : E) : GEAIso.refl E x = x := by rfl

/-- Inverse of a generalized effect algebra isomorphism. -/
def symm (e : GEAIso E F) : GEAIso F E where
  toEquiv := e.toEquiv.symm
  map_oadd?' x y := by
    have h := e.map_oadd?' (e.toEquiv.symm x) (e.toEquiv.symm y)
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
    rcases hxy : oadd? (e.toEquiv.symm x) (e.toEquiv.symm y) with _ | z
    · rw [hxy, Option.map_none] at h; rw [← h]; rfl
    · rw [hxy, Option.map_some] at h; rw [← h, Option.map_some, e.toEquiv.symm_apply_apply]

@[simp, grind =] theorem symm_apply_apply (e : GEAIso E F) (x : E) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : GEAIso E F) (y : F) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : GEAIso E F) : e.symm.symm = e := by ext; rfl

/-- Transitivity (composition) of generalized effect algebra isomorphisms. -/
def trans (e₁ : GEAIso E F) (e₂ : GEAIso F G) : GEAIso E G where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_oadd?' a b := by
    have h₁ := e₁.map_oadd?' a b
    have h₂ := e₂.map_oadd?' (e₁.toEquiv a) (e₁.toEquiv b)
    rcases hab : oadd? a b with _ | s
    · rw [hab, Option.map_none] at h₁; rw [← h₁, Option.map_none] at h₂; exact h₂
    · rw [hab, Option.map_some] at h₁; rw [← h₁, Option.map_some] at h₂; exact h₂

@[simp, grind =] theorem trans_apply (e₁ : GEAIso E F) (e₂ : GEAIso F G) (x : E) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct a `GEAIso` from mutually inverse `GEAHom` morphisms. -/
def ofGEAHom (f : GEAHom E F) (g : GEAHom F E)
    (hfg : ∀ x : E, g (f x) = x) (hgf : ∀ y : F, f (g y) = y) : GEAIso E F where
  toEquiv := ⟨f, g, hfg, hgf⟩
  map_oadd?' a b := by
    rcases hab : oadd? a b with _ | s
    · symm; by_contra hne
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      have ht' : oadd? (f a) (f b) = some t := ht
      have hgt := g.map_oadd?_eq_some ht'
      rw [hfg a, hfg b, hab] at hgt; cases hgt
    · exact (f.map_oadd?_eq_some hab).symm

@[simp, grind =] theorem ofGEAHom_apply (f : GEAHom E F) (g : GEAHom F E) (hfg) (hgf) (x : E) :
    ofGEAHom f g hfg hgf x = f x := by rfl

@[simp, grind =] theorem map_zero (e : GEAIso E F) : e 0 = 0 := e.toGEAHom.map_zero

@[simp, grind =] theorem ortho_iff (e : GEAIso E F) {a b : E} : Ortho (e a) (e b) ↔ Ortho a b :=
  ⟨fun h ↦ by simpa using e.symm.toGEAHom.map_ortho h, fun h ↦ e.toGEAHom.map_ortho h⟩

@[simp, grind =] theorem map_oadd (e : GEAIso E F) {a b : E} (h : Ortho a b) :
    e (oadd a b) = oadd (e a) (e b) := e.toGEAHom.map_oadd h

theorem monotone (e : GEAIso E F) : Monotone e := e.toGEAHom.monotone

@[simp, grind =] theorem le_iff (e : GEAIso E F) {a b : E} : e a ≤ e b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa using e.symm.monotone h, fun h ↦ e.monotone h⟩

@[simp, grind =] theorem map_osub (e : GEAIso E F) {a b : E} (h : b ≤ a) :
    e (osub a b) = osub (e a) (e b) := e.toGEAHom.map_osub h

/-- Induced order isomorphism `E ≃o F` of a `GEAIso`. -/
def toOrderIso (e : GEAIso E F) : E ≃o F := ⟨e.toEquiv, e.le_iff⟩

@[simp, grind =] theorem toOrderIso_apply (e : GEAIso E F) (x : E) : e.toOrderIso x = e x := by rfl

private lemma hasRieszDecomposition_of_iso (e : GEAIso E F)
    (hE : HasRieszDecomposition E) : HasRieszDecomposition F where
  exists_decomposition {a b₁ b₂} hOrtho hLe := by
    have hO' : Ortho (e.symm b₁) (e.symm b₂) := e.symm.ortho_iff.mpr hOrtho
    have hLe' : e.symm a ≤ oadd (e.symm b₁) (e.symm b₂) := by
      rw [← e.symm.map_oadd hOrtho]; exact e.symm.monotone hLe
    obtain ⟨u₁, u₂, hu1, hu2, huO, huEq⟩ := hE.exists_decomposition hO' hLe'
    refine ⟨e u₁, e u₂, by simpa using e.monotone hu1, by simpa using e.monotone hu2,
      e.ortho_iff.mpr huO, ?_⟩
    rw [← e.map_oadd huO, ← huEq, e.apply_symm_apply]

/-- `Order.HasRieszDecomposition` is invariant under generalized effect algebra isomorphism. -/
theorem hasRieszDecomposition_iff (e : GEAIso E F) :
    HasRieszDecomposition E ↔ HasRieszDecomposition F :=
  ⟨hasRieszDecomposition_of_iso e, hasRieszDecomposition_of_iso e.symm⟩
end GEAIso

/-! ### Effect Algebra Morphisms and Isomorphisms -/

/-- A morphism of effect algebras `f : E → F` is a `GEAHom` preserving the top unit `1`. -/
structure EffectAlgebraHom (E : Type u) (F : Type v)
    [EffectAlgebra E] [EffectAlgebra F] extends GEAHom E F where
  /-- Preservation of the top unit `1`. -/
  map_one' : toFun 1 = 1

namespace EffectAlgebraHom
open GeneralizedEffectAlgebra EffectAlgebra

section Basic
variable {E : Type u} {F : Type v} {G : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]

instance instFunLike : FunLike (EffectAlgebraHom E F) E F where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₀ _ => cases g with | mk g₀ _ => congr; exact GEAHom.ext (congrFun h)

/-- Every `EffectAlgebraHom` is a `OneHomClass` morphism. -/
instance instOneHomClass : OneHomClass (EffectAlgebraHom E F) E F where
  map_one f := f.map_one'

/-- Every `EffectAlgebraHom` preserves `0` (`ZeroHomClass`). -/
instance instZeroHomClass : ZeroHomClass (EffectAlgebraHom E F) E F where
  map_zero f := f.toGEAHom.map_zero

/-- Every `EffectAlgebraHom` is monotone (`OrderHomClass`). -/
instance instOrderHomClass : OrderHomClass (EffectAlgebraHom E F) E F where
  map_rel f _ _ hab := f.toGEAHom.monotone hab

@[ext] theorem ext {f g : EffectAlgebraHom E F} (h : ∀ x : E, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem toGEAHom_apply (f : EffectAlgebraHom E F) (x : E) :
    f.toGEAHom x = f x := by rfl

@[simp, grind =] theorem coe_mk (f : GEAHom E F) (h1) : ⇑(EffectAlgebraHom.mk f h1) = ⇑f := by rfl

@[simp, grind =] theorem map_one (f : EffectAlgebraHom E F) : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_zero (f : EffectAlgebraHom E F) : f 0 = 0 := f.toGEAHom.map_zero

/-- Every `EffectAlgebraHom` preserves orthocomplements `EffectAlgebra.compl`. -/
@[simp, grind =] theorem map_compl (f : EffectAlgebraHom E F) (a : E) :
    f (EffectAlgebra.compl a) = EffectAlgebra.compl (f a) := by
  have h := f.toGEAHom.map_oadd?_eq_some (oadd?_compl_self a)
  rw [toGEAHom_apply, toGEAHom_apply, toGEAHom_apply, f.map_one] at h
  exact (oadd?_eq_one_iff (f a) (f (EffectAlgebra.compl a))).mp h

theorem map_oadd?_eq_some (f : EffectAlgebraHom E F) {a b s : E} (h : oadd? a b = some s) :
    oadd? (f a) (f b) = some (f s) := f.toGEAHom.map_oadd?_eq_some h

theorem map_ortho (f : EffectAlgebraHom E F) {a b : E} (h : Ortho a b) : Ortho (f a) (f b) :=
  f.toGEAHom.map_ortho h

theorem map_oadd (f : EffectAlgebraHom E F) {a b : E} (h : Ortho a b) :
    f (oadd a b) = oadd (f a) (f b) := f.toGEAHom.map_oadd h

theorem map_oadd? (f : EffectAlgebraHom E F) {a b : E} (h : Ortho a b) :
    oadd? (f a) (f b) = (oadd? a b).map f := f.toGEAHom.map_oadd? h

theorem monotone (f : EffectAlgebraHom E F) : Monotone f := f.toGEAHom.monotone

theorem map_osub (f : EffectAlgebraHom E F) {a b : E} (h : b ≤ a) :
    f (osub a b) = osub (f a) (f b) := f.toGEAHom.map_osub h

theorem map_listOrthoSum (f : EffectAlgebraHom E F) {xs : List E} {s : E}
    (h : ListOrthoSum xs s) : ListOrthoSum (xs.map f) (f s) := f.toGEAHom.map_listOrthoSum h

/-- Identity morphism on an effect algebra `E`. -/
def id : EffectAlgebraHom E E := ⟨GEAHom.id, rfl⟩

/-- `EffectAlgebraHom E E` is inhabited by `EffectAlgebraHom.id`. -/
instance instInhabited : Inhabited (EffectAlgebraHom E E) := ⟨EffectAlgebraHom.id⟩

@[simp, grind =] theorem id_apply (x : E) : EffectAlgebraHom.id (E := E) x = x := by rfl

/-- Composition of effect algebra morphisms. -/
def comp (g : EffectAlgebraHom F G) (f : EffectAlgebraHom E F) : EffectAlgebraHom E G :=
  ⟨g.toGEAHom.comp f.toGEAHom, by change g (f 1) = 1; rw [f.map_one, g.map_one]⟩

@[simp, grind =] theorem comp_apply (g : EffectAlgebraHom F G) (f : EffectAlgebraHom E F) (x : E) :
    g.comp f x = g (f x) := by rfl

@[simp] theorem comp_id (f : EffectAlgebraHom E F) : f.comp EffectAlgebraHom.id = f := by ext; rfl

@[simp] theorem id_comp (f : EffectAlgebraHom E F) :
    (EffectAlgebraHom.id : EffectAlgebraHom F F).comp f = f := by ext; rfl

theorem comp_assoc {H : Type*} [EffectAlgebra H]
    (h : EffectAlgebraHom G H) (g : EffectAlgebraHom F G) (f : EffectAlgebraHom E F) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end Basic

section CanonicalHoms
open scoped EffectAlgebra.Instances

/-- Unique effect algebra morphism `ULift.{u} Bool → E`, sending `⟨false⟩ ↦ 0`, `⟨true⟩ ↦ 1`. -/
def uliftBoolHom (E : Type v) [EffectAlgebra E] : EffectAlgebraHom (ULift.{u} Bool) E where
  toFun b := if b.down then 1 else 0
  map_oadd?_some' {a b s} h := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases s with ⟨_ | _⟩ <;>
      simp [uliftBool_oadd?] at h ⊢
  map_one' := rfl

@[simp, grind =] theorem uliftBoolHom_false (E : Type v) [EffectAlgebra E] :
    uliftBoolHom.{u} E ⟨false⟩ = 0 := by rfl

@[simp, grind =] theorem uliftBoolHom_true (E : Type v) [EffectAlgebra E] :
    uliftBoolHom.{u} E ⟨true⟩ = 1 := by rfl

/-- Uniqueness of the effect algebra morphism `ULift.{u} Bool → E`. -/
theorem uliftBoolHom_unique {E : Type v} [EffectAlgebra E]
    (f : EffectAlgebraHom (ULift.{u} Bool) E) : f = uliftBoolHom.{u} E := by
  ext ⟨_ | _⟩; · exact f.map_zero
  · exact f.map_one

/-- Unique effect algebra morphism `E → PUnit.{u + 1}`. -/
def punitHom (E : Type v) [EffectAlgebra E] : EffectAlgebraHom E PUnit.{u + 1} :=
  ⟨⟨fun _ ↦ PUnit.unit, fun {_ _ _} _ ↦ rfl⟩, rfl⟩

/-- Uniqueness of the effect algebra morphism `E → PUnit.{u + 1}`. -/
theorem punitHom_unique {E : Type v} [EffectAlgebra E]
    (f : EffectAlgebraHom E PUnit.{u + 1}) : f = punitHom.{u} E := by ext

end CanonicalHoms
end EffectAlgebraHom

/-- Bundled isomorphism of effect algebras (automatically preserving `1` and `compl`). -/
structure EffectAlgebraIso (E : Type u) (F : Type v)
    [EffectAlgebra E] [EffectAlgebra F] extends GEAIso E F

namespace EffectAlgebraIso
open GeneralizedEffectAlgebra EffectAlgebra

/-- Identity isomorphism on an effect algebra `A`. -/
def refl (A : Type u) [EffectAlgebra A] : EffectAlgebraIso A A := ⟨GEAIso.refl A⟩

variable {E : Type u} {F : Type v} {G : Type w}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]

instance instEquivLike : EquivLike (EffectAlgebraIso E F) E F where
  coe e := e.toGEAIso
  inv e := e.toGEAIso.symm
  left_inv e := e.toGEAIso.symm_apply_apply
  right_inv e := e.toGEAIso.apply_symm_apply
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr; exact EquivLike.coe_injective' _ _ h₁ h₂

@[ext] theorem ext {e₁ e₂ : EffectAlgebraIso E F} (h : ∀ x : E, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toGEAIso_apply (e : EffectAlgebraIso E F) (x : E) :
    e.toGEAIso x = e x := by rfl

@[simp, grind =] theorem refl_apply (x : E) : EffectAlgebraIso.refl E x = x := by rfl

/-- Inverse of an effect algebra isomorphism. -/
def symm (e : EffectAlgebraIso E F) : EffectAlgebraIso F E := ⟨e.toGEAIso.symm⟩

@[simp, grind =] theorem symm_apply_apply (e : EffectAlgebraIso E F) (x : E) : e.symm (e x) = x :=
  e.toGEAIso.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : EffectAlgebraIso E F) (y : F) : e (e.symm y) = y :=
  e.toGEAIso.apply_symm_apply y

@[simp] theorem symm_symm (e : EffectAlgebraIso E F) : e.symm.symm = e := by ext; rfl

/-- Transitivity (composition) of effect algebra isomorphisms. -/
def trans (e₁ : EffectAlgebraIso E F) (e₂ : EffectAlgebraIso F G) : EffectAlgebraIso E G :=
  ⟨e₁.toGEAIso.trans e₂.toGEAIso⟩

@[simp, grind =] theorem trans_apply (e₁ : EffectAlgebraIso E F) (e₂ : EffectAlgebraIso F G)
    (x : E) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct an `EffectAlgebraIso` from mutually inverse `EffectAlgebraHom` morphisms. -/
def ofEffectAlgebraHom (f : EffectAlgebraHom E F) (g : EffectAlgebraHom F E)
    (hfg : ∀ x : E, g (f x) = x) (hgf : ∀ y : F, f (g y) = y) : EffectAlgebraIso E F :=
  ⟨GEAIso.ofGEAHom f.toGEAHom g.toGEAHom hfg hgf⟩

@[simp, grind =] theorem ofEffectAlgebraHom_apply (f : EffectAlgebraHom E F)
    (g : EffectAlgebraHom F E) (hfg) (hgf) (x : E) :
    ofEffectAlgebraHom f g hfg hgf x = f x := by rfl

@[simp, grind =] theorem map_zero (e : EffectAlgebraIso E F) : e 0 = 0 := e.toGEAIso.map_zero

/-- Every `EffectAlgebraIso` preserves `1` (as the unique order top element). -/
@[simp, grind =] theorem map_one (e : EffectAlgebraIso E F) : e 1 = 1 :=
  le_antisymm (le_one (e 1))
    (by simpa [e.apply_symm_apply] using e.toGEAIso.monotone (le_one (e.symm 1)))

/-- Underlying forward `EffectAlgebraHom` of an `EffectAlgebraIso`. -/
def toEffectAlgebraHom (e : EffectAlgebraIso E F) : EffectAlgebraHom E F :=
  ⟨e.toGEAIso.toGEAHom, e.map_one⟩

@[simp, grind =] theorem toEffectAlgebraHom_apply (e : EffectAlgebraIso E F) (x : E) :
    e.toEffectAlgebraHom x = e x := by rfl

@[simp, grind =] theorem map_compl (e : EffectAlgebraIso E F) (a : E) :
    e (EffectAlgebra.compl a) = EffectAlgebra.compl (e a) := e.toEffectAlgebraHom.map_compl a

@[simp, grind =] theorem ortho_iff (e : EffectAlgebraIso E F) {a b : E} :
    Ortho (e a) (e b) ↔ Ortho a b := e.toGEAIso.ortho_iff

@[simp, grind =] theorem map_oadd (e : EffectAlgebraIso E F) {a b : E} (h : Ortho a b) :
    e (oadd a b) = oadd (e a) (e b) := e.toGEAIso.map_oadd h

@[simp, grind =] theorem map_osub (e : EffectAlgebraIso E F) {a b : E} (h : b ≤ a) :
    e (osub a b) = osub (e a) (e b) := e.toGEAHom.map_osub h

@[simp, grind =] theorem le_iff (e : EffectAlgebraIso E F) {a b : E} : e a ≤ e b ↔ a ≤ b :=
  e.toGEAIso.le_iff

/-- Induced order isomorphism `E ≃o F` of an `EffectAlgebraIso`. -/
def toOrderIso (e : EffectAlgebraIso E F) : E ≃o F := e.toGEAIso.toOrderIso

@[simp, grind =] theorem toOrderIso_apply (e : EffectAlgebraIso E F) (x : E) :
    e.toOrderIso x = e x := by rfl

/-- `Order.HasRieszDecomposition` is invariant under effect algebra isomorphism. -/
theorem hasRieszDecomposition_iff (e : EffectAlgebraIso E F) :
    HasRieszDecomposition E ↔ HasRieszDecomposition F :=
  e.toGEAIso.hasRieszDecomposition_iff
end EffectAlgebraIso

namespace GEAIso
open GeneralizedEffectAlgebra

/-- An isomorphism `e : GEAIso E F` restricts to an `EffectAlgebraIso` between principal lower
intervals `Interval a` and `Interval (e a)`. -/
def intervalEffectAlgebraIso {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]
    (e : GEAIso E F) (a : E) : EffectAlgebraIso (Interval a) (Interval (e a)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, e.monotone x.le_top⟩
      invFun := fun y ↦ ⟨e.symm y.val, by simpa using e.symm.monotone y.le_top⟩
      left_inv := fun x ↦ Interval.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Interval.ext (e.apply_symm_apply y.val) }
  map_oadd?' x y := by
    rcases h : oadd? x y with _ | z
    · symm; by_contra hne
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
      have hx' : oadd? x.val y.val = some (e.symm w.val) := by
        simpa [e.symm_apply_apply] using
          e.symm.toGEAHom.map_oadd?_eq_some (Interval.oadd?_eq_some_iff.mp hw)
      have hsub : oadd? x y = some ⟨e.symm w.val, by simpa using e.symm.monotone w.le_top⟩ :=
        Interval.oadd?_eq_some_iff.mpr hx'
      rw [h] at hsub; cases hsub
    · exact (Interval.oadd?_eq_some_iff.mpr
        (e.toGEAHom.map_oadd?_eq_some (Interval.oadd?_eq_some_iff.mp h))).symm

/-- Alias for `Order.GEAIso.intervalEffectAlgebraIso`. -/
abbrev intervalIso {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F] (e : GEAIso E F) (a : E) :
    EffectAlgebraIso (Interval a) (Interval (e a)) := e.intervalEffectAlgebraIso a

@[simp, grind =] theorem intervalEffectAlgebraIso_coe {E : Type u} {F : Type v}
    [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]
    (e : GEAIso E F) (a : E) (x : Interval a) :
    ((e.intervalEffectAlgebraIso a x : Interval (e a)) : F) = e x := by rfl
end GEAIso

/-! ### Bundled Concrete Categories `GenEffectCat` and `EffectCat` -/

/-- Bundled category of generalized effect algebras and `GEAHom` morphisms. -/
structure GenEffectCat : Type (u + 1) where
  /-- Construct a bundled `GenEffectCat` object from a carrier and typeclass instance. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  [instGeneralizedEffectAlgebra : GeneralizedEffectAlgebra carrier]

attribute [instance] GenEffectCat.instGeneralizedEffectAlgebra

namespace GenEffectCat
open CategoryTheory

instance instCoeSort : CoeSort GenEffectCat.{u} (Type u) := ⟨GenEffectCat.carrier⟩
attribute [coe] GenEffectCat.carrier

/-- Bundled morphisms in `GenEffectCat`. -/
@[ext] structure Hom (E F : GenEffectCat.{u}) where
  /-- Internal constructor for bundled morphisms in `GenEffectCat`. -/
  _mkInternal ::
  /-- Underlying `GEAHom`. -/
  hom' : GEAHom E F

instance instCategory : Category.{u} GenEffectCat.{u} :=
  { Hom := Hom, id _ := ⟨GEAHom.id⟩, comp f g := ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory : ConcreteCategory GenEffectCat.{u} (fun E F ↦ GEAHom E F) :=
  { hom := Hom.hom', ofHom := Hom._mkInternal, hom_ofHom _ := by rfl, ofHom_hom _ := by rfl,
    id_apply _ := by rfl, comp_apply _ _ _ := by rfl }

/-- Extract the underlying `GEAHom` from a morphism in `GenEffectCat`. -/
abbrev Hom.hom {E F : GenEffectCat.{u}} (f : Hom E F) : GEAHom E F :=
  ConcreteCategory.hom (C := GenEffectCat.{u}) f

/-- View a `GEAHom` as a morphism in `GenEffectCat`. -/
abbrev ofHom {E F : Type u} [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]
    (f : GEAHom E F) : of E ⟶ of F := ConcreteCategory.ofHom (C := GenEffectCat.{u}) f

theorem coe_of (E : Type u) [GeneralizedEffectAlgebra E] : (of E : Type u) = E := by rfl

@[ext] theorem ext {E F : GenEffectCat.{u}} {f g : E ⟶ F} (h : ∀ x : E, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[ext] theorem hom_ext {E F : GenEffectCat.{u}} {f g : E ⟶ F} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] theorem hom_id {E : GenEffectCat.{u}} : (𝟙 E : E ⟶ E).hom = GEAHom.id := by rfl

theorem id_apply (E : GenEffectCat.{u}) (x : E) : (𝟙 E : E ⟶ E) x = x := by simp

@[simp] theorem hom_comp {E F G : GenEffectCat.{u}} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl

theorem comp_apply {E F G : GenEffectCat.{u}} (f : E ⟶ F) (g : F ⟶ G) (x : E) :
    (f ≫ g) x = g (f x) := by simp

theorem hom_ofHom {E F : Type u} [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]
    (f : GEAHom E F) : (ofHom f).hom = f := by rfl

theorem ofHom_hom {E F : GenEffectCat.{u}} (f : E ⟶ F) : ofHom f.hom = f := by rfl

@[simp] theorem ofHom_id {E : Type u} [GeneralizedEffectAlgebra E] :
    ofHom (GEAHom.id : GEAHom E E) = 𝟙 (of E) := by rfl

@[simp] theorem ofHom_comp {E F G : Type u} [GeneralizedEffectAlgebra E]
    [GeneralizedEffectAlgebra F] [GeneralizedEffectAlgebra G]
    (f : GEAHom E F) (g : GEAHom F G) : ofHom (g.comp f) = ofHom f ≫ ofHom g := by rfl

theorem ofHom_apply {E F : Type u} [GeneralizedEffectAlgebra E] [GeneralizedEffectAlgebra F]
    (f : GEAHom E F) (x : E) : (ofHom f) x = f x := by rfl

/-- Build an isomorphism in `GenEffectCat` from a `GEAIso`. -/
@[expose]
def isoMk {E F : GenEffectCat.{u}} (e : GEAIso E F) : E ≅ F :=
  { hom := ofHom e.toGEAHom, inv := ofHom e.symm.toGEAHom
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext y; exact e.apply_symm_apply y }

/-- Extract a `GEAIso` from a categorical isomorphism in `GenEffectCat`. -/
@[expose]
def isoToGEAIso {E F : GenEffectCat.{u}} (i : E ≅ F) : GEAIso E F :=
  GEAIso.ofGEAHom i.hom.hom i.inv.hom
    (by intro x; exact congrArg (fun m : E ⟶ E ↦ m x) i.hom_inv_id)
    (by intro y; exact congrArg (fun m : F ⟶ F ↦ m y) i.inv_hom_id)
end GenEffectCat

/-- Bundled category of effect algebras and `EffectAlgebraHom` morphisms. -/
structure EffectCat : Type (u + 1) where
  /-- Construct a bundled `EffectCat` object from a carrier and typeclass instance. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  [instEffectAlgebra : EffectAlgebra carrier]

attribute [instance] EffectCat.instEffectAlgebra

namespace EffectCat
open CategoryTheory

instance instCoeSort : CoeSort EffectCat.{u} (Type u) := ⟨EffectCat.carrier⟩
attribute [coe] EffectCat.carrier

/-- Bundled morphisms in `EffectCat`. -/
@[ext] structure Hom (E F : EffectCat.{u}) where
  /-- Internal constructor for bundled morphisms in `EffectCat`. -/
  _mkInternal ::
  /-- Underlying `EffectAlgebraHom`. -/
  hom' : EffectAlgebraHom E F

instance instCategory : Category.{u} EffectCat.{u} :=
  { Hom := Hom, id _ := ⟨EffectAlgebraHom.id⟩, comp f g := ⟨g.hom'.comp f.hom'⟩ }

instance instConcreteCategory :
    ConcreteCategory EffectCat.{u} (fun E F ↦ EffectAlgebraHom E F) :=
  { hom := Hom.hom', ofHom := Hom._mkInternal, hom_ofHom _ := by rfl, ofHom_hom _ := by rfl,
    id_apply _ := by rfl, comp_apply _ _ _ := by rfl }

/-- Extract the underlying `EffectAlgebraHom` from a morphism in `EffectCat`. -/
abbrev Hom.hom {E F : EffectCat.{u}} (f : Hom E F) : EffectAlgebraHom E F :=
  ConcreteCategory.hom (C := EffectCat.{u}) f

/-- View an `EffectAlgebraHom` as a morphism in `EffectCat`. -/
abbrev ofHom {E F : Type u} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) : of E ⟶ of F := ConcreteCategory.ofHom (C := EffectCat.{u}) f

theorem coe_of (E : Type u) [EffectAlgebra E] : (of E : Type u) = E := by rfl

@[ext] theorem ext {E F : EffectCat.{u}} {f g : E ⟶ F} (h : ∀ x : E, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[ext] theorem hom_ext {E F : EffectCat.{u}} {f g : E ⟶ F} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] theorem hom_id {E : EffectCat.{u}} : (𝟙 E : E ⟶ E).hom = EffectAlgebraHom.id := by rfl

theorem id_apply (E : EffectCat.{u}) (x : E) : (𝟙 E : E ⟶ E) x = x := by simp

@[simp] theorem hom_comp {E F G : EffectCat.{u}} (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl

theorem comp_apply {E F G : EffectCat.{u}} (f : E ⟶ F) (g : F ⟶ G) (x : E) :
    (f ≫ g) x = g (f x) := by simp

theorem hom_ofHom {E F : Type u} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) : (ofHom f).hom = f := by rfl

theorem ofHom_hom {E F : EffectCat.{u}} (f : E ⟶ F) : ofHom f.hom = f := by rfl

@[simp] theorem ofHom_id {E : Type u} [EffectAlgebra E] :
    ofHom (EffectAlgebraHom.id : EffectAlgebraHom E E) = 𝟙 (of E) := by rfl

@[simp] theorem ofHom_comp {E F G : Type u} [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]
    (f : EffectAlgebraHom E F) (g : EffectAlgebraHom F G) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := by rfl

theorem ofHom_apply {E F : Type u} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) (x : E) : (ofHom f) x = f x := by rfl

/-- Build an isomorphism in `EffectCat` from an `EffectAlgebraIso`. -/
def isoMk {E F : EffectCat.{u}} (e : EffectAlgebraIso E F) : E ≅ F :=
  { hom := ofHom e.toEffectAlgebraHom, inv := ofHom e.symm.toEffectAlgebraHom
    hom_inv_id := by ext x; exact e.symm_apply_apply x
    inv_hom_id := by ext y; exact e.apply_symm_apply y }

@[simp, grind =] theorem isoMk_hom_apply {E F : EffectCat.{u}} (e : EffectAlgebraIso E F) (x : E) :
    (isoMk e).hom x = e x := by rfl

@[simp, grind =] theorem isoMk_inv_apply {E F : EffectCat.{u}} (e : EffectAlgebraIso E F) (y : F) :
    (isoMk e).inv y = e.symm y := by rfl

/-- Extract an `EffectAlgebraIso` from a categorical isomorphism in `EffectCat`. -/
@[expose]
def isoToEffectAlgebraIso {E F : EffectCat.{u}} (i : E ≅ F) : EffectAlgebraIso E F :=
  EffectAlgebraIso.ofEffectAlgebraHom i.hom.hom i.inv.hom
    (by intro x; exact congrArg (fun m : E ⟶ E ↦ m x) i.hom_inv_id)
    (by intro y; exact congrArg (fun m : F ⟶ F ↦ m y) i.inv_hom_id)

/-- Forgetful functor from `EffectCat` to `GenEffectCat`. -/
@[expose]
def forgetToGenEffectCat : EffectCat.{u} ⥤ GenEffectCat.{u} :=
  { obj E := GenEffectCat.of E, map f := GenEffectCat.ofHom f.hom.toGEAHom }

/-! ### Initial Object `twoObj`, Strict Terminal Object `oneObj`, and Dichotomy -/

section CanonicalObjects
open scoped EffectAlgebra.Instances

/-- The canonical two-element initial object `ULift.{u} Bool` in `EffectCat.{u}`. -/
abbrev twoObj : EffectCat.{u} := EffectCat.of (ULift.{u} Bool)

/-- `EffectCat.twoObj` is initial in `EffectCat.{u}`. -/
@[expose]
noncomputable def twoInitial : Limits.IsInitial twoObj.{u} :=
  Limits.IsInitial.ofUniqueHom (fun E ↦ ofHom (EffectAlgebraHom.uliftBoolHom.{u} E))
    (fun _ m ↦ hom_ext (EffectAlgebraHom.uliftBoolHom_unique m.hom))

instance instHasInitial : Limits.HasInitial EffectCat.{u} :=
  Limits.IsInitial.hasInitial twoInitial

/-- Canonical isomorphism `EffectCat.of Bool ≅ EffectCat.twoObj.{0}`. -/
@[expose]
def boolIsoTwoObj : EffectCat.of Bool ≅ twoObj.{0} :=
  isoMk { toEquiv := Equiv.ulift.symm, map_oadd?' := fun a b ↦ by cases a <;> cases b <;> rfl }

/-- The canonical one-element terminal object `PUnit.{u + 1}` in `EffectCat.{u}`. -/
abbrev oneObj : EffectCat.{u} := EffectCat.of PUnit.{u + 1}

/-- `EffectCat.oneObj` is terminal in `EffectCat.{u}`. -/
@[expose]
noncomputable def oneTerminal : Limits.IsTerminal oneObj.{u} :=
  Limits.IsTerminal.ofUniqueHom (fun E ↦ ofHom (EffectAlgebraHom.punitHom.{u} E))
    (fun _ m ↦ hom_ext (EffectAlgebraHom.punitHom_unique m.hom))

instance instHasTerminal : Limits.HasTerminal EffectCat.{u} :=
  Limits.IsTerminal.hasTerminal oneTerminal

/-- Strictness of `oneObj`: any `G` receiving a morphism `oneObj ⟶ G` is a subsingleton. -/
theorem subsingleton_of_hom_from_oneObj {G : EffectCat.{u}} (f : oneObj.{u} ⟶ G) :
    Subsingleton G :=
  EffectAlgebra.subsingleton_iff_zero_eq_one.mpr <|
    f.hom.map_zero.symm.trans <|
      (congrArg f.hom (Subsingleton.elim (0 : oneObj.{u}) 1)).trans f.hom.map_one

/-- Every morphism `f : oneObj ⟶ G` out of `EffectCat.oneObj` is an isomorphism. -/
theorem isIso_of_dom_oneObj {G : EffectCat.{u}} (f : oneObj.{u} ⟶ G) : IsIso f := by
  have : Subsingleton G := subsingleton_of_hom_from_oneObj f
  exact ⟨⟨ofHom (EffectAlgebraHom.punitHom.{u} G), by ext, by ext; exact Subsingleton.elim _ _⟩⟩

/-- Canonical isomorphism `G ≅ oneObj` induced by any morphism `oneObj ⟶ G`. -/
@[expose]
def isoOneObjOfHom {G : EffectCat.{u}} (f : oneObj.{u} ⟶ G) : G ≅ oneObj.{u} :=
  have : Subsingleton G := subsingleton_of_hom_from_oneObj f
  { hom := ofHom (EffectAlgebraHom.punitHom.{u} G), inv := f
    hom_inv_id := by ext; exact Subsingleton.elim _ _, inv_hom_id := by ext }

/-- Sub-two-element dichotomy in `EffectCat`: if every element of `E` equals `0` or `1`, then `E`
is isomorphic either to `oneObj` or to `twoObj`. -/
theorem iso_oneObj_or_iso_twoObj_of_forall_eq_zero_or_one (E : EffectCat.{u})
    (h : ∀ x : E, x = 0 ∨ x = 1) :
    Nonempty (E ≅ oneObj.{u}) ∨ Nonempty (E ≅ twoObj.{u}) := by
  classical
  by_cases h01 : (0 : E) = 1
  · have : Subsingleton E := EffectAlgebra.subsingleton_iff_zero_eq_one.mpr h01
    exact Or.inl ⟨{
      hom := ofHom (EffectAlgebraHom.punitHom.{u} E)
      inv := ofHom
        ⟨⟨fun _ ↦ 0, fun {_ _ _} _ ↦ GeneralizedEffectAlgebra.zero_oadd? (0 : E)⟩, h01⟩
      hom_inv_id := by ext; exact Subsingleton.elim _ _
      inv_hom_id := by ext }⟩
  · have h10 : (1 : E) ≠ 0 := Ne.symm h01
    refine Or.inr ⟨(isoMk ({
      toEquiv := {
        toFun := EffectAlgebraHom.uliftBoolHom.{u} E
        invFun := fun (x : E) ↦ if x = 0 then (⟨false⟩ : ULift.{u} Bool) else ⟨true⟩
        left_inv := fun ⟨b⟩ ↦ by cases b <;> simp [h10]
        right_inv := fun x ↦ by rcases h x with rfl | rfl <;> simp [h10] }
      map_oadd?' := fun a b ↦ by
        rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
        · dsimp; simp
        · dsimp; simp
        · dsimp; simp
        · dsimp; simp only [GeneralizedEffectAlgebra.uliftBool_oadd?, Bool.and_self, ↓reduceIte,
            Option.map_none, EffectAlgebraHom.uliftBoolHom_true]
          exact (Option.not_isSome_iff_eq_none.mp
            (mt (EffectAlgebra.ortho_one_iff (1 : E)).mp h10)).symm } :
      EffectAlgebraIso twoObj.{u} E)).symm⟩

end CanonicalObjects
end EffectCat

/-! ### Small Categorical Coproducts of Effect Algebras -/

/-- Small categorical coproduct carrier `EffectCoprod ι E` of a family of effect algebras
`(E i)_{i : ι}`: collapses to a single point whenever some summand `E i` is subsingleton, and
pastes nontrivial summands along shared `0` and `1` with disjoint proper interior elements. -/
inductive EffectCoprod (ι : Type u) (E : ι → Type v) [∀ i, EffectAlgebra (E i)] :
    Type (max u v) where
  /-- Collapsed one-element coproduct when at least one summand `E i` is subsingleton. -/
  | collapsed (h : ∃ i : ι, Subsingleton (E i)) : EffectCoprod ι E
  /-- Shared bottom element `0` when all summands `E i` are nontrivial. -/
  | zero (h : ∀ i : ι, Nontrivial (E i)) : EffectCoprod ι E
  /-- Shared top element `1` when all summands `E i` are nontrivial. -/
  | one (h : ∀ i : ι, Nontrivial (E i)) : EffectCoprod ι E
  /-- Proper interior element `x : E i` (`x ≠ 0` and `x ≠ 1`) when all summands are nontrivial. -/
  | mid (h : ∀ i : ι, Nontrivial (E i)) (i : ι) (x : E i) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
      EffectCoprod ι E

namespace EffectCoprod
open GeneralizedEffectAlgebra EffectAlgebra

private lemma not_both {ι : Type u} {E : ι → Type v}
    (h₁ : ∃ i : ι, Subsingleton (E i)) (h₂ : ∀ i : ι, Nontrivial (E i)) : False :=
  let ⟨i, hi⟩ := h₁; not_nontrivial_iff_subsingleton.mpr hi (h₂ i)

section Structure
variable {ι : Type u} {E : ι → Type v} [∀ i, EffectAlgebra (E i)]

/-- Embedding of `E i` into the nontrivial branch of `EffectCoprod ι E`. -/
@[expose]
protected noncomputable def ofPaste (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) (x : E i) :
    EffectCoprod ι E :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ ↦ zero hn) fun hx0 ↦
    @dite _ (x = 1) (Classical.propDecidable _) (fun _ ↦ one hn) fun hx1 ↦ mid hn i x hx0 hx1

private noncomputable def unPaste (i : ι) : EffectCoprod ι E → E i
  | collapsed _ | zero _ => 0
  | one _ => 1
  | mid _ j v _ _ => @dite _ (j = i) (Classical.propDecidable _) (fun h ↦ h ▸ v) fun _ ↦ 0

private lemma ofPaste_zero (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) :
    EffectCoprod.ofPaste hn i (0 : E i) = zero hn := by
  classical unfold EffectCoprod.ofPaste; split_ifs <;> simp_all

private lemma ofPaste_one (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) :
    EffectCoprod.ofPaste hn i (1 : E i) = one hn := by
  have := hn i
  classical unfold EffectCoprod.ofPaste; split_ifs <;> simp_all [EffectAlgebra.one_ne_zero]

private lemma ofPaste_mid (hn : ∀ j : ι, Nontrivial (E j)) {i : ι} {x : E i}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : EffectCoprod.ofPaste hn i x = mid hn i x hx0 hx1 := by
  classical unfold EffectCoprod.ofPaste; split_ifs <;> simp_all

private lemma ofPaste_injective (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) :
    Function.Injective (EffectCoprod.ofPaste hn i) := by
  classical
  refine Function.LeftInverse.injective (g := unPaste i) fun x ↦ ?_
  unfold EffectCoprod.ofPaste unPaste; split_ifs with hx0 hx1
  · exact hx0.symm
  · exact hx1.symm
  · simp

/-- Partial addition on `EffectCoprod ι E`. -/
protected noncomputable def oaddAux :
    EffectCoprod ι E → EffectCoprod ι E → Option (EffectCoprod ι E)
  | collapsed h, collapsed _ => some (collapsed h)
  | collapsed h₁, zero h₂ | collapsed h₁, one h₂ | collapsed h₁, mid h₂ _ _ _ _ =>
    (not_both h₁ h₂).elim
  | zero h₂, collapsed h₁ | one h₂, collapsed h₁ | mid h₂ _ _ _ _, collapsed h₁ =>
    (not_both h₁ h₂).elim
  | zero _, b => some b
  | a, zero _ => some a
  | one _, _ | _, one _ => none
  | mid hn i x _ _, mid _ j y _ _ =>
    @dite _ (i = j) (Classical.propDecidable _)
      (fun h ↦ (oadd? x (h ▸ y)).map (EffectCoprod.ofPaste hn i)) (fun _ ↦ none)

private lemma oaddAux_zero_left (hn : ∀ j : ι, Nontrivial (E j)) (x : EffectCoprod ι E) :
    EffectCoprod.oaddAux (zero hn) x = some x := by
  cases x <;> first | rfl | exact (not_both ‹_› hn).elim

private lemma oaddAux_zero_right (hn : ∀ j : ι, Nontrivial (E j)) (x : EffectCoprod ι E) :
    EffectCoprod.oaddAux x (zero hn) = some x := by
  cases x <;> first | rfl | exact (not_both ‹_› hn).elim

private lemma oaddAux_mid_same (hn : ∀ j : ι, Nontrivial (E j)) {i : ι} {x y : E i}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    EffectCoprod.oaddAux (mid hn i x hx0 hx1) (mid hn i y hy0 hy1) =
      (oadd? x y).map (EffectCoprod.ofPaste hn i) := by
  classical dsimp [EffectCoprod.oaddAux]; split_ifs <;> simp_all

private lemma oaddAux_mid_ne (hn : ∀ k : ι, Nontrivial (E k)) {i j : ι} (hij : i ≠ j)
    {x : E i} {y : E j} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    EffectCoprod.oaddAux (mid hn i x hx0 hx1) (mid hn j y hy0 hy1) = none := by
  classical dsimp [EffectCoprod.oaddAux]; split_ifs <;> simp_all

private lemma oaddAux_comm (a b : EffectCoprod ι E) :
    EffectCoprod.oaddAux a b = EffectCoprod.oaddAux b a := by
  cases a <;> cases b <;> try exact (not_both ‹_› ‹_›).elim
  all_goals try rfl
  rename_i hn i x hx0 hx1 _ j y hy0 hy1
  by_cases hij : i = j
  · subst hij; rw [oaddAux_mid_same, oaddAux_mid_same, oadd?_comm x y]
  · rw [oaddAux_mid_ne hn hij, oaddAux_mid_ne hn (Ne.symm hij)]

private lemma oaddAux_ofPaste_mid (hn : ∀ k : ι, Nontrivial (E k)) {i : ι} (u : E i)
    {z : E i} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    EffectCoprod.oaddAux (EffectCoprod.ofPaste hn i u) (mid hn i z hz0 hz1) =
      (oadd? u z).map (EffectCoprod.ofPaste hn i) := by
  by_cases hu0 : u = 0
  · subst hu0; rw [ofPaste_zero, oaddAux_zero_left, zero_oadd?, Option.map_some,
      ofPaste_mid hn hz0 hz1]
  · by_cases hu1 : u = 1
    · subst hu1; rw [ofPaste_one, oadd?_comm (1 : E i) z,
        Option.not_isSome_iff_eq_none.mp (mt (ortho_one_iff z).mp hz0)]; rfl
    · rw [ofPaste_mid hn hu0 hu1, oaddAux_mid_same]

private lemma oaddAux_ofPaste_mid_ne (hn : ∀ l : ι, Nontrivial (E l)) {i k : ι} (hik : i ≠ k)
    (u : E i) (hu0 : u ≠ 0) {z : E k} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    EffectCoprod.oaddAux (EffectCoprod.ofPaste hn i u) (mid hn k z hz0 hz1) = none := by
  by_cases hu1 : u = 1
  · subst hu1; rw [ofPaste_one]; rfl
  · rw [ofPaste_mid hn hu0 hu1]; exact oaddAux_mid_ne hn hik hu0 hu1 hz0 hz1

private lemma oaddAux_ofPaste_one (hn : ∀ l : ι, Nontrivial (E l)) {i : ι}
    (u : E i) (hu0 : u ≠ 0) :
    EffectCoprod.oaddAux (EffectCoprod.ofPaste hn i u) (one hn) = none := by
  by_cases hu1 : u = 1
  · subst hu1; rw [ofPaste_one]; rfl
  · rw [ofPaste_mid hn hu0 hu1]; rfl

/-- Orthocomplement on `EffectCoprod ι E`. -/
protected def complAux : EffectCoprod ι E → EffectCoprod ι E
  | collapsed h => collapsed h
  | zero hn => one hn
  | one hn => zero hn
  | mid hn i x hx0 hx1 =>
    mid hn i (EffectAlgebra.compl x)
      (fun h ↦ hx1 (compl_eq_zero_iff.mp h)) (fun h ↦ hx0 (compl_eq_one_iff.mp h))

noncomputable instance instZero : Zero (EffectCoprod ι E) where
  zero := @dite _ (∃ i : ι, Subsingleton (E i)) (Classical.propDecidable _) (fun h ↦ collapsed h)
    (fun h ↦ zero fun i ↦ not_subsingleton_iff_nontrivial.mp fun hi ↦ h ⟨i, hi⟩)

noncomputable instance instOne : One (EffectCoprod ι E) where
  one := @dite _ (∃ i : ι, Subsingleton (E i)) (Classical.propDecidable _) (fun h ↦ collapsed h)
    (fun h ↦ one fun i ↦ not_subsingleton_iff_nontrivial.mp fun hi ↦ h ⟨i, hi⟩)

private lemma zero_eq_collapsed (h : ∃ i : ι, Subsingleton (E i)) :
    (0 : EffectCoprod ι E) = collapsed h := by
  classical
  change @dite _ (∃ i : ι, Subsingleton (E i)) _ _ _ = _; split_ifs; rfl

private lemma one_eq_collapsed (h : ∃ i : ι, Subsingleton (E i)) :
    (1 : EffectCoprod ι E) = collapsed h := by
  classical
  change @dite _ (∃ i : ι, Subsingleton (E i)) _ _ _ = _; split_ifs; rfl

private lemma zero_eq_zero_paste (hn : ∀ i : ι, Nontrivial (E i)) :
    (0 : EffectCoprod ι E) = zero hn := by
  classical
  change @dite _ (∃ i : ι, Subsingleton (E i)) _ _ _ = _
  split_ifs with h'; · exact (not_both h' hn).elim
  · rfl

private lemma one_eq_one_paste (hn : ∀ i : ι, Nontrivial (E i)) :
    (1 : EffectCoprod ι E) = one hn := by
  classical
  change @dite _ (∃ i : ι, Subsingleton (E i)) _ _ _ = _
  split_ifs with h'; · exact (not_both h' hn).elim
  · rfl

private lemma rhs_eq_lhs_rev (a b c : EffectCoprod ι E) :
    (EffectCoprod.oaddAux b c).bind (fun bc ↦ EffectCoprod.oaddAux a bc) =
      (EffectCoprod.oaddAux c b).bind (fun cb ↦ EffectCoprod.oaddAux cb a) := by
  rw [oaddAux_comm b c]; congr 1; funext bc; exact oaddAux_comm a bc

private lemma oaddAux_assoc_imp {a b c d : EffectCoprod ι E}
    (h : (EffectCoprod.oaddAux a b).bind (fun ab ↦ EffectCoprod.oaddAux ab c) = some d) :
    (EffectCoprod.oaddAux b c).bind (fun bc ↦ EffectCoprod.oaddAux a bc) = some d := by
  obtain ⟨ab, hab, habc⟩ := Option.bind_eq_some_iff.mp h
  cases a with
  | collapsed h₁ =>
    cases b <;> try exact (not_both h₁ ‹_›).elim
    cases c <;> try exact (not_both h₁ ‹_›).elim
    obtain rfl := Option.some.inj hab; exact habc
  | zero hn =>
    obtain rfl := Option.some.inj ((oaddAux_zero_left hn b).symm.trans hab)
    rw [habc, Option.bind_some, oaddAux_zero_left]
  | one hn =>
    cases b with
    | collapsed h₁ => exact (not_both h₁ hn).elim
    | zero _ => obtain rfl := Option.some.inj hab; rw [oaddAux_zero_left, Option.bind_some, habc]
    | one _ | mid _ _ _ _ _ => cases hab
  | mid hn i x hx0 hx1 =>
    cases b with
    | collapsed h₁ => exact (not_both h₁ hn).elim
    | zero _ =>
      obtain rfl := Option.some.inj ((oaddAux_zero_right hn _).symm.trans hab)
      rw [oaddAux_zero_left, Option.bind_some]; exact habc
    | one _ => cases hab
    | mid _ j y hy0 hy1 =>
      by_cases hij : i = j
      · subst hij; rw [oaddAux_mid_same] at hab
        obtain ⟨u, hxy, rfl⟩ := Option.map_eq_some_iff.mp hab
        have hu0 : u ≠ 0 := fun h0 ↦ hx0 (eq_zero_of_oadd?_eq_zero (h0 ▸ hxy))
        cases c with
        | collapsed h₁ => exact (not_both h₁ hn).elim
        | zero _ =>
          rw [oaddAux_zero_right] at habc ⊢
          rw [Option.bind_some, oaddAux_mid_same, hxy, Option.map_some]; exact habc
        | one _ => rw [oaddAux_ofPaste_one hn u hu0] at habc; cases habc
        | mid _ k z hz0 hz1 =>
          by_cases hik : i = k
          · subst hik; rw [oaddAux_ofPaste_mid hn u hz0 hz1] at habc
            obtain ⟨w, huz, rfl⟩ := Option.map_eq_some_iff.mp habc
            have hxyz : (oadd? y z).bind (fun bc ↦ oadd? x bc) = some w := by
              rw [← oadd?_assoc x y z, hxy, Option.bind_some, huz]
            obtain ⟨v, hyz, hxv⟩ := Option.bind_eq_some_iff.mp hxyz
            rw [oaddAux_mid_same, hyz, Option.map_some, Option.bind_some, oaddAux_comm,
              oaddAux_ofPaste_mid hn v hx0 hx1, oadd?_comm v x, hxv, Option.map_some]
          · rw [oaddAux_ofPaste_mid_ne hn hik u hu0 hz0 hz1] at habc; cases habc
      · rw [oaddAux_mid_ne hn hij] at hab; cases hab

private lemma oaddAux_assoc (a b c : EffectCoprod ι E) :
    (EffectCoprod.oaddAux a b).bind (fun ab ↦ EffectCoprod.oaddAux ab c) =
      (EffectCoprod.oaddAux b c).bind (fun bc ↦ EffectCoprod.oaddAux a bc) :=
  Option.ext fun _ ↦ ⟨oaddAux_assoc_imp, fun h ↦
    (rhs_eq_lhs_rev c b a).symm.trans (oaddAux_assoc_imp ((rhs_eq_lhs_rev a b c).symm.trans h))⟩

private lemma oaddAux_eq_one_iff (a b : EffectCoprod ι E) :
    EffectCoprod.oaddAux a b = some 1 ↔ b = EffectCoprod.complAux a := by
  cases a with
  | collapsed h₁ =>
    cases b with
    | collapsed _ => rw [one_eq_collapsed h₁]; exact ⟨(fun _ ↦ rfl), (fun _ ↦ rfl)⟩
    | _ => exact (not_both h₁ ‹_›).elim
  | zero hn =>
    rw [one_eq_one_paste hn]
    cases b <;> first
      | exact (not_both ‹_› hn).elim
      | exact ⟨(fun _ ↦ rfl), (fun _ ↦ rfl)⟩
      | exact ⟨(fun h ↦ by cases Option.some.inj h), (fun h ↦ by cases h)⟩
  | one hn =>
    rw [one_eq_one_paste hn]
    cases b <;> first
      | exact (not_both ‹_› hn).elim
      | exact ⟨(fun _ ↦ rfl), (fun _ ↦ rfl)⟩
      | exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
  | mid hn i x hx0 hx1 =>
    rw [one_eq_one_paste hn]; cases b with
    | collapsed h₁ => exact (not_both h₁ hn).elim
    | zero _ => exact ⟨(fun h ↦ by cases Option.some.inj h), (fun h ↦ by cases h)⟩
    | one _ => exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    | mid _ j y hy0 hy1 =>
      by_cases hij : i = j
      · subst hij; rw [oaddAux_mid_same]
        have h1 : (oadd? x y).map (EffectCoprod.ofPaste hn i) = some (one hn) ↔
            oadd? x y = some 1 := by
          rw [← ofPaste_one hn i]
          rcases oadd? x y with _ | w <;> simp [(ofPaste_injective hn i).eq_iff]
        rw [h1, oadd?_eq_one_iff]; refine ⟨(fun h ↦ by subst h; rfl), fun heq ↦ ?_⟩
        classical
        simpa [unPaste, EffectCoprod.complAux] using congrArg (unPaste i) heq
      · rw [oaddAux_mid_ne hn hij]
        exact ⟨(fun h ↦ by cases h), (fun heq ↦ by cases heq; exact (hij rfl).elim)⟩

private lemma oaddAux_ortho_one_iff (a : EffectCoprod ι E) :
    (EffectCoprod.oaddAux a 1).isSome ↔ a = 0 := by
  cases a with
  | collapsed h₁ =>
    rw [one_eq_collapsed h₁, zero_eq_collapsed h₁]; exact ⟨(fun _ ↦ rfl), (fun _ ↦ rfl)⟩
  | zero hn =>
    rw [one_eq_one_paste hn, zero_eq_zero_paste hn]; exact ⟨(fun _ ↦ rfl), (fun _ ↦ rfl)⟩
  | one hn | mid hn _ _ _ _ =>
    rw [one_eq_one_paste hn, zero_eq_zero_paste hn]
    exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩

private lemma complAux_complAux (a : EffectCoprod ι E) :
    EffectCoprod.complAux (EffectCoprod.complAux a) = a := by
  cases a <;> simp [EffectCoprod.complAux]

private lemma oaddAux_rotate {a b s : EffectCoprod ι E}
    (hab : EffectCoprod.oaddAux a b = some s) :
    EffectCoprod.oaddAux b (EffectCoprod.complAux s) = some (EffectCoprod.complAux a) := by
  have hassoc := oaddAux_assoc a b (EffectCoprod.complAux s)
  rw [hab, Option.bind_some, (oaddAux_eq_one_iff s _).mpr rfl] at hassoc
  rcases h : EffectCoprod.oaddAux b (EffectCoprod.complAux s) with _ | w
  · rw [h, Option.bind_none] at hassoc; cases hassoc
  · rw [h, Option.bind_some] at hassoc
    obtain rfl : w = EffectCoprod.complAux a := (oaddAux_eq_one_iff a w).mp hassoc.symm; rfl

private lemma zero_oaddAux (a : EffectCoprod ι E) : EffectCoprod.oaddAux 0 a = some a := by
  cases a with
  | collapsed h₁ => rw [zero_eq_collapsed h₁]; rfl
  | zero hn | one hn | mid hn _ _ _ _ => rw [zero_eq_zero_paste hn, oaddAux_zero_left]

/-- Canonical `EffectAlgebra` instance on `EffectCoprod ι E`. -/
noncomputable instance instEffectAlgebra : EffectAlgebra (EffectCoprod ι E) where
  toZero := instZero
  toOne := instOne
  oadd? := EffectCoprod.oaddAux
  compl := EffectCoprod.complAux
  oadd?_comm a b := by exact oaddAux_comm a b
  oadd?_assoc a b c := by exact oaddAux_assoc a b c
  zero_oadd? a := by exact zero_oaddAux a
  oadd?_cancel {a b c s} hab hac := by
    have hb := oaddAux_rotate (oaddAux_rotate hab)
    have hc := oaddAux_rotate (oaddAux_rotate hac)
    have hcc := congrArg EffectCoprod.complAux (Option.some.inj (hb.symm.trans hc))
    rwa [complAux_complAux, complAux_complAux] at hcc
  eq_zero_of_oadd?_eq_zero {a b} hab := by
    have hassoc := oaddAux_assoc a b 1
    rw [hab, Option.bind_some, zero_oaddAux 1] at hassoc
    have hb0 : b = 0 := (oaddAux_ortho_one_iff b).mp <| by
      by_contra hnone
      rw [Option.not_isSome_iff_eq_none.mp hnone, Option.bind_none] at hassoc; cases hassoc
    subst hb0; rw [oaddAux_comm] at hab; exact Option.some.inj ((zero_oaddAux a).symm.trans hab)
  oadd?_eq_one_iff a b := by exact oaddAux_eq_one_iff a b
  ortho_one_iff a := by exact oaddAux_ortho_one_iff a

private lemma ofPaste_oadd? (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) (a b : E i) :
    oadd? (EffectCoprod.ofPaste hn i a) (EffectCoprod.ofPaste hn i b) =
      (oadd? a b).map (EffectCoprod.ofPaste hn i) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [ofPaste_zero, zero_oadd?]; exact oaddAux_zero_left hn _
  · by_cases hb0 : b = 0
    · subst hb0; rw [ofPaste_zero, oadd?_zero]; exact oaddAux_zero_right hn _
    · by_cases ha1 : a = 1
      · subst ha1; rw [ofPaste_one, oadd?_comm (1 : E i) b,
          Option.not_isSome_iff_eq_none.mp (mt (ortho_one_iff b).mp hb0), Option.map_none,
          oadd?_comm]; exact oaddAux_ofPaste_one hn b hb0
      · by_cases hb1 : b = 1
        · subst hb1; rw [ofPaste_one,
            Option.not_isSome_iff_eq_none.mp (mt (ortho_one_iff a).mp ha0), Option.map_none]
          exact oaddAux_ofPaste_one hn a ha0
        · rw [ofPaste_mid hn ha0 ha1, ofPaste_mid hn hb0 hb1]
          exact oaddAux_mid_same hn ha0 ha1 hb0 hb1

/-- Canonical `i`-th coproduct injection `E i → EffectCoprod ι E`. -/
noncomputable def inl (i : ι) : EffectAlgebraHom (E i) (EffectCoprod ι E) where
  toFun x := @dite _ (∃ j : ι, Subsingleton (E j)) (Classical.propDecidable _)
    (fun h ↦ collapsed h)
    (fun h ↦ EffectCoprod.ofPaste
      (fun j ↦ not_subsingleton_iff_nontrivial.mp fun hj ↦ h ⟨j, hj⟩) i x)
  map_oadd?_some' {a b s} hab := by
    classical
    split_ifs with h; · rfl
    · rw [ofPaste_oadd? _ i a b, hab, Option.map_some]
  map_one' := by
    classical
    split_ifs with h; · exact (one_eq_collapsed h).symm
    · rw [ofPaste_one _ i, one_eq_one_paste _]

private lemma inl_of_nontrivial (hn : ∀ j : ι, Nontrivial (E j)) (i : ι) (x : E i) :
    inl i x = EffectCoprod.ofPaste hn i x := by
  classical
  change @dite _ (∃ j : ι, Subsingleton (E j)) _ _ _ = _
  split_ifs with h; · exact (not_both h hn).elim
  · rfl

private def descFun {T : Type w} [EffectAlgebra T]
    (f : ∀ i : ι, EffectAlgebraHom (E i) T) : EffectCoprod ι E → T
  | collapsed _ | zero _ => 0
  | one _ => 1
  | mid _ i x _ _ => f i x

private lemma descFun_ofPaste {T : Type w} [EffectAlgebra T] (hn : ∀ i : ι, Nontrivial (E i))
    (f : ∀ i : ι, EffectAlgebraHom (E i) T) (i : ι) (x : E i) :
    descFun f (EffectCoprod.ofPaste hn i x) = f i x := by
  by_cases hx0 : x = 0; · subst hx0; rw [ofPaste_zero, (f i).map_zero]; rfl
  · by_cases hx1 : x = 1; · subst hx1; rw [ofPaste_one, (f i).map_one]; rfl
    · rw [ofPaste_mid hn hx0 hx1]; rfl

/-- Universal coproduct descender `EffectCoprod ι E → T` induced by `f : ∀ i, E i → T`. -/
noncomputable def desc {T : Type w} [EffectAlgebra T]
    (f : ∀ i : ι, EffectAlgebraHom (E i) T) : EffectAlgebraHom (EffectCoprod ι E) T where
  toFun := descFun f
  map_oadd?_some' {a b s} hab := by
    cases a with
    | collapsed h₁ =>
      cases b <;> try exact (not_both h₁ ‹_›).elim
      obtain rfl : collapsed h₁ = s := Option.some.inj hab; exact zero_oadd? (0 : T)
    | zero hn =>
      rw [show oadd? (zero hn) b = some b from oaddAux_zero_left hn b] at hab
      obtain rfl := Option.some.inj hab; exact zero_oadd? _
    | one hn =>
      cases b with
      | collapsed h₁ => exact (not_both h₁ hn).elim
      | zero _ => obtain rfl := Option.some.inj hab; exact oadd?_zero (1 : T)
      | one _ | mid _ _ _ _ _ => cases hab
    | mid hn i x hx0 hx1 =>
      cases b with
      | collapsed h₁ => exact (not_both h₁ hn).elim
      | zero _ => obtain rfl := Option.some.inj hab; exact oadd?_zero (f i x)
      | one _ => cases hab
      | mid _ j y hy0 hy1 =>
        by_cases hij : i = j
        · subst hij
          have hab' : (oadd? x y).map (EffectCoprod.ofPaste hn i) = some s :=
            (oaddAux_mid_same hn hx0 hx1 hy0 hy1).symm.trans hab
          obtain ⟨w, hxy, rfl⟩ := Option.map_eq_some_iff.mp hab'
          rw [descFun_ofPaste hn f i w]; exact (f i).map_oadd?_eq_some hxy
        · have hnone : oadd? (mid hn i x hx0 hx1) (mid _ j y hy0 hy1) = none :=
            oaddAux_mid_ne hn hij hx0 hx1 hy0 hy1
          rw [hnone] at hab; cases hab
  map_one' := by
    change descFun f 1 = 1
    by_cases h : ∃ i : ι, Subsingleton (E i)
    · rw [one_eq_collapsed h]; rcases h with ⟨i₀, hi₀⟩
      exact (f i₀).map_zero.symm.trans <|
        (congrArg (f i₀) (Subsingleton.elim _ _)).trans (f i₀).map_one
    · rw [one_eq_one_paste fun i ↦ not_subsingleton_iff_nontrivial.mp fun hi ↦ h ⟨i, hi⟩]; rfl

/-- Universal factorization `(desc f).comp (inl i) = f i` for `EffectCoprod`. -/
@[simp, grind =] theorem desc_inl {T : Type w} [EffectAlgebra T]
    (f : ∀ i : ι, EffectAlgebraHom (E i) T) (i : ι) : (desc f).comp (inl i) = f i := by
  classical
  ext x; change descFun f (@dite _ (∃ j : ι, Subsingleton (E j)) _ _ _) = f i x
  split_ifs with h
  · rcases h with ⟨i₀, hi₀⟩
    have : Subsingleton T := subsingleton_iff_zero_eq_one.mpr <|
      (f i₀).map_zero.symm.trans ((congrArg (f i₀) (Subsingleton.elim _ _)).trans (f i₀).map_one)
    exact Subsingleton.elim _ _
  · exact descFun_ofPaste _ f i x

@[simp, grind =] theorem desc_inl_apply {T : Type w} [EffectAlgebra T]
    (f : ∀ i : ι, EffectAlgebraHom (E i) T) (i : ι) (x : E i) :
    desc f (inl i x) = f i x := DFunLike.congr_fun (desc_inl f i) x

/-- Universal uniqueness of `EffectCoprod.desc`. -/
theorem desc_unique {T : Type w} [EffectAlgebra T] (f : ∀ i : ι, EffectAlgebraHom (E i) T)
    (g : EffectAlgebraHom (EffectCoprod ι E) T) (hg : ∀ i : ι, g.comp (inl i) = f i) :
    g = desc f := by
  ext z; cases z with
  | collapsed h => rw [(zero_eq_collapsed h).symm, g.map_zero, (desc f).map_zero]
  | zero hn => rw [(zero_eq_zero_paste hn).symm, g.map_zero, (desc f).map_zero]
  | one hn => rw [(one_eq_one_paste hn).symm, g.map_one, (desc f).map_one]
  | mid hn i u hu0 hu1 =>
    rw [← ofPaste_mid hn hu0 hu1, ← inl_of_nontrivial hn i u]
    exact (DFunLike.congr_fun (hg i) u).trans (desc_inl_apply f i u).symm

/-- Distinct coproduct injections separate proper interior elements on nontrivial summands. -/
theorem inl_ne_inl_of_ne (hn : ∀ k : ι, Nontrivial (E k)) {i j : ι} (hij : i ≠ j)
    {a : E i} {b : E j} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    inl (E := E) i a ≠ inl (E := E) j b := by
  rw [inl_of_nontrivial hn, inl_of_nontrivial hn, ofPaste_mid hn ha0 ha1, ofPaste_mid hn hb0 hb1]
  intro heq; cases heq; exact hij rfl

/-- Binary coproduct separation on a constant family for any proper interior element `a : E`. -/
theorem inl_true_ne_inl_false {E : Type v} [EffectAlgebra E] {a : E}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    inl (E := fun _ : Bool ↦ E) true a ≠ inl (E := fun _ : Bool ↦ E) false a :=
  inl_ne_inl_of_ne (fun _ ↦ ⟨⟨a, 0, ha0⟩⟩) (by decide) ha0 ha1 ha0 ha1
end Structure
end EffectCoprod

namespace EffectCat
open CategoryTheory

/-- Categorical coproduct cofan on a small family `E : ι → EffectCat.{u}`. -/
@[expose]
noncomputable def coprodCofan {ι : Type u} (E : ι → EffectCat.{u}) : Limits.Cofan E :=
  Limits.Cofan.mk (EffectCat.of (EffectCoprod ι fun i ↦ E i))
    fun i ↦ ofHom (EffectCoprod.inl (E := fun j ↦ E j) i)

/-- The cofan `EffectCat.coprodCofan E` is a colimit cocone in `EffectCat.{u}`. -/
@[expose]
noncomputable def isColimitCoprodCofan {ι : Type u} (E : ι → EffectCat.{u}) :
    Limits.IsColimit (coprodCofan E) :=
  Limits.Cofan.IsColimit.mk (coprodCofan E)
    (fun s ↦ ofHom (EffectCoprod.desc fun i ↦ (s.inj i).hom))
    (fun s i ↦ by ext x; exact EffectCoprod.desc_inl_apply (fun j ↦ (s.inj j).hom) i x)
    (fun s m hm ↦ hom_ext
      (EffectCoprod.desc_unique (fun j ↦ (s.inj j).hom) m.hom fun i ↦ congrArg Hom.hom (hm i)))

/-- `EffectCat.{u}` admits all small categorical coproducts indexed by `Type u`. -/
instance instHasCoproducts : Limits.HasCoproducts.{u} EffectCat.{u} :=
  Limits.hasCoproducts_of_colimit_cofans coprodCofan isColimitCoprodCofan
end EffectCat

end Order

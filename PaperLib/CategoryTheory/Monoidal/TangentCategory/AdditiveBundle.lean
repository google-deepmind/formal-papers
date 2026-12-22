/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Additive Bundles in a Category

This module formalizes **additive bundles** (commutative monoid objects in slice categories
represented via chosen self-pullbacks) following Rosický (1984) and Cockett–Cruttwell (2014).

## Main declarations

* `CategoryTheory.AdditiveBundle`: an additive bundle `(total, base, proj, zero, two, fst, snd,
  add)` over a base object in a category `C`.
* `CategoryTheory.AdditiveBundle.fiberAdd`, `CategoryTheory.AdditiveBundle.fiberAddCommMonoid`:
  fiberwise addition on `{ f : W ⟶ B.total // f ≫ B.proj = b }` and its `AddCommMonoid`
  structure.
* `CategoryTheory.AdditiveBundle.ofHasPullback`: constructor from a chosen `[HasPullback proj
  proj]` instance.
* `CategoryTheory.AdditiveBundle.Hom`, `CategoryTheory.AdditiveBundle.instCategory`,
  `CategoryTheory.AdditiveBundle.totalFunctor`, `CategoryTheory.AdditiveBundle.baseFunctor`:
  additive bundle morphisms, the category `AdditiveBundle C`, and its forgetful functors.

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
-/

public section

universe v u

namespace CategoryTheory

open Limits

/-- An *additive bundle* in `C`: projection `proj : total ⟶ base`, zero section `zero`,
pullback `two` of `proj` along itself (`fst`, `snd`), and fiberwise addition `add`. -/
structure AdditiveBundle (C : Type u) [Category.{v} C] where
  /-- The total object of the bundle. -/
  total : C
  /-- The base object of the bundle. -/
  base : C
  /-- The bundle projection from `total` to `base`. -/
  proj : total ⟶ base
  /-- The zero section from `base` to `total`. -/
  zero : base ⟶ total
  /-- The fibered square object `total ×_{base} total`. -/
  two : C
  /-- The first pullback projection `two ⟶ total`. -/
  fst : two ⟶ total
  /-- The second pullback projection `two ⟶ total`. -/
  snd : two ⟶ total
  /-- Witness that `(two, fst, snd)` is a pullback of `proj` along itself. -/
  isPullback : IsPullback fst snd proj proj
  /-- The fiberwise addition morphism `two ⟶ total`. -/
  add : two ⟶ total
  /-- `zero` is a section of `proj`. -/
  zero_proj : zero ≫ proj = 𝟙 base
  /-- Fiberwise addition commutes with `proj`. -/
  add_proj : add ≫ proj = fst ≫ proj
  /-- Commutativity of fiberwise addition. -/
  add_comm : isPullback.lift snd fst isPullback.w.symm ≫ add = add
  /-- Right unit law for fiberwise addition. -/
  add_zero_id : isPullback.lift (𝟙 total) (proj ≫ zero)
    (by rw [Category.id_comp, Category.assoc, zero_proj, Category.comp_id]) ≫ add = 𝟙 total
  /-- Associativity of fiberwise addition on generalized elements. -/
  add_assoc : ∀ {W : C} (f g h : W ⟶ total) (hfg : f ≫ proj = g ≫ proj)
    (hgh : g ≫ proj = h ≫ proj),
    isPullback.lift (isPullback.lift f g hfg ≫ add) h
        (by rw [Category.assoc, add_proj, IsPullback.lift_fst_assoc, hfg, hgh]) ≫ add =
      isPullback.lift f (isPullback.lift g h hgh ≫ add)
        (by rw [Category.assoc, add_proj, IsPullback.lift_fst_assoc, hfg]) ≫ add

namespace AdditiveBundle

attribute [reassoc (attr := simp)] zero_proj
attribute [reassoc] add_proj

section AdditiveBundleAPI
variable {C : Type u} [Category.{v} C] (B : AdditiveBundle C)

/-- Fiberwise addition `add ≫ proj` also agrees with `snd ≫ proj`. -/
@[reassoc] theorem add_proj_snd :
    B.add ≫ B.proj = B.snd ≫ B.proj := B.add_proj.trans B.isPullback.w

/-- Fiberwise sum of two morphisms `f, g : W ⟶ B.total` agreeing over `B.base`. -/
noncomputable def fiberAdd {W : C} (f g : W ⟶ B.total) (hfg : f ≫ B.proj = g ≫ B.proj) :
    W ⟶ B.total := B.isPullback.lift f g hfg ≫ B.add

theorem fiberAdd_def {W : C} (f g : W ⟶ B.total) (hfg : f ≫ B.proj = g ≫ B.proj) :
    B.fiberAdd f g hfg = B.isPullback.lift f g hfg ≫ B.add := by rfl

@[reassoc (attr := simp)]
theorem fiberAdd_proj {W : C} (f g : W ⟶ B.total) (hfg : f ≫ B.proj = g ≫ B.proj) :
    B.fiberAdd f g hfg ≫ B.proj = f ≫ B.proj := by
  rw [fiberAdd_def, Category.assoc, B.add_proj, IsPullback.lift_fst_assoc]

@[reassoc]
theorem fiberAdd_proj_right {W : C} (f g : W ⟶ B.total) (hfg : f ≫ B.proj = g ≫ B.proj) :
    B.fiberAdd f g hfg ≫ B.proj = g ≫ B.proj := (B.fiberAdd_proj f g hfg).trans hfg

@[reassoc] theorem comp_fiberAdd {V W : C} (k : V ⟶ W) (f g : W ⟶ B.total)
    (hfg : f ≫ B.proj = g ≫ B.proj) :
    k ≫ B.fiberAdd f g hfg =
      B.fiberAdd (k ≫ f) (k ≫ g) (by rw [Category.assoc, hfg, ← Category.assoc]) := by
  rw [fiberAdd_def, fiberAdd_def, ← Category.assoc]
  congr 1
  apply B.isPullback.hom_ext <;> simp

/-- Fiberwise addition is commutative. -/
theorem fiberAdd_comm {W : C} (f g : W ⟶ B.total) (hfg : f ≫ B.proj = g ≫ B.proj) :
    B.fiberAdd f g hfg = B.fiberAdd g f hfg.symm := by
  have h : B.isPullback.lift f g hfg =
      B.isPullback.lift g f hfg.symm ≫ B.isPullback.lift B.snd B.fst B.isPullback.w.symm := by
    apply B.isPullback.hom_ext <;> simp
  rw [fiberAdd_def, h, Category.assoc, B.add_comm, ← fiberAdd_def]

/-- Right unit law at the level of `B.two`. -/
theorem add_zero :
    B.isPullback.lift (𝟙 B.total) (B.proj ≫ B.zero) (by simp) ≫ B.add = 𝟙 B.total := B.add_zero_id

/-- Left unit law at the level of `B.two`. -/
theorem zero_add :
    B.isPullback.lift (B.proj ≫ B.zero) (𝟙 B.total) (by simp) ≫ B.add = 𝟙 B.total := by
  have h := B.fiberAdd_comm (B.proj ≫ B.zero) (𝟙 B.total) (by simp)
  rw [fiberAdd_def, fiberAdd_def] at h
  exact h.trans B.add_zero

@[simp] theorem fiberAdd_zero {W : C} (f : W ⟶ B.total)
    (hf : f ≫ B.proj = (f ≫ B.proj ≫ B.zero) ≫ B.proj) :
    B.fiberAdd f (f ≫ B.proj ≫ B.zero) hf = f := by
  have h : B.isPullback.lift f (f ≫ B.proj ≫ B.zero) hf =
      f ≫ B.isPullback.lift (𝟙 B.total) (B.proj ≫ B.zero) (by simp) := by
    apply B.isPullback.hom_ext <;> simp
  rw [fiberAdd_def, h, Category.assoc, B.add_zero, Category.comp_id]

@[simp] theorem zero_fiberAdd {W : C} (f : W ⟶ B.total)
    (hf : (f ≫ B.proj ≫ B.zero) ≫ B.proj = f ≫ B.proj) :
    B.fiberAdd (f ≫ B.proj ≫ B.zero) f hf = f :=
  (B.fiberAdd_comm _ _ hf).trans (B.fiberAdd_zero f hf.symm)

/-- Fiberwise addition is associative. -/
theorem fiberAdd_assoc {W : C} (f g h : W ⟶ B.total)
    (hfg : f ≫ B.proj = g ≫ B.proj) (hgh : g ≫ B.proj = h ≫ B.proj) :
    B.fiberAdd (B.fiberAdd f g hfg) h (by rw [B.fiberAdd_proj, hfg, hgh]) =
      B.fiberAdd f (B.fiberAdd g h hgh) (by rw [B.fiberAdd_proj, hfg]) :=
  B.add_assoc f g h hfg hgh

private lemma fiberAdd_congr_left {W : C} {f₁ f₂ g : W ⟶ B.total} (hf : f₁ = f₂)
    (h₁ : f₁ ≫ B.proj = g ≫ B.proj) (h₂ : f₂ ≫ B.proj = g ≫ B.proj) :
    B.fiberAdd f₁ g h₁ = B.fiberAdd f₂ g h₂ := by subst hf; rfl

private lemma fiberAdd_congr_right {W : C} {f g₁ g₂ : W ⟶ B.total} (hg : g₁ = g₂)
    (h₁ : f ≫ B.proj = g₁ ≫ B.proj) (h₂ : f ≫ B.proj = g₂ ≫ B.proj) :
    B.fiberAdd f g₁ h₁ = B.fiberAdd f g₂ h₂ := by subst hg; rfl

/-- The `AddCommMonoid` structure on the fiber `{ f : W ⟶ B.total // f ≫ B.proj = b }`. -/
@[instance_reducible]
noncomputable def fiberAddCommMonoid {W : C} (b : W ⟶ B.base) :
    AddCommMonoid { f : W ⟶ B.total // f ≫ B.proj = b } :=
  let z : { f : W ⟶ B.total // f ≫ B.proj = b } := ⟨b ≫ B.zero, by simp⟩
  let add (f g : { f : W ⟶ B.total // f ≫ B.proj = b }) :
      { f : W ⟶ B.total // f ≫ B.proj = b } :=
    ⟨B.fiberAdd f.val g.val (f.property.trans g.property.symm), by simp [f.property]⟩
  { zero := z, add := add, nsmul := @nsmulRec _ ⟨z⟩ ⟨add⟩, nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl, add_assoc := fun _ _ _ ↦ Subtype.ext (B.fiberAdd_assoc _ _ _ _ _)
    zero_add := fun f ↦ Subtype.ext <| (B.fiberAdd_congr_left
      (by rw [← Category.assoc,
        f.property]; rfl) _ _).trans (B.zero_fiberAdd f.val (by simp [f.property]))
    add_zero := fun f ↦ Subtype.ext <| (B.fiberAdd_congr_right
      (by rw [← Category.assoc,
        f.property]; rfl) _ _).trans (B.fiberAdd_zero f.val (by simp [f.property]))
    add_comm := fun _ _ ↦ Subtype.ext (B.fiberAdd_comm _ _ _) }

theorem fiberAddCommMonoid_zero {W : C} (b : W ⟶ B.base) :
    (let _ := B.fiberAddCommMonoid b; (0 : { f : W ⟶ B.total // f ≫ B.proj = b }).val) =
      b ≫ B.zero := by rfl

theorem fiberAddCommMonoid_add {W : C} (b : W ⟶ B.base)
    (f g : { f : W ⟶ B.total // f ≫ B.proj = b }) :
    (let _ := B.fiberAddCommMonoid b; (f + g).val) =
      B.fiberAdd f.val g.val (f.property.trans g.property.symm) := by
  rfl
end AdditiveBundleAPI

section OfHasPullback
variable {C : Type u} [Category.{v} C]

private lemma isPullback_ofHasPullback_lift_eq {P X Y : C} {f : X ⟶ Y} {g : P ⟶ Y}
    [HasPullback f g] {W : C} (a : W ⟶ X) (b : W ⟶ P) (w : a ≫ f = b ≫ g) :
    (IsPullback.of_hasPullback f g).lift a b w = pullback.lift a b w := by
  apply pullback.hom_ext <;> simp

/-- Construct an `AdditiveBundle C` from a chosen `[HasPullback proj proj]` instance. -/
@[expose]
noncomputable def ofHasPullback (total base : C) (proj : total ⟶ base) (zero : base ⟶ total)
    [HasPullback proj proj] (add : pullback proj proj ⟶ total)
    (zero_proj : zero ≫ proj = 𝟙 base) (add_proj : add ≫ proj = pullback.fst proj proj ≫ proj)
    (add_comm : pullback.lift (pullback.snd proj proj) (pullback.fst proj proj)
      pullback.condition.symm ≫ add = add)
    (add_zero_id : pullback.lift (𝟙 total) (proj ≫ zero)
      (by rw [Category.id_comp, Category.assoc, zero_proj, Category.comp_id]) ≫ add = 𝟙 total)
    (add_assoc : ∀ {W : C} (f g h : W ⟶ total) (hfg : f ≫ proj = g ≫ proj)
      (hgh : g ≫ proj = h ≫ proj),
      pullback.lift (pullback.lift f g hfg ≫ add) h
          (by rw [Category.assoc, add_proj, pullback.lift_fst_assoc, hfg, hgh]) ≫ add =
        pullback.lift f (pullback.lift g h hgh ≫ add)
          (by rw [Category.assoc, add_proj, pullback.lift_fst_assoc, hfg]) ≫ add) :
    AdditiveBundle C where
  total := total
  base := base
  proj := proj
  zero := zero
  two := pullback proj proj
  fst := pullback.fst proj proj
  snd := pullback.snd proj proj
  isPullback := IsPullback.of_hasPullback proj proj
  add := add
  zero_proj := zero_proj
  add_proj := add_proj
  add_comm := by rw [isPullback_ofHasPullback_lift_eq]; exact add_comm
  add_zero_id := by rw [isPullback_ofHasPullback_lift_eq]; exact add_zero_id
  add_assoc := fun f g h hfg hgh ↦ by
    simp only [isPullback_ofHasPullback_lift_eq]; exact add_assoc f g h hfg hgh

section
variable (total base : C) (proj : total ⟶ base) (zero : base ⟶ total)
  [HasPullback proj proj] (add : pullback proj proj ⟶ total)
  (hzp : zero ≫ proj = 𝟙 base) (hap : add ≫ proj = pullback.fst proj proj ≫ proj)
  (hac : pullback.lift (pullback.snd proj proj) (pullback.fst proj proj)
    pullback.condition.symm ≫ add = add)
  (haz : pullback.lift (𝟙 total) (proj ≫ zero)
    (by rw [Category.id_comp, Category.assoc, hzp, Category.comp_id]) ≫ add = 𝟙 total)
  (haa : ∀ {W : C} (f g h : W ⟶ total) (hfg : f ≫ proj = g ≫ proj) (hgh : g ≫ proj = h ≫ proj),
    pullback.lift (pullback.lift f g hfg ≫ add) h
        (by rw [Category.assoc, hap, pullback.lift_fst_assoc, hfg, hgh]) ≫ add =
      pullback.lift f (pullback.lift g h hgh ≫ add)
        (by rw [Category.assoc, hap, pullback.lift_fst_assoc, hfg]) ≫ add)

theorem ofHasPullback_def :
    ofHasPullback total base proj zero add hzp hap hac haz haa =
      { total := total, base := base, proj := proj, zero := zero, two := pullback proj proj,
        fst := pullback.fst proj proj, snd := pullback.snd proj proj,
        isPullback := IsPullback.of_hasPullback proj proj, add := add, zero_proj := hzp,
        add_proj := hap,
        add_comm := (ofHasPullback total base proj zero add hzp hap hac haz haa).add_comm,
        add_zero_id := (ofHasPullback total base proj zero add hzp hap hac haz haa).add_zero_id,
        add_assoc := (ofHasPullback total base proj zero add hzp hap hac haz haa).add_assoc } :=
  rfl

@[simp] theorem ofHasPullback_total :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).total = total := rfl

@[simp] theorem ofHasPullback_base :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).base = base := rfl

@[simp] theorem ofHasPullback_proj :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).proj = proj := rfl

@[simp] theorem ofHasPullback_zero :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).zero = zero := rfl

@[simp] theorem ofHasPullback_two :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).two = pullback proj proj := rfl

@[simp] theorem ofHasPullback_fst :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).fst =
      pullback.fst proj proj := rfl

@[simp] theorem ofHasPullback_snd :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).snd =
      pullback.snd proj proj := rfl

@[simp] theorem ofHasPullback_add :
    (ofHasPullback total base proj zero add hzp hap hac haz haa).add = add := rfl
end
end OfHasPullback

section Hom
variable {C : Type u} [Category.{v} C]

/-- A morphism of additive bundles `E ⟶ F` in `C`. -/
@[ext] structure Hom (E F : AdditiveBundle C) where
  /-- The morphism on total objects. -/
  totalHom : E.total ⟶ F.total
  /-- The morphism on base objects. -/
  baseHom : E.base ⟶ F.base
  /-- Compatibility with bundle projections. -/
  proj_comm : totalHom ≫ F.proj = E.proj ≫ baseHom
  /-- Compatibility with zero sections. -/
  zero_comm : E.zero ≫ totalHom = baseHom ≫ F.zero
  /-- Compatibility with fiberwise addition. -/
  add_comm : E.add ≫ totalHom = F.isPullback.lift (E.fst ≫ totalHom) (E.snd ≫ totalHom)
    (by rw [Category.assoc, proj_comm, ← Category.assoc, E.isPullback.w, Category.assoc,
      ← proj_comm, Category.assoc]) ≫ F.add

attribute [reassoc] Hom.proj_comm Hom.zero_comm

/-- A morphism of additive bundles preserves `fiberAdd`. -/
theorem Hom.map_fiberAdd {E F : AdditiveBundle C} (φ : Hom E F) {W : C}
    (u v : W ⟶ E.total) (huv : u ≫ E.proj = v ≫ E.proj) :
    E.fiberAdd u v huv ≫ φ.totalHom = F.fiberAdd (u ≫ φ.totalHom) (v ≫ φ.totalHom)
      (by rw [Category.assoc, φ.proj_comm, ← Category.assoc, huv, Category.assoc,
        ← φ.proj_comm, Category.assoc]) := by
  rw [fiberAdd_def, fiberAdd_def, Category.assoc, φ.add_comm, ← Category.assoc]
  congr 1
  apply F.isPullback.hom_ext <;> simp

/-- Category structure on `AdditiveBundle C`. -/
instance instCategory : Category (AdditiveBundle C) where
  Hom := Hom
  id E :=
    { totalHom := 𝟙 E.total, baseHom := 𝟙 E.base, proj_comm := by simp, zero_comm := by simp
      add_comm := by
        have h : E.isPullback.lift (E.fst ≫ 𝟙 E.total) (E.snd ≫ 𝟙 E.total)
            (by simp [E.isPullback.w]) = 𝟙 E.two := by apply E.isPullback.hom_ext <;> simp
        rw [h, Category.comp_id, Category.id_comp] }
  comp {E F G} φ ψ :=
    { totalHom := φ.totalHom ≫ ψ.totalHom, baseHom := φ.baseHom ≫ ψ.baseHom
      proj_comm := by rw [Category.assoc, ψ.proj_comm, φ.proj_comm_assoc]
      zero_comm := by rw [φ.zero_comm_assoc, ψ.zero_comm, Category.assoc]
      add_comm := by
        have h : G.isPullback.lift (E.fst ≫ φ.totalHom ≫ ψ.totalHom)
            (E.snd ≫ φ.totalHom ≫ ψ.totalHom) (by simp [ψ.proj_comm, φ.proj_comm_assoc,
              E.isPullback.w_assoc]) = F.isPullback.lift (E.fst ≫ φ.totalHom) (E.snd ≫ φ.totalHom)
            (by simp [φ.proj_comm, E.isPullback.w_assoc]) ≫ G.isPullback.lift (F.fst ≫ ψ.totalHom)
            (F.snd ≫ ψ.totalHom) (by simp [ψ.proj_comm, F.isPullback.w_assoc]) := by
          apply G.isPullback.hom_ext <;> simp
        rw [← Category.assoc, φ.add_comm, Category.assoc, ψ.add_comm, ← Category.assoc, h] }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

theorem Hom.id_def (E : AdditiveBundle C) :
    (𝟙 E : Hom E E) =
      { totalHom := 𝟙 E.total, baseHom := 𝟙 E.base,
        proj_comm := (𝟙 E : Hom E E).proj_comm, zero_comm := (𝟙 E : Hom E E).zero_comm,
        add_comm := (𝟙 E : Hom E E).add_comm } := rfl

theorem Hom.comp_def {E F G : AdditiveBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ : Hom E G) =
      { totalHom := φ.totalHom ≫ ψ.totalHom, baseHom := φ.baseHom ≫ ψ.baseHom,
        proj_comm := (φ ≫ ψ).proj_comm, zero_comm := (φ ≫ ψ).zero_comm,
        add_comm := (φ ≫ ψ).add_comm } := rfl

@[simp] theorem Hom.id_totalHom (E : AdditiveBundle C) :
    (𝟙 E : E ⟶ E).totalHom = 𝟙 E.total := rfl

@[simp] theorem Hom.id_baseHom (E : AdditiveBundle C) : (𝟙 E : E ⟶ E).baseHom = 𝟙 E.base := rfl

@[simp] theorem Hom.comp_totalHom {E F G : AdditiveBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).totalHom = φ.totalHom ≫ ψ.totalHom := rfl

@[simp] theorem Hom.comp_baseHom {E F G : AdditiveBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom := rfl

/-- The forgetful functor sending an additive bundle to its total object. -/
@[expose] def totalFunctor (C : Type u) [Category.{v} C] : AdditiveBundle C ⥤ C where
  obj E := E.total
  map φ := φ.totalHom

theorem totalFunctor_def (C : Type u) [Category.{v} C] :
    totalFunctor C = { obj := fun E ↦ E.total, map := fun φ ↦ φ.totalHom } := rfl

@[simp] theorem totalFunctor_obj (E : AdditiveBundle C) : (totalFunctor C).obj E = E.total := rfl

@[simp] theorem totalFunctor_map {E F : AdditiveBundle C} (φ : E ⟶ F) :
    (totalFunctor C).map φ = φ.totalHom := rfl

/-- The forgetful functor sending an additive bundle to its base object. -/
@[expose] def baseFunctor (C : Type u) [Category.{v} C] : AdditiveBundle C ⥤ C where
  obj E := E.base
  map φ := φ.baseHom

theorem baseFunctor_def (C : Type u) [Category.{v} C] :
    baseFunctor C = { obj := fun E ↦ E.base, map := fun φ ↦ φ.baseHom } := rfl

@[simp] theorem baseFunctor_obj (E : AdditiveBundle C) : (baseFunctor C).obj E = E.base := rfl

@[simp] theorem baseFunctor_map {E F : AdditiveBundle C} (φ : E ⟶ F) :
    (baseFunctor C).map φ = φ.baseHom := rfl
end Hom

end AdditiveBundle

end CategoryTheory

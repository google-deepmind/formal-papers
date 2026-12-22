module

public import Mathlib.CategoryTheory.Localization.BousfieldTransfiniteComposition
public import Mathlib.CategoryTheory.Monad.Coequalizer
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration

import PaperLib.CategoryTheory.Presentable.DiagramCategories

/-!
# Locally Presentable Eilenberg–Moore Categories and Covariant Functor Categories

We prove Kelly's transfinite cocompleteness theorem for accessible monads and deduce that the
Eilenberg–Moore category of an accessible monad on a locally presentable category is locally
presentable, together with transfer along accessible monadic right adjoints and local
presentability of covariant functor categories `J ⥤ A`.

## Main declarations

- `CategoryTheory.Monad.PreAlg`: auxiliary category of unit-compatible pre-algebras `(X, Y, i, a)`
  with `T.η.app X ≫ a = i`, into which `T.Algebra` embeds fully faithfully via `PreAlg.ofAlgebra`.
- `CategoryTheory.Monad.PreAlg.instHasColimitsOfSize`: `PreAlg T` inherits all `{w, w}`-colimits
  from `C` with no accessibility assumption on `T`.
- `CategoryTheory.Monad.hasColimitsOfSize_algebra`: Kelly's transfinite cocompleteness theorem —
  if `C` has `{w, w}`-colimits and `T` is `κ`-accessible (`κ : Cardinal.{w}` regular), then
  `T.Algebra` has `{w, w}`-colimits.
- `CategoryTheory.Monad.isCardinalAccessible_forget`: the forgetful functor `T.forget` is
  `κ`-accessible whenever `C` has `{w, w}`-colimits and `T` is `κ`-accessible.
- `CategoryTheory.Monad.isStrongGenerator_strictMap_free`: `T.free` maps any strong generator of
  `C` to a strong generator of `T.Algebra`.
- `CategoryTheory.Monad.isCardinalLocallyPresentable_algebra`,
  `CategoryTheory.Monad.isLocallyPresentable_algebra`: Eilenberg–Moore categories of accessible
  monads on locally presentable categories are locally presentable.
- `CategoryTheory.isCardinalLocallyPresentable_of_monadicRightAdjoint`,
  `CategoryTheory.isLocallyPresentable_of_monadicRightAdjoint`: transfer of local presentability
  along an accessible `MonadicRightAdjoint`.
- `CategoryTheory.isCardinalLocallyPresentable_functor`,
  `CategoryTheory.isLocallyPresentable_functor`: pullback-hypothesis compatibility wrappers for
  local presentability of covariant functor categories `J ⥤ A`, delegating to the unconditional
  `isCardinalLocallyPresentable_functor_of_small` and `isLocallyPresentable_functor_of_small` in
  `PaperLib.CategoryTheory.Presentable.DiagramCategories`.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Limits Opposite SmallObject

universe w v u v' u'

namespace Monad

section PreAlg

variable {C : Type u} [Category.{v} C]

/-- Auxiliary category of unit-compatible pre-algebras for a monad `T : Monad C`, consisting of two
objects `X, Y : C`, a comparison morphism `i : X ⟶ Y`, and a candidate action `a : T.obj X ⟶ Y`
satisfying `T.η.app X ≫ a = i`. Eilenberg–Moore `T`-algebras embed fully faithfully via `X = Y`
and `i = 𝟙 X`, and `PreAlg T` inherits all colimits from `C` without accessibility hypotheses. -/
structure PreAlg (T : Monad C) where
  /-- Domain object receiving the monad application `T.obj X`. -/
  X : C
  /-- Codomain object receiving the candidate action `a : T.obj X ⟶ Y`. -/
  Y : C
  /-- Structural comparison morphism `X ⟶ Y`. -/
  i : X ⟶ Y
  /-- Candidate action morphism `T.obj X ⟶ Y`. -/
  a : (T : C ⥤ C).obj X ⟶ Y
  /-- Unit compatibility `T.η.app X ≫ a = i`. -/
  unit : T.η.app X ≫ a = i := by cat_disch

attribute [reassoc (attr := simp)] PreAlg.unit

namespace PreAlg

/-- Morphisms between unit-compatible pre-algebras `(X, Y, i, a)` and `(X', Y', i', a')`. -/
@[ext]
structure Hom {T : Monad C} (P Q : PreAlg T) where
  /-- Morphism on first components `P.X ⟶ Q.X`. -/
  u : P.X ⟶ Q.X
  /-- Morphism on second components `P.Y ⟶ Q.Y`. -/
  v : P.Y ⟶ Q.Y
  /-- Compatibility with the comparison morphisms `i`. -/
  comm_i : P.i ≫ v = u ≫ Q.i := by cat_disch
  /-- Compatibility with the candidate actions `a`. -/
  comm_a : P.a ≫ v = (T : C ⥤ C).map u ≫ Q.a := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_i Hom.comm_a

/-- Category instance on `PreAlg T`. -/
instance instCategory (T : Monad C) : Category (PreAlg T) where
  Hom := Hom
  id P := { u := 𝟙 P.X, v := 𝟙 P.Y }
  comp f g :=
    { u := f.u ≫ g.u
      v := f.v ≫ g.v
      comm_i := by rw [← Category.assoc, f.comm_i, Category.assoc, g.comm_i, Category.assoc]
      comm_a := by
        rw [← Category.assoc, f.comm_a, Category.assoc, g.comm_a, Functor.map_comp_assoc] }

@[simp, grind =] lemma id_u {T : Monad C} (P : PreAlg T) : (𝟙 P : P ⟶ P).u = 𝟙 P.X := rfl

@[simp, grind =] lemma id_v {T : Monad C} (P : PreAlg T) : (𝟙 P : P ⟶ P).v = 𝟙 P.Y := rfl

@[simp, grind =, reassoc] lemma comp_u {T : Monad C} {P Q R : PreAlg T} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).u = f.u ≫ g.u := rfl

@[simp, grind =, reassoc] lemma comp_v {T : Monad C} {P Q R : PreAlg T} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).v = f.v ≫ g.v := rfl

@[ext]
lemma hom_ext {T : Monad C} {P Q : PreAlg T} {f g : P ⟶ Q} (hu : f.u = g.u) (hv : f.v = g.v) :
    f = g :=
  Hom.ext hu hv

/-- Construct an isomorphism in `PreAlg T` from componentwise isomorphisms in `C`. -/
@[expose, simps!]
def isoMk {T : Monad C} {P Q : PreAlg T} (eu : P.X ≅ Q.X) (ev : P.Y ≅ Q.Y)
    (hi : P.i ≫ ev.hom = eu.hom ≫ Q.i := by cat_disch)
    (ha : P.a ≫ ev.hom = (T : C ⥤ C).map eu.hom ≫ Q.a := by cat_disch) : P ≅ Q where
  hom := { u := eu.hom, v := ev.hom, comm_i := hi, comm_a := ha }
  inv :=
    { u := eu.inv
      v := ev.inv
      comm_i := by
        rw [← cancel_epi eu.hom, eu.hom_inv_id_assoc, ← reassoc_of% hi, ev.hom_inv_id,
          Category.comp_id]
      comm_a := by
        rw [← cancel_epi ((T : C ⥤ C).map eu.hom), ← Functor.map_comp_assoc, eu.hom_inv_id,
          Functor.map_id, Category.id_comp, ← reassoc_of% ha, ev.hom_inv_id, Category.comp_id] }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- First-projection functor `PreAlg T ⥤ C` sending `P ↦ P.X`. -/
@[expose, simps, implicit_reducible]
def fst (T : Monad C) : PreAlg T ⥤ C where
  obj P := P.X
  map f := f.u

/-- Second-projection functor `PreAlg T ⥤ C` sending `P ↦ P.Y`. -/
@[expose, simps, implicit_reducible]
def snd (T : Monad C) : PreAlg T ⥤ C where
  obj P := P.Y
  map f := f.v

/-- Natural transformation `fst T ⟶ snd T` given at `P` by `P.i : P.X ⟶ P.Y`. -/
@[expose, simps]
def natTransI (T : Monad C) : fst T ⟶ snd T where
  app P := P.i
  naturality _ _ f := f.comm_i.symm

/-- Natural transformation `fst T ⋙ T ⟶ snd T` given at `P` by `P.a : T.obj P.X ⟶ P.Y`. -/
@[expose, simps]
def natTransA (T : Monad C) : fst T ⋙ (T : C ⥤ C) ⟶ snd T where
  app P := P.a
  naturality _ _ f := f.comm_a.symm

/-- Canonical embedding `T.Algebra ⥤ PreAlg T` sending `A ↦ (A.A, A.A, 𝟙 A.A, A.a)`. -/
@[expose, simps, implicit_reducible]
def ofAlgebra (T : Monad C) : T.Algebra ⥤ PreAlg T where
  obj A := { X := A.A, Y := A.A, i := 𝟙 A.A, a := A.a, unit := A.unit }
  map f := { u := f.f, v := f.f, comm_i := by simp, comm_a := f.h.symm }

/-- `PreAlg.ofAlgebra T` is fully faithful. -/
@[expose]
def fullyFaithfulOfAlgebra (T : Monad C) : (ofAlgebra T).FullyFaithful where
  preimage {A B} g :=
    { f := g.u
      h := by
        have hi : g.v = g.u := by simpa using g.comm_i
        simpa [hi] using g.comm_a.symm }
  map_preimage {A B} g := by
    have hi : g.v = g.u := by simpa using g.comm_i
    ext
    · rfl
    · exact hi.symm
  preimage_map _ := rfl

/-- `PreAlg.ofAlgebra T` is full. -/
instance instFullOfAlgebra (T : Monad C) : (ofAlgebra T).Full :=
  (fullyFaithfulOfAlgebra T).full

/-- `PreAlg.ofAlgebra T` is faithful. -/
instance instFaithfulOfAlgebra (T : Monad C) : (ofAlgebra T).Faithful :=
  (fullyFaithfulOfAlgebra T).faithful

section Colimits

section Construction

variable {T : Monad C} [HasColimitsOfSize.{w, w} C] {J : Type w} [SmallCategory J]
  (D : J ⥤ PreAlg T)

/-- Left leg `(∐ j, T.obj (D.obj j).X) ⟶ T.obj (colimit (D ⋙ fst T))` of the colimit pushout. -/
@[expose]
noncomputable def colimitLeftMap :
    (∐ fun j : J ↦ (T : C ⥤ C).obj (D.obj j).X) ⟶ (T : C ⥤ C).obj (colimit (D ⋙ fst T)) :=
  Sigma.desc fun j ↦ (T : C ⥤ C).map (colimit.ι (D ⋙ fst T) j)

/-- Right leg `(∐ j, T.obj (D.obj j).X) ⟶ colimit (D ⋙ snd T)` of the colimit pushout. -/
@[expose]
noncomputable def colimitRightMap :
    (∐ fun j : J ↦ (T : C ⥤ C).obj (D.obj j).X) ⟶ colimit (D ⋙ snd T) :=
  Sigma.desc fun j ↦ (D.obj j).a ≫ colimit.ι (D ⋙ snd T) j

/-- Apex of the colimit cocone of `D : J ⥤ PreAlg T`. -/
@[expose, simps!, implicit_reducible]
noncomputable def colimitPt : PreAlg T :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  { X := colimit (D ⋙ fst T)
    Y := pushout (colimitLeftMap D) (colimitRightMap D)
    i := T.η.app (colimit (D ⋙ fst T)) ≫ pushout.inl (colimitLeftMap D) (colimitRightMap D)
    a := pushout.inl (colimitLeftMap D) (colimitRightMap D)
    unit := rfl }

/-- Canonical morphism `colimit (D ⋙ snd T) ⟶ (colimitPt D).Y`. -/
@[expose]
noncomputable def colimitInr : colimit (D ⋙ snd T) ⟶ (colimitPt D).Y :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  pushout.inr (colimitLeftMap D) (colimitRightMap D)

@[reassoc]
lemma map_ι_fst_comp_colimitPt_a (j : J) :
    (T : C ⥤ C).map (colimit.ι (D ⋙ fst T) j) ≫ (colimitPt D).a =
      (D.obj j).a ≫ colimit.ι (D ⋙ snd T) j ≫ colimitInr D := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  have hcond := Sigma.ι (fun j : J ↦ (T : C ⥤ C).obj (D.obj j).X) j ≫=
    pushout.condition (f := colimitLeftMap D) (g := colimitRightMap D)
  dsimp [colimitPt, colimitInr, colimitLeftMap, colimitRightMap] at hcond ⊢
  rwa [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc] at hcond

/-- Colimit cocone for any diagram `D : J ⥤ PreAlg T`. -/
@[expose, simps!, implicit_reducible]
noncomputable def colimitCocone : Cocone D where
  pt := colimitPt D
  ι :=
    { app j :=
        { u := colimit.ι (D ⋙ fst T) j
          v := colimit.ι (D ⋙ snd T) j ≫ colimitInr D
          comm_i := by
            have hnat := T.η.naturality (colimit.ι (D ⋙ fst T) j)
            change (D.obj j).i ≫ colimit.ι (D ⋙ snd T) j ≫ colimitInr D =
              colimit.ι (D ⋙ fst T) j ≫ T.η.app (colimit (D ⋙ fst T)) ≫ (colimitPt D).a
            rw [reassoc_of% hnat]
            change (D.obj j).i ≫ colimit.ι (D ⋙ snd T) j ≫ colimitInr D =
              T.η.app (D.obj j).X ≫ (T : C ⥤ C).map (colimit.ι (D ⋙ fst T) j) ≫ (colimitPt D).a
            rw [map_ι_fst_comp_colimitPt_a, PreAlg.unit_assoc]
          comm_a := (map_ι_fst_comp_colimitPt_a D j).symm }
      naturality j k f := by
        ext
        · simpa using colimit.w (D ⋙ fst T) f
        · have hw := colimit.w (D ⋙ snd T) f
          dsimp at hw ⊢
          rw [Category.comp_id, reassoc_of% hw] }

/-- `colimitCocone D` is a colimit cocone in `PreAlg T`. -/
@[expose]
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone D) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  { desc s :=
      let uDesc : colimit (D ⋙ fst T) ⟶ s.pt.X := colimit.desc (D ⋙ fst T) ((fst T).mapCocone s)
      let v₀ : colimit (D ⋙ snd T) ⟶ s.pt.Y := colimit.desc (D ⋙ snd T) ((snd T).mapCocone s)
      have hpush : colimitLeftMap D ≫ (T : C ⥤ C).map uDesc ≫ s.pt.a =
          colimitRightMap D ≫ v₀ := by
        apply Sigma.hom_ext
        intro j
        dsimp [colimitLeftMap, colimitRightMap, uDesc, v₀]
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc,
          ← Functor.map_comp_assoc, colimit.ι_desc, colimit.ι_desc]
        exact (s.ι.app j).comm_a.symm
      { u := uDesc
        v := pushout.desc ((T : C ⥤ C).map uDesc ≫ s.pt.a) v₀ hpush
        comm_i := by
          change (T.η.app (colimit (D ⋙ fst T)) ≫
              pushout.inl (colimitLeftMap D) (colimitRightMap D)) ≫
              pushout.desc ((T : C ⥤ C).map uDesc ≫ s.pt.a) v₀ hpush = uDesc ≫ s.pt.i
          rw [Category.assoc, pushout.inl_desc]
          have hnat := T.η.naturality uDesc
          dsimp at hnat
          rw [← reassoc_of% hnat, s.pt.unit]
        comm_a := pushout.inl_desc _ _ _ }
    fac s j := by
      ext
      · exact colimit.ι_desc ((fst T).mapCocone s) j
      · change (colimit.ι (D ⋙ snd T) j ≫ colimitInr D) ≫ _ = (s.ι.app j).v
        dsimp [colimitInr]
        rw [Category.assoc, pushout.inr_desc]
        exact colimit.ι_desc ((snd T).mapCocone s) j
    uniq s m hm := by
      ext
      · exact colimit.hom_ext fun j ↦ by simpa using congr($(hm j).u)
      · change m.v = pushout.desc _ _ _
        apply pushout.hom_ext
        · have hu : m.u = colimit.desc (D ⋙ fst T) ((fst T).mapCocone s) :=
            colimit.hom_ext fun j ↦ by simpa using congr($(hm j).u)
          rw [pushout.inl_desc, ← hu]
          exact m.comm_a
        · rw [pushout.inr_desc]
          refine colimit.hom_ext fun j ↦ ?_
          have hv := congr($(hm j).v)
          dsimp [colimitCocone, colimitInr] at hv
          rw [Category.assoc] at hv
          exact hv.trans (colimit.ι_desc ((snd T).mapCocone s) j).symm }

end Construction

/-- `PreAlg T` has all colimits of size `{w, w}` whenever `C` does, with no accessibility hypothesis
on `T`. -/
instance instHasColimitsOfSize (T : Monad C) [HasColimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} (PreAlg T) where
  has_colimits_of_shape _ _ :=
    { has_colimit D := ⟨⟨⟨colimitCocone D, isColimitColimitCocone D⟩⟩⟩ }

/-- `PreAlg.fst T` preserves all colimits of size `{w, w}`. -/
noncomputable instance instPreservesColimitsOfSizeFst (T : Monad C) [HasColimitsOfSize.{w, w} C] :
    PreservesColimitsOfSize.{w, w} (fst T) where
  preservesColimitsOfShape {J _} :=
    { preservesColimit {D} :=
        preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone D)
          (IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ fst T))
            (Cocone.ext (Iso.refl _) (fun _ ↦ by dsimp; rw [Category.comp_id]))) }

end Colimits

section Successor

variable {T : Monad C} [HasCoequalizers C]

/-- One-step successor of `P : PreAlg T`, coequalizing `T.map P.a` and
`T.μ.app P.X ≫ P.a ≫ T.η.app P.Y` so as to enforce one step of Eilenberg–Moore associativity. -/
@[expose, simps!, implicit_reducible]
noncomputable def succObj (P : PreAlg T) : PreAlg T :=
  let π := coequalizer.π ((T : C ⥤ C).map P.a) (T.μ.app P.X ≫ P.a ≫ T.η.app P.Y)
  { X := P.Y
    Y := coequalizer ((T : C ⥤ C).map P.a) (T.μ.app P.X ≫ P.a ≫ T.η.app P.Y)
    i := T.η.app P.Y ≫ π
    a := π
    unit := rfl }

/-- Coequalizer identity `(T : C ⥤ C).map P.a ≫ (succObj P).a = T.μ.app P.X ≫ P.a ≫ (succObj P).i`
for `succObj P`. -/
@[reassoc]
lemma succObj_condition (P : PreAlg T) :
    (T : C ⥤ C).map P.a ≫ (succObj P).a = T.μ.app P.X ≫ P.a ≫ (succObj P).i := by
  simpa [succObj] using
    coequalizer.condition ((T : C ⥤ C).map P.a) (T.μ.app P.X ≫ P.a ≫ T.η.app P.Y)

/-- Canonical successor morphism `P ⟶ succObj P` in `PreAlg T`. -/
@[expose, simps]
noncomputable def toSuccHom (P : PreAlg T) : P ⟶ succObj P where
  u := P.i
  v := (succObj P).i
  comm_i := rfl
  comm_a :=
    (show (T : C ⥤ C).map P.i ≫ (succObj P).a = P.a ≫ (succObj P).i by
      rw [← P.unit, Functor.map_comp_assoc, succObj_condition, Monad.right_unit_assoc]).symm

/-- `toSuccHom P : P ⟶ succObj P` is left orthogonal to every Eilenberg–Moore `T`-algebra. -/
lemma isLocal_ofAlgebra_toSuccHom (P : PreAlg T) :
    (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal (toSuccHom P) := by
  rintro _ ⟨W⟩
  refine ⟨fun g₁ g₂ h ↦ ?_, fun f ↦ ?_⟩
  · have hv : (succObj P).i ≫ g₁.v = (succObj P).i ≫ g₂.v := congr($(h).v)
    have hg₁ : g₁.u = (succObj P).i ≫ g₁.v := by simpa using g₁.comm_i.symm
    have hg₂ : g₂.u = (succObj P).i ≫ g₂.v := by simpa using g₂.comm_i.symm
    have hu_eq : g₁.u = g₂.u := hg₁.trans (hv.trans hg₂.symm)
    ext
    · exact hu_eq
    · apply coequalizer.hom_ext
      change (succObj P).a ≫ g₁.v = (succObj P).a ≫ g₂.v
      rw [g₁.comm_a, g₂.comm_a, hu_eq]
  · have hf_v : f.u = P.i ≫ f.v := by simp
    have hf_a : P.a ≫ f.v = (T : C ⥤ C).map f.u ≫ W.a := f.comm_a
    have hcoeq : (T : C ⥤ C).map P.a ≫ ((T : C ⥤ C).map f.v ≫ W.a) =
        (T.μ.app P.X ≫ P.a ≫ T.η.app P.Y) ≫ ((T : C ⥤ C).map f.v ≫ W.a) := by
      have hμ := T.μ.naturality f.u
      have hη := T.η.naturality (f.v : P.Y ⟶ W.A)
      dsimp at hμ hη
      calc
        (T : C ⥤ C).map P.a ≫ ((T : C ⥤ C).map f.v ≫ W.a)
            = (T : C ⥤ C).map ((T : C ⥤ C).map f.u) ≫ (T : C ⥤ C).map W.a ≫ W.a := by
              rw [← Functor.map_comp_assoc, hf_a, Functor.map_comp_assoc]
        _ = T.μ.app P.X ≫ P.a ≫ f.v := by
              rw [← W.assoc, reassoc_of% hμ, ← hf_a]
        _ = (T.μ.app P.X ≫ P.a ≫ T.η.app P.Y) ≫ ((T : C ⥤ C).map f.v ≫ W.a) := by
              have hunit : f.v = f.v ≫ T.η.app W.A ≫ W.a := by simp [W.unit]
              conv_lhs => rw [hunit]
              simp only [Category.assoc]
              rw [reassoc_of% hη]
    let q : (succObj P).Y ⟶ W.A := coequalizer.desc ((T : C ⥤ C).map f.v ≫ W.a) hcoeq
    have hπq : (succObj P).a ≫ q = (T : C ⥤ C).map f.v ≫ W.a :=
      coequalizer.π_desc ((T : C ⥤ C).map f.v ≫ W.a) hcoeq
    have hiq : (succObj P).i ≫ q = f.v := by
      have hη := T.η.naturality (f.v : P.Y ⟶ W.A)
      dsimp at hη
      change (T.η.app P.Y ≫ (succObj P).a) ≫ q = f.v
      rw [Category.assoc, hπq, ← reassoc_of% hη, W.unit, Category.comp_id]
    refine ⟨{ u := f.v, v := q, comm_i := by simpa using hiq, comm_a := hπq }, ?_⟩
    ext
    · exact hf_v.symm
    · exact hiq

/-- Successor structure on `PreAlg T` seeded at `P₀` with successor map `toSuccHom`. -/
@[expose]
noncomputable def succStruct (P₀ : PreAlg T) : SuccStruct (PreAlg T) where
  X₀ := P₀
  succ := succObj
  toSucc := toSuccHom

end Successor

section Reflection

section ChainLemmas

variable {T : Monad C} [HasColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]

@[instance_reducible]
private noncomputable def ordOrderBot : OrderBot κ.ord.ToType :=
  have _ : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  WellFoundedLT.toOrderBot κ.ord.ToType

attribute [local instance] ordOrderBot

private lemma not_isMax_ord (j : κ.ord.ToType) : ¬ IsMax j := by
  have := Cardinal.noMaxOrder (Fact.elim inferInstance : κ.IsRegular).aleph0_le
  exact not_isMax j

section FixedSeed

variable (P₀ : PreAlg T)

private noncomputable def iterChain : κ.ord.ToType ⥤ PreAlg T :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (succStruct P₀).iterationFunctor κ.ord.ToType

private instance instIsWellOrderContinuousIterChain : (iterChain κ P₀).IsWellOrderContinuous :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  inferInstanceAs ((succStruct P₀).iterationFunctor κ.ord.ToType).IsWellOrderContinuous

private noncomputable def iterChainObjSuccIso (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (iterChain κ P₀).obj (Order.succ j) ≅ succObj ((iterChain κ P₀).obj j) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (succStruct P₀).iterationFunctorObjSuccIso j (not_isMax_ord κ j)

private lemma iterChain_map_succ (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (iterChain κ P₀).map (homOfLE (Order.le_succ j)) =
      toSuccHom ((iterChain κ P₀).obj j) ≫ (iterChainObjSuccIso κ P₀ j).inv :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (succStruct P₀).iterationFunctor_map_succ j (not_isMax_ord κ j)

private noncomputable abbrev iterLimit : PreAlg T :=
  colimitPt (iterChain κ P₀)

private noncomputable abbrev iterLimitCocone : Cocone (iterChain κ P₀) :=
  colimitCocone (iterChain κ P₀)

private noncomputable def toIterLimit : P₀ ⟶ iterLimit κ P₀ :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  ((succStruct P₀).iterationFunctorObjBotIso κ.ord.ToType).inv ≫
    (iterLimitCocone κ P₀).ι.app ⊥

private noncomputable def transfiniteCompositionToIterLimit :
    (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal.TransfiniteCompositionOfShape κ.ord.ToType
      (toIterLimit κ P₀) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  { isoBot := (succStruct P₀).iterationFunctorObjBotIso κ.ord.ToType
    F := iterChain κ P₀
    incl := (iterLimitCocone κ P₀).ι
    isColimit := isColimitColimitCocone (iterChain κ P₀)
    map_mem j _ := by
      have hfac : (iterChain κ P₀).map (homOfLE (Order.le_succ j)) =
          toSuccHom ((iterChain κ P₀).obj j) ≫ (iterChainObjSuccIso κ P₀ j).inv :=
        iterChain_map_succ κ P₀ j
      rw [hfac]
      exact (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal.comp_mem _ _
        (isLocal_ofAlgebra_toSuccHom ((iterChain κ P₀).obj j))
        (ObjectProperty.isLocal_of_isIso _ _) }

private lemma isLocal_ofAlgebra_toIterLimit :
    (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal (toIterLimit κ P₀) :=
  (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal.transfiniteCompositionsOfShape_le κ.ord.ToType _
    ⟨transfiniteCompositionToIterLimit κ P₀⟩

private lemma iterChain_snd_comp_succ_ι {j k : κ.ord.ToType} (hjk : j ≤ k) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    ((iterChain κ P₀).map (homOfLE hjk)).v ≫
      (iterChainObjSuccIso κ P₀ k).inv.u ≫
      colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ k) =
    (iterChainObjSuccIso κ P₀ j).inv.u ≫
      colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  obtain hlt | rfl := hjk.lt_or_eq
  · have hle_sj : Order.succ j ≤ k := Order.succ_le_of_lt hlt
    have hcomp_jk : (homOfLE hjk : j ⟶ k) =
        (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) ≫
          (homOfLE hle_sj : Order.succ j ⟶ k) :=
      Subsingleton.elim _ _
    have hcomp_sk : (homOfLE (hle_sj.trans (Order.le_succ k)) : Order.succ j ⟶ Order.succ k) =
        (homOfLE hle_sj : Order.succ j ⟶ k) ≫ (homOfLE (Order.le_succ k) : k ⟶ Order.succ k) :=
      Subsingleton.elim _ _
    have hv_j : ((iterChain κ P₀).map (homOfLE (Order.le_succ j))).v =
        (iterChainObjSuccIso κ P₀ j).inv.u ≫ ((iterChain κ P₀).obj (Order.succ j)).i := by
      have hm := congr($(iterChain_map_succ κ P₀ j).v)
      dsimp at hm
      exact hm.trans (iterChainObjSuccIso κ P₀ j).inv.comm_i
    have hu_k : ((iterChain κ P₀).map (homOfLE (Order.le_succ k))).u =
        ((iterChain κ P₀).obj k).i ≫ (iterChainObjSuccIso κ P₀ k).inv.u :=
      congr($(iterChain_map_succ κ P₀ k).u)
    have hw := colimit.w (iterChain κ P₀ ⋙ fst T) (homOfLE (hle_sj.trans (Order.le_succ k)))
    dsimp at hw
    calc
      ((iterChain κ P₀).map (homOfLE hjk)).v ≫
          (iterChainObjSuccIso κ P₀ k).inv.u ≫
          colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ k)
        = (iterChainObjSuccIso κ P₀ j).inv.u ≫ ((iterChain κ P₀).obj (Order.succ j)).i ≫
            ((iterChain κ P₀).map (homOfLE hle_sj)).v ≫
            (iterChainObjSuccIso κ P₀ k).inv.u ≫
            colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ k) := by
          rw [hcomp_jk, Functor.map_comp, comp_v, Category.assoc, hv_j, Category.assoc]
      _ = (iterChainObjSuccIso κ P₀ j).inv.u ≫
            ((iterChain κ P₀).map (homOfLE hle_sj)).u ≫ ((iterChain κ P₀).obj k).i ≫
            (iterChainObjSuccIso κ P₀ k).inv.u ≫
            colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ k) := by
          rw [Hom.comm_i_assoc]
      _ = (iterChainObjSuccIso κ P₀ j).inv.u ≫
            ((iterChain κ P₀).map (homOfLE (hle_sj.trans (Order.le_succ k)))).u ≫
            colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ k) := by
          rw [hcomp_sk, Functor.map_comp, comp_u, Category.assoc, hu_k, Category.assoc]
      _ = (iterChainObjSuccIso κ P₀ j).inv.u ≫
            colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) := by
          rw [hw]
  · have hid : (homOfLE hjk : j ⟶ j) = 𝟙 j := Subsingleton.elim _ _
    rw [hid, Functor.map_id, id_v, Category.id_comp]

private noncomputable def colimFstToSnd :
    colimit (iterChain κ P₀ ⋙ fst T) ⟶ colimit (iterChain κ P₀ ⋙ snd T) :=
  colimMap (Functor.whiskerLeft (iterChain κ P₀) (natTransI T))

private noncomputable def colimSndToFst :
    colimit (iterChain κ P₀ ⋙ snd T) ⟶ colimit (iterChain κ P₀ ⋙ fst T) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  colimit.desc (iterChain κ P₀ ⋙ snd T)
    { pt := colimit (iterChain κ P₀ ⋙ fst T)
      ι :=
        { app j :=
            (iterChainObjSuccIso κ P₀ j).inv.u ≫
              colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j)
          naturality j k f := by
            have hle : j ≤ k := leOfHom f
            have hf : f = homOfLE hle := Subsingleton.elim _ _
            dsimp
            rw [Category.comp_id, hf]
            exact iterChain_snd_comp_succ_ι κ P₀ hle } }

@[reassoc]
private lemma ι_colimSndToFst (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    colimit.ι (iterChain κ P₀ ⋙ snd T) j ≫ colimSndToFst κ P₀ =
      (iterChainObjSuccIso κ P₀ j).inv.u ≫
        colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) :=
  colimit.ι_desc _ j

private noncomputable def colimFstIsoSnd :
    colimit (iterChain κ P₀ ⋙ fst T) ≅ colimit (iterChain κ P₀ ⋙ snd T) where
  hom := colimFstToSnd κ P₀
  inv := colimSndToFst κ P₀
  hom_inv_id := by
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    refine colimit.hom_ext fun j ↦ ?_
    rw [Category.comp_id, ← Category.assoc]
    dsimp [colimFstToSnd]
    rw [ι_colimMap, Functor.whiskerLeft_app, natTransI_app, Category.assoc, ι_colimSndToFst]
    have hmap : ((iterChain κ P₀).map (homOfLE (Order.le_succ j))).u =
        ((iterChain κ P₀).obj j).i ≫ (iterChainObjSuccIso κ P₀ j).inv.u :=
      congr($(iterChain_map_succ κ P₀ j).u)
    have hw := colimit.w (iterChain κ P₀ ⋙ fst T) (homOfLE (Order.le_succ j))
    dsimp at hw ⊢
    rw [← reassoc_of% hmap, hw]
  inv_hom_id := by
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    refine colimit.hom_ext fun j ↦ ?_
    rw [Category.comp_id, ← Category.assoc, ι_colimSndToFst, Category.assoc]
    dsimp [colimFstToSnd]
    rw [ι_colimMap, Functor.whiskerLeft_app, natTransI_app]
    have hmap : ((iterChain κ P₀).map (homOfLE (Order.le_succ j))).v =
        (succObj ((iterChain κ P₀).obj j)).i ≫ (iterChainObjSuccIso κ P₀ j).inv.v :=
      congr($(iterChain_map_succ κ P₀ j).v)
    have hcomm_iso :
        (succObj ((iterChain κ P₀).obj j)).i ≫ (iterChainObjSuccIso κ P₀ j).inv.v =
          (iterChainObjSuccIso κ P₀ j).inv.u ≫ ((iterChain κ P₀).obj (Order.succ j)).i :=
      (iterChainObjSuccIso κ P₀ j).inv.comm_i
    have hw := colimit.w (iterChain κ P₀ ⋙ snd T) (homOfLE (Order.le_succ j))
    dsimp at hw ⊢
    rw [← reassoc_of% hcomm_iso, ← reassoc_of% hmap, hw]

private lemma colimFstToSnd_comp_colimitInr :
    colimFstToSnd κ P₀ ≫ colimitInr (iterChain κ P₀) = (iterLimit κ P₀).i := by
  refine colimit.hom_ext fun j ↦ ?_
  dsimp [colimFstToSnd]
  rw [ι_colimMap_assoc, Functor.whiskerLeft_app, natTransI_app]
  exact ((iterLimitCocone κ P₀).ι.app j).comm_i

section AccessibleConvergence

variable [(T : C ⥤ C).IsCardinalAccessible κ]

private noncomputable def inducedActionToColimSnd :
    (T : C ⥤ C).obj (iterLimit κ P₀).X ⟶ colimit (iterChain κ P₀ ⋙ snd T) :=
  let _ := (T : C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ κ.ord.ToType
  (isColimitOfPreserves (T : C ⥤ C) (colimit.isColimit (iterChain κ P₀ ⋙ fst T))).desc
    { pt := colimit (iterChain κ P₀ ⋙ snd T)
      ι := Functor.whiskerLeft (iterChain κ P₀) (natTransA T) ≫
        (colimit.cocone (iterChain κ P₀ ⋙ snd T)).ι }

@[reassoc]
private lemma map_ι_comp_inducedActionToColimSnd (j : κ.ord.ToType) :
    (T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j) ≫
      inducedActionToColimSnd κ P₀ =
    ((iterChain κ P₀).obj j).a ≫ colimit.ι (iterChain κ P₀ ⋙ snd T) j := by
  let _ := (T : C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ κ.ord.ToType
  exact (isColimitOfPreserves (T : C ⥤ C) (colimit.isColimit (iterChain κ P₀ ⋙ fst T))).fac _ j

@[reassoc]
private lemma inducedActionToColimSnd_comp_colimitInr :
    inducedActionToColimSnd κ P₀ ≫ colimitInr (iterChain κ P₀) =
      (iterLimit κ P₀).a := by
  let _ := (T : C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ κ.ord.ToType
  refine (isColimitOfPreserves (T : C ⥤ C)
    (colimit.isColimit (iterChain κ P₀ ⋙ fst T))).hom_ext fun j ↦ ?_
  change (T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j) ≫
      inducedActionToColimSnd κ P₀ ≫ colimitInr (iterChain κ P₀) =
    (T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j) ≫ (colimitPt (iterChain κ P₀)).a
  rw [map_ι_comp_inducedActionToColimSnd_assoc, map_ι_fst_comp_colimitPt_a]

private noncomputable def colimitInrInv :
    (iterLimit κ P₀).Y ⟶ colimit (iterChain κ P₀ ⋙ snd T) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  pushout.desc (inducedActionToColimSnd κ P₀) (𝟙 (colimit (iterChain κ P₀ ⋙ snd T))) (by
    apply Sigma.hom_ext
    intro j
    dsimp [colimitLeftMap, colimitRightMap]
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.comp_id,
      map_ι_comp_inducedActionToColimSnd])

private noncomputable def colimitInrIso :
    colimit (iterChain κ P₀ ⋙ snd T) ≅ (iterLimit κ P₀).Y where
  hom := colimitInr (iterChain κ P₀)
  inv := colimitInrInv κ P₀
  hom_inv_id := by
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    exact pushout.inr_desc _ _ _
  inv_hom_id := by
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    dsimp [iterLimit, colimitPt]
    apply pushout.hom_ext
    · rw [Category.comp_id, ← Category.assoc]
      dsimp [colimitInrInv, colimitInr]
      rw [pushout.inl_desc]
      exact inducedActionToColimSnd_comp_colimitInr κ P₀
    · rw [Category.comp_id, ← Category.assoc]
      dsimp [colimitInrInv, colimitInr]
      rw [pushout.inr_desc, Category.id_comp]

private noncomputable def iterLimitIIso : (iterLimit κ P₀).X ≅ (iterLimit κ P₀).Y :=
  (colimFstIsoSnd κ P₀).trans (colimitInrIso κ P₀)

private lemma iterLimitIIso_hom : (iterLimitIIso κ P₀).hom = (iterLimit κ P₀).i :=
  colimFstToSnd_comp_colimitInr κ P₀

@[reassoc]
private lemma map_ι_comp_iterLimit_a_inv (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j) ≫
      (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv =
    ((iterChain κ P₀).obj j).a ≫
      (iterChainObjSuccIso κ P₀ j).inv.u ≫
      colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  rw [← Category.assoc, map_ι_fst_comp_colimitPt_a]
  have hinr : (iterLimitIIso κ P₀).inv = colimitInrInv κ P₀ ≫ colimSndToFst κ P₀ := rfl
  have hid : colimitInr (iterChain κ P₀) ≫ colimitInrInv κ P₀ = 𝟙 _ :=
    (colimitInrIso κ P₀).hom_inv_id
  rw [hinr]
  simp only [Category.assoc]
  rw [reassoc_of% hid]
  exact congrArg (((iterChain κ P₀).obj j).a ≫ ·) (ι_colimSndToFst κ P₀ j)

@[simps, implicit_reducible]
private noncomputable def reflectAlgebra : T.Algebra where
  A := (iterLimit κ P₀).X
  a := (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv
  unit := by
    rw [← Category.assoc, (iterLimit κ P₀).unit, ← iterLimitIIso_hom]
    exact (iterLimitIIso κ P₀).hom_inv_id
  assoc := by
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    let _ := ((T : C ⥤ C) ⋙ (T : C ⥤ C)).preservesColimitsOfShape_of_isCardinalAccessible
      κ κ.ord.ToType
    refine (isColimitOfPreserves ((T : C ⥤ C) ⋙ (T : C ⥤ C))
      (colimit.isColimit (iterChain κ P₀ ⋙ fst T))).hom_ext fun j ↦ ?_
    change (T : C ⥤ C).map ((T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j)) ≫
        T.μ.app (iterLimit κ P₀).X ≫ (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv =
      (T : C ⥤ C).map ((T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j)) ≫
        (T : C ⥤ C).map ((iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv) ≫
        (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv
    let P_j := (iterChain κ P₀).obj j
    let P_sj := (iterChain κ P₀).obj (Order.succ j)
    let e_j := iterChainObjSuccIso κ P₀ j
    have hμ_nat :
        (T : C ⥤ C).map ((T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j)) ≫
          T.μ.app (iterLimit κ P₀).X =
        T.μ.app P_j.X ≫ (T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j) :=
      T.μ.naturality (colimit.ι (iterChain κ P₀ ⋙ fst T) j)
    have hlhs :
        (T : C ⥤ C).map ((T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j)) ≫
          T.μ.app (iterLimit κ P₀).X ≫ (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv =
        T.μ.app P_j.X ≫ P_j.a ≫ e_j.inv.u ≫
          colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) := by
      rw [reassoc_of% hμ_nat, map_ι_comp_iterLimit_a_inv]
    have hrhs :
        (T : C ⥤ C).map ((T : C ⥤ C).map (colimit.ι (iterChain κ P₀ ⋙ fst T) j)) ≫
          (T : C ⥤ C).map ((iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv) ≫
          (iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv =
        (T : C ⥤ C).map P_j.a ≫ (succObj P_j).a ≫ e_j.inv.v ≫
          (iterChainObjSuccIso κ P₀ (Order.succ j)).inv.u ≫
          colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ (Order.succ j)) := by
      rw [← Functor.map_comp_assoc, map_ι_comp_iterLimit_a_inv]
      simp only [Functor.map_comp, Category.assoc]
      rw [map_ι_comp_iterLimit_a_inv]
      have he_a : (T : C ⥤ C).map e_j.inv.u ≫ P_sj.a = (succObj P_j).a ≫ e_j.inv.v :=
        e_j.inv.comm_a.symm
      rw [reassoc_of% he_a]
    rw [hlhs, hrhs, succObj_condition_assoc]
    have he_i : (succObj P_j).i ≫ e_j.inv.v = e_j.inv.u ≫ P_sj.i := e_j.inv.comm_i
    have hmap_sj : ((iterChain κ P₀).map (homOfLE (Order.le_succ (Order.succ j)))).u =
        P_sj.i ≫ (iterChainObjSuccIso κ P₀ (Order.succ j)).inv.u :=
      congr($(iterChain_map_succ κ P₀ (Order.succ j)).u)
    have hw_sj : ((iterChain κ P₀).map (homOfLE (Order.le_succ (Order.succ j)))).u ≫
        colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ (Order.succ j)) =
      colimit.ι (iterChain κ P₀ ⋙ fst T) (Order.succ j) :=
      colimit.w (iterChain κ P₀ ⋙ fst T) (homOfLE (Order.le_succ (Order.succ j)))
    rw [reassoc_of% he_i, ← reassoc_of% hmap_sj, hw_sj]

private noncomputable def ofAlgebraReflectIso :
    (ofAlgebra T).obj (reflectAlgebra κ P₀) ≅ iterLimit κ P₀ :=
  isoMk (Iso.refl (iterLimit κ P₀).X) (iterLimitIIso κ P₀)
    (by
      change 𝟙 (iterLimit κ P₀).X ≫ (iterLimitIIso κ P₀).hom =
        𝟙 (iterLimit κ P₀).X ≫ (iterLimit κ P₀).i
      rw [Category.id_comp, Category.id_comp]
      exact iterLimitIIso_hom κ P₀)
    (by
      change ((iterLimit κ P₀).a ≫ (iterLimitIIso κ P₀).inv) ≫ (iterLimitIIso κ P₀).hom =
        (T : C ⥤ C).map (𝟙 (iterLimit κ P₀).X) ≫ (iterLimit κ P₀).a
      rw [Functor.map_id, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])

private noncomputable def corepresentableByReflectAlgebra :
    (ofAlgebra T ⋙ coyoneda.obj (op P₀)).CorepresentableBy (reflectAlgebra κ P₀) := by
  have hloc : (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal
      (toIterLimit κ P₀ ≫ (ofAlgebraReflectIso κ P₀).inv) :=
    (ObjectProperty.ofObj (ofAlgebra T).obj).isLocal.comp_mem _ _
      (isLocal_ofAlgebra_toIterLimit κ P₀)
      (ObjectProperty.isLocal_of_isIso _ _)
  let η : P₀ ⟶ (ofAlgebra T).obj (reflectAlgebra κ P₀) :=
    toIterLimit κ P₀ ≫ (ofAlgebraReflectIso κ P₀).inv
  exact
    { homEquiv {W} :=
        (fullyFaithfulOfAlgebra T).homEquiv.trans
          (Equiv.ofBijective (fun g ↦ η ≫ g) (hloc _ ⟨W⟩))
      homEquiv_comp {W₁ W₂} f g := by
        change η ≫ (ofAlgebra T).map (g ≫ f) =
          (η ≫ (ofAlgebra T).map g) ≫ (ofAlgebra T).map f
        rw [(ofAlgebra T).map_comp, ← Category.assoc] }

end AccessibleConvergence

end FixedSeed

end ChainLemmas

@[instance_reducible]
private noncomputable def reflectiveOfAlgebra {T : Monad C} [HasColimitsOfSize.{w, w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [(T : C ⥤ C).IsCardinalAccessible κ] :
    Reflective (ofAlgebra T) :=
  let e (P₀ : PreAlg T) (W : T.Algebra) :
      (reflectAlgebra κ P₀ ⟶ W) ≃ (P₀ ⟶ (ofAlgebra T).obj W) :=
    (corepresentableByReflectAlgebra κ P₀).homEquiv
  have he (P₀ : PreAlg T) (W₁ W₂ : T.Algebra) (g : W₁ ⟶ W₂) (h : reflectAlgebra κ P₀ ⟶ W₁) :
      e P₀ W₂ (h ≫ g) = e P₀ W₁ h ≫ (ofAlgebra T).map g :=
    (corepresentableByReflectAlgebra κ P₀).homEquiv_comp g h
  { L := Adjunction.leftAdjointOfEquiv e he
    adj := Adjunction.adjunctionOfEquivLeft e he }

end Reflection

end PreAlg

end PreAlg

/-- **Kelly's Transfinite Cocompleteness Theorem for Accessible Monads**: if `C` has all colimits of
size `{w, w}` and `T : Monad C` is `κ`-accessible for a regular cardinal `κ : Cardinal.{w}`, then
the Eilenberg–Moore category `T.Algebra` has all colimits of size `{w, w}`. -/
theorem hasColimitsOfSize_algebra {C : Type u} [Category.{v} C] (T : Monad C)
    [HasColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [(T : C ⥤ C).IsCardinalAccessible κ] :
    HasColimitsOfSize.{w, w} T.Algebra := by
  let _ : Reflective (PreAlg.ofAlgebra T) := PreAlg.reflectiveOfAlgebra κ
  exact hasColimits_of_reflective (PreAlg.ofAlgebra T)

/-- When `C` has colimits of size `{w, w}` and `T : Monad C` is `κ`-accessible, the Eilenberg–Moore
forgetful functor `T.forget : T.Algebra ⥤ C` is `κ`-accessible. -/
theorem isCardinalAccessible_forget {C : Type u} [Category.{v} C] (T : Monad C)
    [HasColimitsOfSize.{w, w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [(T : C ⥤ C).IsCardinalAccessible κ] :
    T.forget.IsCardinalAccessible κ where
  preservesColimitOfShape {J _ _} := by
    let _ := (T : C ⥤ C).preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape T.forget

/-- The free-algebra functor `T.free : C ⥤ T.Algebra` sends any strong generator `P` of `C` to a
strong generator `P.strictMap T.free` of `T.Algebra`. -/
theorem isStrongGenerator_strictMap_free {C : Type u} [Category.{v} C] (T : Monad C)
    {P : ObjectProperty C} (hP : P.IsStrongGenerator) :
    (P.strictMap T.free).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨hP.isSeparating.strictMap_leftAdjoint T.adj, fun A B i _ hi ↦ ?_⟩
  have _ := T.adj.isRightAdjoint
  have _ : IsIso (T.forget.map i) := by
    refine hP.isIso_of_mono (T.forget.map i) fun G hG g ↦ ?_
    obtain ⟨φ, hφ⟩ := hi (T.free.obj G) (P.strictMap_obj T.free hG) ((T.adj.homEquiv G B).symm g)
    dsimp only at hφ
    refine ⟨T.adj.homEquiv G A φ, ?_⟩
    change T.adj.homEquiv G A φ ≫ T.forget.map i = g
    rw [← T.adj.homEquiv_naturality_right φ i, hφ, Equiv.apply_symm_apply]
  exact isIso_of_reflects_iso i T.forget

/-- If `C` is locally `κ`-presentable (`κ : Cardinal.{w}` regular) and `T : Monad C` is
`κ`-accessible, then the Eilenberg–Moore category `T.Algebra` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_algebra {C : Type u} [Category.{v} C] (T : Monad C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [(T : C ⥤ C).IsCardinalAccessible κ] :
    IsCardinalLocallyPresentable T.Algebra κ := by
  have _ : HasColimitsOfSize.{w, w} T.Algebra := hasColimitsOfSize_algebra T κ
  have _ : LocallySmall.{w} T.Algebra := locallySmall_of_faithful T.forget
  have _ : T.forget.IsCardinalAccessible κ := isCardinalAccessible_forget T κ
  obtain ⟨P, _, hP₁, hP₂⟩ := (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).mp
    inferInstance
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨P.strictMap T.free, inferInstance, isStrongGenerator_strictMap_free T hP₁, ?_⟩
  rintro _ ⟨G, hG⟩
  have hG' : IsCardinalPresentable G κ := by simpa [isCardinalPresentable_iff] using hP₂ G hG
  simpa [isCardinalPresentable_iff] using T.adj.isCardinalPresentable_leftAdjoint_obj κ G

/-- If `C` is locally presentable relative to universe `w` and `T : Monad C` is `w`-accessible,
then the Eilenberg–Moore category `T.Algebra` is locally presentable relative to `w`. -/
theorem isLocallyPresentable_algebra {C : Type u} [Category.{v} C] (T : Monad C)
    [IsLocallyPresentable.{w} C] [(T : C ⥤ C).IsAccessible.{w}] :
    IsLocallyPresentable.{w} T.Algebra := by
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := (T : C ⥤ C))
  have _ : Fact (κ₁ ⊔ κ₂).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  have _ : IsCardinalLocallyPresentable C (κ₁ ⊔ κ₂) :=
    IsCardinalLocallyPresentable.of_le C (le_sup_left : κ₁ ≤ κ₁ ⊔ κ₂)
  have _ : (T : C ⥤ C).IsCardinalAccessible (κ₁ ⊔ κ₂) :=
    Functor.isCardinalAccessible_of_le (T : C ⥤ C) (le_sup_right : κ₂ ≤ κ₁ ⊔ κ₂)
  exact ⟨κ₁ ⊔ κ₂, inferInstance, isCardinalLocallyPresentable_algebra T (κ₁ ⊔ κ₂)⟩

end Monad

section MonadicAndFunctor

/-- Transfer of local `κ`-presentability along a `κ`-accessible monadic right adjoint
`R : D ⥤ C`. -/
theorem isCardinalLocallyPresentable_of_monadicRightAdjoint
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (R : D ⥤ C) [MonadicRightAdjoint R]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [R.IsCardinalAccessible κ] :
    IsCardinalLocallyPresentable D κ := by
  let adj := monadicAdjunction R
  let _ : PreservesColimitsOfSize.{w, w} (monadicLeftAdjoint R) :=
    adj.leftAdjoint_preservesColimits
  have _ : (adj.toMonad : C ⥤ C).IsCardinalAccessible κ :=
    inferInstanceAs ((monadicLeftAdjoint R ⋙ R).IsCardinalAccessible κ)
  have _ : IsCardinalLocallyPresentable adj.toMonad.Algebra κ :=
    Monad.isCardinalLocallyPresentable_algebra adj.toMonad κ
  exact (Monad.comparison adj).asEquivalence.symm.isCardinalLocallyPresentable κ

/-- Transfer of local presentability along an accessible monadic right adjoint `R : D ⥤ C`. -/
theorem isLocallyPresentable_of_monadicRightAdjoint
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (R : D ⥤ C) [MonadicRightAdjoint R]
    [IsLocallyPresentable.{w} C] [R.IsAccessible.{w}] :
    IsLocallyPresentable.{w} D := by
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := R)
  have _ : Fact (κ₁ ⊔ κ₂).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  have _ : IsCardinalLocallyPresentable C (κ₁ ⊔ κ₂) :=
    IsCardinalLocallyPresentable.of_le C (le_sup_left : κ₁ ≤ κ₁ ⊔ κ₂)
  have _ : R.IsCardinalAccessible (κ₁ ⊔ κ₂) :=
    Functor.isCardinalAccessible_of_le R (le_sup_right : κ₂ ≤ κ₁ ⊔ κ₂)
  exact ⟨κ₁ ⊔ κ₂, inferInstance, isCardinalLocallyPresentable_of_monadicRightAdjoint R (κ₁ ⊔ κ₂)⟩

/-- For any locally `κ`-presentable category `A` with pullbacks and any `w`-small category `J`,
the covariant functor category `J ⥤ A` is locally `κ`-presentable.
Delegates to the unconditional `isCardinalLocallyPresentable_functor_of_small`. -/
theorem isCardinalLocallyPresentable_functor
    {A : Type u} [Category.{v} A] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable A κ] [_hP : HasPullbacks A]
    (J : Type w) [SmallCategory J] :
    IsCardinalLocallyPresentable (J ⥤ A) κ :=
  isCardinalLocallyPresentable_functor_of_small κ J

/-- For any locally `w`-presentable category `A` with pullbacks and any `w`-small category `J`,
the covariant functor category `J ⥤ A` is locally `w`-presentable.
Delegates to the unconditional `isLocallyPresentable_functor_of_small`. -/
theorem isLocallyPresentable_functor
    {A : Type u} [Category.{v} A]
    [IsLocallyPresentable.{w} A] [_hP : HasPullbacks A]
    (J : Type w) [SmallCategory J] :
    IsLocallyPresentable.{w} (J ⥤ A) :=
  isLocallyPresentable_functor_of_small J

end MonadicAndFunctor

section Witnesses

/-- Nontriviality witness for the Eilenberg–Moore category `(Monad.id (Type u)).Algebra`. -/
instance instNontrivialIdAlgebra : Nontrivial (Monad.id (Type u)).Algebra :=
  ⟨{ A := PEmpty, a := 𝟙 PEmpty }, { A := PUnit, a := 𝟙 PUnit }, fun h ↦ by
    have hA : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg Monad.Algebra.A h
    exact PEmpty.elim (hA.symm ▸ PUnit.unit)⟩

/-- Concrete witness: the Eilenberg–Moore category `(Monad.id (Type u)).Algebra` is locally
presentable relative to universe `u`. -/
theorem isLocallyPresentable_idAlgebra :
    IsLocallyPresentable.{u} (Monad.id (Type u)).Algebra := by
  have _ : ((Monad.id (Type u) : Monad (Type u)) : Type u ⥤ Type u).IsAccessible.{u} :=
    inferInstanceAs (𝟭 (Type u)).IsAccessible.{u}
  exact Monad.isLocallyPresentable_algebra (Monad.id (Type u))

/-- Nontriviality witness for the covariant functor category
`Discrete (ULift.{u} Bool) ⥤ Type u`. -/
instance instNontrivialBoolFunctor : Nontrivial (Discrete (ULift.{u} Bool) ⥤ Type u) :=
  ⟨(Functor.const (Discrete (ULift.{u} Bool))).obj PEmpty,
    (Functor.const (Discrete (ULift.{u} Bool))).obj PUnit,
    fun h ↦ by
      have hobj : PEmpty.{u + 1} = PUnit.{u + 1} :=
        congrArg (fun F : Discrete (ULift.{u} Bool) ⥤ Type u ↦ F.obj ⟨ULift.up false⟩) h
      exact PEmpty.elim (hobj.symm ▸ PUnit.unit)⟩

/-- Concrete witness: the covariant functor category `Discrete (ULift.{u} Bool) ⥤ Type u` is
locally `u`-presentable. -/
theorem isLocallyPresentable_boolFunctor :
    IsLocallyPresentable.{u} (Discrete (ULift.{u} Bool) ⥤ Type u) :=
  isLocallyPresentable_functor (Discrete (ULift.{u} Bool))

end Witnesses

end CategoryTheory

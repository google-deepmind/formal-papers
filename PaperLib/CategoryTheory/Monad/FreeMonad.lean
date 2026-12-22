/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration

import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Adámek's Initial Algebra Theorem and Algebraically Free Monads

We establish colimit creation in `Endofunctor.Coalgebra H`, prove Adámek's initial algebra theorem
via transfinite iteration of the coalgebraic successor structure on `Endofunctor.Coalgebra H`, and
construct Kelly's algebraically free monad `freeMonad F` for any accessible endofunctor `F` on a
locally presentable category (and more generally whenever each `(X ⨿ F -)` admits an initial
algebra), together with its universal fold recursion principle and a concrete separation example on
`Type 0`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `CategoryTheory.Endofunctor.Coalgebra.liftCocone`,
  `CategoryTheory.Endofunctor.Coalgebra.isColimitLiftCocone`,
  `CategoryTheory.Endofunctor.Coalgebra.createsColimitForget`,
  `CategoryTheory.Endofunctor.Coalgebra.colimitCocone`,
  `CategoryTheory.Endofunctor.Coalgebra.isColimitColimitCocone`: lifted colimit cocones and
  colimit creation for `Coalgebra.forget H`.
* `CategoryTheory.Endofunctor.adamekSuccStruct`, `CategoryTheory.Endofunctor.ordOrderBot`,
  `CategoryTheory.Endofunctor.adamekChain`, `CategoryTheory.Endofunctor.adamekInitialAlgebraStr`,
  `CategoryTheory.Endofunctor.adamekInitialAlgebra`,
  `CategoryTheory.Endofunctor.isInitialAdamekInitialAlgebra`: Adámek's coalgebraic transfinite
  iteration chain and resulting initial algebra.
* `CategoryTheory.Endofunctor.freeAlgEndofunctor`,
  `CategoryTheory.Endofunctor.algebraFreeAlgEndofunctorEquivStructuredArrow`: the shifted
  endofunctor `Y ↦ X ⨿ F.obj Y` and the equivalence between its algebras and
  `StructuredArrow X (Algebra.forget F)`.
* `CategoryTheory.Endofunctor.freeAlgFunctor`, `CategoryTheory.Endofunctor.freeAlgAdjunction`,
  `CategoryTheory.Endofunctor.freeMonad`, `CategoryTheory.Endofunctor.freeMonadIn`,
  `CategoryTheory.Endofunctor.freeMonadAlg`, `CategoryTheory.Endofunctor.isInitialFreeMonadAlg`,
  `CategoryTheory.Endofunctor.freeMonad.fold`: Kelly's free-algebra adjunction, algebraically free
  monad, and universal fold recursion principle.

## Main results

* `CategoryTheory.Endofunctor.Coalgebra.instCreatesColimitsOfShapeForget`,
  `CategoryTheory.Endofunctor.Coalgebra.instCreatesColimitsOfSizeForget`,
  `CategoryTheory.Endofunctor.Coalgebra.instHasColimitsOfShape`,
  `CategoryTheory.Endofunctor.Coalgebra.instHasColimitsOfSize`,
  `CategoryTheory.Endofunctor.Coalgebra.instPreservesColimitsOfShapeForget`,
  `CategoryTheory.Endofunctor.Coalgebra.instPreservesColimitsOfSizeForget`: creation, existence,
  and preservation of colimits in `Endofunctor.Coalgebra H`.
* `CategoryTheory.Endofunctor.isIso_adamekColimit_str`,
  `CategoryTheory.Endofunctor.hasInitial_algebra_of_isCardinalAccessible`,
  `CategoryTheory.Endofunctor.hasInitial_algebra_of_isAccessible`: Adámek's initial algebra theorem
  for `κ`-accessible and accessible endofunctors.
* `CategoryTheory.Endofunctor.preservesColimitsOfShape_freeAlgEndofunctor`,
  `CategoryTheory.Endofunctor.isCardinalAccessible_freeAlgEndofunctor`,
  `CategoryTheory.Endofunctor.isAccessible_freeAlgEndofunctor`: preservation of connected colimits
  and accessibility of `X ⨿ F -`.
* `CategoryTheory.Endofunctor.isRightAdjoint_algebraForget_of_hasInitial`,
  `CategoryTheory.Endofunctor.isRightAdjoint_algebraForget_of_isAccessible`,
  `CategoryTheory.Endofunctor.freeMonad.η_comp_fold`,
  `CategoryTheory.Endofunctor.freeMonad.in_comp_fold`,
  `CategoryTheory.Endofunctor.freeMonad.hom_ext`,
  `CategoryTheory.Endofunctor.freeMonad.map_eq_fold`,
  `CategoryTheory.Endofunctor.freeMonad.μ_eq_fold`,
  `CategoryTheory.Endofunctor.freeMonad_id_punit_nontrivial`: Kelly's algebraically free monad
  existence theorem, fold computation/uniqueness equations, and nontriviality on `Type 0`.

## References

* J. Adámek, *Free algebras and automata realizations in the language of categories*,
  Commentationes Mathematicae Universitatis Carolinae 15 (1974), no. 4, 589–602.
* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2.
* G. M. Kelly, *A unified treatment of transfinite constructions for free algebras, free monoids,
  colimits, associated sheaves, and so on*, Bulletin of the Australian Mathematical Society 22
  (1980), no. 1, 1–83, doi:10.1017/s0004972700006353.
* M. Barr, *Coequalizers and free triples*, Mathematische Zeitschrift 116 (1970), 307–322,
  doi:10.1007/bf01111838.
* H. Wolff, *Free monads and the orthogonal subcategory problem*, Journal of Pure and Applied
  Algebra 13 (1978), 233–242, doi:10.1016/0022-4049(78)90010-5.
* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications 51, Cambridge University Press, 1994.

## Tags

initial algebra, Adamek theorem, free monad, accessible endofunctor, locally presentable category,
coalgebra colimit
-/

public section

namespace CategoryTheory

open Limits Opposite SmallObject

universe w w' v u

namespace Endofunctor

section CoalgebraColimits

variable {C : Type u} [Category.{v} C] {H : C ⥤ C}

namespace Coalgebra

section Diagram

variable {J : Type w} [Category.{w'} J] (D : J ⥤ Coalgebra H)

/-- Lift of a colimit cocone `c` of `D ⋙ forget H` to a cocone of `D` in `Coalgebra H`. -/
@[expose, simps!, implicit_reducible]
noncomputable def liftCocone (c : Cocone (D ⋙ forget H)) (hc : IsColimit c) : Cocone D :=
  let cH : Cocone (D ⋙ forget H) :=
    { pt := H.obj c.pt
      ι :=
        { app j := (D.obj j).str ≫ H.map (c.ι.app j)
          naturality j k f := by
            let ιj : (D.obj j).V ⟶ c.pt := c.ι.app j
            let ιk : (D.obj k).V ⟶ c.pt := c.ι.app k
            have hw : (D.map f).f ≫ ιk = ιj := c.w f
            change (D.map f).f ≫ (D.obj k).str ≫ H.map ιk =
              ((D.obj j).str ≫ H.map ιj) ≫ 𝟙 (H.obj c.pt)
            rw [Category.comp_id, ← hw, Functor.map_comp, ← Category.assoc,
              (D.map f).h_assoc, Category.assoc] } }
  { pt := { V := c.pt, str := hc.desc cH }
    ι :=
      { app j := { f := c.ι.app j, h := (hc.fac cH j).symm }
        naturality j k f := Coalgebra.Hom.ext ((c.w f).trans (Category.comp_id _).symm) } }

/-- `liftCocone D c hc` is a colimit cocone in `Coalgebra H`. -/
@[expose]
noncomputable def isColimitLiftCocone (c : Cocone (D ⋙ forget H)) (hc : IsColimit c) :
    IsColimit (liftCocone D c hc) where
  desc s :=
    { f := hc.desc ((forget H).mapCocone s)
      h := hc.hom_ext fun j ↦ by
        let ιj : (D.obj j).V ⟶ c.pt := c.ι.app j
        let descS : c.pt ⟶ s.pt.V := hc.desc ((forget H).mapCocone s)
        have hfac1 : ιj ≫ (liftCocone D c hc).pt.str = (D.obj j).str ≫ H.map ιj := hc.fac _ j
        have hfac2 : ιj ≫ descS = (s.ι.app j).f := hc.fac ((forget H).mapCocone s) j
        change ιj ≫ (liftCocone D c hc).pt.str ≫ H.map descS = ιj ≫ descS ≫ s.pt.str
        rw [reassoc_of% hfac1, ← Functor.map_comp, hfac2, reassoc_of% hfac2]
        exact (s.ι.app j).h }
  fac s j := Coalgebra.ext (hc.fac ((forget H).mapCocone s) j)
  uniq s m hm := Coalgebra.ext <| hc.hom_ext fun j ↦
    (congr($(hm j).f)).trans (hc.fac ((forget H).mapCocone s) j).symm

/-- `Coalgebra.forget H` creates the colimit of any diagram `D : J ⥤ Coalgebra H`. -/
@[expose, instance_reducible]
noncomputable def createsColimitForget (D : J ⥤ Coalgebra H) :
    CreatesColimit D (forget H) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := liftCocone D c hc
      validLift := Cocone.ext (Iso.refl c.pt) (fun _ ↦ Category.comp_id _)
      makesColimit := isColimitLiftCocone D c hc }

/-- Colimit cocone for `D : J ⥤ Coalgebra H` lifted from the chosen colimit cocone of
`D ⋙ forget H` in `C`. -/
@[expose, simps!, implicit_reducible]
noncomputable def colimitCocone [HasColimit (D ⋙ forget H)] : Cocone D :=
  liftCocone D (colimit.cocone (D ⋙ forget H)) (colimit.isColimit (D ⋙ forget H))

/-- `colimitCocone D` is a colimit cocone in `Coalgebra H`. -/
@[expose]
noncomputable def isColimitColimitCocone [HasColimit (D ⋙ forget H)] :
    IsColimit (colimitCocone D) :=
  isColimitLiftCocone D (colimit.cocone (D ⋙ forget H)) (colimit.isColimit (D ⋙ forget H))

end Diagram

/-- `Coalgebra.forget H` creates colimits of every shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeForget (H : C ⥤ C)
    (J : Type w) [Category.{w'} J] : CreatesColimitsOfShape J (forget H) where
  CreatesColimit {D} := createsColimitForget D

/-- `Coalgebra.forget H` creates all colimits of size `{w', w}`. -/
noncomputable instance instCreatesColimitsOfSizeForget (H : C ⥤ C) :
    CreatesColimitsOfSize.{w', w} (forget H) where CreatesColimitsOfShape := inferInstance

/-- `Coalgebra H` has colimits of shape `J` whenever `C` does. -/
instance instHasColimitsOfShape (H : C ⥤ C) (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J C] : HasColimitsOfShape J (Coalgebra H) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget H)

/-- `Coalgebra H` has all colimits of size `{w', w}` whenever `C` does. -/
instance instHasColimitsOfSize (H : C ⥤ C) [HasColimitsOfSize.{w', w} C] :
    HasColimitsOfSize.{w', w} (Coalgebra H) :=
  hasColimits_of_hasColimits_createsColimits (forget H)

/-- `Coalgebra.forget H` preserves colimits of shape `J` whenever `C` has colimits of shape `J`. -/
noncomputable instance instPreservesColimitsOfShapeForget (H : C ⥤ C)
    (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (forget H) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (forget H)

/-- `Coalgebra.forget H` preserves all colimits of size `{w', w}` whenever `C` has them. -/
noncomputable instance instPreservesColimitsOfSizeForget (H : C ⥤ C)
    [HasColimitsOfSize.{w', w} C] :
    PreservesColimitsOfSize.{w', w} (forget H) :=
  preservesColimits_of_createsColimits_and_hasColimits (forget H)

end Coalgebra

end CoalgebraColimits

section Adamek

variable {C : Type u} [Category.{v} C]

/-- The Adámek successor structure on `Endofunctor.Coalgebra H`: it starts at the initial
coalgebra `(⊥_ C, ! : ⊥_ C ⟶ H (⊥_ C))`, sends `(V, str)` to `(H V, H str)`, and uses `str`
itself as the transition morphism `(V, str) ⟶ (H V, H str)`. -/
@[expose, simps]
noncomputable def adamekSuccStruct (H : C ⥤ C) [HasInitial C] : SuccStruct (Coalgebra H) where
  X₀ := ⟨⊥_ C, initial.to (H.obj (⊥_ C))⟩
  succ A := ⟨H.obj A.V, H.map A.str⟩
  toSucc A := ⟨A.str, rfl⟩

section TransfiniteChain

variable [HasColimitsOfSize.{w, w} C] (H : C ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- Bottom element of `κ.ord.ToType` for a regular cardinal `κ`. -/
@[expose, instance_reducible]
noncomputable def ordOrderBot : OrderBot κ.ord.ToType :=
  have _ : Nonempty κ.ord.ToType := by simpa using Cardinal.IsRegular.ne_zero Fact.out
  WellFoundedLT.toOrderBot κ.ord.ToType

attribute [local instance] ordOrderBot

/-- No element of `κ.ord.ToType` is maximal when `κ` is regular (hence infinite). -/
lemma not_isMax_ord (j : κ.ord.ToType) : ¬ IsMax j := by
  have := Cardinal.noMaxOrder (Fact.elim inferInstance : κ.IsRegular).aleph0_le
  exact not_isMax j

/-- The `κ`-indexed transfinite Adámek chain in `Endofunctor.Coalgebra H`. -/
@[expose]
noncomputable def adamekChain : κ.ord.ToType ⥤ Coalgebra H :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (adamekSuccStruct H).iterationFunctor κ.ord.ToType

private instance instIsWellOrderContinuousAdamekChain :
    (adamekChain H κ).IsWellOrderContinuous :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  inferInstanceAs ((adamekSuccStruct H).iterationFunctor κ.ord.ToType).IsWellOrderContinuous

private instance instIsWellOrderContinuousAdamekChainForget :
    (adamekChain H κ ⋙ Coalgebra.forget H).IsWellOrderContinuous := by
  have _ : PreservesWellOrderContinuousOfShape κ.ord.ToType (Coalgebra.forget H) :=
    ⟨fun j _ ↦ inferInstance⟩
  infer_instance

private noncomputable def adamekChainObjBotIso :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (adamekChain H κ).obj ⊥ ≅ (adamekSuccStruct H).X₀ :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (adamekSuccStruct H).iterationFunctorObjBotIso κ.ord.ToType

private noncomputable def adamekChainObjSuccIso (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (adamekChain H κ).obj (Order.succ j) ≅ (adamekSuccStruct H).succ ((adamekChain H κ).obj j) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  (adamekSuccStruct H).iterationFunctorObjSuccIso j (not_isMax_ord κ j)

private noncomputable def adamekColimitIsColimitForget :
    IsColimit ((Coalgebra.forget H).mapCocone (colimit.cocone (adamekChain H κ))) :=
  isColimitOfPreserves (Coalgebra.forget H) (colimit.isColimit (adamekChain H κ))

private lemma adamekChain_map_succ_f (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
      ((adamekChain H κ).obj j).str ≫ (adamekChainObjSuccIso H κ j).inv.f := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  exact congr($((adamekSuccStruct H).iterationFunctor_map_succ j (not_isMax_ord κ j)).f)

private lemma adamekChain_shift_naturality {j k : κ.ord.ToType} (hjk : j ≤ k) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    H.map ((adamekChain H κ).map (homOfLE hjk)).f ≫
      (adamekChainObjSuccIso H κ k).inv.f ≫
      (colimit.ι (adamekChain H κ) (Order.succ k)).f =
    (adamekChainObjSuccIso H κ j).inv.f ≫
      (colimit.ι (adamekChain H κ) (Order.succ j)).f := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  obtain hlt | rfl := hjk.lt_or_eq
  · have hle_sj : Order.succ j ≤ k := Order.succ_le_of_lt hlt
    have hcomp_jk : (homOfLE hjk : j ⟶ k) =
        (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) ≫
          (homOfLE hle_sj : Order.succ j ⟶ k) :=
      Subsingleton.elim _ _
    have hcomp_sk :
        (homOfLE (hle_sj.trans (Order.le_succ k)) : Order.succ j ⟶ Order.succ k) =
        (homOfLE hle_sj : Order.succ j ⟶ k) ≫
          (homOfLE (Order.le_succ k) : k ⟶ Order.succ k) :=
      Subsingleton.elim _ _
    let eInvJ : H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V :=
      (adamekChainObjSuccIso H κ j).inv.f
    let eInvK : H.obj ((adamekChain H κ).obj k).V ⟶ ((adamekChain H κ).obj (Order.succ k)).V :=
      (adamekChainObjSuccIso H κ k).inv.f
    have hstr_j : eInvJ ≫ ((adamekChain H κ).obj (Order.succ j)).str =
        H.map ((adamekChain H κ).obj j).str ≫ H.map eInvJ :=
      (adamekChainObjSuccIso H κ j).inv.h.symm
    have hstep_j : H.map ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
        eInvJ ≫ ((adamekChain H κ).obj (Order.succ j)).str := by
      have hm : ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
          ((adamekChain H κ).obj j).str ≫ eInvJ := adamekChain_map_succ_f H κ j
      rw [hm, Functor.map_comp, ← hstr_j]
    have hmap_k : ((adamekChain H κ).map (homOfLE (Order.le_succ k))).f =
        ((adamekChain H κ).obj k).str ≫ eInvK :=
      adamekChain_map_succ_f H κ k
    have hw := congr($(colimit.w (adamekChain H κ)
      (homOfLE (hle_sj.trans (Order.le_succ k)))).f)
    dsimp at hw
    change H.map ((adamekChain H κ).map (homOfLE hjk)).f ≫
        eInvK ≫ (colimit.ι (adamekChain H κ) (Order.succ k)).f =
      eInvJ ≫ (colimit.ι (adamekChain H κ) (Order.succ j)).f
    calc H.map ((adamekChain H κ).map (homOfLE hjk)).f ≫
          eInvK ≫ (colimit.ι (adamekChain H κ) (Order.succ k)).f
        = eInvJ ≫ ((adamekChain H κ).obj (Order.succ j)).str ≫
            H.map ((adamekChain H κ).map (homOfLE hle_sj)).f ≫
            eInvK ≫ (colimit.ι (adamekChain H κ) (Order.succ k)).f := by
          rw [hcomp_jk, Functor.map_comp, Coalgebra.comp_f, Functor.map_comp, Category.assoc,
            hstep_j, Category.assoc]
      _ = eInvJ ≫ ((adamekChain H κ).map (homOfLE hle_sj)).f ≫ ((adamekChain H κ).obj k).str ≫
            eInvK ≫ (colimit.ι (adamekChain H κ) (Order.succ k)).f := by
          rw [((adamekChain H κ).map (homOfLE hle_sj)).h_assoc]
      _ = eInvJ ≫ ((adamekChain H κ).map (homOfLE (hle_sj.trans (Order.le_succ k)))).f ≫
            (colimit.ι (adamekChain H κ) (Order.succ k)).f := by
          rw [hcomp_sk, Functor.map_comp, Coalgebra.comp_f, Category.assoc, hmap_k, Category.assoc]
      _ = eInvJ ≫ (colimit.ι (adamekChain H κ) (Order.succ j)).f := by rw [hw]
  · have hid : (homOfLE hjk : j ⟶ j) = 𝟙 j := Subsingleton.elim _ _
    dsimp only
    rw [hid, Functor.map_id, Coalgebra.id_f, Functor.map_id, Category.id_comp]; rfl

section InitialityData

variable (B : Algebra H)

/-- Compatible stage morphisms from the Adámek chain to `B.a`, carrying the algebra-hom coherence
`str ≫ H.map φ ≫ B.str = φ` needed for transfinite induction. -/
private noncomputable def adamekCompatFunctor : (κ.ord.ToType)ᵒᵖ ⥤ Type v where
  obj j :=
    { φ : ((adamekChain H κ).obj j.unop).V ⟶ B.a //
      ((adamekChain H κ).obj j.unop).str ≫ H.map φ ≫ B.str = φ }
  map {j k} f := TypeCat.ofHom fun x ↦
    ⟨((adamekChain H κ).map f.unop).f ≫ x.val, by
      rw [Functor.map_comp, Category.assoc, ((adamekChain H κ).map f.unop).h_assoc, x.property]⟩
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

private noncomputable def adamekInductionData :
    (adamekCompatFunctor H κ B).WellOrderInductionData :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  { succ j _ x :=
      let eHom : ((adamekChain H κ).obj (Order.succ j)).V ⟶ H.obj ((adamekChain H κ).obj j).V :=
        (adamekChainObjSuccIso H κ j).hom.f
      let φ : ((adamekChain H κ).obj j).V ⟶ B.a := x.val
      ⟨eHom ≫ H.map φ ≫ B.str, by
        have hstr : ((adamekChain H κ).obj (Order.succ j)).str ≫ H.map eHom =
            eHom ≫ H.map ((adamekChain H κ).obj j).str :=
          (adamekChainObjSuccIso H κ j).hom.h
        change ((adamekChain H κ).obj (Order.succ j)).str ≫
            H.map (eHom ≫ H.map φ ≫ B.str) ≫ B.str = eHom ≫ H.map φ ≫ B.str
        rw [Functor.map_comp, ← Category.assoc, reassoc_of% hstr, ← Functor.map_comp,
          Category.assoc, x.property]⟩
    map_succ j _ x := by
      apply Subtype.ext
      let eHom : ((adamekChain H κ).obj (Order.succ j)).V ⟶ H.obj ((adamekChain H κ).obj j).V :=
        (adamekChainObjSuccIso H κ j).hom.f
      let eInv : H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V :=
        (adamekChainObjSuccIso H κ j).inv.f
      let φ : ((adamekChain H κ).obj j).V ⟶ B.a := x.val
      change ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f ≫ eHom ≫ H.map φ ≫ B.str = φ
      have hmap : ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
          ((adamekChain H κ).obj j).str ≫ eInv := adamekChain_map_succ_f H κ j
      have hinv : eInv ≫ eHom = 𝟙 _ :=
        congr($(Iso.inv_hom_id (adamekChainObjSuccIso H κ j)).f)
      rw [hmap, Category.assoc, reassoc_of% hinv, x.property]
    lift j hj s :=
      let hc := (adamekChain H κ ⋙ Coalgebra.forget H).isColimitOfIsWellOrderContinuous j hj
      let c : Cocone ((Set.principalSegIio j).monotone.functor ⋙
          (adamekChain H κ ⋙ Coalgebra.forget H)) :=
        { pt := B.a
          ι :=
            { app i := (s.val (op i)).val
              naturality i k f := by
                have hprop := congrArg Subtype.val (s.property f.op)
                change ((adamekChain H κ).map (homOfLE (leOfHom f))).f ≫ (s.val (op k)).val =
                  (s.val (op i)).val ≫ 𝟙 B.a
                rw [Category.comp_id]
                exact hprop } }
      let d : ((adamekChain H κ).obj j).V ⟶ B.a := hc.desc c
      ⟨d, hc.hom_ext fun i ↦ by
        let φi : ((adamekChain H κ).obj i.val).V ⟶ B.a := (s.val (op i)).val
        have hφi : ((adamekChain H κ).obj i.val).str ≫ H.map φi ≫ B.str = φi :=
            (s.val (op i)).property
        have hle : i.val ≤ j := le_of_lt i.property
        change ((adamekChain H κ).map (homOfLE hle)).f ≫
            ((adamekChain H κ).obj j).str ≫ H.map d ≫ B.str =
          ((adamekChain H κ).map (homOfLE hle)).f ≫ d
        have hfac : ((adamekChain H κ).map (homOfLE hle)).f ≫ d = φi := hc.fac c i
        rw [← ((adamekChain H κ).map (homOfLE hle)).h_assoc, ← Functor.map_comp_assoc, hfac,
          hφi]⟩
    map_lift j hj s i hi := by
      apply Subtype.ext
      let hc := (adamekChain H κ ⋙ Coalgebra.forget H).isColimitOfIsWellOrderContinuous j hj
      exact hc.fac _ ⟨i, hi⟩ }

private noncomputable def adamekBotCompat :
    (adamekCompatFunctor H κ B).obj (op ⊥) :=
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  let eBot : ((adamekChain H κ).obj ⊥).V ⟶ ⊥_ C := (adamekChainObjBotIso H κ).hom.f
  ⟨eBot ≫ initial.to B.a, by
    have hbot : ((adamekChain H κ).obj ⊥).str ≫ H.map eBot =
        eBot ≫ initial.to (H.obj (⊥_ C)) :=
      (adamekChainObjBotIso H κ).hom.h
    change ((adamekChain H κ).obj ⊥).str ≫ H.map (eBot ≫ initial.to B.a) ≫ B.str =
      eBot ≫ initial.to B.a
    rw [Functor.map_comp, ← Category.assoc, reassoc_of% hbot, Category.assoc, Category.assoc]
    exact congrArg (eBot ≫ ·) (initial.hom_ext _ _)⟩

private noncomputable def adamekCompatSection :
    (adamekCompatFunctor H κ B).sections :=
  (adamekInductionData H κ B).sectionsMk (adamekBotCompat H κ B)

private lemma adamekCompatSection_succ (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    (adamekCompatSection H κ B).val (op (Order.succ j)) =
      (adamekInductionData H κ B).succ j (not_isMax_ord κ j)
        ((adamekCompatSection H κ B).val (op j)) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  let d := adamekInductionData H κ B
  let val₀ := adamekBotCompat H κ B
  have h := (default : d.Extension val₀ (Order.succ j)).map_succ j
    (Order.lt_succ_of_not_isMax (not_isMax_ord κ j))
  have hcompat := Functor.WellOrderInductionData.Extension.compatibility
    (default : d.Extension val₀ (Order.succ j)) (default : d.Extension val₀ j) (Order.le_succ j)
  dsimp [adamekCompatSection, Functor.WellOrderInductionData.sectionsMk] at h hcompat ⊢
  simpa [hcompat] using h

private noncomputable def adamekCompatCocone :
    Cocone (adamekChain H κ ⋙ Coalgebra.forget H) where
  pt := B.a
  ι.app j := ((adamekCompatSection H κ B).val (op j)).val
  ι.naturality j k f := by
    have hprop := congrArg Subtype.val ((adamekCompatSection H κ B).property f.op)
    change ((adamekChain H κ).map f).f ≫ ((adamekCompatSection H κ B).val (op k)).val =
      ((adamekCompatSection H κ B).val (op j)).val ≫ 𝟙 B.a
    rw [Category.comp_id]; exact hprop

end InitialityData

section PreservingColimit

variable [PreservesColimitsOfShape κ.ord.ToType H]

/-- Inverse algebra structure morphism `H.obj (colimit (adamekChain H κ)).V ⟶ (colimit _).V`
obtained from `H` preserving the `κ`-indexed Adámek chain colimit. -/
@[expose]
noncomputable def adamekInitialAlgebraStr :
    H.obj (colimit (adamekChain H κ)).V ⟶ (colimit (adamekChain H κ)).V :=
  (isColimitOfPreserves H (isColimitOfPreserves (Coalgebra.forget H)
    (colimit.isColimit (adamekChain H κ)))).desc
    (let _ := hasFiniteColimits_of_hasColimitsOfSize C
     { pt := (colimit (adamekChain H κ)).V
       ι :=
         { app j :=
             ((adamekSuccStruct H).iterationFunctorObjSuccIso j (not_isMax_ord κ j)).inv.f ≫
               (colimit.ι (adamekChain H κ) (Order.succ j)).f
           naturality j k f := by
             have hle : j ≤ k := leOfHom f
             have hf : f = homOfLE hle := Subsingleton.elim _ _
             dsimp
             rw [Category.comp_id, hf]
             exact adamekChain_shift_naturality H κ hle } })

private lemma map_ι_adamekInitialAlgebraStr (j : κ.ord.ToType) :
    let _ := hasFiniteColimits_of_hasColimitsOfSize C
    H.map (colimit.ι (adamekChain H κ) j).f ≫ adamekInitialAlgebraStr H κ =
      ((adamekChainObjSuccIso H κ j).inv.f :
        H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V) ≫
        (colimit.ι (adamekChain H κ) (Order.succ j)).f :=
  (isColimitOfPreserves H (isColimitOfPreserves (Coalgebra.forget H)
    (colimit.isColimit (adamekChain H κ)))).fac _ j

private lemma adamekColimit_str_comp_algStr :
    (colimit (adamekChain H κ)).str ≫ adamekInitialAlgebraStr H κ =
      𝟙 (colimit (adamekChain H κ)).V := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  refine (adamekColimitIsColimitForget H κ).hom_ext fun j ↦ ?_
  let eInvJ : H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V :=
    (adamekChainObjSuccIso H κ j).inv.f
  have hmap_ι : H.map (colimit.ι (adamekChain H κ) j).f ≫ adamekInitialAlgebraStr H κ =
      eInvJ ≫ (colimit.ι (adamekChain H κ) (Order.succ j)).f :=
    map_ι_adamekInitialAlgebraStr H κ j
  have hmap : ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
      ((adamekChain H κ).obj j).str ≫ eInvJ :=
    adamekChain_map_succ_f H κ j
  change (colimit.ι (adamekChain H κ) j).f ≫
      (colimit (adamekChain H κ)).str ≫ adamekInitialAlgebraStr H κ =
    (colimit.ι (adamekChain H κ) j).f ≫ 𝟙 (colimit (adamekChain H κ)).V
  rw [Category.comp_id, ← Category.assoc, ← (colimit.ι (adamekChain H κ) j).h, Category.assoc,
    hmap_ι, ← Category.assoc, ← hmap]
  exact congr($(colimit.w (adamekChain H κ) (homOfLE (Order.le_succ j))).f)

private lemma adamekInitialAlgebraStr_comp_str :
    adamekInitialAlgebraStr H κ ≫ (colimit (adamekChain H κ)).str =
      𝟙 (H.obj (colimit (adamekChain H κ)).V) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  refine (isColimitOfPreserves H (adamekColimitIsColimitForget H κ)).hom_ext fun j ↦ ?_
  let eInvJ : H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V :=
    (adamekChainObjSuccIso H κ j).inv.f
  have hmap_ι : H.map (colimit.ι (adamekChain H κ) j).f ≫ adamekInitialAlgebraStr H κ =
      eInvJ ≫ (colimit.ι (adamekChain H κ) (Order.succ j)).f :=
    map_ι_adamekInitialAlgebraStr H κ j
  have hstr_j : eInvJ ≫ ((adamekChain H κ).obj (Order.succ j)).str =
      H.map ((adamekChain H κ).obj j).str ≫ H.map eInvJ :=
    (adamekChainObjSuccIso H κ j).inv.h.symm
  have hmap : ((adamekChain H κ).map (homOfLE (Order.le_succ j))).f =
      ((adamekChain H κ).obj j).str ≫ eInvJ :=
    adamekChain_map_succ_f H κ j
  change H.map (colimit.ι (adamekChain H κ) j).f ≫
      adamekInitialAlgebraStr H κ ≫ (colimit (adamekChain H κ)).str =
    H.map (colimit.ι (adamekChain H κ) j).f ≫ 𝟙 (H.obj (colimit (adamekChain H κ)).V)
  rw [Category.comp_id, ← Category.assoc, hmap_ι, Category.assoc,
    ← (colimit.ι (adamekChain H κ) (Order.succ j)).h, reassoc_of% hstr_j,
    ← Functor.map_comp, ← Functor.map_comp, ← reassoc_of% hmap]
  exact congrArg H.map (congr($(colimit.w (adamekChain H κ) (homOfLE (Order.le_succ j))).f))

/-- Adámek's initial `H`-algebra built as the colimit of the `κ`-transfinite chain starting at
`⊥_ C`. -/
@[expose, simps]
noncomputable def adamekInitialAlgebra : Algebra H where
  a := (colimit (adamekChain H κ)).V
  str := adamekInitialAlgebraStr H κ

/-- The coalgebra structure map on the colimit of the `κ`-transfinite Adámek chain is an
isomorphism (with inverse `(adamekInitialAlgebra H κ).str`). -/
lemma isIso_adamekColimit_str :
    IsIso (colimit (adamekChain H κ)).str :=
  ⟨⟨adamekInitialAlgebraStr H κ, adamekColimit_str_comp_algStr H κ,
    adamekInitialAlgebraStr_comp_str H κ⟩⟩

/-- Every `H`-algebra receives at least one morphism from `adamekInitialAlgebra H κ`. -/
lemma adamekInitialAlgebra_exists_hom (B : Algebra H) :
    Nonempty (adamekInitialAlgebra H κ ⟶ B) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  let sB := adamekCompatCocone H κ B
  let descF : (colimit (adamekChain H κ)).V ⟶ B.a :=
    (adamekColimitIsColimitForget H κ).desc sB
  refine ⟨{ f := descF, h := ?_ }⟩
  refine (isColimitOfPreserves H (adamekColimitIsColimitForget H κ)).hom_ext fun j ↦ ?_
  let eHom : ((adamekChain H κ).obj (Order.succ j)).V ⟶ H.obj ((adamekChain H κ).obj j).V :=
    (adamekChainObjSuccIso H κ j).hom.f
  let eInv : H.obj ((adamekChain H κ).obj j).V ⟶ ((adamekChain H κ).obj (Order.succ j)).V :=
    (adamekChainObjSuccIso H κ j).inv.f
  have hmap_ι : H.map (colimit.ι (adamekChain H κ) j).f ≫ adamekInitialAlgebraStr H κ =
      eInv ≫ (colimit.ι (adamekChain H κ) (Order.succ j)).f :=
    map_ι_adamekInitialAlgebraStr H κ j
  have hfac_j : (colimit.ι (adamekChain H κ) j).f ≫ descF =
      ((adamekCompatSection H κ B).val (op j)).val :=
    (adamekColimitIsColimitForget H κ).fac sB j
  have hfac_sj : (colimit.ι (adamekChain H κ) (Order.succ j)).f ≫ descF =
      ((adamekCompatSection H κ B).val (op (Order.succ j))).val :=
    (adamekColimitIsColimitForget H κ).fac sB (Order.succ j)
  have hinv : eInv ≫ eHom = 𝟙 _ := congr($(Iso.inv_hom_id (adamekChainObjSuccIso H κ j)).f)
  have hs : ((adamekCompatSection H κ B).val (op (Order.succ j))).val =
      eHom ≫ H.map ((adamekCompatSection H κ B).val (op j)).val ≫ B.str :=
    congrArg Subtype.val (adamekCompatSection_succ H κ B j)
  change H.map (colimit.ι (adamekChain H κ) j).f ≫ H.map descF ≫ B.str =
    H.map (colimit.ι (adamekChain H κ) j).f ≫ adamekInitialAlgebraStr H κ ≫ descF
  rw [← Functor.map_comp_assoc, hfac_j, reassoc_of% hmap_ι, hfac_sj, hs, reassoc_of% hinv]

private lemma adamekInitialAlgebra_hom_eq_on_stage
    (B : Algebra H) (f g : adamekInitialAlgebra H κ ⟶ B) (j : κ.ord.ToType) :
    (colimit.ι (adamekChain H κ) j).f ≫ (f.f : (colimit (adamekChain H κ)).V ⟶ B.a) =
      (colimit.ι (adamekChain H κ) j).f ≫ (g.f : (colimit (adamekChain H κ)).V ⟶ B.a) := by
  let _ := hasFiniteColimits_of_hasColimitsOfSize C
  induction j using SuccOrder.limitRecOn with
  | isMin i hi =>
    obtain rfl : i = ⊥ := by simpa using hi
    let eBotHom : ((adamekChain H κ).obj ⊥).V ⟶ ⊥_ C := (adamekChainObjBotIso H κ).hom.f
    let eBotInv : ⊥_ C ⟶ ((adamekChain H κ).obj ⊥).V := (adamekChainObjBotIso H κ).inv.f
    have hhom : eBotHom ≫ eBotInv = 𝟙 _ := congr($(Iso.hom_inv_id (adamekChainObjBotIso H κ)).f)
    let ff : (colimit (adamekChain H κ)).V ⟶ B.a := f.f
    let gf : (colimit (adamekChain H κ)).V ⟶ B.a := g.f
    calc (colimit.ι (adamekChain H κ) ⊥).f ≫ ff
        = eBotHom ≫ (eBotInv ≫ (colimit.ι (adamekChain H κ) ⊥).f ≫ ff) := by rw [reassoc_of% hhom]
      _ = eBotHom ≫ (eBotInv ≫ (colimit.ι (adamekChain H κ) ⊥).f ≫ gf) :=
          congrArg (eBotHom ≫ ·) (initial.hom_ext _ _)
      _ = (colimit.ι (adamekChain H κ) ⊥).f ≫ gf := by rw [reassoc_of% hhom]
  | succ i _ ih =>
    let eHom : ((adamekChain H κ).obj (Order.succ i)).V ⟶ H.obj ((adamekChain H κ).obj i).V :=
      (adamekChainObjSuccIso H κ i).hom.f
    let eInv : H.obj ((adamekChain H κ).obj i).V ⟶ ((adamekChain H κ).obj (Order.succ i)).V :=
      (adamekChainObjSuccIso H κ i).inv.f
    have hhom : eHom ≫ eInv = 𝟙 _ := congr($(Iso.hom_inv_id (adamekChainObjSuccIso H κ i)).f)
    have hstep (m : adamekInitialAlgebra H κ ⟶ B) :
        (colimit.ι (adamekChain H κ) (Order.succ i)).f ≫
            (m.f : (colimit (adamekChain H κ)).V ⟶ B.a) =
          eHom ≫ H.map ((colimit.ι (adamekChain H κ) i).f ≫
            (m.f : (colimit (adamekChain H κ)).V ⟶ B.a)) ≫ B.str := by
      let mf : (colimit (adamekChain H κ)).V ⟶ B.a := m.f
      have hmh : H.map mf ≫ B.str = adamekInitialAlgebraStr H κ ≫ mf := m.h
      have hmap_ι : H.map (colimit.ι (adamekChain H κ) i).f ≫ adamekInitialAlgebraStr H κ =
          eInv ≫ (colimit.ι (adamekChain H κ) (Order.succ i)).f :=
        map_ι_adamekInitialAlgebraStr H κ i
      calc (colimit.ι (adamekChain H κ) (Order.succ i)).f ≫ mf
          = eHom ≫ eInv ≫ (colimit.ι (adamekChain H κ) (Order.succ i)).f ≫ mf := by
            rw [reassoc_of% hhom]
        _ = eHom ≫ H.map (colimit.ι (adamekChain H κ) i).f ≫
              adamekInitialAlgebraStr H κ ≫ mf := by
            rw [← Category.assoc eInv, ← hmap_ι, Category.assoc]
        _ = eHom ≫ H.map ((colimit.ι (adamekChain H κ) i).f ≫ mf) ≫ B.str := by
            rw [Functor.map_comp, Category.assoc, hmh]
    rw [hstep f, hstep g, ih]
  | isSuccLimit i hi ih =>
    let hc := (adamekChain H κ ⋙ Coalgebra.forget H).isColimitOfIsWellOrderContinuous i hi
    refine hc.hom_ext fun k ↦ ?_
    have hle : k.val ≤ i := le_of_lt k.property
    let ff : (colimit (adamekChain H κ)).V ⟶ B.a := f.f
    let gf : (colimit (adamekChain H κ)).V ⟶ B.a := g.f
    have hw : ((adamekChain H κ).map (homOfLE hle)).f ≫ (colimit.ι (adamekChain H κ) i).f =
        (colimit.ι (adamekChain H κ) k.val).f :=
      congr($(colimit.w (adamekChain H κ) (homOfLE hle)).f)
    change ((adamekChain H κ).map (homOfLE hle)).f ≫ (colimit.ι (adamekChain H κ) i).f ≫ ff =
      ((adamekChain H κ).map (homOfLE hle)).f ≫ (colimit.ι (adamekChain H κ) i).f ≫ gf
    rw [reassoc_of% hw, reassoc_of% hw]
    exact ih k.val k.property

/-- **Adámek's Initial Algebra Theorem**: if `C` has `{w, w}`-colimits and `H : C ⥤ C` preserves
`κ.ord.ToType`-colimits for a regular cardinal `κ : Cardinal.{w}`, then `adamekInitialAlgebra H κ`
is an initial object of `Endofunctor.Algebra H`. -/
@[expose]
noncomputable def isInitialAdamekInitialAlgebra : IsInitial (adamekInitialAlgebra H κ) :=
  IsInitial.ofUniqueHom (fun B ↦ (adamekInitialAlgebra_exists_hom H κ B).some) fun B m ↦ by
    exact Algebra.ext ((adamekColimitIsColimitForget H κ).hom_ext fun j ↦
      adamekInitialAlgebra_hom_eq_on_stage H κ B m (adamekInitialAlgebra_exists_hom H κ B).some j)

end PreservingColimit

end TransfiniteChain

/-- If `C` has `{w, w}`-colimits and `H : C ⥤ C` is `κ`-accessible for a regular cardinal
`κ : Cardinal.{w}`, then `Endofunctor.Algebra H` has an initial object. -/
theorem hasInitial_algebra_of_isCardinalAccessible [HasColimitsOfSize.{w, w} C]
    (H : C ⥤ C) (κ : Cardinal.{w}) [Fact κ.IsRegular] [H.IsCardinalAccessible κ] :
    HasInitial (Algebra H) :=
  let _ := H.preservesColimitsOfShape_of_isCardinalAccessible κ κ.ord.ToType
  (isInitialAdamekInitialAlgebra H κ).hasInitial

/-- If `C` is locally presentable (relative to `w`) and `H : C ⥤ C` is `w`-accessible, then
`Endofunctor.Algebra H` has an initial object. -/
theorem hasInitial_algebra_of_isAccessible [IsLocallyPresentable.{w} C]
    (H : C ⥤ C) [H.IsAccessible.{w}] :
    HasInitial (Algebra H) := by
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  obtain ⟨κ₂, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := H)
  exact hasInitial_algebra_of_isCardinalAccessible H κ₂

end Adamek

section FreeMonad

variable {C : Type u} [Category.{v} C]

section FreeAlgEndofunctor

variable [HasBinaryCoproducts C] (F : C ⥤ C) (X : C)

/-- The endofunctor `Y ↦ X ⨿ F.obj Y` whose algebras correspond to `F`-algebras equipped with a
morphism from `X`. -/
@[expose, simps]
noncomputable def freeAlgEndofunctor : C ⥤ C where
  obj Y := X ⨿ F.obj Y
  map f := coprod.map (𝟙 X) (F.map f)
  map_id _ := by simp
  map_comp _ _ := by simp [coprod.map_map]

/-- For any connected index category `J` and any `F : C ⥤ C` preserving `J`-colimits, the
endofunctor `freeAlgEndofunctor F X` (`Y ↦ X ⨿ F.obj Y`) preserves `J`-colimits. -/
theorem preservesColimitsOfShape_freeAlgEndofunctor
    (J : Type w) [Category.{w'} J] [IsConnected J] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J (freeAlgEndofunctor F X) where
  preservesColimit {K} :=
    { preserves {c} hc :=
        let hFc : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
        let j₀ : J := Classical.arbitrary J
        let leg (s : Cocone (K ⋙ freeAlgEndofunctor F X)) (j : J) : X ⨿ F.obj (K.obj j) ⟶ s.pt :=
          s.ι.app j
        let cR (s : Cocone (K ⋙ freeAlgEndofunctor F X)) : Cocone (K ⋙ F) :=
          { pt := s.pt
            ι :=
              { app j := coprod.inr ≫ leg s j
                naturality j k f := by
                  have hw : coprod.map (𝟙 X) (F.map (K.map f)) ≫ leg s k = leg s j := s.w f
                  change F.map (K.map f) ≫ coprod.inr ≫ leg s k = (coprod.inr ≫ leg s j) ≫ 𝟙 s.pt
                  rw [Category.comp_id, ← hw, coprod.inr_map_assoc] } }
        ⟨{ desc s := coprod.desc (coprod.inl ≫ leg s j₀) (hFc.desc (cR s))
           fac s j := by
            change coprod.map (𝟙 X) (F.map (c.ι.app j)) ≫
                coprod.desc (coprod.inl ≫ leg s j₀) (hFc.desc (cR s)) = leg s j
            apply coprod.hom_ext
            · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc]
              let α : (Functor.const J).obj X ⟶ (Functor.const J).obj s.pt :=
                { app k := coprod.inl ≫ leg s k
                  naturality k l f := by
                    have hw : coprod.map (𝟙 X) (F.map (K.map f)) ≫ leg s l = leg s k := s.w f
                    change 𝟙 X ≫ coprod.inl ≫ leg s l = (coprod.inl ≫ leg s k) ≫ 𝟙 s.pt
                    rw [Category.id_comp, Category.comp_id, ← hw, coprod.inl_map_assoc,
                      Category.id_comp] }
              exact (nat_trans_from_is_connected α j j₀).symm
            · rw [coprod.inr_map_assoc, coprod.inr_desc]
              exact hFc.fac (cR s) j
           uniq s m hm := by
            let m' : X ⨿ F.obj c.pt ⟶ s.pt := m
            change m' = coprod.desc (coprod.inl ≫ leg s j₀) (hFc.desc (cR s))
            apply coprod.hom_ext
            · rw [coprod.inl_desc]
              have hm₀ : coprod.map (𝟙 X) (F.map (c.ι.app j₀)) ≫ m' = leg s j₀ := hm j₀
              rw [← hm₀, coprod.inl_map_assoc, Category.id_comp]
              rfl
            · rw [coprod.inr_desc]
              refine hFc.hom_ext fun j ↦ ?_
              have hmj : coprod.map (𝟙 X) (F.map (c.ι.app j)) ≫ m' = leg s j := hm j
              have hfacj : F.map (c.ι.app j) ≫ hFc.desc (cR s) = coprod.inr ≫ leg s j :=
                hFc.fac (cR s) j
              change F.map (c.ι.app j) ≫ coprod.inr ≫ m' = F.map (c.ι.app j) ≫ hFc.desc (cR s)
              rw [hfacj, ← hmj, coprod.inr_map_assoc] }⟩ }

/-- If `F : C ⥤ C` is `κ`-accessible, then `freeAlgEndofunctor F X` is `κ`-accessible. -/
instance isCardinalAccessible_freeAlgEndofunctor (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] :
    (freeAlgEndofunctor F X).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    have _ : IsConnected J := IsFiltered.isConnected J
    have _ : PreservesColimitsOfShape J F := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    exact preservesColimitsOfShape_freeAlgEndofunctor F X J

/-- If `F : C ⥤ C` is `w`-accessible, then `freeAlgEndofunctor F X` is `w`-accessible. -/
instance isAccessible_freeAlgEndofunctor [F.IsAccessible.{w}] :
    (freeAlgEndofunctor F X).IsAccessible.{w} := by
  obtain ⟨κ, _, _⟩ := Functor.IsAccessible.exists_cardinal.{w} (F := F)
  exact Functor.isAccessible_of_isCardinalAccessible (freeAlgEndofunctor F X) κ

/-- Canonical equivalence between algebras for `X ⨿ F -` and the comma category
`StructuredArrow X (Algebra.forget F)`. -/
@[expose, simps!]
noncomputable def algebraFreeAlgEndofunctorEquivStructuredArrow :
    Algebra (freeAlgEndofunctor F X) ≌ StructuredArrow X (Algebra.forget F) where
  functor :=
    { obj A :=
        let sA : X ⨿ F.obj A.a ⟶ A.a := A.str
        StructuredArrow.mk (Y := (⟨A.a, coprod.inr ≫ sA⟩ : Algebra F)) (coprod.inl ≫ sA)
      map {A B} f :=
        let sA : X ⨿ F.obj A.a ⟶ A.a := A.str
        let sB : X ⨿ F.obj B.a ⟶ B.a := B.str
        have hfh : coprod.map (𝟙 X) (F.map f.f) ≫ sB = sA ≫ f.f := f.h
        StructuredArrow.homMk
          ({ f := f.f
             h := by
               have hf := coprod.inr ≫= hfh
               rw [coprod.inr_map_assoc] at hf
               exact hf.trans (Category.assoc coprod.inr sA f.f).symm } :
            (⟨A.a, coprod.inr ≫ sA⟩ : Algebra F) ⟶ ⟨B.a, coprod.inr ≫ sB⟩)
          (by
            have hf := coprod.inl ≫= hfh
            rw [coprod.inl_map_assoc, Category.id_comp] at hf
            exact (Category.assoc coprod.inl sA f.f).trans hf.symm)
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  inverse :=
    { obj S := ⟨S.right.a, coprod.desc (S.hom : X ⟶ S.right.a) S.right.str⟩
      map {S T} f :=
        let hS : X ⟶ S.right.a := S.hom
        let hT : X ⟶ T.right.a := T.hom
        { f := f.right.f
          h := by
            change coprod.map (𝟙 X) (F.map f.right.f) ≫ coprod.desc hT T.right.str =
              coprod.desc hS S.right.str ≫ f.right.f
            apply coprod.hom_ext
            · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc]
              exact (StructuredArrow.w f).symm
            · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc]
              exact f.right.h }
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦
      let sA : X ⨿ F.obj A.a ⟶ A.a := A.str
      Algebra.isoMk (Iso.refl A.a) (by
        change coprod.map (𝟙 X) (F.map (𝟙 A.a)) ≫ coprod.desc (coprod.inl ≫ sA) (coprod.inr ≫ sA) =
          sA ≫ 𝟙 A.a
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, Category.comp_id]
        · rw [coprod.inr_map_assoc, Functor.map_id, Category.id_comp, coprod.inr_desc,
            Category.comp_id]))
    (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents
    (fun S ↦
      let hS : X ⟶ S.right.a := S.hom
      StructuredArrow.isoMk
        (Algebra.isoMk (Iso.refl S.right.a) (by
          change F.map (𝟙 S.right.a) ≫ S.right.str =
            (coprod.inr ≫ coprod.desc hS S.right.str) ≫ 𝟙 S.right.a
          rw [Functor.map_id, Category.id_comp, coprod.inr_desc, Category.comp_id]))
        (by
          change (coprod.inl ≫ coprod.desc hS S.right.str) ≫ 𝟙 S.right.a = hS
          rw [coprod.inl_desc, Category.comp_id]))
    (fun _ ↦ by ext; simp)
  functor_unitIso_comp A := by ext; exact Category.comp_id (𝟙 A.a)

end FreeAlgEndofunctor

section FreeMonadConstruction

variable [HasBinaryCoproducts C] (F : C ⥤ C)

section FromInitialAlgebras

variable [∀ X : C, HasInitial (Algebra (freeAlgEndofunctor F X))]

/-- Whenever each `freeAlgEndofunctor F X` has an initial algebra,
`StructuredArrow X (Algebra.forget F)` has an initial object via
`algebraFreeAlgEndofunctorEquivStructuredArrow`. -/
instance instHasInitialStructuredArrowForget (X : C) :
    HasInitial (StructuredArrow X (Algebra.forget F)) :=
  let e := algebraFreeAlgEndofunctorEquivStructuredArrow F X
  (initialIsInitial.isInitialObj e.functor _).hasInitial

/-- The free `F`-algebra functor `C ⥤ Endofunctor.Algebra F`, sending `X` to the carrier of the
initial `(X ⨿ F -)`-algebra equipped with its `inr`-structure morphism. -/
@[expose]
noncomputable def freeAlgFunctor : C ⥤ Algebra F :=
  leftAdjointOfStructuredArrowInitials (Algebra.forget F)

/-- The free–forgetful adjunction `freeAlgFunctor F ⊣ Algebra.forget F`. -/
@[expose]
noncomputable def freeAlgAdjunction : freeAlgFunctor F ⊣ Algebra.forget F :=
  adjunctionOfStructuredArrowInitials (Algebra.forget F)

/-- `Algebra.forget F` is a right adjoint whenever each `freeAlgEndofunctor F X` has an initial
algebra. -/
theorem isRightAdjoint_algebraForget_of_hasInitial : (Algebra.forget F).IsRightAdjoint :=
  (freeAlgAdjunction F).isRightAdjoint

/-- **Kelly's Algebraically Free Monad** on an endofunctor `F : C ⥤ C`, obtained from the
free–forgetful adjunction `freeAlgFunctor F ⊣ Algebra.forget F`. -/
@[expose]
noncomputable def freeMonad : Monad C := (freeAlgAdjunction F).toMonad

/-- Canonical `F`-algebra action `F.obj ((freeMonad F).obj X) ⟶ (freeMonad F).obj X` on the free
monad at `X`. -/
@[expose]
noncomputable def freeMonadIn (X : C) : F.obj ((freeMonad F).obj X) ⟶ (freeMonad F).obj X :=
  ((freeAlgFunctor F).obj X).str

/-- The `(X ⨿ F -)`-algebra carried by `(freeMonad F).obj X` with structure morphism
`coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X)`. -/
@[expose, simps]
noncomputable def freeMonadAlg (X : C) : Algebra (freeAlgEndofunctor F X) where
  a := (freeMonad F).obj X
  str := coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X)

/-- `freeMonadAlg F X` is an initial `(X ⨿ F -)`-algebra. In particular, its structure map
`coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X)` is an isomorphism by Lambek's lemma
(`Endofunctor.Algebra.Initial.str_isIso`). -/
@[expose]
noncomputable def isInitialFreeMonadAlg (X : C) : IsInitial (freeMonadAlg F X) := by
  let adj := freeAlgAdjunction F
  refine IsInitial.ofUniqueHom
    (fun B ↦
      let sB : X ⨿ F.obj B.a ⟶ B.a := B.str
      let BF : Algebra F := ⟨B.a, coprod.inr ≫ sB⟩
      let φ : (freeAlgFunctor F).obj X ⟶ BF := (adj.homEquiv X BF).symm (coprod.inl ≫ sB)
      let φf : (freeMonad F).obj X ⟶ B.a := φ.f
      { f := φf
        h := by
          change coprod.map (𝟙 X) (F.map φf) ≫ sB =
            coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X) ≫ φf
          apply coprod.hom_ext
          · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc_assoc]
            have hη : (freeMonad F).η.app X ≫ φf = coprod.inl ≫ sB :=
              (adj.homEquiv_unit X BF φ).symm.trans
                ((adj.homEquiv X BF).apply_symm_apply (coprod.inl ≫ sB))
            exact hη.symm
          · rw [coprod.inr_map_assoc, coprod.inr_desc_assoc]
            exact φ.h })
    (fun B u ↦ by
      apply Algebra.Hom.ext
      let sB : X ⨿ F.obj B.a ⟶ B.a := B.str
      let BF : Algebra F := ⟨B.a, coprod.inr ≫ sB⟩
      let uf : (freeMonad F).obj X ⟶ B.a := u.f
      have huh : coprod.map (𝟙 X) (F.map uf) ≫ sB =
          coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X) ≫ uf := u.h
      let uF : (freeAlgFunctor F).obj X ⟶ BF :=
        { f := uf
          h := by
            have h := coprod.inr ≫= huh
            rwa [coprod.inr_map_assoc, coprod.inr_desc_assoc] at h }
      have heq : uF = (adj.homEquiv X BF).symm (coprod.inl ≫ sB) := by
        apply (adj.homEquiv X BF).injective
        rw [Equiv.apply_symm_apply, adj.homEquiv_unit]
        have h := coprod.inl ≫= huh
        rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc_assoc] at h
        exact h.symm
      exact congrArg (Algebra.Hom.f (F := F)) heq)

/-- Universal fold (catamorphism) out of `(freeMonad F).obj X` into any `F`-algebra `(Z, h)`
equipped with a generator map `g : X ⟶ Z`. -/
@[expose]
noncomputable def freeMonad.fold {X Z : C} (g : X ⟶ Z) (h : F.obj Z ⟶ Z) :
    (freeMonad F).obj X ⟶ Z := ((isInitialFreeMonadAlg F X).to ⟨Z, coprod.desc g h⟩).f

/-- On generators `η_X : X ⟶ (freeMonad F).obj X`, `freeMonad.fold g h` evaluates to `g`. -/
@[reassoc (attr := simp)]
lemma freeMonad.η_comp_fold {X Z : C} (g : X ⟶ Z) (h : F.obj Z ⟶ Z) :
    (freeMonad F).η.app X ≫ freeMonad.fold F g h = g := by
  let m := (isInitialFreeMonadAlg F X).to ⟨Z, coprod.desc g h⟩
  let mf : (freeMonad F).obj X ⟶ Z := m.f
  have hmh : coprod.map (𝟙 X) (F.map mf) ≫ coprod.desc g h =
      coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X) ≫ mf := m.h
  have hcomm := coprod.inl ≫= hmh
  rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc] at hcomm
  exact hcomm.symm

/-- On `F`-operations `freeMonadIn F X`, `freeMonad.fold g h` commutes with the algebra actions. -/
@[reassoc (attr := simp)]
lemma freeMonad.in_comp_fold {X Z : C} (g : X ⟶ Z) (h : F.obj Z ⟶ Z) :
    freeMonadIn F X ≫ freeMonad.fold F g h = F.map (freeMonad.fold F g h) ≫ h := by
  let m := (isInitialFreeMonadAlg F X).to ⟨Z, coprod.desc g h⟩
  let mf : (freeMonad F).obj X ⟶ Z := m.f
  have hmh : coprod.map (𝟙 X) (F.map mf) ≫ coprod.desc g h =
      coprod.desc ((freeMonad F).η.app X) (freeMonadIn F X) ≫ mf := m.h
  have hcomm := coprod.inr ≫= hmh
  rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc] at hcomm
  exact hcomm.symm

/-- Uniqueness principle for morphisms out of `(freeMonad F).obj X`: any two morphisms agreeing on
generators `η_X` and commuting with the `F`-algebra structure `h` are equal. -/
lemma freeMonad.hom_ext {X Z : C} {u v : (freeMonad F).obj X ⟶ Z} (h : F.obj Z ⟶ Z)
    (hη : (freeMonad F).η.app X ≫ u = (freeMonad F).η.app X ≫ v)
    (hu : freeMonadIn F X ≫ u = F.map u ≫ h)
    (hv : freeMonadIn F X ≫ v = F.map v ≫ h) : u = v := by
  let B : Algebra F := ⟨Z, h⟩
  let u' : (freeAlgFunctor F).obj X ⟶ B := ⟨u, hu.symm⟩
  let v' : (freeAlgFunctor F).obj X ⟶ B := ⟨v, hv.symm⟩
  have heq : u' = v' := by
    apply ((freeAlgAdjunction F).homEquiv X B).injective
    rw [(freeAlgAdjunction F).homEquiv_unit, (freeAlgAdjunction F).homEquiv_unit]; exact hη
  exact congrArg Algebra.Hom.f heq

/-- Explicit characterization of `(freeMonad F).map f` via `freeMonad.fold`. -/
lemma freeMonad.map_eq_fold {X Y : C} (f : X ⟶ Y) :
    (freeMonad F).map f = freeMonad.fold F (f ≫ (freeMonad F).η.app Y) (freeMonadIn F Y) := by
  refine freeMonad.hom_ext F (freeMonadIn F Y) ?_
    (((freeAlgFunctor F).map f).h).symm (freeMonad.in_comp_fold F _ _)
  rw [freeMonad.η_comp_fold]; exact ((freeMonad F).η.naturality f).symm

/-- Explicit characterization of `(freeMonad F).μ.app X` via `freeMonad.fold`. -/
lemma freeMonad.μ_eq_fold (X : C) :
    (freeMonad F).μ.app X = freeMonad.fold F (𝟙 ((freeMonad F).obj X)) (freeMonadIn F X) := by
  refine freeMonad.hom_ext F (freeMonadIn F X) ?_
    (((freeAlgAdjunction F).counit.app ((freeAlgFunctor F).obj X)).h).symm
    (freeMonad.in_comp_fold F _ _)
  rw [freeMonad.η_comp_fold]; exact (freeMonad F).left_unit X

end FromInitialAlgebras

/-- **Kelly's Algebraically Free Monad Theorem**: if `C` is locally presentable (relative to `w`)
and `F : C ⥤ C` is `w`-accessible, then `Endofunctor.Algebra.forget F` is a right adjoint (hence
induces the algebraically free monad `freeMonad F` on `C`). -/
theorem isRightAdjoint_algebraForget_of_isAccessible [IsLocallyPresentable.{w} C]
    [F.IsAccessible.{w}] : (Algebra.forget F).IsRightAdjoint := by
  have _ (X : C) : HasInitial (Algebra (freeAlgEndofunctor F X)) :=
    hasInitial_algebra_of_isAccessible (freeAlgEndofunctor F X)
  exact isRightAdjoint_algebraForget_of_hasInitial F

end FreeMonadConstruction

end FreeMonad

section Witness

/-- Every `(X ⨿ -)`-algebra category on `Type 0` has an initial object, yielding the free monad on
the identity endofunctor `𝟭 (Type 0)`. -/
instance instHasInitialFreeAlgIdType (X : Type 0) :
    HasInitial (Algebra (freeAlgEndofunctor (𝟭 (Type 0)) X)) :=
  hasInitial_algebra_of_isAccessible (freeAlgEndofunctor (𝟭 (Type 0)) X)

/-- Concrete witness on `Type 0`: for `F = 𝟭 (Type 0)`, the algebraically free monad
`freeMonad (𝟭 (Type 0))` exists and `(freeMonad (𝟭 (Type 0))).obj PUnit` has at least two distinct
elements, namely `η PUnit.unit` and `in (η PUnit.unit)` (separated by folding into `ℕ` via `0` and
`Nat.succ`). -/
theorem freeMonad_id_punit_nontrivial :
    ((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit ≠
      (freeMonadIn (𝟭 (Type 0)) PUnit) (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit) := by
  intro heq
  let zeroMap : PUnit ⟶ (ℕ : Type 0) := TypeCat.ofHom fun _ ↦ (0 : ℕ)
  let succMap : (𝟭 (Type 0)).obj ℕ ⟶ (ℕ : Type 0) := TypeCat.ofHom Nat.succ
  let foldNat := freeMonad.fold (𝟭 (Type 0)) zeroMap succMap
  have h0 : foldNat (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit) = 0 :=
    ConcreteCategory.congr_hom (freeMonad.η_comp_fold (𝟭 (Type 0)) zeroMap succMap) PUnit.unit
  have h1 : foldNat ((freeMonadIn (𝟭 (Type 0)) PUnit)
      (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit)) = 1 := by
    have hin := ConcreteCategory.congr_hom (freeMonad.in_comp_fold (𝟭 (Type 0)) zeroMap succMap)
      (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit)
    change foldNat ((freeMonadIn (𝟭 (Type 0)) PUnit)
        (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit)) =
      Nat.succ (foldNat (((freeMonad (𝟭 (Type 0))).η.app PUnit) PUnit.unit)) at hin
    rw [hin, h0]
  exact Nat.zero_ne_one (h0.symm.trans ((congrArg foldNat heq).trans h1))

end Witness

end Endofunctor

end CategoryTheory

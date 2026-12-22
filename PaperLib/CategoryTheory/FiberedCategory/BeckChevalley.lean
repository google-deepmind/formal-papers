module

public import TauCeti.CategoryTheory.Comma.Over

import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Beck–Chevalley Base-Change Transformations for Slice and Coslice Categories

Given a commutative square `h: CommSq t l r b` (`t ≫ r = l ≫ b`) in a category `C`, postcomposition
on slice categories defines an invertible covariant 2-square
`PaperLib.CategoryTheory.Over.mapTwoSquare h: Over.map l ⋙ Over.map b ⟶ Over.map t ⋙ Over.map r`.
When pullbacks along `t` and `b` exist, passing to the mate across the adjunctions
`Over.mapPullbackAdj t` (`Over.map t ⊣ Over.pullback t`) and `Over.mapPullbackAdj b`
(`Over.map b ⊣ Over.pullback b`) yields the Beck–Chevalley base-change natural transformation
`PaperLib.CategoryTheory.Over.beckChevalley h: Over.pullback t ⋙ Over.map l ⟶`
`Over.map r ⋙ Over.pullback b`.

We establish the componentwise universal-property projection laws of
`PaperLib.CategoryTheory.Over.beckChevalley h`, prove the sharp three-way equivalence between
`IsPullback t l r b`, invertibility of the natural transformation
`PaperLib.CategoryTheory.Over.beckChevalley h`, and invertibility of its single component at the
terminal slice object `Over.mk (𝟙 X)`, and prove coherence of
`PaperLib.CategoryTheory.Over.beckChevalley` with horizontal and vertical identity squares
(`Over.pullbackId`, `Over.mapId`) as well as vertical and horizontal pasting of commutative
squares (`Over.mapComp`, `Over.pullbackComp`). Dually, when pushouts along `l` and `r` exist, we
construct the coslice Beck–Chevalley transformation
`PaperLib.CategoryTheory.Under.beckChevalley h`
(`Under.map t ⋙ Under.pushout l ⟶ Under.pushout r ⋙ Under.map b`) and prove that it (or its
component at the initial coslice object `Under.mk (𝟙 X)`) is an isomorphism if and only if the
square is cocartesian (`IsPushout t l r b`). Finally, we exhibit concrete positive and negative
witnesses on `Bool` in `Type 0`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Over.mapTwoSquare`, `PaperLib.CategoryTheory.Over.mapTwoSquare_def`,
  `PaperLib.CategoryTheory.Over.mapTwoSquare_app_left`,
  `PaperLib.CategoryTheory.Over.instIsIsoMapTwoSquare`:
  invertible covariant 2-square on slice categories induced by a commutative square.
- `PaperLib.CategoryTheory.Over.beckChevalley`, `PaperLib.CategoryTheory.Over.beckChevalley_def`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left_fst`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left_snd`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left`:
  slice Beck–Chevalley base-change transformation and its pullback projection formulas.
- `PaperLib.CategoryTheory.Over.beckChevalleyNatIso`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_hom`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_inv_app_left_fst`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_inv_app_left_snd_comp`:
  slice Beck–Chevalley natural isomorphism associated to a pullback square and its inverse
  projection formulas.
- `PaperLib.CategoryTheory.Under.mapTwoSquare`,
  `PaperLib.CategoryTheory.Under.mapTwoSquare_def`,
  `PaperLib.CategoryTheory.Under.mapTwoSquare_app_right`,
  `PaperLib.CategoryTheory.Under.instIsIsoMapTwoSquare`,
  `PaperLib.CategoryTheory.Under.beckChevalley`,
  `PaperLib.CategoryTheory.Under.beckChevalley_def`,
  `PaperLib.CategoryTheory.Under.inl_beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.inl_beckChevalley_app_right_assoc`,
  `PaperLib.CategoryTheory.Under.inr_beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.inr_beckChevalley_app_right_assoc`,
  `PaperLib.CategoryTheory.Under.beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.beckChevalleyNatIso`,
  `PaperLib.CategoryTheory.Under.beckChevalleyNatIso_hom`:
  dual coslice 2-square, Beck–Chevalley cobase-change transformation, pushout injection formulas,
  and natural isomorphism.

## Main results

- `PaperLib.CategoryTheory.Over.isIso_beckChevalley_of_isPullback`,
  `PaperLib.CategoryTheory.Over.isPullback_of_isIso_beckChevalley_app_mk_id`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_iff_isPullback`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_app_mk_id_iff_isPullback`:
  sharp equivalence between cartesianness of the square and invertibility of
  `PaperLib.CategoryTheory.Over.beckChevalley` (globally or at `Over.mk (𝟙 X)`).
- `PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_horiz`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_horiz_app_comp_pullbackId_hom`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_horiz_app`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_vert`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app_left`,
  `PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app`,
  `PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app`:
  identity and pasting coherence laws for slice Beck–Chevalley transformations.
- `PaperLib.CategoryTheory.Under.isIso_beckChevalley_of_isPushout`,
  `PaperLib.CategoryTheory.Under.isPushout_of_isIso_beckChevalley_app_mk_id`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_iff_isPushout`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_app_mk_id_iff_isPushout`:
  dual coslice Beck–Chevalley sharp pushout characterization.
- `PaperLib.CategoryTheory.Over.isPullback_bool_id`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_bool_id`,
  `PaperLib.CategoryTheory.Over.commSq_bool_const_false`,
  `PaperLib.CategoryTheory.Over.not_isPullback_bool_const_false`,
  `PaperLib.CategoryTheory.Over.not_isIso_beckChevalley_bool_const_false`,
  `PaperLib.CategoryTheory.Under.isPushout_bool_id`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_bool_id`,
  `PaperLib.CategoryTheory.Under.commSq_bool_const_false_left`,
  `PaperLib.CategoryTheory.Under.not_isPushout_bool_const_false_left`,
  `PaperLib.CategoryTheory.Under.not_isIso_beckChevalley_bool_const_false_left`:
  concrete positive and negative witnesses on `Bool` in `Type 0`.

## Implementation notes

- section overview of commutative squares and
  Beck–Chevalley mate transformations.
-
  `PaperLib.CategoryTheory.Over.mapTwoSquare`,
  `PaperLib.CategoryTheory.Over.mapTwoSquare_def`,
  `PaperLib.CategoryTheory.Over.mapTwoSquare_app_left`,
  `PaperLib.CategoryTheory.Over.instIsIsoMapTwoSquare`,
  `PaperLib.CategoryTheory.Over.beckChevalley`,
  `PaperLib.CategoryTheory.Over.beckChevalley_def`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left_fst`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left_snd`,
  `PaperLib.CategoryTheory.Over.beckChevalley_app_left`.
-
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_of_isPullback`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_hom`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_inv_app_left_fst`,
  `PaperLib.CategoryTheory.Over.beckChevalleyNatIso_inv_app_left_snd_comp`,
  `PaperLib.CategoryTheory.Over.isPullback_of_isIso_beckChevalley_app_mk_id`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_iff_isPullback`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_app_mk_id_iff_isPullback`.
-
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_horiz`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_horiz_app_comp_pullbackId_hom`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_horiz_app`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_id_vert`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app`,
  `PaperLib.CategoryTheory.Over.beckChevalley_id_vert_app_left`,
  `PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_vert_comp_app`,
  `PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app_comp`,
  `PaperLib.CategoryTheory.Over.beckChevalley_horiz_comp_app`.
-
  `PaperLib.CategoryTheory.Under.mapTwoSquare`,
  `PaperLib.CategoryTheory.Under.mapTwoSquare_def`,
  `PaperLib.CategoryTheory.Under.mapTwoSquare_app_right`,
  `PaperLib.CategoryTheory.Under.instIsIsoMapTwoSquare`,
  `PaperLib.CategoryTheory.Under.beckChevalley`,
  `PaperLib.CategoryTheory.Under.beckChevalley_def`,
  `PaperLib.CategoryTheory.Under.inl_beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.inl_beckChevalley_app_right_assoc`,
  `PaperLib.CategoryTheory.Under.inr_beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.inr_beckChevalley_app_right_assoc`,
  `PaperLib.CategoryTheory.Under.beckChevalley_app_right`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_of_isPushout`,
  `PaperLib.CategoryTheory.Under.beckChevalleyNatIso`,
  `PaperLib.CategoryTheory.Under.beckChevalleyNatIso_hom`,
  `PaperLib.CategoryTheory.Under.isPushout_of_isIso_beckChevalley_app_mk_id`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_iff_isPushout`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_app_mk_id_iff_isPushout`,
  `PaperLib.CategoryTheory.Over.isPullback_bool_id`,
  `PaperLib.CategoryTheory.Over.isIso_beckChevalley_bool_id`,
  `PaperLib.CategoryTheory.Over.commSq_bool_const_false`,
  `PaperLib.CategoryTheory.Over.not_isPullback_bool_const_false`,
  `PaperLib.CategoryTheory.Over.not_isIso_beckChevalley_bool_const_false`,
  `PaperLib.CategoryTheory.Under.isPushout_bool_id`,
  `PaperLib.CategoryTheory.Under.isIso_beckChevalley_bool_id`,
  `PaperLib.CategoryTheory.Under.commSq_bool_const_false_left`,
  `PaperLib.CategoryTheory.Under.not_isPushout_bool_const_false_left`,
  `PaperLib.CategoryTheory.Under.not_isIso_beckChevalley_bool_const_false_left`.

## References

* Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press, 2002, ISBN 978-0-19-853425-9, doi:10.1093/oso/9780198515982.001.0001.
* Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits

universe v u

namespace Over

attribute [local instance] hasPullback_of_right_iso

section Square

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}

/-- The invertible covariant 2-square `Over.map l ⋙ Over.map b ⟶ Over.map t ⋙ Over.map r` on
slice categories induced by a commutative square `h : CommSq t l r b` (`t ≫ r = l ≫ b`). -/
@[expose]
def mapTwoSquare (h : CommSq t l r b) :
    TwoSquare (_root_.CategoryTheory.Over.map l) (_root_.CategoryTheory.Over.map t)
      (_root_.CategoryTheory.Over.map b) (_root_.CategoryTheory.Over.map r) :=
  (_root_.CategoryTheory.Over.mapComp l b).inv ≫
    (_root_.CategoryTheory.Over.mapCongr (l ≫ b) (t ≫ r) h.w.symm).hom ≫
    (_root_.CategoryTheory.Over.mapComp t r).hom

/-- Unfolded definition of `PaperLib.CategoryTheory.Over.mapTwoSquare` in terms of `Over.mapComp`
and `Over.mapCongr`. -/
theorem mapTwoSquare_def (h : CommSq t l r b) :
    mapTwoSquare h =
      (_root_.CategoryTheory.Over.mapComp l b).inv ≫
        (_root_.CategoryTheory.Over.mapCongr (l ≫ b) (t ≫ r) h.w.symm).hom ≫
        (_root_.CategoryTheory.Over.mapComp t r).hom :=
  rfl

/-- The underlying morphism in `C` of the component `(Over.mapTwoSquare h).app A` is `𝟙 A.left`. -/
@[simp, grind =]
theorem mapTwoSquare_app_left (h : CommSq t l r b) (A : Over W) :
    ((mapTwoSquare h).app A).left = 𝟙 A.left := by
  simp [mapTwoSquare_def]

/-- For every commutative square `h : CommSq t l r b`, the covariant slice 2-square
`Over.mapTwoSquare h` is a natural isomorphism. -/
instance instIsIsoMapTwoSquare (h : CommSq t l r b) : IsIso (mapTwoSquare h) := by
  rw [mapTwoSquare_def]
  infer_instance

section BeckChevalley

variable [HasPullbacksAlong t] [HasPullbacksAlong b]

/-- The Beck–Chevalley base-change natural transformation
`Over.pullback t ⋙ Over.map l ⟶ Over.map r ⋙ Over.pullback b` associated to a commutative square
`h : CommSq t l r b`, defined as the mate of `Over.mapTwoSquare h` under the postcomposition–base
change adjunctions `Over.mapPullbackAdj t` and `Over.mapPullbackAdj b`. -/
@[expose]
noncomputable def beckChevalley (h : CommSq t l r b) :
    TwoSquare (_root_.CategoryTheory.Over.pullback t) (_root_.CategoryTheory.Over.map r)
      (_root_.CategoryTheory.Over.map l) (_root_.CategoryTheory.Over.pullback b) :=
  mateEquiv (_root_.CategoryTheory.Over.mapPullbackAdj t)
    (_root_.CategoryTheory.Over.mapPullbackAdj b) (mapTwoSquare h)

/-- Definitional characterization of `PaperLib.CategoryTheory.Over.beckChevalley` as the mate of
`Over.mapTwoSquare` across `Over.mapPullbackAdj`. -/
theorem beckChevalley_def (h : CommSq t l r b) :
    beckChevalley h =
      mateEquiv (_root_.CategoryTheory.Over.mapPullbackAdj t)
        (_root_.CategoryTheory.Over.mapPullbackAdj b) (mapTwoSquare h) :=
  rfl

/-- Postcomposing the underlying morphism of `(Over.beckChevalley h).app A` with the first
projection `Limits.pullback.fst (A.hom ≫ r) b` recovers `Limits.pullback.fst A.hom t`. -/
@[reassoc (attr := simp), grind =]
theorem beckChevalley_app_left_fst (h : CommSq t l r b) (A : Over X) :
    ((beckChevalley h).app A).left ≫ Limits.pullback.fst (A.hom ≫ r) b =
      Limits.pullback.fst A.hom t := by
  simp [beckChevalley_def]

/-- Postcomposing the underlying morphism of `(Over.beckChevalley h).app A` with the second
projection `Limits.pullback.snd (A.hom ≫ r) b` yields `Limits.pullback.snd A.hom t ≫ l`. -/
@[reassoc (attr := simp), grind =]
theorem beckChevalley_app_left_snd (h : CommSq t l r b) (A : Over X) :
    ((beckChevalley h).app A).left ≫ Limits.pullback.snd (A.hom ≫ r) b =
      Limits.pullback.snd A.hom t ≫ l :=
  _root_.CategoryTheory.Over.w ((beckChevalley h).app A)

/-- Explicit `Limits.pullback.lift` formula for the underlying morphism in `C` of the component
`(Over.beckChevalley h).app A` at an object `A : Over X`. -/
theorem beckChevalley_app_left (h : CommSq t l r b) (A : Over X) :
    ((beckChevalley h).app A).left =
      Limits.pullback.lift (Limits.pullback.fst A.hom t) (Limits.pullback.snd A.hom t ≫ l)
        (by simp [← h.w, Limits.pullback.condition_assoc]) := by
  apply Limits.pullback.hom_ext <;> simp

/-- If `h : IsPullback t l r b` is a pullback square with pullbacks along `t` and `b`, then the
Beck–Chevalley transformation `Over.beckChevalley h.toCommSq` is a natural isomorphism. -/
theorem isIso_beckChevalley_of_isPullback (h : IsPullback t l r b) :
    IsIso (beckChevalley h.toCommSq) := by
  have (A : Over X) : IsIso ((beckChevalley h.toCommSq).app A) := by
    have hpaste := (IsPullback.of_hasPullback A.hom t).paste_vert h
    have heq : ((beckChevalley h.toCommSq).app A).left = hpaste.isoPullback.hom := by
      apply Limits.pullback.hom_ext <;> simp
    have : IsIso ((_root_.CategoryTheory.Over.forget Y).map
        ((beckChevalley h.toCommSq).app A)) := by
      change IsIso ((beckChevalley h.toCommSq).app A).left
      rw [heq]
      infer_instance
    exact isIso_of_reflects_iso ((beckChevalley h.toCommSq).app A)
      (_root_.CategoryTheory.Over.forget Y)
  exact NatIso.isIso_of_isIso_app (beckChevalley h.toCommSq)

/-- The Beck–Chevalley natural isomorphism
`Over.pullback t ⋙ Over.map l ≅ Over.map r ⋙ Over.pullback b` associated to a pullback square
`h : IsPullback t l r b`. -/
@[expose]
noncomputable def beckChevalleyNatIso (h : IsPullback t l r b) :
    _root_.CategoryTheory.Over.pullback t ⋙ _root_.CategoryTheory.Over.map l ≅
      _root_.CategoryTheory.Over.map r ⋙ _root_.CategoryTheory.Over.pullback b :=
  have := isIso_beckChevalley_of_isPullback h
  asIso (beckChevalley h.toCommSq)

/-- The forward natural transformation of `Over.beckChevalleyNatIso h` is
`Over.beckChevalley h.toCommSq`. -/
@[simp, grind =]
theorem beckChevalleyNatIso_hom (h : IsPullback t l r b) :
    (beckChevalleyNatIso h).hom = beckChevalley h.toCommSq :=
  rfl

/-- Postcomposing the underlying morphism of `(Over.beckChevalleyNatIso h).inv.app A` with the
first projection `Limits.pullback.fst A.hom t` yields `Limits.pullback.fst (A.hom ≫ r) b`. -/
@[reassoc (attr := simp)]
theorem beckChevalleyNatIso_inv_app_left_fst (h : IsPullback t l r b) (A : Over X) :
    ((beckChevalleyNatIso h).inv.app A).left ≫ Limits.pullback.fst A.hom t =
      Limits.pullback.fst (A.hom ≫ r) b := by
  have hinv := congrArg CommaMorphism.left ((beckChevalleyNatIso h).inv_hom_id_app A)
  simpa using congrArg (· ≫ Limits.pullback.fst (A.hom ≫ r) b) hinv

/-- Postcomposing the underlying morphism of `(Over.beckChevalleyNatIso h).inv.app A` with
`Limits.pullback.snd A.hom t ≫ l` yields `Limits.pullback.snd (A.hom ≫ r) b`. -/
@[reassoc (attr := simp)]
theorem beckChevalleyNatIso_inv_app_left_snd_comp (h : IsPullback t l r b) (A : Over X) :
    ((beckChevalleyNatIso h).inv.app A).left ≫ Limits.pullback.snd A.hom t ≫ l =
      Limits.pullback.snd (A.hom ≫ r) b := by
  simpa using _root_.CategoryTheory.Over.w ((beckChevalleyNatIso h).inv.app A)

/-- Converse of slice Beck–Chevalley at the terminal object `Over.mk (𝟙 X)`: if the single
component `(Over.beckChevalley h).app (Over.mk (𝟙 X))` is an isomorphism in `Over Y`, then the
underlying commutative square `h : CommSq t l r b` is a pullback square. -/
theorem isPullback_of_isIso_beckChevalley_app_mk_id (h : CommSq t l r b)
    [IsIso ((beckChevalley h).app (_root_.CategoryTheory.Over.mk (𝟙 X)))] :
    IsPullback t l r b := by
  let e₁ : W ≅ Limits.pullback (𝟙 X) t := (IsPullback.id_vert t).isoPullback
  let e₂ : Limits.pullback (𝟙 X) t ≅ Limits.pullback (𝟙 X ≫ r) b :=
    asIso (((beckChevalley h).app (_root_.CategoryTheory.Over.mk (𝟙 X))).left)
  let e₃ : Limits.pullback (𝟙 X ≫ r) b ≅ Limits.pullback r b :=
    Limits.pullback.congrHom (Category.id_comp r) rfl
  refine IsPullback.of_iso_pullback h (e₁ ≪≫ e₂ ≪≫ e₃) ?_ ?_
  · simp only [Iso.trans_hom, Category.assoc]
    have h₃ : e₃.hom ≫ Limits.pullback.fst r b = Limits.pullback.fst (𝟙 X ≫ r) b := by
      rw [← Iso.eq_inv_comp]
      simp [e₃]
    have h₂ : e₂.hom ≫ Limits.pullback.fst (𝟙 X ≫ r) b = Limits.pullback.fst (𝟙 X) t :=
      beckChevalley_app_left_fst h (_root_.CategoryTheory.Over.mk (𝟙 X))
    rw [h₃, h₂]
    exact (IsPullback.id_vert t).isoPullback_hom_fst
  · simp only [Iso.trans_hom, Category.assoc]
    have h₃ : e₃.hom ≫ Limits.pullback.snd r b = Limits.pullback.snd (𝟙 X ≫ r) b := by
      rw [← Iso.eq_inv_comp]
      simp [e₃]
    have h₂ : e₂.hom ≫ Limits.pullback.snd (𝟙 X ≫ r) b = Limits.pullback.snd (𝟙 X) t ≫ l :=
      beckChevalley_app_left_snd h (_root_.CategoryTheory.Over.mk (𝟙 X))
    rw [h₃, h₂]
    simp [e₁]

/-- Sharp slice Beck–Chevalley theorem: for a commutative square `h : CommSq t l r b` with
pullbacks along `t` and `b`, the natural transformation `Over.beckChevalley h` is an isomorphism
if and only if `IsPullback t l r b`. -/
theorem isIso_beckChevalley_iff_isPullback (h : CommSq t l r b) :
    IsIso (beckChevalley h) ↔ IsPullback t l r b :=
  ⟨fun _ ↦ isPullback_of_isIso_beckChevalley_app_mk_id h,
    fun hp ↦ isIso_beckChevalley_of_isPullback hp⟩

/-- Sharp pointwise slice Beck–Chevalley criterion: the single component of `Over.beckChevalley h`
at `Over.mk (𝟙 X)` is an isomorphism in `Over Y` if and only if `IsPullback t l r b`. -/
theorem isIso_beckChevalley_app_mk_id_iff_isPullback (h : CommSq t l r b) :
    IsIso ((beckChevalley h).app (_root_.CategoryTheory.Over.mk (𝟙 X))) ↔ IsPullback t l r b :=
  ⟨fun _ ↦ isPullback_of_isIso_beckChevalley_app_mk_id h, fun hp ↦ by
    have := isIso_beckChevalley_of_isPullback hp
    infer_instance⟩

end BeckChevalley

end Square

section Pasting

variable {C : Type u} [Category.{v} C]

/-- For any morphism `f : X ⟶ Y`, the Beck–Chevalley transformation of the horizontal-identity
square `h : CommSq (𝟙 X) f f (𝟙 Y)` is a natural isomorphism. -/
theorem isIso_beckChevalley_id_horiz {X Y : C} {f : X ⟶ Y} (h : CommSq (𝟙 X) f f (𝟙 Y)) :
    IsIso (beckChevalley h) :=
  isIso_beckChevalley_of_isPullback (IsPullback.id_horiz f)

/-- Compatibility of `Over.beckChevalley` on a horizontal-identity square
`h : CommSq (𝟙 X) f f (𝟙 Y)` with the identity-base-change isomorphism `Over.pullbackId`. -/
@[reassoc]
theorem beckChevalley_id_horiz_app_comp_pullbackId_hom {X Y : C} {f : X ⟶ Y}
    (h : CommSq (𝟙 X) f f (𝟙 Y)) (A : Over X) :
    (beckChevalley h).app A ≫
        _root_.CategoryTheory.Over.pullbackId.hom.app
          ((_root_.CategoryTheory.Over.map f).obj A) =
      (_root_.CategoryTheory.Over.map f).map
        (_root_.CategoryTheory.Over.pullbackId.hom.app A) := by
  have hsq :
      (beckChevalley h).whiskerBottom _root_.CategoryTheory.Over.pullbackId.hom =
        (TwoSquare.hId (_root_.CategoryTheory.Over.map f)).whiskerTop
          _root_.CategoryTheory.Over.pullbackId.hom := by
    have hL := mateEquiv_conjugateEquiv_vcomp (_root_.CategoryTheory.Over.mapPullbackAdj (𝟙 X))
      (_root_.CategoryTheory.Over.mapPullbackAdj (𝟙 Y)) (Adjunction.id (C := Over Y))
      (mapTwoSquare h) (_root_.CategoryTheory.Over.mapId Y).inv
    have hR := conjugateEquiv_mateEquiv_vcomp (_root_.CategoryTheory.Over.mapPullbackAdj (𝟙 X))
      (Adjunction.id (C := Over X)) (Adjunction.id (C := Over Y))
      (_root_.CategoryTheory.Over.mapId X).inv (TwoSquare.vId (_root_.CategoryTheory.Over.map f))
    have hid : (mateEquiv (Adjunction.id (C := Over X)) (Adjunction.id (C := Over Y))
        (TwoSquare.vId (_root_.CategoryTheory.Over.map f)) :
          TwoSquare (𝟭 (Over X)) (_root_.CategoryTheory.Over.map f)
            (_root_.CategoryTheory.Over.map f) (𝟭 (Over Y))) =
        TwoSquare.hId (_root_.CategoryTheory.Over.map f) := by
      rw [mateEquiv_adjunction_id]
      ext B
      simp
    rw [hid] at hR
    refine (hL.symm.trans ?_).trans hR
    congr 1
    ext B
    simp
  simpa using congr_app hsq A

/-- Explicit component formula for `Over.beckChevalley` on a horizontal-identity square
`h : CommSq (𝟙 X) f f (𝟙 Y)` in terms of `Over.pullbackId`. -/
theorem beckChevalley_id_horiz_app {X Y : C} {f : X ⟶ Y}
    (h : CommSq (𝟙 X) f f (𝟙 Y)) (A : Over X) :
    (beckChevalley h).app A =
      (_root_.CategoryTheory.Over.map f).map (_root_.CategoryTheory.Over.pullbackId.hom.app A) ≫
        _root_.CategoryTheory.Over.pullbackId.inv.app
          ((_root_.CategoryTheory.Over.map f).obj A) := by
  rw [← Iso.app_inv, Iso.eq_comp_inv, Iso.app_hom]
  exact beckChevalley_id_horiz_app_comp_pullbackId_hom h A

/-- For any morphism `f : X ⟶ Y` admitting pullbacks along `f`, the Beck–Chevalley transformation
of the vertical-identity square `h : CommSq f (𝟙 X) (𝟙 Y) f` is a natural isomorphism. -/
theorem isIso_beckChevalley_id_vert {X Y : C} {f : X ⟶ Y} [HasPullbacksAlong f]
    (h : CommSq f (𝟙 X) (𝟙 Y) f) : IsIso (beckChevalley h) :=
  isIso_beckChevalley_of_isPullback (IsPullback.id_vert f)

/-- Compatibility of `Over.beckChevalley` on a vertical-identity square
`h : CommSq f (𝟙 X) (𝟙 Y) f` with the identity-postcomposition isomorphisms `Over.mapId`. -/
@[reassoc]
theorem beckChevalley_id_vert_app_comp {X Y : C} {f : X ⟶ Y} [HasPullbacksAlong f]
    (h : CommSq f (𝟙 X) (𝟙 Y) f) (A : Over Y) :
    (beckChevalley h).app A ≫
        (_root_.CategoryTheory.Over.pullback f).map
          ((_root_.CategoryTheory.Over.mapId Y).hom.app A) =
      (_root_.CategoryTheory.Over.mapId X).hom.app
        ((_root_.CategoryTheory.Over.pullback f).obj A) := by
  ext1
  apply Limits.pullback.hom_ext <;> simp

/-- Explicit component formula in `Over X` for `Over.beckChevalley` on a vertical-identity square
`h : CommSq f (𝟙 X) (𝟙 Y) f` in terms of `Over.mapId`. -/
theorem beckChevalley_id_vert_app {X Y : C} {f : X ⟶ Y} [HasPullbacksAlong f]
    (h : CommSq f (𝟙 X) (𝟙 Y) f) (A : Over Y) :
    (beckChevalley h).app A =
      (_root_.CategoryTheory.Over.mapId X).hom.app
          ((_root_.CategoryTheory.Over.pullback f).obj A) ≫
        (_root_.CategoryTheory.Over.pullback f).map
          ((_root_.CategoryTheory.Over.mapId Y).inv.app A) := by
  ext1
  apply Limits.pullback.hom_ext <;> simp

/-- Underlying-morphism formula in `C` for `Over.beckChevalley` on a vertical-identity square
`h : CommSq f (𝟙 X) (𝟙 Y) f` via `Limits.pullback.congrHom`. -/
theorem beckChevalley_id_vert_app_left {X Y : C} {f : X ⟶ Y} [HasPullbacksAlong f]
    (h : CommSq f (𝟙 X) (𝟙 Y) f) (A : Over Y) :
    ((beckChevalley h).app A).left =
      (Limits.pullback.congrHom (Category.comp_id A.hom) rfl).inv := by
  apply Limits.pullback.hom_ext <;> simp

/-- Vertical pasting coherence for `Over.beckChevalley`: for vertically composable commutative
squares `h₁ : CommSq t l₁ r₁ m` and `h₂ : CommSq m l₂ r₂ b`, the Beck–Chevalley transformation of
`h₁.vert_comp h₂` commutes with the vertical composite of `beckChevalley h₁` and `beckChevalley h₂`
along `Over.mapComp l₁ l₂` and `Over.mapComp r₁ r₂`. -/
@[reassoc]
theorem beckChevalley_vert_comp_app_comp {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong m] [HasPullbacksAlong b]
    (h₁ : CommSq t l₁ r₁ m) (h₂ : CommSq m l₂ r₂ b) (A : Over X) :
    (beckChevalley (h₁.vert_comp h₂)).app A ≫
        (_root_.CategoryTheory.Over.pullback b).map
          ((_root_.CategoryTheory.Over.mapComp r₁ r₂).hom.app A) =
      (_root_.CategoryTheory.Over.mapComp l₁ l₂).hom.app
          ((_root_.CategoryTheory.Over.pullback t).obj A) ≫
        (_root_.CategoryTheory.Over.map l₂).map ((beckChevalley h₁).app A) ≫
          (beckChevalley h₂).app ((_root_.CategoryTheory.Over.map r₁).obj A) := by
  ext1
  apply Limits.pullback.hom_ext
  · simp only [Functor.comp_obj, _root_.CategoryTheory.Over.map_obj_left,
      _root_.CategoryTheory.Over.pullback_obj_left, _root_.CategoryTheory.Over.map_obj_hom,
      _root_.CategoryTheory.Over.comp_left, _root_.CategoryTheory.Over.pullback_map_left,
      _root_.CategoryTheory.Over.mapComp_hom_app_left, comp_id, assoc, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app, beckChevalley_app_left_fst,
      _root_.CategoryTheory.Over.map_map_left, id_comp]
    exact ((congrArg (_root_.CategoryTheory.Over.Hom.left ((beckChevalley h₁).app A) ≫ ·)
      (beckChevalley_app_left_fst h₂ ((_root_.CategoryTheory.Over.map r₁).obj A))).trans
      (beckChevalley_app_left_fst h₁ A)).symm
  · simp only [Functor.comp_obj, _root_.CategoryTheory.Over.map_obj_left,
      _root_.CategoryTheory.Over.pullback_obj_left, _root_.CategoryTheory.Over.map_obj_hom,
      _root_.CategoryTheory.Over.comp_left, _root_.CategoryTheory.Over.pullback_map_left,
      _root_.CategoryTheory.Over.mapComp_hom_app_left, comp_id, assoc, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app, beckChevalley_app_left_snd,
      _root_.CategoryTheory.Over.map_map_left, id_comp]
    exact ((congrArg (_root_.CategoryTheory.Over.Hom.left ((beckChevalley h₁).app A) ≫ ·)
      (beckChevalley_app_left_snd h₂ ((_root_.CategoryTheory.Over.map r₁).obj A))).trans
      (beckChevalley_app_left_snd_assoc h₁ A l₂)).symm

/-- Explicit component decomposition for `Over.beckChevalley (h₁.vert_comp h₂)` on vertically
pasted commutative squares. -/
theorem beckChevalley_vert_comp_app {W X Y₁ Z₁ Y₂ Z₂ : C}
    {t : W ⟶ X} {l₁ : W ⟶ Y₁} {r₁ : X ⟶ Z₁} {m : Y₁ ⟶ Z₁}
    {l₂ : Y₁ ⟶ Y₂} {r₂ : Z₁ ⟶ Z₂} {b : Y₂ ⟶ Z₂}
    [HasPullbacksAlong t] [HasPullbacksAlong m] [HasPullbacksAlong b]
    (h₁ : CommSq t l₁ r₁ m) (h₂ : CommSq m l₂ r₂ b) (A : Over X) :
    (beckChevalley (h₁.vert_comp h₂)).app A =
      (_root_.CategoryTheory.Over.mapComp l₁ l₂).hom.app
          ((_root_.CategoryTheory.Over.pullback t).obj A) ≫
        (_root_.CategoryTheory.Over.map l₂).map ((beckChevalley h₁).app A) ≫
          (beckChevalley h₂).app ((_root_.CategoryTheory.Over.map r₁).obj A) ≫
            (_root_.CategoryTheory.Over.pullback b).map
              ((_root_.CategoryTheory.Over.mapComp r₁ r₂).inv.app A) := by
  let e := (_root_.CategoryTheory.Over.pullback b).mapIso
    ((_root_.CategoryTheory.Over.mapComp r₁ r₂).app A)
  rw [← cancel_mono e.hom]
  simpa [e, ← (_root_.CategoryTheory.Over.pullback b).map_comp] using
    beckChevalley_vert_comp_app_comp h₁ h₂ A

/-- Horizontal pasting coherence for `Over.beckChevalley`: for horizontally composable commutative
squares `h₁ : CommSq t₁ l m b₁` and `h₂ : CommSq t₂ m r b₂`, postcomposing
`(beckChevalley (h₁.horiz_comp h₂)).app A` with `(Over.pullbackComp b₁ b₂).hom.app` factors through
`(Over.pullbackComp t₁ t₂).hom.app`, `beckChevalley h₁`, and `beckChevalley h₂`. -/
@[reassoc]
theorem beckChevalley_horiz_comp_app_comp {W₁ W₂ X Y₁ Y₂ Z : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : CommSq t₁ l m b₁) (h₂ : CommSq t₂ m r b₂) (A : Over X) :
    (beckChevalley (h₁.horiz_comp h₂)).app A ≫
        (_root_.CategoryTheory.Over.pullbackComp b₁ b₂).hom.app
          ((_root_.CategoryTheory.Over.map r).obj A) =
      (_root_.CategoryTheory.Over.map l).map
          ((_root_.CategoryTheory.Over.pullbackComp t₁ t₂).hom.app A) ≫
        (beckChevalley h₁).app ((_root_.CategoryTheory.Over.pullback t₂).obj A) ≫
          (_root_.CategoryTheory.Over.pullback b₁).map ((beckChevalley h₂).app A) := by
  have hsq :
      (beckChevalley (h₁.horiz_comp h₂)).whiskerBottom
          (_root_.CategoryTheory.Over.pullbackComp b₁ b₂).hom =
        (TwoSquare.hComp (beckChevalley h₂) (beckChevalley h₁)).whiskerTop
          (_root_.CategoryTheory.Over.pullbackComp t₁ t₂).hom := by
    have hL := mateEquiv_conjugateEquiv_vcomp
      (_root_.CategoryTheory.Over.mapPullbackAdj (t₁ ≫ t₂))
      (_root_.CategoryTheory.Over.mapPullbackAdj (b₁ ≫ b₂))
      ((_root_.CategoryTheory.Over.mapPullbackAdj b₁).comp
        (_root_.CategoryTheory.Over.mapPullbackAdj b₂))
      (mapTwoSquare (h₁.horiz_comp h₂)) (_root_.CategoryTheory.Over.mapComp b₁ b₂).inv
    have hR := conjugateEquiv_mateEquiv_vcomp
      (_root_.CategoryTheory.Over.mapPullbackAdj (t₁ ≫ t₂))
      ((_root_.CategoryTheory.Over.mapPullbackAdj t₁).comp
        (_root_.CategoryTheory.Over.mapPullbackAdj t₂))
      ((_root_.CategoryTheory.Over.mapPullbackAdj b₁).comp
        (_root_.CategoryTheory.Over.mapPullbackAdj b₂))
      (_root_.CategoryTheory.Over.mapComp t₁ t₂).inv
      (TwoSquare.vComp (mapTwoSquare h₁) (mapTwoSquare h₂))
    rw [mateEquiv_hcomp] at hR
    refine (hL.symm.trans ?_).trans hR
    congr 1
    ext B
    simp
  simpa using congr_app hsq A

/-- Explicit component decomposition for `Over.beckChevalley (h₁.horiz_comp h₂)` on horizontally
pasted commutative squares. -/
theorem beckChevalley_horiz_comp_app {W₁ W₂ X Y₁ Y₂ Z : C}
    {t₁ : W₁ ⟶ W₂} {t₂ : W₂ ⟶ X} {l : W₁ ⟶ Y₁} {m : W₂ ⟶ Y₂} {r : X ⟶ Z}
    {b₁ : Y₁ ⟶ Y₂} {b₂ : Y₂ ⟶ Z}
    [HasPullbacksAlong t₁] [HasPullbacksAlong t₂] [HasPullbacksAlong b₁] [HasPullbacksAlong b₂]
    (h₁ : CommSq t₁ l m b₁) (h₂ : CommSq t₂ m r b₂) (A : Over X) :
    (beckChevalley (h₁.horiz_comp h₂)).app A =
      (_root_.CategoryTheory.Over.map l).map
          ((_root_.CategoryTheory.Over.pullbackComp t₁ t₂).hom.app A) ≫
        (beckChevalley h₁).app ((_root_.CategoryTheory.Over.pullback t₂).obj A) ≫
          (_root_.CategoryTheory.Over.pullback b₁).map ((beckChevalley h₂).app A) ≫
            (_root_.CategoryTheory.Over.pullbackComp b₁ b₂).inv.app
              ((_root_.CategoryTheory.Over.map r).obj A) := by
  rw [← Iso.app_inv, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Iso.app_hom]
  simpa [Category.assoc] using beckChevalley_horiz_comp_app_comp h₁ h₂ A

end Pasting

section Witnesses

/-- Concrete positive witness on `Bool` in `Type 0`: the identity square on `Bool` is a pullback
square. -/
theorem isPullback_bool_id : IsPullback (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) :=
  IsPullback.id_horiz (𝟙 Bool)

/-- Concrete positive witness on `Bool` in `Type 0`: the slice Beck–Chevalley transformation of the
identity square on `Bool` is a natural isomorphism. -/
theorem isIso_beckChevalley_bool_id :
    IsIso (Over.beckChevalley isPullback_bool_id.toCommSq) :=
  isIso_beckChevalley_of_isPullback isPullback_bool_id

/-- Concrete commutative square on `Bool` in `Type 0` with identity top and left edges and
constant-`false` right and bottom edges. -/
theorem commSq_bool_const_false :
    CommSq (𝟙 Bool) (𝟙 Bool) (TypeCat.ofHom (Function.const Bool false))
      (TypeCat.ofHom (Function.const Bool false)) :=
  ⟨rfl⟩

/-- Concrete negative witness on `Bool` in `Type 0`: the degenerate constant-`false` square
`Over.commSq_bool_const_false` is not a pullback square. -/
theorem not_isPullback_bool_const_false :
    ¬ IsPullback (𝟙 Bool) (𝟙 Bool) (TypeCat.ofHom (Function.const Bool false))
        (TypeCat.ofHom (Function.const Bool false)) := by
  intro hp
  obtain ⟨l, hl₁, hl₂⟩ := hp.exists_lift (TypeCat.ofHom (Function.const Bool false))
    (TypeCat.ofHom (Function.const Bool true)) rfl
  rw [Category.comp_id] at hl₁ hl₂
  have hfalse : (false : Bool) = true :=
    ConcreteCategory.congr_hom (hl₁.symm.trans hl₂) true
  exact Bool.false_ne_true hfalse

/-- Concrete negative witness on `Bool` in `Type 0`: the slice Beck–Chevalley transformation of the
degenerate constant-`false` square `Over.commSq_bool_const_false` is not an isomorphism. -/
theorem not_isIso_beckChevalley_bool_const_false :
    ¬ IsIso (Over.beckChevalley commSq_bool_const_false) := by
  rw [isIso_beckChevalley_iff_isPullback]
  exact not_isPullback_bool_const_false

end Witnesses

end Over

namespace Under

section Square

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}

/-- The invertible contravariant-base 2-square
`Under.map r ⋙ Under.map t ⟶ Under.map b ⋙ Under.map l` on coslice categories induced by a
commutative square `h : CommSq t l r b` (`t ≫ r = l ≫ b`). -/
@[expose]
def mapTwoSquare (h : CommSq t l r b) :
    TwoSquare (_root_.CategoryTheory.Under.map r) (_root_.CategoryTheory.Under.map b)
      (_root_.CategoryTheory.Under.map t) (_root_.CategoryTheory.Under.map l) :=
  (_root_.CategoryTheory.Under.mapComp t r).inv ≫
    (_root_.CategoryTheory.Under.mapCongr (t ≫ r) (l ≫ b) h.w).hom ≫
    (_root_.CategoryTheory.Under.mapComp l b).hom

/-- Unfolded definition of `PaperLib.CategoryTheory.Under.mapTwoSquare` in terms of `Under.mapComp`
and `Under.mapCongr`. -/
theorem mapTwoSquare_def (h : CommSq t l r b) :
    mapTwoSquare h =
      (_root_.CategoryTheory.Under.mapComp t r).inv ≫
        (_root_.CategoryTheory.Under.mapCongr (t ≫ r) (l ≫ b) h.w).hom ≫
        (_root_.CategoryTheory.Under.mapComp l b).hom :=
  rfl

/-- The underlying morphism in `C` of the component `(Under.mapTwoSquare h).app A` is `𝟙 A.right`.
-/
@[simp, grind =]
theorem mapTwoSquare_app_right (h : CommSq t l r b) (A : Under Z) :
    ((mapTwoSquare h).app A).right = 𝟙 A.right := by
  simp [mapTwoSquare_def]

/-- For every commutative square `h : CommSq t l r b`, the coslice 2-square `Under.mapTwoSquare h`
is a natural isomorphism. -/
instance instIsIsoMapTwoSquare (h : CommSq t l r b) : IsIso (mapTwoSquare h) := by
  rw [mapTwoSquare_def]
  infer_instance

section BeckChevalley

variable [HasPushoutsAlong l] [HasPushoutsAlong r]

/-- The coslice Beck–Chevalley cobase-change natural transformation
`Under.map t ⋙ Under.pushout l ⟶ Under.pushout r ⋙ Under.map b` associated to a commutative square
`h : CommSq t l r b`, defined as the inverse mate of `Under.mapTwoSquare h` across the adjunctions
`Under.mapPushoutAdj r` (`Under.pushout r ⊣ Under.map r`) and `Under.mapPushoutAdj l`
(`Under.pushout l ⊣ Under.map l`). -/
@[expose]
noncomputable def beckChevalley (h : CommSq t l r b) :
    TwoSquare (_root_.CategoryTheory.Under.map t) (_root_.CategoryTheory.Under.pushout r)
      (_root_.CategoryTheory.Under.pushout l) (_root_.CategoryTheory.Under.map b) :=
  (mateEquiv (_root_.CategoryTheory.Under.mapPushoutAdj r)
    (_root_.CategoryTheory.Under.mapPushoutAdj l)).symm (mapTwoSquare h)

/-- Definitional characterization of `PaperLib.CategoryTheory.Under.beckChevalley` via
`mateEquiv.symm` across `Under.mapPushoutAdj`. -/
theorem beckChevalley_def (h : CommSq t l r b) :
    beckChevalley h =
      (mateEquiv (_root_.CategoryTheory.Under.mapPushoutAdj r)
        (_root_.CategoryTheory.Under.mapPushoutAdj l)).symm (mapTwoSquare h) :=
  rfl

/-- Precomposing the underlying morphism of `(Under.beckChevalley h).app A` with the first pushout
injection `Limits.pushout.inl (t ≫ A.hom) l` recovers `Limits.pushout.inl A.hom r`. -/
@[simp, grind =]
theorem inl_beckChevalley_app_right (h : CommSq t l r b) (A : Under X) :
    dsimp% Limits.pushout.inl (t ≫ A.hom) l ≫ ((beckChevalley h).app A).right =
      Limits.pushout.inl A.hom r := by
  have hu := congrArg (_root_.CategoryTheory.Under.forget W).map
    (unit_mateEquiv_symm (_root_.CategoryTheory.Under.mapPushoutAdj r)
      (_root_.CategoryTheory.Under.mapPushoutAdj l) (mapTwoSquare h) A).symm
  rw [← beckChevalley_def, Functor.map_comp, Functor.map_comp,
    _root_.CategoryTheory.Under.mapPushoutAdj_unit_app,
    _root_.CategoryTheory.Under.mapPushoutAdj_unit_app] at hu
  exact (hu.trans (congrArg _
      (mapTwoSquare_app_right h ((_root_.CategoryTheory.Under.pushout r).obj A)))).trans
    (Category.comp_id (Limits.pushout.inl A.hom r))

/-- Reassociated form of `Under.inl_beckChevalley_app_right` for postcomposition with `f`. -/
@[simp, grind =]
theorem inl_beckChevalley_app_right_assoc (h : CommSq t l r b) (A : Under X) {Z' : C}
    (f : Limits.pushout A.hom r ⟶ Z') :
    dsimp% Limits.pushout.inl (t ≫ A.hom) l ≫ ((beckChevalley h).app A).right ≫ f =
      Limits.pushout.inl A.hom r ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (inl_beckChevalley_app_right h A))

/-- Precomposing the underlying morphism of `(Under.beckChevalley h).app A` with the second pushout
injection `Limits.pushout.inr (t ≫ A.hom) l` yields `b ≫ Limits.pushout.inr A.hom r`. -/
@[simp, grind =]
theorem inr_beckChevalley_app_right (h : CommSq t l r b) (A : Under X) :
    dsimp% Limits.pushout.inr (t ≫ A.hom) l ≫ ((beckChevalley h).app A).right =
      b ≫ Limits.pushout.inr A.hom r :=
  _root_.CategoryTheory.Under.w ((beckChevalley h).app A)

/-- Reassociated form of `Under.inr_beckChevalley_app_right` for postcomposition with `f`. -/
@[simp, grind =]
theorem inr_beckChevalley_app_right_assoc (h : CommSq t l r b) (A : Under X) {Z' : C}
    (f : Limits.pushout A.hom r ⟶ Z') :
    dsimp% Limits.pushout.inr (t ≫ A.hom) l ≫ ((beckChevalley h).app A).right ≫ f =
      b ≫ Limits.pushout.inr A.hom r ≫ f :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) (inr_beckChevalley_app_right h A)).trans (Category.assoc _ _ _))

/-- Explicit `Limits.pushout.desc` formula for the underlying morphism in `C` of the component
`(Under.beckChevalley h).app A` at an object `A : Under X`. -/
theorem beckChevalley_app_right (h : CommSq t l r b) (A : Under X) :
    ((beckChevalley h).app A).right =
      Limits.pushout.desc (Limits.pushout.inl A.hom r) (b ≫ Limits.pushout.inr A.hom r)
        (by
          change (t ≫ A.hom) ≫ Limits.pushout.inl A.hom r = l ≫ b ≫ Limits.pushout.inr A.hom r
          rw [Category.assoc, Limits.pushout.condition, ← Category.assoc, h.w,
            Category.assoc]) := by
  apply Limits.pushout.hom_ext
  · exact (inl_beckChevalley_app_right h A).trans (Limits.pushout.inl_desc _ _ _).symm
  · exact (inr_beckChevalley_app_right h A).trans (Limits.pushout.inr_desc _ _ _).symm

/-- If `h : IsPushout t l r b` is a pushout square with pushouts along `l` and `r`, then the
coslice Beck–Chevalley transformation `Under.beckChevalley h.toCommSq` is a natural isomorphism. -/
theorem isIso_beckChevalley_of_isPushout (h : IsPushout t l r b) :
    IsIso (beckChevalley h.toCommSq) := by
  have (A : Under X) : IsIso ((beckChevalley h.toCommSq).app A) := by
    have hpaste := h.paste_horiz (IsPushout.of_hasPushout A.hom r)
    have heq : ((beckChevalley h.toCommSq).app A).right = hpaste.isoPushout.inv := by
      apply Limits.pushout.hom_ext
      · exact (inl_beckChevalley_app_right h.toCommSq A).trans hpaste.inl_isoPushout_inv.symm
      · exact (inr_beckChevalley_app_right h.toCommSq A).trans hpaste.inr_isoPushout_inv.symm
    let invHom :
        (_root_.CategoryTheory.Under.pushout r ⋙ _root_.CategoryTheory.Under.map b).obj A ⟶
          (_root_.CategoryTheory.Under.map t ⋙ _root_.CategoryTheory.Under.pushout l).obj A :=
      _root_.CategoryTheory.Under.homMk hpaste.isoPushout.hom hpaste.inr_isoPushout_hom
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · ext1
      exact (congrArg (· ≫ hpaste.isoPushout.hom) heq).trans hpaste.isoPushout.inv_hom_id
    · ext1
      exact (congrArg (hpaste.isoPushout.hom ≫ ·) heq).trans hpaste.isoPushout.hom_inv_id
  exact NatIso.isIso_of_isIso_app (beckChevalley h.toCommSq)

/-- The coslice Beck–Chevalley natural isomorphism
`Under.map t ⋙ Under.pushout l ≅ Under.pushout r ⋙ Under.map b` associated to a pushout square
`h : IsPushout t l r b`. -/
@[expose]
noncomputable def beckChevalleyNatIso (h : IsPushout t l r b) :
    _root_.CategoryTheory.Under.map t ⋙ _root_.CategoryTheory.Under.pushout l ≅
      _root_.CategoryTheory.Under.pushout r ⋙ _root_.CategoryTheory.Under.map b :=
  have := isIso_beckChevalley_of_isPushout h
  asIso (beckChevalley h.toCommSq)

/-- The forward natural transformation of `Under.beckChevalleyNatIso h` is
`Under.beckChevalley h.toCommSq`. -/
@[simp, grind =]
theorem beckChevalleyNatIso_hom (h : IsPushout t l r b) :
    (beckChevalleyNatIso h).hom = beckChevalley h.toCommSq :=
  rfl

/-- Converse of coslice Beck–Chevalley at the initial object `Under.mk (𝟙 X)`: if the single
component `(Under.beckChevalley h).app (Under.mk (𝟙 X))` is an isomorphism in `Under Y`, then the
underlying commutative square `h : CommSq t l r b` is a pushout square. -/
theorem isPushout_of_isIso_beckChevalley_app_mk_id (h : CommSq t l r b)
    [IsIso ((beckChevalley h).app (_root_.CategoryTheory.Under.mk (𝟙 X)))] :
    IsPushout t l r b := by
  have hpId : IsPushout (𝟙 X) r r (𝟙 Z) := IsPushout.of_horiz_isIso ⟨by simp⟩
  let e₁ : Z ≅ Limits.pushout (𝟙 X) r := hpId.isoPushout
  let e₂' := (_root_.CategoryTheory.Under.forget Y).mapIso
    (asIso ((beckChevalley h).app (_root_.CategoryTheory.Under.mk (𝟙 X))))
  let e₂ : Limits.pushout (𝟙 X) r ≅ Limits.pushout (t ≫ 𝟙 X) l := e₂'.symm
  let e₃ : Limits.pushout (t ≫ 𝟙 X) l ≅ Limits.pushout t l :=
    Limits.pushout.congrHom (Category.comp_id t) rfl
  refine IsPushout.of_iso_pushout h (e₁ ≪≫ e₂ ≪≫ e₃) ?_ ?_
  · have h₁ : r ≫ e₁.hom = Limits.pushout.inl (𝟙 X) r := hpId.inl_isoPushout_hom
    have h₂ : Limits.pushout.inl (𝟙 X) r ≫ e₂.hom = Limits.pushout.inl (t ≫ 𝟙 X) l := by
      have hinl := inl_beckChevalley_app_right h (_root_.CategoryTheory.Under.mk (𝟙 X))
      exact (congrArg (· ≫ e₂'.inv) hinl.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (Limits.pushout.inl (t ≫ 𝟙 X) l ≫ ·) e₂'.hom_inv_id).trans
            (Category.comp_id _)))
    have h₃ : Limits.pushout.inl (t ≫ 𝟙 X) l ≫ e₃.hom = Limits.pushout.inl t l := by
      rw [← Iso.eq_comp_inv]
      simp [e₃]
    simp only [Iso.trans_hom]
    rw [← Category.assoc, ← Category.assoc, h₁, Category.assoc, ← Category.assoc, h₂, h₃]
  · have h₁ : e₁.hom = Limits.pushout.inr (𝟙 X) r := by
      have htmp := hpId.inr_isoPushout_hom
      rwa [Category.id_comp] at htmp
    have h₂ : (b ≫ Limits.pushout.inr (𝟙 X) r) ≫ e₂.hom = Limits.pushout.inr (t ≫ 𝟙 X) l := by
      have hinr := inr_beckChevalley_app_right h (_root_.CategoryTheory.Under.mk (𝟙 X))
      exact (congrArg (· ≫ e₂'.inv) hinr.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (Limits.pushout.inr (t ≫ 𝟙 X) l ≫ ·) e₂'.hom_inv_id).trans
            (Category.comp_id _)))
    have h₃ : Limits.pushout.inr (t ≫ 𝟙 X) l ≫ e₃.hom = Limits.pushout.inr t l := by
      rw [← Iso.eq_comp_inv]
      simp [e₃]
    simp only [Iso.trans_hom]
    rw [h₁, ← Category.assoc, ← Category.assoc, h₂, h₃]

/-- Sharp coslice Beck–Chevalley theorem: for a commutative square `h : CommSq t l r b` with
pushouts along `l` and `r`, the natural transformation `Under.beckChevalley h` is an isomorphism
if and only if `IsPushout t l r b`. -/
theorem isIso_beckChevalley_iff_isPushout (h : CommSq t l r b) :
    IsIso (beckChevalley h) ↔ IsPushout t l r b :=
  ⟨fun _ ↦ isPushout_of_isIso_beckChevalley_app_mk_id h,
    fun hp ↦ isIso_beckChevalley_of_isPushout hp⟩

/-- Sharp pointwise coslice Beck–Chevalley criterion: the single component of
`Under.beckChevalley h` at `Under.mk (𝟙 X)` is an isomorphism in `Under Y` if and only if
`IsPushout t l r b`. -/
theorem isIso_beckChevalley_app_mk_id_iff_isPushout (h : CommSq t l r b) :
    IsIso ((beckChevalley h).app (_root_.CategoryTheory.Under.mk (𝟙 X))) ↔ IsPushout t l r b :=
  ⟨fun _ ↦ isPushout_of_isIso_beckChevalley_app_mk_id h, fun hp ↦ by
    have := isIso_beckChevalley_of_isPushout hp
    infer_instance⟩

end BeckChevalley

end Square

section Witnesses

/-- Concrete positive witness on `Bool` in `Type 0`: the identity square on `Bool` is a pushout
square. -/
theorem isPushout_bool_id : IsPushout (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) :=
  IsPushout.of_horiz_isIso ⟨rfl⟩

/-- Concrete positive witness on `Bool` in `Type 0`: the coslice Beck–Chevalley transformation of
the identity square on `Bool` is a natural isomorphism. -/
theorem isIso_beckChevalley_bool_id :
    IsIso (Under.beckChevalley isPushout_bool_id.toCommSq) :=
  isIso_beckChevalley_of_isPushout isPushout_bool_id

/-- Concrete commutative square on `Bool` in `Type 0` with constant-`false` top and left edges and
identity right and bottom edges. -/
theorem commSq_bool_const_false_left :
    CommSq (TypeCat.ofHom (Function.const Bool false))
      (TypeCat.ofHom (Function.const Bool false)) (𝟙 Bool) (𝟙 Bool) :=
  ⟨rfl⟩

/-- Concrete negative witness on `Bool` in `Type 0`: the degenerate constant-`false` square
`Under.commSq_bool_const_false_left` is not a pushout square. -/
theorem not_isPushout_bool_const_false_left :
    ¬ IsPushout (TypeCat.ofHom (Function.const Bool false))
        (TypeCat.ofHom (Function.const Bool false)) (𝟙 Bool) (𝟙 Bool) := by
  intro hp
  obtain ⟨d, hd₁, hd₂⟩ := hp.exists_desc (𝟙 Bool) (TypeCat.ofHom (Function.const Bool false)) rfl
  rw [Category.id_comp] at hd₁ hd₂
  have htrue : (true : Bool) = false := by
    simpa using ConcreteCategory.congr_hom (hd₁.symm.trans hd₂) true
  exact Bool.false_ne_true htrue.symm

/-- Concrete negative witness on `Bool` in `Type 0`: the coslice Beck–Chevalley transformation of
the degenerate constant-`false` square `Under.commSq_bool_const_false_left` is not an
isomorphism. -/
theorem not_isIso_beckChevalley_bool_const_false_left :
    ¬ IsIso (Under.beckChevalley commSq_bool_const_false_left) := by
  rw [isIso_beckChevalley_iff_isPushout]
  exact not_isPushout_bool_const_false_left

end Witnesses

end Under

end PaperLib.CategoryTheory

module

public import PaperLib.CategoryTheory.Monad.Endofunctor.FinalSequence

/-!
# Cofree Comonads of Finitary Endofunctors on Types

For any endofunctor `F : Type u ⥤ Type u` with finite support (`F.HasFiniteSupport`) and any type
`X : Type u`, the shifted endofunctor `cofreeEndofunctor F X` (`Z ↦ X × F.obj Z`) has finite
support and its projective final sequence starting at base `X` with projection
`cofreeStep0 F X = ↾Prod.fst` stabilizes at stage `2ω` by Worrell's theorem. This module constructs
the resulting terminal `(X × F(-))`-coalgebra `cofreeCoalgebra F hF X` on `cofreeObj F X`, its
corecursor `cofreeCorec`, the stagewise approximation formula for the canonical unfolding
`cofreeNabla` of an `F`-coalgebra `d : X ⟶ F.obj X`, the full `Comonad (Type u)` structure
`cofreeComonad F hF`, both universal properties (`cofreeCoalgebraHomEquiv` /
`cofreeCoalgebraAdjunction` for `F`-coalgebras and `cofreeComonadHomEquiv` for comonads over `F`),
and concrete witnesses on `finsetFunctor ⋙ finsetFunctor` and `ULift.{u} Bool`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.CofreeComonad.cofreeEndofunctor`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeStep0`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeObj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeFinProj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCoalgebra`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeHead`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeTail`: shifted product endofunctor, stage-`2ω`
  carrier, coalgebra structure, head/tail destructors, and finite-stage projections.
- `PaperLib.CategoryTheory.CofreeComonad.cofreePairCoalgebra`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCoalgebraIsTerminal`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCorec`: pair coalgebras, terminality of
  `cofreeCoalgebra F hF X`, and the universal corecursor.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNablaFin`: canonical coalgebra unfolding `∇` and
  its recursive finite-stage approximations.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeMap`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeFunctor`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComonad`: functoriality, comultiplication, and
  `Comonad (Type u)` structure.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeFCoalgebra`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeFCoalgebraFunctor`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCoalgebraHomEquiv`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCoalgebraAdjunction`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadProj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadLift`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadHomEquiv`: universal adjunction for
  `F`-coalgebras and universal property among comonads over `F`.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadFinsetCompFinset`: concrete cofree comonad
  on the double finite powerset endofunctor `finsetFunctor ⋙ finsetFunctor`.

## Main results

- `PaperLib.CategoryTheory.CofreeComonad.hasFiniteSupport_cofreeEndofunctor`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeObj_eq_of_head_tail_eq`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeHead_eq_twoOmegaProj_comp_omegaProj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeHead_eq_cofreeFinProj_zero`: finite support of
  `cofreeEndofunctor F X`, extensionality by head and tail, and identification of the head map
  with the stage-`0` final-sequence projection.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeCorec_head`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCorec_tail`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCorec_unique`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeCorec_self`,
  `PaperLib.CategoryTheory.CofreeComonad.comp_cofreeCorec`: universal corecursion computation,
  uniqueness, identity, and fusion laws.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_head`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_tail`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_unique`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_comp_finProj_zero`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_comp_finProj_succ`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_comp_finProj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_comp_twoOmegaProj_succ`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_comp_twoOmegaProj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_injective`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_ne_of_head_ne`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeNabla_ne_of_tail_ne`: coalgebra unfolding `∇`,
  stagewise finite and transfinite approximation formulas, injectivity, and separation theorems.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeMap_head`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeMap_tail`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeMap_id`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeMap_comp`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_eq_cofreeNabla`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_head`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_tail`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_naturality`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_right_counit`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComul_coassoc`: functoriality, naturality, counit,
  and coassociativity laws of `cofreeComonad F hF`.
- `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadLift_comp_proj`,
  `PaperLib.CategoryTheory.CofreeComonad.cofreeComonadLift_of_comp_proj`: universal factorization
  for comonad morphisms into `cofreeComonad F hF`.
- `PaperLib.CategoryTheory.CofreeComonad.hasFiniteSupport_finsetCompFinset`,
  `PaperLib.CategoryTheory.CofreeComonad.exists_cofreeNabla_finsetCompFinset_head_and_tail_sep`:
  concrete instantiation on `finsetFunctor ⋙ finsetFunctor` and head/tail separation witness on
  `ULift.{u} Bool`.

## References

* J. Worrell, *On the final sequence of a finitary set functor*, Theoretical Computer Science
  **338** (2005), no. 1–3, 184–199, doi:10.1016/j.tcs.2004.12.009.
* J. J. M. M. Rutten, *Universal coalgebra: A theory of systems*, Theoretical Computer Science
  **249** (2000), no. 1, 3–80, doi:10.1016/S0304-3975(00)00056-6.
* B. Jacobs, *Introduction to Coalgebra: Towards Mathematics of States and Observation*,
  Cambridge Tracts in Theoretical Computer Science **59**, Cambridge University Press, 2017,
  doi:10.1017/CBO9781316823187, ISBN 978-1-107-17789-5.
* M. Barr, *Coequalizers and free triples*, Mathematische Zeitschrift **116** (1970), 307–322,
  doi:10.1007/bf01111838.
* M. Barr and C. Wells, *Toposes, Triples and Theories*, Grundlehren der mathematischen
  Wissenschaften **278**, Springer-Verlag, 1985, doi:10.1007/978-1-4899-0021-0.
* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series **189**, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2.
* J. Adámek, R. Börger, S. Milius, and J. Velebil, *Iterative algebras: How iterative are they?*,
  Theory and Applications of Categories **19** (2008), 61–92, doi:10.70930/tac/v561qn3e.
* Alexander V. Gheorghiu, David J. Pym, *Semantic Foundations of Reductive Reasoning*,
  arXiv:2412.14758 (2024) (source licensed under CC BY 4.0).

## Tags

cofree comonad, finitary endofunctor, finite support, final sequence, Worrell theorem, terminal
coalgebra, corecursion
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory
namespace CofreeComonad

universe u

private lemma types_map_comp_apply {F : Type u ⥤ Type u} {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) : F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp, types_comp_apply]

section CofreeCarrier

/-- For an endofunctor `F : Type u ⥤ Type u` and a type `X : Type u`, the endofunctor
`Z ↦ X × F.obj Z` whose terminal coalgebra is the carrier of the cofree comonad on `F` at `X`. -/
@[expose, implicit_reducible]
def cofreeEndofunctor (F : Type u ⥤ Type u) (X : Type u) : Type u ⥤ Type u :=
  F ⋙ Endofunctor.prodFunctor X

/-- Definitional formula `cofreeEndofunctor F X = F ⋙ Endofunctor.prodFunctor X`. -/
lemma cofreeEndofunctor_def (F : Type u ⥤ Type u) (X : Type u) :
    cofreeEndofunctor F X = F ⋙ Endofunctor.prodFunctor X := rfl

/-- Object action of `cofreeEndofunctor F X` sending `Z` to `X × F.obj Z`. -/
@[simp, grind =]
lemma cofreeEndofunctor_obj (F : Type u ⥤ Type u) (X Z : Type u) :
    (cofreeEndofunctor F X).obj Z = (X × F.obj Z) := rfl

/-- Morphism action of `cofreeEndofunctor F X` on `f : Y ⟶ Z` evaluated at `p : X × F.obj Y`. -/
@[simp, grind =]
lemma cofreeEndofunctor_map_apply (F : Type u ⥤ Type u) (X : Type u) {Y Z : Type u}
    (f : Y ⟶ Z) (p : X × F.obj Y) :
    (dsimp% (cofreeEndofunctor F X).map f p) = (p.1, F.map f p.2) := rfl

/-- If `F : Type u ⥤ Type u` has finite support, then `cofreeEndofunctor F X` has finite support
for every `X : Type u`. -/
theorem hasFiniteSupport_cofreeEndofunctor (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : (cofreeEndofunctor F X).HasFiniteSupport :=
  Functor.HasFiniteSupport.comp hF (hasFiniteSupport_prodFunctor X)

/-- Initial projection `X × F.obj X ⟶ X` (`Prod.fst`) for the projective final sequence of
`cofreeEndofunctor F X` starting at base `X`. -/
@[expose]
def cofreeStep0 (F : Type u ⥤ Type u) (X : Type u) : (cofreeEndofunctor F X).obj X ⟶ X :=
  ↾(_root_.Prod.fst : X × F.obj X → X)

/-- Evaluation of `cofreeStep0 F X` at a pair `p : X × F.obj X`. -/
@[simp, grind =]
lemma cofreeStep0_apply (F : Type u ⥤ Type u) (X : Type u) (p : X × F.obj X) :
    (dsimp% cofreeStep0 F X p) = p.1 := rfl

/-- Carrier of the cofree comonad on `F : Type u ⥤ Type u` evaluated at `X : Type u`, given by the
stage-`2ω` limit of the projective final sequence of `cofreeEndofunctor F X` starting at `X`. -/
@[expose]
def cofreeObj (F : Type u ⥤ Type u) (X : Type u) : Type u :=
  twoOmegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X)

/-- Definitional formula identifying `cofreeObj F X` with the stage-`2ω` limit
`twoOmegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X)`. -/
lemma cofreeObj_def (F : Type u ⥤ Type u) (X : Type u) :
    cofreeObj F X = twoOmegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X) := rfl

/-- Stage-`n` finite projection `cofreeObj F X ⟶ finObj (cofreeEndofunctor F X) X n` from the
stage-`2ω` limit to the `n`-th finite stage of the final sequence. -/
@[expose]
def cofreeFinProj (F : Type u ⥤ Type u) (X : Type u) (n : ℕ) :
    cofreeObj F X ⟶ finObj (cofreeEndofunctor F X) X n :=
  twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
    omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) n

/-- Definitional formula for `cofreeFinProj F X n`. -/
lemma cofreeFinProj_def (F : Type u ⥤ Type u) (X : Type u) (n : ℕ) :
    cofreeFinProj F X n = twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
      omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) n := rfl

/-- Canonical `(cofreeEndofunctor F X)`-coalgebra on `cofreeObj F X` obtained from Worrell's
stage-`2ω` stabilization theorem when `F` has finite support. -/
@[expose]
noncomputable def cofreeCoalgebra (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : Endofunctor.Coalgebra (cofreeEndofunctor F X) :=
  twoOmegaCoalgebra (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
    (cofreeStep0 F X)

/-- Underlying carrier of `cofreeCoalgebra F hF X` is `cofreeObj F X`. -/
@[simp, grind =]
lemma cofreeCoalgebra_V (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeCoalgebra F hF X).V = cofreeObj F X := rfl

/-- Composing `(cofreeCoalgebra F hF X).str` with `twoOmegaStep` yields the identity on
`cofreeObj F X`. -/
@[reassoc (attr := simp)]
lemma cofreeCoalgebra_str_comp_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) :
    (cofreeCoalgebra F hF X).str ≫
        twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) =
      𝟙 (cofreeObj F X) := by
  have : IsIso (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X)) :=
    isIso_twoOmegaStep (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
      (cofreeStep0 F X)
  exact IsIso.inv_hom_id (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X))

/-- Composing `twoOmegaStep` with `(cofreeCoalgebra F hF X).str` yields the identity on
`(cofreeEndofunctor F X).obj (cofreeObj F X)`. -/
@[reassoc (attr := simp)]
lemma twoOmegaStep_comp_cofreeCoalgebra_str (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) :
    twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) ≫
        (cofreeCoalgebra F hF X).str =
      𝟙 ((cofreeEndofunctor F X).obj (cofreeObj F X)) := by
  have : IsIso (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X)) :=
    isIso_twoOmegaStep (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
      (cofreeStep0 F X)
  exact IsIso.hom_inv_id (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X))

/-- Head projection (counit component) `cofreeObj F X ⟶ X` extracting the `X`-coordinate from
`(cofreeCoalgebra F hF X).str`. -/
noncomputable def cofreeHead (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : cofreeObj F X ⟶ X :=
  (cofreeCoalgebra F hF X).str ≫ ↾(_root_.Prod.fst : X × F.obj (cofreeObj F X) → X)

/-- Tail projection (`F`-coalgebra structure map) `cofreeObj F X ⟶ F.obj (cofreeObj F X)`
extracting the `F`-coordinate from `(cofreeCoalgebra F hF X).str`. -/
noncomputable def cofreeTail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : cofreeObj F X ⟶ F.obj (cofreeObj F X) :=
  (cofreeCoalgebra F hF X).str ≫
    ↾(_root_.Prod.snd : X × F.obj (cofreeObj F X) → F.obj (cofreeObj F X))

/-- Evaluation of `(cofreeCoalgebra F hF X).str` splits into `(cofreeHead, cofreeTail)`. -/
@[simp, grind =]
lemma cofreeCoalgebra_str_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) (x : cofreeObj F X) :
    (dsimp% (cofreeCoalgebra F hF X).str x) =
      (cofreeHead F hF X x, cofreeTail F hF X x) := by
  apply _root_.Prod.ext <;> rfl

/-- Applying `twoOmegaStep` to `(cofreeCoalgebra F hF X).str x` recovers `x`. -/
@[grind =]
lemma twoOmegaStep_cofreeCoalgebra_str (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) (x : cofreeObj F X) :
    twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X)
      ((cofreeCoalgebra F hF X).str x) = x :=
  ConcreteCategory.congr_hom (cofreeCoalgebra_str_comp_twoOmegaStep F hF X) x

/-- Applying `twoOmegaStep` to `(cofreeHead F hF X x, cofreeTail F hF X x)` recovers `x`. -/
@[grind =]
lemma twoOmegaStep_cofreeHead_cofreeTail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) (x : cofreeObj F X) :
    twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X)
      (cofreeHead F hF X x, cofreeTail F hF X x) = x :=
  (congrArg (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X))
    (cofreeCoalgebra_str_apply F hF X x).symm).trans
    (twoOmegaStep_cofreeCoalgebra_str F hF X x)

/-- Head of `twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z` is `z.1`. -/
@[grind =]
lemma cofreeHead_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) (z : X × F.obj (cofreeObj F X)) :
    cofreeHead F hF X
      (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z) = z.1 := by
  have h : ((cofreeCoalgebra F hF X).str
      (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z) : X × F.obj (cofreeObj F X)) =
      z :=
    ConcreteCategory.congr_hom (twoOmegaStep_comp_cofreeCoalgebra_str F hF X) z
  exact congrArg _root_.Prod.fst h

/-- Tail of `twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z` is `z.2`. -/
@[grind =]
lemma cofreeTail_twoOmegaStep (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) (z : X × F.obj (cofreeObj F X)) :
    cofreeTail F hF X
      (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z) = z.2 := by
  have h : ((cofreeCoalgebra F hF X).str
      (twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X) z) : X × F.obj (cofreeObj F X)) =
      z :=
    ConcreteCategory.congr_hom (twoOmegaStep_comp_cofreeCoalgebra_str F hF X) z
  exact congrArg _root_.Prod.snd h

/-- Two elements of `cofreeObj F X` with equal head and equal tail are equal. -/
theorem cofreeObj_eq_of_head_tail_eq (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} {x y : cofreeObj F X}
    (hh : cofreeHead F hF X x = cofreeHead F hF X y)
    (ht : cofreeTail F hF X x = cofreeTail F hF X y) : x = y := by
  rw [← twoOmegaStep_cofreeHead_cofreeTail F hF X x,
    ← twoOmegaStep_cofreeHead_cofreeTail F hF X y, hh, ht]

/-- The head projection `cofreeHead F hF X` coincides with the stage-`0` projection
`twoOmegaProj 0 ≫ omegaProj 0` of the projective final sequence. -/
theorem cofreeHead_eq_twoOmegaProj_comp_omegaProj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) :
    cofreeHead F hF X =
      twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
        omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
  exact congrArg (fun z : twoOmegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X) ↦
    (z.val 0).val 0) (twoOmegaStep_cofreeHead_cofreeTail F hF X x)

/-- The head projection `cofreeHead F hF X` coincides with `cofreeFinProj F X 0`. -/
theorem cofreeHead_eq_cofreeFinProj_zero (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : cofreeHead F hF X = cofreeFinProj F X 0 :=
  cofreeHead_eq_twoOmegaProj_comp_omegaProj F hF X

end CofreeCarrier

section CofreeTerminalAndCorec

/-- The `(cofreeEndofunctor F X)`-coalgebra on carrier `A` with structure map
`a ↦ (obs a, next a)` induced by `obs : A ⟶ X` and `next : A ⟶ F.obj A`. -/
@[expose]
def cofreePairCoalgebra (F : Type u ⥤ Type u) {X A : Type u}
    (obs : A ⟶ X) (next : A ⟶ F.obj A) :
    Endofunctor.Coalgebra (cofreeEndofunctor F X) where
  V := A
  str := ↾fun a ↦ (obs a, next a)

/-- Underlying carrier of `cofreePairCoalgebra F obs next` is `A`. -/
@[simp, grind =]
lemma cofreePairCoalgebra_V (F : Type u ⥤ Type u) {X A : Type u}
    (obs : A ⟶ X) (next : A ⟶ F.obj A) :
    (cofreePairCoalgebra F obs next).V = A := rfl

/-- Evaluation of `(cofreePairCoalgebra F obs next).str` at `a : A`. -/
@[simp, grind =]
lemma cofreePairCoalgebra_str_apply (F : Type u ⥤ Type u) {X A : Type u}
    (obs : A ⟶ X) (next : A ⟶ F.obj A) (a : A) :
    (dsimp% (cofreePairCoalgebra F obs next).str a) = (obs a, next a) := rfl

/-- Every `(cofreeEndofunctor F X)`-coalgebra `c` satisfies the stage-`0` compatibility equation
for its first-projection map `c.str ≫ ↾Prod.fst : c.V ⟶ X`. -/
lemma cofreeCoalgebra_init_compat (F : Type u ⥤ Type u) {X : Type u}
    (c : Endofunctor.Coalgebra (cofreeEndofunctor F X)) :
    c.str ≫ (cofreeEndofunctor F X).map (c.str ≫ ↾(_root_.Prod.fst : X × F.obj c.V → X)) ≫
        cofreeStep0 F X =
      c.str ≫ ↾(_root_.Prod.fst : X × F.obj c.V → X) := by
  ext a
  rfl

/-- `cofreePairCoalgebra F obs next` satisfies the stage-`0` compatibility equation for `obs`. -/
lemma cofreePairCoalgebra_init_compat (F : Type u ⥤ Type u) {X A : Type u}
    (obs : A ⟶ X) (next : A ⟶ F.obj A) :
    (cofreePairCoalgebra F obs next).str ≫ (cofreeEndofunctor F X).map obs ≫ cofreeStep0 F X =
      obs := by
  ext a
  rfl

/-- When `F : Type u ⥤ Type u` has finite support, `cofreeCoalgebra F hF X` is a terminal
`(cofreeEndofunctor F X)`-coalgebra even though the final sequence starts at `base = X`. -/
noncomputable def cofreeCoalgebraIsTerminal (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : Limits.IsTerminal (cofreeCoalgebra F hF X) :=
  Limits.IsTerminal.ofUniqueHom
    (fun c ↦
      anamorphism (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
        (cofreeStep0 F X) c (c.str ≫ ↾(_root_.Prod.fst : X × F.obj c.V → X))
        (cofreeCoalgebra_init_compat F c))
    (fun c φ ↦
      anamorphism_unique (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
        (cofreeStep0 F X) c (c.str ≫ ↾(_root_.Prod.fst : X × F.obj c.V → X))
        (cofreeCoalgebra_init_compat F c) φ
        (by
          apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext a
          have hhead : (twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
                omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0) (φ.f a) =
              cofreeHead F hF X (φ.f a) :=
            ConcreteCategory.congr_hom
              (cofreeHead_eq_twoOmegaProj_comp_omegaProj F hF X).symm (φ.f a)
          have hφa : ((c.str ≫ (cofreeEndofunctor F X).map φ.f) a :
                X × F.obj (cofreeObj F X)) =
              ((φ.f ≫ (cofreeCoalgebra F hF X).str) a : X × F.obj (cofreeObj F X)) :=
            ConcreteCategory.congr_hom φ.h a
          have hfst : cofreeHead F hF X (φ.f a) =
              (c.str ≫ ↾(_root_.Prod.fst : X × F.obj c.V → X)) a :=
            (congrArg _root_.Prod.fst hφa).symm
          exact hhead.trans hfst))

/-- Universal corecursor into `cofreeObj F X`: given an observation `obs : A ⟶ X` and transition
`next : A ⟶ F.obj A`, produces the unique morphism `A ⟶ cofreeObj F X` with head `obs` and
`F`-coalgebraic tail `next`. -/
noncomputable def cofreeCorec (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) : A ⟶ cofreeObj F X :=
  (anamorphism (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
    (cofreeStep0 F X) (cofreePairCoalgebra F obs next) obs
    (cofreePairCoalgebra_init_compat F obs next)).f

/-- Head equation for `cofreeCorec`: composing `cofreeCorec F hF obs next` with `cofreeHead`
yields `obs`. -/
@[reassoc (attr := simp)]
theorem cofreeCorec_head (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) :
    cofreeCorec F hF obs next ≫ cofreeHead F hF X = obs := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext a
  let φ := anamorphism (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
    (cofreeStep0 F X) (cofreePairCoalgebra F obs next) obs
    (cofreePairCoalgebra_init_compat F obs next)
  exact (congrArg _root_.Prod.fst (ConcreteCategory.congr_hom φ.h a)).symm

/-- Pointwise head evaluation of `cofreeCorec F hF obs next`. -/
@[simp, grind =]
lemma cofreeCorec_head_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) (a : A) :
    cofreeHead F hF X (cofreeCorec F hF obs next a) = obs a :=
  ConcreteCategory.congr_hom (cofreeCorec_head F hF obs next) a

/-- Tail equation for `cofreeCorec`: composing `cofreeCorec F hF obs next` with `cofreeTail`
equals `next ≫ F.map (cofreeCorec F hF obs next)`. -/
@[reassoc (attr := simp)]
theorem cofreeCorec_tail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) :
    cofreeCorec F hF obs next ≫ cofreeTail F hF X =
      next ≫ F.map (cofreeCorec F hF obs next) := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext a
  let φ := anamorphism (cofreeEndofunctor F X) (hasFiniteSupport_cofreeEndofunctor F hF X) X
    (cofreeStep0 F X) (cofreePairCoalgebra F obs next) obs
    (cofreePairCoalgebra_init_compat F obs next)
  exact (congrArg _root_.Prod.snd (ConcreteCategory.congr_hom φ.h a)).symm

/-- Pointwise tail evaluation of `cofreeCorec F hF obs next`. -/
@[simp, grind =]
lemma cofreeCorec_tail_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) (a : A) :
    cofreeTail F hF X (cofreeCorec F hF obs next a) =
      F.map (cofreeCorec F hF obs next) (next a) :=
  ConcreteCategory.congr_hom (cofreeCorec_tail F hF obs next) a

/-- Uniqueness of `cofreeCorec`: any morphism `g : A ⟶ cofreeObj F X` satisfying the head and
tail equations for `(obs, next)` equals `cofreeCorec F hF obs next`. -/
theorem cofreeCorec_unique (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A) (g : A ⟶ cofreeObj F X)
    (hhead : g ≫ cofreeHead F hF X = obs)
    (htail : g ≫ cofreeTail F hF X = next ≫ F.map g) :
    g = cofreeCorec F hF obs next := by
  let ψ : cofreePairCoalgebra F obs next ⟶ cofreeCoalgebra F hF X :=
    { f := g
      h := by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext a
        apply _root_.Prod.ext
        · exact (ConcreteCategory.congr_hom hhead a).symm
        · exact (ConcreteCategory.congr_hom htail a).symm }
  have hproj : ψ.f ≫
      twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
        omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 = obs := by
    have h0 : g ≫
        twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 ≫
          omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0 =
        g ≫ cofreeHead F hF X :=
      congrArg (g ≫ ·) (cofreeHead_eq_twoOmegaProj_comp_omegaProj F hF X).symm
    exact h0.trans hhead
  have huniq := anamorphism_unique (cofreeEndofunctor F X)
    (hasFiniteSupport_cofreeEndofunctor F hF X) X (cofreeStep0 F X)
    (cofreePairCoalgebra F obs next) obs (cofreePairCoalgebra_init_compat F obs next) ψ hproj
  exact congrArg Endofunctor.Coalgebra.Hom.f huniq

/-- Corecursion with `(cofreeHead F hF X, cofreeTail F hF X)` yields the identity morphism on
`cofreeObj F X`. -/
@[simp]
theorem cofreeCorec_self (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeCorec F hF (cofreeHead F hF X) (cofreeTail F hF X) = 𝟙 (cofreeObj F X) :=
  (cofreeCorec_unique F hF (cofreeHead F hF X) (cofreeTail F hF X) (𝟙 (cofreeObj F X))
    (Category.id_comp _) (by rw [Category.id_comp, F.map_id, Category.comp_id])).symm

/-- Fusion law for `cofreeCorec`: precomposing with an `F`-coalgebra morphism `k : B ⟶ A`
satisfies `k ≫ cofreeCorec F hF obs next = cofreeCorec F hF (k ≫ obs) next'`. -/
theorem comp_cofreeCorec (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X A B : Type u} (obs : A ⟶ X) (next : A ⟶ F.obj A)
    (k : B ⟶ A) (next' : B ⟶ F.obj B) (hk : k ≫ next = next' ≫ F.map k) :
    k ≫ cofreeCorec F hF obs next = cofreeCorec F hF (k ≫ obs) next' :=
  cofreeCorec_unique F hF (k ≫ obs) next' (k ≫ cofreeCorec F hF obs next)
    (by rw [Category.assoc, cofreeCorec_head])
    (by rw [Category.assoc, cofreeCorec_tail, reassoc_of% hk, ← F.map_comp])

end CofreeTerminalAndCorec

section CofreeNabla

/-- Canonical unfolding `∇ : X ⟶ cofreeObj F X` of an `F`-coalgebra `d : X ⟶ F.obj X`, defined
as `cofreeCorec F hF (𝟙 X) d`. -/
noncomputable def cofreeNabla (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) : X ⟶ cofreeObj F X :=
  cofreeCorec F hF (𝟙 X) d

/-- Definitional formula `cofreeNabla F hF d = cofreeCorec F hF (𝟙 X) d`. -/
lemma cofreeNabla_def (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) :
    cofreeNabla F hF d = cofreeCorec F hF (𝟙 X) d := by rfl

/-- Head equation for `cofreeNabla`: `cofreeNabla F hF d ≫ cofreeHead F hF X = 𝟙 X`. -/
@[reassoc (attr := simp)]
theorem cofreeNabla_head (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) :
    cofreeNabla F hF d ≫ cofreeHead F hF X = 𝟙 X :=
  cofreeCorec_head F hF (𝟙 X) d

/-- Pointwise head evaluation of `cofreeNabla F hF d`. -/
@[simp, grind =]
lemma cofreeNabla_head_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (x : X) :
    cofreeHead F hF X (cofreeNabla F hF d x) = x :=
  ConcreteCategory.congr_hom (cofreeNabla_head F hF d) x

/-- Tail equation for `cofreeNabla`:
`cofreeNabla F hF d ≫ cofreeTail F hF X = d ≫ F.map (cofreeNabla F hF d)`. -/
@[reassoc (attr := simp)]
theorem cofreeNabla_tail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) :
    cofreeNabla F hF d ≫ cofreeTail F hF X = d ≫ F.map (cofreeNabla F hF d) :=
  cofreeCorec_tail F hF (𝟙 X) d

/-- Pointwise tail evaluation of `cofreeNabla F hF d`. -/
@[simp, grind =]
lemma cofreeNabla_tail_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (x : X) :
    cofreeTail F hF X (cofreeNabla F hF d x) = F.map (cofreeNabla F hF d) (d x) :=
  ConcreteCategory.congr_hom (cofreeNabla_tail F hF d) x

/-- Uniqueness of `cofreeNabla F hF d` among morphisms `g : X ⟶ cofreeObj F X` satisfying the
head and tail equations for `(𝟙 X, d)`. -/
theorem cofreeNabla_unique (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (g : X ⟶ cofreeObj F X)
    (hhead : g ≫ cofreeHead F hF X = 𝟙 X)
    (htail : g ≫ cofreeTail F hF X = d ≫ F.map g) :
    g = cofreeNabla F hF d :=
  cofreeCorec_unique F hF (𝟙 X) d g hhead htail

/-- Explicit finite-stage approximations `d_n : X ⟶ finObj (cofreeEndofunctor F X) X n` of an
`F`-coalgebra `d : X ⟶ F.obj X`, defined recursively by `d_0 = 𝟙 X` and
`d_{n+1}(x) = (x, F(d_n)(d(x)))`. -/
def cofreeNablaFin (F : Type u ⥤ Type u) {X : Type u} (d : X ⟶ F.obj X) :
    ∀ n : ℕ, X ⟶ finObj (cofreeEndofunctor F X) X n
  | 0 => 𝟙 X
  | n + 1 => ↾fun x ↦ (x, F.map (cofreeNablaFin F d n) (d x))

/-- Stage-`0` finite approximation `cofreeNablaFin F d 0` is `𝟙 X`. -/
@[simp, grind =]
lemma cofreeNablaFin_zero (F : Type u ⥤ Type u) {X : Type u} (d : X ⟶ F.obj X) :
    cofreeNablaFin F d 0 = 𝟙 X := by rfl

/-- Stage-`(n + 1)` finite approximation `cofreeNablaFin F d (n + 1)` evaluated at `x : X`. -/
@[simp, grind =]
lemma cofreeNablaFin_succ_apply (F : Type u ⥤ Type u) {X : Type u} (d : X ⟶ F.obj X)
    (n : ℕ) (x : X) :
    (dsimp% cofreeNablaFin F d (n + 1) x) = (x, F.map (cofreeNablaFin F d n) (d x)) := by rfl

private lemma cofreeNabla_apply_eq_twoOmegaStep (F : Type u ⥤ Type u)
    (hF : F.HasFiniteSupport) {X : Type u} (d : X ⟶ F.obj X) (x : X) :
    cofreeNabla F hF d x =
      twoOmegaStep (cofreeEndofunctor F X) X (cofreeStep0 F X)
        (x, F.map (cofreeNabla F hF d) (d x)) := by
  have h1 := twoOmegaStep_cofreeHead_cofreeTail F hF X (cofreeNabla F hF d x)
  rw [cofreeNabla_head_apply, cofreeNabla_tail_apply] at h1
  exact h1.symm

/-- Stage-`0` finite projection of `cofreeNabla F hF d` is the identity `𝟙 X`. -/
theorem cofreeNabla_comp_finProj_zero (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) :
    cofreeNabla F hF d ≫ cofreeFinProj F X 0 = 𝟙 X := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
  have h0 : cofreeFinProj F X 0 (cofreeNabla F hF d x) =
      cofreeHead F hF X (cofreeNabla F hF d x) :=
    ConcreteCategory.congr_hom (cofreeHead_eq_cofreeFinProj_zero F hF X).symm (cofreeNabla F hF d x)
  exact h0.trans (cofreeNabla_head_apply F hF d x)

/-- Stage-`(n + 1)` finite projection of `cofreeNabla F hF d` satisfies the recursive formula
`x ↦ (x, F.map (cofreeNabla F hF d ≫ cofreeFinProj F X n) (d x))`. -/
theorem cofreeNabla_comp_finProj_succ (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (n : ℕ) :
    cofreeNabla F hF d ≫ cofreeFinProj F X (n + 1) =
      ↾fun x : X ↦ (x, F.map (cofreeNabla F hF d ≫ cofreeFinProj F X n) (d x)) := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
  let p0 : cofreeObj F X ⟶ omegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X) :=
    twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) 0
  let pn : omegaLimit (cofreeEndofunctor F X) X (cofreeStep0 F X) ⟶
      finObj (cofreeEndofunctor F X) X n :=
    omegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) n
  have hstep : cofreeFinProj F X (n + 1) (cofreeNabla F hF d x) =
      (x, F.map pn (F.map p0 (F.map (cofreeNabla F hF d) (d x)))) :=
    congrArg (cofreeFinProj F X (n + 1)) (cofreeNabla_apply_eq_twoOmegaStep F hF d x)
  have hcomp : F.map (cofreeNabla F hF d ≫ cofreeFinProj F X n) (d x) =
      F.map pn (F.map p0 (F.map (cofreeNabla F hF d) (d x))) := by
    rw [show cofreeNabla F hF d ≫ cofreeFinProj F X n =
        (cofreeNabla F hF d ≫ p0) ≫ pn from (Category.assoc _ _ _).symm,
      types_map_comp_apply, types_map_comp_apply]
  exact hstep.trans (congrArg (x, ·) hcomp.symm)

/-- For every `n : ℕ`, the stage-`n` finite projection of `cofreeNabla F hF d` coincides with the
explicit recursive approximation `cofreeNablaFin F d n`. -/
theorem cofreeNabla_comp_finProj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (n : ℕ) :
    cofreeNabla F hF d ≫ cofreeFinProj F X n = cofreeNablaFin F d n := by
  induction n with
  | zero => exact cofreeNabla_comp_finProj_zero F hF d
  | succ n ih =>
    rw [cofreeNabla_comp_finProj_succ F hF d n, ih]
    rfl

/-- Above `ω`, the stage-`(ω + k + 1)` projection of `cofreeNabla F hF d` satisfies the recursive
formula `x ↦ (x, F.map (cofreeNabla F hF d ≫ twoOmegaProj ... k) (d x))`. -/
theorem cofreeNabla_comp_twoOmegaProj_succ (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (k : ℕ) :
    cofreeNabla F hF d ≫
        twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) (k + 1) =
      ↾fun x : X ↦
        (x, F.map (cofreeNabla F hF d ≫
          twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) k) (d x)) := by
  apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
  let pk : cofreeObj F X ⟶ omegaPlusObj (cofreeEndofunctor F X) X (cofreeStep0 F X) k :=
    twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) k
  have hstep : twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) (k + 1)
        (cofreeNabla F hF d x) =
      (x, F.map pk (F.map (cofreeNabla F hF d) (d x))) :=
    congrArg (twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) (k + 1))
      (cofreeNabla_apply_eq_twoOmegaStep F hF d x)
  have hcomp : F.map (cofreeNabla F hF d ≫ pk) (d x) =
      F.map pk (F.map (cofreeNabla F hF d) (d x)) :=
    types_map_comp_apply (cofreeNabla F hF d) pk (d x)
  exact hstep.trans (congrArg (x, ·) hcomp.symm)

/-- For every `k : ℕ`, composing `cofreeNabla F hF d` with `twoOmegaProj ... k` coincides with
the stage-`(ω + k)` cone map `toOmegaPlus` of Worrell's final sequence. -/
theorem cofreeNabla_comp_twoOmegaProj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) (k : ℕ) :
    cofreeNabla F hF d ≫
        twoOmegaProj (cofreeEndofunctor F X) X (cofreeStep0 F X) k =
      toOmegaPlus (cofreePairCoalgebra F (𝟙 X) d) (𝟙 X)
        (cofreePairCoalgebra_init_compat F (𝟙 X) d) k := by rfl

/-- `cofreeNabla F hF d` is injective because `cofreeHead F hF X` is a left inverse. -/
theorem cofreeNabla_injective (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d : X ⟶ F.obj X) : Function.Injective (cofreeNabla F hF d) := by
  intro x y hxy
  have h := congrArg (cofreeHead F hF X) hxy
  simpa using h

/-- Distinct base states always map to distinct elements under `cofreeNabla`, even for different
coalgebra structures `d₁, d₂ : X ⟶ F.obj X`. -/
theorem cofreeNabla_ne_of_head_ne (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d₁ d₂ : X ⟶ F.obj X) {x y : X} (hxy : x ≠ y) :
    cofreeNabla F hF d₁ x ≠ cofreeNabla F hF d₂ y := by
  intro hEq
  have h := congrArg (cofreeHead F hF X) hEq
  simp only [cofreeNabla_head_apply] at h
  exact hxy h

/-- States with distinct one-step `F`-outputs `d₁ x ≠ d₂ y` always map to distinct elements under
`cofreeNabla`, even when `x = y`. -/
theorem cofreeNabla_ne_of_tail_ne (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X : Type u} (d₁ d₂ : X ⟶ F.obj X) {x y : X} (hd : d₁ x ≠ d₂ y) :
    cofreeNabla F hF d₁ x ≠ cofreeNabla F hF d₂ y := by
  intro hEq
  have htail : F.map (cofreeNabla F hF d₁) (d₁ x) = F.map (cofreeNabla F hF d₂) (d₂ y) := by
    have h := congrArg (cofreeTail F hF X) hEq
    simpa only [cofreeNabla_tail_apply] using h
  have hhead := congrArg (F.map (cofreeHead F hF X)) htail
  rw [← types_map_comp_apply (cofreeNabla F hF d₁) (cofreeHead F hF X) (d₁ x),
    ← types_map_comp_apply (cofreeNabla F hF d₂) (cofreeHead F hF X) (d₂ y),
    cofreeNabla_head, cofreeNabla_head, F.map_id, types_id_apply, types_id_apply] at hhead
  exact hd hhead

end CofreeNabla

section CofreeComonadStructure

/-- Functorial action `cofreeObj F X ⟶ cofreeObj F Y` of the cofree comonad on `f : X ⟶ Y`,
defined via corecursion by `cofreeCorec F hF (cofreeHead F hF X ≫ f) (cofreeTail F hF X)`. -/
noncomputable def cofreeMap (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) : cofreeObj F X ⟶ cofreeObj F Y :=
  cofreeCorec F hF (cofreeHead F hF X ≫ f) (cofreeTail F hF X)

/-- Head naturality of `cofreeMap`: `cofreeMap F hF f ≫ cofreeHead F hF Y = cofreeHead F hF X ≫ f`.
-/
@[reassoc (attr := simp)]
theorem cofreeMap_head (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) :
    cofreeMap F hF f ≫ cofreeHead F hF Y = cofreeHead F hF X ≫ f :=
  cofreeCorec_head F hF (cofreeHead F hF X ≫ f) (cofreeTail F hF X)

/-- Tail naturality of `cofreeMap`:
`cofreeMap F hF f ≫ cofreeTail F hF Y = cofreeTail F hF X ≫ F.map (cofreeMap F hF f)`. -/
@[reassoc (attr := simp)]
theorem cofreeMap_tail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) :
    cofreeMap F hF f ≫ cofreeTail F hF Y = cofreeTail F hF X ≫ F.map (cofreeMap F hF f) :=
  cofreeCorec_tail F hF (cofreeHead F hF X ≫ f) (cofreeTail F hF X)

/-- `cofreeMap F hF` preserves identity morphisms. -/
@[simp]
theorem cofreeMap_id (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeMap F hF (𝟙 X) = 𝟙 (cofreeObj F X) :=
  (cofreeCorec_unique F hF (cofreeHead F hF X ≫ 𝟙 X) (cofreeTail F hF X) (𝟙 (cofreeObj F X))
    (by simp) (by simp)).symm

/-- `cofreeMap F hF` preserves composition of morphisms. -/
@[simp]
theorem cofreeMap_comp (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cofreeMap F hF (f ≫ g) = cofreeMap F hF f ≫ cofreeMap F hF g :=
  (cofreeCorec_unique F hF (cofreeHead F hF X ≫ (f ≫ g)) (cofreeTail F hF X)
    (cofreeMap F hF f ≫ cofreeMap F hF g)
    (by rw [Category.assoc, cofreeMap_head, cofreeMap_head_assoc])
    (by rw [Category.assoc, cofreeMap_tail, cofreeMap_tail_assoc, ← F.map_comp])).symm

/-- Underlying endofunctor `Type u ⥤ Type u` of the cofree comonad on `F`, sending `X` to
`cofreeObj F X` and `f` to `cofreeMap F hF f`. -/
@[expose, implicit_reducible]
noncomputable def cofreeFunctor (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    Type u ⥤ Type u where
  obj X := cofreeObj F X
  map f := cofreeMap F hF f
  map_id X := cofreeMap_id F hF X
  map_comp f g := cofreeMap_comp F hF f g

/-- Object action of `cofreeFunctor F hF`. -/
@[simp, grind =]
lemma cofreeFunctor_obj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeFunctor F hF).obj X = cofreeObj F X := rfl

/-- Morphism action of `cofreeFunctor F hF`. -/
@[simp, grind =]
lemma cofreeFunctor_map (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) :
    (cofreeFunctor F hF).map f = cofreeMap F hF f := rfl

/-- Comultiplication `cofreeObj F X ⟶ cofreeObj F (cofreeObj F X)` of the cofree comonad on `F`,
defined via corecursion by `cofreeCorec F hF (𝟙 (cofreeObj F X)) (cofreeTail F hF X)`. -/
noncomputable def cofreeComul (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : cofreeObj F X ⟶ cofreeObj F (cofreeObj F X) :=
  cofreeCorec F hF (𝟙 (cofreeObj F X)) (cofreeTail F hF X)

/-- Comultiplication `cofreeComul F hF X` is `cofreeNabla` applied to the coalgebra structure
`cofreeTail F hF X`. -/
theorem cofreeComul_eq_cofreeNabla (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : cofreeComul F hF X = cofreeNabla F hF (cofreeTail F hF X) := by rfl

/-- Left counit law for `cofreeComul`:
`cofreeComul F hF X ≫ cofreeHead F hF (cofreeObj F X) = 𝟙 (cofreeObj F X)`. -/
@[reassoc (attr := simp)]
theorem cofreeComul_head (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeComul F hF X ≫ cofreeHead F hF (cofreeObj F X) = 𝟙 (cofreeObj F X) :=
  cofreeCorec_head F hF (𝟙 (cofreeObj F X)) (cofreeTail F hF X)

/-- Tail law for `cofreeComul`: composing `cofreeComul F hF X` with `cofreeTail` equals
`cofreeTail F hF X ≫ F.map (cofreeComul F hF X)`. -/
@[reassoc (attr := simp)]
theorem cofreeComul_tail (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeComul F hF X ≫ cofreeTail F hF (cofreeObj F X) =
      cofreeTail F hF X ≫ F.map (cofreeComul F hF X) :=
  cofreeCorec_tail F hF (𝟙 (cofreeObj F X)) (cofreeTail F hF X)

/-- Naturality of `cofreeComul` with respect to `f : X ⟶ Y`. -/
theorem cofreeComul_naturality (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) :
    cofreeMap F hF f ≫ cofreeComul F hF Y =
      cofreeComul F hF X ≫ cofreeMap F hF (cofreeMap F hF f) := by
  have hL : cofreeMap F hF f ≫ cofreeComul F hF Y =
      cofreeCorec F hF (cofreeMap F hF f) (cofreeTail F hF X) :=
    cofreeCorec_unique F hF (cofreeMap F hF f) (cofreeTail F hF X)
      (cofreeMap F hF f ≫ cofreeComul F hF Y)
      (by rw [Category.assoc, cofreeComul_head, Category.comp_id])
      (by rw [Category.assoc, cofreeComul_tail, cofreeMap_tail_assoc, ← F.map_comp])
  have hR : cofreeComul F hF X ≫ cofreeMap F hF (cofreeMap F hF f) =
      cofreeCorec F hF (cofreeMap F hF f) (cofreeTail F hF X) :=
    cofreeCorec_unique F hF (cofreeMap F hF f) (cofreeTail F hF X)
      (cofreeComul F hF X ≫ cofreeMap F hF (cofreeMap F hF f))
      (by rw [Category.assoc, cofreeMap_head, cofreeComul_head_assoc])
      (by rw [Category.assoc, cofreeMap_tail, cofreeComul_tail_assoc, ← F.map_comp])
  exact hL.trans hR.symm

/-- Right counit law for `cofreeComul`:
`cofreeComul F hF X ≫ cofreeMap F hF (cofreeHead F hF X) = 𝟙 (cofreeObj F X)`. -/
theorem cofreeComul_right_counit (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeComul F hF X ≫ cofreeMap F hF (cofreeHead F hF X) = 𝟙 (cofreeObj F X) := by
  have h := cofreeCorec_unique F hF (cofreeHead F hF X) (cofreeTail F hF X)
    (cofreeComul F hF X ≫ cofreeMap F hF (cofreeHead F hF X))
    (by rw [Category.assoc, cofreeMap_head, cofreeComul_head_assoc])
    (by rw [Category.assoc, cofreeMap_tail, cofreeComul_tail_assoc, ← F.map_comp])
  exact h.trans (cofreeCorec_self F hF X)

/-- Coassociativity law for `cofreeComul`:
`cofreeComul F hF X ≫ cofreeMap F hF (cofreeComul F hF X)` equals
`cofreeComul F hF X ≫ cofreeComul F hF (cofreeObj F X)`. -/
theorem cofreeComul_coassoc (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    cofreeComul F hF X ≫ cofreeMap F hF (cofreeComul F hF X) =
      cofreeComul F hF X ≫ cofreeComul F hF (cofreeObj F X) := by
  have hL : cofreeComul F hF X ≫ cofreeMap F hF (cofreeComul F hF X) =
      cofreeCorec F hF (cofreeComul F hF X) (cofreeTail F hF X) :=
    cofreeCorec_unique F hF (cofreeComul F hF X) (cofreeTail F hF X)
      (cofreeComul F hF X ≫ cofreeMap F hF (cofreeComul F hF X))
      (by rw [Category.assoc, cofreeMap_head, cofreeComul_head_assoc])
      (by rw [Category.assoc, cofreeMap_tail, cofreeComul_tail_assoc, ← F.map_comp])
  have hR : cofreeComul F hF X ≫ cofreeComul F hF (cofreeObj F X) =
      cofreeCorec F hF (cofreeComul F hF X) (cofreeTail F hF X) :=
    cofreeCorec_unique F hF (cofreeComul F hF X) (cofreeTail F hF X)
      (cofreeComul F hF X ≫ cofreeComul F hF (cofreeObj F X))
      (by rw [Category.assoc, cofreeComul_head, Category.comp_id])
      (by rw [Category.assoc, cofreeComul_tail, cofreeComul_tail_assoc, ← F.map_comp])
  exact hL.trans hR.symm

/-- The cofree comonad on an endofunctor `F : Type u ⥤ Type u` with finite support, with
underlying functor `cofreeFunctor F hF`, counit `cofreeHead F hF`, and comultiplication
`cofreeComul F hF`. -/
@[expose]
noncomputable def cofreeComonad (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    Comonad (Type u) where
  toFunctor := cofreeFunctor F hF
  ε :=
    { app X := cofreeHead F hF X
      naturality _ _ f := cofreeMap_head F hF f }
  δ :=
    { app X := cofreeComul F hF X
      naturality _ _ f := cofreeComul_naturality F hF f }
  coassoc X := cofreeComul_coassoc F hF X
  left_counit X := cofreeComul_head F hF X
  right_counit X := cofreeComul_right_counit F hF X

/-- Underlying functor of `cofreeComonad F hF` is `cofreeFunctor F hF`. -/
@[simp, grind =]
lemma cofreeComonad_toFunctor (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    ((cofreeComonad F hF : Comonad (Type u)) : Type u ⥤ Type u) = cofreeFunctor F hF := rfl

/-- Counit component `(cofreeComonad F hF).ε.app X` is `cofreeHead F hF X`. -/
@[simp, grind =]
lemma cofreeComonad_ε_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeComonad F hF).ε.app X = cofreeHead F hF X := rfl

/-- Comultiplication component `(cofreeComonad F hF).δ.app X` is `cofreeComul F hF X`. -/
@[simp, grind =]
lemma cofreeComonad_δ_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeComonad F hF).δ.app X = cofreeComul F hF X := rfl

end CofreeComonadStructure

section CofreeUniversalProperty

/-- The cofree `F`-coalgebra on `X : Type u`, with carrier `cofreeObj F X` and structure map
`cofreeTail F hF X : cofreeObj F X ⟶ F.obj (cofreeObj F X)`. -/
@[expose]
noncomputable def cofreeFCoalgebra (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) : Endofunctor.Coalgebra F where
  V := cofreeObj F X
  str := cofreeTail F hF X

/-- Underlying carrier of `cofreeFCoalgebra F hF X` is `cofreeObj F X`. -/
@[simp, grind =]
lemma cofreeFCoalgebra_V (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeFCoalgebra F hF X).V = cofreeObj F X := rfl

/-- Structure morphism of `cofreeFCoalgebra F hF X` is `cofreeTail F hF X`. -/
@[simp, grind =]
lemma cofreeFCoalgebra_str (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeFCoalgebra F hF X).str = cofreeTail F hF X := rfl

/-- Cofree `F`-coalgebra functor `Type u ⥤ Endofunctor.Coalgebra F`, sending `X` to
`cofreeFCoalgebra F hF X` and `f : X ⟶ Y` to `cofreeMap F hF f`. -/
@[expose]
noncomputable def cofreeFCoalgebraFunctor (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    Type u ⥤ Endofunctor.Coalgebra F where
  obj X := cofreeFCoalgebra F hF X
  map f := ⟨cofreeMap F hF f, (cofreeMap_tail F hF f).symm⟩
  map_id X := Endofunctor.Coalgebra.ext (cofreeMap_id F hF X)
  map_comp f g := Endofunctor.Coalgebra.ext (cofreeMap_comp F hF f g)

/-- Object action of `cofreeFCoalgebraFunctor F hF`. -/
@[simp, grind =]
lemma cofreeFCoalgebraFunctor_obj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeFCoalgebraFunctor F hF).obj X = cofreeFCoalgebra F hF X := rfl

/-- Underlying morphism of `(cofreeFCoalgebraFunctor F hF).map f` is `cofreeMap F hF f`. -/
@[simp, grind =]
lemma cofreeFCoalgebraFunctor_map_f (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    {X Y : Type u} (f : X ⟶ Y) :
    ((cofreeFCoalgebraFunctor F hF).map f).f = cofreeMap F hF f := rfl

/-- Universal bijection for `F`-coalgebras: `F`-coalgebra morphisms
`A ⟶ cofreeFCoalgebra F hF X` correspond bijectively to morphisms `A.V ⟶ X` in `Type u` via
`φ ↦ φ.f ≫ cofreeHead F hF X` and `obs ↦ cofreeCorec F hF obs A.str`. -/
noncomputable def cofreeCoalgebraHomEquiv (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (A : Endofunctor.Coalgebra F) (X : Type u) :
    (A ⟶ cofreeFCoalgebra F hF X) ≃ (A.V ⟶ X) where
  toFun φ := φ.f ≫ cofreeHead F hF X
  invFun obs := ⟨cofreeCorec F hF obs A.str, (cofreeCorec_tail F hF obs A.str).symm⟩
  left_inv φ := Endofunctor.Coalgebra.ext
    (cofreeCorec_unique F hF (φ.f ≫ cofreeHead F hF X) A.str φ.f rfl φ.h.symm).symm
  right_inv obs := cofreeCorec_head F hF obs A.str

/-- Forward evaluation of `cofreeCoalgebraHomEquiv F hF A X`. -/
@[simp, grind =]
lemma cofreeCoalgebraHomEquiv_apply (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (A : Endofunctor.Coalgebra F) (X : Type u) (φ : A ⟶ cofreeFCoalgebra F hF X) :
    cofreeCoalgebraHomEquiv F hF A X φ = φ.f ≫ cofreeHead F hF X := by rfl

/-- Underlying morphism of `(cofreeCoalgebraHomEquiv F hF A X).symm obs`. -/
@[simp, grind =]
lemma cofreeCoalgebraHomEquiv_symm_apply_f (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (A : Endofunctor.Coalgebra F) (X : Type u) (obs : A.V ⟶ X) :
    ((cofreeCoalgebraHomEquiv F hF A X).symm obs).f = cofreeCorec F hF obs A.str := by rfl

/-- Adjunction `Endofunctor.Coalgebra.forget F ⊣ cofreeFCoalgebraFunctor F hF` witnessing that
`cofreeFCoalgebraFunctor F hF` is right adjoint to the forgetful functor from `F`-coalgebras. -/
noncomputable def cofreeCoalgebraAdjunction (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    Endofunctor.Coalgebra.forget F ⊣ cofreeFCoalgebraFunctor F hF :=
  Adjunction.mkOfHomEquiv
    { homEquiv A X := (cofreeCoalgebraHomEquiv F hF A X).symm
      homEquiv_naturality_left_symm := fun {A B X} k φ ↦
        Category.assoc k.f φ.f (cofreeHead F hF X)
      homEquiv_naturality_right := fun {A X Y} obs f ↦ by
        apply Endofunctor.Coalgebra.ext
        let obs' : A.V ⟶ X := obs
        exact (cofreeCorec_unique F hF (obs' ≫ f) A.str
          (cofreeCorec F hF obs' A.str ≫ cofreeMap F hF f)
          (by rw [Category.assoc, cofreeMap_head, cofreeCorec_head_assoc])
          (by rw [Category.assoc, cofreeMap_tail, cofreeCorec_tail_assoc, ← F.map_comp])).symm }

/-- The unit of `cofreeCoalgebraAdjunction F hF` at an `F`-coalgebra `A` has underlying morphism
`cofreeNabla F hF A.str`. -/
@[simp, grind =]
lemma cofreeCoalgebraAdjunction_unit_app_f (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (A : Endofunctor.Coalgebra F) :
    ((cofreeCoalgebraAdjunction F hF).unit.app A).f = cofreeNabla F hF A.str := by rfl

/-- The counit of `cofreeCoalgebraAdjunction F hF` at `X : Type u` is `cofreeHead F hF X`. -/
@[simp, grind =]
lemma cofreeCoalgebraAdjunction_counit_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (X : Type u) :
    (cofreeCoalgebraAdjunction F hF).counit.app X = cofreeHead F hF X := by
  change (𝟙 (cofreeFCoalgebra F hF X) : cofreeFCoalgebra F hF X ⟶ _).f ≫
      cofreeHead F hF X = cofreeHead F hF X
  exact Category.id_comp _

/-- Canonical natural transformation `(cofreeComonad F hF : Type u ⥤ Type u) ⟶ F` with components
`cofreeTail F hF X ≫ F.map (cofreeHead F hF X)`. -/
noncomputable def cofreeComonadProj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) :
    (cofreeComonad F hF : Type u ⥤ Type u) ⟶ F where
  app X := cofreeTail F hF X ≫ F.map (cofreeHead F hF X)
  naturality X Y f := by
    change cofreeMap F hF f ≫ cofreeTail F hF Y ≫ F.map (cofreeHead F hF Y) =
      (cofreeTail F hF X ≫ F.map (cofreeHead F hF X)) ≫ F.map f
    rw [cofreeMap_tail_assoc, ← F.map_comp, cofreeMap_head, F.map_comp, Category.assoc]

/-- Component of `cofreeComonadProj F hF` at `X : Type u`. -/
@[simp, grind =]
lemma cofreeComonadProj_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport) (X : Type u) :
    (cofreeComonadProj F hF).app X = cofreeTail F hF X ≫ F.map (cofreeHead F hF X) := by rfl

/-- Universal comonad morphism `G ⟶ cofreeComonad F hF` lifted from a natural transformation
`α : (G : Type u ⥤ Type u) ⟶ F`. -/
noncomputable def cofreeComonadLift (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (α : (G : Type u ⥤ Type u) ⟶ F) :
    G ⟶ cofreeComonad F hF where
  app X := cofreeCorec F hF (G.ε.app X : G.obj X ⟶ X) (G.δ.app X ≫ α.app (G.obj X))
  naturality X Y f := by
    let εX : G.obj X ⟶ X := G.ε.app X
    let εY : G.obj Y ⟶ Y := G.ε.app Y
    have hL : G.map f ≫ cofreeCorec F hF εY (G.δ.app Y ≫ α.app (G.obj Y)) =
        cofreeCorec F hF (εX ≫ f) (G.δ.app X ≫ α.app (G.obj X)) :=
      cofreeCorec_unique F hF (εX ≫ f) (G.δ.app X ≫ α.app (G.obj X))
        (G.map f ≫ cofreeCorec F hF εY (G.δ.app Y ≫ α.app (G.obj Y)))
        (by rw [Category.assoc, cofreeCorec_head]; exact G.ε.naturality f)
        (by
          have hnat : G.map (G.map f) ≫ α.app (G.obj Y) = α.app (G.obj X) ≫ F.map (G.map f) :=
            α.naturality (G.map f)
          rw [Category.assoc, cofreeCorec_tail, ← Category.assoc, G.delta_naturality_assoc,
            Category.assoc, hnat, Category.assoc, ← F.map_comp, Category.assoc])
    have hR : cofreeCorec F hF εX (G.δ.app X ≫ α.app (G.obj X)) ≫ cofreeMap F hF f =
        cofreeCorec F hF (εX ≫ f) (G.δ.app X ≫ α.app (G.obj X)) :=
      cofreeCorec_unique F hF (εX ≫ f) (G.δ.app X ≫ α.app (G.obj X))
        (cofreeCorec F hF εX (G.δ.app X ≫ α.app (G.obj X)) ≫ cofreeMap F hF f)
        (by rw [Category.assoc, cofreeMap_head, cofreeCorec_head_assoc])
        (by rw [Category.assoc, cofreeMap_tail, cofreeCorec_tail_assoc, ← F.map_comp])
    exact hL.trans hR.symm
  app_ε X := cofreeCorec_head F hF (G.ε.app X : G.obj X ⟶ X) (G.δ.app X ≫ α.app (G.obj X))
  app_δ X := by
    let φX : G.obj X ⟶ cofreeObj F X :=
      cofreeCorec F hF (G.ε.app X : G.obj X ⟶ X) (G.δ.app X ≫ α.app (G.obj X))
    let φGX : G.obj (G.obj X) ⟶ cofreeObj F (G.obj X) :=
      cofreeCorec F hF (G.ε.app (G.obj X) : G.obj (G.obj X) ⟶ G.obj X)
        (G.δ.app (G.obj X) ≫ α.app (G.obj (G.obj X)))
    have hL : φX ≫ cofreeComul F hF X =
        cofreeCorec F hF φX (G.δ.app X ≫ α.app (G.obj X)) :=
      cofreeCorec_unique F hF φX (G.δ.app X ≫ α.app (G.obj X)) (φX ≫ cofreeComul F hF X)
        (by rw [Category.assoc, cofreeComul_head, Category.comp_id])
        (by rw [Category.assoc, cofreeComul_tail, cofreeCorec_tail_assoc, ← F.map_comp])
    have hR : G.δ.app X ≫ φGX ≫ cofreeMap F hF φX =
        cofreeCorec F hF φX (G.δ.app X ≫ α.app (G.obj X)) :=
      cofreeCorec_unique F hF φX (G.δ.app X ≫ α.app (G.obj X))
        (G.δ.app X ≫ φGX ≫ cofreeMap F hF φX)
        (by
          rw [Category.assoc, Category.assoc, cofreeMap_head, cofreeCorec_head_assoc,
            G.left_counit_assoc])
        (by
          have hnat : G.map (G.δ.app X) ≫ α.app (G.obj (G.obj X)) =
              α.app (G.obj X) ≫ F.map (G.δ.app X) := α.naturality (G.δ.app X)
          rw [Category.assoc, Category.assoc, cofreeMap_tail, cofreeCorec_tail_assoc,
            ← Category.assoc (G.δ.app X), ← Category.assoc (G.δ.app X), ← G.coassoc X,
            Category.assoc, Category.assoc, reassoc_of% hnat,
            ← F.map_comp, ← F.map_comp, Category.assoc])
    exact hL.trans hR.symm

/-- Component of `cofreeComonadLift F hF G α` at `X : Type u`. -/
@[simp, grind =]
lemma cofreeComonadLift_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (α : (G : Type u ⥤ Type u) ⟶ F) (X : Type u) :
    (cofreeComonadLift F hF G α).app X =
      cofreeCorec F hF (G.ε.app X : G.obj X ⟶ X) (G.δ.app X ≫ α.app (G.obj X)) := by rfl

/-- Post-composing `cofreeComonadLift F hF G α` with `cofreeComonadProj F hF` recovers `α`. -/
theorem cofreeComonadLift_comp_proj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (α : (G : Type u ⥤ Type u) ⟶ F) :
    (cofreeComonadLift F hF G α).toNatTrans ≫ cofreeComonadProj F hF = α := by
  apply NatTrans.ext; funext X
  let εX : G.obj X ⟶ X := G.ε.app X
  have hcomp : ((cofreeComonadLift F hF G α).toNatTrans ≫ cofreeComonadProj F hF).app X =
      cofreeCorec F hF εX (G.δ.app X ≫ α.app (G.obj X)) ≫
        cofreeTail F hF X ≫ F.map (cofreeHead F hF X) := rfl
  rw [hcomp, cofreeCorec_tail_assoc, ← F.map_comp, cofreeCorec_head, Category.assoc]
  have hnat : G.map εX ≫ α.app X = α.app (G.obj X) ≫ F.map εX := α.naturality εX
  rw [← hnat, G.right_counit_assoc]

/-- Any comonad morphism `ψ : G ⟶ cofreeComonad F hF` is uniquely recovered by lifting
`ψ.toNatTrans ≫ cofreeComonadProj F hF`. -/
theorem cofreeComonadLift_of_comp_proj (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (ψ : G ⟶ cofreeComonad F hF) :
    cofreeComonadLift F hF G (ψ.toNatTrans ≫ cofreeComonadProj F hF) = ψ := by
  apply ComonadHom.ext; funext X
  let εX : G.obj X ⟶ X := G.ε.app X
  let fX : G.obj X ⟶ cofreeObj F X := ψ.app X
  let fGX : G.obj (G.obj X) ⟶ cofreeObj F (G.obj X) := ψ.app (G.obj X)
  have hL : (cofreeComonadLift F hF G (ψ.toNatTrans ≫ cofreeComonadProj F hF)).app X =
      cofreeCorec F hF εX
        (G.δ.app X ≫ fGX ≫ cofreeTail F hF (G.obj X) ≫
          F.map (cofreeHead F hF (G.obj X))) := rfl
  rw [hL]
  refine (cofreeCorec_unique F hF εX
    (G.δ.app X ≫ fGX ≫ cofreeTail F hF (G.obj X) ≫ F.map (cofreeHead F hF (G.obj X)))
    fX (ψ.app_ε X) ?_).symm
  have hδ : fX ≫ cofreeComul F hF X = G.δ.app X ≫ fGX ≫ cofreeMap F hF fX := ψ.app_δ X
  have hstep := congrArg
    (fun k : G.obj X ⟶ cofreeObj F (cofreeObj F X) ↦
      k ≫ cofreeTail F hF (cofreeObj F X) ≫ F.map (cofreeHead F hF (cofreeObj F X))) hδ
  have hleft : (fX ≫ cofreeComul F hF X) ≫
      cofreeTail F hF (cofreeObj F X) ≫ F.map (cofreeHead F hF (cofreeObj F X)) =
      fX ≫ cofreeTail F hF X := by
    rw [Category.assoc, cofreeComul_tail_assoc, ← F.map_comp, cofreeComul_head,
      F.map_id, Category.comp_id]
  have hright : (G.δ.app X ≫ fGX ≫ cofreeMap F hF fX) ≫
      cofreeTail F hF (cofreeObj F X) ≫ F.map (cofreeHead F hF (cofreeObj F X)) =
      (G.δ.app X ≫ fGX ≫ cofreeTail F hF (G.obj X) ≫
        F.map (cofreeHead F hF (G.obj X))) ≫ F.map fX := by
    rw [Category.assoc, Category.assoc, Category.assoc, cofreeMap_tail_assoc, ← F.map_comp,
      cofreeMap_head, F.map_comp, Category.assoc, Category.assoc]
  exact hleft.symm.trans (hstep.trans hright)

/-- Universal property of `cofreeComonad F hF` among comonads on `Type u`: comonad morphisms
`G ⟶ cofreeComonad F hF` correspond bijectively to natural transformations
`(G : Type u ⥤ Type u) ⟶ F` via post-composition with `cofreeComonadProj F hF`. -/
noncomputable def cofreeComonadHomEquiv (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) :
    (G ⟶ cofreeComonad F hF) ≃ ((G : Type u ⥤ Type u) ⟶ F) where
  toFun ψ := ψ.toNatTrans ≫ cofreeComonadProj F hF
  invFun α := cofreeComonadLift F hF G α
  left_inv ψ := cofreeComonadLift_of_comp_proj F hF G ψ
  right_inv α := cofreeComonadLift_comp_proj F hF G α

/-- Forward evaluation of `cofreeComonadHomEquiv F hF G` at `X : Type u`. -/
@[simp, grind =]
lemma cofreeComonadHomEquiv_apply_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (ψ : G ⟶ cofreeComonad F hF) (X : Type u) :
    (cofreeComonadHomEquiv F hF G ψ).app X =
      ψ.app X ≫ cofreeTail F hF X ≫ F.map (cofreeHead F hF X) := by rfl

/-- Inverse evaluation of `cofreeComonadHomEquiv F hF G` at `X : Type u`. -/
@[simp, grind =]
lemma cofreeComonadHomEquiv_symm_apply_app (F : Type u ⥤ Type u) (hF : F.HasFiniteSupport)
    (G : Comonad (Type u)) (α : (G : Type u ⥤ Type u) ⟶ F) (X : Type u) :
    ((cofreeComonadHomEquiv F hF G).symm α).app X =
      cofreeCorec F hF (G.ε.app X : G.obj X ⟶ X) (G.δ.app X ≫ α.app (G.obj X)) := by rfl

end CofreeUniversalProperty

section Witnesses

/-- The composite double finite powerset endofunctor `finsetFunctor ⋙ finsetFunctor` on `Type u`
has finite support. -/
theorem hasFiniteSupport_finsetCompFinset :
    (finsetFunctor.{u} ⋙ finsetFunctor.{u}).HasFiniteSupport :=
  Functor.HasFiniteSupport.comp hasFiniteSupport_finsetFunctor hasFiniteSupport_finsetFunctor

/-- Concrete witness: the cofree comonad on the double finite powerset endofunctor
`finsetFunctor ⋙ finsetFunctor` on `Type u`. -/
noncomputable def cofreeComonadFinsetCompFinset : Comonad (Type u) :=
  cofreeComonad (finsetFunctor.{u} ⋙ finsetFunctor.{u}) hasFiniteSupport_finsetCompFinset

/-- Definitional formula for `cofreeComonadFinsetCompFinset`. -/
lemma cofreeComonadFinsetCompFinset_def :
    cofreeComonadFinsetCompFinset.{u} =
      cofreeComonad (finsetFunctor.{u} ⋙ finsetFunctor.{u})
        hasFiniteSupport_finsetCompFinset := by rfl

/-- Nontrivial separation witness on `ULift.{u} Bool` for `finsetFunctor ⋙ finsetFunctor`: there
exist two coalgebras `d₀, d₁` such that `cofreeNabla` distinguishes distinct base states
`ULift.up false ≠ ULift.up true` by their head and distinguishes the same base state
`ULift.up false` under `d₀` versus `d₁` by its tail while sharing the same head. -/
theorem exists_cofreeNabla_finsetCompFinset_head_and_tail_sep :
    ∃ d₀ d₁ : ULift.{u} Bool ⟶ (finsetFunctor.{u} ⋙ finsetFunctor.{u}).obj (ULift.{u} Bool),
      cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset d₀ (ULift.up false) ≠
        cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset d₀ (ULift.up true) ∧
      cofreeHead (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset (ULift.{u} Bool)
          (cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
            hasFiniteSupport_finsetCompFinset d₀ (ULift.up false)) =
        cofreeHead (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset (ULift.{u} Bool)
          (cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
            hasFiniteSupport_finsetCompFinset d₁ (ULift.up false)) ∧
      cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset d₀ (ULift.up false) ≠
        cofreeNabla (finsetFunctor.{u} ⋙ finsetFunctor.{u})
          hasFiniteSupport_finsetCompFinset d₁ (ULift.up false) := by
  let F := finsetFunctor.{u} ⋙ finsetFunctor.{u}
  let hF := hasFiniteSupport_finsetCompFinset.{u}
  let d₀ : ULift.{u} Bool ⟶ F.obj (ULift.{u} Bool) :=
    ↾fun _ ↦ (∅ : Finset (Finset (ULift.{u} Bool)))
  let d₁ : ULift.{u} Bool ⟶ F.obj (ULift.{u} Bool) :=
    ↾fun _ ↦ ({∅} : Finset (Finset (ULift.{u} Bool)))
  refine ⟨d₀, d₁, ?_, ?_, ?_⟩
  · exact cofreeNabla_ne_of_head_ne F hF d₀ d₀ (by decide)
  · simp only [cofreeNabla_head_apply]
  · refine cofreeNabla_ne_of_tail_ne F hF d₀ d₁ ?_
    exact (Finset.singleton_nonempty (∅ : Finset (ULift.{u} Bool))).ne_empty.symm

end Witnesses

end CofreeComonad

end PaperLib.CategoryTheory

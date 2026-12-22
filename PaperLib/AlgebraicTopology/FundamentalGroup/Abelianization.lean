module

public import PaperLib.GroupTheory.Pushout.Category
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Path
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.GroupTheory.Abelianization.Basic

import Mathlib.Analysis.Convex.PathConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Circle.Punctured

/-!
# Abelianization of the Fundamental Group and Mayer--Vietoris Exactness

This module develops the functorial theory of abelianized fundamental groups
$\pi_1(X, x)^{\mathrm{ab}}$, proves canonical path-independence of basepoint transport and
free-homotopy invariance without basepoint-preserving hypotheses, and establishes the abelianized
Seifert--van Kampen pushout in `CommGrpCat` together with the additive Mayer--Vietoris right-exact
sequence on $\pi_1(-, x)^{\mathrm{ab}}$.

## Main declarations

- `FundamentalGroup.abelianizationMap`, `FundamentalGroup.abelianizationMapOfEq`,
  `FundamentalGroup.homeomorphAbelianizationMulEquiv`,
  `FundamentalGroup.homeomorphAbelianizationMulEquivOfEq`,
  `ContinuousMap.HomotopyEquiv.abelianizationFundamentalGroupMulEquiv`,
  `TauCeti.FundamentalGroup.abelianizationProdMulEquiv`: induced homomorphisms and group
  isomorphisms on abelianized fundamental groups, with product compatibility
- `FundamentalGroup.abelianizationMulEquivOfPath`,
  `FundamentalGroup.abelianizationMulEquivOfPath_loop_eq_refl`,
  `FundamentalGroup.abelianizationMulEquivOfPath_eq`,
  `FundamentalGroup.abelianizationMulEquivOfPathConnected`,
  `ContinuousMap.Homotopy.abelianizationMulEquivOfPath_evalAt_abelianizationMap`,
  `ContinuousMap.Homotopic.abelianizationMulEquivOfPathConnected_comp_abelianizationMap`,
  `ContinuousMap.Homotopic.abelianizationMapOfEq_eq`: basepoint transport on
  $\pi_1(X, x)^{\mathrm{ab}}$, triviality of inner automorphisms along closed loops,
  path-independence, and canonical free-homotopy invariance
- `TauCeti.isPushoutSquare_fundamentalGroup`, `TauCeti.isPushoutSquare_fundamentalGroup_mapOfEq`,
  `TauCeti.isPushout_commGrpCat_abelianization_fundamentalGroup`,
  `TauCeti.isPushout_commGrpCat_abelianization_fundamentalGroup_mapOfEq`,
  `TauCeti.existsUnique_abelianization_fundamentalGroup`, `TauCeti.mayerVietorisAbDiff`,
  `TauCeti.mayerVietorisAbSum`, `TauCeti.mayerVietorisAbSum_comp_mayerVietorisAbDiff`,
  `TauCeti.surjective_mayerVietorisAbSum`,
  `TauCeti.ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff`,
  `TauCeti.mayerVietorisAbQuotientAddEquiv`,
  `TauCeti.mayerVietorisAb_circle_prod_real_proper_cover`,
  `TauCeti.not_surjective_mayerVietorisAbSum_circle_punctured`: abelianized Seifert--van Kampen
  pushout in `CommGrpCat`, the additive Mayer--Vietoris right-exact sequence, induced quotient
  isomorphism, and proper-cover positive and disconnected-overlap sharpness witnesses
-/

@[expose] public section

noncomputable section

namespace FundamentalGroup

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The group homomorphism $\pi_1(X, x)^{\mathrm{ab}} \to^* \pi_1(Y, f(x))^{\mathrm{ab}}$ on
abelianized fundamental groups induced by a continuous map $f : C(X, Y)$ at a basepoint $x \in X$.
-/
def abelianizationMap (f : C(X, Y)) (x : X) :
    Group.Abelianization (FundamentalGroup X x) →* Group.Abelianization (FundamentalGroup Y (f x))
      :=
  Group.Abelianization.map (map f x)

/-- Explicit `Abelianization.map` characterization of `FundamentalGroup.abelianizationMap`. -/
lemma abelianizationMap_def (f : C(X, Y)) (x : X) :
    abelianizationMap f x = Group.Abelianization.map (map f x) := rfl

/-- Action of `FundamentalGroup.abelianizationMap` on abelianization classes `Abelianization.of g`.
-/
@[simp, grind =]
lemma abelianizationMap_of (f : C(X, Y)) (x : X) (g : FundamentalGroup X x) :
    abelianizationMap f x (Group.Abelianization.of g) = Group.Abelianization.of (map f x g) := rfl

/-- The identity continuous map induces the identity homomorphism on abelianized fundamental
groups. -/
@[simp]
theorem abelianizationMap_id (x : X) :
    abelianizationMap (ContinuousMap.id X) x =
      MonoidHom.id (Group.Abelianization (FundamentalGroup X x)) := by
  apply Group.Abelianization.hom_ext; ext g
  exact congrArg Group.Abelianization.of (DFunLike.congr_fun (map_id x) g)

/-- Induced homomorphisms on abelianized fundamental groups preserve composition of continuous
maps. -/
@[simp]
theorem abelianizationMap_comp (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    abelianizationMap (g.comp f) x =
      (abelianizationMap g (f x)).comp (abelianizationMap f x) := by
  rw [abelianizationMap_def, abelianizationMap_def, abelianizationMap_def, map_comp,
    Group.Abelianization.map_comp]

/-- The basepoint-adjusted homomorphism
$\pi_1(X, x)^{\mathrm{ab}} \to^* \pi_1(Y, y)^{\mathrm{ab}}$ on abelianized fundamental groups
induced by a continuous map $f : C(X, Y)$ together with an equality $f(x) = y$. -/
def abelianizationMapOfEq (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) :
    Group.Abelianization (FundamentalGroup X x) →* Group.Abelianization (FundamentalGroup Y y) :=
  Group.Abelianization.map (mapOfEq f hf)

/-- Explicit `Abelianization.map` characterization of `FundamentalGroup.abelianizationMapOfEq`. -/
lemma abelianizationMapOfEq_def (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) :
    abelianizationMapOfEq f hf = Group.Abelianization.map (mapOfEq f hf) := rfl

/-- Action of `FundamentalGroup.abelianizationMapOfEq` on abelianization classes
`Abelianization.of g`. -/
@[simp, grind =]
lemma abelianizationMapOfEq_of (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y)
    (g : FundamentalGroup X x) :
    abelianizationMapOfEq f hf (Group.Abelianization.of g) =
      Group.Abelianization.of (mapOfEq f hf g) := rfl

/-- Along the reflexivity proof $f(x) = f(x)$, `FundamentalGroup.abelianizationMapOfEq` coincides
with `FundamentalGroup.abelianizationMap`. -/
@[simp]
theorem abelianizationMapOfEq_rfl (f : C(X, Y)) (x : X) :
    abelianizationMapOfEq f (rfl : f x = f x) = abelianizationMap f x := by
  rw [abelianizationMapOfEq_def, mapOfEq_rfl, abelianizationMap_def]

/-- The identity continuous map induces the identity homomorphism under
`FundamentalGroup.abelianizationMapOfEq`. -/
@[simp]
theorem abelianizationMapOfEq_id {x : X} (h : (ContinuousMap.id X) x = x) :
    abelianizationMapOfEq (ContinuousMap.id X) h =
      MonoidHom.id (Group.Abelianization (FundamentalGroup X x)) := by
  apply Group.Abelianization.hom_ext; ext g
  simp only [MonoidHom.comp_apply, abelianizationMapOfEq_of, mapOfEq_id, MonoidHom.id_apply]

/-- Composition law for `FundamentalGroup.abelianizationMapOfEq` along composable based continuous
maps. -/
theorem abelianizationMapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) {x : X} {y : Y} {z : Z}
    (hf : f x = y) (hg : g y = z) :
    (abelianizationMapOfEq g hg).comp (abelianizationMapOfEq f hf) =
      abelianizationMapOfEq (g.comp f)
        (show (g.comp f) x = z by rw [ContinuousMap.comp_apply, hf, hg]) := by
  apply Group.Abelianization.hom_ext; ext p
  simp only [MonoidHom.comp_apply, abelianizationMapOfEq_of, mapOfEq_comp]

/-- Congruence for `FundamentalGroup.abelianizationMapOfEq`: equal continuous maps induce the same
homomorphism regardless of the basepoint-equality proof. -/
theorem abelianizationMapOfEq_congr {f₁ f₂ : C(X, Y)} (hfe : f₁ = f₂) {x : X} {y : Y}
    (h₁ : f₁ x = y) (h₂ : f₂ x = y) :
    abelianizationMapOfEq f₁ h₁ = abelianizationMapOfEq f₂ h₂ := by subst hfe; rfl

/-- Group isomorphism $\pi_1(X, x)^{\mathrm{ab}} \simeq^* \pi_1(Y, y)^{\mathrm{ab}}$ on abelianized
fundamental groups induced by a homeomorphism $e : X \simeq_t Y$ sending $x$ to $y$. -/
def homeomorphAbelianizationMulEquivOfEq (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Group.Abelianization (FundamentalGroup X x) ≃* Group.Abelianization (FundamentalGroup Y y) :=
  (homeomorphMulEquivOfEq e h).abelianizationCongr

/-- Explicit `MulEquiv.abelianizationCongr` characterization of
`FundamentalGroup.homeomorphAbelianizationMulEquivOfEq`. -/
lemma homeomorphAbelianizationMulEquivOfEq_def (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    homeomorphAbelianizationMulEquivOfEq e h =
      (homeomorphMulEquivOfEq e h).abelianizationCongr := rfl

/-- Forward action of `FundamentalGroup.homeomorphAbelianizationMulEquivOfEq` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma homeomorphAbelianizationMulEquivOfEq_of (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y)
    (g : FundamentalGroup X x) :
    homeomorphAbelianizationMulEquivOfEq e h (Group.Abelianization.of g) =
      Group.Abelianization.of (homeomorphMulEquivOfEq e h g) := rfl

/-- Inverse action of `FundamentalGroup.homeomorphAbelianizationMulEquivOfEq` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma homeomorphAbelianizationMulEquivOfEq_symm_of (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y)
    (g : FundamentalGroup Y y) :
    (homeomorphAbelianizationMulEquivOfEq e h).symm (Group.Abelianization.of g) =
      Group.Abelianization.of ((homeomorphMulEquivOfEq e h).symm g) := rfl

/-- Group isomorphism $\pi_1(X, x)^{\mathrm{ab}} \simeq^* \pi_1(Y, e(x))^{\mathrm{ab}}$ on
abelianized fundamental groups induced by a homeomorphism $e : X \simeq_t Y$ at $x \in X$. -/
def homeomorphAbelianizationMulEquiv (e : X ≃ₜ Y) (x : X) :
    Group.Abelianization (FundamentalGroup X x) ≃* Group.Abelianization (FundamentalGroup Y (e x))
      :=
  (homeomorphMulEquiv e x).abelianizationCongr

/-- Explicit `MulEquiv.abelianizationCongr` characterization of
`FundamentalGroup.homeomorphAbelianizationMulEquiv`. -/
lemma homeomorphAbelianizationMulEquiv_def (e : X ≃ₜ Y) (x : X) :
    homeomorphAbelianizationMulEquiv e x = (homeomorphMulEquiv e x).abelianizationCongr := rfl

/-- Forward action of `FundamentalGroup.homeomorphAbelianizationMulEquiv` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma homeomorphAbelianizationMulEquiv_of (e : X ≃ₜ Y) (x : X) (g : FundamentalGroup X x) :
    homeomorphAbelianizationMulEquiv e x (Group.Abelianization.of g) =
      Group.Abelianization.of (homeomorphMulEquiv e x g) := rfl

/-- Inverse action of `FundamentalGroup.homeomorphAbelianizationMulEquiv` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma homeomorphAbelianizationMulEquiv_symm_of (e : X ≃ₜ Y) (x : X)
    (g : FundamentalGroup Y (e x)) :
    (homeomorphAbelianizationMulEquiv e x).symm (Group.Abelianization.of g) =
      Group.Abelianization.of ((homeomorphMulEquiv e x).symm g) := rfl

/-- The identity homeomorphism induces the identity isomorphism on abelianized fundamental groups.
-/
@[simp]
theorem homeomorphAbelianizationMulEquiv_refl (x : X) :
    homeomorphAbelianizationMulEquiv (Homeomorph.refl X) x =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  rw [homeomorphAbelianizationMulEquiv_of, homeomorphMulEquiv_apply]
  exact congrArg Group.Abelianization.of (mapOfEq_id rfl g)

/-- Along the reflexivity proof $e(x) = e(x)$,
`FundamentalGroup.homeomorphAbelianizationMulEquivOfEq` coincides with
`FundamentalGroup.homeomorphAbelianizationMulEquiv`. -/
@[simp]
theorem homeomorphAbelianizationMulEquivOfEq_rfl (e : X ≃ₜ Y) (x : X) :
    homeomorphAbelianizationMulEquivOfEq e (rfl : e x = e x) =
      homeomorphAbelianizationMulEquiv e x := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  simp only [homeomorphAbelianizationMulEquivOfEq_of, homeomorphAbelianizationMulEquiv_of,
    homeomorphMulEquivOfEq_apply, homeomorphMulEquiv_apply]
  rfl

/-- The identity homeomorphism induces the identity isomorphism under
`FundamentalGroup.homeomorphAbelianizationMulEquivOfEq`. -/
@[simp]
theorem homeomorphAbelianizationMulEquivOfEq_refl {x : X} (h : (Homeomorph.refl X) x = x) :
    homeomorphAbelianizationMulEquivOfEq (Homeomorph.refl X) h =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  rw [homeomorphAbelianizationMulEquivOfEq_of, homeomorphMulEquivOfEq_apply]
  exact congrArg Group.Abelianization.of (mapOfEq_id h g)

/-- Inverting the homeomorphism in `FundamentalGroup.homeomorphAbelianizationMulEquivOfEq` yields
the inverse isomorphism on abelianized fundamental groups. -/
@[simp]
theorem homeomorphAbelianizationMulEquivOfEq_symm (e : X ≃ₜ Y) {x : X} {y : Y}
    (h : e.symm y = x) :
    homeomorphAbelianizationMulEquivOfEq e.symm h =
      (homeomorphAbelianizationMulEquivOfEq e (e.symm_apply_eq.mp h).symm).symm := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  simp only [homeomorphAbelianizationMulEquivOfEq_of, homeomorphAbelianizationMulEquivOfEq_symm_of,
    homeomorphMulEquivOfEq_apply, homeomorphMulEquivOfEq_symm_apply]

/-- Composition of homeomorphisms induces composition of isomorphisms on abelianized fundamental
groups. -/
@[simp]
theorem homeomorphAbelianizationMulEquiv_trans (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) (x : X) :
    homeomorphAbelianizationMulEquiv (e.trans e') x =
      (homeomorphAbelianizationMulEquiv e x).trans
        (homeomorphAbelianizationMulEquiv e' (e x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ congrArg Group.Abelianization.of ?_
  have he : e.toContinuousMap x = e x := rfl
  have he' : e'.toContinuousMap (e x) = e' (e x) := rfl
  have hee' : (e.trans e').toContinuousMap x = e' (e x) := rfl
  exact (homeomorphMulEquiv_apply (e.trans e') x g).trans <|
    (mapOfEq_mapOfEq_eq_mapOfEq (Homeomorph.toContinuousMap_trans e e').symm
      he he' hee' g).symm.trans <|
      (congrArg (mapOfEq e'.toContinuousMap he') (homeomorphMulEquiv_apply e x g).symm).trans
        (homeomorphMulEquiv_apply e' (e x) _).symm

end Functoriality

end FundamentalGroup

namespace ContinuousMap.HomotopyEquiv

open scoped ContinuousMap

section HomotopyEquiv

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Group isomorphism $\pi_1(X, x)^{\mathrm{ab}} \simeq^* \pi_1(Y, e(x))^{\mathrm{ab}}$ on
abelianized fundamental groups induced by a homotopy equivalence $e : X \simeq_h Y$ at $x \in X$.
-/
def abelianizationFundamentalGroupMulEquiv (e : X ≃ₕ Y) (x : X) :
    Group.Abelianization (FundamentalGroup X x) ≃*
      Group.Abelianization (FundamentalGroup Y (e.toFun x)) :=
  (e.fundamentalGroupMulEquiv x).abelianizationCongr

/-- Explicit `MulEquiv.abelianizationCongr` characterization of
`ContinuousMap.HomotopyEquiv.abelianizationFundamentalGroupMulEquiv`. -/
lemma abelianizationFundamentalGroupMulEquiv_def (e : X ≃ₕ Y) (x : X) :
    e.abelianizationFundamentalGroupMulEquiv x =
      (e.fundamentalGroupMulEquiv x).abelianizationCongr := rfl

/-- Forward action of `ContinuousMap.HomotopyEquiv.abelianizationFundamentalGroupMulEquiv` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma abelianizationFundamentalGroupMulEquiv_of (e : X ≃ₕ Y) (x : X)
    (g : FundamentalGroup X x) :
    e.abelianizationFundamentalGroupMulEquiv x (Group.Abelianization.of g) =
      Group.Abelianization.of (e.fundamentalGroupMulEquiv x g) := rfl

/-- Inverse action of `ContinuousMap.HomotopyEquiv.abelianizationFundamentalGroupMulEquiv` on
`Abelianization.of g`. -/
@[simp, grind =]
lemma abelianizationFundamentalGroupMulEquiv_symm_of (e : X ≃ₕ Y) (x : X)
    (g : FundamentalGroup Y (e.toFun x)) :
    (e.abelianizationFundamentalGroupMulEquiv x).symm (Group.Abelianization.of g) =
      Group.Abelianization.of ((e.fundamentalGroupMulEquiv x).symm g) := rfl

/-- The identity homotopy equivalence induces the identity isomorphism on abelianized fundamental
groups. -/
@[simp]
theorem abelianizationFundamentalGroupMulEquiv_refl (x : X) :
    (ContinuousMap.HomotopyEquiv.refl X).abelianizationFundamentalGroupMulEquiv x =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  have h := DFunLike.congr_fun (fundamentalGroupMulEquiv_refl x) g
  exact (abelianizationFundamentalGroupMulEquiv_of (ContinuousMap.HomotopyEquiv.refl X) x g).trans
    (congrArg Group.Abelianization.of h)

/-- Composition of homotopy equivalences induces composition of isomorphisms on abelianized
fundamental groups. -/
@[simp]
theorem abelianizationFundamentalGroupMulEquiv_trans (e : X ≃ₕ Y) (e' : Y ≃ₕ Z) (x : X) :
    (e.trans e').abelianizationFundamentalGroupMulEquiv x =
      (e.abelianizationFundamentalGroupMulEquiv x).trans
        (e'.abelianizationFundamentalGroupMulEquiv (e.toFun x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  have h := DFunLike.congr_fun (fundamentalGroupMulEquiv_trans e e' x) g
  exact (abelianizationFundamentalGroupMulEquiv_of (e.trans e') x g).trans
    ((congrArg Group.Abelianization.of h).trans rfl)

end HomotopyEquiv

end ContinuousMap.HomotopyEquiv

namespace TauCeti

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Group isomorphism $\pi_1(X \times Y, (x, y))^{\mathrm{ab}} \simeq^* \pi_1(X, x)^{\mathrm{ab}}
\times \pi_1(Y, y)^{\mathrm{ab}}$ identifying the abelianized fundamental group of a binary product
space with the product of the abelianized fundamental groups. -/
def FundamentalGroup.abelianizationProdMulEquiv (x : X) (y : Y) :
    Group.Abelianization (_root_.FundamentalGroup (X × Y) (x, y)) ≃*
      Group.Abelianization (_root_.FundamentalGroup X x) ×
        Group.Abelianization (_root_.FundamentalGroup Y y) :=
  (FundamentalGroup.prodMulEquiv x y).abelianizationCongr.trans Group.Abelianization.prodMulEquiv

/-- Explicit composite-`MulEquiv` characterization of
`TauCeti.FundamentalGroup.abelianizationProdMulEquiv`. -/
lemma FundamentalGroup.abelianizationProdMulEquiv_def (x : X) (y : Y) :
    FundamentalGroup.abelianizationProdMulEquiv x y =
      (FundamentalGroup.prodMulEquiv x y).abelianizationCongr.trans
        Group.Abelianization.prodMulEquiv := rfl

/-- Forward action of `TauCeti.FundamentalGroup.abelianizationProdMulEquiv` on
`Abelianization.of g`, projecting onto the two factors via `ContinuousMap.fst` and
`ContinuousMap.snd`. -/
@[simp, grind =]
lemma FundamentalGroup.abelianizationProdMulEquiv_of (x : X) (y : Y)
    (g : _root_.FundamentalGroup (X × Y) (x, y)) :
    FundamentalGroup.abelianizationProdMulEquiv x y (Group.Abelianization.of g) =
      (Group.Abelianization.of (_root_.FundamentalGroup.map ContinuousMap.fst (x, y) g),
        Group.Abelianization.of (_root_.FundamentalGroup.map ContinuousMap.snd (x, y) g)) := by
  rw [FundamentalGroup.abelianizationProdMulEquiv_def, MulEquiv.trans_apply,
    Group.abelianizationCongr_of, Group.Abelianization.prodMulEquiv_of,
    _root_.FundamentalGroup.prodMulEquiv_apply]
  rfl

/-- Inverse action of `TauCeti.FundamentalGroup.abelianizationProdMulEquiv` on a pair of
abelianization classes `(Abelianization.of g, Abelianization.of h)`. -/
@[simp, grind =]
lemma FundamentalGroup.abelianizationProdMulEquiv_symm_of_of (x : X) (y : Y)
    (g : _root_.FundamentalGroup X x) (h : _root_.FundamentalGroup Y y) :
    (FundamentalGroup.abelianizationProdMulEquiv x y).symm
        (Group.Abelianization.of g, Group.Abelianization.of h) =
      Group.Abelianization.of ((FundamentalGroup.prodMulEquiv x y).symm (g, h)) := by
  apply (FundamentalGroup.abelianizationProdMulEquiv x y).injective
  rw [MulEquiv.apply_symm_apply, FundamentalGroup.abelianizationProdMulEquiv_def,
    MulEquiv.trans_apply, Group.abelianizationCongr_of, MulEquiv.apply_symm_apply,
    Group.Abelianization.prodMulEquiv_of]

end Product

end TauCeti

namespace FundamentalGroup

section BasepointTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Group isomorphism $\pi_1(X, x_0)^{\mathrm{ab}} \simeq^* \pi_1(X, x_1)^{\mathrm{ab}}$ on
abelianized fundamental groups induced by basepoint transport along a path $\gamma : \mathrm{Path}\
x_0\ x_1$. -/
def abelianizationMulEquivOfPath {x₀ x₁ : X} (γ : Path x₀ x₁) :
    Group.Abelianization (FundamentalGroup X x₀) ≃* Group.Abelianization (FundamentalGroup X x₁) :=
  (fundamentalGroupMulEquivOfPath γ).abelianizationCongr

/-- Explicit `MulEquiv.abelianizationCongr` characterization of
`FundamentalGroup.abelianizationMulEquivOfPath`. -/
lemma abelianizationMulEquivOfPath_def {x₀ x₁ : X} (γ : Path x₀ x₁) :
    abelianizationMulEquivOfPath γ =
      (fundamentalGroupMulEquivOfPath γ).abelianizationCongr := rfl

/-- Forward action of `FundamentalGroup.abelianizationMulEquivOfPath` on `Abelianization.of g`. -/
@[simp, grind =]
lemma abelianizationMulEquivOfPath_of {x₀ x₁ : X} (γ : Path x₀ x₁)
    (g : FundamentalGroup X x₀) :
    abelianizationMulEquivOfPath γ (Group.Abelianization.of g) =
      Group.Abelianization.of (fundamentalGroupMulEquivOfPath γ g) := rfl

/-- Inverse action of `FundamentalGroup.abelianizationMulEquivOfPath` on `Abelianization.of g`. -/
@[simp, grind =]
lemma abelianizationMulEquivOfPath_symm_of {x₀ x₁ : X} (γ : Path x₀ x₁)
    (g : FundamentalGroup X x₁) :
    (abelianizationMulEquivOfPath γ).symm (Group.Abelianization.of g) =
      Group.Abelianization.of ((fundamentalGroupMulEquivOfPath γ).symm g) := rfl

/-- Basepoint transport along the constant path induces the identity isomorphism on the abelianized
fundamental group. -/
@[simp]
theorem abelianizationMulEquivOfPath_refl (x : X) :
    abelianizationMulEquivOfPath (Path.refl x) =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  rw [abelianizationMulEquivOfPath_def, fundamentalGroupMulEquivOfPath_refl,
    Group.abelianizationCongr_refl]

/-- Basepoint transport along the reverse path $\gamma^{\mathrm{symm}}$ is the inverse isomorphism
on abelianized fundamental groups. -/
@[simp]
theorem abelianizationMulEquivOfPath_symm {x₀ x₁ : X} (γ : Path x₀ x₁) :
    abelianizationMulEquivOfPath γ.symm = (abelianizationMulEquivOfPath γ).symm := by
  rw [abelianizationMulEquivOfPath_def, abelianizationMulEquivOfPath_def,
    fundamentalGroupMulEquivOfPath_symm, Group.abelianizationCongr_symm]

/-- Basepoint transport along a concatenated path $\gamma.\mathrm{trans}\ \delta$ is the composite
of the transports on abelianized fundamental groups. -/
@[simp]
theorem abelianizationMulEquivOfPath_trans {x₀ x₁ x₂ : X} (γ : Path x₀ x₁) (δ : Path x₁ x₂) :
    abelianizationMulEquivOfPath (γ.trans δ) =
      (abelianizationMulEquivOfPath γ).trans (abelianizationMulEquivOfPath δ) := by
  rw [abelianizationMulEquivOfPath_def, abelianizationMulEquivOfPath_def,
    abelianizationMulEquivOfPath_def, fundamentalGroupMulEquivOfPath_trans,
    Group.abelianizationCongr_trans]

/-- Induced maps on abelianized fundamental groups commute with basepoint transport along paths. -/
theorem abelianizationMap_abelianizationMulEquivOfPath (f : C(X, Y)) {x₀ x₁ : X}
    (γ : Path x₀ x₁) (c : Group.Abelianization (FundamentalGroup X x₀)) :
    abelianizationMap f x₁ (abelianizationMulEquivOfPath γ c) =
      abelianizationMulEquivOfPath (γ.map f.continuous) (abelianizationMap f x₀ c) := by
  obtain ⟨g, rfl⟩ : ∃ g, Group.Abelianization.of g = c := QuotientGroup.mk'_surjective _ c
  simp only [abelianizationMulEquivOfPath_of, abelianizationMap_of,
    map_fundamentalGroupMulEquivOfPath]

/-- Basepoint transport along any closed loop $\gamma : \mathrm{Path}\ x\ x$ acts as the identity
automorphism on the abelianized fundamental group $\pi_1(X, x)^{\mathrm{ab}}$, because inner
automorphisms vanish in the abelianization. -/
theorem abelianizationMulEquivOfPath_loop_eq_refl {x : X} (γ : Path x x) :
    abelianizationMulEquivOfPath γ =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  refine Group.Abelianization.mulEquiv_ext fun g ↦ ?_
  rw [abelianizationMulEquivOfPath_of, fundamentalGroupMulEquivOfPath_eq_conj,
    MulAut.conj_apply, MulEquiv.refl_apply]
  have h := Group.Abelianization.of_inv_mul_mul (fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ g
  simpa only [inv_inv] using h

/-- **Path-independence of abelianized basepoint transport**: any two paths $\gamma, \delta :
\mathrm{Path}\ x_0\ x_1$ sharing the same endpoints induce the exact same isomorphism
$\pi_1(X, x_0)^{\mathrm{ab}} \simeq^* \pi_1(X, x_1)^{\mathrm{ab}}$. -/
theorem abelianizationMulEquivOfPath_eq {x₀ x₁ : X} (γ δ : Path x₀ x₁) :
    abelianizationMulEquivOfPath γ = abelianizationMulEquivOfPath δ := by
  have hloop : (abelianizationMulEquivOfPath δ).symm.trans (abelianizationMulEquivOfPath γ) =
      MulEquiv.refl _ := by
    rw [← abelianizationMulEquivOfPath_symm, ← abelianizationMulEquivOfPath_trans]
    exact abelianizationMulEquivOfPath_loop_eq_refl (δ.symm.trans γ)
  ext c
  have hc := DFunLike.congr_fun hloop (abelianizationMulEquivOfPath δ c)
  rwa [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.refl_apply] at hc

end BasepointTransport

section PathConnectedTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Canonical path-independent group isomorphism
$\pi_1(X, x_0)^{\mathrm{ab}} \simeq^* \pi_1(X, x_1)^{\mathrm{ab}}$ between abelianized fundamental
groups at any two points of a path-connected space $X$. -/
def abelianizationMulEquivOfPathConnected [PathConnectedSpace X] (x₀ x₁ : X) :
    Group.Abelianization (FundamentalGroup X x₀) ≃* Group.Abelianization (FundamentalGroup X x₁) :=
  abelianizationMulEquivOfPath (PathConnectedSpace.somePath x₀ x₁)

/-- Explicit `FundamentalGroup.abelianizationMulEquivOfPath` characterization of
`FundamentalGroup.abelianizationMulEquivOfPathConnected`. -/
lemma abelianizationMulEquivOfPathConnected_def [PathConnectedSpace X] (x₀ x₁ : X) :
    abelianizationMulEquivOfPathConnected x₀ x₁ =
      abelianizationMulEquivOfPath (PathConnectedSpace.somePath x₀ x₁) := rfl

/-- In a path-connected space, `FundamentalGroup.abelianizationMulEquivOfPathConnected` agrees with
transport along *every* path $\gamma : \mathrm{Path}\ x_0\ x_1$. -/
theorem abelianizationMulEquivOfPathConnected_eq_ofPath [PathConnectedSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) :
    abelianizationMulEquivOfPathConnected x₀ x₁ = abelianizationMulEquivOfPath γ :=
  abelianizationMulEquivOfPath_eq _ γ

/-- Canonical basepoint transport from $x$ to itself on $\pi_1(X, x)^{\mathrm{ab}}$ is the identity
isomorphism. -/
@[simp]
theorem abelianizationMulEquivOfPathConnected_self [PathConnectedSpace X] (x : X) :
    abelianizationMulEquivOfPathConnected x x =
      MulEquiv.refl (Group.Abelianization (FundamentalGroup X x)) := by
  rw [abelianizationMulEquivOfPathConnected_eq_ofPath (Path.refl x),
    abelianizationMulEquivOfPath_refl]

/-- Reversing the endpoints of canonical basepoint transport on abelianized fundamental groups
yields the inverse isomorphism. -/
@[simp]
theorem abelianizationMulEquivOfPathConnected_symm [PathConnectedSpace X] (x₀ x₁ : X) :
    (abelianizationMulEquivOfPathConnected x₀ x₁).symm =
      abelianizationMulEquivOfPathConnected x₁ x₀ := by
  let γ := PathConnectedSpace.somePath x₀ x₁
  rw [abelianizationMulEquivOfPathConnected_eq_ofPath γ,
    abelianizationMulEquivOfPathConnected_eq_ofPath γ.symm,
    abelianizationMulEquivOfPath_symm]

/-- Transitivity of canonical basepoint transport on abelianized fundamental groups across any three
points $x_0, x_1, x_2$ of a path-connected space. -/
@[simp]
theorem abelianizationMulEquivOfPathConnected_trans [PathConnectedSpace X] (x₀ x₁ x₂ : X) :
    (abelianizationMulEquivOfPathConnected x₀ x₁).trans
        (abelianizationMulEquivOfPathConnected x₁ x₂) =
      abelianizationMulEquivOfPathConnected x₀ x₂ := by
  let γ := PathConnectedSpace.somePath x₀ x₁
  let δ := PathConnectedSpace.somePath x₁ x₂
  rw [abelianizationMulEquivOfPathConnected_eq_ofPath γ,
    abelianizationMulEquivOfPathConnected_eq_ofPath δ,
    ← abelianizationMulEquivOfPath_trans,
    abelianizationMulEquivOfPathConnected_eq_ofPath (γ.trans δ)]

/-- Pointwise transitivity of canonical basepoint transport on abelianized fundamental groups
across three points $x_0, x_1, x_2$ of a path-connected space. -/
@[simp]
theorem abelianizationMulEquivOfPathConnected_trans_apply [PathConnectedSpace X] (x₀ x₁ x₂ : X)
    (c : Group.Abelianization (FundamentalGroup X x₀)) :
    abelianizationMulEquivOfPathConnected x₁ x₂
        (abelianizationMulEquivOfPathConnected x₀ x₁ c) =
      abelianizationMulEquivOfPathConnected x₀ x₂ c := by
  rw [← MulEquiv.trans_apply, abelianizationMulEquivOfPathConnected_trans]

/-- **Free-homotopy invariance of abelianized fundamental-group homomorphisms (with explicit
homotopy)**: for any homotopy $H : f_0.\mathrm{Homotopy}\ f_1$ between continuous maps $f_0, f_1 :
C(X, Y)$, basepoint transport along the trace $H.\mathrm{evalAt}\ x$ carries $(f_0)_*^{\mathrm{ab}}$
to $(f_1)_*^{\mathrm{ab}}$. -/
theorem _root_.ContinuousMap.Homotopy.abelianizationMulEquivOfPath_evalAt_abelianizationMap
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (x : X)
    (c : Group.Abelianization (FundamentalGroup X x)) :
    abelianizationMulEquivOfPath (H.evalAt x) (abelianizationMap f₀ x c) =
      abelianizationMap f₁ x c := by
  obtain ⟨g, rfl⟩ : ∃ g, Group.Abelianization.of g = c := QuotientGroup.mk'_surjective _ c
  simp only [abelianizationMap_of, abelianizationMulEquivOfPath_of,
    H.fundamentalGroupMulEquivOfPath_evalAt_map]

/-- **Canonical free-homotopy invariance of abelianized fundamental-group homomorphisms**: if $Y$ is
path connected and $f_0, f_1 : C(X, Y)$ are freely homotopic ($f_0.\mathrm{Homotopic}\ f_1$), then
$(f_0)_*^{\mathrm{ab}}$ and $(f_1)_*^{\mathrm{ab}}$ agree after the canonical path-independent
basepoint identification $\pi_1(Y, f_0(x))^{\mathrm{ab}} \simeq^* \pi_1(Y, f_1(x))^{\mathrm{ab}}$,
completely independent of the choice of homotopy. -/
theorem _root_.ContinuousMap.Homotopic.abelianizationMulEquivOfPathConnected_comp_abelianizationMap
    [PathConnectedSpace Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) (x : X) :
    (abelianizationMulEquivOfPathConnected (f₀ x) (f₁ x)).toMonoidHom.comp
        (abelianizationMap f₀ x) =
      abelianizationMap f₁ x := by
  obtain ⟨H⟩ := h
  refine MonoidHom.ext fun c ↦ ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    abelianizationMulEquivOfPathConnected_eq_ofPath (H.evalAt x)]
  exact H.abelianizationMulEquivOfPath_evalAt_abelianizationMap x c

/-- Pointwise form of canonical free-homotopy invariance on abelianized fundamental groups. -/
theorem _root_.ContinuousMap.Homotopic.abelianizationMulEquivOfPathConnected_abelianizationMap
    [PathConnectedSpace Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) (x : X)
    (c : Group.Abelianization (FundamentalGroup X x)) :
    abelianizationMulEquivOfPathConnected (f₀ x) (f₁ x) (abelianizationMap f₀ x c) =
      abelianizationMap f₁ x c :=
  DFunLike.congr_fun (h.abelianizationMulEquivOfPathConnected_comp_abelianizationMap x) c

/-- Freely homotopic continuous maps $f_0, f_1 : C(X, Y)$ into a path-connected space $Y$ sending
$x$ to the same point $y$ induce identical homomorphisms
$\pi_1(X, x)^{\mathrm{ab}} \to^* \pi_1(Y, y)^{\mathrm{ab}}$, even when the homotopy moves the
basepoint along a non-nullhomotopic loop. -/
theorem _root_.ContinuousMap.Homotopic.abelianizationMapOfEq_eq
    [PathConnectedSpace Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) {x : X} {y : Y}
    (hf₀ : f₀ x = y) (hf₁ : f₁ x = y) :
    abelianizationMapOfEq f₀ hf₀ = abelianizationMapOfEq f₁ hf₁ := by
  refine MonoidHom.ext fun c ↦ ?_
  have h₀ : abelianizationMapOfEq f₀ hf₀ c =
      abelianizationMulEquivOfPathConnected (f₀ x) y (abelianizationMap f₀ x c) := by
    subst hf₀; simp
  have h₁ : abelianizationMapOfEq f₁ hf₁ c =
      abelianizationMulEquivOfPathConnected (f₁ x) y (abelianizationMap f₁ x c) := by
    subst hf₁; simp
  rw [h₀, h₁, ← h.abelianizationMulEquivOfPathConnected_abelianizationMap x c,
    abelianizationMulEquivOfPathConnected_trans_apply]

end PathConnectedTransport

end FundamentalGroup

namespace TauCeti

section MayerVietoris

open CategoryTheory Set

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- **Based Seifert--van Kampen theorem as a `Group.IsPushoutSquare`**: if the interiors of
path-connected subsets $A, B \subseteq X$ cover $X$, their intersection $A \cap B$ is path
connected, and $x \in A \cap B$, then the four inclusion-induced homomorphisms on fundamental
groups form a universal pushout square `Group.IsPushoutSquare` into target groups in any universe.
-/
theorem isPushoutSquare_fundamentalGroup {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    Group.IsPushoutSquare.{v}
      (_root_.FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
      (_root_.FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
        (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
      (_root_.FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩)
      (_root_.FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩) :=
  ⟨(GrpCat.commSq_ofHom_iff _ _ _ _).mp
      (isPushout_fundamentalGroup hCover hA hB hAB hxA hxB).toCommSq,
    fun {K} _ fA fB hf ↦ ⟨vanKampenDesc hCover hA hB hAB hxA hxB fA fB hf.w,
      ⟨vanKampenDesc_comp_map_left hCover hA hB hAB hxA hxB fA fB hf.w,
        vanKampenDesc_comp_map_right hCover hA hB hAB hxA hxB fA fB hf.w⟩,
      fun Ψ ⟨hΨA, hΨB⟩ ↦ vanKampen_hom_ext (K := K) (f := Ψ) hCover hA hB hAB hxA hxB
        (hΨA.trans (vanKampenDesc_comp_map_left hCover hA hB hAB hxA hxB fA fB hf.w).symm)
        (hΨB.trans (vanKampenDesc_comp_map_right hCover hA hB hAB hxA hxB fA fB hf.w).symm)⟩⟩

/-- Variant of `TauCeti.isPushoutSquare_fundamentalGroup` phrased with `FundamentalGroup.mapOfEq`
so all cocone homomorphisms share the exact ambient basepoint `x : X`. -/
theorem isPushoutSquare_fundamentalGroup_mapOfEq {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    Group.IsPushoutSquare.{v}
      (_root_.FundamentalGroup.mapOfEq (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
        (y := (⟨x, hxA⟩ : A)) (ContinuousMap.inclusion inter_subset_left) rfl)
      (_root_.FundamentalGroup.mapOfEq (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
        (y := (⟨x, hxB⟩ : B)) (ContinuousMap.inclusion inter_subset_right) rfl)
      (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
        (ContinuousMap.subtypeVal A) rfl)
      (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
        (ContinuousMap.subtypeVal B) rfl) := by
  refine (isPushoutSquare_fundamentalGroup hCover hA hB hAB hxA hxB).of_mulEquiv
    (e₀ := MulEquiv.refl _) (e₁ := MulEquiv.refl _)
    (e₂ := MulEquiv.refl _) (e := MulEquiv.refl _) ?_ ?_ ?_ ?_ <;>
    exact MonoidHom.ext fun g ↦
      (DFunLike.congr_fun (_root_.FundamentalGroup.mapOfEq_rfl _) g).symm

/-- **Abelianized Seifert--van Kampen theorem**: if the interiors of path-connected subsets
$A, B \subseteq X$ cover $X$, their intersection $A \cap B$ is path connected, and
$x \in A \cap B$, then the four `FundamentalGroup.abelianizationMap` homomorphisms induced by the
inclusions form a categorical pushout square in `CommGrpCat`. -/
theorem isPushout_commGrpCat_abelianization_fundamentalGroup {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    IsPushout
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMap
        (ContinuousMap.inclusion inter_subset_left) (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMap
        (ContinuousMap.inclusion inter_subset_right) (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMap
        (ContinuousMap.subtypeVal A) ⟨x, hxA⟩))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMap
        (ContinuousMap.subtypeVal B) ⟨x, hxB⟩)) :=
  (isPushoutSquare_fundamentalGroup hCover hA hB hAB hxA hxB).isPushout_commGrpCat

/-- Variant of `TauCeti.isPushout_commGrpCat_abelianization_fundamentalGroup` phrased with
`FundamentalGroup.abelianizationMapOfEq` at the exact ambient basepoint `x : X`. -/
theorem isPushout_commGrpCat_abelianization_fundamentalGroup_mapOfEq {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    IsPushout
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
        (ContinuousMap.inclusion inter_subset_left) rfl))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
        (ContinuousMap.inclusion inter_subset_right) rfl))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, hxA⟩ : A)) (y := x) (ContinuousMap.subtypeVal A) rfl))
      (CommGrpCat.ofHom (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, hxB⟩ : B)) (y := x) (ContinuousMap.subtypeVal B) rfl)) :=
  (isPushoutSquare_fundamentalGroup_mapOfEq hCover hA hB hAB hxA hxB).isPushout_commGrpCat

/-- Universal commutative-group cocone factorization of the abelianized Seifert--van Kampen square:
every pair of homomorphisms out of $\pi_1(A, x)^{\mathrm{ab}}$ and $\pi_1(B, x)^{\mathrm{ab}}$ into
a commutative group $M$ (in any universe) agreeing on $\pi_1(A \cap B, x)^{\mathrm{ab}}$ factors
uniquely through $\pi_1(X, x)^{\mathrm{ab}}$. -/
theorem existsUnique_abelianization_fundamentalGroup {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    {M : Type v} [CommGroup M]
    (fA : Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩) →* M)
    (fB : Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩) →* M)
    (hf : (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
        (ContinuousMap.inclusion inter_subset_left) rfl).IsCommutingSquare
      (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
        (ContinuousMap.inclusion inter_subset_right) rfl) fA fB) :
    ∃! Φ : Group.Abelianization (_root_.FundamentalGroup X x) →* M,
      Φ.comp (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
          (ContinuousMap.subtypeVal A) rfl) = fA ∧
        Φ.comp (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
          (ContinuousMap.subtypeVal B) rfl) = fB :=
  (isPushoutSquare_fundamentalGroup_mapOfEq hCover hA hB hAB hxA hxB).existsUnique_abelianization
    fA fB hf

/-- Additive Mayer--Vietoris difference homomorphism
$\pi_1(A \cap B, x)^{\mathrm{ab}} \to_+ \pi_1(A, x)^{\mathrm{ab}} \times \pi_1(B, x)^{\mathrm{ab}}$
sending $c \mapsto (i_{A*}(c), -i_{B*}(c))$. -/
def mayerVietorisAbDiff (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    Additive (Group.Abelianization (_root_.FundamentalGroup ↥(A ∩ B) ⟨x, mem_inter hxA hxB⟩)) →+
      Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
        Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩)) :=
  (MonoidHom.toAdditive
    (_root_.FundamentalGroup.abelianizationMapOfEq
      (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
      (ContinuousMap.inclusion inter_subset_left) rfl)).prod
    (-(MonoidHom.toAdditive
      (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
        (ContinuousMap.inclusion inter_subset_right) rfl)))

/-- Explicit `AddMonoidHom.prod` characterization of `TauCeti.mayerVietorisAbDiff`. -/
lemma mayerVietorisAbDiff_def (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    mayerVietorisAbDiff A B x hxA hxB =
      (MonoidHom.toAdditive
        (_root_.FundamentalGroup.abelianizationMapOfEq
          (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
          (ContinuousMap.inclusion inter_subset_left) rfl)).prod
        (-(MonoidHom.toAdditive
          (_root_.FundamentalGroup.abelianizationMapOfEq
            (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
            (ContinuousMap.inclusion inter_subset_right) rfl))) := rfl

/-- Pointwise evaluation of `TauCeti.mayerVietorisAbDiff` sending $c$ to
$(i_{A*}^{\mathrm{ab}}(c), -i_{B*}^{\mathrm{ab}}(c))$. -/
@[simp, grind =]
lemma mayerVietorisAbDiff_apply (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    (c : Additive (Group.Abelianization (_root_.FundamentalGroup ↥(A ∩ B) ⟨x,
      mem_inter hxA hxB⟩))) :
    mayerVietorisAbDiff A B x hxA hxB c =
      (MonoidHom.toAdditive
        (_root_.FundamentalGroup.abelianizationMapOfEq
          (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
          (ContinuousMap.inclusion inter_subset_left) rfl) c,
        -(MonoidHom.toAdditive
          (_root_.FundamentalGroup.abelianizationMapOfEq
            (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
            (ContinuousMap.inclusion inter_subset_right) rfl) c)) := rfl

/-- Additive Mayer--Vietoris sum homomorphism
$\pi_1(A, x)^{\mathrm{ab}} \times \pi_1(B, x)^{\mathrm{ab}} \to_+ \pi_1(X, x)^{\mathrm{ab}}$
sending $(a, b) \mapsto j_{A*}(a) + j_{B*}(b)$. -/
def mayerVietorisAbSum (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
        Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩)) →+
      Additive (Group.Abelianization (_root_.FundamentalGroup X x)) :=
  (MonoidHom.toAdditive
    (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
      (ContinuousMap.subtypeVal A) rfl)).coprod
    (MonoidHom.toAdditive
      (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
        (ContinuousMap.subtypeVal B) rfl))

/-- Explicit `AddMonoidHom.coprod` characterization of `TauCeti.mayerVietorisAbSum`. -/
lemma mayerVietorisAbSum_def (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    mayerVietorisAbSum A B x hxA hxB =
      (MonoidHom.toAdditive
        (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
           (ContinuousMap.subtypeVal A) rfl)).coprod
        (MonoidHom.toAdditive
          (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
            (ContinuousMap.subtypeVal B) rfl)) := rfl

/-- Pointwise evaluation of `TauCeti.mayerVietorisAbSum` sending $(a, b)$ to
$j_{A*}^{\mathrm{ab}}(a) + j_{B*}^{\mathrm{ab}}(b)$. -/
@[simp, grind =]
lemma mayerVietorisAbSum_apply (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B)
    (p : Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
        Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩))) :
    mayerVietorisAbSum A B x hxA hxB p =
      MonoidHom.toAdditive
        (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
          (ContinuousMap.subtypeVal A) rfl) p.1 +
        MonoidHom.toAdditive
          (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
            (ContinuousMap.subtypeVal B) rfl) p.2 := rfl

/-- Unconditionally on any subsets $A, B \subseteq X$ containing $x$, the composite of the additive
Mayer--Vietoris sum and difference maps on abelianized fundamental groups is zero. -/
@[simp]
theorem mayerVietorisAbSum_comp_mayerVietorisAbDiff
    (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B) :
    (mayerVietorisAbSum A B x hxA hxB).comp (mayerVietorisAbDiff A B x hxA hxB) = 0 := by
  have hab : (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
        (ContinuousMap.subtypeVal A) rfl).comp
      (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
        (ContinuousMap.inclusion inter_subset_left) rfl) =
      (_root_.FundamentalGroup.abelianizationMapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
        (ContinuousMap.subtypeVal B) rfl).comp
      (_root_.FundamentalGroup.abelianizationMapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
        (ContinuousMap.inclusion inter_subset_right) rfl) := by
    refine Group.Abelianization.hom_ext _ _
      (MonoidHom.ext fun g ↦ congrArg Group.Abelianization.of ?_)
    exact (_root_.FundamentalGroup.mapOfEq_comp (ContinuousMap.subtypeVal A)
      (ContinuousMap.inclusion inter_subset_left) rfl rfl g).trans
      ((_root_.FundamentalGroup.mapOfEq_congr rfl _ _ g).trans
        (_root_.FundamentalGroup.mapOfEq_comp (ContinuousMap.subtypeVal B)
          (ContinuousMap.inclusion inter_subset_right) rfl rfl g).symm)
  refine AddMonoidHom.ext fun c ↦ ?_
  rw [AddMonoidHom.comp_apply, mayerVietorisAbDiff_apply, mayerVietorisAbSum_apply, map_neg,
    AddMonoidHom.zero_apply]
  exact add_neg_eq_zero.mpr (congrArg Additive.ofMul (DFunLike.congr_fun hab c.toMul))

/-- **Mayer--Vietoris surjectivity on abelianized fundamental groups**: under Seifert--van Kampen
hypotheses, the additive sum homomorphism `TauCeti.mayerVietorisAbSum` is surjective. -/
theorem surjective_mayerVietorisAbSum {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    Function.Surjective (mayerVietorisAbSum A B x hxA hxB) := by
  have hsup := (isPushoutSquare_fundamentalGroup_mapOfEq hCover hA hB hAB
    hxA hxB).sup_range_abelianization_eq_top
  intro z
  have hz : z.toMul ∈
      (Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxA⟩ : A)) (y := x)
        (ContinuousMap.subtypeVal A) rfl)).range ⊔
      (Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxB⟩ : B)) (y := x)
        (ContinuousMap.subtypeVal B) rfl)).range := by
    rw [hsup]; exact Subgroup.mem_top z.toMul
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, huv⟩ := Subgroup.mem_sup.mp hz
  exact ⟨(Additive.ofMul a, Additive.ofMul b), (congrArg Additive.ofMul huv).trans (ofMul_toMul z)⟩

/-- **Mayer--Vietoris middle exactness on abelianized fundamental groups**: under Seifert--van
Kampen hypotheses, the kernel of `TauCeti.mayerVietorisAbSum` equals the image of
`TauCeti.mayerVietorisAbDiff`. -/
theorem ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    (mayerVietorisAbSum A B x hxA hxB).ker =
      (mayerVietorisAbDiff A B x hxA hxB).range := by
  apply le_antisymm
  · intro p hp
    let AA := Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩))
    let AB := Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩))
    let R := (mayerVietorisAbDiff A B x hxA hxB).range
    let q : AA × AB →+ (AA × AB) ⧸ R := QuotientAddGroup.mk' R
    let fA : Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩) →*
        Multiplicative ((AA × AB) ⧸ R) :=
      { toFun a := Multiplicative.ofAdd (q (AddMonoidHom.inl AA AB (Additive.ofMul a)))
        map_one' := by rw [ofMul_one, map_zero, map_zero, ofAdd_zero]
        map_mul' a₁ a₂ := by rw [ofMul_mul, map_add, map_add, ofAdd_add] }
    let fB : Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩) →*
        Multiplicative ((AA × AB) ⧸ R) :=
      { toFun b := Multiplicative.ofAdd (q (AddMonoidHom.inr AA AB (Additive.ofMul b)))
        map_one' := by rw [ofMul_one, map_zero, map_zero, ofAdd_zero]
        map_mul' b₁ b₂ := by rw [ofMul_mul, map_add, map_add, ofAdd_add] }
    have hsq := isPushoutSquare_fundamentalGroup_mapOfEq.{u, u} hCover hA hB hAB hxA hxB
    have hf : (Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxA⟩ : A))
        (ContinuousMap.inclusion inter_subset_left) rfl)).IsCommutingSquare
      (Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq
        (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B))) (y := (⟨x, hxB⟩ : B))
        (ContinuousMap.inclusion inter_subset_right) rfl)) fA fB := by
      rw [MonoidHom.isCommutingSquare_iff_forall]
      intro c
      have hq0 : q (mayerVietorisAbDiff A B x hxA hxB (Additive.ofMul c)) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul c, rfl⟩
      have hsplit : mayerVietorisAbDiff A B x hxA hxB (Additive.ofMul c) =
          AddMonoidHom.inl AA AB (Additive.ofMul (Group.Abelianization.map
            (_root_.FundamentalGroup.mapOfEq (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
              (y := (⟨x, hxA⟩ : A)) (ContinuousMap.inclusion inter_subset_left) rfl) c)) -
          AddMonoidHom.inr AA AB (Additive.ofMul (Group.Abelianization.map
            (_root_.FundamentalGroup.mapOfEq (x := (⟨x, mem_inter hxA hxB⟩ : ↥(A ∩ B)))
              (y := (⟨x, hxB⟩ : B)) (ContinuousMap.inclusion inter_subset_right) rfl) c)) :=
        (mayerVietorisAbDiff_apply A B x hxA hxB (Additive.ofMul c)).trans
          (Prod.ext (sub_zero _).symm (zero_sub _).symm)
      rw [hsplit, map_sub, sub_eq_zero] at hq0
      exact congrArg Multiplicative.ofAdd hq0
    let Φ := hsq.descAbelianization fA fB hf
    let jA := Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxA⟩ : A)) (y :=
      x)
      (ContinuousMap.subtypeVal A) rfl)
    let jB := Group.Abelianization.map (_root_.FundamentalGroup.mapOfEq (x := (⟨x, hxB⟩ : B)) (y :=
      x)
      (ContinuousMap.subtypeVal B) rfl)
    have hmul : jA p.1.toMul * jB p.2.toMul = 1 := congrArg Additive.toMul hp
    have hΦ : Φ (jA p.1.toMul * jB p.2.toMul) = 1 := by rw [hmul, map_one]
    rw [map_mul, hsq.descAbelianization_apply_left fA fB hf p.1.toMul,
      hsq.descAbelianization_apply_right fA fB hf p.2.toMul] at hΦ
    have hqp : q p = 0 := by
      have hadd := congrArg Multiplicative.toAdd hΦ
      change q (AddMonoidHom.inl AA AB (Additive.ofMul p.1.toMul)) +
        q (AddMonoidHom.inr AA AB (Additive.ofMul p.2.toMul)) = 0 at hadd
      rw [ofMul_toMul, ofMul_toMul, ← map_add] at hadd
      have hinlr : AddMonoidHom.inl AA AB p.1 + AddMonoidHom.inr AA AB p.2 = p := by ext <;> simp
      rwa [hinlr] at hadd
    exact (QuotientAddGroup.eq_zero_iff p).mp hqp
  · intro p ⟨c, hc⟩
    rw [AddMonoidHom.mem_ker, ← hc, ← AddMonoidHom.comp_apply,
      mayerVietorisAbSum_comp_mayerVietorisAbDiff, AddMonoidHom.zero_apply]

/-- **Canonical Mayer--Vietoris quotient isomorphism on abelianized fundamental groups**: under
Seifert--van Kampen hypotheses, `TauCeti.mayerVietorisAbSum` descends to an additive isomorphism
from $(\pi_1(A, x)^{\mathrm{ab}} \times \pi_1(B, x)^{\mathrm{ab}}) \mathbin{/}
\mathrm{im}(\mathrm{mayerVietorisAbDiff})$ onto $\pi_1(X, x)^{\mathrm{ab}}$. -/
def mayerVietorisAbQuotientAddEquiv {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    (Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
      Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩))) ⧸
      (mayerVietorisAbDiff A B x hxA hxB).range ≃+
      Additive (Group.Abelianization (_root_.FundamentalGroup X x)) :=
  QuotientAddGroup.liftEquiv (mayerVietorisAbDiff A B x hxA hxB).range
    (surjective_mayerVietorisAbSum hCover hA hB hAB hxA hxB)
    (ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff hCover hA hB hAB hxA hxB).symm

/-- Explicit `QuotientAddGroup.liftEquiv` characterization of
`TauCeti.mayerVietorisAbQuotientAddEquiv`. -/
lemma mayerVietorisAbQuotientAddEquiv_def {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    mayerVietorisAbQuotientAddEquiv hCover hA hB hAB hxA hxB =
      QuotientAddGroup.liftEquiv (mayerVietorisAbDiff A B x hxA hxB).range
        (surjective_mayerVietorisAbSum hCover hA hB hAB hxA hxB)
        (ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff hCover hA hB hAB hxA hxB).symm := rfl

/-- Evaluating `TauCeti.mayerVietorisAbQuotientAddEquiv` on the quotient class of `p` gives
`TauCeti.mayerVietorisAbSum` at `p`. -/
@[simp, grind =]
lemma mayerVietorisAbQuotientAddEquiv_mk {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (p : Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
      Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩))) :
    mayerVietorisAbQuotientAddEquiv hCover hA hB hAB hxA hxB (QuotientAddGroup.mk p) =
      mayerVietorisAbSum A B x hxA hxB p := rfl

/-- The inverse of `TauCeti.mayerVietorisAbQuotientAddEquiv` sends `mayerVietorisAbSum ... p` back
to its quotient class `QuotientAddGroup.mk p`. -/
@[grind =]
lemma mayerVietorisAbQuotientAddEquiv_symm_mayerVietorisAbSum {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (p : Additive (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) ×
      Additive (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩))) :
    (mayerVietorisAbQuotientAddEquiv hCover hA hB hAB hxA hxB).symm
        (mayerVietorisAbSum A B x hxA hxB p) =
      QuotientAddGroup.mk p :=
  (AddEquiv.symm_apply_eq _).mpr rfl

/-- On the left summand inclusion, the inverse of `TauCeti.mayerVietorisAbQuotientAddEquiv` maps
$j_{A*}(a)$ to the quotient class of $(a, 0)$. -/
@[simp, grind =]
lemma mayerVietorisAbQuotientAddEquiv_symm_left {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (a : Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) :
    (mayerVietorisAbQuotientAddEquiv hCover hA hB hAB hxA hxB).symm
        (Additive.ofMul (_root_.FundamentalGroup.abelianizationMapOfEq
          (x := (⟨x, hxA⟩ : A)) (y := x) (ContinuousMap.subtypeVal A) rfl a)) =
      QuotientAddGroup.mk (Additive.ofMul a, 0) :=
  (AddEquiv.symm_apply_eq _).mpr
    (by rw [mayerVietorisAbQuotientAddEquiv_mk, mayerVietorisAbSum_apply, map_zero, add_zero]; rfl)

/-- On the right summand inclusion, the inverse of `TauCeti.mayerVietorisAbQuotientAddEquiv` maps
$j_{B*}(b)$ to the quotient class of $(0, b)$. -/
@[simp, grind =]
lemma mayerVietorisAbQuotientAddEquiv_symm_right {A B : Set X} {x : X}
    (hCover : interior A ∪ interior B = univ) (hA : IsPathConnected A)
    (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B)
    (b : Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩)) :
    (mayerVietorisAbQuotientAddEquiv hCover hA hB hAB hxA hxB).symm
        (Additive.ofMul (_root_.FundamentalGroup.abelianizationMapOfEq
          (x := (⟨x, hxB⟩ : B)) (y := x) (ContinuousMap.subtypeVal B) rfl b)) =
      QuotientAddGroup.mk (0, Additive.ofMul b) :=
  (AddEquiv.symm_apply_eq _).mpr
    (by rw [mayerVietorisAbQuotientAddEquiv_mk, mayerVietorisAbSum_apply, map_zero, zero_add]; rfl)

end MayerVietoris

section MayerVietorisWitness

open Set

/-- Non-vacuity witness: there exists a space $X$ with basepoint $x$ and subsets $A, B \subseteq X$
such that $\pi_1(X, x)^{\mathrm{ab}}$ is nontrivial and `TauCeti.mayerVietorisAbSum` is surjective
with exact kernel equal to the range of `TauCeti.mayerVietorisAbDiff`. -/
theorem exists_nontrivial_mayerVietorisAbSum_surjective :
    ∃ (X : Type) (_ : TopologicalSpace X) (A B : Set X) (x : X) (hxA : x ∈ A) (hxB : x ∈ B),
      Nontrivial (Additive (Group.Abelianization (_root_.FundamentalGroup X x))) ∧
        Function.Surjective (mayerVietorisAbSum A B x hxA hxB) ∧
        (mayerVietorisAbSum A B x hxA hxB).ker =
          (mayerVietorisAbDiff A B x hxA hxB).range := by
  have hnt : Nontrivial (Additive (Group.Abelianization (_root_.FundamentalGroup Circle 1))) := by
    let e := MulEquiv.toAdditive ((Circle.fundamentalGroupMulEquiv 1).abelianizationCongr.trans
      Group.Abelianization.equivOfComm.symm)
    exact e.symm.injective.nontrivial
  have hcov : interior (univ : Set Circle) ∪ interior (univ : Set Circle) = univ := by simp
  have hpc : IsPathConnected (univ : Set Circle) := isPathConnected_univ
  have hpci : IsPathConnected ((univ : Set Circle) ∩ univ) := by simpa using isPathConnected_univ
  exact ⟨Circle, inferInstance, univ, univ, 1, mem_univ 1, mem_univ 1, hnt,
    surjective_mayerVietorisAbSum hcov hpc hpc hpci (mem_univ 1) (mem_univ 1),
    ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff hcov hpc hpc hpci
      (mem_univ 1) (mem_univ 1)⟩

/-- Non-degenerate proper-cover `[Nontrivial]` witness for Mayer--Vietoris exactness: on
`Circle × ℝ` covered by the two proper open sets `A = {p | p.2 < 1}` and `B = {p | -1 < p.2}`
with path-connected overlap `A ∩ B` containing `(1, 0)`, the abelianized fundamental group
$\pi_1(S^1 \times \mathbb{R}, (1, 0))^{\mathrm{ab}}$ is nontrivial,
`TauCeti.mayerVietorisAbSum` is surjective, and its kernel equals the range of
`TauCeti.mayerVietorisAbDiff`. -/
theorem mayerVietorisAb_circle_prod_real_proper_cover :
    let A : Set (Circle × ℝ) := {p | p.2 < 1}
    let B : Set (Circle × ℝ) := {p | -1 < p.2}
    ∃ (hxA : ((1 : Circle), (0 : ℝ)) ∈ A) (hxB : ((1 : Circle), (0 : ℝ)) ∈ B),
      A ≠ univ ∧ B ≠ univ ∧ interior A ∪ interior B = univ ∧
        IsPathConnected A ∧ IsPathConnected B ∧ IsPathConnected (A ∩ B) ∧
        Nontrivial (Additive (Group.Abelianization (_root_.FundamentalGroup (Circle × ℝ) (1, 0)))) ∧
        Function.Surjective (mayerVietorisAbSum A B (1, 0) hxA hxB) ∧
        (mayerVietorisAbSum A B (1, 0) hxA hxB).ker =
          (mayerVietorisAbDiff A B (1, 0) hxA hxB).range := by
  let A : Set (Circle × ℝ) := {p | p.2 < 1}
  let B : Set (Circle × ℝ) := {p | -1 < p.2}
  have hxA : ((1 : Circle), (0 : ℝ)) ∈ A := mem_ofPred_eq.mpr zero_lt_one
  have hxB : ((1 : Circle), (0 : ℝ)) ∈ B := mem_ofPred_eq.mpr neg_one_lt_zero
  have hA_ne : A ≠ univ := fun h ↦ by
    have hmem : ((1 : Circle), (1 : ℝ)) ∈ A := h ▸ mem_univ _
    exact lt_irrefl (1 : ℝ) (mem_ofPred_eq.mp hmem)
  have hB_ne : B ≠ univ := fun h ↦ by
    have hmem : ((1 : Circle), (-1 : ℝ)) ∈ B := h ▸ mem_univ _
    exact lt_irrefl (-1 : ℝ) (mem_ofPred_eq.mp hmem)
  have hA_open : IsOpen A := isOpen_lt continuous_snd continuous_const
  have hB_open : IsOpen B := isOpen_lt continuous_const continuous_snd
  have hCover : interior A ∪ interior B = univ := by
    rw [hA_open.interior_eq, hB_open.interior_eq]
    ext p
    simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
    rcases lt_or_ge p.2 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hA_eq : A = (univ : Set Circle) ×ˢ Iio (1 : ℝ) := by
    ext p; simp [A]
  have hB_eq : B = (univ : Set Circle) ×ˢ Ioi (-1 : ℝ) := by
    ext p; simp [B]
  have hAB_eq : A ∩ B = (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 := by
    ext p; simp [A, B, and_comm]
  have hA_pc : IsPathConnected A := by
    rw [hA_eq]
    exact isPathConnected_univ.prod ((convex_Iio (1 : ℝ)).isPathConnected ⟨0, zero_lt_one⟩)
  have hB_pc : IsPathConnected B := by
    rw [hB_eq]
    exact isPathConnected_univ.prod ((convex_Ioi (-1 : ℝ)).isPathConnected ⟨0, neg_one_lt_zero⟩)
  have hAB_pc : IsPathConnected (A ∩ B) := by
    rw [hAB_eq]
    exact isPathConnected_univ.prod
      ((convex_Ioo (-1 : ℝ) 1).isPathConnected ⟨0, neg_one_lt_zero, zero_lt_one⟩)
  have hntCircle : Nontrivial (Group.Abelianization (_root_.FundamentalGroup Circle 1)) := by
    let e := (Circle.fundamentalGroupMulEquiv 1).abelianizationCongr.trans
      Group.Abelianization.equivOfComm.symm
    exact e.symm.injective.nontrivial
  have hntProd : Nontrivial (Additive (Group.Abelianization
      (_root_.FundamentalGroup (Circle × ℝ) (1, 0)))) := by
    let e := MulEquiv.toAdditive (FundamentalGroup.abelianizationProdMulEquiv (1 : Circle) (0 : ℝ))
    exact e.symm.injective.nontrivial
  exact ⟨hxA, hxB, hA_ne, hB_ne, hCover, hA_pc, hB_pc, hAB_pc, hntProd,
    surjective_mayerVietorisAbSum hCover hA_pc hB_pc hAB_pc hxA hxB,
    ker_mayerVietorisAbSum_eq_range_mayerVietorisAbDiff hCover hA_pc hB_pc hAB_pc hxA hxB⟩

/-- Sharpness (negative) `[Nontrivial]` witness for Mayer--Vietoris exactness: on `Circle`,
the open cover `A = {1}ᶜ` and `B = {-1}ᶜ` satisfies `interior A ∪ interior B = univ` with
path-connected (contractible) sets `A` and `B` containing `x = Circle.exp (Real.pi / 2)`,
while `A ∩ B` is not path-connected and `TauCeti.mayerVietorisAbSum` is not surjective onto
the nontrivial abelianized fundamental group $\pi_1(S^1, x)^{\mathrm{ab}}$. -/
theorem not_surjective_mayerVietorisAbSum_circle_punctured :
    let A : Set Circle := {(1 : Circle)}ᶜ
    let B : Set Circle := {(-1 : Circle)}ᶜ
    let x : Circle := Circle.exp (Real.pi / 2)
    ∃ (hxA : x ∈ A) (hxB : x ∈ B),
      interior A ∪ interior B = univ ∧
        IsPathConnected A ∧ IsPathConnected B ∧
        ¬ IsPathConnected (A ∩ B) ∧
        Nontrivial (Additive (Group.Abelianization (_root_.FundamentalGroup Circle x))) ∧
        ¬ Function.Surjective (mayerVietorisAbSum A B x hxA hxB) := by
  let A : Set Circle := {(1 : Circle)}ᶜ
  let B : Set Circle := {(-1 : Circle)}ᶜ
  let x : Circle := Circle.exp (Real.pi / 2)
  have hx_coe : (x : ℂ) = Complex.I := by
    simp [x, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  have hxA : x ∈ A := fun h ↦ by
    have h' := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp [hx_coe] at h'
  have hxB : x ∈ B := fun h ↦ by
    have h' := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp [hx_coe] at h'
  have hA_open : IsOpen A := isClosed_singleton.isOpen_compl
  have hB_open : IsOpen B := isClosed_singleton.isOpen_compl
  have hCover : interior A ∪ interior B = univ := by
    rw [hA_open.interior_eq, hB_open.interior_eq]
    ext z
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true, A, B]
    by_cases hz : z = 1
    · exact Or.inr (hz ▸ (Circle.neg_ne_self 1).symm)
    · exact Or.inl hz
  have hB_contract : ContractibleSpace B :=
    ⟨⟨{ toFun := ContinuousMap.const B ()
        invFun := ContinuousMap.const Unit ⟨1, (Circle.neg_ne_self 1).symm⟩
        left_inv := ⟨circleChordHomotopy.toHomotopy.symm⟩
        right_inv := by
          have hcomp : (ContinuousMap.const B ()).comp
              (ContinuousMap.const Unit ⟨1, (Circle.neg_ne_self 1).symm⟩) =
              ContinuousMap.id Unit := by ext
          rw [hcomp] }⟩⟩
  let eAB : A ≃ₜ B :=
    { toFun := fun z ↦ ⟨-z.val, fun h ↦ z.property (by simpa using congrArg Neg.neg h)⟩
      invFun := fun z ↦ ⟨-z.val, fun h ↦ z.property (by simpa using congrArg Neg.neg h)⟩
      left_inv := fun z ↦ Subtype.ext (neg_neg z.val)
      right_inv := fun z ↦ Subtype.ext (neg_neg z.val)
      continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
      continuous_invFun := continuous_subtypeVal.neg.subtype_mk _ }
  have hA_contract : ContractibleSpace A := eAB.contractibleSpace
  have hA_sc : SimplyConnectedSpace A := inferInstance
  have hB_sc : SimplyConnectedSpace B := inferInstance
  have hA_pc : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hB_pc : IsPathConnected B := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hAB_not_pc : ¬ IsPathConnected (A ∩ B) := by
    intro hpc
    let U : Set Circle := {z | 0 < (z : ℂ).im}
    let V : Set Circle := {z | (z : ℂ).im < 0}
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtypeVal)
    have hVo : IsOpen V :=
      isOpen_lt (Complex.continuous_im.comp continuous_subtypeVal) continuous_const
    have hsub : A ∩ B ⊆ U ∪ V := by
      intro z ⟨hzA, hzB⟩
      rcases lt_trichotomy (z : ℂ).im 0 with him | him | him
      · exact Or.inr him
      · exfalso
        have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
          have hn := Circle.normSq_coe z
          rw [Complex.normSq_apply, ← sq, ← sq] at hn
          exact hn
        rw [him, zero_pow two_ne_zero, add_zero] at hsq
        rcases sq_eq_one_iff.1 hsq with hre | hre
        · exact hzA (Circle.ext (Complex.ext (by simp [hre]) (by simp [him])))
        · exact hzB (Circle.ext (Complex.ext (by simp [hre]) (by simp [him])))
      · exact Or.inl him
    have hnxA : -x ∈ A := fun h ↦ by
      have h' := congrArg (fun z : Circle ↦ (z : ℂ).im) h
      simp [hx_coe] at h'
    have hnxB : -x ∈ B := fun h ↦ by
      have h' := congrArg (fun z : Circle ↦ (z : ℂ).im) h
      simp [hx_coe] at h'
    have hU_ne : ((A ∩ B) ∩ U).Nonempty := ⟨x, ⟨hxA, hxB⟩, by simp [U, hx_coe]⟩
    have hV_ne : ((A ∩ B) ∩ V).Nonempty := ⟨-x, ⟨hnxA, hnxB⟩, by simp [V, hx_coe]⟩
    obtain ⟨z, -, hzU, hzV⟩ := hpc.isConnected.isPreconnected U V hUo hVo hsub hU_ne hV_ne
    exact lt_asymm (mem_ofPred_eq.mp hzU) (mem_ofPred_eq.mp hzV)
  have hntCircle : Nontrivial (Additive (Group.Abelianization (_root_.FundamentalGroup Circle x)))
    := by
    let e1 := (Circle.fundamentalGroupMulEquiv 1).abelianizationCongr.trans
      Group.Abelianization.equivOfComm.symm
    let e := MulEquiv.toAdditive
      ((_root_.FundamentalGroup.abelianizationMulEquivOfPathConnected x 1).trans e1)
    exact e.symm.injective.nontrivial
  have hnotSurj : ¬ Function.Surjective (mayerVietorisAbSum A B x hxA hxB) := by
    intro hsurj
    have hsubA : Subsingleton (Group.Abelianization (_root_.FundamentalGroup A ⟨x, hxA⟩)) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ b
      exact congrArg Group.Abelianization.of (Subsingleton.elim g h)
    have hsubB : Subsingleton (Group.Abelianization (_root_.FundamentalGroup B ⟨x, hxB⟩)) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ b
      exact congrArg Group.Abelianization.of (Subsingleton.elim g h)
    exact not_subsingleton (Additive (Group.Abelianization (_root_.FundamentalGroup Circle x)))
      hsurj.subsingleton
  exact ⟨hxA, hxB, hCover, hA_pc, hB_pc, hAB_not_pc, hntCircle, hnotSurj⟩

end MayerVietorisWitness

end TauCeti

end

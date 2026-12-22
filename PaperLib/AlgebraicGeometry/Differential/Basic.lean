module

public import PaperLib.AlgebraicGeometry.Differential.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-!
# Local, Stalk, Quasi-Coherence, and Smoothness Theory of Relative Differentials

Building on `PaperLib.AlgebraicGeometry.Differential.Defs`, this module develops the local
chart, stalk, quasi-coherence, finiteness, and vector-bundle properties of the sheaf of relative
Kähler differentials `AlgebraicGeometry.Scheme.Hom.differentials f` (`Ω_{X/S}`) for an arbitrary
morphism of schemes `f : X ⟶ S`:

1. **Open immersions**: for `u ≫ f = f' ≫ v` with open immersions `u, v`,
   `f.differentials.restrict u ≅ f'.differentials` (`differentialsRestrictIso`).
2. **Affine charts**: `(Spec.map φ).differentials ≅ tilde (CommRingCat.KaehlerDifferential φ)`,
   `CommRingCat.KaehlerDifferential (f.appLE V U e) ≃ₗ[Γ(X, U)] Γ(f.differentials, U)`.
3. **Stalks**: `f.differentials.presheaf.stalk x ≃ₗ[𝒪_{X,x}]`
   `CommRingCat.KaehlerDifferential (f.stalkMap x)` (`differentialsStalkEquiv`).
4. **Sheaf & bundle properties**: quasi-coherence, finite type, finite presentation, finite local
   freeness under `Smooth f`, rank `n` under `SmoothOfRelativeDimension n f`, and invertibility in
   relative dimension `1`, together with nontrivial and subsingleton witnesses over `Spec ℤ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.Derivation.pushforward`,
  `AlgebraicGeometry.Scheme.Hom.Derivation.restrict`,
  `AlgebraicGeometry.Scheme.Hom.differentialsRestrictIso`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullbackOpenImmersionIso`, and
  `AlgebraicGeometry.Scheme.Hom.differentialsRestrictResLEIso`: open-immersion compatibility on
  source and target.
* `AlgebraicGeometry.Scheme.Hom.differentialsSpecIso`,
  `AlgebraicGeometry.Scheme.Hom.differentialsSpecAlgebraMapIso`,
  `AlgebraicGeometry.Scheme.Hom.differentialsAppLEEquiv`, and
  `AlgebraicGeometry.Scheme.Hom.differentialsStalkEquiv`: affine spectrum, chart section, and stalk
  comparisons with Kähler differentials.
* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_differentials`,
  `AlgebraicGeometry.Scheme.Hom.finite_differentials_sections`,
  `AlgebraicGeometry.Scheme.Hom.isFiniteType_differentials`,
  `AlgebraicGeometry.Scheme.Hom.isFinitePresentation_differentials`,
  `AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_differentials`,
  `AlgebraicGeometry.Scheme.Hom.isLocallyFree_differentials`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentials`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentialsOfRelativeDimension`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentialsOfRelativeDimension_apply`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentials_apply`,
  `AlgebraicGeometry.Scheme.Hom.isInvertible_differentials`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.differentials`: quasi-coherence, finiteness,
  local freeness, rank, and invertibility theory.
* `AlgebraicGeometry.Scheme.Hom.nontrivial_sections_differentials_spec_polynomial`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_sections_differentials_spec_polynomial_int`, and
  `AlgebraicGeometry.Scheme.Hom.subsingleton_sections_differentials_id_spec_int`: non-vacuity and
  non-tautology witnesses.

## References

* Sukmoon Huh, Min-Gyo Jeong, *Logarithmic vector bundles on the blown-up surface*,
  arXiv:2302.08778 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

section OpenImmersionCompatibility

namespace Derivation

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {u : X' ⟶ X} {v : S' ⟶ S}

private lemma appLE_congr_hom {Y Z : Scheme.{u}} {g₁ g₂ : Y ⟶ Z} (hg : g₁ = g₂)
    {V : Z.Opens} {U : Y.Opens} (e₁ : U ≤ g₁ ⁻¹ᵁ V) (e₂ : U ≤ g₂ ⁻¹ᵁ V) :
    g₁.appLE V U e₁ = g₂.appLE V U e₂ := by
  subst hg
  rfl

private lemma map_eqToHom_appLE {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    {V₁ V₂ : Z.Opens} (hV : V₁ = V₂) {U : Y.Opens}
    (e₁ : U ≤ g ⁻¹ᵁ V₁) (e₂ : U ≤ g ⁻¹ᵁ V₂) :
    Z.presheaf.map (eqToHom hV).op ≫ g.appLE V₁ U e₁ = g.appLE V₂ U e₂ := by
  subst hV
  simp

/-- A derivation along `f' : X' ⟶ S'` pushes forward along any commutative square
`u ≫ f = f' ≫ v` to a derivation along `f` valued in `(Scheme.Modules.pushforward u).obj M`. -/
def pushforward (hsq : u ≫ f = f' ≫ v) {M : X'.Modules} (D : f'.Derivation M) :
    f.Derivation ((Scheme.Modules.pushforward u).obj M) where
  d {W} := D.d.comp (u.app W.unop).hom.toAddMonoidHom
  d_mul a b := by
    change D.d (u.app _ (a * b)) =
      u.app _ a • D.d (u.app _ b) + u.app _ b • D.d (u.app _ a)
    rw [map_mul, D.d_mul]
  d_map {W₁ W₂} i a := by
    change D.d (u.app W₂.unop (X.presheaf.map i a)) =
      M.presheaf.map ((Opens.map u.base).map i.unop).op (D.d (u.app W₁.unop a))
    rw [← ConcreteCategory.comp_apply, u.naturality i, ConcreteCategory.comp_apply, D.d_map]
  d_app {V} s := by
    change D.d (u.app (f ⁻¹ᵁ V.unop) (f.app V.unop s)) = 0
    have he₁ : u ⁻¹ᵁ f ⁻¹ᵁ V.unop ≤ (u ≫ f) ⁻¹ᵁ V.unop := by
      rw [Scheme.Hom.comp_preimage]
    have he₂ : u ⁻¹ᵁ f ⁻¹ᵁ V.unop ≤ (f' ≫ v) ⁻¹ᵁ V.unop := by
      rw [← hsq]
      exact he₁
    have he₃ : u ⁻¹ᵁ f ⁻¹ᵁ V.unop ≤ f' ⁻¹ᵁ v ⁻¹ᵁ V.unop := he₂
    have hcomp : (f' ≫ v).appLE V.unop (u ⁻¹ᵁ f ⁻¹ᵁ V.unop) he₂ =
        v.app V.unop ≫ f'.appLE (v ⁻¹ᵁ V.unop) (u ⁻¹ᵁ f ⁻¹ᵁ V.unop) he₃ :=
      Scheme.Hom.comp_appLE f' v V.unop (u ⁻¹ᵁ f ⁻¹ᵁ V.unop) he₂
    have h1 : u.app (f ⁻¹ᵁ V.unop) (f.app V.unop s) =
        (u ≫ f).appLE V.unop (u ⁻¹ᵁ f ⁻¹ᵁ V.unop) he₁ s := by
      rw [Scheme.Hom.comp_appLE, Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply]
    rw [h1, appLE_congr_hom hsq he₁ he₂, hcomp, CommRingCat.comp_apply]
    exact D.d_appLE he₃ (v.app V.unop s)

/-- The pushed-forward derivation `pushforward hsq D` evaluates on `a : Γ(X, W)` as
`D.d (u.app W a)`. -/
@[grind =]
lemma pushforward_d (hsq : u ≫ f = f' ≫ v) {M : X'.Modules} (D : f'.Derivation M)
    {W : X.Opens} (a : Γ(X, W)) :
    (pushforward hsq D).d a = D.d (u.app W a) := by
  rfl

/-- Given a commutative square `u ≫ f = f' ≫ v` with open immersions `u` and `v`, a relative
derivation along `f` restricts to a relative derivation along `f'` valued in `M.restrict u`. -/
def restrict [IsOpenImmersion u] [IsOpenImmersion v] (hsq : u ≫ f = f' ≫ v)
    {M : X.Modules} (D : f.Derivation M) : f'.Derivation (M.restrict u) where
  d {W'} := D.d.comp (u.appIso W'.unop).inv.hom.toAddMonoidHom
  d_mul a b := by
    change D.d ((u.appIso _).inv (a * b)) =
      (u.appIso _).inv a • D.d ((u.appIso _).inv b) +
      (u.appIso _).inv b • D.d ((u.appIso _).inv a)
    rw [map_mul, D.d_mul]
  d_map {W₁ W₂} i a := by
    change D.d ((u.appIso W₂.unop).inv (X'.presheaf.map i a)) =
      M.presheaf.map (u.opensFunctor.map i.unop).op (D.d ((u.appIso W₁.unop).inv a))
    rw [← ConcreteCategory.comp_apply, u.appIso_inv_naturality i,
      ConcreteCategory.comp_apply]
    exact D.d_map (u.opensFunctor.map i.unop) _
  d_app {V'} s := by
    change D.d ((u.appIso (f' ⁻¹ᵁ V'.unop)).inv (f'.app V'.unop s)) = 0
    have he : u ''ᵁ (f' ⁻¹ᵁ V'.unop) ≤ f ⁻¹ᵁ (v ''ᵁ V'.unop) := by
      rintro _ ⟨x, hx, rfl⟩
      change f (u x) ∈ v ''ᵁ V'.unop
      have hux : f (u x) = v (f' x) := by
        rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
      rw [hux]
      exact ⟨f' x, hx, rfl⟩
    have key : (u.appIso (f' ⁻¹ᵁ V'.unop)).inv (f'.app V'.unop s) =
        f.appLE (v ''ᵁ V'.unop) (u ''ᵁ (f' ⁻¹ᵁ V'.unop)) he
          ((v.appIso V'.unop).inv s) := by
      apply (u.appIso (f' ⁻¹ᵁ V'.unop)).commRingCatIsoToRingEquiv.injective
      change (u.appIso (f' ⁻¹ᵁ V'.unop)).hom _ = (u.appIso (f' ⁻¹ᵁ V'.unop)).hom _
      rw [Iso.inv_hom_id_apply, u.appIso_hom', ← CommRingCat.comp_apply,
        Scheme.Hom.appLE_comp_appLE]
      have he₂ : f' ⁻¹ᵁ V'.unop ≤ (f' ≫ v) ⁻¹ᵁ (v ''ᵁ V'.unop) := by
        rw [Scheme.Hom.comp_preimage, v.preimage_image_eq]
      have he₃ : f' ⁻¹ᵁ V'.unop ≤ f' ⁻¹ᵁ (v ⁻¹ᵁ v ''ᵁ V'.unop) := he₂
      have hcomp_appLE : (f' ≫ v).appLE (v ''ᵁ V'.unop) (f' ⁻¹ᵁ V'.unop) he₂ =
          v.app (v ''ᵁ V'.unop) ≫
            f'.appLE (v ⁻¹ᵁ v ''ᵁ V'.unop) (f' ⁻¹ᵁ V'.unop) he₃ :=
        Scheme.Hom.comp_appLE f' v (v ''ᵁ V'.unop) (f' ⁻¹ᵁ V'.unop) he₂
      rw [appLE_congr_hom hsq _ he₂, hcomp_appLE, ← CommRingCat.comp_apply,
        ← Category.assoc, v.appIso_inv_app,
        map_eqToHom_appLE f' (v.preimage_image_eq V'.unop) he₃ le_rfl,
        Scheme.Hom.appLE_eq_app]
    rw [key, D.d_appLE]

/-- The restricted derivation `restrict hsq D` evaluates on `a : Γ(X', W')` as
`D.d ((u.appIso W').inv a)`. -/
@[simp, grind =]
lemma restrict_d [IsOpenImmersion u] [IsOpenImmersion v] (hsq : u ≫ f = f' ≫ v)
    {M : X.Modules} (D : f.Derivation M) {W' : X'.Opens} (a : Γ(X', W')) :
    (restrict hsq D).d a = D.d ((u.appIso W').inv a) := by
  rfl

end Derivation

section SquareIso

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {u : X' ⟶ X} {v : S' ⟶ S} [IsOpenImmersion u]

private def restrictSquareHom (hsq : u ≫ f = f' ≫ v) :
    f.differentials.restrict u ⟶ f'.differentials :=
  ((Scheme.Modules.restrictAdjunction u).homEquiv _ _).symm
    ((f.differentialsHomEquiv _).symm (Derivation.pushforward hsq f'.universalDerivation))

private lemma restrictSquareHom_app_d (hsq : u ≫ f = f' ≫ v) (W' : X'.Opens)
    (a : Γ(X, u ''ᵁ W')) :
    (restrictSquareHom hsq).app W' (f.universalDerivation.d a) =
      f'.universalDerivation.d ((u.appIso W').hom a) := by
  let g : f.differentials ⟶ (Scheme.Modules.pushforward u).obj f'.differentials :=
    (f.differentialsHomEquiv _).symm (Derivation.pushforward hsq f'.universalDerivation)
  have hg (W : X.Opens) (b : Γ(X, W)) :
      g.app W (f.universalDerivation.d b) = f'.universalDerivation.d (u.app W b) :=
    f.differentialsHomEquiv_symm_app_d (Derivation.pushforward hsq f'.universalDerivation) b
  change f'.differentials.presheaf.map (eqToHom (u.preimage_image_eq W').symm).op
      (g.app (u ''ᵁ W') (f.universalDerivation.d a)) = _
  rw [hg]
  exact (f'.universalDerivation.d_map (eqToHom (u.preimage_image_eq W').symm)
    (u.app (u ''ᵁ W') a)).symm.trans
      (congrArg f'.universalDerivation.d
        (ConcreteCategory.congr_hom (u.appIso_hom W') a).symm)

variable [IsOpenImmersion v]

private def restrictSquareInv (hsq : u ≫ f = f' ≫ v) :
    f'.differentials ⟶ f.differentials.restrict u :=
  (f'.differentialsHomEquiv _).symm (Derivation.restrict hsq f.universalDerivation)

private lemma restrictSquareInv_app_d (hsq : u ≫ f = f' ≫ v) (W' : X'.Opens) (a : Γ(X', W')) :
    (restrictSquareInv hsq).app W' (f'.universalDerivation.d a) =
      f.universalDerivation.d ((u.appIso W').inv a) :=
  f'.differentialsHomEquiv_symm_app_d (Derivation.restrict hsq f.universalDerivation) a

/-- Compatibility of relative differentials with open immersions on source and target: for any
commutative square `u ≫ f = f' ≫ v` with `[IsOpenImmersion u]` and `[IsOpenImmersion v]`,
`f.differentials.restrict u` is canonically isomorphic to `f'.differentials`. -/
def differentialsRestrictIso (hsq : u ≫ f = f' ≫ v) :
    f.differentials.restrict u ≅ f'.differentials where
  hom := restrictSquareHom hsq
  inv := restrictSquareInv hsq
  hom_inv_id := by
    apply ((Scheme.Modules.restrictAdjunction u).homEquiv _ _).injective
    apply f.differentials_hom_ext
    intro W a
    change (restrictSquareInv hsq).app (u ⁻¹ᵁ W)
        ((restrictSquareHom hsq).app (u ⁻¹ᵁ W)
          (f.differentials.presheaf.map (homOfLE (u.image_preimage_le W)).op
            (f.universalDerivation.d a))) =
      f.differentials.presheaf.map (homOfLE (u.image_preimage_le W)).op
        (f.universalDerivation.d a)
    have hd := f.universalDerivation.d_map (homOfLE (u.image_preimage_le W)) a
    refine (congrArg (fun z ↦ (restrictSquareInv hsq).app (u ⁻¹ᵁ W)
      ((restrictSquareHom hsq).app (u ⁻¹ᵁ W) z)) hd.symm).trans ?_
    refine Eq.trans ?_ hd
    rw [restrictSquareHom_app_d, restrictSquareInv_app_d, Iso.hom_inv_id_apply]
  inv_hom_id := by
    apply f'.differentials_hom_ext
    intro W' a
    change (restrictSquareHom hsq).app W'
        ((restrictSquareInv hsq).app W' (f'.universalDerivation.d a)) =
      f'.universalDerivation.d a
    rw [restrictSquareInv_app_d, restrictSquareHom_app_d, Iso.inv_hom_id_apply]

/-- On a universal differential `f.universalDerivation.d a` over `u ''ᵁ W'`, the forward map of
`differentialsRestrictIso hsq` sends it to `f'.universalDerivation.d ((u.appIso W').hom a)`. -/
lemma differentialsRestrictIso_hom_app_d (hsq : u ≫ f = f' ≫ v) (W' : X'.Opens)
    (a : Γ(X, u ''ᵁ W')) :
    (differentialsRestrictIso hsq).hom.app W' (f.universalDerivation.d a) =
      f'.universalDerivation.d ((u.appIso W').hom a) :=
  restrictSquareHom_app_d hsq W' a

/-- On a universal differential `f'.universalDerivation.d a` over `W'`, the inverse map of
`differentialsRestrictIso hsq` sends it to `f.universalDerivation.d ((u.appIso W').inv a)`. -/
@[simp, grind =]
lemma differentialsRestrictIso_inv_app_d (hsq : u ≫ f = f' ≫ v) (W' : X'.Opens)
    (a : Γ(X', W')) :
    (differentialsRestrictIso hsq).inv.app W' (f'.universalDerivation.d a) =
      f.universalDerivation.d ((u.appIso W').inv a) :=
  restrictSquareInv_app_d hsq W' a

/-- Pullback form of open-immersion compatibility: for `u ≫ f = f' ≫ v` with open immersions
`u` and `v`, `(Scheme.Modules.pullback u).obj f.differentials ≅ f'.differentials`. -/
def differentialsPullbackOpenImmersionIso (hsq : u ≫ f = f' ≫ v) :
    (Scheme.Modules.pullback u).obj f.differentials ≅ f'.differentials :=
  ((Scheme.Modules.restrictFunctorIsoPullback u).app f.differentials).symm ≪≫
    differentialsRestrictIso hsq

/-- Restricting `f.differentials` to an open subscheme `U ≤ f ⁻¹ᵁ V` identifies it with the
differentials of `f.resLE V U e : U.toScheme ⟶ V.toScheme`. -/
def differentialsRestrictResLEIso (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (e : U ≤ f ⁻¹ᵁ V) :
    f.differentials.restrict U.ι ≅ (f.resLE V U e).differentials :=
  differentialsRestrictIso (f.resLE_comp_ι e).symm

/-- Local bridge to `TauCeti`'s affine-base `Scheme.relativeDifferentials`: over an affine open
`V` of `S` and any open `U ≤ f ⁻¹ᵁ V` of `X`, `f.differentials.restrict U.ι` is canonically
isomorphic to `U.toScheme.relativeDifferentials Γ(S, V)` with respect to the structure morphism
`f.resLE V U e ≫ hV.isoSpec.hom`. -/
private def differentialsRestrictIsoRelativeDifferentials (f : X ⟶ S) {V : S.Opens}
    (hV : IsAffineOpen V) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V) :
    let _ : U.toScheme.Over (Spec Γ(S, V)) := ⟨f.resLE V U e ≫ hV.isoSpec.hom⟩
    f.differentials.restrict U.ι ≅ U.toScheme.relativeDifferentials Γ(S, V) :=
  let _ : U.toScheme.Over (Spec Γ(S, V)) := ⟨f.resLE V U e ≫ hV.isoSpec.hom⟩
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hsq : U.ι ≫ f = (U.toScheme ↘ Spec Γ(S, V)) ≫ hV.fromSpec := by
    change U.ι ≫ f = (f.resLE V U e ≫ hV.isoSpec.hom) ≫ (hV.isoSpec.inv ≫ V.ι)
    rw [← Category.assoc, Category.assoc _ hV.isoSpec.hom, Iso.hom_inv_id,
      Category.comp_id, Scheme.Hom.resLE_comp_ι]
  differentialsRestrictIso hsq ≪≫ differentialsIsoRelativeDifferentials Γ(S, V) U.toScheme

end SquareIso

end OpenImmersionCompatibility

section AffineCharts

/-- For any morphism `φ : A ⟶ B` in `CommRingCat`, the sheaf of relative differentials of
`Spec.map φ : Spec B ⟶ Spec A` is canonically isomorphic to
`tilde (CommRingCat.KaehlerDifferential φ)`. -/
def differentialsSpecIso {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (Spec.map φ).differentials ≅ tilde (CommRingCat.KaehlerDifferential φ) :=
  let _ : Algebra A B := φ.hom.toAlgebra
  let _ : (Spec B).Over (Spec (.of A)) := ⟨Spec.map φ⟩
  differentialsIsoRelativeDifferentials A (Spec B) ≪≫
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B

/-- Over an open `U` of `Spec B`, the forward map of `differentialsSpecIso φ` carries the
universal differential of a global section `b : B` to the image of
`CommRingCat.KaehlerDifferential.d b` in `tilde (CommRingCat.KaehlerDifferential φ)`. -/
@[simp, grind =]
lemma differentialsSpecIso_hom_app_d {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (b : B) :
    (differentialsSpecIso φ).hom.app U
      ((Spec.map φ).universalDerivation.d
        (((Spec B).presheaf.map (homOfLE le_top).op).hom
          ((Scheme.ΓSpecIso B).inv.hom b))) =
      tilde.toOpen (CommRingCat.KaehlerDifferential φ) U
        (CommRingCat.KaehlerDifferential.d b) := by
  let _ : Algebra A B := φ.hom.toAlgebra
  let _ : (Spec B).Over (Spec (.of A)) := ⟨Spec.map φ⟩
  have h1 := differentialsIsoRelativeDifferentials_hom_app_d A (Spec B) U
    (((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom b))
  have h2 := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d A B U b
  exact (congrArg ((TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso A B).hom.app U)
    h1).trans h2

/-- Over an open `U` of `Spec B`, the inverse map of `differentialsSpecIso φ` carries the image
of `CommRingCat.KaehlerDifferential.d b` in `tilde (CommRingCat.KaehlerDifferential φ)` to
`(Spec.map φ).universalDerivation.d (algebraMap B Γ(Spec B, U) b)`. -/
@[simp, grind =]
lemma differentialsSpecIso_inv_app_toOpen {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (U : (Spec B).Opens) (b : B) :
    (differentialsSpecIso φ).inv.app U
      (tilde.toOpen (CommRingCat.KaehlerDifferential φ) U
        (CommRingCat.KaehlerDifferential.d b)) =
      (Spec.map φ).universalDerivation.d (algebraMap B Γ(Spec B, U) b) := by
  have halg : algebraMap B Γ(Spec B, U) b =
      ((Spec B).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso B).inv.hom b) :=
    rfl
  rw [halg, ← differentialsSpecIso_hom_app_d φ U b]
  exact congrArg (fun g : (Spec.map φ).differentials ⟶ (Spec.map φ).differentials ↦ g.app U _)
    (differentialsSpecIso φ).hom_inv_id

/-- Algebra specialization of `differentialsSpecIso`: for a `CommRing` `R` and a commutative
`R`-algebra `A`, `(Spec.algebraMap R A).differentials` is canonically isomorphic to
`tilde (ModuleCat.of A Ω[A⁄R])`. -/
def differentialsSpecAlgebraMapIso (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    (Spec.algebraMap R A).differentials ≅ tilde (ModuleCat.of A Ω[A⁄R]) :=
  differentialsIsoRelativeDifferentials R (Spec (.of A)) ≪≫
    TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (.of A)

/-- Over an open `U` of `Spec (.of A)`, the forward map of `differentialsSpecAlgebraMapIso R A`
sends the universal differential of the restriction of `a : A` to the image of
`KaehlerDifferential.D R A a` in `tilde (ModuleCat.of A Ω[A⁄R])`. -/
@[simp, grind =]
lemma differentialsSpecAlgebraMapIso_hom_app_d (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (U : (Spec (.of A)).Opens) (a : A) :
    (differentialsSpecAlgebraMapIso R A).hom.app U
      ((Spec.algebraMap R A).universalDerivation.d
        (((Spec (.of A)).presheaf.map U.leTop.op).hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom a))) =
      tilde.toOpen (ModuleCat.of A Ω[A⁄R]) U (KaehlerDifferential.D R A a) := by
  have h1 := differentialsIsoRelativeDifferentials_hom_app_d R (Spec (.of A)) U
    (((Spec (.of A)).presheaf.map U.leTop.op).hom ((Scheme.ΓSpecIso (.of A)).inv.hom a))
  have h2 := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d R (.of A) U a
  exact (congrArg ((TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R (.of A)).hom.app U)
    h1).trans h2

/-- Over an open `U` of `Spec (.of A)`, the inverse map of `differentialsSpecAlgebraMapIso R A`
sends the image of `KaehlerDifferential.D R A a` in `tilde (ModuleCat.of A Ω[A⁄R])` to the
universal differential of the restriction of `a : A`. -/
@[simp, grind =]
lemma differentialsSpecAlgebraMapIso_inv_app_toOpen (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] (U : (Spec (.of A)).Opens) (a : A) :
    (differentialsSpecAlgebraMapIso R A).inv.app U
      (tilde.toOpen (ModuleCat.of A Ω[A⁄R]) U (KaehlerDifferential.D R A a)) =
      (Spec.algebraMap R A).universalDerivation.d
        (((Spec (.of A)).presheaf.map U.leTop.op).hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom a)) := by
  rw [← differentialsSpecAlgebraMapIso_hom_app_d R A U a]
  exact congrArg (fun g : (Spec.algebraMap R A).differentials ⟶
      (Spec.algebraMap R A).differentials ↦ g.app U _)
    (differentialsSpecAlgebraMapIso R A).hom_inv_id

/-- Over an affine open `U` of `X` mapping into an affine open `V` of `S`, `Γ(f.differentials, U)`
is canonically `Γ(X, U)`-linearly isomorphic to the Kähler differential module
`CommRingCat.KaehlerDifferential (f.appLE V U e)`. -/
def differentialsAppLEEquiv {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V) :
    CommRingCat.KaehlerDifferential (f.appLE V U e) ≃ₗ[Γ(X, U)] Γ(f.differentials, U) :=
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hsq : hU.fromSpec ≫ f = Spec.map (f.appLE V U e) ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e).symm
  (tilde.isoTop (CommRingCat.KaehlerDifferential (f.appLE V U e)) ≪≫
    moduleSpecΓFunctor.mapIso
      ((differentialsSpecIso (f.appLE V U e)).symm ≪≫
        (differentialsRestrictIso hsq).symm)).toLinearEquiv.trans
    (f.differentials.fromSpecSectionsEquiv hU).symm

/-- The affine chart equivalence `differentialsAppLEEquiv f hV hU e` sends
`CommRingCat.KaehlerDifferential.d a` to `f.universalDerivation.d a`. -/
@[simp, grind =]
lemma differentialsAppLEEquiv_d {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (a : Γ(X, U)) :
    differentialsAppLEEquiv f hV hU e
      (CommRingCat.KaehlerDifferential.d (f := f.appLE V U e) a) =
      f.universalDerivation.d (U := U) a := by
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hsq : hU.fromSpec ≫ f = Spec.map (f.appLE V U e) ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e).symm
  dsimp only [differentialsAppLEEquiv]
  refine (LinearEquiv.trans_apply ..).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  refine Eq.trans ?_ (Scheme.Modules.fromSpecSectionsEquiv_apply _ _ _).symm
  have htop : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have ha : (hU.fromSpec.appIso ⊤).inv (algebraMap Γ(X, U) Γ(Spec Γ(X, U), ⊤) a) =
      X.presheaf.map (homOfLE htop.le).op a := by
    have h1 := ConcreteCategory.congr_hom (hU.presheaf_map_fromSpec_appIso_hom ⊤) a
    simp only [ConcreteCategory.comp_apply] at h1
    exact (congrArg (hU.fromSpec.appIso ⊤).inv h1.symm).trans (Iso.hom_inv_id_apply _ _)
  refine (congrArg ((differentialsRestrictIso hsq).inv.app ⊤)
    (differentialsSpecIso_inv_app_toOpen (f.appLE V U e) ⊤ a)).trans ?_
  refine (differentialsRestrictIso_inv_app_d hsq ⊤ _).trans ?_
  rw [ha]
  exact f.universalDerivation.d_map (homOfLE htop.le) a

/-- The inverse of `differentialsAppLEEquiv f hV hU e` sends `f.universalDerivation.d a` to
`CommRingCat.KaehlerDifferential.d a`. -/
@[simp, grind =]
lemma differentialsAppLEEquiv_symm_d {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens}
    (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U) (e : U ≤ f ⁻¹ᵁ V)
    (a : Γ(X, U)) :
    (differentialsAppLEEquiv f hV hU e).symm (f.universalDerivation.d (U := U) a) =
      CommRingCat.KaehlerDifferential.d (f := f.appLE V U e) a :=
  (differentialsAppLEEquiv f hV hU e).symm_apply_eq.mpr
    (differentialsAppLEEquiv_d f hV hU e a).symm

end AffineCharts

section Stalk

open scoped AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

private abbrev lanMap :=
  (((Opens.map f.base).op.lanAdjunction CommRingCat.{u}).homEquiv S.presheaf X.presheaf).symm
    (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)

private def stalkGermAddHom (U : X.Opens) (hx : x ∈ U) :
    Γ(X, U) →+ CommRingCat.KaehlerDifferential (f.stalkMap x) where
  toFun a := CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a)
  map_zero' := by
    rw [map_zero, ← (f.stalkMap x).hom.map_zero]
    exact (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d_map 0
  map_add' a₁ a₂ := by
    rw [map_add]
    exact (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d_add _ _

private lemma stalkGermAddHom_mul (U : X.Opens) (hx : x ∈ U) (a₁ a₂ : Γ(X, U)) :
    let _ : Module Γ(X, U) (CommRingCat.KaehlerDifferential (f.stalkMap x)) :=
      Module.compHom _ (X.presheaf.germ U x hx).hom
    stalkGermAddHom f x U hx (a₁ * a₂) =
      a₁ • stalkGermAddHom f x U hx a₂ + a₂ • stalkGermAddHom f x U hx a₁ := by
  let _ : Module Γ(X, U) (CommRingCat.KaehlerDifferential (f.stalkMap x)) :=
    Module.compHom _ (X.presheaf.germ U x hx).hom
  change (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d
      (X.presheaf.germ U x hx (a₁ * a₂)) = _
  rw [map_mul, (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d_mul]
  exact congrArg₂ (· + ·)
    (MulAction.compHom_smul_def (X.presheaf.germ U x hx).hom.toMonoidHom a₁ _).symm
    (MulAction.compHom_smul_def (X.presheaf.germ U x hx).hom.toMonoidHom a₂ _).symm

private def stalkSectionMap (U : X.Opens) (hx : x ∈ U) :
    let _ : Module Γ(X, U) (CommRingCat.KaehlerDifferential (f.stalkMap x)) :=
      Module.compHom _ (X.presheaf.germ U x hx).hom
    f.presheafDifferentials.obj (op U) →ₗ[Γ(X, U)]
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  let T := CommRingCat.KaehlerDifferential (f.stalkMap x)
  let _ : Module Γ(X, U) T := Module.compHom _ (X.presheaf.germ U x hx).hom
  (ModuleCat.Derivation.mk (f := (lanMap f).app (op U))
    (M := ModuleCat.of Γ(X, U) T)
    (stalkGermAddHom f x U hx)
    (fun a₁ a₂ ↦ map_add (stalkGermAddHom f x U hx) a₁ a₂)
    (stalkGermAddHom_mul f x U hx)
    (fun b ↦ by
      let φ' : ((Opens.map f.base).op.leftKanExtension S.presheaf) ⟶ X.presheaf := lanMap f
      let iso := (Opens.map f.base).op.leftKanExtensionObjIsoColimit S.presheaf (op U)
      change stalkGermAddHom f x U hx (φ'.app (op U) b) = 0
      have hb : b = iso.inv (iso.hom b) := (Iso.hom_inv_id_apply iso b).symm
      rw [hb, ← CommRingCat.comp_apply]
      refine PresheafOfModulesOfCommRing.eq_zero_of_colimit
        (CostructuredArrow.proj (Opens.map f.base).op (op U) ⋙ S.presheaf)
        (iso.inv ≫ φ'.app (op U)) (stalkGermAddHom f x U hx)
        (stalkGermAddHom_mul f x U hx) (fun j s ↦ ?_) (iso.hom b)
      rw [← Category.assoc, (Opens.map f.base).op.ι_leftKanExtensionObjIsoColimit_inv,
        Category.assoc, φ'.naturality j.hom, ← Category.assoc]
      have hunit : ((Opens.map f.base).op.leftKanExtensionUnit S.presheaf).app j.left ≫
          φ'.app ((Opens.map f.base).op.obj j.left) = f.c.app j.left := by
        have h := (((Opens.map f.base).op.lanAdjunction CommRingCat.{u}).homEquiv
          S.presheaf X.presheaf).apply_symm_apply f.c
        rw [Adjunction.homEquiv_unit, Functor.lanAdjunction_unit] at h
        exact NatTrans.congr_app h j.left
      rw [hunit, CommRingCat.comp_apply]
      have hle : U ≤ f ⁻¹ᵁ j.left.unop := j.hom.unop.le
      have hj : j.hom = (homOfLE hle).op := Subsingleton.elim _ _
      change (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d
        (X.presheaf.germ U x hx (X.presheaf.map j.hom (f.app j.left.unop s))) = 0
      rw [hj, X.presheaf.germ_res_apply (homOfLE hle) x hx,
        ← CommRingCat.comp_apply, ← f.germ_stalkMap j.left.unop x (hle hx),
        CommRingCat.comp_apply]
      exact (CommRingCat.KaehlerDifferential.D (f.stalkMap x)).d_map _)).desc.hom

private lemma stalkSectionMap_d (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    stalkSectionMap f x U hx
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation
        (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).d a) =
      CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a) := by
  rw [PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation_d]
  exact ModuleCat.Derivation.desc_d _ a

private lemma stalkSectionMap_res {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U)
    (m : f.presheafDifferentials.obj (op V)) :
    stalkSectionMap f x U hx (f.presheafDifferentials.map i.op m) =
      stalkSectionMap f x V (i.le hx) m := by
  let T := CommRingCat.KaehlerDifferential (f.stalkMap x)
  let _ : Module Γ(X, U) T := Module.compHom _ (X.presheaf.germ U x hx).hom
  let _ : Module Γ(X, V) T := Module.compHom _ (X.presheaf.germ V x (i.le hx)).hom
  let g : f.presheafDifferentials.obj (op V) →ₗ[Γ(X, V)] T :=
    { toFun := fun m ↦ stalkSectionMap f x U hx (f.presheafDifferentials.map i.op m)
      map_add' := fun m₁ m₂ ↦
        (congrArg (stalkSectionMap f x U hx)
          ((f.presheafDifferentials.map i.op).hom.map_add m₁ m₂)).trans
          ((stalkSectionMap f x U hx).map_add _ _)
      map_smul' := fun r m ↦
        (congrArg (stalkSectionMap f x U hx) (f.presheafDifferentials.map_smul i.op r m)).trans
          (((stalkSectionMap f x U hx).map_smul (X.presheaf.map i.op r) _).trans
            (congrArg (fun t : X.presheaf.stalk x ↦
                t • stalkSectionMap f x U hx (f.presheafDifferentials.map i.op m))
              (X.presheaf.germ_res_apply i x hx r))) }
  have hg : ModuleCat.ofHom g = ModuleCat.ofHom (stalkSectionMap f x V (i.le hx)) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    dsimp [g]
    rw [← PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation_d
      (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf) a]
    exact (congrArg (stalkSectionMap f x U hx)
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation
        (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).d_map i.op a).symm).trans
        ((stalkSectionMap_d f x U hx _).trans
          ((congrArg CommRingCat.KaehlerDifferential.d
            (X.presheaf.germ_res_apply i x hx a)).trans
              (stalkSectionMap_d f x V (i.le hx) a).symm))
  exact congrArg (fun k ↦ k m) hg

private abbrev presheafAdd : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat :=
  f.presheafDifferentials.presheaf

private def presheafStalkHom :
    (presheafAdd f).stalk x →ₗ[X.presheaf.stalk x]
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  f.presheafDifferentials.stalkLiftCommRing (S := X.presheaf) x
    (fun U hx ↦ (stalkSectionMap f x U hx).toAddMonoidHom)
    (fun i hx m ↦ stalkSectionMap_res f x i hx m)
    (fun U hx r m ↦ by
      let _ : Module Γ(X, U) (CommRingCat.KaehlerDifferential (f.stalkMap x)) :=
        Module.compHom _ (X.presheaf.germ U x hx).hom
      exact (stalkSectionMap f x U hx).map_smul r m)

private lemma presheafStalkHom_germ (U : X.Opens) (hx : x ∈ U)
    (m : f.presheafDifferentials.obj (op U)) :
    presheafStalkHom f x ((presheafAdd f).germ U x hx m) =
      stalkSectionMap f x U hx m :=
  PresheafOfModules.stalkLiftCommRing_germ _ _ _ _ _ U hx m

private abbrev unitStalkEquiv :
    (presheafAdd f).stalk x ≃ₗ[X.presheaf.stalk x] f.differentials.presheaf.stalk x :=
  f.presheafDifferentials.sheafificationStalkEquiv X.sheaf x

private def stalkHom :
    f.differentials.presheaf.stalk x →ₗ[X.presheaf.stalk x]
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  (presheafStalkHom f x).comp (unitStalkEquiv f x).symm.toLinearMap

private lemma stalkHom_germ_d (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    stalkHom f x (f.differentials.presheaf.germ U x hx (f.universalDerivation.d a)) =
      CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a) := by
  have h := f.presheafDifferentials.sheafificationStalkEquiv_germ X.sheaf x U hx
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation
      (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf)).d a)
  erw [← h]
  change presheafStalkHom f x ((unitStalkEquiv f x).symm
    (unitStalkEquiv f x ((presheafAdd f).germ U x hx _))) = _
  exact (congrArg (presheafStalkHom f x)
    ((unitStalkEquiv f x).symm_apply_apply _)).trans
      ((presheafStalkHom_germ f x U hx _).trans (stalkSectionMap_d f x U hx a))

private abbrev addStructurePresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat :=
  X.presheaf ⋙ forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}

private def stalkDerSection (U : X.Opens) (hx : x ∈ U) :
    Γ(X, U) →+ f.differentials.presheaf.stalk x :=
  (TopCat.Presheaf.germ f.differentials.presheaf U x hx).hom.comp f.universalDerivation.d

private lemma stalkDerSection_res {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (a : Γ(X, V)) :
    stalkDerSection f x U hx (X.presheaf.map i.op a) =
      stalkDerSection f x V (i.le hx) a :=
  (congrArg (fun t ↦ f.differentials.presheaf.germ U x hx t)
    (f.universalDerivation.d_map i a)).trans
      (f.differentials.presheaf.germ_res_apply i x hx _)

private def stalkDerAdd : X.presheaf.stalk x →+ f.differentials.presheaf.stalk x :=
  (TopCat.Presheaf.stalkLiftAddHom (addStructurePresheaf (X := X)) x
    (stalkDerSection f x) (stalkDerSection_res f x)).comp
      (preservesColimitIso
        (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u})
        ((OpenNhds.inclusion x).op ⋙ X.presheaf)).hom.hom

private lemma stalkDerAdd_germ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    stalkDerAdd f x (X.presheaf.germ U x hx a) =
      f.differentials.presheaf.germ U x hx (f.universalDerivation.d a) := by
  have h := ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom
      (forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op ⟨U, hx⟩)) a
  exact (congrArg _ h).trans
    (TopCat.Presheaf.stalkLiftAddHom_germ (addStructurePresheaf (X := X)) x
      (stalkDerSection f x) (stalkDerSection_res f x) U hx a)

private lemma stalkDerAdd_mul (a b : X.presheaf.stalk x) :
    stalkDerAdd f x (a * b) =
      a • stalkDerAdd f x b + b • stalkDerAdd f x a := by
  obtain ⟨U, hxU, a₀, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hVU, hxV, b₀, rfl⟩ := X.presheaf.exists_le_germ_eq b hxU
  erw [← X.presheaf.germ_res_apply (homOfLE hVU) x hxV a₀, ← map_mul,
    stalkDerAdd_germ, stalkDerAdd_germ, stalkDerAdd_germ]
  exact (congrArg (fun t ↦ f.differentials.presheaf.germ V x hxV t)
    (f.universalDerivation.d_mul (X.presheaf.map (homOfLE hVU).op a₀) b₀)).trans
      (((f.differentials.presheaf.germ V x hxV).hom.map_add _ _).trans
        (congrArg₂ (· + ·)
          (f.differentials.germ_smul x V hxV _ _)
          (f.differentials.germ_smul x V hxV _ _)))

private lemma stalkDerAdd_stalkMap (s : S.presheaf.stalk (f x)) :
    stalkDerAdd f x (f.stalkMap x s) = 0 := by
  obtain ⟨V, hfxV, s₀, rfl⟩ := S.presheaf.exists_germ_eq s
  have hxV : x ∈ f ⁻¹ᵁ V := hfxV
  have hgerm : f.stalkMap x (S.presheaf.germ V (f x) hfxV s₀) =
      X.presheaf.germ (f ⁻¹ᵁ V) x hxV (f.app V s₀) :=
    ConcreteCategory.congr_hom (f.germ_stalkMap V x hfxV) s₀
  rw [hgerm, stalkDerAdd_germ f x (f ⁻¹ᵁ V) hxV (f.app V s₀),
    f.universalDerivation.d_app s₀, map_zero]

private def stalkInv :
    CommRingCat.KaehlerDifferential (f.stalkMap x) →ₗ[X.presheaf.stalk x]
      f.differentials.presheaf.stalk x :=
  (ModuleCat.Derivation.mk (f := f.stalkMap x)
    (M := ModuleCat.of (X.presheaf.stalk x) (f.differentials.presheaf.stalk x))
    (stalkDerAdd f x)
    (fun a b ↦ map_add (stalkDerAdd f x) a b)
    (stalkDerAdd_mul f x)
    (stalkDerAdd_stalkMap f x)).desc.hom

private lemma stalkInv_d (a : X.presheaf.stalk x) :
    stalkInv f x (CommRingCat.KaehlerDifferential.d a) = stalkDerAdd f x a :=
  ModuleCat.Derivation.desc_d _ a

private lemma stalkHom_stalkInv :
    (stalkHom f x).comp (stalkInv f x) = LinearMap.id := by
  have hcat : ModuleCat.ofHom ((stalkHom f x).comp (stalkInv f x)) =
      ModuleCat.ofHom (LinearMap.id :
        CommRingCat.KaehlerDifferential (f.stalkMap x) →ₗ[X.presheaf.stalk x]
          CommRingCat.KaehlerDifferential (f.stalkMap x)) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    obtain ⟨U, hx, a₀, rfl⟩ := X.presheaf.exists_germ_eq a
    exact (congrArg (stalkHom f x) (stalkInv_d f x _)).trans
      ((congrArg (stalkHom f x) (stalkDerAdd_germ f x U hx a₀)).trans
        (stalkHom_germ_d f x U hx a₀))
  ext ω
  exact congrArg (fun g ↦ g ω) hcat

private lemma stalkInv_stalkHom :
    (stalkInv f x).comp (stalkHom f x) = LinearMap.id := by
  ext m
  obtain ⟨m₀, rfl⟩ := (unitStalkEquiv f x).surjective m
  obtain ⟨U, hx, m₁, rfl⟩ := (presheafAdd f).exists_germ_eq m₀
  let _ : Module Γ(X, U) (f.differentials.presheaf.stalk x) :=
    Module.compHom _ (X.presheaf.germ U x hx).hom
  let _ : Module Γ(X, U) (CommRingCat.KaehlerDifferential (f.stalkMap x)) :=
    Module.compHom _ (X.presheaf.germ U x hx).hom
  let g₁ : f.presheafDifferentials.obj (op U) →ₗ[Γ(X, U)] f.differentials.presheaf.stalk x :=
    { toFun := fun w ↦ stalkInv f x (stalkSectionMap f x U hx w)
      map_add' := fun w₁ w₂ ↦ by simp
      map_smul' := fun r w ↦
        (congrArg (stalkInv f x) ((stalkSectionMap f x U hx).map_smul r w)).trans
          ((stalkInv f x).map_smul (X.presheaf.germ U x hx r) _) }
  let g₂ : f.presheafDifferentials.obj (op U) →ₗ[Γ(X, U)] f.differentials.presheaf.stalk x :=
    { toFun := fun w ↦ unitStalkEquiv f x ((presheafAdd f).germ U x hx w)
      map_add' := fun w₁ w₂ ↦
        (congrArg (unitStalkEquiv f x) (((presheafAdd f).germ U x hx).hom.map_add w₁ w₂)).trans
          ((unitStalkEquiv f x).map_add _ _)
      map_smul' := fun r w ↦
        (congrArg (unitStalkEquiv f x)
          (PresheafOfModules.germ_smul (R := X.presheaf) f.presheafDifferentials x U hx r w)).trans
            ((unitStalkEquiv f x).map_smul (X.presheaf.germ U x hx r) _) }
  have hg : ModuleCat.ofHom g₁ = ModuleCat.ofHom g₂ := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    dsimp [g₁, g₂]
    rw [← PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation_d
      (f.c : S.presheaf ⟶ (Opens.map f.base).op ⋙ X.presheaf) a]
    exact (congrArg (stalkInv f x) (stalkSectionMap_d f x U hx a)).trans
      ((stalkInv_d f x _).trans ((stalkDerAdd_germ f x U hx a).trans
        (f.presheafDifferentials.sheafificationStalkEquiv_germ X.sheaf x U hx _).symm))
  change stalkInv f x (presheafStalkHom f x
      ((unitStalkEquiv f x).symm (unitStalkEquiv f x ((presheafAdd f).germ U x hx m₁)))) =
    unitStalkEquiv f x ((presheafAdd f).germ U x hx m₁)
  exact (congrArg (stalkInv f x)
    (congrArg (presheafStalkHom f x) ((unitStalkEquiv f x).symm_apply_apply _))).trans
      ((congrArg (stalkInv f x) (presheafStalkHom_germ f x U hx m₁)).trans
        (congrArg (fun k ↦ k m₁) hg))

/-- For any morphism of schemes `f : X ⟶ S` and `x : X`, the stalk
`f.differentials.presheaf.stalk x` is canonically `X.presheaf.stalk x`-linearly isomorphic to the
Kähler differential module `CommRingCat.KaehlerDifferential (f.stalkMap x)`. -/
def differentialsStalkEquiv :
    f.differentials.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      CommRingCat.KaehlerDifferential (f.stalkMap x) :=
  LinearEquiv.ofLinearMap (stalkHom f x) (stalkInv f x)
    (stalkHom_stalkInv f x) (stalkInv_stalkHom f x)

/-- The stalk equivalence `f.differentialsStalkEquiv x` sends the germ of
`f.universalDerivation.d a` at `x` to `CommRingCat.KaehlerDifferential.d` of the germ of `a`. -/
@[simp, grind =]
lemma differentialsStalkEquiv_germ_d (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    f.differentialsStalkEquiv x
      (f.differentials.presheaf.germ U x hx (f.universalDerivation.d a)) =
      CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a) :=
  stalkHom_germ_d f x U hx a

/-- The inverse of `f.differentialsStalkEquiv x` sends `CommRingCat.KaehlerDifferential.d` of
the germ of `a` at `x` to the germ of `f.universalDerivation.d a`. -/
@[simp, grind =]
lemma differentialsStalkEquiv_symm_d_germ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    (f.differentialsStalkEquiv x).symm
      (CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a)) =
      f.differentials.presheaf.germ U x hx (f.universalDerivation.d a) :=
  (stalkInv_d f x _).trans (stalkDerAdd_germ f x U hx a)

end Stalk

section Properties

private lemma iSup_preimage_affineOpens_eq_top {X S : Scheme.{u}} (f : X ⟶ S) :
    (⨆ V : S.affineOpens, f ⁻¹ᵁ V.val) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hfx : f x ∈ (⨆ V : S.affineOpens, V.val) := by
    rw [iSup_affineOpens_eq_top]
    trivial
  obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hfx
  exact Opens.mem_iSup.mpr ⟨V, hV⟩

/-- For any morphism of schemes `f : X ⟶ S`, the sheaf of relative differentials `Ω_{X/S}` is
quasi-coherent. -/
instance isQuasicoherent_differentials {X S : Scheme.{u}} (f : X ⟶ S) :
    f.differentials.IsQuasicoherent := by
  rw [f.differentials.isQuasicoherent_iff_of_iSup_eq_top
    (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.val) (iSup_preimage_affineOpens_eq_top f)]
  intro V
  let U : X.Opens := f ⁻¹ᵁ V.val
  let _ : U.toScheme.Over (Spec Γ(S, V.val)) := ⟨f.resLE V.val U le_rfl ≫ V.property.isoSpec.hom⟩
  exact (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    (differentialsRestrictIsoRelativeDifferentials f V.property U le_rfl).symm
    (inferInstanceAs (U.toScheme.relativeDifferentials Γ(S, V.val)).IsQuasicoherent)

/-- If `f : X ⟶ S` is locally of finite type, then over any affine open `U` of `X` mapping into
an affine open `V` of `S`, `Γ(f.differentials, U)` is a finitely generated `Γ(X, U)`-module. -/
theorem finite_differentials_sections {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (e : U ≤ f ⁻¹ᵁ V) :
    Module.Finite Γ(X, U) Γ(f.differentials, U) := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have _ : Algebra.FiniteType Γ(S, V) Γ(X, U) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE hV hU e)
  have _ : Module.Finite Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U e)) :=
    inferInstanceAs (Module.Finite Γ(X, U) Ω[Γ(X, U)⁄Γ(S, V)])
  exact Module.Finite.equiv (differentialsAppLEEquiv f hV hU e)

/-- If `f : X ⟶ S` is locally of finite type, then `Ω_{X/S}` is of finite type. -/
instance isFiniteType_differentials {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] :
    f.differentials.IsFiniteType := by
  let ι := { p : S.affineOpens × X.affineOpens // p.2.val ≤ f ⁻¹ᵁ p.1.val }
  have hcov : (⨆ i : ι, i.val.2.val) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hfx : f x ∈ (⨆ V : S.affineOpens, V.val) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hfx
    obtain ⟨U, hU, hxU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V.val) hV
    exact Opens.mem_iSup.mpr ⟨⟨(V, ⟨U, hU⟩), hUV⟩, hxU⟩
  refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict f.differentials
    (fun i : ι ↦ i.val.2.val) hcov fun i ↦ ?_
  let V := i.val.1
  let U := i.val.2
  have _ : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
  have hsq : U.property.fromSpec ≫ f =
      Spec.map (f.appLE V.val U.val i.property) ≫ V.property.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f V.property U.property i.property).symm
  let _ : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val i.property).hom.toAlgebra
  have _ : Algebra.FiniteType Γ(S, V.val) Γ(X, U.val) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE V.property U.property i.property)
  have _ : Module.Finite Γ(X, U.val) (CommRingCat.KaehlerDifferential
      (f.appLE V.val U.val i.property)) :=
    inferInstanceAs (Module.Finite Γ(X, U.val) Ω[Γ(X, U.val)⁄Γ(S, V.val)])
  have _ : (tilde (CommRingCat.KaehlerDifferential
      (f.appLE V.val U.val i.property))).IsFiniteType :=
    inferInstance
  have _ : (f.differentials.restrict U.property.fromSpec).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := (Spec Γ(X, U.val)).ringCatSheaf)
      ((differentialsRestrictIso hsq ≪≫ differentialsSpecIso (f.appLE V.val U.val i.property)).symm)
  exact SheafOfModules.IsFiniteType.of_iso (R := U.val.toScheme.ringCatSheaf)
    (M := (f.differentials.restrict U.property.fromSpec).restrict U.property.isoSpec.hom)
    (((Scheme.Modules.restrictFunctorComp U.property.isoSpec.hom U.property.fromSpec).app
        f.differentials).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr U.property.isoSpec_hom_fromSpec).app f.differentials)

/-- If `f : X ⟶ S` is locally of finite presentation, then `Ω_{X/S}` is a finitely presented
`𝒪_X`-module. -/
instance isFinitePresentation_differentials {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] :
    f.differentials.IsFinitePresentation := by
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict f.differentials
    (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.val) (iSup_preimage_affineOpens_eq_top f) fun V ↦ ?_
  let U : X.Opens := f ⁻¹ᵁ V.val
  let g : U.toScheme ⟶ Spec Γ(S, V.val) := f.resLE V.val U le_rfl ≫ V.property.isoSpec.hom
  let _ : U.toScheme.Over (Spec Γ(S, V.val)) := ⟨g⟩
  have _ : LocallyOfFinitePresentation (U.toScheme ↘ Spec Γ(S, V.val)) :=
    inferInstanceAs (LocallyOfFinitePresentation g)
  exact (SheafOfModules.isFinitePresentation U.toScheme.ringCatSheaf).prop_of_iso
    (differentialsRestrictIsoRelativeDifferentials f V.property U le_rfl).symm
    (inferInstanceAs (U.toScheme.relativeDifferentials Γ(S, V.val)).IsFinitePresentation)

/-- If `f : X ⟶ S` is smooth, then `Ω_{X/S}` is finite locally free. -/
theorem isFiniteLocallyFree_differentials {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    Scheme.Modules.isFiniteLocallyFree X f.differentials := by
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover
    (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.val) (iSup_preimage_affineOpens_eq_top f)
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰
    f.differentials).mpr fun V ↦ ?_
  let U : X.Opens := f ⁻¹ᵁ V.val
  let g : U.toScheme ⟶ Spec Γ(S, V.val) := f.resLE V.val U le_rfl ≫ V.property.isoSpec.hom
  let _ : U.toScheme.Over (Spec Γ(S, V.val)) := ⟨g⟩
  have _ : Smooth (U.toScheme ↘ Spec Γ(S, V.val)) := inferInstanceAs (Smooth g)
  let e : (Scheme.Modules.pullback U.ι).obj f.differentials ≅
      U.toScheme.relativeDifferentials Γ(S, V.val) :=
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app f.differentials).symm ≪≫
      differentialsRestrictIsoRelativeDifferentials f V.property U le_rfl
  exact (Scheme.Modules.isFiniteLocallyFree U.toScheme).prop_of_iso e.symm
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials Γ(S, V.val) U.toScheme)

/-- If `f : X ⟶ S` is smooth, then `Ω_{X/S}` is locally free. -/
instance isLocallyFree_differentials {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    f.differentials.IsLocallyFree :=
  (isFiniteLocallyFree_differentials f).1

end Properties

end

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-- The sheaf of relative differentials `Ω_{X/S}` of a smooth morphism `f : X ⟶ S`, packaged as a
finite locally free sheaf on `X`. -/
def FiniteLocallyFreeSheaf.differentials {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    FiniteLocallyFreeSheaf X :=
  ⟨f.differentials, f.isFiniteLocallyFree_differentials⟩

/-- The underlying `𝒪_X`-module of `FiniteLocallyFreeSheaf.differentials f` is
`f.differentials`. -/
@[simp, grind =]
lemma FiniteLocallyFreeSheaf.differentials_obj {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    (FiniteLocallyFreeSheaf.differentials f).obj = f.differentials := by
  rfl

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism `f : X ⟶ S` smooth of relative
dimension `n`, packaged as a finite locally free sheaf on `X`. -/
def FiniteLocallyFreeSheaf.differentialsOfRelativeDimension {X S : Scheme.{u}} (n : ℕ)
    (f : X ⟶ S) [SmoothOfRelativeDimension n f] :
    FiniteLocallyFreeSheaf X :=
  let _ : Smooth f := SmoothOfRelativeDimension.smooth n f
  FiniteLocallyFreeSheaf.differentials f

/-- The underlying `𝒪_X`-module of `FiniteLocallyFreeSheaf.differentialsOfRelativeDimension n f`
is `f.differentials`. -/
@[simp, grind =]
lemma FiniteLocallyFreeSheaf.differentialsOfRelativeDimension_obj {X S : Scheme.{u}} (n : ℕ)
    (f : X ⟶ S) [SmoothOfRelativeDimension n f] :
    (FiniteLocallyFreeSheaf.differentialsOfRelativeDimension n f).obj = f.differentials := by
  rfl

private lemma exists_differentialsSpecIsoFree (n : ℕ) {R A : CommRingCat.{u}} (φ : R ⟶ A)
    [Nontrivial A] (hφ : φ.hom.IsStandardSmoothOfRelativeDimension n) :
    ∃ (ι : Type u) (_ : Finite ι), Nat.card ι = n ∧
      Nonempty ((Spec.map φ).differentials ≅ (FiniteLocallyFreeSheaf.free (Spec A) ι).obj) := by
  let _ : Algebra R A := φ.hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension n R A := hφ.toAlgebra
  have _ : Algebra.IsStandardSmooth R A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let b := Module.Free.chooseBasis A Ω[A⁄R]
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex A Ω[A⁄R]) = n :=
    b.mk_eq_rank''.trans (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
  refine ⟨_, Cardinal.mk_lt_aleph0_iff.mp (hcard ▸ Cardinal.natCast_lt_aleph0), ?_, ?_⟩
  · rw [Nat.card, hcard, Cardinal.toNat_natCast]
  · rw [FiniteLocallyFreeSheaf.free_obj]
    exact ⟨Scheme.Hom.differentialsSpecIso φ ≪≫
      (tilde.functor _).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp _⟩

/-- If `f : X ⟶ S` is smooth of relative dimension `n`, then `Ω_{X/S}` has rank `n` at every
point `x : X`. -/
theorem FiniteLocallyFreeSheaf.rank_differentialsOfRelativeDimension_apply {X S : Scheme.{u}}
    (n : ℕ) (f : X ⟶ S) [SmoothOfRelativeDimension n f] (x : X) :
    (FiniteLocallyFreeSheaf.differentialsOfRelativeDimension n f).rank x = n := by
  obtain ⟨V, hV, U, hU, hxU, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have _ : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hsq : hU.fromSpec ≫ f = Spec.map (f.appLE V U e) ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e).symm
  obtain ⟨ι, _, hι, ⟨e_free⟩⟩ := exists_differentialsSpecIsoFree n (f.appLE V U e) hf
  obtain ⟨y, rfl⟩ : x ∈ Set.range hU.fromSpec := by
    rwa [IsAffineOpen.range_fromSpec hU]
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply,
    FiniteLocallyFreeSheaf.rank_eq_of_iso (F := FiniteLocallyFreeSheaf.free _ ι)
      (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
          (congrArg _ (FiniteLocallyFreeSheaf.differentialsOfRelativeDimension_obj n f))) ≪≫
        Scheme.Hom.differentialsPullbackOpenImmersionIso hsq ≪≫ e_free),
    FiniteLocallyFreeSheaf.rank_free_apply, hι]

/-- If `f : X ⟶ S` is smooth of relative dimension `n`, then the finite locally free sheaf
`FiniteLocallyFreeSheaf.differentials f` has rank `n` at every point `x : X`. -/
theorem FiniteLocallyFreeSheaf.rank_differentials_apply {X S : Scheme.{u}}
    (f : X ⟶ S) [Smooth f] (n : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    (FiniteLocallyFreeSheaf.differentials f).rank x = n := by
  have heq : (FiniteLocallyFreeSheaf.differentials f).rank =
      (FiniteLocallyFreeSheaf.differentialsOfRelativeDimension n f).rank :=
    FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl f.differentials)
  rw [heq]
  exact FiniteLocallyFreeSheaf.rank_differentialsOfRelativeDimension_apply n f x

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

/-- If `f : X ⟶ S` is smooth of relative dimension `1`, then `f.differentials` (`Ω_{X/S}`) is an
invertible `𝒪_X`-module. -/
theorem isInvertible_differentials {X S : Scheme.{u}} (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X f.differentials := by
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentialsOfRelativeDimension_obj 1 f]
  exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.differentialsOfRelativeDimension 1 f)
    |>.isInvertible_iff_forall_rank_eq_one.mpr
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_differentialsOfRelativeDimension_apply
        1 f)

end

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-- The relative differentials `Ω_{X/S}` of a morphism `f : X ⟶ S` smooth of relative dimension
`1`, packaged as an invertible sheaf on `X`. -/
def InvertibleSheaf.differentials {X S : Scheme.{u}} (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] :
    InvertibleSheaf X :=
  ⟨f.differentials, f.isInvertible_differentials⟩

/-- The underlying `𝒪_X`-module of `InvertibleSheaf.differentials f` is `f.differentials`. -/
@[simp, grind =]
lemma InvertibleSheaf.differentials_obj {X S : Scheme.{u}}
    (f : X ⟶ S) [SmoothOfRelativeDimension 1 f] :
    (InvertibleSheaf.differentials f).obj = f.differentials := by
  rfl

end

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

open Polynomial

/-- Positive non-vacuity witness: over any nontrivial commutative ring `R`, the global sections
of `Ω_{𝔸¹_R / R}` are nontrivial. -/
theorem nontrivial_sections_differentials_spec_polynomial (R : Type u) [CommRing R]
    [Nontrivial R] : Nontrivial Γ((Spec.algebraMap R (Polynomial R)).differentials, ⊤) := by
  let A : CommRingCat.{u} := .of (Polynomial R)
  let M : ModuleCat.{u} A := .of A Ω[(Polynomial R)⁄R]
  let eTop := tilde.isoTop M ≪≫
    moduleSpecΓFunctor.mapIso (differentialsSpecAlgebraMapIso R (Polynomial R)).symm
  exact ((KaehlerDifferential.polynomialEquiv R).symm.toAddEquiv.trans
    eTop.toLinearEquiv.toAddEquiv).symm.nontrivial

/-- Positive non-vacuity witness: on `Spec ℤ[X] ⟶ Spec ℤ`, `Γ(Ω_{𝔸¹_ℤ / ℤ}, ⊤)` is nontrivial. -/
theorem nontrivial_sections_differentials_spec_polynomial_int :
    Nontrivial Γ((Spec.algebraMap ℤ (Polynomial ℤ)).differentials, ⊤) :=
  nontrivial_sections_differentials_spec_polynomial ℤ

/-- Negative non-tautology witness: for the identity morphism `𝟙 (Spec ℤ)`, the global sections
of the sheaf of relative differentials form a subsingleton. -/
theorem subsingleton_sections_differentials_id_spec_int :
    Subsingleton Γ(differentials (𝟙 (Spec (.of ℤ))), ⊤) :=
  inferInstance

end Witnesses

end

end AlgebraicGeometry.Scheme.Hom

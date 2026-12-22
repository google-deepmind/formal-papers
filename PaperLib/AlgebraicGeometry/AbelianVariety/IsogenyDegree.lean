/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Miracle Flatness, Degree, and Factorisation Duality for Isogenies of Abelian Varieties

This module bridges the topological definition of an isogeny of abelian varieties over a field `K`
(a finite surjective homomorphism `f : A ⟶ B`) with the group-scheme theory of constant-rank finite
locally free isogenies, and establishes the calculus of isogeny degrees and Deligne factorisation
duals under standard Lean axioms.

At the level of general schemes, we prove that any proper morphism from a quasi-affine scheme to an
affine scheme makes the source affine
(`PaperLib.AlgebraicGeometry.isAffine_of_isProper_of_isQuasiAffine`) and is therefore finite
(`PaperLib.AlgebraicGeometry.isFinite_of_isProper_of_isQuasiAffine`), that finite dominant morphisms
of integral schemes preserve topological Krull dimension
(`PaperLib.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant`), that finite
morphisms of integral schemes of equal finite Krull dimension are surjective
(`PaperLib.AlgebraicGeometry.surjective_of_isFinite_of_topologicalKrullDim_eq`), and that dominant
locally quasi-finite morphisms locally of finite type from a Cohen–Macaulay integral scheme to a
regular scheme are flat by miracle flatness
(`PaperLib.AlgebraicGeometry.flat_of_locallyQuasiFinite_of_isCohenMacaulay`).

Specializing to abelian varieties over `K`, every homomorphism `f : A ⟶ B` has proper and locally
finitely presented underlying scheme morphism. Because `A` and `B` are smooth over `Spec K`, they
are regular and Cohen–Macaulay of finite dimension `A.dim ≠ ⊤`. Miracle flatness upgrades every
isogeny `f : A ⟶ B` to a flat morphism, hence a constant-degree group-scheme isogeny over `Spec K`
preserving Krull and Zariski tangent dimensions. Combining the group-scheme kernel-pair cartesian
square with Zariski's main theorem shows that `f : A ⟶ B` is an isogeny if and only if its
scheme-theoretic kernel is locally quasi-finite (or finite) over `Spec K` and `A.dim = B.dim`.

From this equivalence we define the positive integer degree `AbelianVariety.degree f` of a
homomorphism and the canonical factorisation dual `IsIsogeny.dual hf : B ⟶ A` of an
isogeny `f : A ⟶ B`, satisfying `f ≫ IsIsogeny.dual hf = mulBy A (degree f)` and
`IsIsogeny.dual hf ≫ f = mulBy B (degree f)`, and instantiate the full calculus on elliptic
Weierstrass curves, including concrete `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

* `PaperLib.AlgebraicGeometry.isAffine_of_isProper_of_isQuasiAffine` and
  `PaperLib.AlgebraicGeometry.isFinite_of_isProper_of_isQuasiAffine`: a proper morphism from a
  quasi-affine scheme to an affine scheme makes the source affine and is finite.
* `PaperLib.AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant`: a finite dominant
  morphism of integral schemes preserves topological Krull dimension.
* `PaperLib.AlgebraicGeometry.surjective_of_isFinite_of_topologicalKrullDim_eq`: a finite morphism
  between integral schemes of equal finite Krull dimension is surjective.
* `PaperLib.AlgebraicGeometry.flat_of_locallyQuasiFinite_of_isCohenMacaulay`:
  Auslander–Buchsbaum–Nagata miracle flatness for dominant locally quasi-finite morphisms from
  Cohen–Macaulay integral schemes to regular schemes.
* `PaperLib.AlgebraicGeometry.AbelianVariety.Hom.toCommGrpHom`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.Hom.toGrpHom`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.Hom.ofCommGrpHom`: categorical bridges between
  abelian-variety homomorphisms and morphisms in `CommGrp (Over (Spec K))` and
  `Grp (Over (Spec K))`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.Hom.isProper_toSchemeHom` and
  `PaperLib.AlgebraicGeometry.AbelianVariety.Hom.locallyOfFinitePresentation_toSchemeHom`:
  every homomorphism of abelian varieties is proper and locally of finite presentation.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.flat`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_groupSchemeIsIsogeny`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_and_dim_eq`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_locallyQuasiFinite_kernel_and_dim_eq`,
  and `PaperLib.AlgebraicGeometry.AbelianVariety.isIsogeny_iff_isFinite_kernel_and_dim_eq`:
  miracle flatness and kernel finiteness characterizations of isogenies.
* `PaperLib.AlgebraicGeometry.AbelianVariety.degree` and
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.dual`: the degree and factorisation dual of
  an isogeny of abelian varieties, together with fibre-rank, function-field degree, isomorphism,
  multiplicativity, base-change, and elliptic-curve `[n]` specializations.

## References

* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, pp. 103–150, doi:10.1007/978-1-4613-8655-1_5.
* S. Lang, *Abelian Varieties*, Springer, 1983, doi:10.1007/978-1-4419-8534-7.
* F. Oort, *Commutative Group Schemes*, Lecture Notes in Mathematics 15, Springer, 1966,
  doi:10.1007/bfb0097479.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987, Theorem 23.1,
  doi:10.1017/cbo9781139171762.
* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas*, Publ. Math. IHÉS **20** (1964), doi:10.1007/bf02684747.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- If `f : X ⟶ Y` is a proper morphism from a quasi-affine scheme `X` to an affine scheme `Y`,
then `X` is affine: by naturality of `toSpecΓ`, the open immersion `X ⟶ Spec Γ(X, ⊤)` is proper
with dense image, hence an isomorphism. -/
theorem isAffine_of_isProper_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [X.IsQuasiAffine] [IsAffine Y] : IsAffine X := by
  have hcomp : IsProper (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality f]
    infer_instance
  have hprop : IsProper X.toSpecΓ := IsProper.of_comp X.toSpecΓ (Spec.map f.appTop)
  have hsurj : Surjective X.toSpecΓ := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    rw [← X.toSpecΓ.isClosedMap.isClosed_range.closure_eq]
    exact X.toSpecΓ.denseRange.closure_range
  have hiso : IsIso X.toSpecΓ :=
    (isIso_iff_isOpenImmersion_and_surjective X.toSpecΓ).mpr ⟨inferInstance, hsurj⟩
  exact .of_isIso X.toSpecΓ

/-- A proper morphism from a quasi-affine scheme to an affine scheme is finite, since its source is
affine (`isAffine_of_isProper_of_isQuasiAffine`), making `f` both proper and affine. -/
theorem isFinite_of_isProper_of_isQuasiAffine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] [X.IsQuasiAffine] [IsAffine Y] : IsFinite f := by
  have : IsAffine X := isAffine_of_isProper_of_isQuasiAffine f
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, isAffineHom_of_isAffine f⟩

/-- A finite dominant morphism between integral schemes preserves topological Krull dimension:
local quasi-finiteness gives `dim X ≤ dim Z`, while on nonempty affine opens of `Z` the induced
ring extension is injective and integral, preserving Krull dimension by going-up and
incomparability. -/
theorem topologicalKrullDim_eq_of_isFinite_of_isDominant {X Z : Scheme.{u}} (g : X ⟶ Z)
    [IsIntegral X] [IsIntegral Z] [IsFinite g] [IsDominant g] :
    topologicalKrullDim X = topologicalKrullDim Z := by
  refine le_antisymm g.topologicalKrullDim_le ?_
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover Z.affineCover]
  refine iSup_le fun i ↦ ?_
  set U := (Z.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have heqU : topologicalKrullDim (Z.affineCover.X i) = topologicalKrullDim U :=
    (Z.affineCover.f i).isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
  rw [heqU]
  cases isEmpty_or_nonempty U with
  | inl _ =>
    have : IsEmpty (TopologicalSpace.IrreducibleCloseds U) :=
      ⟨fun T ↦ isEmpty_iff.mp ‹_› T.isIrreducible'.nonempty.some⟩
    simp [topologicalKrullDim, Order.krullDim_eq_bot]
  | inr _ =>
    have hV : IsAffineOpen (g ⁻¹ᵁ U) := hU.preimage g
    have : Nonempty (g ⁻¹ᵁ U) := inferInstance
    let φ := g.appLE U (g ⁻¹ᵁ U) le_rfl
    have H : IsPullback (Spec.map φ) hV.fromSpec hU.fromSpec g :=
      IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec g hU hV le_rfl).symm
        (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
    have hfin : IsFinite (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
    algebraize [φ.hom]
    have : Module.Finite Γ(Z, U) Γ(X, g ⁻¹ᵁ U) := by rwa [IsFinite.SpecMap_iff] at hfin
    have : FaithfulSMul Γ(Z, U) Γ(X, g ⁻¹ᵁ U) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (g.appLE_injective_of_isDominant U (g ⁻¹ᵁ U) le_rfl)
    have hdimU : topologicalKrullDim U = ringKrullDim Γ(Z, U) :=
      hU.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    have hdimV : topologicalKrullDim (g ⁻¹ᵁ U) = ringKrullDim Γ(X, g ⁻¹ᵁ U) :=
      hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    rw [hdimU,
      ← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := Γ(Z, U)) (S := Γ(X, g ⁻¹ᵁ U)),
      ← hdimV]
    exact (g ⁻¹ᵁ U).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- A finite morphism between integral schemes of equal finite topological Krull dimension is
surjective: its scheme-theoretic image is an integral closed subscheme of `Y` of the same finite
dimension as the irreducible space `Y`, hence must equal `Y`. -/
theorem surjective_of_isFinite_of_topologicalKrullDim_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsFinite f] (hfinY : topologicalKrullDim Y ≠ ⊤)
    (hdim : topologicalKrullDim X = topologicalKrullDim Y) : Surjective f := by
  have hcomp : IsFinite (f.toImage ≫ f.imageι) := by
    rw [f.toImage_imageι]
    infer_instance
  have hfin_toImage : IsFinite f.toImage := IsFinite.of_comp f.toImage f.imageι
  have hsurj_toImage : Function.Surjective f.toImage :=
    f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range
  have : Surjective f.toImage := ⟨hsurj_toImage⟩
  have : IrreducibleSpace f.image := f.toImage.irreducibleSpace_of_isDominant
  have : IsIntegral f.image := isIntegral_of_irreducibleSpace_of_isReduced f.image
  have hdim_im : topologicalKrullDim f.image = topologicalKrullDim Y :=
    (topologicalKrullDim_eq_of_isFinite_of_isDominant f.toImage).symm.trans hdim
  have hdim_range : topologicalKrullDim (Set.range f.imageι) = topologicalKrullDim Y :=
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion f.imageι).trans hdim_im
  refine ⟨Set.range_eq_univ.mp ?_⟩
  have hr : Set.range f = Set.range f.imageι := by
    have hcomp_eq : (f : X → Y) = f.imageι ∘ f.toImage := by
      rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, f.toImage_imageι]
    rw [hcomp_eq, hsurj_toImage.range_comp]
  rw [hr]
  by_contra hne
  have huniv : topologicalKrullDim (Set.univ : Set Y) = topologicalKrullDim Y :=
    (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq
  exact ((IrreducibleSpace.isIrreducible_univ Y).topologicalKrullDim_lt
    f.imageι.isClosedEmbedding.isClosed_range
    (ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, hne⟩)
    (hdim_range ▸ hfinY)).ne (hdim_range.trans huniv.symm)

/-- **Miracle flatness for schemes.** Every dominant locally quasi-finite morphism, locally of
finite type, from a Cohen–Macaulay integral scheme `X` to a regular scheme `Y` is flat. -/
theorem flat_of_locallyQuasiFinite_of_isCohenMacaulay {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsDominant f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [TauCeti.AlgebraicGeometry.IsRegular Y] [Scheme.IsCohenMacaulay X] : Flat f :=
  .of_stalkMap f fun x ↦
    f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt (f.quasiFiniteAt x)
      (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk x)
      (f.ringKrullDim_stalk_eq_of_locallyQuasiFinite x)

end PaperLib.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry
open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Categorical bridges to `CommGrp` and `Grp` over `Spec K` -/

section HomBridges

variable {A B C : AbelianVariety K}

/-- View a homomorphism of abelian varieties as a morphism of the underlying commutative group
objects in `CommGrp (Over (Spec K))`. -/
def Hom.toCommGrpHom (f : A ⟶ B) : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver :=
  CommGrp.homMk (Hom.toOverHom f)

/-- Defining equation of `Hom.toCommGrpHom` via `CommGrp.homMk`. -/
lemma Hom.toCommGrpHom_def (f : A ⟶ B) :
    Hom.toCommGrpHom f = CommGrp.homMk (Hom.toOverHom f) := by
  rw [Hom.toCommGrpHom]

@[simp]
lemma Hom.toCommGrpHom_hom_hom_hom (f : A ⟶ B) :
    (Hom.toCommGrpHom f).hom.hom.hom = Hom.toOverHom f := by
  rw [Hom.toCommGrpHom_def, CommGrp.homMk_hom_hom_hom]

/-- Underlying scheme morphism of `Hom.toCommGrpHom f` equals `Hom.toSchemeHom f`. -/
lemma Hom.toCommGrpHom_hom_hom_hom_left (f : A ⟶ B) :
    (Hom.toCommGrpHom f).hom.hom.hom.left = Hom.toSchemeHom f := by
  rw [Hom.toCommGrpHom_hom_hom_hom]

/-- View a homomorphism of abelian varieties as a morphism of the underlying group objects in
`Grp (Over (Spec K))`. -/
def Hom.toGrpHom (f : A ⟶ B) : Grp.mk A.toOver ⟶ Grp.mk B.toOver :=
  (Hom.toCommGrpHom f).hom

/-- Defining equation of `Hom.toGrpHom` as the underlying `Grp` morphism of `Hom.toCommGrpHom`. -/
lemma Hom.toGrpHom_def (f : A ⟶ B) :
    Hom.toGrpHom f = (Hom.toCommGrpHom f).hom := by
  rw [Hom.toGrpHom]

@[simp]
lemma Hom.toGrpHom_hom_hom (f : A ⟶ B) :
    (Hom.toGrpHom f).hom.hom = Hom.toOverHom f := by
  rw [Hom.toGrpHom_def, Hom.toCommGrpHom_hom_hom_hom]

/-- Underlying scheme morphism of `Hom.toGrpHom f` equals `Hom.toSchemeHom f`. -/
lemma Hom.toGrpHom_hom_hom_left (f : A ⟶ B) :
    (Hom.toGrpHom f).hom.hom.left = Hom.toSchemeHom f := by
  rw [Hom.toGrpHom_hom_hom]

@[simp]
lemma Hom.toCommGrpHom_id (A : AbelianVariety K) :
    Hom.toCommGrpHom (𝟙 A) = 𝟙 (CommGrp.mk A.toOver) := by
  apply CommGrp.hom_ext
  rw [Hom.toCommGrpHom_hom_hom_hom, Hom.toOverHom_id, CommGrp.id_hom, Grp.id_hom_hom]

@[simp, reassoc]
lemma Hom.toCommGrpHom_comp (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toCommGrpHom (f ≫ g) = Hom.toCommGrpHom f ≫ Hom.toCommGrpHom g := by
  apply CommGrp.hom_ext
  rw [Hom.toCommGrpHom_hom_hom_hom, Hom.toOverHom_comp, CommGrp.comp_hom, Grp.comp_hom_hom,
    Hom.toCommGrpHom_hom_hom_hom, Hom.toCommGrpHom_hom_hom_hom]

@[simp]
lemma Hom.toCommGrpHom_one (A B : AbelianVariety K) :
    Hom.toCommGrpHom (1 : A ⟶ B) = 0 := by
  apply CommGrp.hom_ext
  simp

@[simp]
lemma Hom.toCommGrpHom_mul (f g : A ⟶ B) :
    Hom.toCommGrpHom (f * g) = Hom.toCommGrpHom f + Hom.toCommGrpHom g := by
  apply CommGrp.hom_ext
  simp

@[simp]
lemma Hom.toCommGrpHom_inv (f : A ⟶ B) :
    Hom.toCommGrpHom f⁻¹ = -Hom.toCommGrpHom f := by
  apply CommGrp.hom_ext
  simp

private lemma toOverHom_id_zpow (A : AbelianVariety K) (m : ℤ) :
    Hom.toOverHom (𝟙 A ^ m) = 𝟙 A.toOver ^ m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, zpow_add_one, Hom.toOverHom_mul, ih, Hom.toOverHom_id]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, Hom.toOverHom_mul, Hom.toOverHom_inv, ih, Hom.toOverHom_id]

@[simp]
lemma Hom.toCommGrpHom_mulBy (A : AbelianVariety K) (n : ℤ) :
    Hom.toCommGrpHom (mulBy A n) = (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom := by
  apply CommGrp.hom_ext
  rw [toCommGrpHom_hom_hom_hom, CommGrp.intCast_hom_hom_hom, mulBy_eq_zpow, toOverHom_id_zpow]

@[simp]
lemma Hom.toGrpHom_id (A : AbelianVariety K) :
    Hom.toGrpHom (𝟙 A) = 𝟙 (Grp.mk A.toOver) := by
  rw [Hom.toGrpHom_def, Hom.toCommGrpHom_id, CommGrp.id_hom]

@[simp, reassoc]
lemma Hom.toGrpHom_comp (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toGrpHom (f ≫ g) = Hom.toGrpHom f ≫ Hom.toGrpHom g := by
  rw [Hom.toGrpHom_def, Hom.toCommGrpHom_comp, CommGrp.comp_hom, ← Hom.toGrpHom_def,
    ← Hom.toGrpHom_def]

@[simp]
lemma Hom.toGrpHom_one (A B : AbelianVariety K) :
    Hom.toGrpHom (1 : A ⟶ B) = 1 := by
  apply Grp.hom_ext
  simp

@[simp]
lemma Hom.toGrpHom_mul (f g : A ⟶ B) :
    Hom.toGrpHom (f * g) = Hom.toGrpHom f * Hom.toGrpHom g := by
  apply Grp.hom_ext
  simp

@[simp]
lemma Hom.toGrpHom_inv (f : A ⟶ B) :
    Hom.toGrpHom f⁻¹ = (Hom.toGrpHom f)⁻¹ := by
  apply Grp.hom_ext
  simp

@[simp]
lemma Hom.toGrpHom_mulBy (A : AbelianVariety K) (n : ℤ) :
    Hom.toGrpHom (mulBy A n) = (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom.hom := by
  rw [Hom.toGrpHom_def, Hom.toCommGrpHom_mulBy]

/-- Two homomorphisms of abelian varieties with equal `CommGrp` morphisms are equal. -/
lemma Hom.toCommGrpHom_injective {f g : A ⟶ B}
    (h : Hom.toCommGrpHom f = Hom.toCommGrpHom g) : f = g := by
  refine Hom.toOverHom_injective ?_
  simpa using congrArg (fun k ↦ k.hom.hom.hom) h

/-- Two homomorphisms of abelian varieties with equal `Grp` morphisms are equal. -/
lemma Hom.toGrpHom_injective {f g : A ⟶ B}
    (h : Hom.toGrpHom f = Hom.toGrpHom g) : f = g := by
  refine Hom.toOverHom_injective ?_
  simpa using congrArg (fun k ↦ k.hom.hom) h

/-- Reconstruct a homomorphism of abelian varieties from a morphism of the underlying commutative
group objects over `Spec K`. -/
def Hom.ofCommGrpHom (g : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver) : A ⟶ B :=
  Hom.mk' g.hom.hom.hom (IsMonHom.one_hom _) (IsMonHom.mul_hom _)

/-- Defining equation of `Hom.ofCommGrpHom` via `Hom.mk'`. -/
lemma Hom.ofCommGrpHom_def (g : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver) :
    Hom.ofCommGrpHom g = Hom.mk' g.hom.hom.hom (IsMonHom.one_hom _) (IsMonHom.mul_hom _) := by
  rw [Hom.ofCommGrpHom]

@[simp]
lemma Hom.toCommGrpHom_ofCommGrpHom (g : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver) :
    Hom.toCommGrpHom (Hom.ofCommGrpHom g) = g := by
  apply CommGrp.hom_ext
  simp [Hom.ofCommGrpHom_def]

@[simp]
lemma Hom.ofCommGrpHom_toCommGrpHom (f : A ⟶ B) :
    Hom.ofCommGrpHom (Hom.toCommGrpHom f) = f := by
  apply Hom.toCommGrpHom_injective
  simp

/-- A homomorphism of abelian varieties is an isomorphism if and only if its underlying `CommGrp`
morphism is an isomorphism. -/
lemma Hom.isIso_iff_isIso_toCommGrpHom (f : A ⟶ B) :
    IsIso f ↔ IsIso (Hom.toCommGrpHom f) := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨Hom.toCommGrpHom g, by rw [← Hom.toCommGrpHom_comp, hfg, Hom.toCommGrpHom_id],
      by rw [← Hom.toCommGrpHom_comp, hgf, Hom.toCommGrpHom_id]⟩⟩
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨⟨Hom.ofCommGrpHom g, ?_, ?_⟩⟩ <;> apply Hom.toCommGrpHom_injective <;> simpa

/-- A homomorphism of abelian varieties is an isomorphism if and only if its underlying `Grp`
morphism over `Spec K` is an isomorphism. -/
lemma Hom.isIso_iff_isIso_toGrpHom (f : A ⟶ B) :
    IsIso f ↔ IsIso (Hom.toGrpHom f) := by
  rw [Hom.isIso_iff_isIso_toCommGrpHom, Hom.toGrpHom_def]
  exact ⟨fun _ ↦ inferInstanceAs (IsIso ((CommGrp.forget₂Grp _).map (Hom.toCommGrpHom f))),
    fun h ↦ (isIso_iff_of_reflects_iso (Hom.toCommGrpHom f) (CommGrp.forget₂Grp _)).mp h⟩

end HomBridges

/-! ### Morphism properties, miracle flatness, and kernel equivalences -/

section MiracleFlatness

variable {A B : AbelianVariety K}

/-- Every homomorphism of abelian varieties has proper underlying scheme morphism, by cancellation
of properness along the separated structure morphism `B ⟶ Spec K`. -/
scoped instance Hom.isProper_toSchemeHom (f : A ⟶ B) : IsProper (Hom.toSchemeHom f) := by
  have hcomp : IsProper (Hom.toSchemeHom f ≫ B.toOver.hom) := by
    rw [Hom.toSchemeHom_comp_hom]
    infer_instance
  exact IsProper.of_comp (Hom.toSchemeHom f) B.toOver.hom

/-- Every homomorphism of abelian varieties has locally finitely presented underlying scheme
morphism, by cancellation along the locally finite-type structure morphism `B ⟶ Spec K`. -/
scoped instance Hom.locallyOfFinitePresentation_toSchemeHom (f : A ⟶ B) :
    LocallyOfFinitePresentation (Hom.toSchemeHom f) := by
  have : LocallyOfFinitePresentation (Hom.toSchemeHom f ≫ B.toOver.hom) := by
    rw [Hom.toSchemeHom_comp_hom]
    infer_instance
  exact locallyOfFinitePresentation_of_comp (Hom.toSchemeHom f) B.toOver.hom

open scoped PaperLib.AlgebraicGeometry.AbelianVariety.Hom

/-- Every homomorphism of abelian varieties has locally finitely presented underlying `CommGrp`
scheme morphism. -/
instance Hom.locallyOfFinitePresentation_toCommGrpHom_left (f : A ⟶ B) :
    LocallyOfFinitePresentation (Hom.toCommGrpHom f).hom.hom.hom.left := by
  rw [Hom.toCommGrpHom_hom_hom_hom_left]
  infer_instance

/-- Every abelian variety over a field has finite topological Krull dimension. -/
theorem dim_ne_top (A : AbelianVariety K) : A.dim ≠ ⊤ := by
  have : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  exact topologicalKrullDim_ne_top_of_locallyOfFiniteType A.toOver.hom

/-- The underlying scheme of an abelian variety is regular, being smooth over `Spec K`. -/
scoped instance isRegular_toScheme (A : AbelianVariety K) : IsRegular A.toScheme :=
  IsRegular.of_smooth A.toOver.hom

/-- The underlying scheme of an abelian variety is Cohen–Macaulay. -/
scoped instance isCohenMacaulay_toScheme (A : AbelianVariety K) : A.toScheme.IsCohenMacaulay :=
  inferInstance

/-- **Miracle flatness for isogenies of abelian varieties.** The underlying scheme morphism of any
isogeny `f : A ⟶ B` is flat. -/
theorem IsIsogeny.flat {f : A ⟶ B} (hf : IsIsogeny f) : Flat (Hom.toSchemeHom f) := by
  have := hf.isFinite
  have := hf.surjective
  exact flat_of_locallyQuasiFinite_of_isCohenMacaulay (Hom.toSchemeHom f)

/-- Every isogeny of abelian varieties induces a group-scheme isogeny (finite, flat, and
surjective) over `Spec K`. -/
theorem IsIsogeny.groupSchemeIsIsogeny {f : A ⟶ B} (hf : IsIsogeny f) :
    GroupScheme.IsIsogeny (Hom.toGrpHom f) := by
  rw [GroupScheme.isIsogeny_iff, Hom.toGrpHom_hom_hom_left]
  exact ⟨hf.isFinite, IsIsogeny.flat hf, hf.surjective⟩

/-- A homomorphism of abelian varieties is an isogeny if and only if its underlying group-scheme
homomorphism over `Spec K` is a group-scheme isogeny. -/
theorem isIsogeny_iff_groupSchemeIsIsogeny (f : A ⟶ B) :
    IsIsogeny f ↔ GroupScheme.IsIsogeny (Hom.toGrpHom f) := by
  refine ⟨fun hf ↦ IsIsogeny.groupSchemeIsIsogeny hf, fun hf ↦ ?_⟩
  rw [GroupScheme.isIsogeny_iff, Hom.toGrpHom_hom_hom_left] at hf
  exact (isIsogeny_iff f).mpr ⟨hf.1, hf.2.2⟩

/-- Isogenous abelian varieties have equal topological Krull dimension. -/
theorem IsIsogeny.dim_eq {f : A ⟶ B} (hf : IsIsogeny f) : A.dim = B.dim := by
  have := hf.isFinite
  have := hf.surjective
  exact topologicalKrullDim_eq_of_isFinite_of_isDominant (Hom.toSchemeHom f)

/-- Isogenous abelian varieties have Zariski tangent spaces at the identity of equal dimension over
`K`. -/
theorem IsIsogeny.finrank_tangentSpace_eq {f : A ⟶ B} (hf : IsIsogeny f) :
    Module.finrank K A.TangentSpace = Module.finrank K B.TangentSpace := by
  have h : (Module.finrank K A.TangentSpace : WithBot ℕ∞) =
      (Module.finrank K B.TangentSpace : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, finrank_tangentSpace_eq_dim, IsIsogeny.dim_eq hf]
  exact_mod_cast h

/-- For any homomorphism `f : A ⟶ B` of abelian varieties, the structure morphism of its
scheme-theoretic kernel `ker(f) ⟶ Spec K` is proper, as `ker(f) ↪ A` is the pullback of the closed
immersion `0_B : Spec K ↪ B` into the proper `K`-scheme `A`. -/
instance isProper_kernel_hom (f : A ⟶ B) :
    IsProper (kernel (Hom.toGrpHom f)).X.hom := by
  have hzero : IsClosedImmersion B.zeroSection :=
    isClosedImmersion_of_comp_eq_id B.toOver.hom B.zeroSection B.zeroSection_comp_toOver_hom
  have hpb := (GroupScheme.isPullback_kernel_left (Hom.toGrpHom f)).flip
  have hci : IsClosedImmersion (kernel.ι (Hom.toGrpHom f)).hom.hom.left :=
    MorphismProperty.of_isPullback hpb hzero
  have hcomp : IsProper ((kernel.ι (Hom.toGrpHom f)).hom.hom.left ≫ A.toOver.hom) :=
    MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  rwa [Over.w (kernel.ι (Hom.toGrpHom f)).hom.hom] at hcomp

private lemma locallyQuasiFinite_toSchemeHom_of_kernel (f : A ⟶ B)
    [LocallyQuasiFinite (kernel (Hom.toGrpHom f)).X.hom] :
    LocallyQuasiFinite (Hom.toSchemeHom f) := by
  let g := Hom.toGrpHom f
  have hkp : IsPullback
      (((fst (kernel g).X A.toOver ≫ (kernel.ι g).hom.hom) * snd (kernel g).X A.toOver).left)
      (snd (kernel g).X A.toOver).left (Hom.toSchemeHom f) (Hom.toSchemeHom f) := by
    simpa only [Over.forget_map, Hom.toGrpHom_hom_hom_left, g] using
      (TauCeti.isPullback_mul_of_isPullback_one g.hom.hom (kernel.ι g).hom.hom
        (GroupScheme.isPullback_kernel_hom g)).map (Over.forget (Spec (.of K)))
  let e := hkp.isoPullback
  have hsnd : LocallyQuasiFinite (snd (kernel g).X A.toOver).left := by
    rw [Over.snd_left]
    infer_instance
  have hqc_snd : QuasiCompact (snd (kernel g).X A.toOver).left := by
    rw [Over.snd_left]
    infer_instance
  refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun y ↦ ?_
  by_cases hne : (Hom.toSchemeHom f ⁻¹' {y}).Nonempty
  · obtain ⟨x₀, hx₀ : Hom.toSchemeHom f x₀ = y⟩ := hne
    let m := ((fst (kernel g).X A.toOver ≫ (kernel.ι g).hom.hom) * snd (kernel g).X A.toOver).left
    let pr₂ := (snd (kernel g).X A.toOver).left
    have hfin : (pr₂ ⁻¹' {x₀}).Finite := pr₂.finite_preimage_singleton x₀
    refine (hfin.image m).subset fun x hx ↦ ?_
    have hfx : Hom.toSchemeHom f x = Hom.toSchemeHom f x₀ := by
      simpa [hx₀] using hx
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.Pullback.exists_preimage_pullback x x₀ hfx
    refine ⟨e.inv p, ?_, ?_⟩
    · change pr₂ (e.inv p) = x₀
      rw [← Scheme.Hom.comp_apply, hkp.isoPullback_inv_snd, hp₂]
    · rw [← Scheme.Hom.comp_apply, hkp.isoPullback_inv_fst, hp₁]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- A homomorphism `f : A ⟶ B` of abelian varieties is an isogeny if and only if its underlying
scheme morphism is finite and `A.dim = B.dim`. -/
theorem isIsogeny_iff_isFinite_and_dim_eq (f : A ⟶ B) :
    IsIsogeny f ↔ IsFinite (Hom.toSchemeHom f) ∧ A.dim = B.dim := by
  refine ⟨fun hf ↦ ⟨hf.isFinite, IsIsogeny.dim_eq hf⟩, fun ⟨hfin, hdim⟩ ↦ ?_⟩
  exact (isIsogeny_iff f).mpr ⟨hfin,
    surjective_of_isFinite_of_topologicalKrullDim_eq (Hom.toSchemeHom f) (dim_ne_top B) hdim⟩

/-- **Zariski's main theorem criterion for isogenies.** A homomorphism `f : A ⟶ B` of abelian
varieties is an isogeny if and only if its scheme-theoretic kernel `ker(f)` is locally quasi-finite
over `Spec K` and `A.dim = B.dim`. -/
theorem isIsogeny_iff_locallyQuasiFinite_kernel_and_dim_eq (f : A ⟶ B) :
    IsIsogeny f ↔ LocallyQuasiFinite (kernel (Hom.toGrpHom f)).X.hom ∧ A.dim = B.dim := by
  rw [isIsogeny_iff_isFinite_and_dim_eq]
  refine and_congr_left fun _ ↦ ⟨fun hfin ↦ ?_, fun hlqf ↦ ?_⟩
  · have : IsFinite (Hom.toGrpHom f).hom.hom.left := by
      rwa [Hom.toGrpHom_hom_hom_left]
    have : IsFinite (kernel (Hom.toGrpHom f)).X.hom := inferInstance
    infer_instance
  · have : LocallyQuasiFinite (Hom.toSchemeHom f) := locallyQuasiFinite_toSchemeHom_of_kernel f
    exact IsFinite.of_isProper_of_locallyQuasiFinite (Hom.toSchemeHom f)

/-- A homomorphism `f : A ⟶ B` of abelian varieties is an isogeny if and only if its
scheme-theoretic kernel `ker(f)` is finite over `Spec K` and `A.dim = B.dim`. -/
theorem isIsogeny_iff_isFinite_kernel_and_dim_eq (f : A ⟶ B) :
    IsIsogeny f ↔ IsFinite (kernel (Hom.toGrpHom f)).X.hom ∧ A.dim = B.dim := by
  rw [isIsogeny_iff_locallyQuasiFinite_kernel_and_dim_eq]
  exact and_congr_left fun _ ↦
    ⟨fun _ ↦ IsFinite.of_isProper_of_locallyQuasiFinite _, fun _ ↦ inferInstance⟩

end MiracleFlatness

open scoped PaperLib.AlgebraicGeometry.AbelianVariety.Hom

/-! ### Degree and factorisation dual of an isogeny -/

section DegreeAndDual

variable {A B C : AbelianVariety K}

/-- The **degree** of a homomorphism `f : A ⟶ B` of abelian varieties over `K`: the rank over
`Spec K` at the unique closed point of `Spec K` of the scheme-theoretic kernel `ker(f)`. -/
noncomputable def degree (f : A ⟶ B) : ℕ :=
  GroupScheme.degree (Hom.toGrpHom f) (IsLocalRing.closedPoint K)

/-- Defining equation of `AbelianVariety.degree`. -/
theorem degree_def (f : A ⟶ B) :
    degree f = GroupScheme.degree (Hom.toGrpHom f) (IsLocalRing.closedPoint K) := by
  rw [degree]

/-- Since `Spec K` has a unique point, the group-scheme degree function of `f` on `Spec K` takes
the constant value `degree f`. -/
theorem groupScheme_degree_eq_degree (f : A ⟶ B) (s : Spec (.of K)) :
    GroupScheme.degree (Hom.toGrpHom f) s = degree f := by
  rw [degree_def, Subsingleton.elim s (IsLocalRing.closedPoint K)]

/-- Every isogeny `f : A ⟶ B` of abelian varieties is a group-scheme isogeny of constant degree
`degree f` over `Spec K`. -/
theorem IsIsogeny.isogenyOfDegree {f : A ⟶ B} (hf : IsIsogeny f) :
    GroupScheme.IsogenyOfDegree (Hom.toGrpHom f) (degree f) :=
  ⟨IsIsogeny.groupSchemeIsIsogeny hf, groupScheme_degree_eq_degree f⟩

/-- The degree of an isogeny of abelian varieties is positive. -/
theorem IsIsogeny.degree_pos {f : A ⟶ B} (hf : IsIsogeny f) : 0 < degree f := by
  have : IsFinite (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).isFinite
  have : Flat (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).flat
  rw [degree_def]
  exact GroupScheme.degree_pos (Hom.toGrpHom f) (IsLocalRing.closedPoint K)

/-- The local rank of an isogeny `f : A ⟶ B` at every point `y` of `B` equals `degree f`. -/
theorem IsIsogeny.finrank_toSchemeHom {f : A ⟶ B} (hf : IsIsogeny f) (y : B.toScheme) :
    (Hom.toSchemeHom f).finrank y = degree f := by
  have : IsFinite (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).isFinite
  have : Flat (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).flat
  have : Surjective (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).surjective
  rw [← Hom.toGrpHom_hom_hom_left]
  exact (GroupScheme.finrank_hom_hom_left (Hom.toGrpHom f) y).trans
    (groupScheme_degree_eq_degree f _)

/-- The underlying scheme morphism of an isogeny of abelian varieties is dominant, being
surjective. -/
theorem IsIsogeny.isDominant {f : A ⟶ B} (hf : IsIsogeny f) : IsDominant (Hom.toSchemeHom f) := by
  have := hf.surjective
  infer_instance

/-- For an isogeny `f : A ⟶ B`, `degree f` equals the function-field extension degree
`[K(A) : f^* K(B)]`. -/
theorem IsIsogeny.degree_eq_finrank_functionField {f : A ⟶ B} (hf : IsIsogeny f) :
    degree f = Module.finrank
      (@Scheme.Hom.functionFieldMap _ _ _ _ (Hom.toSchemeHom f)
        (IsIsogeny.isDominant hf)).hom.fieldRange
      A.toScheme.functionField := by
  have := hf.isFinite
  have := IsIsogeny.flat hf
  have := hf.surjective
  rw [← IsIsogeny.finrank_toSchemeHom hf B.zeroPoint,
    (Hom.toSchemeHom f).finrank_eq_finrank_fieldRange_functionFieldMap B.zeroPoint]

/-- An isogeny of abelian varieties is an isomorphism if and only if its degree is `1`. -/
theorem IsIsogeny.isIso_iff_degree_eq_one {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIso f ↔ degree f = 1 := by
  rw [Hom.isIso_iff_isIso_toGrpHom, ← GroupScheme.isogenyOfDegree_one_iff]
  exact ⟨fun h ↦ (groupScheme_degree_eq_degree f (IsLocalRing.closedPoint K)).symm.trans
      (h.degree_eq (IsLocalRing.closedPoint K)),
    fun h ↦ h ▸ IsIsogeny.isogenyOfDegree hf⟩

/-- Every isomorphism of abelian varieties has degree `1`. -/
theorem degree_of_isIso (f : A ⟶ B) [IsIso f] : degree f = 1 :=
  (IsIsogeny.isIso_iff_degree_eq_one (isIsogeny_of_isIso f)).mp ‹_›

/-- The identity homomorphism of an abelian variety has degree `1`. -/
@[simp]
theorem degree_id (A : AbelianVariety K) : degree (𝟙 A) = 1 :=
  degree_of_isIso (𝟙 A)

/-- The pointwise inverse of the identity homomorphism of an abelian variety has degree `1`. -/
@[simp]
theorem degree_inv_id (A : AbelianVariety K) : degree (𝟙 A)⁻¹ = 1 := by
  have hsq : (𝟙 A)⁻¹ ≫ (𝟙 A)⁻¹ = 𝟙 A := by
    rw [← mulBy_one A, ← mulBy_neg, ← mulBy_mul]
    norm_num
  let : IsIso (𝟙 A)⁻¹ := IsIso.mk ⟨(𝟙 A)⁻¹, hsq, hsq⟩
  exact degree_of_isIso (𝟙 A)⁻¹

/-- Multiplication by `-1` on an abelian variety has degree `1` (`simp` normalizes `mulBy A (-1)`
to `(𝟙 A)⁻¹`, handled by `degree_inv_id`). -/
theorem degree_mulBy_neg_one (A : AbelianVariety K) : degree (mulBy A (-1)) = 1 := by
  simp

/-- The degree of isogenies of abelian varieties is multiplicative under composition. -/
theorem IsIsogeny.degree_comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    degree (f ≫ g) = degree f * degree g := by
  have : IsFinite (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).isFinite
  have : Flat (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).flat
  have : Surjective (Hom.toGrpHom f).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hf).surjective
  have : IsFinite (Hom.toGrpHom g).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hg).isFinite
  have : Flat (Hom.toGrpHom g).hom.hom.left := (IsIsogeny.groupSchemeIsIsogeny hg).flat
  rw [degree_def, degree_def, degree_def, Hom.toGrpHom_comp]
  exact GroupScheme.degree_comp (Hom.toGrpHom f) (Hom.toGrpHom g) (IsLocalRing.closedPoint K)

/-- The degree of an isogeny of abelian varieties is invariant under extension of the base field. -/
theorem IsIsogeny.degree_baseChange {f : A ⟶ B} (hf : IsIsogeny f)
    (L : Type u) [Field L] [Algebra K L] :
    degree (Hom.baseChange f L) = degree f := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have := hf.isFinite
  have := IsIsogeny.flat hf
  have hbc := hf.baseChange L
  have hp : IsFinite (((Over.pullback s).map (Hom.toOverHom f)).left) :=
    MorphismProperty.overPullbackMap (P := @IsFinite) _ _ hf.isFinite
  have hp_flat : Flat (((Over.pullback s).map (Hom.toOverHom f)).left) :=
    MorphismProperty.overPullbackMap (P := @Flat) _ _ (IsIsogeny.flat hf)
  rw [← IsIsogeny.finrank_toSchemeHom hbc (B.baseChange L).zeroPoint, Hom.toSchemeHom_baseChange]
  simp only [Over.comp_left, Over.eqToHom_left]
  rw [Scheme.Hom.finrank_comp_left_of_isIso]
  set y₀ := eqToHom (baseChange_toScheme B L) (B.baseChange L).zeroPoint
  have hy : (B.baseChange L).zeroPoint = eqToHom (baseChange_toScheme B L).symm y₀ := by
    simp [y₀]
  rw [hy, Scheme.Hom.finrank_comp_right_of_isIso]
  have hpb := (Over.isPullback_pullback_map_left s (Hom.toOverHom f)).flip
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb, IsIsogeny.finrank_toSchemeHom hf]

/-- The **factorisation dual** `IsIsogeny.dual hf : B ⟶ A` of an isogeny `f : A ⟶ B` of abelian
varieties: the unique homomorphism satisfying `f ≫ IsIsogeny.dual hf = mulBy A (degree f)` (and
also `IsIsogeny.dual hf ≫ f = mulBy B (degree f)`), transported from
`GroupScheme.factorisationDual`. -/
noncomputable def IsIsogeny.dual {f : A ⟶ B} (hf : IsIsogeny f) : B ⟶ A :=
  Hom.ofCommGrpHom (GroupScheme.factorisationDual (Hom.toCommGrpHom f)
    (Hom.toGrpHom_def f ▸ IsIsogeny.isogenyOfDegree hf))

/-- Defining equation of `IsIsogeny.dual` via `GroupScheme.factorisationDual`. -/
theorem IsIsogeny.dual_def {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIsogeny.dual hf = Hom.ofCommGrpHom (GroupScheme.factorisationDual (Hom.toCommGrpHom f)
      (Hom.toGrpHom_def f ▸ IsIsogeny.isogenyOfDegree hf)) := by
  rw [IsIsogeny.dual]

@[simp]
theorem IsIsogeny.toCommGrpHom_dual {f : A ⟶ B} (hf : IsIsogeny f) :
    Hom.toCommGrpHom (IsIsogeny.dual hf) =
      GroupScheme.factorisationDual (Hom.toCommGrpHom f)
        (Hom.toGrpHom_def f ▸ IsIsogeny.isogenyOfDegree hf) := by
  rw [dual_def, Hom.toCommGrpHom_ofCommGrpHom]

/-- Composing an isogeny `f : A ⟶ B` with its factorisation dual `IsIsogeny.dual hf : B ⟶ A`
yields multiplication by `degree f` on `A`. -/
@[reassoc (attr := simp)]
theorem IsIsogeny.comp_dual {f : A ⟶ B} (hf : IsIsogeny f) :
    f ≫ IsIsogeny.dual hf = mulBy A (degree f) := by
  apply Hom.toCommGrpHom_injective
  rw [Hom.toCommGrpHom_comp, toCommGrpHom_dual, Hom.toCommGrpHom_mulBy, Int.cast_natCast]
  exact GroupScheme.comp_factorisationDual (Hom.toCommGrpHom f) _

/-- Composing the factorisation dual `IsIsogeny.dual hf : B ⟶ A` with `f : A ⟶ B` yields
multiplication by `degree f` on `B`. -/
@[reassoc (attr := simp)]
theorem IsIsogeny.dual_comp {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIsogeny.dual hf ≫ f = mulBy B (degree f) := by
  apply Hom.toCommGrpHom_injective
  rw [Hom.toCommGrpHom_comp, toCommGrpHom_dual, Hom.toCommGrpHom_mulBy, Int.cast_natCast]
  exact GroupScheme.factorisationDual_comp (Hom.toCommGrpHom f) _

/-- Uniqueness characterization of the factorisation dual: a homomorphism `g : B ⟶ A` equals
`IsIsogeny.dual hf` if and only if `f ≫ g = mulBy A (degree f)`. -/
theorem IsIsogeny.eq_dual_iff {f : A ⟶ B} (hf : IsIsogeny f) {g : B ⟶ A} :
    g = IsIsogeny.dual hf ↔ f ≫ g = mulBy A (degree f) := by
  refine ⟨fun h ↦ h ▸ IsIsogeny.comp_dual hf, fun h ↦ Hom.toCommGrpHom_injective ?_⟩
  rw [toCommGrpHom_dual]
  refine GroupScheme.eq_factorisationDual (Hom.toCommGrpHom f) _ (Hom.toCommGrpHom g) ?_
  have h' := congrArg Hom.toCommGrpHom h
  rwa [Hom.toCommGrpHom_comp, Hom.toCommGrpHom_mulBy, Int.cast_natCast] at h'

/-- Contravariance of the factorisation dual under composition of isogenies. -/
theorem IsIsogeny.dual_comp_eq {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    IsIsogeny.dual (hf.comp hg) = IsIsogeny.dual hg ≫ IsIsogeny.dual hf := by
  refine ((IsIsogeny.eq_dual_iff (hf.comp hg)).mpr ?_).symm
  rw [Category.assoc, IsIsogeny.comp_dual_assoc, ← Category.assoc, ← mulBy_comp, Category.assoc,
    IsIsogeny.comp_dual, ← mulBy_mul, IsIsogeny.degree_comp hf hg, Nat.cast_mul, mul_comm]

/-- Formation of the factorisation dual commutes with base change along any field extension
`K → L`. -/
theorem IsIsogeny.baseChange_dual {f : A ⟶ B} (hf : IsIsogeny f)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.baseChange (IsIsogeny.dual hf) L = IsIsogeny.dual (hf.baseChange L) := by
  refine (IsIsogeny.eq_dual_iff (hf.baseChange L)).mpr ?_
  rw [← Hom.baseChange_comp, IsIsogeny.comp_dual, baseChange_mulBy,
    IsIsogeny.degree_baseChange hf L]

/-- If multiplication by `degree f` on `B` is finite, then the factorisation dual
`IsIsogeny.dual hf : B ⟶ A` is itself an isogeny. -/
theorem IsIsogeny.isIsogeny_dual_of_isFinite_mulBy {f : A ⟶ B} (hf : IsIsogeny f)
    [IsFinite (Hom.toSchemeHom (mulBy B (degree f)))] :
    IsIsogeny (IsIsogeny.dual hf) := by
  rw [isIsogeny_iff_isFinite_and_dim_eq]
  have hcomp : IsFinite (Hom.toSchemeHom (IsIsogeny.dual hf) ≫ Hom.toSchemeHom f) := by
    rw [← Hom.toSchemeHom_comp, IsIsogeny.dual_comp]
    infer_instance
  exact ⟨IsFinite.of_comp (Hom.toSchemeHom (IsIsogeny.dual hf)) (Hom.toSchemeHom f),
    (IsIsogeny.dim_eq hf).symm⟩

/-- If `[degree f]_B` is finite and `[degree f]_A` has degree `degree f * k`, then
`IsIsogeny.dual hf` has degree `k`. -/
theorem IsIsogeny.degree_dual_of_isFinite_mulBy {f : A ⟶ B} (hf : IsIsogeny f) {k : ℕ}
    [IsFinite (Hom.toSchemeHom (mulBy B (degree f)))]
    (hdeg : degree (mulBy A (degree f)) = degree f * k) :
    degree (IsIsogeny.dual hf) = k := by
  have hdual : IsIsogeny (IsIsogeny.dual hf) := IsIsogeny.isIsogeny_dual_of_isFinite_mulBy hf
  have hmul : degree f * degree (IsIsogeny.dual hf) = degree f * k := by
    rw [← IsIsogeny.degree_comp hf hdual, IsIsogeny.comp_dual, hdeg]
  exact Nat.eq_of_mul_eq_mul_left (IsIsogeny.degree_pos hf) hmul

end DegreeAndDual

/-! ### Elliptic curve specializations and `[Nontrivial]` witnesses -/

section EllipticCurves

private lemma toSchemeHom_mulBy_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] (n : ℤ) :
    Hom.toSchemeHom (mulBy W.toAbelianVariety n) =
      eqToHom W.toAbelianVariety_toScheme ≫ W.projModelMulBy n ≫
        eqToHom W.toAbelianVariety_toScheme.symm := by
  have hover : Hom.toOverHom (mulBy W.toAbelianVariety n) ≫ eqToHom W.toAbelianVariety_toOver =
      eqToHom W.toAbelianVariety_toOver ≫ 𝟙 (Over.mk W.projModelOver) ^ n := by
    rw [mulBy_eq_zpow, toOverHom_id_zpow, GrpObj.zpow_comp, GrpObj.comp_zpow, Category.id_comp,
      Category.comp_id]
  have hover' : Hom.toOverHom (mulBy W.toAbelianVariety n) =
      eqToHom W.toAbelianVariety_toOver ≫ (𝟙 (Over.mk W.projModelOver) ^ n) ≫
        eqToHom W.toAbelianVariety_toOver.symm := by
    rw [← Category.assoc, ← hover, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hproj : (𝟙 (Over.mk W.projModelOver) ^ n).left = W.projModelMulBy n := by
    simpa using (W.comp_projModelMulBy (𝟙 (Over.mk W.projModelOver)) n).symm
  have hleft := congrArg Over.Hom.left hover'
  simp only [Over.comp_left, Over.eqToHom_left, hproj] at hleft
  exact hleft

/-- On the abelian variety attached to an elliptic Weierstrass curve `W` over `K`, multiplication
by any nonzero integer `n ≠ 0` is an isogeny. -/
theorem isIsogeny_mulBy_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] {n : ℤ}
    (hn : n ≠ 0) : IsIsogeny (mulBy W.toAbelianVariety n) := by
  have : NeZero n := ⟨hn⟩
  rw [isIsogeny_iff_isFinite_and_dim_eq]
  refine ⟨?_, rfl⟩
  rw [toSchemeHom_mulBy_toAbelianVariety]
  infer_instance

/-- On the abelian variety attached to an elliptic Weierstrass curve `W` over `K`, multiplication
by any nonzero integer `n ≠ 0` has degree `n.natAbs ^ 2`. -/
@[simp]
theorem degree_mulBy_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] {n : ℤ}
    (hn : n ≠ 0) : degree (mulBy W.toAbelianVariety n) = n.natAbs ^ 2 := by
  have : NeZero n := ⟨hn⟩
  have hiso : IsIsogeny (mulBy W.toAbelianVariety n) := isIsogeny_mulBy_toAbelianVariety W hn
  rw [← IsIsogeny.finrank_toSchemeHom hiso W.toAbelianVariety.zeroPoint,
    toSchemeHom_mulBy_toAbelianVariety,
    Scheme.Hom.finrank_comp_left_of_isIso]
  set y₀ := eqToHom W.toAbelianVariety_toScheme W.toAbelianVariety.zeroPoint
  have hy : W.toAbelianVariety.zeroPoint = eqToHom W.toAbelianVariety_toScheme.symm y₀ := by
    simp [y₀]
  rw [hy, Scheme.Hom.finrank_comp_right_of_isIso, W.finrank_projModelMulBy n]

/-- Multiplication by any nonzero integer `n ≠ 0` on an elliptic abelian variety is equal to its
own factorisation dual. -/
theorem dual_mulBy_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] {n : ℤ}
    (hn : n ≠ 0) :
    IsIsogeny.dual (isIsogeny_mulBy_toAbelianVariety W hn) = mulBy W.toAbelianVariety n := by
  refine ((IsIsogeny.eq_dual_iff (isIsogeny_mulBy_toAbelianVariety W hn)).mpr ?_).symm
  rw [degree_mulBy_toAbelianVariety W hn, ← mulBy_mul]
  congr 1
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, sq]

/-- For any isogeny `f : E ⟶ E'` between elliptic abelian varieties over `K`, the factorisation
dual `IsIsogeny.dual hf : E' ⟶ E` is again an isogeny. -/
theorem isIsogeny_dual_toAbelianVariety {W W' : WeierstrassCurve K}
    [W.IsElliptic] [W'.IsElliptic] {f : W.toAbelianVariety ⟶ W'.toAbelianVariety}
    (hf : IsIsogeny f) : IsIsogeny (IsIsogeny.dual hf) := by
  have hd : (degree f : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
  have : IsFinite (Hom.toSchemeHom (mulBy W'.toAbelianVariety (degree f))) :=
    (isIsogeny_mulBy_toAbelianVariety W' hd).isFinite
  exact IsIsogeny.isIsogeny_dual_of_isFinite_mulBy hf

/-- For any isogeny `f : E ⟶ E'` between elliptic abelian varieties over `K`, the factorisation
dual `IsIsogeny.dual hf` has the same degree as `f`. -/
theorem degree_dual_toAbelianVariety {W W' : WeierstrassCurve K}
    [W.IsElliptic] [W'.IsElliptic] {f : W.toAbelianVariety ⟶ W'.toAbelianVariety}
    (hf : IsIsogeny f) : degree (IsIsogeny.dual hf) = degree f := by
  have hd : (degree f : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
  have : IsFinite (Hom.toSchemeHom (mulBy W'.toAbelianVariety (degree f))) :=
    (isIsogeny_mulBy_toAbelianVariety W' hd).isFinite
  refine IsIsogeny.degree_dual_of_isFinite_mulBy hf ?_
  rw [degree_mulBy_toAbelianVariety W hd, Int.natAbs_natCast, sq]

/-- Double duality for isogenies of elliptic abelian varieties: the factorisation dual of
`IsIsogeny.dual hf` recovers `f`. -/
@[simp]
theorem dual_dual_toAbelianVariety {W W' : WeierstrassCurve K}
    [W.IsElliptic] [W'.IsElliptic] {f : W.toAbelianVariety ⟶ W'.toAbelianVariety}
    (hf : IsIsogeny f) : IsIsogeny.dual (isIsogeny_dual_toAbelianVariety hf) = f := by
  refine ((IsIsogeny.eq_dual_iff (isIsogeny_dual_toAbelianVariety hf)).mpr ?_).symm
  rw [degree_dual_toAbelianVariety hf, IsIsogeny.dual_comp]

/-- Domain-authentic non-vacuity and non-tautology witness over `ℚ`: on the `1`-dimensional
abelian variety `E` of the elliptic curve $Y^2 = X^3 - X$ over `ℚ`, `[2]_E` is an isogeny of degree
`4` that is not an isomorphism, while `[0]_E` is a homomorphism that is not an isogeny. -/
theorem exists_elliptic_rat_isogeny_degree_four_and_not_isIsogeny_zero :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      IsIsogeny (mulBy E 2) ∧ degree (mulBy E 2) = 4 ∧ ¬ IsIso (mulBy E 2) ∧
      ¬ IsIsogeny (mulBy E 0) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hdim : E.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW
  have hiso2 : IsIsogeny (mulBy E 2) :=
    @isIsogeny_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
  have hdeg2 : degree (mulBy E 2) = 4 := by
    have h := @degree_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
    simp only [E]
    exact h
  have hnotIso : ¬ IsIso (mulBy E 2) := by
    rw [IsIsogeny.isIso_iff_degree_eq_one hiso2, hdeg2]
    decide
  have hnotIsog0 : ¬ IsIsogeny (mulBy E 0) := by
    rw [isIsogeny_mulBy_zero_iff, hdim]
    exact one_ne_zero
  exact ⟨E, hdim, hiso2, hdeg2, hnotIso, hnotIsog0⟩

end EllipticCurves

end

end PaperLib.AlgebraicGeometry.AbelianVariety

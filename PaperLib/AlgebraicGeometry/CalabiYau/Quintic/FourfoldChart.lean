module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

import PaperLib.AlgebraicGeometry.Threefold.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# Algebraic Fourfold Class Hierarchy and Smooth Fermat Quintic Charts

This module develops the scheme-theoretic fourfold hierarchy and smooth affine Fermat quintic
hypersurface charts over commutative rings and fields:

1. **Algebraic fourfold class hierarchy and structural invariants**:
   we introduce `Scheme.IsFourfoldOver` and its smooth, proper, and projective refinements over a
   field `K`, establish Noetherianity, nontriviality, specialization coheight bounds, relative
   dimension-`4` smoothness, regularity, and isomorphism invariance over `Spec K`.
2. **Standard fourfold models and exclusions**:
   we define `affineFourSpace` (`𝔸⁴_K`) and `projectiveFourSpace` (`ℙ⁴_K`), prove that `ℙ⁴_K` is
   a smooth projective fourfold while `𝔸⁴_K` is a smooth non-proper fourfold, and rule out
   `Spec K` and `ℙⁿ_K` (`n ≠ 4`) by Krull dimension.
3. **Smooth affine Fermat quintic hypersurface charts**:
   we define `fermatQuinticHomogPoly`, `fermatQuinticChartPoly`, `fermatQuinticChartRing`,
   `fermatQuinticChartScheme`, and `fermatQuinticChartToSpec`, prove the polynomial Euler identity,
   Jacobian unit-ideal generation, and relative-dimension-`3` smoothness of
   `fermatQuinticChartToSpec R` whenever `IsUnit (5 : R)` (together with characteristic-`5`
   Jacobian vanishing and the `[Nontrivial]` Jacobian proper-ideal sharpness witness).

## Main declarations

- `AlgebraicGeometry.Scheme.IsFourfoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothFourfoldOver`,
  `AlgebraicGeometry.Scheme.IsProperFourfoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProperFourfoldOver`,
  `AlgebraicGeometry.Scheme.IsProjectiveFourfoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProjectiveFourfoldOver`,
  `AlgebraicGeometry.affineFourSpace`,
  `AlgebraicGeometry.projectiveFourSpace`,
  `AlgebraicGeometry.fermatQuinticHomogPoly`,
  `AlgebraicGeometry.fermatQuinticChartPoly`,
  `AlgebraicGeometry.fermatQuinticChartRing`,
  `AlgebraicGeometry.fermatQuinticChartScheme`,
  `AlgebraicGeometry.fermatQuinticChartToSpec`,
  `AlgebraicGeometry.smoothOfRelativeDimension_fermatQuinticChartToSpec`,
  `AlgebraicGeometry.span_insert_pderiv_fermatQuinticChartPoly_ne_top_of_five_eq_zero`.

## References

* D Yang Eng, *Geometric priors for single-patch neural Calabi--Yau metrics on the quintic: a
  conservative fixed-$ψ$ Ablation study*, arXiv:2610.35920 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open CategoryTheory Opposite Order TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

section FourfoldClasses

/-- An algebraic fourfold over a field `K` is an integral scheme `X` that is separated, locally of
finite type, and quasi-compact over `Spec K` of topological Krull dimension `4`. -/
class IsFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends IsIntegral X, IsSeparated (X ↘ Spec (.of K)),
      LocallyOfFiniteType (X ↘ Spec (.of K)), QuasiCompact (X ↘ Spec (.of K)) where
  /-- Exact topological Krull dimension `dim X = 4`. -/
  topologicalKrullDim_eq_four : topologicalKrullDim X = 4

/-- A smooth algebraic fourfold over a field `K` is an algebraic fourfold `X` over `K` whose
structure morphism `X ↘ Spec K` is smooth. -/
class IsSmoothFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends X.IsFourfoldOver K, Smooth (X ↘ Spec (.of K))

/-- A proper algebraic fourfold over a field `K` is an algebraic fourfold `X` over `K` whose
structure morphism `X ↘ Spec K` is proper. -/
class IsProperFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends X.IsFourfoldOver K, IsProper (X ↘ Spec (.of K))

/-- A smooth proper algebraic fourfold over a field `K` is a smooth fourfold `X` over `K` whose
structure morphism `X ↘ Spec K` is proper. -/
class IsSmoothProperFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsSmoothFourfoldOver K, IsProper (X ↘ Spec (.of K))

/-- Every smooth proper fourfold over `K` is a proper fourfold over `K`. -/
instance IsSmoothProperFourfoldOver.toIsProperFourfoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProperFourfoldOver K instK X instO] : @IsProperFourfoldOver K instK X instO :=
  let := instK
  let := instO
  {}

/-- A projective algebraic fourfold over a field `K` is an algebraic fourfold `X` over `K` that is
projective over `K`. -/
class IsProjectiveFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsFourfoldOver K, X.IsProjectiveOver K

/-- Every projective fourfold over `K` is a proper fourfold over `K`. -/
instance IsProjectiveFourfoldOver.toIsProperFourfoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsProjectiveFourfoldOver K instK X instO] : @IsProperFourfoldOver K instK X instO :=
  let := instK
  let := instO
  {}

/-- A smooth projective algebraic fourfold over a field `K` is a smooth fourfold `X` over `K` that
is projective over `K`. -/
class IsSmoothProjectiveFourfoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsSmoothFourfoldOver K, X.IsProjectiveOver K

/-- Every smooth projective fourfold over `K` is a smooth proper fourfold over `K`. -/
instance IsSmoothProjectiveFourfoldOver.toIsSmoothProperFourfoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProjectiveFourfoldOver K instK X instO] :
    @IsSmoothProperFourfoldOver K instK X instO :=
  let := instK
  let := instO
  {}

/-- Every smooth projective fourfold over `K` is a projective fourfold over `K`. -/
instance IsSmoothProjectiveFourfoldOver.toIsProjectiveFourfoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProjectiveFourfoldOver K instK X instO] :
    @IsProjectiveFourfoldOver K instK X instO :=
  let := instK
  let := instO
  {}

/-- Unfolding characterization of `Scheme.IsFourfoldOver`. -/
@[grind =] theorem isFourfoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsFourfoldOver K ↔
      IsIntegral X ∧ IsSeparated (X ↘ Spec (.of K)) ∧
        LocallyOfFiniteType (X ↘ Spec (.of K)) ∧ QuasiCompact (X ↘ Spec (.of K)) ∧
        topologicalKrullDim X = 4 :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsSeparated, h.toLocallyOfFiniteType, h.toQuasiCompact,
      h.topologicalKrullDim_eq_four⟩,
    fun ⟨_, _, _, _, hdim⟩ ↦ { topologicalKrullDim_eq_four := hdim }⟩

/-- Unfolding characterization of `Scheme.IsSmoothFourfoldOver`. -/
@[grind =] theorem isSmoothFourfoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothFourfoldOver K ↔ X.IsFourfoldOver K ∧ Smooth (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsFourfoldOver, h.toSmooth⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `Scheme.IsProperFourfoldOver`. -/
@[grind =] theorem isProperFourfoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsProperFourfoldOver K ↔ X.IsFourfoldOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsFourfoldOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `Scheme.IsSmoothProperFourfoldOver`. -/
@[grind =] theorem isSmoothProperFourfoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothProperFourfoldOver K ↔ X.IsSmoothFourfoldOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsSmoothFourfoldOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `Scheme.IsProjectiveFourfoldOver`. -/
@[grind =] theorem isProjectiveFourfoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsProjectiveFourfoldOver K ↔ X.IsFourfoldOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsFourfoldOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `Scheme.IsSmoothProjectiveFourfoldOver`. -/
@[grind =] theorem isSmoothProjectiveFourfoldOver_iff (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] :
    X.IsSmoothProjectiveFourfoldOver K ↔ X.IsSmoothFourfoldOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsSmoothFourfoldOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Construct `X.IsProperFourfoldOver K` from integrality, properness, and `dim X = 4`. -/
theorem IsProperFourfoldOver.of_isProper (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X = 4) : X.IsProperFourfoldOver K where
  topologicalKrullDim_eq_four := hdim

/-- Every projective fourfold over `K` admits a closed immersion into `projectiveSpace K N`. -/
theorem IsProjectiveFourfoldOver.exists_closedImmersion_projectiveSpace (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveFourfoldOver K] :
    ∃ (N : ℕ) (i : X ⟶ projectiveSpace K N),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of K)) :=
  (isProjectiveOver_iff_exists_closedImmersion_projectiveSpace K).mp inferInstance

end FourfoldClasses

section FourfoldStructuralAndIsoInvariance

/-- Every algebraic fourfold over a field `K` is a Noetherian scheme. -/
theorem IsFourfoldOver.isNoetherian (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsFourfoldOver K] : IsNoetherian X :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))

/-- Every algebraic fourfold over a field `K` has at least two distinct scheme points. -/
theorem IsFourfoldOver.nontrivial (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsFourfoldOver K] : Nontrivial X := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  have : DiscreteTopology X := Subsingleton.discreteTopology
  have hle : topologicalKrullDim X ≤ 0 := topologicalKrullDim_zero_of_discreteTopology X
  rw [IsFourfoldOver.topologicalKrullDim_eq_four (K := K)] at hle
  exact absurd hle (by decide)

/-- Every point of an algebraic fourfold over `K` has specialization coheight at most `4`. -/
theorem IsFourfoldOver.coheight_le_four (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsFourfoldOver K] (x : X) : Order.coheight x ≤ 4 :=
  WithBot.coe_le_coe.mp <| (TauCeti.coheight_le_topologicalKrullDim x).trans
    (IsFourfoldOver.topologicalKrullDim_eq_four (K := K)).le

/-- An algebraic fourfold over `K` never has topological Krull dimension `d` for `d ≠ 4`. -/
theorem IsFourfoldOver.topologicalKrullDim_ne_of_ne (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsFourfoldOver K] {d : WithBot ℕ∞} (hd : d ≠ 4) :
    topologicalKrullDim X ≠ d := by
  rw [IsFourfoldOver.topologicalKrullDim_eq_four (K := K)]; exact hd.symm

/-- Every smooth algebraic fourfold over `K` is smooth of relative dimension `4` over `Spec K`. -/
instance IsSmoothFourfoldOver.smoothOfRelativeDimension (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [h : X.IsSmoothFourfoldOver K] :
    SmoothOfRelativeDimension 4 (X ↘ Spec (.of K)) := by
  have : IsIntegral X := h.toIsIntegral
  exact TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (X ↘ Spec (.of K)) (IsFourfoldOver.topologicalKrullDim_eq_four (K := K))

/-- Every smooth algebraic fourfold over a field `K` is a regular scheme. -/
theorem IsSmoothFourfoldOver.isRegular (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSmoothFourfoldOver K] :
    TauCeti.AlgebraicGeometry.IsRegular X :=
  TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of K))

/-- Every closed point of a smooth algebraic fourfold over `K` has specialization coheight `4`. -/
theorem IsSmoothFourfoldOver.coheight_eq_four_of_isClosed (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothFourfoldOver K] {x : X}
    (hx : IsClosed {x}) : Order.coheight x = 4 :=
  TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) hx

/-- Equivalence of `IsFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsFourfoldOver K ↔ X.IsFourfoldOver K := by
  have hInt : IsIntegral X' ↔ IsIntegral X :=
    ⟨fun _ ↦ IsIntegral.of_isIso e.hom, fun _ ↦ IsIntegral.of_isIso e.inv⟩
  have hover : (X' ↘ Spec (.of K)) = e.hom ≫ (X ↘ Spec (.of K)) :=
    (comp_over e.hom (Spec (.of K))).symm
  have hLFT : LocallyOfFiniteType (e.hom ≫ (X ↘ Spec (.of K))) ↔
      LocallyOfFiniteType (X ↘ Spec (.of K)) :=
    ⟨fun _ ↦ by
        have h : LocallyOfFiniteType (e.inv ≫ e.hom ≫ (X ↘ Spec (.of K))) := inferInstance
        rwa [Iso.inv_hom_id_assoc] at h, fun _ ↦ inferInstance⟩
  have hQC : QuasiCompact (e.hom ≫ (X ↘ Spec (.of K))) ↔
      QuasiCompact (X ↘ Spec (.of K)) :=
    ⟨fun _ ↦ by
        have h : QuasiCompact (e.inv ≫ e.hom ≫ (X ↘ Spec (.of K))) := inferInstance
        rwa [Iso.inv_hom_id_assoc] at h, fun _ ↦ inferInstance⟩
  rw [isFourfoldOver_iff, isFourfoldOver_iff, hInt, hover,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) e.hom,
    hLFT, hQC, e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]

grind_pattern isFourfoldOver_iff_of_iso => e.hom, X'.IsFourfoldOver K
grind_pattern isFourfoldOver_iff_of_iso => e.hom, X.IsFourfoldOver K

/-- Equivalence of `IsSmoothFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothFourfoldOver K ↔ X.IsSmoothFourfoldOver K := by
  have hSmooth : Smooth (e.hom ≫ (X ↘ Spec (.of K))) ↔ Smooth (X ↘ Spec (.of K)) :=
    ⟨fun _ ↦ by
        have h : Smooth (e.inv ≫ e.hom ≫ (X ↘ Spec (.of K))) := inferInstance
        rwa [Iso.inv_hom_id_assoc] at h, fun _ ↦ inferInstance⟩
  rw [isSmoothFourfoldOver_iff, isSmoothFourfoldOver_iff, isFourfoldOver_iff_of_iso K e,
    ← comp_over e.hom (Spec (.of K)), hSmooth]

grind_pattern isSmoothFourfoldOver_iff_of_iso => e.hom, X'.IsSmoothFourfoldOver K
grind_pattern isSmoothFourfoldOver_iff_of_iso => e.hom, X.IsSmoothFourfoldOver K

/-- Equivalence of `IsProperFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isProperFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProperFourfoldOver K ↔ X.IsProperFourfoldOver K := by
  rw [isProperFourfoldOver_iff, isProperFourfoldOver_iff, isFourfoldOver_iff_of_iso K e,
    ← comp_over e.hom (Spec (.of K)),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom]

grind_pattern isProperFourfoldOver_iff_of_iso => e.hom, X'.IsProperFourfoldOver K
grind_pattern isProperFourfoldOver_iff_of_iso => e.hom, X.IsProperFourfoldOver K

/-- Equivalence of `IsSmoothProperFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothProperFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProperFourfoldOver K ↔ X.IsSmoothProperFourfoldOver K := by
  rw [isSmoothProperFourfoldOver_iff, isSmoothProperFourfoldOver_iff,
    isSmoothFourfoldOver_iff_of_iso K e, ← comp_over e.hom (Spec (.of K)),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom]

grind_pattern isSmoothProperFourfoldOver_iff_of_iso => e.hom, X'.IsSmoothProperFourfoldOver K
grind_pattern isSmoothProperFourfoldOver_iff_of_iso => e.hom, X.IsSmoothProperFourfoldOver K

/-- Equivalence of `IsProjectiveFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isProjectiveFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProjectiveFourfoldOver K ↔ X.IsProjectiveFourfoldOver K := by
  rw [isProjectiveFourfoldOver_iff, isProjectiveFourfoldOver_iff,
    isFourfoldOver_iff_of_iso K e, isProjectiveOver_iff_of_iso K e]

grind_pattern isProjectiveFourfoldOver_iff_of_iso => e.hom, X'.IsProjectiveFourfoldOver K
grind_pattern isProjectiveFourfoldOver_iff_of_iso => e.hom, X.IsProjectiveFourfoldOver K

/-- Equivalence of `IsSmoothProjectiveFourfoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothProjectiveFourfoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProjectiveFourfoldOver K ↔ X.IsSmoothProjectiveFourfoldOver K := by
  rw [isSmoothProjectiveFourfoldOver_iff, isSmoothProjectiveFourfoldOver_iff,
    isSmoothFourfoldOver_iff_of_iso K e, isProjectiveOver_iff_of_iso K e]

grind_pattern isSmoothProjectiveFourfoldOver_iff_of_iso =>
  e.hom, X'.IsSmoothProjectiveFourfoldOver K
grind_pattern isSmoothProjectiveFourfoldOver_iff_of_iso =>
  e.hom, X.IsSmoothProjectiveFourfoldOver K

end FourfoldStructuralAndIsoInvariance

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

section StandardFourfoldWitnesses

/-- Projective `4`-space `projectiveSpace K 4` is a smooth projective fourfold over `K`. -/
instance instIsSmoothProjectiveFourfoldOverProjectiveSpaceFour (K : Type u) [Field K] :
    (projectiveSpace K 4).IsSmoothProjectiveFourfoldOver K where
  topologicalKrullDim_eq_four := topologicalKrullDim_projectiveSpace K 4

/-- Affine `4`-space `𝔸⁴_K := 𝔸(ULift (Fin 4); Spec K)` over a field `K`. -/
noncomputable def affineFourSpace (K : Type u) [Field K] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 4); Spec (.of K))

/-- Definitional unfolding of `affineFourSpace K`. -/
theorem affineFourSpace_def (K : Type u) [Field K] :
    affineFourSpace K = 𝔸(ULift.{u} (Fin 4); Spec (.of K)) := rfl

/-- Canonical `Spec K`-scheme structure on `affineFourSpace K`. -/
noncomputable instance instOverAffineFourSpace (K : Type u) [Field K] :
    (affineFourSpace K).Over (Spec (.of K)) :=
  inferInstanceAs (𝔸(ULift.{u} (Fin 4); Spec (.of K)).Over (Spec (.of K)))

/-- Definitional unfolding of the structure morphism `affineFourSpace K ↘ Spec K`. -/
theorem over_affineFourSpace (K : Type u) [Field K] :
    (affineFourSpace K ↘ Spec (.of K)) = (𝔸(ULift.{u} (Fin 4); Spec (.of K)) ↘ Spec (.of K)) := rfl

/-- Affine `4`-space `affineFourSpace K` has topological Krull dimension `4`. -/
@[simp] theorem topologicalKrullDim_affineFourSpace (K : Type u) [Field K] :
    topologicalKrullDim (affineFourSpace K) = 4 := by
  rw [affineFourSpace_def]
  obtain ⟨q⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨p, -⟩ := (𝔸(ULift.{u} (Fin 4); Spec (.of K)) ↘ Spec (.of K)).surjective q
  have : Nonempty 𝔸(ULift.{u} (Fin 4); Spec (.of K)) := ⟨p⟩
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (𝔸(ULift.{u} (Fin 4); Spec (.of K)) ↘ Spec (.of K))

/-- Affine `4`-space `affineFourSpace K` is a smooth algebraic fourfold over `K`. -/
instance instIsSmoothFourfoldOverAffineFourSpace (K : Type u) [Field K] :
    (affineFourSpace K).IsSmoothFourfoldOver K := by
  change 𝔸(ULift.{u} (Fin 4); Spec (.of K)).IsSmoothFourfoldOver K
  exact { topologicalKrullDim_eq_four := topologicalKrullDim_affineFourSpace K }

/-- Affine `4`-space `affineFourSpace K` has at least two distinct scheme points. -/
instance instNontrivialAffineFourSpace (K : Type u) [Field K] :
    Nontrivial (affineFourSpace K) := Scheme.IsFourfoldOver.nontrivial K

/-- Affine `4`-space `affineFourSpace K` is a regular scheme. -/
instance instIsRegularAffineFourSpace (K : Type u) [Field K] :
    TauCeti.AlgebraicGeometry.IsRegular (affineFourSpace K) :=
  Scheme.IsSmoothFourfoldOver.isRegular K

/-- Affine `4`-space `affineFourSpace K` is a Noetherian scheme. -/
instance instIsNoetherianAffineFourSpace (K : Type u) [Field K] :
    IsNoetherian (affineFourSpace K) := Scheme.IsFourfoldOver.isNoetherian K

/-- The structure morphism `affineFourSpace K ↘ Spec K` is not proper over `K`. -/
theorem not_isProper_over_affineFourSpace (K : Type u) [Field K] :
    ¬ IsProper (affineFourSpace K ↘ Spec (.of K)) := by
  rw [over_affineFourSpace]; intro hProper
  have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have : Nonempty (ULift.{u} (Fin 4)) := ⟨ULift.up 0⟩
  have : IsFinite (𝔸(ULift.{u} (Fin 4); Spec (.of K)) ↘ Spec (.of K)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hProper, inferInstance⟩
  exact AffineSpace.not_isIntegralHom (Spec (.of K)) (n := ULift.{u} (Fin 4)) inferInstance

/-- Affine `4`-space `affineFourSpace K` is not a proper fourfold over `K`. -/
theorem not_isProperFourfoldOver_affineFourSpace (K : Type u) [Field K] :
    ¬ (affineFourSpace K).IsProperFourfoldOver K := fun h ↦
  not_isProper_over_affineFourSpace K h.toIsProper

/-- Affine `4`-space `affineFourSpace K` is not a smooth proper fourfold over `K`. -/
theorem not_isSmoothProperFourfoldOver_affineFourSpace (K : Type u) [Field K] :
    ¬ (affineFourSpace K).IsSmoothProperFourfoldOver K := fun h ↦
  not_isProper_over_affineFourSpace K h.toIsProper

/-- Affine `4`-space `affineFourSpace K` is not a projective fourfold over `K`. -/
theorem not_isProjectiveFourfoldOver_affineFourSpace (K : Type u) [Field K] :
    ¬ (affineFourSpace K).IsProjectiveFourfoldOver K := fun h ↦ by
  have := h; exact not_isProperFourfoldOver_affineFourSpace K inferInstance

/-- Affine `4`-space `affineFourSpace K` is not a smooth projective fourfold over `K`. -/
theorem not_isSmoothProjectiveFourfoldOver_affineFourSpace (K : Type u) [Field K] :
    ¬ (affineFourSpace K).IsSmoothProjectiveFourfoldOver K := fun h ↦ by
  have := h; exact not_isProjectiveFourfoldOver_affineFourSpace K inferInstance

/-- Projective `4`-space `ℙ⁴_K := projectiveSpace K 4` over a field `K`. -/
noncomputable def projectiveFourSpace (K : Type u) [Field K] : Scheme.{u} := projectiveSpace K 4

/-- Definitional unfolding of `projectiveFourSpace K`. -/
theorem projectiveFourSpace_def (K : Type u) [Field K] :
    projectiveFourSpace K = projectiveSpace K 4 := rfl

/-- Canonical `Spec K`-scheme structure on `projectiveFourSpace K`. -/
noncomputable instance instOverProjectiveFourSpace (K : Type u) [Field K] :
    (projectiveFourSpace K).Over (Spec (.of K)) :=
  inferInstanceAs ((projectiveSpace K 4).Over (Spec (.of K)))

/-- Definitional unfolding of the structure morphism `projectiveFourSpace K ↘ Spec K`. -/
theorem over_projectiveFourSpace (K : Type u) [Field K] :
    (projectiveFourSpace K ↘ Spec (.of K)) = (projectiveSpace K 4 ↘ Spec (.of K)) := rfl

/-- Projective `4`-space `projectiveFourSpace K` has topological Krull dimension `4`. -/
@[simp] theorem topologicalKrullDim_projectiveFourSpace (K : Type u) [Field K] :
    topologicalKrullDim (projectiveFourSpace K) = 4 := topologicalKrullDim_projectiveSpace K 4

/-- Projective `4`-space `projectiveFourSpace K` is an integral scheme. -/
instance instIsIntegralProjectiveFourSpace (K : Type u) [Field K] :
    IsIntegral (projectiveFourSpace K) := inferInstanceAs (IsIntegral (projectiveSpace K 4))

/-- Projective `4`-space `projectiveFourSpace K` is a Noetherian scheme. -/
instance instIsNoetherianProjectiveFourSpace (K : Type u) [Field K] :
    IsNoetherian (projectiveFourSpace K) := inferInstanceAs (IsNoetherian (projectiveSpace K 4))

/-- Projective `4`-space `projectiveFourSpace K` has at least two distinct scheme points. -/
instance instNontrivialProjectiveFourSpace (K : Type u) [Field K] :
    Nontrivial (projectiveFourSpace K) := inferInstanceAs (Nontrivial (projectiveSpace K 4))

/-- Projective `4`-space `projectiveFourSpace K` is a regular scheme. -/
instance instIsRegularProjectiveFourSpace (K : Type u) [Field K] :
    TauCeti.AlgebraicGeometry.IsRegular (projectiveFourSpace K) :=
  inferInstanceAs (TauCeti.AlgebraicGeometry.IsRegular (projectiveSpace K 4))

/-- Projective `4`-space `projectiveFourSpace K` is projective over `K`. -/
instance instIsProjectiveOverProjectiveFourSpace (K : Type u) [Field K] :
    (projectiveFourSpace K).IsProjectiveOver K :=
  inferInstanceAs ((projectiveSpace K 4).IsProjectiveOver K)

/-- Projective `4`-space `projectiveFourSpace K` is a smooth projective fourfold over `K`. -/
instance instIsSmoothProjectiveFourfoldOverProjectiveFourSpace (K : Type u) [Field K] :
    (projectiveFourSpace K).IsSmoothProjectiveFourfoldOver K :=
  inferInstanceAs ((projectiveSpace K 4).IsSmoothProjectiveFourfoldOver K)

/-- `Spec K` has topological Krull dimension `0 ≠ 4`, hence is never an algebraic fourfold. -/
theorem not_isFourfoldOver_spec_field (K : Type u) [Field K] [(Spec (.of K)).Over (Spec (.of K))] :
    ¬ (Spec (.of K)).IsFourfoldOver K := fun h ↦ by
  have hdim : topologicalKrullDim (Spec (.of K)) = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K).trans (ringKrullDim_eq_zero_of_field K)
  rw [h.topologicalKrullDim_eq_four] at hdim; exact absurd hdim (by decide)

/-- Projective `n`-space `projectiveSpace K n` is not an algebraic fourfold when `n ≠ 4`. -/
theorem not_isFourfoldOver_projectiveSpace_of_ne (K : Type u) [Field K] {n : ℕ} (hn : n ≠ 4) :
    ¬ (projectiveSpace K n).IsFourfoldOver K := fun h ↦ by
  have hdim := topologicalKrullDim_projectiveSpace K n
  rw [h.topologicalKrullDim_eq_four] at hdim; exact hn (by exact_mod_cast hdim.symm)

/-- Projective `1`-space `projectiveSpace K 1` (`ℙ¹_K`) is not an algebraic fourfold over `K`. -/
theorem not_isFourfoldOver_projectiveSpace_one (K : Type u) [Field K] :
    ¬ (projectiveSpace K 1).IsFourfoldOver K :=
  not_isFourfoldOver_projectiveSpace_of_ne K (n := 1) (by decide)

/-- Projective `2`-space `projectiveSpace K 2` (`ℙ²_K`) is not an algebraic fourfold over `K`. -/
theorem not_isFourfoldOver_projectiveSpace_two (K : Type u) [Field K] :
    ¬ (projectiveSpace K 2).IsFourfoldOver K :=
  not_isFourfoldOver_projectiveSpace_of_ne K (n := 2) (by decide)

/-- Projective `3`-space `projectiveSpace K 3` (`ℙ³_K`) is not an algebraic fourfold over `K`. -/
theorem not_isFourfoldOver_projectiveSpace_three (K : Type u) [Field K] :
    ¬ (projectiveSpace K 3).IsFourfoldOver K :=
  not_isFourfoldOver_projectiveSpace_of_ne K (n := 3) (by decide)

end StandardFourfoldWitnesses

section FermatQuinticHypersurface

variable (R : Type u) [CommRing R]

/-- The homogeneous Fermat quintic polynomial
`F₅(X₀, …, X₄) = ∑_{i = 0}^4 Xᵢ⁵ ∈ R[X₀, X₁, X₂, X₃, X₄]`. -/
noncomputable def fermatQuinticHomogPoly : MvPolynomial (Fin 5) R :=
  ∑ i : Fin 5, (MvPolynomial.X i) ^ 5

/-- Definitional unfolding of `fermatQuinticHomogPoly R`. -/
theorem fermatQuinticHomogPoly_def :
    fermatQuinticHomogPoly R = ∑ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) R) ^ 5 := rfl

/-- Explicit five-term expansion of `fermatQuinticHomogPoly R`. -/
theorem fermatQuinticHomogPoly_eq :
    fermatQuinticHomogPoly R =
      (MvPolynomial.X 0) ^ 5 + (MvPolynomial.X 1) ^ 5 + (MvPolynomial.X 2) ^ 5 +
        (MvPolynomial.X 3) ^ 5 + (MvPolynomial.X 4) ^ 5 := by
  rw [fermatQuinticHomogPoly_def, Fin.sum_univ_five]

/-- The homogeneous Fermat quintic polynomial is homogeneous of degree `5`. -/
theorem isHomogeneous_fermatQuinticHomogPoly :
    (fermatQuinticHomogPoly R).IsHomogeneous 5 := by
  rw [fermatQuinticHomogPoly_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ (MvPolynomial.isHomogeneous_X R i).pow 5

/-- The `i`-th partial derivative of `fermatQuinticHomogPoly R` is `5 Xᵢ⁴`. -/
@[simp, grind =] theorem pderiv_fermatQuinticHomogPoly (i : Fin 5) :
    MvPolynomial.pderiv i (fermatQuinticHomogPoly R) = 5 * (MvPolynomial.X i) ^ 4 := by
  classical
  rw [fermatQuinticHomogPoly_def, map_sum]
  have hterm (j : Fin 5) :
      MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 5) R) ^ 5) =
        if j = i then 5 * (MvPolynomial.X i) ^ 4 else 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    split_ifs with hji
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  simp_rw [hterm]; simp

/-- The dehomogenized affine Fermat quintic chart polynomial
`f₅(Y₀, Y₁, Y₂, Y₃) = 1 + ∑_{j = 0}^3 Yⱼ⁵ ∈ R[Y₀, Y₁, Y₂, Y₃]`. -/
noncomputable def fermatQuinticChartPoly : MvPolynomial (Fin 4) R :=
  1 + ∑ j : Fin 4, (MvPolynomial.X j) ^ 5

/-- Definitional unfolding of `fermatQuinticChartPoly R`. -/
theorem fermatQuinticChartPoly_def :
    fermatQuinticChartPoly R =
      1 + ∑ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) R) ^ 5 := rfl

/-- Explicit expansion `1 + (Y₀⁵ + Y₁⁵ + Y₂⁵ + Y₃⁵)` of `fermatQuinticChartPoly R`. -/
theorem fermatQuinticChartPoly_eq :
    fermatQuinticChartPoly R =
      1 + ((MvPolynomial.X 0) ^ 5 + (MvPolynomial.X 1) ^ 5 +
        (MvPolynomial.X 2) ^ 5 + (MvPolynomial.X 3) ^ 5) := by
  rw [fermatQuinticChartPoly_def, Fin.sum_univ_four]

/-- The `j`-th partial derivative of `fermatQuinticChartPoly R` is `5 Yⱼ⁴`. -/
@[simp, grind =] theorem pderiv_fermatQuinticChartPoly (j : Fin 4) :
    MvPolynomial.pderiv j (fermatQuinticChartPoly R) = 5 * (MvPolynomial.X j) ^ 4 := by
  classical
  rw [fermatQuinticChartPoly_def, map_add, MvPolynomial.pderiv_one, zero_add, map_sum]
  have hterm (k : Fin 4) :
      MvPolynomial.pderiv j ((MvPolynomial.X k : MvPolynomial (Fin 4) R) ^ 5) =
        if k = j then 5 * (MvPolynomial.X j) ^ 4 else 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    split_ifs with hkj
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  simp_rw [hterm]; simp

/-- Polynomial Euler identity `5 * f₅ - ∑_{j = 0}^3 Yⱼ (∂f₅/∂Yⱼ) = 5`. -/
theorem five_mul_fermatQuinticChartPoly_sub_sum_pderiv :
    5 * fermatQuinticChartPoly R -
        ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (fermatQuinticChartPoly R) =
      5 := by
  simp_rw [pderiv_fermatQuinticChartPoly]; rw [fermatQuinticChartPoly_eq, Fin.sum_univ_four]; ring

/-- Whenever `u * 5 = 1` in `R`, subtracting `∑ⱼ (u • Yⱼ) (∂f₅/∂Yⱼ)` from `f₅` recovers `1`. -/
theorem fermatQuinticChartPoly_euler_sub {u : R} (hu : u * 5 = 1) :
    fermatQuinticChartPoly R -
        ∑ j : Fin 4,
          (MvPolynomial.C u * MvPolynomial.X j) *
            MvPolynomial.pderiv j (fermatQuinticChartPoly R) =
      1 := by
  simp_rw [pderiv_fermatQuinticChartPoly]; rw [fermatQuinticChartPoly_eq, Fin.sum_univ_four]
  have hu5 : MvPolynomial.C u * (5 : MvPolynomial (Fin 4) R) = 1 := by
    have h5 : (5 : MvPolynomial (Fin 4) R) = MvPolynomial.C 5 := by simp [map_ofNat]
    rw [h5, ← map_mul, hu, map_one]
  have hring :
      (1 : MvPolynomial (Fin 4) R) +
          (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 +
            MvPolynomial.X 2 ^ 5 + MvPolynomial.X 3 ^ 5) -
        (MvPolynomial.C u * MvPolynomial.X 0 * (5 * MvPolynomial.X 0 ^ 4) +
          MvPolynomial.C u * MvPolynomial.X 1 * (5 * MvPolynomial.X 1 ^ 4) +
          MvPolynomial.C u * MvPolynomial.X 2 * (5 * MvPolynomial.X 2 ^ 4) +
          MvPolynomial.C u * MvPolynomial.X 3 * (5 * MvPolynomial.X 3 ^ 4)) =
      1 + (1 - MvPolynomial.C u * 5) *
        (MvPolynomial.X 0 ^ 5 + MvPolynomial.X 1 ^ 5 +
          MvPolynomial.X 2 ^ 5 + MvPolynomial.X 3 ^ 5) := by ring
  rw [hring, hu5, sub_self, zero_mul, add_zero]

/-- **Jacobian nondegeneracy of the Fermat quintic chart.** Whenever `5` is a unit in `R`, `f₅`
and its four partial derivatives generate `⊤` in `R[Y₀, Y₁, Y₂, Y₃]`. -/
theorem span_insert_pderiv_fermatQuinticChartPoly_eq_top (h5 : IsUnit (5 : R)) :
    Ideal.span
      (insert (fermatQuinticChartPoly R)
        (Set.range fun j : Fin 4 ↦ MvPolynomial.pderiv j (fermatQuinticChartPoly R))) = ⊤ := by
  rcases h5 with ⟨u, hu⟩
  have hu' : (↑u⁻¹ : R) * 5 = 1 := by rw [← hu]; exact u.inv_val
  rw [Ideal.eq_top_iff_one, ← fermatQuinticChartPoly_euler_sub R hu']
  refine Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) ?_
  exact Ideal.sum_mem _ fun j _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

/-- In characteristic `5` (`(5 : R) = 0`), every partial derivative of `f₅` vanishes. -/
theorem pderiv_fermatQuinticChartPoly_eq_zero_of_five_eq_zero (h5 : (5 : R) = 0) (j : Fin 4) :
    MvPolynomial.pderiv j (fermatQuinticChartPoly R) = 0 := by
  rw [pderiv_fermatQuinticChartPoly]
  have h5' : (5 : MvPolynomial (Fin 4) R) = 0 := by
    rw [← map_ofNat (MvPolynomial.C (R := R) (σ := Fin 4)) 5, h5, map_zero]
  rw [h5', zero_mul]

/-- **Characteristic-`5` hypothesis sharpness for Jacobian nondegeneracy.** Over any nontrivial
commutative ring `R` with `(5 : R) = 0`, `f₅` and its four partial derivatives fail to generate
`⊤` in `R[Y₀, Y₁, Y₂, Y₃]` because they all vanish at `(-1, 0, 0, 0)`. -/
theorem span_insert_pderiv_fermatQuinticChartPoly_ne_top_of_five_eq_zero
    [Nontrivial R] (h5 : (5 : R) = 0) :
    Ideal.span
      (insert (fermatQuinticChartPoly R)
        (Set.range fun j : Fin 4 ↦ MvPolynomial.pderiv j (fermatQuinticChartPoly R))) ≠ ⊤ := by
  intro htop
  let φ : MvPolynomial (Fin 4) R →+* R := MvPolynomial.eval ![(-1 : R), 0, 0, 0]
  have hle :
      Ideal.span
          (insert (fermatQuinticChartPoly R)
            (Set.range fun j : Fin 4 ↦ MvPolynomial.pderiv j (fermatQuinticChartPoly R))) ≤
        RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨j, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, φ, fermatQuinticChartPoly_eq, map_add, map_one,
        map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    · simp only [SetLike.mem_coe, RingHom.mem_ker,
        pderiv_fermatQuinticChartPoly_eq_zero_of_five_eq_zero R h5 j, map_zero]
  have h1 : (1 : MvPolynomial (Fin 4) R) ∈ RingHom.ker φ := hle (htop.symm ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- The coordinate ring `R[Y₀, Y₁, Y₂, Y₃] ⧸ (f₅)` of the affine Fermat quintic chart over `R`. -/
abbrev fermatQuinticChartRing : Type u :=
  MvPolynomial (Fin 4) R ⧸ Ideal.span {fermatQuinticChartPoly R}

/-- Whenever `IsUnit (5 : R)`, `fermatQuinticChartRing R` is locally standard smooth of relative
dimension `3` over `R`. -/
theorem locally_isStandardSmoothOfRelativeDimension_fermatQuinticChartRing (h5 : IsUnit (5 : R)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      (algebraMap R (fermatQuinticChartRing R)) := by
  simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient
    (fermatQuinticChartPoly R) (span_insert_pderiv_fermatQuinticChartPoly_eq_top R h5)

/-- The affine Fermat quintic chart scheme `Spec (fermatQuinticChartRing R)`. -/
noncomputable def fermatQuinticChartScheme : Scheme.{u} := Spec (.of (fermatQuinticChartRing R))

/-- Definitional unfolding of `fermatQuinticChartScheme R`. -/
theorem fermatQuinticChartScheme_def :
    fermatQuinticChartScheme R = Spec (.of (fermatQuinticChartRing R)) := rfl

/-- Structure morphism `fermatQuinticChartScheme R ⟶ Spec R` of the affine Fermat quintic chart. -/
noncomputable def fermatQuinticChartToSpec :
    fermatQuinticChartScheme R ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuinticChartRing R)))

/-- Definitional unfolding of `fermatQuinticChartToSpec R`. -/
theorem fermatQuinticChartToSpec_def :
    fermatQuinticChartToSpec R =
      Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuinticChartRing R))) := rfl

/-- **Smoothness of the affine Fermat quintic Calabi–Yau chart.** Whenever `IsUnit (5 : R)`,
`fermatQuinticChartToSpec R` is smooth of relative dimension `3` over `Spec R`. -/
theorem smoothOfRelativeDimension_fermatQuinticChartToSpec (h5 : IsUnit (5 : R)) :
    SmoothOfRelativeDimension 3 (fermatQuinticChartToSpec R) := by
  change SmoothOfRelativeDimension 3
    (Spec.map (CommRingCat.ofHom (algebraMap R (fermatQuinticChartRing R))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)]
  exact locally_isStandardSmoothOfRelativeDimension_fermatQuinticChartRing R h5

/-- Whenever `IsUnit (5 : R)`, `fermatQuinticChartToSpec R` is a smooth morphism of schemes. -/
theorem smooth_fermatQuinticChartToSpec (h5 : IsUnit (5 : R)) :
    Smooth (fermatQuinticChartToSpec R) :=
  (smoothOfRelativeDimension_fermatQuinticChartToSpec R h5).smooth

end FermatQuinticHypersurface

end AlgebraicGeometry

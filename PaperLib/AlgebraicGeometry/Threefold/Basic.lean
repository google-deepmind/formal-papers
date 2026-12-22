module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Algebraic Threefolds, Projective Embeddings, and Coordinate Hyperplanes

This module develops the foundational scheme-theoretic hierarchy of algebraic threefolds over a
field `K`, links `TauCeti`'s module-theoretic projectivity predicate `Scheme.IsProjectiveOver` to
Hartshorne's closed-subscheme criterion in `projectiveSpace R N`, establishes positive and negative
standard models (`affineThreeSpace K` and `projectiveThreeSpace K`) alongside dimension exclusions
for points, curves, and surfaces, and constructs the coordinate hyperplanes, hyperplane class, and
canonical class `-4 [H]` in the Weil divisor class group of `projectiveSpace K 3`.

1. **Hartshorne projectivity equivalence over commutative rings**:
   For any commutative ring `R` and `R`-scheme `X`,
   `Scheme.isProjectiveOver_iff_exists_closedImmersion_projectiveSpace` proves that
   `X.IsProjectiveOver R` holds if and only if `X` admits a closed immersion over `Spec R` into
   `projectiveSpace R N` for some `N : ℕ`.
2. **Threefold class hierarchy and structural invariants**:
   Matching `TauCeti`'s `Scheme.IsCurveOver` design, we introduce `Scheme.IsThreefoldOver`,
   `Scheme.IsSmoothThreefoldOver`, `Scheme.IsProperThreefoldOver`,
   `Scheme.IsSmoothProperThreefoldOver`, `Scheme.IsProjectiveThreefoldOver`, and
   `Scheme.IsSmoothProjectiveThreefoldOver`, together with Noetherianity, nontriviality, relative
   smooth dimension `3`, regularity (`TauCeti.AlgebraicGeometry.IsRegular`), closed-point
   codimension `3`, and isomorphism invariance over `Spec K`.
3. **Projective `n`-space infrastructure and standard threefold witnesses**:
   We establish integrality, Noetherianity, smoothness of relative dimension `n`, regularity, and
   exact Krull dimension `n` for `projectiveSpace K n`, prove that `affineThreeSpace K` (`𝔸³_K`) is
   a nontrivial regular smooth threefold that is neither proper nor projective over `K`, prove that
   `projectiveSpace K 3` and `projectiveThreeSpace K` (`ℙ³_K`) are nontrivial regular smooth
   projective threefolds over `K`, and rule out `Spec K`, `projectiveSpace K 1`, and
   `projectiveSpace K 2` by Krull dimension.
4. **Coordinate hyperplanes and Weil divisor classes on `projectiveSpace K 3`**:
   Transporting the height-one coordinate primes `(Tⱼ) ⊂ K[T₀, T₁, T₂]` across the zeroth standard
   dehomogenization chart `projectiveSpaceChartIsoSpec K 3 0` and
   `CodimensionOnePoint.mapOfIsOpenImmersion`, we construct three pairwise distinct
   codimension-one points `projectiveThreeCoordHyperplane K j` on `projectiveSpace K 3`, prove
   `ℤ`-torsion-freeness of prime Weil divisor classes on normal universally closed integral
   Noetherian `K`-schemes via algebraic Hartogs' principle, and define the hyperplane class
   `projectiveThreeHyperplaneClass K` and canonical class
   `projectiveThreeCanonicalClass K = -(4 : ℤ) • projectiveThreeHyperplaneClass K`.

## Main declarations

- `AlgebraicGeometry.Scheme.isProjectiveOver_iff_exists_closedImmersion_projectiveSpace`,
  `AlgebraicGeometry.Scheme.isProjectiveOver_iff_of_iso`.
- `AlgebraicGeometry.Scheme.IsThreefoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothThreefoldOver`,
  `AlgebraicGeometry.Scheme.IsProperThreefoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProperThreefoldOver`,
  `AlgebraicGeometry.Scheme.IsProjectiveThreefoldOver`,
  `AlgebraicGeometry.Scheme.IsSmoothProjectiveThreefoldOver`.
- `AlgebraicGeometry.Scheme.IsThreefoldOver.isNoetherian`,
  `AlgebraicGeometry.Scheme.IsThreefoldOver.nontrivial`,
  `AlgebraicGeometry.Scheme.IsThreefoldOver.topologicalKrullDim_ne_of_ne`,
  `AlgebraicGeometry.Scheme.IsSmoothThreefoldOver.smoothOfRelativeDimension`,
  `AlgebraicGeometry.Scheme.IsSmoothThreefoldOver.isRegular`,
  `AlgebraicGeometry.Scheme.isThreefoldOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothThreefoldOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isProperThreefoldOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothProperThreefoldOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isProjectiveThreefoldOver_iff_of_iso`,
  `AlgebraicGeometry.Scheme.isSmoothProjectiveThreefoldOver_iff_of_iso`.
- `AlgebraicGeometry.instIsIntegralProjectiveSpace`,
  `AlgebraicGeometry.instIsNoetherianProjectiveSpace`,
  `AlgebraicGeometry.instSmoothOfRelativeDimensionProjectiveSpace`,
  `AlgebraicGeometry.topologicalKrullDim_projectiveSpace`,
  `AlgebraicGeometry.affineThreeSpace`,
  `AlgebraicGeometry.projectiveThreeSpace`,
  `AlgebraicGeometry.not_isProperThreefoldOver_affineThreeSpace`,
  `AlgebraicGeometry.not_isProjectiveThreefoldOver_affineThreeSpace`,
  `AlgebraicGeometry.not_isThreefoldOver_spec_field`,
  `AlgebraicGeometry.not_isThreefoldOver_projectiveSpace_one`,
  `AlgebraicGeometry.not_isThreefoldOver_projectiveSpace_two`.
- `AlgebraicGeometry.Scheme.zsmul_divisorClass_ofPoint_eq_zero_iff`,
  `AlgebraicGeometry.projectiveThreeCoordHyperplane`,
  `AlgebraicGeometry.projectiveThreeCoordHyperplane_injective`,
  `AlgebraicGeometry.zsmul_ofPoint_projectiveThreeCoordHyperplane_eq_zero_iff`,
  `AlgebraicGeometry.projectiveThreeHyperplaneClass`,
  `AlgebraicGeometry.projectiveThreeCanonicalClass`.
-/

@[expose] public section

open CategoryTheory Opposite Order TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme

section ProjectiveOverProjectiveSpace

private lemma isOver_inv {S X' X : Scheme.{u}} [Scheme.Over X' S] [Scheme.Over X S] (e : X' ≅ X)
    [Hom.IsOver e.hom S] : e.inv.IsOver S where
  comp_over := by rw [Iso.inv_comp_eq, ← comp_over e.hom S]

/-- **Hartshorne projectivity criterion over an affine base.** Over any commutative ring `R`, a
scheme `X` over `Spec R` satisfies `X.IsProjectiveOver R` (closed subscheme over `Spec R` of
`Proj (Sym_R M)` for a finite `R`-module `M`) if and only if `X` admits a closed immersion over
`Spec R` into `projectiveSpace R N` for some `N : ℕ`. -/
theorem isProjectiveOver_iff_exists_closedImmersion_projectiveSpace
    (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] :
    X.IsProjectiveOver R ↔
      ∃ (N : ℕ) (i : X ⟶ projectiveSpace R N), IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  refine ⟨fun hX ↦ ?_, fun ⟨N, i, hClosed, hOver⟩ ↦ ?_⟩
  · obtain ⟨M, hAdd, hMod, hFin, f, hfClosed, hfOver⟩ := hX.exists_isClosedImmersion
    obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
    let π : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) := LinearMap.funLeft R R Fin.succ
    have hπ : Function.Surjective π := fun w ↦
      ⟨Fin.cases (0 : R) w, funext fun j ↦ by simp [π]⟩
    let g : (Fin (n + 1) → R) →ₗ[R] M := g₀.comp π
    have hg : Function.Surjective g := hg₀.comp hπ
    let φ := SymmetricAlgebra.gradedMap R g
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
      exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
    have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
    let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) :=
      Proj.map φ hφ_irrel
    have : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
    have : jProj.IsOver (Spec (.of R)) := ⟨by
      rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
        ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
      refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
      change φ (algebraMap R _ r) = algebraMap R _ r
      rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
    exact ⟨n, f ≫ jProj ≫
      (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom,
      inferInstance, inferInstance⟩
  · exact IsProjectiveOver.of_isClosedImmersion R i

/-- Projectivity over a commutative ring `R` is invariant under scheme isomorphisms over
`Spec R`. -/
theorem isProjectiveOver_iff_of_iso (R : Type u) [CommRing R] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of R))] [Scheme.Over X (Spec (.of R))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of R))] :
    X'.IsProjectiveOver R ↔ X.IsProjectiveOver R := by
  have : e.inv.IsOver (Spec (.of R)) := isOver_inv e
  exact ⟨fun _ ↦ IsProjectiveOver.of_isClosedImmersion R e.inv,
    fun _ ↦ IsProjectiveOver.of_isClosedImmersion R e.hom⟩

grind_pattern isProjectiveOver_iff_of_iso => e.hom, X'.IsProjectiveOver R
grind_pattern isProjectiveOver_iff_of_iso => e.hom, X.IsProjectiveOver R

end ProjectiveOverProjectiveSpace

section ThreefoldClasses

/-- An algebraic threefold over a field `K` is an integral scheme `X` that is separated, locally of
finite type, and quasi-compact over `Spec K` of topological Krull dimension `3`. -/
class IsThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends IsIntegral X, IsSeparated (X ↘ Spec (.of K)),
      LocallyOfFiniteType (X ↘ Spec (.of K)), QuasiCompact (X ↘ Spec (.of K)) where
  /-- Exact topological Krull dimension `dim X = 3`. -/
  topologicalKrullDim_eq_three : topologicalKrullDim X = 3

/-- A smooth algebraic threefold over a field `K` is an algebraic threefold `X` over `K` whose
structure morphism `X ↘ Spec K` is smooth. -/
class IsSmoothThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends X.IsThreefoldOver K, Smooth (X ↘ Spec (.of K))

/-- A proper algebraic threefold over a field `K` is an algebraic threefold `X` over `K` whose
structure morphism `X ↘ Spec K` is proper. -/
class IsProperThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] : Prop
    extends X.IsThreefoldOver K, IsProper (X ↘ Spec (.of K))

/-- A smooth proper algebraic threefold over a field `K` is a smooth threefold `X` over `K` whose
structure morphism `X ↘ Spec K` is proper. -/
class IsSmoothProperThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsSmoothThreefoldOver K, IsProper (X ↘ Spec (.of K))

namespace IsSmoothProperThreefoldOver

/-- Every smooth proper threefold over `K` is a proper threefold over `K`. -/
instance toIsProperThreefoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProperThreefoldOver K instK X instO] : @IsProperThreefoldOver K instK X instO :=
  let _ := instK
  let _ := instO
  {}

end IsSmoothProperThreefoldOver

/-- A projective algebraic threefold over a field `K` is an algebraic threefold `X` over `K` that
is projective over `K` (`X.IsProjectiveOver K`). -/
class IsProjectiveThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsThreefoldOver K, X.IsProjectiveOver K

namespace IsProjectiveThreefoldOver

/-- Every projective threefold over `K` is a proper threefold over `K` via
`IsProjectiveOver.isProper`. -/
instance toIsProperThreefoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsProjectiveThreefoldOver K instK X instO] : @IsProperThreefoldOver K instK X instO :=
  let _ := instK
  let _ := instO
  {}

end IsProjectiveThreefoldOver

/-- A smooth projective algebraic threefold over a field `K` is a smooth threefold `X` over `K`
that is projective over `K` (`X.IsProjectiveOver K`). -/
class IsSmoothProjectiveThreefoldOver (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] : Prop
    extends X.IsSmoothThreefoldOver K, X.IsProjectiveOver K

namespace IsSmoothProjectiveThreefoldOver

/-- Every smooth projective threefold over `K` is a smooth proper threefold over `K`. -/
instance toIsSmoothProperThreefoldOver (K : Type u)
    {instK : Field K} {X : Scheme.{u}}
    {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProjectiveThreefoldOver K instK X instO] :
    @IsSmoothProperThreefoldOver K instK X instO :=
  let _ := instK
  let _ := instO
  {}

/-- Every smooth projective threefold over `K` is a projective threefold over `K`. -/
instance toIsProjectiveThreefoldOver (K : Type u) {instK : Field K}
    {X : Scheme.{u}} {instO : X.Over (Spec (@CommRingCat.of K instK.toCommRing))}
    [@IsSmoothProjectiveThreefoldOver K instK X instO] :
    @IsProjectiveThreefoldOver K instK X instO :=
  let _ := instK
  let _ := instO
  {}

end IsSmoothProjectiveThreefoldOver

/-- Unfolding characterization of `X.IsThreefoldOver K` into its five defining properties. -/
@[simp, grind =]
theorem isThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] :
    X.IsThreefoldOver K ↔
      IsIntegral X ∧ IsSeparated (X ↘ Spec (.of K)) ∧
        LocallyOfFiniteType (X ↘ Spec (.of K)) ∧ QuasiCompact (X ↘ Spec (.of K)) ∧
        topologicalKrullDim X = 3 :=
  ⟨fun h ↦ ⟨h.toIsIntegral, h.toIsSeparated, h.toLocallyOfFiniteType, h.toQuasiCompact,
      h.topologicalKrullDim_eq_three⟩,
    fun ⟨_, _, _, _, hdim⟩ ↦ { topologicalKrullDim_eq_three := hdim }⟩

/-- Unfolding characterization of `X.IsSmoothThreefoldOver K`. -/
@[simp, grind =]
theorem isSmoothThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothThreefoldOver K ↔ X.IsThreefoldOver K ∧ Smooth (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsThreefoldOver, h.toSmooth⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `X.IsProperThreefoldOver K`. -/
@[simp, grind =]
theorem isProperThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsProperThreefoldOver K ↔ X.IsThreefoldOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsThreefoldOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `X.IsSmoothProperThreefoldOver K`. -/
@[simp, grind =]
theorem isSmoothProperThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothProperThreefoldOver K ↔
      X.IsSmoothThreefoldOver K ∧ IsProper (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ ⟨h.toIsSmoothThreefoldOver, h.toIsProper⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `X.IsProjectiveThreefoldOver K`. -/
@[simp, grind =]
theorem isProjectiveThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsProjectiveThreefoldOver K ↔ X.IsThreefoldOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsThreefoldOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Unfolding characterization of `X.IsSmoothProjectiveThreefoldOver K`. -/
@[simp, grind =]
theorem isSmoothProjectiveThreefoldOver_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] :
    X.IsSmoothProjectiveThreefoldOver K ↔
      X.IsSmoothThreefoldOver K ∧ X.IsProjectiveOver K :=
  ⟨fun h ↦ ⟨h.toIsSmoothThreefoldOver, h.toIsProjectiveOver⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- Construct `X.IsProperThreefoldOver K` directly from integrality, properness over `Spec K`, and
`topologicalKrullDim X = 3`. -/
theorem IsProperThreefoldOver.of_isProper (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (hdim : topologicalKrullDim X = 3) : X.IsProperThreefoldOver K where
  topologicalKrullDim_eq_three := hdim

/-- Every projective threefold over `K` admits a closed immersion over `Spec K` into
`projectiveSpace K N` for some `N : ℕ`. -/
theorem IsProjectiveThreefoldOver.exists_closedImmersion_projectiveSpace (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveThreefoldOver K] :
    ∃ (N : ℕ) (i : X ⟶ projectiveSpace K N),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of K)) :=
  (isProjectiveOver_iff_exists_closedImmersion_projectiveSpace K).mp inferInstance

end ThreefoldClasses

section StructuralAndIsoInvariance

/-- Every algebraic threefold over a field `K` is a Noetherian scheme. -/
theorem IsThreefoldOver.isNoetherian (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsThreefoldOver K] : IsNoetherian X :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))

/-- Every algebraic threefold over a field `K` has at least two distinct scheme points, since a
subsingleton space has discrete topology and topological Krull dimension at most `0 < 3`. -/
theorem IsThreefoldOver.nontrivial (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsThreefoldOver K] : Nontrivial X := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : DiscreteTopology X := Subsingleton.discreteTopology
  have hle : topologicalKrullDim X ≤ 0 := topologicalKrullDim_zero_of_discreteTopology X
  rw [IsThreefoldOver.topologicalKrullDim_eq_three (K := K)] at hle
  exact absurd hle (by decide)

/-- Every point of an algebraic threefold over `K` has specialization coheight at most `3`. -/
theorem IsThreefoldOver.coheight_le_three (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsThreefoldOver K] (x : X) : Order.coheight x ≤ 3 :=
  WithBot.coe_le_coe.mp <|
    (TauCeti.coheight_le_topologicalKrullDim x).trans
      (IsThreefoldOver.topologicalKrullDim_eq_three (K := K)).le

/-- An algebraic threefold over `K` never has topological Krull dimension `d` for `d ≠ 3`. -/
theorem IsThreefoldOver.topologicalKrullDim_ne_of_ne (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsThreefoldOver K] {d : WithBot ℕ∞} (hd : d ≠ 3) :
    topologicalKrullDim X ≠ d := by
  rw [IsThreefoldOver.topologicalKrullDim_eq_three (K := K)]
  exact hd.symm

namespace IsSmoothThreefoldOver

/-- Every smooth algebraic threefold over `K` is smooth of relative dimension `3` over `Spec K`. -/
instance smoothOfRelativeDimension (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [h : X.IsSmoothThreefoldOver K] :
    SmoothOfRelativeDimension 3 (X ↘ Spec (.of K)) := by
  have : IsIntegral X := h.toIsIntegral
  exact TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    (X ↘ Spec (.of K)) (IsThreefoldOver.topologicalKrullDim_eq_three (K := K))

end IsSmoothThreefoldOver

/-- Every smooth algebraic threefold over a field `K` is a regular scheme. -/
theorem IsSmoothThreefoldOver.isRegular (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSmoothThreefoldOver K] :
    TauCeti.AlgebraicGeometry.IsRegular X :=
  TauCeti.AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of K))

/-- Every closed point of a smooth algebraic threefold over `K` has specialization coheight `3`. -/
theorem IsSmoothThreefoldOver.coheight_eq_three_of_isClosed (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsSmoothThreefoldOver K] {x : X}
    (hx : IsClosed {x}) : Order.coheight x = 3 :=
  TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) hx

/-- Equivalence of `IsThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsThreefoldOver K ↔ X.IsThreefoldOver K := by
  have : MorphismProperty.RespectsIso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ (_ : IsIso _) ↦ inferInstance
  have : MorphismProperty.RespectsIso (@QuasiCompact : MorphismProperty Scheme.{u}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ (_ : IsIso _) ↦ inferInstance
  have hInt : IsIntegral X' ↔ IsIntegral X :=
    ⟨fun _ ↦ IsIntegral.of_isIso e.hom, fun _ ↦ IsIntegral.of_isIso e.inv⟩
  have hover : (X' ↘ Spec (.of K)) = e.hom ≫ (X ↘ Spec (.of K)) :=
    (comp_over e.hom (Spec (.of K))).symm
  rw [isThreefoldOver_iff, isThreefoldOver_iff, hInt, hover,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsSeparated) e.hom,
    MorphismProperty.cancel_left_of_respectsIso (P := @LocallyOfFiniteType) e.hom,
    MorphismProperty.cancel_left_of_respectsIso (P := @QuasiCompact) e.hom,
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]

grind_pattern isThreefoldOver_iff_of_iso => e.hom, X'.IsThreefoldOver K
grind_pattern isThreefoldOver_iff_of_iso => e.hom, X.IsThreefoldOver K

/-- Equivalence of `IsSmoothThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothThreefoldOver K ↔ X.IsSmoothThreefoldOver K := by
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ _ (_ : IsIso _) ↦ inferInstance
  rw [isSmoothThreefoldOver_iff, isSmoothThreefoldOver_iff, isThreefoldOver_iff_of_iso K e,
    ← comp_over e.hom (Spec (.of K)),
    MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.hom]

grind_pattern isSmoothThreefoldOver_iff_of_iso => e.hom, X'.IsSmoothThreefoldOver K
grind_pattern isSmoothThreefoldOver_iff_of_iso => e.hom, X.IsSmoothThreefoldOver K

/-- Equivalence of `IsProperThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isProperThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProperThreefoldOver K ↔ X.IsProperThreefoldOver K := by
  rw [isProperThreefoldOver_iff, isProperThreefoldOver_iff, isThreefoldOver_iff_of_iso K e,
    ← comp_over e.hom (Spec (.of K)),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom]

grind_pattern isProperThreefoldOver_iff_of_iso => e.hom, X'.IsProperThreefoldOver K
grind_pattern isProperThreefoldOver_iff_of_iso => e.hom, X.IsProperThreefoldOver K

/-- Equivalence of `IsSmoothProperThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothProperThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProperThreefoldOver K ↔ X.IsSmoothProperThreefoldOver K := by
  rw [isSmoothProperThreefoldOver_iff, isSmoothProperThreefoldOver_iff,
    isSmoothThreefoldOver_iff_of_iso K e, ← comp_over e.hom (Spec (.of K)),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) e.hom]

grind_pattern isSmoothProperThreefoldOver_iff_of_iso => e.hom, X'.IsSmoothProperThreefoldOver K
grind_pattern isSmoothProperThreefoldOver_iff_of_iso => e.hom, X.IsSmoothProperThreefoldOver K

/-- Equivalence of `IsProjectiveThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isProjectiveThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsProjectiveThreefoldOver K ↔ X.IsProjectiveThreefoldOver K := by
  rw [isProjectiveThreefoldOver_iff, isProjectiveThreefoldOver_iff,
    isThreefoldOver_iff_of_iso K e, isProjectiveOver_iff_of_iso K e]

grind_pattern isProjectiveThreefoldOver_iff_of_iso => e.hom, X'.IsProjectiveThreefoldOver K
grind_pattern isProjectiveThreefoldOver_iff_of_iso => e.hom, X.IsProjectiveThreefoldOver K

/-- Equivalence of `IsSmoothProjectiveThreefoldOver` along scheme isomorphisms over `Spec K`. -/
theorem isSmoothProjectiveThreefoldOver_iff_of_iso (K : Type u) [Field K] {X' X : Scheme.{u}}
    [Scheme.Over X' (Spec (.of K))] [Scheme.Over X (Spec (.of K))] (e : X' ≅ X)
    [Hom.IsOver e.hom (Spec (.of K))] :
    X'.IsSmoothProjectiveThreefoldOver K ↔ X.IsSmoothProjectiveThreefoldOver K := by
  rw [isSmoothProjectiveThreefoldOver_iff, isSmoothProjectiveThreefoldOver_iff,
    isSmoothThreefoldOver_iff_of_iso K e, isProjectiveOver_iff_of_iso K e]

grind_pattern isSmoothProjectiveThreefoldOver_iff_of_iso =>
  e.hom, X'.IsSmoothProjectiveThreefoldOver K
grind_pattern isSmoothProjectiveThreefoldOver_iff_of_iso =>
  e.hom, X.IsSmoothProjectiveThreefoldOver K

end StructuralAndIsoInvariance

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

section ProjectiveSpaceProperties

/-- Over any integral domain `R`, projective `n`-space `projectiveSpace R n` is an integral
scheme. -/
instance instIsIntegralProjectiveSpace (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    IsIntegral (projectiveSpace R n) :=
  IsIntegral.of_isIso (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom

/-- Over any Noetherian commutative ring `R`, projective `n`-space `projectiveSpace R n` is a
Noetherian scheme. -/
instance instIsNoetherianProjectiveSpace (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherian (projectiveSpace R n) :=
  TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (projectiveSpace R n ↘ Spec (.of R))

/-- Over any nontrivial commutative ring `R`, projective `n`-space `projectiveSpace R n` is
nonempty. -/
instance instNonemptyProjectiveSpace (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    Nonempty (projectiveSpace R n) := by
  have : Nontrivial (MvPolynomial (Fin n) R) := inferInstance
  obtain ⟨q⟩ : Nonempty (Spec (.of (MvPolynomial (Fin n) R))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial (Fin n) R)))
  exact ⟨((projectiveSpaceChartIsoSpec R n 0).inv ≫ projectiveSpaceChartι R n 0) q⟩

/-- Over any commutative ring `R`, `projectiveSpace R n` is smooth of relative dimension `n` over
`Spec R`, covered by its `n + 1` standard polynomial charts `Spec R[Y₀, …, Yₙ₋₁]`. -/
instance instSmoothOfRelativeDimensionProjectiveSpace (R : Type u) [CommRing R] (n : ℕ) :
    SmoothOfRelativeDimension n (projectiveSpace R n ↘ Spec (.of R)) := by
  let chartι (i : Fin (n + 1)) : Spec (.of (MvPolynomial (Fin n) R)) ⟶ projectiveSpace R n :=
    (projectiveSpaceChartIsoSpec R n i).inv ≫ projectiveSpaceChartι R n i
  have hcov (p : projectiveSpace R n) : ∃ i q, chartι i q = p := by
    have hp : p ∈ (⊤ : (projectiveSpace R n).Opens) := trivial
    rw [← iSup_projectiveSpaceBasicOpen R n, Opens.mem_iSup] at hp
    obtain ⟨i, hi⟩ := hp
    let x : (projectiveSpaceBasicOpen R n i).toScheme := ⟨p, hi⟩
    refine ⟨i, (projectiveSpaceChartIsoSpec R n i).hom x, ?_⟩
    have hx : (projectiveSpaceChartIsoSpec R n i).inv
        ((projectiveSpaceChartIsoSpec R n i).hom x) = x := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    change projectiveSpaceChartι R n i
      ((projectiveSpaceChartIsoSpec R n i).inv ((projectiveSpaceChartIsoSpec R n i).hom x)) = p
    rw [hx, projectiveSpaceChartι_def, Scheme.Opens.ι_apply]
  let 𝒰 : (projectiveSpace R n).OpenCover := Scheme.Cover.mkOfCovers (Fin (n + 1)) _ chartι hcov
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension n) 𝒰 fun i ↦ ?_
  refine (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp ?_
  change SmoothOfRelativeDimension n (chartι i ≫ (projectiveSpace R n ↘ Spec (.of R)))
  have hover : chartι i ≫ (projectiveSpace R n ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) := by
    have : Scheme.Hom.IsOver (projectiveSpaceChartι R n i) (Spec (.of R)) :=
      instIsOverProjectiveSpaceChartι R n i
    have : Scheme.Hom.IsOver (projectiveSpaceChartIsoSpec R n i).inv (Spec (.of R)) :=
      instIsOverProjectiveSpaceChartIsoSpecInv R n i
    dsimp only [chartι]
    rw [Category.assoc, comp_over (projectiveSpaceChartι R n i) (Spec (.of R)),
      comp_over (projectiveSpaceChartIsoSpec R n i).inv (Spec (.of R)), specOverSpec_over]
  rw [hover, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin n)
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr hstd)

/-- Over any commutative ring `R`, `projectiveSpace R n` is smooth over `Spec R`. -/
instance instSmoothProjectiveSpaceOver (R : Type u) [CommRing R] (n : ℕ) :
    Smooth (projectiveSpace R n ↘ Spec (.of R)) :=
  (instSmoothOfRelativeDimensionProjectiveSpace R n).smooth

/-- Over any regular commutative ring `R`, `projectiveSpace R n` is a regular scheme. -/
instance instIsRegularProjectiveSpaceOfIsRegularRing (R : Type u) [CommRing R] [IsRegularRing R]
    (n : ℕ) : TauCeti.AlgebraicGeometry.IsRegular (projectiveSpace R n) :=
  TauCeti.AlgebraicGeometry.IsRegular.of_smooth (projectiveSpace R n ↘ Spec (.of R))

/-- Over a field `K`, projective `n`-space `projectiveSpace K n` has topological Krull dimension
`n`. -/
@[simp]
theorem topologicalKrullDim_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    topologicalKrullDim (projectiveSpace K n) = n :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (projectiveSpace K n ↘ Spec (.of K))

/-- Over a field `K`, projective `(n + 1)`-space `projectiveSpace K (n + 1)` has at least two
distinct scheme points. -/
instance instNontrivialProjectiveSpaceSucc (K : Type u) [Field K] (n : ℕ) :
    Nontrivial (projectiveSpace K (n + 1)) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : DiscreteTopology (projectiveSpace K (n + 1)) := Subsingleton.discreteTopology
  have hle : topologicalKrullDim (projectiveSpace K (n + 1)) ≤ 0 :=
    topologicalKrullDim_zero_of_discreteTopology (projectiveSpace K (n + 1))
  rw [topologicalKrullDim_projectiveSpace K (n + 1)] at hle
  have hpos : (0 : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast Nat.succ_pos n
  exact not_lt_of_ge hle hpos

/-- Projective `3`-space `projectiveSpace K 3` is a smooth projective threefold over any field
`K`. -/
instance instIsSmoothProjectiveThreefoldOverProjectiveSpaceThree (K : Type u) [Field K] :
    (projectiveSpace K 3).IsSmoothProjectiveThreefoldOver K where
  topologicalKrullDim_eq_three := topologicalKrullDim_projectiveSpace K 3

end ProjectiveSpaceProperties

section StandardModelsAndWitnesses

/-- Affine `3`-space `𝔸³_K := 𝔸(ULift (Fin 3); Spec K)` over a field `K`. -/
noncomputable def affineThreeSpace (K : Type u) [Field K] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 3); Spec (.of K))

/-- Definitional unfolding of `affineThreeSpace K` as `𝔸(ULift (Fin 3); Spec K)`. -/
theorem affineThreeSpace_def (K : Type u) [Field K] :
    affineThreeSpace K = 𝔸(ULift.{u} (Fin 3); Spec (.of K)) := rfl

/-- Canonical `Spec K`-scheme structure on `affineThreeSpace K`. -/
noncomputable instance instOverAffineThreeSpace (K : Type u) [Field K] :
    (affineThreeSpace K).Over (Spec (.of K)) :=
  inferInstanceAs (𝔸(ULift.{u} (Fin 3); Spec (.of K)).Over (Spec (.of K)))

/-- The structure morphism of `affineThreeSpace K` over `Spec K` is that of
`𝔸(ULift (Fin 3); Spec K)`. -/
theorem over_affineThreeSpace (K : Type u) [Field K] :
    (affineThreeSpace K ↘ Spec (.of K)) = (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K)) :=
  rfl

/-- Affine `3`-space `affineThreeSpace K` has topological Krull dimension `3`. -/
@[simp]
theorem topologicalKrullDim_affineThreeSpace (K : Type u) [Field K] :
    topologicalKrullDim (affineThreeSpace K) = 3 := by
  rw [affineThreeSpace_def]
  obtain ⟨q⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨p, -⟩ := (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K)).surjective q
  have : Nonempty 𝔸(ULift.{u} (Fin 3); Spec (.of K)) := ⟨p⟩
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K))

/-- Affine `3`-space `affineThreeSpace K` is a smooth algebraic threefold over `K`. -/
instance instIsSmoothThreefoldOverAffineThreeSpace (K : Type u) [Field K] :
    (affineThreeSpace K).IsSmoothThreefoldOver K := by
  have : 𝔸(ULift.{u} (Fin 3); Spec (.of K)).IsSmoothThreefoldOver K :=
    { topologicalKrullDim_eq_three := topologicalKrullDim_affineThreeSpace K }
  exact this

/-- Affine `3`-space `affineThreeSpace K` has at least two distinct scheme points. -/
instance instNontrivialAffineThreeSpace (K : Type u) [Field K] :
    Nontrivial (affineThreeSpace K) :=
  Scheme.IsThreefoldOver.nontrivial K

/-- Affine `3`-space `affineThreeSpace K` is a regular scheme. -/
instance instIsRegularAffineThreeSpace (K : Type u) [Field K] :
    TauCeti.AlgebraicGeometry.IsRegular (affineThreeSpace K) :=
  Scheme.IsSmoothThreefoldOver.isRegular K

/-- Affine `3`-space `affineThreeSpace K` is a Noetherian scheme. -/
instance instIsNoetherianAffineThreeSpace (K : Type u) [Field K] :
    IsNoetherian (affineThreeSpace K) :=
  Scheme.IsThreefoldOver.isNoetherian K

/-- The structure morphism `affineThreeSpace K ↘ Spec K` is not proper over `K`: an affine proper
morphism is finite hence integral, contradicting `AffineSpace.not_isIntegralHom`. -/
theorem not_isProper_over_affineThreeSpace (K : Type u) [Field K] :
    ¬ IsProper (affineThreeSpace K ↘ Spec (.of K)) := by
  rw [over_affineThreeSpace]
  intro hProper
  have : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have : Nonempty (ULift.{u} (Fin 3)) := ⟨ULift.up 0⟩
  have : IsFinite (𝔸(ULift.{u} (Fin 3); Spec (.of K)) ↘ Spec (.of K)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hProper, inferInstance⟩
  exact AffineSpace.not_isIntegralHom (Spec (.of K)) (n := ULift.{u} (Fin 3)) inferInstance

/-- Affine `3`-space `affineThreeSpace K` is not a proper threefold over `K`. -/
theorem not_isProperThreefoldOver_affineThreeSpace (K : Type u) [Field K] :
    ¬ (affineThreeSpace K).IsProperThreefoldOver K := fun h ↦
  not_isProper_over_affineThreeSpace K h.toIsProper

/-- Affine `3`-space `affineThreeSpace K` is not a smooth proper threefold over `K`. -/
theorem not_isSmoothProperThreefoldOver_affineThreeSpace (K : Type u) [Field K] :
    ¬ (affineThreeSpace K).IsSmoothProperThreefoldOver K := fun h ↦
  not_isProper_over_affineThreeSpace K h.toIsProper

/-- Affine `3`-space `affineThreeSpace K` is not a projective threefold over `K`. -/
theorem not_isProjectiveThreefoldOver_affineThreeSpace (K : Type u) [Field K] :
    ¬ (affineThreeSpace K).IsProjectiveThreefoldOver K := fun h ↦ by
  have := h
  exact not_isProperThreefoldOver_affineThreeSpace K inferInstance

/-- Affine `3`-space `affineThreeSpace K` is not a smooth projective threefold over `K`. -/
theorem not_isSmoothProjectiveThreefoldOver_affineThreeSpace (K : Type u) [Field K] :
    ¬ (affineThreeSpace K).IsSmoothProjectiveThreefoldOver K := fun h ↦ by
  have := h
  exact not_isProjectiveThreefoldOver_affineThreeSpace K inferInstance

/-- Projective `3`-space `ℙ³_K := projectiveSpace K 3` over a field `K`. -/
noncomputable def projectiveThreeSpace (K : Type u) [Field K] : Scheme.{u} :=
  projectiveSpace K 3

/-- Definitional unfolding of `projectiveThreeSpace K` as `projectiveSpace K 3`. -/
theorem projectiveThreeSpace_def (K : Type u) [Field K] :
    projectiveThreeSpace K = projectiveSpace K 3 := rfl

/-- Canonical `Spec K`-scheme structure on `projectiveThreeSpace K`. -/
noncomputable instance instOverProjectiveThreeSpace (K : Type u) [Field K] :
    (projectiveThreeSpace K).Over (Spec (.of K)) :=
  inferInstanceAs ((projectiveSpace K 3).Over (Spec (.of K)))

/-- The structure morphism of `projectiveThreeSpace K` over `Spec K` is that of
`projectiveSpace K 3`. -/
theorem over_projectiveThreeSpace (K : Type u) [Field K] :
    (projectiveThreeSpace K ↘ Spec (.of K)) = (projectiveSpace K 3 ↘ Spec (.of K)) := rfl

/-- Projective `3`-space `projectiveThreeSpace K` has topological Krull dimension `3`. -/
@[simp]
theorem topologicalKrullDim_projectiveThreeSpace (K : Type u) [Field K] :
    topologicalKrullDim (projectiveThreeSpace K) = 3 :=
  topologicalKrullDim_projectiveSpace K 3

/-- Projective `3`-space `projectiveThreeSpace K` is an integral scheme. -/
instance instIsIntegralProjectiveThreeSpace (K : Type u) [Field K] :
    IsIntegral (projectiveThreeSpace K) :=
  inferInstanceAs (IsIntegral (projectiveSpace K 3))

/-- Projective `3`-space `projectiveThreeSpace K` is a Noetherian scheme. -/
instance instIsNoetherianProjectiveThreeSpace (K : Type u) [Field K] :
    IsNoetherian (projectiveThreeSpace K) :=
  inferInstanceAs (IsNoetherian (projectiveSpace K 3))

/-- Projective `3`-space `projectiveThreeSpace K` has at least two distinct scheme points. -/
instance instNontrivialProjectiveThreeSpace (K : Type u) [Field K] :
    Nontrivial (projectiveThreeSpace K) :=
  inferInstanceAs (Nontrivial (projectiveSpace K 3))

/-- Projective `3`-space `projectiveThreeSpace K` is a regular scheme. -/
instance instIsRegularProjectiveThreeSpace (K : Type u) [Field K] :
    TauCeti.AlgebraicGeometry.IsRegular (projectiveThreeSpace K) :=
  inferInstanceAs (TauCeti.AlgebraicGeometry.IsRegular (projectiveSpace K 3))

/-- Projective `3`-space `projectiveThreeSpace K` is projective over `K`. -/
instance instIsProjectiveOverProjectiveThreeSpace (K : Type u) [Field K] :
    (projectiveThreeSpace K).IsProjectiveOver K :=
  inferInstanceAs ((projectiveSpace K 3).IsProjectiveOver K)

/-- Projective `3`-space `projectiveThreeSpace K` is a smooth projective threefold over `K`. -/
instance instIsSmoothProjectiveThreefoldOverProjectiveThreeSpace (K : Type u) [Field K] :
    (projectiveThreeSpace K).IsSmoothProjectiveThreefoldOver K :=
  inferInstanceAs ((projectiveSpace K 3).IsSmoothProjectiveThreefoldOver K)

/-- `Spec K` has topological Krull dimension `0 ≠ 3`, hence is never an algebraic threefold over
`K` for any `Spec K`-structure. -/
theorem not_isThreefoldOver_spec_field (K : Type u) [Field K] [(Spec (.of K)).Over (Spec (.of K))] :
    ¬ (Spec (.of K)).IsThreefoldOver K := fun h ↦ by
  have hdim : topologicalKrullDim (Spec (.of K)) = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K).trans (ringKrullDim_eq_zero_of_field K)
  rw [h.topologicalKrullDim_eq_three] at hdim
  exact absurd hdim (by decide)

/-- Projective `n`-space `projectiveSpace K n` is not an algebraic threefold over `K` whenever
`n ≠ 3`. -/
theorem not_isThreefoldOver_projectiveSpace_of_ne (K : Type u) [Field K] {n : ℕ} (hn : n ≠ 3) :
    ¬ (projectiveSpace K n).IsThreefoldOver K := fun h ↦ by
  have hdim := topologicalKrullDim_projectiveSpace K n
  rw [h.topologicalKrullDim_eq_three] at hdim
  exact hn (by exact_mod_cast hdim.symm)

/-- Projective `1`-space `projectiveSpace K 1` (`ℙ¹_K`, dimension `1`) is not an algebraic
threefold over `K`. -/
theorem not_isThreefoldOver_projectiveSpace_one (K : Type u) [Field K] :
    ¬ (projectiveSpace K 1).IsThreefoldOver K :=
  not_isThreefoldOver_projectiveSpace_of_ne K (by decide)

/-- Projective `2`-space `projectiveSpace K 2` (`ℙ²_K`, dimension `2`) is not an algebraic
threefold over `K`. -/
theorem not_isThreefoldOver_projectiveSpace_two (K : Type u) [Field K] :
    ¬ (projectiveSpace K 2).IsThreefoldOver K :=
  not_isThreefoldOver_projectiveSpace_of_ne K (by decide)

/-- Projective `n`-space `projectiveSpace K n` is not a smooth algebraic threefold over `K`
whenever `n ≠ 3`. -/
theorem not_isSmoothThreefoldOver_projectiveSpace_of_ne (K : Type u) [Field K] {n : ℕ}
    (hn : n ≠ 3) : ¬ (projectiveSpace K n).IsSmoothThreefoldOver K := fun h ↦
  not_isThreefoldOver_projectiveSpace_of_ne K hn h.toIsThreefoldOver

/-- Projective `2`-space `projectiveSpace K 2` (`ℙ²_K`, nontrivial of dimension `2`) is not a
smooth algebraic threefold over `K`. -/
theorem not_isSmoothThreefoldOver_projectiveSpace_two (K : Type u) [Field K] :
    ¬ (projectiveSpace K 2).IsSmoothThreefoldOver K :=
  not_isSmoothThreefoldOver_projectiveSpace_of_ne K (by decide)

end StandardModelsAndWitnesses

section CoordinateHyperplanesAndWeilClasses

/-- **Torsion-freeness of prime Weil divisor classes on normal proper integral `K`-schemes.** On a
normal Noetherian integral scheme `X` universally closed over a field `K`, the divisor class `[y]`
of every codimension-one point `y` generates an infinite cyclic subgroup of `Cl(X)`: if
`m • [y] = 0` for `m ≥ 0`, then `m • [y] = div(g)` has nonnegative order everywhere, so by
algebraic Hartogs' principle `g` extends to a nonzero global section in the field `Γ(X, ⊤)` and is
therefore a global unit with `ord_y(g) = 0`. -/
theorem Scheme.zsmul_divisorClass_ofPoint_eq_zero_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNoetherian X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [UniversallyClosed (X ↘ Spec (.of K))]
    (y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X) (m : ℤ) :
    m • (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).divisorClass
      (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint y) = 0 ↔ m = 0 := by
  have hnonneg : ∀ {k : ℤ}, 0 ≤ k →
      k • (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).divisorClass
        (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint y) = 0 → k = 0 := by
    intro k hk hzero
    rw [← map_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_zero_iff] at hzero
    obtain ⟨g, hg⟩ :=
      (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).mem_principalSubgroup.mp hzero
    let gVal : X.functionField := ((Additive.toMul g : X.functionFieldˣ) : X.functionField)
    have hord (z : TauCeti.AlgebraicGeometry.CodimensionOnePoint X) :
        X.ord gVal z =
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff
            (k • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint y) z := by
      rw [← hg, TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.coeff_principalDivisor,
        TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme_ord,
        TauCeti.AlgebraicGeometry.SchemeWeilDivisor.orderAt_apply]
    have hnonneg_ord (z : TauCeti.AlgebraicGeometry.CodimensionOnePoint X)
        (_ : (z : X) ∈ (⊤ : X.Opens)) : 0 ≤ X.ord gVal z := by
      rw [hord z, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul]
      exact mul_nonneg hk (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint_nonneg y z)
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    open TauCeti.AlgebraicGeometry.Scheme in
    obtain ⟨a, ha⟩ :=
      exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs
        (U := ⊤) hnonneg_ord
    have ha0 : a ≠ 0 := fun h0 ↦ (Units.ne_zero (Additive.toMul g)) (by
      change gVal = 0
      rw [← ha, h0, map_zero])
    obtain ⟨b, hab⟩ :=
      (X.isField_globalSections_of_isReduced_of_connectedSpace K).mul_inv_cancel ha0
    have haUnit : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, hab⟩
    have hy0 : X.ord gVal y = 0 := by
      rw [← ha]
      exact X.ord_of_isUnit haUnit (trivial : (y : X) ∈ (⊤ : X.Opens))
    rw [hord y, TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one] at hy0
    exact hy0
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases le_total 0 m with hm | hm
  · exact hnonneg hm h
  · have hneg : (-m) • (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X).divisorClass
        (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint y) = 0 := by
      rw [neg_smul, h, neg_zero]
    exact neg_eq_zero.mp (hnonneg (neg_nonneg.mpr hm) hneg)

private noncomputable def specMvPolynomialCoordPoint (K : Type u) [Field K] {n : ℕ}
    (j : Fin (n + 1)) : Spec (.of (MvPolynomial (Fin (n + 1)) K)) :=
  let hprime : Prime (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) K) := MvPolynomial.prime_X
  ⟨Ideal.span {MvPolynomial.X j}, (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime⟩

private lemma coheight_specMvPolynomialCoordPoint (K : Type u) [Field K] {n : ℕ}
    (j : Fin (n + 1)) : Order.coheight (specMvPolynomialCoordPoint K j) = 1 := by
  let hprime : Prime (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) K) := MvPolynomial.prime_X
  rw [← idealHeight_eq_coheight (.of (MvPolynomial (Fin (n + 1)) K))
    (specMvPolynomialCoordPoint K j)]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hprime.ne_zero) hprime.not_isUnit

/-- The `j`-th coordinate hyperplane codimension-one point `H_{j+1}` (`V₊(Z_{j+1}) ∩ D₊(Z₀)`) on
`projectiveSpace K 3`, constructed by transporting the height-one coordinate prime `(Yⱼ)` of
`Spec K[Y₀, Y₁, Y₂]` across `(projectiveSpaceChartIsoSpec K 3 0).inv` and embedding into
`projectiveSpace K 3` via `CodimensionOnePoint.mapOfIsOpenImmersion`. -/
@[no_expose]
noncomputable def projectiveThreeCoordHyperplane (K : Type u) [Field K] (j : Fin 3) :
    TauCeti.AlgebraicGeometry.CodimensionOnePoint (projectiveSpace K 3) :=
  TauCeti.AlgebraicGeometry.CodimensionOnePoint.mapOfIsOpenImmersion
    (projectiveSpaceBasicOpen K 3 0).ι
    ⟨(projectiveSpaceChartIsoSpec K 3 0).inv (specMvPolynomialCoordPoint K j),
      (coheight_eq_of_isOpenImmersion (projectiveSpaceChartIsoSpec K 3 0).inv).trans
        (coheight_specMvPolynomialCoordPoint K j)⟩

/-- Each coordinate hyperplane generic point `projectiveThreeCoordHyperplane K j` lies in the
zeroth standard affine chart `projectiveSpaceBasicOpen K 3 0`. -/
theorem projectiveThreeCoordHyperplane_mem_basicOpen_zero (K : Type u) [Field K] (j : Fin 3) :
    (projectiveThreeCoordHyperplane K j : projectiveSpace K 3) ∈
      projectiveSpaceBasicOpen K 3 0 := by
  rw [projectiveThreeCoordHyperplane,
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.coe_mapOfIsOpenImmersion]
  exact ((projectiveSpaceChartIsoSpec K 3 0).inv (specMvPolynomialCoordPoint K j)).property

/-- The three coordinate hyperplane codimension-one points on `projectiveSpace K 3` are pairwise
distinct. -/
theorem projectiveThreeCoordHyperplane_injective (K : Type u) [Field K] :
    Function.Injective (projectiveThreeCoordHyperplane K) := by
  intro j₁ j₂ h
  have hchart :=
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.mapOfIsOpenImmersion_injective
      (projectiveSpaceBasicOpen K 3 0).ι h
  have hval : (projectiveSpaceChartIsoSpec K 3 0).inv (specMvPolynomialCoordPoint K j₁) =
      (projectiveSpaceChartIsoSpec K 3 0).inv (specMvPolynomialCoordPoint K j₂) :=
    congrArg Subtype.val hchart
  have hspec := (projectiveSpaceChartIsoSpec K 3 0).inv.isOpenEmbedding.injective hval
  have hideal : Ideal.span ({MvPolynomial.X j₁} : Set (MvPolynomial (Fin 3) K)) =
      Ideal.span {MvPolynomial.X j₂} :=
    congrArg PrimeSpectrum.asIdeal hspec
  have hmem : (MvPolynomial.X j₁ : MvPolynomial (Fin 3) K) ∈
      Ideal.span ({MvPolynomial.X j₂} : Set (MvPolynomial (Fin 3) K)) :=
    hideal ▸ Ideal.subset_span rfl
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  by_contra hne
  have hev := congrArg (MvPolynomial.eval fun k : Fin 3 ↦ if k = j₂ then (0 : K) else 1) hq
  simp [hne] at hev

/-- Two coordinate hyperplane points on `projectiveSpace K 3` coincide if and only if their
indices agree. -/
@[simp, grind =]
theorem projectiveThreeCoordHyperplane_inj {K : Type u} [Field K] {j₁ j₂ : Fin 3} :
    projectiveThreeCoordHyperplane K j₁ = projectiveThreeCoordHyperplane K j₂ ↔ j₁ = j₂ :=
  (projectiveThreeCoordHyperplane_injective K).eq_iff

/-- Projective `3`-space `projectiveSpace K 3` has at least two distinct codimension-one points. -/
instance instNontrivialCodimensionOnePointProjectiveSpaceThree (K : Type u) [Field K] :
    Nontrivial (TauCeti.AlgebraicGeometry.CodimensionOnePoint (projectiveSpace K 3)) :=
  ⟨projectiveThreeCoordHyperplane K 0, projectiveThreeCoordHyperplane K 1,
    fun h ↦ absurd ((projectiveThreeCoordHyperplane_injective K) h) (by decide)⟩

/-- The Weil divisor group `SchemeWeilDivisor (projectiveSpace K 3)` is nontrivial over every
field `K`. -/
instance instNontrivialSchemeWeilDivisorProjectiveSpaceThree (K : Type u) [Field K] :
    Nontrivial (TauCeti.AlgebraicGeometry.SchemeWeilDivisor (projectiveSpace K 3)) :=
  ⟨TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (projectiveThreeCoordHyperplane K 0), 0, fun h ↦ by
    have hcoeff := congrArg (fun D ↦ TauCeti.AlgebraicGeometry.WeilDivisor.coeff D
      (projectiveThreeCoordHyperplane K 0)) h
    simp at hcoeff⟩

/-- Every coordinate hyperplane prime Weil divisor on `projectiveSpace K 3` is nonzero. -/
@[simp]
theorem ofPoint_projectiveThreeCoordHyperplane_ne_zero (K : Type u) [Field K] (j : Fin 3) :
    TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (projectiveThreeCoordHyperplane K j) ≠ 0 :=
  fun h ↦ by
    have hcoeff := congrArg (fun D ↦ TauCeti.AlgebraicGeometry.WeilDivisor.coeff D
      (projectiveThreeCoordHyperplane K j)) h
    simp at hcoeff

/-- Every coordinate hyperplane prime Weil divisor on `projectiveSpace K 3` is `ℤ`-torsion-free in
`SchemeWeilDivisor (projectiveSpace K 3)`. -/
@[grind =]
theorem zsmul_ofPoint_projectiveThreeCoordHyperplane_eq_zero_iff
    (K : Type u) [Field K] (j : Fin 3) (m : ℤ) :
    m • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (projectiveThreeCoordHyperplane K j) = 0 ↔
      m = 0 := by
  simp

/-- Hyperplane Weil divisor class `[H]` in the Weil divisor class group of `projectiveSpace K 3`. -/
noncomputable def projectiveThreeHyperplaneClass (K : Type u) [Field K] :
    (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme
      (projectiveSpace K 3)).ClassGroup :=
  (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme (projectiveSpace K 3)).divisorClass
    (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (projectiveThreeCoordHyperplane K 0))

/-- Definitional unfolding of `projectiveThreeHyperplaneClass K` as the divisor class of the
zeroth coordinate hyperplane on `projectiveSpace K 3`. -/
theorem projectiveThreeHyperplaneClass_def (K : Type u) [Field K] :
    projectiveThreeHyperplaneClass K =
      (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme
        (projectiveSpace K 3)).divisorClass
        (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (projectiveThreeCoordHyperplane K 0)) := rfl

/-- The hyperplane Weil divisor class `[H]` on `projectiveSpace K 3` is `ℤ`-torsion-free in
`Cl(ℙ³_K)`. -/
@[simp, grind =]
theorem zsmul_projectiveThreeHyperplaneClass_eq_zero_iff (K : Type u) [Field K] (m : ℤ) :
    m • projectiveThreeHyperplaneClass K = 0 ↔ m = 0 := by
  rw [projectiveThreeHyperplaneClass_def]
  exact Scheme.zsmul_divisorClass_ofPoint_eq_zero_iff K (projectiveThreeCoordHyperplane K 0) m

/-- The hyperplane Weil divisor class `[H]` on `projectiveSpace K 3` is nonzero. -/
@[simp]
theorem projectiveThreeHyperplaneClass_ne_zero (K : Type u) [Field K] :
    projectiveThreeHyperplaneClass K ≠ 0 := by
  intro h
  have h1 : (1 : ℤ) • projectiveThreeHyperplaneClass K = 0 := by rw [one_smul, h]
  exact one_ne_zero ((zsmul_projectiveThreeHyperplaneClass_eq_zero_iff K 1).mp h1)

/-- The Weil divisor class group `Cl(ℙ³_K)` of `projectiveSpace K 3` is nontrivial over every
field `K`. -/
instance instNontrivialWeilClassGroupProjectiveSpaceThree (K : Type u) [Field K] :
    Nontrivial (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme
      (projectiveSpace K 3)).ClassGroup :=
  ⟨projectiveThreeHyperplaneClass K, 0, projectiveThreeHyperplaneClass_ne_zero K⟩

/-- Canonical Weil divisor class `[K_{ℙ³_K}] = -4 [H]` in the Weil divisor class group of
`projectiveSpace K 3`. -/
noncomputable def projectiveThreeCanonicalClass (K : Type u) [Field K] :
    (TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme
      (projectiveSpace K 3)).ClassGroup :=
  -(4 : ℤ) • projectiveThreeHyperplaneClass K

/-- Definitional unfolding of `projectiveThreeCanonicalClass K` as `-4 • [H]`. -/
theorem projectiveThreeCanonicalClass_def (K : Type u) [Field K] :
    projectiveThreeCanonicalClass K = -(4 : ℤ) • projectiveThreeHyperplaneClass K := rfl

/-- Equivalently, `projectiveThreeCanonicalClass K` equals the negation of
`4 • projectiveThreeHyperplaneClass K`. -/
theorem projectiveThreeCanonicalClass_eq_neg_zsmul (K : Type u) [Field K] :
    projectiveThreeCanonicalClass K = -((4 : ℤ) • projectiveThreeHyperplaneClass K) :=
  neg_smul (4 : ℤ) (projectiveThreeHyperplaneClass K)

/-- The canonical Weil divisor class `[K_{ℙ³_K}] = -4 [H]` on `projectiveSpace K 3` is nonzero. -/
@[simp]
theorem projectiveThreeCanonicalClass_ne_zero (K : Type u) [Field K] :
    projectiveThreeCanonicalClass K ≠ 0 := by
  rw [projectiveThreeCanonicalClass_def, Ne, zsmul_projectiveThreeHyperplaneClass_eq_zero_iff]
  decide

end CoordinateHyperplanesAndWeilClasses

end AlgebraicGeometry

end

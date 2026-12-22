module

public import PaperLib.AlgebraicGeometry.AbelianVariety.AlphaP
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import PaperLib.FieldTheory.FunctionField.Cartier
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.EffectiveDivisors
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.SeparatingCover
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# Albanese Varieties of Curves, Cartier Duals, and Oort's $a$-Number Formula

This module develops the Albanese--Jacobian and Cartier--Oort interface for smooth proper
geometrically integral curves over arbitrary and positive-characteristic perfect ground fields:

1. **Albanese invariance and two-chart curve bridges (under standard Lean axioms)**:
   - Invariance of topological Krull dimension (`IsAlbanese.dim_eq`), $a$-number
     (`IsAlbanese.aNumber_eq`), and $p$-rank (`IsAlbanese.pRank_eq`) across any two Albanese
     varieties of a pointed $K$-scheme via `IsAlbanese.uniqueUpToIso`.
   - Canonical construction of a $k$-rational point and `Over (Spec (.of k))` section
     `twoChartModel.sectionOfDegreeOnePlace` on the regular proper two-chart curve model
     `TauCeti.AlgebraicGeometry.twoChartModel hF hx` from any place `P : Place k F` of degree `1`,
     together with smooth proper variety structure (`twoChartModel.isSmoothProperVarietyOver`)
     and geometric integrality over perfect fields
     (`twoChartModel.isGeometricallyIntegralVarietyOver_of_degree_one_place`,
     `twoChartModel.geometricallyIntegral_of_degree_one_place`).
2. **Canonical `PaperLib` megatheorem pillars**:
   - `exists_albanese_of_smoothProperCurve` (Weil 1948; Milne, *Jacobian Varieties*, Theorem 1.1
     and Theorem 6.1): every smooth proper geometrically integral curve `C` over a field `K`
     equipped with a $K$-rational base point `x₀` admits an Albanese variety `(J, a)` over `K`
     satisfying `IsAlbanese x₀ a` and `J.dim = C.genus K`.
   - `oort_aNumber_and_pRank_of_isAlbanese` (Oda 1969, Corollary 5.11; Oort 1974; Serre 1958,
     Proposition 9 and Section 10): for any Albanese variety `(J, a)` of a smooth proper
     geometrically integral curve `(C, x₀)` over a perfect field `K` of prime characteristic `p`,
     `aNumber p J = PaperLib.FunctionField.aNumber K C.functionField p` and, for every
     `N ≥ C.genus K`, `pRank p J = PaperLib.FunctionField.cartierRank K C.functionField p N`.
3. **Corollaries (`@[megatheorem_corollary]`)**:
   - Rank-nullity and genus bounds for `aNumber p J` and `pRank p J`
     (`oort_aNumber_add_cartierRank_one`, `oort_aNumber_eq_genus_sub_cartierRank_one`,
     `oort_pRank_eq_cartierRank_genus`, `oort_aNumber_add_pRank_le_genus`,
     `oort_aNumber_le_genus`, `oort_pRank_le_genus`), joint existence with Oort invariants
     (`exists_albanese_with_oort_invariants`), and function-field specializations on
     `TauCeti.AlgebraicGeometry.twoChartModel`
     (`twoChartModel.exists_albanese_twoChartModel_of_degree_one_place`,
     `twoChartModel.aNumber_and_pRank_of_isAlbanese`,
     `twoChartModel.exists_albanese_aNumber_and_pRank`).
4. **Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - Genus-`0` / dimension-`0` base cases on `Spec K` and `projectiveLine K`
     (`albanese_and_invariants_trivial`, `oort_invariants_projectiveLine`).
   - Genus-`1` unconditional Albanese existence on projective Weierstrass elliptic curves over
     arbitrary fields (`exists_isAlbanese_self`, `isAlbanese_weierstrassCurve_projModel_zero`,
     `exists_albanese_weierstrassCurve_projModel`).
   - Characteristic-`2` supersingular Artin--Schreier Cartier vanishing on $y^2 - y = x^3$
     (`ArtinSchreierMonomial.regularCartier_functionField_two_three`,
     `ArtinSchreierMonomial.cartierRank_functionField_two_three`,
     `ArtinSchreierMonomial.aNumber_functionField_two_three`) and complete verification (under
     standard Lean axioms) on the supersingular elliptic curve $Y^2 + Y = X^3$ over $\mathbb{F}_2$
     (`exists_f2_supersingular_elliptic_albanese_and_cartier`).
   - Hypothesis-sharpness counterexamples showing that neither the exponent bound `C.genus K ≤ N`
     (`exists_smoothProperCurve_pRank_ne_cartierRank_zero`,
     `not_forall_pRank_eq_cartierRank_without_genus_le`) nor the universal property
     `IsAlbanese x₀ a` (`not_forall_pRank_eq_cartierRank_without_isAlbanese`) can be omitted from
     `oort_aNumber_and_pRank_of_isAlbanese`.

## Main declarations

In `namespace PaperLib.AlgebraicGeometry.AbelianVariety`:

* `IsAlbanese.dim_eq`, `IsAlbanese.aNumber_eq`, `IsAlbanese.pRank_eq`
* `twoChartModel.residueFieldAlgEquivOfDegreeOnePlace`,
  `twoChartModel.rationalPointOfDegreeOnePlace`, `twoChartModel.sectionOfDegreeOnePlace`,
  `twoChartModel.isProperVarietyOver`, `twoChartModel.isSmoothVarietyOver`,
  `twoChartModel.isSmoothProperVarietyOver`,
  `twoChartModel.isGeometricallyIntegralVarietyOver_of_degree_one_place`,
  `twoChartModel.geometricallyIntegral_of_degree_one_place`
* `exists_albanese_of_smoothProperCurve`, `oort_aNumber_and_pRank_of_isAlbanese`
* `oort_aNumber_add_cartierRank_one`, `oort_aNumber_eq_genus_sub_cartierRank_one`,
  `oort_pRank_eq_cartierRank_genus`, `oort_aNumber_add_pRank_le_genus`, `oort_aNumber_le_genus`,
  `oort_pRank_le_genus`, `exists_albanese_with_oort_invariants`,
  `twoChartModel.exists_albanese_twoChartModel_of_degree_one_place`,
  `twoChartModel.aNumber_and_pRank_of_isAlbanese`, `twoChartModel.exists_albanese_aNumber_and_pRank`
* `albanese_and_invariants_trivial`, `oort_invariants_projectiveLine`, `exists_isAlbanese_self`,
  `isAlbanese_weierstrassCurve_projModel_zero`, `exists_albanese_weierstrassCurve_projModel`,
  `ArtinSchreierMonomial.regularCartier_functionField_two_three`,
  `ArtinSchreierMonomial.cartierRank_functionField_two_three`,
  `ArtinSchreierMonomial.aNumber_functionField_two_three`,
  `exists_f2_supersingular_elliptic_albanese_and_cartier`,
  `exists_smoothProperCurve_pRank_ne_cartierRank_zero`,
  `not_forall_pRank_eq_cartierRank_without_genus_le`,
  `not_forall_pRank_eq_cartierRank_without_isAlbanese`

## References

* Gilberto B. Almeida Filho, Saeed Tafazolian, Stéfani C. Vieira, *$a$-Numbers, higher Cartier
  ranks and maximality of van der Geer-van der Vlugt curves*, arXiv:2610.17476 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.MonObj

universe u

namespace PaperLib.AlgebraicGeometry.AbelianVariety

/-- Scoped finite-dimensionality of `H¹(X, 𝒪_X)` for smooth proper connected curves over a field. -/
scoped instance instFiniteDimensionalCohomologyOneTrivialOfSmoothLocal (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [ConnectedSpace X] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1) :=
  TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_smooth K X

/-- Scoped finite-dimensionality of `H¹(X, 𝒪_X)` for smooth proper geometrically integral curves. -/
scoped instance instFiniteDimensionalCohomologyOneTrivialOfGeometricallyIntegralLocal
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  infer_instance

end PaperLib.AlgebraicGeometry.AbelianVariety

open scoped PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 1. Albanese Invariance & `twoChartModel` Curve-to-Albanese Helpers (under standard Lean
  axioms) -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

section AlbaneseInvariance

variable {K : Type u} [Field K] {X : Over (Spec (.of K))} {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X}
  {J₁ J₂ : AbelianVariety K} {a₁ : X ⟶ J₁.toOver} {a₂ : X ⟶ J₂.toOver}

/-- Any two Albanese varieties of the same pointed `K`-scheme `(X, x₀)` have the same topological
Krull dimension. -/
theorem IsAlbanese.dim_eq (h₁ : IsAlbanese x₀ a₁) (h₂ : IsAlbanese x₀ a₂) :
    J₁.dim = J₂.dim :=
  dim_eq_of_iso (h₁.uniqueUpToIso h₂)

/-- Over any field `K` of prime characteristic `p`, any two Albanese varieties of the same pointed
`K`-scheme `(X, x₀)` have the same `a`-number. -/
theorem IsAlbanese.aNumber_eq (p : ℕ) [Fact p.Prime] [CharP K p]
    (h₁ : IsAlbanese x₀ a₁) (h₂ : IsAlbanese x₀ a₂) :
    aNumber p J₁ = aNumber p J₂ :=
  aNumber_of_iso p (h₁.uniqueUpToIso h₂)

/-- Over any field `K`, any two Albanese varieties of the same pointed `K`-scheme `(X, x₀)` have
the same `p`-rank at every prime `p`. -/
theorem IsAlbanese.pRank_eq (p : ℕ) [Fact p.Prime]
    (h₁ : IsAlbanese x₀ a₁) (h₂ : IsAlbanese x₀ a₂) :
    pRank p J₁ = pRank p J₂ :=
  pRank_of_iso p (h₁.uniqueUpToIso h₂)

end AlbaneseInvariance

namespace twoChartModel

open TauCeti.AlgebraicGeometry.twoChartModel

section RationalPointAndSmoothness

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- At the codimension-one point of `twoChartModel hF hx` attached to a degree-`1` place
`P : Place k F`, the structure map from `k` to the residue field is bijective. -/
lemma bijective_algebraMap_residueField_of_degree_one_place
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    Function.Bijective (algebraMap k ((TauCeti.AlgebraicGeometry.twoChartModel hF hx).residueField
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx))) := by
  have hdeg : (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)).residueDegree
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx) = 1 := by
    rw [← degree_equivPlace (hF := hF) (hx := hx) hxt, Equiv.apply_symm_apply, hP]
  rwa [Scheme.residueDegree_over_eq_finrank (TauCeti.AlgebraicGeometry.twoChartModel hF hx),
    Algebra.finrank_eq_one_iff_bijective_algebraMap] at hdeg

/-- Canonical `k`-algebra isomorphism from the residue field of
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` at the codimension-one point corresponding to a
degree-`1` place `P : Place k F` onto `k`. -/
@[expose] noncomputable def residueFieldAlgEquivOfDegreeOnePlace
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).residueField
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective
    (Algebra.ofId k ((TauCeti.AlgebraicGeometry.twoChartModel hF hx).residueField
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx)))
    (bijective_algebraMap_residueField_of_degree_one_place hF hx hxt P hP)).symm

/-- Definitional unfolding of `residueFieldAlgEquivOfDegreeOnePlace`. -/
theorem residueFieldAlgEquivOfDegreeOnePlace_def
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    residueFieldAlgEquivOfDegreeOnePlace hF hx hxt P hP =
      (AlgEquiv.ofBijective
        (Algebra.ofId k ((TauCeti.AlgebraicGeometry.twoChartModel hF hx).residueField
          (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
            CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
              TauCeti.AlgebraicGeometry.twoChartModel hF hx)))
        (bijective_algebraMap_residueField_of_degree_one_place hF hx hxt P hP)).symm :=
  rfl

/-- Canonical `k`-rational point of `TauCeti.AlgebraicGeometry.twoChartModel hF hx` associated to
a degree-`1` place `P : Place k F`. -/
@[expose] noncomputable def rationalPointOfDegreeOnePlace
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)).RationalPoint k :=
  (TauCeti.AlgebraicGeometry.twoChartModel hF hx).rationalPointEquivSigmaAlgHom.symm
    ⟨(((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx),
      (residueFieldAlgEquivOfDegreeOnePlace hF hx hxt P hP).toAlgHom⟩

/-- Definitional unfolding of `rationalPointOfDegreeOnePlace`. -/
theorem rationalPointOfDegreeOnePlace_def
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    rationalPointOfDegreeOnePlace hF hx hxt P hP =
      (TauCeti.AlgebraicGeometry.twoChartModel hF hx).rationalPointEquivSigmaAlgHom.symm
        ⟨(((equivPlace (hF := hF) (hx := hx) hxt).symm P :
            CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
              TauCeti.AlgebraicGeometry.twoChartModel hF hx),
          (residueFieldAlgEquivOfDegreeOnePlace hF hx hxt P hP).toAlgHom⟩ :=
  rfl

@[simp, grind =]
theorem rationalPointOfDegreeOnePlace_hom_closedPoint
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (rationalPointOfDegreeOnePlace hF hx hxt P hP).hom (IsLocalRing.closedPoint k) =
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx) := by
  rw [← Scheme.rationalPointEquivSigmaAlgHom_apply_fst, rationalPointOfDegreeOnePlace_def,
    Equiv.apply_symm_apply]

lemma specMap_algebraMap_self_eq_id (R : Type u) [CommRing R] :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- Canonical pointed morphism
`𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k))`
in `Over (Spec (.of k))` associated to a degree-`1` place `P : Place k F`. -/
@[expose] noncomputable def sectionOfDegreeOnePlace
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    𝟙_ (Over (Spec (.of k))) ⟶
      Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
  Over.homMk (rationalPointOfDegreeOnePlace hF hx hxt P hP).hom
    ((rationalPointOfDegreeOnePlace hF hx hxt P hP).comp_eq.trans
      ((specMap_algebraMap_self_eq_id k).trans Over.tensorUnit_hom.symm))

/-- Definitional unfolding of `sectionOfDegreeOnePlace`. -/
theorem sectionOfDegreeOnePlace_def
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    sectionOfDegreeOnePlace hF hx hxt P hP =
      Over.homMk (rationalPointOfDegreeOnePlace hF hx hxt P hP).hom
        ((rationalPointOfDegreeOnePlace hF hx hxt P hP).comp_eq.trans
          ((specMap_algebraMap_self_eq_id k).trans Over.tensorUnit_hom.symm)) :=
  rfl

@[simp, grind =]
theorem sectionOfDegreeOnePlace_left
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (sectionOfDegreeOnePlace hF hx hxt P hP).left =
      (rationalPointOfDegreeOnePlace hF hx hxt P hP).hom :=
  rfl

/-- The underlying scheme morphism of `sectionOfDegreeOnePlace` is a section of the structure
morphism `TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)`. -/
@[reassoc]
theorem sectionOfDegreeOnePlace_left_comp_over
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (sectionOfDegreeOnePlace hF hx hxt P hP).left ≫
        (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) =
      𝟙 (Spec (.of k)) := by
  simpa only [Over.tensorUnit_hom, Over.mk_hom] using (sectionOfDegreeOnePlace hF hx hxt P hP).w

theorem sectionOfDegreeOnePlace_left_closedPoint
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (sectionOfDegreeOnePlace hF hx hxt P hP).left (IsLocalRing.closedPoint k) =
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx) := by
  rw [sectionOfDegreeOnePlace_left, rationalPointOfDegreeOnePlace_hom_closedPoint]

/-- Distinct degree-`1` places of `F / k` induce distinct sections in `Over (Spec (.of k))`. -/
theorem sectionOfDegreeOnePlace_injective
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    {P₁ P₂ : Place k F} (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1)
    (heq : sectionOfDegreeOnePlace hF hx hxt P₁ hP₁ =
      sectionOfDegreeOnePlace hF hx hxt P₂ hP₂) :
    P₁ = P₂ := by
  have hpt : (((equivPlace (hF := hF) (hx := hx) hxt).symm P₁ :
      CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
        TauCeti.AlgebraicGeometry.twoChartModel hF hx) =
      (((equivPlace (hF := hF) (hx := hx) hxt).symm P₂ :
        CodimensionOnePoint (TauCeti.AlgebraicGeometry.twoChartModel hF hx)) :
          TauCeti.AlgebraicGeometry.twoChartModel hF hx) := by
    rw [← sectionOfDegreeOnePlace_left_closedPoint hF hx hxt P₁ hP₁,
      ← sectionOfDegreeOnePlace_left_closedPoint hF hx hxt P₂ hP₂, heq]
  exact (equivPlace (hF := hF) (hx := hx) hxt).symm.injective (Subtype.ext hpt)

/-- For `x ∈ F` transcendental over `k`, the two-chart model
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` is a proper variety over `k`. -/
theorem isProperVarietyOver {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsProperVarietyOver k := by
  let _ := hxt
  have : IsProper (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) := isProper
  exact Scheme.IsProperVarietyOver.of_isProper k

/-- Over a perfect ground field `k`, for `x ∈ F` transcendental over `k`, the two-chart model
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` is a smooth variety over `k`. -/
theorem isSmoothVarietyOver [PerfectField k] {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0}
    (hxt : Transcendental k x) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsSmoothVarietyOver k := by
  have : (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsVarietyOver k :=
    (isProperVarietyOver hxt).toIsVarietyOver
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  have : Smooth (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth 1
      (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k))
  exact ⟨⟩

/-- Over a perfect ground field `k`, for `x ∈ F` transcendental over `k`, the two-chart model
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` is a smooth proper variety over `k`. -/
theorem isSmoothProperVarietyOver [PerfectField k] {hF : IsFunctionField k F} {x : F}
    {hx : x ≠ 0} (hxt : Transcendental k x) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsSmoothProperVarietyOver k :=
  (Scheme.isSmoothProperVarietyOver_iff_isSmoothVarietyOver_and_isProperVarietyOver k).mpr
    ⟨isSmoothVarietyOver hxt, isProperVarietyOver hxt⟩

private lemma isGeometricallyIntegralVarietyOver_of_overSection [PerfectField k]
    {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0} (hxt : Transcendental k x)
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶
      Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k))) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsGeometricallyIntegralVarietyOver k := by
  have : (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsSmoothVarietyOver k :=
    isSmoothVarietyOver hxt
  have hx₀ : x₀.left ≫ (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) =
      𝟙 (Spec (.of k)) := by
    simpa only [Over.tensorUnit_hom, Over.mk_hom] using x₀.w
  exact Scheme.IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section k hx₀

/-- Over a perfect ground field `k`, any degree-`1` place `P : Place k F` makes the two-chart model
`TauCeti.AlgebraicGeometry.twoChartModel hF hx` (for `x` transcendental over `k`) a geometrically
integral variety over `k`. -/
theorem isGeometricallyIntegralVarietyOver_of_degree_one_place [PerfectField k]
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx).IsGeometricallyIntegralVarietyOver k :=
  isGeometricallyIntegralVarietyOver_of_overSection hxt
    (sectionOfDegreeOnePlace hF hx hxt P hP)

/-- Over a perfect ground field `k`, any degree-`1` place `P : Place k F` implies that the
structure morphism `TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)` (for `x`
transcendental over `k`) is geometrically integral. -/
theorem geometricallyIntegral_of_degree_one_place [PerfectField k]
    (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    (P : Place k F) (hP : P.degree = 1) :
    GeometricallyIntegral (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
  (isGeometricallyIntegralVarietyOver_of_degree_one_place hF hx hxt P hP).toGeometricallyIntegral

end RationalPointAndSmoothness

end twoChartModel

/-! ### 2. Canonical `PaperLib` Megatheorem Pillars -/

/-- **Existence of the Albanese--Jacobian variety of a pointed smooth proper geometrically integral
curve** (Weil 1948, *Variétés abéliennes et courbes algébriques*; Milne, *Jacobian Varieties*, in
*Arithmetic Geometry*, Springer, 1986, Theorem 1.1 and Theorem 6.1):

Let `C` be a smooth proper geometrically integral curve over an arbitrary ground field `K` equipped
with a `K`-rational base point `x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))`. Then
there exists an abelian variety `J` over `K` (namely `Pic⁰_{C/K}`) together with a pointed
Abel--Jacobi morphism `a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver` satisfying the universal
Albanese property `AbelianVariety.IsAlbanese x₀ a` and having dimension equal to the cohomological
genus `C.genus K = dim_K H¹(C, 𝒪_C)`.

Justification: Proving this theorem from first principles requires > 5,000 LOC of absent
relative Picard functor representability, descent, autoduality, and Abel--Jacobi infrastructure
for smooth proper curves over arbitrary ground fields (Weil's symmetric-power group chunk or
Grothendieck–Murre representability of `Pic⁰_{C/K}`, Mumford's seesaw theorem, and Zariski
tangent-space identification `T₀ Pic⁰_{C/K} ≅ H¹(C, 𝒪_C)`). -/
megatheorem exists_albanese_of_smoothProperCurve {K : Type u} [Field K] (C : Scheme.{u})
    [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [GeometricallyIntegral (C ↘ Spec (.of K))]
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) :
    ∃ (J : AbelianVariety K) (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver),
      AbelianVariety.IsAlbanese x₀ a ∧ J.dim = C.genus K

/-- **Oda--Oort--Serre Cartier comparison for the `a`-number and `p`-rank of the Albanese variety
of a curve** (Serre 1958, *Sur la topologie des variétés algébriques en caractéristique `p`*,
Proposition 9 and Section 10; Oda 1969, *The first de Rham cohomology group and Dieudonné modules*,
Ann. Sci. Éc. Norm. Supér. (4) 2, Corollary 5.11; Oort 1974, *Subvarieties of moduli spaces*,
Invent. Math. 24):

Let `K` be a perfect field of prime characteristic `p`, let `C` be a smooth proper geometrically
integral curve over `K` with a `K`-rational point `x₀`, and let `(J, a)` be an Albanese variety of
`(C, x₀)` over `K`. Then:
1. The `a`-number `aNumber p J = dim_K Hom_{K-gp}(α_{p, K}, J)` equals the function-field Cartier
   kernel dimension `PaperLib.FunctionField.aNumber K C.functionField p =
   dim_K ker(𝒞 : H⁰(C, Ω¹_{C/K}) → H⁰(C, Ω¹_{C/K}))`.
2. For every exponent `N ≥ C.genus K`, the `p`-rank `pRank p J = dim_{𝔽_p} J(K̄)[p]` equals the
   stable `N`-th Cartier rank `PaperLib.FunctionField.cartierRank K C.functionField p N =
   dim_K im(𝒞^N)`.

Justification: Proving this comparison from first principles requires > 5,000 LOC of absent
positive-characteristic scheme cohomology and Dieudonné theory: Serre duality identifying
`H¹(C, 𝒪_C)ˇ ≅ H⁰(C, Ω¹_{C/K})` with Frobenius transpose equal to the regular Cartier operator
`𝒞`, Oda's Dieudonné–de Rham comparison identifying `Hom_{K-gp}(α_{p, K}, Pic⁰_{C/K})` with
`ker(F* : H¹(C, 𝒪_C) → H¹(C, 𝒪_C))`, and Serre's logarithmic-derivative identification of
`Pic⁰(C_{K̄})[p]` with Cartier-fixed regular differentials over `K̄`. -/
megatheorem oort_aNumber_and_pRank_of_isAlbanese {K : Type u} [Field K] [PerfectField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    aNumber p J = PaperLib.FunctionField.aNumber K C.functionField p ∧
      ∀ N : ℕ, C.genus K ≤ N →
        pRank p J = PaperLib.FunctionField.cartierRank K C.functionField p N

/-! ### 3. `@[megatheorem_corollary]` Consequences -/

section MegatheoremCorollaries

variable {K : Type u} [Field K] [PerfectField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Rank-nullity identity for the `a`-number of the Albanese variety of a curve**:
`aNumber p J + rk(𝒞) = C.genus K`. -/
@[megatheorem_corollary]
theorem oort_aNumber_add_cartierRank_one (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    aNumber p J + PaperLib.FunctionField.cartierRank K C.functionField p 1 = C.genus K := by
  dsimp only
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have hF : TauCeti.IsFunctionField K C.functionField := Scheme.IsCurveOver.isFunctionField
  have hex : IsIntegrallyClosedIn K C.functionField :=
    TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  rw [(oort_aNumber_and_pRank_of_isAlbanese p C ha).1,
    PaperLib.FunctionField.aNumber_add_cartierRank_one hF hex p,
    ← C.genus_eq_genus_functionField_of_smooth]

/-- **Oort's `a`-number formula in terms of genus and first Cartier rank**:
`aNumber p J = C.genus K - rk(𝒞)`. -/
@[megatheorem_corollary]
theorem oort_aNumber_eq_genus_sub_cartierRank_one (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    aNumber p J = C.genus K - PaperLib.FunctionField.cartierRank K C.functionField p 1 := by
  dsimp only
  have h := oort_aNumber_add_cartierRank_one p C ha
  omega

/-- **Stable Cartier-rank formula for the `p`-rank at `N = C.genus K`**:
`pRank p J = rk(𝒞^g)`. -/
@[megatheorem_corollary]
theorem oort_pRank_eq_cartierRank_genus (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    pRank p J = PaperLib.FunctionField.cartierRank K C.functionField p (C.genus K) :=
  (oort_aNumber_and_pRank_of_isAlbanese p C ha).2 (C.genus K) le_rfl

/-- **Fundamental inequality `a(J) + f(J) ≤ g(C)`** for the `a`-number and `p`-rank of the
Albanese variety `J` of a smooth proper geometrically integral curve `C` over a perfect field `K`
of prime characteristic `p`. -/
@[megatheorem_corollary]
theorem oort_aNumber_add_pRank_le_genus (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    aNumber p J + pRank p J ≤ C.genus K := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have hF : TauCeti.IsFunctionField K C.functionField := Scheme.IsCurveOver.isFunctionField
  have hpRank : pRank p J =
      PaperLib.FunctionField.cartierRank K C.functionField p (max (C.genus K) 1) :=
    (oort_aNumber_and_pRank_of_isAlbanese p C ha).2 (max (C.genus K) 1) (le_max_left _ _)
  have hle : PaperLib.FunctionField.cartierRank K C.functionField p (max (C.genus K) 1) ≤
      PaperLib.FunctionField.cartierRank K C.functionField p 1 :=
    PaperLib.FunctionField.cartierRank_antitone hF p (le_max_right (C.genus K) 1)
  have hsum := oort_aNumber_add_cartierRank_one p C ha
  omega

/-- The `a`-number of the Albanese variety of a smooth proper geometrically integral curve `C` is
at most `C.genus K`. -/
@[megatheorem_corollary]
theorem oort_aNumber_le_genus (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    aNumber p J ≤ C.genus K := by
  have h := oort_aNumber_add_pRank_le_genus p C ha
  omega

/-- The `p`-rank of the Albanese variety of a smooth proper geometrically integral curve `C` is
at most `C.genus K`. -/
@[megatheorem_corollary]
theorem oort_pRank_le_genus (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    pRank p J ≤ C.genus K := by
  have h := oort_aNumber_add_pRank_le_genus p C ha
  omega

/-- **Joint Albanese existence and Oort Cartier formulas** for a pointed smooth proper
geometrically integral curve `(C, x₀)` over a perfect field `K` of prime characteristic `p`. -/
@[megatheorem_corollary]
theorem exists_albanese_with_oort_invariants (C : Scheme.{u}) [C.Over (Spec (.of K))]
    [IsProper (C ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) :
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    ∃ (J : AbelianVariety K) (a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver),
      AbelianVariety.IsAlbanese x₀ a ∧
        J.dim = C.genus K ∧
        aNumber p J = PaperLib.FunctionField.aNumber K C.functionField p ∧
        aNumber p J = C.genus K - PaperLib.FunctionField.cartierRank K C.functionField p 1 ∧
        ∀ N : ℕ, C.genus K ≤ N →
          pRank p J = PaperLib.FunctionField.cartierRank K C.functionField p N := by
  dsimp only
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  obtain ⟨J, a, ha, hdim⟩ := exists_albanese_of_smoothProperCurve C x₀
  obtain ⟨haNum, hpRank⟩ := oort_aNumber_and_pRank_of_isAlbanese p C ha
  exact ⟨J, a, ha, hdim, haNum, oort_aNumber_eq_genus_sub_cartierRank_one p C ha, hpRank⟩

end MegatheoremCorollaries

namespace twoChartModel

open TauCeti.AlgebraicGeometry.twoChartModel

section FunctionFieldAlbaneseCorollaries

variable {k F : Type u} [Field k] [PerfectField k] [Field F] [Algebra k F]

/-- **Existence of an Albanese--Jacobian variety for the two-chart model of a function field**
equipped with a degree-`1` place over a perfect ground field `k`. -/
@[megatheorem_corollary]
theorem exists_albanese_twoChartModel_of_degree_one_place
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : x ≠ 0) (hxt : Transcendental k x) (P : Place k F) (hP : P.degree = 1) :
    ∃ (J : AbelianVariety k)
        (a : Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) ⟶ J.toOver),
      AbelianVariety.IsAlbanese (sectionOfDegreeOnePlace hF hx hxt P hP) a ∧
        J.dim = genus k F := by
  have : IsProper (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) := isProper
  have : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_one_of_perfectField hxt
  have : GeometricallyIntegral (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
    geometricallyIntegral_of_degree_one_place hF hx hxt P hP
  obtain ⟨J, a, ha, hdim⟩ := exists_albanese_of_smoothProperCurve
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx) (sectionOfDegreeOnePlace hF hx hxt P hP)
  exact ⟨J, a, ha, hdim.trans (congrArg (Nat.cast : ℕ → WithBot ℕ∞) (genus_eq_genus hxt hex))⟩

/-- **Oort's `a`-number and `p`-rank formulas on
`TauCeti.AlgebraicGeometry.twoChartModel hF hx`**, transported directly to the Cartier invariants
of `F` along `TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv`. -/
@[megatheorem_corollary]
theorem aNumber_and_pRank_of_isAlbanese (p : ℕ) [Fact p.Prime] [CharP k p]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)
    {x₀ : 𝟙_ (Over (Spec (.of k))) ⟶
      Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k))}
    {J : AbelianVariety k}
    {a : Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x₀ a) :
    aNumber p J = PaperLib.FunctionField.aNumber k F p ∧
      (∀ N : ℕ, genus k F ≤ N → pRank p J = PaperLib.FunctionField.cartierRank k F p N) ∧
      aNumber p J = genus k F - PaperLib.FunctionField.cartierRank k F p 1 := by
  have : IsProper (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) := isProper
  have : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_one_of_perfectField hxt
  have : GeometricallyIntegral (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) :=
    (isGeometricallyIntegralVarietyOver_of_overSection hxt x₀).toGeometricallyIntegral
  obtain ⟨haNum, hpRank⟩ := oort_aNumber_and_pRank_of_isAlbanese p
    (TauCeti.AlgebraicGeometry.twoChartModel hF hx) ha
  let e := functionFieldEquiv (hF := hF) (hx := hx) hxt
  have he_a : PaperLib.FunctionField.aNumber k F p =
      PaperLib.FunctionField.aNumber k
        (TauCeti.AlgebraicGeometry.twoChartModel hF hx).functionField p :=
    PaperLib.FunctionField.aNumber_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes p
  have haF : aNumber p J = PaperLib.FunctionField.aNumber k F p := haNum.trans he_a.symm
  refine ⟨haF, fun N hN ↦ ?_,
    haF.trans (PaperLib.FunctionField.aNumber_eq_genus_sub_cartierRank_one hF hex p)⟩
  have hN' : (TauCeti.AlgebraicGeometry.twoChartModel hF hx).genus k ≤ N :=
    (genus_eq_genus hxt hex).trans_le hN
  exact (hpRank N hN').trans
    (PaperLib.FunctionField.cartierRank_eq_of_ringEquiv
      (RingEquiv.refl k) e.toRingEquiv e.commutes p N).symm

/-- **Combined Albanese existence and Oort Cartier formulas for a function field `F / k`** with a
degree-`1` place over a perfect field `k` of prime characteristic `p`. -/
@[megatheorem_corollary]
theorem exists_albanese_aNumber_and_pRank (p : ℕ) [Fact p.Prime] [CharP k p]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : x ≠ 0) (hxt : Transcendental k x) (P : Place k F) (hP : P.degree = 1) :
    ∃ (J : AbelianVariety k)
        (a : Over.mk (TauCeti.AlgebraicGeometry.twoChartModel hF hx ↘ Spec (.of k)) ⟶ J.toOver),
      AbelianVariety.IsAlbanese (sectionOfDegreeOnePlace hF hx hxt P hP) a ∧
        J.dim = genus k F ∧
        aNumber p J = PaperLib.FunctionField.aNumber k F p ∧
        (∀ N : ℕ, genus k F ≤ N → pRank p J = PaperLib.FunctionField.cartierRank k F p N) ∧
        aNumber p J = genus k F - PaperLib.FunctionField.cartierRank k F p 1 := by
  obtain ⟨J, a, ha, hdim⟩ :=
    exists_albanese_twoChartModel_of_degree_one_place hF hex hx hxt P hP
  obtain ⟨haNum, hpRank, hsub⟩ := aNumber_and_pRank_of_isAlbanese p hF hex hx hxt ha
  exact ⟨J, a, ha, hdim, haNum, hpRank, hsub⟩

end FunctionFieldAlbaneseCorollaries

end twoChartModel

/-! ### 4. Base Cases (under standard Lean axioms) & Sharpness Counterexamples -/

namespace ArtinSchreierMonomial

open TauCeti.ArtinSchreierMonomial
open PaperLib.FunctionField

section CharTwoSupersingularWitness

/-- **Characteristic-`2` supersingular Cartier vanishing (under standard Lean axioms)**: on the
Artin--Schreier curve `y^2 - y = x^3` over any perfect field `k` of characteristic `2` (`g = 1`),
the regular Cartier operator vanishes identically on `H⁰(C, Ω¹) = k · dx`. -/
theorem regularCartier_functionField_two_three (k : Type*) [Field k] [PerfectField k]
    [CharP k 2] :
    have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
    regularCartier (k := k) (F := TauCeti.ArtinSchreierMonomial.FunctionField k 2 3) 2 = 0 := by
  dsimp only
  have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
  let F := TauCeti.ArtinSchreierMonomial.FunctionField k 2 3
  let hF := isFunctionField k 2 3
  let hex := isIntegrallyClosedIn k 2 3
  have := finiteDimensional_weilDifferentialFiltration hF (0 : Divisor k F)
  let ωx := weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF
    ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  have hωx_ne := weilDifferentialCotrace_ratFuncWeilDifferential_ne_zero hF
  obtain ⟨Pinf, hPinf, -, huniq⟩ := existsUnique_restrict_eq_infty k 2 3
  have hdiv : weilDifferentialDivisor hF hex ωx.property hωx_ne = 0 := by
    rw [weilDifferentialDivisor_weilDifferentialCotrace_ratFuncWeilDifferential hF hex,
      different_eq k 2 3 hPinf]
    refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun Q ↦ ?_
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_add,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero,
      ← Divisor.conorm_poles k F (IsFunctionField.ratFunc k) hF, Divisor.coeff_conorm]
    by_cases hQ : Q.restrict k (_root_.RatFunc k) = Place.infty k
    · obtain rfl : Q = Pinf := (huniq Q hQ).trans (huniq Pinf hPinf).symm
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, _root_.mul_one,
        ramificationIdx_eq_of_restrict_eq_infty hPinf, hPinf,
        Divisor.coeff_poles, Units.val_mk0, Place.ord_infty, _root_.RatFunc.intDegree_X]
      simp
    · rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne
          (fun h0 : Q = Pinf ↦ hQ (h0 ▸ hPinf)), mul_zero, add_zero, Divisor.coeff_poles]
      have hord : 0 ≤ (Q.restrict k (_root_.RatFunc k)).ord (_root_.RatFunc.X : _root_.RatFunc k) :=
        (Place.mem_integers_iff_ord_nonneg _).mp
          (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ))
      simp [max_eq_right
        (show -(Q.restrict k (_root_.RatFunc k)).ord _root_.RatFunc.X ≤ 0 by omega)]
  let ω₀ : ↥(weilDifferentialFiltration (0 : Divisor k F)) := ⟨ωx.val,
    (mem_weilDifferentialFiltration_iff_le_weilDifferentialDivisor hF hex ωx.property hωx_ne 0).mpr
      hdiv.ge⟩
  have hω₀_ne : ω₀ ≠ 0 := fun h0 ↦ hωx_ne (congrArg Subtype.val h0)
  have hCω₀ : regularCartier 2 ω₀ = 0 := Subtype.ext <| by
    rw [ZeroMemClass.coe_zero, ← coe_weilCartier_of_mem_zero]
    have hC0 := weilCartier_pow_X_ratFuncWeilDifferential (k := k) 2 ⟨0, by decide⟩
    simp only [pow_zero, map_one, one_apply_eq_self, show (0 : ℕ) ≠ 2 - 1 by decide,
      ↓reduceIte] at hC0
    have hCw : weilCartier 2 ωx = 0 := by
      rw [show ωx = weilDifferentialCotrace k F (IsFunctionField.ratFunc k) hF _ from rfl,
        weilCartier_weilDifferentialCotrace (IsFunctionField.ratFunc k) hF, hC0, map_zero]
    exact congrArg Subtype.val hCw
  have hspan : Submodule.span k ({ω₀} : Set _) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_singleton hω₀_ne, finrank_weilDifferentialFiltration_zero hF hex,
      genus_functionField_two_three k]
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : ω ∈ _)
  rw [map_smulₛₗ, hCω₀, smul_zero, LinearMap.zero_apply]

/-- On `y^2 - y = x^3` over a perfect field `k` of characteristic `2`, every positive iterate
`C^r` (`1 ≤ r`) has Cartier rank `0`. -/
theorem cartierRank_functionField_two_three (k : Type*) [Field k] [PerfectField k] [CharP k 2]
    {r : ℕ} (hr : 1 ≤ r) :
    have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
    cartierRank k (TauCeti.ArtinSchreierMonomial.FunctionField k 2 3) 2 r = 0 := by
  dsimp only
  have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
  have h1 : cartierRank k (TauCeti.ArtinSchreierMonomial.FunctionField k 2 3) 2 1 = 0 := by
    rw [cartierRank_eq_zero_iff (isFunctionField k 2 3) 2 1]
    exact LinearMap.ext fun ω ↦ by
      rw [regularCartierIterate_one_apply,
        LinearMap.congr_fun (regularCartier_functionField_two_three k) ω]
      simp only [LinearMap.zero_apply]
  have hle := cartierRank_antitone (isFunctionField k 2 3) 2 hr
  omega

/-- On `y^2 - y = x^3` over a perfect field `k` of characteristic `2`, the function-field
`a`-number equals `1`. -/
theorem aNumber_functionField_two_three (k : Type*) [Field k] [PerfectField k] [CharP k 2] :
    have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
    PaperLib.FunctionField.aNumber k
      (TauCeti.ArtinSchreierMonomial.FunctionField k 2 3) 2 = 1 := by
  dsimp only
  have : Fact (¬ 2 ∣ 3) := ⟨by decide⟩
  rw [aNumber_eq_genus_sub_cartierRank_one (isFunctionField k 2 3) (isIntegrallyClosedIn k 2 3) 2,
    genus_functionField_two_three k, cartierRank_functionField_two_three k le_rfl]

end CharTwoSupersingularWitness

end ArtinSchreierMonomial

section StandardLeanAxiomsBaseCasesAndSharpness

/-- **Dimension-`0` Albanese base case (under standard Lean axioms)**: on `Spec K` pointed by the
identity, the unit section `η[(trivial K).toOver]` has the Albanese property onto `trivial K`,
with dimension `0`, `a`-number `0` (in prime characteristic `p`), and `p`-rank `0`. -/
theorem albanese_and_invariants_trivial (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] :
    IsAlbanese (𝟙 (𝟙_ (Over (Spec (.of K))))) η[(trivial K).toOver] ∧
      (trivial K).dim = 0 ∧
      aNumber p (trivial K) = 0 ∧
      pRank p (trivial K) = 0 :=
  ⟨isAlbanese_trivial, dim_trivial K, aNumber_trivial K p, pRank_trivial K p⟩

/-- **Genus-`0` projective line invariant-matching base case (under standard Lean axioms)**: over
any perfect field `K` of prime characteristic `p`, `projectiveLine K` has cohomological genus `0`,
matching `(trivial K).dim`, and both `aNumber p (trivial K)` and `pRank p (trivial K)` vanish
identically, matching `PaperLib.FunctionField.aNumber K (projectiveLine K).functionField p` and
`PaperLib.FunctionField.cartierRank K (projectiveLine K).functionField p N` for every `N : ℕ`. -/
theorem oort_invariants_projectiveLine (K : Type u) [Field K] [PerfectField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    (projectiveLine K).genus K = 0 ∧
      (trivial K).dim = (projectiveLine K).genus K ∧
      aNumber p (trivial K) = PaperLib.FunctionField.aNumber K (projectiveLine K).functionField p ∧
      ∀ N : ℕ,
        pRank p (trivial K) =
          PaperLib.FunctionField.cartierRank K (projectiveLine K).functionField p N := by
  let e := projectiveLine.functionFieldEquiv K
  have hg : (projectiveLine K).genus K = 0 := projectiveLine.genus_eq_zero K
  have ha : PaperLib.FunctionField.aNumber K (projectiveLine K).functionField p = 0 := by
    rw [← PaperLib.FunctionField.aNumber_eq_of_ringEquiv
        (RingEquiv.refl K) e.toRingEquiv e.commutes p,
      PaperLib.FunctionField.aNumber_ratFunc]
  refine ⟨hg, ?_, by rw [aNumber_trivial, ha], fun N ↦ ?_⟩
  · rw [dim_trivial, hg, Nat.cast_zero]
  · rw [pRank_trivial,
      ← PaperLib.FunctionField.cartierRank_eq_of_ringEquiv
        (RingEquiv.refl K) e.toRingEquiv e.commutes p N,
      PaperLib.FunctionField.cartierRank_ratFunc]

private noncomputable def rightTranslate {K : Type u} [Field K]
    {G : Over (Spec (.of K))} [GrpObj G] (q : 𝟙_ (Over (Spec (.of K))) ⟶ G) : G ⟶ G :=
  CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ q) ≫ μ[G]

private lemma rightTranslate_comp {K : Type u} [Field K]
    {G : Over (Spec (.of K))} [GrpObj G]
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    rightTranslate x ≫ rightTranslate y =
      rightTranslate (CartesianMonoidalCategory.lift x y ≫ μ[G]) := by
  simp only [rightTranslate]
  have h1 : (CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ x) ≫ μ[G]) ≫
      CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ y) =
      CartesianMonoidalCategory.lift (𝟙 G)
        (CartesianMonoidalCategory.lift (toUnit G ≫ x) (toUnit G ≫ y)) ≫
        (α_ G G G).inv ≫ (μ[G] ▷ G) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hfst : (CartesianMonoidalCategory.lift (𝟙 G)
          (CartesianMonoidalCategory.lift (toUnit G ≫ x) (toUnit G ≫ y)) ≫
          (α_ G G G).inv) ≫ CartesianMonoidalCategory.fst (G ⊗ G) G =
          CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ x) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc, lift_fst, Category.comp_id]
      rw [whiskerRight_fst, ← Category.assoc (CartesianMonoidalCategory.lift _ _),
        ← Category.assoc _ (CartesianMonoidalCategory.fst (G ⊗ G) G) μ[G], hfst]
    · simp only [Category.assoc, lift_snd]
      rw [whiskerRight_snd, ← Category.assoc μ[G] (toUnit G) y,
        Subsingleton.elim (μ[G] ≫ toUnit G) (toUnit (G ⊗ G)),
        ← Category.assoc _ (toUnit (G ⊗ G)) y,
        Subsingleton.elim (CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ x) ≫ toUnit (G ⊗ G))
          (toUnit G)]
      simp
  have hassoc : (α_ G G G).inv ≫ (μ[G] ▷ G) ≫ μ[G] = (G ◁ μ[G]) ≫ μ[G] :=
    (Iso.inv_comp_eq (α_ G G G)).mpr (MonObj.mul_assoc G)
  have h2 : CartesianMonoidalCategory.lift (𝟙 G)
      (CartesianMonoidalCategory.lift (toUnit G ≫ x) (toUnit G ≫ y)) ≫ (G ◁ μ[G]) =
      CartesianMonoidalCategory.lift (𝟙 G)
        (toUnit G ≫ CartesianMonoidalCategory.lift x y ≫ μ[G]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
      have hl : CartesianMonoidalCategory.lift (toUnit G ≫ x) (toUnit G ≫ y) =
          toUnit G ≫ CartesianMonoidalCategory.lift x y := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, hl, Category.assoc,
        ← Category.assoc (CartesianMonoidalCategory.lift _ _)
          (CartesianMonoidalCategory.snd G (G ⊗ G)) μ[G], lift_snd, Category.assoc]
  rw [← Category.assoc _ _ μ[G], h1, Category.assoc, Category.assoc, hassoc, ← Category.assoc, h2]

private lemma rightTranslate_eta {K : Type u} [Field K]
    {G : Over (Spec (.of K))} [GrpObj G] :
    rightTranslate (η[G]) = 𝟙 G := by
  simp only [rightTranslate]
  have h : CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ η[G]) = (ρ_ G).inv ≫ (G ◁ η[G]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]

/-- **Self-Albanese property at any rational base point (under standard Lean axioms)**: for any
abelian variety `A` over a field `K` and any `K`-rational point
`p₀ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver`, translation by `-p₀` yields a `K`-scheme
isomorphism `τ : A.toOver ⟶ A.toOver` satisfying `IsAlbanese p₀ τ`. -/
theorem exists_isAlbanese_self {K : Type u} [Field K] (A : AbelianVariety K)
    (p₀ : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ τ : A.toOver ⟶ A.toOver, IsIso τ ∧ IsAlbanese p₀ τ := by
  let posMap : A.toOver ⟶ A.toOver := rightTranslate p₀
  let negMap : A.toOver ⟶ A.toOver := rightTranslate (p₀ ≫ ι[A.toOver])
  have hneg_pos : negMap ≫ posMap = 𝟙 A.toOver := by
    rw [rightTranslate_comp]
    have hl : CartesianMonoidalCategory.lift (p₀ ≫ ι[A.toOver]) p₀ =
        p₀ ≫ CartesianMonoidalCategory.lift ι[A.toOver] (𝟙 A.toOver) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc, GrpObj.left_inv, ← Category.assoc,
      Subsingleton.elim (p₀ ≫ toUnit A.toOver) (𝟙 _), Category.id_comp, rightTranslate_eta]
  have hpos_neg : posMap ≫ negMap = 𝟙 A.toOver := by
    rw [rightTranslate_comp]
    have hl : CartesianMonoidalCategory.lift p₀ (p₀ ≫ ι[A.toOver]) =
        p₀ ≫ CartesianMonoidalCategory.lift (𝟙 A.toOver) ι[A.toOver] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hl, Category.assoc, GrpObj.right_inv, ← Category.assoc,
      Subsingleton.elim (p₀ ≫ toUnit A.toOver) (𝟙 _), Category.id_comp, rightTranslate_eta]
  have hiso : IsIso negMap := ⟨⟨posMap, hneg_pos, hpos_neg⟩⟩
  have hp₀ : p₀ ≫ negMap = η[A.toOver] := by
    simp only [negMap, rightTranslate]
    have h1 : p₀ ≫ CartesianMonoidalCategory.lift (𝟙 A.toOver)
        (toUnit A.toOver ≫ p₀ ≫ ι[A.toOver]) =
        p₀ ≫ CartesianMonoidalCategory.lift (𝟙 A.toOver) ι[A.toOver] := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd]
        rw [← Category.assoc p₀ (toUnit A.toOver),
          Subsingleton.elim (p₀ ≫ toUnit A.toOver) (𝟙 _), Category.id_comp]
    rw [← Category.assoc, h1, Category.assoc, GrpObj.right_inv]
    have hu : p₀ ≫ toUnit A.toOver = 𝟙 _ := Subsingleton.elim _ _
    rw [← Category.assoc, hu, Category.id_comp]
  exact ⟨negMap, hiso, isAlbanese_of_isIso negMap hp₀⟩

private lemma genus_projModel_eq_one_aux {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.projModel).genus K = 1 := by
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of K)) := by
    rw [W.over_projModel]
    infer_instance
  have : FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial W.projModel).obj 1) :=
    TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_smooth K W.projModel
  rw [(W.projModel).genus_eq_genus_functionField_of_smooth]
  refine (@TauCeti.genus_eq_of_ringEquiv K K W.projModel.functionField W.toAffine.FunctionField
    _ _ _ _ (Scheme.functionFieldBaseAlgebra K W.projModel) _
    (RingEquiv.refl K) W.projModelFunctionFieldEquiv fun r ↦ ?_).symm.trans
    W.toAffine.genus_functionField
  rw [RingEquiv.refl_apply, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    W.projModelFunctionFieldEquiv_baseRingToFunctionField]

/-- **Genus-`1` elliptic curve Albanese property at the zero section (under standard Lean axioms)**:
for any elliptic Weierstrass curve `W` over an arbitrary field `K`, the identification
`Over.mk (W.projModel ↘ Spec (.of K)) ⟶ W.toAbelianVariety.toOver` satisfies `IsAlbanese` at the
zero section, with `W.toAbelianVariety.dim = (W.projModel).genus K = 1`. -/
theorem isAlbanese_weierstrassCurve_projModel_zero {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    let hOver : Over.mk (W.projModel ↘ Spec (.of K)) = W.toAbelianVariety.toOver := by
      rw [W.toAbelianVariety_toOver, W.over_projModel]
    IsAlbanese (η[W.toAbelianVariety.toOver] ≫ eqToHom hOver.symm) (eqToHom hOver) ∧
      W.toAbelianVariety.dim = (W.projModel).genus K ∧
      (W.projModel).genus K = 1 := by
  intro hOver
  refine ⟨isAlbanese_of_isIso (eqToHom hOver) (by simp), ?_,
    genus_projModel_eq_one_aux W⟩
  rw [W.dim_toAbelianVariety, genus_projModel_eq_one_aux W, Nat.cast_one]

/-- **Genus-`1` verification of `exists_albanese_of_smoothProperCurve` (under standard Lean
axioms)**: over any field `K`, for every elliptic Weierstrass curve `W : WeierstrassCurve K`
(`[W.IsElliptic]`) and every `K`-rational base point
`x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (W.projModel ↘ Spec (.of K))`, there exist an abelian
variety `J` (`W.toAbelianVariety`) and a morphism `a` satisfying `IsAlbanese x₀ a` and
`J.dim = (W.projModel).genus K`. -/
theorem exists_albanese_weierstrassCurve_projModel {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (W.projModel ↘ Spec (.of K))) :
    ∃ (J : AbelianVariety K) (a : Over.mk (W.projModel ↘ Spec (.of K)) ⟶ J.toOver),
      IsAlbanese x₀ a ∧ J.dim = (W.projModel).genus K := by
  have hOver : Over.mk (W.projModel ↘ Spec (.of K)) = W.toAbelianVariety.toOver := by
    rw [W.toAbelianVariety_toOver, W.over_projModel]
  obtain ⟨τ, hτ_iso, hτ_alb⟩ :=
    exists_isAlbanese_self W.toAbelianVariety (x₀ ≫ eqToHom hOver)
  have : IsIso (eqToHom hOver ≫ τ) := IsIso.comp_isIso
  have hcomp : x₀ ≫ (eqToHom hOver ≫ τ) = η[W.toAbelianVariety.toOver] := by
    rw [← Category.assoc]
    exact hτ_alb.comp_eq_one
  refine ⟨W.toAbelianVariety, eqToHom hOver ≫ τ, isAlbanese_of_isIso _ hcomp, ?_⟩
  rw [W.dim_toAbelianVariety, genus_projModel_eq_one_aux W, Nat.cast_one]

section F2SupersingularCurve

open _root_.Polynomial
open scoped _root_.RatFunc

private def f2SupersingularWeierstrass : WeierstrassCurve (ZMod 2) :=
  ⟨0, 0, 1, 0, 0⟩

private lemma isElliptic_f2SupersingularWeierstrass :
    f2SupersingularWeierstrass.IsElliptic := by
  have hΔ : f2SupersingularWeierstrass.Δ ≠ 0 := by decide
  exact ⟨Ne.isUnit hΔ⟩

private local instance instFactNotTwoDvdThree : Fact (¬ 2 ∣ 3) := ⟨by decide⟩

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
private noncomputable def f2SupersingularFunctionFieldAlgEquiv :
    f2SupersingularWeierstrass.projModel.functionField ≃ₐ[ZMod 2]
      TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3 := by
  let W := f2SupersingularWeierstrass
  have : W.IsElliptic := isElliptic_f2SupersingularWeierstrass
  let L := W.toAffine.FunctionField
  have heq : (W.baseChange L).toAffine.Equation W.toAffine.genericX W.toAffine.genericY :=
    WeierstrassCurve.Affine.equation_genericX_genericY W.toAffine
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have heq' : W.toAffine.genericY ^ 2 + W.toAffine.genericY = W.toAffine.genericX ^ 3 := by
    have ha₁ : (W.baseChange L).toAffine.a₁ = 0 := by
      simp [W, f2SupersingularWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have ha₂ : (W.baseChange L).toAffine.a₂ = 0 := by
      simp [W, f2SupersingularWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have ha₃ : (W.baseChange L).toAffine.a₃ = 1 := by
      simp [W, f2SupersingularWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have ha₄ : (W.baseChange L).toAffine.a₄ = 0 := by
      simp [W, f2SupersingularWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    have ha₆ : (W.baseChange L).toAffine.a₆ = 0 := by
      simp [W, f2SupersingularWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at heq
    linear_combination heq
  have hchar : CharP L 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  have hroot : Polynomial.aeval W.toAffine.genericY
      (TauCeti.ArtinSchreierMonomial.equationPolynomial (ZMod 2) 2 3) = 0 := by
    rw [TauCeti.ArtinSchreierMonomial.equationPolynomial_def, map_sub, map_sub, aeval_X_pow,
      aeval_X, aeval_C, map_pow]
    have hx : algebraMap (_root_.RatFunc (ZMod 2)) L _root_.RatFunc.X =
        W.toAffine.genericX := by
      rw [← IsScalarTower.toAlgHom_apply (ZMod 2) (_root_.RatFunc (ZMod 2)) L,
        WeierstrassCurve.Affine.toAlgHom_ratFuncX,
        WeierstrassCurve.Affine.genericX_eq_algebraMap]
    rw [hx, CharTwo.sub_eq_add, CharTwo.sub_eq_add, heq', CharTwo.add_self_eq_zero]
  let ψ : TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3 →ₐ[_root_.RatFunc (ZMod 2)] L :=
    AdjoinRoot.liftAlgHom (TauCeti.ArtinSchreierMonomial.equationPolynomial (ZMod 2) 2 3)
      (Algebra.ofId (_root_.RatFunc (ZMod 2)) L) W.toAffine.genericY hroot
  have hfin_eq :
      Module.finrank (_root_.RatFunc (ZMod 2))
          (TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3) =
        Module.finrank (_root_.RatFunc (ZMod 2)) L := by
    rw [TauCeti.ArtinSchreierMonomial.finrank_eq (ZMod 2) 2 3,
      WeierstrassCurve.Affine.finrank_functionField W.toAffine (_root_.RatFunc (ZMod 2))]
  have hsurj : Function.Surjective ψ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp ψ.injective
  have hbij : Function.Bijective ψ := ⟨ψ.injective, hsurj⟩
  have hcomm : ∀ c : ZMod 2,
      ψ (algebraMap (ZMod 2) (TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3) c) =
        algebraMap (ZMod 2) L c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply (ZMod 2) (_root_.RatFunc (ZMod 2))
        (TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3) c,
      ψ.commutes,
      ← IsScalarTower.algebraMap_apply (ZMod 2) (_root_.RatFunc (ZMod 2)) L c]
  let eAff : L ≃ₐ[ZMod 2] TauCeti.ArtinSchreierMonomial.FunctionField (ZMod 2) 2 3 :=
    (AlgEquiv.ofCommutes (RingEquiv.ofBijective ψ.toRingHom hbij) hcomm).symm
  exact W.projModelFunctionFieldBaseAlgEquiv.trans eAff

private lemma f2Supersingular_pRank_eq_zero :
    have : f2SupersingularWeierstrass.IsElliptic := isElliptic_f2SupersingularWeierstrass
    pRank 2 f2SupersingularWeierstrass.toAbelianVariety = 0 := by
  classical
  dsimp only
  let Ω := AlgebraicClosure (ZMod 2)
  have h2Ω : (2 : Ω) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) Ω) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  let W := f2SupersingularWeierstrass
  have hW : W.IsElliptic := isElliptic_f2SupersingularWeierstrass
  let E : AbelianVariety (ZMod 2) := @WeierstrassCurve.toAbelianVariety (ZMod 2) _ W hW
  let WΩ : WeierstrassCurve Ω := W.map (algebraMap (ZMod 2) Ω)
  have hWΩ : WΩ.IsElliptic := inferInstance
  let eΩ : RationalPoints (E.baseChange Ω) ≃+ WΩ.toAffine.Point :=
    (RationalPoints.ofIso (@WeierstrassCurve.toAbelianVarietyBaseChangeIso (ZMod 2) _ W hW Ω
      _ _)).symm.trans (@toAbelianVarietyRationalPointsAddEquiv Ω _ _ WΩ hWΩ)
  have : Subsingleton ↥(geometricPTorsion 2 E) := by
    refine ⟨fun u v ↦ Subtype.ext <| eΩ.injective ?_⟩
    have hzero : ∀ Q : WΩ.toAffine.Point, 2 • Q = 0 → Q = 0 := by
      rintro (_ | ⟨x, y, hns⟩) hQ
      · rfl
      · rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at hQ
        injection hQ with _ hy
        have h10 : (1 : Ω) = 0 := by
          have hy' : y = -y - 0 * x - 1 := by
            simpa [WΩ, W, f2SupersingularWeierstrass, WeierstrassCurve.Affine.negY] using hy
          calc (1 : Ω) = (y - (-y - 0 * x - 1)) - (2 : Ω) * y := by ring
            _ = 0 := by rw [← hy', sub_self, h2Ω, zero_mul, sub_zero]
        exact False.elim (one_ne_zero h10)
    have hu := hzero (eΩ u.val)
        (by rw [← map_nsmul, mem_geometricPTorsion_iff.mp u.property, map_zero])
    have hv := hzero (eΩ v.val)
        (by rw [← map_nsmul, mem_geometricPTorsion_iff.mp v.property, map_zero])
    exact hu.trans hv.symm
  rw [pRank_def]
  exact Module.finrank_zero_of_subsingleton

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
/-- **Standard Lean axioms joint verification on the supersingular elliptic curve `Y^2 + Y = X^3`
over `𝔽_2`**: there exist a smooth proper geometrically integral curve `C` of genus `1` over
`ZMod 2`, a `ZMod 2`-rational base point `x₀`, and an Albanese variety `(J, a)` of `(C, x₀)` such
that under standard Lean axioms (with zero megatheorem dependencies):
1. `IsAlbanese x₀ a` and `J.dim = C.genus (ZMod 2)` with `C.genus (ZMod 2) = 1`;
2. `PaperLib.FunctionField.aNumber (ZMod 2) C.functionField 2 = 1`;
3. `pRank 2 J = 0` and
   `∀ N : ℕ, C.genus (ZMod 2) ≤ N → pRank 2 J = PaperLib.FunctionField.cartierRank (ZMod 2)
   C.functionField 2 N`. -/
theorem exists_f2_supersingular_elliptic_albanese_and_cartier :
    ∃ (C : Scheme.{0}) (_ : C.Over (Spec (.of (ZMod 2))))
      (_ : IsProper (C ↘ Spec (.of (ZMod 2))))
      (_ : SmoothOfRelativeDimension 1 (C ↘ Spec (.of (ZMod 2))))
      (_ : GeometricallyIntegral (C ↘ Spec (.of (ZMod 2))))
      (x₀ : 𝟙_ (Over (Spec (.of (ZMod 2)))) ⟶ Over.mk (C ↘ Spec (.of (ZMod 2))))
      (J : AbelianVariety (ZMod 2)) (a : Over.mk (C ↘ Spec (.of (ZMod 2))) ⟶ J.toOver),
      have : IsIntegral C :=
        GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of (ZMod 2)))
      IsAlbanese x₀ a ∧
        C.genus (ZMod 2) = 1 ∧
        J.dim = C.genus (ZMod 2) ∧
        PaperLib.FunctionField.aNumber (ZMod 2) C.functionField 2 = 1 ∧
        pRank 2 J = 0 ∧
        ∀ N : ℕ, C.genus (ZMod 2) ≤ N →
          pRank 2 J = PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 N := by
  let W := f2SupersingularWeierstrass
  have : W.IsElliptic := isElliptic_f2SupersingularWeierstrass
  have hOver : Over.mk (W.projModel ↘ Spec (.of (ZMod 2))) = W.toAbelianVariety.toOver := by
    rw [W.toAbelianVariety_toOver, W.over_projModel]
  obtain ⟨halb, hdim, hg⟩ := isAlbanese_weierstrassCurve_projModel_zero W
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of (ZMod 2))) := by
    rw [W.over_projModel]
    infer_instance
  refine ⟨W.projModel, inferInstance, inferInstance, inferInstance, inferInstance,
    η[W.toAbelianVariety.toOver] ≫ eqToHom hOver.symm, W.toAbelianVariety, eqToHom hOver, ?_⟩
  dsimp only
  let e := f2SupersingularFunctionFieldAlgEquiv
  have haNum : PaperLib.FunctionField.aNumber (ZMod 2) W.projModel.functionField 2 = 1 := by
    rw [← PaperLib.FunctionField.aNumber_eq_of_ringEquiv
      (RingEquiv.refl (ZMod 2)) e.toRingEquiv e.commutes 2]
    exact ArtinSchreierMonomial.aNumber_functionField_two_three (ZMod 2)
  have hpRank : pRank 2 W.toAbelianVariety = 0 := f2Supersingular_pRank_eq_zero
  refine ⟨halb, hg, hdim, haNum, hpRank, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hg ▸ hN
  rw [hpRank, ← PaperLib.FunctionField.cartierRank_eq_of_ringEquiv
    (RingEquiv.refl (ZMod 2)) e.toRingEquiv e.commutes 2 N,
    ArtinSchreierMonomial.cartierRank_functionField_two_three (ZMod 2) hN1]

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
/-- **Sharpness witness for the exponent bound `C.genus K ≤ N` in
`oort_aNumber_and_pRank_of_isAlbanese`**: on the supersingular elliptic curve `Y^2 + Y = X^3` over
`ZMod 2` (`g = 1`, `p = 2`), at `N = 0 < 1 = C.genus (ZMod 2)`, `pRank 2 J = 0` whereas
`PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 0 = 1`. -/
theorem exists_smoothProperCurve_pRank_ne_cartierRank_zero :
    ∃ (C : Scheme.{0}) (_ : C.Over (Spec (.of (ZMod 2))))
      (_ : IsProper (C ↘ Spec (.of (ZMod 2))))
      (_ : SmoothOfRelativeDimension 1 (C ↘ Spec (.of (ZMod 2))))
      (_ : GeometricallyIntegral (C ↘ Spec (.of (ZMod 2))))
      (x₀ : 𝟙_ (Over (Spec (.of (ZMod 2)))) ⟶ Over.mk (C ↘ Spec (.of (ZMod 2))))
      (J : AbelianVariety (ZMod 2)) (a : Over.mk (C ↘ Spec (.of (ZMod 2))) ⟶ J.toOver),
      have : IsIntegral C :=
        GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of (ZMod 2)))
      IsAlbanese x₀ a ∧
        C.genus (ZMod 2) = 1 ∧
        pRank 2 J ≠ PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 0 := by
  let W := f2SupersingularWeierstrass
  have : W.IsElliptic := isElliptic_f2SupersingularWeierstrass
  have hOver : Over.mk (W.projModel ↘ Spec (.of (ZMod 2))) = W.toAbelianVariety.toOver := by
    rw [W.toAbelianVariety_toOver, W.over_projModel]
  obtain ⟨halb, -, hg⟩ := isAlbanese_weierstrassCurve_projModel_zero W
  have : GeometricallyIntegral (W.projModel ↘ Spec (.of (ZMod 2))) := by
    rw [W.over_projModel]
    infer_instance
  refine ⟨W.projModel, inferInstance, inferInstance, inferInstance, inferInstance,
    η[W.toAbelianVariety.toOver] ≫ eqToHom hOver.symm, W.toAbelianVariety, eqToHom hOver, ?_⟩
  dsimp only
  let e := f2SupersingularFunctionFieldAlgEquiv
  have hc0 : PaperLib.FunctionField.cartierRank (ZMod 2) W.projModel.functionField 2 0 = 1 := by
    rw [← PaperLib.FunctionField.cartierRank_eq_of_ringEquiv (RingEquiv.refl (ZMod 2)) e.toRingEquiv
        e.commutes 2 0,
      PaperLib.FunctionField.cartierRank_zero
        (TauCeti.ArtinSchreierMonomial.isFunctionField (ZMod 2) 2 3)
        (TauCeti.ArtinSchreierMonomial.isIntegrallyClosedIn (ZMod 2) 2 3) 2,
      TauCeti.ArtinSchreierMonomial.genus_functionField_two_three (ZMod 2)]
  refine ⟨halb, hg, ?_⟩
  rw [f2Supersingular_pRank_eq_zero, hc0]
  exact zero_ne_one

/-- **Sharpness of `C.genus K ≤ N` in `oort_aNumber_and_pRank_of_isAlbanese`**: without the lower
bound `C.genus K ≤ N`, the universal statement
`∀ N, pRank p J = PaperLib.FunctionField.cartierRank K C.functionField p N` is false over `ZMod 2`
(`p = 2`). -/
theorem not_forall_pRank_eq_cartierRank_without_genus_le :
    ¬ ∀ (C : Scheme.{0}) [C.Over (Spec (.of (ZMod 2)))]
      [IsProper (C ↘ Spec (.of (ZMod 2)))]
      [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (ZMod 2)))]
      [GeometricallyIntegral (C ↘ Spec (.of (ZMod 2)))]
      (x₀ : 𝟙_ (Over (Spec (.of (ZMod 2)))) ⟶ Over.mk (C ↘ Spec (.of (ZMod 2))))
      (J : AbelianVariety (ZMod 2)) (a : Over.mk (C ↘ Spec (.of (ZMod 2))) ⟶ J.toOver),
      IsAlbanese x₀ a →
        have : IsIntegral C :=
          GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of (ZMod 2)))
        ∀ N : ℕ, pRank 2 J = PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 N := by
  intro hall
  obtain ⟨C, _, _, _, _, x₀, J, a, halb, -, hne⟩ :=
    exists_smoothProperCurve_pRank_ne_cartierRank_zero
  exact hne (hall C x₀ J a halb 0)

/-- **Sharpness of `IsAlbanese x₀ a` in `oort_aNumber_and_pRank_of_isAlbanese`**: replacing
`IsAlbanese x₀ a` by mere pointedness `x₀ ≫ a = η[J.toOver]` falsifies the `p`-rank Cartier
comparison (witnessed by `C = projectiveLine (ZMod 2)` and an ordinary elliptic curve `J` over
`ZMod 2` via the constant pointed morphism). -/
theorem not_forall_pRank_eq_cartierRank_without_isAlbanese :
    ¬ ∀ (C : Scheme.{0}) [C.Over (Spec (.of (ZMod 2)))]
      [IsProper (C ↘ Spec (.of (ZMod 2)))]
      [SmoothOfRelativeDimension 1 (C ↘ Spec (.of (ZMod 2)))]
      [GeometricallyIntegral (C ↘ Spec (.of (ZMod 2)))]
      (x₀ : 𝟙_ (Over (Spec (.of (ZMod 2)))) ⟶ Over.mk (C ↘ Spec (.of (ZMod 2))))
      (J : AbelianVariety (ZMod 2)) (a : Over.mk (C ↘ Spec (.of (ZMod 2))) ⟶ J.toOver),
      x₀ ≫ a = η[J.toOver] →
        have : IsIntegral C :=
          GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of (ZMod 2)))
        ∀ N : ℕ, C.genus (ZMod 2) ≤ N →
          pRank 2 J = PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 N := by
  intro hall
  obtain ⟨_, E_ord, -, -, -, hp_ord, -, -⟩ := exists_f2_supersingular_and_ordinary_elliptic_pRank
  let C := projectiveLine (ZMod 2)
  have : Smooth (C ↘ Spec (.of (ZMod 2))) :=
    SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of (ZMod 2)))
  have : C.IsVarietyOver (ZMod 2) :=
    (Scheme.IsProperVarietyOver.of_isProper (ZMod 2)).toIsVarietyOver
  have : C.IsSmoothVarietyOver (ZMod 2) := ⟨⟩
  let x₀ : 𝟙_ (Over (Spec (.of (ZMod 2)))) ⟶ Over.mk (C ↘ Spec (.of (ZMod 2))) :=
    Over.homMk (projectiveLine.infinitySection (ZMod 2))
      ((projectiveLine.infinitySection_over (ZMod 2)).trans Over.tensorUnit_hom.symm)
  have : GeometricallyIntegral (C ↘ Spec (.of (ZMod 2))) :=
    (Scheme.IsSmoothVarietyOver.isGeometricallyIntegralVarietyOver_of_section (ZMod 2)
      (projectiveLine.infinitySection_over (ZMod 2))).toGeometricallyIntegral
  let a : Over.mk (C ↘ Spec (.of (ZMod 2))) ⟶ E_ord.toOver :=
    toUnit (Over.mk (C ↘ Spec (.of (ZMod 2)))) ≫ η[E_ord.toOver]
  have ha_pt : x₀ ≫ a = η[E_ord.toOver] := by
    rw [← Category.assoc, Subsingleton.elim (x₀ ≫ toUnit _) (𝟙 _), Category.id_comp]
  have heq := hall C x₀ E_ord a ha_pt 0
    (le_of_eq (projectiveLine.genus_eq_zero _))
  have hc0 : PaperLib.FunctionField.cartierRank (ZMod 2) C.functionField 2 0 = 0 := by
    let e := projectiveLine.functionFieldEquiv (ZMod 2)
    rw [← PaperLib.FunctionField.cartierRank_eq_of_ringEquiv
        (RingEquiv.refl (ZMod 2)) e.toRingEquiv e.commutes 2 0,
      PaperLib.FunctionField.cartierRank_ratFunc]
  rw [hp_ord, hc0] at heq
  exact one_ne_zero heq

end F2SupersingularCurve

end StandardLeanAxiomsBaseCasesAndSharpness

end PaperLib.AlgebraicGeometry.AbelianVariety

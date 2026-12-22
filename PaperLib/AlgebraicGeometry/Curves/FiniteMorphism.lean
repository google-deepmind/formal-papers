module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.KleinQuartic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.EffectiveDivisors
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.SeparatingCover
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm

import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-!
# Finite Morphisms of Regular Proper Curves, Divisor Pullback, and Riemann–Hurwitz

This module develops finite dominant `k`-morphisms of regular proper curves over a field `k`
(`RegularProperCurveCat k`), divisor and divisor-class pullback, the geometric Riemann–Hurwitz
formula, and the Hurwitz `84(g - 1)` automorphism bound under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.Curves.equivPlace`: bijection between codimension-one points
  of `X` and normalized places of `k(X) / k`.
* `PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor`: additive isomorphism identifying
  scheme-theoretic Weil divisors on `X` with function-field divisors of `k(X) / k`.
* `PaperLib.AlgebraicGeometry.Curves.classGroupEquivFunctionField`: additive isomorphism
  identifying `Cl(X)` with `Cl(k(X))`.
* `PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra`: `k(Y)`-algebra structure on
  `k(X)` induced by pullback along `f : X ⟶ Y`.
* `PaperLib.AlgebraicGeometry.Curves.Hom.degree`: function-field extension degree
  `[k(X) : f^* k(Y)]`.
* `PaperLib.AlgebraicGeometry.Curves.Hom.divisorPullback` and
  `PaperLib.AlgebraicGeometry.Curves.Hom.divisorClassPullback`: conorm pullback on Weil divisors
  and divisor class groups.
* `PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable`: separability of `k(X) / f^* k(Y)`.
* `PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor` and
  `PaperLib.AlgebraicGeometry.Curves.Hom.tameRamificationDivisor`: wild and tame ramification
  divisors on `X`.
* `PaperLib.AlgebraicGeometry.Curves.autMulEquivFunctionField`: multiplicative isomorphism
  `Aut X ≃* (k(X) ≃ₐ[k] k(X))` given by `e ↦ (e⁻¹)^*`.
* `PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve`,
  `PaperLib.AlgebraicGeometry.Curves.projectiveLineFrobeniusEndo`,
  `PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurve`, and
  `PaperLib.AlgebraicGeometry.Curves.kleinQuarticCurveRat`: projective line, Frobenius
  inseparability witness over `𝔽₂`, and Klein quartic witnesses.

## Main results

* `PaperLib.AlgebraicGeometry.Curves.isFunctionField`,
  `PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence`,
  `PaperLib.AlgebraicGeometry.Curves.coheight_le_one`, and
  `PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField`: bridges between
  `RegularProperCurveCat k` and one-variable algebraic function fields.
* `PaperLib.AlgebraicGeometry.Curves.Hom.degree_id`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.degree_comp`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.isIso_iff_degree_eq_one`, and
  `PaperLib.AlgebraicGeometry.Curves.Hom.finrank_hom`: degree multiplicativity, isomorphism
  criterion, and flat fiber rank.
* `PaperLib.AlgebraicGeometry.Curves.Hom.isProper_hom`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.surjective_hom`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.isFinite_hom`, and
  `PaperLib.AlgebraicGeometry.Curves.Hom.flat_hom`: scoped instances proving every dominant
  `k`-morphism of regular proper curves is proper, surjective, finite, and flat.
* `PaperLib.AlgebraicGeometry.Curves.Hom.relativeDegree_divisorPullback`: degree scaling
  `deg_k(f^* D) = deg(f) * deg_k(D)`.
* `PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.two_mul_genus_sub_two_eq_tameRamificationDivisor_iff`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.genus_le_genus`,
  `PaperLib.AlgebraicGeometry.Curves.Hom.genus_eq_zero_and_degree_eq_one_and_isIso_of_unramified`,
  and `PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor_eq_zero_of_genus_eq_one`:
  geometric Riemann–Hurwitz formula, tame lower bound and equality criterion, and Lüroth–Severi
  genus monotonicity.
* `PaperLib.AlgebraicGeometry.Curves.natCard_subgroup_aut_le_eighty_four_mul_genus_sub_one`,
  `PaperLib.AlgebraicGeometry.Curves.natCard_aut_le_eighty_four_mul_genus_sub_one`, and
  `PaperLib.AlgebraicGeometry.Curves.natCard_subgroup_aut_kleinQuarticCurveRat_le`: Hurwitz
  `84(g - 1)` automorphism bounds and Klein quartic bound.

## Implementation notes

The nine instances on upstream `TauCeti` types (`isSeparated_toScheme`, `isNoetherian_toScheme`,
`nontrivial_toScheme`, `finiteDimensional_cohomology_one_trivial`,
`Hom.finiteDimensional_fieldRange`, `Hom.isProper_hom`, `Hom.surjective_hom`, `Hom.isFinite_hom`,
and `Hom.flat_hom`) are registered in the scope `PaperLib.AlgebraicGeometry.Curves`; call sites
that need them should use `open scoped PaperLib.AlgebraicGeometry.Curves`.

## References

* R. Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York, 1977,
  doi:10.1007/978-1-4757-3849-0.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer-Verlag, Berlin, 2009,
  doi:10.1007/978-3-540-76878-4.
* M. Hindry and J. H. Silverman, *Diophantine Geometry*, Springer-Verlag, New York, 2000,
  doi:10.1007/978-1-4612-1210-2.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.Curves

open CategoryTheory Opposite _root_.AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The underlying scheme of a regular proper curve over `k` is separated. -/
theorem isSeparated_toScheme (X : RegularProperCurveCat k) : X.toScheme.IsSeparated :=
  Scheme.IsSeparated.of_isSeparated (X.toScheme ↘ Spec (.of k))

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance] isSeparated_toScheme

open scoped PaperLib.AlgebraicGeometry.Curves

/-- The underlying scheme of a regular proper curve over `k` is Noetherian. -/
theorem isNoetherian_toScheme (X : RegularProperCurveCat k) : IsNoetherian X.toScheme :=
  Scheme.IsCurveOver.isNoetherian k X.toScheme

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance] isNoetherian_toScheme

/-- The underlying scheme of any regular proper curve has at least two distinct points. -/
theorem nontrivial_toScheme (X : RegularProperCurveCat k) : Nontrivial X.toScheme := by
  by_contra h
  have : Subsingleton X.toScheme := not_nontrivial_iff_subsingleton.mp h
  have hle : ⨆ y : X.toScheme, (Order.coheight y : WithBot ℕ∞) ≤ 0 := iSup_le fun y ↦ by
    rw [Subsingleton.elim y (genericPoint X.toScheme),
      Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]; rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at hle
  exact absurd hle (by decide)

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance] nontrivial_toScheme

/-- On a regular proper curve `X` over `k`, `H¹(X, 𝒪_X)` is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_one_trivial (X : RegularProperCurveCat k) :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X.toScheme).obj 1) :=
  finiteDimensional_cohomology_one_trivial_of_isProper k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)

scoped[PaperLib.AlgebraicGeometry.Curves]
  attribute [instance] finiteDimensional_cohomology_one_trivial

/-- The function field of a regular proper curve over `k` is a one-variable function field. -/
theorem isFunctionField (X : RegularProperCurveCat k) :
    IsFunctionField k X.toScheme.functionField :=
  Scheme.IsCurveOver.isFunctionField (k := k) (X := X.toScheme)

/-- The structure morphism of a regular proper curve satisfies valuative existence. -/
theorem valuativeCriterion_existence (X : RegularProperCurveCat k) :
    ValuativeCriterion.Existence (X.toScheme ↘ Spec (.of k)) :=
  Scheme.IsCurveOver.valuativeCriterion_existence k X.toScheme

/-- Every point of a regular proper curve has coheight at most one. -/
theorem coheight_le_one (X : RegularProperCurveCat k) (x : X.toScheme) : Order.coheight x ≤ 1 :=
  Scheme.IsCurveOver.coheight_le_one (k := k) x

/-- Bijection between codimension-one points of `X` and normalized places of `k(X) / k`. -/
@[expose] noncomputable def equivPlace (X : RegularProperCurveCat k) :
    CodimensionOnePoint X.toScheme ≃ Place k X.toScheme.functionField :=
  CodimensionOnePoint.equivPlace (valuativeCriterion_existence X) (coheight_le_one X)

/-- Definitional equation for `equivPlace` via `CodimensionOnePoint.equivPlace`. -/
theorem equivPlace_def (X : RegularProperCurveCat k) : equivPlace X =
    CodimensionOnePoint.equivPlace (valuativeCriterion_existence X) (coheight_le_one X) := rfl

/-- Evaluating `equivPlace X` at a codimension-one point `x` gives its associated place. -/
@[simp, grind =] theorem equivPlace_apply (X : RegularProperCurveCat k)
    (x : CodimensionOnePoint X.toScheme) :
    equivPlace X x = X.toScheme.toPlace (k := k) (x : X.toScheme) :=
  CodimensionOnePoint.equivPlace_apply (valuativeCriterion_existence X) (coheight_le_one X) x

/-- The place associated to `(equivPlace X).symm P` recovers `P`. -/
@[simp, grind =] theorem toPlace_equivPlace_symm (X : RegularProperCurveCat k)
    (P : Place k X.toScheme.functionField) :
    X.toScheme.toPlace (k := k) ((equivPlace X).symm P : X.toScheme) = P := by
  rw [← equivPlace_apply, Equiv.apply_symm_apply]

/-- Additive equivalence identifying Weil divisors on `X` with divisors of `k(X) / k`. -/
@[expose] noncomputable def equivFunctionFieldDivisor (X : RegularProperCurveCat k) :
    SchemeWeilDivisor X.toScheme ≃+ Divisor k X.toScheme.functionField :=
  SchemeWeilDivisor.equivFunctionFieldDivisor
    (valuativeCriterion_existence X) (coheight_le_one X)

/-- Definitional equation for `equivFunctionFieldDivisor`. -/
theorem equivFunctionFieldDivisor_def (X : RegularProperCurveCat k) :
    equivFunctionFieldDivisor X = SchemeWeilDivisor.equivFunctionFieldDivisor
      (valuativeCriterion_existence X) (coheight_le_one X) := rfl

/-- Coefficient of `equivFunctionFieldDivisor X D` at a place `P`. -/
@[simp, grind =] theorem coeff_equivFunctionFieldDivisor (X : RegularProperCurveCat k)
    (D : SchemeWeilDivisor X.toScheme) (P : Place k X.toScheme.functionField) :
    (equivFunctionFieldDivisor X D).coeff P = D.coeff ((equivPlace X).symm P) :=
  SchemeWeilDivisor.coeff_equivFunctionFieldDivisor
    (valuativeCriterion_existence X) (coheight_le_one X) D P

/-- Evaluating `equivFunctionFieldDivisor X D` at the place of `x` recovers `D.coeff x`. -/
theorem coeff_equivFunctionFieldDivisor_toPlace (X : RegularProperCurveCat k)
    (D : SchemeWeilDivisor X.toScheme) (x : CodimensionOnePoint X.toScheme) :
    (equivFunctionFieldDivisor X D).coeff (X.toScheme.toPlace (k := k) (x : X.toScheme)) =
      D.coeff x :=
  SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_toPlace
    (valuativeCriterion_existence X) (coheight_le_one X) D x

/-- Coefficient of `(equivFunctionFieldDivisor X).symm D` at a codimension-one point `x`. -/
@[simp, grind =] theorem coeff_equivFunctionFieldDivisor_symm (X : RegularProperCurveCat k)
    (D : Divisor k X.toScheme.functionField) (x : CodimensionOnePoint X.toScheme) :
    ((equivFunctionFieldDivisor X).symm D).coeff x =
      D.coeff (X.toScheme.toPlace (k := k) (x : X.toScheme)) :=
  SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_symm
    (valuativeCriterion_existence X) (coheight_le_one X) D x

/-- `equivFunctionFieldDivisor X` preserves and reflects the divisor order. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_le_iff (X : RegularProperCurveCat k)
    {D E : SchemeWeilDivisor X.toScheme} :
    equivFunctionFieldDivisor X D ≤ equivFunctionFieldDivisor X E ↔ D ≤ E :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_le_iff
    (valuativeCriterion_existence X) (coheight_le_one X)

/-- `(equivFunctionFieldDivisor X).symm` preserves and reflects the divisor order. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_symm_le_iff (X : RegularProperCurveCat k)
    {D E : Divisor k X.toScheme.functionField} :
    (equivFunctionFieldDivisor X).symm D ≤ (equivFunctionFieldDivisor X).symm E ↔ D ≤ E :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_symm_le_iff
    (valuativeCriterion_existence X) (coheight_le_one X)

/-- `equivFunctionFieldDivisor X` preserves and reflects effectivity of divisors. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_nonneg_iff (X : RegularProperCurveCat k)
    {D : SchemeWeilDivisor X.toScheme} : 0 ≤ equivFunctionFieldDivisor X D ↔ 0 ≤ D :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_nonneg_iff
    (valuativeCriterion_existence X) (coheight_le_one X)

/-- `(equivFunctionFieldDivisor X).symm` preserves and reflects effectivity of divisors. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_symm_nonneg_iff (X : RegularProperCurveCat k)
    {D : Divisor k X.toScheme.functionField} : 0 ≤ (equivFunctionFieldDivisor X).symm D ↔ 0 ≤ D :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_symm_nonneg_iff
    (valuativeCriterion_existence X) (coheight_le_one X)

/-- Function-field degree of `equivFunctionFieldDivisor X D` equals the `k`-relative degree. -/
@[simp, grind =] theorem degree_equivFunctionFieldDivisor (X : RegularProperCurveCat k)
    (D : SchemeWeilDivisor X.toScheme) :
    Divisor.degree (equivFunctionFieldDivisor X D) =
      SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k)) D :=
  SchemeWeilDivisor.degree_equivFunctionFieldDivisor
    (valuativeCriterion_existence X) (coheight_le_one X) D

/-- The `k`-relative degree of `(equivFunctionFieldDivisor X).symm D` equals `Divisor.degree D`. -/
@[simp, grind =] theorem relativeDegree_equivFunctionFieldDivisor_symm
    (X : RegularProperCurveCat k) (D : Divisor k X.toScheme.functionField) :
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k))
        ((equivFunctionFieldDivisor X).symm D) = Divisor.degree D :=
  SchemeWeilDivisor.relativeDegree_equivFunctionFieldDivisor_symm
    (valuativeCriterion_existence X) (coheight_le_one X) D

/-- `equivFunctionFieldDivisor X` sends scheme principal divisors to function-field ones. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_principal (X : RegularProperCurveCat k)
    (z : X.toScheme.functionFieldˣ) :
    equivFunctionFieldDivisor X
        ((WeilDivisor.OrderSystem.ofScheme X.toScheme).principalDivisor (Additive.ofMul z)) =
      Divisor.principal (isFunctionField X) z :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_principal
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) z

/-- `(equivFunctionFieldDivisor X).symm` sends function-field principal divisors to scheme ones. -/
@[simp, grind =] theorem equivFunctionFieldDivisor_symm_principal (X : RegularProperCurveCat k)
    (z : X.toScheme.functionFieldˣ) :
    (equivFunctionFieldDivisor X).symm (Divisor.principal (isFunctionField X) z) =
      (WeilDivisor.OrderSystem.ofScheme X.toScheme).principalDivisor (Additive.ofMul z) :=
  SchemeWeilDivisor.equivFunctionFieldDivisor_symm_principal
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) z

/-- Additive isomorphism identifying `Cl(X)` with the function-field class group `Cl(k(X))`. -/
@[expose] noncomputable def classGroupEquivFunctionField (X : RegularProperCurveCat k) :
    (WeilDivisor.OrderSystem.ofScheme X.toScheme).ClassGroup ≃+
      (Place.orderSystem (isFunctionField X)).ClassGroup :=
  SchemeWeilDivisor.classGroupEquivFunctionField
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X)

/-- Definitional equation for `classGroupEquivFunctionField`. -/
theorem classGroupEquivFunctionField_def (X : RegularProperCurveCat k) :
    classGroupEquivFunctionField X = SchemeWeilDivisor.classGroupEquivFunctionField
      (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) := rfl

/-- Action of `classGroupEquivFunctionField X` on the class of a scheme Weil divisor `D`. -/
@[simp, grind =] theorem classGroupEquivFunctionField_divisorClass (X : RegularProperCurveCat k)
    (D : SchemeWeilDivisor X.toScheme) :
    classGroupEquivFunctionField X ((WeilDivisor.OrderSystem.ofScheme X.toScheme).divisorClass D) =
      (Place.orderSystem (isFunctionField X)).divisorClass (equivFunctionFieldDivisor X D) :=
  SchemeWeilDivisor.classGroupEquivFunctionField_divisorClass
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) D

/-- Action of `(classGroupEquivFunctionField X).symm` on the class of a function-field divisor. -/
@[simp, grind =] theorem classGroupEquivFunctionField_symm_divisorClass
    (X : RegularProperCurveCat k) (E : Divisor k X.toScheme.functionField) :
    (classGroupEquivFunctionField X).symm
        ((Place.orderSystem (isFunctionField X)).divisorClass E) =
      (WeilDivisor.OrderSystem.ofScheme X.toScheme).divisorClass
        ((equivFunctionFieldDivisor X).symm E) :=
  SchemeWeilDivisor.classGroupEquivFunctionField_symm_divisorClass
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) E

/-- Over an exact constant field `k`, `dim_k H¹(X, 𝒪_X)` equals the function-field genus. -/
theorem genus_toScheme_eq_genus_functionField (X : RegularProperCurveCat k)
    (hk : IsIntegrallyClosedIn k X.toScheme.functionField) :
    X.toScheme.genus k = TauCeti.genus k X.toScheme.functionField :=
  SchemeWeilDivisor.genus_eq_genus_functionField
    (valuativeCriterion_existence X) (coheight_le_one X) (isFunctionField X) hk

namespace Hom

variable {X Y Z : RegularProperCurveCat k}

/-- Pullback of rational functions along the identity morphism of `X` is the identity `AlgHom`. -/
@[grind =] theorem functionFieldAlgHom_id (X : RegularProperCurveCat k) :
    (𝟙 X : X ⟶ X).hom.functionFieldAlgHom k = AlgHom.id k X.toScheme.functionField :=
  Scheme.Hom.functionFieldAlgHom_id k

/-- Pullback of rational functions is contravariantly functorial on `RegularProperCurveCat k`. -/
@[grind =] theorem functionFieldAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.functionFieldAlgHom k =
      (f.hom.functionFieldAlgHom k).comp (g.hom.functionFieldAlgHom k) :=
  Scheme.Hom.functionFieldAlgHom_comp k f.hom g.hom

/-- The `k(Y)`-algebra structure on `k(X)` induced by pullback of rational functions along `f`. -/
@[expose, instance_reducible] noncomputable def functionFieldAlgebra (f : X ⟶ Y) :
    Algebra Y.toScheme.functionField X.toScheme.functionField :=
  (f.hom.functionFieldAlgHom k).toRingHom.toAlgebra

/-- Definitional equation for `functionFieldAlgebra f`. -/
theorem functionFieldAlgebra_def (f : X ⟶ Y) :
    functionFieldAlgebra f = (f.hom.functionFieldAlgHom k).toRingHom.toAlgebra := rfl

/-- The structure map of `functionFieldAlgebra f` evaluates to `f.hom.functionFieldAlgHom k`. -/
theorem algebraMap_functionFieldAlgebra_apply (f : X ⟶ Y) (z : Y.toScheme.functionField) :
    @algebraMap Y.toScheme.functionField X.toScheme.functionField _ _ (functionFieldAlgebra f) z =
      f.hom.functionFieldAlgHom k z := rfl

/-- Pullback of rational functions along `f : X ⟶ Y` makes `k ⊆ k(Y) ⊆ k(X)` a scalar tower. -/
theorem isScalarTower_functionField (f : X ⟶ Y) :
    let := functionFieldAlgebra f
    IsScalarTower k Y.toScheme.functionField X.toScheme.functionField := by
  let := functionFieldAlgebra f
  exact .of_algebraMap_eq' (f.hom.functionFieldAlgHom k).comp_algebraMap.symm

/-- The function field `k(X)` is finite-dimensional over the image subfield `f^* k(Y)`. -/
theorem finiteDimensional_fieldRange (f : X ⟶ Y) :
    FiniteDimensional (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have : Algebra.IsAlgebraic Y.toScheme.functionField X.toScheme.functionField :=
    (isFunctionField Y).isAlgebraic_of_isFunctionField (isFunctionField X)
  have : Algebra.EssFiniteType k X.toScheme.functionField := (isFunctionField X).essFiniteType
  have : Algebra.EssFiniteType Y.toScheme.functionField X.toScheme.functionField :=
    .of_comp k Y.toScheme.functionField X.toScheme.functionField
  have : FiniteDimensional Y.toScheme.functionField X.toScheme.functionField :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact Module.Finite.of_equiv_equiv (f.hom.functionFieldAlgHom k).equivFieldRange.toRingEquiv
    (RingEquiv.refl _) (RingHom.ext fun z ↦ AlgHom.equivFieldRange_apply_coe _ z)

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance]
  PaperLib.AlgebraicGeometry.Curves.Hom.finiteDimensional_fieldRange

/-- Equipped with `functionFieldAlgebra f`, `k(X)` is finite-dimensional over `k(Y)`. -/
theorem finiteDimensional_functionField (f : X ⟶ Y) :
    let := functionFieldAlgebra f
    FiniteDimensional Y.toScheme.functionField X.toScheme.functionField := by
  let := functionFieldAlgebra f
  exact (f.hom.functionFieldAlgHom k).finiteDimensional_of_fieldRange fun _ ↦ rfl

/-- The function-field extension degree `[k(X) : f^* k(Y)]` of `f : X ⟶ Y`. -/
@[expose] noncomputable def degree (f : X ⟶ Y) : ℕ :=
  Module.finrank (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField

/-- Definitional equation for `degree f` as `finrank` over `fieldRange`. -/
theorem degree_def (f : X ⟶ Y) : degree f =
    Module.finrank (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField := rfl

/-- For any compatible `k(Y)`-algebra structure on `k(X)`, `degree f` equals `[k(X) : k(Y)]`. -/
theorem degree_eq_finrank (f : X ⟶ Y) [Algebra Y.toScheme.functionField X.toScheme.functionField]
    (h : ∀ z, algebraMap Y.toScheme.functionField X.toScheme.functionField z =
      f.hom.functionFieldAlgHom k z) :
    degree f = Module.finrank Y.toScheme.functionField X.toScheme.functionField :=
  (f.hom.functionFieldAlgHom k).finrank_fieldRange h

/-- Under `functionFieldAlgebra f`, `degree f` equals `Module.finrank k(Y) k(X)`. -/
theorem degree_eq_finrank_toAlgebra (f : X ⟶ Y) :
    let := functionFieldAlgebra f
    degree f = Module.finrank Y.toScheme.functionField X.toScheme.functionField := by
  let := functionFieldAlgebra f; exact degree_eq_finrank f fun _ ↦ rfl

/-- The identity morphism of a regular proper curve has degree one. -/
@[simp, grind =] theorem degree_id (X : RegularProperCurveCat k) :
    degree (𝟙 X : X ⟶ X) = 1 := by
  rw [degree_eq_finrank (𝟙 X : X ⟶ X) (fun z ↦ by simp), Module.finrank_self]

/-- Every dominant `k`-morphism of regular proper curves has positive degree. -/
theorem degree_pos (f : X ⟶ Y) : 0 < degree f := by rw [degree_def]; exact Module.finrank_pos

/-- Multiplicativity of morphism degree under composition: `deg(f ≫ g) = deg(f) * deg(g)`. -/
theorem degree_comp (f : X ⟶ Y) (g : Y ⟶ Z) : degree (f ≫ g) = degree f * degree g := by
  let := functionFieldAlgebra f; let := functionFieldAlgebra g
  let := functionFieldAlgebra (f ≫ g)
  have := isScalarTower_functionField f; have := isScalarTower_functionField g
  have := finiteDimensional_functionField f; have := finiteDimensional_functionField g
  have : IsScalarTower Z.toScheme.functionField Y.toScheme.functionField X.toScheme.functionField :=
    .of_algebraMap_eq fun z ↦ by
      change ((f ≫ g).hom.functionFieldAlgHom k) z =
        f.hom.functionFieldAlgHom k (g.hom.functionFieldAlgHom k z)
      rw [functionFieldAlgHom_comp, AlgHom.comp_apply]
  rw [degree_eq_finrank_toAlgebra f, degree_eq_finrank_toAlgebra g,
    degree_eq_finrank_toAlgebra (f ≫ g), mul_comm,
    Module.finrank_mul_finrank Z.toScheme.functionField
      Y.toScheme.functionField X.toScheme.functionField]

/-- Every isomorphism of regular proper curves has degree one. -/
@[simp, grind =] theorem degree_iso (e : X ≅ Y) : degree e.hom = 1 := by
  have h : degree (e.hom ≫ e.inv) = 1 := by rw [e.hom_inv_id, degree_id]
  rw [degree_comp] at h; exact Nat.eq_one_of_mul_eq_one_right h

/-- A dominant `k`-morphism of regular proper curves is an isomorphism iff its degree is one. -/
theorem isIso_iff_degree_eq_one (f : X ⟶ Y) : IsIso f ↔ degree f = 1 := by
  refine ⟨fun _ ↦ degree_iso (asIso f), fun h ↦ ?_⟩
  rw [degree_def, IntermediateField.finrank_eq_one_iff_eq_top, AlgHom.fieldRange_eq_top] at h
  let e : Y.toScheme.functionField ≃ₐ[k] X.toScheme.functionField :=
    AlgEquiv.ofBijective (f.hom.functionFieldAlgHom k) ⟨(f.hom.functionFieldAlgHom k).injective, h⟩
  refine ⟨⟨RegularProperCurveCat.homOfAlgHom e.symm.toAlgHom, ?_, ?_⟩⟩
  · apply RegularProperCurveCat.functionFieldAlgHom_injective; dsimp only
    rw [functionFieldAlgHom_comp, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
      functionFieldAlgHom_id]
    ext z; exact e.apply_symm_apply z
  · apply RegularProperCurveCat.functionFieldAlgHom_injective; dsimp only
    rw [functionFieldAlgHom_comp, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
      functionFieldAlgHom_id]
    ext z; exact e.symm_apply_apply z

/-- Every dominant `k`-morphism `f : X ⟶ Y` of regular proper curves is proper. -/
theorem isProper_hom (f : X ⟶ Y) : IsProper f.hom := by
  have : IsProper (f.hom ≫ (Y.toScheme ↘ Spec (.of k))) := by
    rw [(Scheme.Hom.isOver_iff (Spec (.of k))).mp (inferInstance : f.hom.IsOver (Spec (.of k)))]
    infer_instance
  exact IsProper.of_comp f.hom (Y.toScheme ↘ Spec (.of k))

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance]
  PaperLib.AlgebraicGeometry.Curves.Hom.isProper_hom

/-- Every dominant `k`-morphism `f : X ⟶ Y` of regular proper curves is surjective. -/
theorem surjective_hom (f : X ⟶ Y) : Surjective f.hom := inferInstance

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance]
  PaperLib.AlgebraicGeometry.Curves.Hom.surjective_hom

/-- Every dominant `k`-morphism `f : X ⟶ Y` of regular proper curves is finite. -/
theorem isFinite_hom (f : X ⟶ Y) : IsFinite f.hom := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  obtain ⟨x, hxt⟩ := (isFunctionField Y).exists_transcendental
  have hx : x ≠ 0 := hxt.ne_zero
  let x' : X.toScheme.functionField :=
    algebraMap Y.toScheme.functionField X.toScheme.functionField x
  have hx't : Transcendental k x' :=
    (transcendental_algebraMap_iff
      (algebraMap Y.toScheme.functionField X.toScheme.functionField).injective).mpr hxt
  have hx' : x' ≠ 0 := hx't.ne_zero
  let eX := X.toScheme.isoTwoChartModel hx' hx't
  let eY := Y.toScheme.isoTwoChartModel hx hxt
  let m := twoChartModel.map (isFunctionField Y) (isFunctionField X) hx hx' rfl
  have : IsFinite m :=
    twoChartModel.isFinite_map (isFunctionField Y) (isFunctionField X) hx hx' rfl hxt
  have hf : f.hom = eX.hom ≫ m ≫ eY.inv := by
    refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of k)) ?_
    ext z
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp,
      CommRingCat.comp_apply, CommRingCat.comp_apply,
      Y.toScheme.functionFieldMap_isoTwoChartModel_inv hx hxt z,
      (AlgEquiv.eq_symm_apply _).mpr
        (twoChartModel.functionFieldEquiv_functionFieldMap_map
          (isFunctionField Y) (isFunctionField X) hx hx' rfl hxt z),
      X.toScheme.functionFieldMap_isoTwoChartModel_hom hx' hx't]
    exact (Scheme.Hom.functionFieldAlgHom_apply k f.hom z).symm
  rw [hf]; infer_instance

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance]
  PaperLib.AlgebraicGeometry.Curves.Hom.isFinite_hom

/-- Every dominant `k`-morphism `f : X ⟶ Y` of regular proper curves is flat. -/
theorem flat_hom (f : X ⟶ Y) : Flat f.hom := by
  have := Scheme.IsCurveOver.valuationRing_stalk k Y.toScheme
  exact f.hom.flat_of_isDominant_of_valuationRing

scoped[PaperLib.AlgebraicGeometry.Curves] attribute [instance]
  PaperLib.AlgebraicGeometry.Curves.Hom.flat_hom

/-- At every point `y` of `Y`, the flat fiber rank of `f.hom` equals `degree f`. -/
theorem finrank_hom (f : X ⟶ Y) (y : Y.toScheme) : f.hom.finrank y = degree f := by
  let := functionFieldAlgebra f
  rw [f.hom.finrank_eq_finrank_fieldRange_functionFieldMap y, degree_eq_finrank_toAlgebra f]
  exact (Algebra.finrank_eq_of_equiv_equiv f.hom.functionFieldMap.hom.rangeRestrictFieldEquiv
    (.refl _) (by
      ext z; simp [Subfield.algebraMap_ofSubfield, algebraMap_functionFieldAlgebra_apply,
        Scheme.Hom.functionFieldAlgHom_apply])).symm

/-- Pullback (conorm) of Weil divisors along `f : X ⟶ Y` via the function-field conorm. -/
@[expose] noncomputable def divisorPullback (f : X ⟶ Y) :
    SchemeWeilDivisor Y.toScheme →+ SchemeWeilDivisor X.toScheme :=
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  ((equivFunctionFieldDivisor X).symm.toAddMonoidHom.comp
    (Divisor.conorm k X.toScheme.functionField)).comp
    (equivFunctionFieldDivisor Y).toAddMonoidHom

/-- Definitional equation for `divisorPullback f` via the function-field conorm. -/
theorem divisorPullback_def (f : X ⟶ Y) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f
    divisorPullback f = ((equivFunctionFieldDivisor X).symm.toAddMonoidHom.comp
      (Divisor.conorm k X.toScheme.functionField)).comp
        (equivFunctionFieldDivisor Y).toAddMonoidHom := rfl

/-- Under `equivFunctionFieldDivisor`, `divisorPullback f` agrees with `Divisor.conorm`. -/
@[simp] theorem equivFunctionFieldDivisor_divisorPullback (f : X ⟶ Y)
    (D : SchemeWeilDivisor Y.toScheme) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f
    equivFunctionFieldDivisor X (divisorPullback f D) =
      Divisor.conorm k X.toScheme.functionField (equivFunctionFieldDivisor Y D) := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  rw [divisorPullback_def, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]

/-- Coefficient of `divisorPullback f D` at `x` equals the ramification index times `D.coeff`. -/
@[simp] theorem coeff_divisorPullback (f : X ⟶ Y) (D : SchemeWeilDivisor Y.toScheme)
    (x : CodimensionOnePoint X.toScheme) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f
    (divisorPullback f D).coeff x =
      (Place.ramificationIdx Y.toScheme.functionField
        (X.toScheme.toPlace (k := k) (x : X.toScheme)) : ℤ) *
        D.coeff ((equivPlace Y).symm ((X.toScheme.toPlace (k := k) (x : X.toScheme)).restrict
          k Y.toScheme.functionField)) := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  rw [← coeff_equivFunctionFieldDivisor_toPlace X, equivFunctionFieldDivisor_divisorPullback,
    Divisor.coeff_conorm, coeff_equivFunctionFieldDivisor]

/-- Divisor pullback reflects and preserves coefficientwise order on Weil divisors. -/
@[simp, grind =] theorem divisorPullback_le_iff (f : X ⟶ Y)
    {D E : SchemeWeilDivisor Y.toScheme} :
    divisorPullback f D ≤ divisorPullback f E ↔ D ≤ E := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← equivFunctionFieldDivisor_le_iff Y]
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    obtain ⟨P', rfl⟩ := Place.restrict_surjective_of_finiteDimensional
      (isFunctionField Y) (isFunctionField X) P
    have hP' := WeilDivisor.coeff_le_coeff ((equivFunctionFieldDivisor_le_iff X).mpr h) P'
    rw [equivFunctionFieldDivisor_divisorPullback, equivFunctionFieldDivisor_divisorPullback,
      Divisor.coeff_conorm, Divisor.coeff_conorm] at hP'
    have he : (0 : ℤ) < Place.ramificationIdx Y.toScheme.functionField P' := by
      exact_mod_cast Place.ramificationIdx_pos Y.toScheme.functionField P'
    exact le_of_mul_le_mul_left hP' he
  · rw [← equivFunctionFieldDivisor_le_iff X, equivFunctionFieldDivisor_divisorPullback,
      equivFunctionFieldDivisor_divisorPullback]
    exact Divisor.conorm_mono k X.toScheme.functionField
      ((equivFunctionFieldDivisor_le_iff Y).mpr h)

/-- Divisor pullback preserves and reflects effectivity of Weil divisors. -/
@[simp, grind =] theorem divisorPullback_nonneg_iff (f : X ⟶ Y)
    {D : SchemeWeilDivisor Y.toScheme} : 0 ≤ divisorPullback f D ↔ 0 ≤ D := by
  rw [← map_zero (divisorPullback f), divisorPullback_le_iff]

/-- Divisor pullback carries the principal divisor of `z ∈ k(Y)ˣ` to that of `f^* z ∈ k(X)ˣ`. -/
@[simp, grind =] theorem divisorPullback_principal (f : X ⟶ Y) (z : Y.toScheme.functionFieldˣ) :
    divisorPullback f
        ((WeilDivisor.OrderSystem.ofScheme Y.toScheme).principalDivisor (Additive.ofMul z)) =
      (WeilDivisor.OrderSystem.ofScheme X.toScheme).principalDivisor
        (Additive.ofMul (Units.map (f.hom.functionFieldAlgHom k :
          Y.toScheme.functionField →* X.toScheme.functionField) z)) := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  apply (equivFunctionFieldDivisor X).injective
  rw [equivFunctionFieldDivisor_divisorPullback, equivFunctionFieldDivisor_principal,
    equivFunctionFieldDivisor_principal, Divisor.conorm_principal k X.toScheme.functionField
      (isFunctionField Y) (isFunctionField X)]; rfl

/-- Induced pullback homomorphism `Cl(Y) →+ Cl(X)` on Weil divisor class groups. -/
@[expose] noncomputable def divisorClassPullback (f : X ⟶ Y) :
    (WeilDivisor.OrderSystem.ofScheme Y.toScheme).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme X.toScheme).ClassGroup :=
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  ((classGroupEquivFunctionField X).symm.toAddMonoidHom.comp
    (Divisor.conormClassGroup k X.toScheme.functionField
      (isFunctionField Y) (isFunctionField X))).comp
    (classGroupEquivFunctionField Y).toAddMonoidHom

/-- Definitional equation for `divisorClassPullback f` via `Divisor.conormClassGroup`. -/
theorem divisorClassPullback_def (f : X ⟶ Y) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f
    divisorClassPullback f = ((classGroupEquivFunctionField X).symm.toAddMonoidHom.comp
      (Divisor.conormClassGroup k X.toScheme.functionField
        (isFunctionField Y) (isFunctionField X))).comp
      (classGroupEquivFunctionField Y).toAddMonoidHom := rfl

/-- `divisorClassPullback f` sends the class of `D` to the class of `divisorPullback f D`. -/
@[simp, grind =] theorem divisorClassPullback_divisorClass (f : X ⟶ Y)
    (D : SchemeWeilDivisor Y.toScheme) :
    divisorClassPullback f ((WeilDivisor.OrderSystem.ofScheme Y.toScheme).divisorClass D) =
      (WeilDivisor.OrderSystem.ofScheme X.toScheme).divisorClass (divisorPullback f D) := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  rw [divisorClassPullback_def, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
    classGroupEquivFunctionField_divisorClass, Divisor.conormClassGroup_divisorClass,
    classGroupEquivFunctionField_symm_divisorClass, ← equivFunctionFieldDivisor_divisorPullback,
    AddEquiv.symm_apply_apply]

/-- Pulling back a Weil divisor along `f : X ⟶ Y` multiplies `k`-relative degree by `degree f`. -/
@[simp, grind =] theorem relativeDegree_divisorPullback (f : X ⟶ Y)
    (D : SchemeWeilDivisor Y.toScheme) :
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k)) (divisorPullback f D) =
      degree f * SchemeWeilDivisor.relativeDegree (Y.toScheme ↘ Spec (.of k)) D := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  rw [← degree_equivFunctionFieldDivisor X, equivFunctionFieldDivisor_divisorPullback,
    Divisor.degree_conorm_of_finrank_eq_one k X.toScheme.functionField (isFunctionField Y)
      (Module.finrank_self k),
    degree_equivFunctionFieldDivisor Y, degree_eq_finrank_toAlgebra f]

/-! ### Separability, Ramification Divisors, and Geometric Riemann–Hurwitz -/

/-- A dominant `k`-morphism `f : X ⟶ Y` is separable when `k(X) / f^* k(Y)` is separable. -/
@[expose] def IsSeparable (f : X ⟶ Y) : Prop :=
  Algebra.IsSeparable (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField

/-- Definitional equation for `IsSeparable f`. -/
theorem isSeparable_def (f : X ⟶ Y) : IsSeparable f =
    Algebra.IsSeparable (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField := rfl

/-- Equivalence characterizing `IsSeparable f` via `Algebra.IsSeparable` over `fieldRange`. -/
@[grind =] theorem isSeparable_iff (f : X ⟶ Y) : IsSeparable f ↔
    Algebra.IsSeparable (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField := Iff.rfl

/-- Characterization of `IsSeparable f` via `functionFieldAlgebra f` on `k(X)`. -/
theorem isSeparable_iff_toAlgebra (f : X ⟶ Y) :
    IsSeparable f ↔ @Algebra.IsSeparable Y.toScheme.functionField X.toScheme.functionField _ _
      (functionFieldAlgebra f) := by
  let := functionFieldAlgebra f; rw [isSeparable_iff]
  exact (Algebra.IsSeparable.iff_of_equiv_equiv
    (f.hom.functionFieldAlgHom k).equivFieldRange.toRingEquiv (RingEquiv.refl _)
    (RingHom.ext fun z ↦ AlgHom.equivFieldRange_apply_coe _ z)).symm

/-- Unpacks `IsSeparable f` into `Algebra.IsSeparable k(Y) k(X)` under `functionFieldAlgebra f`. -/
theorem IsSeparable.algebra_isSeparable {f : X ⟶ Y} (hf : IsSeparable f) :
    let := functionFieldAlgebra f
    Algebra.IsSeparable Y.toScheme.functionField X.toScheme.functionField :=
  (isSeparable_iff_toAlgebra f).mp hf

/-- The identity morphism of any regular proper curve is separable. -/
theorem isSeparable_id (X : RegularProperCurveCat k) : IsSeparable (𝟙 X : X ⟶ X) := by
  rw [isSeparable_iff_toAlgebra]
  have halg : functionFieldAlgebra (𝟙 X : X ⟶ X) = Algebra.id X.toScheme.functionField := by
    rw [functionFieldAlgebra_def, functionFieldAlgHom_id]; rfl
  rw [halg]; infer_instance

/-- Every isomorphism of regular proper curves is separable. -/
theorem IsSeparable.of_isIso (f : X ⟶ Y) [IsIso f] : IsSeparable f := by
  let := functionFieldAlgebra f; rw [isSeparable_iff_toAlgebra]
  let e : Y.toScheme.functionField ≃+* X.toScheme.functionField :=
    (AlgEquiv.ofAlgHom (f.hom.functionFieldAlgHom k) ((inv f).hom.functionFieldAlgHom k)
      (by rw [← functionFieldAlgHom_comp, IsIso.hom_inv_id, functionFieldAlgHom_id])
      (by rw [← functionFieldAlgHom_comp, IsIso.inv_hom_id, functionFieldAlgHom_id])).toRingEquiv
  exact AlgEquiv.Algebra.isSeparable
    ({ e with map_smul' := fun r x ↦ e.map_mul r x } :
      Y.toScheme.functionField ≃ₐ[Y.toScheme.functionField] _)

/-- Composition of separable dominant morphisms of regular proper curves is separable. -/
theorem IsSeparable.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSeparable f) (hg : IsSeparable g) :
    IsSeparable (f ≫ g) := by
  let := functionFieldAlgebra f; let := functionFieldAlgebra g
  let := functionFieldAlgebra (f ≫ g)
  have := hf.algebra_isSeparable; have := hg.algebra_isSeparable
  have : IsScalarTower Z.toScheme.functionField Y.toScheme.functionField X.toScheme.functionField :=
    .of_algebraMap_eq fun z ↦ by
      change ((f ≫ g).hom.functionFieldAlgHom k) z =
        f.hom.functionFieldAlgHom k (g.hom.functionFieldAlgHom k z)
      rw [functionFieldAlgHom_comp, AlgHom.comp_apply]
  rw [isSeparable_iff_toAlgebra]
  exact Algebra.IsSeparable.trans Z.toScheme.functionField
    Y.toScheme.functionField X.toScheme.functionField

/-- Over a characteristic-zero field, every dominant `k`-morphism of curves is separable. -/
theorem IsSeparable.of_charZero [CharZero k] (f : X ⟶ Y) : IsSeparable f := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f
  have : CharZero Y.toScheme.functionField :=
    charZero_of_injective_algebraMap (algebraMap k Y.toScheme.functionField).injective
  rw [isSeparable_iff_toAlgebra]; infer_instance

/-- Scheme-theoretic ramification divisor `R_f ∈ Div(X)` transporting `Diff(k(X)/k(Y))`. -/
@[expose] noncomputable def ramificationDivisor (f : X ⟶ Y) (hf : IsSeparable f) :
    SchemeWeilDivisor X.toScheme :=
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  (equivFunctionFieldDivisor X).symm
    (Divisor.different k X.toScheme.functionField (isFunctionField Y))

/-- Definitional equation for `ramificationDivisor f` via `Divisor.different`. -/
theorem ramificationDivisor_def (f : X ⟶ Y) (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    ramificationDivisor f hf = (equivFunctionFieldDivisor X).symm
      (Divisor.different k X.toScheme.functionField (isFunctionField Y)) := rfl

/-- Under `equivFunctionFieldDivisor`, `ramificationDivisor f hf` is `Divisor.different`. -/
@[simp] theorem equivFunctionFieldDivisor_ramificationDivisor (f : X ⟶ Y)
    (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    equivFunctionFieldDivisor X (ramificationDivisor f hf) =
      Divisor.different k X.toScheme.functionField (isFunctionField Y) := by
  rw [ramificationDivisor_def, AddEquiv.apply_symm_apply]

/-- Coefficient of `ramificationDivisor f hf` at `x` is the different exponent at `x`. -/
@[simp] theorem coeff_ramificationDivisor (f : X ⟶ Y) (hf : IsSeparable f)
    (x : CodimensionOnePoint X.toScheme) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    (ramificationDivisor f hf).coeff x = Place.differentExponent k Y.toScheme.functionField
      (X.toScheme.toPlace (k := k) (x : X.toScheme)) := by
  rw [ramificationDivisor_def, coeff_equivFunctionFieldDivisor_symm, Divisor.coeff_different]

/-- The `k`-relative degree of `ramificationDivisor f hf` equals `deg(Diff(k(X)/k(Y)))`. -/
@[simp] theorem relativeDegree_ramificationDivisor (f : X ⟶ Y) (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k)) (ramificationDivisor f hf) =
      Divisor.degree (Divisor.different k X.toScheme.functionField (isFunctionField Y)) := by
  rw [ramificationDivisor_def, relativeDegree_equivFunctionFieldDivisor_symm]

/-- Scheme-theoretic tame ramification divisor `R_{f,tame}` transporting `tameDifferent`. -/
@[expose] noncomputable def tameRamificationDivisor (f : X ⟶ Y) (hf : IsSeparable f) :
    SchemeWeilDivisor X.toScheme :=
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  (equivFunctionFieldDivisor X).symm
    (Divisor.tameDifferent k X.toScheme.functionField (isFunctionField Y))

/-- Definitional equation for `tameRamificationDivisor f` via `Divisor.tameDifferent`. -/
theorem tameRamificationDivisor_def (f : X ⟶ Y) (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    tameRamificationDivisor f hf = (equivFunctionFieldDivisor X).symm
      (Divisor.tameDifferent k X.toScheme.functionField (isFunctionField Y)) := rfl

/-- Under `equivFunctionFieldDivisor`, `tameRamificationDivisor f hf` is `tameDifferent`. -/
@[simp] theorem equivFunctionFieldDivisor_tameRamificationDivisor (f : X ⟶ Y)
    (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    equivFunctionFieldDivisor X (tameRamificationDivisor f hf) =
      Divisor.tameDifferent k X.toScheme.functionField (isFunctionField Y) := by
  rw [tameRamificationDivisor_def, AddEquiv.apply_symm_apply]

/-- Coefficient of `tameRamificationDivisor f hf` at `x` is `e(P_x | P_y) - 1`. -/
@[simp] theorem coeff_tameRamificationDivisor (f : X ⟶ Y) (hf : IsSeparable f)
    (x : CodimensionOnePoint X.toScheme) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    (tameRamificationDivisor f hf).coeff x = (Place.ramificationIdx Y.toScheme.functionField
      (X.toScheme.toPlace (k := k) (x : X.toScheme)) : ℤ) - 1 := by
  rw [tameRamificationDivisor_def, coeff_equivFunctionFieldDivisor_symm,
    Divisor.coeff_tameDifferent]

/-- The `k`-relative degree of `tameRamificationDivisor f hf` equals `deg(tameDifferent)`. -/
@[simp] theorem relativeDegree_tameRamificationDivisor (f : X ⟶ Y) (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k))
        (tameRamificationDivisor f hf) =
      Divisor.degree (Divisor.tameDifferent k X.toScheme.functionField (isFunctionField Y)) := by
  rw [tameRamificationDivisor_def, relativeDegree_equivFunctionFieldDivisor_symm]

/-- The tame ramification divisor `R_{f,tame}` is effective. -/
theorem tameRamificationDivisor_nonneg (f : X ⟶ Y) (hf : IsSeparable f) :
    0 ≤ tameRamificationDivisor f hf := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [tameRamificationDivisor_def, equivFunctionFieldDivisor_symm_nonneg_iff]
  exact Divisor.tameDifferent_nonneg k X.toScheme.functionField (isFunctionField Y)

/-- Dedekind's different inequality on curves: `R_{f,tame} ≤ R_f`. -/
theorem tameRamificationDivisor_le_ramificationDivisor (f : X ⟶ Y) (hf : IsSeparable f) :
    tameRamificationDivisor f hf ≤ ramificationDivisor f hf := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [tameRamificationDivisor_def, ramificationDivisor_def, equivFunctionFieldDivisor_symm_le_iff]
  exact Divisor.tameDifferent_le_different k X.toScheme.functionField (isFunctionField Y)

/-- The scheme-theoretic ramification divisor `R_f` is effective. -/
theorem ramificationDivisor_nonneg (f : X ⟶ Y) (hf : IsSeparable f) :
    0 ≤ ramificationDivisor f hf :=
  (tameRamificationDivisor_nonneg f hf).trans
    (tameRamificationDivisor_le_ramificationDivisor f hf)

/-- `R_{f,tame} = R_f` holds iff every place of `k(X)` is tamely ramified over `k(Y)`. -/
theorem tameRamificationDivisor_eq_ramificationDivisor_iff (f : X ⟶ Y)
    (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    tameRamificationDivisor f hf = ramificationDivisor f hf ↔
      ∀ P : Place k X.toScheme.functionField, Place.IsTame k Y.toScheme.functionField P := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [← (equivFunctionFieldDivisor X).injective.eq_iff,
    equivFunctionFieldDivisor_tameRamificationDivisor,
    equivFunctionFieldDivisor_ramificationDivisor, Divisor.tameDifferent_eq_different_iff]

/-- **Geometric Riemann–Hurwitz formula**: for a separable dominant `k`-morphism `f : X ⟶ Y` of
regular proper curves over exact `k`, `2g(X) - 2 = deg(f)(2g(Y) - 2) + deg_k R_f`. -/
theorem riemann_hurwitz (f : X ⟶ Y) (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    2 * (X.toScheme.genus k : ℤ) - 2 =
      degree f * (2 * (Y.toScheme.genus k : ℤ) - 2) +
        SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k))
          (ramificationDivisor f hf) := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [genus_toScheme_eq_genus_functionField X hX, genus_toScheme_eq_genus_functionField Y hY,
    degree_eq_finrank_toAlgebra f, relativeDegree_ramificationDivisor,
    ← geometricDegree_eq_finrank Y.toScheme.functionField k X.toScheme.functionField]
  exact hurwitz_genus_formula_geometricDegree (isFunctionField Y) (isFunctionField X) hY hX

/-- **Tame Riemann–Hurwitz lower bound**: `deg(f)(2g(Y) - 2) + deg_k R_{f,tame} ≤ 2g(X) - 2`. -/
theorem degree_mul_two_mul_genus_sub_two_add_tameRamificationDivisor_le (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    degree f * (2 * (Y.toScheme.genus k : ℤ) - 2) +
        SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k))
          (tameRamificationDivisor f hf) ≤
      2 * (X.toScheme.genus k : ℤ) - 2 := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [genus_toScheme_eq_genus_functionField X hX, genus_toScheme_eq_genus_functionField Y hY,
    degree_eq_finrank_toAlgebra f, relativeDegree_tameRamificationDivisor,
    ← geometricDegree_eq_finrank Y.toScheme.functionField k X.toScheme.functionField]
  exact geometricDegree_mul_add_degree_tameDifferent_le
    (isFunctionField Y) (isFunctionField X) hY hX

/-- Tame Riemann–Hurwitz equality holds iff every place of `k(X)` is tame over `k(Y)`. -/
theorem two_mul_genus_sub_two_eq_tameRamificationDivisor_iff (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    let := functionFieldAlgebra f; have := isScalarTower_functionField f
    have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
    2 * (X.toScheme.genus k : ℤ) - 2 =
        degree f * (2 * (Y.toScheme.genus k : ℤ) - 2) +
          SchemeWeilDivisor.relativeDegree (X.toScheme ↘ Spec (.of k))
            (tameRamificationDivisor f hf) ↔
      ∀ P : Place k X.toScheme.functionField, Place.IsTame k Y.toScheme.functionField P := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [genus_toScheme_eq_genus_functionField X hX, genus_toScheme_eq_genus_functionField Y hY,
    degree_eq_finrank_toAlgebra f, relativeDegree_tameRamificationDivisor,
    ← geometricDegree_eq_finrank Y.toScheme.functionField k X.toScheme.functionField]
  exact two_mul_genus_sub_two_eq_iff_forall_isTame
    (isFunctionField Y) (isFunctionField X) hY hX

/-- **Lüroth–Severi genus monotonicity**: `g(Y) ≤ g(X)` for separable covers over exact `k`. -/
theorem genus_le_genus (f : X ⟶ Y) (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    Y.toScheme.genus k ≤ X.toScheme.genus k := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  rw [genus_toScheme_eq_genus_functionField X hX, genus_toScheme_eq_genus_functionField Y hY]
  exact TauCeti.genus_le_genus (isFunctionField Y) (isFunctionField X) hY hX

/-- A curve dominated separably by a genus-zero curve over an exact constant field has genus 0. -/
theorem genus_eq_zero_of_genus_eq_zero (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 0) : Y.toScheme.genus k = 0 :=
  Nat.eq_zero_of_le_zero ((Hom.genus_le_genus f hX hY hf).trans hgX.le)

/-- An unramified separable cover by a genus-zero curve over exact `k` has degree one. -/
theorem degree_eq_one_of_genus_eq_zero_of_ramificationDivisor_eq_zero (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 0) (hR : ramificationDivisor f hf = 0) : degree f = 1 := by
  have hgY : Y.toScheme.genus k = 0 := genus_eq_zero_of_genus_eq_zero f hX hY hf hgX
  have hrh := riemann_hurwitz f hX hY hf
  rw [hgX, hgY, hR, map_zero] at hrh; omega

/-- An unramified separable cover by a genus-zero curve over exact `k` is an isomorphism. -/
theorem isIso_of_genus_eq_zero_of_ramificationDivisor_eq_zero (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 0) (hR : ramificationDivisor f hf = 0) : IsIso f :=
  (isIso_iff_degree_eq_one f).mpr
    (degree_eq_one_of_genus_eq_zero_of_ramificationDivisor_eq_zero f hX hY hf hgX hR)

/-- **Genus-zero unramified rigidity**: `g(X) = 0` and `R_f = 0` force `g(Y) = 0`, `IsIso f`. -/
theorem genus_eq_zero_and_degree_eq_one_and_isIso_of_unramified (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 0) (hR : ramificationDivisor f hf = 0) :
    Y.toScheme.genus k = 0 ∧ degree f = 1 ∧ IsIso f :=
  ⟨genus_eq_zero_of_genus_eq_zero f hX hY hf hgX,
    degree_eq_one_of_genus_eq_zero_of_ramificationDivisor_eq_zero f hX hY hf hgX hR,
    isIso_of_genus_eq_zero_of_ramificationDivisor_eq_zero f hX hY hf hgX hR⟩

/-- **Genus-one unramifiedness**: separable maps between genus-one curves satisfy `R_f = 0`. -/
theorem ramificationDivisor_eq_zero_of_genus_eq_one (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 1) (hgY : Y.toScheme.genus k = 1) :
    ramificationDivisor f hf = 0 := by
  let := functionFieldAlgebra f; have := isScalarTower_functionField f
  have := finiteDimensional_functionField f; have := hf.algebra_isSeparable
  have hrh := riemann_hurwitz f hX hY hf
  rw [hgX, hgY, relativeDegree_ramificationDivisor] at hrh
  have hdeg :
      Divisor.degree (Divisor.different k X.toScheme.functionField (isFunctionField Y)) = 0 := by
    omega
  have hdiff : Divisor.different k X.toScheme.functionField (isFunctionField Y) = 0 :=
    (Divisor.degree_eq_zero_iff (isFunctionField X)
      (Divisor.different_nonneg k X.toScheme.functionField (isFunctionField Y))).mp hdeg
  rw [ramificationDivisor_def, hdiff, map_zero]

end Hom

/-! ### Automorphism Group Isomorphism and Hurwitz `84(g - 1)` Bound -/

/-- Multiplicative isomorphism `Aut X ≃* (k(X) ≃ₐ[k] k(X))`, `e ↦ (e⁻¹)^*`. -/
@[expose] noncomputable def autMulEquivFunctionField (X : RegularProperCurveCat k) :
    Aut X ≃* (X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) where
  toFun e := AlgEquiv.ofAlgHom
    (e.asIso.inv.hom.functionFieldAlgHom k) (e.asIso.hom.hom.functionFieldAlgHom k)
    (by rw [← Hom.functionFieldAlgHom_comp, e.asIso.inv_hom_id, Hom.functionFieldAlgHom_id])
    (by rw [← Hom.functionFieldAlgHom_comp, e.asIso.hom_inv_id, Hom.functionFieldAlgHom_id])
  invFun φ := Aut.of
    { hom := RegularProperCurveCat.homOfAlgHom φ.symm.toAlgHom
      inv := RegularProperCurveCat.homOfAlgHom φ.toAlgHom
      hom_inv_id := by
        apply RegularProperCurveCat.functionFieldAlgHom_injective; dsimp only
        rw [Hom.functionFieldAlgHom_comp, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
          RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom, Hom.functionFieldAlgHom_id]
        exact AlgHom.ext fun _ ↦ φ.symm_apply_apply _
      inv_hom_id := by
        apply RegularProperCurveCat.functionFieldAlgHom_injective; dsimp only
        rw [Hom.functionFieldAlgHom_comp, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
          RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom, Hom.functionFieldAlgHom_id]
        exact AlgHom.ext fun _ ↦ φ.apply_symm_apply _ }
  left_inv e := by
    ext1; ext1; exact RegularProperCurveCat.homOfAlgHom_functionFieldAlgHom e.asIso.hom
  right_inv φ := AlgEquiv.ext fun z ↦
    DFunLike.congr_fun (RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom φ.toAlgHom) z
  map_mul' e₁ e₂ := by
    ext z; rw [AlgEquiv.mul_apply]
    change (((e₁ * e₂).asIso.inv).hom.functionFieldAlgHom k) z = _
    rw [Aut.mul_asIso, Iso.trans_inv, Hom.functionFieldAlgHom_comp, AlgHom.comp_apply]; rfl

/-- Evaluating `autMulEquivFunctionField X e` at `z` pulls `z` back along `e⁻¹`. -/
@[simp, grind =] theorem autMulEquivFunctionField_apply (X : RegularProperCurveCat k) (e : Aut X)
    (z : X.toScheme.functionField) :
    autMulEquivFunctionField X e z = e.asIso.inv.hom.functionFieldAlgHom k z := rfl

/-- Forward morphism of `(autMulEquivFunctionField X).symm φ` is `homOfAlgHom φ.symm`. -/
@[simp, grind =] theorem autMulEquivFunctionField_symm_apply_hom (X : RegularProperCurveCat k)
    (φ : X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    ((autMulEquivFunctionField X).symm φ).asIso.hom =
      RegularProperCurveCat.homOfAlgHom φ.symm.toAlgHom := rfl

/-- Inverse morphism of `(autMulEquivFunctionField X).symm φ` is `homOfAlgHom φ`. -/
@[simp, grind =] theorem autMulEquivFunctionField_symm_apply_inv (X : RegularProperCurveCat k)
    (φ : X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    ((autMulEquivFunctionField X).symm φ).asIso.inv =
      RegularProperCurveCat.homOfAlgHom φ.toAlgHom := rfl

/-- Evaluating `(autMulEquivFunctionField X).symm φ` gives forward/inverse `homOfAlgHom`. -/
theorem autMulEquivFunctionField_symm_apply (X : RegularProperCurveCat k)
    (φ : X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :
    ((autMulEquivFunctionField X).symm φ).asIso.hom =
        RegularProperCurveCat.homOfAlgHom φ.symm.toAlgHom ∧
      ((autMulEquivFunctionField X).symm φ).asIso.inv =
        RegularProperCurveCat.homOfAlgHom φ.toAlgHom := ⟨rfl, rfl⟩

/-- **Hurwitz automorphism bound of prime-to-`p` order**: over a perfect field `k` of characteristic
`p`, any finite subgroup `G ≤ Aut X` with `¬ p ∣ |G|` and `g(X) ≥ 2` satisfies `|G| ≤ 84(g - 1)`. -/
theorem natCard_subgroup_aut_le_eighty_four_mul_genus_sub_one_of_not_dvd [PerfectField k] (p : ℕ)
    [CharP k p] (X : RegularProperCurveCat k)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField) (G : Subgroup (Aut X)) [Finite G]
    (hg : 2 ≤ X.toScheme.genus k) (hp : ¬ p ∣ Nat.card G) :
    Nat.card G ≤ 84 * (X.toScheme.genus k - 1) := by
  let G' := G.map (autMulEquivFunctionField X).toMonoidHom
  let eG : G ≃* G' := G.equivMapOfInjective _ (autMulEquivFunctionField X).injective
  have : Finite G' := Finite.of_equiv G eG.toEquiv
  have hcard : Nat.card G = Nat.card G' := Nat.card_congr eG.toEquiv
  have hgF : 2 ≤ TauCeti.genus k X.toScheme.functionField := by
    rwa [← genus_toScheme_eq_genus_functionField X hX]
  rw [hcard, genus_toScheme_eq_genus_functionField X hX]
  exact natCard_le_eighty_four_mul_genus_sub_one_of_not_dvd p (isFunctionField X) hX G' hgF
    (hcard ▸ hp)

/-- **Hurwitz automorphism bound in characteristic zero**: every finite subgroup `G ≤ Aut X` on a
curve `X` of genus `g(X) ≥ 2` over exact `k` satisfies `|G| ≤ 84 (g(X) - 1)`. -/
theorem natCard_subgroup_aut_le_eighty_four_mul_genus_sub_one [CharZero k]
    (X : RegularProperCurveCat k) (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (G : Subgroup (Aut X)) [Finite G] (hg : 2 ≤ X.toScheme.genus k) :
    Nat.card G ≤ 84 * (X.toScheme.genus k - 1) := by
  let G' := G.map (autMulEquivFunctionField X).toMonoidHom
  let eG : G ≃* G' := G.equivMapOfInjective _ (autMulEquivFunctionField X).injective
  have : Finite G' := Finite.of_equiv G eG.toEquiv
  have hgF : 2 ≤ TauCeti.genus k X.toScheme.functionField := by
    rwa [← genus_toScheme_eq_genus_functionField X hX]
  rw [Nat.card_congr eG.toEquiv, genus_toScheme_eq_genus_functionField X hX]
  exact natCard_le_eighty_four_mul_genus_sub_one_of_charZero (isFunctionField X) hX G' hgF

/-- **Hurwitz bound for the full automorphism group** when `Aut X` is finite and `g(X) ≥ 2`. -/
theorem natCard_aut_le_eighty_four_mul_genus_sub_one [CharZero k] (X : RegularProperCurveCat k)
    [Finite (Aut X)] (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hg : 2 ≤ X.toScheme.genus k) :
    Nat.card (Aut X) ≤ 84 * (X.toScheme.genus k - 1) := by
  have : Finite (X.toScheme.functionField ≃ₐ[k] X.toScheme.functionField) :=
    Finite.of_equiv (Aut X) (autMulEquivFunctionField X).toEquiv
  have hgF : 2 ≤ TauCeti.genus k X.toScheme.functionField := by
    rwa [← genus_toScheme_eq_genus_functionField X hX]
  rw [Nat.card_congr (autMulEquivFunctionField X).toEquiv,
    genus_toScheme_eq_genus_functionField X hX]
  exact card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero (isFunctionField X) hX hgF

/-! ### Projective Line, Frobenius Inseparability Witness, and Klein Quartic Curve Witnesses -/

variable (k) in
/-- The projective line `ℙ¹_k` packaged as an object of `RegularProperCurveCat k`. -/
@[expose] noncomputable def projectiveLineCurve : RegularProperCurveCat k :=
  RegularProperCurveCat.of (projectiveLine k)

/-- The underlying scheme of `projectiveLineCurve k` is `projectiveLine k`. -/
@[simp, grind =] theorem projectiveLineCurve_toScheme :
    (projectiveLineCurve k).toScheme = projectiveLine k := rfl

/-- The base field `k` is integrally closed in the function field of `ℙ¹_k`. -/
theorem isIntegrallyClosedIn_projectiveLineCurve :
    IsIntegrallyClosedIn k (projectiveLineCurve k).toScheme.functionField :=
  (projectiveLine.functionFieldEquiv k).toAlgHom.isIntegrallyClosedIn
    (projectiveLine.functionFieldEquiv k).injective inferInstance

/-- Over any field `k`, the projective line `ℙ¹_k` has cohomological genus zero. -/
@[grind =] theorem genus_projectiveLineCurve :
    (projectiveLineCurve k).toScheme.genus k = 0 := by
  let F : Type u := (projectiveLineCurve k).toScheme.functionField
  let e : F ≃ₐ[k] RatFunc k := projectiveLine.functionFieldEquiv k
  let : Algebra F (RatFunc k) := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k F (RatFunc k) := .of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  have : FiniteDimensional F (RatFunc k) :=
    Module.Finite.of_equiv_equiv (RingEquiv.refl F) e.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  have : Algebra.IsSeparable F (RatFunc k) :=
    AlgEquiv.Algebra.isSeparable
      ({ e.toRingEquiv with map_smul' := fun r x ↦ e.toRingEquiv.map_mul r x } : F ≃ₐ[F] _)
  rw [genus_toScheme_eq_genus_functionField (projectiveLineCurve k)
    isIntegrallyClosedIn_projectiveLineCurve]
  exact Nat.eq_zero_of_le_zero ((TauCeti.genus_le_genus (isFunctionField (projectiveLineCurve k))
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_projectiveLineCurve inferInstance).trans
      (genus_ratFunc k).le)

/-- Positive separability witness: the identity morphism on `ℙ¹_ℚ` is separable. -/
theorem isSeparable_id_projectiveLineCurveRat :
    Hom.IsSeparable (𝟙 (projectiveLineCurve ℚ) : projectiveLineCurve ℚ ⟶ projectiveLineCurve ℚ) :=
  Hom.isSeparable_id (projectiveLineCurve ℚ)

/-- The Frobenius `𝔽₂`-algebra endomorphism `z ↦ z ^ 2` on the function field of `ℙ¹_{𝔽₂}`. -/
@[expose] noncomputable def projectiveLineFrobeniusAlgHom :
    (projectiveLineCurve (ZMod 2)).toScheme.functionField →ₐ[ZMod 2]
      (projectiveLineCurve (ZMod 2)).toScheme.functionField :=
  let F : Type := (projectiveLineCurve (ZMod 2)).toScheme.functionField
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  { frobenius F 2 with
    commutes' := fun c ↦ by
      change (algebraMap (ZMod 2) F c) ^ 2 = algebraMap (ZMod 2) F c
      rw [← map_pow]; congr 1; fin_cases c <;> rfl }

/-- The relative Frobenius endomorphism of `ℙ¹_{𝔽₂}` induced by squaring on its function field. -/
@[expose] noncomputable def projectiveLineFrobeniusEndo :
    projectiveLineCurve (ZMod 2) ⟶ projectiveLineCurve (ZMod 2) :=
  RegularProperCurveCat.homOfAlgHom projectiveLineFrobeniusAlgHom

/-- Negative separability witness: the Frobenius endomorphism of `ℙ¹_{𝔽₂}` is not separable. -/
theorem not_isSeparable_projectiveLineFrobeniusEndo :
    ¬ Hom.IsSeparable projectiveLineFrobeniusEndo := by
  intro hsep
  let F : Type := (projectiveLineCurve (ZMod 2)).toScheme.functionField
  have hchar : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  let e : F ≃ₐ[ZMod 2] RatFunc (ZMod 2) := projectiveLine.functionFieldEquiv (ZMod 2)
  let t : F := e.symm RatFunc.X
  have halg : ∀ z : F,
      @algebraMap F F _ _ (Hom.functionFieldAlgebra projectiveLineFrobeniusEndo) z =
        z ^ 2 := fun z ↦ by
    rw [Hom.algebraMap_functionFieldAlgebra_apply]
    exact DFunLike.congr_fun
      (RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom projectiveLineFrobeniusAlgHom) z
  let : Algebra F F := Hom.functionFieldAlgebra projectiveLineFrobeniusEndo
  have hminsep : (minpoly F t).Separable :=
    @Algebra.IsSeparable.isSeparable F F _ _ _ hsep.algebra_isSeparable t
  have hp0 : Polynomial.aeval (R := F) (A := F) t (Polynomial.X ^ 2 - Polynomial.C t) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg t, sub_self]
  have hpmonic : (Polynomial.X ^ 2 - Polynomial.C t).Monic :=
    Polynomial.monic_X_pow_sub_C t two_ne_zero
  have htint : IsIntegral F t := ⟨Polynomial.X ^ 2 - Polynomial.C t, hpmonic, hp0⟩
  have hdvd : minpoly F t ∣ Polynomial.X ^ 2 - Polynomial.C t := minpoly.dvd F t hp0
  have hpdeg : (Polynomial.X ^ 2 - Polynomial.C t).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (n := 2) (a := t)
  have hle : (minpoly F t).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hpmonic.ne_zero).trans_eq hpdeg
  have hpos : 0 < (minpoly F t).natDegree := minpoly.natDegree_pos htint
  have hne2 : (minpoly F t).natDegree ≠ 2 := by
    intro h2
    have heq : minpoly F t = Polynomial.X ^ 2 - Polynomial.C t :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic htint) hpmonic hdvd
        (hpdeg.trans h2.symm).le).symm
    have hderiv : Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C t) = 0 := by
      have h20 : (2 : F) = 0 := (Nat.cast_two (R := F)).symm.trans (CharP.cast_eq_zero F 2)
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, Nat.cast_two, h20, map_zero, zero_mul]
    exact hminsep.aeval_derivative_ne_zero (minpoly.aeval F t) (by rw [heq, hderiv, map_zero])
  have hdeg1 : (minpoly F t).degree = 1 :=
    (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr (by omega)
  obtain ⟨y, hy⟩ : ∃ y : F, algebraMap F F y = t := minpoly.mem_range_of_degree_eq_one F t hdeg1
  rw [halg] at hy
  have hXsq : e y * e y = RatFunc.X := by
    rw [← sq, ← map_pow, hy]; exact e.apply_symm_apply RatFunc.X
  have hey0 : e y ≠ 0 := fun h0 ↦ RatFunc.X_ne_zero (by rw [← hXsq, h0, zero_mul])
  have hdegX := congrArg RatFunc.intDegree hXsq
  rw [RatFunc.intDegree_mul hey0 hey0, RatFunc.intDegree_X] at hdegX; omega

/-- The smooth Klein quartic in `ℙ²_k` packaged as a regular proper curve when `7 ≠ 0` in `k`. -/
@[expose] noncomputable def kleinQuarticCurve (h7 : (7 : k) ≠ 0) : RegularProperCurveCat k :=
  have := projectivePlaneCurve.isCurveOver_kleinQuartic h7
  have := projectivePlaneCurve.isDiscreteValuationRing_stalk (isHomogeneous_kleinQuartic k)
    (forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7)
  RegularProperCurveCat.of (projectivePlaneCurve (isHomogeneous_kleinQuartic k))

/-- The underlying scheme of `kleinQuarticCurve h7` is the projective Klein quartic curve. -/
@[simp, grind =] theorem kleinQuarticCurve_toScheme (h7 : (7 : k) ≠ 0) :
    (kleinQuarticCurve h7).toScheme = projectivePlaneCurve (isHomogeneous_kleinQuartic k) := rfl

/-- The Klein quartic over `ℚ` as an object of `RegularProperCurveCat ℚ`. -/
@[expose] noncomputable def kleinQuarticCurveRat : RegularProperCurveCat ℚ :=
  kleinQuarticCurve (by norm_num)

/-- The underlying scheme of `kleinQuarticCurveRat` is the projective Klein quartic over `ℚ`. -/
@[simp, grind =] theorem kleinQuarticCurveRat_toScheme :
    kleinQuarticCurveRat.toScheme = projectivePlaneCurve (isHomogeneous_kleinQuartic ℚ) := rfl

/-- `ℚ` is integrally closed in the function field of `kleinQuarticCurveRat`. -/
theorem isIntegrallyClosedIn_kleinQuarticCurveRat :
    IsIntegrallyClosedIn ℚ kleinQuarticCurveRat.toScheme.functionField :=
  projectivePlaneCurve.isIntegrallyClosedIn_functionField_kleinQuartic (by norm_num)

/-- The Klein quartic `kleinQuarticCurveRat` over `ℚ` has cohomological genus `3`. -/
@[grind =] theorem genus_kleinQuarticCurveRat : kleinQuarticCurveRat.toScheme.genus ℚ = 3 :=
  projectivePlaneCurve.genus_kleinQuartic (by norm_num)

/-- Every finite subgroup of `Aut_ℚ(C_Klein)` has order at most `168 = 84 (3 - 1)`. -/
theorem natCard_subgroup_aut_kleinQuarticCurveRat_le
    (G : Subgroup (Aut kleinQuarticCurveRat)) [Finite G] : Nat.card G ≤ 168 := by
  have h := natCard_subgroup_aut_le_eighty_four_mul_genus_sub_one kleinQuarticCurveRat
    isIntegrallyClosedIn_kleinQuarticCurveRat G (by rw [genus_kleinQuarticCurveRat]; omega)
  rwa [genus_kleinQuarticCurveRat] at h

end PaperLib.AlgebraicGeometry.Curves
end

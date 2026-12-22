module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.GeometricallyIntegral
public import Mathlib.Basic.Real.Basic
public import TauCeti.AlgebraicGeometry.Curves.Category

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Polynomial.Bivariate
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing

/-!
# Pseudo-Algebraically Closed (PAC) Fields

A field $L$ is *pseudo-algebraically closed* ($\mathrm{PAC}$), introduced by Ax (1968) and Frey
(1973), if every geometrically integral algebraic variety over $L$ admits an $L$-rational point.
Equivalently, for every geometrically integral variety $X$ over a subfield $K \subseteq L$, the
set of $L$-rational points $X(L)$ is nonempty and Zariski dense in $X$.

## Main declarations

- `AlgebraicGeometry.IsPACField`, `AlgebraicGeometry.isPACField_def`,
  `AlgebraicGeometry.isPACField_iff`: the `Prop`-valued typeclass of pseudo-algebraically closed
  fields and its definitional characterizations.
- `AlgebraicGeometry.IsPACField.nonempty_rationalPoint_of_algebra`,
  `AlgebraicGeometry.IsPACField.nonempty_rationalPoint_of_isOver`,
  `AlgebraicGeometry.isPACField_iff_of_ringEquiv`, `RingEquiv.isPACField_iff`,
  `AlgEquiv.isPACField_iff`: scalar-extension point acquisition, covariant pushforward along
  base-preserving morphisms, and invariance under field isomorphisms.
- `AlgebraicGeometry.IsPACField.exists_rationalPoint_mem_opens`,
  `AlgebraicGeometry.IsPACField.dense_range_rationalPoint`,
  `AlgebraicGeometry.IsPACField.exists_aeval_eq_zero_of_isAbsolutelyIrreducible`,
  `AlgebraicGeometry.IsPACField.exists_eval_eq_zero_of_isAbsolutelyIrreducible`,
  `AlgebraicGeometry.Scheme.IsCurveOver.isProperVarietyOver`,
  `AlgebraicGeometry.Scheme.IsCurveOver.isGeometricallyIntegralVarietyOver`,
  `AlgebraicGeometry.IsPACField.nonempty_rationalPoint_curve`,
  `AlgebraicGeometry.IsPACField.nonempty_rationalPoint_curve_of_algebra`: Zariski density of
  rational points, zeros of absolutely irreducible polynomials, and curve specializations.
- `AlgebraicGeometry.IsPACField.of_isAlgClosed`, `AlgebraicGeometry.IsPACField.infinite`,
  `AlgebraicGeometry.not_isPACField_of_finite`,
  `AlgebraicGeometry.not_isPACField_of_linearOrderedField`,
  `AlgebraicGeometry.not_isPACField_real`, `AlgebraicGeometry.not_isPACField_rat`: every
  algebraically closed field is $\mathrm{PAC}$, every $\mathrm{PAC}$ field is infinite, and no
  strictly linearly ordered field (in particular $\mathbb{R}$ or $\mathbb{Q}$) is $\mathrm{PAC}$.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Pseudo-algebraically closed fields and base-change permanence -/

/-- A field `L` is *pseudo-algebraically closed* (`PAC`) if every geometrically integral algebraic
variety over `L` admits an `L`-rational point. -/
class IsPACField (L : Type u) [Field L] : Prop where
  /-- Every geometrically integral variety over `L` has at least one `L`-rational point. -/
  nonempty_rationalPoint : ∀ (X : Scheme.{u}) [X.Over (Spec (.of L))]
    [X.IsGeometricallyIntegralVarietyOver L],
    Nonempty ((X ↘ Spec (.of L)).RationalPoint L)

/-- Definitional characterization of `AlgebraicGeometry.IsPACField`. -/
theorem isPACField_def (L : Type u) [Field L] :
    IsPACField L ↔ ∀ (X : Scheme.{u}) [X.Over (Spec (.of L))]
      [X.IsGeometricallyIntegralVarietyOver L],
      Nonempty ((X ↘ Spec (.of L)).RationalPoint L) :=
  ⟨fun h ↦ h.nonempty_rationalPoint, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isPACField_iff {L : Type u} [Field L] :
    IsPACField L ↔ ∀ (X : Scheme.{u}) [X.Over (Spec (.of L))]
      [X.IsGeometricallyIntegralVarietyOver L],
      Nonempty ((X ↘ Spec (.of L)).RationalPoint L) :=
  isPACField_def L

/-- If `L` is a `PAC` field over a subfield `K`, then every geometrically integral variety `X`
over `K` acquires an `L`-rational point via scalar extension `X ×_{Spec K} Spec L`. -/
theorem IsPACField.nonempty_rationalPoint_of_algebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPACField L] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsGeometricallyIntegralVarietyOver K] :
    Nonempty ((X ↘ Spec (.of K)).RationalPoint L) := by
  obtain ⟨y⟩ := IsPACField.nonempty_rationalPoint (L := L) (X.scalarExtend K L)
  exact ⟨Scheme.Hom.rationalPointBaseChangeEquiv
    (Scheme.isPullback_scalarExtend (K := K) (L := L) (X := X)) L y⟩

/-- Pushing an `L`-rational point from a geometrically integral `K`-variety `X` along any
`K`-morphism `f : X ⟶ Z` yields an `L`-rational point of `Z` whenever `L` is `PAC`. -/
theorem IsPACField.nonempty_rationalPoint_of_isOver {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPACField L] {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Z (Spec (.of K))] [X.IsGeometricallyIntegralVarietyOver K] (f : X ⟶ Z)
    [f.IsOver (Spec (.of K))] :
    Nonempty ((Z ↘ Spec (.of K)).RationalPoint L) := by
  obtain ⟨x⟩ := IsPACField.nonempty_rationalPoint_of_algebra (K := K) (L := L) X
  exact ⟨Scheme.Hom.RationalPoint.map (comp_over f (Spec (.of K))) x⟩

/-- Transport `IsPACField` along a ring isomorphism `K ≃+* L` of fields in the same universe. -/
theorem IsPACField.of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    [IsPACField K] : IsPACField L := by
  refine ⟨fun X _ _ ↦ ?_⟩
  let _ : Algebra L K := e.symm.toRingHom.toAlgebra
  obtain ⟨p⟩ := IsPACField.nonempty_rationalPoint_of_algebra (K := L) (L := K) X
  refine ⟨⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p.hom, ?_⟩⟩
  rw [Category.assoc, p.comp_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact e.apply_symm_apply x

/-- Ring-isomorphic fields in the same universe are simultaneously `PAC` or non-`PAC`. -/
theorem isPACField_iff_of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    IsPACField K ↔ IsPACField L :=
  ⟨fun _ ↦ IsPACField.of_ringEquiv e, fun _ ↦ IsPACField.of_ringEquiv e.symm⟩

/-! ### Zariski density, affine hypersurfaces, and regular proper curves -/

/-- Every nonempty open subscheme `U` of a geometrically integral `K`-variety `X` contains the
image of an `L`-rational point whenever `L` is a `PAC` extension field of `K`. -/
theorem IsPACField.exists_rationalPoint_mem_opens {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPACField L] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsGeometricallyIntegralVarietyOver K] (U : X.Opens) [Nonempty U] :
    ∃ p : (X ↘ Spec (.of K)).RationalPoint L,
      p.hom (IsLocalRing.closedPoint L) ∈ (U : Set X) := by
  obtain ⟨q⟩ := IsPACField.nonempty_rationalPoint_of_algebra (K := K) (L := L) U.toScheme
  refine ⟨Scheme.Hom.RationalPoint.map (comp_over U.ι (Spec (.of K))) q, ?_⟩
  let u : U := q.hom (IsLocalRing.closedPoint L)
  have h : (Scheme.Hom.RationalPoint.map (comp_over U.ι (Spec (.of K))) q).hom
      (IsLocalRing.closedPoint L) = (u : X) :=
    (congrArg (fun f : Spec (.of L) ⟶ X ↦ f (IsLocalRing.closedPoint L))
      (Scheme.Hom.RationalPoint.map_hom _ q)).trans (U.ι_apply u)
  exact h ▸ u.property

/-- Over a `PAC` extension field `L / K`, the topological images of `L`-rational points are
Zariski dense in every geometrically integral variety `X` over `K`. -/
theorem IsPACField.dense_range_rationalPoint {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPACField L] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsGeometricallyIntegralVarietyOver K] :
    Dense (Set.range fun p : (X ↘ Spec (.of K)).RationalPoint L ↦
      p.hom (IsLocalRing.closedPoint L)) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hx⟩
  let U : X.Opens := ⟨V, hV⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨p, hp⟩ := IsPACField.exists_rationalPoint_mem_opens (K := K) (L := L) U
  exact ⟨p.hom (IsLocalRing.closedPoint L), hp, Set.mem_range_self p⟩

/-- Over a `PAC` extension field `L / K`, every absolutely irreducible polynomial `f` in finitely
many variables over `K` admits an `L`-rational zero. -/
theorem IsPACField.exists_aeval_eq_zero_of_isAbsolutelyIrreducible {K L : Type u} {σ : Type*}
    [Field K] [Field L] [Algebra K L] [IsPACField L] [Finite σ] {f : MvPolynomial σ K}
    (hf : MvPolynomial.IsAbsolutelyIrreducible f) :
    ∃ x : σ → L, MvPolynomial.aeval x f = 0 := by
  let eσ : σ ≃ ULift.{u} (Fin (Nat.card σ)) := (Finite.equivFin σ).trans Equiv.ulift.symm
  let f' : MvPolynomial (ULift.{u} (Fin (Nat.card σ))) K := MvPolynomial.rename eσ f
  have hf' : MvPolynomial.IsAbsolutelyIrreducible f' :=
    MvPolynomial.isAbsolutelyIrreducible_rename_iff.mpr hf
  have hvar : (affineHypersurface f').IsGeometricallyIntegralVarietyOver K :=
    (affineHypersurface.isGeometricallyIntegralVarietyOver_iff hf'.ne_zero).mpr hf'
  obtain ⟨p⟩ := IsPACField.nonempty_rationalPoint_of_algebra (K := K) (L := L)
    (affineHypersurface f')
  let y := affineHypersurface.rationalPointEquiv f' L p
  refine ⟨y.val ∘ eσ, ?_⟩
  have hy := y.property
  simpa [f', MvPolynomial.aeval_rename] using hy

/-- Over a `PAC` field `L`, every absolutely irreducible polynomial `f` in finitely many variables
over `L` admits a zero in `L^σ`. -/
theorem IsPACField.exists_eval_eq_zero_of_isAbsolutelyIrreducible {L : Type u} {σ : Type*}
    [Field L] [IsPACField L] [Finite σ] {f : MvPolynomial σ L}
    (hf : MvPolynomial.IsAbsolutelyIrreducible f) :
    ∃ x : σ → L, MvPolynomial.eval x f = 0 :=
  IsPACField.exists_aeval_eq_zero_of_isAbsolutelyIrreducible (K := L) (L := L) hf

/-- Every curve `X` over a field `K` (`Scheme.IsCurveOver K`) is a proper algebraic variety over
`K`. -/
theorem Scheme.IsCurveOver.isProperVarietyOver (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsCurveOver K] : X.IsProperVarietyOver K :=
  (Scheme.isProperVarietyOver_iff_isIntegral_and_isProper (K := K)).mpr
    ⟨inferInstance, inferInstance⟩

/-- Every geometrically integral curve `X` over a field `K` (`Scheme.IsCurveOver K`) is a
geometrically integral algebraic variety over `K`. -/
theorem Scheme.IsCurveOver.isGeometricallyIntegralVarietyOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] : X.IsGeometricallyIntegralVarietyOver K := by
  have : X.IsVarietyOver K := (Scheme.IsCurveOver.isProperVarietyOver K X).toIsVarietyOver
  exact ⟨⟩

/-- Every geometrically integral regular proper curve over a `PAC` field `L` has an `L`-rational
point. -/
theorem IsPACField.nonempty_rationalPoint_curve {L : Type u} [Field L] [IsPACField L]
    (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat L)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of L))] :
    Nonempty ((C.toScheme ↘ Spec (.of L)).RationalPoint L) := by
  have : C.toScheme.IsGeometricallyIntegralVarietyOver L :=
    Scheme.IsCurveOver.isGeometricallyIntegralVarietyOver L C.toScheme
  exact IsPACField.nonempty_rationalPoint C.toScheme

/-- If `L` is a `PAC` extension field of `K`, every geometrically integral regular proper curve
over `K` acquires an `L`-rational point. -/
theorem IsPACField.nonempty_rationalPoint_curve_of_algebra {K L : Type u} [Field K] [Field L]
    [Algebra K L] [IsPACField L] (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))] :
    Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := by
  have : C.toScheme.IsGeometricallyIntegralVarietyOver K :=
    Scheme.IsCurveOver.isGeometricallyIntegralVarietyOver K C.toScheme
  exact IsPACField.nonempty_rationalPoint_of_algebra (K := K) (L := L) C.toScheme

/-! ### Algebraically closed fields, infinitude of PAC fields, and ordered non-PAC witnesses -/

/-- Every algebraically closed field is pseudo-algebraically closed: any variety over `L` has a
closed point whose residue field is finite-dimensional over `L` and hence `L`-isomorphic to `L`. -/
instance IsPACField.of_isAlgClosed (L : Type u) [Field L] [IsAlgClosed L] : IsPACField L where
  nonempty_rationalPoint X _ hX := by
    have : IsIntegral X := hX.toIsVarietyOver.toIsIntegral
    obtain ⟨x, -, hx⟩ := Scheme.IsVarietyOver.exists_isClosed_singleton_mem (K := L) (X := X)
      isClosed_univ.isLocallyClosed Set.univ_nonempty
    have : FiniteDimensional L (X.residueField x) :=
      Scheme.finiteDimensional_residueField_of_isClosed (K := L) (X := X) hx
    exact ⟨Scheme.rationalPointEquivSigmaAlgHom.symm ⟨x, IsAlgClosed.lift⟩⟩

section FiniteAndOrdered
open scoped Polynomial Polynomial.Bivariate

/-- In `R[X][Y]` over an integral domain `R`, any linear polynomial `C p * Y - 1` with `p ≠ 0`
is irreducible. -/
private lemma irreducible_C_mul_Y_sub_one {R : Type*} [CommRing R] [IsDomain R]
    {p : Polynomial R} (hp : p ≠ 0) :
    Irreducible (Polynomial.C p * Y - 1 : Polynomial (Polynomial R)) := by
  have hdeg : (Polynomial.C p * Y - 1 : Polynomial (Polynomial R)).natDegree = 1 := by
    refine le_antisymm ?_ ?_
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_one] using hp
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at hab; simp [hab] at hdeg
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hab; simp [hab] at hdeg
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hc0 : a.coeff 0 * b.coeff 0 = -1 := by
    have h0 := congrArg (fun q : Polynomial (Polynomial R) ↦ q.coeff 0) hab
    rw [← Polynomial.C_1] at h0
    simpa [Polynomial.mul_coeff_zero] using h0.symm
  rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    exact Polynomial.isUnit_C.mpr
      (IsUnit.of_mul_eq_one (-b.coeff 0) (by linear_combination -hc0))
  · right
    have hb : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
    exact Polynomial.isUnit_C.mpr
      (IsUnit.of_mul_eq_one (-a.coeff 0) (by linear_combination -hc0))

/-- No finite field is pseudo-algebraically closed: the affine curve
`X_1 * ∏_{a ∈ L} (X_0 - a) - 1 = 0` is geometrically integral over `L` with empty `L`-points. -/
theorem not_isPACField_of_finite (L : Type u) [Field L] [Finite L] : ¬ IsPACField L := by
  intro hPAC
  let _ : Fintype L := Fintype.ofFinite L
  let f : MvPolynomial (Fin 2) L :=
    MvPolynomial.X 1 * (∏ a : L, (MvPolynomial.X 0 - MvPolynomial.C a)) - 1
  have hf_irr : MvPolynomial.IsAbsolutelyIrreducible f := by
    rw [MvPolynomial.isAbsolutelyIrreducible_iff]
    let P : Polynomial (AlgebraicClosure L) :=
      ∏ a : L, (Polynomial.X - Polynomial.C (algebraMap L (AlgebraicClosure L) a))
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _
    have heq : f.map (algebraMap L (AlgebraicClosure L)) =
        Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure L)
          (Polynomial.C P * Y - 1) := by
      simp [f, P, map_sub, map_mul, map_prod, mul_comm]
    rw [heq]
    exact (MulEquiv.irreducible_iff
      (Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure L)).toMulEquiv).mpr
      (irreducible_C_mul_Y_sub_one hP)
  obtain ⟨x, hx⟩ := IsPACField.exists_eval_eq_zero_of_isAbsolutelyIrreducible hf_irr
  have hprod : (∏ a : L, (x 0 - a)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (x 0)) (sub_self (x 0))
  simp [f, map_prod, hprod] at hx

/-- Every pseudo-algebraically closed field is infinite. -/
instance IsPACField.infinite (L : Type u) [Field L] [h : IsPACField L] : Infinite L :=
  not_finite_iff_infinite.mp fun _ ↦ not_isPACField_of_finite L h

/-- No strictly linearly ordered field is pseudo-algebraically closed: the affine conic
`X_0^2 + X_1^2 + 1 = 0` is geometrically integral with no rational points. -/
theorem not_isPACField_of_linearOrderedField (L : Type u) [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] : ¬ IsPACField L := by
  intro hPAC
  have hdiag : MvPolynomial.IsAbsolutelyIrreducible
      (MvPolynomial.diagonalForm (fun _ : Fin 3 ↦ (1 : L)) 2) :=
    MvPolynomial.isAbsolutelyIrreducible_diagonalForm (by decide) (by decide) two_ne_zero
      fun _ ↦ one_ne_zero
  have hhom : (MvPolynomial.diagonalForm (fun _ : Fin 3 ↦ (1 : L)) 2).IsHomogeneous 2 :=
    MvPolynomial.isHomogeneous_diagonalForm _ 2
  have hndvd : ¬ MvPolynomial.X 2 ∣ MvPolynomial.diagonalForm (fun _ : Fin 3 ↦ (1 : L)) 2 := by
    rintro ⟨q, hq⟩
    have hval := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → L)) hq
    simp [MvPolynomial.eval_diagonalForm, Fin.sum_univ_three] at hval
  have hf_irr : MvPolynomial.IsAbsolutelyIrreducible
      (TauCeti.dehomogenize 2 (MvPolynomial.diagonalForm (fun _ : Fin 3 ↦ (1 : L)) 2)) :=
    (MvPolynomial.isAbsolutelyIrreducible_dehomogenize_iff hhom hndvd).mpr hdiag
  obtain ⟨x, hx⟩ := IsPACField.exists_eval_eq_zero_of_isAbsolutelyIrreducible hf_irr
  have heval : MvPolynomial.eval x
      (TauCeti.dehomogenize 2 (MvPolynomial.diagonalForm (fun _ : Fin 3 ↦ (1 : L)) 2)) =
      x 0 ^ 2 + x 1 ^ 2 + 1 := by
    simp [MvPolynomial.diagonalForm_def, Fin.sum_univ_three, TauCeti.dehomogenize_X,
      Fin.insertNth_apply_below]
  rw [heval] at hx
  have hpos : (0 : L) < x 0 ^ 2 + x 1 ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_lt_one
  exact hpos.ne' hx

end FiniteAndOrdered

/-- The field `ℝ` of real numbers is not pseudo-algebraically closed. -/
theorem not_isPACField_real : ¬ IsPACField ℝ :=
  not_isPACField_of_linearOrderedField ℝ

/-- The field `ℚ` of rational numbers is not pseudo-algebraically closed. -/
theorem not_isPACField_rat : ¬ IsPACField ℚ :=
  not_isPACField_of_linearOrderedField ℚ

end AlgebraicGeometry

namespace RingEquiv

/-- Invariance of `AlgebraicGeometry.IsPACField` under a ring isomorphism of fields. -/
theorem isPACField_iff {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    AlgebraicGeometry.IsPACField K ↔ AlgebraicGeometry.IsPACField L :=
  AlgebraicGeometry.isPACField_iff_of_ringEquiv e

end RingEquiv

namespace AlgEquiv

/-- Invariance of `AlgebraicGeometry.IsPACField` under an algebra isomorphism of fields. -/
theorem isPACField_iff {R : Type*} {K L : Type u} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] (e : K ≃ₐ[R] L) :
    AlgebraicGeometry.IsPACField K ↔ AlgebraicGeometry.IsPACField L :=
  e.toRingEquiv.isPACField_iff

end AlgEquiv

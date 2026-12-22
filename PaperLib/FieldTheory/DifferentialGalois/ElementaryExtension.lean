module

public import PaperLib.FieldTheory.DifferentialGalois.UniversalCoordinate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Elementary Differential Extensions and Kolchin--Ostrowski Simplicity Criteria

Elementary primitive polynomial and exponential Laurent differential extensions over commutative
differential algebras and differential fields: Kolchin--Ostrowski simplicity and no-new-constants
criteria, additive and multiplicative differential automorphism group isomorphisms, and
fundamental-matrix realizations over `RatFunc F`.

## Main declarations

- `Derivation.polyMapCoeffs`, `Derivation.apply_aeval_eq_polyMapCoeffs`,
  `Derivation.primPolyDerivation`, `Derivation.expPolyDerivation`,
  `Derivation.expLaurentDerivation`, `Derivation.toLaurent_expPolyDerivation`,
  `Derivation.primRatFuncDerivation`, `Derivation.expRatFuncDerivation`.
- `Derivation.primTransAlgEquiv`, `Derivation.commute_primTransAlgEquiv`,
  `Derivation.primPoly_tfae`, `Derivation.primPoly_aut_iff`, `Derivation.primDiffAutAddEquiv`,
  `Derivation.primRatFunc_no_new_constants`, `Derivation.primRatFuncCoeffMat`,
  `Derivation.primRatFuncFundMat`, `Derivation.isFundamentalMatrix_primRatFuncFundMat`:
  primitive simplicity criterion, additive isomorphism onto `diffGal F (primPolyDerivation D_F a)`,
  and `2 × 2` fundamental matrix on `RatFunc F`.
- `Derivation.expScaleAlgEquiv`, `Derivation.commute_expScaleAlgEquiv`,
  `Derivation.expLaurent_tfae`, `Derivation.not_isSimpleDifferentialRing_expLaurent_charP`,
  `Derivation.expLaurent_aut_iff`, `Derivation.expDiffAutMulEquiv`,
  `Derivation.laurentToRatFunc`, `Derivation.expRatFuncDerivation_laurentToRatFunc`,
  `Derivation.expRatFunc_no_new_constants`, `Derivation.expRatFuncCoeffMat`,
  `Derivation.expRatFuncFundMat`, `Derivation.isFundamentalMatrix_expRatFuncFundMat`:
  exponential Laurent simplicity criterion, prime-characteristic failure, multiplicative
  isomorphism onto `diffGal F (expLaurentDerivation D_F a)`, and `1 × 1` fundamental matrix.
- `Derivation.ratFunc_inv_X_not_mem_range_deriv`,
  `Derivation.isSimpleDifferentialRing_log_ratFunc`, `Derivation.ratFunc_exp_one_no_log_deriv`,
  `Derivation.isSimpleDifferentialRing_exp_ratFunc`,
  `Derivation.not_isSimpleDifferentialRing_primPoly_zero`,
  `Derivation.not_isSimpleDifferentialRing_expLaurent_zero`.
-/

@[expose] public section

open scoped Polynomial LaurentPolynomial Matrix IntermediateField
noncomputable section

namespace Derivation

section PolyAndLaurentDerivations
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
/-- Coefficientwise `k`-derivation on `R[X]` induced by `D : Derivation k R R`. -/
def polyMapCoeffs (D : Derivation k R R) : Derivation k R[X] R[X] :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

/-- Definitional formula for `D.polyMapCoeffs`. -/
theorem polyMapCoeffs_def (D : Derivation k R R) :
    D.polyMapCoeffs = PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs := rfl

/-- Coefficient `i` of `D.polyMapCoeffs p` equals `D (p.coeff i)`. -/
@[simp, grind =] theorem coeff_polyMapCoeffs (D : Derivation k R R) (p : R[X]) (i : ℕ) :
    (D.polyMapCoeffs p).coeff i = D (p.coeff i) := rfl

/-- Action of `D.polyMapCoeffs` on a monomial `Polynomial.monomial n r`. -/
@[simp] theorem polyMapCoeffs_monomial (D : Derivation k R R) (n : ℕ) (r : R) :
    D.polyMapCoeffs (Polynomial.monomial n r) = Polynomial.monomial n (D r) := by
  ext i; simp [Finsupp.single_apply, apply_ite D]

/-- Action of `D.polyMapCoeffs` on a constant polynomial `Polynomial.C r`. -/
@[simp] theorem polyMapCoeffs_C (D : Derivation k R R) (r : R) :
    D.polyMapCoeffs (Polynomial.C r) = Polynomial.C (D r) := by
  ext i; simp [Polynomial.coeff_C, apply_ite D]

/-- `D.polyMapCoeffs` annihilates the indeterminate `Polynomial.X`. -/
@[simp] theorem polyMapCoeffs_X (D : Derivation k R R) :
    D.polyMapCoeffs (Polynomial.X : R[X]) = 0 := by ext i; simp [Polynomial.coeff_X, apply_ite D]

/-- Evaluation derivative identity `D_B(p(x)) = (D_R.polyMapCoeffs p)(x) + p'(x) D_B(x)`. -/
theorem apply_aeval_eq_polyMapCoeffs {B : Type*} [CommRing B] [Algebra k B] [Algebra R B]
    (D_R : Derivation k R R) (D_B : Derivation k B B)
    (h : ∀ r : R, D_B (algebraMap R B r) = algebraMap R B (D_R r)) (x : B) (p : R[X]) :
    D_B (Polynomial.aeval x p) = Polynomial.aeval x (D_R.polyMapCoeffs p) +
      Polynomial.aeval x (Polynomial.derivative p) * D_B x := by
  convert Derivation.apply_aeval_eq' D_R D_B (Algebra.linearMap R B) (fun r ↦ (h r).symm) x p
  simp [polyMapCoeffs]

/-- Polynomial primitive derivation on `R[X]` extending `D` on `R` with `X ↦ C a`. -/
def primPolyDerivation (D : Derivation k R R) (a : R) : Derivation k R[X] R[X] :=
  D.polyMapCoeffs + Polynomial.C a •
    (Polynomial.derivative' : Derivation R R[X] R[X]).restrictScalars k

/-- Definitional formula for `primPolyDerivation D a`. -/
theorem primPolyDerivation_def (D : Derivation k R R) (a : R) :
    primPolyDerivation D a = D.polyMapCoeffs + Polynomial.C a •
      (Polynomial.derivative' : Derivation R R[X] R[X]).restrictScalars k := rfl

/-- Action of `primPolyDerivation D a` on a constant polynomial `Polynomial.C r`. -/
@[simp] theorem primPolyDerivation_C (D : Derivation k R R) (a r : R) :
    primPolyDerivation D a (Polynomial.C r) = Polynomial.C (D r) := by simp [primPolyDerivation]

/-- Action of `primPolyDerivation D a` on `Polynomial.X`. -/
@[simp] theorem primPolyDerivation_X (D : Derivation k R R) (a : R) :
    primPolyDerivation D a Polynomial.X = Polynomial.C a := by simp [primPolyDerivation]

/-- Coefficient `m` of `primPolyDerivation D a p`. -/
@[simp, grind =] theorem coeff_primPolyDerivation (D : Derivation k R R) (a : R) (p : R[X])
    (m : ℕ) : (primPolyDerivation D a p).coeff m =
      D (p.coeff m) + a * ((m + 1 : ℕ) : R) * p.coeff (m + 1) := by
  rw [primPolyDerivation]; simp only [add_apply, smul_apply, Derivation.restrictScalars_apply,
    Polynomial.derivative'_apply, smul_eq_mul, Polynomial.coeff_add, coeff_polyMapCoeffs,
    Polynomial.coeff_C_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- Polynomial exponential derivation on `R[X]` extending `D` on `R` with `X ↦ C a * X`. -/
def expPolyDerivation (D : Derivation k R R) (a : R) : Derivation k R[X] R[X] :=
  D.polyMapCoeffs + (Polynomial.C a * Polynomial.X) •
    (Polynomial.derivative' : Derivation R R[X] R[X]).restrictScalars k

/-- Definitional formula for `expPolyDerivation D a`. -/
theorem expPolyDerivation_def (D : Derivation k R R) (a : R) :
    expPolyDerivation D a = D.polyMapCoeffs + (Polynomial.C a * Polynomial.X) •
      (Polynomial.derivative' : Derivation R R[X] R[X]).restrictScalars k := rfl

/-- Action of `expPolyDerivation D a` on a constant polynomial `Polynomial.C r`. -/
@[simp] theorem expPolyDerivation_C (D : Derivation k R R) (a r : R) :
    expPolyDerivation D a (Polynomial.C r) = Polynomial.C (D r) := by simp [expPolyDerivation]

/-- Action of `expPolyDerivation D a` on `Polynomial.X`. -/
@[simp] theorem expPolyDerivation_X (D : Derivation k R R) (a : R) :
    expPolyDerivation D a Polynomial.X = Polynomial.C a * Polynomial.X := by
  simp [expPolyDerivation]

/-- Coefficient `m` of `expPolyDerivation D a p`. -/
@[simp, grind =] theorem coeff_expPolyDerivation (D : Derivation k R R) (a : R) (p : R[X])
    (m : ℕ) : (expPolyDerivation D a p).coeff m = D (p.coeff m) + (m : R) * a * p.coeff m := by
  rw [expPolyDerivation]; simp only [add_apply, smul_apply, Derivation.restrictScalars_apply,
    Polynomial.derivative'_apply, smul_eq_mul, Polynomial.coeff_add, coeff_polyMapCoeffs,
    Polynomial.coeff_C_mul, mul_assoc]
  rcases m with _ | m; · simp
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- Laurent exponential derivation on `R[T;T⁻¹]` extending `D` on `R` with
`T n ↦ C (n * a) * T n`. -/
def expLaurentDerivation (D : Derivation k R R) (a : R) : Derivation k R[T;T⁻¹] R[T;T⁻¹] where
  __ := (Finsupp.lsum k fun m : ℤ ↦
      ((AddMonoidAlgebra.lsingle m : R →ₗ[R] R[T;T⁻¹]).restrictScalars k).comp
        (D.toLinearMap + m • LinearMap.mulLeft k a)).comp
      ((AddMonoidAlgebra.coeffLinearEquiv R).restrictScalars k).toLinearMap
  map_one_eq_zero' := by
    rw [← LaurentPolynomial.single_zero_one_eq_one]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
      LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.restrictScalars_apply,
      AddMonoidAlgebra.lsingle_apply]; simp
  leibniz' p q := by
    have hsingle : ∀ (m : ℤ) (r : R),
        ((Finsupp.lsum k fun m : ℤ ↦
          ((AddMonoidAlgebra.lsingle m : R →ₗ[R] R[T;T⁻¹]).restrictScalars k).comp
            (D.toLinearMap + m • LinearMap.mulLeft k a)).comp
          ((AddMonoidAlgebra.coeffLinearEquiv R).restrictScalars k).toLinearMap) (.single m r) =
          .single m (D r + (m : R) * a * r) := fun m r ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.restrictScalars_apply,
        AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.lsum_single]
      change AddMonoidAlgebra.single m (D r + m • (a * r)) = _; rw [zsmul_eq_mul, mul_assoc]
    induction p using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [add_mul, map_add, hp₁, hp₂, smul_add, add_smul]; abel
    | C_mul_T m r =>
      induction q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => simp only [mul_add, map_add, hq₁, hq₂, smul_add, add_smul]; abel
      | C_mul_T n s =>
        simp only [smul_eq_mul, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.single_mul_single, hsingle]
        rw [add_comm n m, ← AddMonoidAlgebra.single_add]; congr 1
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, Int.cast_add]; ring

/-- Coefficient `m` of `expLaurentDerivation D a p`. -/
@[simp, grind =] theorem coeff_expLaurentDerivation (D : Derivation k R R) (a : R) (p : R[T;T⁻¹])
    (m : ℤ) : (expLaurentDerivation D a p).coeff m = D (p.coeff m) + (m : R) * a * p.coeff m := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]; ring
  | C_mul_T n r =>
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    change (((Finsupp.lsum k fun idx : ℤ ↦
        ((AddMonoidAlgebra.lsingle idx : R →ₗ[R] R[T;T⁻¹]).restrictScalars k).comp
          (D.toLinearMap + idx • LinearMap.mulLeft k a)).comp
        ((AddMonoidAlgebra.coeffLinearEquiv R).restrictScalars k).toLinearMap)
        (.single n r)).coeff m = _
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
      LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.restrictScalars_apply,
      AddMonoidAlgebra.lsingle_apply, Finsupp.single_apply, zsmul_eq_mul, mul_assoc]
    split_ifs with h <;> simp [h]

/-- Action of `expLaurentDerivation D a` on `LaurentPolynomial.C r`. -/
@[simp] theorem expLaurentDerivation_C (D : Derivation k R R) (a r : R) :
    expLaurentDerivation D a (LaurentPolynomial.C r) = LaurentPolynomial.C (D r) := by
  ext m; simp only [coeff_expLaurentDerivation, LaurentPolynomial.C_apply]
  split_ifs with hm <;> simp [hm]

/-- Action of `expLaurentDerivation D a` on `LaurentPolynomial.T n`. -/
@[simp] theorem expLaurentDerivation_T (D : Derivation k R R) (a : R) (n : ℤ) :
    expLaurentDerivation D a (LaurentPolynomial.T n) =
      LaurentPolynomial.C ((n : R) * a) * LaurentPolynomial.T n := by
  ext m; rw [coeff_expLaurentDerivation, ← LaurentPolynomial.single_eq_C_mul_T]
  simp only [LaurentPolynomial.T_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hm <;> simp [hm]

/-- `Polynomial.toLaurent` intertwines `expPolyDerivation D a` with `expLaurentDerivation D a`. -/
@[simp] theorem toLaurent_expPolyDerivation (D : Derivation k R R) (a : R) (p : R[X]) :
    Polynomial.toLaurent (expPolyDerivation D a p) =
      expLaurentDerivation D a (Polynomial.toLaurent p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    have hm : expPolyDerivation D a (Polynomial.monomial n r) =
        Polynomial.monomial n (D r + (n : R) * a * r) := by
      ext i
      rw [coeff_expPolyDerivation, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
      split_ifs with h <;> simp [h]
    rw [hm, Polynomial.toLaurent_C_mul_T, Polynomial.toLaurent_C_mul_T,
      Derivation.leibniz, expLaurentDerivation_C, expLaurentDerivation_T]
    simp only [smul_eq_mul, Int.cast_natCast, map_add, map_mul]; ring
end PolyAndLaurentDerivations

section RatFuncDerivations
variable {k F : Type*} [CommRing k] [Field F] [Algebra k F]
/-- Canonical primitive derivation on `RatFunc F` extending `D_F` with `X ↦ a`, obtained by
localizing `primPolyDerivation D_F a` to `RatFunc F`. -/
def primRatFuncDerivation (D_F : Derivation k F F) (a : F) :
    Derivation k (RatFunc F) (RatFunc F) :=
  (primPolyDerivation D_F a).localization (nonZeroDivisors F[X]) (RatFunc F)

/-- Definitional formula for `primRatFuncDerivation D_F a`. -/
theorem primRatFuncDerivation_def (D_F : Derivation k F F) (a : F) :
    primRatFuncDerivation D_F a =
      (primPolyDerivation D_F a).localization (nonZeroDivisors F[X]) (RatFunc F) := rfl

/-- `primRatFuncDerivation D_F a` extends `primPolyDerivation D_F a` along `F[X] → RatFunc F`. -/
@[simp] theorem primRatFuncDerivation_algebraMap (D_F : Derivation k F F) (a : F) (p : F[X]) :
    primRatFuncDerivation D_F a (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) (primPolyDerivation D_F a p) :=
  (primPolyDerivation D_F a).localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F) p

/-- Action of `primRatFuncDerivation D_F a` on `RatFunc.C f`. -/
@[simp] theorem primRatFuncDerivation_C (D_F : Derivation k F F) (a f : F) :
    primRatFuncDerivation D_F a (RatFunc.C f) = RatFunc.C (D_F f) := by
  rw [← RatFunc.algebraMap_eq_C, IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    primRatFuncDerivation_algebraMap, Polynomial.algebraMap_eq, primPolyDerivation_C,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    RatFunc.algebraMap_eq_C]

/-- `primRatFuncDerivation D_F a` extends `D_F` along `algebraMap F (RatFunc F)`. -/
theorem primRatFuncDerivation_extends (D_F : Derivation k F F) (a f : F) :
    primRatFuncDerivation D_F a (algebraMap F (RatFunc F) f) =
      algebraMap F (RatFunc F) (D_F f) := by
  simp

/-- Action of `primRatFuncDerivation D_F a` on `RatFunc.X`. -/
@[simp] theorem primRatFuncDerivation_X (D_F : Derivation k F F) (a : F) :
    primRatFuncDerivation D_F a RatFunc.X = algebraMap F (RatFunc F) a := by
  rw [← RatFunc.algebraMap_X, primRatFuncDerivation_algebraMap, primPolyDerivation_X,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]

/-- Canonical exponential derivation on `RatFunc F` extending `D_F` with `X ↦ a * X`, obtained by
localizing `expPolyDerivation D_F a` to `RatFunc F`. -/
def expRatFuncDerivation (D_F : Derivation k F F) (a : F) :
    Derivation k (RatFunc F) (RatFunc F) :=
  (expPolyDerivation D_F a).localization (nonZeroDivisors F[X]) (RatFunc F)

/-- Definitional formula for `expRatFuncDerivation D_F a`. -/
theorem expRatFuncDerivation_def (D_F : Derivation k F F) (a : F) :
    expRatFuncDerivation D_F a =
      (expPolyDerivation D_F a).localization (nonZeroDivisors F[X]) (RatFunc F) := rfl

/-- `expRatFuncDerivation D_F a` extends `expPolyDerivation D_F a` along `F[X] → RatFunc F`. -/
@[simp] theorem expRatFuncDerivation_algebraMap (D_F : Derivation k F F) (a : F) (p : F[X]) :
    expRatFuncDerivation D_F a (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) (expPolyDerivation D_F a p) :=
  (expPolyDerivation D_F a).localization_algebraMap (nonZeroDivisors F[X]) (RatFunc F) p

/-- Action of `expRatFuncDerivation D_F a` on `RatFunc.C f`. -/
@[simp] theorem expRatFuncDerivation_C (D_F : Derivation k F F) (a f : F) :
    expRatFuncDerivation D_F a (RatFunc.C f) = RatFunc.C (D_F f) := by
  rw [← RatFunc.algebraMap_eq_C, IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    expRatFuncDerivation_algebraMap, Polynomial.algebraMap_eq, expPolyDerivation_C,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
    RatFunc.algebraMap_eq_C]

/-- `expRatFuncDerivation D_F a` extends `D_F` along `algebraMap F (RatFunc F)`. -/
theorem expRatFuncDerivation_extends (D_F : Derivation k F F) (a f : F) :
    expRatFuncDerivation D_F a (algebraMap F (RatFunc F) f) =
      algebraMap F (RatFunc F) (D_F f) := by
  simp

/-- Action of `expRatFuncDerivation D_F a` on `RatFunc.X`. -/
@[simp] theorem expRatFuncDerivation_X (D_F : Derivation k F F) (a : F) :
    expRatFuncDerivation D_F a RatFunc.X = algebraMap F (RatFunc F) a * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, expRatFuncDerivation_algebraMap, expPolyDerivation_X, map_mul,
    RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
end RatFuncDerivations

section CoeffMatsAndRatFuncMaps
/-- Coefficient matrix `![![0, a], ![0, 0]]` for the primitive equation `D(y) = a`. -/
def primRatFuncCoeffMat {R : Type*} [Zero R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.single (0 : Fin 2) 1 a

/-- Entry `(i, j)` of `primRatFuncCoeffMat a`. -/
@[simp, grind =] theorem primRatFuncCoeffMat_apply {R : Type*} [Zero R] (a : R) (i j : Fin 2) :
    primRatFuncCoeffMat a i j = if i = 0 ∧ j = 1 then a else 0 := by
  simp [primRatFuncCoeffMat, Matrix.single_apply, eq_comm]

/-- `1 × 1` coefficient matrix `(a) ∈ M₁(R)` for the exponential equation `D(y) = a y`. -/
def expRatFuncCoeffMat {R : Type*} (a : R) : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ a

/-- Entry `(i, j)` of `expRatFuncCoeffMat a`. -/
@[simp, grind =] theorem expRatFuncCoeffMat_apply {R : Type*} (a : R) (i j : Fin 1) :
    expRatFuncCoeffMat a i j = a := rfl

section FieldRatFunc
variable (F : Type*) [Field F]
/-- Fundamental matrix `![![1, X], ![0, 1]] ∈ GL₂(F(X))` for `primRatFuncCoeffMat a`. -/
def primRatFuncFundMat : Matrix.GeneralLinearGroup (Fin 2) (RatFunc F) :=
  TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) RatFunc.X

/-- Canonical `F`-algebra embedding `F[T;T⁻¹] →ₐ[F] RatFunc F` sending `T 1 ↦ RatFunc.X`. -/
def laurentToRatFunc : F[T;T⁻¹] →ₐ[F] RatFunc F :=
  TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero)

/-- Definitional formula for `laurentToRatFunc F`. -/
theorem laurentToRatFunc_def : laurentToRatFunc F =
    TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) := rfl

/-- `1 × 1` fundamental matrix `(X) ∈ GL₁(F(X))` for `expRatFuncCoeffMat a`. -/
def expRatFuncFundMat : Matrix.GeneralLinearGroup (Fin 1) (RatFunc F) :=
  Matrix.GeneralLinearGroup.diagonal fun _ : Fin 1 ↦
    Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero
end FieldRatFunc

section FieldRatFuncSimp
variable {F : Type*} [Field F]
/-- Entry `(i, j)` of `primRatFuncFundMat F`. -/
@[simp, grind =] theorem primRatFuncFundMat_apply (i j : Fin 2) :
    (primRatFuncFundMat F : Matrix (Fin 2) (Fin 2) (RatFunc F)) i j =
      if i = j then 1 else if i = 0 ∧ j = 1 then RatFunc.X else 0 := by
  rw [primRatFuncFundMat, TauCeti.coe_transvectionUnit_eq_one_add_single]
  fin_cases i <;> fin_cases j <;> simp

/-- `laurentToRatFunc F` maps `LaurentPolynomial.C r` to `algebraMap F (RatFunc F) r`. -/
@[simp] theorem laurentToRatFunc_C (r : F) :
    laurentToRatFunc F (LaurentPolynomial.C r) = algebraMap F (RatFunc F) r := by
  simp [laurentToRatFunc]

/-- `laurentToRatFunc F` maps `LaurentPolynomial.T n` to `RatFunc.X ^ n`. -/
@[simp] theorem laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc F (LaurentPolynomial.T n) = (RatFunc.X : RatFunc F) ^ n := by
  simp [laurentToRatFunc]

/-- `laurentToRatFunc F` agrees with `algebraMap F[X] (RatFunc F)` on `Polynomial.toLaurent p`. -/
@[simp] theorem laurentToRatFunc_toLaurent (p : F[X]) :
    laurentToRatFunc F (Polynomial.toLaurent p) = algebraMap F[X] (RatFunc F) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, laurentToRatFunc_C, laurentToRatFunc_T,
      zpow_natCast, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]

/-- Entry `(i, j)` of `expRatFuncFundMat F`. -/
@[simp, grind =] theorem expRatFuncFundMat_apply (i j : Fin 1) :
    (expRatFuncFundMat F : Matrix (Fin 1) (Fin 1) (RatFunc F)) i j = RatFunc.X := by
  fin_cases i; fin_cases j; simp [expRatFuncFundMat]
end FieldRatFuncSimp
end CoeffMatsAndRatFuncMaps

section PrimitiveAndExponential
variable {k F : Type*} [CommRing k] [Field F] [Algebra k F]
private lemma exists_monic_generator_of_ne_bot {I : Ideal F[X]} (hbot : I ≠ ⊥) :
    ∃ P : F[X], P.Monic ∧ I = Ideal.span {P} := by
  classical
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg0 : g ≠ 0 := fun h0 ↦ hbot (by rw [hg, Submodule.span_singleton_eq_bot.mpr h0])
  exact ⟨normalize g, Polynomial.monic_normalize hg0,
    hg ▸ Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize g)⟩

/-- Translation `F`-algebra automorphism `X ↦ X + C c` of `F[X]` for `c : D_F.constantSubfield`. -/
def primTransAlgEquiv (D_F : Derivation k F F) (c : D_F.constantSubfield) : F[X] ≃ₐ[F] F[X] :=
  Polynomial.algEquivAevalXAddC (c : F)

/-- Definitional formula for `primTransAlgEquiv D_F c`. -/
theorem primTransAlgEquiv_def (D_F : Derivation k F F) (c : D_F.constantSubfield) :
    primTransAlgEquiv D_F c = Polynomial.algEquivAevalXAddC (c : F) := rfl

/-- Action of `primTransAlgEquiv D_F c` on `Polynomial.X`. -/
@[simp] theorem primTransAlgEquiv_X (D_F : Derivation k F F) (c : D_F.constantSubfield) :
    primTransAlgEquiv D_F c Polynomial.X = Polynomial.X + Polynomial.C (c : F) := by
  simp [primTransAlgEquiv]

/-- `primTransAlgEquiv D_F c` fixes constant polynomials `Polynomial.C r`. -/
@[simp] theorem primTransAlgEquiv_C (D_F : Derivation k F F) (c : D_F.constantSubfield) (r : F) :
    primTransAlgEquiv D_F c (Polynomial.C r) = Polynomial.C r := by simp [primTransAlgEquiv]

/-- Translation by `0` is the identity equivalence `AlgEquiv.refl`. -/
@[simp] theorem primTransAlgEquiv_zero (D_F : Derivation k F F) :
    primTransAlgEquiv D_F 0 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext; simp

/-- Additivity of `primTransAlgEquiv D_F` with respect to composition. -/
@[simp] theorem primTransAlgEquiv_add (D_F : Derivation k F F) (c₁ c₂ : D_F.constantSubfield) :
    primTransAlgEquiv D_F (c₁ + c₂) = primTransAlgEquiv D_F c₁ * primTransAlgEquiv D_F c₂ := by
  apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext
  simp [primTransAlgEquiv, AlgEquiv.mul_apply, add_assoc]

/-- Every `primTransAlgEquiv D_F c` commutes with `primPolyDerivation D_F a`. -/
theorem commute_primTransAlgEquiv (D_F : Derivation k F F) (a : F) (c : D_F.constantSubfield)
    (p : F[X]) : primTransAlgEquiv D_F c (primPolyDerivation D_F a p) =
      primPolyDerivation D_F a (primTransAlgEquiv D_F c p) := by
  have hc0 : D_F (c : F) = 0 := mem_constantSubfield_iff.mp c.property
  have h_ext : ∀ r : F, primPolyDerivation D_F a (algebraMap F F[X] r) =
      algebraMap F F[X] (D_F r) := fun r ↦ by simp [Polynomial.algebraMap_eq]
  change Polynomial.aeval (Polynomial.X + Polynomial.C (c : F)) (primPolyDerivation D_F a p) =
    primPolyDerivation D_F a (Polynomial.aeval (Polynomial.X + Polynomial.C (c : F)) p)
  rw [apply_aeval_eq_polyMapCoeffs D_F (primPolyDerivation D_F a) h_ext, primPolyDerivation_def]
  simp [hc0, smul_eq_mul, mul_comm]

/-- **Kolchin--Ostrowski primitive simplicity criterion**: over a characteristic-zero differential
field `(F, D_F)`, `(F[X], primPolyDerivation D_F a)` is simple differential iff `∀ f : F, D_F f ≠ a`
iff `(F[X], primPolyDerivation D_F a)` has no new constants. -/
theorem primPoly_tfae [CharZero F] (D_F : Derivation k F F) (a : F) :
    List.TFAE [ (primPolyDerivation D_F a).IsSimpleDifferentialRing, ∀ f : F, D_F f ≠ a,
      ∀ p ∈ (primPolyDerivation D_F a).constantSubring,
        ∃ c₀ ∈ D_F.constantSubfield, Polynomial.C c₀ = p ] := by
  tfae_have 1 → 2 := by
    intro hsimp f hf; let u : F[X] := Polynomial.X - Polynomial.C f
    have hu_const : primPolyDerivation D_F a u = 0 := by simp [u, hf]
    have hunit : IsUnit u :=
      hsimp.isUnit_of_apply_eq_zero hu_const (Polynomial.X_sub_C_ne_zero f)
    exact Polynomial.not_isUnit_X_add_C (-f) (by simpa [u, sub_eq_add_neg] using hunit)
  tfae_have 2 → 3 := by
    intro ha p hp; rw [mem_constantSubring_iff] at hp
    by_cases hd0 : p.natDegree = 0
    · refine ⟨p.coeff 0, mem_constantSubfield_iff.mpr ?_,
        (Polynomial.eq_C_of_natDegree_eq_zero hd0).symm⟩
      simpa [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < 1 by omega)] using
        congrArg (fun q : F[X] ↦ q.coeff 0) hp
    · exfalso; let d := p.natDegree
      have hlead_ne : p.coeff d ≠ 0 := Polynomial.coeff_natDegree (p := p) ▸
        Polynomial.leadingCoeff_ne_zero.mpr
          (Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd0))
      have hcd := congrArg (fun q : F[X] ↦ q.coeff d) hp
      simp only [coeff_primPolyDerivation,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), mul_zero, add_zero,
        Polynomial.coeff_zero] at hcd
      have hcd1 := congrArg (fun q : F[X] ↦ q.coeff (d - 1)) hp
      simp only [coeff_primPolyDerivation, show d - 1 + 1 = d by omega,
        Polynomial.coeff_zero] at hcd1
      have h1 : D_F ((d : F) * p.coeff d) = 0 := by rw [D_F.leibniz, D_F.map_natCast, hcd]; simp
      refine ha (-p.coeff (d - 1) / ((d : F) * p.coeff d)) ?_
      rw [D_F.leibniz_div_const _ _ h1, map_neg, smul_eq_mul,
        show D_F (p.coeff (d - 1)) = -a * (d : F) * p.coeff d by linear_combination hcd1]
      have hd_ne0 : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      field_simp [hd_ne0, hlead_ne]
  tfae_have 3 → 2 := by
    intro hconst f hf
    obtain ⟨c₀, _, hc₀⟩ := hconst (Polynomial.X - Polynomial.C f)
      (by rw [mem_constantSubring_iff]; simp [hf])
    have hc1 := congrArg (fun q : F[X] ↦ q.coeff 1) hc₀; simp at hc1
  tfae_have 2 → 1 := by
    intro ha; refine isSimpleDifferentialRing_iff.mpr ⟨inferInstance, fun ⦃I⦄ hI ↦ ?_⟩
    by_cases hbot : I = ⊥; · exact Or.inl hbot
    right; by_contra htop
    obtain ⟨P, hP_monic, hPI⟩ := exists_monic_generator_of_ne_bot hbot
    have hP_mem : P ∈ I := hPI ▸ Ideal.subset_span (Set.mem_singleton P)
    have hP_deg : 1 ≤ P.natDegree := by
      by_contra hlt
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic (by omega)
      exact htop ((Ideal.eq_top_iff_one I).mpr (hP1 ▸ hP_mem))
    let Q : F[X] := primPolyDerivation D_F a P
    have hQdvd : P ∣ Q := Ideal.mem_span_singleton.mp (hPI ▸ hI.apply_mem hP_mem)
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hlt : Q.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm; dsimp only [Q]; rw [coeff_primPolyDerivation]
        rcases lt_or_eq_of_le hm with hgt | rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        · rw [show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree),
            D_F.map_one_eq_zero]; simp
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hQdvd hQne)
        (Polynomial.natDegree_lt_natDegree hQne hlt)
    have hcd1 := congrArg (fun q : F[X] ↦ q.coeff (P.natDegree - 1)) hQ0
    simp only [Q, coeff_primPolyDerivation, show P.natDegree - 1 + 1 = P.natDegree by omega,
      show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, mul_one,
      Polynomial.coeff_zero] at hcd1
    refine ha (-P.coeff (P.natDegree - 1) / (P.natDegree : F)) ?_
    rw [D_F.leibniz_div_const _ _ (D_F.map_natCast P.natDegree), map_neg, smul_eq_mul,
      show D_F (P.coeff (P.natDegree - 1)) = -a * (P.natDegree : F) by linear_combination hcd1]
    field_simp [Nat.cast_ne_zero.mpr (show P.natDegree ≠ 0 by omega)]
  tfae_finish

/-- When `∀ f : F, D_F f ≠ a` in characteristic zero, `σ ∈ diffGal F (primPolyDerivation D_F a)`
iff `σ = primTransAlgEquiv D_F c` for a unique constant `c : D_F.constantSubfield`. -/
theorem primPoly_aut_iff [CharZero F] (D_F : Derivation k F F) (a : F) (ha : ∀ f : F, D_F f ≠ a)
    (σ : F[X] ≃ₐ[F] F[X]) :
    σ ∈ diffGal F (primPolyDerivation D_F a) ↔
      ∃! c : D_F.constantSubfield, σ = primTransAlgEquiv D_F c := by
  rw [mem_diffGal_iff]
  constructor
  · intro hσ
    have hdiff_const : σ Polynomial.X - Polynomial.X ∈
        (primPolyDerivation D_F a).constantSubring := by
      rw [mem_constantSubring_iff, map_sub, ← hσ Polynomial.X, primPolyDerivation_X,
        ← Polynomial.algebraMap_eq, σ.commutes, sub_self]
    have hno_new := ((primPoly_tfae D_F a).out 2 3).mp ha
    obtain ⟨c₀, hc₀, hc_eq⟩ := hno_new _ hdiff_const
    have hσX : σ Polynomial.X = Polynomial.X + Polynomial.C c₀ := by linear_combination -hc_eq
    refine ⟨⟨c₀, hc₀⟩, ?_, fun c' hc' ↦ ?_⟩
    · apply AlgEquiv.coe_toAlgHom_injective; apply Polynomial.algHom_ext; simpa using hσX
    · have hX := congrArg (fun e : F[X] ≃ₐ[F] F[X] ↦ (e Polynomial.X).coeff 0) hc'
      simp [hσX] at hX; exact Subtype.ext hX.symm
  · rintro ⟨c, rfl, _⟩; exact commute_primTransAlgEquiv D_F a c

/-- Canonical group isomorphism
`Multiplicative D_F.constantSubfield ≃* diffGal F (primPolyDerivation D_F a)` sending `c` to
`X ↦ X + C c` when `∀ f : F, D_F f ≠ a` in characteristic zero. -/
def primDiffAutAddEquiv [CharZero F] (D_F : Derivation k F F) (a : F) (ha : ∀ f : F, D_F f ≠ a) :
    Multiplicative D_F.constantSubfield ≃* diffGal F (primPolyDerivation D_F a) where
  toFun c := ⟨primTransAlgEquiv D_F (Multiplicative.toAdd c),
    mem_diffGal_iff.mpr (commute_primTransAlgEquiv D_F a (Multiplicative.toAdd c))⟩
  invFun σ := Multiplicative.ofAdd ⟨(σ.val Polynomial.X).coeff 0, by
    obtain ⟨c, hc, -⟩ := (primPoly_aut_iff D_F a ha σ.val).mp σ.property
    simp [hc]⟩
  left_inv c := Multiplicative.toAdd.injective <| Subtype.ext <| by simp
  right_inv σ := Subtype.ext <| by
    obtain ⟨c, hc, -⟩ := (primPoly_aut_iff D_F a ha σ.val).mp σ.property
    have hce : (⟨(σ.val Polynomial.X).coeff 0, by simp [hc]⟩ :
        D_F.constantSubfield) = c := Subtype.ext (by simp [hc])
    simpa [hce] using hc.symm
  map_mul' c₁ c₂ := Subtype.ext (primTransAlgEquiv_add D_F c₁.toAdd c₂.toAdd)

/-- Underlying algebra equivalence of `primDiffAutAddEquiv D_F a ha c`. -/
@[simp] theorem coe_primDiffAutAddEquiv_apply [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) (c : Multiplicative D_F.constantSubfield) :
    (primDiffAutAddEquiv D_F a ha c : F[X] ≃ₐ[F] F[X]) =
      primTransAlgEquiv D_F (Multiplicative.toAdd c) := rfl

/-- Inverse of `primDiffAutAddEquiv D_F a ha` extracts `(σ X).coeff 0`. -/
@[simp] theorem primDiffAutAddEquiv_symm_apply [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) (σ : diffGal F (primPolyDerivation D_F a)) :
    ((Multiplicative.toAdd ((primDiffAutAddEquiv D_F a ha).symm σ) : D_F.constantSubfield) : F) =
      (σ.val Polynomial.X).coeff 0 := rfl

/-- When `∀ f : F, D_F f ≠ a` in characteristic zero, `(RatFunc F, primRatFuncDerivation D_F a)`
has no new constants over `(F, D_F)`. -/
theorem primRatFunc_no_new_constants [CharZero F] (D_F : Derivation k F F) (a : F)
    (ha : ∀ f : F, D_F f ≠ a) {z : RatFunc F}
    (hz : z ∈ (primRatFuncDerivation D_F a).constantSubfield) :
    ∃ c₀ ∈ D_F.constantSubfield, algebraMap F (RatFunc F) c₀ = z := by
  have hsimp := ((primPoly_tfae D_F a).out 2 1).mp ha
  have hconst := ((primPoly_tfae D_F a).out 2 3).mp ha
  obtain ⟨p, hp, rfl⟩ :=
    hsimp.exists_mem_constantSubring_of_mem_constantSubfield (K := RatFunc F) hz
  obtain ⟨c₀, hc₀, rfl⟩ := hconst p hp
  exact ⟨c₀, hc₀, (IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c₀).symm⟩

/-- `primRatFuncFundMat F` is a fundamental solution matrix for `primRatFuncCoeffMat a` over
`(RatFunc F, primRatFuncDerivation D_F a)` generating `RatFunc F` over `F`. -/
theorem isFundamentalMatrix_primRatFuncFundMat (D_F : Derivation k F F) (a : F) :
    (primRatFuncDerivation D_F a).IsFundamentalMatrix
      ((primRatFuncCoeffMat a).map (algebraMap F (RatFunc F))) (primRatFuncFundMat F) ∧
      IntermediateField.adjoin F
        {x : RatFunc F | ∃ i j : Fin 2, (primRatFuncFundMat F) i j = x} = ⊤ := by
  refine ⟨isFundamentalMatrix_iff.mpr (isMatrixSolution_iff.mpr (Matrix.ext fun i j ↦ ?_)), ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F _ ⟨0, 1, by simp⟩

/-- Rescaling `F`-algebra automorphism `T n ↦ C (u ^ n) * T n` of `F[T;T⁻¹]` for
`u : D_F.constantSubfieldˣ`. -/
def expScaleAlgEquiv (D_F : Derivation k F F) (u : D_F.constantSubfieldˣ) :
    F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹] :=
  AlgEquiv.ofAlgHom
    (LaurentPolynomial.rescale F (Units.map D_F.constantSubfield.subtype.toMonoidHom u))
    (LaurentPolynomial.rescale F (Units.map D_F.constantSubfield.subtype.toMonoidHom u⁻¹))
    (AlgHom.ext fun p ↦ by simp) (AlgHom.ext fun p ↦ by simp)

/-- Underlying algebra homomorphism of `expScaleAlgEquiv D_F u`. -/
theorem expScaleAlgEquiv_def (D_F : Derivation k F F) (u : D_F.constantSubfieldˣ) :
    (expScaleAlgEquiv D_F u).toAlgHom =
      LaurentPolynomial.rescale F (Units.map D_F.constantSubfield.subtype.toMonoidHom u) := rfl

/-- Action of `expScaleAlgEquiv D_F u` on `LaurentPolynomial.T n`. -/
@[simp] theorem expScaleAlgEquiv_T (D_F : Derivation k F F) (u : D_F.constantSubfieldˣ) (n : ℤ) :
    expScaleAlgEquiv D_F u (LaurentPolynomial.T n) =
      LaurentPolynomial.C (((u ^ n : D_F.constantSubfieldˣ) : D_F.constantSubfield) : F) *
        LaurentPolynomial.T n := by
  rw [expScaleAlgEquiv, AlgEquiv.ofAlgHom_apply, LaurentPolynomial.rescale_T]
  congr 2; rw [← map_zpow]; rfl

/-- `expScaleAlgEquiv D_F u` fixes constant Laurent polynomials `LaurentPolynomial.C r`. -/
@[simp] theorem expScaleAlgEquiv_C (D_F : Derivation k F F) (u : D_F.constantSubfieldˣ) (r : F) :
    expScaleAlgEquiv D_F u (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  simp [expScaleAlgEquiv]

/-- Rescaling by `1` is the identity equivalence `AlgEquiv.refl`. -/
@[simp] theorem expScaleAlgEquiv_one (D_F : Derivation k F F) :
    expScaleAlgEquiv D_F 1 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [expScaleAlgEquiv_def, map_one, LaurentPolynomial.rescale_one]; rfl

/-- Multiplicativity of `expScaleAlgEquiv D_F` with respect to composition. -/
@[simp] theorem expScaleAlgEquiv_mul (D_F : Derivation k F F) (u v : D_F.constantSubfieldˣ) :
    expScaleAlgEquiv D_F (u * v) = expScaleAlgEquiv D_F u * expScaleAlgEquiv D_F v := by
  apply AlgEquiv.ext; intro p
  change (expScaleAlgEquiv D_F (u * v)).toAlgHom p =
    (expScaleAlgEquiv D_F u).toAlgHom ((expScaleAlgEquiv D_F v).toAlgHom p)
  rw [expScaleAlgEquiv_def, expScaleAlgEquiv_def, expScaleAlgEquiv_def,
    map_mul, LaurentPolynomial.rescale_rescale]

/-- Every `expScaleAlgEquiv D_F u` commutes with `expLaurentDerivation D_F a`. -/
theorem commute_expScaleAlgEquiv (D_F : Derivation k F F) (a : F) (u : D_F.constantSubfieldˣ)
    (p : F[T;T⁻¹]) : expScaleAlgEquiv D_F u (expLaurentDerivation D_F a p) =
      expLaurentDerivation D_F a (expScaleAlgEquiv D_F u p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r =>
    have hc : D_F (((u ^ n : D_F.constantSubfieldˣ) : D_F.constantSubfield) : F) = 0 :=
      mem_constantSubfield_iff.mp ((u ^ n : D_F.constantSubfieldˣ) : D_F.constantSubfield).property
    simp only [Derivation.leibniz, expLaurentDerivation_C, expLaurentDerivation_T,
      smul_eq_mul, map_add, map_mul, expScaleAlgEquiv_C, expScaleAlgEquiv_T, hc, map_zero]; ring

private lemma mem_constantSubring_expLaurent_monomial {D_F : Derivation k F F} {a f : F} {m : ℕ}
    (hzero : D_F f + (m : F) * a * f = 0) :
    LaurentPolynomial.C f * LaurentPolynomial.T m ∈
      (expLaurentDerivation D_F a).constantSubring := by
  rw [mem_constantSubring_iff]; ext idx
  rw [coeff_expLaurentDerivation, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply,
    AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hk; · subst hk; simpa [Int.cast_natCast] using hzero
  · simp

/-- **Kolchin--Ostrowski exponential Laurent simplicity criterion**: over a differential field
`(F, D_F)` of arbitrary characteristic, `(F[T;T⁻¹], expLaurentDerivation D_F a)` is simple
differential iff `∀ m ≥ 1, ∀ f ≠ 0, D_F f + m * a * f ≠ 0` iff it has no new constants. -/
theorem expLaurent_tfae (D_F : Derivation k F F) (a : F) :
    List.TFAE [ (expLaurentDerivation D_F a).IsSimpleDifferentialRing,
      ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0,
      ∀ p ∈ (expLaurentDerivation D_F a).constantSubring,
        ∃ c₀ ∈ D_F.constantSubfield, LaurentPolynomial.C c₀ = p ] := by
  tfae_have 1 → 2 := by
    intro hsimp m hm f hf hzero; have hm0 : m ≠ 0 := by omega
    let u : F[T;T⁻¹] := LaurentPolynomial.C f * LaurentPolynomial.T m
    have hu_const : expLaurentDerivation D_F a (u - 1) = 0 :=
      mem_constantSubring_iff.mp <|
        Subring.sub_mem _ (mem_constantSubring_expLaurent_monomial hzero) (Subring.one_mem _)
    have hne0 : u - 1 ≠ 0 := fun h0 ↦ hf <| by
      simpa [u, AddMonoidAlgebra.coeff_sub, hm0] using congrArg (fun q : F[T;T⁻¹] ↦ q.coeff m) h0
    obtain ⟨r, _, n, hrn⟩ := LaurentPolynomial.isUnit_iff.mp
      (hsimp.isUnit_of_apply_eq_zero hu_const hne0)
    by_cases hn0 : n = 0
    · subst hn0; have hc := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff m) hrn
      simp [u, AddMonoidAlgebra.coeff_sub, hm0] at hc; exact hf hc.symm
    · have hc := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff 0) hrn
      simp [u, AddMonoidAlgebra.coeff_sub, Ne.symm hn0, Ne.symm (Int.natCast_ne_zero.mpr hm0)] at hc
  tfae_have 2 → 3 := by
    intro ha p hp; rw [mem_constantSubring_iff] at hp
    have hc0 : D_F (p.coeff 0) = 0 := by simpa using congrArg (fun q : F[T;T⁻¹] ↦ q.coeff 0) hp
    refine ⟨p.coeff 0, mem_constantSubfield_iff.mpr hc0, LaurentPolynomial.ext fun m ↦ ?_⟩
    rw [LaurentPolynomial.C_apply]; split_ifs with hm; · rw [hm]
    symm; by_contra hpm
    have hm_eq := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff m) hp
    simp only [coeff_expLaurentDerivation, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hm_eq
    by_cases hpos : 0 < m
    · lift m to ℕ using hpos.le
      exact ha m (by omega) (p.coeff m) hpm (by simpa [Int.cast_natCast] using hm_eq)
    · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      refine ha n (by omega) (p.coeff (-↑n))⁻¹ (inv_ne_zero hpm) ?_
      rw [D_F.leibniz_inv, smul_eq_mul, show D_F (p.coeff (-↑n)) = (n : F) * a * p.coeff (-↑n) by
        push_cast at hm_eq; linear_combination hm_eq]
      field_simp [hpm]; ring
  tfae_have 3 → 2 := by
    intro hconst m hm f hf hzero
    obtain ⟨c₀, _, hc₀⟩ := hconst _ (mem_constantSubring_expLaurent_monomial hzero)
    have hc := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff m) hc₀
    simp [show m ≠ 0 by omega] at hc; exact hf hc.symm
  tfae_have 2 → 1 := by
    intro ha; refine isSimpleDifferentialRing_iff.mpr ⟨inferInstance, fun ⦃I⦄ hI ↦ ?_⟩
    by_cases hbot : I = ⊥; · exact Or.inl hbot
    right; by_contra htop
    let J : Ideal F[X] := I.comap Polynomial.toLaurent
    have hJ_diff : J.IsDifferential (expPolyDerivation D_F a) :=
      hI.comap (toLaurent_expPolyDerivation D_F a)
    have hJ_ne_bot : J ≠ ⊥ := by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨n, p, hp⟩ := x.exists_T_pow
      have hpI : Polynomial.toLaurent p ∈ I := hp ▸ I.mul_mem_right (LaurentPolynomial.T n) hxI
      have hp0 : p ≠ 0 := fun h0 ↦ hx0 <| by
        have hmul : x * LaurentPolynomial.T n * LaurentPolynomial.T (-n) = 0 := by
          rw [← hp, h0, map_zero, zero_mul]
        simpa [LaurentPolynomial.mul_T_assoc] using hmul
      exact fun hJb ↦ hp0 (Ideal.mem_bot.mp (hJb ▸ hpI))
    obtain ⟨P, hP_monic, hPJ⟩ := exists_monic_generator_of_ne_bot hJ_ne_bot
    have hP_mem : P ∈ J := hPJ ▸ Ideal.subset_span (Set.mem_singleton P)
    have hP0_ne : P.coeff 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
      have hQ0 : Q ≠ 0 := fun hQ0 ↦ hP_monic.ne_zero (by rw [hQ, hQ0, mul_zero])
      have hQJ : Q ∈ J := by
        change Polynomial.toLaurent Q ∈ I
        have h1 : LaurentPolynomial.T (-1) * Polynomial.toLaurent P = Polynomial.toLaurent Q := by
          rw [hQ, map_mul, Polynomial.toLaurent_X, ← mul_assoc, ← LaurentPolynomial.T_add,
            neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
        exact h1 ▸ I.mul_mem_left (LaurentPolynomial.T (-1)) hP_mem
      have hdeg := Polynomial.natDegree_le_of_dvd (Ideal.mem_span_singleton.mp (hPJ ▸ hQJ)) hQ0
      have hPdeg : P.natDegree = Q.natDegree + 1 := by
        rw [hQ, mul_comm, Polynomial.natDegree_mul_X hQ0]
      omega
    have hP_deg : 1 ≤ P.natDegree := by
      by_contra hlt
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic (by omega)
      have hmemI : Polynomial.toLaurent P ∈ I := hP_mem
      exact htop ((Ideal.eq_top_iff_one I).mpr (by rwa [hP1, map_one] at hmemI))
    let R : F[X] := expPolyDerivation D_F a P - Polynomial.C ((P.natDegree : F) * a) * P
    have hRdvd : P ∣ R := Ideal.mem_span_singleton.mp
      (hPJ ▸ J.sub_mem (hJ_diff.apply_mem hP_mem) (J.mul_mem_left _ hP_mem))
    have hR0 : R = 0 := by
      by_contra hRne
      have hlt : R.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm; dsimp only [R]
        rw [Polynomial.coeff_sub, coeff_expPolyDerivation, Polynomial.coeff_C_mul]
        rcases lt_or_eq_of_le hm with hgt | rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]; simp
        · rw [show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, D_F.map_one_eq_zero]; ring
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hRdvd hRne)
        (Polynomial.natDegree_lt_natDegree hRne hlt)
    have hc0 : D_F (P.coeff 0) = (P.natDegree : F) * a * P.coeff 0 := by
      simpa using congrArg (fun q : F[X] ↦ q.coeff 0) (sub_eq_zero.mp hR0)
    refine ha P.natDegree hP_deg (P.coeff 0)⁻¹ (inv_ne_zero hP0_ne) ?_
    rw [D_F.leibniz_inv, smul_eq_mul, hc0]; field_simp [hP0_ne]; ring
  tfae_finish

/-- In prime characteristic `p > 0`, `T p` is a non-scalar constant of `expLaurentDerivation D_F a`
and `(F[T;T⁻¹], expLaurentDerivation D_F a)` is never a simple differential ring. -/
theorem not_isSimpleDifferentialRing_expLaurent_charP (p : ℕ) [Fact p.Prime] [CharP F p]
    (D_F : Derivation k F F) (a : F) :
    LaurentPolynomial.T (p : ℤ) ∈ (expLaurentDerivation D_F a).constantSubring ∧
      (∀ c₀ : F, LaurentPolynomial.C c₀ ≠ LaurentPolynomial.T (p : ℤ)) ∧
      ¬ (expLaurentDerivation D_F a).IsSimpleDifferentialRing := by
  refine ⟨?_, fun c₀ hc ↦ ?_, fun hsimp ↦ ?_⟩
  · rw [mem_constantSubring_iff, expLaurentDerivation_T, Int.cast_natCast, CharP.cast_eq_zero,
      zero_mul, map_zero, zero_mul]
  · have hcoeff := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff p) hc
    simp [(Fact.out : p.Prime).ne_zero] at hcoeff
  · have hcond := ((expLaurent_tfae D_F a).out 1 2).mp hsimp
    refine hcond p (Fact.out : p.Prime).one_lt.le 1 one_ne_zero ?_
    rw [D_F.map_one_eq_zero, CharP.cast_eq_zero]; simp

/-- When condition (b) of `expLaurent_tfae` holds, `σ ∈ diffGal F (expLaurentDerivation D_F a)` iff
`σ = expScaleAlgEquiv D_F u` for a unique unit constant `u : D_F.constantSubfieldˣ`. -/
theorem expLaurent_aut_iff (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0)
    (σ : F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹]) :
    σ ∈ diffGal F (expLaurentDerivation D_F a) ↔
      ∃! u : D_F.constantSubfieldˣ, σ = expScaleAlgEquiv D_F u := by
  rw [mem_diffGal_iff]
  constructor
  · intro hσ
    have hunit : IsUnit (σ (LaurentPolynomial.T 1)) :=
      (LaurentPolynomial.isUnit_T 1).map σ.toAlgHom.toRingHom.toMonoidHom
    obtain ⟨c, hc_unit, r, hcr⟩ := LaurentPolynomial.isUnit_iff.mp hunit
    have hc0 : c ≠ 0 := hc_unit.ne_zero
    have hinv_unit : IsUnit (σ.symm (LaurentPolynomial.T 1)) :=
      (LaurentPolynomial.isUnit_T 1).map σ.symm.toAlgHom.toRingHom.toMonoidHom
    obtain ⟨d, hd_unit, s, hds⟩ := LaurentPolynomial.isUnit_iff.mp hinv_unit
    have hcomp : σ (σ.symm (LaurentPolynomial.T 1)) = LaurentPolynomial.T 1 := σ.apply_symm_apply _
    rw [← hds, map_mul] at hcomp
    have hC_fix : ∀ x : F, σ (LaurentPolynomial.C x) = LaurentPolynomial.C x := fun x ↦ by
      rw [LaurentPolynomial.C_eq_algebraMap, σ.commutes]
    have hTs : σ (LaurentPolynomial.T s) =
        LaurentPolynomial.C (c ^ s) * LaurentPolynomial.T (r * s) := by
      let u_unit : F[T;T⁻¹]ˣ := Units.map LaurentPolynomial.C.toMonoidHom (Units.mk0 c hc0) *
        LaurentPolynomial.genericUnit F ^ r
      have hu_eq : TauCeti.laurentEvalEquiv.symm σ.toAlgHom = u_unit := by
        apply Units.ext; rw [TauCeti.laurentEvalEquiv_symm_apply]
        change σ (LaurentPolynomial.T 1) = (u_unit : F[T;T⁻¹]); rw [← hcr]; simp [u_unit]
      change σ.toAlgHom (LaurentPolynomial.T s) = _
      rw [← TauCeti.laurentEval_laurentEvalEquiv_symm σ.toAlgHom, hu_eq, TauCeti.laurentEval_T,
        mul_zpow, Units.val_mul, ← zpow_mul, LaurentPolynomial.genericUnit_zpow_val, ← map_zpow,
        Units.coe_map]; simp [mul_comm r s]
    rw [hC_fix, hTs, ← mul_assoc, ← map_mul] at hcomp
    have hrs : r * s = 1 := by
      have hdeg := congrArg LaurentPolynomial.degree hcomp
      rw [LaurentPolynomial.degree_C_mul_T _ _ (mul_ne_zero hd_unit.ne_zero (zpow_ne_zero s hc0)),
        LaurentPolynomial.degree_T] at hdeg
      exact WithBot.coe_inj.mp hdeg
    have hderT := hσ (LaurentPolynomial.T 1)
    rw [expLaurentDerivation_T, Int.cast_one, one_mul, map_mul, hC_fix, ← hcr] at hderT
    have hcoeff := congrArg (fun q : F[T;T⁻¹] ↦ q.coeff r) hderT
    simp only [LaurentPolynomial.coeff_C_mul, coeff_expLaurentDerivation,
      LaurentPolynomial.T_apply, ite_true, mul_one] at hcoeff
    have hrel : D_F c + ((r - 1 : ℤ) : F) * a * c = 0 := by push_cast; linear_combination -hcoeff
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hrs with rfl | rfl
    · simp only [sub_self, Int.cast_zero, zero_mul, add_zero] at hrel
      let u₀ : D_F.constantSubfieldˣ :=
        { val := ⟨c, mem_constantSubfield_iff.mpr hrel⟩
          inv := ⟨c⁻¹, by rw [mem_constantSubfield_iff, D_F.leibniz_inv, hrel, smul_zero]⟩
          val_inv := Subtype.ext (mul_inv_cancel₀ hc0)
          inv_val := Subtype.ext (inv_mul_cancel₀ hc0) }
      refine ⟨u₀, AlgEquiv.coe_toAlgHom_injective ?_, fun v hv ↦ ?_⟩
      · exact (TauCeti.laurentEval_unique
            (Units.map LaurentPolynomial.C.toMonoidHom
              (Units.map D_F.constantSubfield.subtype.toMonoidHom u₀) *
              LaurentPolynomial.genericUnit F) σ.toAlgHom (by simpa [u₀] using hcr.symm)).trans
          (TauCeti.laurentEval_unique _ (expScaleAlgEquiv D_F u₀).toAlgHom
            (by simp [expScaleAlgEquiv_def])).symm
      · have hvT := congrArg
          (fun e : F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹] ↦ (e (LaurentPolynomial.T 1)).coeff 1) hv
        simp only [← hcr, expScaleAlgEquiv_T, zpow_one, LaurentPolynomial.coeff_C_mul,
          LaurentPolynomial.T_apply, ite_true, mul_one] at hvT
        exact Units.ext (Subtype.ext hvT.symm)
    · exfalso
      have hrel' : D_F c - 2 * a * c = 0 := by norm_num at hrel; linear_combination hrel
      refine ha 2 (by omega) c⁻¹ (inv_ne_zero hc0) ?_
      rw [D_F.leibniz_inv, smul_eq_mul, Nat.cast_two, sub_eq_zero.mp hrel']
      field_simp [hc0]; ring
  · rintro ⟨u, rfl, _⟩; exact commute_expScaleAlgEquiv D_F a u

/-- Canonical multiplicative group isomorphism
`D_F.constantSubfieldˣ ≃* diffGal F (expLaurentDerivation D_F a)` sending `u` to
`T n ↦ C (u ^ n) * T n`. -/
def expDiffAutMulEquiv (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0) :
    D_F.constantSubfieldˣ ≃* diffGal F (expLaurentDerivation D_F a) where
  toFun u := ⟨expScaleAlgEquiv D_F u, mem_diffGal_iff.mpr (commute_expScaleAlgEquiv D_F a u)⟩
  invFun σ := Units.mk0
    ⟨(σ.val (LaurentPolynomial.T 1)).coeff 1, by
      obtain ⟨u, hu, -⟩ := (expLaurent_aut_iff D_F a ha σ.val).mp σ.property
      simp [hu]⟩
    (by
      obtain ⟨u, hu, -⟩ := (expLaurent_aut_iff D_F a ha σ.val).mp σ.property
      intro h0
      exact u.ne_zero (Subtype.ext (by simpa [hu] using congrArg Subtype.val h0)))
  left_inv u := Units.ext <| Subtype.ext <| by simp
  right_inv σ := Subtype.ext <| by
    obtain ⟨u, hu, -⟩ := (expLaurent_aut_iff D_F a ha σ.val).mp σ.property
    have hue : Units.mk0 (⟨(σ.val (LaurentPolynomial.T 1)).coeff 1, by
        simp [hu]⟩ : D_F.constantSubfield)
        (by
          intro h0
          exact u.ne_zero (Subtype.ext (by simpa [hu] using congrArg Subtype.val h0))) = u :=
      Units.ext <| Subtype.ext <| by simp [hu]
    simpa [hue] using hu.symm
  map_mul' u v := Subtype.ext (expScaleAlgEquiv_mul D_F u v)

/-- Underlying algebra equivalence of `expDiffAutMulEquiv D_F a ha u`. -/
@[simp] theorem coe_expDiffAutMulEquiv_apply (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0)
    (u : D_F.constantSubfieldˣ) :
    (expDiffAutMulEquiv D_F a ha u : F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹]) = expScaleAlgEquiv D_F u := rfl

/-- Inverse of `expDiffAutMulEquiv D_F a ha` extracts `(σ (T 1)).coeff 1`. -/
@[simp] theorem expDiffAutMulEquiv_symm_apply (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0)
    (σ : diffGal F (expLaurentDerivation D_F a)) :
    ((((expDiffAutMulEquiv D_F a ha).symm σ : D_F.constantSubfieldˣ) : D_F.constantSubfield) : F) =
      (σ.val (LaurentPolynomial.T 1)).coeff 1 := rfl

/-- `laurentToRatFunc F` intertwines `expLaurentDerivation D_F a` with
`expRatFuncDerivation D_F a`. -/
@[simp] theorem expRatFuncDerivation_laurentToRatFunc (D_F : Derivation k F F) (a : F)
    (p : F[T;T⁻¹]) :
    expRatFuncDerivation D_F a (laurentToRatFunc F p) =
      laurentToRatFunc F (expLaurentDerivation D_F a p) := by
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hTn_ne : laurentToRatFunc F (LaurentPolynomial.T n) ≠ 0 := by
    rw [laurentToRatFunc_T]; exact zpow_ne_zero _ RatFunc.X_ne_zero
  have h1 := congrArg (expRatFuncDerivation D_F a)
    (show laurentToRatFunc F p * laurentToRatFunc F (LaurentPolynomial.T n) =
        algebraMap F[X] (RatFunc F) q by rw [← map_mul, ← hq, laurentToRatFunc_toLaurent])
  have hTn_poly : laurentToRatFunc F (LaurentPolynomial.T n) =
      algebraMap F[X] (RatFunc F) (Polynomial.X ^ n) := by
    rw [← Polynomial.toLaurent_X_pow, laurentToRatFunc_toLaurent]
  rw [(expRatFuncDerivation D_F a).leibniz, hTn_poly,
    expRatFuncDerivation_algebraMap, expRatFuncDerivation_algebraMap,
    ← laurentToRatFunc_toLaurent, ← laurentToRatFunc_toLaurent, ← laurentToRatFunc_toLaurent,
    toLaurent_expPolyDerivation, toLaurent_expPolyDerivation, Polynomial.toLaurent_X_pow] at h1
  have h2 := congrArg (laurentToRatFunc F)
    ((expLaurentDerivation D_F a).leibniz p (LaurentPolynomial.T n))
  simp only [smul_eq_mul, ← hq, map_add, map_mul] at h1 h2
  exact mul_left_cancel₀ hTn_ne (add_left_cancel (h1.trans h2))

/-- When condition (b) of `expLaurent_tfae` holds,
`(RatFunc F, expRatFuncDerivation D_F a)` has no new constants over `(F, D_F)`. -/
theorem expRatFunc_no_new_constants (D_F : Derivation k F F) (a : F)
    (ha : ∀ m : ℕ, 1 ≤ m → ∀ f : F, f ≠ 0 → D_F f + (m : F) * a * f ≠ 0) {z : RatFunc F}
    (hz : z ∈ (expRatFuncDerivation D_F a).constantSubfield) :
    ∃ c₀ ∈ D_F.constantSubfield, algebraMap F (RatFunc F) c₀ = z := by
  have hsimp := ((expLaurent_tfae D_F a).out 2 1).mp ha
  have hconst := ((expLaurent_tfae D_F a).out 2 3).mp ha
  let _ : Algebra F[T;T⁻¹] (RatFunc F) := (laurentToRatFunc F).toAlgebra
  have _ : IsScalarTower F[X] F[T;T⁻¹] (RatFunc F) := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change algebraMap F[X] (RatFunc F) p = laurentToRatFunc F (Polynomial.toLaurent p)
    exact (laurentToRatFunc_toLaurent p).symm
  have _ : IsScalarTower k F[T;T⁻¹] (RatFunc F) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply k F (RatFunc F),
      IsScalarTower.algebraMap_apply k F F[T;T⁻¹]]
    change algebraMap F (RatFunc F) (algebraMap k F r) =
      laurentToRatFunc F (LaurentPolynomial.C (algebraMap k F r))
    exact (laurentToRatFunc_C _).symm
  have _ : IsFractionRing F[T;T⁻¹] (RatFunc F) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (Polynomial.X : F[X])) F[T;T⁻¹] (RatFunc F)
  have hloc : expRatFuncDerivation D_F a =
      (expLaurentDerivation D_F a).localization (nonZeroDivisors F[T;T⁻¹]) (RatFunc F) :=
    (expLaurentDerivation D_F a).localization_unique _ _
      (expRatFuncDerivation_laurentToRatFunc D_F a)
  rw [hloc] at hz
  obtain ⟨r, hr, rfl⟩ :=
    hsimp.exists_mem_constantSubring_of_mem_constantSubfield (K := RatFunc F) hz
  obtain ⟨c₀, hc₀, rfl⟩ := hconst r hr
  exact ⟨c₀, hc₀, (laurentToRatFunc_C c₀).symm⟩

/-- `expRatFuncFundMat F` is a fundamental solution matrix for `expRatFuncCoeffMat a` over
`(RatFunc F, expRatFuncDerivation D_F a)` generating `RatFunc F` over `F`. -/
theorem isFundamentalMatrix_expRatFuncFundMat (D_F : Derivation k F F) (a : F) :
    (expRatFuncDerivation D_F a).IsFundamentalMatrix
      ((expRatFuncCoeffMat a).map (algebraMap F (RatFunc F))) (expRatFuncFundMat F) ∧
      IntermediateField.adjoin F
        {x : RatFunc F | ∃ i j : Fin 1, (expRatFuncFundMat F) i j = x} = ⊤ := by
  refine ⟨isFundamentalMatrix_iff.mpr (isMatrixSolution_iff.mpr (Matrix.ext fun i j ↦ ?_)), ?_⟩
  · fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F _ ⟨0, 0, by simp⟩
end PrimitiveAndExponential

section Witnesses
private lemma ratFunc_num_denom_deriv {f g : RatFunc ℚ}
    (h : (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ) f = g) :
    algebraMap ℚ[X] (RatFunc ℚ)
        (f.denom * Polynomial.derivative f.num - f.num * Polynomial.derivative f.denom) =
      algebraMap ℚ[X] (RatFunc ℚ) f.denom ^ 2 * g := by
  rw [(RatFunc.num_div_denom f).symm, Derivation.leibniz_div] at h
  simp only [Derivation.localization_algebraMap, Polynomial.derivative'_apply,
    smul_eq_mul] at h
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) f.denom ^ 2 *
      ((algebraMap ℚ[X] (RatFunc ℚ) f.denom)⁻¹ ^ 2 *
        (algebraMap ℚ[X] (RatFunc ℚ) f.denom *
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) -
          algebraMap ℚ[X] (RatFunc ℚ) f.num *
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom))) =
      algebraMap ℚ[X] (RatFunc ℚ) f.denom ^ 2 * g := by rw [h]
  field_simp [RatFunc.algebraMap_ne_zero f.denom_ne_zero] at h1
  rw [map_sub, map_mul, map_mul]; linear_combination h1

/-- Over `(ℚ(X), d/dX)`, `X⁻¹` is not the derivative of any element of `ℚ(X)`. -/
theorem ratFunc_inv_X_not_mem_range_deriv (f : RatFunc ℚ) :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ) f ≠ (RatFunc.X : RatFunc ℚ)⁻¹ := by
  classical
  intro hf; let p : ℚ[X] := f.num; let q : ℚ[X] := f.denom
  have h1 := congrArg (fun x : RatFunc ℚ ↦ x * RatFunc.X) (ratFunc_num_denom_deriv hf)
  rw [mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one, ← RatFunc.algebraMap_X] at h1
  have hmul : algebraMap ℚ[X] (RatFunc ℚ)
      ((q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X - q ^ 2) = 0 := by
    rw [map_sub, map_mul, map_pow]; linear_combination h1
  have hpoly : (q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X = q ^ 2 :=
    sub_eq_zero.mp ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (hmul.trans (map_zero _).symm))
  have hex : ∃ n : ℕ, q.coeff n ≠ 0 := by
    by_contra! hall; exact f.denom_ne_zero (by ext n; simpa using hall n)
  let k : ℕ := Nat.find hex
  have hk_dvd : Polynomial.X ^ k ∣ q :=
    Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  obtain ⟨r, hr⟩ := hk_dvd
  have hr0_ne : r.coeff 0 ≠ 0 := by
    have hqk := congrArg (fun g : ℚ[X] ↦ g.coeff k) hr
    have hcoeff : (Polynomial.X ^ k * r).coeff k = r.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul r k 0
    exact (hqk.trans hcoeff) ▸ Nat.find_spec hex
  rcases eq_or_ne k 0 with hk0 | hk0
  · rw [hk0, pow_zero, one_mul] at hr; rw [hr] at hpoly
    have hc0 := congrArg (fun g : ℚ[X] ↦ g.coeff 0) hpoly
    rw [mul_comm, Polynomial.coeff_X_mul_zero, sq, Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc0
    exact mul_ne_zero hr0_ne hr0_ne hc0.symm
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hXq : Polynomial.X ∣ q := ⟨Polynomial.X ^ m * r, by rw [hr, hm, pow_succ', mul_assoc]⟩
    have hp0_ne : p.coeff 0 ≠ 0 := fun hp0 ↦ Polynomial.not_isUnit_X_add_C (0 : ℚ) <| by
      simpa using f.isCoprime_num_denom.isUnit_of_dvd' (Polynomial.X_dvd_iff.mpr hp0) hXq
    have hderiv_q : Polynomial.derivative q = Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1) * r +
        Polynomial.X ^ k * Polynomial.derivative r := by
      rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hk1 : Polynomial.X ^ (k - 1) * Polynomial.X = (Polynomial.X : ℚ[X]) ^ k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hfactor : Polynomial.X ^ k *
        (Polynomial.X * (r * Polynomial.derivative p - p * Polynomial.derivative r) -
          Polynomial.C (k : ℚ) * p * r) = Polynomial.X ^ k * (Polynomial.X ^ k * r ^ 2) :=
      calc Polynomial.X ^ k *
            (Polynomial.X * (r * Polynomial.derivative p - p * Polynomial.derivative r) -
              Polynomial.C (k : ℚ) * p * r)
          = (Polynomial.X ^ k * r * Polynomial.derivative p -
              p * (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1) * r +
                Polynomial.X ^ k * Polynomial.derivative r)) * Polynomial.X := by rw [← hk1]; ring
        _ = (q * Polynomial.derivative p - p * Polynomial.derivative q) * Polynomial.X := by
            rw [← hderiv_q, ← hr]
        _ = Polynomial.X ^ k * (Polynomial.X ^ k * r ^ 2) := by rw [hpoly, hr]; ring
    have hc0 := congrArg (fun g : ℚ[X] ↦ g.coeff 0)
      (mul_left_cancel₀ (pow_ne_zero k Polynomial.X_ne_zero) hfactor)
    have hXk0 : ((Polynomial.X : ℚ[X]) ^ k * r ^ 2).coeff 0 = 0 := by
      rw [hm, pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    rw [hXk0, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, neg_eq_zero] at hc0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk0) (mul_ne_zero hp0_ne hr0_ne) hc0

/-- Positive `[Nontrivial]` witness: `(ℚ(X)[Y], D(Y) = X⁻¹)` is a simple differential ring. -/
theorem isSimpleDifferentialRing_log_ratFunc :
    (primPolyDerivation
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ))
      (RatFunc.X : RatFunc ℚ)⁻¹).IsSimpleDifferentialRing :=
  ((primPoly_tfae _ _).out 2 1).mp ratFunc_inv_X_not_mem_range_deriv

/-- Over `(ℚ(X), d/dX)`, no nonzero `f ∈ ℚ(X)` satisfies `f' + m * f = 0` for `m ≥ 1`. -/
theorem ratFunc_exp_one_no_log_deriv (m : ℕ) (hm : 1 ≤ m) (f : RatFunc ℚ) (hf : f ≠ 0) :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
      (nonZeroDivisors ℚ[X]) (RatFunc ℚ) f + (m : RatFunc ℚ) * 1 * f ≠ 0 := by
  intro hzero; let p : ℚ[X] := f.num; let q : ℚ[X] := f.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hf
  have hq0 : q ≠ 0 := f.denom_ne_zero
  have h1 := ratFunc_num_denom_deriv (eq_neg_of_add_eq_zero_left hzero)
  have hf_mul : algebraMap ℚ[X] (RatFunc ℚ) q * f = algebraMap ℚ[X] (RatFunc ℚ) p :=
    (congrArg (algebraMap ℚ[X] (RatFunc ℚ) q * ·) (RatFunc.num_div_denom f).symm).trans
      (mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hq0))
  have hmul : algebraMap ℚ[X] (RatFunc ℚ)
      (q * Polynomial.derivative p - p * Polynomial.derivative q + (m : ℚ[X]) * p * q) = 0 := by
    rw [map_add, map_mul, map_mul, _root_.map_natCast]
    linear_combination h1 - (m : RatFunc ℚ) * algebraMap ℚ[X] (RatFunc ℚ) q * hf_mul
  have hpoly : q * Polynomial.derivative p - p * Polynomial.derivative q +
      Polynomial.C (m : ℚ) * p * q = 0 := by
    simpa only [Polynomial.C_eq_natCast] using
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (hmul.trans (map_zero _).symm)
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmpq_ne : Polynomial.C (m : ℚ) * p * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hm_ne) hp0) hq0
  by_cases hdeg0 : p.natDegree = 0 ∧ q.natDegree = 0
  · rw [Polynomial.derivative_of_natDegree_zero hdeg0.1,
      Polynomial.derivative_of_natDegree_zero hdeg0.2, mul_zero, mul_zero, sub_self,
      zero_add] at hpoly
    exact hmpq_ne hpoly
  · have hdeg_lt : (q * Polynomial.derivative p - p * Polynomial.derivative q).natDegree <
        p.natDegree + q.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · by_cases hp'0 : Polynomial.derivative p = 0; · simp [hp'0]; omega
        rw [Polynomial.natDegree_mul hq0 hp'0]
        have := Polynomial.natDegree_derivative_lt
          (fun h ↦ hp'0 (Polynomial.derivative_of_natDegree_zero h)); omega
      · by_cases hq'0 : Polynomial.derivative q = 0; · simp [hq'0]; omega
        rw [Polynomial.natDegree_mul hp0 hq'0]
        have := Polynomial.natDegree_derivative_lt
          (fun h ↦ hq'0 (Polynomial.derivative_of_natDegree_zero h)); omega
    have hdeg_eq := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_right hpoly)
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hm_ne) hp0) hq0,
      Polynomial.natDegree_C_mul hm_ne, Polynomial.natDegree_neg] at hdeg_eq; omega

/-- Positive `[Nontrivial]` witness: `(ℚ(X)[T;T⁻¹], D(T) = T)` is a simple differential ring. -/
theorem isSimpleDifferentialRing_exp_ratFunc :
    (expLaurentDerivation
      ((Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).localization
        (nonZeroDivisors ℚ[X]) (RatFunc ℚ))
      (1 : RatFunc ℚ)).IsSimpleDifferentialRing :=
  ((expLaurent_tfae _ _).out 2 1).mp ratFunc_exp_one_no_log_deriv

/-- Negative `[Nontrivial]` witness: `(ℚ[X], primPolyDerivation 0 0)` is not simple differential. -/
theorem not_isSimpleDifferentialRing_primPoly_zero :
    ¬ (primPolyDerivation (0 : Derivation ℚ ℚ ℚ) 0).IsSimpleDifferentialRing := fun hsimp ↦ by
  have hcond := ((primPoly_tfae (0 : Derivation ℚ ℚ ℚ) 0).out 1 2).mp hsimp
  exact hcond 0 rfl

/-- Negative `[Nontrivial]` witnesses for `expLaurentDerivation` over `ℚ` and `ZMod 2`. -/
theorem not_isSimpleDifferentialRing_expLaurent_zero :
    ¬ (expLaurentDerivation (0 : Derivation ℚ ℚ ℚ) 0).IsSimpleDifferentialRing ∧
      ¬ (expLaurentDerivation (0 : Derivation (ZMod 2) (ZMod 2) (ZMod 2))
        1).IsSimpleDifferentialRing :=
  ⟨fun hsimp ↦ by
      have hcond := ((expLaurent_tfae (0 : Derivation ℚ ℚ ℚ) 0).out 1 2).mp hsimp
      exact hcond 1 le_rfl 1 one_ne_zero (by simp),
    (not_isSimpleDifferentialRing_expLaurent_charP 2
      (0 : Derivation (ZMod 2) (ZMod 2) (ZMod 2)) 1).2.2⟩
end Witnesses
end Derivation

module

public import PaperLib.FieldTheory.DifferentialGalois.ConstantRelations
public import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.FieldTheory.RatFunc.IntermediateField

import PaperLib.FieldTheory.FunctionField.GenusZeroDescent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Autonomous Rational Function Derivations and Constant-Subfield Rationality

This module provides reusable differential-algebraic infrastructure for autonomous rational
function derivations `x' = f(x)`, field-homomorphism pushforwards on `RatFunc`, logarithmic
derivatives, linear factorization over algebraically closed fields, and genus-zero
constant-subfield rationality:

1. **Field-homomorphism pushforward and factorization on `RatFunc`** (`RatFunc.mapFieldHom`,
   `RatFunc.deriv_mapFieldHom`, `RatFunc.eq_C_of_mapFieldHom_eq_C`,
   `RatFunc.exists_linear_factorization`): compatibility of `RatFunc.mapRingHom` with
   numerator/denominator extraction, rational differentiation, and linear factorization into
   `(X - C γ) ^ k γ` over algebraically closed fields.
2. **Restricted and algebraic derivations** (`Derivation.toConstDerivation`,
   `Derivation.derivation_eq_zero_of_isAlgebraic`, `Derivation.algHom_commutes_of_isAlgebraic`):
   restricting a `k`-derivation killed on a subring `C` to `Derivation C R R`, vanishing on
   algebraic extensions of characteristic-zero fields, and commutation with `L`-algebra maps.
3. **Autonomous rational function derivations and transcendental evaluation**
   (`Derivation.ratFuncXDeriv`, `Derivation.apply_eq_mul_deriv_of_derivation`,
   `Derivation.autonRatFuncDeriv`, `Derivation.evalTranscendentalHom`,
   `Derivation.apply_evalTranscendentalHom`): derivations on `RatFunc K` sending `X ↦ F_rhs`,
   compatibility with base change and constant-coefficient rational functions, and evaluation along
   a transcendental generator `M(x) ≃ₐ[M] RatFunc M`.
4. **Logarithmic derivatives and genus-zero constant-subfield descent** (`Derivation.logDeriv_mul`,
   `Derivation.logDeriv_prod`, `Derivation.logDeriv_pow`, `Derivation.logDeriv_zpow`,
   `Derivation.constantSubfieldRingHom`, `Derivation.constantSubfieldAlgebra`,
   `Derivation.isDifferentialIntermediateField_adjoin`,
   `Derivation.constantSubfield_algEquiv_ratFunc_of_adjoin_eq_top`): product/power logarithmic
   derivative rules and rationality `D_F.constantSubfield ≃ₐ[D_M.constantSubfield] RatFunc _`
   when `F ≃ₐ[M] RatFunc M` is generated over an algebraically closed differential field `M` of
   characteristic zero by `D_F`-constants.

## Main declarations

* `RatFunc.mapFieldHom`, `RatFunc.num_mapFieldHom`, `RatFunc.denom_mapFieldHom`,
  `RatFunc.mapFieldHom_algebraMap`, `RatFunc.mapFieldHom_C`, `RatFunc.mapFieldHom_X`,
  `RatFunc.mapFieldHom_comp`, `RatFunc.mapFieldHom_id`, `RatFunc.deriv_mapFieldHom`,
  `RatFunc.eq_C_of_mapFieldHom_eq_C`, `RatFunc.X_sub_C_ne_zero`,
  `RatFunc.exists_linear_factorization`
* `Derivation.toConstDerivation`, `Derivation.toConstDerivation_apply`,
  `Derivation.derivation_eq_zero_of_isAlgebraic`, `Derivation.algHom_commutes_of_isAlgebraic`
* `Derivation.ratFuncXDeriv`, `Derivation.ratFuncXDeriv_eq_deriv`,
  `Derivation.apply_eq_mul_deriv_of_derivation`, `Derivation.autonRatFuncDeriv`,
  `Derivation.autonRatFuncDeriv_def`, `Derivation.autonRatFuncDeriv_apply`,
  `Derivation.autonRatFuncDeriv_C`, `Derivation.autonRatFuncDeriv_extends`,
  `Derivation.autonRatFuncDeriv_X`, `Derivation.autonRatFuncDeriv_mapFieldHom`,
  `Derivation.autonRatFuncDeriv_of_const_coeffs`
* `Derivation.evalTranscendentalHom`, `Derivation.evalTranscendentalHom_def`,
  `Derivation.evalTranscendentalHom_algebraMap`, `Derivation.evalTranscendentalHom_eq_div`,
  `Derivation.evalTranscendentalHom_mapFieldHom`, `Derivation.apply_evalTranscendentalHom`
* `Derivation.logDeriv_mul`, `Derivation.logDeriv_prod`, `Derivation.logDeriv_pow`,
  `Derivation.logDeriv_zpow`
* `Derivation.constantSubfieldRingHom`, `Derivation.constantSubfieldAlgebra`,
  `Derivation.isDifferentialIntermediateField_adjoin`,
  `Derivation.constantSubfield_algEquiv_ratFunc_of_adjoin_eq_top`

## References

* Partha Kumbhakar, Varadharaj Ravi Srinivasan, *A note on internality of certain differential
  systems*, arXiv:2509.02439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField Polynomial nonZeroDivisors

noncomputable section

namespace RatFunc

section MapFieldHom

/-- Pushforward ring homomorphism `RatFunc F →+* RatFunc K` induced by a field embedding
`φ : F →+* K`. -/
def mapFieldHom {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    RatFunc F →+* RatFunc K :=
  RatFunc.mapRingHom (Polynomial.mapRingHom φ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ φ.injective))

/-- Numerator of `mapFieldHom φ z` equals `z.num.map φ`. -/
@[simp]
theorem num_mapFieldHom {F K : Type*} [Field F] [Field K] (φ : F →+* K) (z : RatFunc F) :
    (mapFieldHom φ z).num = z.num.map φ := RatFunc.num_mapRingHom φ _ z

/-- Denominator of `mapFieldHom φ z` equals `z.denom.map φ`. -/
@[simp]
theorem denom_mapFieldHom {F K : Type*} [Field F] [Field K] (φ : F →+* K) (z : RatFunc F) :
    (mapFieldHom φ z).denom = z.denom.map φ := RatFunc.denom_mapRingHom φ _ z

/-- Compatibility of `mapFieldHom φ` with polynomial embeddings `algebraMap F[X] (RatFunc F)`. -/
@[simp]
theorem mapFieldHom_algebraMap {F K : Type*} [Field F] [Field K] (φ : F →+* K) (p : F[X]) :
    mapFieldHom φ (algebraMap F[X] (RatFunc F) p) = algebraMap K[X] (RatFunc K) (p.map φ) := by
  simp [mapFieldHom]

/-- `mapFieldHom φ` sends `RatFunc.C a` to `RatFunc.C (φ a)`. -/
@[simp]
theorem mapFieldHom_C {F K : Type*} [Field F] [Field K] (φ : F →+* K) (a : F) :
    mapFieldHom φ (RatFunc.C a) = RatFunc.C (φ a) := by
  rw [← RatFunc.algebraMap_C, mapFieldHom_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

/-- `mapFieldHom φ` fixes `RatFunc.X`. -/
@[simp]
theorem mapFieldHom_X {F K : Type*} [Field F] [Field K] (φ : F →+* K) :
    mapFieldHom φ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, mapFieldHom_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

/-- Functoriality of `mapFieldHom` with respect to ring-homomorphism composition. -/
theorem mapFieldHom_comp {E F K : Type*} [Field E] [Field F] [Field K]
    (ψ : F →+* K) (φ : E →+* F) (z : RatFunc E) :
    mapFieldHom ψ (mapFieldHom φ z) = mapFieldHom (ψ.comp φ) z := by
  conv_lhs => rw [← z.num_div_denom]
  conv_rhs => rw [← z.num_div_denom]
  simp only [map_div₀, mapFieldHom_algebraMap, Polynomial.map_map]

/-- `mapFieldHom (RingHom.id F)` acts as the identity on `RatFunc F`. -/
@[simp]
theorem mapFieldHom_id {F : Type*} [Field F] (z : RatFunc F) :
    mapFieldHom (RingHom.id F) z = z := by
  conv_lhs => rw [← z.num_div_denom]
  simp only [map_div₀, mapFieldHom_algebraMap, Polynomial.map_id]
  exact z.num_div_denom

/-- Rational differentiation commutes with `mapFieldHom φ`. -/
theorem deriv_mapFieldHom {F K : Type*} [Field F] [Field K] (φ : F →+* K) (z : RatFunc F) :
    RatFunc.deriv (mapFieldHom φ z) = mapFieldHom φ (RatFunc.deriv z) := by
  rw [RatFunc.deriv_def, RatFunc.deriv_def, map_div₀, mapFieldHom_algebraMap,
    mapFieldHom_algebraMap, num_mapFieldHom, denom_mapFieldHom]
  simp [Polynomial.derivative_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

/-- If `mapFieldHom φ z = RatFunc.C b`, then `z = RatFunc.C a` for some `a` with `φ a = b`. -/
theorem eq_C_of_mapFieldHom_eq_C {F K : Type*} [Field F] [Field K] (φ : F →+* K)
    {z : RatFunc F} {b : K} (h : mapFieldHom φ z = RatFunc.C b) :
    ∃ a : F, z = RatFunc.C a ∧ φ a = b := by
  obtain ⟨hn, hd⟩ := (RatFunc.eq_C_iff (mapFieldHom φ z)).mp ⟨b, h⟩
  rw [num_mapFieldHom, Polynomial.natDegree_map_eq_of_injective φ.injective] at hn
  rw [denom_mapFieldHom, Polynomial.natDegree_map_eq_of_injective φ.injective] at hd
  obtain ⟨a, rfl⟩ := (RatFunc.eq_C_iff z).mpr ⟨hn, hd⟩
  rw [mapFieldHom_C] at h
  exact ⟨a, rfl, RatFunc.C_injective h⟩

/-- `RatFunc.X - RatFunc.C γ` is nonzero in `RatFunc K` for every `γ : K`. -/
theorem X_sub_C_ne_zero {K : Type*} [Field K] (γ : K) :
    (RatFunc.X - RatFunc.C γ : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero γ)

private lemma prod_roots_map_X_sub_C {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {P : K[X]} (hP : P.Monic) (S₀ : Finset K) (hsub : ∀ r ∈ P.roots, r ∈ S₀) :
    algebraMap K[X] (RatFunc K) P = ∏ γ ∈ S₀, (RatFunc.X - RatFunc.C γ) ^ (P.roots.count γ) := by
  have h1 : algebraMap K[X] (RatFunc K) P =
      (P.roots.map fun γ ↦ RatFunc.X - RatFunc.C γ).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP]
    rw [map_multiset_prod, Multiset.map_map]
    congr 2; funext γ; simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h1, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun γ hγ ↦ hsub γ (Multiset.mem_toFinset.mp hγ)) fun γ _ hnot ↦ ?_
  rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnot), pow_zero]

/-- Linear factorization of a nonzero rational function over an algebraically closed field `K`
into `RatFunc.C lc * ∏ γ ∈ S, (RatFunc.X - RatFunc.C γ) ^ (k γ)` with `lc ≠ 0` and nonzero
integer exponents `k γ` on `S`. -/
theorem exists_linear_factorization {K : Type*} [Field K] [IsAlgClosed K]
    {z : RatFunc K} (hz : z ≠ 0) :
    ∃ (lc : K) (S : Finset K) (k : K → ℤ), lc ≠ 0 ∧ (∀ γ ∈ S, k γ ≠ 0) ∧
      z = RatFunc.C lc * ∏ γ ∈ S, (RatFunc.X - RatFunc.C γ) ^ (k γ) := by
  classical
  let lc : K := z.num.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hz)
  let P_mon : K[X] := Polynomial.C lc⁻¹ * z.num
  have hP_mon : P_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc
  let S₀ := P_mon.roots.toFinset ∪ z.denom.roots.toFinset
  let k : K → ℤ := fun γ ↦ (P_mon.roots.count γ : ℤ) - (z.denom.roots.count γ : ℤ)
  refine ⟨lc, S₀.filter fun γ ↦ k γ ≠ 0, k, hlc, fun γ hγ ↦ (Finset.mem_filter.mp hγ).2, ?_⟩
  conv_lhs =>
    rw [← z.num_div_denom,
      show z.num = Polynomial.C lc * P_mon by
        simp [P_mon, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc],
      map_mul, RatFunc.algebraMap_C, mul_div_assoc]
  congr 1
  rw [prod_roots_map_X_sub_C hP_mon S₀
      (fun r hr ↦ Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr)),
    prod_roots_map_X_sub_C (RatFunc.monic_denom z) S₀
      (fun r hr ↦ Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)),
    ← Finset.prod_div_distrib,
    show (∏ γ ∈ S₀, (RatFunc.X - RatFunc.C γ) ^ (P_mon.roots.count γ) /
        (RatFunc.X - RatFunc.C γ) ^ (z.denom.roots.count γ)) =
      ∏ γ ∈ S₀, (RatFunc.X - RatFunc.C γ) ^ (k γ) from Finset.prod_congr rfl fun γ _ ↦ by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (X_sub_C_ne_zero γ)]]
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun γ hγ hnot ↦ ?_
  rw [show k γ = 0 by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hγ, hne⟩), zpow_zero]

end MapFieldHom

end RatFunc

namespace Derivation

section ConstAndAlgebraicDerivations

/-- Restrict a `k`-derivation `D` annihilating `algebraMap C R` to a `C`-derivation on `R`. -/
def toConstDerivation {k C R : Type*} [CommSemiring k] [CommSemiring C] [CommRing R]
    [Algebra k R] [Algebra C R] (D : Derivation k R R) (hC : ∀ a : C, D (algebraMap C R a) = 0) :
    Derivation C R R where
  toFun := D
  map_add' := D.map_add
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, D.leibniz, hC c, smul_zero, add_zero, smul_eq_mul,
      ← Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- Evaluation formula for `toConstDerivation D hC`. -/
@[simp]
theorem toConstDerivation_apply {k C R : Type*} [CommSemiring k] [CommSemiring C] [CommRing R]
    [Algebra k R] [Algebra C R] (D : Derivation k R R) (hC : ∀ a : C, D (algebraMap C R a) = 0)
    (x : R) : toConstDerivation D hC x = D x := rfl

/-- Any `k`-derivation on an algebraic extension `E / F` over a characteristic-zero field `F` that
vanishes on `algebraMap F E` vanishes identically on `E`. -/
theorem derivation_eq_zero_of_isAlgebraic {k F E : Type*} [CommSemiring k] [Field F]
    [CharZero F] [Field E] [Algebra k E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (D : Derivation k E E) (hF : ∀ a : F, D (algebraMap F E a) = 0) : D = 0 := by
  have h0 : toConstDerivation D hF = 0 :=
    (extendOfIsAlgebraic_unique (0 : Derivation F F F) _ (by simp)).trans
      extendOfIsAlgebraic_eq_zero
  ext x; exact DFunLike.congr_fun h0 x

/-- Any `L`-algebra homomorphism `σ : F →ₐ[L] K` between algebraic extensions of a
characteristic-zero differential field `(L, D_L)` commutes with derivations extending `D_L`. -/
theorem algHom_commutes_of_isAlgebraic {k L F K : Type*} [CommRing k] [Field L]
    [CharZero L] [Field F] [Field K] [Algebra k L] [Algebra k F] [Algebra k K]
    [Algebra L F] [Algebra L K] [Algebra.IsAlgebraic L F]
    {D_L : Derivation k L L} {D_F : Derivation k F F} {D_K : Derivation k K K}
    (hLF : ∀ a : L, D_F (algebraMap L F a) = algebraMap L F (D_L a))
    (hLK : ∀ a : L, D_K (algebraMap L K a) = algebraMap L K (D_L a))
    (σ : F →ₐ[L] K) (x : F) : D_K (σ x) = σ (D_F x) := by
  let P := minpoly L x
  have hPx : Polynomial.aeval x P = 0 := minpoly.aeval L x
  have hPσ : Polynomial.aeval (σ x) P = 0 := by rw [Polynomial.aeval_algHom_apply, hPx, map_zero]
  have hP'_ne : Polynomial.aeval (σ x) P.derivative ≠ 0 :=
    (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable
      |>.aeval_derivative_ne_zero hPσ
  have h1' := (apply_aeval_eq_polyMapCoeffs D_L D_K hLK (σ x) P).symm.trans (by rw [hPσ, map_zero])
  have h2' := congrArg σ (apply_aeval_eq_polyMapCoeffs D_L D_F hLF x P)
  rw [hPx, map_zero, map_zero, map_add, map_mul, ← Polynomial.aeval_algHom_apply σ x,
    ← Polynomial.aeval_algHom_apply σ x] at h2'
  have hdiff : Polynomial.aeval (σ x) P.derivative * (D_K (σ x) - σ (D_F x)) = 0 := by
    linear_combination h1' + h2'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hP'_ne)

end ConstAndAlgebraicDerivations

section AutonomousRatFuncDeriv

/-- The canonical `K`-derivation `∂/∂X` on `RatFunc K` obtained by localizing
`Polynomial.derivative'`. -/
def ratFuncXDeriv (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) :=
  (Polynomial.derivative' : Derivation K K[X] K[X]).localization K[X]⁰ (RatFunc K)

/-- `ratFuncXDeriv K` coincides pointwise with `RatFunc.deriv`. -/
theorem ratFuncXDeriv_eq_deriv {K : Type*} [Field K] (r : RatFunc K) :
    ratFuncXDeriv K r = RatFunc.deriv r := by
  conv_lhs => rw [← r.num_div_denom]
  dsimp [ratFuncXDeriv]
  rw [Derivation.leibniz_div,
    (Polynomial.derivative' : Derivation K K[X] K[X]).localization_algebraMap K[X]⁰ (RatFunc K),
    (Polynomial.derivative' : Derivation K K[X] K[X]).localization_algebraMap K[X]⁰ (RatFunc K),
    RatFunc.deriv_def, map_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Polynomial.derivative'_apply, Polynomial.derivative'_apply,
    ← map_mul, ← map_mul, ← map_sub, mul_comm r.denom r.num.derivative, div_eq_mul_inv, inv_pow]
  ring

/-- Every `K`-derivation `Δ` on `RatFunc K` satisfies `Δ r = Δ RatFunc.X * RatFunc.deriv r`. -/
theorem apply_eq_mul_deriv_of_derivation {K : Type*} [Field K]
    (Δ : Derivation K (RatFunc K) (RatFunc K)) (r : RatFunc K) :
    Δ r = Δ RatFunc.X * RatFunc.deriv r := by
  let δ : Derivation K (RatFunc K) (RatFunc K) := Δ - Δ RatFunc.X • ratFuncXDeriv K
  suffices δ r = 0 by
    have h0 : Δ r - Δ RatFunc.X * ratFuncXDeriv K r = 0 := this
    rwa [ratFuncXDeriv_eq_deriv, sub_eq_zero] at h0
  have hpoly : ∀ p : K[X], δ (algebraMap K[X] (RatFunc K) p) = 0 := fun p ↦ by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | monomial n c =>
      have hX : δ RatFunc.X = 0 := by simp [δ, ratFuncXDeriv_eq_deriv]
      have hC : δ (RatFunc.C c) = 0 := by
        rw [← RatFunc.algebraMap_eq_C]; exact δ.map_algebraMap c
      simp [← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        Derivation.leibniz, Derivation.leibniz_pow, hX, hC]
  rw [← r.num_div_denom, Derivation.leibniz_div]; simp [hpoly]

/-- Autonomous `C`-derivation on `RatFunc K` extending `D_K : Derivation C K K` with
`X' = F_rhs`. -/
def autonRatFuncDeriv {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs : RatFunc K) : Derivation C (RatFunc K) (RatFunc K) :=
  primRatFuncDerivation D_K 0 + (F_rhs • ratFuncXDeriv K).restrictScalars C

/-- Definitional unfolding of `autonRatFuncDeriv`. -/
theorem autonRatFuncDeriv_def {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs : RatFunc K) :
    autonRatFuncDeriv D_K F_rhs =
      primRatFuncDerivation D_K 0 + (F_rhs • ratFuncXDeriv K).restrictScalars C := rfl

/-- Pointwise evaluation formula for `autonRatFuncDeriv`. -/
theorem autonRatFuncDeriv_apply {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs r : RatFunc K) :
    autonRatFuncDeriv D_K F_rhs r = primRatFuncDerivation D_K 0 r + F_rhs * RatFunc.deriv r := by
  simp [autonRatFuncDeriv_def, ratFuncXDeriv_eq_deriv]

/-- `autonRatFuncDeriv D_K F_rhs` sends `RatFunc.C a` to `RatFunc.C (D_K a)`. -/
@[simp]
theorem autonRatFuncDeriv_C {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs : RatFunc K) (a : K) :
    autonRatFuncDeriv D_K F_rhs (RatFunc.C a) = RatFunc.C (D_K a) := by
  simp [autonRatFuncDeriv_apply]

/-- `autonRatFuncDeriv D_K F_rhs` extends `D_K` along `algebraMap K (RatFunc K)`. -/
theorem autonRatFuncDeriv_extends {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs : RatFunc K) (a : K) :
    autonRatFuncDeriv D_K F_rhs (algebraMap K (RatFunc K) a) =
      algebraMap K (RatFunc K) (D_K a) := by
  rw [RatFunc.algebraMap_eq_C, autonRatFuncDeriv_C]

/-- `autonRatFuncDeriv D_K F_rhs` sends `RatFunc.X` to `F_rhs`. -/
@[simp]
theorem autonRatFuncDeriv_X {C K : Type*} [CommRing C] [Field K] [Algebra C K]
    (D_K : Derivation C K K) (F_rhs : RatFunc K) :
    autonRatFuncDeriv D_K F_rhs RatFunc.X = F_rhs := by simp [autonRatFuncDeriv_apply]

/-- Compatibility of `autonRatFuncDeriv` with `RatFunc.mapFieldHom φ` for a differential
embedding `φ : K →+* L`. -/
theorem autonRatFuncDeriv_mapFieldHom {C K L : Type*} [CommRing C]
    [Field K] [Field L] [Algebra C K] [Algebra C L] (φ : K →+* L)
    {D_K : Derivation C K K} {D_L : Derivation C L L}
    (hKL : ∀ a : K, D_L (φ a) = φ (D_K a)) (F_rhs r : RatFunc K) :
    autonRatFuncDeriv D_L (RatFunc.mapFieldHom φ F_rhs) (RatFunc.mapFieldHom φ r) =
      RatFunc.mapFieldHom φ (autonRatFuncDeriv D_K F_rhs r) := by
  have hpoly : ∀ p : K[X],
      primRatFuncDerivation D_L 0 (RatFunc.mapFieldHom φ (algebraMap K[X] (RatFunc K) p)) =
        RatFunc.mapFieldHom φ (primRatFuncDerivation D_K 0 (algebraMap K[X] (RatFunc K) p)) :=
    fun p ↦ by
      rw [RatFunc.mapFieldHom_algebraMap, primRatFuncDerivation_algebraMap,
        primRatFuncDerivation_algebraMap, RatFunc.mapFieldHom_algebraMap]
      congr 1; ext n; simp [hKL]
  have hprim : primRatFuncDerivation D_L 0 (RatFunc.mapFieldHom φ r) =
      RatFunc.mapFieldHom φ (primRatFuncDerivation D_K 0 r) := by
    conv_lhs => rw [← r.num_div_denom]
    conv_rhs => rw [← r.num_div_denom]
    simp only [map_div₀, Derivation.leibniz_div, hpoly, smul_eq_mul, map_mul, map_sub, map_pow,
      map_inv₀]
  rw [autonRatFuncDeriv_apply, autonRatFuncDeriv_apply, map_add, map_mul, hprim,
    RatFunc.deriv_mapFieldHom]

/-- Action of `autonRatFuncDeriv D_K F_rhs` on rational functions whose coefficients lie in the
kernel of `D_K`. -/
theorem autonRatFuncDeriv_of_const_coeffs {C K : Type*} [Field C] [Field K]
    (φ : C →+* K) {c₀ : Type*} [CommRing c₀] [Algebra c₀ K]
    (D_K : Derivation c₀ K K) (hφ : ∀ a : C, D_K (φ a) = 0) (F_rhs : RatFunc K) (u : RatFunc C) :
    autonRatFuncDeriv D_K F_rhs (RatFunc.mapFieldHom φ u) =
      F_rhs * RatFunc.mapFieldHom φ (RatFunc.deriv u) := by
  have hprim : primRatFuncDerivation D_K 0 (RatFunc.mapFieldHom φ u) = 0 := by
    have hpoly : ∀ p : C[X],
        primRatFuncDerivation D_K 0 (algebraMap K[X] (RatFunc K) (p.map φ)) = 0 := fun p ↦ by
      rw [primRatFuncDerivation_algebraMap]
      rw [show primPolyDerivation D_K 0 (p.map φ) = 0 by ext n; simp [hφ], map_zero]
    conv_lhs => rw [← u.num_div_denom]
    rw [map_div₀, RatFunc.mapFieldHom_algebraMap, RatFunc.mapFieldHom_algebraMap,
      Derivation.leibniz_div, hpoly, hpoly]
    simp
  rw [autonRatFuncDeriv_apply, hprim, zero_add, RatFunc.deriv_mapFieldHom]

/-- Canonical `M`-algebra evaluation embedding `RatFunc M →ₐ[M] E` at an `M`-transcendental
element `x : E`. -/
def evalTranscendentalHom {M E : Type*} [Field M] [Field E] [Algebra M E]
    {x : E} (hx : Transcendental M x) : RatFunc M →ₐ[M] E :=
  M⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom

/-- Definitional unfolding of `evalTranscendentalHom`. -/
theorem evalTranscendentalHom_def {M E : Type*} [Field M] [Field E] [Algebra M E]
    {x : E} (hx : Transcendental M x) :
    evalTranscendentalHom hx =
      M⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom := rfl

/-- Evaluation of `evalTranscendentalHom hx` on `algebraMap M[X] (RatFunc M) p`. -/
theorem evalTranscendentalHom_algebraMap {M E : Type*} [Field M] [Field E] [Algebra M E]
    {x : E} (hx : Transcendental M x) (p : M[X]) :
    evalTranscendentalHom hx (algebraMap M[X] (RatFunc M) p) = Polynomial.aeval x p := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algHom_apply]
  simp [evalTranscendentalHom_def, RatFunc.algEquivOfTranscendental_X]

/-- Ratio evaluation formula `evalTranscendentalHom hx r = r.num(x) / r.denom(x)`. -/
theorem evalTranscendentalHom_eq_div {M E : Type*} [Field M] [Field E] [Algebra M E]
    {x : E} (hx : Transcendental M x) (r : RatFunc M) :
    evalTranscendentalHom hx r = Polynomial.aeval x r.num / Polynomial.aeval x r.denom := by
  conv_lhs => rw [← r.num_div_denom]
  rw [map_div₀, evalTranscendentalHom_algebraMap, evalTranscendentalHom_algebraMap]

/-- Evaluation of `RatFunc.mapFieldHom (algebraMap C M) f` along `evalTranscendentalHom hx`. -/
theorem evalTranscendentalHom_mapFieldHom {C M E : Type*} [Field C] [Field M] [Field E]
    [Algebra C M] [Algebra C E] [Algebra M E] [IsScalarTower C M E]
    {x : E} (hx : Transcendental M x) (f : RatFunc C) :
    evalTranscendentalHom hx (RatFunc.mapFieldHom (algebraMap C M) f) =
      Polynomial.aeval x f.num / Polynomial.aeval x f.denom := by
  rw [evalTranscendentalHom_eq_div, RatFunc.num_mapFieldHom, RatFunc.denom_mapFieldHom,
    Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap]

/-- Compatibility of `evalTranscendentalHom hx` with `autonRatFuncDeriv D_M F_rhs` whenever
`D_E x = evalTranscendentalHom hx F_rhs`. -/
theorem apply_evalTranscendentalHom {C M E : Type*} [CommRing C] [Field M] [Field E]
    [Algebra C M] [Algebra C E] [Algebra M E]
    {D_M : Derivation C M M} {D_E : Derivation C E E}
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {x : E} (hx : Transcendental M x) (F_rhs : RatFunc M)
    (hDx : D_E x = evalTranscendentalHom hx F_rhs) (r : RatFunc M) :
    D_E (evalTranscendentalHom hx r) =
      evalTranscendentalHom hx (autonRatFuncDeriv D_M F_rhs r) := by
  have hpoly : ∀ p : M[X],
      D_E (evalTranscendentalHom hx (algebraMap M[X] (RatFunc M) p)) =
        evalTranscendentalHom hx (autonRatFuncDeriv D_M F_rhs (algebraMap M[X] (RatFunc M) p)) :=
    fun p ↦ by
      rw [evalTranscendentalHom_algebraMap, apply_aeval_eq_polyMapCoeffs D_M D_E hME x p,
        autonRatFuncDeriv_apply, primRatFuncDerivation_algebraMap, RatFunc.deriv_algebraMap,
        map_add, map_mul, evalTranscendentalHom_algebraMap,
        evalTranscendentalHom_algebraMap, hDx,
        show primPolyDerivation D_M 0 p = D_M.polyMapCoeffs p by ext n; simp, mul_comm]
  conv_lhs => rw [← r.num_div_denom]
  conv_rhs => rw [← r.num_div_denom]
  simp only [map_div₀, Derivation.leibniz_div, hpoly, smul_eq_mul, map_mul, map_sub, map_pow,
    map_inv₀]

end AutonomousRatFuncDeriv

section LogDeriv

/-- Logarithmic derivative of a product of two nonzero elements. -/
theorem logDeriv_mul {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp [ha, hb]; ring

/-- Logarithmic derivative of a finite product of nonzero elements. -/
theorem logDeriv_prod {k F ι : Type*} [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) (S : Finset ι) (f : ι → F) (hf : ∀ i ∈ S, f i ≠ 0) :
    D (∏ i ∈ S, f i) / (∏ i ∈ S, f i) = ∑ i ∈ S, D (f i) / f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀,
      logDeriv_mul D (hf i₀ (Finset.mem_insert_self i₀ s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Logarithmic derivative of a natural-number power `a ^ n` (`a ≠ 0`). -/
theorem logDeriv_pow {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    (D : Derivation k F F) {a : F} (ha : a ≠ 0) (n : ℕ) :
    D (a ^ n) / (a ^ n) = (n : F) * (D a / a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, logDeriv_mul D (pow_ne_zero n ha) ha, ih]; push_cast; ring

/-- Logarithmic derivative of an integer power `a ^ n` (`a ≠ 0`). -/
theorem logDeriv_zpow {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    (D : Derivation k F F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) / (a ^ n) = (n : F) * (D a / a) := by
  cases n with
  | ofNat n => simpa using logDeriv_pow D ha n
  | negSucc n =>
    rw [zpow_negSucc, D.leibniz_inv, smul_eq_mul]
    have h1 : -(a ^ (n + 1))⁻¹ ^ 2 * D (a ^ (n + 1)) / (a ^ (n + 1))⁻¹ =
        -(D (a ^ (n + 1)) / a ^ (n + 1)) := by field_simp [pow_ne_zero (n + 1) ha]
    rw [h1, logDeriv_pow D ha (n + 1)]; push_cast; ring

end LogDeriv

section GenusZeroConstantSubfield

open TauCeti

/-- Induced ring homomorphism `D_M.constantSubfield →+* D_F.constantSubfield` for a differential
field extension `(M, D_M) ⊆ (F, D_F)`. -/
def constantSubfieldRingHom {C M F : Type*} [CommSemiring C] [Field M] [Field F]
    [Algebra C M] [Algebra C F] [Algebra M F] {D_M : Derivation C M M} {D_F : Derivation C F F}
    (hMF : ∀ a : M, D_F (algebraMap M F a) = algebraMap M F (D_M a)) :
    D_M.constantSubfield →+* D_F.constantSubfield where
  toFun c := ⟨algebraMap M F c.val, mem_constantSubfield_iff.mpr <| by
    rw [hMF, mem_constantSubfield_iff.mp c.property, map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Algebra structure on `D_F.constantSubfield` over `D_M.constantSubfield` induced by
`constantSubfieldRingHom hMF` (marked `@[instance_reducible]` rather than a global instance). -/
@[instance_reducible]
def constantSubfieldAlgebra {C M F : Type*} [CommSemiring C] [Field M] [Field F]
    [Algebra C M] [Algebra C F] [Algebra M F] {D_M : Derivation C M M} {D_F : Derivation C F F}
    (hMF : ∀ a : M, D_F (algebraMap M F a) = algebraMap M F (D_M a)) :
    Algebra D_M.constantSubfield D_F.constantSubfield :=
  (constantSubfieldRingHom hMF).toAlgebra

/-- The intermediate field `IntermediateField.adjoin M S` is closed under `D_F` whenever `D_F`
extends `D_M` and maps `S` into `IntermediateField.adjoin M S`. -/
theorem isDifferentialIntermediateField_adjoin {k M F : Type*} [CommRing k] [Field M] [Field F]
    [Algebra k M] [Algebra k F] [Algebra M F] {D_M : Derivation k M M} {D_F : Derivation k F F}
    (hMF : ∀ a : M, D_F (algebraMap M F a) = algebraMap M F (D_M a)) (S : Set F)
    (hS : ∀ u ∈ S, D_F u ∈ IntermediateField.adjoin M S) :
    (IntermediateField.adjoin M S).IsDifferentialIntermediateField D_F := by
  let K := IntermediateField.adjoin M S
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem u hu => exact hS u hu
  | algebraMap a => rw [hMF a]; exact K.algebraMap_mem (D_M a)
  | add _ _ _ _ hu hv => rw [map_add]; exact K.add_mem hu hv
  | inv u huK hu =>
    rw [D_F.leibniz_inv, smul_eq_mul]
    exact K.mul_mem (K.neg_mem (pow_mem (K.inv_mem huK) 2)) hu
  | mul _ _ huK hvK hu hv =>
    rw [D_F.leibniz, smul_eq_mul, smul_eq_mul]
    exact K.add_mem (K.mul_mem huK hv) (K.mul_mem hvK hu)

/-- Genus-zero constant-subfield rationality: if `(M, D_M) ⊆ (F, D_F)` is a differential field
extension with `M` algebraically closed of characteristic zero, `F ≃ₐ[M] RatFunc M`, and
`F = M(C_F)`, then `D_F.constantSubfield ≃ₐ[D_M.constantSubfield] RatFunc D_M.constantSubfield`. -/
theorem constantSubfield_algEquiv_ratFunc_of_adjoin_eq_top
    {C M F : Type*} [CommSemiring C] [Field M] [CharZero M] [IsAlgClosed M]
    [Field F] [Algebra C M] [Algebra C F] [Algebra M F]
    {D_M : Derivation C M M} {D_F : Derivation C F F}
    (hMF : ∀ a : M, D_F (algebraMap M F a) = algebraMap M F (D_M a))
    (hadj : IntermediateField.adjoin M (D_F.constantSubfield : Set F) = ⊤)
    (eF : F ≃ₐ[M] RatFunc M) :
    let _ := constantSubfieldAlgebra hMF
    Nonempty (D_F.constantSubfield ≃ₐ[D_M.constantSubfield] RatFunc D_M.constantSubfield) := by
  classical
  let CM := D_M.constantSubfield
  let KF := D_F.constantSubfield
  let _ : Algebra CM KF := constantSubfieldAlgebra hMF
  have _ : IsScalarTower CM KF F := ⟨fun c k x ↦ by
    change (constantSubfieldRingHom hMF c * k).val * x = c.val • (k.val * x)
    rw [Subfield.coe_mul, Algebra.smul_def, ← mul_assoc]; rfl⟩
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap M F).injective
  have _ : IsAlgClosed CM := isAlgClosed_constantSubfield D_M
  let bKF := Module.Basis.ofVectorSpace CM KF
  have hli_KF : LinearIndependent M (algebraMap KF F ∘ bKF) := by
    refine linearIndependent_constants_of_extends hMF
      (c := fun i ↦ ⟨(bKF i).val,
        mem_constantSubring_iff.mpr (mem_constantSubfield_iff.mp (bKF i).property)⟩) ?_
    let _ : Algebra CM D_F.constantSubring := constantAlgebra hMF
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦
      linearIndependent_iff'.mp bKF.linearIndependent s g (Subtype.ext ?_) i hi
    have hval := congrArg Subtype.val hg; push_cast at hval ⊢
    exact (Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl).trans hval
  have hdisj_KF : (IsScalarTower.toAlgHom CM M F).fieldRange.LinearDisjoint KF := by
    have hsymm : (IsScalarTower.toAlgHom CM KF F).fieldRange.LinearDisjoint
        (IsScalarTower.toAlgHom CM M F).fieldRange := by
      refine IntermediateField.LinearDisjoint.of_basis_left
        (bKF.map (IsScalarTower.toAlgHom CM KF F).equivFieldRange.toLinearEquiv) ?_
      rw [linearIndependent_iff'] at hli_KF ⊢; intro s g hg i hi
      apply (IsScalarTower.toAlgHom CM M F).equivFieldRange.symm.injective; rw [map_zero]
      refine hli_KF s (fun j ↦ (IsScalarTower.toAlgHom CM M F).equivFieldRange.symm (g j)) ?_ i hi
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
      simp only [Function.comp_apply, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
        Algebra.smul_def]
      exact congrArg (· * (bKF j : F)) <| congrArg Subtype.val
        ((IsScalarTower.toAlgHom CM M F).equivFieldRange.apply_symm_apply (g j))
    rw [IntermediateField.linearDisjoint_iff]
    rw [IntermediateField.linearDisjoint_iff'] at hsymm
    simpa [AlgHom.fieldRange_toSubalgebra] using hsymm.symm
  have hdisj : (IsScalarTower.toAlgHom CM M F).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom CM KF F).fieldRange := by
    rw [IntermediateField.linearDisjoint_iff']
    rw [IntermediateField.linearDisjoint_iff] at hdisj_KF
    simpa [AlgHom.fieldRange_toSubalgebra] using hdisj_KF
  obtain ⟨w₀, hw₀_notMem⟩ : ∃ w₀ : KF, (w₀ : F) ∉ Set.range (algebraMap M F) := by
    by_contra! hall
    have hbot : IntermediateField.adjoin M (KF : Set F) = ⊥ := eq_bot_iff.mpr
      (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ IntermediateField.mem_bot.mpr (hall ⟨x, hx⟩))
    obtain ⟨m, hm⟩ := IntermediateField.mem_bot.mp
      ((hadj.symm.trans hbot) ▸ (IntermediateField.mem_top : eF.symm RatFunc.X ∈ ⊤))
    have hX := congrArg eF hm
    rw [AlgEquiv.apply_symm_apply, eF.commutes, RatFunc.algebraMap_eq_C] at hX
    exact RatFunc.transcendental_X (K := M) (hX ▸ isAlgebraic_algebraMap m)
  have hw₀_tr_M : Transcendental M (w₀ : F) := by
    have htr := RatFunc.transcendental_of_ne_C (eF (w₀ : F)) fun ⟨m, hm⟩ ↦ hw₀_notMem
      ⟨m, eF.injective (by rw [eF.commutes, RatFunc.algebraMap_eq_C, hm])⟩
    exact fun ⟨p, hp0, hp⟩ ↦ htr ⟨p, hp0,
      (Polynomial.aeval_algHom_apply eF.toAlgHom (w₀ : F) p).trans (by rw [hp, map_zero])⟩
  have hw₀_tr : Transcendental CM w₀ := fun ⟨p, hp0, hp⟩ ↦
    hw₀_tr_M ⟨p.map (algebraMap CM M), Polynomial.map_ne_zero hp0, by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom CM KF F) w₀ p).trans
        (by rw [hp, map_zero])⟩
  have hF_ff : IsFunctionField M F :=
    gonality_pos_iff.mp (by rw [eF.gonality_eq, gonality_ratFunc]; exact Nat.one_pos)
  have _ : FiniteDimensional M⟮algebraMap KF F w₀⟯ F := hF_ff.finiteDimensional_adjoin hw₀_tr_M
  have _ : FiniteDimensional CM⟮w₀⟯ KF := by
    let b := Module.Basis.ofVectorSpace CM⟮w₀⟯ KF
    have hli := hdisj_KF.linearIndependent_adjoin_algebraMap_comp CM⟮w₀⟯ b.linearIndependent
    have _ : FiniteDimensional
        (IntermediateField.adjoin M (Set.range (algebraMap CM⟮w₀⟯ F))) F := by
      rw [IntermediateField.range_algebraMap_adjoin_simple, IntermediateField.adjoin_adjoin_right]
      exact inferInstance
    have _ : Finite (Module.Basis.ofVectorSpaceIndex CM⟮w₀⟯ KF) := hli.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  have hKF_ff : IsFunctionField CM KF := .of_finiteDimensional_adjoin hw₀_tr
  have hcomp_top : constantCompositum KF M F = ⊤ :=
    (constantCompositum_eq_top_iff_adjoin_range_eq_top KF M F).mpr <| by
      rwa [show Set.range (algebraMap KF F) = (KF : Set F) from
        Set.ext fun z ↦ ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.property, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩]
  let _ : Algebra M (constantCompositum KF M F) := constantCompositumAlgebra KF M F
  let e_comp_F : constantCompositum KF M F ≃ₐ[M] F :=
    AlgEquiv.ofCommutes
      ((IntermediateField.equivOfEq hcomp_top).trans IntermediateField.topEquiv).toRingEquiv
      (fun _ ↦ rfl)
  obtain ⟨P₀⟩ := Place.nonempty hKF_ff
  exact nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one hKF_ff
    (hKF_ff.genus_eq_zero_of_constantCompositum_algEquiv_ratFunc hdisj (e_comp_F.trans eF))
    ⟨AlgebraicGeometry.WeilDivisor.ofPoint P₀, by
      simp [Divisor.degree_ofPoint, P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hKF_ff]⟩

end GenusZeroConstantSubfield

end Derivation

module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Spectral Binet Operators and Recurrence Derivatives

This module develops the distinct-root Binet representation of linear recurrence sequences and the
associated spectral Binet operators, recurrence derivatives, product rules, Leibniz defects,
quotient rules, and Ward-regime local nilpotence on polynomial, Laurent-polynomial, and rational
function algebras.

## Main declarations

* `LinearRecurrence.binetSeq`, `LinearRecurrence.vandermonde_transpose_mulVec_binetCoeff`,
  `LinearRecurrence.isUnit_det_vandermonde_transpose_iff_forall_lt`,
  `LinearRecurrence.isUnit_det_vandermonde_transpose_iff`,
  `LinearRecurrence.binetCoeff_eq_inv_vandermonde_transpose_mulVec`,
  `LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod`,
  `LinearRecurrence.isSolution_iff_exists_binetSeq`,
  `LinearRecurrence.charPoly_eval_zero_eq_neg_coeffs_zero`: distinct-root Binet representation and
  Vandermonde recovery of Binet coefficients.
* `LinearRecurrence.polyDilation`, `LinearRecurrence.toLaurent_polyDilation`,
  `LinearRecurrence.ratFuncDilation`: dilation endomorphisms on polynomials and rational functions.
* `LinearRecurrence.spectralBinetOp`, `LinearRecurrence.spectralRecurrenceDeriv`,
  `LinearRecurrence.spectralIncrement`, `LinearRecurrence.residualChannels`,
  `LinearRecurrence.leibnizDefect`, `LinearRecurrence.spectralBilinForm`,
  `LinearRecurrence.spectralRecurrenceDeriv_mul`, `LinearRecurrence.leibnizDefect_eq`,
  `LinearRecurrence.leibnizDefect_eq_zero_iff`, `LinearRecurrence.two_term_leibniz_iff`,
  `LinearRecurrence.leibnizDefect_eq_mul_spectralBilinForm`,
  `LinearRecurrence.spectralRecurrenceDeriv_mul_eq_of_mul_eq`,
  `LinearRecurrence.spectralRecurrenceDeriv_of_mul_eq`,
  `LinearRecurrence.spectralRecurrenceDeriv_of_mul_eq_of_leibnizDefect_eq_zero`,
  `LinearRecurrence.spectralRecurrenceDeriv_div`,
  `LinearRecurrence.spectralRecurrenceDeriv_div_of_leibnizDefect_eq_zero`: abstract spectral
  operator calculus, product rule, zero-defect criterion, and quotient rule.
* `LinearRecurrence.polyBinetOp`, `LinearRecurrence.polyRecurrenceDeriv`,
  `LinearRecurrence.laurentBinetOp`, `LinearRecurrence.laurentRecurrenceDeriv`,
  `LinearRecurrence.laurentRecurrenceDeriv_pow_T_nat`, `LinearRecurrence.ward_tfae`,
  `LinearRecurrence.wardPolyDeriv`, `LinearRecurrence.exists_wardPolyDeriv_pow_eq_zero`,
  `LinearRecurrence.ratFuncBinetOp`, `LinearRecurrence.ratFuncRecurrenceDeriv`,
  `LinearRecurrence.binetSeq_add`: polynomial, Laurent, and rational instantiations, iteration,
  Ward local nilpotence, and monomial addition identity.

## Source correspondence

* `thm:binet-vandermonde`: `LinearRecurrence.vandermonde_transpose_mulVec_binetCoeff`,
  `LinearRecurrence.isUnit_det_vandermonde_transpose_iff_forall_lt`,
  `LinearRecurrence.isUnit_det_vandermonde_transpose_iff`,
  `LinearRecurrence.binetCoeff_eq_inv_vandermonde_transpose_mulVec`,
  `LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod`,
  `LinearRecurrence.isSolution_iff_exists_binetSeq`
* `def:spectral-binet-operator`: `LinearRecurrence.polyDilation`,
  `LinearRecurrence.ratFuncDilation`, `LinearRecurrence.spectralBinetOp`,
  `LinearRecurrence.spectralRecurrenceDeriv`, `LinearRecurrence.polyBinetOp`,
  `LinearRecurrence.polyRecurrenceDeriv`, `LinearRecurrence.laurentBinetOp`,
  `LinearRecurrence.laurentRecurrenceDeriv`, `LinearRecurrence.ratFuncBinetOp`,
  `LinearRecurrence.ratFuncRecurrenceDeriv`
* `thm:spectral-product-rule`: `LinearRecurrence.spectralIncrement`,
  `LinearRecurrence.residualChannels`, `LinearRecurrence.spectralRecurrenceDeriv_mul`,
  `LinearRecurrence.binetSeq_add`
* `thm:leibniz-defect-criterion`: `LinearRecurrence.leibnizDefect`,
  `LinearRecurrence.leibnizDefect_eq`, `LinearRecurrence.leibnizDefect_eq_zero_iff`,
  `LinearRecurrence.two_term_leibniz_iff`, `LinearRecurrence.spectralBilinForm`,
  `LinearRecurrence.leibnizDefect_eq_mul_spectralBilinForm`,
  `LinearRecurrence.leibnizDefect_eq_zero_iff_spectralBilinForm`
* `thm:spectral-quotient-rule`: `LinearRecurrence.spectralRecurrenceDeriv_mul_eq_of_mul_eq`,
  `LinearRecurrence.spectralRecurrenceDeriv_of_mul_eq`,
  `LinearRecurrence.spectralRecurrenceDeriv_of_mul_eq_of_leibnizDefect_eq_zero`,
  `LinearRecurrence.spectralRecurrenceDeriv_div`,
  `LinearRecurrence.spectralRecurrenceDeriv_div_of_leibnizDefect_eq_zero`
* `thm:ward-local-nilpotence`: `LinearRecurrence.laurentRecurrenceDeriv_pow_T_nat`,
  `LinearRecurrence.ward_tfae`, `LinearRecurrence.wardPolyDeriv`,
  `LinearRecurrence.toLaurent_wardPolyDeriv`, `LinearRecurrence.wardPolyDeriv_pow_X_pow`,
  `LinearRecurrence.wardPolyDeriv_pow_eq_zero_of_degree_le`,
  `LinearRecurrence.exists_wardPolyDeriv_pow_eq_zero`

## References

* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped LaurentPolynomial Matrix

namespace LinearRecurrence

/-! ### 1. Distinct-Root Binet Representation & Vandermonde Recovery -/

section BinetCommSemiring

variable {R : Type*} [CommSemiring R]

/-- The exponential-sum (Binet) sequence `n ↦ ∑ j, A j * lam j ^ n` determined by Binet
coefficients `A : Fin k → R` and characteristic roots `lam : Fin k → R`. -/
def binetSeq {k : ℕ} (A lam : Fin k → R) (n : ℕ) : R :=
  ∑ j : Fin k, A j * lam j ^ n

/-- Defining formula for `LinearRecurrence.binetSeq`. -/
theorem binetSeq_def {k : ℕ} (A lam : Fin k → R) (n : ℕ) :
    binetSeq A lam n = ∑ j : Fin k, A j * lam j ^ n := by rfl

/-- Evaluation of `LinearRecurrence.binetSeq` at `n : ℕ`. -/
@[simp, grind =]
theorem binetSeq_apply {k : ℕ} (A lam : Fin k → R) (n : ℕ) :
    binetSeq A lam n = ∑ j : Fin k, A j * lam j ^ n := by rfl

/-- The initial value `binetSeq A lam 0` equals `∑ j, A j`. -/
theorem binetSeq_zero {k : ℕ} (A lam : Fin k → R) :
    binetSeq A lam 0 = ∑ j : Fin k, A j := by simp

end BinetCommSemiring

section BinetCommRing

variable {R : Type*} [CommRing R]

/-- Every Binet linear combination of roots of `E.charPoly` is a solution of `E`. -/
theorem isSolution_binetSeq {k : ℕ} {E : LinearRecurrence R} {A lam : Fin k → R}
    (hroots : ∀ j : Fin k, E.charPoly.IsRoot (lam j)) : E.IsSolution (binetSeq A lam) := by
  have hmem : binetSeq A lam ∈ E.solSpace := by
    have hsum : binetSeq A lam = ∑ j : Fin k, A j • (fun n : ℕ ↦ lam j ^ n) := by
      ext n; simp [Finset.sum_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact (E.is_sol_iff_mem_solSpace _).mp ((E.geom_sol_iff_root_charPoly (lam j)).mpr (hroots j))
  exact (E.is_sol_iff_mem_solSpace _).mpr hmem

/-- Multiplying `(Matrix.vandermonde lam)ᵀ` by `A` gives the first `k` terms of `binetSeq A lam`. -/
theorem vandermonde_transpose_mulVec_binetCoeff {k : ℕ} (A lam : Fin k → R) :
    (Matrix.vandermonde lam)ᵀ.mulVec A = fun i : Fin k ↦ binetSeq A lam i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    binetSeq_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- If `E.charPoly.eval 0 ≠ 0`, then every root of `E.charPoly` is nonzero. -/
theorem root_ne_zero_of_charPoly_eval_zero_ne_zero {E : LinearRecurrence R} {r : R}
    (h0 : E.charPoly.eval 0 ≠ 0) (hr : E.charPoly.IsRoot r) : r ≠ 0 := by
  rintro rfl; exact h0 hr.eq_zero

/-- When `0 < E.order`, evaluating `E.charPoly` at `0` equals `-E.coeffs ⟨0, h⟩`. -/
theorem charPoly_eval_zero_eq_neg_coeffs_zero {E : LinearRecurrence R} (h : 0 < E.order) :
    E.charPoly.eval 0 = -E.coeffs ⟨0, h⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, charPoly_coeff_zero_of_order_pos h]

/-- Over any commutative ring `R`, `(Matrix.vandermonde lam)ᵀ.det` is a unit if and only if
`lam j - lam i` is a unit for every `i < j`. -/
theorem isUnit_det_vandermonde_transpose_iff_forall_lt {k : ℕ} {lam : Fin k → R} :
    IsUnit (Matrix.vandermonde lam)ᵀ.det ↔
      ∀ i j : Fin k, i < j → IsUnit (lam j - lam i) := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
  simp only [IsUnit.prod_iff, Finset.mem_Ioi]

end BinetCommRing

section BinetField

variable {K : Type*} [Field K]

/-- Over a field, `(Matrix.vandermonde lam)ᵀ.det` is a unit iff `lam` is injective. -/
theorem isUnit_det_vandermonde_transpose_iff {k : ℕ} {lam : Fin k → K} :
    IsUnit (Matrix.vandermonde lam)ᵀ.det ↔ Function.Injective lam := by
  rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]

/-- Over a field, when `lam` is injective, the Binet coefficients `A` are recovered from the first
`k` terms of `binetSeq A lam` via the inverse transposed Vandermonde matrix. -/
theorem binetCoeff_eq_inv_vandermonde_transpose_mulVec {k : ℕ} (A : Fin k → K)
    {lam : Fin k → K} (hlam : Function.Injective lam) :
    A = ((Matrix.vandermonde lam)ᵀ)⁻¹.mulVec (fun i : Fin k ↦ binetSeq A lam i) := by
  have hunit := isUnit_det_vandermonde_transpose_iff.mpr hlam
  rw [← vandermonde_transpose_mulVec_binetCoeff A lam, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- **Distinct-root Binet representation theorem.** If `E.charPoly = ∏ j, (X - C (lam j))` with
`lam` injective over a field `K`, then every solution `u` of `E` has unique Binet coefficients `A`
satisfying `u n = binetSeq A lam n` for all `n`. -/
theorem existsUnique_binetCoeff_of_charPoly_eq_prod {E : LinearRecurrence K}
    {lam : Fin E.order → K} (hlam : Function.Injective lam)
    (hchar : E.charPoly = ∏ j : Fin E.order, (X - C (lam j)))
    {u : ℕ → K} (hu : E.IsSolution u) :
    ∃! A : Fin E.order → K, ∀ n : ℕ, u n = binetSeq A lam n := by
  have hroots : ∀ j : Fin E.order, E.charPoly.IsRoot (lam j) := fun j ↦ by
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hunit := isUnit_det_vandermonde_transpose_iff.mpr hlam
  let A₀ : Fin E.order → K := ((Matrix.vandermonde lam)ᵀ)⁻¹.mulVec (fun i : Fin E.order ↦ u i)
  refine ⟨A₀, ?_, fun A hA ↦ ?_⟩
  · have hsol : E.IsSolution (binetSeq A₀ lam) := isSolution_binetSeq hroots
    have hinit : (fun i : Fin E.order ↦ binetSeq A₀ lam i) = fun i : Fin E.order ↦ u i := by
      rw [← vandermonde_transpose_mulVec_binetCoeff A₀ lam]
      dsimp only [A₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun ((E.eq_iff_eqOn_range_order u (binetSeq A₀ lam) hu hsol).mpr fun n hn ↦
      (congrFun hinit ⟨n, Finset.mem_range.mp hn⟩).symm)
  · rw [binetCoeff_eq_inv_vandermonde_transpose_mulVec A hlam]
    exact congrArg _ (funext fun i ↦ (hA i).symm)

/-- Under the distinct-root factorization `E.charPoly = ∏ j, (X - C (lam j))`, `u` solves `E` if
and only if `u` admits a Binet representation `u n = binetSeq A lam n`. -/
theorem isSolution_iff_exists_binetSeq {E : LinearRecurrence K} {lam : Fin E.order → K}
    (hlam : Function.Injective lam) (hchar : E.charPoly = ∏ j : Fin E.order, (X - C (lam j)))
    {u : ℕ → K} :
    E.IsSolution u ↔ ∃ A : Fin E.order → K, ∀ n : ℕ, u n = binetSeq A lam n := by
  have hroots : ∀ j : Fin E.order, E.charPoly.IsRoot (lam j) := fun j ↦ by
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  refine ⟨fun hu ↦ ?_, fun ⟨A, hA⟩ ↦ by rw [funext hA]; exact isSolution_binetSeq hroots⟩
  obtain ⟨A, hA, _⟩ := existsUnique_binetCoeff_of_charPoly_eq_prod hlam hchar hu
  exact ⟨A, hA⟩

end BinetField

/-! ### 2. Dilation Operators on Polynomials, Laurent Polynomials, and Rational Functions -/

section PolyDilation

variable {R : Type*} [CommSemiring R]

/-- The polynomial dilation algebra endomorphism `f(X) ↦ f(lam * X)` on `R[X]`. -/
noncomputable def polyDilation (lam : R) : R[X] →ₐ[R] R[X] :=
  Polynomial.aeval (Polynomial.C lam * Polynomial.X)

/-- Defining formula for `LinearRecurrence.polyDilation`. -/
theorem polyDilation_def (lam : R) :
    polyDilation lam = Polynomial.aeval (Polynomial.C lam * Polynomial.X) := by rfl

/-- Polynomial dilation fixes constant polynomials. -/
@[simp, grind =]
theorem polyDilation_C (lam r : R) : polyDilation lam (Polynomial.C r) = Polynomial.C r := by
  simp [polyDilation_def]

/-- Polynomial dilation maps `X` to `C lam * X`. -/
@[simp, grind =]
theorem polyDilation_X (lam : R) :
    polyDilation lam Polynomial.X = Polynomial.C lam * Polynomial.X := by
  simp [polyDilation_def]

/-- Polynomial dilation scales `X ^ n` by `lam ^ n`. -/
theorem polyDilation_X_pow (lam : R) (n : ℕ) :
    polyDilation lam (Polynomial.X ^ n) = Polynomial.C (lam ^ n) * Polynomial.X ^ n := by
  rw [map_pow, polyDilation_X, mul_pow, map_pow]

/-- Polynomial dilation scales `monomial n r` by `lam ^ n`. -/
@[simp]
theorem polyDilation_monomial (lam : R) (n : ℕ) (r : R) :
    polyDilation lam (Polynomial.monomial n r) = Polynomial.monomial n (r * lam ^ n) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, polyDilation_C, polyDilation_X_pow,
    ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial]

/-- Dilation by `1` is the identity algebra endomorphism on `R[X]`. -/
@[simp]
theorem polyDilation_one : polyDilation (1 : R) = AlgHom.id R R[X] := by ext; simp

/-- Composition of polynomial dilations multiplies the scaling factors. -/
theorem polyDilation_comp (lam mu : R) :
    (polyDilation lam).comp (polyDilation mu) = polyDilation (lam * mu) := by
  ext
  simp only [AlgHom.comp_apply, polyDilation_X, map_mul, polyDilation_C]
  rw [← mul_assoc, mul_comm (Polynomial.C mu) (Polynomial.C lam), ← map_mul]

/-- Compatibility of `polyDilation` with `LaurentPolynomial.rescale` along `toLaurent`. -/
theorem toLaurent_polyDilation (c : Rˣ) (f : R[X]) :
    Polynomial.toLaurent (polyDilation (c : R) f) =
      LaurentPolynomial.rescale R c (Polynomial.toLaurent f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [polyDilation_monomial, Polynomial.toLaurent_C_mul_T, map_mul,
      LaurentPolynomial.rescale_C, LaurentPolynomial.rescale_T, zpow_natCast,
      Units.val_pow_eq_pow_val]
    rw [← mul_assoc, ← map_mul]

end PolyDilation

section RatFuncDilation

variable {K : Type*} [Field K]

/-- Over a field, polynomial dilation by a nonzero scalar `lam` is injective. -/
theorem polyDilation_injective {lam : K} (hlam : lam ≠ 0) :
    Function.Injective (polyDilation lam) := by
  intro f g hfg
  have h1 : (polyDilation lam⁻¹).comp (polyDilation lam) = AlgHom.id K K[X] := by
    rw [polyDilation_comp, inv_mul_cancel₀ hlam, polyDilation_one]
  simpa only [← AlgHom.comp_apply, h1, AlgHom.id_apply] using congrArg (polyDilation lam⁻¹) hfg

/-- The rational function dilation endomorphism `f(X) ↦ f(lam * X)` on `RatFunc K` for `lam ≠ 0`. -/
noncomputable def ratFuncDilation {lam : K} (hlam : lam ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (polyDilation lam)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polyDilation_injective hlam))

/-- Defining formula for `LinearRecurrence.ratFuncDilation`. -/
theorem ratFuncDilation_def {lam : K} (hlam : lam ≠ 0) :
    ratFuncDilation hlam = RatFunc.mapAlgHom (polyDilation lam)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polyDilation_injective hlam)) := by
  rfl

/-- `ratFuncDilation` agrees with `polyDilation` on polynomial elements of `RatFunc K`. -/
theorem ratFuncDilation_algebraMap {lam : K} (hlam : lam ≠ 0) (p : K[X]) :
    ratFuncDilation hlam (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (polyDilation lam p) := by
  rw [ratFuncDilation_def, RatFunc.coe_mapAlgHom_eq_coe_map]
  simpa only [map_one, div_one] using RatFunc.map_apply_div (polyDilation lam)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polyDilation_injective hlam)) p 1

/-- Rational function dilation fixes constant rational functions. -/
@[simp]
theorem ratFuncDilation_C {lam : K} (hlam : lam ≠ 0) (c : K) :
    ratFuncDilation hlam (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, ratFuncDilation_algebraMap, polyDilation_C]

/-- Rational function dilation maps `RatFunc.X` to `RatFunc.C lam * RatFunc.X`. -/
@[simp]
theorem ratFuncDilation_X {lam : K} (hlam : lam ≠ 0) :
    ratFuncDilation hlam RatFunc.X = RatFunc.C lam * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncDilation_algebraMap, polyDilation_X, map_mul,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- Rational function dilation scales `RatFunc.X ^ n` by `lam ^ n`. -/
theorem ratFuncDilation_X_pow {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    ratFuncDilation hlam (RatFunc.X ^ n) = RatFunc.C (lam ^ n) * RatFunc.X ^ n := by
  rw [map_pow, ratFuncDilation_X, mul_pow, map_pow]

/-- Action of `ratFuncDilation` on a quotient of polynomials. -/
theorem ratFuncDilation_div {lam : K} (hlam : lam ≠ 0) (p q : K[X]) :
    ratFuncDilation hlam (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (polyDilation lam p) /
        algebraMap K[X] (RatFunc K) (polyDilation lam q) := by
  rw [map_div₀, ratFuncDilation_algebraMap, ratFuncDilation_algebraMap]

/-- Dilation by `1` on `RatFunc K` is the identity algebra endomorphism. -/
@[simp]
theorem ratFuncDilation_one :
    ratFuncDilation (one_ne_zero : (1 : K) ≠ 0) = AlgHom.id K (RatFunc K) := by
  ext f
  rw [← RatFunc.num_div_denom f, ratFuncDilation_div, polyDilation_one, AlgHom.id_apply,
    AlgHom.id_apply, AlgHom.id_apply]

/-- Composition of rational function dilations multiplies the scaling factors. -/
theorem ratFuncDilation_comp {lam mu : K} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    (ratFuncDilation hlam).comp (ratFuncDilation hmu) = ratFuncDilation (mul_ne_zero hlam hmu) := by
  ext f
  rw [AlgHom.comp_apply, ← RatFunc.num_div_denom f, ratFuncDilation_div, ratFuncDilation_div,
    ratFuncDilation_div, ← AlgHom.comp_apply, ← AlgHom.comp_apply, polyDilation_comp]

/-- Compatibility of `ratFuncDilation` with `LaurentPolynomial.rescale` under the canonical
embedding `TauCeti.laurentEval (Units.mk0 RatFunc.X RatFunc.X_ne_zero)`. -/
theorem ratFuncDilation_laurentEval (c : Kˣ) (p : K[T;T⁻¹]) :
    ratFuncDilation c.ne_zero
        (TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) p) =
      TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero)
        (LaurentPolynomial.rescale K c p) := by
  let ι : K[T;T⁻¹] →ₐ[K] RatFunc K :=
    TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero)
  let u : (RatFunc K)ˣ :=
    Units.map (ratFuncDilation c.ne_zero : RatFunc K →* RatFunc K)
      (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero)
  have h1 := TauCeti.laurentEval_unique u ((ratFuncDilation c.ne_zero).comp ι) (by simp [ι, u])
  have h2 := TauCeti.laurentEval_unique u (ι.comp (LaurentPolynomial.rescale K c)) (by
    simp only [AlgHom.comp_apply, LaurentPolynomial.rescale_T, zpow_one, map_mul, ι, u,
      AlgHom.apply_laurentPolynomial_C, TauCeti.laurentEval_T, Units.val_mk0, Units.coe_map,
      MonoidHom.coe_ofClass, ratFuncDilation_X, RatFunc.algebraMap_eq_C])
  exact DFunLike.congr_fun (h1.trans h2.symm) p

end RatFuncDilation

/-! ### 3. Abstract Spectral Binet Operator, Product Rule, Leibniz Defect & Quotient Rule -/

section ResidualChannels

/-- The finset of residual spectral channels `Finset.univ \ {r, s}` remaining after removing the
two reference indices `r` and `s`. -/
def residualChannels {k : ℕ} (r s : Fin k) : Finset (Fin k) :=
  (Finset.univ.erase r).erase s

/-- Defining formula for `LinearRecurrence.residualChannels`. -/
theorem residualChannels_def {k : ℕ} (r s : Fin k) :
    residualChannels r s = (Finset.univ.erase r).erase s := by rfl

/-- Membership characterization for `LinearRecurrence.residualChannels`. -/
@[simp, grind =]
theorem mem_residualChannels {k : ℕ} {r s j : Fin k} :
    j ∈ residualChannels r s ↔ j ≠ s ∧ j ≠ r := by simp [residualChannels_def]

/-- When `r ≠ s`, there are exactly `k - 2` residual spectral channels. -/
theorem card_residualChannels {k : ℕ} {r s : Fin k} (hrs : r ≠ s) :
    (residualChannels r s).card = k - 2 := by
  have hs : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
  rw [residualChannels_def, Finset.card_erase_of_mem hs,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  omega

/-- For `k = 2` and distinct indices `r ≠ s`, there are no residual channels. -/
theorem residualChannels_fin_two {r s : Fin 2} (hrs : r ≠ s) : residualChannels r s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_residualChannels] at hj
  fin_cases r <;> fin_cases s <;> fin_cases j <;> simp_all

/-- For `k = 3` and pairwise distinct indices `r, s, l`, the residual channel set is `{l}`. -/
theorem residualChannels_fin_three {r s l : Fin 3} (hrs : r ≠ s) (hrl : r ≠ l) (hsl : s ≠ l) :
    residualChannels r s = {l} := by
  ext j; rw [mem_residualChannels, Finset.mem_singleton]
  fin_cases r <;> fin_cases s <;> fin_cases l <;> fin_cases j <;> simp_all

/-- For `k = 4` and pairwise distinct indices `r, s, p, q`, the residual channel set is `{p, q}`. -/
theorem residualChannels_fin_four {r s p q : Fin 4} (hrs : r ≠ s) (hrp : r ≠ p) (hrq : r ≠ q)
    (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) : residualChannels r s = {p, q} := by
  ext j; rw [mem_residualChannels, Finset.mem_insert, Finset.mem_singleton]
  fin_cases r <;> fin_cases s <;> fin_cases p <;> fin_cases q <;> fin_cases j <;> simp_all

end ResidualChannels

section AbstractSpectral

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]

/-- The abstract spectral Binet operator `∑ j, A j • T j` built from weights `A : Fin k → R` and
`R`-algebra endomorphisms `T : Fin k → (E →ₐ[R] E)`. -/
def spectralBinetOp {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) : E →ₗ[R] E :=
  ∑ j : Fin k, A j • (T j).toLinearMap

/-- Defining formula for `LinearRecurrence.spectralBinetOp`. -/
theorem spectralBinetOp_def {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) :
    spectralBinetOp A T = ∑ j : Fin k, A j • (T j).toLinearMap := by rfl

/-- Evaluation of `LinearRecurrence.spectralBinetOp` at `f : E`. -/
@[simp, grind =]
theorem spectralBinetOp_apply {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (f : E) :
    spectralBinetOp A T f = ∑ j : Fin k, A j • T j f := by simp [spectralBinetOp_def]

/-- The abstract spectral recurrence derivative `f ↦ xInv * spectralBinetOp A T f`. -/
def spectralRecurrenceDeriv {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E) :
    E →ₗ[R] E :=
  (LinearMap.mulLeft R xInv).comp (spectralBinetOp A T)

/-- Defining formula for `LinearRecurrence.spectralRecurrenceDeriv`. -/
theorem spectralRecurrenceDeriv_def {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E))
    (xInv : E) :
    spectralRecurrenceDeriv A T xInv = (LinearMap.mulLeft R xInv).comp (spectralBinetOp A T) := by
  rfl

/-- Evaluation of `LinearRecurrence.spectralRecurrenceDeriv` at `f : E`. -/
@[simp, grind =]
theorem spectralRecurrenceDeriv_apply {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E))
    (xInv f : E) : spectralRecurrenceDeriv A T xInv f = xInv * ∑ j : Fin k, A j • T j f := by
  rw [spectralRecurrenceDeriv_def, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    spectralBinetOp_apply]

/-- The spectral increment operator `T j - T r` measuring channel `j` relative to `r`. -/
def spectralIncrement {k : ℕ} (T : Fin k → (E →ₐ[R] E)) (j r : Fin k) : E →ₗ[R] E :=
  (T j).toLinearMap - (T r).toLinearMap

/-- Defining formula for `LinearRecurrence.spectralIncrement`. -/
theorem spectralIncrement_def {k : ℕ} (T : Fin k → (E →ₐ[R] E)) (j r : Fin k) :
    spectralIncrement T j r = (T j).toLinearMap - (T r).toLinearMap := by rfl

/-- Evaluation of `LinearRecurrence.spectralIncrement` at `f : E`. -/
@[simp, grind =]
theorem spectralIncrement_apply {k : ℕ} (T : Fin k → (E →ₐ[R] E)) (j r : Fin k) (f : E) :
    spectralIncrement T j r f = T j f - T r f := by rfl

/-- A spectral increment relative to its own channel vanishes identically. -/
@[simp]
theorem spectralIncrement_self {k : ℕ} (T : Fin k → (E →ₐ[R] E)) (r : Fin k) :
    spectralIncrement T r r = 0 := by ext f; simp

/-- The `(r, s)`-Leibniz defect measuring the failure of `spectralRecurrenceDeriv A T xInv` to
satisfy the two-term `(T r, T s)`-twisted Leibniz rule on `(f, g)`. -/
def leibnizDefect {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) : E :=
  spectralRecurrenceDeriv A T xInv (f * g) -
    T r f * spectralRecurrenceDeriv A T xInv g -
    T s g * spectralRecurrenceDeriv A T xInv f

/-- Defining formula for `LinearRecurrence.leibnizDefect`. -/
theorem leibnizDefect_def {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g =
      spectralRecurrenceDeriv A T xInv (f * g) - T r f * spectralRecurrenceDeriv A T xInv g -
        T s g * spectralRecurrenceDeriv A T xInv f := by rfl

/-- **General spectral product rule.** For any reference channels `r, s : Fin k`, the recurrence
derivative of `f * g` splits into two first-order twisted Leibniz terms, a residual interaction
sum over `residualChannels r s`, and an initial-value term weighted by `∑ j, A j`. -/
theorem spectralRecurrenceDeriv_mul {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g +
        T s g * spectralRecurrenceDeriv A T xInv f +
        xInv * ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) -
        (∑ j : Fin k, A j) • (xInv * (T r f * T s g)) := by
  have hsum_univ :
      ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) =
        ∑ j : Fin k, A j • (spectralIncrement T j r f * spectralIncrement T j s g) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_residualChannels, not_and_or, Classical.not_not, Classical.not_not] at hj
    rcases hj with rfl | rfl <;> simp
  rw [hsum_univ]
  have hexpand :
      ∑ j : Fin k, A j • (spectralIncrement T j r f * spectralIncrement T j s g) =
        (∑ j : Fin k, A j • (T j f * T j g)) - T s g * (∑ j : Fin k, A j • T j f) -
          T r f * (∑ j : Fin k, A j • T j g) + (∑ j : Fin k, A j) • (T r f * T s g) := by
    calc
      ∑ j : Fin k, A j • (spectralIncrement T j r f * spectralIncrement T j s g)
          = ∑ j : Fin k, (A j • (T j f * T j g) - T s g * (A j • T j f) -
              T r f * (A j • T j g) + A j • (T r f * T s g)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [spectralIncrement_apply, Algebra.smul_def]; ring
      _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
              Finset.sum_smul]
  rw [hexpand]
  simp only [spectralRecurrenceDeriv_apply, map_mul, Algebra.smul_def]
  ring

/-- Explicit formula for the `(r, s)`-Leibniz defect for any `r, s : Fin k`. -/
theorem leibnizDefect_eq {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g =
      xInv * ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) -
        (∑ j : Fin k, A j) • (xInv * (T r f * T s g)) := by
  rw [leibnizDefect_def, spectralRecurrenceDeriv_mul A T xInv r s f g]; ring

/-- **General zero-defect criterion.** When `IsLeftRegular xInv`, the `(r, s)`-Leibniz defect
vanishes iff the residual interaction sum equals `(∑ j, A j) • (T r f * T s g)`. -/
theorem leibnizDefect_eq_zero_iff {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) {xInv : E}
    (hx : IsLeftRegular xInv) (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g = 0 ↔
      ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) =
        (∑ j : Fin k, A j) • (T r f * T s g) := by
  rw [leibnizDefect_eq A T xInv r s f g, sub_eq_zero, ← mul_smul_comm]
  exact ⟨fun h ↦ hx h, fun h ↦ congrArg (xInv * ·) h⟩

/-- When `xInv` is not a left zero-divisor (`IsLeftRegular xInv`), the two-term `(T r, T s)`-Leibniz
identity holds on `(f, g)` iff the residual interaction sum equals `(∑ j, A j) • (T r f * T s g)`.
-/
theorem two_term_leibniz_iff {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) {xInv : E}
    (hx : IsLeftRegular xInv) (r s : Fin k) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
        T r f * spectralRecurrenceDeriv A T xInv g +
          T s g * spectralRecurrenceDeriv A T xInv f ↔
      ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) =
        (∑ j : Fin k, A j) • (T r f * T s g) := by
  rw [← leibnizDefect_eq_zero_iff A T hx r s f g, leibnizDefect_def, sub_sub, sub_eq_zero]

/-- **Ward product rule.** Under `∑ j, A j = 0`, the initial-value term vanishes. -/
theorem spectralRecurrenceDeriv_mul_of_sum_eq_zero {k : ℕ} {A : Fin k → R}
    (hA : ∑ j : Fin k, A j = 0) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g + T s g * spectralRecurrenceDeriv A T xInv f +
        xInv * ∑ j ∈ residualChannels r s,
          A j • (spectralIncrement T j r f * spectralIncrement T j s g) := by
  rw [spectralRecurrenceDeriv_mul A T xInv r s f g, hA, zero_smul, sub_zero]

/-- In the Ward regime `∑ j, A j = 0`, the Leibniz defect is purely the residual interaction. -/
theorem leibnizDefect_eq_of_sum_eq_zero {k : ℕ} {A : Fin k → R} (hA : ∑ j : Fin k, A j = 0)
    (T : Fin k → (E →ₐ[R] E)) (xInv : E) (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g =
      xInv * ∑ j ∈ residualChannels r s,
        A j • (spectralIncrement T j r f * spectralIncrement T j s g) := by
  rw [leibnizDefect_eq A T xInv r s f g, hA, zero_smul, sub_zero]

/-- **Ward zero-defect criterion.** When `IsLeftRegular xInv` and `∑ j, A j = 0`, the defect
vanishes iff the residual spectral interaction sum vanishes. -/
theorem leibnizDefect_eq_zero_iff_of_sum_eq_zero {k : ℕ} {A : Fin k → R}
    (hA : ∑ j : Fin k, A j = 0) (T : Fin k → (E →ₐ[R] E)) {xInv : E} (hx : IsLeftRegular xInv)
    (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g = 0 ↔
      ∑ j ∈ residualChannels r s,
        A j • (spectralIncrement T j r f * spectralIncrement T j s g) = 0 := by
  rw [leibnizDefect_eq_zero_iff A T hx r s f g, hA, zero_smul]

/-- **Second-order spectral product rule.** For `k = 2` and `r ≠ s`, no residual channels remain. -/
theorem spectralRecurrenceDeriv_mul_fin_two (A : Fin 2 → R) (T : Fin 2 → (E →ₐ[R] E)) (xInv : E)
    {r s : Fin 2} (hrs : r ≠ s) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g + T s g * spectralRecurrenceDeriv A T xInv f -
        (∑ j : Fin 2, A j) • (xInv * (T r f * T s g)) := by
  rw [spectralRecurrenceDeriv_mul A T xInv r s f g, residualChannels_fin_two hrs,
    Finset.sum_empty, mul_zero, add_zero]

/-- **Second-order Ward Leibniz rule.** For `k = 2`, `r ≠ s`, and `∑ j, A j = 0`, the recurrence
derivative satisfies the exact two-term twisted Leibniz rule. -/
theorem spectralRecurrenceDeriv_mul_fin_two_of_sum_eq_zero {A : Fin 2 → R}
    (hA : ∑ j : Fin 2, A j = 0) (T : Fin 2 → (E →ₐ[R] E)) (xInv : E)
    {r s : Fin 2} (hrs : r ≠ s) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g + T s g * spectralRecurrenceDeriv A T xInv f := by
  rw [spectralRecurrenceDeriv_mul_fin_two A T xInv hrs f g, hA, zero_smul, sub_zero]

/-- **Third-order spectral product rule.** For `k = 3` and pairwise distinct `r, s, l`, the
residual interaction consists of the single channel `l`. -/
theorem spectralRecurrenceDeriv_mul_fin_three (A : Fin 3 → R) (T : Fin 3 → (E →ₐ[R] E))
    (xInv : E) {r s l : Fin 3} (hrs : r ≠ s) (hrl : r ≠ l) (hsl : s ≠ l) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g + T s g * spectralRecurrenceDeriv A T xInv f +
        xInv * (A l • (spectralIncrement T l r f * spectralIncrement T l s g)) -
        (∑ j : Fin 3, A j) • (xInv * (T r f * T s g)) := by
  rw [spectralRecurrenceDeriv_mul A T xInv r s f g, residualChannels_fin_three hrs hrl hsl,
    Finset.sum_singleton]

/-- **Fourth-order spectral product rule.** For `k = 4` and pairwise distinct `r, s, p, q`, the
residual interaction consists of the two channels `p` and `q`. -/
theorem spectralRecurrenceDeriv_mul_fin_four (A : Fin 4 → R) (T : Fin 4 → (E →ₐ[R] E))
    (xInv : E) {r s p q : Fin 4} (hrs : r ≠ s) (hrp : r ≠ p) (hrq : r ≠ q)
    (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) (f g : E) :
    spectralRecurrenceDeriv A T xInv (f * g) =
      T r f * spectralRecurrenceDeriv A T xInv g + T s g * spectralRecurrenceDeriv A T xInv f +
        xInv * (A p • (spectralIncrement T p r f * spectralIncrement T p s g) +
          A q • (spectralIncrement T q r f * spectralIncrement T q s g)) -
        (∑ j : Fin 4, A j) • (xInv * (T r f * T s g)) := by
  rw [spectralRecurrenceDeriv_mul A T xInv r s f g,
    residualChannels_fin_four hrs hrp hrq hsp hsq hpq, Finset.sum_pair hpq]

/-- The weighted diagonal `R`-bilinear form `u, v ↦ ∑ j : residualChannels r s, A j • (u j * v j)`
on residual channel vectors. -/
def spectralBilinForm {k : ℕ} (A : Fin k → R) (r s : Fin k) :
    (residualChannels r s → E) →ₗ[R] (residualChannels r s → E) →ₗ[R] E :=
  LinearMap.mk₂ R (fun u v ↦ ∑ j : residualChannels r s, A j.val • (u j * v j))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib])
    (fun c _ _ ↦ by simp only [Pi.smul_apply, smul_mul_assoc, smul_comm (A _) c, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib])
    (fun c _ _ ↦ by simp only [Pi.smul_apply, mul_smul_comm, smul_comm (A _) c, Finset.smul_sum])

/-- Defining formula for `LinearRecurrence.spectralBilinForm`. -/
theorem spectralBilinForm_def {k : ℕ} (A : Fin k → R) (r s : Fin k)
    (u v : residualChannels r s → E) :
    spectralBilinForm A r s u v = ∑ j : residualChannels r s, A j.val • (u j * v j) := by rfl

/-- Evaluation of `LinearRecurrence.spectralBilinForm`. -/
@[simp, grind =]
theorem spectralBilinForm_apply {k : ℕ} (A : Fin k → R) (r s : Fin k)
    (u v : residualChannels r s → E) :
    spectralBilinForm A r s u v = ∑ j : residualChannels r s, A j.val • (u j * v j) := by rfl

/-- Under `∑ j, A j = 0`, the Leibniz defect equals `xInv` times `spectralBilinForm A r s`
evaluated on the residual increment vectors. -/
theorem leibnizDefect_eq_mul_spectralBilinForm {k : ℕ} {A : Fin k → R}
    (hA : ∑ j : Fin k, A j = 0) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g =
      xInv * spectralBilinForm A r s
        (fun j ↦ spectralIncrement T j.val r f) (fun j ↦ spectralIncrement T j.val s g) := by
  rw [leibnizDefect_eq_of_sum_eq_zero hA T xInv r s f g, spectralBilinForm_apply]
  exact congrArg (xInv * ·) (Finset.sum_coe_sort (residualChannels r s)
    (fun j ↦ A j • (spectralIncrement T j r f * spectralIncrement T j s g))).symm

/-- **Spectral orthogonality criterion.** When `IsLeftRegular xInv` and `∑ j, A j = 0`, the Leibniz
defect vanishes iff the residual increment vectors are orthogonal for `spectralBilinForm A r s`. -/
theorem leibnizDefect_eq_zero_iff_spectralBilinForm {k : ℕ} {A : Fin k → R}
    (hA : ∑ j : Fin k, A j = 0) (T : Fin k → (E →ₐ[R] E)) {xInv : E} (hx : IsLeftRegular xInv)
    (r s : Fin k) (f g : E) :
    leibnizDefect A T xInv r s f g = 0 ↔
      spectralBilinForm A r s
        (fun j ↦ spectralIncrement T j.val r f) (fun j ↦ spectralIncrement T j.val s g) = 0 := by
  rw [leibnizDefect_eq_mul_spectralBilinForm hA T xInv r s f g, hx.mul_left_eq_zero_iff]

/-- **Cleared-denominator spectral quotient identity.** Over any commutative `R`-algebra `E`, if
`f = q * g`, then `D(q) * (T r g * T s g) = T r g * D(f) - T r f * D(g) - T r g * L_{r,s}(q, g)`. -/
theorem spectralRecurrenceDeriv_mul_eq_of_mul_eq {k : ℕ} (A : Fin k → R)
    (T : Fin k → (E →ₐ[R] E)) (xInv : E) (r s : Fin k) {f g q : E} (hfg : f = q * g) :
    spectralRecurrenceDeriv A T xInv q * (T r g * T s g) =
      T r g * spectralRecurrenceDeriv A T xInv f -
        T r f * spectralRecurrenceDeriv A T xInv g -
        T r g * leibnizDefect A T xInv r s q g := by
  rw [leibnizDefect_def, ← hfg]
  have hrf : T r f = T r q * T r g := by rw [hfg, map_mul]
  rw [hrf]; ring

/-- **General spectral quotient rule over commutative `R`-algebras.** If `f = q * g` and
`T r g`, `T s g` are units in `E`, then `D(q)` is determined by `T r g`, `T s g`, and the Leibniz
defect `leibnizDefect A T xInv r s q g`. -/
theorem spectralRecurrenceDeriv_of_mul_eq {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E))
    (xInv : E) (r s : Fin k) {f g q : E} (hfg : f = q * g)
    (hrg : IsUnit (T r g)) (hsg : IsUnit (T s g)) :
    spectralRecurrenceDeriv A T xInv q =
      (T r g * spectralRecurrenceDeriv A T xInv f -
          T r f * spectralRecurrenceDeriv A T xInv g -
          T r g * leibnizDefect A T xInv r s q g) *
        ↑((hrg.mul hsg).unit⁻¹) := by
  rw [← spectralRecurrenceDeriv_mul_eq_of_mul_eq A T xInv r s hfg, mul_assoc,
    IsUnit.mul_val_inv, mul_one]

/-- **Defect-free spectral quotient rule over commutative `R`-algebras.** When `f = q * g`,
`T r g` and `T s g` are units in `E`, and `leibnizDefect A T xInv r s q g = 0`, the quotient rule
reduces to the two-term spectral quotient formula. -/
theorem spectralRecurrenceDeriv_of_mul_eq_of_leibnizDefect_eq_zero {k : ℕ} (A : Fin k → R)
    (T : Fin k → (E →ₐ[R] E)) (xInv : E) (r s : Fin k) {f g q : E} (hfg : f = q * g)
    (hrg : IsUnit (T r g)) (hsg : IsUnit (T s g))
    (hdef : leibnizDefect A T xInv r s q g = 0) :
    spectralRecurrenceDeriv A T xInv q =
      (T r g * spectralRecurrenceDeriv A T xInv f -
          T r f * spectralRecurrenceDeriv A T xInv g) *
        ↑((hrg.mul hsg).unit⁻¹) := by
  rw [spectralRecurrenceDeriv_of_mul_eq A T xInv r s hfg hrg hsg, hdef, mul_zero, sub_zero]

end AbstractSpectral

section QuotientRule

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]

/-- **General spectral quotient rule over fields.** Over a field `E` that is an `R`-algebra, for any
`g ≠ 0` the recurrence derivative of `f / g` is determined by `T r g`, `T s g`, and the Leibniz
defect. -/
theorem spectralRecurrenceDeriv_div {k : ℕ} (A : Fin k → R) (T : Fin k → (E →ₐ[R] E)) (xInv : E)
    (r s : Fin k) (f : E) {g : E} (hg : g ≠ 0) :
    spectralRecurrenceDeriv A T xInv (f / g) =
      (T r g * spectralRecurrenceDeriv A T xInv f - T r f * spectralRecurrenceDeriv A T xInv g -
          T r g * leibnizDefect A T xInv r s (f / g) g) / (T r g * T s g) := by
  have hrg : T r g ≠ 0 := (map_ne_zero_iff (T r) (T r).toRingHom.injective).mpr hg
  have hsg : T s g ≠ 0 := (map_ne_zero_iff (T s) (T s).toRingHom.injective).mpr hg
  rw [eq_div_iff (mul_ne_zero hrg hsg)]
  exact spectralRecurrenceDeriv_mul_eq_of_mul_eq A T xInv r s (div_mul_cancel₀ f hg).symm

/-- **Defect-free spectral quotient rule over fields.** When
`leibnizDefect A T xInv r s (f / g) g = 0` and `g ≠ 0`, the quotient rule simplifies to the
two-term spectral quotient formula. -/
theorem spectralRecurrenceDeriv_div_of_leibnizDefect_eq_zero {k : ℕ} (A : Fin k → R)
    (T : Fin k → (E →ₐ[R] E)) (xInv : E) (r s : Fin k) (f : E) {g : E} (hg : g ≠ 0)
    (hdef : leibnizDefect A T xInv r s (f / g) g = 0) :
    spectralRecurrenceDeriv A T xInv (f / g) =
      (T r g * spectralRecurrenceDeriv A T xInv f - T r f * spectralRecurrenceDeriv A T xInv g) /
        (T r g * T s g) := by
  rw [spectralRecurrenceDeriv_div A T xInv r s f hg, hdef, mul_zero, sub_zero]

end QuotientRule

/-! ### 4. Polynomial, Laurent, and Rational Instantiations, Iteration & Local Nilpotence -/

section PolyAndLaurentInstantiations

variable {R : Type*} [CommRing R]

/-- The spectral Binet operator on `R[X]`, sending `f(X)` to `∑ j, A j • f(lam j * X)`. -/
noncomputable def polyBinetOp {k : ℕ} (A lam : Fin k → R) : R[X] →ₗ[R] R[X] :=
  spectralBinetOp A (fun j ↦ polyDilation (lam j))

/-- Defining formula for `LinearRecurrence.polyBinetOp`. -/
theorem polyBinetOp_def {k : ℕ} (A lam : Fin k → R) :
    polyBinetOp A lam = spectralBinetOp A (fun j ↦ polyDilation (lam j)) := by rfl

/-- Evaluation of `LinearRecurrence.polyBinetOp` at `f : R[X]`. -/
theorem polyBinetOp_apply {k : ℕ} (A lam : Fin k → R) (f : R[X]) :
    polyBinetOp A lam f = ∑ j : Fin k, A j • polyDilation (lam j) f :=
  spectralBinetOp_apply A (fun j ↦ polyDilation (lam j)) f

/-- Diagonal action of `polyBinetOp` on monomials: `X ^ n ↦ C (binetSeq A lam n) * X ^ n`. -/
@[simp]
theorem polyBinetOp_X_pow {k : ℕ} (A lam : Fin k → R) (n : ℕ) :
    polyBinetOp A lam (Polynomial.X ^ n) = Polynomial.C (binetSeq A lam n) * Polynomial.X ^ n := by
  rw [polyBinetOp_apply, binetSeq_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyDilation_X_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]

/-- Over any commutative ring, two polynomial Binet operators agree iff their Binet sequences
agree at every `n : ℕ`. -/
theorem polyBinetOp_eq_iff_binetSeq_eq {k₁ k₂ : ℕ}
    {A₁ lam₁ : Fin k₁ → R} {A₂ lam₂ : Fin k₂ → R} :
    polyBinetOp A₁ lam₁ = polyBinetOp A₂ lam₂ ↔
      ∀ n : ℕ, binetSeq A₁ lam₁ n = binetSeq A₂ lam₂ n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · have hX := congrArg (fun p : R[X] ↦ p.coeff n) (LinearMap.congr_fun h (X ^ n))
    simpa only [polyBinetOp_X_pow, Polynomial.coeff_C_mul_X_pow, ite_true] using hX
  · ext n
    simp only [LinearMap.comp_apply, polyBinetOp_apply]
    have hm (k : ℕ) (A lam : Fin k → R) :
        ∑ j : Fin k, A j • polyDilation (lam j) (Polynomial.monomial n (1 : R)) =
          polyBinetOp A lam (X ^ n) := by
      rw [← C_mul_X_pow_eq_monomial, map_one, one_mul, ← polyBinetOp_apply]
    rw [hm, hm, polyBinetOp_X_pow, polyBinetOp_X_pow, h n]

/-- The polynomial-to-Laurent recurrence derivative `f ↦ T (-1) * toLaurent (polyBinetOp A lam f)`.
-/
noncomputable def polyRecurrenceDeriv {k : ℕ} (A lam : Fin k → R) : R[X] →ₗ[R] R[T;T⁻¹] :=
  (LinearMap.mulLeft R (LaurentPolynomial.T (-1 : ℤ))).comp
    ((Polynomial.toLaurentAlg.toLinearMap).comp (polyBinetOp A lam))

/-- Defining formula for `LinearRecurrence.polyRecurrenceDeriv`. -/
theorem polyRecurrenceDeriv_def {k : ℕ} (A lam : Fin k → R) (f : R[X]) :
    polyRecurrenceDeriv A lam f =
      LaurentPolynomial.T (-1 : ℤ) * Polynomial.toLaurent (polyBinetOp A lam f) := by rfl

/-- Fundamental monomial identity for `polyRecurrenceDeriv`. -/
@[simp]
theorem polyRecurrenceDeriv_X_pow {k : ℕ} (A lam : Fin k → R) (n : ℕ) :
    polyRecurrenceDeriv A lam (Polynomial.X ^ n) =
      LaurentPolynomial.C (binetSeq A lam n) * LaurentPolynomial.T ((n : ℤ) - 1) := by
  rw [polyRecurrenceDeriv_def, polyBinetOp_X_pow, Polynomial.toLaurent_C_mul_X_pow,
    mul_left_comm, ← LaurentPolynomial.T_add, show (-1 : ℤ) + (n : ℤ) = (n : ℤ) - 1 by omega]

/-- Evaluating `polyRecurrenceDeriv` at `1` yields `C (binetSeq A lam 0) * T (-1)`. -/
@[simp]
theorem polyRecurrenceDeriv_one {k : ℕ} (A lam : Fin k → R) :
    polyRecurrenceDeriv A lam 1 =
      LaurentPolynomial.C (binetSeq A lam 0) * LaurentPolynomial.T (-1) := by
  simpa only [pow_zero, Nat.cast_zero, zero_sub] using polyRecurrenceDeriv_X_pow A lam 0

/-- Expansion of `polyRecurrenceDeriv A lam f` as a finite sum over `f.support`. -/
theorem polyRecurrenceDeriv_eq_sum {k : ℕ} (A lam : Fin k → R) (f : R[X]) :
    polyRecurrenceDeriv A lam f =
      ∑ n ∈ f.support,
        LaurentPolynomial.C (f.coeff n * binetSeq A lam n) * LaurentPolynomial.T ((n : ℤ) - 1) := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, polyRecurrenceDeriv_X_pow,
    Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul]

/-- Over any commutative ring, two polynomial recurrence derivatives agree iff their Binet
sequences agree at every `n : ℕ`. -/
theorem polyRecurrenceDeriv_eq_iff_binetSeq_eq {k₁ k₂ : ℕ}
    {A₁ lam₁ : Fin k₁ → R} {A₂ lam₂ : Fin k₂ → R} :
    polyRecurrenceDeriv A₁ lam₁ = polyRecurrenceDeriv A₂ lam₂ ↔
      ∀ n : ℕ, binetSeq A₁ lam₁ n = binetSeq A₂ lam₂ n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ LinearMap.ext fun f ↦ ?_⟩
  · have hX := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff ((n : ℤ) - 1)) (LinearMap.congr_fun h (X ^ n))
    simpa only [polyRecurrenceDeriv_X_pow, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hX
  · rw [polyRecurrenceDeriv_def, polyRecurrenceDeriv_def, polyBinetOp_eq_iff_binetSeq_eq.mpr h]

/-- The spectral Binet operator on `R[T;T⁻¹]` built from `LaurentPolynomial.rescale`. -/
noncomputable def laurentBinetOp {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) :
    R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  spectralBinetOp A (fun j ↦ LaurentPolynomial.rescale R (u j))

/-- Defining formula for `LinearRecurrence.laurentBinetOp`. -/
theorem laurentBinetOp_def {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) :
    laurentBinetOp A u = spectralBinetOp A (fun j ↦ LaurentPolynomial.rescale R (u j)) := by rfl

/-- Diagonal action of `laurentBinetOp` on nonnegative Laurent monomials `T (n : ℤ)`. -/
@[simp]
theorem laurentBinetOp_T_nat {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) (n : ℕ) :
    laurentBinetOp A u (LaurentPolynomial.T (n : ℤ)) =
      LaurentPolynomial.C (binetSeq A (fun j ↦ (u j : R)) n) * LaurentPolynomial.T (n : ℤ) := by
  rw [laurentBinetOp_def, spectralBinetOp_apply, binetSeq_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LaurentPolynomial.rescale_T, zpow_natCast, Units.val_pow_eq_pow_val, Algebra.smul_def,
    ← LaurentPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul]

/-- The spectral recurrence derivative on `R[T;T⁻¹]`: `p ↦ T (-1) * laurentBinetOp A u p`. -/
noncomputable def laurentRecurrenceDeriv {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) :
    R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  spectralRecurrenceDeriv A (fun j ↦ LaurentPolynomial.rescale R (u j))
    (LaurentPolynomial.T (-1 : ℤ))

/-- Defining formula for `LinearRecurrence.laurentRecurrenceDeriv`. -/
theorem laurentRecurrenceDeriv_def {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) :
    laurentRecurrenceDeriv A u =
      spectralRecurrenceDeriv A (fun j ↦ LaurentPolynomial.rescale R (u j))
        (LaurentPolynomial.T (-1 : ℤ)) := by rfl

/-- Fundamental monomial identity for `laurentRecurrenceDeriv` on nonnegative Laurent monomials. -/
@[simp]
theorem laurentRecurrenceDeriv_T_nat {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) (n : ℕ) :
    laurentRecurrenceDeriv A u (LaurentPolynomial.T (n : ℤ)) =
      LaurentPolynomial.C (binetSeq A (fun j ↦ (u j : R)) n) *
        LaurentPolynomial.T ((n : ℤ) - 1) := by
  have h1 : laurentRecurrenceDeriv A u (LaurentPolynomial.T (n : ℤ)) =
      LaurentPolynomial.T (-1 : ℤ) * laurentBinetOp A u (LaurentPolynomial.T (n : ℤ)) := by
    rw [laurentRecurrenceDeriv_def, spectralRecurrenceDeriv_apply, laurentBinetOp_def,
      spectralBinetOp_apply]
  rw [h1, laurentBinetOp_T_nat, mul_left_comm, ← LaurentPolynomial.T_add,
    show (-1 : ℤ) + (n : ℤ) = (n : ℤ) - 1 by omega]

/-- Compatibility of `laurentRecurrenceDeriv` with `polyRecurrenceDeriv` along `toLaurent`. -/
theorem laurentRecurrenceDeriv_toLaurent {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ) (f : R[X]) :
    laurentRecurrenceDeriv A u (Polynomial.toLaurent f) =
      polyRecurrenceDeriv A (fun j ↦ (u j : R)) f := by
  rw [laurentRecurrenceDeriv_def, spectralRecurrenceDeriv_apply, polyRecurrenceDeriv_def,
    polyBinetOp_apply, map_sum]
  refine congrArg (LaurentPolynomial.T (-1 : ℤ) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← toLaurent_polyDilation (u j) f, Polynomial.smul_eq_C_mul, Polynomial.toLaurent_C_mul_eq,
    Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]

/-- **Iterates of `laurentRecurrenceDeriv` on Laurent monomials.** For `m ≤ n`, the `m`-th iterate
applied to `T (n : ℤ)` multiplies `T ((n : ℤ) - m)` by `∏ j ∈ range m, binetSeq A u (n - j)`. -/
theorem laurentRecurrenceDeriv_pow_T_nat {k : ℕ} (A : Fin k → R) (u : Fin k → Rˣ)
    {m n : ℕ} (hmn : m ≤ n) :
    (laurentRecurrenceDeriv A u ^ m) (LaurentPolynomial.T (n : ℤ)) =
      LaurentPolynomial.C
          (∏ j ∈ Finset.range m, binetSeq A (fun i ↦ (u i : R)) (n - j)) *
        LaurentPolynomial.T ((n : ℤ) - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (Nat.le_of_succ_le hmn),
      show ((n : ℤ) - (m : ℤ)) = ((n - m : ℕ) : ℤ) by omega,
      LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul,
      laurentRecurrenceDeriv_T_nat, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap,
      ← mul_assoc, ← map_mul, Finset.prod_range_succ]
    congr 2; omega

/-- **Operator characterization of the Ward regime.** Over any commutative ring,
`binetSeq A lam 0 = 0`, `polyRecurrenceDeriv A lam 1 = 0`, and polynomial invariance of
`polyRecurrenceDeriv A lam` are equivalent. -/
theorem ward_tfae {k : ℕ} (A lam : Fin k → R) :
    List.TFAE
      [binetSeq A lam 0 = 0,
        polyRecurrenceDeriv A lam 1 = 0,
        ∀ f : R[X], ∃ g : R[X], Polynomial.toLaurent g = polyRecurrenceDeriv A lam f] := by
  tfae_have 1 → 2 := fun h0 ↦ by rw [polyRecurrenceDeriv_one, h0, map_zero, zero_mul]
  tfae_have 2 → 3 := fun h1 f ↦ by
    have h0 : binetSeq A lam 0 = 0 := by
      have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff (-1)) h1
      simpa only [polyRecurrenceDeriv_one, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
        FunLike.coe_zero, Pi.zero_apply] using hc
    rw [TauCeti.exists_toLaurent_eq_iff]
    intro m hm
    rw [polyRecurrenceDeriv_eq_sum]
    have hcoeff_sum : ∀ s : Finset ℕ,
        (∑ n ∈ s, LaurentPolynomial.C (f.coeff n * binetSeq A lam n) *
            LaurentPolynomial.T ((n : ℤ) - 1)).coeff m =
          ∑ n ∈ s, (LaurentPolynomial.C (f.coeff n * binetSeq A lam n) *
            LaurentPolynomial.T ((n : ℤ) - 1)).coeff m := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          add_apply, ih]
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with heq
    · have hn0 : n = 0 := by omega
      rw [hn0, h0, mul_zero]
    · rfl
  tfae_have 3 → 1 := fun hinv ↦ by
    obtain ⟨g, hg⟩ := hinv 1
    have hcoeff := (TauCeti.exists_toLaurent_eq_iff.mp ⟨g, hg⟩) (-1) (by omega)
    simpa only [polyRecurrenceDeriv_one, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using hcoeff
  tfae_finish

private noncomputable def divXLinearMap : R[X] →ₗ[R] R[X] where
  toFun := Polynomial.divX
  map_add' _ _ := Polynomial.divX_add
  map_smul' _ _ := by simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.divX_C_mul]

/-- The polynomial-valued Ward recurrence derivative `f ↦ divX (polyBinetOp A lam f)` on `R[X]`. -/
noncomputable def wardPolyDeriv {k : ℕ} (A lam : Fin k → R) : R[X] →ₗ[R] R[X] :=
  divXLinearMap.comp (polyBinetOp A lam)

/-- Defining formula for `LinearRecurrence.wardPolyDeriv`. -/
theorem wardPolyDeriv_def {k : ℕ} (A lam : Fin k → R) (f : R[X]) :
    wardPolyDeriv A lam f = Polynomial.divX (polyBinetOp A lam f) := by rfl

/-- `wardPolyDeriv` annihilates constant polynomials. -/
@[simp]
theorem wardPolyDeriv_C {k : ℕ} (A lam : Fin k → R) (c : R) :
    wardPolyDeriv A lam (Polynomial.C c) = 0 := by
  have hB : polyBinetOp A lam (Polynomial.C c) = Polynomial.C (binetSeq A lam 0 * c) := by
    rw [polyBinetOp_apply, binetSeq_zero, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [polyDilation_C, Polynomial.smul_eq_C_mul, ← map_mul]
  rw [wardPolyDeriv_def, hB, Polynomial.divX_C]

/-- Action of `wardPolyDeriv` on positive-degree monomials `X ^ (n + 1)`. -/
@[simp]
theorem wardPolyDeriv_X_pow_succ {k : ℕ} (A lam : Fin k → R) (n : ℕ) :
    wardPolyDeriv A lam (Polynomial.X ^ (n + 1)) =
      Polynomial.C (binetSeq A lam (n + 1)) * Polynomial.X ^ n := by
  rw [wardPolyDeriv_def, polyBinetOp_X_pow, Polynomial.divX_C_mul_X_pow]; simp

/-- Under `binetSeq A lam 0 = 0`, `wardPolyDeriv A lam` agrees with `polyRecurrenceDeriv A lam`
after embedding via `Polynomial.toLaurent`. -/
theorem toLaurent_wardPolyDeriv {k : ℕ} {A lam : Fin k → R} (h0 : binetSeq A lam 0 = 0)
    (f : R[X]) : Polynomial.toLaurent (wardPolyDeriv A lam f) = polyRecurrenceDeriv A lam f := by
  have hc0 : (polyBinetOp A lam f).coeff 0 = 0 := by
    rw [polyBinetOp_apply, Polynomial.finsetSum_coeff]
    have hterm : ∀ j : Fin k, (A j • polyDilation (lam j) f).coeff 0 = A j * f.coeff 0 := fun j ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_eq_eval_zero]
      congr 1
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        simp only [polyDilation_monomial, Polynomial.eval_monomial]
        cases n <;> simp
    simp only [hterm, ← Finset.sum_mul, ← binetSeq_zero A lam, h0, zero_mul]
  have hmul : Polynomial.X * wardPolyDeriv A lam f = polyBinetOp A lam f := by
    simpa only [wardPolyDeriv_def, hc0, map_zero, add_zero] using
      Polynomial.X_mul_divX_add (polyBinetOp A lam f)
  rw [polyRecurrenceDeriv_def, ← hmul, map_mul, Polynomial.toLaurent_X, ← mul_assoc,
    ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

/-- **Iterates of `wardPolyDeriv` on monomials (`m ≤ n`).** -/
theorem wardPolyDeriv_pow_X_pow {k : ℕ} (A lam : Fin k → R) {m n : ℕ} (hmn : m ≤ n) :
    (wardPolyDeriv A lam ^ m) (Polynomial.X ^ n) =
      Polynomial.C (∏ j ∈ Finset.range m, binetSeq A lam (n - j)) * Polynomial.X ^ (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [pow_succ', mul_apply_eq_comp, ih (Nat.le_of_succ_le hmn), ← Polynomial.smul_eq_C_mul,
      map_smul, hsub, wardPolyDeriv_X_pow_succ, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      Finset.prod_range_succ, ← hsub]

/-- **Termination past degree zero.** For `n < m`, `(wardPolyDeriv A lam ^ m) (X ^ n) = 0`. -/
theorem wardPolyDeriv_pow_X_pow_eq_zero_of_lt {k : ℕ} (A lam : Fin k → R) {m n : ℕ}
    (hnm : n < m) : (wardPolyDeriv A lam ^ m) (Polynomial.X ^ n) = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + (n + 1) := ⟨m - (n + 1), by omega⟩
  rw [pow_add, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
    wardPolyDeriv_pow_X_pow A lam le_rfl, Nat.sub_self, pow_zero, mul_one, wardPolyDeriv_C,
    map_zero]

/-- Explicit coefficient-sum formula for `(wardPolyDeriv A lam ^ m) f` when `f.degree ≤ N` and
`m ≤ N`. -/
theorem wardPolyDeriv_pow_eq_sum {k : ℕ} (A lam : Fin k → R) {m N : ℕ} (hmN : m ≤ N)
    {f : R[X]} (hf : f.degree ≤ N) :
    (wardPolyDeriv A lam ^ m) f =
      ∑ n ∈ Finset.Icc m N,
        Polynomial.C (f.coeff n * ∏ j ∈ Finset.range m, binetSeq A lam (n - j)) *
          Polynomial.X ^ (n - m) := by
  have hsum : f = ∑ n ∈ Finset.range (N + 1), Polynomial.C (f.coeff n) * Polynomial.X ^ n :=
    Polynomial.as_sum_range_C_mul_X_pow' f
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hf))
  conv_lhs => rw [hsum]
  rw [map_sum]
  have hsplit : Finset.range (N + 1) = Finset.range m ∪ Finset.Icc m N := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m N) :=
    Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hn1 hn2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ n ∈ Finset.range m,
      (wardPolyDeriv A lam ^ m) (Polynomial.C (f.coeff n) * Polynomial.X ^ n) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [← Polynomial.smul_eq_C_mul, map_smul,
        wardPolyDeriv_pow_X_pow_eq_zero_of_lt A lam (Finset.mem_range.mp hn), smul_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, wardPolyDeriv_pow_X_pow A lam (Finset.mem_Icc.mp hn).1,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]

/-- Degree-lowering bound for iterates of `wardPolyDeriv`: if `f.degree ≤ N` and `m ≤ N`, then
`((wardPolyDeriv A lam ^ m) f).degree ≤ (N - m : ℕ)`. -/
theorem degree_wardPolyDeriv_pow_le {k : ℕ} (A lam : Fin k → R) {m N : ℕ} (hmN : m ≤ N)
    {f : R[X]} (hf : f.degree ≤ N) : ((wardPolyDeriv A lam ^ m) f).degree ≤ (N - m : ℕ) := by
  rw [wardPolyDeriv_pow_eq_sum A lam hmN hf]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun n hn ↦ ?_)
  calc
    (Polynomial.C (f.coeff n * ∏ j ∈ Finset.range m, binetSeq A lam (n - j)) *
        Polynomial.X ^ (n - m)).degree
      ≤ _ + _ := Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((n - m : ℕ) : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
    _ = ((n - m : ℕ) : WithBot ℕ) := zero_add _
    _ ≤ ((N - m : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.sub_le_sub_right (Finset.mem_Icc.mp hn).2 m)

/-- **Nilpotence on polynomials of degree at most `N`.** If `f.degree ≤ N`, then
`(wardPolyDeriv A lam ^ (N + 1)) f = 0`. -/
theorem wardPolyDeriv_pow_eq_zero_of_degree_le {k : ℕ} (A lam : Fin k → R) {N : ℕ} {f : R[X]}
    (hf : f.degree ≤ N) : (wardPolyDeriv A lam ^ (N + 1)) f = 0 := by
  have hsum : f = ∑ n ∈ Finset.range (N + 1), Polynomial.C (f.coeff n) * Polynomial.X ^ n :=
    Polynomial.as_sum_range_C_mul_X_pow' f
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hf))
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul,
    wardPolyDeriv_pow_X_pow_eq_zero_of_lt A lam (Finset.mem_range.mp hn), smul_zero]

/-- Nilpotence of `wardPolyDeriv A lam` on `Polynomial.degreeLE R N`. -/
theorem wardPolyDeriv_pow_eq_zero_of_mem_degreeLE {k : ℕ} (A lam : Fin k → R) {N : ℕ}
    {f : R[X]} (hf : f ∈ Polynomial.degreeLE R N) : (wardPolyDeriv A lam ^ (N + 1)) f = 0 :=
  wardPolyDeriv_pow_eq_zero_of_degree_le A lam (Polynomial.mem_degreeLE.mp hf)

/-- **Local nilpotence of `wardPolyDeriv`.** Every polynomial `f : R[X]` is annihilated by some
iterate of `wardPolyDeriv A lam`. -/
theorem exists_wardPolyDeriv_pow_eq_zero {k : ℕ} (A lam : Fin k → R) (f : R[X]) :
    ∃ N : ℕ, (wardPolyDeriv A lam ^ N) f = 0 :=
  ⟨f.natDegree + 1, wardPolyDeriv_pow_eq_zero_of_degree_le A lam Polynomial.degree_le_natDegree⟩

/-- **Monomial addition identity.** General addition law for `binetSeq A lam (m + n)` relative to
any reference channels `r, s : Fin k`. -/
theorem binetSeq_add {k : ℕ} (A lam : Fin k → R) (r s : Fin k) (m n : ℕ) :
    binetSeq A lam (m + n) =
      lam r ^ m * binetSeq A lam n + lam s ^ n * binetSeq A lam m -
        binetSeq A lam 0 * lam r ^ m * lam s ^ n +
        ∑ j ∈ residualChannels r s, A j * (lam j ^ m - lam r ^ m) * (lam j ^ n - lam s ^ n) := by
  have hsum_univ :
      ∑ j ∈ residualChannels r s, A j * (lam j ^ m - lam r ^ m) * (lam j ^ n - lam s ^ n) =
        ∑ j : Fin k, A j * (lam j ^ m - lam r ^ m) * (lam j ^ n - lam s ^ n) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [mem_residualChannels, not_and_or, Classical.not_not, Classical.not_not] at hj
    rcases hj with rfl | rfl <;> simp
  rw [hsum_univ]
  have hexpand :
      ∑ j : Fin k, A j * (lam j ^ m - lam r ^ m) * (lam j ^ n - lam s ^ n) =
        (∑ j : Fin k, A j * lam j ^ (m + n)) - lam s ^ n * (∑ j : Fin k, A j * lam j ^ m) -
          lam r ^ m * (∑ j : Fin k, A j * lam j ^ n) +
          (∑ j : Fin k, A j) * lam r ^ m * lam s ^ n := by
    calc
      ∑ j : Fin k, A j * (lam j ^ m - lam r ^ m) * (lam j ^ n - lam s ^ n)
          = ∑ j : Fin k, (A j * lam j ^ (m + n) - lam s ^ n * (A j * lam j ^ m) -
              lam r ^ m * (A j * lam j ^ n) + A j * lam r ^ m * lam s ^ n) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
              Finset.sum_mul]
  rw [hexpand, binetSeq_def, binetSeq_def, binetSeq_def, binetSeq_zero]; ring

end PolyAndLaurentInstantiations

section RatFuncInstantiations

variable {K : Type*} [Field K]

/-- The spectral Binet operator on `RatFunc K` for nonzero characteristic roots `lam`. -/
noncomputable def ratFuncBinetOp {k : ℕ} (A lam : Fin k → K) (hlam : ∀ j : Fin k, lam j ≠ 0) :
    RatFunc K →ₗ[K] RatFunc K :=
  spectralBinetOp A (fun j ↦ ratFuncDilation (hlam j))

/-- Defining formula for `LinearRecurrence.ratFuncBinetOp`. -/
theorem ratFuncBinetOp_def {k : ℕ} (A lam : Fin k → K) (hlam : ∀ j : Fin k, lam j ≠ 0) :
    ratFuncBinetOp A lam hlam = spectralBinetOp A (fun j ↦ ratFuncDilation (hlam j)) := by rfl

/-- The spectral recurrence derivative on `RatFunc K`, multiplying `ratFuncBinetOp` by `X⁻¹`. -/
noncomputable def ratFuncRecurrenceDeriv {k : ℕ} (A lam : Fin k → K)
    (hlam : ∀ j : Fin k, lam j ≠ 0) : RatFunc K →ₗ[K] RatFunc K :=
  spectralRecurrenceDeriv A (fun j ↦ ratFuncDilation (hlam j)) (RatFunc.X : RatFunc K)⁻¹

/-- Defining formula for `LinearRecurrence.ratFuncRecurrenceDeriv`. -/
theorem ratFuncRecurrenceDeriv_def {k : ℕ} (A lam : Fin k → K)
    (hlam : ∀ j : Fin k, lam j ≠ 0) :
    ratFuncRecurrenceDeriv A lam hlam =
      spectralRecurrenceDeriv A (fun j ↦ ratFuncDilation (hlam j)) (RatFunc.X : RatFunc K)⁻¹ := by
  rfl

/-- Compatibility of `ratFuncBinetOp` with `polyBinetOp` along `algebraMap K[X] (RatFunc K)`. -/
theorem ratFuncBinetOp_algebraMap {k : ℕ} (A lam : Fin k → K) (hlam : ∀ j : Fin k, lam j ≠ 0)
    (p : K[X]) :
    ratFuncBinetOp A lam hlam (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (polyBinetOp A lam p) := by
  rw [ratFuncBinetOp_def, spectralBinetOp_apply, polyBinetOp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ratFuncDilation_algebraMap, Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C,
    Algebra.smul_def, RatFunc.algebraMap_eq_C]

/-- Compatibility of `ratFuncRecurrenceDeriv` with `laurentRecurrenceDeriv` along
`TauCeti.laurentEval (Units.mk0 RatFunc.X RatFunc.X_ne_zero)`. -/
theorem ratFuncRecurrenceDeriv_laurentEval {k : ℕ} (A : Fin k → K) (u : Fin k → Kˣ)
    (p : K[T;T⁻¹]) :
    ratFuncRecurrenceDeriv A (fun j ↦ (u j : K)) (fun j ↦ (u j).ne_zero)
        (TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) p) =
      TauCeti.laurentEval (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero)
        (laurentRecurrenceDeriv A u p) := by
  rw [ratFuncRecurrenceDeriv_def, spectralRecurrenceDeriv_apply, laurentRecurrenceDeriv_def,
    spectralRecurrenceDeriv_apply, map_mul, map_sum, TauCeti.laurentEval_T]
  refine congrArg₂ (· * ·) (by simp [Units.val_inv_eq_inv_val]) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [ratFuncDilation_laurentEval (u j) p, map_smul]

/-- Fundamental monomial identity for `ratFuncRecurrenceDeriv` on powers of `RatFunc.X`. -/
@[simp]
theorem ratFuncRecurrenceDeriv_X_pow {k : ℕ} (A lam : Fin k → K)
    (hlam : ∀ j : Fin k, lam j ≠ 0) (n : ℕ) :
    ratFuncRecurrenceDeriv A lam hlam (RatFunc.X ^ n) =
      RatFunc.C (binetSeq A lam n) * (RatFunc.X : RatFunc K) ^ ((n : ℤ) - 1) := by
  rw [ratFuncRecurrenceDeriv_def, spectralRecurrenceDeriv_apply, binetSeq_def, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ratFuncDilation_X_pow, Algebra.smul_def, RatFunc.algebraMap_eq_C,
    zpow_sub_one₀ RatFunc.X_ne_zero, zpow_natCast, map_mul]
  ring

end RatFuncInstantiations

/-! ### 5. Non-Vacuity & Non-Tautology Witnesses on `ℚ` -/

section Witnesses

private theorem laurent_rescale_channel_term {k : ℕ} (A : Fin k → ℚ) (u : Fin k → ℚˣ)
    (j r s : Fin k) :
    A j • (spectralIncrement (fun i ↦ LaurentPolynomial.rescale ℚ (u i)) j r
          (LaurentPolynomial.T 1) *
        spectralIncrement (fun i ↦ LaurentPolynomial.rescale ℚ (u i)) j s
          (LaurentPolynomial.T 1)) =
      LaurentPolynomial.C (A j * ((u j : ℚ) - (u r : ℚ)) * ((u j : ℚ) - (u s : ℚ))) *
        LaurentPolynomial.T 2 := by
  simp only [spectralIncrement_apply, LaurentPolynomial.rescale_T, zpow_one]
  rw [← sub_mul, ← sub_mul, ← map_sub, ← map_sub, mul_mul_mul_comm, ← map_mul,
    ← LaurentPolynomial.T_add, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap,
    ← mul_assoc, ← map_mul, mul_assoc (A j)]
  rfl

/-- Non-vacuity witness on `ℚ`: a second-order Ward Binet operator (`u n = 2 ^ n - 1`) annihilates
constants while having `u 1 ≠ 0`. -/
theorem exists_ward_binetOp_rat :
    ∃ (A lam : Fin 2 → ℚ),
      Function.Injective lam ∧ binetSeq A lam 0 = 0 ∧ binetSeq A lam 1 ≠ 0 ∧
        polyRecurrenceDeriv A lam 1 = 0 := by
  refine ⟨![1, -1], ![2, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    by simp, by norm_num [binetSeq_def], ?_⟩
  rw [polyRecurrenceDeriv_one, show binetSeq (![1, -1] : Fin 2 → ℚ) ![2, 1] 0 = 0 by simp,
    map_zero, zero_mul]

/-- Non-tautology witness on `ℚ`: a second-order non-Ward Binet operator (`u n = 2 ^ n + 1`) does
not annihilate `1` and fails polynomial invariance. -/
theorem exists_nonWard_binetOp_rat :
    ∃ (A lam : Fin 2 → ℚ),
      Function.Injective lam ∧ binetSeq A lam 0 ≠ 0 ∧ polyRecurrenceDeriv A lam 1 ≠ 0 ∧
        ¬ (∀ f : ℚ[X], ∃ g : ℚ[X], Polynomial.toLaurent g = polyRecurrenceDeriv A lam f) := by
  refine ⟨![1, 1], ![2, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    by norm_num [binetSeq_def], fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := ((ward_tfae (![1, 1] : Fin 2 → ℚ) (![2, 1] : Fin 2 → ℚ)).out 2 1).mp h
    norm_num [binetSeq_def] at h0
  · have h0 := ((ward_tfae (![1, 1] : Fin 2 → ℚ) (![2, 1] : Fin 2 → ℚ)).out 3 1).mp h
    norm_num [binetSeq_def] at h0

/-- Non-tautology witness on `ℚ`: a third-order Ward recurrence operator has nonzero
`(0, 1)`-Leibniz defect on `(T 1, T 1)`. -/
theorem exists_nonzero_leibnizDefect_rat :
    ∃ (A : Fin 3 → ℚ) (u : Fin 3 → ℚˣ),
      ∑ j : Fin 3, A j = 0 ∧
      leibnizDefect A (fun j ↦ LaurentPolynomial.rescale ℚ (u j))
        (LaurentPolynomial.T (-1 : ℤ)) 0 1 (LaurentPolynomial.T 1) (LaurentPolynomial.T 1) ≠ 0 := by
  let u : Fin 3 → ℚˣ := ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num),
    Units.mk0 3 (by norm_num)]
  let A : Fin 3 → ℚ := ![1, -2, 1]
  refine ⟨A, u, by norm_num [A, Fin.sum_univ_three], fun hzero ↦ ?_⟩
  have hsum := (leibnizDefect_eq_zero_iff_of_sum_eq_zero (by norm_num [A, Fin.sum_univ_three])
    (fun j ↦ LaurentPolynomial.rescale ℚ (u j)) (LaurentPolynomial.isUnit_T (-1 : ℤ)).isRegular.left
    0 1 (LaurentPolynomial.T 1) (LaurentPolynomial.T 1)).mp hzero
  rw [residualChannels_fin_three (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
    laurent_rescale_channel_term A u 2 0 1] at hsum
  have hc := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff 2) hsum
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hc
  norm_num [A, u] at hc

/-- Fourth-order Ward spectral cancellation witness on `ℚ`: two nonzero residual channels cancel
identically to give zero `(0, 1)`-Leibniz defect on `(T 1, T 1)`. -/
theorem exists_order_four_spectral_cancellation_rat :
    ∃ (A : Fin 4 → ℚ) (u : Fin 4 → ℚˣ),
      Function.Injective u ∧ ∑ j : Fin 4, A j = 0 ∧
      (A 2 • (spectralIncrement (fun j ↦ LaurentPolynomial.rescale ℚ (u j)) 2 0
          (LaurentPolynomial.T 1) *
        spectralIncrement (fun j ↦ LaurentPolynomial.rescale ℚ (u j)) 2 1
          (LaurentPolynomial.T 1))) ≠ 0 ∧
      leibnizDefect A (fun j ↦ LaurentPolynomial.rescale ℚ (u j))
        (LaurentPolynomial.T (-1 : ℤ)) 0 1 (LaurentPolynomial.T 1) (LaurentPolynomial.T 1) = 0 := by
  let u : Fin 4 → ℚˣ := ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num),
    Units.mk0 3 (by norm_num), Units.mk0 4 (by norm_num)]
  let A : Fin 4 → ℚ := ![1, -3, 3, -1]
  refine ⟨A, u, fun i j hij ↦ by
      have hval := congrArg Units.val hij; fin_cases i <;> fin_cases j <;> simp [u] at hval ⊢,
    by norm_num [A, Fin.sum_univ_four], fun hzero ↦ ?_, ?_⟩
  · rw [laurent_rescale_channel_term A u 2 0 1] at hzero
    have hc := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff 2) hzero
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hc
    norm_num [A, u] at hc
  · rw [leibnizDefect_eq_zero_iff_of_sum_eq_zero (by norm_num [A, Fin.sum_univ_four])
      (fun j ↦ LaurentPolynomial.rescale ℚ (u j))
      (LaurentPolynomial.isUnit_T (-1 : ℤ)).isRegular.left 0 1,
      residualChannels_fin_four (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
        (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)
        (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      laurent_rescale_channel_term A u 2 0 1, laurent_rescale_channel_term A u 3 0 1,
      ← add_mul, ← map_add]
    norm_num [A, u]

end Witnesses

end LinearRecurrence

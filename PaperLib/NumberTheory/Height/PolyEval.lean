/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Height.MvPolynomial
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Polynomial Evaluation and Algebraic-Extension Weil Height Bounds

Arithmetic Weil height inequalities for algebraic scalars, explicit bivariate homogeneous
Nullstellensatz cofactors and relative univariate evaluation bounds over fields with admissible
absolute values, and uniform algebraic-extension Weil height bounds for homogeneous polynomial
systems, univariate polynomials, finite polynomial families, and equal-degree `Fin m` tuples over
number fields.

## Main declarations

* `NumberField.absMulHeight₁_mul_le`,
  `NumberField.absMulHeight₁_add_le`,
  `NumberField.absMulHeight₁_sub_le`,
  `NumberField.absMulHeight₁_mul_le_of_isAlgebraic`,
  `NumberField.absLogHeight₁_mul_le_of_isAlgebraic`,
  `NumberField.absMulHeight₁_add_le_of_isAlgebraic`,
  `NumberField.absLogHeight₁_add_le_of_isAlgebraic`,
  `NumberField.absMulHeight₁_sub_le_of_isAlgebraic`,
  `NumberField.absLogHeight₁_sub_le_of_isAlgebraic`,
  `NumberField.exists_not_isAlgebraic_absLogHeight₁_add_gt`: scalar height arithmetic and a
  `RatFunc ℚ` sharpness counterexample showing `IsAlgebraic ℚ` cannot be dropped.
* `NumberField.linearHeightConst`, `NumberField.linearHeightConst_def`,
  `NumberField.linearHeightConst_pos`,
  `NumberField.abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one`,
  `NumberField.abs_absLogHeight₁_eval_sub_le_of_natDegree_eq_one`,
  `NumberField.exists_pos_abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one`: linear polynomial
  Weil height invariance over arbitrary extensions.
* `Polynomial.homogenizeCofactorZero`, `Polynomial.homogenizeCofactorOne`,
  `Polynomial.toTupleMvPolynomialCofactor`, `Polynomial.isHomogeneous_homogenizeCofactorZero`,
  `Polynomial.isHomogeneous_homogenizeCofactorOne`, `Polynomial.homogenizeCofactor_mul_add`,
  `Polynomial.isHomogeneous_toTupleMvPolynomialCofactor`,
  `Polynomial.sum_toTupleMvPolynomialCofactor_mul`, `Height.logHeight₁_eval_le`,
  `Height.exists_logHeight₁_eval_ge`, `Height.exists_pos_abs_logHeight₁_eval_sub_le`: explicit
  bivariate Nullstellensatz cofactors on `Polynomial.homogenize` / `Polynomial.toTupleMvPolynomial`
  and relative evaluation height bounds.
* `NumberField.mvPolyHeightConst`, `NumberField.mvPolyTwoSidedConst`,
  `NumberField.log_absoluteProjectiveTupleHeight_aeval_le`,
  `NumberField.abs_log_absoluteProjectiveTupleHeight_aeval_sub_le`: uniform bounds on
  `TauCeti.absoluteProjectiveTupleHeight` of homogeneous polynomial images over all extensions.
* `NumberField.polyHeightConst`, `NumberField.finsetPolyHeightConst`,
  `NumberField.abs_absLogHeight₁_aeval_sub_le`, `NumberField.abs_absLogHeight₁_eval_sub_le`,
  `NumberField.abs_absLogHeight₁_aeval_sub_le_finsetPolyHeightConst`,
  `NumberField.tuplePolyHeightConst`, `NumberField.abs_absoluteLogHeightAff_aeval_sub_le`:
  uniform algebraic-extension bounds for univariate polynomials, finite polynomial sets, and
  equal-degree `Fin m` tuples, with `[Nontrivial]` witnesses over `ℚ`.
-/

public section

open Height Module IntermediateField Polynomial

/-! ### Absolute scalar height product and triangle inequalities -/

namespace NumberField

section ScalarArithmetic

variable {F : Type*} [Field F] [CharZero F]

/-- Multiplicative submultiplicativity `H(x * y) ≤ H(x) * H(y)` for `ℚ`-algebraic elements. -/
theorem absMulHeight₁_mul_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absMulHeight₁ (x * y) ≤ absMulHeight₁ x * absMulHeight₁ y := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem hx hy
  rw [show (a : F) * (b : F) = algebraMap K F (a * b) from rfl,
    show (a : F) = algebraMap K F a from rfl, show (b : F) = algebraMap K F b from rfl,
    absMulHeight₁_map, absMulHeight₁_map, absMulHeight₁_map, absMulHeight₁_eq_rpow,
    absMulHeight₁_eq_rpow, absMulHeight₁_eq_rpow,
    ← Real.mul_rpow (mulHeight₁_nonneg _) (mulHeight₁_nonneg _)]
  exact Real.rpow_le_rpow (mulHeight₁_nonneg _) (mulHeight₁_mul_le a b) (by positivity)

/-- Multiplicative triangle inequality `H(x + y) ≤ 2 * H(x) * H(y)` for `ℚ`-algebraic elements. -/
theorem absMulHeight₁_add_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absMulHeight₁ (x + y) ≤ 2 * absMulHeight₁ x * absMulHeight₁ y := by
  obtain ⟨K, _, a, b, rfl, rfl⟩ := TauCeti.exists_numberField_mem hx hy
  rw [show (a : F) + (b : F) = algebraMap K F (a + b) from rfl,
    show (a : F) = algebraMap K F a from rfl, show (b : F) = algebraMap K F b from rfl,
    absMulHeight₁_map, absMulHeight₁_map, absMulHeight₁_map, absMulHeight₁_eq_rpow,
    absMulHeight₁_eq_rpow, absMulHeight₁_eq_rpow,
    show (2 : ℝ) = ((2 : ℝ) ^ finrank ℚ K) ^ (finrank ℚ K : ℝ)⁻¹ from
      (Real.pow_rpow_inv_natCast (by norm_num) finrank_pos.ne').symm,
    ← Real.mul_rpow (by positivity) (mulHeight₁_nonneg _),
    ← Real.mul_rpow (by positivity) (mulHeight₁_nonneg _), ← totalWeight_eq_finrank]
  exact Real.rpow_le_rpow (mulHeight₁_nonneg _) (mulHeight₁_add_le a b) (by positivity)

/-- Multiplicative triangle inequality `H(x - y) ≤ 2 * H(x) * H(y)` for `ℚ`-algebraic elements. -/
theorem absMulHeight₁_sub_le {x y : F} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    absMulHeight₁ (x - y) ≤ 2 * absMulHeight₁ x * absMulHeight₁ y := by
  rw [sub_eq_add_neg, ← absMulHeight₁_neg y]; exact absMulHeight₁_add_le hx hy.neg

section IsAlgebraicField

variable [Algebra.IsAlgebraic ℚ F]

/-- Multiplicative submultiplicativity of `absMulHeight₁` in an algebraic extension of `ℚ`. -/
theorem absMulHeight₁_mul_le_of_isAlgebraic (x y : F) :
    absMulHeight₁ (x * y) ≤ absMulHeight₁ x * absMulHeight₁ y :=
  absMulHeight₁_mul_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Logarithmic subadditivity of `absLogHeight₁` in an algebraic extension of `ℚ`. -/
theorem absLogHeight₁_mul_le_of_isAlgebraic (x y : F) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y :=
  absLogHeight₁_mul_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Multiplicative triangle inequality for `absMulHeight₁` in an algebraic extension of `ℚ`. -/
theorem absMulHeight₁_add_le_of_isAlgebraic (x y : F) :
    absMulHeight₁ (x + y) ≤ 2 * absMulHeight₁ x * absMulHeight₁ y :=
  absMulHeight₁_add_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Logarithmic triangle inequality for `absLogHeight₁` in an algebraic extension of `ℚ`. -/
theorem absLogHeight₁_add_le_of_isAlgebraic (x y : F) :
    absLogHeight₁ (x + y) ≤ Real.log 2 + absLogHeight₁ x + absLogHeight₁ y :=
  absLogHeight₁_add_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Multiplicative subtraction bound for `absMulHeight₁` in an algebraic extension of `ℚ`. -/
theorem absMulHeight₁_sub_le_of_isAlgebraic (x y : F) :
    absMulHeight₁ (x - y) ≤ 2 * absMulHeight₁ x * absMulHeight₁ y :=
  absMulHeight₁_sub_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

/-- Logarithmic subtraction bound for `absLogHeight₁` in an algebraic extension of `ℚ`. -/
theorem absLogHeight₁_sub_le_of_isAlgebraic (x y : F) :
    absLogHeight₁ (x - y) ≤ Real.log 2 + absLogHeight₁ x + absLogHeight₁ y :=
  absLogHeight₁_sub_le (Algebra.IsAlgebraic.isAlgebraic x) (Algebra.IsAlgebraic.isAlgebraic y)

end IsAlgebraicField

/-- **Sharpness of `IsAlgebraic ℚ` on `RatFunc ℚ`**: `X` and `100 - X` are transcendental over
`ℚ`, so their totalized absolute logarithmic heights vanish, while `h(X + (100 - X)) = log 100 >
log 2 + h(X) + h(100 - X)`. -/
theorem exists_not_isAlgebraic_absLogHeight₁_add_gt :
    ¬ IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) ∧ ¬ IsAlgebraic ℚ (100 - RatFunc.X : RatFunc ℚ) ∧
      absLogHeight₁ (RatFunc.X : RatFunc ℚ) = 0 ∧
      absLogHeight₁ (100 - RatFunc.X : RatFunc ℚ) = 0 ∧
      Real.log 2 + absLogHeight₁ (RatFunc.X : RatFunc ℚ) +
        absLogHeight₁ (100 - RatFunc.X : RatFunc ℚ) <
        absLogHeight₁ ((RatFunc.X : RatFunc ℚ) + (100 - RatFunc.X)) := by
  have hX : ¬ IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) := by
    have htr := @transcendental_iff ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
      RatFunc.X |>.mp (RatFunc.transcendental_X (K := ℚ))
    have halg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
        RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
    rintro ⟨p, hp, hpe⟩; rw [halg] at hpe; exact hp (htr p hpe)
  have h100X : ¬ IsAlgebraic ℚ (100 - RatFunc.X : RatFunc ℚ) := fun h ↦
    hX (by simpa [sub_sub_cancel] using (isAlgebraic_natCast (R := ℚ) (A := RatFunc ℚ) 100).sub h)
  have hzero (z : RatFunc ℚ) (hz : ¬ IsAlgebraic ℚ z) : absLogHeight₁ z = 0 := by
    rw [absLogHeight₁, TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight,
      TauCeti.absoluteProjectiveTupleHeight_of_not_isIntegral (i := 0)
        (isAlgebraic_iff_isIntegral.not.mp hz), Real.log_one]
  refine ⟨hX, h100X, hzero _ hX, hzero _ h100X, ?_⟩
  rw [hzero _ hX, hzero _ h100X, add_zero, add_zero, add_sub_cancel,
    show absLogHeight₁ (100 : RatFunc ℚ) = Real.log 100 by
      simp]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end ScalarArithmetic

/-! ### Linear polynomial Weil height invariance -/

section LinearPoly

/-- Additive Weil height distortion bound for a linear polynomial `l`:
`log 2 + absLogHeight₁ (l.coeff 1) + absLogHeight₁ (l.coeff 0)`. -/
noncomputable def linearHeightConst {K : Type*} [Field K] [CharZero K] (l : K[X]) : ℝ :=
  Real.log 2 + absLogHeight₁ (l.coeff 1) + absLogHeight₁ (l.coeff 0)

/-- Unfolding formula for `NumberField.linearHeightConst`. -/
theorem linearHeightConst_def {K : Type*} [Field K] [CharZero K] (l : K[X]) :
    linearHeightConst l = Real.log 2 + absLogHeight₁ (l.coeff 1) + absLogHeight₁ (l.coeff 0) := by
  rfl

@[simp]
theorem linearHeightConst_C {K : Type*} [Field K] [CharZero K] (c : K) :
    linearHeightConst (Polynomial.C c) = Real.log 2 + absLogHeight₁ c := by
  simp [linearHeightConst_def]

@[simp]
theorem linearHeightConst_X {K : Type*} [Field K] [CharZero K] :
    linearHeightConst (Polynomial.X : K[X]) = Real.log 2 := by
  simp [linearHeightConst_def]

/-- `NumberField.linearHeightConst l` is strictly positive for every `l : K[X]`. -/
theorem linearHeightConst_pos {K : Type*} [Field K] [CharZero K] (l : K[X]) :
    0 < linearHeightConst l := by
  rw [linearHeightConst_def]
  linarith [Real.log_pos one_lt_two, zero_le_absLogHeight₁ (l.coeff 1),
    zero_le_absLogHeight₁ (l.coeff 0)]

/-- For a degree-one polynomial `l` with `ℚ`-algebraic coefficients over a characteristic-zero
field `K`, every `ℚ`-algebraic `x` in any characteristic-zero extension `L / K` satisfies
`|h(l(x)) - h(x)| ≤ linearHeightConst l`. -/
theorem abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one
    {K : Type*} [Field K] [CharZero K] {l : K[X]} (hl : l.natDegree = 1)
    (ha1 : IsAlgebraic ℚ (l.coeff 1)) (ha0 : IsAlgebraic ℚ (l.coeff 0))
    {L : Type*} [Field L] [CharZero L] [Algebra K L] {x : L} (hx : IsAlgebraic ℚ x) :
    |absLogHeight₁ (Polynomial.aeval x l) - absLogHeight₁ x| ≤ linearHeightConst l := by
  have ha₁_ne : l.coeff 1 ≠ 0 := by
    rw [← hl]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
  let f : K →+* L := algebraMap K L
  let a₁ : L := f (l.coeff 1); let a₀ : L := f (l.coeff 0)
  have hfa1 : IsAlgebraic ℚ a₁ := IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K L) ha1
  have hfa0 : IsAlgebraic ℚ a₀ := IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K L) ha0
  have hev : Polynomial.aeval x l = a₁ * x + a₀ := by
    nth_rewrite 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hl.le]; simp [f, a₁, a₀]
  have hupp : absLogHeight₁ (Polynomial.aeval x l) ≤ absLogHeight₁ x + linearHeightConst l := by
    rw [hev]
    calc absLogHeight₁ (a₁ * x + a₀)
        ≤ Real.log 2 + absLogHeight₁ (a₁ * x) + absLogHeight₁ a₀ :=
          absLogHeight₁_add_le (hfa1.mul hx) hfa0
      _ ≤ Real.log 2 + (absLogHeight₁ a₁ + absLogHeight₁ x) + absLogHeight₁ a₀ := by
          gcongr; exact absLogHeight₁_mul_le hfa1 hx
      _ = absLogHeight₁ x + linearHeightConst l := by
          simp only [linearHeightConst_def, a₁, a₀, f, absLogHeight₁_map]; ring
  have hev_alg : IsAlgebraic ℚ (Polynomial.aeval x l) := hev ▸ (hfa1.mul hx).add hfa0
  have hlow : absLogHeight₁ x ≤ absLogHeight₁ (Polynomial.aeval x l) + linearHeightConst l := by
    nth_rewrite 1 [show x = a₁⁻¹ * (Polynomial.aeval x l - a₀) by
      rw [hev, add_sub_cancel_right, inv_mul_cancel_left₀ ((map_ne_zero f).mpr ha₁_ne)]]
    calc absLogHeight₁ (a₁⁻¹ * (Polynomial.aeval x l - a₀))
        ≤ absLogHeight₁ a₁⁻¹ + absLogHeight₁ (Polynomial.aeval x l - a₀) :=
          absLogHeight₁_mul_le hfa1.inv (hev_alg.sub hfa0)
      _ ≤ absLogHeight₁ a₁ +
            (Real.log 2 + absLogHeight₁ (Polynomial.aeval x l) + absLogHeight₁ a₀) := by
          rw [absLogHeight₁_inv]; gcongr; exact absLogHeight₁_sub_le hev_alg hfa0
      _ = absLogHeight₁ (Polynomial.aeval x l) + linearHeightConst l := by
          simp only [linearHeightConst_def, a₁, a₀, f, absLogHeight₁_map]; ring
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Specialization of `abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one` to `Polynomial.eval`. -/
theorem abs_absLogHeight₁_eval_sub_le_of_natDegree_eq_one
    {K : Type*} [Field K] [CharZero K] {l : K[X]} (hl : l.natDegree = 1)
    (ha1 : IsAlgebraic ℚ (l.coeff 1)) (ha0 : IsAlgebraic ℚ (l.coeff 0))
    {x : K} (hx : IsAlgebraic ℚ x) :
    |absLogHeight₁ (l.eval x) - absLogHeight₁ x| ≤ linearHeightConst l := by
  simpa using abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one hl ha1 ha0 (L := K) hx

/-- Existential uniform linear Weil height invariance across extensions `L / K`. -/
theorem exists_pos_abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one
    {K : Type*} [Field K] [CharZero K] {l : K[X]} (hl : l.natDegree = 1)
    (ha1 : IsAlgebraic ℚ (l.coeff 1)) (ha0 : IsAlgebraic ℚ (l.coeff 0)) :
    ∃ c > 0, ∀ {L : Type*} [Field L] [CharZero L] [Algebra K L] {x : L},
      IsAlgebraic ℚ x → |absLogHeight₁ (Polynomial.aeval x l) - absLogHeight₁ x| ≤ c :=
  ⟨linearHeightConst l, linearHeightConst_pos l,
    fun {_ _ _ _ _} hx ↦ abs_absLogHeight₁_aeval_sub_le_of_natDegree_eq_one hl ha1 ha0 hx⟩

end LinearPoly

end NumberField

/-! ### Explicit bivariate Nullstellensatz cofactors and relative univariate height bounds -/

namespace Polynomial

section BivariateNullstellensatz

variable {K : Type*} [Field K]

private noncomputable def homogenizeNormalized (P : K[X]) (d : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C P.leadingCoeff⁻¹ * P.homogenize d

private noncomputable def homogenizeDiff (P : K[X]) (d : ℕ) : MvPolynomial (Fin 2) K :=
  homogenizeNormalized P d - MvPolynomial.X 0 ^ d

private noncomputable def homogenizeQuot (P : K[X]) (d : ℕ) : MvPolynomial (Fin 2) K :=
  ∑ s ∈ (homogenizeDiff P d).support,
    MvPolynomial.monomial (s - Finsupp.single 1 1) ((homogenizeDiff P d).coeff s)

private lemma isHomogeneous_homogenizeDiff (P : K[X]) (d : ℕ) :
    (homogenizeDiff P d).IsHomogeneous d :=
  ((P.isHomogeneous_homogenize).C_mul P.leadingCoeff⁻¹).sub (MvPolynomial.isHomogeneous_X_pow 0 d)

private lemma one_le_one_of_mem_support_homogenizeDiff {P : K[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : P.natDegree = d) {s : Fin 2 →₀ ℕ} (hs : s ∈ (homogenizeDiff P d).support) :
    1 ≤ s 1 ∧ s 0 + s 1 = d := by
  have hdeg_s : s 0 + s 1 = d := by
    have hsum := (isHomogeneous_homogenizeDiff P d).degree_eq_sum_deg_support hs
    simp only [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hsum; omega
  refine ⟨?_, hdeg_s⟩
  by_contra h1
  have hseq : s = Finsupp.single 0 d := by ext i; fin_cases i <;> simp <;> omega
  have hP : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hs0 : (Finsupp.single (0 : Fin 2) d) 0 + (Finsupp.single (0 : Fin 2) d) 1 = d := by simp
  have hcz : (homogenizeDiff P d).coeff (Finsupp.single 0 d) = 0 := by
    have hsub : (homogenizeNormalized P d - MvPolynomial.X (0 : Fin 2) ^ d).coeff
          (Finsupp.single (0 : Fin 2) d) =
        (homogenizeNormalized P d).coeff (Finsupp.single (0 : Fin 2) d) -
          (MvPolynomial.X (0 : Fin 2) ^ d).coeff (Finsupp.single (0 : Fin 2) d) := by
      simp only [AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply]
    rw [homogenizeDiff, hsub, homogenizeNormalized, MvPolynomial.coeff_C_mul,
      Polynomial.coeff_homogenize, ite_eq_left hs0, Finsupp.single_eq_same, ← hdeg,
      ← Polynomial.leadingCoeff, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP)]
    simp [MvPolynomial.X_pow_eq_monomial]
  rw [hseq, MvPolynomial.mem_support_iff, hcz] at hs; exact hs rfl

private lemma X_one_mul_homogenizeQuot {P : K[X]} {d : ℕ} (hd : 1 ≤ d) (hdeg : P.natDegree = d) :
    MvPolynomial.X 1 * homogenizeQuot P d = homogenizeDiff P d := by
  rw [homogenizeQuot, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans (homogenizeDiff P d).support_sum_monomial_coeff
  have h1 := (one_le_one_of_mem_support_homogenizeDiff hd hdeg hs).1
  have hadd : Finsupp.single (1 : Fin 2) 1 + (s - Finsupp.single 1 1) = s := by
    ext i; fin_cases i <;> simp; omega
  rw [← pow_one (MvPolynomial.X (1 : Fin 2)), MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, hadd]

private lemma isHomogeneous_homogenizeQuot {P : K[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : P.natDegree = d) : (homogenizeQuot P d).IsHomogeneous (d - 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ MvPolynomial.isHomogeneous_monomial _ ?_
  have ⟨h1, hsum⟩ := one_le_one_of_mem_support_homogenizeDiff hd hdeg hs
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fin.sum_univ_two]
  simp only [smul_eq_mul, mul_one, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
    Fin.reduceEq, ite_false, tsub_zero, ite_true]
  omega

/-- Explicit first cofactor for `(P.homogenize d, X 1 ^ d)` of homogeneous degree `d * (d - 1)`. -/
noncomputable def homogenizeCofactorZero (P : K[X]) (d : ℕ) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C P.leadingCoeff⁻¹ * ∑ k ∈ Finset.range d,
    homogenizeNormalized P d ^ k * (-homogenizeDiff P d) ^ (d - 1 - k) *
      ((d.choose (k + 1) : ℕ) : MvPolynomial (Fin 2) K)

/-- Unfolding formula for `Polynomial.homogenizeCofactorZero`. -/
theorem homogenizeCofactorZero_def (P : K[X]) (d : ℕ) :
    homogenizeCofactorZero P d =
      MvPolynomial.C P.leadingCoeff⁻¹ * ∑ k ∈ Finset.range d,
        (MvPolynomial.C P.leadingCoeff⁻¹ * P.homogenize d) ^ k *
          (-(MvPolynomial.C P.leadingCoeff⁻¹ * P.homogenize d - MvPolynomial.X 0 ^ d)) ^
            (d - 1 - k) * ((d.choose (k + 1) : ℕ) : MvPolynomial (Fin 2) K) := by rfl

/-- Explicit second cofactor for `(P.homogenize d, X 1 ^ d)` of degree `d * (d - 1)`. -/
noncomputable def homogenizeCofactorOne (P : K[X]) (d : ℕ) : MvPolynomial (Fin 2) K :=
  (-1 : MvPolynomial (Fin 2) K) ^ d * homogenizeQuot P d ^ d

/-- `Polynomial.homogenizeCofactorZero P d` is homogeneous of degree `d * (d - 1)`. -/
theorem isHomogeneous_homogenizeCofactorZero (P : K[X]) (d : ℕ) :
    (homogenizeCofactorZero P d).IsHomogeneous (d * (d - 1)) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [homogenizeCofactorZero, MvPolynomial.isHomogeneous_zero]
  refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_).C_mul _
  have hc : ((d.choose (k + 1) : ℕ) : MvPolynomial (Fin 2) K).IsHomogeneous 0 := by
    rw [← map_natCast (MvPolynomial.C (R := K) (σ := Fin 2))]
    exact MvPolynomial.isHomogeneous_C _ _
  have hprod := ((((P.isHomogeneous_homogenize (n := d)).C_mul P.leadingCoeff⁻¹).pow k).mul
    (((isHomogeneous_homogenizeDiff P d).neg).pow (d - 1 - k))).mul hc
  rwa [add_zero, show d * k + d * (d - 1 - k) = d * (d - 1) by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))]] at hprod

/-- For `1 ≤ d` and `P.natDegree = d`, `homogenizeCofactorOne P d` has degree `d * (d - 1)`. -/
theorem isHomogeneous_homogenizeCofactorOne {P : K[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : P.natDegree = d) : (homogenizeCofactorOne P d).IsHomogeneous (d * (d - 1)) := by
  have hneg1 : ((-1 : MvPolynomial (Fin 2) K) ^ d).IsHomogeneous 0 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, ← map_pow]; exact MvPolynomial.isHomogeneous_C _ _
  have hq := hneg1.mul ((isHomogeneous_homogenizeQuot hd hdeg).pow d)
  rwa [zero_add, Nat.mul_comm] at hq

/-- **Explicit bivariate Nullstellensatz identity**: for `1 ≤ d` and `P.natDegree = d`,
`q₀ * P.homogenize d + q₁ * X 1 ^ d = X 0 ^ (d * (d - 1) + d)`. -/
theorem homogenizeCofactor_mul_add {P : K[X]} {d : ℕ} (hd : 1 ≤ d) (hdeg : P.natDegree = d) :
    homogenizeCofactorZero P d * P.homogenize d +
        homogenizeCofactorOne P d * MvPolynomial.X 1 ^ d =
      MvPolynomial.X 0 ^ (d * (d - 1) + d) := by
  have hpow : d * (d - 1) + d = d * d := by
    rw [show d * (d - 1) + d = d * (d - 1 + 1) by rw [Nat.mul_add, mul_one], Nat.sub_add_cancel hd]
  rw [hpow, pow_mul, show MvPolynomial.X (0 : Fin 2) ^ d =
      homogenizeNormalized P d + (-homogenizeDiff P d) by rw [homogenizeDiff]; ring,
    add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  congr 1
  · rw [homogenizeCofactorZero, mul_right_comm, ← homogenizeNormalized, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show d - (k + 1) = d - 1 - k by omega, pow_succ']; ring
  · rw [← X_one_mul_homogenizeQuot hd hdeg, neg_eq_neg_one_mul, mul_pow, mul_pow,
      homogenizeCofactorOne]; ring

/-- Explicit `Fin 2 × Fin 2` Nullstellensatz cofactor matrix for `P.toTupleMvPolynomial` of
homogeneous degree `P.natDegree * (P.natDegree - 1)`. -/
noncomputable def toTupleMvPolynomialCofactor (P : K[X]) :
    Fin 2 × Fin 2 → MvPolynomial (Fin 2) K
  | (0, 0) => P.homogenizeCofactorZero P.natDegree
  | (0, 1) => P.homogenizeCofactorOne P.natDegree
  | (1, 0) => 0
  | (1, 1) => MvPolynomial.X 1 ^ (P.natDegree * (P.natDegree - 1))

@[simp]
theorem toTupleMvPolynomialCofactor_zero_zero (P : K[X]) :
    P.toTupleMvPolynomialCofactor (0, 0) = P.homogenizeCofactorZero P.natDegree := by rfl

@[simp]
theorem toTupleMvPolynomialCofactor_zero_one (P : K[X]) :
    P.toTupleMvPolynomialCofactor (0, 1) = P.homogenizeCofactorOne P.natDegree := by rfl

@[simp]
theorem toTupleMvPolynomialCofactor_one_zero (P : K[X]) :
    P.toTupleMvPolynomialCofactor (1, 0) = 0 := by rfl

@[simp]
theorem toTupleMvPolynomialCofactor_one_one (P : K[X]) :
    P.toTupleMvPolynomialCofactor (1, 1) =
      MvPolynomial.X 1 ^ (P.natDegree * (P.natDegree - 1)) := by rfl

/-- For `1 ≤ P.natDegree`, every entry of `P.toTupleMvPolynomialCofactor` is homogeneous of degree
`P.natDegree * (P.natDegree - 1)`. -/
theorem isHomogeneous_toTupleMvPolynomialCofactor {P : K[X]} (hP : 1 ≤ P.natDegree)
    (a : Fin 2 × Fin 2) :
    (P.toTupleMvPolynomialCofactor a).IsHomogeneous (P.natDegree * (P.natDegree - 1)) := by
  rcases a with ⟨k, j⟩
  fin_cases k <;> fin_cases j
  · exact isHomogeneous_homogenizeCofactorZero P P.natDegree
  · exact isHomogeneous_homogenizeCofactorOne hP rfl
  · exact MvPolynomial.isHomogeneous_zero (Fin 2) K _
  · exact MvPolynomial.isHomogeneous_X_pow 1 _

/-- For `1 ≤ P.natDegree`, `P.toTupleMvPolynomialCofactor` satisfies the Nullstellensatz identity
against `P.toTupleMvPolynomial`. -/
theorem sum_toTupleMvPolynomialCofactor_mul {P : K[X]} (hP : 1 ≤ P.natDegree) (k : Fin 2) :
    ∑ j : Fin 2, P.toTupleMvPolynomialCofactor (k, j) * P.toTupleMvPolynomial j =
      MvPolynomial.X k ^ (P.natDegree * (P.natDegree - 1) + P.natDegree) := by
  fin_cases k
  · simpa [Fin.sum_univ_two, toTupleMvPolynomial_zero_eq, toTupleMvPolynomial_one_eq] using
      homogenizeCofactor_mul_add hP rfl
  · simp [Fin.sum_univ_two, toTupleMvPolynomial_zero_eq, toTupleMvPolynomial_one_eq, ← pow_add]

end BivariateNullstellensatz

end Polynomial

namespace Height

private lemma toTupleMvPolynomial_eval_eq {K : Type*} [Field K] (P : K[X]) (x : K) :
    (fun j : Fin 2 ↦ (P.toTupleMvPolynomial j).eval ![x, 1]) = ![P.eval x, 1] := by
  ext j
  fin_cases j <;> simp [toTupleMvPolynomial_zero_eq, toTupleMvPolynomial_one_eq, eval_homogenize]

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- Explicit relative logarithmic Weil height upper bound for polynomial evaluation. -/
theorem logHeight₁_eval_le (P : K[X]) (x : K) :
    logHeight₁ (P.eval x) ≤
      Real.log (max (mulHeightBound P.toTupleMvPolynomial) 1) + P.natDegree * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← toTupleMvPolynomial_eval_eq P x]
  exact logHeight_eval_le P.isHomogeneous_toTupleMvPolynomial ![x, 1]

/-- Relative logarithmic Weil height lower bound for polynomial evaluation over any field with
admissible absolute values. -/
theorem exists_logHeight₁_eval_ge (P : K[X]) :
    ∃ C : ℝ, ∀ x : K, C + P.natDegree * logHeight₁ x ≤ logHeight₁ (P.eval x) := by
  by_cases hP : 1 ≤ P.natDegree
  · refine ⟨-Real.log (Nat.card (Fin 2) ^ totalWeight K *
        max (mulHeightBound P.toTupleMvPolynomialCofactor) 1), fun x ↦ ?_⟩
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← toTupleMvPolynomial_eval_eq P x]
    refine logHeight_eval_ge (P.isHomogeneous_toTupleMvPolynomialCofactor hP) _ fun k ↦ ?_
    simpa using congrArg (MvPolynomial.eval ![x, 1]) (P.sum_toTupleMvPolynomialCofactor_mul hP k)
  · have hdeg : P.natDegree = 0 := by omega
    exact ⟨0, fun x ↦ by simpa [hdeg] using zero_le_logHeight₁ (P.eval x)⟩

/-- Two-sided relative logarithmic Weil height bound for polynomial evaluation with a positive
constant depending only on `(K, P)`. -/
theorem exists_pos_abs_logHeight₁_eval_sub_le (P : K[X]) :
    ∃ C > 0, ∀ x : K, |logHeight₁ (P.eval x) - P.natDegree * logHeight₁ x| ≤ C := by
  obtain ⟨C₂, hC₂⟩ := exists_logHeight₁_eval_ge P
  let C₁ := Real.log (max (mulHeightBound P.toTupleMvPolynomial) 1)
  refine ⟨max 1 (max C₁ (-C₂)), by positivity, fun x ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [logHeight₁_eval_le P x, le_max_left C₁ (-C₂), le_max_right (1 : ℝ) (max C₁ (-C₂))]
  · linarith [hC₂ x, le_max_right C₁ (-C₂), le_max_right (1 : ℝ) (max C₁ (-C₂))]

end Height

/-! ### Uniform algebraic-extension Weil height bounds -/

namespace NumberField

section MvPolyUniform

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def mvPolyCoeffTuple {ι ι' : Type*} (p : ι' → MvPolynomial ι K) :
    Option (Σ j : ι', (p j).support) → K
  | none => 1
  | some ⟨j, s⟩ => (p j).coeff s.val

/-- Explicit nonnegative constant depending only on `(K, p)` dominating the projective height
distortion of a homogeneous polynomial map `p : ι' → MvPolynomial ι K` over all extensions. -/
noncomputable def mvPolyHeightConst {ι ι' : Type*} (p : ι' → MvPolynomial ι K) : ℝ :=
  Real.log (max ((∏ v : InfinitePlace K,
      (⨆ j : ι', (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult) *
      mulHeight (mvPolyCoeffTuple p)) 1) / finrank ℚ K

/-- `NumberField.mvPolyHeightConst p` is nonnegative for every polynomial family `p`. -/
theorem mvPolyHeightConst_nonneg {ι ι' : Type*} (p : ι' → MvPolynomial ι K) :
    0 ≤ mvPolyHeightConst p :=
  div_nonneg (Real.log_nonneg (le_max_right _ _)) (Nat.cast_nonneg _)

@[simp]
theorem mvPolyHeightConst_zero {ι ι' : Type*} :
    mvPolyHeightConst (0 : ι' → MvPolynomial ι K) = 0 := by
  simp [mvPolyHeightConst]

private lemma log_max_mulHeightBound_map_div_le {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {ι ι' : Type*} [Finite ι'] (p : ι' → MvPolynomial ι K) :
    Real.log (max (mulHeightBound (fun j ↦ MvPolynomial.map (algebraMap K E) (p j))) 1) /
        finrank ℚ E ≤ mvPolyHeightConst p := by
  classical
  let f := algebraMap K E
  let pE : ι' → MvPolynomial ι E := fun j ↦ MvPolynomial.map f (p j)
  have hmax_le : max (mulHeightBound pE) 1 ≤
      (max ((∏ v : InfinitePlace K,
          (⨆ j : ι', (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult) *
          mulHeight (mvPolyCoeffTuple p)) 1) ^ finrank K E := by
    rcases isEmpty_or_nonempty ι' with hι' | hι'
    · rw [show pE = 0 from Subsingleton.elim _ _, max_mulHeightBound_zero_one_eq_one]
      exact one_le_pow₀ (le_max_right _ _)
    have harch : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue E ℝ ↦
        ⨆ j, (AddMonoidAlgebra.coeff (pE j)).sum (fun _ c ↦ v c)).prod =
        (∏ v : InfinitePlace K,
          (⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult) ^ finrank K E := by
      rw [prod_archAbsVal_eq]
      have hstep (v : InfinitePlace E) :
          (⨆ j, (AddMonoidAlgebra.coeff (pE j)).sum (fun _ c ↦ v.val c)) =
            ⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ (v.comap f) c) :=
        iSup_congr fun j ↦ by
          rw [MvPolynomial.sum_def, MvPolynomial.sum_def,
            MvPolynomial.support_map_of_injective (p j) f.injective]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [InfinitePlace.comap_apply, MvPolynomial.coeff_map]; rfl
      simp_rw [hstep]
      rw [InfinitePlace.prod_comap_pow_mult
        (fun v : InfinitePlace K ↦ ⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c))]
      simp_rw [pow_mul, Finset.prod_pow]
    have hnon_le (w : FinitePlace E) :
        ⨆ j, max (⨆ s : (pE j).support, w ((pE j).coeff s)) 1 ≤
          ⨆ k, w (f (mvPolyCoeffTuple p k)) :=
      Real.iSup_le (fun j ↦ max_le
        (Real.iSup_le (fun s ↦ by
          have hs : s.val ∈ (p j).support := MvPolynomial.support_map_subset _ _ s.property
          rw [show (pE j).coeff s.val =
            f ((p j).coeff s.val) from MvPolynomial.coeff_map f (p j) s.val]
          exact Finite.le_ciSup_of_le (some ⟨j, ⟨s.val, hs⟩⟩) le_rfl)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
        (Finite.le_ciSup_of_le none (by simp [mvPolyCoeffTuple])))
        (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    have hsup_lhs : (fun w : FinitePlace E ↦
        ⨆ j, max (⨆ s : (pE j).support, w ((pE j).coeff s)) 1).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.iSup fun j ↦ by
        rcases isEmpty_or_nonempty (pE j).support with hs | hs
        · simp only [Real.iSup_of_isEmpty, zero_le_one, sup_of_le_right]
          exact Function.hasFiniteMulSupport_fun_one
        exact (Function.HasFiniteMulSupport.iSup fun s : (pE j).support ↦
          FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp s.property)).max
          Function.hasFiniteMulSupport_fun_one
    have hsup_rhs : (fun w : FinitePlace E ↦
        ⨆ k, w (f (mvPolyCoeffTuple p k))).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.iSup fun k ↦ by
        rcases k with _ | ⟨j, s⟩
        · simp [mvPolyCoeffTuple, Function.HasFiniteMulSupport]
        · exact FinitePlace.hasFiniteMulSupport
            ((map_ne_zero f).mpr (MvPolynomial.mem_support_iff.mp s.property))
    have hfin_le : (∏ᶠ w : FinitePlace E,
        ⨆ j, max (⨆ s : (pE j).support, w ((pE j).coeff s)) 1) ≤
        mulHeight (mvPolyCoeffTuple p) ^ finrank K E :=
      calc _ ≤ ∏ᶠ w : FinitePlace E, ⨆ k, w (f (mvPolyCoeffTuple p k)) :=
            finprod_le_finprod₀ hsup_lhs (fun _ ↦ Real.iSup_nonneg fun _ ↦ by positivity)
              hsup_rhs hnon_le
        _ ≤ (∏ v : InfinitePlace E, (⨆ k, v (f (mvPolyCoeffTuple p k))) ^ v.mult) *
              ∏ᶠ w : FinitePlace E, ⨆ k, w (f (mvPolyCoeffTuple p k)) :=
            le_mul_of_one_le_left
              (finprod_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
              (Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀
                (Finite.le_ciSup_of_le none (by simp [mvPolyCoeffTuple])))
        _ = mulHeight (f ∘ mvPolyCoeffTuple p) :=
            (mulHeight_eq (Function.ne_iff.mpr ⟨none, by simp [mvPolyCoeffTuple]⟩)).symm
        _ = mulHeight (mvPolyCoeffTuple p) ^ finrank K E := mulHeight_algebraMap _
    have harch_nonneg : 0 ≤ ∏ v : InfinitePlace K,
        (⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg
        (Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg' fun _ ↦ apply_nonneg _ _) _
    have hmb_le : mulHeightBound pE ≤
        ((∏ v : InfinitePlace K,
            (⨆ j, (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult) *
          mulHeight (mvPolyCoeffTuple p)) ^ finrank K E := by
      rw [mulHeightBound_eq, harch, prod_nonarchAbsVal_eq (fun v : AbsoluteValue E ℝ ↦
          ⨆ j, max (⨆ s : (pE j).support, v ((pE j).coeff s)) 1), mul_pow]
      exact mul_le_mul_of_nonneg_left hfin_le (pow_nonneg harch_nonneg _)
    exact max_le (hmb_le.trans (pow_le_pow_left₀ (mul_nonneg harch_nonneg (mulHeight_pos _).le)
      (le_max_left _ _) _)) (one_le_pow₀ (le_max_right _ _))
  have hbound : Real.log (max (mulHeightBound pE) 1) ≤ finrank K E * Real.log (max
      ((∏ v : InfinitePlace K,
        (⨆ j : ι', (AddMonoidAlgebra.coeff (p j)).sum (fun _ c ↦ v c)) ^ v.mult) *
        mulHeight (mvPolyCoeffTuple p)) 1) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hmax_le
  rw [← finrank_mul_finrank ℚ K E, Nat.cast_mul, mvPolyHeightConst]
  calc Real.log (max (mulHeightBound pE) 1) / (finrank ℚ K * finrank K E)
      ≤ _ / (finrank ℚ K * finrank K E) := div_le_div_of_nonneg_right hbound (by positivity)
    _ = _ := by have : (finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'; field_simp

private lemma log_absoluteProjectiveTupleHeight_aeval_eq_div {ι ι' : Type*} [Finite ι] [Finite ι']
    (p : ι' → MvPolynomial ι K) {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {x : ι → L} (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ (E : IntermediateField K L) (_ : NumberField E) (y : ι → E),
      (∀ i, algebraMap E L (y i) = x i) ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight x) = logHeight y / finrank ℚ E ∧
      Real.log (TauCeti.absoluteProjectiveTupleHeight (fun j ↦ MvPolynomial.aeval x (p j))) =
        logHeight (fun j ↦ (MvPolynomial.map (algebraMap K E) (p j)).eval y) / finrank ℚ E := by
  let E := IntermediateField.adjoin K (Set.range x)
  have hfdK : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i, rfl⟩; exact (IsAlgebraic.tower_top K (hx i)).isIntegral)
  have hfdQ : FiniteDimensional ℚ E := Module.Finite.trans (R := ℚ) K E
  have hnfE : NumberField E := {}
  let y : ι → E := fun i ↦ ⟨x i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have heval : (fun j ↦ MvPolynomial.aeval x (p j)) =
      algebraMap E L ∘ (fun j ↦ (MvPolynomial.map (algebraMap K E) (p j)).eval y) := by
    ext j; simp only [Function.comp_apply, MvPolynomial.eval_map]
    rw [MvPolynomial.aeval_def, IsScalarTower.algebraMap_eq K E L, MvPolynomial.hom_eval₂]; rfl
  refine ⟨E, hnfE, y, fun _ ↦ rfl, ?_, ?_⟩
  · rw [show x = algebraMap E L ∘ y from rfl, TauCeti.absoluteProjectiveTupleHeight_comp,
      TauCeti.absoluteProjectiveTupleHeight_eq, Real.log_rpow (mulHeight_pos _), inv_mul_eq_div,
      logHeight_eq_log_mulHeight]
  · rw [heval, TauCeti.absoluteProjectiveTupleHeight_comp, TauCeti.absoluteProjectiveTupleHeight_eq,
      Real.log_rpow (mulHeight_pos _), inv_mul_eq_div, logHeight_eq_log_mulHeight]

/-- **Uniform algebraic-extension upper bound** for homogeneous polynomial evaluation:
for a fixed number field `K` and homogeneous family `p : ι' → MvPolynomial ι K` of degree `N`,
`log (absoluteProjectiveTupleHeight (aeval x ∘ p)) ≤ mvPolyHeightConst p + N * log
(absoluteProjectiveTupleHeight x)` across all extensions `L / K` and `ℚ`-algebraic `x : ι → L`. -/
theorem log_absoluteProjectiveTupleHeight_aeval_le {ι ι' : Type*} [Finite ι] [Finite ι']
    {N : ℕ} {p : ι' → MvPolynomial ι K} (hp : ∀ j, (p j).IsHomogeneous N)
    {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {x : ι → L} (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    Real.log (TauCeti.absoluteProjectiveTupleHeight (fun j ↦ MvPolynomial.aeval x (p j))) ≤
      mvPolyHeightConst p + N * Real.log (TauCeti.absoluteProjectiveTupleHeight x) := by
  obtain ⟨E, _, y, _, hx_eq, hp_eq⟩ := log_absoluteProjectiveTupleHeight_aeval_eq_div p hx
  rw [hx_eq, hp_eq]
  have hle := div_le_div_of_nonneg_right
    (logHeight_eval_le (fun j ↦ (hp j).map (algebraMap K E)) y) (Nat.cast_nonneg (finrank ℚ E))
  rw [add_div, mul_div_assoc] at hle
  linarith [log_max_mulHeightBound_map_div_le (E := E) p]

/-- Explicit nonnegative two-sided constant depending only on `(K, p, q)` for a homogeneous
polynomial family `p` admitting a homogeneous Nullstellensatz cofactor family `q`. -/
noncomputable def mvPolyTwoSidedConst {ι ι' : Type*}
    (p : ι' → MvPolynomial ι K) (q : ι × ι' → MvPolynomial ι K) : ℝ :=
  max (mvPolyHeightConst p) (Real.log (Nat.card ι') + mvPolyHeightConst q)

/-- Unfolding formula for `NumberField.mvPolyTwoSidedConst`. -/
theorem mvPolyTwoSidedConst_def {ι ι' : Type*}
    (p : ι' → MvPolynomial ι K) (q : ι × ι' → MvPolynomial ι K) :
    mvPolyTwoSidedConst p q =
      max (mvPolyHeightConst p) (Real.log (Nat.card ι') + mvPolyHeightConst q) := by rfl

/-- `NumberField.mvPolyTwoSidedConst p q` is nonnegative. -/
theorem mvPolyTwoSidedConst_nonneg {ι ι' : Type*}
    (p : ι' → MvPolynomial ι K) (q : ι × ι' → MvPolynomial ι K) :
    0 ≤ mvPolyTwoSidedConst p q :=
  le_max_of_le_left (mvPolyHeightConst_nonneg p)

/-- **Uniform algebraic-extension two-sided bound** for homogeneous polynomial maps admitting a
homogeneous Nullstellensatz witness `q : ι × ι' → MvPolynomial ι K`. -/
theorem abs_log_absoluteProjectiveTupleHeight_aeval_sub_le {ι ι' : Type*} [Finite ι]
    [Fintype ι'] {M N : ℕ} {p : ι' → MvPolynomial ι K} (hp : ∀ j, (p j).IsHomogeneous N)
    {q : ι × ι' → MvPolynomial ι K} (hq : ∀ a, (q a).IsHomogeneous M)
    (hpq : ∀ k : ι, ∑ j, q (k, j) * p j = MvPolynomial.X k ^ (M + N))
    {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {x : ι → L} (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    |Real.log (TauCeti.absoluteProjectiveTupleHeight (fun j ↦ MvPolynomial.aeval x (p j))) -
        N * Real.log (TauCeti.absoluteProjectiveTupleHeight x)| ≤
      mvPolyTwoSidedConst p q := by
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · have hx0 : x = 0 := funext fun k ↦ by
      have hk := congrArg (MvPolynomial.aeval x) (hpq k)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, map_pow,
        MvPolynomial.aeval_X] at hk
      exact eq_zero_of_pow_eq_zero hk.symm
    simp only [hx0, TauCeti.absoluteProjectiveTupleHeight_zero,
      TauCeti.absoluteProjectiveTupleHeight_eq_one_of_subsingleton, Real.log_one, mul_zero,
      sub_zero, abs_zero]
    exact mvPolyTwoSidedConst_nonneg p q
  obtain ⟨E, _, y, _, hx_eq, hp_eq⟩ := log_absoluteProjectiveTupleHeight_aeval_eq_div p hx
  have h_id (k : ι) : ∑ j, (MvPolynomial.map (algebraMap K E) (q (k, j))).eval y *
      (MvPolynomial.map (algebraMap K E) (p j)).eval y = y k ^ (M + N) := by
    simpa [map_sum, map_mul, map_pow] using
      congrArg (fun P ↦ (MvPolynomial.map (algebraMap K E) P).eval y) (hpq k)
  have hE_pos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have hcard : (Nat.card ι' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hlow : -(Real.log (Nat.card ι') + mvPolyHeightConst q) +
      N * Real.log (TauCeti.absoluteProjectiveTupleHeight x) ≤
      Real.log (TauCeti.absoluteProjectiveTupleHeight (fun j ↦ MvPolynomial.aeval x (p j))) := by
    rw [hx_eq, hp_eq]
    have hge_div := div_le_div_of_nonneg_right
      (logHeight_eval_ge (fun a ↦ (hq a).map (algebraMap K E))
        (fun j ↦ MvPolynomial.map (algebraMap K E) (p j)) h_id) hE_pos.le
    rw [totalWeight_eq_finrank E, Real.log_mul (pow_ne_zero _ hcard) (by positivity),
      Real.log_pow, add_div, neg_add, add_div, mul_div_assoc, neg_div,
      mul_div_cancel_left₀ _ hE_pos.ne', neg_div] at hge_div
    linarith [log_max_mulHeightBound_map_div_le (E := E) q]
  have hupp := log_absoluteProjectiveTupleHeight_aeval_le hp hx
  have h1 := le_max_left (mvPolyHeightConst p) (Real.log (Nat.card ι') + mvPolyHeightConst q)
  have h2 := le_max_right (mvPolyHeightConst p) (Real.log (Nat.card ι') + mvPolyHeightConst q)
  rw [mvPolyTwoSidedConst_def]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end MvPolyUniform

section UnivariateAndTupleUniform

variable {K : Type*} [Field K] [NumberField K]

/-- Explicit positive constant depending only on `(K, P)` bounding
`|absLogHeight₁ (Polynomial.aeval x P) - P.natDegree * absLogHeight₁ x|` uniformly over all
characteristic-zero extensions `L / K` and all `ℚ`-algebraic `x : L`. -/
noncomputable def polyHeightConst (P : K[X]) : ℝ :=
  if 1 ≤ P.natDegree then
    mvPolyTwoSidedConst P.toTupleMvPolynomial P.toTupleMvPolynomialCofactor
  else max (absLogHeight₁ (P.coeff 0)) (Real.log 2)

/-- Unfolding formula for `NumberField.polyHeightConst`. -/
theorem polyHeightConst_def (P : K[X]) :
    polyHeightConst P =
      if 1 ≤ P.natDegree then
        mvPolyTwoSidedConst P.toTupleMvPolynomial P.toTupleMvPolynomialCofactor
      else max (absLogHeight₁ (P.coeff 0)) (Real.log 2) := by rfl

/-- `NumberField.polyHeightConst P` is strictly positive for every `P : K[X]`. -/
theorem polyHeightConst_pos (P : K[X]) : 0 < polyHeightConst P := by
  rw [polyHeightConst_def]
  split_ifs with hP
  · rw [mvPolyTwoSidedConst_def, Nat.card_fin, Nat.cast_ofNat]
    have hlog2 := Real.log_pos one_lt_two
    have hq := mvPolyHeightConst_nonneg P.toTupleMvPolynomialCofactor
    exact lt_max_of_lt_right (by linarith)
  · exact lt_of_lt_of_le (Real.log_pos one_lt_two) (le_max_right _ _)

/-- **Uniform algebraic-extension univariate polynomial Weil height bound**:
`|absLogHeight₁ (Polynomial.aeval x P) - P.natDegree * absLogHeight₁ x| ≤ polyHeightConst P`
for every characteristic-zero extension `L / K` and every `ℚ`-algebraic `x : L`. -/
theorem abs_absLogHeight₁_aeval_sub_le (P : K[X]) {L : Type*} [Field L] [CharZero L]
    [Algebra K L] {x : L} (hx : IsAlgebraic ℚ x) :
    |absLogHeight₁ (Polynomial.aeval x P) - P.natDegree * absLogHeight₁ x| ≤
      polyHeightConst P := by
  rw [polyHeightConst_def]
  split_ifs with hP
  · have hx' : ∀ i : Fin 2, IsAlgebraic ℚ (![x, (1 : L)] i) := fun i ↦ by
      fin_cases i; exacts [hx, isAlgebraic_one]
    have h := abs_log_absoluteProjectiveTupleHeight_aeval_sub_le
      P.isHomogeneous_toTupleMvPolynomial
      (P.isHomogeneous_toTupleMvPolynomialCofactor hP)
      (P.sum_toTupleMvPolynomialCofactor_mul hP) hx'
    have hLHS : (fun j : Fin 2 ↦ MvPolynomial.aeval ![x, (1 : L)] (P.toTupleMvPolynomial j)) =
        ![Polynomial.aeval x P, 1] := by
      ext j; fin_cases j
      · simp [toTupleMvPolynomial_zero_eq, Polynomial.aeval_homogenize_of_eq_one le_rfl]
      · simp [toTupleMvPolynomial_one_eq]
    rw [hLHS, ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight,
      ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight] at h
    simpa [absLogHeight₁] using h
  · have hdeg : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp [absLogHeight₁_map, abs_of_nonneg (zero_le_absLogHeight₁ (P.coeff 0))]

/-- Specialization of `abs_absLogHeight₁_aeval_sub_le` to `Polynomial.eval` over `K`. -/
theorem abs_absLogHeight₁_eval_sub_le (P : K[X]) (x : K) :
    |absLogHeight₁ (P.eval x) - P.natDegree * absLogHeight₁ x| ≤ polyHeightConst P := by
  simpa using abs_absLogHeight₁_aeval_sub_le P (L := K) (Algebra.IsAlgebraic.isAlgebraic x)

/-- Uniform height distortion constant for a finite set `ℱ : Finset K[X]`. -/
noncomputable def finsetPolyHeightConst (ℱ : Finset K[X]) : ℝ :=
  ⨆ P : ℱ, polyHeightConst P.val

/-- Unfolding formula for `NumberField.finsetPolyHeightConst`. -/
theorem finsetPolyHeightConst_def (ℱ : Finset K[X]) :
    finsetPolyHeightConst ℱ = ⨆ P : ℱ, polyHeightConst P.val := by rfl

/-- `NumberField.finsetPolyHeightConst ℱ` is nonnegative for every `ℱ : Finset K[X]`. -/
theorem finsetPolyHeightConst_nonneg (ℱ : Finset K[X]) : 0 ≤ finsetPolyHeightConst ℱ :=
  Real.iSup_nonneg fun P ↦ (polyHeightConst_pos P.val).le

/-- Monotonicity: `polyHeightConst P ≤ finsetPolyHeightConst ℱ` whenever `P ∈ ℱ`. -/
theorem polyHeightConst_le_finsetPolyHeightConst {ℱ : Finset K[X]} {P : K[X]} (hP : P ∈ ℱ) :
    polyHeightConst P ≤ finsetPolyHeightConst ℱ :=
  Finite.le_ciSup_of_le ⟨P, hP⟩ le_rfl

/-- Uniform Weil height distortion bound across all polynomials `P ∈ ℱ` and all `ℚ`-algebraic
elements `x` in arbitrary characteristic-zero extensions `L / K`. -/
theorem abs_absLogHeight₁_aeval_sub_le_finsetPolyHeightConst {ℱ : Finset K[X]} {P : K[X]}
    (hP : P ∈ ℱ) {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {x : L} (hx : IsAlgebraic ℚ x) :
    |absLogHeight₁ (Polynomial.aeval x P) - P.natDegree * absLogHeight₁ x| ≤
      finsetPolyHeightConst ℱ :=
  (abs_absLogHeight₁_aeval_sub_le P hx).trans (polyHeightConst_le_finsetPolyHeightConst hP)

private noncomputable def tupleHomog {m : ℕ} (F : Fin m → K[X]) (d : ℕ) :
    Fin (m + 1) → MvPolynomial (Fin (m + 1)) K :=
  Fin.cases (MvPolynomial.X 0 ^ d)
    (fun j ↦ MvPolynomial.rename ![j.succ, 0] ((F j).homogenize d))

private noncomputable def tupleHomogCofactor {m : ℕ} (F : Fin m → K[X]) (d : ℕ) :
    Fin (m + 1) × Fin (m + 1) → MvPolynomial (Fin (m + 1)) K :=
  fun a ↦ Fin.cases
    (Fin.cases (MvPolynomial.X 0 ^ (d * (d - 1))) (fun _ ↦ 0) a.2)
    (fun i ↦ Fin.cases (MvPolynomial.rename ![i.succ, 0] ((F i).homogenizeCofactorOne d))
      (fun j ↦ if j = i then MvPolynomial.rename ![i.succ, 0] ((F i).homogenizeCofactorZero d)
        else 0) a.2)
    a.1

omit [NumberField K] in
private lemma isHomogeneous_tupleHomog {m : ℕ} (F : Fin m → K[X]) (d : ℕ) (k : Fin (m + 1)) :
    (tupleHomog F d k).IsHomogeneous d := by
  induction k using Fin.cases with
  | zero => exact MvPolynomial.isHomogeneous_X_pow 0 d
  | succ j => exact ((F j).isHomogeneous_homogenize).rename_isHomogeneous

omit [NumberField K] in
private lemma isHomogeneous_tupleHomogCofactor {m d : ℕ} (hd : 1 ≤ d) {F : Fin m → K[X]}
    (hF : ∀ j, (F j).natDegree = d) (a : Fin (m + 1) × Fin (m + 1)) :
    (tupleHomogCofactor F d a).IsHomogeneous (d * (d - 1)) := by
  rcases a with ⟨k, l⟩
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact MvPolynomial.isHomogeneous_X_pow 0 _
    | succ _ => exact MvPolynomial.isHomogeneous_zero (Fin (m + 1)) K _
  | succ i =>
    induction l using Fin.cases with
    | zero => exact (isHomogeneous_homogenizeCofactorOne hd (hF i)).rename_isHomogeneous
    | succ j =>
      dsimp only [tupleHomogCofactor, Fin.cases_succ]; split_ifs
      · exact (isHomogeneous_homogenizeCofactorZero (F i) d).rename_isHomogeneous
      · exact MvPolynomial.isHomogeneous_zero (Fin (m + 1)) K _

omit [NumberField K] in
private lemma sum_tupleHomogCofactor_mul {m d : ℕ} (hd : 1 ≤ d) {F : Fin m → K[X]}
    (hF : ∀ j, (F j).natDegree = d) (k : Fin (m + 1)) :
    ∑ l : Fin (m + 1), tupleHomogCofactor F d (k, l) * tupleHomog F d l =
      MvPolynomial.X k ^ (d * (d - 1) + d) := by
  rw [Fin.sum_univ_succ]
  induction k using Fin.cases with
  | zero => simp [tupleHomogCofactor, tupleHomog, ← pow_add]
  | succ i =>
    simp only [tupleHomogCofactor, tupleHomog, Fin.cases_zero, Fin.cases_succ]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [ite_true]
    have hX1 : (MvPolynomial.X (0 : Fin (m + 1)) ^ d : MvPolynomial (Fin (m + 1)) K) =
        MvPolynomial.rename ![i.succ, 0] (MvPolynomial.X 1 ^ d) := by simp
    calc MvPolynomial.rename ![i.succ, 0] ((F i).homogenizeCofactorOne d) *
            MvPolynomial.X (0 : Fin (m + 1)) ^ d +
            MvPolynomial.rename ![i.succ, 0] ((F i).homogenizeCofactorZero d) *
            MvPolynomial.rename ![i.succ, 0] ((F i).homogenize d)
        = MvPolynomial.rename ![i.succ, 0]
            ((F i).homogenizeCofactorZero d * (F i).homogenize d +
              (F i).homogenizeCofactorOne d * MvPolynomial.X 1 ^ d) := by
          rw [hX1, map_add, map_mul, map_mul]; ring
      _ = MvPolynomial.X i.succ ^ (d * (d - 1) + d) := by
          rw [homogenizeCofactor_mul_add hd (hF i)]; simp

/-- Explicit nonnegative constant depending only on `(K, F)` bounding the projective affine Weil
height distortion of an equal-degree tuple `F : Fin m → K[X]` across all algebraic points over
extensions `L / K`. -/
noncomputable def tuplePolyHeightConst {m : ℕ} (F : Fin m → K[X]) : ℝ :=
  let d := ⨆ j, (F j).natDegree
  if 1 ≤ d then
    mvPolyTwoSidedConst (tupleHomog F d) (tupleHomogCofactor F d)
  else TauCeti.absoluteLogHeightAff (fun j ↦ (F j).coeff 0)

/-- `NumberField.tuplePolyHeightConst F` is nonnegative for every `F : Fin m → K[X]`. -/
theorem tuplePolyHeightConst_nonneg {m : ℕ} (F : Fin m → K[X]) : 0 ≤ tuplePolyHeightConst F := by
  dsimp only [tuplePolyHeightConst]
  split_ifs
  · exact mvPolyTwoSidedConst_nonneg _ _
  · exact TauCeti.absoluteLogHeightAff_nonneg _

/-- **Uniform algebraic-extension Weil height bound for equal-degree polynomial tuples**:
for any `F : Fin m → K[X]` whose coordinates all have degree `d`,
`|h_aff(j ↦ aeval (x j) (F j)) - d * h_aff(x)| ≤ tuplePolyHeightConst F` for every
characteristic-zero extension `L / K` and every `ℚ`-algebraic tuple `x : Fin m → L`. -/
theorem abs_absoluteLogHeightAff_aeval_sub_le {m d : ℕ} {F : Fin m → K[X]}
    (hF : ∀ j, (F j).natDegree = d)
    {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {x : Fin m → L} (hx : ∀ j, IsAlgebraic ℚ (x j)) :
    |TauCeti.absoluteLogHeightAff (fun j ↦ Polynomial.aeval (x j) (F j)) -
        d * TauCeti.absoluteLogHeightAff x| ≤
      tuplePolyHeightConst F := by
  rcases m with _ | m
  · rw [show (fun j : Fin 0 ↦ Polynomial.aeval (x j) (F j)) = 0 from Subsingleton.elim _ _,
      show x = 0 from Subsingleton.elim _ _,
      TauCeti.absoluteLogHeightAff_zero, mul_zero, sub_zero, abs_zero]
    exact tuplePolyHeightConst_nonneg F
  have hsup : (⨆ j : Fin (m + 1), (F j).natDegree) = d := by simp_rw [hF]; exact ciSup_const
  rcases d.eq_zero_or_pos with rfl | hd
  · have hFz : (fun j ↦ Polynomial.aeval (x j) (F j)) =
        algebraMap K L ∘ (fun j ↦ (F j).coeff 0) := by
      ext j; rw [Polynomial.eq_C_of_natDegree_eq_zero (hF j)]; simp
    dsimp only [tuplePolyHeightConst]
    rw [hsup, ite_eq_right (by omega), hFz, TauCeti.absoluteLogHeightAff_comp,
      Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg (TauCeti.absoluteLogHeightAff_nonneg _)]
  have hx' : ∀ k : Fin (m + 2), IsAlgebraic ℚ ((Fin.cons (1 : L) x : Fin (m + 2) → L) k) := by
    intro k; cases k using Fin.cases with
    | zero => exact isAlgebraic_one
    | succ j => exact hx j
  have hbound := abs_log_absoluteProjectiveTupleHeight_aeval_sub_le
    (isHomogeneous_tupleHomog F d) (isHomogeneous_tupleHomogCofactor hd hF)
    (sum_tupleHomogCofactor_mul hd hF) hx'
  have hLHS : (fun k : Fin (m + 2) ↦
        MvPolynomial.aeval (Fin.cons (1 : L) x : Fin (m + 2) → L) (tupleHomog F d k)) =
      (Fin.cons (1 : L) (fun j ↦ Polynomial.aeval (x j) (F j)) : Fin (m + 2) → L) := by
    ext k; cases k using Fin.cases with
    | zero => simp [tupleHomog]
    | succ j =>
      have hcomp : (Fin.cons (1 : L) x : Fin (m + 2) → L) ∘ ![j.succ, 0] = ![x j, (1 : L)] := by
        ext i; fin_cases i <;> simp
      simp [tupleHomog, MvPolynomial.aeval_rename, hcomp,
        Polynomial.aeval_homogenize_of_eq_one (hF j).le]
  rw [hLHS, ← TauCeti.absoluteLogHeightAff_def, ← TauCeti.absoluteLogHeightAff_def] at hbound
  have hconst : tuplePolyHeightConst F =
      mvPolyTwoSidedConst (tupleHomog F d) (tupleHomogCofactor F d) := by
    dsimp only [tuplePolyHeightConst]; rw [hsup, ite_eq_left (Nat.succ_le_of_lt hd)]
  rwa [hconst]

/-! ### Non-vacuity witnesses over `ℚ` -/

/-- Concrete `[Nontrivial]` witness over `ℚ`: `linearHeightConst (2 * X + 3 : ℚ[X]) = log 2 +
log 2 + log 3 > 0`. -/
theorem rat_linearHeightConst_witness :
    (2 * Polynomial.X + 3 : ℚ[X]).natDegree = 1 ∧
      linearHeightConst (2 * Polynomial.X + 3 : ℚ[X]) = Real.log 2 + Real.log 2 + Real.log 3 ∧
      0 < linearHeightConst (2 * Polynomial.X + 3 : ℚ[X]) := by
  refine ⟨by compute_degree!, ?_, linearHeightConst_pos _⟩
  have h2 : absLogHeight₁ (2 : ℚ) = Real.log 2 := absLogHeight₁_natCast 2
  have h3 : absLogHeight₁ (3 : ℚ) = Real.log 3 := absLogHeight₁_natCast 3
  rw [linearHeightConst_def, show (2 * Polynomial.X + 3 : ℚ[X]).coeff 1 = 2 by simp [coeff_X],
    show (2 * Polynomial.X + 3 : ℚ[X]).coeff 0 = 3 by simp, h2, h3]

/-- Concrete `[Nontrivial]` witness over `ℚ`: `X ^ 2 + 1 : ℚ[X]` has positive
`polyHeightConst` and uniform algebraic-extension bound across all extensions `L / ℚ`. -/
theorem rat_polyHeightConst_witness :
    (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 ∧
      0 < polyHeightConst (Polynomial.X ^ 2 + 1 : ℚ[X]) ∧
      ∀ {L : Type*} [Field L] [CharZero L] {x : L}, IsAlgebraic ℚ x →
        |absLogHeight₁ (Polynomial.aeval x (Polynomial.X ^ 2 + 1 : ℚ[X])) - 2 * absLogHeight₁ x| ≤
          polyHeightConst (Polynomial.X ^ 2 + 1 : ℚ[X]) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine ⟨hdeg, polyHeightConst_pos _, fun {_ _ _ _} hx ↦ ?_⟩
  have h := abs_absLogHeight₁_aeval_sub_le (Polynomial.X ^ 2 + 1 : ℚ[X]) hx
  rwa [hdeg, Nat.cast_ofNat] at h

/-- Concrete `[Nontrivial]` witness over `ℚ`: the equal-degree planar map
`![X ^ 2 + 1, X ^ 2 + 2] : Fin 2 → ℚ[X]` satisfies the uniform affine height bound across all
extensions `L / ℚ`. -/
theorem rat_tuplePolyHeightConst_witness :
    let F : Fin 2 → ℚ[X] := ![Polynomial.X ^ 2 + 1, Polynomial.X ^ 2 + 2]
    (∀ j, (F j).natDegree = 2) ∧ 0 ≤ tuplePolyHeightConst F ∧
      ∀ {L : Type*} [Field L] [CharZero L] {x : Fin 2 → L}, (∀ j, IsAlgebraic ℚ (x j)) →
        |TauCeti.absoluteLogHeightAff (fun j ↦ Polynomial.aeval (x j) (F j)) -
            2 * TauCeti.absoluteLogHeightAff x| ≤
          tuplePolyHeightConst F := by
  intro F
  have hF : ∀ j, (F j).natDegree = 2 := fun j ↦ by fin_cases j <;> dsimp [F] <;> compute_degree!
  exact ⟨hF, tuplePolyHeightConst_nonneg F, fun {_ _ _ _} hx ↦ by
    simpa using abs_absoluteLogHeightAff_aeval_sub_le hF hx⟩

end UnivariateAndTupleUniform

end NumberField

module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.DifferenceOperator
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Askey–Wilson Divided-Difference and Average Operators on Polynomials

Algebraic theory of the Askey–Wilson divided-difference operator `D_q` (`Polynomial.awDeriv`) and
average operator `S_q` (`Polynomial.awAvg`) on `K[X]` over a field `K` of characteristic `0`,
parameterized by `r : K` representing `q^{1/2}` (so `q = r ^ 2`, avoiding square roots).

Both operators are defined via their action on the Chebyshev `T` basis of `K[X]`, characterized by
exact Laurent evaluation on `awCoord z = (z + z⁻¹) / 2`, and shown to satisfy the five product,
composition, commutation, and iterated multiplication-by-`X` identities together with sharp degree,
leading-coefficient, and kernel theorems.

## Main declarations

* Symmetric `q`-numbers: `Polynomial.awAlpha`, `Polynomial.awGamma`, `Polynomial.awDelta`,
  `Polynomial.awGammaFact`, `Polynomial.awCoord`, `Polynomial.awU1`, `Polynomial.awU2`, base cases,
  inversion invariance (`*_inv`), ring-hom maps (`map_*`), nonvanishing (`awGamma_ne_zero`,
  `awGammaFact_ne_zero`, `awDelta_ne_zero`), real positivity (`awGamma_pos`, `awDelta_pos`,
  `awGammaFact_pos`), and hyperbolic identities (`awAlpha_sq_sub_one`, `awGamma_add_one`,
  `awDelta_add_one`, `awDelta_mul_awGamma_sub`, `awDelta_mul_awAlpha_sub`,
  `awDelta_sub_awAlpha_mul_awGamma`, `awGamma_add`, `awDelta_add`, `awDelta_sq_sub`).
* Operators & Laurent evaluation: `Polynomial.awDeriv`, `awDeriv_eq_askeyWilsonForwardShift`,
  `Polynomial.awAvg`, `awDeriv_T_zero`, `awDeriv_T_succ`, `awAvg_T`, `awDeriv_unique`,
  `awAvg_unique`, `awDeriv_inv`, `awAvg_inv`, `map_awDeriv`, `map_awAvg`, `eval_T_awCoord`,
  `mul_eval_U_awCoord`, `eval_U_awCoord`, `awCoord_mul_sub_awCoord_inv_mul`, `eval_awAvg_awCoord`,
  `mul_eval_awDeriv_awCoord`, `eval_awDeriv_awCoord`, `two_mul_eval_awCoord_mul`,
  `eq_of_eval_awCoord_cofinite`, `eq_of_eval_awCoord`.
* Operator algebra: `awDeriv_C`, `awDeriv_one`, `awDeriv_X`, `awDeriv_X_sq`, `awAvg_C`,
  `awAvg_one`, `awAvg_X`, `awAvg_X_sq`, `awDeriv_mul`, `awAvg_mul`, `awDeriv_X_mul`, `awAvg_X_mul`,
  `awAvg_awAvg`, `awDeriv_awAvg`, `awDeriv_iterate_X_mul`.
* Degree, leading coefficient, and kernel: `degree_awDeriv_lt`, `natDegree_awDeriv_le`,
  `degree_awDeriv`, `natDegree_awDeriv`, `leadingCoeff_awDeriv`, `awDeriv_ne_zero`,
  `degree_awAvg_le`, `natDegree_awAvg_le`, `degree_awAvg`, `natDegree_awAvg`, `leadingCoeff_awAvg`,
  `awAvg_ne_zero`, `awDeriv_iterate_eq_zero_of_degree_lt`,
  `awDeriv_iterate_eq_zero_of_natDegree_lt`, `awDeriv_iterate_ne_zero`, `natDegree_awDeriv_iterate`,
  `leadingCoeff_awDeriv_iterate`, `degree_lt_of_awDeriv_iterate_eq_zero`,
  `awDeriv_iterate_eq_zero_iff`, `awDeriv_eq_zero_iff`, `awDeriv_eq_zero_iff_exists_C`.

## Formalization notes

None.

## References

* K. Castillo, D. Mbouna, *Proof of two conjectures on Askey-Wilson polynomials*,
  arXiv:2202.02637 (2022) (source licensed under CC0 1.0).
-/

public section

namespace Polynomial

open scoped Polynomial

/-! ### Section 1: Symmetric `q`-Numbers and Laurent Coordinate -/

section SymmetricQNumbers

section FieldBase

variable {K : Type*} [Field K]

/-- The Askey–Wilson parameter `α(r) = (r + r⁻¹) / 2`, representing `(q^{1/2} + q^{-1/2}) / 2`. -/
def awAlpha (r : K) : K := (r + r⁻¹) / 2

theorem awAlpha_def (r : K) : awAlpha r = (r + r⁻¹) / 2 := by rfl

/-- The symmetric `q`-integer `γ_k(r) = (r ^ k - r⁻¹ ^ k) / (r - r⁻¹)`. -/
def awGamma (r : K) (k : ℕ) : K := (r ^ k - r⁻¹ ^ k) / (r - r⁻¹)

theorem awGamma_def (r : K) (k : ℕ) : awGamma r k = (r ^ k - r⁻¹ ^ k) / (r - r⁻¹) := by rfl

/-- The symmetric hyperbolic cosine `δ_k(r) = (r ^ k + r⁻¹ ^ k) / 2`. -/
def awDelta (r : K) (k : ℕ) : K := (r ^ k + r⁻¹ ^ k) / 2

theorem awDelta_def (r : K) (k : ℕ) : awDelta r k = (r ^ k + r⁻¹ ^ k) / 2 := by rfl

/-- The symmetric `q`-factorial `∏ k ∈ Finset.range n, awGamma r (k + 1)`. -/
def awGammaFact (r : K) (n : ℕ) : K := ∏ k ∈ Finset.range n, awGamma r (k + 1)

theorem awGammaFact_def (r : K) (n : ℕ) :
    awGammaFact r n = ∏ k ∈ Finset.range n, awGamma r (k + 1) := by rfl

/-- The Joukowsky Laurent coordinate `x(z) = (z + z⁻¹) / 2`. -/
def awCoord (z : K) : K := (z + z⁻¹) / 2

theorem awCoord_def (z : K) : awCoord z = (z + z⁻¹) / 2 := by rfl

/-- The linear weight polynomial `U_1(r) = C (α(r) ^ 2 - 1) * X`. -/
noncomputable def awU1 (r : K) : K[X] := C (awAlpha r ^ 2 - 1) * X

theorem awU1_def (r : K) : awU1 r = C (awAlpha r ^ 2 - 1) * X := by rfl

/-- The quadratic weight polynomial `U_2(r) = C (α(r) ^ 2 - 1) * (X ^ 2 - 1)`. -/
noncomputable def awU2 (r : K) : K[X] := C (awAlpha r ^ 2 - 1) * (X ^ 2 - 1)

theorem awU2_def (r : K) : awU2 r = C (awAlpha r ^ 2 - 1) * (X ^ 2 - 1) := by rfl

@[simp, grind =] theorem awGamma_zero (r : K) : awGamma r 0 = 0 := by simp [awGamma_def]

@[simp, grind =] theorem awDelta_one (r : K) : awDelta r 1 = awAlpha r := by
  simp [awDelta_def, awAlpha_def]

@[simp, grind =] theorem awGammaFact_zero (r : K) : awGammaFact r 0 = 1 := by
  simp [awGammaFact_def]

@[simp, grind =] theorem awGammaFact_succ (r : K) (n : ℕ) :
    awGammaFact r (n + 1) = awGammaFact r n * awGamma r (n + 1) := by
  simp [awGammaFact_def, Finset.prod_range_succ]

@[simp, grind =] theorem awAlpha_inv (r : K) : awAlpha r⁻¹ = awAlpha r := by
  simp [awAlpha_def, add_comm]

@[simp, grind =] theorem awGamma_inv (r : K) (k : ℕ) : awGamma r⁻¹ k = awGamma r k := by
  rw [awGamma_def, awGamma_def, inv_inv, show r⁻¹ ^ k - r ^ k = -(r ^ k - r⁻¹ ^ k) by ring,
    show r⁻¹ - r = -(r - r⁻¹) by ring, neg_div_neg_eq]

@[simp, grind =] theorem awDelta_inv (r : K) (k : ℕ) : awDelta r⁻¹ k = awDelta r k := by
  simp [awDelta_def, add_comm]

@[simp, grind =] theorem awGammaFact_inv (r : K) (n : ℕ) : awGammaFact r⁻¹ n = awGammaFact r n := by
  simp [awGammaFact_def]

@[simp, grind =] theorem awCoord_inv (z : K) : awCoord z⁻¹ = awCoord z := by
  simp [awCoord_def, add_comm]

@[simp, grind =] theorem awU1_inv (r : K) : awU1 r⁻¹ = awU1 r := by simp [awU1_def]

@[simp, grind =] theorem awU2_inv (r : K) : awU2 r⁻¹ = awU2 r := by simp [awU2_def]

@[simp, grind =] theorem awAlpha_neg (r : K) : awAlpha (-r) = -awAlpha r := by
  simp only [awAlpha_def, inv_neg]; ring

@[simp, grind =] theorem awCoord_neg (z : K) : awCoord (-z) = -awCoord z := by
  simp only [awCoord_def, inv_neg]; ring

private lemma sub_inv_ne_zero {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) : r - r⁻¹ ≠ 0 := by
  intro h; apply hr2
  have hmul := congr_arg (fun t ↦ r * t) h
  simp only [mul_sub, mul_inv_cancel₀ hr0, mul_zero] at hmul; rw [sq]; exact sub_eq_zero.mp hmul

@[simp, grind =] theorem awGamma_one {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) : awGamma r 1 = 1 := by
  rw [awGamma_def, pow_one, pow_one, div_self (sub_inv_ne_zero hr0 hr2)]

@[grind =] theorem awGammaFact_one {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) :
    awGammaFact r 1 = 1 := by simp [awGammaFact_def, awGamma_one hr0 hr2]

/-- Over any field, `awGamma r k = 0` iff `r ^ (2 * k) = 1` when `r ≠ 0` and `r ^ 2 ≠ 1`. -/
theorem awGamma_eq_zero_iff {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (k : ℕ) :
    awGamma r k = 0 ↔ r ^ (2 * k) = 1 := by
  have hsub := sub_inv_ne_zero hr0 hr2; have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0
  rw [awGamma_def, div_eq_zero_iff]; simp only [hsub, or_false, sub_eq_zero, inv_pow]
  rw [← mul_left_inj' hrk, inv_mul_cancel₀ hrk, ← pow_add, ← two_mul]

/-- Nonvanishing of `awGamma r k` when `r ≠ 0`, `r ^ 2 ≠ 1`, and `r ^ (2 * k) ≠ 1`. -/
theorem awGamma_ne_zero {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) {k : ℕ} (hrk : r ^ (2 * k) ≠ 1) :
    awGamma r k ≠ 0 := (awGamma_eq_zero_iff hr0 hr2 k).not.mpr hrk

/-- Nonvanishing of `awGammaFact r n` when each factor `awGamma r k` (`1 ≤ k ≤ n`) is nonzero. -/
theorem awGammaFact_ne_zero_of_forall {r : K} {n : ℕ}
    (hγ : ∀ k, 1 ≤ k → k ≤ n → awGamma r k ≠ 0) : awGammaFact r n ≠ 0 := by
  rw [awGammaFact_def, Finset.prod_ne_zero_iff]
  exact fun k hk ↦ hγ (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)

/-- Nonvanishing of `awGammaFact r n` when `r ≠ 0`, `r ^ 2 ≠ 1`, and `r ^ (2 * k) ≠ 1` for
`1 ≤ k ≤ n`. -/
theorem awGammaFact_ne_zero {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) {n : ℕ}
    (hpow : ∀ k, 1 ≤ k → k ≤ n → r ^ (2 * k) ≠ 1) : awGammaFact r n ≠ 0 :=
  awGammaFact_ne_zero_of_forall fun k hk1 hkn ↦ awGamma_ne_zero hr0 hr2 (hpow k hk1 hkn)

section RingHomMaps
variable {L : Type*} [Field L]
@[simp] theorem map_awAlpha (φ : K →+* L) (r : K) : φ (awAlpha r) = awAlpha (φ r) := by
  simp [awAlpha_def, map_ofNat]

@[simp] theorem map_awGamma (φ : K →+* L) (r : K) (k : ℕ) : φ (awGamma r k) = awGamma (φ r) k := by
  simp [awGamma_def]

@[simp] theorem map_awDelta (φ : K →+* L) (r : K) (k : ℕ) : φ (awDelta r k) = awDelta (φ r) k := by
  simp [awDelta_def, map_ofNat]

@[simp] theorem map_awGammaFact (φ : K →+* L) (r : K) (n : ℕ) :
    φ (awGammaFact r n) = awGammaFact (φ r) n := by simp [awGammaFact_def]

@[simp] theorem map_awCoord (φ : K →+* L) (z : K) : φ (awCoord z) = awCoord (φ z) := by
  simp [awCoord_def, map_ofNat]

@[simp] theorem map_awU1 (φ : K →+* L) (r : K) : (awU1 r).map φ = awU1 (φ r) := by simp [awU1_def]

@[simp] theorem map_awU2 (φ : K →+* L) (r : K) : (awU2 r).map φ = awU2 (φ r) := by simp [awU2_def]
end RingHomMaps

end FieldBase

section CharZeroIdentities

variable {K : Type*} [Field K] [CharZero K]

@[simp, grind =] theorem awAlpha_one : awAlpha (1 : K) = 1 := by
  simp only [awAlpha_def, inv_one]; ring

/-- Value of `awAlpha` at `-1`: `awAlpha (-1) = -1`. -/
theorem awAlpha_neg_one : awAlpha (-1 : K) = -1 := by simp

@[simp, grind =] theorem awCoord_one : awCoord (1 : K) = 1 := by
  simp only [awCoord_def, inv_one]; ring

/-- Value of `awCoord` at `-1`: `awCoord (-1) = -1`. -/
theorem awCoord_neg_one : awCoord (-1 : K) = -1 := by simp

@[simp, grind =] theorem awDelta_zero (r : K) : awDelta r 0 = 1 := by
  simp only [awDelta_def, pow_zero]; ring

@[simp, grind =] theorem awGamma_two {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) :
    awGamma r 2 = 2 * awAlpha r := by
  have hsub := sub_inv_ne_zero hr0 hr2; rw [awGamma_def, awAlpha_def]; field_simp [hsub]; ring

@[simp, grind =] theorem awDelta_two {r : K} (hr0 : r ≠ 0) :
    awDelta r 2 = 2 * awAlpha r ^ 2 - 1 := by
  rw [awDelta_def, awAlpha_def]; field_simp [hr0]; ring

/-- Over a characteristic-zero field, `awDelta r k = 0` iff `r ^ (2 * k) = -1` when `r ≠ 0`. -/
theorem awDelta_eq_zero_iff {r : K} (hr0 : r ≠ 0) (k : ℕ) :
    awDelta r k = 0 ↔ r ^ (2 * k) = -1 := by
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0
  rw [awDelta_def, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, add_eq_zero_iff_eq_neg, inv_pow]
  rw [← mul_left_inj' hrk, neg_mul, inv_mul_cancel₀ hrk, ← pow_add, ← two_mul]

/-- Nonvanishing of `awDelta r k` when `r ≠ 0` and `r ^ (2 * k) ≠ -1`. -/
theorem awDelta_ne_zero {r : K} (hr0 : r ≠ 0) {k : ℕ} (hrk : r ^ (2 * k) ≠ -1) :
    awDelta r k ≠ 0 := (awDelta_eq_zero_iff hr0 k).not.mpr hrk

/-- Hyperbolic identity `α(r) ^ 2 - 1 = ((r - r⁻¹) / 2) ^ 2` for `r ≠ 0`. -/
theorem awAlpha_sq_sub_one {r : K} (hr0 : r ≠ 0) :
    awAlpha r ^ 2 - 1 = ((r - r⁻¹) / 2) ^ 2 := by rw [awAlpha_def]; field_simp [hr0]; ring

/-- Step-up recurrence `γ_{k+1} = α γ_k + δ_k`. -/
theorem awGamma_add_one {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (k : ℕ) :
    awGamma r (k + 1) = awAlpha r * awGamma r k + awDelta r k := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awGamma_def, awGamma_def, awAlpha_def, awDelta_def, pow_succ, pow_succ]
  field_simp [hsub]; ring

/-- Step-up recurrence `δ_{k+1} = α δ_k + (α ^ 2 - 1) γ_k`. -/
theorem awDelta_add_one {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (k : ℕ) :
    awDelta r (k + 1) = awAlpha r * awDelta r k + (awAlpha r ^ 2 - 1) * awGamma r k := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awAlpha_sq_sub_one hr0, awDelta_def, awDelta_def, awAlpha_def, awGamma_def,
    pow_succ, pow_succ]; field_simp [hsub]; ring

/-- Casoratian identity `δ_n γ_{n+1} - γ_n δ_{n+1} = 1`. -/
theorem awDelta_mul_awGamma_sub {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (n : ℕ) :
    awDelta r n * awGamma r (n + 1) - awGamma r n * awDelta r (n + 1) = 1 := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awDelta_def, awDelta_def, awGamma_def, awGamma_def, pow_succ, pow_succ]
  simp only [inv_pow]; field_simp [hr0, hsub]; ring

/-- Backward recurrence `δ_{n+1} α - (α ^ 2 - 1) γ_{n+1} = δ_n`. -/
theorem awDelta_mul_awAlpha_sub {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (n : ℕ) :
    awDelta r (n + 1) * awAlpha r - (awAlpha r ^ 2 - 1) * awGamma r (n + 1) = awDelta r n := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awAlpha_sq_sub_one hr0, awDelta_def, awDelta_def, awAlpha_def, awGamma_def,
    pow_succ, pow_succ]; field_simp [hr0, hsub]; ring

/-- Backward recurrence `δ_{n+1} - α γ_{n+1} = -γ_n`. -/
theorem awDelta_sub_awAlpha_mul_awGamma {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (n : ℕ) :
    awDelta r (n + 1) - awAlpha r * awGamma r (n + 1) = -awGamma r n := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awDelta_def, awAlpha_def, awGamma_def, awGamma_def, pow_succ, pow_succ]
  field_simp [hr0, hsub]; ring

/-- Addition formula `γ_{m + k} = γ_m δ_k + δ_m γ_k`. -/
theorem awGamma_add {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (m k : ℕ) :
    awGamma r (m + k) = awGamma r m * awDelta r k + awDelta r m * awGamma r k := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awGamma_def, awGamma_def, awGamma_def, awDelta_def, awDelta_def, pow_add, pow_add]
  field_simp [hsub]; ring

/-- Addition formula `δ_{m + k} = δ_m δ_k + (α ^ 2 - 1) γ_m γ_k`. -/
theorem awDelta_add {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (m k : ℕ) :
    awDelta r (m + k) =
      awDelta r m * awDelta r k + (awAlpha r ^ 2 - 1) * awGamma r m * awGamma r k := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awAlpha_sq_sub_one hr0, awDelta_def, awDelta_def, awDelta_def, awGamma_def, awGamma_def,
    pow_add, pow_add]; field_simp [hsub]; ring

/-- Hyperbolic Pythagorean identity `δ_k ^ 2 - (α ^ 2 - 1) γ_k ^ 2 = 1`. -/
theorem awDelta_sq_sub {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (k : ℕ) :
    awDelta r k ^ 2 - (awAlpha r ^ 2 - 1) * awGamma r k ^ 2 = 1 := by
  have hsub := sub_inv_ne_zero hr0 hr2
  rw [awAlpha_sq_sub_one hr0, awDelta_def, awGamma_def]; simp only [inv_pow]
  field_simp [hr0, hsub]; ring

end CharZeroIdentities

section RealPositivity

/-- For any real `r > 0` with `r ≠ 1`, `awAlpha r > 1`. -/
theorem awAlpha_gt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) : 1 < awAlpha r := by
  rw [awAlpha_def, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'; nlinarith

/-- For any positive real `r ≠ 1` and `k ≥ 1`, `awGamma r k` is strictly positive. -/
theorem awGamma_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < awGamma r k := by
  have hpos : ∀ {t : ℝ}, 1 < t → 0 < awGamma t k := fun {t} ht ↦ by
    have hlt : t⁻¹ < t := (inv_lt_one_of_one_lt₀ ht).trans ht
    rw [awGamma_def]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt (inv_nonneg.mpr (zero_lt_one.trans ht).le)
      (by omega))) (sub_pos.mpr hlt)
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · rw [← awGamma_inv]; exact hpos (one_lt_inv_iff₀.mpr ⟨hr0, hlt⟩)
  · exact hpos hgt

/-- For any positive real `r` and `k : ℕ`, `awDelta r k` is strictly positive. -/
theorem awDelta_pos {r : ℝ} (hr0 : 0 < r) (k : ℕ) : 0 < awDelta r k := by
  rw [awDelta_def]; positivity

/-- For any positive real `r ≠ 1` and `n : ℕ`, `awGammaFact r n` is strictly positive. -/
theorem awGammaFact_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) (n : ℕ) : 0 < awGammaFact r n := by
  induction n with
  | zero => simp
  | succ n ih => rw [awGammaFact_succ]; exact mul_pos ih (awGamma_pos hr0 hr1 (by omega))

end RealPositivity

end SymmetricQNumbers

/-! ### Section 2: Operators `awDeriv`, `awAvg`, and Laurent Evaluation Characterization -/

section Operators

variable {K : Type*} [Field K] [CharZero K]

private lemma isUnit_leadingCoeff_T (i : ℕ) :
    IsUnit ((Chebyshev.chebyshevTSequence K i).leadingCoeff) := by
  change IsUnit (Chebyshev.T K i).leadingCoeff; rw [Chebyshev.leadingCoeff_T K]
  exact IsUnit.mk0 _ (pow_ne_zero _ two_ne_zero)

private noncomputable def chebyshevTBasis : Module.Basis ℕ K K[X] :=
  (Chebyshev.chebyshevTSequence K).basis (isUnit_leadingCoeff_T (K := K))

private lemma chebyshevTBasis_apply (n : ℕ) : (chebyshevTBasis (K := K)) n = Chebyshev.T K n :=
  Polynomial.Sequence.basis_eq_self (Chebyshev.chebyshevTSequence K) _ n

private noncomputable def evalLM (x : K) : K[X] →ₗ[K] K where
  toFun p := p.eval x; map_add' _ _ := eval_add; map_smul' c p := by simp [smul_eq_C_mul]

/-- The Askey–Wilson divided-difference operator `D_q : K[X] →ₗ[K] K[X]` parameterized by `r : K`
(`q = r ^ 2`), defined as `Polynomial.askeyWilsonForwardShift r` and satisfying `D_q(T_0) = 0` and
`D_q(T_{n+1}) = γ_{n+1}(r) U_n`. -/
noncomputable def awDeriv (r : K) : K[X] →ₗ[K] K[X] :=
  askeyWilsonForwardShift r

/-- Identification of `Polynomial.awDeriv` with `Polynomial.askeyWilsonForwardShift`. -/
theorem awDeriv_eq_askeyWilsonForwardShift (r : K) :
    awDeriv r = askeyWilsonForwardShift r := by rfl

/-- The Askey–Wilson average operator `S_q : K[X] →ₗ[K] K[X]` parameterized by `r : K`
(`q = r ^ 2`), defined on the Chebyshev `T` basis by `S_q(T_n) = δ_n(r) T_n`. -/
noncomputable def awAvg (r : K) : K[X] →ₗ[K] K[X] :=
  (chebyshevTBasis (K := K)).constr K fun n ↦ C (awDelta r n) * Chebyshev.T K n

/-- Action of `awDeriv r` on `T_0`: `awDeriv r (T_0) = 0`. -/
theorem awDeriv_T_zero (r : K) : awDeriv r (Chebyshev.T K 0) = 0 := by
  rw [awDeriv, Chebyshev.T_zero, askeyWilsonForwardShift_one]

/-- Action of `awDeriv r` on `T_{n+1}`: `awDeriv r (T_{n+1}) = C (awGamma r (n + 1)) * U_n`. -/
@[simp, grind =] theorem awDeriv_T_succ (r : K) (n : ℕ) :
    awDeriv r (Chebyshev.T K ((n : ℤ) + 1)) = C (awGamma r (n + 1)) * Chebyshev.U K n := by
  have hn : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [awDeriv, hn, askeyWilsonForwardShift_T,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, smul_eq_C_mul, awGamma_def, zpow_neg,
    zpow_natCast, inv_pow]

/-- Action of `awAvg r` on `T_n`: `awAvg r (T_n) = C (awDelta r n) * T_n`. -/
@[simp, grind =] theorem awAvg_T (r : K) (n : ℕ) :
    awAvg r (Chebyshev.T K n) = C (awDelta r n) * Chebyshev.T K n := by
  have h := Module.Basis.constr_basis (chebyshevTBasis (K := K)) K
    (fun m ↦ C (awDelta r m) * Chebyshev.T K m) n
  rw [chebyshevTBasis_apply] at h; exact h

@[simp, grind =] theorem awDeriv_C_mul (r c : K) (f : K[X]) :
    awDeriv r (C c * f) = C c * awDeriv r f := by rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]

@[simp, grind =] theorem awAvg_C_mul (r c : K) (f : K[X]) :
    awAvg r (C c * f) = C c * awAvg r f := by rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]

/-- Uniqueness of `awDeriv r` from its values on the Chebyshev `T` basis. -/
theorem awDeriv_unique {r : K} {L : K[X] →ₗ[K] K[X]}
    (h0 : L (Chebyshev.T K 0) = 0)
    (hsucc : ∀ n : ℕ, L (Chebyshev.T K ((n : ℤ) + 1)) = C (awGamma r (n + 1)) * Chebyshev.U K n) :
    L = awDeriv r := by
  refine (chebyshevTBasis (K := K)).ext fun n ↦ ?_; rw [chebyshevTBasis_apply]
  cases n with
  | zero => rw [Nat.cast_zero, awDeriv_T_zero]; exact h0
  | succ m => rw [Nat.cast_add, Nat.cast_one, awDeriv_T_succ]; exact hsucc m

/-- Uniqueness of `awAvg r` from its values on the Chebyshev `T` basis. -/
theorem awAvg_unique {r : K} {L : K[X] →ₗ[K] K[X]}
    (h : ∀ n : ℕ, L (Chebyshev.T K n) = C (awDelta r n) * Chebyshev.T K n) : L = awAvg r := by
  refine (chebyshevTBasis (K := K)).ext fun n ↦ ?_; rw [chebyshevTBasis_apply, awAvg_T]; exact h n

@[simp, grind =] theorem awDeriv_inv (r : K) : awDeriv r⁻¹ = awDeriv r :=
  awDeriv_unique (awDeriv_T_zero r⁻¹) fun n ↦ by simp

@[simp, grind =] theorem awAvg_inv (r : K) : awAvg r⁻¹ = awAvg r :=
  awAvg_unique fun n ↦ by simp

omit [CharZero K] in
private noncomputable def mapSemilinear {L : Type*} [Field L] (φ : K →+* L) : K[X] →ₛₗ[φ] L[X] where
  toFun p := p.map φ; map_add' _ _ := Polynomial.map_add φ
  map_smul' c p := by simp [smul_eq_C_mul, Polynomial.map_mul]

/-- Base-change compatibility of `awDeriv` along any ring homomorphism `φ : K →+* L`. -/
theorem map_awDeriv {L : Type*} [Field L] [CharZero L] (φ : K →+* L) (r : K) (f : K[X]) :
    (awDeriv r f).map φ = awDeriv (φ r) (f.map φ) := by
  have hEq : (mapSemilinear φ).comp (awDeriv r) = (awDeriv (φ r)).comp (mapSemilinear φ) :=
    (chebyshevTBasis (K := K)).ext fun n ↦ by
      rw [chebyshevTBasis_apply]
      change (awDeriv r (Chebyshev.T K n)).map φ = awDeriv (φ r) ((Chebyshev.T K n).map φ)
      cases n with
      | zero => rw [Nat.cast_zero, awDeriv_T_zero, Polynomial.map_zero, Chebyshev.map_T,
          awDeriv_T_zero]
      | succ m => simp [Nat.cast_add, Nat.cast_one]
  exact DFunLike.congr_fun hEq f

/-- Base-change compatibility of `awAvg` along any ring homomorphism `φ : K →+* L`. -/
theorem map_awAvg {L : Type*} [Field L] [CharZero L] (φ : K →+* L) (r : K) (f : K[X]) :
    (awAvg r f).map φ = awAvg (φ r) (f.map φ) := by
  have hEq : (mapSemilinear φ).comp (awAvg r) = (awAvg (φ r)).comp (mapSemilinear φ) :=
    (chebyshevTBasis (K := K)).ext fun n ↦ by
      rw [chebyshevTBasis_apply]
      change (awAvg r (Chebyshev.T K n)).map φ = awAvg (φ r) ((Chebyshev.T K n).map φ); simp
  exact DFunLike.congr_fun hEq f

/-- Evaluation of `T_n` at `awCoord z`: `(T_n).eval ((z + z⁻¹) / 2) = awDelta z n`. -/
theorem eval_T_awCoord {z : K} (hz : z ≠ 0) (n : ℕ) :
    (Chebyshev.T K n).eval (awCoord z) = awDelta z n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [awCoord_def, awAlpha_def]
  | more k ih1 ih2 =>
    have hrec : Chebyshev.T K ((k + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T K ((k + 1 : ℕ) : ℤ) - Chebyshev.T K (k : ℤ) := by
      have h := Chebyshev.T_add_two K (k : ℤ); norm_cast at h ⊢
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih1, ih2,
      awCoord_def, awDelta_def, awDelta_def, awDelta_def]
    simp only [inv_pow, pow_succ]; field_simp [hz]; ring

/-- Cleared-denominator evaluation of `U_n` at `awCoord z`:
`(z - z⁻¹) * (U_n).eval (awCoord z) = z ^ (n + 1) - z⁻¹ ^ (n + 1)`. -/
theorem mul_eval_U_awCoord {z : K} (hz : z ≠ 0) (n : ℕ) :
    (z - z⁻¹) * (Chebyshev.U K n).eval (awCoord z) = z ^ (n + 1) - z⁻¹ ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, awCoord_def]
    ring
  | more k ih1 ih2 =>
    have hrec : Chebyshev.U K ((k + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.U K ((k + 1 : ℕ) : ℤ) - Chebyshev.U K (k : ℤ) := by
      have h := Chebyshev.U_add_two K (k : ℤ); norm_cast at h ⊢
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have hrearr :
        (z - z⁻¹) * (2 * awCoord z * (Chebyshev.U K (k + 1 : ℕ)).eval (awCoord z) -
          (Chebyshev.U K k).eval (awCoord z)) =
        (z + z⁻¹) * ((z - z⁻¹) * (Chebyshev.U K (k + 1 : ℕ)).eval (awCoord z)) -
          (z - z⁻¹) * (Chebyshev.U K k).eval (awCoord z) := by rw [awCoord_def]; ring
    rw [hrearr, ih1, ih2]; simp only [inv_pow, pow_succ]; field_simp [hz]; ring

/-- Evaluation of `U_n` at `awCoord z` when `z ≠ 0` and `z ^ 2 ≠ 1`. -/
theorem eval_U_awCoord {z : K} (hz0 : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (n : ℕ) :
    (Chebyshev.U K n).eval (awCoord z) = awGamma z (n + 1) := by
  rw [awGamma_def, eq_div_iff (sub_inv_ne_zero hz0 hz2), mul_comm]
  exact mul_eval_U_awCoord hz0 n

/-- Factored shifted Laurent coordinate difference:
`awCoord (r * z) - awCoord (r⁻¹ * z) = ((r - r⁻¹) * (z - z⁻¹)) / 2`. -/
theorem awCoord_mul_sub_awCoord_inv_mul (r z : K) :
    awCoord (r * z) - awCoord (r⁻¹ * z) = ((r - r⁻¹) * (z - z⁻¹)) / 2 := by
  simp only [awCoord_def, mul_inv, inv_inv]; ring

/-- Nonvanishing of `awCoord (r * z) - awCoord (r⁻¹ * z)` when `r ≠ 0`, `r ^ 2 ≠ 1`, `z ≠ 0`, and
`z ^ 2 ≠ 1`. -/
theorem awCoord_mul_ne_awCoord_inv_mul {r z : K}
    (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hz0 : z ≠ 0) (hz2 : z ^ 2 ≠ 1) :
    awCoord (r * z) ≠ awCoord (r⁻¹ * z) := by
  intro h; have hdiff := sub_eq_zero.mpr h
  rw [awCoord_mul_sub_awCoord_inv_mul, div_eq_zero_iff] at hdiff
  rcases hdiff with hmul | htwo
  · rcases mul_eq_zero.mp hmul with hr | hz
    · exact sub_inv_ne_zero hr0 hr2 hr
    · exact sub_inv_ne_zero hz0 hz2 hz
  · exact two_ne_zero htwo

/-- Laurent evaluation characterization of `awAvg`:
`(awAvg r f).eval (awCoord z) = (f.eval (awCoord (r * z)) + f.eval (awCoord (r⁻¹ * z))) / 2`. -/
theorem eval_awAvg_awCoord {r z : K} (hr0 : r ≠ 0) (hz0 : z ≠ 0) (f : K[X]) :
    (awAvg r f).eval (awCoord z) =
      (f.eval (awCoord (r * z)) + f.eval (awCoord (r⁻¹ * z))) / 2 := by
  let lhs : K[X] →ₗ[K] K := (evalLM (awCoord z)).comp (awAvg r)
  let rhs : K[X] →ₗ[K] K := (2 : K)⁻¹ • (evalLM (awCoord (r * z)) + evalLM (awCoord (r⁻¹ * z)))
  have hEq : lhs = rhs := (chebyshevTBasis (K := K)).ext fun n ↦ by
    rw [chebyshevTBasis_apply]
    change (awAvg r (Chebyshev.T K n)).eval (awCoord z) =
      (2 : K)⁻¹ * ((Chebyshev.T K n).eval (awCoord (r * z)) +
        (Chebyshev.T K n).eval (awCoord (r⁻¹ * z)))
    rw [awAvg_T, eval_mul, eval_C, eval_T_awCoord hz0, eval_T_awCoord (mul_ne_zero hr0 hz0),
      eval_T_awCoord (mul_ne_zero (inv_ne_zero hr0) hz0)]
    simp only [awDelta_def, mul_inv, inv_inv, mul_pow]; ring
  simpa [lhs, rhs, evalLM, div_eq_inv_mul, mul_add] using DFunLike.congr_fun hEq f

/-- Cleared-denominator Laurent evaluation characterization of `awDeriv`. -/
theorem mul_eval_awDeriv_awCoord {r z : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hz0 : z ≠ 0)
    (f : K[X]) :
    (awCoord (r * z) - awCoord (r⁻¹ * z)) * (awDeriv r f).eval (awCoord z) =
      f.eval (awCoord (r * z)) - f.eval (awCoord (r⁻¹ * z)) := by
  let Δ := awCoord (r * z) - awCoord (r⁻¹ * z)
  have hEq : Δ • ((evalLM (awCoord z)).comp (awDeriv r)) =
      evalLM (awCoord (r * z)) - evalLM (awCoord (r⁻¹ * z)) :=
    (chebyshevTBasis (K := K)).ext fun n ↦ by
      rw [chebyshevTBasis_apply]
      change Δ * (awDeriv r (Chebyshev.T K n)).eval (awCoord z) =
        (Chebyshev.T K n).eval (awCoord (r * z)) - (Chebyshev.T K n).eval (awCoord (r⁻¹ * z))
      cases n with
      | zero => rw [Nat.cast_zero, awDeriv_T_zero]; simp
      | succ m =>
        have hsub := sub_inv_ne_zero hr0 hr2
        rw [eval_T_awCoord (mul_ne_zero hr0 hz0) (m + 1),
          eval_T_awCoord (mul_ne_zero (inv_ne_zero hr0) hz0) (m + 1),
          Nat.cast_add, Nat.cast_one, awDeriv_T_succ, eval_mul, eval_C,
          show Δ = ((r - r⁻¹) * (z - z⁻¹)) / 2 from awCoord_mul_sub_awCoord_inv_mul r z,
          awGamma_def, awDelta_def, awDelta_def]
        have hrearr :
            ((r - r⁻¹) * (z - z⁻¹)) / 2 *
              ((r ^ (m + 1) - r⁻¹ ^ (m + 1)) / (r - r⁻¹) * (Chebyshev.U K m).eval (awCoord z)) =
            ((r ^ (m + 1) - r⁻¹ ^ (m + 1)) / 2) *
              ((z - z⁻¹) * (Chebyshev.U K m).eval (awCoord z)) := by field_simp [hsub]
        rw [hrearr, mul_eval_U_awCoord hz0 m]; simp only [mul_inv, inv_inv, mul_pow]; ring
  exact DFunLike.congr_fun hEq f

/-- Divided-difference evaluation formula for `awDeriv` away from `z = ±1`. -/
theorem eval_awDeriv_awCoord {r z : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hz0 : z ≠ 0)
    (hdiff : awCoord (r * z) ≠ awCoord (r⁻¹ * z)) (f : K[X]) :
    (awDeriv r f).eval (awCoord z) =
      (f.eval (awCoord (r * z)) - f.eval (awCoord (r⁻¹ * z))) /
        (awCoord (r * z) - awCoord (r⁻¹ * z)) := by
  rw [eq_div_iff (sub_ne_zero.mpr hdiff), mul_comm]; exact mul_eval_awDeriv_awCoord hr0 hr2 hz0 f

/-- Reconstruction of shifted evaluation from `awAvg` and `awDeriv`, valid for all `z ≠ 0`. -/
theorem two_mul_eval_awCoord_mul {r z : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hz0 : z ≠ 0)
    (f : K[X]) :
    2 * f.eval (awCoord (r * z)) =
      2 * (awAvg r f).eval (awCoord z) +
        (awCoord (r * z) - awCoord (r⁻¹ * z)) * (awDeriv r f).eval (awCoord z) := by
  rw [eval_awAvg_awCoord hr0 hz0 f, mul_eval_awDeriv_awCoord hr0 hr2 hz0 f]; ring

private lemma injOn_awCoord_natCast : Set.InjOn (fun n : ℕ ↦ awCoord (n : K)) (Set.Ici 2) := by
  intro m hm n hn hEq; dsimp only at hEq
  have hm2 : 2 ≤ m := hm; have hn2 : 2 ≤ n := hn
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn1 : (m : K) * (n : K) - 1 ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_mul, ← Nat.cast_one]
    exact fun h ↦ by have := Nat.cast_injective h; nlinarith
  rw [awCoord_def, awCoord_def] at hEq
  have hclear : ((m : K) - (n : K)) * ((m : K) * (n : K) - 1) = 0 := by
    field_simp [hm0, hn0] at hEq; linear_combination hEq
  exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hclear).resolve_right hmn1))

/-- Cofinite polynomial uniqueness from Laurent evaluation outside a finite set `S`. -/
theorem eq_of_eval_awCoord_cofinite {f g : K[X]} {S : Set K} (hS : S.Finite)
    (h : ∀ z : K, z ∉ S → f.eval (awCoord z) = g.eval (awCoord z)) : f = g := by
  refine eq_of_infinite_eval_eq f g ?_
  have hTinf : (Set.Ici 2 \ ((Nat.cast : ℕ → K) ⁻¹' S)).Infinite :=
    (Set.Ici_infinite (2 : ℕ)).sdiff (hS.preimage Nat.cast_injective.injOn)
  refine (hTinf.image (injOn_awCoord_natCast.mono Set.sdiff_subset)).mono ?_
  rintro x ⟨n, hn, rfl⟩; exact h (n : K) hn.2

/-- Polynomial uniqueness from Laurent evaluation at all `z ≠ 0` with `z ^ 2 ≠ 1`. -/
theorem eq_of_eval_awCoord {f g : K[X]}
    (h : ∀ z : K, z ≠ 0 → z ^ 2 ≠ 1 → f.eval (awCoord z) = g.eval (awCoord z)) : f = g := by
  refine eq_of_eval_awCoord_cofinite (S := ({0, 1, -1} : Set K)) (by simp) fun z hz ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  refine h z hz.1 ?_
  rw [ne_eq, sq_eq_one_iff]; rintro (rfl | rfl) <;> [exact hz.2.1 rfl; exact hz.2.2 rfl]

end Operators

/-! ### Section 3: Basic Evaluations and Operator Algebra Identities -/

section OperatorAlgebra

variable {K : Type*} [Field K] [CharZero K]

@[simp, grind =] theorem awDeriv_one (r : K) : awDeriv r 1 = 0 := by
  simpa [Chebyshev.T_zero] using awDeriv_T_zero r

@[simp, grind =] theorem awDeriv_C (r c : K) : awDeriv r (C c) = 0 := by
  rw [← mul_one (C c), awDeriv_C_mul, awDeriv_one, mul_zero]

@[simp, grind =] theorem awAvg_one (r : K) : awAvg r 1 = 1 := by simpa using awAvg_T r 0

@[simp, grind =] theorem awAvg_C (r c : K) : awAvg r (C c) = C c := by
  rw [← mul_one (C c), awAvg_C_mul, awAvg_one, mul_one]

@[simp, grind =] theorem awDeriv_X {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) : awDeriv r X = 1 := by
  simpa [awGamma_one hr0 hr2] using awDeriv_T_succ r 0

@[simp, grind =] theorem awAvg_X (r : K) : awAvg r X = C (awAlpha r) * X := by
  simpa using awAvg_T r 1

private lemma C_inv_two_mul_two : C (2⁻¹ : K) * (2 : K[X]) = 1 := by
  rw [← C_ofNat, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

private lemma X_sq_eq_half_T_two_add_one :
    (X : K[X]) ^ 2 = C (2⁻¹ : K) * (Chebyshev.T K 2 + 1) := by
  rw [Chebyshev.T_two]; linear_combination -(X : K[X]) ^ 2 * (C_inv_two_mul_two (K := K))

@[simp, grind =] theorem awDeriv_X_sq (r : K) : awDeriv r (X ^ 2) = C (awGamma r 2) * X := by
  rw [X_sq_eq_half_T_two_add_one, awDeriv_C_mul, map_add, awDeriv_one, add_zero]
  have hT2 := awDeriv_T_succ r 1; norm_num at hT2; rw [hT2]
  linear_combination (C (awGamma r 2) * X) * (C_inv_two_mul_two (K := K))

@[simp, grind =] theorem awAvg_X_sq (r : K) :
    awAvg r (X ^ 2) = C (awDelta r 2) * X ^ 2 + C ((1 - awDelta r 2) / 2) := by
  rw [X_sq_eq_half_T_two_add_one, awAvg_C_mul, map_add, awAvg_one]
  have hT2 := awAvg_T r 2; norm_num at hT2
  rw [hT2, div_eq_inv_mul, map_mul, map_sub, map_one]; ring

/-- Product rule for `awDeriv`: `D_q(f g) = D_q(f) S_q(g) + S_q(f) D_q(g)`. -/
theorem awDeriv_mul {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f g : K[X]) :
    awDeriv r (f * g) = awDeriv r f * awAvg r g + awAvg r f * awDeriv r g := by
  refine eq_of_eval_awCoord fun z hz0 hz2 ↦ ?_
  have hdiff := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hz0 hz2
  have hsub : awCoord (r * z) - awCoord (r⁻¹ * z) ≠ 0 := sub_ne_zero.mpr hdiff
  simp only [eval_add, eval_mul, eval_awDeriv_awCoord hr0 hr2 hz0 hdiff,
    eval_awAvg_awCoord hr0 hz0]
  field_simp [hsub]; ring

private lemma eval_awU2_awCoord {r z : K} (hr0 : r ≠ 0) (hz0 : z ≠ 0) :
    (awU2 r).eval (awCoord z) = ((awCoord (r * z) - awCoord (r⁻¹ * z)) / 2) ^ 2 := by
  rw [awU2_def, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
    awAlpha_sq_sub_one hr0, awCoord_mul_sub_awCoord_inv_mul, awCoord_def]
  field_simp [hz0]; ring

/-- Product rule for `awAvg`: `S_q(f g) = U_2(r) D_q(f) D_q(g) + S_q(f) S_q(g)`. -/
theorem awAvg_mul {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f g : K[X]) :
    awAvg r (f * g) = awU2 r * awDeriv r f * awDeriv r g + awAvg r f * awAvg r g := by
  refine eq_of_eval_awCoord fun z hz0 hz2 ↦ ?_
  have hdiff := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hz0 hz2
  have hsub : awCoord (r * z) - awCoord (r⁻¹ * z) ≠ 0 := sub_ne_zero.mpr hdiff
  simp only [eval_add, eval_mul, eval_awAvg_awCoord hr0 hz0,
    eval_awDeriv_awCoord hr0 hr2 hz0 hdiff, eval_awU2_awCoord hr0 hz0]
  set fp := f.eval (awCoord (r * z)); set fm := f.eval (awCoord (r⁻¹ * z))
  set gp := g.eval (awCoord (r * z)); set gm := g.eval (awCoord (r⁻¹ * z))
  set d := awCoord (r * z) - awCoord (r⁻¹ * z)
  field_simp [hsub]; ring

/-- Action of `awDeriv` on `X * f`: `D_q(X f) = S_q(f) + C (α(r)) * X * D_q(f)`. -/
theorem awDeriv_X_mul {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f : K[X]) :
    awDeriv r (X * f) = awAvg r f + C (awAlpha r) * X * awDeriv r f := by
  rw [awDeriv_mul hr0 hr2, awDeriv_X hr0 hr2, awAvg_X, one_mul]

/-- Action of `awAvg` on `X * f`: `S_q(X f) = U_2(r) D_q(f) + C (α(r)) * X * S_q(f)`. -/
theorem awAvg_X_mul {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f : K[X]) :
    awAvg r (X * f) = awU2 r * awDeriv r f + C (awAlpha r) * X * awAvg r f := by
  rw [awAvg_mul hr0 hr2, awDeriv_X hr0 hr2, awAvg_X, mul_one]

omit [CharZero K] in
private lemma awSecondOrder_valid_z {r z : K} (hr0 : r ≠ 0)
    (hz : z ∉ ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) :
    z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ r * z ≠ 0 ∧ (r * z) ^ 2 ≠ 1 ∧ r⁻¹ * z ≠ 0 ∧ (r⁻¹ * z) ^ 2 ≠ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  rcases hz with ⟨hz0, hz1, hzm1, hzr, hzmr, hzri, hzmri⟩
  refine ⟨hz0, ?_, mul_ne_zero hr0 hz0, ?_, mul_ne_zero (inv_ne_zero hr0) hz0, ?_⟩
  · rw [ne_eq, sq_eq_one_iff]; rintro (rfl | rfl) <;> contradiction
  · rw [ne_eq, sq_eq_one_iff]; rintro (h | h)
    · exact hzri (by apply mul_left_cancel₀ hr0; rw [h, mul_inv_cancel₀ hr0])
    · exact hzmri (by apply mul_left_cancel₀ hr0; rw [h, mul_neg, mul_inv_cancel₀ hr0])
  · rw [ne_eq, sq_eq_one_iff]; rintro (h | h)
    · exact hzr (by apply mul_left_cancel₀ (inv_ne_zero hr0); rw [h, inv_mul_cancel₀ hr0])
    · exact hzmr (by apply mul_left_cancel₀ (inv_ne_zero hr0); rw [h, mul_neg, inv_mul_cancel₀ hr0])

private lemma awDelta_shifts {r z : K} (hr0 : r ≠ 0) (hz0 : z ≠ 0) :
    awAlpha r * (awCoord (r * z) - awCoord (r⁻¹ * z)) + 2 * (awU1 r).eval (awCoord z) =
      awCoord (r * (r * z)) - awCoord z ∧
    awAlpha r * (awCoord (r * z) - awCoord (r⁻¹ * z)) - 2 * (awU1 r).eval (awCoord z) =
      awCoord z - awCoord (r⁻¹ * (r⁻¹ * z)) := by
  constructor <;>
    (rw [awU1_def, eval_mul, eval_C, eval_X, awAlpha_sq_sub_one hr0, awAlpha_def,
      awCoord_mul_sub_awCoord_inv_mul, awCoord_def, awCoord_def]
     simp only [mul_inv]; field_simp [hr0, hz0]; ring)

private lemma awSecondOrder_pointwise {r z : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    (hz : z ∉ ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (f : K[X]) :
    (awAvg r (awAvg r f)).eval (awCoord z) =
      (C (awAlpha r) * awU2 r * awDeriv r (awDeriv r f) +
        awU1 r * awAvg r (awDeriv r f) + f).eval (awCoord z) ∧
    (awDeriv r (awAvg r f)).eval (awCoord z) =
      (C (awAlpha r) * awAvg r (awDeriv r f) +
        awU1 r * awDeriv r (awDeriv r f)).eval (awCoord z) := by
  obtain ⟨hz0, hz2, hrz0, hrz2, hrinvz0, hrinvz2⟩ := awSecondOrder_valid_z hr0 hz
  have hd0 := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hz0 hz2
  have hdp := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hrz0 hrz2
  have hdm := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hrinvz0 hrinvz2
  have hsub0 : awCoord (r * z) - awCoord (r⁻¹ * z) ≠ 0 := sub_ne_zero.mpr hd0
  have hsubp : awCoord (r * (r * z)) - awCoord z ≠ 0 := by
    simpa [inv_mul_cancel_left₀ hr0] using sub_ne_zero.mpr hdp
  have hsubm : awCoord z - awCoord (r⁻¹ * (r⁻¹ * z)) ≠ 0 := by
    simpa [mul_inv_cancel_left₀ hr0] using sub_ne_zero.mpr hdm
  simp only [eval_add, eval_mul, eval_C, eval_awU2_awCoord hr0 hz0,
    eval_awAvg_awCoord hr0 hz0, eval_awAvg_awCoord hr0 hrz0, eval_awAvg_awCoord hr0 hrinvz0,
    eval_awDeriv_awCoord hr0 hr2 hz0 hd0, eval_awDeriv_awCoord hr0 hr2 hrz0 hdp,
    eval_awDeriv_awCoord hr0 hr2 hrinvz0 hdm, inv_mul_cancel_left₀ hr0, mul_inv_cancel_left₀ hr0]
  obtain ⟨hp, hm⟩ := awDelta_shifts hr0 hz0
  set fpp := f.eval (awCoord (r * (r * z))); set f0 := f.eval (awCoord z)
  set fmm := f.eval (awCoord (r⁻¹ * (r⁻¹ * z))); set d0 := awCoord (r * z) - awCoord (r⁻¹ * z)
  set dp := awCoord (r * (r * z)) - awCoord z; set dm := awCoord z - awCoord (r⁻¹ * (r⁻¹ * z))
  set u1 := (awU1 r).eval (awCoord z)
  constructor <;> (field_simp [hsub0, hsubp, hsubm]; rw [← hp, ← hm]; ring)

/-- Second-order identity for `awAvg`:
`S_q(S_q(f)) = C (α(r)) * U_2(r) * D_q(D_q(f)) + U_1(r) * S_q(D_q(f)) + f`. -/
theorem awAvg_awAvg {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f : K[X]) :
    awAvg r (awAvg r f) =
      C (awAlpha r) * awU2 r * awDeriv r (awDeriv r f) +
        awU1 r * awAvg r (awDeriv r f) + f :=
  eq_of_eval_awCoord_cofinite (S := ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (by simp)
    fun _ hz ↦ (awSecondOrder_pointwise hr0 hr2 hz f).1

/-- Commutation relation between `awDeriv` and `awAvg`:
`D_q(S_q(f)) = C (α(r)) * S_q(D_q(f)) + U_1(r) * D_q(D_q(f))`. -/
theorem awDeriv_awAvg {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (f : K[X]) :
    awDeriv r (awAvg r f) =
      C (awAlpha r) * awAvg r (awDeriv r f) + awU1 r * awDeriv r (awDeriv r f) :=
  eq_of_eval_awCoord_cofinite (S := ({0, 1, -1, r, -r, r⁻¹, -r⁻¹} : Set K)) (by simp)
    fun _ hz ↦ (awSecondOrder_pointwise hr0 hr2 hz f).2

/-- Iterated Leibniz-type formula for `(awDeriv r)^[k] (X * f)` (`1 ≤ k`):
`D_q^k(X f) = C (γ_k) * S_q(D_q^{k-1} f) + C (δ_k) * X * D_q^k(f)`. -/
theorem awDeriv_iterate_X_mul {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (f : K[X]) :
    (awDeriv r)^[k] (X * f) =
      C (awGamma r k) * awAvg r ((awDeriv r)^[k - 1] f) +
        C (awDelta r k) * X * (awDeriv r)^[k] f := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => simp [awDeriv_X_mul hr0 hr2, awGamma_one hr0 hr2]
  | succ m ih =>
    rw [Function.iterate_succ_apply' (awDeriv r) (m + 1) (X * f), ih]
    simp only [Nat.add_sub_cancel, map_add, awDeriv_C_mul, mul_assoc (C (awDelta r (m + 1))) X,
      awDeriv_awAvg hr0 hr2, awDeriv_X_mul hr0 hr2, awU1_def]
    rw [← Function.iterate_succ_apply' (awDeriv r) m f,
      ← Function.iterate_succ_apply' (awDeriv r) (m + 1) f]
    have hγ : C (awGamma r (m + 2)) =
        C (awAlpha r) * C (awGamma r (m + 1)) + C (awDelta r (m + 1)) := by
      rw [← map_mul, ← map_add, awGamma_add_one hr0 hr2 (m + 1)]
    have hδ : C (awDelta r (m + 2)) =
        C (awAlpha r) * C (awDelta r (m + 1)) +
          C (awAlpha r ^ 2 - 1) * C (awGamma r (m + 1)) := by
      rw [← map_mul, ← map_mul, ← map_add, awDelta_add_one hr0 hr2 (m + 1)]
    rw [hγ, hδ]; ring

end OperatorAlgebra

/-! ### Section 4: Degree, Leading Coefficient, Kernel Lemmas, and Concrete Witnesses -/

section DegreeAndKernel

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma degree_C_mul_le' (c : K) (p : K[X]) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0 <;> [simp [hc]; rw [degree_C_mul hc]]

private lemma degree_map_le_of_T {L : K[X] →ₗ[K] K[X]} {d : ℕ} {b : WithBot ℕ}
    (hT : ∀ n ≤ d, (L (Chebyshev.T K n)).degree ≤ b) {f : K[X]} (hf : f.degree ≤ d) :
    (L f).degree ≤ b := by
  have hspan := (Chebyshev.chebyshevTSequence K).span_degreeLE (m := d) fun i _ ↦
    isUnit_leadingCoeff_T i
  refine Submodule.span_induction (p := fun p _ ↦ (L p).degree ≤ b) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (degree_add_le _ _).trans (max_le hx hy))
    (fun _ _ _ hx ↦ by rw [map_smul, smul_eq_C_mul]; exact (degree_C_mul_le' _ _).trans hx)
    (hspan.symm ▸ (mem_degreeLE.mpr hf))
  rintro _ ⟨n, hn, rfl⟩; exact hT n hn

private lemma exists_chebyshev_decomp {f : K[X]} (hf : f ≠ 0) :
    ∃ (c : K) (g : K[X]),
      c * (Chebyshev.T K f.natDegree).leadingCoeff = f.leadingCoeff ∧
      c ≠ 0 ∧ f = C c * Chebyshev.T K f.natDegree + g ∧ g.degree < f.natDegree := by
  let d := f.natDegree
  have hTl : (Chebyshev.T K d).leadingCoeff ≠ 0 := by
    rw [Chebyshev.leadingCoeff_T]; exact pow_ne_zero _ two_ne_zero
  let c := f.leadingCoeff / (Chebyshev.T K d).leadingCoeff
  have hcm : c * (Chebyshev.T K d).leadingCoeff = f.leadingCoeff := div_mul_cancel₀ _ hTl
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hf) hTl
  let head := C c * Chebyshev.T K d
  have hhd : head.degree = d := by rw [degree_C_mul hc0, Chebyshev.degree_T]; simp
  have hhl : head.leadingCoeff = f.leadingCoeff := by rw [leadingCoeff_mul, leadingCoeff_C, hcm]
  exact ⟨c, f - head, hcm, hc0, by simp [head, d], by
    have hfg : f.degree = head.degree := by rw [degree_eq_natDegree hf, hhd]
    simpa [degree_eq_natDegree hf] using degree_sub_lt_left hfg hf hhl.symm⟩

private lemma degree_awDeriv_lt_of_degree_le (r : K) (d : ℕ) {f : K[X]} (hf : f.degree ≤ d) :
    (awDeriv r f).degree < d := by
  cases d with
  | zero =>
    refine (degree_map_le_of_T (d := 0) (b := ⊥) (fun n hn ↦ ?_) hf).trans_lt (WithBot.bot_lt_coe 0)
    have : n = 0 := by omega
    subst this; rw [Nat.cast_zero, awDeriv_T_zero, degree_zero]
  | succ m =>
    refine (degree_map_le_of_T (d := m + 1) (b := m) (fun n hn ↦ ?_) hf).trans_lt
      (by exact_mod_cast Nat.lt_succ_self m)
    cases n with
    | zero => rw [Nat.cast_zero, awDeriv_T_zero, degree_zero]; exact bot_le
    | succ k =>
      rw [Nat.cast_add, Nat.cast_one, awDeriv_T_succ]
      exact (degree_C_mul_le' _ _).trans (by rw [Chebyshev.degree_U_natCast]
                                             exact_mod_cast (show k ≤ m by omega))

/-- For every nonzero polynomial `f`, `awDeriv r f` has strictly smaller degree than `f`. -/
theorem degree_awDeriv_lt (r : K) {f : K[X]} (hf : f ≠ 0) : (awDeriv r f).degree < f.degree := by
  rw [degree_eq_natDegree hf]
  exact degree_awDeriv_lt_of_degree_le r f.natDegree (by rw [degree_eq_natDegree hf])

/-- For every polynomial `f`, `(awDeriv r f).natDegree ≤ f.natDegree - 1`. -/
theorem natDegree_awDeriv_le (r : K) (f : K[X]) : (awDeriv r f).natDegree ≤ f.natDegree - 1 := by
  by_cases hf : f = 0; · simp [hf]
  by_cases h0 : f.natDegree = 0; · rw [eq_C_of_natDegree_eq_zero h0, awDeriv_C]; simp
  by_cases hDf : awDeriv r f = 0; · simp [hDf]
  have hlt : (awDeriv r f).degree < f.natDegree := by
    simpa [degree_eq_natDegree hf] using degree_awDeriv_lt r hf
  rw [degree_eq_natDegree hDf, Nat.cast_lt] at hlt; omega

private lemma awDeriv_degree_leadingCoeff {r : K} {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hγ : awGamma r f.natDegree ≠ 0) :
    (awDeriv r f).degree = (f.natDegree - 1 : ℕ) ∧
      (awDeriv r f).leadingCoeff = awGamma r f.natDegree * f.leadingCoeff := by
  obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨c, g, hc_mul, hc0, hfg, hg_deg⟩ := exists_chebyshev_decomp hf
  rw [hm] at hfg hg_deg hγ hc_mul ⊢
  have hdg : (awDeriv r g).degree < m :=
    degree_awDeriv_lt_of_degree_le r m (Order.le_of_lt_succ (by exact_mod_cast hg_deg))
  have hld : (C (c * awGamma r (m + 1)) * Chebyshev.U K m).degree = m := by
    rw [degree_C_mul (mul_ne_zero hc0 hγ), Chebyshev.degree_U_natCast]
  have hAw : awDeriv r f = C (c * awGamma r (m + 1)) * Chebyshev.U K m + awDeriv r g := by
    conv_lhs => rw [hfg]
    rw [map_add, awDeriv_C_mul, Nat.cast_add, Nat.cast_one, awDeriv_T_succ, ← mul_assoc, ← map_mul]
  refine ⟨by rw [hAw, Nat.add_sub_cancel, degree_add_eq_left_of_degree_lt (hdg.trans_eq hld.symm),
    hld], ?_⟩
  rw [hAw, leadingCoeff_add_of_degree_lt' (hdg.trans_eq hld.symm), leadingCoeff_mul, leadingCoeff_C,
    Chebyshev.leadingCoeff_U_natCast]
  have hTl : (Chebyshev.T K ((m + 1 : ℕ) : ℤ)).leadingCoeff = 2 ^ m := by
    rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast]; simp
  rw [hTl] at hc_mul; rw [← hc_mul]; ring

/-- Degree of `awDeriv r f` when `f ≠ 0`, `1 ≤ f.natDegree`, and `awGamma r f.natDegree ≠ 0`. -/
theorem degree_awDeriv {r : K} {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hγ : awGamma r f.natDegree ≠ 0) : (awDeriv r f).degree = (f.natDegree - 1 : ℕ) :=
  (awDeriv_degree_leadingCoeff hf hd hγ).1

/-- Natural degree of `awDeriv r f` when `f ≠ 0`, `1 ≤ f.natDegree`, and `γ_d ≠ 0`. -/
theorem natDegree_awDeriv {r : K} {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hγ : awGamma r f.natDegree ≠ 0) : (awDeriv r f).natDegree = f.natDegree - 1 :=
  natDegree_eq_of_degree_eq_some (degree_awDeriv hf hd hγ)

/-- Nonvanishing of `awDeriv r f` when `f ≠ 0`, `1 ≤ f.natDegree`, and `γ_d ≠ 0`. -/
theorem awDeriv_ne_zero {r : K} {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hγ : awGamma r f.natDegree ≠ 0) : awDeriv r f ≠ 0 := by
  intro h0; have h := degree_awDeriv hf hd hγ; simp [h0] at h

/-- Leading coefficient of `awDeriv r f` when `f ≠ 0`, `1 ≤ f.natDegree`, and `γ_d ≠ 0`. -/
theorem leadingCoeff_awDeriv {r : K} {f : K[X]} (hf : f ≠ 0) (hd : 1 ≤ f.natDegree)
    (hγ : awGamma r f.natDegree ≠ 0) :
    (awDeriv r f).leadingCoeff = awGamma r f.natDegree * f.leadingCoeff :=
  (awDeriv_degree_leadingCoeff hf hd hγ).2

/-- For every polynomial `f`, `(awAvg r f).degree ≤ f.degree`. -/
theorem degree_awAvg_le (r : K) (f : K[X]) : (awAvg r f).degree ≤ f.degree := by
  by_cases hf : f = 0; · simp [hf]
  rw [degree_eq_natDegree hf]
  exact degree_map_le_of_T (d := f.natDegree) (fun n hn ↦ by
    rw [awAvg_T]; exact (degree_C_mul_le' _ _).trans (by rw [Chebyshev.degree_T]; simpa using hn))
    (by rw [degree_eq_natDegree hf])

/-- For every polynomial `f`, `(awAvg r f).natDegree ≤ f.natDegree`. -/
theorem natDegree_awAvg_le (r : K) (f : K[X]) : (awAvg r f).natDegree ≤ f.natDegree :=
  natDegree_le_natDegree (degree_awAvg_le r f)

private lemma awAvg_degree_leadingCoeff {r : K} {f : K[X]} (hf : f ≠ 0)
    (hδ : awDelta r f.natDegree ≠ 0) :
    (awAvg r f).degree = f.natDegree ∧
      (awAvg r f).leadingCoeff = awDelta r f.natDegree * f.leadingCoeff := by
  obtain ⟨c, g, hc_mul, hc0, hfg, hg_deg⟩ := exists_chebyshev_decomp hf
  have hld : (C (c * awDelta r f.natDegree) * Chebyshev.T K f.natDegree).degree = f.natDegree := by
    rw [degree_C_mul (mul_ne_zero hc0 hδ), Chebyshev.degree_T]; simp
  have hdg : (awAvg r g).degree < f.natDegree := (degree_awAvg_le r g).trans_lt hg_deg
  have hAw : awAvg r f = C (c * awDelta r f.natDegree) * Chebyshev.T K f.natDegree + awAvg r g := by
    conv_lhs => rw [hfg]; rw [map_add, awAvg_C_mul, awAvg_T, ← mul_assoc, ← map_mul]
  exact ⟨by rw [hAw, degree_add_eq_left_of_degree_lt (hdg.trans_eq hld.symm), hld],
    by rw [hAw, leadingCoeff_add_of_degree_lt' (hdg.trans_eq hld.symm), leadingCoeff_mul,
      leadingCoeff_C, ← hc_mul]; ring⟩

/-- Degree of `awAvg r f` when `f ≠ 0` and `awDelta r f.natDegree ≠ 0`. -/
theorem degree_awAvg {r : K} {f : K[X]} (hf : f ≠ 0) (hδ : awDelta r f.natDegree ≠ 0) :
    (awAvg r f).degree = f.natDegree := (awAvg_degree_leadingCoeff hf hδ).1

/-- Natural degree of `awAvg r f` when `f ≠ 0` and `awDelta r f.natDegree ≠ 0`. -/
theorem natDegree_awAvg {r : K} {f : K[X]} (hf : f ≠ 0) (hδ : awDelta r f.natDegree ≠ 0) :
    (awAvg r f).natDegree = f.natDegree := natDegree_eq_of_degree_eq_some (degree_awAvg hf hδ)

/-- Nonvanishing of `awAvg r f` when `f ≠ 0` and `awDelta r f.natDegree ≠ 0`. -/
theorem awAvg_ne_zero {r : K} {f : K[X]} (hf : f ≠ 0) (hδ : awDelta r f.natDegree ≠ 0) :
    awAvg r f ≠ 0 := by intro h0; have h := degree_awAvg hf hδ; simp [h0] at h

/-- Leading coefficient of `awAvg r f` when `f ≠ 0` and `awDelta r f.natDegree ≠ 0`. -/
theorem leadingCoeff_awAvg {r : K} {f : K[X]} (hf : f ≠ 0) (hδ : awDelta r f.natDegree ≠ 0) :
    (awAvg r f).leadingCoeff = awDelta r f.natDegree * f.leadingCoeff :=
  (awAvg_degree_leadingCoeff hf hδ).2

/-- Iterated `awDeriv` annihilates every polynomial of degree `< k`. -/
theorem awDeriv_iterate_eq_zero_of_degree_lt (r : K) {k : ℕ} {f : K[X]} (hf : f.degree < k) :
    (awDeriv r)^[k] f = 0 := by
  induction k generalizing f with
  | zero =>
    cases hfd : f.degree with
    | bot => simp [degree_eq_bot.mp hfd]
    | coe m => rw [hfd] at hf; exact absurd (WithBot.coe_lt_coe.mp hf) (Nat.not_lt_zero m)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hf0 : f = 0; · simp [hf0, Function.iterate_fixed (map_zero (awDeriv r))]
    exact ih ((degree_awDeriv_lt r hf0).trans_le (Order.le_of_lt_succ (by exact_mod_cast hf)))

/-- Iterated `awDeriv` annihilates every polynomial with `f.natDegree < k`. -/
theorem awDeriv_iterate_eq_zero_of_natDegree_lt (r : K) {k : ℕ} {f : K[X]}
    (hf : f.natDegree < k) : (awDeriv r)^[k] f = 0 := by
  by_cases hf0 : f = 0; · simp [hf0, Function.iterate_fixed (map_zero (awDeriv r))]
  exact awDeriv_iterate_eq_zero_of_degree_lt r (by rw [degree_eq_natDegree hf0]; exact_mod_cast hf)

private lemma awDeriv_iterate_spec {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0) :
    ∀ {k : ℕ} {f : K[X]}, f ≠ 0 → k ≤ f.natDegree →
      (awDeriv r)^[k] f ≠ 0 ∧ ((awDeriv r)^[k] f).natDegree = f.natDegree - k ∧
      ((awDeriv r)^[k] f).leadingCoeff =
        (awGammaFact r f.natDegree / awGammaFact r (f.natDegree - k)) * f.leadingCoeff := by
  intro k; induction k with
  | zero =>
    intro f hf _
    simp [hf, div_self (awGammaFact_ne_zero_of_forall (n := f.natDegree) fun m hm _ ↦ hγ m hm)]
  | succ k ih =>
    intro f hf hk
    obtain ⟨hg0, hgdeg, hglead⟩ := ih hf (Nat.le_of_succ_le hk)
    set g := (awDeriv r)^[k] f
    have hgd : 1 ≤ g.natDegree := by omega
    have hγg : awGamma r g.natDegree ≠ 0 := hγ g.natDegree hgd
    rw [Function.iterate_succ_apply']
    refine ⟨awDeriv_ne_zero hg0 hgd hγg, by rw [natDegree_awDeriv hg0 hgd hγg, hgdeg]; omega, ?_⟩
    rw [leadingCoeff_awDeriv hg0 hgd hγg, hgdeg, hglead]
    have hsplit : f.natDegree - k = (f.natDegree - (k + 1)) + 1 := by omega
    have hfac := awGammaFact_ne_zero_of_forall (n := f.natDegree - (k + 1)) fun m hm _ ↦ hγ m hm
    rw [hsplit, awGammaFact_succ]
    have hγ' : awGamma r (f.natDegree - (k + 1) + 1) ≠ 0 := hγ _ (by omega)
    field_simp [hfac, hγ']

/-- Nonvanishing of `(awDeriv r)^[k] f` when `f ≠ 0`, `k ≤ f.natDegree`, and `∀ m ≥ 1, γ_m ≠ 0`. -/
theorem awDeriv_iterate_ne_zero {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0)
    {k : ℕ} {f : K[X]} (hf : f ≠ 0) (hk : k ≤ f.natDegree) : (awDeriv r)^[k] f ≠ 0 :=
  (awDeriv_iterate_spec hγ hf hk).1

/-- Natural degree of `(awDeriv r)^[k] f` when `f ≠ 0`, `k ≤ f.natDegree`, and
`∀ m ≥ 1, γ_m ≠ 0`. -/
theorem natDegree_awDeriv_iterate {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0)
    {k : ℕ} {f : K[X]} (hf : f ≠ 0) (hk : k ≤ f.natDegree) :
    ((awDeriv r)^[k] f).natDegree = f.natDegree - k := (awDeriv_iterate_spec hγ hf hk).2.1

/-- Leading coefficient of `(awDeriv r)^[k] f` when `f ≠ 0`, `k ≤ f.natDegree`, and
`∀ m ≥ 1, γ_m ≠ 0`. -/
theorem leadingCoeff_awDeriv_iterate {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0)
    {k : ℕ} {f : K[X]} (hf : f ≠ 0) (hk : k ≤ f.natDegree) :
    ((awDeriv r)^[k] f).leadingCoeff =
      (awGammaFact r f.natDegree / awGammaFact r (f.natDegree - k)) * f.leadingCoeff :=
  (awDeriv_iterate_spec hγ hf hk).2.2

/-- If `∀ m ≥ 1, awGamma r m ≠ 0` and `(awDeriv r)^[k] f = 0`, then `f.degree < k`. -/
theorem degree_lt_of_awDeriv_iterate_eq_zero {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0)
    {k : ℕ} {f : K[X]} (h : (awDeriv r)^[k] f = 0) : f.degree < k := by
  by_contra hnot
  have hf0 : f ≠ 0 := fun hf0 ↦ hnot (by simp [hf0])
  rw [degree_eq_natDegree hf0, Nat.cast_lt, not_lt] at hnot
  exact awDeriv_iterate_ne_zero hγ hf0 hnot h

/-- Kernel characterization of `(awDeriv r)^[k]` when `∀ m ≥ 1, awGamma r m ≠ 0`. -/
theorem awDeriv_iterate_eq_zero_iff {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0)
    (k : ℕ) (f : K[X]) : (awDeriv r)^[k] f = 0 ↔ f.degree < k :=
  ⟨degree_lt_of_awDeriv_iterate_eq_zero hγ, awDeriv_iterate_eq_zero_of_degree_lt r⟩

/-- Kernel of `awDeriv r` when `∀ m ≥ 1, awGamma r m ≠ 0`: `awDeriv r f = 0 ↔ f.natDegree = 0`. -/
theorem awDeriv_eq_zero_iff {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0) (f : K[X]) :
    awDeriv r f = 0 ↔ f.natDegree = 0 := by
  have h1 := awDeriv_iterate_eq_zero_iff hγ 1 f
  rw [Function.iterate_one] at h1; rw [h1]
  constructor
  · intro hlt
    by_cases hf0 : f = 0; · simp [hf0]
    have hlt' : (f.natDegree : WithBot ℕ) < (1 : ℕ) := by simpa [degree_eq_natDegree hf0] using hlt
    rw [Nat.cast_lt] at hlt'; omega
  · intro h0; rw [eq_C_of_natDegree_eq_zero h0]; exact degree_C_le.trans_lt (by norm_num)

/-- Constant-polynomial characterization of the kernel of `awDeriv r`:
`awDeriv r f = 0 ↔ ∃ c, f = C c` when `∀ m ≥ 1, awGamma r m ≠ 0`. -/
theorem awDeriv_eq_zero_iff_exists_C {r : K} (hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0) (f : K[X]) :
    awDeriv r f = 0 ↔ ∃ c, f = C c := by
  rw [awDeriv_eq_zero_iff hγ f]
  exact ⟨fun h ↦ ⟨f.coeff 0, eq_C_of_natDegree_eq_zero h⟩, fun ⟨c, hc⟩ ↦ by simp [hc]⟩

example : awDeriv (1 / 2 : ℚ) (X ^ 2) = C (5 / 2) * X := by
  rw [awDeriv_X_sq, awGamma_two (by norm_num) (by norm_num), awAlpha_def]; norm_num

example : awAvg (1 / 2 : ℚ) (X ^ 2) = C (17 / 8) * X ^ 2 - C (9 / 16) := by
  rw [awAvg_X_sq, awDelta_def]
  have h1 : (((1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ)⁻¹ ^ 2) / 2) = 17 / 8 := by norm_num
  have h2 : (1 - (17 / 8 : ℚ)) / 2 = -(9 / 16 : ℚ) := by norm_num
  rw [h1, h2, map_neg, sub_eq_add_neg]

example : awDeriv (1 / 2 : ℚ) (C 5) = 0 := awDeriv_C (1 / 2 : ℚ) 5

end DegreeAndKernel

end Polynomial

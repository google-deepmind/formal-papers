module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import Mathlib.RingTheory.PowerSeries.Exp
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Riordan Arrays and Modified Bessel Generating Series

Theory of **exponential Riordan arrays** `[g, f]` over commutative `ℚ`-algebras, the Exponential
Fundamental Theorem of Riordan Arrays (FTRA), the exponential Riordan group `ExpRiordanArray R`,
Pascal's exponential array `[exp R, X]`, the modified Bessel exponential Riordan arrays `I₀` and
`I₁ / x`, concrete `ℚ`-witnesses, and the `HasSum` bridge to `Complex.besselI`.

## References

* Paul Barry, *On the duals of the Fibonacci and Catalan-Fibonacci polynomials and Motzkin
  paths*, arXiv:2101.10218 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Exponential Riordan Entries and Formal Bessel Series -/

namespace PowerSeries

section ExpRiordan

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma natCast_factorial_mul_inv (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  have hq : (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_one]

/-- The `(n, k)`-entry `(n! / k!) * [Xⁿ](g * f ^ k)` of the exponential Riordan array `[g, f]`
over a commutative `ℚ`-algebra `R`. -/
noncomputable def expRiordanEntry (g f : R⟦X⟧) (n k : ℕ) : R :=
  (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff n (g * f ^ k)

/-- Unfolding formula for `PowerSeries.expRiordanEntry`. -/
theorem expRiordanEntry_def (g f : R⟦X⟧) (n k : ℕ) :
    expRiordanEntry g f n k =
      (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff n (g * f ^ k) := by rfl

/-- Entries strictly above the main diagonal vanish when `constantCoeff f = 0`. -/
theorem expRiordanEntry_eq_zero_of_lt {g f : R⟦X⟧} (hf : constantCoeff f = 0)
    {n k : ℕ} (h : n < k) : expRiordanEntry g f n k = 0 := by
  rw [expRiordanEntry_def, coeff_mul_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr h)
    (le_order_pow_of_constantCoeff_eq_zero k hf)), mul_zero]

/-- Diagonal evaluation `expRiordanEntry g f n n = g(0) * ([X¹] f) ^ n` when `f(0) = 0`. -/
theorem expRiordanEntry_diag (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    expRiordanEntry g f n n = constantCoeff g * coeff 1 f ^ n := by
  rw [expRiordanEntry_def, natCast_factorial_mul_inv, one_mul]
  conv_lhs => rw [← X_mul_shift_of_constantCoeff_zero hf]
  have hmul : g * (X * shift f) ^ n = X ^ n * (g * shift f ^ n) := by rw [mul_pow]; ring
  have hsf : constantCoeff (shift f) = coeff 1 f := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_shift]
  rw [hmul, coeff_X_pow_mul']
  simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
    map_pow, hsf]

/-- Column-`0` evaluation `expRiordanEntry g f n 0 = n! * [Xⁿ] g`. -/
@[simp] theorem expRiordanEntry_zero_right (g f : R⟦X⟧) (n : ℕ) :
    expRiordanEntry g f n 0 = (n.factorial : R) * coeff n g := by simp [expRiordanEntry_def]

/-- Entry formula for `[exp R, X]`: `expRiordanEntry (exp R) X n k = (n.choose k : R)`. -/
theorem expRiordanEntry_exp_X (n k : ℕ) :
    expRiordanEntry (exp R) (X : R⟦X⟧) n k = (n.choose k : R) := by
  rw [expRiordanEntry_def, coeff_mul_X_pow']
  split_ifs with hk
  · rw [coeff_exp]
    have hfac : ((n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ)) =
        (n.choose k : ℚ) := by rw [← hfac]; field_simp [hk0, hnk0]
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, hq, map_natCast]
  · rw [mul_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]

/-- Unbundled Exponential FTRA on ordinary coefficients: summing `expRiordanEntry g f n k`
against `(k! : R) * coeff k h` produces `(n! : R) * coeff n (g * h.subst f)`. -/
theorem sum_expRiordanEntry_mul_coeff (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (h : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), expRiordanEntry g f n k * ((k.factorial : R) * coeff k h) =
      (n.factorial : R) * coeff n (g * h.subst f) := by
  rw [coeff_mul_subst_eq_sum_range g h hf n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [expRiordanEntry_def, smul_eq_mul]
  have hk := natCast_factorial_mul_inv (R := R) k
  linear_combination (n.factorial : R) * coeff n (g * f ^ k) * coeff k h * hk

/-- Unbundled Exponential Fundamental Theorem of Riordan Arrays (FTRA): for `a : ℕ → R` and
`constantCoeff f = 0`, `∑ k ∈ range (n + 1), expRiordanEntry g f n k * a k` equals `n!` times
`[Xⁿ](g * h(f))` where `h = ∑ k, (a k / k!) X^k`. -/
theorem sum_expRiordanEntry_mul (g : R⟦X⟧) {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), expRiordanEntry g f n k * a k =
      (n.factorial : R) *
        coeff n (g * (mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k).subst f) := by
  let h : R⟦X⟧ := mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k
  have hmul : ∀ k : ℕ, (k.factorial : R) * coeff k h = a k := fun k ↦ by
    rw [coeff_mk, ← mul_assoc, natCast_factorial_mul_inv, one_mul]
  simpa only [hmul] using sum_expRiordanEntry_mul_coeff g hf h n

end ExpRiordan

section BesselSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Even formal generating series `I₀(2 √c · X) = ∑ m ≥ 0, (1 / m!²) * c^m * X^(2m)`. -/
noncomputable def besselI0EvenSeries (c : R) : R⟦X⟧ :=
  mk fun n ↦
    if Even n then algebraMap ℚ R (1 / (((n / 2).factorial : ℚ) ^ 2)) * c ^ (n / 2) else 0

/-- Unfolding formula for `PowerSeries.besselI0EvenSeries`. -/
theorem besselI0EvenSeries_def (c : R) :
    besselI0EvenSeries c = mk fun n ↦
      if Even n then algebraMap ℚ R (1 / (((n / 2).factorial : ℚ) ^ 2)) * c ^ (n / 2)
      else 0 := by rfl

/-- Coefficient evaluation for `PowerSeries.besselI0EvenSeries`. -/
@[simp, grind =] theorem coeff_besselI0EvenSeries (c : R) (n : ℕ) :
    coeff n (besselI0EvenSeries c) = if Even n then
      algebraMap ℚ R (1 / (((n / 2).factorial : ℚ) ^ 2)) * c ^ (n / 2) else 0 := by
  rw [besselI0EvenSeries_def, coeff_mk]

/-- Even-index coefficient of `PowerSeries.besselI0EvenSeries`. -/
theorem coeff_besselI0EvenSeries_two_mul (c : R) (m : ℕ) :
    coeff (2 * m) (besselI0EvenSeries c) =
      algebraMap ℚ R (1 / ((m.factorial : ℚ) ^ 2)) * c ^ m := by simp

/-- Odd-index coefficient of `PowerSeries.besselI0EvenSeries`. -/
theorem coeff_besselI0EvenSeries_odd (c : R) (m : ℕ) :
    coeff (2 * m + 1) (besselI0EvenSeries c) = 0 := by simp

/-- Constant coefficient of `PowerSeries.besselI0EvenSeries c` is `1`. -/
@[simp] theorem constantCoeff_besselI0EvenSeries (c : R) :
    constantCoeff (besselI0EvenSeries c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_besselI0EvenSeries]; simp

/-- The constant coefficient of `PowerSeries.besselI0EvenSeries c` is a unit in `R`. -/
theorem isUnit_constantCoeff_besselI0EvenSeries (c : R) :
    IsUnit (constantCoeff (besselI0EvenSeries c)) := by
  rw [constantCoeff_besselI0EvenSeries]; exact isUnit_one

/-- Even formal series `I₁(2 √c · X) / (√c · X) = ∑ m ≥ 0, (1 / (m!(m+1)!)) * c^m * X^(2m)`. -/
noncomputable def besselI1DivEvenSeries (c : R) : R⟦X⟧ :=
  mk fun n ↦ if Even n then
    algebraMap ℚ R (1 / ((n / 2).factorial * (n / 2 + 1).factorial : ℚ)) * c ^ (n / 2) else 0

/-- Unfolding formula for `PowerSeries.besselI1DivEvenSeries`. -/
theorem besselI1DivEvenSeries_def (c : R) :
    besselI1DivEvenSeries c = mk fun n ↦ if Even n then
      algebraMap ℚ R (1 / ((n / 2).factorial * (n / 2 + 1).factorial : ℚ)) * c ^ (n / 2)
    else 0 := by rfl

/-- Coefficient evaluation for `PowerSeries.besselI1DivEvenSeries`. -/
@[simp, grind =] theorem coeff_besselI1DivEvenSeries (c : R) (n : ℕ) :
    coeff n (besselI1DivEvenSeries c) = if Even n then
      algebraMap ℚ R (1 / ((n / 2).factorial * (n / 2 + 1).factorial : ℚ)) * c ^ (n / 2)
    else 0 := by rw [besselI1DivEvenSeries_def, coeff_mk]

/-- Even-index coefficient of `PowerSeries.besselI1DivEvenSeries`. -/
theorem coeff_besselI1DivEvenSeries_two_mul (c : R) (m : ℕ) :
    coeff (2 * m) (besselI1DivEvenSeries c) =
      algebraMap ℚ R (1 / (m.factorial * (m + 1).factorial : ℚ)) * c ^ m := by simp

/-- Odd-index coefficient of `PowerSeries.besselI1DivEvenSeries`. -/
theorem coeff_besselI1DivEvenSeries_odd (c : R) (m : ℕ) :
    coeff (2 * m + 1) (besselI1DivEvenSeries c) = 0 := by simp

/-- Constant coefficient of `PowerSeries.besselI1DivEvenSeries c` is `1`. -/
@[simp] theorem constantCoeff_besselI1DivEvenSeries (c : R) :
    constantCoeff (besselI1DivEvenSeries c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_besselI1DivEvenSeries]; simp

/-- The constant coefficient of `PowerSeries.besselI1DivEvenSeries c` is a unit in `R`. -/
theorem isUnit_constantCoeff_besselI1DivEvenSeries (c : R) :
    IsUnit (constantCoeff (besselI1DivEvenSeries c)) := by
  rw [constantCoeff_besselI1DivEvenSeries]; exact isUnit_one

omit [Algebra ℚ R] in
private lemma smul_X_pow_eq (b : R) (k : ℕ) : (b • (X : R⟦X⟧)) ^ k = C (b ^ k) * X ^ k := by
  rw [← smul_eq_C_mul, smul_pow]

private lemma expRiordanEntry_even_smul_X (d : ℕ → ℚ) (c b : R) (n k : ℕ) :
    expRiordanEntry (mk fun m ↦ if Even m then algebraMap ℚ R (d (m / 2)) * c ^ (m / 2) else 0)
        (b • X) n k =
      if k ≤ n ∧ (n - k) % 2 = 0 then
        algebraMap ℚ R ((n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * d ((n - k) / 2)) *
          c ^ ((n - k) / 2) * b ^ k
      else 0 := by
  rw [expRiordanEntry_def, smul_X_pow_eq, ← mul_assoc, coeff_mul_X_pow']
  by_cases hk : k ≤ n
  · simp only [hk, ↓reduceIte, true_and]; rw [mul_comm _ (C (b ^ k)), coeff_C_mul, coeff_mk]
    by_cases hev : Even (n - k)
    · simp only [hev, ↓reduceIte, Nat.even_iff.mp hev, map_mul, map_natCast]; ring
    · simp [hev, show (n - k) % 2 ≠ 0 from fun h ↦ hev (Nat.even_iff.mpr h)]
  · simp [hk]

omit [Algebra ℚ R] in
private lemma rat_factorial_mul_inv_sq {n k m : ℕ} (hk : k ≤ n) (hnk : n - k = 2 * m) :
    (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((m.factorial : ℚ) ^ 2)) =
      (n.choose k : ℚ) * (m.centralBinom : ℚ) := by
  have h1 : (n.factorial : ℚ) = (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  have hcb : m.centralBinom * m.factorial * m.factorial = (n - k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← hnk]
    simpa [show n - k - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ n - k by omega)
  have h2 : ((n - k).factorial : ℚ) = (m.centralBinom : ℚ) * (m.factorial : ℚ) ^ 2 := by
    exact_mod_cast by rw [← hcb]; ring
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [h1, h2]; field_simp [hk0, hm0]

/-- Closed entry formula for `[besselI0EvenSeries c, b • X]` in terms of central binomial
coefficients. -/
theorem expRiordanEntry_besselI0EvenSeries_smul_X (c b : R) (n k : ℕ) :
    expRiordanEntry (besselI0EvenSeries c) (b • X) n k =
      if k ≤ n ∧ (n - k) % 2 = 0 then
        (n.choose k : R) * (((n - k) / 2).centralBinom : R) * c ^ ((n - k) / 2) * b ^ k
      else 0 := by
  rw [besselI0EvenSeries_def, expRiordanEntry_even_smul_X (fun m ↦ 1 / ((m.factorial : ℚ) ^ 2))]
  split_ifs with h
  · have hnk : n - k = 2 * ((n - k) / 2) :=
      (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_iff.mpr h.2))).symm
    rw [rat_factorial_mul_inv_sq h.1 hnk, map_mul, map_natCast, map_natCast]
  · rfl

/-- Closed entry formula for `[besselI1DivEvenSeries c, b • X]` in terms of Catalan numbers. -/
theorem expRiordanEntry_besselI1DivEvenSeries_smul_X (c b : R) (n k : ℕ) :
    expRiordanEntry (besselI1DivEvenSeries c) (b • X) n k =
      if k ≤ n ∧ (n - k) % 2 = 0 then
        (n.choose k : R) * (catalan ((n - k) / 2) : R) * c ^ ((n - k) / 2) * b ^ k
      else 0 := by
  rw [besselI1DivEvenSeries_def,
    expRiordanEntry_even_smul_X (fun m ↦ 1 / (m.factorial * (m + 1).factorial : ℚ))]
  split_ifs with h
  · set m : ℕ := (n - k) / 2
    have hnk : n - k = 2 * m :=
      (Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_iff.mpr h.2))).symm
    have hcat : (((m : ℚ) + 1) * (catalan m : ℚ)) = (m.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom m
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hfac1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
        (1 / (m.factorial * (m + 1).factorial : ℚ)) = (n.choose k : ℚ) * (catalan m : ℚ) := by
      rw [hfac1]
      have hsq := rat_factorial_mul_inv_sq h.1 hnk
      calc
        (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) *
            (1 / (m.factorial * (((m : ℚ) + 1) * m.factorial)))
          = ((n.factorial : ℚ) * (1 / (k.factorial : ℚ)) * (1 / ((m.factorial : ℚ) ^ 2))) /
              ((m : ℚ) + 1) := by field_simp [hm0, hm1]
        _ = (n.choose k : ℚ) * (catalan m : ℚ) := by rw [hsq, ← hcat]; field_simp [hm1]
    rw [hq, map_mul, map_natCast, map_natCast]
  · rfl

end BesselSeries

end PowerSeries

/-! ### 2. Proper Exponential Riordan Arrays and the Exponential Riordan Group -/

namespace Combinatorics

open scoped PowerSeries

/-- A proper exponential Riordan array `[g, f]` over a commutative `ℚ`-algebra `R`, where
`g ∈ R⟦X⟧` has unit constant coefficient, `f ∈ R⟦X⟧` has zero constant coefficient, and
`[X¹] f` is a unit in `R`. -/
@[ext]
structure ExpRiordanArray (R : Type*) [CommRing R] [Algebra ℚ R] where
  /-- Column-`0` exponential generating series `g`. -/
  g : R⟦X⟧
  /-- Multiplier exponential generating series `f` with `f(0) = 0`. -/
  f : R⟦X⟧
  /-- Invertibility of the constant coefficient `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (PowerSeries.constantCoeff g)
  /-- Vanishing of the constant coefficient `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of the linear coefficient `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

namespace ExpRiordanArray

section Basic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Because `D.f` has zero constant term, it may be substituted into arbitrary power series. -/
theorem hasSubst_f (D : ExpRiordanArray R) : PowerSeries.HasSubst D.f :=
  .of_constantCoeff_zero' D.constantCoeff_f

/-- The column-`0` series `D.g` of a proper exponential Riordan array is a unit in `R⟦X⟧`. -/
theorem isUnit_g (D : ExpRiordanArray R) : IsUnit D.g :=
  PowerSeries.isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_g

/-- The shifted multiplier series `PowerSeries.shift D.f` is a unit in `R⟦X⟧`. -/
theorem isUnit_shift_f (D : ExpRiordanArray R) : IsUnit (PowerSeries.shift D.f) :=
  (PowerSeries.isUnit_shift_iff D.f).mpr D.isUnit_coeff_one_f

/-- The `(n, k)`-entry `(n! / k!) * [Xⁿ](D.g * D.f ^ k)` of an exponential Riordan array `D`. -/
noncomputable def entry (D : ExpRiordanArray R) (n k : ℕ) : R :=
  PowerSeries.expRiordanEntry D.g D.f n k

/-- Unfolding formula for `Combinatorics.ExpRiordanArray.entry`. -/
theorem entry_def (D : ExpRiordanArray R) (n k : ℕ) :
    D.entry n k = (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      PowerSeries.coeff n (D.g * D.f ^ k) := by rw [entry, PowerSeries.expRiordanEntry_def]

/-- Identification of `Combinatorics.ExpRiordanArray.entry` with
`PowerSeries.expRiordanEntry`. -/
theorem entry_eq_expRiordanEntry (D : ExpRiordanArray R) (n k : ℕ) :
    D.entry n k = PowerSeries.expRiordanEntry D.g D.f n k := by rfl

/-- Entries strictly above the main diagonal vanish: `D.entry n k = 0` when `n < k`. -/
theorem entry_eq_zero_of_lt (D : ExpRiordanArray R) {n k : ℕ} (h : n < k) : D.entry n k = 0 :=
  PowerSeries.expRiordanEntry_eq_zero_of_lt D.constantCoeff_f h

/-- The `n`-th diagonal entry of `D = [g, f]` equals `g(0) * ([X¹] f) ^ n`. -/
@[simp] theorem entry_diag (D : ExpRiordanArray R) (n : ℕ) :
    D.entry n n = PowerSeries.constantCoeff D.g * PowerSeries.coeff 1 D.f ^ n :=
  PowerSeries.expRiordanEntry_diag D.g D.constantCoeff_f n

/-- Column-`0` entry of `D = [g, f]`: `D.entry n 0 = n! * [Xⁿ](D.g)`. -/
@[simp] theorem entry_zero_col (D : ExpRiordanArray R) (n : ℕ) :
    D.entry n 0 = (n.factorial : R) * PowerSeries.coeff n D.g :=
  PowerSeries.expRiordanEntry_zero_right D.g D.f n

/-- Every diagonal entry of a proper exponential Riordan array is a unit in `R`. -/
theorem isUnit_entry_diag (D : ExpRiordanArray R) (n : ℕ) : IsUnit (D.entry n n) := by
  rw [D.entry_diag n]; exact D.isUnit_constantCoeff_g.mul (D.isUnit_coeff_one_f.pow n)

/-- The infinite `ℕ × ℕ` matrix representation `Matrix.of D.entry` of `D`. -/
noncomputable def toMatrix (D : ExpRiordanArray R) : Matrix ℕ ℕ R := Matrix.of D.entry

/-- Unfolding formula for `Combinatorics.ExpRiordanArray.toMatrix`. -/
theorem toMatrix_def (D : ExpRiordanArray R) : D.toMatrix = Matrix.of D.entry := by rfl

/-- Entry evaluation for `Combinatorics.ExpRiordanArray.toMatrix`. -/
@[simp, grind =] theorem toMatrix_apply (D : ExpRiordanArray R) (n k : ℕ) :
    D.toMatrix n k = D.entry n k := by rfl

/-- The infinite matrix `D.toMatrix` of an exponential Riordan array is lower triangular. -/
theorem isLowerTriangular_toMatrix (D : ExpRiordanArray R) : D.toMatrix.IsLowerTriangular :=
  fun _ _ hij ↦ D.entry_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hij)

private lemma natCast_factorial_cancel {n : ℕ} {x y : R}
    (h : (n.factorial : R) * x = (n.factorial : R) * y) : x = y := by
  have hmul := congrArg (algebraMap ℚ R (1 / (n.factorial : ℚ)) * ·) h
  simpa only [← mul_assoc, mul_comm (algebraMap ℚ R _) (n.factorial : R),
    PowerSeries.natCast_factorial_mul_inv, one_mul] using hmul

/-- A proper exponential Riordan array is uniquely determined by its infinite matrix. -/
theorem toMatrix_injective : Function.Injective (ExpRiordanArray.toMatrix (R := R)) := by
  intro D₁ D₂ h
  have hg : D₁.g = D₂.g := by
    ext n; have h0 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) h
    simp only [toMatrix_apply, entry_zero_col] at h0; exact natCast_factorial_cancel h0
  have hgf : D₁.g * D₁.f = D₂.g * D₂.f := by
    ext n; have h1 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1) h
    simp only [toMatrix_apply, entry_def, Nat.factorial_one, Nat.cast_one, div_one, map_one,
      mul_one, pow_one] at h1
    exact natCast_factorial_cancel h1
  exact ExpRiordanArray.ext hg (D₂.isUnit_g.mul_left_cancel (hg ▸ hgf))

/-- The `(n + 1) × (n + 1)` leading principal submatrix of an exponential Riordan array `D`. -/
noncomputable def leadPrincipal (D : ExpRiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R := D.toMatrix.leadPrincipal n

/-- Unfolding formula for `Combinatorics.ExpRiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (D : ExpRiordanArray R) (n : ℕ) :
    D.leadPrincipal n = D.toMatrix.leadPrincipal n := by rfl

/-- Entry evaluation for `Combinatorics.ExpRiordanArray.leadPrincipal`. -/
@[simp, grind =] theorem leadPrincipal_apply (D : ExpRiordanArray R) (n : ℕ)
    (i j : Fin (n + 1)) : D.leadPrincipal n i j = D.entry i.val j.val := by rfl

/-! #### Exponential Fundamental Theorem of Riordan Arrays (FTRA) -/

/-- Entrywise Exponential FTRA: for `D = [g, f]` and `a : ℕ → R`,
`∑ k ∈ range (n + 1), D.entry n k * a k = n! * [Xⁿ](D.g * h(D.f))` for `h = ∑ k, (a k / k!) X^k`.
-/
theorem ltMulVec_toMatrix_apply (D : ExpRiordanArray R) (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * a k =
      (n.factorial : R) * PowerSeries.coeff n (D.g *
        (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k).subst D.f) :=
  PowerSeries.sum_expRiordanEntry_mul D.g D.constantCoeff_f a n

/-- Matrix-vector Exponential FTRA: `D.toMatrix.ltMulVec a` equals `n ↦ n! * [Xⁿ](D.g * h(D.f))`.
-/
theorem ltMulVec_toMatrix (D : ExpRiordanArray R) (a : ℕ → R) :
    D.toMatrix.ltMulVec a = fun n ↦ (n.factorial : R) * PowerSeries.coeff n (D.g *
      (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k).subst D.f) := by
  ext n; simpa [Matrix.ltMulVec_apply] using D.ltMulVec_toMatrix_apply a n

/-- Generating-function form of the Exponential FTRA: the exponential generating series of
`D.toMatrix.ltMulVec a` equals `D.g * h(D.f)`. -/
theorem mk_ltMulVec_toMatrix (D : ExpRiordanArray R) (a : ℕ → R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * D.toMatrix.ltMulVec a n) =
      D.g * (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k).subst D.f := by
  rw [D.ltMulVec_toMatrix a]; ext n
  rw [PowerSeries.coeff_mk, ← mul_assoc, mul_comm (algebraMap ℚ R _) (n.factorial : R),
    PowerSeries.natCast_factorial_mul_inv, one_mul]

end Basic

/-! #### Exponential Riordan Group Structure -/

section Group

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- For `D = [g, f]`, `constantCoeff (g(f^{\langle -1 \rangle}))` is `g(0)`, hence a unit. -/
theorem isUnit_constantCoeff_g_subst_inv (D : ExpRiordanArray R) :
    IsUnit (PowerSeries.constantCoeff
      (D.g.subst (D.f.substInvOfIsUnit D.isUnit_coeff_one_f))) := by
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
    (PowerSeries.constantCoeff_substInvOfIsUnit D.f _)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact D.isUnit_constantCoeff_g

/-- Identity element `[1, X]` of `Combinatorics.ExpRiordanArray R`. -/
noncomputable instance instOne : One (ExpRiordanArray R) where
  one :=
    { g := 1, f := PowerSeries.X, isUnit_constantCoeff_g := by simp
      constantCoeff_f := PowerSeries.constantCoeff_X, isUnit_coeff_one_f := by simp }

/-- Inhabited instance on `Combinatorics.ExpRiordanArray R`, given by `[1, X]`. -/
noncomputable instance instInhabited : Inhabited (ExpRiordanArray R) := ⟨1⟩

/-- First generating series of the identity exponential Riordan array `1`. -/
@[simp] theorem one_g : (1 : ExpRiordanArray R).g = 1 := by rfl

/-- Second generating series of the identity exponential Riordan array `1`. -/
@[simp] theorem one_f : (1 : ExpRiordanArray R).f = PowerSeries.X := by rfl

/-- The infinite matrix of the identity exponential Riordan array `1` is `1`. -/
@[simp] theorem toMatrix_one : (1 : ExpRiordanArray R).toMatrix = 1 := by
  ext i j
  simp only [toMatrix_apply, entry_def, one_g, one_f, one_mul, PowerSeries.coeff_X_pow,
    Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [mul_one, PowerSeries.natCast_factorial_mul_inv (R := R)]
  · simp

/-- Multiplication `[g₁, f₁] * [g₂, f₂] = [g₁ · g₂(f₁), f₂(f₁)]`. -/
noncomputable instance instMul : Mul (ExpRiordanArray R) where
  mul D₁ D₂ :=
    { g := D₁.g * D₂.g.subst D₁.f, f := D₂.f.subst D₁.f
      isUnit_constantCoeff_g := by
        rw [map_mul, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' D₁.constantCoeff_f]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact D₁.isUnit_constantCoeff_g.mul D₂.isUnit_constantCoeff_g
      constantCoeff_f :=
        PowerSeries.constantCoeff_subst_eq_zero D₁.constantCoeff_f D₂.f D₂.constantCoeff_f
      isUnit_coeff_one_f := by
        rw [PowerSeries.coeff_one_subst D₁.constantCoeff_f D₂.f, Algebra.algebraMap_self,
          RingHom.id_apply]
        exact D₂.isUnit_coeff_one_f.mul D₁.isUnit_coeff_one_f }

/-- First generating series of an exponential Riordan group product `D₁ * D₂`. -/
@[simp] theorem mul_g (D₁ D₂ : ExpRiordanArray R) :
    (D₁ * D₂).g = D₁.g * D₂.g.subst D₁.f := by rfl

/-- Second generating series of an exponential Riordan group product `D₁ * D₂`. -/
@[simp] theorem mul_f (D₁ D₂ : ExpRiordanArray R) :
    (D₁ * D₂).f = D₂.f.subst D₁.f := by rfl

/-- Exponential Riordan group multiplication corresponds to `Matrix.ltMul`:
`(D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix`. -/
@[simp] theorem toMatrix_mul (D₁ D₂ : ExpRiordanArray R) :
    (D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix := by
  ext n k; rw [Matrix.ltMul_apply]; simp only [toMatrix_apply, entry_eq_expRiordanEntry]
  have hf := PowerSeries.sum_expRiordanEntry_mul_coeff D₁.g D₁.constantCoeff_f (D₂.g * D₂.f ^ k) n
  have hcol : ∀ j : ℕ, PowerSeries.expRiordanEntry D₂.g D₂.f j k = algebraMap ℚ R
      (1 / (k.factorial : ℚ)) * ((j.factorial : R) * PowerSeries.coeff j (D₂.g * D₂.f ^ k)) :=
    fun j ↦ by rw [PowerSeries.expRiordanEntry_def]; ring
  calc
    PowerSeries.expRiordanEntry (D₁ * D₂).g (D₁ * D₂).f n k
      = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          ((n.factorial : R) * PowerSeries.coeff n (D₁.g * (D₂.g * D₂.f ^ k).subst D₁.f)) := by
          rw [PowerSeries.expRiordanEntry_def, PowerSeries.subst_mul D₁.hasSubst_f,
            PowerSeries.subst_pow D₁.hasSubst_f, mul_g, mul_f, mul_assoc D₁.g]; ring
    _ = algebraMap ℚ R (1 / (k.factorial : ℚ)) * ∑ j ∈ Finset.range (n + 1),
          PowerSeries.expRiordanEntry D₁.g D₁.f n j *
            ((j.factorial : R) * PowerSeries.coeff j (D₂.g * D₂.f ^ k)) := by rw [hf]
    _ = ∑ j ∈ Finset.range (n + 1), PowerSeries.expRiordanEntry D₁.g D₁.f n j *
          PowerSeries.expRiordanEntry D₂.g D₂.f j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcol j]; ring

/-- Group inverse `[g, f]⁻¹ = [g(f^{\langle -1 \rangle})⁻¹, f^{\langle -1 \rangle}]`. -/
noncomputable instance instInv : Inv (ExpRiordanArray R) where
  inv D :=
    { g := PowerSeries.invOfUnit (D.g.subst (D.f.substInvOfIsUnit D.isUnit_coeff_one_f))
        D.isUnit_constantCoeff_g_subst_inv.unit
      f := D.f.substInvOfIsUnit D.isUnit_coeff_one_f
      isUnit_constantCoeff_g := by rw [PowerSeries.constantCoeff_invOfUnit]; exact Units.isUnit _
      constantCoeff_f := PowerSeries.constantCoeff_substInvOfIsUnit _ _
      isUnit_coeff_one_f := by rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.isUnit _ }

/-- Second generating series of the exponential Riordan group inverse `D⁻¹`. -/
@[simp] theorem inv_f (D : ExpRiordanArray R) :
    (D⁻¹).f = D.f.substInvOfIsUnit D.isUnit_coeff_one_f := by rfl

/-- First generating series of the exponential Riordan group inverse `D⁻¹`. -/
theorem inv_g (D : ExpRiordanArray R) :
    (D⁻¹).g = PowerSeries.invOfUnit (D.g.subst (D⁻¹).f)
      D.isUnit_constantCoeff_g_subst_inv.unit := by rfl

/-- Inverse identity for the first generating series: `(D⁻¹).g * D.g.subst (D⁻¹).f = 1`. -/
theorem inv_g_mul_subst_inv (D : ExpRiordanArray R) : (D⁻¹).g * D.g.subst (D⁻¹).f = 1 :=
  PowerSeries.invOfUnit_mul _ _ (IsUnit.unit_spec _).symm

/-- The exponential Riordan group structure on proper exponential Riordan arrays over `R`. -/
noncomputable instance instGroup : Group (ExpRiordanArray R) where
  one_mul D := by ext : 1 <;> simp [PowerSeries.X_subst]
  mul_one D := by
    ext : 1
    · rw [mul_g, one_g, ← PowerSeries.coe_substAlgHom D.hasSubst_f, map_one, mul_one]
    · rw [mul_f, one_f, PowerSeries.subst_X D.hasSubst_f]
  mul_assoc D₁ D₂ D₃ := by
    ext : 1
    · simp only [mul_g, mul_f]
      rw [PowerSeries.subst_mul D₁.hasSubst_f,
        PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f D₃.g, mul_assoc]
    · simp only [mul_f]; rw [PowerSeries.subst_comp_subst_apply D₂.hasSubst_f D₁.hasSubst_f D₃.f]
  inv_mul_cancel D := by
    ext : 1
    · rw [mul_g, inv_g_mul_subst_inv, one_g]
    · rw [mul_f, inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
        D.isUnit_coeff_one_f, one_f]

/-- Matrix inverse identity on the right: `D.toMatrix.ltMul (D⁻¹).toMatrix = 1`. -/
theorem toMatrix_mul_inv (D : ExpRiordanArray R) : D.toMatrix.ltMul (D⁻¹).toMatrix = 1 := by
  rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one]

/-- Matrix inverse identity on the left: `(D⁻¹).toMatrix.ltMul D.toMatrix = 1`. -/
theorem toMatrix_inv_mul (D : ExpRiordanArray R) : (D⁻¹).toMatrix.ltMul D.toMatrix = 1 := by
  rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `1 : ExpRiordanArray R` is `1`. -/
@[simp] theorem leadPrincipal_one (n : ℕ) : (1 : ExpRiordanArray R).leadPrincipal n = 1 := by
  rw [leadPrincipal_def, toMatrix_one, Matrix.leadPrincipal_one]

/-- Passing to leading principal submatrices is multiplicative on `ExpRiordanArray R`. -/
@[simp] theorem leadPrincipal_mul (D₁ D₂ : ExpRiordanArray R) (n : ℕ) :
    (D₁ * D₂).leadPrincipal n = D₁.leadPrincipal n * D₂.leadPrincipal n := by
  rw [leadPrincipal_def, toMatrix_mul, D₁.isLowerTriangular_toMatrix.leadPrincipal_ltMul n]; rfl

/-- Every leading principal submatrix of an exponential Riordan array is lower triangular. -/
theorem leadPrincipal_isLowerTriangular (D : ExpRiordanArray R) (n : ℕ) :
    (D.leadPrincipal n).IsLowerTriangular :=
  D.isLowerTriangular_toMatrix.leadPrincipal_isLowerTriangular n

end Group

/-! #### Canonical Exponential Riordan Arrays and Non-Vacuity Witnesses -/

section Examples

/-- Pascal's triangle `[exp R, X]` as a proper exponential Riordan array over `R`. -/
noncomputable def pascal (R : Type*) [CommRing R] [Algebra ℚ R] : ExpRiordanArray R :=
  { g := PowerSeries.exp R, f := PowerSeries.X
    isUnit_constantCoeff_g := by rw [PowerSeries.constantCoeff_exp]; exact isUnit_one
    constantCoeff_f := PowerSeries.constantCoeff_X, isUnit_coeff_one_f := by simp }

/-- First generating series of `Combinatorics.ExpRiordanArray.pascal R`. -/
@[simp] theorem pascal_g (R : Type*) [CommRing R] [Algebra ℚ R] :
    (pascal R).g = PowerSeries.exp R := by rfl

/-- Second generating series of `Combinatorics.ExpRiordanArray.pascal R`. -/
@[simp] theorem pascal_f (R : Type*) [CommRing R] [Algebra ℚ R] :
    (pascal R).f = PowerSeries.X := by rfl

/-- The `(n, k)`-entry of `Combinatorics.ExpRiordanArray.pascal R` equals `(n.choose k : R)`. -/
theorem pascal_entry (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    (pascal R).entry n k = (n.choose k : R) := by
  rw [entry_eq_expRiordanEntry, pascal_g, pascal_f, PowerSeries.expRiordanEntry_exp_X]

/-- The modified Bessel `I₀` exponential Riordan array `[besselI0EvenSeries c, (b : R) • X]`. -/
noncomputable def besselI0 {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    ExpRiordanArray R :=
  { g := PowerSeries.besselI0EvenSeries c, f := (b : R) • PowerSeries.X
    isUnit_constantCoeff_g := PowerSeries.isUnit_constantCoeff_besselI0EvenSeries c
    constantCoeff_f := by simp, isUnit_coeff_one_f := by simp [PowerSeries.coeff_X] }

/-- First generating series of `Combinatorics.ExpRiordanArray.besselI0`. -/
@[simp] theorem besselI0_g {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    (besselI0 c b).g = PowerSeries.besselI0EvenSeries c := by rfl

/-- Second generating series of `Combinatorics.ExpRiordanArray.besselI0`. -/
@[simp] theorem besselI0_f {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    (besselI0 c b).f = (b : R) • PowerSeries.X := by rfl

/-- Closed entry formula for `Combinatorics.ExpRiordanArray.besselI0`. -/
theorem besselI0_entry {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) (n k : ℕ) :
    (besselI0 c b).entry n k = if k ≤ n ∧ (n - k) % 2 = 0 then
      (n.choose k : R) * (((n - k) / 2).centralBinom : R) * c ^ ((n - k) / 2) * (b : R) ^ k
    else 0 := by
  rw [entry_eq_expRiordanEntry, besselI0_g, besselI0_f,
    PowerSeries.expRiordanEntry_besselI0EvenSeries_smul_X]

/-- The modified Bessel `I₁ / x` exponential Riordan array
`[besselI1DivEvenSeries c, (b : R) • X]`. -/
noncomputable def besselI1Div {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    ExpRiordanArray R :=
  { g := PowerSeries.besselI1DivEvenSeries c, f := (b : R) • PowerSeries.X
    isUnit_constantCoeff_g := PowerSeries.isUnit_constantCoeff_besselI1DivEvenSeries c
    constantCoeff_f := by simp, isUnit_coeff_one_f := by simp [PowerSeries.coeff_X] }

/-- First generating series of `Combinatorics.ExpRiordanArray.besselI1Div`. -/
@[simp] theorem besselI1Div_g {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    (besselI1Div c b).g = PowerSeries.besselI1DivEvenSeries c := by rfl

/-- Second generating series of `Combinatorics.ExpRiordanArray.besselI1Div`. -/
@[simp] theorem besselI1Div_f {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) :
    (besselI1Div c b).f = (b : R) • PowerSeries.X := by rfl

/-- Closed entry formula for `Combinatorics.ExpRiordanArray.besselI1Div`. -/
theorem besselI1Div_entry {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (b : Rˣ) (n k : ℕ) :
    (besselI1Div c b).entry n k = if k ≤ n ∧ (n - k) % 2 = 0 then
      (n.choose k : R) * (catalan ((n - k) / 2) : R) * c ^ ((n - k) / 2) * (b : R) ^ k
    else 0 := by
  rw [entry_eq_expRiordanEntry, besselI1Div_g, besselI1Div_f,
    PowerSeries.expRiordanEntry_besselI1DivEvenSeries_smul_X]

/-- Concrete witness: `(besselI1Div (-1 : ℚ) (-1)).entry 4 2 = -6`. -/
theorem besselI1Div_neg_one_neg_one_four_two :
    (besselI1Div (-1 : ℚ) (-1)).entry 4 2 = -6 := by
  rw [besselI1Div_entry]; norm_num [catalan_one, show Nat.choose 4 2 = 6 by decide]

/-- Concrete witness: `(besselI1Div (-1 : ℚ) (-1)).entry 5 1 = -10`. -/
theorem besselI1Div_neg_one_neg_one_five_one :
    (besselI1Div (-1 : ℚ) (-1)).entry 5 1 = -10 := by
  rw [besselI1Div_entry]; norm_num [catalan_two, show Nat.choose 5 1 = 5 by decide]

/-- Non-commutativity witness for the exponential Riordan group over `ℚ`. -/
theorem exists_mul_ne_mul_rat : ∃ D₁ D₂ : ExpRiordanArray ℚ, D₁ * D₂ ≠ D₂ * D₁ := by
  let D₁ : ExpRiordanArray ℚ := ⟨1 + PowerSeries.X, PowerSeries.X, by simp, by simp, by simp⟩
  let D₂ : ExpRiordanArray ℚ :=
    ⟨1, PowerSeries.X + PowerSeries.X ^ 2, by simp, by simp, by simp [PowerSeries.coeff_X_pow]⟩
  refine ⟨D₁, D₂, fun h ↦ ?_⟩
  have hg := congrArg (fun D : ExpRiordanArray ℚ ↦ PowerSeries.coeff 2 D.g) h
  have h1 : (1 + PowerSeries.X : ℚ⟦X⟧).subst (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    have hs : PowerSeries.HasSubst (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
      .of_constantCoeff_zero' (by simp)
    rw [PowerSeries.subst_add hs, PowerSeries.subst_one, PowerSeries.subst_X hs, add_assoc]
  simp only [D₁, D₂, mul_g, PowerSeries.subst_one, mul_one, one_mul, h1, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hg
  norm_num at hg

end Examples

end ExpRiordanArray

end Combinatorics

/-! ### 3. Analytic Convergence to `Complex.besselI` -/

namespace Complex

private lemma hasSum_of_two_mul {f : ℕ → ℂ} {L : ℂ}
    (h0 : HasSum (fun j : ℕ ↦ f (2 * j)) L) (hodd : ∀ n : ℕ, ¬ Even n → f n = 0) :
    HasSum f L := by
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h
  refine (hinj.hasSum_iff ?_).mp h0
  intro n hn
  exact hodd n fun ⟨j, hj⟩ ↦ hn ⟨j, by dsimp; omega⟩

/-- Analytic series representation of `Complex.besselI 0 (2 * w)` via `besselI0EvenSeries c`. -/
theorem hasSum_besselI0EvenSeries (c z w : ℂ) (hw : w ^ 2 = c * z ^ 2) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.besselI0EvenSeries c) * z ^ n)
      (besselI 0 (2 * w)) := by
  refine hasSum_of_two_mul ?_ fun n hn ↦ by simp [PowerSeries.coeff_besselI0EvenSeries, hn]
  have h0 := hasSum_besselI_natCast 0 (2 * w); rw [Nat.cast_zero] at h0
  refine h0.congr_fun fun j ↦ ?_
  rw [PowerSeries.coeff_besselI0EvenSeries_two_mul]; simp only [map_div₀, map_one, map_pow,
    map_natCast]
  have hw2 : ((2 * w) / 2) ^ (2 * j + 0) = c ^ j * z ^ (2 * j) := by
    rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero, pow_mul, hw, mul_pow, ← pow_mul]
  rw [hw2, add_zero, ← sq]; ring

/-- Analytic series representation of `Complex.besselI 1 (2 * w) / w` via
`besselI1DivEvenSeries c` when `w ≠ 0`. -/
theorem hasSum_besselI1DivEvenSeries (c z w : ℂ) (hw : w ^ 2 = c * z ^ 2) (hw0 : w ≠ 0) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.besselI1DivEvenSeries c) * z ^ n)
      (besselI 1 (2 * w) / w) := by
  refine hasSum_of_two_mul ?_ fun n hn ↦ by simp [PowerSeries.coeff_besselI1DivEvenSeries, hn]
  have h1 := (hasSum_besselI_natCast 1 (2 * w)).div_const w; rw [Nat.cast_one] at h1
  refine h1.congr_fun fun j ↦ ?_
  rw [PowerSeries.coeff_besselI1DivEvenSeries_two_mul]; simp only [map_div₀, map_one, map_mul,
    map_natCast]
  have hw2 : ((2 * w) / 2) ^ (2 * j + 1) / w = c ^ j * z ^ (2 * j) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, pow_succ, mul_div_cancel_right₀ _ hw0, pow_mul, hw,
      mul_pow, ← pow_mul]
  rw [div_right_comm, hw2]; ring

end Complex

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.RingTheory.Binomial

/-!
# Generalized Binomial Series, Mixed Partial Derivatives, and Double-Binomial Sums

This module develops generalized binomial coefficient identities for `Ring.choose`,
negative-binomial complex power series on the open unit disk, iterated derivatives of integer
powers and rational Cauchy kernels `(1 - u * v)⁻¹`, mixed partial derivative expansions of
`u ^ m * v ^ n / (1 - u * v)`, and double-binomial geometric series identities.

For integers `m, n : ℤ`, nonnegative integers `i, j : ℕ`, and complex points `x, y : ℂ` with
`x ≠ 0`, `y ≠ 0`, and `x * y ≠ 1`, iterated Leibniz differentiation yields the mixed partial
derivative identity
`(i ! * j ! : ℂ)⁻¹ * ∂_x^i ∂_y^j (x ^ m * y ^ n / (1 - x * y))`
`= ∑ q ≤ i, ∑ r ≤ j, C(n, j - r) * C(q + r, q) * C(m + r, i - q) * x ^ (m + q + r - i)`
`  * y ^ (n + q + r - j) / (1 - x * y) ^ (q + r + 1)`.
When `m, n : ℕ`, the polynomial version holds for all `x, y : ℂ` with `x * y ≠ 1`, including
`x = 0` and `y = 0`. Combining a double Chu--Vandermonde identity in `ℤ` with negative-binomial
geometric power series establishes the companion double-binomial series identity for all
`‖x * y‖ < 1` whenever `x ≠ 0` or `(i : ℤ) ≤ n`, together with sharpness counterexamples showing
that `x ≠ 0` cannot be omitted when `n < i` (or `m < 0` in the mixed partial derivative identity).

## Main declarations

* `Ring.prod_range_sub_eq_factorial_mul_choose`: falling-product formula
  `∏ t ∈ Finset.range k, (r - (t : R)) = (k ! : R) * Ring.choose r k` in any commutative binomial
  ring.
* `Ring.choose_int_add_one`, `Ring.choose_int_cast_complex`: Pascal's identity on `ℤ` and
  compatibility of `Ring.choose` with the coercion `ℤ → ℂ`.
* `Ring.natChoose_mul_intChoose_eq_double_sum`: double Chu--Vandermonde identity expressing
  `(Nat.choose (j + ℓ) j : ℤ) * Ring.choose (n + ℓ : ℤ) i` as a finite double sum weighted by
  `Nat.choose ℓ (r + q)`.
* `Complex.hasSum_intChoose_add_mul_pow_inv`, `Complex.hasSum_intChoose_add_mul_pow_div`,
  `Complex.hasSum_intChoose_add_sub_one_mul_pow`, `Complex.hasSum_natChoose_mul_pow`:
  negative-binomial geometric power series on the open unit disk `‖w‖ < 1`.
* `Complex.inv_factorial_mul_iteratedDeriv_zpow`,
  `Complex.inv_factorial_mul_iteratedDeriv_inv_one_sub_mul_pow`: normalized iterated derivatives of
  `z ↦ z ^ m` at `x ≠ 0` and `u ↦ (1 - u * y)⁻¹ ^ (r + 1)` at `x * y ≠ 1`.
* `Complex.inv_factorial_mul_iteratedDeriv_zpow_div_one_sub_mul`,
  `Complex.inv_factorial_mul_iteratedDeriv_pow_div_one_sub_mul`: mixed partial derivative formulas
  for `u ^ m * v ^ n / (1 - u * v)` for integer exponents (`x ≠ 0`, `y ≠ 0`, `x * y ≠ 1`) and
  natural-number exponents (`x * y ≠ 1`, including `x = 0` and `y = 0`).
* `Complex.hasSum_intChoose_mul_natChoose_mul_pow`,
  `Complex.hasSum_intChoose_mul_natChoose_zpow_of_norm_mul_lt_one`,
  `Complex.hasSum_intChoose_mul_natChoose_zpow`, `Complex.tsum_intChoose_mul_natChoose_zpow`,
  `Complex.hasSum_intChoose_mul_natChoose_zpow_of_le`,
  `Complex.tsum_intChoose_mul_natChoose_zpow_of_le`: double-binomial geometric series identities on
  the open unit disk (both for `x ≠ 0` with arbitrary `n : ℤ` and for `(i : ℤ) ≤ n` including
  `x = 0`).
* `Complex.doubleBinomial_series_sharpness_at_zero`,
  `Complex.mixedPartial_zpow_sharpness_at_zero`,
  `Complex.doubleBinomial_series_witness_neg_one`: sharpness counterexamples at `x = 0` and a
  nontrivial numerical witness at `n = -1, i = 1, j = 1, x = 1 / 2, y = 1 / 3`.

## References

* Akihiko Inoue, *Explicit formulas for the inverses of Toeplitz matrices, with applications*,
  arXiv:2105.01165 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat Topology

namespace Ring

/-! ### Generalized binomial coefficient identities -/

/-- In any commutative binomial ring, the falling product `∏ t ∈ range k, (r - t)` equals
`k! * Ring.choose r k`. -/
theorem prod_range_sub_eq_factorial_mul_choose {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (k : ℕ) :
    ∏ t ∈ Finset.range k, (r - (t : R)) = (k ! : R) * Ring.choose r k := by
  have hpoch : ∏ t ∈ Finset.range k, (r - (t : R)) = (descPochhammer ℤ k).smeval r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
  rw [hpoch, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- Pascal's recurrence for integer generalized binomial coefficients:
`Ring.choose (n + 1 : ℤ) (k + 1) = Ring.choose n (k + 1) + Ring.choose n k`. -/
theorem choose_int_add_one (n : ℤ) (k : ℕ) :
    Ring.choose (n + 1 : ℤ) (k + 1) = Ring.choose n (k + 1) + Ring.choose n k := by
  rw [Ring.choose_succ_succ, add_comm]

/-- Coercion compatibility of `Ring.choose` from `ℤ` to `ℂ`. -/
theorem choose_int_cast_complex (n : ℤ) (k : ℕ) :
    ((Ring.choose n k : ℤ) : ℂ) = Ring.choose (n : ℂ) k :=
  (TauCeti.Ring.choose_intCast (R := ℂ) n k).symm

private lemma natChoose_mul_natChoose_add_eq (ℓ r q : ℕ) :
    Nat.choose ℓ (r + q) * Nat.choose (r + q) q = Nat.choose ℓ r * Nat.choose (ℓ - r) q := by
  by_cases h : r + q ≤ ℓ
  · have hsymm : Nat.choose (r + q) q = Nat.choose (r + q) r := by
      rw [add_comm r q, Nat.choose_symm_add]
    rw [hsymm, Nat.choose_mul (Nat.le_add_right r q), Nat.add_sub_cancel_left]
  · have h1 : ℓ < r + q := Nat.lt_of_not_ge h
    rw [Nat.choose_eq_zero_of_lt h1, zero_mul]
    by_cases hr : r ≤ ℓ
    · have h2 : ℓ - r < q := by omega
      rw [Nat.choose_eq_zero_of_lt h2, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr), zero_mul]

private lemma sum_range_intChoose_mul_natChoose (a : ℤ) (b i : ℕ) :
    ∑ q ∈ Finset.range (i + 1), Ring.choose a (i - q) * (Nat.choose b q : ℤ) =
      Ring.choose (a + (b : ℤ)) i := by
  have hcv := Ring.add_choose_eq (R := ℤ) i (Commute.all a (b : ℤ))
  rw [hcv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ Ring.choose a x *
    Ring.choose (b : ℤ) y)]
  rw [← Finset.sum_range_reflect (fun q ↦ Ring.choose a q * Ring.choose (b : ℤ) (i - q)) (i + 1)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hqi, Ring.choose_natCast]

/-- Double Chu--Vandermonde identity on `ℤ`: for all `n : ℤ` and `i, j, ℓ : ℕ`,
`(Nat.choose (j + ℓ) j : ℤ) * Ring.choose (n + ℓ : ℤ) i` expands as a finite double sum
weighted by `Nat.choose ℓ (r + q)`. -/
theorem natChoose_mul_intChoose_eq_double_sum (n : ℤ) (i j ℓ : ℕ) :
    (Nat.choose (j + ℓ) j : ℤ) * Ring.choose (n + ℓ : ℤ) i =
      ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℤ) * (Nat.choose (r + q) q : ℤ) *
          Ring.choose (n + r : ℤ) (i - q) * (Nat.choose ℓ (r + q) : ℤ) := by
  symm
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (j + 1),
      ∑ q ∈ Finset.range (i + 1),
        (Nat.choose j r : ℤ) * (Nat.choose (r + q) q : ℤ) *
          Ring.choose (n + r : ℤ) (i - q) * (Nat.choose ℓ (r + q) : ℤ) =
      (Nat.choose j r : ℤ) * (Nat.choose ℓ r : ℤ) * Ring.choose (n + ℓ : ℤ) i := by
    intro r _
    have hterm : ∀ q ∈ Finset.range (i + 1),
        (Nat.choose j r : ℤ) * (Nat.choose (r + q) q : ℤ) *
          Ring.choose (n + r : ℤ) (i - q) * (Nat.choose ℓ (r + q) : ℤ) =
        ((Nat.choose j r : ℤ) * (Nat.choose ℓ r : ℤ)) *
          (Ring.choose (n + r : ℤ) (i - q) * (Nat.choose (ℓ - r) q : ℤ)) := by
      intro q _
      have hmul : (Nat.choose ℓ (r + q) : ℤ) * (Nat.choose (r + q) q : ℤ) =
          (Nat.choose ℓ r : ℤ) * (Nat.choose (ℓ - r) q : ℤ) := by
        exact_mod_cast natChoose_mul_natChoose_add_eq ℓ r q
      calc
        (Nat.choose j r : ℤ) * (Nat.choose (r + q) q : ℤ) *
            Ring.choose (n + r : ℤ) (i - q) * (Nat.choose ℓ (r + q) : ℤ)
          = (Nat.choose j r : ℤ) *
              ((Nat.choose ℓ (r + q) : ℤ) * (Nat.choose (r + q) q : ℤ)) *
              Ring.choose (n + r : ℤ) (i - q) := by ring
        _ = (Nat.choose j r : ℤ) *
              ((Nat.choose ℓ r : ℤ) * (Nat.choose (ℓ - r) q : ℤ)) *
              Ring.choose (n + r : ℤ) (i - q) := by rw [hmul]
        _ = ((Nat.choose j r : ℤ) * (Nat.choose ℓ r : ℤ)) *
              (Ring.choose (n + r : ℤ) (i - q) * (Nat.choose (ℓ - r) q : ℤ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_intChoose_mul_natChoose]
    by_cases hr : r ≤ ℓ
    · have hadd : (n + (r : ℤ)) + ((ℓ - r : ℕ) : ℤ) = n + (ℓ : ℤ) := by omega
      rw [hadd]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hr)]
      simp
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  congr 1
  have houter : ∑ r ∈ Finset.range (j + 1), Nat.choose j r * Nat.choose ℓ r =
      Nat.choose (j + ℓ) j := by
    rw [Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ Nat.choose j x * Nat.choose ℓ y)]
    rw [← Finset.sum_range_reflect (fun r ↦ Nat.choose j r * Nat.choose ℓ (j - r)) (j + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hrj, Nat.choose_symm hrj]
  exact_mod_cast houter

end Ring

namespace Complex

/-! ### Negative-binomial geometric power series -/

/-- Negative-binomial power series on the open unit disk `‖w‖ < 1`, written with integer
generalized binomial coefficients and `(1 - w)⁻¹ ^ (j + 1)`. -/
theorem hasSum_intChoose_add_mul_pow_inv (j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Ring.choose ((n + j : ℕ) : ℤ) j : ℤ) : ℂ) * w ^ n)
      ((1 - w)⁻¹ ^ (j + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) j hw
  convert h using 1
  · ext n
    rw [Ring.choose_natCast]
    norm_cast
  · rw [one_div, inv_pow]

/-- Negative-binomial power series on the open unit disk `‖w‖ < 1`, written with
`1 / (1 - w) ^ (j + 1)`. -/
theorem hasSum_intChoose_add_mul_pow_div (j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Ring.choose ((n + j : ℕ) : ℤ) j : ℤ) : ℂ) * w ^ n)
      (1 / (1 - w) ^ (j + 1)) := by
  simpa [one_div, inv_pow] using hasSum_intChoose_add_mul_pow_inv j hw

/-- Shifted negative-binomial power series for `j ≥ 1`:
`∑ n, C(n + j - 1, j - 1) * w ^ n = 1 / (1 - w) ^ j` on `‖w‖ < 1`. -/
theorem hasSum_intChoose_add_sub_one_mul_pow {j : ℕ} (hj : 1 ≤ j) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Ring.choose ((n + j - 1 : ℕ) : ℤ) (j - 1) : ℤ) : ℂ) * w ^ n)
      (1 / (1 - w) ^ j) := by
  have h := hasSum_intChoose_add_mul_pow_div (j - 1) hw
  have hpow : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [hpow] at h
  refine h.congr_fun fun n ↦ ?_
  have hidx : n + (j - 1) = n + j - 1 := by omega
  rw [hidx]

/-- Unshifted binomial geometric power series on `‖w‖ < 1`:
`∑ ℓ, C(ℓ, k) * w ^ ℓ = w ^ k / (1 - w) ^ (k + 1)`. -/
theorem hasSum_natChoose_mul_pow (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ (Nat.choose ℓ k : ℂ) * w ^ ℓ) (w ^ k / (1 - w) ^ (k + 1)) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ ℓ ∈ Finset.range k, (Nat.choose ℓ k : ℂ) * w ^ ℓ = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hℓ), Nat.cast_zero, zero_mul]
  rw [h0, sub_zero]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) k hw).mul_left (w ^ k)
  convert h using 1
  · ext n
    rw [pow_add]
    ring
  · ring

/-! ### Iterated derivatives of integer powers and Cauchy kernels -/

private lemma contDiffAt_zpow_of_ne_zero (m : ℤ) (k : ℕ) {x : ℂ} (hx : x ≠ 0) :
    ContDiffAt ℂ k (fun z : ℂ ↦ z ^ m) x := by
  cases m with
  | ofNat a =>
    simpa [zpow_natCast] using (contDiffAt_id.pow a : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ a) x)
  | negSucc a =>
    have hpow : (fun z : ℂ ↦ z ^ Int.negSucc a) = fun z : ℂ ↦ (z ^ (a + 1))⁻¹ := by
      ext z
      rw [zpow_negSucc]
    rw [hpow]
    exact (contDiffAt_id.pow (a + 1)).inv (pow_ne_zero (a + 1) hx)

private lemma iteratedDeriv_zpow_of_ne_zero (m : ℤ) (i : ℕ) {x : ℂ} (hx : x ≠ 0) :
    iteratedDeriv i (fun z : ℂ ↦ z ^ m) x =
      (∏ t ∈ Finset.range i, ((m : ℂ) - t)) * x ^ (m - i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv i (fun z : ℂ ↦ z ^ m) =ᶠ[𝓝 x]
        fun z : ℂ ↦ (∏ t ∈ Finset.range i, ((m : ℂ) - t)) * z ^ (m - i) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    have hd : HasDerivAt
        (fun z : ℂ ↦ (∏ t ∈ Finset.range i, ((m : ℂ) - t)) * z ^ (m - i))
        ((∏ t ∈ Finset.range i, ((m : ℂ) - t)) * (((m - i : ℤ) : ℂ) * x ^ (m - i - 1))) x :=
      (hasDerivAt_zpow (m - i) x (.inl hx)).const_mul _
    rw [hd.deriv, Finset.prod_range_succ]
    push_cast
    rw [sub_sub]
    ring

/-- Normalized `i`-th iterated derivative of `z ↦ z ^ m` (`m : ℤ`) at any nonzero complex point:
`(i ! : ℂ)⁻¹ * iteratedDeriv i (fun z : ℂ ↦ z ^ m) x =`
`((Ring.choose m i : ℤ) : ℂ) * x ^ (m - i)`. -/
theorem inv_factorial_mul_iteratedDeriv_zpow (m : ℤ) (i : ℕ) {x : ℂ} (hx : x ≠ 0) :
    (i ! : ℂ)⁻¹ * iteratedDeriv i (fun z : ℂ ↦ z ^ m) x =
      ((Ring.choose m i : ℤ) : ℂ) * x ^ (m - i) := by
  rw [iteratedDeriv_zpow_of_ne_zero m i hx]
  have hprod : ∏ t ∈ Finset.range i, ((m : ℂ) - (t : ℂ)) =
      (i ! : ℂ) * ((Ring.choose m i : ℤ) : ℂ) := by
    rw [Ring.choose_int_cast_complex]
    exact Ring.prod_range_sub_eq_factorial_mul_choose (m : ℂ) i
  have hfact : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [hprod, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hfact, one_mul]

private lemma contDiffAt_inv_one_sub_mul_pow (r k : ℕ) {x y : ℂ} (hxy : x * y ≠ 1) :
    ContDiffAt ℂ k (fun u : ℂ ↦ (1 - u * y)⁻¹ ^ (r + 1)) x := by
  have hsub : ContDiffAt ℂ k (fun u : ℂ ↦ 1 - u * y) x :=
    contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
  have hne : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.symm
  exact (hsub.inv hne).pow (r + 1)

private lemma hasDerivAt_inv_one_sub_mul_pow (k : ℕ) {x y : ℂ} (hxy : x * y ≠ 1) :
    HasDerivAt (fun u : ℂ ↦ (1 - u * y)⁻¹ ^ k)
      ((k : ℂ) * y * (1 - x * y)⁻¹ ^ (k + 1)) x := by
  have hne : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * y) (-y) x := by
    simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_id x).mul_const y)
  have hinv : HasDerivAt (fun u : ℂ ↦ (1 - u * y)⁻¹) (y * (1 - x * y)⁻¹ ^ 2) x := by
    convert hlin.inv hne using 1
    field_simp [hne]
  convert hinv.fun_pow k using 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [show k + 1 + 1 = k + 2 by omega, pow_add]
    ring

private lemma iteratedDeriv_inv_one_sub_mul_pow (q r : ℕ) {x y : ℂ} (hxy : x * y ≠ 1) :
    iteratedDeriv q (fun u : ℂ ↦ (1 - u * y)⁻¹ ^ (r + 1)) x =
      (q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q * (1 - x * y)⁻¹ ^ (q + r + 1) := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {u : ℂ | u * y ≠ 1} :=
      isOpen_ne.preimage (continuous_id.mul continuous_const)
    have hev : iteratedDeriv q (fun u : ℂ ↦ (1 - u * y)⁻¹ ^ (r + 1)) =ᶠ[𝓝 x]
        fun u : ℂ ↦ (q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q *
          (1 - u * y)⁻¹ ^ (q + r + 1) := by
      filter_upwards [hopen.mem_nhds hxy] with u hu
      exact ih hu
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_inv_one_sub_mul_pow (q + r + 1) hxy).const_mul
      ((q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q)
    rw [hd.deriv]
    have hcomb : (q ! : ℕ) * ((q + r + 1) * Nat.choose (q + r) q) =
        (q + 1)! * Nat.choose (q + 1 + r) (q + 1) := by
      have h1 : (q + r + 1) * Nat.choose (q + r) q =
          Nat.choose (q + r + 1) (q + 1) * (q + 1) := Nat.add_one_mul_choose_eq (q + r) q
      rw [h1, Nat.factorial_succ, show q + r + 1 = q + 1 + r by omega]
      ring
    have hcombC : (q ! : ℂ) * (((q + r + 1 : ℕ) : ℂ) * (Nat.choose (q + r) q : ℂ)) =
        ((q + 1)! : ℂ) * (Nat.choose (q + 1 + r) (q + 1) : ℂ) := by
      exact_mod_cast hcomb
    calc
      (q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q *
          (((q + r + 1 : ℕ) : ℂ) * y * (1 - x * y)⁻¹ ^ (q + r + 1 + 1))
        = ((q ! : ℂ) * (((q + r + 1 : ℕ) : ℂ) * (Nat.choose (q + r) q : ℂ))) *
            (y ^ q * y) * (1 - x * y)⁻¹ ^ (q + 1 + r + 1) := by
          rw [show q + r + 1 + 1 = q + 1 + r + 1 by omega]
          ring
      _ = ((q + 1)! : ℂ) * (Nat.choose (q + 1 + r) (q + 1) : ℂ) *
            y ^ (q + 1) * (1 - x * y)⁻¹ ^ (q + 1 + r + 1) := by
          rw [hcombC, ← pow_succ y q]

/-- Normalized `q`-th iterated derivative of `u ↦ (1 - u * y)⁻¹ ^ (r + 1)` at `x * y ≠ 1`:
`(q ! : ℂ)⁻¹ * iteratedDeriv q (fun u ↦ (1 - u * y)⁻¹ ^ (r + 1)) x`
`= (Nat.choose (q + r) q : ℂ) * y ^ q * (1 - x * y)⁻¹ ^ (q + r + 1)`. -/
theorem inv_factorial_mul_iteratedDeriv_inv_one_sub_mul_pow
    (q r : ℕ) {x y : ℂ} (hxy : x * y ≠ 1) :
    (q ! : ℂ)⁻¹ * iteratedDeriv q (fun u : ℂ ↦ (1 - u * y)⁻¹ ^ (r + 1)) x =
      (Nat.choose (q + r) q : ℂ) * y ^ q * (1 - x * y)⁻¹ ^ (q + r + 1) := by
  have hfact : (q ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [iteratedDeriv_inv_one_sub_mul_pow q r hxy]
  field_simp [hfact]

/-! ### Mixed partial derivative identities -/

private lemma iteratedDeriv_finset_sum_at {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℂ → ℂ) {x : ℂ} (hf : ∀ a ∈ s, ContDiffAt ℂ k (f a) x) :
    iteratedDeriv k (fun u ↦ ∑ a ∈ s, f a u) x = ∑ a ∈ s, iteratedDeriv k (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiffAt ℂ k (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℂ k (fun u ↦ ∑ b ∈ s, f b u) x :=
      ContDiffAt.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun u ↦ ∑ b ∈ insert a s, f b u) = fun u ↦ f a u + ∑ b ∈ s, f b u := by
      ext u
      exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add hfa hfs, Finset.sum_insert ha,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma inv_factorial_mul_iteratedDeriv_inner_zpow
    (m n : ℤ) (j : ℕ) {u y : ℂ} (hu : u ≠ 0) (hy : y ≠ 0) (huy : u * y ≠ 1) :
    (j ! : ℂ)⁻¹ * iteratedDeriv j (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) y =
      ∑ r ∈ Finset.range (j + 1),
        ((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + (r : ℤ))) := by
  have hfun : (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) =
      fun v : ℂ ↦ u ^ m * ((1 - v * u)⁻¹ ^ (0 + 1) * v ^ n) := by
    ext v
    rw [zero_add, pow_one, mul_comm v u, div_eq_mul_inv]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcd1 : ContDiffAt ℂ j (fun v : ℂ ↦ (1 - v * u)⁻¹ ^ (0 + 1)) y :=
    contDiffAt_inv_one_sub_mul_pow 0 j (by rwa [mul_comm])
  have hcd2 : ContDiffAt ℂ j (fun v : ℂ ↦ v ^ n) y :=
    contDiffAt_zpow_of_ne_zero n j hy
  rw [iteratedDeriv_fun_mul hcd1 hcd2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [iteratedDeriv_inv_one_sub_mul_pow r 0 (by rwa [mul_comm])]
  have hchoose_mul : ((Nat.choose j r : ℂ) * (r ! : ℂ) * ((j - r)! : ℂ)) = (j ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
  have hderiv_v : iteratedDeriv (j - r) (fun v : ℂ ↦ v ^ n) y =
      ((j - r)! : ℂ) * ((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n - ((j - r : ℕ) : ℤ)) := by
    have h := inv_factorial_mul_iteratedDeriv_zpow n (j - r) hy
    have hfact : ((j - r)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - r))
    calc
      iteratedDeriv (j - r) (fun v : ℂ ↦ v ^ n) y
        = ((j - r)! : ℂ) *
            (((j - r)! : ℂ)⁻¹ * iteratedDeriv (j - r) (fun v : ℂ ↦ v ^ n) y) := by
          rw [← mul_assoc, mul_inv_cancel₀ hfact, one_mul]
      _ = ((j - r)! : ℂ) *
            (((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n - ((j - r : ℕ) : ℤ))) := by
          rw [h]
      _ = ((j - r)! : ℂ) * ((Ring.choose n (j - r) : ℤ) : ℂ) *
            y ^ (n - ((j - r : ℕ) : ℤ)) := by ring
  rw [hderiv_v]
  have hyexp : n - ((j - r : ℕ) : ℤ) = n + (r : ℤ) - (j : ℤ) := by omega
  have huexp : u ^ m * u ^ r = u ^ (m + (r : ℤ)) := by
    rw [← zpow_natCast u r, ← zpow_add₀ hu]
  have hjne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hyexp, Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_comm y u]
  calc
    (j ! : ℂ)⁻¹ *
        (u ^ m *
          ((Nat.choose j r : ℂ) * ((r ! : ℂ) * u ^ r * (1 - u * y)⁻¹ ^ (r + 1)) *
            (((j - r)! : ℂ) * ((Ring.choose n (j - r) : ℤ) : ℂ) *
              y ^ (n + (r : ℤ) - (j : ℤ)))))
      = ((j ! : ℂ)⁻¹ * ((Nat.choose j r : ℂ) * (r ! : ℂ) * ((j - r)! : ℂ))) *
          (((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
            ((1 - u * y)⁻¹ ^ (r + 1) * (u ^ m * u ^ r))) := by ring
    _ = ((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + (r : ℤ))) := by
        rw [hchoose_mul, inv_mul_cancel₀ hjne, one_mul, huexp]

/-- Mixed partial derivative identity for integer exponents (`m, n : ℤ`): for `x ≠ 0`, `y ≠ 0`,
and `x * y ≠ 1`,
`(i ! * j ! : ℂ)⁻¹ * ∂_x^i ∂_y^j (x ^ m * y ^ n / (1 - x * y))` equals the finite double
binomial rational expansion in `x`, `y`, and `(1 - x * y)⁻¹`. -/
theorem inv_factorial_mul_iteratedDeriv_zpow_div_one_sub_mul
    (m n : ℤ) (i j : ℕ) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x * y ≠ 1) :
    (i ! * j ! : ℂ)⁻¹ *
        iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x =
      ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        ((Ring.choose n (j - r) : ℤ) : ℂ) * (Nat.choose (q + r) q : ℂ) *
          ((Ring.choose (m + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (m + q + r - i) * y ^ (n + q + r - j) / (1 - x * y) ^ (q + r + 1) := by
  have hopen : IsOpen {u : ℂ | u ≠ 0 ∧ u * y ≠ 1} :=
    isOpen_ne.inter (isOpen_ne.preimage (continuous_id.mul continuous_const))
  have hine : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hev : (fun u : ℂ ↦ (j ! : ℂ)⁻¹ * iteratedDeriv j
      (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) y) =ᶠ[𝓝 x]
      fun u : ℂ ↦ ∑ r ∈ Finset.range (j + 1),
        ((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + (r : ℤ))) := by
    filter_upwards [hopen.mem_nhds ⟨hx, hxy⟩] with u hu
    exact inv_factorial_mul_iteratedDeriv_inner_zpow m n j hu.1 hy hu.2
  have hstep1 : (i ! * j ! : ℂ)⁻¹ *
      iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x =
      (i ! : ℂ)⁻¹ * iteratedDeriv i
        (fun u ↦ (j ! : ℂ)⁻¹ * iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x := by
    rw [iteratedDeriv_const_mul_field, mul_inv]
    ring
  rw [hstep1, hev.iteratedDeriv_eq]
  have hcd_sum : ∀ r ∈ Finset.range (j + 1), ContDiffAt ℂ i
      (fun u : ℂ ↦ ((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
        ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + (r : ℤ)))) x := by
    intro r _
    exact contDiffAt_const.mul
      ((contDiffAt_inv_one_sub_mul_pow r i hxy).mul (contDiffAt_zpow_of_ne_zero (m + r) i hx))
  rw [iteratedDeriv_finset_sum_at _ i _ hcd_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (contDiffAt_inv_one_sub_mul_pow r i hxy)
      (contDiffAt_zpow_of_ne_zero (m + r) i hx),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hchoose_mul : ((Nat.choose i q : ℂ) * (q ! : ℂ) * ((i - q)! : ℂ)) = (i ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqi
  have hderiv_u : iteratedDeriv (i - q) (fun u : ℂ ↦ u ^ (m + (r : ℤ))) x =
      ((i - q)! : ℂ) * ((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
        x ^ (m + (r : ℤ) - ((i - q : ℕ) : ℤ)) := by
    have h := inv_factorial_mul_iteratedDeriv_zpow (m + r) (i - q) hx
    have hfact : ((i - q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - q))
    calc
      iteratedDeriv (i - q) (fun u : ℂ ↦ u ^ (m + (r : ℤ))) x
        = ((i - q)! : ℂ) *
            (((i - q)! : ℂ)⁻¹ * iteratedDeriv (i - q) (fun u : ℂ ↦ u ^ (m + (r : ℤ))) x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hfact, one_mul]
      _ = ((i - q)! : ℂ) *
            (((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
              x ^ (m + (r : ℤ) - ((i - q : ℕ) : ℤ))) := by
          rw [h]
      _ = ((i - q)! : ℂ) * ((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
            x ^ (m + (r : ℤ) - ((i - q : ℕ) : ℤ)) := by ring
  rw [iteratedDeriv_inv_one_sub_mul_pow q r hxy, hderiv_u]
  have hxexp : m + (r : ℤ) - ((i - q : ℕ) : ℤ) = m + (q : ℤ) + (r : ℤ) - (i : ℤ) := by omega
  have hyexp : y ^ (n + (r : ℤ) - (j : ℤ)) * y ^ q = y ^ (n + (q : ℤ) + (r : ℤ) - (j : ℤ)) := by
    rw [← zpow_natCast y q, ← zpow_add₀ hy]
    congr 1
    omega
  rw [hxexp, div_eq_mul_inv, ← inv_pow]
  calc
    (i ! : ℂ)⁻¹ *
        (((Ring.choose n (j - r) : ℤ) : ℂ) * y ^ (n + (r : ℤ) - (j : ℤ)) *
          ((Nat.choose i q : ℂ) *
              ((q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q * (1 - x * y)⁻¹ ^ (q + r + 1)) *
            (((i - q)! : ℂ) * ((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
              x ^ (m + (q : ℤ) + (r : ℤ) - (i : ℤ)))))
      = ((i ! : ℂ)⁻¹ * ((Nat.choose i q : ℂ) * (q ! : ℂ) * ((i - q)! : ℂ))) *
          (((Ring.choose n (j - r) : ℤ) : ℂ) * (Nat.choose (q + r) q : ℂ) *
            ((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
            x ^ (m + (q : ℤ) + (r : ℤ) - (i : ℤ)) *
            (y ^ (n + (r : ℤ) - (j : ℤ)) * y ^ q) * (1 - x * y)⁻¹ ^ (q + r + 1)) := by ring
    _ = ((Ring.choose n (j - r) : ℤ) : ℂ) * (Nat.choose (q + r) q : ℂ) *
          ((Ring.choose (m + (r : ℤ)) (i - q) : ℤ) : ℂ) *
          x ^ (m + (q : ℤ) + (r : ℤ) - (i : ℤ)) *
          y ^ (n + (q : ℤ) + (r : ℤ) - (j : ℤ)) * (1 - x * y)⁻¹ ^ (q + r + 1) := by
        rw [hchoose_mul, inv_mul_cancel₀ hine, one_mul, hyexp]

private lemma inv_factorial_mul_iteratedDeriv_inner_pow
    (m n j : ℕ) {u y : ℂ} (huy : u * y ≠ 1) :
    (j ! : ℂ)⁻¹ * iteratedDeriv j (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) y =
      ∑ r ∈ Finset.range (j + 1),
        (Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + r)) := by
  have hfun : (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) =
      fun v : ℂ ↦ u ^ m * ((1 - v * u)⁻¹ ^ (0 + 1) * v ^ n) := by
    ext v
    rw [zero_add, pow_one, mul_comm v u, div_eq_mul_inv]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcd1 : ContDiffAt ℂ j (fun v : ℂ ↦ (1 - v * u)⁻¹ ^ (0 + 1)) y :=
    contDiffAt_inv_one_sub_mul_pow 0 j (by rwa [mul_comm])
  have hcd2 : ContDiffAt ℂ j (fun v : ℂ ↦ v ^ n) y := contDiffAt_id.pow n
  rw [iteratedDeriv_fun_mul hcd1 hcd2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [iteratedDeriv_inv_one_sub_mul_pow r 0 (by rwa [mul_comm]), iteratedDeriv_pow]
  have hdesc : (n.descFactorial (j - r) : ℂ) = ((j - r)! : ℂ) * (Nat.choose n (j - r) : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n (j - r)
  have hchoose_mul : ((Nat.choose j r : ℂ) * (r ! : ℂ) * ((j - r)! : ℂ)) = (j ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
  have hjne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hdesc, Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_comm y u, pow_add u m r]
  calc
    (j ! : ℂ)⁻¹ *
        (u ^ m *
          ((Nat.choose j r : ℂ) * ((r ! : ℂ) * u ^ r * (1 - u * y)⁻¹ ^ (r + 1)) *
            (((j - r)! : ℂ) * (Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)))))
      = ((j ! : ℂ)⁻¹ * ((Nat.choose j r : ℂ) * (r ! : ℂ) * ((j - r)! : ℂ))) *
          ((Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
            ((1 - u * y)⁻¹ ^ (r + 1) * (u ^ m * u ^ r))) := by ring
    _ = (Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * (u ^ m * u ^ r)) := by
        rw [hchoose_mul, inv_mul_cancel₀ hjne, one_mul]

/-- Mixed partial derivative identity for nonnegative integer exponents (`m, n : ℕ`): holds for
all complex `x, y` with `x * y ≠ 1`, including `x = 0` and `y = 0`. -/
theorem inv_factorial_mul_iteratedDeriv_pow_div_one_sub_mul
    (m n i j : ℕ) {x y : ℂ} (hxy : x * y ≠ 1) :
    (i ! * j ! : ℂ)⁻¹ *
        iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x =
      ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose n (j - r) : ℂ) * (Nat.choose (q + r) q : ℂ) *
          (Nat.choose (m + r) (i - q) : ℂ) *
          x ^ (m + q + r - i) * y ^ (n + q + r - j) / (1 - x * y) ^ (q + r + 1) := by
  have hopen : IsOpen {u : ℂ | u * y ≠ 1} :=
    isOpen_ne.preimage (continuous_id.mul continuous_const)
  have hine : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hev : (fun u : ℂ ↦ (j ! : ℂ)⁻¹ * iteratedDeriv j
      (fun v : ℂ ↦ u ^ m * v ^ n / (1 - u * v)) y) =ᶠ[𝓝 x]
      fun u : ℂ ↦ ∑ r ∈ Finset.range (j + 1),
        (Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
          ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + r)) := by
    filter_upwards [hopen.mem_nhds hxy] with u hu
    exact inv_factorial_mul_iteratedDeriv_inner_pow m n j hu
  have hstep1 : (i ! * j ! : ℂ)⁻¹ *
      iteratedDeriv i (fun u ↦ iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x =
      (i ! : ℂ)⁻¹ * iteratedDeriv i
        (fun u ↦ (j ! : ℂ)⁻¹ * iteratedDeriv j (fun v ↦ u ^ m * v ^ n / (1 - u * v)) y) x := by
    rw [iteratedDeriv_const_mul_field, mul_inv]
    ring
  rw [hstep1, hev.iteratedDeriv_eq]
  have hcd_sum : ∀ r ∈ Finset.range (j + 1), ContDiffAt ℂ i
      (fun u : ℂ ↦ (Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
        ((1 - u * y)⁻¹ ^ (r + 1) * u ^ (m + r))) x := by
    intro r _
    exact contDiffAt_const.mul
      ((contDiffAt_inv_one_sub_mul_pow r i hxy).mul (contDiffAt_id.pow (m + r)))
  rw [iteratedDeriv_finset_sum_at _ i _ hcd_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hcd_pow : ContDiffAt ℂ i (fun u : ℂ ↦ u ^ (m + r)) x := contDiffAt_id.pow (m + r)
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_mul (contDiffAt_inv_one_sub_mul_pow r i hxy) hcd_pow,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [iteratedDeriv_inv_one_sub_mul_pow q r hxy, iteratedDeriv_pow]
  have hdesc : ((m + r).descFactorial (i - q) : ℂ) =
      ((i - q)! : ℂ) * (Nat.choose (m + r) (i - q) : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + r) (i - q)
  have hchoose_mul : ((Nat.choose i q : ℂ) * (q ! : ℂ) * ((i - q)! : ℂ)) = (i ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqi
  rw [hdesc, div_eq_mul_inv, ← inv_pow]
  by_cases hn : j - r ≤ n
  · by_cases hm : i - q ≤ m + r
    · have hxexp : m + r - (i - q) = m + q + r - i := by omega
      have hyexp : n - (j - r) + q = n + q + r - j := by omega
      rw [hxexp]
      calc
        (i ! : ℂ)⁻¹ *
            ((Nat.choose n (j - r) : ℂ) * y ^ (n - (j - r)) *
              ((Nat.choose i q : ℂ) *
                  ((q ! : ℂ) * (Nat.choose (q + r) q : ℂ) * y ^ q *
                    (1 - x * y)⁻¹ ^ (q + r + 1)) *
                (((i - q)! : ℂ) * (Nat.choose (m + r) (i - q) : ℂ) * x ^ (m + q + r - i))))
          = ((i ! : ℂ)⁻¹ * ((Nat.choose i q : ℂ) * (q ! : ℂ) * ((i - q)! : ℂ))) *
              ((Nat.choose n (j - r) : ℂ) * (Nat.choose (q + r) q : ℂ) *
                (Nat.choose (m + r) (i - q) : ℂ) * x ^ (m + q + r - i) *
                (y ^ (n - (j - r)) * y ^ q) * (1 - x * y)⁻¹ ^ (q + r + 1)) := by ring
        _ = (Nat.choose n (j - r) : ℂ) * (Nat.choose (q + r) q : ℂ) *
              (Nat.choose (m + r) (i - q) : ℂ) * x ^ (m + q + r - i) *
              y ^ (n + q + r - j) * (1 - x * y)⁻¹ ^ (q + r + 1) := by
            rw [hchoose_mul, inv_mul_cancel₀ hine, one_mul, ← pow_add, hyexp]
    · have hzero : Nat.choose (m + r) (i - q) = 0 :=
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)
      simp [hzero]
  · have hzero : Nat.choose n (j - r) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn)
    simp [hzero]

/-! ### Double-binomial geometric series identities -/

/-- Single-variable double-binomial geometric power series on `‖w‖ < 1`:
`∑ ℓ, C(n + ℓ, i) * C(j + ℓ, j) * w ^ ℓ` evaluates to a finite double binomial rational sum. -/
theorem hasSum_intChoose_mul_natChoose_mul_pow
    (n : ℤ) (i j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum
      (fun ℓ : ℕ ↦ ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) * w ^ ℓ)
      (∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          w ^ (r + q) / (1 - w) ^ (r + q + 1)) := by
  have hsum : HasSum
      (fun ℓ : ℕ ↦ ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        ((Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ)) *
          ((Nat.choose ℓ (r + q) : ℂ) * w ^ ℓ))
      (∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        ((Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ)) *
          (w ^ (r + q) / (1 - w) ^ (r + q + 1))) := by
    refine hasSum_sum fun q _ ↦ hasSum_sum fun r _ ↦ ?_
    exact (hasSum_natChoose_mul_pow (r + q) hw).mul_left _
  convert hsum using 1
  · ext ℓ
    have hid : ((Nat.choose (j + ℓ) j : ℂ) * ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ)) =
        ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
          (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
            ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) * (Nat.choose ℓ (r + q) : ℂ) := by
      have h0 := congrArg (Int.cast (R := ℂ)) (Ring.natChoose_mul_intChoose_eq_double_sum n i j ℓ)
      simpa only [Int.cast_mul, Int.cast_sum, Int.cast_natCast] using h0
    rw [mul_comm ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ), hid, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- Double-binomial geometric series identity for any `n : ℤ` and complex `x, y` with
`‖x * y‖ < 1` and `x ≠ 0`. -/
theorem hasSum_intChoose_mul_natChoose_zpow_of_norm_mul_lt_one
    (n : ℤ) (i j : ℕ) {x y : ℂ} (hxy : ‖x * y‖ < 1) (hx : x ≠ 0) :
    HasSum
      (fun ℓ : ℕ ↦
        ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ)
      (∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (n + r + q - i) * y ^ (r + q) / (1 - x * y) ^ (r + q + 1)) := by
  have h := (hasSum_intChoose_mul_natChoose_mul_pow n i j hxy).mul_left (x ^ (n - (i : ℤ)))
  convert h using 1
  · ext ℓ
    have hxpow : x ^ (n - (i : ℤ)) * x ^ ℓ = x ^ (n + (ℓ : ℤ) - i) := by
      rw [← zpow_natCast x ℓ, ← zpow_add₀ hx]
      congr 1
      ring
    rw [mul_pow]
    calc
      ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ
        = ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
            (x ^ (n - (i : ℤ)) * x ^ ℓ) * y ^ ℓ := by rw [hxpow]
      _ = x ^ (n - (i : ℤ)) *
            (((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
              (x ^ ℓ * y ^ ℓ)) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hxpow : x ^ (n - (i : ℤ)) * x ^ (r + q) = x ^ (n + (r : ℤ) + (q : ℤ) - (i : ℤ)) := by
      rw [← zpow_natCast x (r + q), ← zpow_add₀ hx]
      congr 1
      push_cast
      ring
    rw [mul_pow, ← hxpow]
    ring

private lemma norm_mul_lt_one_of_norm_lt_one {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc
    ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy.le (norm_nonneg x)
    _ < 1 := by simpa using hx

/-- Double-binomial geometric series identity on the bidisk `‖x‖ < 1`, `‖y‖ < 1` with `x ≠ 0`
for arbitrary `n : ℤ`. -/
theorem hasSum_intChoose_mul_natChoose_zpow
    (n : ℤ) (i j : ℕ) {x y : ℂ} (hx_norm : ‖x‖ < 1) (hx : x ≠ 0) (hy_norm : ‖y‖ < 1) :
    HasSum
      (fun ℓ : ℕ ↦
        ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ)
      (∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (n + r + q - i) * y ^ (r + q) / (1 - x * y) ^ (r + q + 1)) :=
  hasSum_intChoose_mul_natChoose_zpow_of_norm_mul_lt_one n i j
    (norm_mul_lt_one_of_norm_lt_one hx_norm hy_norm) hx

/-- `tsum` form of the double-binomial geometric series identity on the bidisk `‖x‖ < 1`, `‖y‖ < 1`
with `x ≠ 0` for arbitrary `n : ℤ`. -/
theorem tsum_intChoose_mul_natChoose_zpow
    (n : ℤ) (i j : ℕ) {x y : ℂ} (hx_norm : ‖x‖ < 1) (hx : x ≠ 0) (hy_norm : ‖y‖ < 1) :
    (∑' ℓ : ℕ,
        ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ) =
      ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (n + r + q - i) * y ^ (r + q) / (1 - x * y) ^ (r + q + 1) :=
  (hasSum_intChoose_mul_natChoose_zpow n i j hx_norm hx hy_norm).tsum_eq

/-- Double-binomial geometric series identity when `(i : ℤ) ≤ n` on the bidisk `‖x‖ < 1`, `‖y‖ < 1`;
this regime requires no `x ≠ 0` hypothesis and holds at `x = 0`. -/
theorem hasSum_intChoose_mul_natChoose_zpow_of_le
    {n : ℤ} {i : ℕ} (hin : (i : ℤ) ≤ n) (j : ℕ) {x y : ℂ} (hx_norm : ‖x‖ < 1)
    (hy_norm : ‖y‖ < 1) :
    HasSum
      (fun ℓ : ℕ ↦
        ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ)
      (∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (n + r + q - i) * y ^ (r + q) / (1 - x * y) ^ (r + q + 1)) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hin)
  have hxy : ‖x * y‖ < 1 := norm_mul_lt_one_of_norm_lt_one hx_norm hy_norm
  have h := (hasSum_intChoose_mul_natChoose_mul_pow n i j hxy).mul_left (x ^ k)
  convert h using 1
  · ext ℓ
    have hxpow : x ^ k * x ^ ℓ = x ^ (n + (ℓ : ℤ) - i) := by
      rw [← pow_add, ← zpow_natCast]
      congr 1
      omega
    rw [mul_pow]
    calc
      ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ
        = ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
            (x ^ k * x ^ ℓ) * y ^ ℓ := by rw [hxpow]
      _ = x ^ k *
            (((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
              (x ^ ℓ * y ^ ℓ)) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hxpow : x ^ k * x ^ (r + q) = x ^ (n + (r : ℤ) + (q : ℤ) - (i : ℤ)) := by
      rw [← pow_add, ← zpow_natCast]
      congr 1
      omega
    rw [mul_pow, ← hxpow]
    ring

/-- `tsum` form of the double-binomial geometric series identity when `(i : ℤ) ≤ n` on the bidisk
`‖x‖ < 1`, `‖y‖ < 1`, including `x = 0`. -/
theorem tsum_intChoose_mul_natChoose_zpow_of_le
    {n : ℤ} {i : ℕ} (hin : (i : ℤ) ≤ n) (j : ℕ) {x y : ℂ} (hx_norm : ‖x‖ < 1)
    (hy_norm : ‖y‖ < 1) :
    (∑' ℓ : ℕ,
        ((Ring.choose (n + ℓ : ℤ) i : ℤ) : ℂ) * (Nat.choose (j + ℓ) j : ℂ) *
          x ^ (n + (ℓ : ℤ) - i) * y ^ ℓ) =
      ∑ q ∈ Finset.range (i + 1), ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose (n + r : ℤ) (i - q) : ℤ) : ℂ) *
          x ^ (n + r + q - i) * y ^ (r + q) / (1 - x * y) ^ (r + q + 1) :=
  (hasSum_intChoose_mul_natChoose_zpow_of_le hin j hx_norm hy_norm).tsum_eq

/-! ### Sharpness counterexamples and nontrivial witnesses -/

/-- Sharpness counterexample for the double-binomial geometric series identity: at `n = -1`,
`i = 0`, `j = 0`, `x = 0`, `y = 1 / 2`, both `x` and `y` lie in the open unit disk, yet the
left-hand `tsum` equals `1 / 2` while the right-hand finite sum equals `0`. Thus `x ≠ 0` is
essential whenever `n < i`. -/
theorem doubleBinomial_series_sharpness_at_zero :
    (∑' ℓ : ℕ,
        ((Ring.choose ((-1 : ℤ) + ℓ) 0 : ℤ) : ℂ) * (Nat.choose (0 + ℓ) 0 : ℂ) *
          (0 : ℂ) ^ ((-1 : ℤ) + (ℓ : ℤ) - (0 : ℕ)) * (1 / 2 : ℂ) ^ ℓ) = 1 / 2 ∧
      (∑ q ∈ Finset.range (0 + 1), ∑ r ∈ Finset.range (0 + 1),
        (Nat.choose 0 r : ℂ) * (Nat.choose (r + q) q : ℂ) *
          ((Ring.choose ((-1 : ℤ) + r) (0 - q) : ℤ) : ℂ) *
          (0 : ℂ) ^ ((-1 : ℤ) + r + q - (0 : ℕ)) * (1 / 2 : ℂ) ^ (r + q) /
            (1 - (0 : ℂ) * (1 / 2 : ℂ)) ^ (r + q + 1)) = 0 := by
  constructor
  · rw [tsum_eq_single 1]
    · norm_num [Ring.choose_zero_right]
    · intro ℓ hℓ
      have hne : (-1 : ℤ) + (ℓ : ℤ) ≠ 0 := by omega
      simp [zero_zpow _ hne]
  · simp

/-- Sharpness counterexample for the integer-exponent mixed partial derivative identity: at
`m = -1`, `n = 0`, `i = 0`, `j = 1`, `x = 0`, `y = 1 / 2`, we have `y ≠ 0` and `x * y ≠ 1`, yet
the left-hand side equals `0` while the right-hand side equals `1`. Thus `x ≠ 0` cannot be
omitted for negative exponents. -/
theorem mixedPartial_zpow_sharpness_at_zero :
    ((0 ! * 1 ! : ℂ)⁻¹ *
        iteratedDeriv 0
          (fun u ↦ iteratedDeriv 1 (fun v ↦ u ^ (-1 : ℤ) * v ^ (0 : ℤ) / (1 - u * v)) (1 / 2))
          (0 : ℂ)) = 0 ∧
      (∑ q ∈ Finset.range (0 + 1), ∑ r ∈ Finset.range (1 + 1),
        ((Ring.choose (0 : ℤ) (1 - r) : ℤ) : ℂ) * (Nat.choose (q + r) q : ℂ) *
          ((Ring.choose ((-1 : ℤ) + r) (0 - q) : ℤ) : ℂ) *
          (0 : ℂ) ^ ((-1 : ℤ) + q + r - (0 : ℕ)) * (1 / 2 : ℂ) ^ ((0 : ℤ) + q + r - (1 : ℕ)) /
            (1 - (0 : ℂ) * (1 / 2 : ℂ)) ^ (q + r + 1)) = 1 := by
  constructor
  · simp [iteratedDeriv_zero, iteratedDeriv_one]
  · simp [Finset.sum_range_succ]

/-- Nontrivial positive witness for the double-binomial geometric series identity at `n = -1`,
`i = 1`, `j = 1`, `x = 1 / 2`, `y = 1 / 3`, where both sides evaluate to `-432 / 125`. -/
theorem doubleBinomial_series_witness_neg_one :
    HasSum
      (fun ℓ : ℕ ↦
        ((Ring.choose ((-1 : ℤ) + ℓ) 1 : ℤ) : ℂ) * (Nat.choose (1 + ℓ) 1 : ℂ) *
          (1 / 2 : ℂ) ^ ((-1 : ℤ) + (ℓ : ℤ) - (1 : ℕ)) * (1 / 3 : ℂ) ^ ℓ)
      (-432 / 125 : ℂ) := by
  have hx_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hx_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hy_norm : ‖(1 / 3 : ℂ)‖ < 1 := by norm_num
  have h := hasSum_intChoose_mul_natChoose_zpow (-1) 1 1 hx_norm hx_ne hy_norm
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.sub_zero, Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right]
  norm_num

end Complex

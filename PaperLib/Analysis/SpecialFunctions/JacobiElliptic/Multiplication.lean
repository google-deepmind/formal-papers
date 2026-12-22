module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Multiplication Formulas for Real Jacobi Elliptic Cosine

For a real modulus `k` with `k ^ 2 < 1`, the addition theorem expresses `cn(u + v, k)` and
`sn(u + v, k) * dn(u + v, k)` as rational functions of `cn(u, k)`, `sn(u, k) * dn(u, k)`,
`cn(v, k)`, and `sn(v, k) * dn(v, k)`. Iterating addition by `u` constructs three sequences of
polynomials `P_n`, `Q_n`, `S_n ∈ ℝ[X]` such that, writing `c = cn(u, k)`,

* `Q_n(c) > 0`;
* `cn(n * u, k) = P_n(c) / Q_n(c)`;
* `sn(n * u, k) * dn(n * u, k) = sn(u, k) * dn(u, k) * (S_n(c) / Q_n(c) ^ 2)`.

Specializing to `n = 2` and `n = 3` yields the explicit double-angle formula for general moduli
`k ^ 2 < 1` as well as the simplified lemniscatic double- and triple-angle formulas when
`k ^ 2 = 1 / 2` (in particular for `k = 1 / √2`).

## Main declarations

* `Real.jacobiCnMulNum`, `Real.jacobiCnMulDen`, `Real.jacobiSnDnMulNum`: recursive polynomial
  sequences `P_n`, `Q_n`, `S_n` over `ℝ[X]` governing `n`-fold argument multiplication, together
  with unfolding (`_def`) and evaluation/step (`_zero`, `_one`, `_succ`) identities.
* `Real.jacobiCnMulDen_pos`: strict positivity of `(jacobiCnMulDen k n).eval (jacobiCn k u)`
  for all `k ^ 2 < 1`, `n : ℕ`, and `u : ℝ`.
* `Real.jacobiCn_nat_mul`, `Real.jacobiSn_nat_mul_mul_jacobiDn_nat_mul`: rational multiplication
  formulas for `jacobiCn k (n * u)` and `jacobiSn k (n * u) * jacobiDn k (n * u)`.
* `Real.jacobiCnMulNum_two`, `Real.jacobiCnMulDen_two`, `Real.jacobiSnDnMulNum_two`,
  `Real.jacobiCn_two_mul_den_pos`, `Real.jacobiCn_two_mul`: explicit double-angle polynomial
  expressions, denominator positivity, and duplication formula for general `k ^ 2 < 1`.
* `Real.jacobiCn_two_mul_den_pos_of_sq_eq_half`, `Real.jacobiCn_two_mul_of_sq_eq_half`,
  `Real.jacobiCn_two_mul_lemniscatic_den_pos`, `Real.jacobiCn_two_mul_lemniscatic`,
  `Real.jacobiCn_three_mul_den_pos_of_sq_eq_half`, `Real.jacobiCn_three_mul_of_sq_eq_half`,
  `Real.jacobiCn_three_mul_lemniscatic_den_pos`, `Real.jacobiCn_three_mul_lemniscatic`:
  explicit lemniscatic double- and triple-angle formulas for `k ^ 2 = 1 / 2` and `k = 1 / √2`.

## References

* A. M. Escobar-Ruiz, R. Azuaje, *Nonlinear Lissajous orbits and particular superintegrability*,
  arXiv:2606.25145 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial TauCeti.Real

namespace Real

/-! ### Recursive multiplication polynomials -/

private def jacobiCnMulTriple (k : ℝ) : ℕ → Polynomial ℝ × Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 1, 0)
  | n + 1 =>
    let t := jacobiCnMulTriple k n
    let p := t.1
    let q := t.2.1
    let s := t.2.2
    let s2 : Polynomial ℝ := 1 - X ^ 2
    let d2 : Polynomial ℝ := C (1 - k ^ 2) + C (k ^ 2) * X ^ 2
    let q' := q ^ 2 - C (k ^ 2) * (q ^ 2 - p ^ 2) * s2
    let p' := p * q * X - s * s2 * d2
    let s' :=
      s * q ^ 2 * X * d2 + p * q * (q ^ 2 - C (k ^ 2) * (q ^ 2 - p ^ 2)) -
        C (k ^ 2) * (q ^ 2 - p ^ 2) * p * q * X ^ 2 - C (k ^ 2) * p ^ 2 * s2 * X * s
    (p', q', s')

/-- The numerator polynomial `P_n(X) ∈ ℝ[X]` in the `n`-fold multiplication formula for
`jacobiCn k (n * u)`. -/
def jacobiCnMulNum (k : ℝ) (n : ℕ) : Polynomial ℝ :=
  (jacobiCnMulTriple k n).1

/-- The denominator polynomial `Q_n(X) ∈ ℝ[X]` in the `n`-fold multiplication formula for
`jacobiCn k (n * u)`. -/
def jacobiCnMulDen (k : ℝ) (n : ℕ) : Polynomial ℝ :=
  (jacobiCnMulTriple k n).2.1

/-- The numerator polynomial `S_n(X) ∈ ℝ[X]` in the `n`-fold multiplication formula for
`jacobiSn k (n * u) * jacobiDn k (n * u)`. -/
def jacobiSnDnMulNum (k : ℝ) (n : ℕ) : Polynomial ℝ :=
  (jacobiCnMulTriple k n).2.2

/-- Unfolding recurrence for `Real.jacobiCnMulNum`. -/
theorem jacobiCnMulNum_def (k : ℝ) (n : ℕ) :
    jacobiCnMulNum k n =
      match n with
      | 0 => 1
      | m + 1 =>
        jacobiCnMulNum k m * jacobiCnMulDen k m * X -
          jacobiSnDnMulNum k m * (1 - X ^ 2) * (C (1 - k ^ 2) + C (k ^ 2) * X ^ 2) := by
  cases n <;> rfl

/-- Unfolding recurrence for `Real.jacobiCnMulDen`. -/
theorem jacobiCnMulDen_def (k : ℝ) (n : ℕ) :
    jacobiCnMulDen k n =
      match n with
      | 0 => 1
      | m + 1 =>
        jacobiCnMulDen k m ^ 2 -
          C (k ^ 2) * (jacobiCnMulDen k m ^ 2 - jacobiCnMulNum k m ^ 2) * (1 - X ^ 2) := by
  cases n <;> rfl

/-- Unfolding recurrence for `Real.jacobiSnDnMulNum`. -/
theorem jacobiSnDnMulNum_def (k : ℝ) (n : ℕ) :
    jacobiSnDnMulNum k n =
      match n with
      | 0 => 0
      | m + 1 =>
        jacobiSnDnMulNum k m * jacobiCnMulDen k m ^ 2 * X *
            (C (1 - k ^ 2) + C (k ^ 2) * X ^ 2) +
          jacobiCnMulNum k m * jacobiCnMulDen k m *
            (jacobiCnMulDen k m ^ 2 -
              C (k ^ 2) * (jacobiCnMulDen k m ^ 2 - jacobiCnMulNum k m ^ 2)) -
          C (k ^ 2) * (jacobiCnMulDen k m ^ 2 - jacobiCnMulNum k m ^ 2) *
            jacobiCnMulNum k m * jacobiCnMulDen k m * X ^ 2 -
          C (k ^ 2) * jacobiCnMulNum k m ^ 2 * (1 - X ^ 2) * X * jacobiSnDnMulNum k m := by
  cases n <;> rfl

/-- Base value `P_0 = 1`. -/
@[simp]
theorem jacobiCnMulNum_zero (k : ℝ) : jacobiCnMulNum k 0 = 1 := by
  rw [jacobiCnMulNum_def]

/-- Base value `Q_0 = 1`. -/
@[simp]
theorem jacobiCnMulDen_zero (k : ℝ) : jacobiCnMulDen k 0 = 1 := by
  rw [jacobiCnMulDen_def]

/-- Base value `S_0 = 0`. -/
@[simp]
theorem jacobiSnDnMulNum_zero (k : ℝ) : jacobiSnDnMulNum k 0 = 0 := by
  rw [jacobiSnDnMulNum_def]

/-- Step recurrence for `Real.jacobiCnMulNum`. -/
@[simp]
theorem jacobiCnMulNum_succ (k : ℝ) (n : ℕ) :
    jacobiCnMulNum k (n + 1) =
      jacobiCnMulNum k n * jacobiCnMulDen k n * X -
        jacobiSnDnMulNum k n * (1 - X ^ 2) * (C (1 - k ^ 2) + C (k ^ 2) * X ^ 2) := by
  rw [jacobiCnMulNum_def]

/-- Step recurrence for `Real.jacobiCnMulDen`. -/
@[simp]
theorem jacobiCnMulDen_succ (k : ℝ) (n : ℕ) :
    jacobiCnMulDen k (n + 1) =
      jacobiCnMulDen k n ^ 2 -
        C (k ^ 2) * (jacobiCnMulDen k n ^ 2 - jacobiCnMulNum k n ^ 2) * (1 - X ^ 2) := by
  rw [jacobiCnMulDen_def]

/-- Step recurrence for `Real.jacobiSnDnMulNum`. -/
@[simp]
theorem jacobiSnDnMulNum_succ (k : ℝ) (n : ℕ) :
    jacobiSnDnMulNum k (n + 1) =
      jacobiSnDnMulNum k n * jacobiCnMulDen k n ^ 2 * X *
          (C (1 - k ^ 2) + C (k ^ 2) * X ^ 2) +
        jacobiCnMulNum k n * jacobiCnMulDen k n *
          (jacobiCnMulDen k n ^ 2 -
            C (k ^ 2) * (jacobiCnMulDen k n ^ 2 - jacobiCnMulNum k n ^ 2)) -
        C (k ^ 2) * (jacobiCnMulDen k n ^ 2 - jacobiCnMulNum k n ^ 2) *
          jacobiCnMulNum k n * jacobiCnMulDen k n * X ^ 2 -
        C (k ^ 2) * jacobiCnMulNum k n ^ 2 * (1 - X ^ 2) * X * jacobiSnDnMulNum k n := by
  rw [jacobiSnDnMulNum_def]

/-- First multiplication numerator polynomial `P_1 = X`. -/
theorem jacobiCnMulNum_one (k : ℝ) : jacobiCnMulNum k 1 = X := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, jacobiCnMulNum_succ]
  simp

/-- First multiplication denominator polynomial `Q_1 = 1`. -/
theorem jacobiCnMulDen_one (k : ℝ) : jacobiCnMulDen k 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, jacobiCnMulDen_succ]
  simp

/-- First auxiliary `sn * dn` multiplication polynomial `S_1 = 1`. -/
theorem jacobiSnDnMulNum_one (k : ℝ) : jacobiSnDnMulNum k 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, jacobiSnDnMulNum_succ]
  simp

/-! ### Local real Jacobi elliptic addition formulas -/

private lemma one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    0 < 1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2 := by
  have hu : jacobiSn k u ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq k u, sq_nonneg (jacobiCn k u)]
  have hv : jacobiSn k v ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq k v, sq_nonneg (jacobiCn k v)]
  have hprod : jacobiSn k u ^ 2 * jacobiSn k v ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (jacobiSn k u), sq_nonneg (jacobiSn k v)]
  nlinarith [sq_nonneg k]

private lemma hasDerivAt_jacobiAddDenom {k : ℝ} (hk : k ^ 2 < 1) (s t : ℝ) :
    HasDerivAt (fun x ↦ 1 - k ^ 2 * jacobiSn k x ^ 2 * jacobiSn k (s - x) ^ 2)
      (-2 * k ^ 2 * jacobiSn k t * jacobiSn k (s - t) *
        (jacobiSn k (s - t) * jacobiCn k t * jacobiDn k t -
          jacobiSn k t * jacobiCn k (s - t) * jacobiDn k (s - t))) t := by
  have hsub : HasDerivAt (fun x ↦ s - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub s
  have hs1 := hasDerivAt_jacobiSn hk t
  have hs2 := (hasDerivAt_jacobiSn hk (s - t)).comp t hsub
  have h := (((hs1.pow 2).const_mul (k ^ 2)).fun_mul (hs2.pow 2)).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat]
  ring

private lemma jacobiSn_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiSn k (u + v) =
      (jacobiSn k u * jacobiCn k v * jacobiDn k v +
        jacobiSn k v * jacobiCn k u * jacobiDn k u) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  set s := u + v
  let F : ℝ → ℝ := fun x ↦
    (jacobiSn k x * jacobiCn k (s - x) * jacobiDn k (s - x) +
      jacobiSn k (s - x) * jacobiCn k x * jacobiDn k x) /
      (1 - k ^ 2 * jacobiSn k x ^ 2 * jacobiSn k (s - x) ^ 2)
  have hF : ∀ t, HasDerivAt F 0 t := fun t ↦ by
    have hsub : HasDerivAt (fun x ↦ s - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s
    have hs1 := hasDerivAt_jacobiSn hk t
    have hc1 := hasDerivAt_jacobiCn hk t
    have hd1 := hasDerivAt_jacobiDn hk t
    have hs2 := (hasDerivAt_jacobiSn hk (s - t)).comp t hsub
    have hc2 := (hasDerivAt_jacobiCn hk (s - t)).comp t hsub
    have hd2 := (hasDerivAt_jacobiDn hk (s - t)).comp t hsub
    have hN := ((hs1.fun_mul hc2).fun_mul hd2).fun_add ((hs2.fun_mul hc1).fun_mul hd1)
    have hD := hasDerivAt_jacobiAddDenom hk s t
    have hDne := (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk t (s - t)).ne'
    refine (hN.fun_div hD hDne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    simp only [Function.comp_apply]
    have hsc1 : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k t]
    have hsc2 : jacobiCn k (s - t) ^ 2 = 1 - jacobiSn k (s - t) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (s - t)]
    have hdn1 := jacobiDn_sq hk.le t
    have hdn2 := jacobiDn_sq hk.le (s - t)
    set s1 := jacobiSn k t; set c1 := jacobiCn k t; set d1 := jacobiDn k t
    set s2 := jacobiSn k (s - t); set c2 := jacobiCn k (s - t); set d2 := jacobiDn k (s - t)
    have h1 : s1 ^ 2 * c2 ^ 2 * d2 ^ 2 - s2 ^ 2 * c1 ^ 2 * d1 ^ 2 =
        (s1 ^ 2 - s2 ^ 2) * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) := by
      rw [hsc1, hsc2, hdn1, hdn2]; ring
    have h2 : d2 ^ 2 - d1 ^ 2 + k ^ 2 * (c2 ^ 2 - c1 ^ 2) = 2 * k ^ 2 * (s1 ^ 2 - s2 ^ 2) := by
      rw [hsc1, hsc2, hdn1, hdn2]; ring
    linear_combination
      s1 * s2 * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) * h2 - 2 * k ^ 2 * s1 * s2 * h1
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hF t).differentiableAt) (fun t ↦ (hF t).deriv)
  have heq := hconst 0 u
  have h0 : F 0 = jacobiSn k (u + v) := by
    simp [F, s]
  have hu : F u =
      (jacobiSn k u * jacobiCn k v * jacobiDn k v +
        jacobiSn k v * jacobiCn k u * jacobiDn k u) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
    simp [F, s]
  rw [← h0, heq, hu]

private lemma jacobiCn_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiCn k (u + v) =
      (jacobiCn k u * jacobiCn k v -
        jacobiSn k u * jacobiDn k u * jacobiSn k v * jacobiDn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  set s := u + v
  let G : ℝ → ℝ := fun x ↦
    (jacobiCn k x * jacobiCn k (s - x) -
      jacobiSn k x * jacobiDn k x * jacobiSn k (s - x) * jacobiDn k (s - x)) /
      (1 - k ^ 2 * jacobiSn k x ^ 2 * jacobiSn k (s - x) ^ 2)
  have hG : ∀ t, HasDerivAt G 0 t := fun t ↦ by
    have hsub : HasDerivAt (fun x ↦ s - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s
    have hs1 := hasDerivAt_jacobiSn hk t
    have hc1 := hasDerivAt_jacobiCn hk t
    have hd1 := hasDerivAt_jacobiDn hk t
    have hs2 := (hasDerivAt_jacobiSn hk (s - t)).comp t hsub
    have hc2 := (hasDerivAt_jacobiCn hk (s - t)).comp t hsub
    have hd2 := (hasDerivAt_jacobiDn hk (s - t)).comp t hsub
    have hN := (hc1.fun_mul hc2).fun_sub (((hs1.fun_mul hd1).fun_mul hs2).fun_mul hd2)
    have hD := hasDerivAt_jacobiAddDenom hk s t
    have hDne := (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk t (s - t)).ne'
    refine (hN.fun_div hD hDne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    simp only [Function.comp_apply]
    have hsc1 : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k t]
    have hsc2 : jacobiCn k (s - t) ^ 2 = 1 - jacobiSn k (s - t) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (s - t)]
    have hdn1 := jacobiDn_sq hk.le t
    have hdn2 := jacobiDn_sq hk.le (s - t)
    set s1 := jacobiSn k t; set c1 := jacobiCn k t; set d1 := jacobiDn k t
    set s2 := jacobiSn k (s - t); set c2 := jacobiCn k (s - t); set d2 := jacobiDn k (s - t)
    have h1 : c2 ^ 2 + s2 ^ 2 * d1 ^ 2 = 1 - k ^ 2 * s1 ^ 2 * s2 ^ 2 := by
      rw [hsc2, hdn1]; ring
    have h2 : c1 ^ 2 + s1 ^ 2 * d2 ^ 2 = 1 - k ^ 2 * s1 ^ 2 * s2 ^ 2 := by
      rw [hsc1, hdn2]; ring
    linear_combination
      -s2 * c1 * d2 * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) * hdn1 +
        s1 * c2 * d1 * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) * hdn2 -
        2 * k ^ 2 * s1 ^ 2 * s2 * c1 * d2 * h1 +
        2 * k ^ 2 * s1 * s2 ^ 2 * c2 * d1 * h2
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hG t).differentiableAt) (fun t ↦ (hG t).deriv)
  have heq := hconst 0 u
  have h0 : G 0 = jacobiCn k (u + v) := by
    simp [G, s]
  have hu : G u =
      (jacobiCn k u * jacobiCn k v -
        jacobiSn k u * jacobiDn k u * jacobiSn k v * jacobiDn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
    simp [G, s]
  rw [← h0, heq, hu]

private lemma jacobiDn_add {k : ℝ} (hk : k ^ 2 < 1) (u v : ℝ) :
    jacobiDn k (u + v) =
      (jacobiDn k u * jacobiDn k v -
        k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
  set s := u + v
  let H : ℝ → ℝ := fun x ↦
    (jacobiDn k x * jacobiDn k (s - x) -
      k ^ 2 * jacobiSn k x * jacobiCn k x * jacobiSn k (s - x) * jacobiCn k (s - x)) /
      (1 - k ^ 2 * jacobiSn k x ^ 2 * jacobiSn k (s - x) ^ 2)
  have hH : ∀ t, HasDerivAt H 0 t := fun t ↦ by
    have hsub : HasDerivAt (fun x ↦ s - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub s
    have hs1 := hasDerivAt_jacobiSn hk t
    have hc1 := hasDerivAt_jacobiCn hk t
    have hd1 := hasDerivAt_jacobiDn hk t
    have hs2 := (hasDerivAt_jacobiSn hk (s - t)).comp t hsub
    have hc2 := (hasDerivAt_jacobiCn hk (s - t)).comp t hsub
    have hd2 := (hasDerivAt_jacobiDn hk (s - t)).comp t hsub
    have hN :=
      (hd1.fun_mul hd2).fun_sub ((((hs1.const_mul (k ^ 2)).fun_mul hc1).fun_mul hs2).fun_mul hc2)
    have hD := hasDerivAt_jacobiAddDenom hk s t
    have hDne := (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk t (s - t)).ne'
    refine (hN.fun_div hD hDne).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    simp only [Function.comp_apply]
    have hsc1 : jacobiCn k t ^ 2 = 1 - jacobiSn k t ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k t]
    have hsc2 : jacobiCn k (s - t) ^ 2 = 1 - jacobiSn k (s - t) ^ 2 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k (s - t)]
    have hdn1 := jacobiDn_sq hk.le t
    have hdn2 := jacobiDn_sq hk.le (s - t)
    set s1 := jacobiSn k t; set c1 := jacobiCn k t; set d1 := jacobiDn k t
    set s2 := jacobiSn k (s - t); set c2 := jacobiCn k (s - t); set d2 := jacobiDn k (s - t)
    have h1 : d2 ^ 2 + k ^ 2 * s2 ^ 2 * c1 ^ 2 = 1 - k ^ 2 * s1 ^ 2 * s2 ^ 2 := by
      rw [hdn2, hsc1]; ring
    have h2 : d1 ^ 2 + k ^ 2 * s1 ^ 2 * c2 ^ 2 = 1 - k ^ 2 * s1 ^ 2 * s2 ^ 2 := by
      rw [hdn1, hsc2]; ring
    linear_combination
      -k ^ 2 * s2 * c2 * d1 * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) * hsc1 +
        k ^ 2 * s1 * c1 * d2 * (1 - k ^ 2 * s1 ^ 2 * s2 ^ 2) * hsc2 -
        2 * k ^ 2 * s1 ^ 2 * s2 * c2 * d1 * h1 +
        2 * k ^ 2 * s1 * s2 ^ 2 * c1 * d2 * h2
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hH t).differentiableAt) (fun t ↦ (hH t).deriv)
  have heq := hconst 0 u
  have h0 : H 0 = jacobiDn k (u + v) := by
    simp [H, s]
  have hu : H u =
      (jacobiDn k u * jacobiDn k v -
        k ^ 2 * jacobiSn k u * jacobiCn k u * jacobiSn k v * jacobiCn k v) /
        (1 - k ^ 2 * jacobiSn k u ^ 2 * jacobiSn k v ^ 2) := by
    simp [H, s]
  rw [← h0, heq, hu]

/-! ### Positivity and general natural-number multiplication theorem -/

private theorem jacobi_nat_mul_aux {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (u : ℝ) :
    0 < (jacobiCnMulDen k n).eval (jacobiCn k u) ∧
      jacobiCn k (n * u) =
        (jacobiCnMulNum k n).eval (jacobiCn k u) /
          (jacobiCnMulDen k n).eval (jacobiCn k u) ∧
      jacobiSn k (n * u) * jacobiDn k (n * u) =
        jacobiSn k u * jacobiDn k u *
          ((jacobiSnDnMulNum k n).eval (jacobiCn k u) /
            (jacobiCnMulDen k n).eval (jacobiCn k u) ^ 2) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  | succ n ih =>
    rcases ih with ⟨hq_pos, hcn_n, hsndn_n⟩
    set c : ℝ := jacobiCn k u
    set s : ℝ := jacobiSn k u
    set d : ℝ := jacobiDn k u
    set c_n : ℝ := jacobiCn k (n * u)
    set s_n : ℝ := jacobiSn k (n * u)
    set d_n : ℝ := jacobiDn k (n * u)
    set P : ℝ := (jacobiCnMulNum k n).eval c
    set Q : ℝ := (jacobiCnMulDen k n).eval c
    set S : ℝ := (jacobiSnDnMulNum k n).eval c
    set D : ℝ := 1 - k ^ 2 * s_n ^ 2 * s ^ 2
    have hq_ne : Q ≠ 0 := hq_pos.ne'
    have hD_pos : 0 < D := one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk (n * u) u
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hs2 : s ^ 2 = 1 - c ^ 2 := by
      have h := jacobiSn_sq_add_jacobiCn_sq k u
      linarith
    have hd2 : d ^ 2 = 1 - k ^ 2 + k ^ 2 * c ^ 2 := by
      have h := jacobiDn_sq hk.le u
      linear_combination h - k ^ 2 * hs2
    have hsn2 : s_n ^ 2 = (Q ^ 2 - P ^ 2) / Q ^ 2 := by
      have h := jacobiSn_sq_add_jacobiCn_sq k (n * u)
      change s_n ^ 2 + c_n ^ 2 = 1 at h
      rw [hcn_n, div_pow] at h
      field_simp at h ⊢
      linarith
    have hdn2 : d_n ^ 2 = (Q ^ 2 - k ^ 2 * (Q ^ 2 - P ^ 2)) / Q ^ 2 := by
      have h := jacobiDn_sq hk.le (n * u)
      rw [show jacobiSn k (n * u) = s_n from rfl, hsn2] at h
      rw [h]
      field_simp
    have hQ'_eval :
        (jacobiCnMulDen k (n + 1)).eval c = Q ^ 2 - k ^ 2 * (Q ^ 2 - P ^ 2) * (1 - c ^ 2) := by
      simp only [jacobiCnMulDen_succ, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      rfl
    have hQ'_eq : Q ^ 2 - k ^ 2 * (Q ^ 2 - P ^ 2) * (1 - c ^ 2) = D * Q ^ 2 := by
      dsimp [D]
      rw [hsn2, hs2]
      field_simp
    have hq'_pos : 0 < (jacobiCnMulDen k (n + 1)).eval c := by
      rw [hQ'_eval, hQ'_eq]
      exact mul_pos hD_pos (sq_pos_of_pos hq_pos)
    have hq'_ne : (jacobiCnMulDen k (n + 1)).eval c ≠ 0 := hq'_pos.ne'
    have hP'_eval :
        (jacobiCnMulNum k (n + 1)).eval c =
          P * Q * c - S * (1 - c ^ 2) * (1 - k ^ 2 + k ^ 2 * c ^ 2) := by
      simp only [jacobiCnMulNum_succ, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        eval_one]
      rfl
    have hS'_eval :
        (jacobiSnDnMulNum k (n + 1)).eval c =
          S * Q ^ 2 * c * (1 - k ^ 2 + k ^ 2 * c ^ 2) +
            P * Q * (Q ^ 2 - k ^ 2 * (Q ^ 2 - P ^ 2)) -
            k ^ 2 * (Q ^ 2 - P ^ 2) * P * Q * c ^ 2 -
            k ^ 2 * P ^ 2 * (1 - c ^ 2) * c * S := by
      simp only [jacobiSnDnMulNum_succ, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
        eval_one]
      rfl
    have harg : (((n + 1 : ℕ) : ℝ) * u) = (n : ℝ) * u + u := by
      push_cast
      ring
    refine ⟨hq'_pos, ?_, ?_⟩
    · rw [harg, jacobiCn_add hk (n * u) u]
      change (c_n * c - s_n * d_n * s * d) / D =
        (jacobiCnMulNum k (n + 1)).eval c / (jacobiCnMulDen k (n + 1)).eval c
      rw [hP'_eval, hQ'_eval, hQ'_eq]
      have hprod : s_n * d_n * s * d = s ^ 2 * d ^ 2 * (S / Q ^ 2) := by
        linear_combination (s * d) * hsndn_n
      rw [hprod, hcn_n, hs2, hd2]
      field_simp
    · rw [harg, jacobiSn_add hk (n * u) u, jacobiDn_add hk (n * u) u]
      change ((s_n * c * d + s * c_n * d_n) / D) *
          ((d_n * d - k ^ 2 * s_n * c_n * s * c) / D) =
        s * d *
          ((jacobiSnDnMulNum k (n + 1)).eval c / (jacobiCnMulDen k (n + 1)).eval c ^ 2)
      rw [hS'_eval, hQ'_eval, hQ'_eq]
      have hnum_split :
          (s_n * c * d + s * c_n * d_n) * (d_n * d - k ^ 2 * s_n * c_n * s * c) =
            s * d *
              ((S / Q ^ 2) * c * d ^ 2 + c_n * d_n ^ 2 - k ^ 2 * s_n ^ 2 * c_n * c ^ 2 -
                k ^ 2 * c_n ^ 2 * s ^ 2 * c * (S / Q ^ 2)) := by
        linear_combination (c * d ^ 2 - k ^ 2 * s ^ 2 * c * c_n ^ 2) * hsndn_n
      rw [div_mul_div_comm, hnum_split, hcn_n, hsn2, hdn2, hs2, hd2]
      field_simp

/-- Strict positivity of the multiplication denominator `(jacobiCnMulDen k n).eval (jacobiCn k u)`
for all `k` with `k ^ 2 < 1`, `n : ℕ`, and `u : ℝ`. -/
theorem jacobiCnMulDen_pos {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (u : ℝ) :
    0 < (jacobiCnMulDen k n).eval (jacobiCn k u) :=
  (jacobi_nat_mul_aux hk n u).1

/-- Rational multiplication formula for the real Jacobi elliptic cosine:
`jacobiCn k (n * u) = P_n(cn(u, k)) / Q_n(cn(u, k))` for all `k ^ 2 < 1`, `n : ℕ`, `u : ℝ`. -/
theorem jacobiCn_nat_mul {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (u : ℝ) :
    jacobiCn k (n * u) =
      (jacobiCnMulNum k n).eval (jacobiCn k u) /
        (jacobiCnMulDen k n).eval (jacobiCn k u) :=
  (jacobi_nat_mul_aux hk n u).2.1

/-- Rational multiplication formula for `sn * dn`:
`jacobiSn k (n * u) * jacobiDn k (n * u) = sn(u, k) * dn(u, k) * S_n(cn(u, k)) / Q_n(cn(u, k)) ^ 2`
for all `k ^ 2 < 1`, `n : ℕ`, and `u : ℝ`. -/
theorem jacobiSn_nat_mul_mul_jacobiDn_nat_mul {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (u : ℝ) :
    jacobiSn k (n * u) * jacobiDn k (n * u) =
      jacobiSn k u * jacobiDn k u *
        ((jacobiSnDnMulNum k n).eval (jacobiCn k u) /
          (jacobiCnMulDen k n).eval (jacobiCn k u) ^ 2) :=
  (jacobi_nat_mul_aux hk n u).2.2

/-! ### Explicit double- and triple-angle formulas -/

/-- Explicit second multiplication numerator polynomial
`P_2 = C (k ^ 2) * X ^ 4 + C (2 * (1 - k ^ 2)) * X ^ 2 + C (k ^ 2 - 1)`. -/
theorem jacobiCnMulNum_two (k : ℝ) :
    jacobiCnMulNum k 2 =
      C (k ^ 2) * X ^ 4 + C (2 * (1 - k ^ 2)) * X ^ 2 + C (k ^ 2 - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, jacobiCnMulNum_succ, jacobiCnMulNum_one,
    jacobiCnMulDen_one, jacobiSnDnMulNum_one]
  simp only [C_sub, C_mul, C_pow]
  rw [show (C (2 : ℝ) : Polynomial ℝ) = 2 from map_ofNat C 2,
    show (C (1 : ℝ) : Polynomial ℝ) = 1 from map_one C]
  ring

/-- Explicit second multiplication denominator polynomial
`Q_2 = 1 - C (k ^ 2) * (1 - X ^ 2) ^ 2`. -/
theorem jacobiCnMulDen_two (k : ℝ) :
    jacobiCnMulDen k 2 = 1 - C (k ^ 2) * (1 - X ^ 2) ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, jacobiCnMulDen_succ, jacobiCnMulNum_one,
    jacobiCnMulDen_one]
  ring

/-- Explicit second `sn * dn` multiplication polynomial
`S_2 = 2 * C (1 - k ^ 2) * X + 2 * C (k ^ 2) * X ^ 5`. -/
theorem jacobiSnDnMulNum_two (k : ℝ) :
    jacobiSnDnMulNum k 2 = 2 * C (1 - k ^ 2) * X + 2 * C (k ^ 2) * X ^ 5 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, jacobiSnDnMulNum_succ, jacobiCnMulNum_one,
    jacobiCnMulDen_one, jacobiSnDnMulNum_one]
  simp only [C_sub]
  rw [show (C (1 : ℝ) : Polynomial ℝ) = 1 from map_one C]
  ring

/-- Strict positivity of the double-angle denominator `1 - k ^ 2 * (1 - jacobiCn k u ^ 2) ^ 2`
for every modulus `k` with `k ^ 2 < 1` and every `u : ℝ`. -/
theorem jacobiCn_two_mul_den_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    0 < 1 - k ^ 2 * (1 - jacobiCn k u ^ 2) ^ 2 := by
  have h := jacobiCnMulDen_pos hk 2 u
  rw [jacobiCnMulDen_two] at h
  simpa only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X] using h

/-- Explicit double-angle formula for `jacobiCn k (2 * u)` when `k ^ 2 < 1`. -/
theorem jacobiCn_two_mul {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (2 * u) =
      (k ^ 2 * jacobiCn k u ^ 4 + 2 * (1 - k ^ 2) * jacobiCn k u ^ 2 + k ^ 2 - 1) /
        (1 - k ^ 2 * (1 - jacobiCn k u ^ 2) ^ 2) := by
  have h := jacobiCn_nat_mul hk 2 u
  rw [show ((2 : ℕ) : ℝ) * u = 2 * u by norm_num, jacobiCnMulNum_two,
    jacobiCnMulDen_two] at h
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one] at h
  rw [h]
  ring

/-- Strict positivity of `1 + 2 * jacobiCn k u ^ 2 - jacobiCn k u ^ 4` whenever `k ^ 2 = 1 / 2`. -/
theorem jacobiCn_two_mul_den_pos_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (u : ℝ) :
    0 < 1 + 2 * jacobiCn k u ^ 2 - jacobiCn k u ^ 4 := by
  have hk_lt : k ^ 2 < 1 := by linarith
  have h := jacobiCn_two_mul_den_pos hk_lt u
  rw [hk] at h
  linarith

/-- Lemniscatic double-angle formula for `jacobiCn k (2 * u)` whenever `k ^ 2 = 1 / 2`. -/
theorem jacobiCn_two_mul_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (u : ℝ) :
    jacobiCn k (2 * u) =
      (jacobiCn k u ^ 4 + 2 * jacobiCn k u ^ 2 - 1) /
        (1 + 2 * jacobiCn k u ^ 2 - jacobiCn k u ^ 4) := by
  have hk_lt : k ^ 2 < 1 := by linarith
  have h := jacobiCn_two_mul hk_lt u
  rw [hk] at h
  rw [h]
  field_simp
  ring

private lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, sq_sqrt zero_le_two]

/-- Strict positivity of `1 + 2 * jacobiCn (1 / √2) u ^ 2 - jacobiCn (1 / √2) u ^ 4`. -/
theorem jacobiCn_two_mul_lemniscatic_den_pos (u : ℝ) :
    0 < 1 + 2 * jacobiCn (1 / √2) u ^ 2 - jacobiCn (1 / √2) u ^ 4 :=
  jacobiCn_two_mul_den_pos_of_sq_eq_half one_div_sqrt_two_sq u

/-- Lemniscatic double-angle formula at `k = 1 / √2`. -/
theorem jacobiCn_two_mul_lemniscatic (u : ℝ) :
    jacobiCn (1 / √2) (2 * u) =
      (jacobiCn (1 / √2) u ^ 4 + 2 * jacobiCn (1 / √2) u ^ 2 - 1) /
        (1 + 2 * jacobiCn (1 / √2) u ^ 2 - jacobiCn (1 / √2) u ^ 4) :=
  jacobiCn_two_mul_of_sq_eq_half one_div_sqrt_two_sq u

private lemma eval_jacobiCnMulDen_three_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (x : ℝ) :
    (jacobiCnMulDen k 3).eval x = (1 + 6 * x ^ 4 - 3 * x ^ 8) / 4 := by
  rw [show jacobiCnMulDen k 3 = jacobiCnMulDen k (2 + 1) from rfl, jacobiCnMulDen_succ,
    jacobiCnMulNum_two, jacobiCnMulDen_two]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  rw [hk]
  ring

private lemma eval_jacobiCnMulNum_three_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (x : ℝ) :
    (jacobiCnMulNum k 3).eval x = x * (x ^ 8 + 6 * x ^ 4 - 3) / 4 := by
  rw [show jacobiCnMulNum k 3 = jacobiCnMulNum k (2 + 1) from rfl, jacobiCnMulNum_succ,
    jacobiCnMulNum_two, jacobiCnMulDen_two, jacobiSnDnMulNum_two]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
  rw [hk]
  ring

/-- Strict positivity of `1 + 6 * jacobiCn k u ^ 4 - 3 * jacobiCn k u ^ 8` whenever
`k ^ 2 = 1 / 2`. -/
theorem jacobiCn_three_mul_den_pos_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (u : ℝ) :
    0 < 1 + 6 * jacobiCn k u ^ 4 - 3 * jacobiCn k u ^ 8 := by
  have hk_lt : k ^ 2 < 1 := by linarith
  have h := jacobiCnMulDen_pos hk_lt 3 u
  rw [eval_jacobiCnMulDen_three_of_sq_eq_half hk] at h
  linarith

/-- Lemniscatic triple-angle formula for `jacobiCn k (3 * u)` whenever `k ^ 2 = 1 / 2`. -/
theorem jacobiCn_three_mul_of_sq_eq_half {k : ℝ} (hk : k ^ 2 = 1 / 2) (u : ℝ) :
    jacobiCn k (3 * u) =
      jacobiCn k u * (jacobiCn k u ^ 8 + 6 * jacobiCn k u ^ 4 - 3) /
        (1 + 6 * jacobiCn k u ^ 4 - 3 * jacobiCn k u ^ 8) := by
  have hk_lt : k ^ 2 < 1 := by linarith
  have h := jacobiCn_nat_mul hk_lt 3 u
  rw [show ((3 : ℕ) : ℝ) * u = 3 * u by norm_num,
    eval_jacobiCnMulNum_three_of_sq_eq_half hk,
    eval_jacobiCnMulDen_three_of_sq_eq_half hk] at h
  rw [h]
  field_simp

/-- Strict positivity of `1 + 6 * jacobiCn (1 / √2) u ^ 4 - 3 * jacobiCn (1 / √2) u ^ 8`. -/
theorem jacobiCn_three_mul_lemniscatic_den_pos (u : ℝ) :
    0 < 1 + 6 * jacobiCn (1 / √2) u ^ 4 - 3 * jacobiCn (1 / √2) u ^ 8 :=
  jacobiCn_three_mul_den_pos_of_sq_eq_half one_div_sqrt_two_sq u

/-- Lemniscatic triple-angle formula at `k = 1 / √2`. -/
theorem jacobiCn_three_mul_lemniscatic (u : ℝ) :
    jacobiCn (1 / √2) (3 * u) =
      jacobiCn (1 / √2) u * (jacobiCn (1 / √2) u ^ 8 + 6 * jacobiCn (1 / √2) u ^ 4 - 3) /
        (1 + 6 * jacobiCn (1 / √2) u ^ 4 - 3 * jacobiCn (1 / √2) u ^ 8) :=
  jacobiCn_three_mul_of_sq_eq_half one_div_sqrt_two_sq u

end Real

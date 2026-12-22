module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Formal Inverse Hyperbolic Tangent and Mittag–Leffler Polynomials

This module develops the formal inverse hyperbolic tangent power series $\mathrm{artanh}(T)
\in R\llbracket T \rrbracket$ over an arbitrary commutative $\mathbb{Q}$-algebra $R$, together with
the classical Mittag–Leffler polynomials $g_n(X) \in R[X]$ and Bateman's factorial normalization
$M_n(X) = 2 n!\, g_n(X)$, defined via the exponential generating function
$$
  \sum_{n=0}^{\infty} g_n(X)\,T^n = \frac{1}{2}\exp\bigl(2 X \mathrm{artanh}(T)\bigr).
$$

## Main declarations

- `PowerSeries.artanh`, `PowerSeries.derivative_artanh`,
  `PowerSeries.one_sub_X_sq_mul_derivative_artanh`: formal power series for $\mathrm{artanh}$
  and its differential equation $(1 - X^2)\,(\mathrm{artanh} X)' = 1$
- `Polynomial.mittagLefflerGenSeries`, `Polynomial.mittagLefflerPoly`: generating series and
  Mittag–Leffler polynomials $g_n(X) \in R[X]$
- `Polynomial.mittagLefflerPoly_comp_neg_X`, `Polynomial.mittagLefflerPoly_eval_zero_of_pos`,
  `Polynomial.mittagLefflerPoly_eval_one_of_pos`: parity, vanishing at zero, and unit-point
  normalization $g_n(1) = 1$ for $n \ge 1$
- `Polynomial.batemanPoly`: Bateman's factorially normalized Mittag–Leffler polynomials
  $M_n(X) = 2 n!\, g_n(X)$

## References

* Luc Ramsès Talla Waffo, *From Umbral Hyperbolic Integrals to a Cotangent Coefficient Formula
  for the Mittag Leffler Polynomials*, arXiv:2609.16092 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped Polynomial PowerSeries

private theorem ringHom_map_rat_algebraMap {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : ℚ) :
    f (algebraMap ℚ R q) = algebraMap ℚ S q := by
  have h : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  exact DFunLike.congr_fun h q

private theorem coeff_pow_eq_zero_of_lt {A : Type*} [CommRing A]
    {a : A⟦X⟧} (ha : a.constantCoeff = 0) {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (a ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
      rw [pow_succ', PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      rcases eq_or_ne ab.1 0 with h0 | hne
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
      · rw [ih (by omega), mul_zero]

private theorem powerSeries_coeff_subst_range {A : Type*} [CommRing A]
    {a : A⟦X⟧} (ha : a.constantCoeff = 0) (f : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f.subst a) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) := by
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' ha) f n,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    rw [coeff_pow_eq_zero_of_lt ha (by omega), smul_zero] at hd
    exact hd rfl

private theorem powerSeries_map_subst_ringHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {a : A⟦X⟧} (ha : a.constantCoeff = 0) (g : A⟦X⟧) :
    PowerSeries.map f (g.subst a) = (PowerSeries.map f g).subst (PowerSeries.map f a) := by
  have ha' : (PowerSeries.map f a).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, powerSeries_coeff_subst_range ha g n,
    powerSeries_coeff_subst_range ha' (PowerSeries.map f g) n, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

namespace PowerSeries

section Artanh

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal inverse hyperbolic tangent power series
$\mathrm{artanh}(X) = \sum_{k \ge 0} \frac{X^{2k+1}}{2k+1} \in R\llbracket X \rrbracket$. -/
noncomputable def artanh : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then algebraMap ℚ R (1 / (n : ℚ)) else 0

theorem artanh_def :
    artanh R = PowerSeries.mk fun n ↦ if Odd n then algebraMap ℚ R (1 / (n : ℚ)) else 0 := by
  rfl

variable {R}

@[simp]
theorem coeff_artanh (n : ℕ) :
    coeff n (artanh R) = if Odd n then algebraMap ℚ R (1 / (n : ℚ)) else 0 := by
  rw [artanh_def, coeff_mk]

@[simp]
theorem constantCoeff_artanh : constantCoeff (artanh R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_artanh]
  simp

theorem coeff_two_mul_artanh (k : ℕ) : coeff (2 * k) (artanh R) = 0 := by
  rw [coeff_artanh]
  simp

theorem coeff_two_mul_add_one_artanh (k : ℕ) :
    coeff (2 * k + 1) (artanh R) = algebraMap ℚ R (1 / (2 * k + 1 : ℚ)) := by
  rw [coeff_artanh]
  simp

theorem coeff_one_artanh : coeff 1 (artanh R) = 1 := by
  simp

theorem hasSubst_artanh : HasSubst (artanh R) :=
  .of_constantCoeff_zero' constantCoeff_artanh

/-- The formal series $\mathrm{artanh}(X)$ is odd: $\mathrm{artanh}(-X) =
-\mathrm{artanh}(X)$. -/
theorem rescale_neg_one_artanh : rescale (-1 : R) (artanh R) = -artanh R := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale, map_neg, coeff_artanh]
  rcases Nat.even_or_odd n with he | ho
  · simp [Nat.not_odd_iff_even.mpr he]
  · simp [ho, Odd.neg_pow ho]

/-- Coefficient formula for the formal derivative of $\mathrm{artanh}(X)$:
$(\mathrm{artanh} X)' = \sum_{k \ge 0} X^{2k}$. -/
theorem coeff_derivative_artanh (n : ℕ) :
    coeff n (d⁄dX (artanh R)) = if Even n then 1 else 0 := by
  rw [coeff_derivative, coeff_artanh]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd : Odd (k + k + 1) := ⟨k, by ring⟩
    simp only [hodd, ↓reduceIte]
    have hcast : ((k + k : ℕ) : R) + 1 = algebraMap ℚ R ((k + k + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    have hq : ((k + k + 1 : ℕ) : ℚ) * (1 / ((k + k + 1 : ℕ) : ℚ)) = 1 :=
      mul_one_div_cancel (by positivity)
    rw [mul_comm, hcast, ← map_mul, hq, map_one]
    have hev : Even (k + k) := ⟨k, rfl⟩
    simp [hev]
  · have heven : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    have hnotodd : ¬ Odd (2 * k + 1 + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by ring⟩
    simp [heven, hnotodd]

/-- Formal differential equation $(1 - X^2) \frac{d}{dX}\mathrm{artanh}(X) = 1$. -/
theorem one_sub_X_sq_mul_derivative_artanh :
    (1 - (X : R⟦X⟧) ^ 2) * d⁄dX (artanh R) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, coeff_derivative_artanh, coeff_one]
  rcases n with _ | _ | m
  · simp
  · simp [coeff_X_pow_mul']
  · have hle : 2 ≤ m + 1 + 1 := by omega
    have hsub : m + 1 + 1 - 2 = m := by omega
    rw [coeff_X_pow_mul', ite_eq_left hle, hsub, coeff_derivative_artanh]
    rcases Nat.even_or_odd m with hm | hm
    · have hm2 : Even (m + 1 + 1) := hm.add ⟨1, rfl⟩
      simp [hm, hm2]
    · have hm2 : ¬ Even (m + 1 + 1) := Nat.not_even_iff_odd.mpr (hm.add_even ⟨1, rfl⟩)
      simp [hm, hm2]

theorem map_artanh {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    (artanh R).map f = artanh S := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_artanh, coeff_artanh]
  split_ifs
  · exact ringHom_map_rat_algebraMap f _
  · exact map_zero f

end Artanh

end PowerSeries

namespace Polynomial

section MittagLeffler

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Exponential generating power series for the Mittag–Leffler polynomials:
$\sum_{n=0}^{\infty} g_n(X) T^n = \frac{1}{2} \exp(2 X \mathrm{artanh} T) \in
(R[X])\llbracket T \rrbracket$. -/
noncomputable def mittagLefflerGenSeries : PowerSeries (R[X]) :=
  PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
    (PowerSeries.exp (R[X])).subst
      (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X]))

theorem mittagLefflerGenSeries_def :
    mittagLefflerGenSeries R =
      PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
        (PowerSeries.exp (R[X])).subst
          (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) := by
  rfl

/-- The $n$-th Mittag–Leffler polynomial $g_n(X) \in R[X]$, defined as the coefficient of $T^n$ in
$\frac{1}{2} \exp(2 X \mathrm{artanh} T)$. -/
noncomputable def mittagLefflerPoly (n : ℕ) : R[X] :=
  PowerSeries.coeff n (mittagLefflerGenSeries R)

theorem mittagLefflerPoly_def (n : ℕ) :
    mittagLefflerPoly R n = PowerSeries.coeff n (mittagLefflerGenSeries R) := by
  rfl

/-- Bateman's factorially normalized Mittag–Leffler polynomial $M_n(X) = 2 n!\, g_n(X)$. -/
noncomputable def batemanPoly (n : ℕ) : R[X] :=
  C (2 * (Nat.factorial n : R)) * mittagLefflerPoly R n

theorem batemanPoly_def (n : ℕ) :
    batemanPoly R n = C (2 * (Nat.factorial n : R)) * mittagLefflerPoly R n := by
  rfl

private theorem constantCoeff_two_X_mul_artanh :
    PowerSeries.constantCoeff
      (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) = 0 := by
  simp

private theorem hasSubst_two_X_mul_artanh :
    PowerSeries.HasSubst (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) :=
  .of_constantCoeff_zero' (constantCoeff_two_X_mul_artanh R)

theorem mittagLefflerPoly_zero :
    mittagLefflerPoly R 0 = C (algebraMap ℚ R (1 / 2 : ℚ)) := by
  rw [mittagLefflerPoly_def, mittagLefflerGenSeries_def, PowerSeries.coeff_C_mul,
    powerSeries_coeff_subst_range (constantCoeff_two_X_mul_artanh R) (PowerSeries.exp (R[X])) 0]
  simp [PowerSeries.coeff_exp]

@[simp]
theorem mittagLefflerPoly_one : mittagLefflerPoly R 1 = X := by
  rw [mittagLefflerPoly_def, mittagLefflerGenSeries_def, PowerSeries.coeff_C_mul,
    powerSeries_coeff_subst_range (constantCoeff_two_X_mul_artanh R) (PowerSeries.exp (R[X])) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte,
    PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, pow_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_artanh, mul_one,
    Nat.factorial_one, map_one]
  rw [mul_zero, zero_add, one_mul, ← mul_assoc, ← C_mul]
  have h2 : (2 : R) = algebraMap ℚ R 2 := by rw [map_ofNat]
  rw [h2, ← map_mul]
  norm_num

@[simp]
theorem mittagLefflerPoly_two : mittagLefflerPoly R 2 = X ^ 2 := by
  rw [mittagLefflerPoly_def, mittagLefflerGenSeries_def, PowerSeries.coeff_C_mul,
    powerSeries_coeff_subst_range (constantCoeff_two_X_mul_artanh R) (PowerSeries.exp (R[X])) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : PowerSeries.coeff 0
      (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_two_X_mul_artanh R
  have hc2 : PowerSeries.coeff 2
      (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) = 0 := by
    rw [PowerSeries.coeff_C_mul]
    have h2 : PowerSeries.coeff 2 (PowerSeries.artanh (R[X])) = 0 :=
      PowerSeries.coeff_two_mul_artanh (R := R[X]) 1
    rw [h2, mul_zero]
  have hpow2 : PowerSeries.coeff 2
      ((PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) ^ 2) =
      (C (2 : R) * X) ^ 2 := by
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) *
          PowerSeries.coeff j (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X]))),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc0, hc2, mul_zero, zero_add, add_zero, PowerSeries.coeff_C_mul,
      Nat.reduceSub, PowerSeries.coeff_one_artanh, mul_one]
    ring
  simp only [pow_zero, PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte,
    PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, pow_one, hc2, mul_zero, zero_add, hpow2]
  have h12 : algebraMap ℚ (R[X]) (1 / ((2 : ℕ).factorial : ℚ)) =
      C (algebraMap ℚ R (1 / 2 : ℚ)) := by
    have hq : (1 / ((2 : ℕ).factorial : ℚ)) = (1 / 2 : ℚ) := by norm_num
    rw [hq]
    rfl
  rw [h12, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← map_mul]
  have h4 : (2 : R) ^ 2 = algebraMap ℚ R 4 := by rw [map_ofNat]; norm_num
  rw [h4, ← map_mul]
  norm_num

/-- Parity of the Mittag–Leffler polynomials: $g_n(-X) = (-1)^n g_n(X)$. -/
theorem mittagLefflerPoly_comp_neg_X (n : ℕ) :
    (mittagLefflerPoly R n).comp (-X) = (-1 : R) ^ n • mittagLefflerPoly R n := by
  let φ : R[X] →+* R[X] := eval₂RingHom C (-X)
  have harg :
      PowerSeries.map φ (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) =
        PowerSeries.rescale (-1 : R[X])
          (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_artanh]
    rcases Nat.even_or_odd k with he | ho
    · simp [Nat.not_odd_iff_even.mpr he]
    · rw [ite_eq_left ho, Odd.neg_pow ho]
      have hrat : φ (algebraMap ℚ (R[X]) (1 / (k : ℚ))) =
          algebraMap ℚ (R[X]) (1 / (k : ℚ)) :=
        ringHom_map_rat_algebraMap φ _
      have h2x : φ (C (2 : R) * X) = -(C (2 : R) * X) := by
        simp [φ]
      rw [map_mul, h2x, hrat]
      ring
  have hc_arg : PowerSeries.constantCoeff
      (PowerSeries.rescale (-1 : R[X])
        (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X]))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_two_X_mul_artanh]
  have hmap :
      PowerSeries.map φ (mittagLefflerGenSeries R) =
        PowerSeries.rescale (-1 : R[X]) (mittagLefflerGenSeries R) := by
    rw [mittagLefflerGenSeries_def, map_mul]
    have h1 : PowerSeries.map φ (PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ)))) =
        PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ))) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      rcases k with _ | k
      · simp [φ]
      · simp
    have hexp_map : PowerSeries.map φ (PowerSeries.exp (R[X])) = PowerSeries.exp (R[X]) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      exact ringHom_map_rat_algebraMap φ _
    rw [h1]
    simp only [powerSeries_map_subst_ringHom φ (constantCoeff_two_X_mul_artanh R),
      hexp_map, harg]
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
      powerSeries_coeff_subst_range (constantCoeff_two_X_mul_artanh R) (PowerSeries.exp (R[X])) k,
      powerSeries_coeff_subst_range hc_arg (PowerSeries.exp (R[X])) k,
      Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← map_pow (PowerSeries.rescale (-1 : R[X])), PowerSeries.coeff_rescale]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hmap
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale] at hcoeff
  change φ (mittagLefflerPoly R n) = (-1 : R[X]) ^ n * mittagLefflerPoly R n at hcoeff
  have hcomp : (mittagLefflerPoly R n).comp (-X) = φ (mittagLefflerPoly R n) := rfl
  have hm : (-1 : R[X]) ^ n = C ((-1 : R) ^ n) := by simp
  rw [hcomp, hcoeff, hm, C_mul']

theorem eval_neg_mittagLefflerPoly (n : ℕ) (x : R) :
    eval (-x) (mittagLefflerPoly R n) = (-1 : R) ^ n * eval x (mittagLefflerPoly R n) := by
  have h := congrArg (eval x) (mittagLefflerPoly_comp_neg_X R n)
  simpa [eval_comp] using h

/-- For every $n \ge 1$, the constant term of $g_n(X)$ vanishes: $g_n(0) = 0$. -/
theorem mittagLefflerPoly_eval_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    eval 0 (mittagLefflerPoly R n) = 0 := by
  let ev0 : R[X] →+* R := evalRingHom 0
  have harg :
      PowerSeries.map ev0 (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) = 0 := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, map_mul]
    simp [ev0]
  have hmap : PowerSeries.map ev0 (mittagLefflerGenSeries R) =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) := by
    rw [mittagLefflerGenSeries_def, map_mul]
    have hc : PowerSeries.map ev0 (PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ)))) =
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      rcases k with _ | k
      · simp [ev0]
      · simp
    have hsubst0 :
        (PowerSeries.map ev0 (PowerSeries.exp (R[X]))).subst (0 : R⟦X⟧) = 1 := by
      apply PowerSeries.ext
      intro k
      rw [powerSeries_coeff_subst_range (by simp) _ k]
      rcases k with _ | k
      · simp [ev0, PowerSeries.coeff_exp]
      · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rcases d with _ | d <;> simp
    rw [hc, powerSeries_map_subst_ringHom ev0 (constantCoeff_two_X_mul_artanh R),
      harg, hsubst0, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff n) hmap
  rw [PowerSeries.coeff_map, ← mittagLefflerPoly_def, PowerSeries.coeff_C,
    ite_eq_right (Nat.ne_of_gt hn)] at hcoeff
  simpa [ev0] using hcoeff

/-- Unit-point normalization: for every $n \ge 1$, $g_n(1) = 1$. -/
theorem mittagLefflerPoly_eval_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    eval 1 (mittagLefflerPoly R n) = 1 := by
  let ev1 : R[X] →+* R := evalRingHom 1
  have harg : PowerSeries.map ev1 (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) =
      (2 : R) • PowerSeries.artanh R := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_artanh,
      map_smul, PowerSeries.coeff_artanh]
    rcases Nat.even_or_odd k with he | ho
    · simp [Nat.not_odd_iff_even.mpr he]
    · rw [ite_eq_left ho, map_mul, ringHom_map_rat_algebraMap ev1]
      have h2 : ev1 (C (2 : R) * X) = 2 := by simp [ev1]
      rw [h2]
      simp [ho]
  have hexp_artanh :
      (1 - (PowerSeries.X : R⟦X⟧)) *
          ((PowerSeries.exp R).subst ((2 : R) • PowerSeries.artanh R)) =
        (1 + (PowerSeries.X : R⟦X⟧)) := by
    have hsub : PowerSeries.HasSubst ((2 : R) • PowerSeries.artanh R) :=
      .of_constantCoeff_zero' (by simp)
    let E : R⟦X⟧ := (PowerSeries.exp R).subst ((2 : R) • PowerSeries.artanh R)
    have hE0 : PowerSeries.coeff 0 E = 1 := by
      rw [powerSeries_coeff_subst_range (by simp) (PowerSeries.exp R) 0]
      simp [PowerSeries.coeff_exp]
    have hdE : d⁄dX E = ((2 : R) • d⁄dX (PowerSeries.artanh R)) * E := by
      rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp,
        Derivation.map_smul, mul_comm]
    have hdiff : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX E = (2 : R) • E := by
      calc
        (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX E
          = ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
              ((2 : R) • d⁄dX (PowerSeries.artanh R))) * E := by
              rw [hdE, mul_assoc]
        _ = ((2 : R) • ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
              d⁄dX (PowerSeries.artanh R))) * E := by
              rw [mul_smul_comm]
        _ = (2 : R) • E := by
              rw [PowerSeries.one_sub_X_sq_mul_derivative_artanh, smul_mul_assoc, one_mul]
    let D : R⟦X⟧ := (1 - (PowerSeries.X : R⟦X⟧)) * E - (1 + (PowerSeries.X : R⟦X⟧))
    have hD0 : PowerSeries.coeff 0 D = 0 := by
      dsimp [D]
      rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
        map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hE0]
      simp
    have hD_ode : (1 + (PowerSeries.X : R⟦X⟧)) * d⁄dX D = D := by
      have hdD : d⁄dX D = -E + (1 - (PowerSeries.X : R⟦X⟧)) * d⁄dX E - 1 := by
        dsimp [D]
        rw [map_sub, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
          PowerSeries.derivative_X, zero_sub, map_add, Derivation.map_one_eq_zero,
          PowerSeries.derivative_X, zero_add]
        ring
      calc
        (1 + (PowerSeries.X : R⟦X⟧)) * d⁄dX D
          = -(1 + (PowerSeries.X : R⟦X⟧)) * E +
              (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * d⁄dX E - (1 + (PowerSeries.X : R⟦X⟧)) := by
              rw [hdD]
              ring
        _ = -(1 + (PowerSeries.X : R⟦X⟧)) * E + (2 : R) • E - (1 + (PowerSeries.X : R⟦X⟧)) := by
              rw [hdiff]
        _ = D := by
              dsimp [D]
              rw [two_smul]
              ring
    have hD_zero : D = 0 := by
      apply PowerSeries.ext
      intro k
      induction k with
      | zero =>
          rw [map_zero]
          exact hD0
      | succ k ih =>
          have hc := congrArg (PowerSeries.coeff k) hD_ode
          rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative] at hc
          rcases k with _ | m
          · rw [PowerSeries.coeff_zero_X_mul, add_zero] at hc
            rw [map_zero]
            simpa [PowerSeries.coeff_zero_eq_constantCoeff, hD0] using hc
          · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ih,
              map_zero, zero_mul, add_zero] at hc
            rw [map_zero]
            have hcast : ((m + 1 : ℕ) : R) + 1 = algebraMap ℚ R (2 + (m : ℚ)) := by
              simp [Nat.cast_add, map_ofNat]
              ring
            rw [hcast] at hc
            have hmul := congrArg (· * algebraMap ℚ R (1 / (2 + (m : ℚ)))) hc
            rw [zero_mul, mul_assoc, ← map_mul, mul_one_div_cancel (by positivity),
              map_one, mul_one] at hmul
            exact hmul
    exact sub_eq_zero.mp hD_zero
  have hmap : PowerSeries.map ev1 (mittagLefflerGenSeries R) =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
        (PowerSeries.exp R).subst ((2 : R) • PowerSeries.artanh R) := by
    rw [mittagLefflerGenSeries_def, map_mul]
    have hc : PowerSeries.map ev1 (PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ)))) =
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      rcases k with _ | k
      · simp [ev1]
      · simp
    have hexp_map : PowerSeries.map ev1 (PowerSeries.exp (R[X])) = PowerSeries.exp R := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      exact ringHom_map_rat_algebraMap ev1 _
    rw [hc]
    simp only [powerSeries_map_subst_ringHom ev1 (constantCoeff_two_X_mul_artanh R),
      hexp_map, harg]
  have hmul_map : (1 - (PowerSeries.X : R⟦X⟧)) * PowerSeries.map ev1 (mittagLefflerGenSeries R) =
      PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (1 + (PowerSeries.X : R⟦X⟧)) := by
    rw [hmap]
    calc
      (1 - (PowerSeries.X : R⟦X⟧)) * (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
          ((PowerSeries.exp R).subst ((2 : R) • PowerSeries.artanh R)))
        = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
            ((1 - (PowerSeries.X : R⟦X⟧)) *
              ((PowerSeries.exp R).subst ((2 : R) • PowerSeries.artanh R))) := by
            ring
      _ = PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * (1 + (PowerSeries.X : R⟦X⟧)) := by
            rw [hexp_artanh]
  have hstep : ∀ m : ℕ, eval 1 (mittagLefflerPoly R (m + 1)) = 1 := by
    intro m
    induction m with
    | zero =>
        have hcoeff := congrArg (PowerSeries.coeff 1) hmul_map
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
          PowerSeries.coeff_map, ← mittagLefflerPoly_def, ← mittagLefflerPoly_def,
          PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X] at hcoeff
        simp only [ev1, coe_evalRingHom, mittagLefflerPoly_zero, eval_C, zero_add,
          Nat.succ_ne_zero, ↓reduceIte, mul_one] at hcoeff
        have hhalf : algebraMap ℚ R (1 / 2 : ℚ) + algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
          rw [← map_add]
          norm_num
        linear_combination hcoeff + hhalf
    | succ m' ih =>
        have hcoeff := congrArg (PowerSeries.coeff (m' + 2)) hmul_map
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
          PowerSeries.coeff_map, ← mittagLefflerPoly_def, ← mittagLefflerPoly_def,
          PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X] at hcoeff
        have hne1 : m' + 2 ≠ 1 := by omega
        simp only [ev1, coe_evalRingHom, ih, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          ↓reduceIte, zero_add, hne1, mul_zero] at hcoeff
        exact sub_eq_zero.mp hcoeff
  rcases n with _ | m
  · omega
  · exact hstep m

/-- Parity of Bateman's polynomials: $M_n(-X) = (-1)^n M_n(X)$. -/
theorem batemanPoly_comp_neg_X (n : ℕ) :
    (batemanPoly R n).comp (-X) = (-1 : R) ^ n • batemanPoly R n := by
  rw [batemanPoly_def, mul_comp, C_comp, mittagLefflerPoly_comp_neg_X]
  ext k
  simp [smul_eq_mul]

theorem map_mittagLefflerPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) :
    (mittagLefflerPoly R n).map f = mittagLefflerPoly S n := by
  let fP : R[X] →+* S[X] := mapRingHom f
  have harg : PowerSeries.map fP (PowerSeries.C (C (2 : R) * X) * PowerSeries.artanh (R[X])) =
      PowerSeries.C (C (2 : S) * X) * PowerSeries.artanh (S[X]) := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_artanh, PowerSeries.coeff_artanh]
    rcases Nat.even_or_odd k with he | ho
    · simp [Nat.not_odd_iff_even.mpr he]
    · rw [ite_eq_left ho, map_mul, ringHom_map_rat_algebraMap fP]
      have h2x : fP (C (2 : R) * X) = C (2 : S) * X := by simp [fP, map_ofNat]
      rw [h2x]
      simp [ho]
  have hmap : PowerSeries.map fP (mittagLefflerGenSeries R) = mittagLefflerGenSeries S := by
    rw [mittagLefflerGenSeries_def, mittagLefflerGenSeries_def, map_mul]
    have hc : PowerSeries.map fP (PowerSeries.C (C (algebraMap ℚ R (1 / 2 : ℚ)))) =
        PowerSeries.C (C (algebraMap ℚ S (1 / 2 : ℚ))) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map]
      rcases k with _ | k
      · have h0 : fP (C (algebraMap ℚ R (1 / 2 : ℚ))) = C (algebraMap ℚ S (1 / 2 : ℚ)) := by
          simpa [fP] using ringHom_map_rat_algebraMap fP (1 / 2 : ℚ)
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, h0]
      · simp
    have hexp : PowerSeries.map fP (PowerSeries.exp (R[X])) = PowerSeries.exp (S[X]) := by
      apply PowerSeries.ext
      intro k
      rw [PowerSeries.coeff_map, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      exact ringHom_map_rat_algebraMap fP _
    rw [hc]
    simp only [powerSeries_map_subst_ringHom fP (constantCoeff_two_X_mul_artanh R),
      hexp, harg]
  have hcoeff := congrArg (PowerSeries.coeff n) hmap
  rw [PowerSeries.coeff_map, ← mittagLefflerPoly_def, ← mittagLefflerPoly_def] at hcoeff
  simpa [fP] using hcoeff

end MittagLeffler

end Polynomial

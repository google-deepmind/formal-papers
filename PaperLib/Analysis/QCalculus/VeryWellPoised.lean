module

public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Integer-Indexed $q$-Pochhammer Symbols and Non-Terminating Very-Well-Poised ${}_6\phi_5$ Series

Layer 3 development of the integer-indexed $q$-Pochhammer symbol $(a; q)_n$ for $n \in \mathbb{Z}$,
the very-well-poised numerator factor $\frac{1 - a q^{2k}}{1 - a} (a; q)_k$, and Gasper--Rahman's
non-terminating very-well-poised ${}_6\phi_5$ summation theorem (II.20) together with its
denominator-cleared analytic form, square-root parameterization, and confluent $c = d \to \infty$
limit over complete normed fields and $\mathbb{C}$.

## Main declarations

* Integer-indexed $q$-Pochhammer symbol: `QCalculus.qPochhammerInt`,
  `QCalculus.qPochhammerInt_def`, `QCalculus.qPochhammerInt_zero_left`,
  `QCalculus.qPochhammerInt_zero`, `QCalculus.qPochhammerInt_zero_right`,
  `QCalculus.qPochhammerInt_natCast`, `QCalculus.qPochhammerInt_neg_natCast`,
  `QCalculus.qPochhammerInt_neg_natCast_eq_div`, `QCalculus.qPochhammerInt_add`,
  `QCalculus.qPochhammerInt_add_natCast`, `QCalculus.qPochhammerInt_ne_zero`.
* Very-well-poised factor: `QCalculus.veryWellPoisedFactor`,
  `QCalculus.veryWellPoisedFactor_def`, `QCalculus.veryWellPoisedFactor_zero`,
  `QCalculus.veryWellPoisedFactor_succ`, `QCalculus.one_sub_mul_veryWellPoisedFactor`,
  `QCalculus.veryWellPoisedFactor_eq_div`, `QCalculus.veryWellPoisedFactor_eq_sq_quot`,
  `QCalculus.norm_veryWellPoisedFactor_le`.
* Non-terminating very-well-poised ${}_6\phi_5$ summation:
  `QCalculus.summable_norm_sixPhiFive_mul_qPochhammerInf`,
  `QCalculus.tsum_sixPhiFive_mul_qPochhammerInf`, `QCalculus.tsum_sixPhiFive_vwp`,
  `QCalculus.tsum_sixPhiFive`, `QCalculus.tsum_sixPhiFive_cpow`.
* Confluent $c = d \to \infty$ specialization: `QCalculus.summable_norm_sixPhiFiveConfluent`,
  `QCalculus.tsum_sixPhiFiveConfluent_mul_qPochhammerInf`, `QCalculus.tsum_sixPhiFiveConfluent`.
* Non-vacuity and sharpness witnesses: `QCalculus.qPochhammerInt_neg_one_witness`,
  `QCalculus.tsum_sixPhiFive_witness`, `QCalculus.tsum_sixPhiFiveConfluent_witness`,
  `QCalculus.not_summable_sixPhiFive_at_one`.

## References

* Jun-Ming Zhu, *A new semi-finite form of the quintuple product identity*, arXiv:2107.11495
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Integer-indexed $q$-Pochhammer symbol -/

section QPochhammerInt

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The integer-indexed $q$-Pochhammer symbol $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ for
$n \in \mathbb{Z}$ over a normed field `𝕜`. -/
noncomputable def qPochhammerInt (a q : 𝕜) (n : ℤ) : 𝕜 :=
  TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q

/-- Defining quotient formula for `QCalculus.qPochhammerInt`. -/
theorem qPochhammerInt_def (a q : 𝕜) (n : ℤ) :
    qPochhammerInt a q n = TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  rfl

@[simp, grind =]
theorem qPochhammerInt_zero_left (q : 𝕜) (n : ℤ) : qPochhammerInt 0 q n = 1 := by
  simp [qPochhammerInt_def]

@[simp, grind =]
theorem qPochhammerInt_zero {a q : 𝕜} (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    qPochhammerInt a q 0 = 1 := by
  rw [qPochhammerInt_def, zpow_zero, mul_one, div_self ha]

/-- At base $q = 0$ and nonzero $n \in \mathbb{Z}$, $(a; 0)_n = 1 - a$. -/
theorem qPochhammerInt_zero_right (a : 𝕜) {n : ℤ} (hn : n ≠ 0) :
    qPochhammerInt a 0 n = 1 - a := by
  rw [qPochhammerInt_def, zero_zpow n hn, mul_zero, TauCeti.qPochhammerInf_zero_right,
    TauCeti.qPochhammerInf_zero_left, div_one]

/-- Nonvanishing of $(a; q)_n$ when both $(a; q)_\infty$ and $(a q^n; q)_\infty$ are nonzero. -/
theorem qPochhammerInt_ne_zero {a q : 𝕜} {n : ℤ} (ha : TauCeti.qPochhammerInf a q ≠ 0)
    (han : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    qPochhammerInt a q n ≠ 0 :=
  div_ne_zero ha han

section Complete

variable [CompleteSpace 𝕜]

/-- At a nonnegative integer $m \in \mathbb{N}$, `QCalculus.qPochhammerInt a q m` reduces to
`TauCeti.qPochhammer a q m` when $\lVert q \rVert < 1$ and $(a q^m; q)_\infty \ne 0$. -/
@[simp, grind =]
theorem qPochhammerInt_natCast {a q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ}
    (hm : TauCeti.qPochhammerInf (a * q ^ m) q ≠ 0) :
    qPochhammerInt a q (m : ℤ) = TauCeti.qPochhammer a q m := by
  rw [qPochhammerInt_def, zpow_natCast, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m,
    mul_div_cancel_right₀ _ hm]

/-- At a negative integer $-m$ ($m \in \mathbb{N}$),
$(a; q)_{-m} = (a q^{-m}; q)_m^{-1}$ when $\lVert q \rVert < 1$, $q \ne 0$, and
$(a q^{-m}; q)_\infty \ne 0$. -/
theorem qPochhammerInt_neg_natCast {a q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {m : ℕ}
    (ham : TauCeti.qPochhammerInf (a * q ^ (-(m : ℤ))) q ≠ 0) :
    qPochhammerInt a q (-(m : ℤ)) =
      (TauCeti.qPochhammer (a * q ^ (-(m : ℤ))) q m)⁻¹ := by
  have hshift : a * q ^ (-(m : ℤ)) * q ^ m = a := by
    rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q ^ (-(m : ℤ))) m
  rw [hshift] at hfac
  rw [qPochhammerInt_def, hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ ham), right_ne_zero_of_mul (hfac ▸ ham)]

/-- Reciprocal formula at negative integers $(a; q)_{-m} = (-1)^m q^{\binom{m+1}{2}} a^{-m} /
(q / a; q)_m$ when $\lVert q \rVert < 1$, $q \ne 0$, $a \ne 0$, and $(a q^{-m}; q)_\infty \ne 0$. -/
theorem qPochhammerInt_neg_natCast_eq_div {a q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : a ≠ 0)
    {m : ℕ} (ham : TauCeti.qPochhammerInf (a * q ^ (-(m : ℤ))) q ≠ 0) :
    qPochhammerInt a q (-(m : ℤ)) =
      (-1 : 𝕜) ^ m * q ^ ((m + 1).choose 2) * (a ^ m)⁻¹ / TauCeti.qPochhammer (q / a) q m := by
  rw [qPochhammerInt_neg_natCast hq hq0 ham, zpow_neg, zpow_natCast,
    qPochhammer_mul_inv_pow_eq hq0 ha0 m]
  have hsgn : ((-1 : 𝕜) ^ m)⁻¹ = (-1 : 𝕜) ^ m :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
  rw [mul_inv, mul_inv, mul_inv, hsgn, inv_inv, div_eq_mul_inv]
  ring

/-- Shifting a nonnegative integer offset out of an integer-indexed $q$-Pochhammer symbol:
$(a; q)_{k + n} = (a; q)_k (a q^k; q)_n$ for $k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem qPochhammerInt_add_natCast {a q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) (n : ℕ)
    (hk : TauCeti.qPochhammerInf (a * q ^ k) q ≠ 0) :
    qPochhammerInt a q (k + n) =
      qPochhammerInt a q k * TauCeti.qPochhammer (a * q ^ k) q n := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q ^ k) n
  have hkn : TauCeti.qPochhammerInf (a * q ^ k * q ^ n) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hk)
  rw [qPochhammerInt_def, qPochhammerInt_def, zpow_add₀ hq0, zpow_natCast, ← mul_assoc, hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ hk), hkn]

end Complete

/-- Additive shift identity $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ for $m, n \in \mathbb{Z}$,
$q \ne 0$, and $(a q^m; q)_\infty \ne 0$. -/
theorem qPochhammerInt_add {a q : 𝕜} (hq0 : q ≠ 0) (m n : ℤ)
    (hm : TauCeti.qPochhammerInf (a * q ^ m) q ≠ 0) :
    qPochhammerInt a q (m + n) =
      qPochhammerInt a q m * qPochhammerInt (a * q ^ m) q n := by
  rw [qPochhammerInt_def, qPochhammerInt_def, qPochhammerInt_def,
    zpow_add₀ hq0 m n, ← mul_assoc, div_mul_div_cancel₀ hm]

end QPochhammerInt

/-! ### Very-well-poised numerator factor -/

section VeryWellPoisedFactor

section CommRing

variable {R : Type*} [CommRing R]

/-- Very-well-poised numerator factor representing
$\frac{1 - a q^{2k}}{1 - a} (a; q)_k = (1 - a q^{2k}) (a q; q)_{k-1}$ for $k \ge 1$ and $1$ for
$k = 0$, avoiding division by $1 - a$. -/
def veryWellPoisedFactor (a q : R) (k : ℕ) : R :=
  if k = 0 then 1 else (1 - a * q ^ (2 * k)) * TauCeti.qPochhammer (a * q) q (k - 1)

theorem veryWellPoisedFactor_def (a q : R) (k : ℕ) :
    veryWellPoisedFactor a q k =
      if k = 0 then 1 else (1 - a * q ^ (2 * k)) * TauCeti.qPochhammer (a * q) q (k - 1) :=
  rfl

@[simp, grind =]
theorem veryWellPoisedFactor_zero (a q : R) : veryWellPoisedFactor a q 0 = 1 := rfl

@[simp, grind =]
theorem veryWellPoisedFactor_succ (a q : R) (k : ℕ) :
    veryWellPoisedFactor a q (k + 1) =
      (1 - a * q ^ (2 * (k + 1))) * TauCeti.qPochhammer (a * q) q k := by
  simp [veryWellPoisedFactor_def]

/-- Unconditional product identity
$(1 - a) \cdot \mathrm{veryWellPoisedFactor}(a, q, k) = (1 - a q^{2k}) (a; q)_k$. -/
theorem one_sub_mul_veryWellPoisedFactor (a q : R) (k : ℕ) :
    (1 - a) * veryWellPoisedFactor a q k =
      (1 - a * q ^ (2 * k)) * TauCeti.qPochhammer a q k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [veryWellPoisedFactor_succ, TauCeti.qPochhammer_succ' a q k]
    ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Quotient representation $\mathrm{veryWellPoisedFactor}(a, q, k) =
\frac{1 - a q^{2k}}{1 - a} (a; q)_k$ for $a \ne 1$. -/
theorem veryWellPoisedFactor_eq_div {a : K} (ha : a ≠ 1) (q : K) (k : ℕ) :
    veryWellPoisedFactor a q k =
      ((1 - a * q ^ (2 * k)) / (1 - a)) * TauCeti.qPochhammer a q k := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  rw [div_mul_eq_mul_div, ← one_sub_mul_veryWellPoisedFactor a q k, mul_div_cancel_left₀ _ h1a]

/-- Identification with the classical ${}_6\phi_5$ very-well-poised quotient: whenever $u^2 = a$ and
$(u; q)_k (-u; q)_k \ne 0$,
$\frac{(a, q u, -q u; q)_k}{(u, -u; q)_k} = \mathrm{veryWellPoisedFactor}(a, q, k)$. -/
theorem veryWellPoisedFactor_eq_sq_quot {a q u : K} (hu : u ^ 2 = a) (k : ℕ)
    (hu1 : TauCeti.qPochhammer u q k ≠ 0) (hu2 : TauCeti.qPochhammer (-u) q k ≠ 0) :
    TauCeti.qPochhammer a q k * TauCeti.qPochhammer (q * u) q k *
        TauCeti.qPochhammer (-q * u) q k /
        (TauCeti.qPochhammer u q k * TauCeti.qPochhammer (-u) q k) =
      veryWellPoisedFactor a q k := by
  cases k with
  | zero => simp
  | succ k =>
    subst hu
    have hu_left : TauCeti.qPochhammer u q (k + 1) = (1 - u) * TauCeti.qPochhammer (u * q) q k :=
      TauCeti.qPochhammer_succ' u q k
    have hnu_left : TauCeti.qPochhammer (-u) q (k + 1) =
        (1 + u) * TauCeti.qPochhammer (-u * q) q k := by
      rw [TauCeti.qPochhammer_succ' (-u) q k, sub_neg_eq_add]
    have h1u : 1 - u ≠ 0 := left_ne_zero_of_mul (hu_left ▸ hu1)
    have h1nu : 1 + u ≠ 0 := left_ne_zero_of_mul (hnu_left ▸ hu2)
    have h1a : 1 - u ^ 2 ≠ 0 := by
      rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
      exact mul_ne_zero h1u h1nu
    have hp1 : (1 - u) * TauCeti.qPochhammer (q * u) q (k + 1) =
        TauCeti.qPochhammer u q (k + 1) * (1 - u * q ^ (k + 1)) := by
      rw [hu_left, mul_comm q u, TauCeti.qPochhammer_succ (u * q) q k, pow_succ']; ring
    have hp2 : (1 + u) * TauCeti.qPochhammer (-q * u) q (k + 1) =
        TauCeti.qPochhammer (-u) q (k + 1) * (1 + u * q ^ (k + 1)) := by
      rw [hnu_left, show -q * u = -u * q by ring, TauCeti.qPochhammer_succ (-u * q) q k]
      ring
    have hfac : (1 - u * q ^ (k + 1)) * (1 + u * q ^ (k + 1)) =
        1 - u ^ 2 * q ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (k + 1) * 2 by omega, pow_mul]; ring
    rw [div_eq_iff (mul_ne_zero hu1 hu2)]
    apply mul_left_cancel₀ h1a
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
    calc ((1 - u) * (1 + u)) * (TauCeti.qPochhammer (u ^ 2) q (k + 1) *
            TauCeti.qPochhammer (q * u) q (k + 1) * TauCeti.qPochhammer (-q * u) q (k + 1))
        = TauCeti.qPochhammer (u ^ 2) q (k + 1) *
            ((1 - u) * TauCeti.qPochhammer (q * u) q (k + 1)) *
            ((1 + u) * TauCeti.qPochhammer (-q * u) q (k + 1)) := by ring
      _ = TauCeti.qPochhammer (u ^ 2) q (k + 1) *
            (TauCeti.qPochhammer u q (k + 1) * (1 - u * q ^ (k + 1))) *
            (TauCeti.qPochhammer (-u) q (k + 1) * (1 + u * q ^ (k + 1))) := by rw [hp1, hp2]
      _ = ((1 - u ^ 2 * q ^ (2 * (k + 1))) * TauCeti.qPochhammer (u ^ 2) q (k + 1)) *
            (TauCeti.qPochhammer u q (k + 1) * TauCeti.qPochhammer (-u) q (k + 1)) := by
            rw [← hfac]; ring
      _ = ((1 - u ^ 2) * veryWellPoisedFactor (u ^ 2) q (k + 1)) *
            (TauCeti.qPochhammer u q (k + 1) * TauCeti.qPochhammer (-u) q (k + 1)) := by
            rw [one_sub_mul_veryWellPoisedFactor]
      _ = ((1 - u) * (1 + u)) * (veryWellPoisedFactor (u ^ 2) q (k + 1) *
            (TauCeti.qPochhammer u q (k + 1) * TauCeti.qPochhammer (-u) q (k + 1))) := by ring

end Field

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Uniform exponential norm bound on `veryWellPoisedFactor a q k` when $\lVert q \rVert < 1$:
$\lVert \mathrm{veryWellPoisedFactor}(a, q, k) \rVert \le (1 + \lVert a \rVert) \exp(\lVert a \rVert
/ (1 - \lVert q \rVert))$. -/
theorem norm_veryWellPoisedFactor_le (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖veryWellPoisedFactor a q k‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  cases k with
  | zero =>
    rw [veryWellPoisedFactor_zero, norm_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg a])
      (Real.one_le_exp (div_nonneg (norm_nonneg a) (sub_pos.mpr hq).le))
  | succ k =>
    rw [veryWellPoisedFactor_succ, norm_mul]
    have h1 : ‖1 - a * q ^ (2 * (k + 1))‖ ≤ 1 + ‖a‖ := by
      refine (norm_sub_le 1 (a * q ^ (2 * (k + 1)))).trans ?_
      rw [norm_one, norm_mul, norm_pow]
      have hqpow : ‖a‖ * ‖q‖ ^ (2 * (k + 1)) ≤ ‖a‖ :=
        mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)
      linarith
    have h2 : ‖TauCeti.qPochhammer (a * q) q k‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
      refine (norm_qPochhammer_le_exp (a * q) hq k).trans (Real.exp_le_exp.mpr ?_)
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq).le
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg a) hq.le
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

end NormedField

end VeryWellPoisedFactor

/-! ### Non-terminating very-well-poised ${}_6\phi_5$ summation (Gasper--Rahman (II.20)) -/

section SixPhiFive

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_one_sub_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) :
    ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
  (norm_sub_le (1 : 𝕜) (a * q ^ n)).trans (by rw [norm_one]; linarith [norm_mul_pow_le' hq a n])

private lemma norm_qPochhammerInf_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ n) q‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1 := norm_one_sub_mul_pow_le' hq a n
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (norm_mul_pow_le' hq a n))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_qPochhammer_mul_pow_le' {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (N n : ℕ) :
    ‖TauCeti.qPochhammer (a * q ^ N) q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
  (norm_qPochhammer_le_exp (a * q ^ N) hq n).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (norm_mul_pow_le' hq a N) (sub_pos.mpr hq).le))

private lemma tendsto_qPochhammer_mul_pow_one' (b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (b * q ^ N) q n) Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ b * q ^ N) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := b)).mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have h := tendsto_finsetProd (Finset.range n) fun k _ ↦ by
    simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (harg.mul_const (q ^ k))
  rw [Finset.prod_const_one] at h
  simpa only [TauCeti.qPochhammer_def] using h

private lemma tendsto_veryWellPoisedFactor_mul_pow_one (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ veryWellPoisedFactor (a * q ^ N) q k) Filter.atTop (nhds 1) := by
  cases k with
  | zero => simp [veryWellPoisedFactor_zero]
  | succ k =>
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 - a * q ^ N * q ^ (2 * (k + 1))) Filter.atTop
        (nhds 1) := by
      have harg : Filter.Tendsto (fun N : ℕ ↦ a * q ^ N * q ^ (2 * (k + 1))) Filter.atTop
          (nhds 0) := by
        have hq0 := ((tendsto_const_nhds (x := a)).mul
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)).mul_const (q ^ (2 * (k + 1)))
        simpa using hq0
      simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub harg
    have h2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (a * q * q ^ N) q k) Filter.atTop
        (nhds 1) := tendsto_qPochhammer_mul_pow_one' (a * q) hq k
    simpa only [veryWellPoisedFactor_succ, mul_one, mul_assoc] using
      h1.mul (h2.congr fun N ↦ by ring_nf)

private lemma summable_norm_pow_choose_two_mul_pow' {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖q‖ ^ ((k + 1).choose 2) * ‖z‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc ‖q‖ ^ (k.choose 2) * ‖q‖ ^ k * (‖z‖ ^ k * ‖z‖)
      = (‖q‖ ^ k * ‖z‖) * (‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

variable [CompleteSpace 𝕜]

private lemma norm_inv_qPochhammer_self_le' {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hq_ne)
  have hqk1 : TauCeti.qPochhammerInf (q * q ^ k) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hq_ne)
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q := by
    rw [hfac]; field_simp [hqk, hqk1]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := norm_qPochhammerInf_mul_pow_le' hq q k
  have h2 : 1 + ‖q‖ ≤ 2 := by linarith
  exact h1.trans (by gcongr)

private noncomputable def sixPhiFiveTerm (a b c d q : 𝕜) (k : ℕ) : 𝕜 :=
  veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k * TauCeti.qPochhammer c q k *
    TauCeti.qPochhammer d q k *
    TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
    TauCeti.qPochhammerInf (a * q / c * q ^ k) q *
    TauCeti.qPochhammerInf (a * q / d * q ^ k) q / TauCeti.qPochhammer q q k *
    (q * a / (b * c * d)) ^ k

private noncomputable def sixPhiFiveAux (a b c d q : 𝕜) (k : ℕ) : 𝕜 :=
  TauCeti.qPochhammer (a * q) q k * TauCeti.qPochhammer (b * q) q k *
    TauCeti.qPochhammer c q (k + 1) * TauCeti.qPochhammer d q (k + 1) *
    TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
    TauCeti.qPochhammerInf (a * q / c * q ^ (k + 1)) q *
    TauCeti.qPochhammerInf (a * q / d * q ^ (k + 1)) q / TauCeti.qPochhammer q q k *
    (q * a / (c * d)) * (q * a / (b * c * d)) ^ k

/-- Absolute summability of the denominator-cleared very-well-poised ${}_6\phi_5$ series for
$\lVert q \rVert < 1$ and $\lVert q a / (b c d) \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_norm_sixPhiFive_mul_qPochhammerInf (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖q * a / (b * c * d)‖ < 1) :
    Summable fun k : ℕ ↦
      ‖veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k * TauCeti.qPochhammer c q k *
        TauCeti.qPochhammer d q k *
        TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
        TauCeti.qPochhammerInf (a * q / c * q ^ k) q *
        TauCeti.qPochhammerInf (a * q / d * q ^ k) q / TauCeti.qPochhammer q q k *
        (q * a / (b * c * d)) ^ k‖ := by
  let B : ℝ := ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖))) *
    Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) * Real.exp (‖d‖ / (1 - ‖q‖)) *
    ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
    ((1 + ‖a * q / c‖) * Real.exp (‖a * q / c‖ / (1 - ‖q‖))) *
    ((1 + ‖a * q / d‖) * Real.exp (‖a * q / d‖ / (1 - ‖q‖))) *
    (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left B)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow]
  have h1 := norm_veryWellPoisedFactor_le a hq k
  have h2 := norm_qPochhammer_le_exp b hq k
  have h3 := norm_qPochhammer_le_exp c hq k
  have h4 := norm_qPochhammer_le_exp d hq k
  have h5 := norm_qPochhammerInf_mul_pow_le' hq (a * q / b) k
  have h6 := norm_qPochhammerInf_mul_pow_le' hq (a * q / c) k
  have h7 := norm_qPochhammerInf_mul_pow_le' hq (a * q / d) k
  have h8 := norm_inv_qPochhammer_self_le' hq k
  dsimp only [B]; gcongr

private lemma sixPhiFive_zero_telescope (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    sixPhiFiveTerm a b c d q 0 -
        (1 - a * q) * (1 - a * q / (c * d)) * sixPhiFiveTerm (a * q) (b * q) c d q 0 =
      sixPhiFiveAux a b c d q 0 := by
  dsimp only [sixPhiFiveTerm, sixPhiFiveAux]
  simp only [veryWellPoisedFactor_zero, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
    pow_zero, zero_add, pow_one, mul_one, one_mul, div_one]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hb_arg : a * q * q / (b * q) = a * q / b := by field_simp [hq0]
    have hc_sh := TauCeti.qPochhammerInf_eq_mul_shift hq (a * q / c)
    have hd_sh := TauCeti.qPochhammerInf_eq_mul_shift hq (a * q / d)
    have hc_arg : a * q * q / c = a * q / c * q := by ring
    have hd_arg : a * q * q / d = a * q / d * q := by ring
    rw [hb_arg, hc_arg, hd_arg, hc_sh, hd_sh]
    have hpoly : (1 - a * q / c) * (1 - a * q / d) - (1 - a * q) * (1 - a * q / (c * d)) =
        (1 - c) * (1 - d) * (q * a / (c * d)) := by field_simp [hc, hd]; ring
    calc TauCeti.qPochhammerInf (a * q / b) q *
            ((1 - a * q / c) * TauCeti.qPochhammerInf (a * q / c * q) q) *
            ((1 - a * q / d) * TauCeti.qPochhammerInf (a * q / d * q) q) -
          (1 - a * q) * (1 - a * q / (c * d)) *
            (TauCeti.qPochhammerInf (a * q / b) q *
              TauCeti.qPochhammerInf (a * q / c * q) q *
              TauCeti.qPochhammerInf (a * q / d * q) q)
        = ((1 - a * q / c) * (1 - a * q / d) - (1 - a * q) * (1 - a * q / (c * d))) *
            (TauCeti.qPochhammerInf (a * q / b) q *
              TauCeti.qPochhammerInf (a * q / c * q) q *
              TauCeti.qPochhammerInf (a * q / d * q) q) := by ring
      _ = ((1 - c) * (1 - d) * (q * a / (c * d))) *
            (TauCeti.qPochhammerInf (a * q / b) q *
              TauCeti.qPochhammerInf (a * q / c * q) q *
              TauCeti.qPochhammerInf (a * q / d * q) q) := by rw [hpoly]
      _ = _ := by ring

omit [CompleteSpace 𝕜] in
private lemma sixPhiFive_poly_identity (a b c d q t : 𝕜) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    (1 - a * t ^ 2) * (1 - b) * (1 - a * q / c * t) * (1 - a * q / d * t) *
          (q * a / (b * c * d)) -
        (1 - a * q / (c * d)) * (1 - a * q * t ^ 2) * (1 - a * t) * (1 - b * t) *
          (q * a / (b * c * d)) =
      (1 - a * t) * (1 - b * t) * (1 - c * t) * (1 - d * t) *
          (q * a / (c * d)) * (q * a / (b * c * d)) -
        (1 - a / b * t) * (1 - a * q / c * t) * (1 - a * q / d * t) * (1 - t) *
          (q * a / (c * d)) := by
  field_simp [hb, hc, hd]; ring

private lemma sixPhiFive_succ_telescope (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (k : ℕ) :
    sixPhiFiveTerm a b c d q (k + 1) -
        (1 - a * q) * (1 - a * q / (c * d)) * sixPhiFiveTerm (a * q) (b * q) c d q (k + 1) =
      sixPhiFiveAux a b c d q (k + 1) - sixPhiFiveAux a b c d q k := by
  have hqqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have h1q : 1 - q ^ (k + 1) ≠ 0 := by
    have hqqk1 := qPochhammer_self_ne_zero_of_norm_lt_one hq (k + 1)
    rw [TauCeti.qPochhammer_succ, ← pow_succ'] at hqqk1
    exact right_ne_zero_of_mul hqqk1
  set t : 𝕜 := q ^ (k + 1)
  set PA := TauCeti.qPochhammer (a * q) q k
  set PB := TauCeti.qPochhammer (b * q) q k
  set PC := TauCeti.qPochhammer c q (k + 1)
  set PD := TauCeti.qPochhammer d q (k + 1)
  set PQ := TauCeti.qPochhammer q q k
  set IB := TauCeti.qPochhammerInf (a * q / b * t) q
  set IC := TauCeti.qPochhammerInf (a * q / c * q ^ (k + 2)) q
  set ID := TauCeti.qPochhammerInf (a * q / d * q ^ (k + 2)) q
  set X := (q * a / (b * c * d)) ^ k
  let C : 𝕜 := PA * PB * PC * PD * IB * IC * ID * X / (PQ * (1 - t))
  have hb_inf : TauCeti.qPochhammerInf (a * q / b * q ^ k) q = (1 - a / b * t) * IB := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (a * q / b * q ^ k)
    have h1 : a * q / b * q ^ k = a / b * t := by dsimp only [t]; rw [pow_succ]; ring
    have h2 : a * q / b * q ^ k * q = a * q / b * t := by dsimp only [t]; rw [pow_succ]; ring
    rw [h2] at h
    simpa only [← h1] using h
  have hc_inf : TauCeti.qPochhammerInf (a * q / c * t) q = (1 - a * q / c * t) * IC := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (a * q / c * t)
    rwa [show a * q / c * t * q = a * q / c * q ^ (k + 2) by
      dsimp only [t]; rw [pow_succ]; ring] at h
  have hd_inf : TauCeti.qPochhammerInf (a * q / d * t) q = (1 - a * q / d * t) * ID := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq (a * q / d * t)
    rwa [show a * q / d * t * q = a * q / d * q ^ (k + 2) by
      dsimp only [t]; rw [pow_succ]; ring] at h
  have hb_succ : TauCeti.qPochhammer (b * q) q (k + 1) = PB * (1 - b * t) := by
    dsimp only [PB, t]; rw [TauCeti.qPochhammer_succ (b * q) q k, pow_succ']; ring
  have h_a_shift : (1 - a * q) * TauCeti.qPochhammer (a * q * q) q k =
      (1 - a * t) * PA := by
    rw [← TauCeti.qPochhammer_succ' (a * q) q k, TauCeti.qPochhammer_succ (a * q) q k]
    dsimp only [PA, t]; rw [pow_succ']; ring
  have hp_vwp1 : veryWellPoisedFactor a q (k + 1) = (1 - a * t ^ 2) * PA := by
    rw [veryWellPoisedFactor_succ, two_mul, pow_add]; dsimp only [PA, t]; ring
  have hp_vwp2 : (1 - a * q) * veryWellPoisedFactor (a * q) q (k + 1) =
      (1 - a * q * t ^ 2) * (1 - a * t) * PA := by
    rw [veryWellPoisedFactor_succ, two_mul, pow_add]
    calc (1 - a * q) * ((1 - a * q * (q ^ (k + 1) * q ^ (k + 1))) *
            TauCeti.qPochhammer (a * q * q) q k)
        = (1 - a * q * t ^ 2) * ((1 - a * q) * TauCeti.qPochhammer (a * q * q) q k) := by
          dsimp only [t]; ring
      _ = _ := by rw [h_a_shift]; ring
  have hT1 : sixPhiFiveTerm a b c d q (k + 1) =
      C * ((1 - a * t ^ 2) * (1 - b) * (1 - a * q / c * t) * (1 - a * q / d * t) *
        (q * a / (b * c * d))) := by
    dsimp only [sixPhiFiveTerm, C]
    rw [hp_vwp1, TauCeti.qPochhammer_succ' b q k, hc_inf, hd_inf,
      TauCeti.qPochhammer_succ q q k, ← pow_succ' q k, pow_succ (q * a / (b * c * d)) k]
    ring
  have hT2 : (1 - a * q) * (1 - a * q / (c * d)) * sixPhiFiveTerm (a * q) (b * q) c d q (k + 1) =
      C * ((1 - a * q / (c * d)) * (1 - a * q * t ^ 2) * (1 - a * t) * (1 - b * t) *
        (q * a / (b * c * d))) := by
    dsimp only [sixPhiFiveTerm, C]
    have hb_arg : a * q * q / (b * q) * t = a * q / b * t := by field_simp [hb]
    have hc_arg : a * q * q / c * t = a * q / c * q ^ (k + 2) := by
      dsimp only [t]; rw [pow_succ]; ring
    have hd_arg : a * q * q / d * t = a * q / d * q ^ (k + 2) := by
      dsimp only [t]; rw [pow_succ]; ring
    have hx_arg : q * (a * q) / (b * q * c * d) = q * a / (b * c * d) := by field_simp [hb]
    change (1 - a * q) * (1 - a * q / (c * d)) *
        (veryWellPoisedFactor (a * q) q (k + 1) * TauCeti.qPochhammer (b * q) q (k + 1) *
          PC * PD * TauCeti.qPochhammerInf (a * q * q / (b * q) * t) q *
          TauCeti.qPochhammerInf (a * q * q / c * t) q *
          TauCeti.qPochhammerInf (a * q * q / d * t) q / TauCeti.qPochhammer q q (k + 1) *
          (q * (a * q) / (b * q * c * d)) ^ (k + 1)) = _
    rw [hb_arg, hc_arg, hd_arg, hx_arg, hb_succ, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
      pow_succ (q * a / (b * c * d)) k]
    calc (1 - a * q) * (1 - a * q / (c * d)) *
          (veryWellPoisedFactor (a * q) q (k + 1) * (PB * (1 - b * t)) * PC * PD * IB * IC * ID /
            (PQ * (1 - t)) * (X * (q * a / (b * c * d))))
        = ((1 - a * q) * veryWellPoisedFactor (a * q) q (k + 1)) * (1 - a * q / (c * d)) *
            (PB * (1 - b * t)) * PC * PD * IB * IC * ID / (PQ * (1 - t)) *
            (X * (q * a / (b * c * d))) := by ring
      _ = _ := by rw [hp_vwp2]; ring
  have hG1 : sixPhiFiveAux a b c d q (k + 1) =
      C * ((1 - a * t) * (1 - b * t) * (1 - c * t) * (1 - d * t) *
        (q * a / (c * d)) * (q * a / (b * c * d))) := by
    dsimp only [sixPhiFiveAux, C]
    have ha_succ : TauCeti.qPochhammer (a * q) q (k + 1) = PA * (1 - a * t) := by
      dsimp only [PA, t]; rw [TauCeti.qPochhammer_succ (a * q) q k, pow_succ']; ring
    rw [ha_succ, hb_succ, TauCeti.qPochhammer_succ c q (k + 1),
      TauCeti.qPochhammer_succ d q (k + 1), TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
      pow_succ (q * a / (b * c * d)) k]
    change PA * (1 - a * t) * (PB * (1 - b * t)) * (PC * (1 - c * t)) * (PD * (1 - d * t)) *
        IB * IC * ID / (PQ * (1 - t)) * (q * a / (c * d)) * (X * (q * a / (b * c * d))) = _
    ring
  have hG0 : sixPhiFiveAux a b c d q k =
      C * ((1 - a / b * t) * (1 - a * q / c * t) * (1 - a * q / d * t) * (1 - t) *
        (q * a / (c * d))) := by
    dsimp only [sixPhiFiveAux, C]
    change PA * PB * PC * PD * TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
        TauCeti.qPochhammerInf (a * q / c * t) q *
        TauCeti.qPochhammerInf (a * q / d * t) q / PQ * (q * a / (c * d)) * X = _
    have hpq_div (x : 𝕜) : x / PQ = x * (1 - t) / (PQ * (1 - t)) :=
      (mul_div_mul_right x PQ h1q).symm
    rw [hb_inf, hc_inf, hd_inf, hpq_div]
    ring
  rw [hT1, hT2, hG1, hG0, ← mul_sub, ← mul_sub, sixPhiFive_poly_identity a b c d q t hb hc hd]

private lemma tendsto_sixPhiFiveAux_zero (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖q * a / (b * c * d)‖ < 1) :
    Filter.Tendsto (sixPhiFiveAux a b c d q) Filter.atTop (nhds 0) := by
  let B : ℝ := Real.exp (‖a * q‖ / (1 - ‖q‖)) * Real.exp (‖b * q‖ / (1 - ‖q‖)) *
    Real.exp (‖c‖ / (1 - ‖q‖)) * Real.exp (‖d‖ / (1 - ‖q‖)) *
    ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
    ((1 + ‖a * q / c‖) * Real.exp (‖a * q / c‖ / (1 - ‖q‖))) *
    ((1 + ‖a * q / d‖) * Real.exp (‖a * q / d‖ / (1 - ‖q‖))) *
    (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖) *
    ‖q * a / (c * d)‖
  have hlim : Filter.Tendsto (fun k : ℕ ↦ B * ‖q * a / (b * c * d)‖ ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).const_mul B
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim)
  dsimp only [sixPhiFiveAux]
  rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp (a * q) hq k
  have h2 := norm_qPochhammer_le_exp (b * q) hq k
  have h3 := norm_qPochhammer_le_exp c hq (k + 1)
  have h4 := norm_qPochhammer_le_exp d hq (k + 1)
  have h5 := norm_qPochhammerInf_mul_pow_le' hq (a * q / b) k
  have h6 := norm_qPochhammerInf_mul_pow_le' hq (a * q / c) (k + 1)
  have h7 := norm_qPochhammerInf_mul_pow_le' hq (a * q / d) (k + 1)
  have h8 := norm_inv_qPochhammer_self_le' hq k
  dsimp only [B]; gcongr

private lemma sixPhiFive_step (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : ‖q * a / (b * c * d)‖ < 1) :
    (∑' k : ℕ, sixPhiFiveTerm a b c d q k) =
      (1 - a * q) * (1 - a * q / (c * d)) * ∑' k : ℕ, sixPhiFiveTerm (a * q) (b * q) c d q k := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [mul_zero, zero_div, sub_zero, one_mul]
    refine tsum_congr fun k ↦ ?_
    cases k <;> simp [sixPhiFiveTerm]
  · have hb' : b * q ≠ 0 := mul_ne_zero hb hq0
    have hx' : ‖q * (a * q) / (b * q * c * d)‖ < 1 := by
      rwa [show q * (a * q) / (b * q * c * d) = q * a / (b * c * d) by field_simp [hq0]]
    have hs1 : Summable (sixPhiFiveTerm a b c d q) :=
      (summable_norm_sixPhiFive_mul_qPochhammerInf a b c d hq hx).of_norm
    have hs2 : Summable (fun k : ℕ ↦
        (1 - a * q) * (1 - a * q / (c * d)) * sixPhiFiveTerm (a * q) (b * q) c d q k) :=
      ((summable_norm_sixPhiFive_mul_qPochhammerInf (a * q) (b * q) c d hq hx').of_norm).mul_left
        _
    let D : ℕ → 𝕜 := fun k ↦
      sixPhiFiveTerm a b c d q k -
        (1 - a * q) * (1 - a * q / (c * d)) * sixPhiFiveTerm (a * q) (b * q) c d q k
    have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), D k = sixPhiFiveAux a b c d q N := by
      intro N
      induction N with
      | zero => simpa [D] using sixPhiFive_zero_telescope a b c d hq hc hd
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show D (N + 1) = sixPhiFiveAux a b c d q (N + 1) -
          sixPhiFiveAux a b c d q N from sixPhiFive_succ_telescope a b c d hq hb hc hd N]
        ring
    have hlim_tsum : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), D k)
        Filter.atTop (nhds (∑' k : ℕ, D k)) :=
      (hs1.sub hs2).hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim_zero : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), D k)
        Filter.atTop (nhds 0) :=
      (tendsto_sixPhiFiveAux_zero a b c d hq hx).congr fun N ↦ (hsum_eq N).symm
    have hD0 : (∑' k : ℕ, D k) = 0 := tendsto_nhds_unique hlim_tsum hlim_zero
    rw [hs1.tsum_sub hs2, tsum_mul_left, sub_eq_zero] at hD0
    simpa only [sixPhiFiveTerm, mul_assoc (b * q) c d] using hD0

/-- Denominator-cleared non-terminating very-well-poised ${}_6\phi_5$ summation theorem
(Gasper--Rahman (II.20)) over any complete normed field `𝕜`: for $\lVert q \rVert < 1$,
$b, c, d \ne 0$, and $\lVert q a / (b c d) \rVert < 1$,
$\sum_{k=0}^\infty \mathrm{veryWellPoisedFactor}(a, q, k) \frac{(b, c, d; q)_k (a q^{k+1} / b,
a q^{k+1} / c, a q^{k+1} / d; q)_\infty}{(q; q)_k} \left(\frac{q a}{b c d}\right)^k =
\frac{(a q, a q / (b c), a q / (b d), a q / (c d); q)_\infty}{(q a / (b c d); q)_\infty}$. -/
theorem tsum_sixPhiFive_mul_qPochhammerInf (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : ‖q * a / (b * c * d)‖ < 1) :
    (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
        TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k *
        TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
        TauCeti.qPochhammerInf (a * q / c * q ^ k) q *
        TauCeti.qPochhammerInf (a * q / d * q ^ k) q / TauCeti.qPochhammer q q k *
        (q * a / (b * c * d)) ^ k) =
      TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c)) q *
        TauCeti.qPochhammerInf (a * q / (b * d)) q *
        TauCeti.qPochhammerInf (a * q / (c * d)) q /
        TauCeti.qPochhammerInf (q * a / (b * c * d)) q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [mul_zero, zero_div, TauCeti.qPochhammerInf_zero_left, mul_one]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [zero_pow hk]
  · let T : 𝕜 → 𝕜 → 𝕜 := fun u v ↦ ∑' k : ℕ, sixPhiFiveTerm u v c d q k
    have hiter : ∀ N : ℕ, T a b =
        TauCeti.qPochhammer (a * q) q N * TauCeti.qPochhammer (a * q / (c * d)) q N *
          T (a * q ^ N) (b * q ^ N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
        have hbN : b * q ^ N ≠ 0 := mul_ne_zero hb hqN
        have hxN : ‖q * (a * q ^ N) / (b * q ^ N * c * d)‖ < 1 := by
          rwa [show q * (a * q ^ N) / (b * q ^ N * c * d) = q * a / (b * c * d) by field_simp [hqN]]
        have hstep := sixPhiFive_step (a * q ^ N) (b * q ^ N) c d hq hbN hc hd hxN
        have h1 : 1 - a * q ^ N * q = 1 - a * q * q ^ N := by ring
        have h2 : 1 - a * q ^ N * q / (c * d) = 1 - a * q / (c * d) * q ^ N := by ring
        have haN : a * q ^ N * q = a * q ^ (N + 1) := by rw [pow_succ]; ring
        have hbN' : b * q ^ N * q = b * q ^ (N + 1) := by rw [pow_succ]; ring
        change T (a * q ^ N) (b * q ^ N) = (1 - a * q ^ N * q) * (1 - a * q ^ N * q / (c * d)) *
          T (a * q ^ N * q) (b * q ^ N * q) at hstep
        rw [ih, hstep, h1, h2, haN, hbN', TauCeti.qPochhammer_succ (a * q) q N,
          TauCeti.qPochhammer_succ (a * q / (c * d)) q N]
        ring
    let B : ℝ := ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖))) *
      Real.exp (‖b‖ / (1 - ‖q‖)) * Real.exp (‖c‖ / (1 - ‖q‖)) * Real.exp (‖d‖ / (1 - ‖q‖)) *
      ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
      ((1 + ‖a * q / c‖) * Real.exp (‖a * q / c‖ / (1 - ‖q‖))) *
      ((1 + ‖a * q / d‖) * Real.exp (‖a * q / d‖ / (1 - ‖q‖))) *
      (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
    let L : ℕ → 𝕜 := fun k ↦
      TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k *
        TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k *
        (q * a / (b * c * d)) ^ k
    have hL_sum : (∑' k : ℕ, L k) =
        TauCeti.qPochhammerInf (a * q / (b * c)) q * TauCeti.qPochhammerInf (a * q / (b * d)) q /
          TauCeti.qPochhammerInf (q * a / (b * c * d)) q := by
      have hg := tsum_qGauss_mul_qPochhammerInf c d hq hx
      rw [show c * (q * a / (b * c * d)) = a * q / (b * d) by field_simp [hc, hd],
        show d * (q * a / (b * c * d)) = a * q / (b * c) by field_simp [hc, hd],
        mul_comm (TauCeti.qPochhammerInf (a * q / (b * d)) q)] at hg
      rw [← hg]
      refine tsum_congr fun k ↦ ?_
      have harg : c * d * (q * a / (b * c * d)) * q ^ k = a * q / b * q ^ k := by
        field_simp [hc, hd]
      rw [harg]
    have hlim_T : Filter.Tendsto (fun N : ℕ ↦ T (a * q ^ N) (b * q ^ N))
        Filter.atTop (nhds (∑' k : ℕ, L k)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left B)
        (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
      · have heq : (fun N : ℕ ↦ sixPhiFiveTerm (a * q ^ N) (b * q ^ N) c d q k) =
            fun N : ℕ ↦
              veryWellPoisedFactor (a * q ^ N) q k * TauCeti.qPochhammer (b * q ^ N) q k *
                TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k *
                TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
                TauCeti.qPochhammerInf (a * q / c * q ^ k * q ^ N) q *
                TauCeti.qPochhammerInf (a * q / d * q ^ k * q ^ N) q / TauCeti.qPochhammer q q k *
                (q * a / (b * c * d)) ^ k := by
          ext N
          have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
          dsimp only [sixPhiFiveTerm]
          rw [show a * q ^ N * q / (b * q ^ N) * q ^ k = a * q / b * q ^ k by field_simp [hqN],
            show a * q ^ N * q / c * q ^ k = a * q / c * q ^ k * q ^ N by ring,
            show a * q ^ N * q / d * q ^ k = a * q / d * q ^ k * q ^ N by ring,
            show q * (a * q ^ N) / (b * q ^ N * c * d) = q * a / (b * c * d) by field_simp [hqN]]
        rw [heq]
        have hc1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q / c * q ^ k * q ^ N) q)
            Filter.atTop (nhds 1) :=
          TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
            simpa using (tendsto_const_nhds (x := a * q / c * q ^ k)).mul
              (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
        have hd1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q / d * q ^ k * q ^ N) q)
            Filter.atTop (nhds 1) :=
          TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
            simpa using (tendsto_const_nhds (x := a * q / d * q ^ k)).mul
              (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))
        have ht := (((((((tendsto_veryWellPoisedFactor_mul_pow_one a hq k).mul
          (tendsto_qPochhammer_mul_pow_one' b hq k)).mul_const
            (TauCeti.qPochhammer c q k)).mul_const
            (TauCeti.qPochhammer d q k)).mul_const
            (TauCeti.qPochhammerInf (a * q / b * q ^ k) q)).mul hc1).mul hd1).div_const
            (TauCeti.qPochhammer q q k) |>.mul_const ((q * a / (b * c * d)) ^ k)
        simpa only [one_mul, mul_one, L] using ht
      · have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
        dsimp only [sixPhiFiveTerm]
        rw [show a * q ^ N * q / (b * q ^ N) * q ^ k = a * q / b * q ^ k by field_simp [hqN],
          show a * q ^ N * q / c * q ^ k = a * q / c * q ^ (N + k) by rw [pow_add]; ring,
          show a * q ^ N * q / d * q ^ k = a * q / d * q ^ (N + k) by rw [pow_add]; ring,
          show q * (a * q ^ N) / (b * q ^ N * c * d) = q * a / (b * c * d) by field_simp [hqN],
          norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_mul, norm_pow]
        have h1 : ‖veryWellPoisedFactor (a * q ^ N) q k‖ ≤
            (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
          refine (norm_veryWellPoisedFactor_le (a * q ^ N) hq k).trans ?_
          have haN : ‖a * q ^ N‖ ≤ ‖a‖ := norm_mul_pow_le' hq a N
          have hexp : Real.exp (‖a * q ^ N‖ / (1 - ‖q‖)) ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right haN (sub_pos.mpr hq).le)
          have h1a : 1 + ‖a * q ^ N‖ ≤ 1 + ‖a‖ := by linarith
          exact mul_le_mul h1a hexp (Real.exp_nonneg _) (by positivity)
        have h2 := norm_qPochhammer_mul_pow_le' hq b N k
        have h3 := norm_qPochhammer_le_exp c hq k
        have h4 := norm_qPochhammer_le_exp d hq k
        have h5 := norm_qPochhammerInf_mul_pow_le' hq (a * q / b) k
        have h6 := norm_qPochhammerInf_mul_pow_le' hq (a * q / c) (N + k)
        have h7 := norm_qPochhammerInf_mul_pow_le' hq (a * q / d) (N + k)
        have h8 := norm_inv_qPochhammer_self_le' hq k
        dsimp only [B]; gcongr
    have hlim_pref : Filter.Tendsto (fun N : ℕ ↦
        TauCeti.qPochhammer (a * q) q N * TauCeti.qPochhammer (a * q / (c * d)) q N)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (a * q) q *
          TauCeti.qPochhammerInf (a * q / (c * d)) q)) :=
      (TauCeti.tendsto_qPochhammer hq (a * q)).mul
        (TauCeti.tendsto_qPochhammer hq (a * q / (c * d)))
    have hlim_prod := hlim_pref.mul hlim_T
    rw [hL_sum] at hlim_prod
    have heq := tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim_prod
    change (∑' k : ℕ, sixPhiFiveTerm a b c d q k) = _ at heq
    dsimp only [sixPhiFiveTerm] at heq
    rw [heq]; ring

/-- Standard ${}_6\phi_5$ summation formula with explicit very-well-poised numerator factor
`QCalculus.veryWellPoisedFactor` over any complete normed field `𝕜`: for $\lVert q \rVert < 1$,
$b, c, d \ne 0$, $\lVert q a / (b c d) \rVert < 1$, and nonvanishing denominator factors
$(a q / b, a q / c, a q / d; q)_\infty \ne 0$,
$\sum_{k=0}^\infty \mathrm{veryWellPoisedFactor}(a, q, k)
\frac{(b, c, d; q)_k}{(q, a q / b, a q / c, a q / d; q)_k} \left(\frac{q a}{b c d}\right)^k =
\frac{(a q, a q / (b c), a q / (b d), a q / (c d); q)_\infty}{(a q / b, a q / c, a q / d, q a / (b
c d); q)_\infty}$. -/
theorem tsum_sixPhiFive_vwp (a b c d : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : ‖q * a / (b * c * d)‖ < 1)
    (hab : TauCeti.qPochhammerInf (a * q / b) q ≠ 0)
    (hac : TauCeti.qPochhammerInf (a * q / c) q ≠ 0)
    (had : TauCeti.qPochhammerInf (a * q / d) q ≠ 0) :
    (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
        TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k *
          TauCeti.qPochhammer (a * q / c) q k * TauCeti.qPochhammer (a * q / d) q k) *
        (q * a / (b * c * d)) ^ k) =
      TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c)) q *
        TauCeti.qPochhammerInf (a * q / (b * d)) q *
        TauCeti.qPochhammerInf (a * q / (c * d)) q /
        (TauCeti.qPochhammerInf (a * q / b) q * TauCeti.qPochhammerInf (a * q / c) q *
          TauCeti.qPochhammerInf (a * q / d) q *
          TauCeti.qPochhammerInf (q * a / (b * c * d)) q) := by
  have hmain := congrArg (· / (TauCeti.qPochhammerInf (a * q / b) q *
    TauCeti.qPochhammerInf (a * q / c) q * TauCeti.qPochhammerInf (a * q / d) q))
    (tsum_sixPhiFive_mul_qPochhammerInf a b c d hq hb hc hd hx)
  rw [← tsum_div_const] at hmain
  calc (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
          TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k *
            TauCeti.qPochhammer (a * q / c) q k * TauCeti.qPochhammer (a * q / d) q k) *
          (q * a / (b * c * d)) ^ k)
      = ∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
          TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k *
          TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
          TauCeti.qPochhammerInf (a * q / c * q ^ k) q *
          TauCeti.qPochhammerInf (a * q / d * q ^ k) q / TauCeti.qPochhammer q q k *
          (q * a / (b * c * d)) ^ k /
          (TauCeti.qPochhammerInf (a * q / b) q * TauCeti.qPochhammerInf (a * q / c) q *
            TauCeti.qPochhammerInf (a * q / d) q) := by
        refine tsum_congr fun k ↦ ?_
        have hb_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / b) k
        have hc_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / c) k
        have hd_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / d) k
        have hbk := left_ne_zero_of_mul (hb_fac ▸ hab)
        have hck := left_ne_zero_of_mul (hc_fac ▸ hac)
        have hdk := left_ne_zero_of_mul (hd_fac ▸ had)
        have hb_inf := right_ne_zero_of_mul (hb_fac ▸ hab)
        have hc_inf := right_ne_zero_of_mul (hc_fac ▸ hac)
        have hd_inf := right_ne_zero_of_mul (hd_fac ▸ had)
        set ib := TauCeti.qPochhammerInf (a * q / b * q ^ k) q
        set ic := TauCeti.qPochhammerInf (a * q / c * q ^ k) q
        set id := TauCeti.qPochhammerInf (a * q / d * q ^ k) q
        rw [hb_fac, hc_fac, hd_fac]
        field_simp [hbk, hck, hdk, hb_inf, hc_inf, hd_inf]
    _ = _ := by rw [hmain]; ring

/-- Non-terminating very-well-poised ${}_6\phi_5$ summation theorem in $\frac{1 - a q^{2k}}{1 - a}$
form over any complete normed field `𝕜`: for $a \ne 1$, $\lVert q \rVert < 1$, $b, c, d \ne 0$,
$\lVert q a / (b c d) \rVert < 1$, and nonvanishing denominator products
$(a q / b, a q / c, a q / d; q)_\infty \ne 0$,
$\sum_{k=0}^\infty \frac{1 - a q^{2k}}{1 - a}
\frac{(a, b, c, d; q)_k}{(q, a q / b, a q / c, a q / d; q)_k} \left(\frac{q a}{b c d}\right)^k =
\frac{(a q, a q / (b c), a q / (b d), a q / (c d); q)_\infty}{(a q / b, a q / c, a q / d,
q a / (b c d); q)_\infty}$. -/
theorem tsum_sixPhiFive {a b c d q : 𝕜} (ha : a ≠ 1) (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : ‖q * a / (b * c * d)‖ < 1)
    (hab : TauCeti.qPochhammerInf (a * q / b) q ≠ 0)
    (hac : TauCeti.qPochhammerInf (a * q / c) q ≠ 0)
    (had : TauCeti.qPochhammerInf (a * q / d) q ≠ 0) :
    (∑' k : ℕ, ((1 - a * q ^ (2 * k)) / (1 - a)) * TauCeti.qPochhammer a q k *
        TauCeti.qPochhammer b q k * TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k *
          TauCeti.qPochhammer (a * q / c) q k * TauCeti.qPochhammer (a * q / d) q k) *
        (q * a / (b * c * d)) ^ k) =
      TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c)) q *
        TauCeti.qPochhammerInf (a * q / (b * d)) q *
        TauCeti.qPochhammerInf (a * q / (c * d)) q /
        (TauCeti.qPochhammerInf (a * q / b) q * TauCeti.qPochhammerInf (a * q / c) q *
          TauCeti.qPochhammerInf (a * q / d) q *
          TauCeti.qPochhammerInf (q * a / (b * c * d)) q) := by
  rw [← tsum_sixPhiFive_vwp a b c d hq hb hc hd hx hab hac had]
  exact tsum_congr fun k ↦ by rw [veryWellPoisedFactor_eq_div ha q k]

end SixPhiFive

section ComplexSixPhiFive

private lemma cpow_half_sq' (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = a := by
  rw [← Complex.cpow_nat_mul]; norm_num

/-- Square-root Gasper--Rahman (II.20) ${}_6\phi_5$ summation over $\mathbb{C}$: for
$\lVert q \rVert < 1$, $b, c, d \ne 0$, $\lVert q a / (b c d) \rVert < 1$, and nonvanishing
denominator products $(a^{1/2}, -a^{1/2}, a q / b, a q / c, a q / d; q)_\infty \ne 0$,
$\sum_{k=0}^\infty \frac{(a, q a^{1/2}, -q a^{1/2}, b, c, d; q)_k}{(q, a^{1/2}, -a^{1/2},
a q / b, a q / c, a q / d; q)_k} \left(\frac{q a}{b c d}\right)^k =
\frac{(a q, a q / (b c), a q / (b d), a q / (c d); q)_\infty}{(a q / b, a q / c, a q / d,
q a / (b c d); q)_\infty}$. -/
theorem tsum_sixPhiFive_cpow (a b c d : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : ‖q * a / (b * c * d)‖ < 1)
    (ha1 : TauCeti.qPochhammerInf (a ^ (1 / 2 : ℂ)) q ≠ 0)
    (ha2 : TauCeti.qPochhammerInf (-(a ^ (1 / 2 : ℂ))) q ≠ 0)
    (hab : TauCeti.qPochhammerInf (a * q / b) q ≠ 0)
    (hac : TauCeti.qPochhammerInf (a * q / c) q ≠ 0)
    (had : TauCeti.qPochhammerInf (a * q / d) q ≠ 0) :
    (∑' k : ℕ, TauCeti.qPochhammer a q k * TauCeti.qPochhammer (q * a ^ (1 / 2 : ℂ)) q k *
        TauCeti.qPochhammer (-q * a ^ (1 / 2 : ℂ)) q k * TauCeti.qPochhammer b q k *
        TauCeti.qPochhammer c q k * TauCeti.qPochhammer d q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a ^ (1 / 2 : ℂ)) q k *
          TauCeti.qPochhammer (-(a ^ (1 / 2 : ℂ))) q k * TauCeti.qPochhammer (a * q / b) q k *
          TauCeti.qPochhammer (a * q / c) q k * TauCeti.qPochhammer (a * q / d) q k) *
        (q * a / (b * c * d)) ^ k) =
      TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c)) q *
        TauCeti.qPochhammerInf (a * q / (b * d)) q *
        TauCeti.qPochhammerInf (a * q / (c * d)) q /
        (TauCeti.qPochhammerInf (a * q / b) q * TauCeti.qPochhammerInf (a * q / c) q *
          TauCeti.qPochhammerInf (a * q / d) q *
          TauCeti.qPochhammerInf (q * a / (b * c * d)) q) := by
  rw [← tsum_sixPhiFive_vwp a b c d hq hb hc hd hx hab hac had]
  refine tsum_congr fun k ↦ ?_
  have hk1 : TauCeti.qPochhammer (a ^ (1 / 2 : ℂ)) q k ≠ 0 :=
    left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a ^ (1 / 2 : ℂ)) k ▸ ha1)
  have hk2 : TauCeti.qPochhammer (-(a ^ (1 / 2 : ℂ))) q k ≠ 0 :=
    left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-(a ^ (1 / 2 : ℂ))) k ▸ ha2)
  rw [← veryWellPoisedFactor_eq_sq_quot (cpow_half_sq' a) k hk1 hk2]
  ring

end ComplexSixPhiFive

/-! ### Confluent $c = d \to \infty$ specialization of very-well-poised ${}_6\phi_5$ -/

section ConfluentSixPhiFive

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_prod_sub_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (N k : ℕ) :
    ‖∏ j ∈ Finset.range k, (q ^ (N + 1) - q ^ j)‖ ≤ 2 ^ k * ‖q‖ ^ (k.choose 2) := by
  by_cases hkN : k ≤ N + 1
  · calc ‖∏ j ∈ Finset.range k, (q ^ (N + 1) - q ^ j)‖
        = ∏ j ∈ Finset.range k, ‖q ^ (N + 1) - q ^ j‖ := norm_prod _ _
      _ ≤ ∏ j ∈ Finset.range k, 2 * ‖q‖ ^ j := by
        gcongr with j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hN : N + 1 = j + (N + 1 - j) := by omega
        rw [hN, pow_add, ← mul_sub_one, norm_mul, norm_pow]
        have h2 : ‖q ^ (N + 1 - j) - 1‖ ≤ 2 := by
          refine (norm_sub_le (q ^ (N + 1 - j)) 1).trans ?_
          rw [norm_one, norm_pow]
          linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := N + 1 - j)]
        linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg q) j)]
      _ = (∏ _ ∈ Finset.range k, (2 : ℝ)) * ∏ j ∈ Finset.range k, ‖q‖ ^ j :=
          Finset.prod_mul_distrib
      _ = 2 ^ k * ‖q‖ ^ (∑ j ∈ Finset.range k, j) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
      _ = 2 ^ k * ‖q‖ ^ (k.choose 2) := by
          rw [Finset.sum_range_id, Nat.choose_two_right]
  · have hmem : N + 1 ∈ Finset.range k := Finset.mem_range.mpr (Nat.lt_of_not_ge hkN)
    rw [Finset.prod_eq_zero hmem (sub_self _), norm_zero]
    positivity

private lemma prod_neg_pow_eq (q : 𝕜) (k : ℕ) :
    (∏ j ∈ Finset.range k, -(q ^ j)) = (-1 : 𝕜) ^ k * q ^ (k.choose 2) := by
  calc (∏ j ∈ Finset.range k, -(q ^ j))
      = ∏ j ∈ Finset.range k, (-1 : 𝕜) * q ^ j :=
          Finset.prod_congr rfl fun _ _ ↦ neg_eq_neg_one_mul _
    _ = (∏ _ ∈ Finset.range k, (-1 : 𝕜)) * ∏ j ∈ Finset.range k, q ^ j := Finset.prod_mul_distrib
    _ = (-1 : 𝕜) ^ k * q ^ (∑ j ∈ Finset.range k, j) := by
        rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
    _ = (-1 : 𝕜) ^ k * q ^ (k.choose 2) := by
        rw [Finset.sum_range_id, Nat.choose_two_right]

private lemma two_mul_choose_two' (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd

variable [CompleteSpace 𝕜]

/-- Absolute summability of the confluent $c = d \to \infty$ very-well-poised series for
$\lVert q \rVert < 1$ and arbitrary `a b : 𝕜` over any complete normed field `𝕜`. -/
theorem summable_norm_sixPhiFiveConfluent (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦
      ‖veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
        TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k *
        (q ^ (k * (k - 1)) * (q * a / b) ^ k)‖ := by
  let B : ℝ := ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖))) *
    Real.exp (‖b‖ / (1 - ‖q‖)) *
    ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
    (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_pow_choose_two_mul_pow' hq (q * a / b)).mul_left B)
  rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 := norm_veryWellPoisedFactor_le a hq k
  have h2 := norm_qPochhammer_le_exp b hq k
  have h3 := norm_qPochhammerInf_mul_pow_le' hq (a * q / b) k
  have h4 := norm_inv_qPochhammer_self_le' hq k
  have hqpow : ‖q‖ ^ (k * (k - 1)) ≤ ‖q‖ ^ k.choose 2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (by rw [Nat.choose_two_right]; exact Nat.div_le_self _ 2)
  calc ‖veryWellPoisedFactor a q k‖ * ‖TauCeti.qPochhammer b q k‖ *
          ‖TauCeti.qPochhammerInf (a * q / b * q ^ k) q‖ * ‖(TauCeti.qPochhammer q q k)⁻¹‖ *
          (‖q‖ ^ (k * (k - 1)) * ‖q * a / b‖ ^ k)
      ≤ B * (‖q‖ ^ k.choose 2 * ‖q * a / b‖ ^ k) := by dsimp only [B]; gcongr

/-- Denominator-cleared confluent $c = d \to \infty$ specialization of Gasper--Rahman's
non-terminating very-well-poised ${}_6\phi_5$ summation over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $b \ne 0$,
$\sum_{k=0}^\infty \mathrm{veryWellPoisedFactor}(a, q, k) (b; q)_k (a q^{k+1} / b; q)_\infty
\frac{q^{k(k - 1)}}{(q; q)_k} \left(\frac{q a}{b}\right)^k = (a q; q)_\infty$. -/
theorem tsum_sixPhiFiveConfluent_mul_qPochhammerInf (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : b ≠ 0) :
    (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
        TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k *
        (q ^ (k * (k - 1)) * (q * a / b) ^ k)) =
      TauCeti.qPochhammerInf (a * q) q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_left]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [zero_pow hk]
  · let w : ℕ → 𝕜 := fun N ↦ q ^ (N + 1)
    let c : ℕ → 𝕜 := fun N ↦ (w N)⁻¹
    have hw_ne : ∀ N, w N ≠ 0 := fun N ↦ pow_ne_zero (N + 1) hq0
    have hc_ne : ∀ N, c N ≠ 0 := fun N ↦ inv_ne_zero (hw_ne N)
    have hw_lim : Filter.Tendsto w Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)
    have hx_ev : ∀ᶠ N : ℕ in Filter.atTop, ‖q * a / (b * c N * c N)‖ < 1 := by
      have hx0 : Filter.Tendsto (fun N : ℕ ↦ ‖(q * a / b) * (w N) ^ 2‖) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := q * a / b)).mul (hw_lim.pow 2)).norm
      filter_upwards [hx0.eventually (gt_mem_nhds one_pos)] with N hN
      rwa [show q * a / (b * c N * c N) = (q * a / b) * (w N) ^ 2 by
        dsimp only [c]; field_simp [hb, hw_ne N]]
    have hRHS_lim : Filter.Tendsto (fun N : ℕ ↦
        TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c N)) q *
          TauCeti.qPochhammerInf (a * q / (b * c N)) q *
          TauCeti.qPochhammerInf (a * q / (c N * c N)) q /
          TauCeti.qPochhammerInf (q * a / (b * c N * c N)) q)
        Filter.atTop (nhds (TauCeti.qPochhammerInf (a * q) q)) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q / (b * c N)) q)
          Filter.atTop (nhds 1) :=
        TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
          simpa only [mul_zero] using ((tendsto_const_nhds (x := a * q / b)).mul hw_lim).congr
            fun N ↦ by dsimp only [c]; field_simp [hb, hw_ne N])
      have h2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q / (c N * c N)) q)
          Filter.atTop (nhds 1) :=
        TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
          simpa only [zero_pow two_ne_zero, mul_zero] using
            ((tendsto_const_nhds (x := a * q)).mul (hw_lim.pow 2)).congr fun N ↦ by
              dsimp only [c]; field_simp [hw_ne N])
      have h3 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (q * a / (b * c N * c N)) q)
          Filter.atTop (nhds 1) :=
        TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
          simpa only [zero_pow two_ne_zero, mul_zero] using
            ((tendsto_const_nhds (x := q * a / b)).mul (hw_lim.pow 2)).congr fun N ↦ by
              dsimp only [c]; field_simp [hb, hw_ne N])
      have hnum : Filter.Tendsto (fun N : ℕ ↦
          TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (c N * c N)) q)
          Filter.atTop (nhds (TauCeti.qPochhammerInf (a * q) q)) := by
        simpa only [mul_one] using ((tendsto_const_nhds.mul h1).mul h1).mul h2
      have hdiv : Filter.Tendsto (fun N : ℕ ↦
          TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (c N * c N)) q /
            TauCeti.qPochhammerInf (q * a / (b * c N * c N)) q)
          Filter.atTop (nhds (TauCeti.qPochhammerInf (a * q) q / 1)) :=
        hnum.div h3 one_ne_zero
      simpa only [div_one] using hdiv
    let M : ℝ := ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖))) * Real.exp (‖b‖ / (1 - ‖q‖)) *
      ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
      ((1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖))) ^ 2 *
      (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
    have hrew : ∀ (N k : ℕ),
        sixPhiFiveTerm a b (c N) (c N) q k =
          (veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
              TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k) *
            (∏ j ∈ Finset.range k, (w N - q ^ j)) ^ 2 *
            (TauCeti.qPochhammerInf (a * q * q ^ k * w N) q) ^ 2 * (q * a / b) ^ k := fun N k ↦ by
      have hprod : TauCeti.qPochhammer (c N) q k * (w N) ^ k =
          ∏ j ∈ Finset.range k, (w N - q ^ j) := by
        calc TauCeti.qPochhammer (c N) q k * (w N) ^ k
            = (∏ j ∈ Finset.range k, (1 - c N * q ^ j)) * ∏ _ ∈ Finset.range k, w N := by
                rw [TauCeti.qPochhammer_def, Finset.prod_const, Finset.card_range]
          _ = ∏ j ∈ Finset.range k, ((1 - c N * q ^ j) * w N) := Finset.prod_mul_distrib.symm
          _ = ∏ j ∈ Finset.range k, (w N - q ^ j) :=
                Finset.prod_congr rfl fun j _ ↦ by dsimp only [c]; field_simp [hw_ne N]
      have hc_inv : a * q / c N * q ^ k = a * q * q ^ k * w N := by dsimp only [c]; field_simp
      have hx_eq : (q * a / (b * c N * c N)) ^ k = ((w N) ^ k) ^ 2 * (q * a / b) ^ k := by
        dsimp only [c]
        rw [show q * a / (b * (w N)⁻¹ * (w N)⁻¹) = (w N) ^ 2 * (q * a / b) by
          field_simp [hb, hw_ne N], mul_pow, pow_right_comm]
      dsimp only [sixPhiFiveTerm]
      rw [hc_inv, hx_eq]
      calc veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
              TauCeti.qPochhammer (c N) q k * TauCeti.qPochhammer (c N) q k *
              TauCeti.qPochhammerInf (a * q / b * q ^ k) q *
              TauCeti.qPochhammerInf (a * q * q ^ k * w N) q *
              TauCeti.qPochhammerInf (a * q * q ^ k * w N) q / TauCeti.qPochhammer q q k *
              (((w N) ^ k) ^ 2 * (q * a / b) ^ k)
          = (veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
                TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k) *
              (TauCeti.qPochhammer (c N) q k * (w N) ^ k) ^ 2 *
              (TauCeti.qPochhammerInf (a * q * q ^ k * w N) q) ^ 2 * (q * a / b) ^ k := by ring
        _ = _ := by rw [hprod]
    have hmaj : Summable fun k : ℕ ↦ M * (‖q‖ ^ k.choose 2 * (4 * ‖q * a / b‖) ^ k) := by
      have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * (4 * ‖q * a / b‖))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const
          (4 * ‖q * a / b‖)
      refine (summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_).mul_left M
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      have hnn : 0 ≤ ‖q‖ ^ k.choose 2 * (4 * ‖q * a / b‖) ^ k := by positivity
      have hnn1 : 0 ≤ ‖q‖ ^ (k + 1).choose 2 * (4 * ‖q * a / b‖) ^ (k + 1) := by positivity
      rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
      calc ‖q‖ ^ k.choose 2 * ‖q‖ ^ k * ((4 * ‖q * a / b‖) ^ k * (4 * ‖q * a / b‖))
          = (‖q‖ ^ k * (4 * ‖q * a / b‖)) * (‖q‖ ^ k.choose 2 * (4 * ‖q * a / b‖) ^ k) := by ring
        _ ≤ (1 / 2) * (‖q‖ ^ k.choose 2 * (4 * ‖q * a / b‖) ^ k) :=
            mul_le_mul_of_nonneg_right hk.le hnn
    have hLHS_lim : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, sixPhiFiveTerm a b (c N) (c N) q k)
        Filter.atTop (nhds (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
          TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k *
          (q ^ (k * (k - 1)) * (q * a / b) ^ k))) := by
      refine tendsto_tsum_of_dominated_convergence hmaj
        (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
      · rw [funext fun N ↦ hrew N k]
        have hp_lim : Filter.Tendsto (fun N : ℕ ↦ (∏ j ∈ Finset.range k, (w N - q ^ j)) ^ 2)
            Filter.atTop (nhds (q ^ (k * (k - 1)))) := by
          have hp1 : Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range k, (w N - q ^ j))
              Filter.atTop (nhds (∏ j ∈ Finset.range k, -(q ^ j))) :=
            tendsto_finsetProd (Finset.range k) fun j _ ↦ by
              simpa using hw_lim.sub_const (q ^ j)
          have hsq : (∏ j ∈ Finset.range k, -(q ^ j)) ^ 2 = q ^ (k * (k - 1)) := by
            rw [prod_neg_pow_eq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
              one_mul, ← pow_mul, mul_comm (k.choose 2) 2, two_mul_choose_two']
          exact hsq ▸ hp1.pow 2
        have hinf_lim : Filter.Tendsto
            (fun N : ℕ ↦ (TauCeti.qPochhammerInf (a * q * q ^ k * w N) q) ^ 2)
            Filter.atTop (nhds 1) := by
          have hi := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq (by
            simpa using (tendsto_const_nhds (x := a * q * q ^ k)).mul hw_lim)
          simpa using hi.pow 2
        let hc : 𝕜 := veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k *
          TauCeti.qPochhammerInf (a * q / b * q ^ k) q / TauCeti.qPochhammer q q k
        have ht : Filter.Tendsto (fun N : ℕ ↦
            hc * (∏ j ∈ Finset.range k, (w N - q ^ j)) ^ 2 *
              (TauCeti.qPochhammerInf (a * q * q ^ k * w N) q) ^ 2 * (q * a / b) ^ k)
            Filter.atTop (nhds (hc * q ^ (k * (k - 1)) * 1 * (q * a / b) ^ k)) :=
          (((tendsto_const_nhds (x := hc)).mul hp_lim).mul hinf_lim).mul_const ((q * a / b) ^ k)
        simpa only [hc, mul_one, mul_assoc] using ht
      · rw [hrew N k, norm_mul, norm_mul, norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
          norm_pow, norm_pow, norm_pow]
        have h1 := norm_veryWellPoisedFactor_le a hq k
        have h2 := norm_qPochhammer_le_exp b hq k
        have h3 := norm_qPochhammerInf_mul_pow_le' hq (a * q / b) k
        have h4 := norm_inv_qPochhammer_self_le' hq k
        have h5 : ‖∏ j ∈ Finset.range k, (w N - q ^ j)‖ ^ 2 ≤
            (2 ^ k * ‖q‖ ^ k.choose 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_prod_sub_pow_le hq N k) 2
        have h6 : ‖TauCeti.qPochhammerInf (a * q * q ^ k * w N) q‖ ^ 2 ≤
            ((1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖))) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [show a * q * q ^ k * w N = a * q * q ^ (k + (N + 1)) by
            dsimp only [w]; rw [pow_add]; ring]
          exact norm_qPochhammerInf_mul_pow_le' hq (a * q) (k + (N + 1))
        have h7 : (2 ^ k * ‖q‖ ^ k.choose 2) ^ 2 = (4 : ℝ) ^ k * (‖q‖ ^ k.choose 2) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have h8 : (‖q‖ ^ k.choose 2) ^ 2 ≤ ‖q‖ ^ k.choose 2 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right _ two_pos)
        calc ‖veryWellPoisedFactor a q k‖ * ‖TauCeti.qPochhammer b q k‖ *
                ‖TauCeti.qPochhammerInf (a * q / b * q ^ k) q‖ * ‖(TauCeti.qPochhammer q q k)⁻¹‖ *
                ‖∏ j ∈ Finset.range k, (w N - q ^ j)‖ ^ 2 *
                ‖TauCeti.qPochhammerInf (a * q * q ^ k * w N) q‖ ^ 2 * ‖q * a / b‖ ^ k
            ≤ (((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖))) * Real.exp (‖b‖ / (1 - ‖q‖)) *
                  ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
                  (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)) *
                (2 ^ k * ‖q‖ ^ k.choose 2) ^ 2 *
                ((1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖))) ^ 2 * ‖q * a / b‖ ^ k := by
              gcongr
          _ ≤ M * (‖q‖ ^ k.choose 2 * (4 * ‖q * a / b‖) ^ k) := by
              have hM : 0 ≤ M := by dsimp only [M]; positivity
              have heq_lhs :
                  ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) *
                        ((1 + ‖a * q / b‖) * Real.exp (‖a * q / b‖ / (1 - ‖q‖))) *
                      (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)) *
                    (2 ^ k * ‖q‖ ^ k.choose 2) ^ 2 *
                    ((1 + ‖a * q‖) * Real.exp (‖a * q‖ / (1 - ‖q‖))) ^ 2 * ‖q * a / b‖ ^ k =
                  M * ((‖q‖ ^ k.choose 2) ^ 2 * ((4 : ℝ) ^ k * ‖q * a / b‖ ^ k)) := by
                rw [h7]; dsimp only [M]; ring
              rw [heq_lhs, mul_pow]
              gcongr
    have hRHS_eq : ∀ᶠ N : ℕ in Filter.atTop,
        (∑' k : ℕ, sixPhiFiveTerm a b (c N) (c N) q k) =
          TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (b * c N)) q *
            TauCeti.qPochhammerInf (a * q / (c N * c N)) q /
            TauCeti.qPochhammerInf (q * a / (b * c N * c N)) q := by
      filter_upwards [hx_ev] with N hxN
      exact tsum_sixPhiFive_mul_qPochhammerInf a b (c N) (c N) hq hb (hc_ne N) (hc_ne N) hxN
    exact tendsto_nhds_unique (hLHS_lim.congr' hRHS_eq) hRHS_lim

/-- Confluent $c = d \to \infty$ specialization of Gasper--Rahman's non-terminating very-well-poised
${}_6\phi_5$ summation over any complete normed field `𝕜` in quotient form: for
$\lVert q \rVert < 1$, $b \ne 0$, and $(a q / b; q)_\infty \ne 0$,
$\sum_{k=0}^\infty \mathrm{veryWellPoisedFactor}(a, q, k) \frac{(b; q)_k}{(q, a q / b; q)_k}
q^{k(k - 1)} \left(\frac{q a}{b}\right)^k = \frac{(a q; q)_\infty}{(a q / b; q)_\infty}$. -/
theorem tsum_sixPhiFiveConfluent (a b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hb : b ≠ 0)
    (hab : TauCeti.qPochhammerInf (a * q / b) q ≠ 0) :
    (∑' k : ℕ, veryWellPoisedFactor a q k * TauCeti.qPochhammer b q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (a * q / b) q k) *
        (q ^ (k * (k - 1)) * (q * a / b) ^ k)) =
      TauCeti.qPochhammerInf (a * q) q / TauCeti.qPochhammerInf (a * q / b) q := by
  have hmain := congrArg (· / TauCeti.qPochhammerInf (a * q / b) q)
    (tsum_sixPhiFiveConfluent_mul_qPochhammerInf a b hq hb)
  rw [← tsum_div_const] at hmain
  rw [← hmain]
  refine tsum_congr fun k ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q / b) k
  have hbk := left_ne_zero_of_mul (hfac ▸ hab)
  have hbinf := right_ne_zero_of_mul (hfac ▸ hab)
  set ib := TauCeti.qPochhammerInf (a * q / b * q ^ k) q
  rw [hfac]
  field_simp [hbk, hbinf]

end ConfluentSixPhiFive

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete integer-indexed $q$-Pochhammer witness
$(1 / 4; 1 / 2)_{-1} = (1 / 2; 1 / 2)_1^{-1} = 2$ on $\mathbb{R}$. -/
theorem qPochhammerInt_neg_one_witness : qPochhammerInt (1 / 4 : ℝ) (1 / 2) (-1) = 2 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hinf : TauCeti.qPochhammerInf ((1 / 4 : ℝ) * (1 / 2) ^ (-(1 : ℤ))) (1 / 2) ≠ 0 := by
    rw [zpow_neg, zpow_one]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, qPochhammerInt_neg_natCast hq (by norm_num) hinf,
    zpow_neg, zpow_natCast, pow_one, TauCeti.qPochhammer_one]
  norm_num

/-- Concrete non-terminating non-vacuity witness on $\mathbb{R}$ for `QCalculus.tsum_sixPhiFive`
at $(a, b, c, d, q) = (1 / 2, 3, 3, 3, 1 / 2)$ together with nonvanishing of its sum. -/
theorem tsum_sixPhiFive_witness :
    (∑' k : ℕ, ((1 - (1 / 2 : ℝ) * (1 / 2) ^ (2 * k)) / (1 - 1 / 2)) *
        TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer 3 (1 / 2) k *
        TauCeti.qPochhammer 3 (1 / 2) k * TauCeti.qPochhammer 3 (1 / 2) k /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (1 / 12) (1 / 2) k *
          TauCeti.qPochhammer (1 / 12) (1 / 2) k * TauCeti.qPochhammer (1 / 12) (1 / 2) k) *
        (1 / 2 * (1 / 2) / (3 * 3 * 3)) ^ k) =
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 36 : ℝ) (1 / 2) ^ 3 /
        (TauCeti.qPochhammerInf (1 / 12 : ℝ) (1 / 2) ^ 3 *
          TauCeti.qPochhammerInf (1 / 108 : ℝ) (1 / 2)) ∧
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 36 : ℝ) (1 / 2) ^ 3 /
        (TauCeti.qPochhammerInf (1 / 12 : ℝ) (1 / 2) ^ 3 *
          TauCeti.qPochhammerInf (1 / 108 : ℝ) (1 / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h14 : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h112 : TauCeti.qPochhammerInf (1 / 12 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h136 : TauCeti.qPochhammerInf (1 / 36 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h1108 : TauCeti.qPochhammerInf (1 / 108 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h112' : TauCeti.qPochhammerInf ((1 / 2 : ℝ) * (1 / 2) / 3) (1 / 2) ≠ 0 := by
    convert h112 using 2; norm_num
  have heq := tsum_sixPhiFive (a := (1 / 2 : ℝ)) (b := 3) (c := 3) (d := 3) (q := 1 / 2)
    (by norm_num) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h112' h112' h112'
  rw [show (1 / 2 : ℝ) * (1 / 2) / 3 = 1 / 12 by norm_num,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) / (3 * 3) = 1 / 36 by norm_num,
    show (1 / 4 : ℝ) / (3 * 3 * 3) = 1 / 108 by norm_num] at heq
  refine ⟨?_, div_ne_zero (mul_ne_zero h14 (pow_ne_zero 3 h136))
    (mul_ne_zero (pow_ne_zero 3 h112) h1108)⟩
  rw [show (1 / 2 : ℝ) * (1 / 2) / (3 * 3 * 3) = 1 / 108 by norm_num, heq]
  ring

/-- Concrete non-vacuity witness on $\mathbb{R}$ for `QCalculus.tsum_sixPhiFiveConfluent` at
$(a, b, q) = (1 / 2, 1 / 2, 1 / 2)$ together with nonvanishing of its sum. -/
theorem tsum_sixPhiFiveConfluent_witness :
    (∑' k : ℕ, veryWellPoisedFactor (1 / 2 : ℝ) (1 / 2) k *
        TauCeti.qPochhammer (1 / 2) (1 / 2) k /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k) *
        ((1 / 2 : ℝ) ^ (k * (k - 1)) * (1 / 2 * (1 / 2) / (1 / 2)) ^ k)) =
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) / TauCeti.qPochhammerInf (1 / 2) (1 / 2) ∧
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) / TauCeti.qPochhammerInf (1 / 2) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h12 : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h14 : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have heq := tsum_sixPhiFiveConfluent (1 / 2 : ℝ) (1 / 2) hq (by norm_num)
    (by simpa [show (1 / 2 : ℝ) * (1 / 2) / (1 / 2) = 1 / 2 by norm_num] using h12)
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num] at heq
  refine ⟨?_, div_ne_zero h14 h12⟩
  rw [show (1 / 2 : ℝ) * (1 / 2) / (1 / 2) = 1 / 2 by norm_num]
  exact heq

/-- Sharpness witness for the convergence condition $\lVert q a / (b c d) \rVert < 1$ in
Gasper--Rahman's ${}_6\phi_5$ series: when $q = 1 / 2$ and $(a, b, c, d) = (1 / 4, 1 / 2, 1 / 2,
1 / 2)$ (so $q a / (b c d) = 1$), the terms tend to a nonzero limit and the series is not
summable. -/
theorem not_summable_sixPhiFive_at_one :
    ¬ Summable fun k : ℕ ↦ ((1 - (1 / 4 : ℝ) * (1 / 2) ^ (2 * k)) / (1 - 1 / 4)) *
        TauCeti.qPochhammer (1 / 4) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k ^ 3 /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (1 / 4) (1 / 2) k ^ 3) *
        ((1 / 2 : ℝ) * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 2))) ^ k := by
  intro hs
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h14 : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h12 : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hden : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) *
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ^ 3 ≠ 0 :=
    mul_ne_zero h12 (pow_ne_zero 3 h14)
  have hvwp : Filter.Tendsto
      (fun k : ℕ ↦ (1 - (1 / 4 : ℝ) * (1 / 2) ^ (2 * k)) / (1 - 1 / 4))
      Filter.atTop (nhds (1 / (1 - 1 / 4 : ℝ))) := by
    have hp : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 * k)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun m hm ↦ by omega⟩)
    simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).div_const (1 - 1 / 4 : ℝ))
  have hlim : Filter.Tendsto (fun k : ℕ ↦
      ((1 - (1 / 4 : ℝ) * (1 / 2) ^ (2 * k)) / (1 - 1 / 4)) *
        TauCeti.qPochhammer (1 / 4) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k ^ 3 /
        (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (1 / 4) (1 / 2) k ^ 3) *
        ((1 / 2 : ℝ) * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 2))) ^ k)
      Filter.atTop
      (nhds (1 / (1 - 1 / 4 : ℝ) * TauCeti.qPochhammerInf (1 / 4) (1 / 2) *
        TauCeti.qPochhammerInf (1 / 2) (1 / 2) ^ 3 /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 4) (1 / 2) ^ 3))) := by
    have hp1 := TauCeti.tendsto_qPochhammer hq (1 / 4 : ℝ)
    have hp2 := TauCeti.tendsto_qPochhammer hq (1 / 2 : ℝ)
    have hp_one : Filter.Tendsto
        (fun k : ℕ ↦ ((1 / 2 : ℝ) * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 2))) ^ k)
        Filter.atTop (nhds 1) := by
      simp only [show (1 / 2 : ℝ) * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 2)) = 1 by norm_num,
        one_pow]
      exact tendsto_const_nhds
    have hq_lim : Filter.Tendsto (fun k : ℕ ↦
        ((1 - (1 / 4 : ℝ) * (1 / 2) ^ (2 * k)) / (1 - 1 / 4)) *
          TauCeti.qPochhammer (1 / 4) (1 / 2) k * TauCeti.qPochhammer (1 / 2) (1 / 2) k ^ 3 /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k * TauCeti.qPochhammer (1 / 4) (1 / 2) k ^ 3) *
          ((1 / 2 : ℝ) * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 2))) ^ k)
        Filter.atTop
        (nhds (1 / (1 - 1 / 4 : ℝ) * TauCeti.qPochhammerInf (1 / 4) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2) (1 / 2) ^ 3 /
          (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
            TauCeti.qPochhammerInf (1 / 4) (1 / 2) ^ 3) * 1)) :=
      (((hvwp.mul hp1).mul (hp2.pow 3)).div (hp2.mul (hp1.pow 3)) hden).mul hp_one
    simpa only [mul_one] using hq_lim
  have h0 := tendsto_nhds_unique hlim hs.tendsto_atTop_zero
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h14) (pow_ne_zero 3 h12)) hden h0

end Witnesses

end QCalculus

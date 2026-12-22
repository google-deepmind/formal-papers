module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Commutative Exponential Diophantine Equation $x^y = y^x$

This module characterizes all solutions to the two-variable exponential Diophantine equation
$x^y = y^x$ over the positive rational numbers $\mathbb{Q}_{>0}$ (Goldbach–Euler–Sierpiński)
and over the positive integers $\mathbb{N}_{>0}$ / $\mathbb{N}+$.

Specifically, we prove:
1. **Positive rational solutions** (`Rat.commPow_lt_iff`, `Rat.commPow_iff`): for
   $x, y \in \mathbb{Q}$ with $0 < x < y$, the identity $x^y = y^x$ holds if and only if there
   exists a positive integer $n \ge 1$ such that
   $$x = \left(1 + \frac{1}{n}\right)^n, \qquad y = \left(1 + \frac{1}{n}\right)^{n+1}.$$
2. **Positive integer solutions** (`Nat.pow_eq_pow_comm_iff`, `PNat.pow_eq_pow_comm_iff`,
   `PNat.commPowSolutions_eq_union`): for positive integers $x, y$, the identity $x^y = y^x$ holds
   if and only if $x = y$, $(x, y) = (4, 2)$, or $(x, y) = (2, 4)$.

## Main declarations

- `Rat.IsCommPowSolution`, `Rat.isCommPowSolution_def`, `Rat.isCommPowSolution_iff`,
  `Rat.IsCommPowSolution.symm`, `Rat.isCommPowSolution_self`: predicate
  $0 < x \land 0 < y \land x^y = y^x$ on $\mathbb{Q}$.
- `Rat.isCommPowSolution_parametric`: parametric family $x = (1 + n^{-1})^n$,
  $y = (1 + n^{-1})^{n+1}$ for $n \ge 1$.
- `Rat.commPow_lt_iff`, `Rat.commPow_iff`, `Rat.pnat_commPow_lt_iff`: full Goldbach–Euler–Sierpiński
  classification of positive rational solutions to $x^y = y^x$.
- `Nat.pow_eq_pow_comm_iff`, `PNat.pow_eq_pow_comm_iff`: classification of positive integer
  solutions to $x^y = y^x$.
- `PNat.commPowSolutions`, `PNat.commPowSolutions_def`, `PNat.mem_commPowSolutions_iff`,
  `PNat.commPowSolutions_eq_union`: decomposition of the solution set in
  $\mathbb{N}+ \times \mathbb{N}+$.

## References

* Konstantine Zelator, *Five Exponential Diophantine Equations and Mayhem Problem M429*,
  arXiv:1112.3862 (2011) (source licensed under CC BY 3.0).
-/

public section

/-! ### 1. Positive Rational Solutions of $x^y = y^x$ -/

namespace Rat

/-- A pair of rational numbers `(x, y)` is a **positive rational commutative-power solution**
if `0 < x`, `0 < y`, and
$(x : \mathbb{R})^{(y : \mathbb{R})} = (y : \mathbb{R})^{(x : \mathbb{R})}$. -/
@[expose] def IsCommPowSolution (x y : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ)

theorem isCommPowSolution_def (x y : ℚ) :
    IsCommPowSolution x y = (0 < x ∧ 0 < y ∧ (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ)) :=
  rfl

@[simp, grind =]
theorem isCommPowSolution_iff {x y : ℚ} :
    IsCommPowSolution x y ↔ 0 < x ∧ 0 < y ∧ (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) :=
  Iff.rfl

theorem IsCommPowSolution.symm {x y : ℚ} (h : IsCommPowSolution x y) :
    IsCommPowSolution y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem isCommPowSolution_self {x : ℚ} (hx : 0 < x) : IsCommPowSolution x x :=
  ⟨hx, hx, rfl⟩

/-- Clearing positive denominators converts
$(x : \mathbb{R})^{(y : \mathbb{R})} = (y : \mathbb{R})^{(x : \mathbb{R})}$ into an exact equality
of natural-number powers in $\mathbb{Q}$. -/
private lemma rpow_eq_rpow_iff_pow_eq_pow {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hxa : x = (a : ℚ) / b) (hyc : y = (c : ℚ) / d) :
    (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔ x ^ (c * b) = y ^ (a * d) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hbd : b * d ≠ 0 := Nat.mul_ne_zero hb.ne' hd.ne'
  have h1 : (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔
      ((x : ℝ) ^ (y : ℝ)) ^ (b * d) = ((y : ℝ) ^ (x : ℝ)) ^ (b * d) := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    exact (pow_left_inj₀ (Real.rpow_nonneg hxR.le _) (Real.rpow_nonneg hyR.le _) hbd).mp h
  have hy_mul : (y : ℝ) * ((b * d : ℕ) : ℝ) = ((c * b : ℕ) : ℝ) := by
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hQ : y * ((b * d : ℕ) : ℚ) = ((c * b : ℕ) : ℚ) := by
      rw [hyc]
      push_cast
      field_simp [hdQ]
    exact_mod_cast hQ
  have hx_mul : (x : ℝ) * ((b * d : ℕ) : ℝ) = ((a * d : ℕ) : ℝ) := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hQ : x * ((b * d : ℕ) : ℚ) = ((a * d : ℕ) : ℚ) := by
      rw [hxa]
      push_cast
      field_simp [hbQ]
    exact_mod_cast hQ
  have hlhs : ((x : ℝ) ^ (y : ℝ)) ^ (b * d) = ((x ^ (c * b) : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxR.le, hy_mul, Real.rpow_natCast, Rat.cast_pow]
  have hrhs : ((y : ℝ) ^ (x : ℝ)) ^ (b * d) = ((y ^ (a * d) : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hyR.le, hx_mul, Real.rpow_natCast, Rat.cast_pow]
  rw [h1, hlhs, hrhs, Rat.cast_inj]

/-- For every positive integer `n ≥ 1`, the rational pair $x = (1 + n^{-1})^n$ and
$y = (1 + n^{-1})^{n+1}$ satisfies $0 < x < y$ and $x^y = y^x$. -/
theorem isCommPowSolution_parametric {n : ℕ} (hn : 0 < n) :
    IsCommPowSolution ((1 + (n : ℚ)⁻¹) ^ n) ((1 + (n : ℚ)⁻¹) ^ (n + 1)) ∧
      (1 + (n : ℚ)⁻¹) ^ n < (1 + (n : ℚ)⁻¹) ^ (n + 1) := by
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hnNe : (n : ℚ) ≠ 0 := hnQ.ne'
  set r : ℚ := 1 + (n : ℚ)⁻¹
  have hr1 : 1 < r := by
    simp only [r, lt_add_iff_pos_right, inv_pos]
    exact hnQ
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hlt : r ^ n < r ^ (n + 1) := pow_lt_pow_right₀ hr1 (Nat.lt_succ_self n)
  have hrx : 0 < r ^ n := pow_pos hr0 n
  have hry : 0 < r ^ (n + 1) := pow_pos hr0 (n + 1)
  have hr_frac : r = ((n + 1 : ℕ) : ℚ) / (n : ℚ) := by
    simp only [r]
    push_cast
    field_simp [hnNe]
  have hx_frac : r ^ n = (((n + 1) ^ n : ℕ) : ℚ) / ((n ^ n : ℕ) : ℚ) := by
    rw [hr_frac, div_pow]
    push_cast
    rfl
  have hy_frac : r ^ (n + 1) = (((n + 1) ^ (n + 1) : ℕ) : ℚ) / ((n ^ (n + 1) : ℕ) : ℚ) := by
    rw [hr_frac, div_pow]
    push_cast
    rfl
  have hb : 0 < n ^ n := pow_pos hn n
  have hd : 0 < n ^ (n + 1) := pow_pos hn (n + 1)
  have hpow : (r ^ n) ^ ((n + 1) ^ (n + 1) * n ^ n) =
      (r ^ (n + 1)) ^ ((n + 1) ^ n * n ^ (n + 1)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have heq : ((r ^ n : ℚ) : ℝ) ^ ((r ^ (n + 1) : ℚ) : ℝ) =
      ((r ^ (n + 1) : ℚ) : ℝ) ^ ((r ^ n : ℚ) : ℝ) :=
    (rpow_eq_rpow_iff_pow_eq_pow hrx hry hb hd hx_frac hy_frac).mpr hpow
  exact ⟨⟨hrx, hry, heq⟩, hlt⟩

/-- Strict-growth bound `(v + 1) ^ m > v ^ m + m` for integers `v ≥ 1` and `m ≥ 2`. -/
private lemma add_one_pow_gt_pow_add {v m : ℕ} (hv : 1 ≤ v) (hm : 2 ≤ m) :
    v ^ m + m < (v + 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    nlinarith
  | succ k hk ih =>
    have h1 : v ^ k + k + 1 ≤ (v + 1) ^ k := ih
    have hpos : 0 < v ^ k + k * v + v := by positivity
    calc
      v ^ (k + 1) + (k + 1) = v ^ k * v + k + 1 := by ring
      _ < (v ^ k + k + 1) * (v + 1) := by linarith [show (v ^ k + k + 1) * (v + 1) =
          v ^ k * v + k + 1 + (v ^ k + k * v + v) by ring]
      _ ≤ (v + 1) ^ k * (v + 1) := Nat.mul_le_mul_right (v + 1) h1
      _ = (v + 1) ^ (k + 1) := by ring

/-- Reduced-fraction representation of a positive rational number `x : ℚ`. -/
private lemma pos_eq_natAbs_div_den {x : ℚ} (hx : 0 < x) :
    x = (x.num.natAbs : ℚ) / (x.den : ℚ) ∧
      0 < x.num.natAbs ∧ 0 < x.den ∧ Nat.Coprime x.num.natAbs x.den := by
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx
  have hnum_eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hnum_pos.le
  refine ⟨?_, Int.natAbs_pos.mpr hnum_pos.ne', x.den_pos, x.reduced⟩
  rw [← Int.cast_natCast, hnum_eq, Rat.num_div_den]

/-- Uniqueness of reduced positive rational numerators and denominators. -/
private lemma eq_of_coprime_div_eq {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (heq : (a : ℚ) / b = (c : ℚ) / d) : a = c ∧ b = d := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmul : a * d = c * b := by
    have hQ : ((a * d : ℕ) : ℚ) = ((c * b : ℕ) : ℚ) := by
      push_cast
      rw [div_eq_div_iff hbQ hdQ] at heq
      exact heq
    exact Nat.cast_injective hQ
  have hac : a ∣ c := hab.dvd_of_dvd_mul_right ⟨d, by linarith⟩
  have hca : c ∣ a := hcd.dvd_of_dvd_mul_right ⟨b, by linarith⟩
  have hbd : b ∣ d := hab.symm.dvd_of_dvd_mul_right ⟨c, by linarith⟩
  have hdb : d ∣ b := hcd.symm.dvd_of_dvd_mul_right ⟨a, by linarith⟩
  exact ⟨Nat.dvd_antisymm hac hca, Nat.dvd_antisymm hbd hdb⟩

/-- **Sierpiński's Theorem (forward direction from equation to parametrization)**:
any positive rational numbers `0 < x < y` satisfying $x^y = y^x$ have the form
$x = (1 + n^{-1})^n$ and $y = (1 + n^{-1})^{n+1}$ for some positive integer $n \ge 1$. -/
private lemma exists_nat_of_isCommPowSolution_lt {x y : ℚ}
    (hsol : IsCommPowSolution x y) (hxy : x < y) :
    ∃ n : ℕ, 0 < n ∧ x = (1 + (n : ℚ)⁻¹) ^ n ∧ y = (1 + (n : ℚ)⁻¹) ^ (n + 1) := by
  rcases hsol with ⟨hx, hy, hpowR⟩
  rcases pos_eq_natAbs_div_den hx with ⟨hxa, ha0, hb0, hab⟩
  rcases pos_eq_natAbs_div_den hy with ⟨hyc, hc0, hd0, hcd⟩
  set a := x.num.natAbs
  set b := x.den
  set c := y.num.natAbs
  set d := y.den
  have hpowQ : x ^ (c * b) = y ^ (a * d) :=
    (rpow_eq_rpow_iff_pow_eq_pow hx hy hb0 hd0 hxa hyc).mp hpowR
  have had_lt_cb : a * d < c * b := by
    have hbQ : (0 : ℚ) < b := Nat.cast_pos.mpr hb0
    have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd0
    have hQ : ((a * d : ℕ) : ℚ) < ((c * b : ℕ) : ℚ) := by
      push_cast
      rw [hxa, hyc, div_lt_div_iff₀ hbQ hdQ] at hxy
      exact hxy
    exact Nat.cast_lt.mp hQ
  set k := c * b - a * d
  have hk0 : 0 < k := Nat.sub_pos_of_lt had_lt_cb
  have hcb_eq : c * b = a * d + k := (Nat.add_sub_of_le had_lt_cb.le).symm
  set r : ℚ := y / x
  have hr1 : 1 < r := (one_lt_div hx).mpr hxy
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hy_rx : y = r * x := (div_mul_cancel₀ y hx.ne').symm
  rcases pos_eq_natAbs_div_den hr0 with ⟨hrp, hp0, hq0, hpq⟩
  set p := r.num.natAbs
  set q := r.den
  have hqp : q < p := by
    have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq0
    have hQ : (q : ℚ) < (p : ℚ) := by
      rw [hrp, one_lt_div hqQ] at hr1
      exact hr1
    exact Nat.cast_lt.mp hQ
  have hxk_eq_rad : x ^ k = r ^ (a * d) := by
    have h1 : x ^ (a * d) * x ^ k = r ^ (a * d) * x ^ (a * d) := by
      rw [← pow_add, ← hcb_eq, hpowQ, hy_rx, mul_pow]
    have hxad_ne : x ^ (a * d) ≠ 0 := pow_ne_zero _ hx.ne'
    exact mul_right_cancel₀ hxad_ne ((mul_comm (x ^ k) (x ^ (a * d))).trans h1)
  have hak_qad : a ^ k * q ^ (a * d) = p ^ (a * d) * b ^ k := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
    have hQ : ((a ^ k * q ^ (a * d) : ℕ) : ℚ) = ((p ^ (a * d) * b ^ k : ℕ) : ℚ) := by
      push_cast
      rw [hxa, hrp, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hbQ) (pow_ne_zero _ hqQ)]
        at hxk_eq_rad
      exact hxk_eq_rad
    exact Nat.cast_injective hQ
  have hak_eq : a ^ k = p ^ (a * d) := by
    have h1 : a ^ k ∣ p ^ (a * d) :=
      (hab.pow k k).dvd_of_dvd_mul_right ⟨q ^ (a * d), by linarith⟩
    have h2 : p ^ (a * d) ∣ a ^ k :=
      (hpq.pow (a * d) (a * d)).dvd_of_dvd_mul_right ⟨b ^ k, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  have hbk_eq : b ^ k = q ^ (a * d) := by
    have h1 : b ^ k ∣ q ^ (a * d) :=
      (hab.symm.pow k k).dvd_of_dvd_mul_right ⟨p ^ (a * d), by linarith⟩
    have h2 : q ^ (a * d) ∣ b ^ k :=
      (hpq.symm.pow (a * d) (a * d)).dvd_of_dvd_mul_right ⟨a ^ k, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  set g := Nat.gcd k (a * d)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hk0
  set m := k / g
  set n := a * d / g
  have hk_gm : g * m = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k (a * d))
  have had_gn : g * n = a * d := Nat.mul_div_cancel' (Nat.gcd_dvd_right k (a * d))
  have hmn : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd hg0
  have ham_pn : a ^ m = p ^ n := by
    refine (Nat.pow_left_inj hg0.ne').mp ?_
    rw [← pow_mul, ← pow_mul, mul_comm m g, mul_comm n g, hk_gm, had_gn, hak_eq]
  have hbm_qn : b ^ m = q ^ n := by
    refine (Nat.pow_left_inj hg0.ne').mp ?_
    rw [← pow_mul, ← pow_mul, mul_comm m g, mul_comm n g, hk_gm, had_gn, hbk_eq]
  rcases Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hmn ham_pn with ⟨u₀, hu₀a, hu₀p⟩
  rcases Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hmn hbm_qn with ⟨v₀, hv₀b, hv₀q⟩
  have hn0 : 0 < n := by
    by_contra hn_zero
    simp only [not_lt, Nat.le_zero] at hn_zero
    have had_zero : a * d = 0 := by rw [← had_gn, hn_zero, mul_zero]
    exact (Nat.mul_pos ha0 hd0).ne' had_zero
  have hm0 : 0 < m := by
    by_contra hm_zero
    simp only [not_lt, Nat.le_zero] at hm_zero
    have hk_zero : k = 0 := by rw [← hk_gm, hm_zero, mul_zero]
    exact hk0.ne' hk_zero
  have hu₀v₀_coprime : Nat.Coprime u₀ v₀ := by
    rw [hu₀a, hv₀b] at hab
    exact (Nat.coprime_pow_left_iff hn0 u₀ v₀).mp
      ((Nat.coprime_pow_right_iff hn0 (u₀ ^ n) v₀).mp hab)
  have hv₀0 : 0 < v₀ := by
    by_contra hv_zero
    simp only [not_lt, Nat.le_zero] at hv_zero
    rw [hv_zero, zero_pow hn0.ne'] at hv₀b
    exact hb0.ne' hv₀b
  have hv₀_lt_u₀ : v₀ < u₀ := by
    by_contra hle
    simp only [not_lt] at hle
    have hle_pow : u₀ ^ m ≤ v₀ ^ m := Nat.pow_le_pow_left hle m
    rw [← hu₀p, ← hv₀q] at hle_pow
    exact (Nat.not_lt_of_ge hle_pow) hqp
  have hy_uv : y = ((u₀ ^ (m + n) : ℕ) : ℚ) / ((v₀ ^ (m + n) : ℕ) : ℚ) := by
    rw [hy_rx, hrp, hxa, hu₀p, hv₀q, hu₀a, hv₀b]
    push_cast
    rw [div_mul_div_comm, ← pow_add, ← pow_add]
  have hcd_uv : c = u₀ ^ (m + n) ∧ d = v₀ ^ (m + n) :=
    eq_of_coprime_div_eq hd0 (pow_pos hv₀0 (m + n)) hcd (hu₀v₀_coprime.pow (m + n) (m + n))
      (hyc.symm.trans hy_uv)
  have h_mn_rel : (m + n) * (a * d) = n * (c * b) := by
    have h1 : g * ((m + n) * (a * d)) = g * (n * (c * b)) := by
      calc
        g * ((m + n) * (a * d)) = (g * m + g * n) * (a * d) := by ring
        _ = (k + a * d) * (a * d) := by rw [hk_gm, had_gn]
        _ = (c * b) * (a * d) := by rw [hcb_eq, add_comm]
        _ = (g * n) * (c * b) := by rw [had_gn, mul_comm]
        _ = g * (n * (c * b)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg0 h1
  have h_uv_rel : (m + n) * v₀ ^ m = n * u₀ ^ m := by
    have hcomm_pos : 0 < u₀ ^ n * v₀ ^ n := Nat.mul_pos (pow_pos (hv₀0.trans hv₀_lt_u₀) n)
      (pow_pos hv₀0 n)
    apply Nat.eq_of_mul_eq_mul_right hcomm_pos
    calc
      (m + n) * v₀ ^ m * (u₀ ^ n * v₀ ^ n) = (m + n) * (u₀ ^ n * (v₀ ^ m * v₀ ^ n)) := by ring
      _ = (m + n) * (a * d) := by rw [← pow_add, ← hu₀a, ← hcd_uv.2]
      _ = n * (c * b) := h_mn_rel
      _ = n * ((u₀ ^ m * u₀ ^ n) * v₀ ^ n) := by rw [hcd_uv.1, hv₀b, pow_add]
      _ = n * u₀ ^ m * (u₀ ^ n * v₀ ^ n) := by ring
  have hv₀m_dvd_n : v₀ ^ m ∣ n :=
    (hu₀v₀_coprime.symm.pow m m).dvd_of_dvd_mul_right ⟨m + n, by linarith⟩
  rcases hv₀m_dvd_n with ⟨t, ht_eq⟩
  rw [mul_comm (v₀ ^ m) t] at ht_eq
  have hm_t : m = t * (u₀ ^ m - v₀ ^ m) := by
    have hv₀m_pos : 0 < v₀ ^ m := pow_pos hv₀0 m
    have h1 : (m + t * v₀ ^ m) * v₀ ^ m = (t * u₀ ^ m) * v₀ ^ m := by
      calc
        (m + t * v₀ ^ m) * v₀ ^ m = (m + n) * v₀ ^ m := by rw [ht_eq]
        _ = n * u₀ ^ m := h_uv_rel
        _ = (t * u₀ ^ m) * v₀ ^ m := by rw [ht_eq]; ring
    have h2 : m + t * v₀ ^ m = t * u₀ ^ m := Nat.eq_of_mul_eq_mul_right hv₀m_pos h1
    have hle_pow : v₀ ^ m ≤ u₀ ^ m := Nat.pow_le_pow_left hv₀_lt_u₀.le m
    zify [hle_pow] at h2 ⊢
    linarith
  have ht_one : t = 1 := by
    have htm : t ∣ m := ⟨u₀ ^ m - v₀ ^ m, hm_t⟩
    have htn : t ∣ n := ⟨v₀ ^ m, ht_eq⟩
    exact Nat.dvd_one.mp (hmn.gcd_eq_one ▸ Nat.dvd_gcd htm htn)
  have hn_v₀m : n = v₀ ^ m := by rw [ht_eq, ht_one, one_mul]
  have hu₀m_eq : u₀ ^ m = v₀ ^ m + m := by
    have hle_pow : v₀ ^ m ≤ u₀ ^ m := Nat.pow_le_pow_left hv₀_lt_u₀.le m
    rw [ht_one, one_mul] at hm_t
    omega
  have hm_one : m = 1 := by
    by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    have hgt := add_one_pow_gt_pow_add hv₀0 hm2
    have hle := Nat.pow_le_pow_left hv₀_lt_u₀ m
    have hlt_pow : v₀ ^ m + m < u₀ ^ m := lt_of_lt_of_le hgt hle
    omega
  have hv₀_eq_n : v₀ = n := by rw [hn_v₀m, hm_one, pow_one]
  have hu₀_eq_succ : u₀ = n + 1 := by
    rw [hm_one, pow_one, pow_one] at hu₀m_eq
    omega
  have hr_eq : ((u₀ : ℚ) / (v₀ : ℚ)) = 1 + (n : ℚ)⁻¹ := by
    have hnNe : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [hu₀_eq_succ, hv₀_eq_n]
    push_cast
    field_simp [hnNe]
  refine ⟨n, hn0, ?_, ?_⟩
  · rw [hxa, hu₀a, hv₀b]
    push_cast
    rw [← div_pow, hr_eq]
  · rw [hyc, hcd_uv.1, hcd_uv.2]
    push_cast
    rw [← div_pow, hr_eq, hm_one]
    ring

/-- **Goldbach–Euler–Sierpiński Theorem (ordered case $0 < x < y$)**:
for positive rationals $0 < x < y$, $x^y = y^x$ holds if and only if
$x = (1 + n^{-1})^n$ and $y = (1 + n^{-1})^{n+1}$ for some integer $n \ge 1$. -/
theorem commPow_lt_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔
      ∃ n : ℕ, 0 < n ∧ x = (1 + (n : ℚ)⁻¹) ^ n ∧ y = (1 + (n : ℚ)⁻¹) ^ (n + 1) := by
  refine ⟨fun h ↦ exists_nat_of_isCommPowSolution_lt ⟨hx, hy, h⟩ hxy, ?_⟩
  rintro ⟨n, hn, rfl, rfl⟩
  exact (isCommPowSolution_parametric hn).1.2.2

/-- **Positive-integer-indexed Goldbach–Euler–Sierpiński Theorem**:
for positive rationals $0 < x < y$, $x^y = y^x$ holds if and only if
$x = (1 + (n : \mathbb{Q})^{-1})^{(n : \mathbb{N})}$ and
$y = (1 + (n : \mathbb{Q})^{-1})^{(n : \mathbb{N}) + 1}$ for some $n : \mathbb{N}+$. -/
theorem pnat_commPow_lt_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔
      ∃ n : ℕ+, x = (1 + ((n : ℕ) : ℚ)⁻¹) ^ (n : ℕ) ∧
        y = (1 + ((n : ℕ) : ℚ)⁻¹) ^ ((n : ℕ) + 1) := by
  rw [commPow_lt_iff hx hy hxy]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, hx_eq, hy_eq⟩
    exact ⟨⟨n, hn⟩, hx_eq, hy_eq⟩
  · rintro ⟨n, hx_eq, hy_eq⟩
    exact ⟨n, n.pos, hx_eq, hy_eq⟩

/-- **Complete Classification of Positive Rational Solutions to $x^y = y^x$**:
for positive rationals $0 < x$ and $0 < y$, $x^y = y^x$ holds if and only if $x = y$,
$(x, y) = ((1 + n^{-1})^n, (1 + n^{-1})^{n+1})$ for some $n \ge 1$, or
$(x, y) = ((1 + n^{-1})^{n+1}, (1 + n^{-1})^n)$ for some $n \ge 1$. -/
theorem commPow_iff {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) ↔
      x = y ∨
        (∃ n : ℕ, 0 < n ∧ x = (1 + (n : ℚ)⁻¹) ^ n ∧ y = (1 + (n : ℚ)⁻¹) ^ (n + 1)) ∨
        (∃ n : ℕ, 0 < n ∧ x = (1 + (n : ℚ)⁻¹) ^ (n + 1) ∧ y = (1 + (n : ℚ)⁻¹) ^ n) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [commPow_lt_iff hx hy hxy]
    refine ⟨fun h ↦ Or.inr (Or.inl h), ?_⟩
    rintro (h | h | ⟨n, hn, rfl, rfl⟩)
    · exact absurd h hxy.ne
    · exact h
    · exact absurd hxy (lt_asymm (isCommPowSolution_parametric hn).2)
  · simp
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rcases (commPow_lt_iff hy hx hyx).mp h.symm with ⟨n, hn, hy_eq, hx_eq⟩
      exact Or.inr (Or.inr ⟨n, hn, hx_eq, hy_eq⟩)
    · rintro (h | ⟨n, hn, rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩)
      · exact absurd h hyx.ne'
      · exact absurd hyx (lt_asymm (isCommPowSolution_parametric hn).2)
      · exact (isCommPowSolution_parametric hn).1.2.2.symm

end Rat

/-! ### 2. Positive Integer Solutions of $x^y = y^x$ -/

namespace Nat

/-- Helper: for positive integers `0 < x < y`, `x ^ y = y ^ x` forces `x = 2` and `y = 4`. -/
private lemma eq_two_and_four_of_pow_eq_pow_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x < y) (h : x ^ y = y ^ x) : x = 2 ∧ y = 4 := by
  have hxQ : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx
  have hyQ : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr hy
  have hxyQ : (x : ℚ) < (y : ℚ) := Nat.cast_lt.mpr hxy
  have hR : ((x : ℚ) : ℝ) ^ ((y : ℚ) : ℝ) = ((y : ℚ) : ℝ) ^ ((x : ℚ) : ℝ) := by
    simp only [Rat.cast_natCast, Real.rpow_natCast]
    exact_mod_cast h
  rcases (Rat.commPow_lt_iff hxQ hyQ hxyQ).mp hR with ⟨n, hn, hx_eq, hy_eq⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · subst h1
    norm_num at hx_eq hy_eq
    exact ⟨Nat.cast_injective hx_eq, Nat.cast_injective hy_eq⟩
  · exfalso
    have hnNe : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hx_mul_Q : ((x * n ^ n : ℕ) : ℚ) = (((n + 1) ^ n : ℕ) : ℚ) := by
      push_cast
      rw [hx_eq]
      have h1 : 1 + (n : ℚ)⁻¹ = ((n + 1 : ℚ) / n) := by field_simp [hnNe]
      rw [h1, div_pow]
      field_simp [pow_ne_zero n hnNe]
    have hx_mul : x * n ^ n = (n + 1) ^ n := Nat.cast_injective hx_mul_Q
    have hn_dvd_pow : n ∣ (n + 1) ^ n := by
      have h1 : n ∣ n ^ n := dvd_pow_self n hn.ne'
      exact dvd_trans h1 ⟨x, by linarith⟩
    have hcop : Nat.Coprime n ((n + 1) ^ n) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).pow_right n
    have hn1 : n = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hn_dvd_pow)
    omega

/-- **Classification of Positive Integer Solutions to $x^y = y^x$ on $\mathbb{N}$**:
for positive natural numbers `0 < x` and `0 < y`, `x ^ y = y ^ x` holds if and only if
`x = y`, `(x, y) = (4, 2)`, or `(x, y) = (2, 4)`. -/
theorem pow_eq_pow_comm_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x ^ y = y ^ x ↔ x = y ∨ (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inr (Or.inr (eq_two_and_four_of_pow_eq_pow_lt hx hy hxy h))
    · exact Or.inl rfl
    · obtain ⟨hy2, hx4⟩ := eq_two_and_four_of_pow_eq_pow_lt hy hx hyx h.symm
      exact Or.inr (Or.inl ⟨hx4, hy2⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

end Nat

namespace PNat

/-- **Classification of Positive Integer Solutions to $x^y = y^x$ on $\mathbb{N}+$**:
for positive integers `x y : ℕ+`, `x ^ (y : ℕ) = y ^ (x : ℕ)` holds if and only if
`x = y`, `(x, y) = (4, 2)`, or `(x, y) = (2, 4)`. -/
theorem pow_eq_pow_comm_iff {x y : ℕ+} :
    x ^ (y : ℕ) = y ^ (x : ℕ) ↔ x = y ∨ (x = 4 ∧ y = 2) ∨ (x = 2 ∧ y = 4) := by
  simp only [← PNat.coe_inj, PNat.pow_coe, PNat.val_ofNat]
  exact Nat.pow_eq_pow_comm_iff x.pos y.pos

/-- The set of positive integer solutions `(x, y) : ℕ+ × ℕ+` to $x^y = y^x$. -/
@[expose] def commPowSolutions : Set (ℕ+ × ℕ+) :=
  {p | p.1 ^ (p.2 : ℕ) = p.2 ^ (p.1 : ℕ)}

theorem commPowSolutions_def :
    commPowSolutions = {p : ℕ+ × ℕ+ | p.1 ^ (p.2 : ℕ) = p.2 ^ (p.1 : ℕ)} :=
  rfl

@[simp, grind =]
theorem mem_commPowSolutions_iff {p : ℕ+ × ℕ+} :
    p ∈ commPowSolutions ↔ p.1 ^ (p.2 : ℕ) = p.2 ^ (p.1 : ℕ) :=
  Iff.rfl

/-- Decomposition of the solution set of $x^y = y^x$ in $\mathbb{N}+ \times \mathbb{N}+$ into the
diagonal `{(a, a) | a : ℕ+}` and the two isolated pairs `{(4, 2)}` and `{(2, 4)}`. -/
theorem commPowSolutions_eq_union :
    commPowSolutions = {p : ℕ+ × ℕ+ | ∃ a : ℕ+, p = (a, a)} ∪ {(4, 2)} ∪ {(2, 4)} := by
  ext ⟨x, y⟩
  simp only [mem_commPowSolutions_iff, pow_eq_pow_comm_iff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (rfl | h | h)
    · exact Or.inl (Or.inl ⟨x, rfl, rfl⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((⟨a, rfl, rfl⟩ | h) | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end PNat

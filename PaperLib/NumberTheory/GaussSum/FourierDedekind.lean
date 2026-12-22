module

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier–Dedekind Sums and Beck–Diaz–Robins Three-Variable Positive Denumerants

This module develops the asymmetric $1$-periodic sawtooth kernel `GaussSum.sawtooth`
($((x)) = x - \lfloor x \rfloor - 1/2$), the general Fourier–Dedekind sum
`GaussSum.fourierDedekindSum`, the periodic sawtooth formula and Cauchy–Schwarz quadratic lower
bound for two-weight Fourier–Dedekind sums $\sigma_t(a, b; c)$, and the Beck–Diaz–Robins exact
formula for the strictly positive restricted partition function `Nat.posDenumerant` in three
pairwise coprime variables via formal power series and polynomial root-counting.

## Main declarations

- `GaussSum.sawtooth`, `GaussSum.sawtooth_def`, `GaussSum.sawtooth_zero`,
  `GaussSum.sawtooth_intCast`, `GaussSum.sawtooth_natCast`, `GaussSum.sawtooth_add_intCast`,
  `GaussSum.sawtooth_add_one`, `GaussSum.sawtooth_of_nonneg_of_lt_one`,
  `GaussSum.sawtooth_div_eq_of_modEq`:
  the sawtooth kernel $((x)) = x - \lfloor x \rfloor - 1/2$ and its periodicity/evaluation API.
- `GaussSum.sum_range_sawtooth_div`, `GaussSum.sum_range_sawtooth_div_sq`,
  `GaussSum.mul_sum_sawtooth_mul_pow_eq_one`: first moment, second moment, and root-of-unity
  telescoping identity $(\lambda - 1) \sum_{k=0}^{c-1} ((k/c)) \lambda^k = 1$.
- `GaussSum.fourierDedekindSum`, `GaussSum.fourierDedekindSum_def`,
  `GaussSum.fourierDedekindSum_zero`, `GaussSum.fourierDedekindSum_one`,
  `GaussSum.fourierDedekindSum_add_mul_modulus`, `GaussSum.fourierDedekindSum_comp_equiv`,
  `GaussSum.fourierDedekindSum_eq_sum_rootsOfUnity`:
  general Fourier–Dedekind sums $\sigma_t((c_i); c)$ over nontrivial $c$-th roots of unity.
- `GaussSum.fourierDedekindSum_two_eq_sum_sawtooth`,
  `GaussSum.fourierDedekindSum_two_im_eq_zero`,
  `GaussSum.neg_le_re_fourierDedekindSum_two`: periodic sawtooth representation and
  quadratic lower bound $-c/12 - 5/(12c) \le \mathrm{Re}\,\sigma_t(a, b; c)$.
- `Nat.posDenumerantSet`, `Nat.posDenumerantSet_def`, `Nat.mem_posDenumerantSet_iff`,
  `Nat.posDenumerant`, `Nat.posDenumerant_def`, `Nat.posDenumerant_eq_denumerant_sub`,
  `Nat.posDenumerant_of_neg`, `Nat.posDenumerant_of_le_zero`: strictly positive restricted
  partition sets and counts, plus shift relation to `Nat.denumerant`.
- `Nat.posDenumerant_three_eq`, `GaussSum.fourierDedekindSum_one_one_two`,
  `Nat.posDenumerant_two_three_five_ten`, `Nat.posDenumerant_two_three_five_thirteen`:
  Beck–Diaz–Robins exact formula for $p'_{\{a,b,c\}}(t)$ for pairwise coprime $a, b, c \ge 1$
  and $t \ge 1$, together with concrete witnesses.

## References

* Aled Williams, Daiki Haijima, *Considering a Classical Upper Bound on the Frobenius Number*,
  arXiv:2312.15227 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussSum

open Finset

/-! ### 1. The asymmetric sawtooth kernel and telescoping identity -/

section Sawtooth

/-- The asymmetric $1$-periodic sawtooth kernel $((x)) := x - \lfloor x \rfloor - 1/2$
with integer boundary value `sawtooth 0 = -1 / 2`. -/
noncomputable def sawtooth (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ) - 1 / 2

/-- Definitional unfolding of `GaussSum.sawtooth`. -/
theorem sawtooth_def (x : ℝ) : sawtooth x = x - (⌊x⌋ : ℝ) - 1 / 2 := rfl

/-- Evaluation of `GaussSum.sawtooth` at an integer cast. -/
@[simp, grind =]
theorem sawtooth_intCast (z : ℤ) : sawtooth (z : ℝ) = -1 / 2 := by
  rw [sawtooth_def, Int.floor_intCast]; ring

/-- Evaluation of `GaussSum.sawtooth` at `0`. -/
@[simp, grind =]
theorem sawtooth_zero : sawtooth 0 = -1 / 2 := by
  simpa using sawtooth_intCast 0

/-- Evaluation of `GaussSum.sawtooth` at a natural-number cast. -/
@[simp, grind =]
theorem sawtooth_natCast (n : ℕ) : sawtooth (n : ℝ) = -1 / 2 := by
  simpa using sawtooth_intCast (n : ℤ)

/-- Integer translation invariance `sawtooth (x + z) = sawtooth x`. -/
@[simp, grind =]
theorem sawtooth_add_intCast (x : ℝ) (z : ℤ) : sawtooth (x + (z : ℝ)) = sawtooth x := by
  rw [sawtooth_def, sawtooth_def, Int.floor_add_intCast, Int.cast_add]; ring

/-- Unit period `sawtooth (x + 1) = sawtooth x`. -/
@[simp, grind =]
theorem sawtooth_add_one (x : ℝ) : sawtooth (x + 1) = sawtooth x := by
  simpa using sawtooth_add_intCast x 1

/-- Explicit formula `sawtooth x = x - 1 / 2` on `[0, 1)`. -/
theorem sawtooth_of_nonneg_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    sawtooth x = x - 1 / 2 := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx0, hx1⟩
  rw [sawtooth_def, hfl, Int.cast_zero, sub_zero]

/-- Congruence invariance of `sawtooth` at rational multiples of `1 / c` modulo `c`. -/
theorem sawtooth_div_eq_of_modEq {c : ℕ} (hc : 0 < c) {u v : ℤ} (h : u ≡ v [ZMOD (c : ℤ)]) :
    sawtooth ((u : ℝ) / (c : ℝ)) = sawtooth ((v : ℝ) / (c : ℝ)) := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdiv : (u : ℝ) / (c : ℝ) = (v : ℝ) / (c : ℝ) + (q : ℝ) := by
    have hZ : (u : ℝ) = (v : ℝ) + (c : ℝ) * (q : ℝ) := by
      exact_mod_cast (by linarith : u = v + (c : ℤ) * q)
    rw [hZ]; field_simp
  rw [hdiv, sawtooth_add_intCast]

private lemma sum_range_nat_cast_real (c : ℕ) :
    ∑ k ∈ Finset.range c, (k : ℝ) = (c : ℝ) * ((c : ℝ) - 1) / 2 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_nat_cast_sq_real (c : ℕ) :
    ∑ k ∈ Finset.range c, (k : ℝ) ^ 2 =
      (c : ℝ) * ((c : ℝ) - 1) * (2 * (c : ℝ) - 1) / 6 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- First moment of the sawtooth kernel on `{0, ..., c - 1}` for `0 < c`:
`∑ k ∈ range c, sawtooth (k / c) = -1 / 2`. -/
theorem sum_range_sawtooth_div {c : ℕ} (hc : 0 < c) :
    ∑ k ∈ Finset.range c, sawtooth ((k : ℝ) / (c : ℝ)) = -1 / 2 := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hterm : ∀ k ∈ Finset.range c, sawtooth ((k : ℝ) / (c : ℝ)) = (k : ℝ) / (c : ℝ) - 1 / 2 :=
    fun k hk ↦ sawtooth_of_nonneg_of_lt_one (by positivity)
      ((div_lt_one hcR).mpr (Nat.cast_lt.mpr (Finset.mem_range.mp hk)))
  simp_rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, div_eq_mul_inv,
    ← Finset.sum_mul, sum_range_nat_cast_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hcR.ne']
  ring

/-- Second moment of the sawtooth kernel on `{0, ..., c - 1}` for `0 < c`:
`∑ k ∈ range c, sawtooth (k / c) ^ 2 = c / 12 + 1 / (6 * c)`. -/
theorem sum_range_sawtooth_div_sq {c : ℕ} (hc : 0 < c) :
    ∑ k ∈ Finset.range c, sawtooth ((k : ℝ) / (c : ℝ)) ^ 2 =
      (c : ℝ) / 12 + 1 / (6 * (c : ℝ)) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hterm : ∀ k ∈ Finset.range c,
      sawtooth ((k : ℝ) / (c : ℝ)) ^ 2 =
        ((k : ℝ) ^ 2) * ((c : ℝ) ^ 2)⁻¹ - (k : ℝ) * (c : ℝ)⁻¹ + 1 / 4 := by
    intro k hk
    rw [sawtooth_of_nonneg_of_lt_one (by positivity)
      ((div_lt_one hcR).mpr (Nat.cast_lt.mpr (Finset.mem_range.mp hk)))]
    field_simp [hcR.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_range_nat_cast_sq_real, sum_range_nat_cast_real,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hcR.ne']
  ring

private lemma mul_sum_range_nat_mul_pow (lam : ℂ) :
    ∀ n : ℕ, (lam - 1) * ∑ k ∈ Finset.range n, (k : ℂ) * lam ^ k =
      (n : ℂ) * lam ^ n - lam * ∑ k ∈ Finset.range n, lam ^ k
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, mul_sum_range_nat_mul_pow lam n,
      Finset.sum_range_succ]
    push_cast
    ring

/-- **Sawtooth root-of-unity telescoping identity**: for `0 < c` and `lam : ℂ` with `lam ^ c = 1`
and `lam ≠ 1`, `(lam - 1) * ∑ k ∈ range c, (sawtooth (k / c) : ℂ) * lam ^ k = 1`. -/
theorem mul_sum_sawtooth_mul_pow_eq_one {c : ℕ} (hc : 0 < c) {lam : ℂ}
    (hpow : lam ^ c = 1) (hne : lam ≠ 1) :
    (lam - 1) * ∑ k ∈ Finset.range c, (sawtooth ((k : ℝ) / (c : ℝ)) : ℂ) * lam ^ k = 1 := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hgeom : ∑ k ∈ Finset.range c, lam ^ k = 0 := by
    have hmul : (lam - 1) * ∑ k ∈ Finset.range c, lam ^ k = 0 := by
      rw [mul_geom_sum, hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hterm : ∀ k ∈ Finset.range c,
      (sawtooth ((k : ℝ) / (c : ℝ)) : ℂ) * lam ^ k =
        (c : ℂ)⁻¹ * ((k : ℂ) * lam ^ k) - (1 / 2 : ℂ) * lam ^ k := by
    intro k hk
    rw [sawtooth_of_nonneg_of_lt_one (by positivity)
      ((div_lt_one hcR).mpr (Nat.cast_lt.mpr (Finset.mem_range.mp hk)))]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hgeom, mul_zero, sub_zero, mul_left_comm, mul_sum_range_nat_mul_pow, hgeom, mul_zero, sub_zero,
    hpow, mul_one, inv_mul_cancel₀ hcC]

end Sawtooth

/-! ### 2. General and two-weight Fourier–Dedekind sums -/

section FourierDedekindSum

private noncomputable def zetaC (c : ℕ) (j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))

private lemma zetaC_pow_eq (c : ℕ) (j : ℕ) (n : ℤ) :
    (zetaC c j) ^ n = Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * (n : ℂ) / (c : ℂ))) := by
  rw [zetaC, ← Complex.exp_intCast_mul]
  congr 1
  ring

private lemma zetaC_pow_nat_eq_one {c : ℕ} (hc : 0 < c) (j : ℕ) : (zetaC c j) ^ c = 1 := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [← zpow_natCast, zetaC_pow_eq, Int.cast_natCast, mul_div_cancel_right₀ _ hcC,
    Complex.exp_eq_one_iff]
  exact ⟨(j : ℤ), by push_cast; ring⟩

private lemma zetaC_ne_one {c : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hjc : j < c) :
    zetaC c j ≠ 1 := by
  intro heq
  rw [zetaC, Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((j : ℂ) / (c : ℂ)) = (k : ℂ) :=
    mul_left_cancel₀ hpi (by linear_combination hk :
      2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (c : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
  have hZ : (j : ℤ) = k * (c : ℤ) := by
    exact_mod_cast (by field_simp [hcC] at hdiv; linear_combination hdiv :
      (j : ℂ) = (k : ℂ) * (c : ℂ))
  have hcZ : (0 : ℤ) < (c : ℤ) := by omega
  rcases le_or_gt k 0 with hk0 | hk1
  · have : k * (c : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hcZ.le
    omega
  · have : (c : ℤ) ≤ k * (c : ℤ) := le_mul_of_one_le_left hcZ.le hk1
    omega

private lemma zetaC_ne_zero (c j : ℕ) : zetaC c j ≠ 0 := Complex.exp_ne_zero _

private lemma zetaC_zpow_ne_one_of_isCoprime {c : ℕ} {j : ℕ} (hj1 : 1 ≤ j) (hjc : j < c)
    {a : ℤ} (ha : IsCoprime a (c : ℤ)) : (zetaC c j) ^ a ≠ 1 := by
  have hc : 0 < c := by omega
  intro hpow
  obtain ⟨u, v, huv⟩ := ha
  have hpc : (zetaC c j) ^ (c : ℤ) = 1 := by
    rw [zpow_natCast]; exact zetaC_pow_nat_eq_one hc j
  have h1 : zetaC c j = ((zetaC c j) ^ a) ^ u * ((zetaC c j) ^ (c : ℤ)) ^ v := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ (zetaC_ne_zero c j),
      show a * u + (c : ℤ) * v = 1 by linear_combination huv, zpow_one]
  rw [hpow, hpc, one_zpow, one_zpow, mul_one] at h1
  exact zetaC_ne_one hj1 hjc h1

private lemma zetaC_injOn_range (c : ℕ) : Set.InjOn (zetaC c) (Finset.range c : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hc : 0 < c := by omega
  have hdiff : zetaC c (max j₁ j₂ - min j₁ j₂) = 1 := by
    rcases le_total j₁ j₂ with h | h
    · have hmul : zetaC c (j₂ - j₁) * zetaC c j₁ = zetaC c j₂ := by
        rw [zetaC, zetaC, zetaC, ← Complex.exp_add]
        congr 1; rw [Nat.cast_sub h]; ring
      rw [max_eq_right h, min_eq_left h]
      have : zetaC c (j₂ - j₁) * zetaC c j₁ = 1 * zetaC c j₁ := by rw [hmul, heq, one_mul]
      exact mul_right_cancel₀ (zetaC_ne_zero c j₁) this
    · have hmul : zetaC c (j₁ - j₂) * zetaC c j₂ = zetaC c j₁ := by
        rw [zetaC, zetaC, zetaC, ← Complex.exp_add]
        congr 1; rw [Nat.cast_sub h]; ring
      rw [max_eq_left h, min_eq_right h]
      have : zetaC c (j₁ - j₂) * zetaC c j₂ = 1 * zetaC c j₂ := by rw [hmul, ← heq, one_mul]
      exact mul_right_cancel₀ (zetaC_ne_zero c j₂) this
  have hzero : max j₁ j₂ - min j₁ j₂ = 0 := by
    by_contra hne
    exact zetaC_ne_one (Nat.pos_of_ne_zero hne) (by omega) hdiff
  omega

private lemma sum_range_zetaC_zpow_eq_ite {c : ℕ} (hc : 0 < c) (E : ℤ) :
    (c : ℂ)⁻¹ * ∑ j ∈ Finset.range c, (zetaC c j) ^ E =
      if (c : ℤ) ∣ E then 1 else 0 := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((E : ℂ) / (c : ℂ)))
  have hpt : ∀ j : ℕ, (zetaC c j) ^ E = w ^ j := fun j ↦ by
    rw [zetaC_pow_eq, ← Complex.exp_natCast_mul]
    congr 1; ring
  have hwc : w ^ c = 1 := by
    rw [← Complex.exp_natCast_mul, show (c : ℂ) * (2 * Real.pi * Complex.I * ((E : ℂ) / (c : ℂ))) =
      (E : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hcC], Complex.exp_eq_one_iff]
    exact ⟨E, by ring⟩
  simp_rw [hpt]
  by_cases hdvd : (c : ℤ) ∣ E
  · obtain ⟨k, hk⟩ := hdvd
    have hw1 : w = 1 := by
      dsimp only [w]
      rw [hk, Int.cast_mul, Int.cast_natCast, show (2 * Real.pi * Complex.I *
        ((c : ℂ) * (k : ℂ) / (c : ℂ))) = (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hcC],
        Complex.exp_eq_one_iff]
      exact ⟨k, rfl⟩
    rw [ite_eq_left ⟨k, hk⟩, hw1]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel₀ hcC]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv := mul_left_cancel₀ hpi (by linear_combination hk :
        2 * (Real.pi : ℂ) * Complex.I * ((E : ℂ) / (c : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
      have hZ : E = (c : ℤ) * k := by
        exact_mod_cast (by field_simp [hcC] at hdiv; linear_combination hdiv : (E : ℂ) = c * k)
      exact hdvd ⟨k, hZ⟩
    have hsum0 : ∑ j ∈ Finset.range c, w ^ j = 0 := by
      have hm : (w - 1) * ∑ j ∈ Finset.range c, w ^ j = 0 := by
        rw [mul_geom_sum, hwc, sub_self]
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hw_ne)
    rw [ite_eq_right hdvd, hsum0, mul_zero]

/-- The **Fourier–Dedekind sum**
$\sigma_t((c_i)_{i \in \iota}; c) = \frac{1}{c} \sum_{\lambda^c = 1 \ne \lambda}
\frac{\lambda^t}{\prod_{i \in \iota} (\lambda^{c_i} - 1)}$,
returning `0` at modulus `c = 0` or `c = 1`. -/
noncomputable def fourierDedekindSum {ι : Type*} [Fintype ι]
    (t : ℤ) (cs : ι → ℤ) (c : ℕ) : ℂ :=
  if c = 0 then 0 else
    (c : ℂ)⁻¹ *
      ∑ j ∈ Finset.Ico 1 c,
        (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))) ^ t /
          ∏ i : ι,
            ((Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))) ^ (cs i) - 1)

/-- Definitional expansion of `GaussSum.fourierDedekindSum`. -/
theorem fourierDedekindSum_def {ι : Type*} [Fintype ι] (t : ℤ) (cs : ι → ℤ) (c : ℕ) :
    fourierDedekindSum t cs c =
      if c = 0 then 0 else
        (c : ℂ)⁻¹ *
          ∑ j ∈ Finset.Ico 1 c,
            (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))) ^ t /
              ∏ i : ι,
                ((Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))) ^ (cs i) - 1) :=
  rfl

/-- At modulus `c = 0`, `GaussSum.fourierDedekindSum` vanishes. -/
@[simp, grind =]
theorem fourierDedekindSum_zero {ι : Type*} [Fintype ι] (t : ℤ) (cs : ι → ℤ) :
    fourierDedekindSum t cs 0 = 0 := by
  simp [fourierDedekindSum_def]

/-- At modulus `c = 1`, `GaussSum.fourierDedekindSum` vanishes. -/
@[simp, grind =]
theorem fourierDedekindSum_one {ι : Type*} [Fintype ι] (t : ℤ) (cs : ι → ℤ) :
    fourierDedekindSum t cs 1 = 0 := by
  simp [fourierDedekindSum_def]

/-- Shift periodicity modulo `c`: `fourierDedekindSum (t + q * c) cs c = fourierDedekindSum t cs c`.
-/
@[simp, grind =]
theorem fourierDedekindSum_add_mul_modulus {ι : Type*} [Fintype ι] (t q : ℤ) (cs : ι → ℤ)
    (c : ℕ) : fourierDedekindSum (t + q * (c : ℤ)) cs c = fourierDedekindSum t cs c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hc : 0 < c := Nat.pos_of_ne_zero hc0
  rw [fourierDedekindSum_def, fourierDedekindSum_def, ite_eq_right hc0, ite_eq_right hc0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (zetaC c j) ^ (c : ℤ) = 1 := by rw [zpow_natCast]; exact zetaC_pow_nat_eq_one hc j
  change (zetaC c j) ^ (t + q * (c : ℤ)) / _ = (zetaC c j) ^ t / _
  rw [zpow_add₀ (zetaC_ne_zero c j), mul_comm q (c : ℤ), zpow_mul, hpow, one_zpow, mul_one]

/-- Reindexing weights along an equivalence preserves `GaussSum.fourierDedekindSum`. -/
theorem fourierDedekindSum_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (t : ℤ) (cs : ι → ℤ) (c : ℕ) :
    fourierDedekindSum t (cs ∘ e) c = fourierDedekindSum t cs c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [fourierDedekindSum_def, fourierDedekindSum_def, ite_eq_right hc0, ite_eq_right hc0]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact e.prod_comp fun i ↦ (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (c : ℂ)))) ^ cs i - 1

/-- Equivalence between `fourierDedekindSum` and summation over `rootsOfUnity c ℂ` minus `1`. -/
theorem fourierDedekindSum_eq_sum_rootsOfUnity {ι : Type*} [Fintype ι]
    {c : ℕ} [NeZero c] [Fintype (rootsOfUnity c ℂ)] (t : ℤ) (cs : ι → ℤ) :
    fourierDedekindSum t cs c =
      (c : ℂ)⁻¹ *
        ∑ μ ∈ Finset.univ.erase (1 : rootsOfUnity c ℂ),
          (((μ : ℂˣ) : ℂ) ^ t / ∏ i : ι, (((μ : ℂˣ) : ℂ) ^ (cs i) - 1)) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  rw [fourierDedekindSum_def, ite_eq_right hc.ne']
  congr 1
  let toU (j : ℕ) : rootsOfUnity c ℂ :=
    ⟨Units.mk0 (zetaC c j) (zetaC_ne_zero c j), by
      rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
      exact zetaC_pow_nat_eq_one hc j⟩
  refine Finset.sum_bij (fun j _ ↦ toU j) ?_ ?_ ?_ (fun j _ ↦ rfl)
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjc⟩
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
    have hval := congrArg (fun x : rootsOfUnity c ℂ ↦ ((x : ℂˣ) : ℂ)) heq
    exact zetaC_ne_one hj1 hjc hval
  · intro j₁ hj₁ j₂ hj₂ heq
    rcases Finset.mem_Ico.mp hj₁ with ⟨_, hj₁c⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨_, hj₂c⟩
    have hval := congrArg (fun x : rootsOfUnity c ℂ ↦ ((x : ℂˣ) : ℂ)) heq
    exact zetaC_injOn_range c (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₁c))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₂c)) hval
  · intro μ hμ
    rw [Finset.mem_erase] at hμ
    have hmem := (Complex.mem_rootsOfUnity c μ.val).mp μ.property
    obtain ⟨j, hjc, hj_eq⟩ := hmem
    have hj_ne0 : j ≠ 0 := by
      rintro rfl; apply hμ.1; ext
      simpa using hj_eq.symm
    refine ⟨j, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj_ne0, hjc⟩, ?_⟩
    ext; exact hj_eq

private lemma unique_residue_dvd_of_modEq_one {c : ℕ} (hc : 0 < c) {a aInv b t : ℤ}
    (haInv : a * aInv ≡ 1 [ZMOD (c : ℤ)]) (m : ℤ) :
    let r0 : ℕ := ((-aInv * (b * m + t)) % (c : ℤ)).toNat
    r0 ∈ Finset.range c ∧
      (∀ r ∈ Finset.range c, ((c : ℤ) ∣ a * (r : ℤ) + b * m + t ↔ r = r0)) ∧
      ((r0 : ℤ) ≡ -aInv * (b * m + t) [ZMOD (c : ℤ)]) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
  let r0 : ℕ := ((-aInv * (b * m + t)) % (c : ℤ)).toNat
  have hr0Z : (r0 : ℤ) = (-aInv * (b * m + t)) % (c : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hcZ.ne')
  have hr0_lt : r0 < c := Nat.cast_lt.mp (hr0Z.symm ▸ Int.emod_lt_of_pos _ hcZ)
  have hr0_mod : (r0 : ℤ) ≡ -aInv * (b * m + t) [ZMOD (c : ℤ)] := by
    rw [Int.ModEq, hr0Z, Int.emod_emod]
  refine ⟨Finset.mem_range.mpr hr0_lt, fun r hr ↦ ⟨fun hdvd ↦ ?_, fun hreq ↦ ?_⟩, hr0_mod⟩
  · have hr_lt : r < c := Finset.mem_range.mp hr
    obtain ⟨q, hq⟩ := hdvd
    have hmul : a * (r : ℤ) ≡ -(b * m + t) [ZMOD (c : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩
    have hcongr : (r : ℤ) ≡ -aInv * (b * m + t) [ZMOD (c : ℤ)] := by
      calc (r : ℤ) ≡ 1 * (r : ℤ) [ZMOD (c : ℤ)] := by rw [one_mul]
        _ ≡ (a * aInv) * (r : ℤ) [ZMOD (c : ℤ)] := Int.ModEq.mul_right _ haInv.symm
        _ = aInv * (a * (r : ℤ)) := by ring
        _ ≡ aInv * -(b * m + t) [ZMOD (c : ℤ)] := Int.ModEq.mul_left _ hmul
        _ = -aInv * (b * m + t) := by ring
    have hrr0 : (r : ℤ) ≡ (r0 : ℤ) [ZMOD (c : ℤ)] := hcongr.trans hr0_mod.symm
    obtain ⟨k, hk⟩ := hrr0.symm.dvd
    have hrl : (r : ℤ) < c := mod_cast hr_lt
    have hr0l : (r0 : ℤ) < c := mod_cast hr0_lt
    have hk_lt : k < 1 := by nlinarith
    have hk_gt : -1 < k := by nlinarith
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    have hrr0_eq : (r : ℤ) = (r0 : ℤ) := sub_eq_zero.mp hk
    exact Nat.cast_inj.mp hrr0_eq
  · subst hreq
    obtain ⟨q, hq⟩ := haInv.symm.dvd
    obtain ⟨s, hs⟩ := hr0_mod.dvd
    refine ⟨a * (-s) - (b * m + t) * q, ?_⟩
    have h1 : a * aInv = 1 + (c : ℤ) * q := by linear_combination hq
    have h2 : (r0 : ℤ) = -aInv * (b * m + t) - (c : ℤ) * s := by linear_combination -hs
    rw [h2]; linear_combination -(b * m + t) * h1

/-- **Periodic sawtooth representation of two-weight Fourier–Dedekind sums**:
for `0 < c`, `a * aInv ≡ 1 [ZMOD c]`, and `IsCoprime b c`,
$\sigma_t(a, b; c) = \sum_{m=0}^{c-1} \bigl((-a^{-1}(b m + t))/c\bigr) ((m/c)) - \frac{1}{4c}$. -/
theorem fourierDedekindSum_two_eq_sum_sawtooth {c : ℕ} (hc : 0 < c) {a b aInv t : ℤ}
    (haInv : a * aInv ≡ 1 [ZMOD (c : ℤ)]) (hcb : IsCoprime b (c : ℤ)) :
    fourierDedekindSum t ![a, b] c =
      ((∑ m ∈ Finset.range c,
          sawtooth (((-aInv * (b * (m : ℤ) + t) : ℤ) : ℝ) / (c : ℝ)) *
            sawtooth ((m : ℝ) / (c : ℝ)) - 1 / (4 * (c : ℝ)) : ℝ) : ℂ) := by
  have hca : IsCoprime a (c : ℤ) := by
    obtain ⟨q, hq⟩ := haInv.symm.dvd
    exact ⟨aInv, -q, by linear_combination hq⟩
  rw [fourierDedekindSum_def, ite_eq_right hc.ne']
  have hprod_eq : ∀ j ∈ Finset.Ico 1 c,
      (zetaC c j) ^ t / ∏ i : Fin 2, ((zetaC c j) ^ (![a, b] i) - 1) =
        (zetaC c j) ^ t *
          (∑ r ∈ Finset.range c, (sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ a) ^ r) *
          (∑ m ∈ Finset.range c, (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ b) ^ m) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjc⟩
    have ha_pow : ((zetaC c j) ^ a) ^ c = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zetaC_pow_nat_eq_one hc j,
        one_zpow]
    have hb_pow : ((zetaC c j) ^ b) ^ c = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zetaC_pow_nat_eq_one hc j,
        one_zpow]
    have hta := mul_sum_sawtooth_mul_pow_eq_one hc ha_pow
      (zetaC_zpow_ne_one_of_isCoprime hj1 hjc hca)
    have htb := mul_sum_sawtooth_mul_pow_eq_one hc hb_pow
      (zetaC_zpow_ne_one_of_isCoprime hj1 hjc hcb)
    have ha_ne : (zetaC c j) ^ a - 1 ≠ 0 :=
      sub_ne_zero.mpr (zetaC_zpow_ne_one_of_isCoprime hj1 hjc hca)
    have hb_ne : (zetaC c j) ^ b - 1 ≠ 0 :=
      sub_ne_zero.mpr (zetaC_zpow_ne_one_of_isCoprime hj1 hjc hcb)
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hinv_a : 1 / ((zetaC c j) ^ a - 1) =
        ∑ r ∈ Finset.range c, (sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ a) ^ r := by
      rw [div_eq_iff ha_ne, mul_comm]; exact hta.symm
    have hinv_b : 1 / ((zetaC c j) ^ b - 1) =
        ∑ m ∈ Finset.range c, (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ b) ^ m := by
      rw [div_eq_iff hb_ne, mul_comm]; exact htb.symm
    rw [div_eq_mul_inv, mul_inv, ← one_div, ← one_div, hinv_a, hinv_b]; ring
  change (c : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 c,
      (zetaC c j) ^ t / ∏ i : Fin 2, ((zetaC c j) ^ (![a, b] i) - 1) = _
  rw [Finset.sum_congr rfl hprod_eq]
  let G : ℕ → ℂ := fun j ↦ (zetaC c j) ^ t *
      (∑ r ∈ Finset.range c, (sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ a) ^ r) *
      (∑ m ∈ Finset.range c, (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ) * ((zetaC c j) ^ b) ^ m)
  have hrange : ∑ j ∈ Finset.range c, G j = G 0 + ∑ j ∈ Finset.Ico 1 c, G j := by
    have hsplit : Finset.range c = insert 0 (Finset.Ico 1 c) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hG0 : G 0 = (1 / 4 : ℂ) := by
    have hz0 : zetaC c 0 = 1 := by simp [zetaC]
    simp only [G, hz0, one_zpow, one_pow, mul_one, one_mul, ← Complex.ofReal_sum,
      sum_range_sawtooth_div hc]
    norm_num
  have hfull : (c : ℂ)⁻¹ * ∑ j ∈ Finset.range c, G j =
      ∑ m ∈ Finset.range c,
        ((sawtooth (((-aInv * (b * (m : ℤ) + t) : ℤ) : ℝ) / (c : ℝ)) : ℂ) *
          (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ)) := by
    have hrew : ∀ j ∈ Finset.range c,
        G j = ∑ m ∈ Finset.range c, ∑ r ∈ Finset.range c,
          ((sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ)) *
            (zetaC c j) ^ (a * (r : ℤ) + b * (m : ℤ) + t) := fun j _ ↦ by
      dsimp only [G]
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpow : (zetaC c j) ^ (a * (r : ℤ) + b * (m : ℤ) + t) =
          (zetaC c j) ^ t * ((zetaC c j) ^ a) ^ r * ((zetaC c j) ^ b) ^ m := by
        rw [zpow_add₀ (zetaC_ne_zero c j), zpow_add₀ (zetaC_ne_zero c j),
          ← zpow_natCast ((zetaC c j) ^ a) r, ← zpow_natCast ((zetaC c j) ^ b) m,
          ← zpow_mul, ← zpow_mul]
        ring
      rw [hpow]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ r ∈ Finset.range c,
        (c : ℂ)⁻¹ * ∑ j ∈ Finset.range c,
          ((sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ)) *
            (zetaC c j) ^ (a * (r : ℤ) + b * (m : ℤ) + t) =
          ((sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ)) *
            (if (c : ℤ) ∣ a * (r : ℤ) + b * (m : ℤ) + t then 1 else 0) := fun r _ ↦ by
      rw [← Finset.mul_sum, mul_left_comm, sum_range_zetaC_zpow_eq_ite hc]
    rw [Finset.sum_congr rfl hinner]
    obtain ⟨hr0_mem, hr0_uniq, hr0_mod⟩ :=
      unique_residue_dvd_of_modEq_one hc (b := b) (t := t) haInv (m : ℤ)
    have hsingle : ∀ r ∈ Finset.range c,
        ((sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ)) *
          (if (c : ℤ) ∣ a * (r : ℤ) + b * (m : ℤ) + t then 1 else 0) =
          if r = (((-aInv * (b * (m : ℤ) + t)) % (c : ℤ)).toNat) then
            (sawtooth ((r : ℝ) / (c : ℝ)) : ℂ) * (sawtooth ((m : ℝ) / (c : ℝ)) : ℂ) else 0 := by
      intro r hr
      by_cases hdvd : (c : ℤ) ∣ a * (r : ℤ) + b * (m : ℤ) + t
      · rw [ite_eq_left hdvd, ite_eq_left ((hr0_uniq r hr).mp hdvd), mul_one]
      · rw [ite_eq_right hdvd, ite_eq_right (fun heq ↦ hdvd ((hr0_uniq r hr).mpr heq)), mul_zero]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq', ite_eq_left hr0_mem]
    congr 1
    exact congrArg Complex.ofReal (sawtooth_div_eq_of_modEq hc hr0_mod)
  have hsub : (c : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 c, G j =
      (c : ℂ)⁻¹ * ∑ j ∈ Finset.range c, G j - (c : ℂ)⁻¹ * G 0 := by
    rw [hrange, mul_add]; ring
  rw [hsub, hfull, hG0]
  push_cast
  ring

/-- The imaginary part of a two-weight Fourier–Dedekind sum `fourierDedekindSum t ![a, b] c`
vanishes when `0 < c`, `IsCoprime a c`, and `IsCoprime b c`. -/
theorem fourierDedekindSum_two_im_eq_zero {c : ℕ} (hc : 0 < c) {a b t : ℤ}
    (hca : IsCoprime a (c : ℤ)) (hcb : IsCoprime b (c : ℤ)) :
    (fourierDedekindSum t ![a, b] c).im = 0 := by
  obtain ⟨u, v, huv⟩ := hca
  have haInv : a * u ≡ 1 [ZMOD (c : ℤ)] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
  rw [fourierDedekindSum_two_eq_sum_sawtooth hc haInv hcb, Complex.ofReal_im]

private lemma sum_zmod_eq_sum_range {c : ℕ} [NeZero c] (φ : ℕ → ℝ) :
    ∑ z : ZMod c, φ z.val = ∑ r ∈ Finset.range c, φ r := by
  refine Finset.sum_bij (fun z _ ↦ z.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z _
    exact Finset.mem_range.mpr (ZMod.val_lt z)
  · intro z₁ _ z₂ _ h
    exact ZMod.val_injective c h
  · intro r hr
    refine ⟨(r : ZMod c), Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)

/-- **Quadratic lower bound on two-weight Fourier–Dedekind sums**: for `0 < c`, `IsCoprime a c`,
and `IsCoprime b c`, `-(c : ℝ) / 12 - 5 / (12 * c) ≤ (fourierDedekindSum t ![a, b] c).re`. -/
theorem neg_le_re_fourierDedekindSum_two {c : ℕ} (hc : 0 < c) {a b t : ℤ}
    (hca : IsCoprime a (c : ℤ)) (hcb : IsCoprime b (c : ℤ)) :
    -(c : ℝ) / 12 - 5 / (12 * (c : ℝ)) ≤ (fourierDedekindSum t ![a, b] c).re := by
  have : NeZero c := ⟨hc.ne'⟩
  obtain ⟨u, v, huv⟩ := hca
  have haInv : a * u ≡ 1 [ZMOD (c : ℤ)] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -huv⟩
  rw [fourierDedekindSum_two_eq_sum_sawtooth hc haInv hcb, Complex.ofReal_re]
  let f : ℕ → ℝ := fun m ↦ sawtooth (((-u * (b * (m : ℤ) + t) : ℤ) : ℝ) / (c : ℝ))
  let g : ℕ → ℝ := fun m ↦ sawtooth ((m : ℝ) / (c : ℝ))
  have hpt : ∀ m ∈ Finset.range c, -1 / 2 * (f m ^ 2 + g m ^ 2) ≤ f m * g m := fun m _ ↦ by
    nlinarith [sq_nonneg (f m + g m)]
  have huc : IsCoprime (-u) (c : ℤ) := ⟨-a, v, by linear_combination huv⟩
  obtain ⟨x, y, hxy⟩ := huc.mul_left hcb
  let e : ZMod c ≃ ZMod c :=
    { toFun := fun z ↦ ((-u * b : ℤ) : ZMod c) * z + ((-u * t : ℤ) : ZMod c)
      invFun := fun z ↦ (x : ZMod c) * (z - ((-u * t : ℤ) : ZMod c))
      left_inv := fun z ↦ by
        have hx1 : (x : ZMod c) * ((-u * b : ℤ) : ZMod c) = 1 := by
          have hmod : x * (-u * b) ≡ 1 [ZMOD (c : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨y, by linear_combination -hxy⟩
          exact_mod_cast (ZMod.intCast_eq_intCast_iff _ 1 c).mpr hmod
        calc (x : ZMod c) * (((-u * b : ℤ) : ZMod c) * z + ((-u * t : ℤ) : ZMod c) -
              ((-u * t : ℤ) : ZMod c))
          _ = ((x : ZMod c) * ((-u * b : ℤ) : ZMod c)) * z := by ring
          _ = z := by rw [hx1, one_mul]
      right_inv := fun z ↦ by
        have hx1 : ((-u * b : ℤ) : ZMod c) * (x : ZMod c) = 1 := by
          have hmod : (-u * b) * x ≡ 1 [ZMOD (c : ℤ)] :=
            Int.modEq_iff_dvd.mpr ⟨y, by linear_combination -hxy⟩
          exact_mod_cast (ZMod.intCast_eq_intCast_iff _ 1 c).mpr hmod
        calc ((-u * b : ℤ) : ZMod c) * ((x : ZMod c) * (z - ((-u * t : ℤ) : ZMod c))) +
              ((-u * t : ℤ) : ZMod c)
          _ = (((-u * b : ℤ) : ZMod c) * (x : ZMod c)) * (z - ((-u * t : ℤ) : ZMod c)) +
              ((-u * t : ℤ) : ZMod c) := by ring
          _ = z := by rw [hx1, one_mul]; ring }
  have hsum_f : ∑ m ∈ Finset.range c, f m ^ 2 = ∑ r ∈ Finset.range c, g r ^ 2 := by
    rw [← sum_zmod_eq_sum_range (fun r ↦ g r ^ 2),
      ← sum_zmod_eq_sum_range (fun m ↦ f m ^ 2), ← Equiv.sum_comp e.symm]
    refine Fintype.sum_congr _ _ fun z ↦ ?_
    have hsym : ((z.val : ℤ)) ≡ -u * (b * ((e.symm z).val : ℤ) + t) [ZMOD (c : ℤ)] := by
      simpa using (show ((e (e.symm z)).val : ℤ) ≡ -u * (b * ((e.symm z).val : ℤ) + t)
        [ZMOD (c : ℤ)] from by
          rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
          simp [e]; ring)
    dsimp only [g, f]
    rw [sawtooth_div_eq_of_modEq hc hsym.symm, Int.cast_natCast]
  have hsum_le : -(∑ m ∈ Finset.range c, g m ^ 2) ≤ ∑ m ∈ Finset.range c, f m * g m := by
    calc -(∑ m ∈ Finset.range c, g m ^ 2)
      _ = ∑ m ∈ Finset.range c, (-1 / 2 * (f m ^ 2 + g m ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_f]; ring
      _ ≤ ∑ m ∈ Finset.range c, f m * g m := Finset.sum_le_sum hpt
  have hsq := sum_range_sawtooth_div_sq hc
  change ∑ r ∈ Finset.range c, g r ^ 2 = _ at hsq
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  linarith [show -((c : ℝ) / 12 + 1 / (6 * (c : ℝ))) - 1 / (4 * (c : ℝ)) =
    -(c : ℝ) / 12 - 5 / (12 * (c : ℝ)) by field_simp [hcR]; ring]

/-- Concrete benchmark evaluation: $\sigma_1(1, 1; 2) = -1 / 8$. -/
theorem fourierDedekindSum_one_one_two :
    fourierDedekindSum 1 ![1, 1] 2 = (-1 / 8 : ℂ) := by
  rw [fourierDedekindSum_def, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, Nat.cast_one, Nat.cast_ofNat]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) / (2 : ℂ))) = -1 := by
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / (2 : ℂ)) = Real.pi * Complex.I := by ring
    rw [h, Complex.exp_pi_mul_I]
  rw [hexp]; norm_num

end FourierDedekindSum

end GaussSum

/-! ### 3. Positive denumerants and Beck–Diaz–Robins three-variable formula -/

namespace Nat

section PosDenumerant

/-- The set of strictly positive integer solutions `x : ι → ℕ` to `∑ i, (a i : ℤ) * (x i : ℤ) = t`.
-/
def posDenumerantSet {ι : Type*} [Fintype ι] (a : ι → ℕ) (t : ℤ) : Set (ι → ℕ) :=
  {x : ι → ℕ | (∀ i, 0 < x i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = t}

/-- Definitional expansion of `Nat.posDenumerantSet`. -/
theorem posDenumerantSet_def {ι : Type*} [Fintype ι] (a : ι → ℕ) (t : ℤ) :
    posDenumerantSet a t = {x : ι → ℕ | (∀ i, 0 < x i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = t} := rfl

/-- Membership characterization for `Nat.posDenumerantSet`. -/
@[simp, grind =]
theorem mem_posDenumerantSet_iff {ι : Type*} [Fintype ι] {a : ι → ℕ} {t : ℤ} {x : ι → ℕ} :
    x ∈ posDenumerantSet a t ↔ (∀ i, 0 < x i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = t := Iff.rfl

/-- The strictly positive restricted partition count `p'_a(t) := (posDenumerantSet a t).ncard`. -/
noncomputable def posDenumerant {ι : Type*} [Fintype ι] (a : ι → ℕ) (t : ℤ) : ℕ :=
  (posDenumerantSet a t).ncard

/-- Definitional expansion of `Nat.posDenumerant`. -/
theorem posDenumerant_def {ι : Type*} [Fintype ι] (a : ι → ℕ) (t : ℤ) :
    posDenumerant a t = (posDenumerantSet a t).ncard := rfl

/-- Shift bijection: `posDenumerant a t = denumerant a (t - ∑ i, a i)`. -/
theorem posDenumerant_eq_denumerant_sub {ι : Type*} [Fintype ι] (a : ι → ℕ) (t : ℤ) :
    posDenumerant a t = denumerant a (t - ∑ i, (a i : ℤ)) := by
  rw [posDenumerant_def, denumerant_def]
  refine Set.BijOn.ncard_eq (f := fun x i ↦ x i - 1) ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx_pos, hx_sum⟩
    rw [mem_coinRepSet_iff]
    have hpt : ∀ i : ι, (a i : ℤ) * ((x i - 1 : ℕ) : ℤ) = (a i : ℤ) * (x i : ℤ) - (a i : ℤ) := by
      intro i
      rw [Nat.cast_sub (hx_pos i), Nat.cast_one]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hx_sum]
  · intro x₁ hx₁ x₂ hx₂ heq
    ext i
    have h1 : x₁ i - 1 = x₂ i - 1 := congrFun heq i
    have hx1 : 0 < x₁ i := hx₁.1 i
    have hx2 : 0 < x₂ i := hx₂.1 i
    omega
  · intro y hy
    rw [mem_coinRepSet_iff] at hy
    refine ⟨fun i ↦ y i + 1, ⟨fun _ ↦ Nat.succ_pos _, ?_⟩, funext fun _ ↦ Nat.add_sub_cancel _ 1⟩
    have hpt : ∀ i : ι, (a i : ℤ) * ((y i + 1 : ℕ) : ℤ) = (a i : ℤ) * (y i : ℤ) + (a i : ℤ) := by
      intro i; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, hy]; ring

/-- For negative target `t < 0`, `Nat.posDenumerant a t` vanishes. -/
@[simp, grind =]
theorem posDenumerant_of_neg {ι : Type*} [Fintype ι] (a : ι → ℕ) {t : ℤ} (ht : t < 0) :
    posDenumerant a t = 0 := by
  rw [posDenumerant_eq_denumerant_sub]
  refine denumerant_of_neg a ?_
  have hsum : (0 : ℤ) ≤ ∑ i : ι, (a i : ℤ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  omega

/-- On a nonempty finite index set with strictly positive generators `a i`, `posDenumerant a t = 0`
for all `t ≤ 0`. -/
@[simp, grind =]
theorem posDenumerant_of_le_zero {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) {t : ℤ} (ht : t ≤ 0) : posDenumerant a t = 0 := by
  rw [posDenumerant_eq_denumerant_sub]
  refine denumerant_of_neg a ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos : (0 : ℤ) < ∑ i : ι, (a i : ℤ) :=
    Finset.sum_pos' (fun i _ ↦ Nat.cast_nonneg _) ⟨i₀, Finset.mem_univ i₀, mod_cast ha i₀⟩
  omega

end PosDenumerant

section BeckDiazRobinsThree

open Polynomial Finset GaussSum

private noncomputable def unitGeomPoly (d : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range d, X ^ j

private lemma natDegree_unitGeomPoly_le (d : ℕ) : (unitGeomPoly d).natDegree ≤ d - 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [unitGeomPoly]
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    exact le_trans (natDegree_X_pow_le j) (by have := Finset.mem_range.mp hj; omega)

private lemma one_sub_X_mul_unitGeomPoly (d : ℕ) :
    (1 - X : ℂ[X]) * unitGeomPoly d = 1 - X ^ d := by
  rw [unitGeomPoly, ← neg_sub X 1, neg_mul, mul_geom_sum]; ring

private lemma eval_unitGeomPoly_at_root {d : ℕ} {μ : ℂ}
    (hpow : μ ^ d = 1) (hne : μ ≠ 1) : (unitGeomPoly d).eval μ = 0 := by
  have h := congrArg (fun p : ℂ[X] ↦ p.eval μ) (one_sub_X_mul_unitGeomPoly d)
  simp only [eval_mul, eval_sub, eval_one, eval_X, eval_pow, hpow, sub_self] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) (h.trans (mul_zero _).symm)

private lemma coeff_zero_one_sub_X_pow : ∀ d : ℕ, ((1 - X : ℂ[X]) ^ d).coeff 0 = 1
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ]
    simp [coeff_zero_one_sub_X_pow d]

private lemma coeff_one_one_sub_X_pow : ∀ d : ℕ, ((1 - X : ℂ[X]) ^ d).coeff 1 = -(d : ℂ)
  | 0 => by simp [coeff_one]
  | d + 1 => by
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_one_one_sub_X_pow d,
      coeff_mul_X, coeff_zero_one_sub_X_pow d]
    push_cast; ring

private lemma coeff_two_one_sub_X_pow :
    ∀ d : ℕ, ((1 - X : ℂ[X]) ^ d).coeff 2 = (d : ℂ) * ((d : ℂ) - 1) / 2
  | 0 => by simp [coeff_one]
  | d + 1 => by
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_two_one_sub_X_pow d,
      coeff_mul_X, coeff_one_one_sub_X_pow d]
    push_cast; ring

private lemma coeff_zero_unitGeomPoly_comp (d : ℕ) :
    ((unitGeomPoly d).comp (1 - X)).coeff 0 = (d : ℂ) := by
  rw [unitGeomPoly, Polynomial.sum_comp]
  simp only [pow_comp, X_comp, finsetSum_coeff, coeff_zero_one_sub_X_pow]
  simp

private lemma coeff_one_unitGeomPoly_comp (d : ℕ) :
    ((unitGeomPoly d).comp (1 - X)).coeff 1 = -((d : ℂ) * ((d : ℂ) - 1) / 2) := by
  rw [unitGeomPoly, Polynomial.sum_comp]
  simp only [pow_comp, X_comp, finsetSum_coeff, coeff_one_one_sub_X_pow]
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma coeff_two_unitGeomPoly_comp (d : ℕ) :
    ((unitGeomPoly d).comp (1 - X)).coeff 2 =
      (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) / 6 := by
  rw [unitGeomPoly, Polynomial.sum_comp]
  simp only [pow_comp, X_comp, finsetSum_coeff, coeff_two_one_sub_X_pow]
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma coeff_one_mul_poly (p q : ℂ[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private lemma coeff_two_mul_poly (p q : ℂ[X]) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp; ring

private noncomputable def sigmaPoly (a b c : ℕ) : ℂ[X] :=
  if c = 0 then 0 else
    C ((c : ℂ)⁻¹) * ∑ j ∈ Finset.Ico 1 c,
      C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
        ((1 - X ^ a) * (1 - X ^ b) *
          ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k)

private lemma natDegree_sigmaPoly_lt {a b c : ℕ} (hc : 0 < c) :
    (sigmaPoly a b c).natDegree < a + b + c := by
  rw [sigmaPoly, ite_eq_right hc.ne']
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  have hterm : ∀ j ∈ Finset.Ico 1 c,
      (C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
        ((1 - X ^ a) * (1 - X ^ b) *
          ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k)).natDegree ≤ a + b + (c - 1) := by
    intro j _
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1a : (1 - X ^ a : ℂ[X]).natDegree ≤ a :=
      le_trans (natDegree_sub_le _ _) (max_le (by simp) (natDegree_X_pow_le a))
    have h1b : (1 - X ^ b : ℂ[X]).natDegree ≤ b :=
      le_trans (natDegree_sub_le _ _) (max_le (by simp) (natDegree_X_pow_le b))
    have h1 : ((1 - X ^ a : ℂ[X]) * (1 - X ^ b)).natDegree ≤ a + b :=
      natDegree_mul_le.trans (add_le_add h1a h1b)
    have h2 : (∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k : ℂ[X]).natDegree ≤ c - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (natDegree_C_mul_le _ _).trans (le_trans (natDegree_X_pow_le k)
          (by have := Finset.mem_range.mp hk; omega))
    exact add_le_add h1 h2
  exact (natDegree_sum_le_of_forall_le _ _ hterm).trans_lt (by omega)

private lemma one_sub_lam_mul_X_mul_sum_geom {c : ℕ} {lam : ℂ} (hpow : lam ^ c = 1) :
    ((1 - C lam * X : ℂ[X]) * ∑ k ∈ Finset.range c, C (lam ^ k) * X ^ k) = 1 - X ^ c := by
  have hrec : ∀ n : ℕ, ((1 - C lam * X : ℂ[X]) * ∑ k ∈ Finset.range n, C (lam ^ k) * X ^ k) =
      1 - C (lam ^ n) * X ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      simp only [map_mul, map_pow]; ring
  rw [hrec c, hpow, map_one, one_mul]

private lemma X_pow_three_dvd_sigmaPoly_comp {a b c : ℕ} (hc : 0 < c) :
    X ^ 3 ∣ (sigmaPoly a b c).comp (1 - X) := by
  rw [sigmaPoly, ite_eq_right hc.ne', mul_comp, C_comp, Polynomial.sum_comp]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj ↦ ?_) _
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjc⟩
  rw [mul_comp, C_comp, mul_comp, mul_comp]
  refine dvd_mul_of_dvd_right ?_ _
  have h1 : X ∣ ((1 - X ^ a : ℂ[X]).comp (1 - X)) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_comp]; simp
  have h2 : X ∣ ((1 - X ^ b : ℂ[X]).comp (1 - X)) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_comp]; simp
  have h3 : X ∣ ((∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k : ℂ[X]).comp (1 - X)) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_comp]
    have hev : (∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k : ℂ[X]).eval
        ((1 - X : ℂ[X]).eval 0) = ∑ k ∈ Finset.range c, zetaC c j ^ k := by
      change Polynomial.evalRingHom ((1 - X : ℂ[X]).eval 0) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hev]
    have hmul : (zetaC c j - 1) * ∑ k ∈ Finset.range c, zetaC c j ^ k = 0 := by
      rw [mul_geom_sum, zetaC_pow_nat_eq_one hc j, sub_self]
    exact mul_left_cancel₀ (sub_ne_zero.mpr (zetaC_ne_one hj1 hjc)) (hmul.trans (mul_zero _).symm)
  rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
  exact mul_dvd_mul (mul_dvd_mul h1 h2) h3

private lemma eval_sigmaPoly_eq_zero_of_pow_eq_one {a b c : ℕ} (hc : 0 < c) {μ : ℂ}
    (hpow : μ ^ a = 1 ∨ μ ^ b = 1) : (sigmaPoly a b c).eval μ = 0 := by
  rw [sigmaPoly, ite_eq_right hc.ne', eval_mul, eval_C]
  change (c : ℂ)⁻¹ * Polynomial.evalRingHom μ _ = 0
  rw [map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  change (C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
    ((1 - X ^ a) * (1 - X ^ b) * ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k)).eval μ = 0
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
  rcases hpow with h | h
  · rw [h, sub_self, zero_mul, zero_mul, mul_zero]
  · rw [h, sub_self, mul_zero, zero_mul, mul_zero]

private lemma eval_sigmaPoly_self {a b c : ℕ} (hc : 0 < c) (hac : Nat.Coprime a c)
    (hbc : Nat.Coprime b c) {m : ℕ} (hm1 : 1 ≤ m) (hmc : m < c) :
    (sigmaPoly a b c).eval (zetaC c m) = zetaC c m ^ (a + b) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [sigmaPoly, ite_eq_right hc.ne', eval_mul, eval_C]
  change (c : ℂ)⁻¹ * Polynomial.evalRingHom (zetaC c m) _ = _
  rw [map_sum]
  let m' : ℕ := c - m
  have hm'1 : 1 ≤ m' := by omega
  have hm'c : m' < c := by omega
  have hm'_mem : m' ∈ Finset.Ico 1 c := Finset.mem_Ico.mpr ⟨hm'1, hm'c⟩
  have hmul_root : zetaC c m' * zetaC c m = 1 := by
    rw [zetaC, zetaC, ← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * ((m' : ℂ) / c) +
      2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / c) = (c : ℂ) / c * (2 * Real.pi * Complex.I) by
      rw [show m' = c - m by rfl, Nat.cast_sub (by omega)]; ring]
    rw [div_self hcC, one_mul, Complex.exp_two_pi_mul_I]
  have hm'_inv : zetaC c m' = (zetaC c m)⁻¹ := eq_inv_of_mul_eq_one_left hmul_root
  have hterm : ∀ j ∈ Finset.Ico 1 c,
      Polynomial.evalRingHom (zetaC c m)
        (C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
          ((1 - X ^ a) * (1 - X ^ b) * ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k)) =
        if j = m' then (c : ℂ) * zetaC c m ^ (a + b) else 0 := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjc⟩
    rw [map_mul, map_mul, map_mul, map_sum]
    simp only [coe_evalRingHom, eval_C, eval_sub, eval_one, eval_pow, eval_X, eval_mul]
    by_cases hjm' : j = m'
    · subst hjm'
      rw [ite_eq_left rfl]
      have hsum_c : ∑ k ∈ Finset.range c, zetaC c m' ^ k * zetaC c m ^ k = (c : ℂ) := by
        simp_rw [← mul_pow, hmul_root, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
      have ha_ne : zetaC c m ^ a ≠ 1 := by
        simpa [zpow_natCast] using zetaC_zpow_ne_one_of_isCoprime hm1 hmc hac.isCoprime
      have hb_ne : zetaC c m ^ b ≠ 1 := by
        simpa [zpow_natCast] using zetaC_zpow_ne_one_of_isCoprime hm1 hmc hbc.isCoprime
      have hma_ne0 : zetaC c m ^ a ≠ 0 := pow_ne_zero a (zetaC_ne_zero c m)
      have hmb_ne0 : zetaC c m ^ b ≠ 0 := pow_ne_zero b (zetaC_ne_zero c m)
      have hja : zetaC c m' ^ a - 1 = (zetaC c m ^ a)⁻¹ * (1 - zetaC c m ^ a) := by
        rw [hm'_inv, inv_pow]; field_simp [hma_ne0]
      have hjb : zetaC c m' ^ b - 1 = (zetaC c m ^ b)⁻¹ * (1 - zetaC c m ^ b) := by
        rw [hm'_inv, inv_pow]; field_simp [hmb_ne0]
      have h1a : 1 - zetaC c m ^ a ≠ 0 := sub_ne_zero.mpr ha_ne.symm
      have h1b : 1 - zetaC c m ^ b ≠ 0 := sub_ne_zero.mpr hb_ne.symm
      rw [hsum_c, hja, hjb, pow_add]
      field_simp [hma_ne0, hmb_ne0, h1a, h1b]
    · rw [ite_eq_right hjm']
      have hne_one : zetaC c j * zetaC c m ≠ 1 := by
        intro h1
        have hjeq : zetaC c j = (zetaC c m)⁻¹ := eq_inv_of_mul_eq_one_left h1
        exact hjm' (zetaC_injOn_range c (Finset.mem_coe.mpr (Finset.mem_range.mpr hjc))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hm'c)) (hjeq.trans hm'_inv.symm))
      have hpow_one : (zetaC c j * zetaC c m) ^ c = 1 := by
        rw [mul_pow, zetaC_pow_nat_eq_one hc j, zetaC_pow_nat_eq_one hc m, one_mul]
      have hsum0 : ∑ k ∈ Finset.range c, zetaC c j ^ k * zetaC c m ^ k = 0 := by
        simp_rw [← mul_pow]
        have hm : (zetaC c j * zetaC c m - 1) * ∑ k ∈ Finset.range c, (zetaC c j * zetaC c m) ^ k =
            0 := by rw [mul_geom_sum, hpow_one, sub_self]
        exact mul_left_cancel₀ (sub_ne_zero.mpr hne_one) (hm.trans (mul_zero _).symm)
      rw [hsum0, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hm'_mem,
    ← mul_assoc, inv_mul_cancel₀ hcC, one_mul]

private noncomputable def bdrPolyPart (a b c : ℕ) : ℂ[X] :=
  let aC : ℂ := (a : ℂ)
  let bC : ℂ := (b : ℂ)
  let cC : ℂ := (c : ℂ)
  let alpha2 : ℂ := 1 / (2 * aC * bC * cC)
  let alpha1 : ℂ := -(1 / 2) * (1 / (aC * bC) + 1 / (aC * cC) + 1 / (bC * cC))
  let alpha0 : ℂ :=
    (1 / 12) * (3 / aC + 3 / bC + 3 / cC + aC / (bC * cC) + bC / (aC * cC) + cC / (aC * bC))
  let c2 : ℂ := 2 * alpha2
  let c1 : ℂ := alpha1 - 3 * alpha2
  let c0 : ℂ := alpha0 - alpha1 + alpha2
  unitGeomPoly a * unitGeomPoly b * unitGeomPoly c *
    (C c2 + C c1 * (1 - X) + C c0 * (1 - X) ^ 2)

private lemma natDegree_bdrPolyPart_lt {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (bdrPolyPart a b c).natDegree < a + b + c := by
  dsimp only [bdrPolyPart]
  refine natDegree_mul_le.trans_lt ?_
  have hU : (unitGeomPoly a * unitGeomPoly b * unitGeomPoly c).natDegree ≤
      (a - 1) + (b - 1) + (c - 1) :=
    natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (natDegree_unitGeomPoly_le a) (natDegree_unitGeomPoly_le b)))
      (natDegree_unitGeomPoly_le c))
  have hQ : ∀ d₂ d₁ d₀ : ℂ, (C d₂ + C d₁ * (1 - X) + C d₀ * (1 - X) ^ 2 : ℂ[X]).natDegree ≤ 2 := by
    intro d₂ d₁ d₀
    have h1mX : (1 - X : ℂ[X]).natDegree ≤ 1 :=
      le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have hterm1 : (C d₁ * (1 - X) : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans h1mX
    have hterm2 : (C d₀ * (1 - X) ^ 2 : ℂ[X]).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h1mX))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ hterm2)
    exact le_trans (natDegree_add_le _ _) (max_le (by simp) (hterm1.trans (by omega)))
  exact (add_le_add hU (hQ _ _ _)).trans_lt (by omega)

private lemma bdr_poly_identity {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    bdrPolyPart a b c + sigmaPoly a b c + sigmaPoly a c b + sigmaPoly b c a =
      (1 - X ^ a) * (1 - X ^ b) * (1 - X ^ c) + X ^ (a + b + c) := by
  let P : ℂ[X] := bdrPolyPart a b c + sigmaPoly a b c + sigmaPoly a c b + sigmaPoly b c a
  let Q : ℂ[X] := (1 - X ^ a) * (1 - X ^ b) * (1 - X ^ c) + X ^ (a + b + c)
  let D : ℂ[X] := P - Q
  have hQ_eq : Q = 1 - X ^ a - X ^ b - X ^ c + X ^ (a + b) + X ^ (a + c) + X ^ (b + c) := by
    dsimp only [Q]; rw [show a + b + c = (a + b) + c by rfl]; simp only [pow_add]; ring
  have hQ_deg : Q.natDegree < a + b + c := by
    rw [hQ_eq]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_X_pow_le _).trans_lt (by omega)))
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_X_pow_le _).trans_lt (by omega)))
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ((natDegree_X_pow_le _).trans_lt (by omega)))
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ((natDegree_X_pow_le _).trans_lt (by omega)))
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ((natDegree_X_pow_le _).trans_lt (by omega)))
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (by simp; omega) ((natDegree_X_pow_le _).trans_lt (by omega)))
  have hP_deg : P.natDegree < a + b + c := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (natDegree_add_le _ _).trans_lt (max_lt (natDegree_bdrPolyPart_lt ha hb hc)
          (natDegree_sigmaPoly_lt hc))
      · exact (natDegree_sigmaPoly_lt hb).trans_eq (by omega)
    · exact (natDegree_sigmaPoly_lt ha).trans_eq (by omega)
  have hD_deg : D.natDegree < a + b + c := (natDegree_sub_le _ _).trans_lt (max_lt hP_deg hQ_deg)
  have hX3_dvd : X ^ 3 ∣ D.comp (1 - X) := by
    rw [X_pow_dvd_iff]
    have hD_comp : D.comp (1 - X) = (bdrPolyPart a b c).comp (1 - X) - Q.comp (1 - X) +
        (sigmaPoly a b c).comp (1 - X) + (sigmaPoly a c b).comp (1 - X) +
        (sigmaPoly b c a).comp (1 - X) := by
      dsimp only [D, P]; simp only [sub_comp, add_comp]; ring
    have hQ_comp : Q.comp (1 - X) = (1 - (1 - X) ^ a) * (1 - (1 - X) ^ b) * (1 - (1 - X) ^ c) +
        (1 - X) ^ (a + b + c) := by
      dsimp only [Q]; simp only [add_comp, mul_comp, sub_comp, one_comp, pow_comp, X_comp]
    have hQ_sub_X3 : X ^ 3 ∣ (Q.comp (1 - X) - (1 - X) ^ (a + b + c)) := by
      rw [hQ_comp, add_sub_cancel_right]
      have hx1 : X ∣ 1 - (1 - X : ℂ[X]) ^ a := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp
      have hx2 : X ∣ 1 - (1 - X : ℂ[X]) ^ b := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp
      have hx3 : X ∣ 1 - (1 - X : ℂ[X]) ^ c := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; simp
      rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul hx1 hx2) hx3
    have hσ1 := X_pow_three_dvd_sigmaPoly_comp (a := a) (b := b) hc
    have hσ2 := X_pow_three_dvd_sigmaPoly_comp (a := a) (b := c) hb
    have hσ3 := X_pow_three_dvd_sigmaPoly_comp (a := b) (b := c) ha
    have hc_poly : ∀ d < 3,
        ((bdrPolyPart a b c).comp (1 - X) - (1 - X) ^ (a + b + c)).coeff d = 0 := by
      let A := (unitGeomPoly a).comp (1 - X)
      let B := (unitGeomPoly b).comp (1 - X)
      let C' := (unitGeomPoly c).comp (1 - X)
      let alpha2 : ℂ := 1 / (2 * (a : ℂ) * (b : ℂ) * (c : ℂ))
      let alpha1 : ℂ := -(1 / 2) * (1 / ((a : ℂ) * b) + 1 / ((a : ℂ) * c) + 1 / ((b : ℂ) * c))
      let alpha0 : ℂ := (1 / 12) * (3 / (a : ℂ) + 3 / b + 3 / c +
        (a : ℂ) / (b * c) + (b : ℂ) / (a * c) + (c : ℂ) / (a * b))
      let E : ℂ[X] := C (2 * alpha2) + C (alpha1 - 3 * alpha2) * X +
        C (alpha0 - alpha1 + alpha2) * X ^ 2
      have hbdr_eq : (bdrPolyPart a b c).comp (1 - X) = A * B * C' * E := by
        dsimp only [bdrPolyPart, A, B, C', E, alpha2, alpha1, alpha0]
        simp only [mul_comp, add_comp, C_comp, sub_comp, one_comp, pow_comp, X_comp, sub_sub_cancel]
      have ha0 : A.coeff 0 = a := coeff_zero_unitGeomPoly_comp a
      have ha1 : A.coeff 1 = -((a : ℂ) * ((a : ℂ) - 1) / 2) := coeff_one_unitGeomPoly_comp a
      have ha2 : A.coeff 2 = (a : ℂ) * ((a : ℂ) - 1) * ((a : ℂ) - 2) / 6 :=
        coeff_two_unitGeomPoly_comp a
      have hb0 : B.coeff 0 = b := coeff_zero_unitGeomPoly_comp b
      have hb1 : B.coeff 1 = -((b : ℂ) * ((b : ℂ) - 1) / 2) := coeff_one_unitGeomPoly_comp b
      have hb2 : B.coeff 2 = (b : ℂ) * ((b : ℂ) - 1) * ((b : ℂ) - 2) / 6 :=
        coeff_two_unitGeomPoly_comp b
      have hc0 : C'.coeff 0 = c := coeff_zero_unitGeomPoly_comp c
      have hc1 : C'.coeff 1 = -((c : ℂ) * ((c : ℂ) - 1) / 2) := coeff_one_unitGeomPoly_comp c
      have hc2 : C'.coeff 2 = (c : ℂ) * ((c : ℂ) - 1) * ((c : ℂ) - 2) / 6 :=
        coeff_two_unitGeomPoly_comp c
      have he0 : E.coeff 0 = 2 * alpha2 := by simp [E]
      have he1 : E.coeff 1 = alpha1 - 3 * alpha2 := by
        dsimp only [E]; rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; simp
      have he2 : E.coeff 2 = alpha0 - alpha1 + alpha2 := by
        dsimp only [E]; rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; simp
      have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      intro d hd
      rw [hbdr_eq, coeff_sub]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · simp only [mul_coeff_zero, coeff_zero_one_sub_X_pow, ha0, hb0, hc0, he0]
        dsimp only [alpha2]; field_simp [haC, hbC, hcC]; ring
      · simp only [coeff_one_mul_poly, mul_coeff_zero, coeff_one_one_sub_X_pow,
          ha0, ha1, hb0, hb1, hc0, hc1, he0, he1]
        dsimp only [alpha2, alpha1]; push_cast; field_simp [haC, hbC, hcC]; ring
      · simp only [coeff_two_mul_poly, coeff_one_mul_poly, mul_coeff_zero,
          coeff_two_one_sub_X_pow, ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2, he0, he1, he2]
        dsimp only [alpha2, alpha1, alpha0]; push_cast; field_simp [haC, hbC, hcC]; ring
    intro d hd
    have hd1 : X ^ 3 ∣ ((bdrPolyPart a b c).comp (1 - X) - (1 - X) ^ (a + b + c)) :=
      X_pow_dvd_iff.mpr hc_poly
    have hsplit : D.comp (1 - X) = ((bdrPolyPart a b c).comp (1 - X) - (1 - X) ^ (a + b + c)) -
        (Q.comp (1 - X) - (1 - X) ^ (a + b + c)) + (sigmaPoly a b c).comp (1 - X) +
        (sigmaPoly a c b).comp (1 - X) + (sigmaPoly b c a).comp (1 - X) := by
      rw [hD_comp]; ring
    have hdvd_sub : X ^ 3 ∣ (((bdrPolyPart a b c).comp (1 - X) - (1 - X) ^ (a + b + c)) -
        (Q.comp (1 - X) - (1 - X) ^ (a + b + c))) := by
      obtain ⟨p₁, hp₁⟩ := hd1
      obtain ⟨p₂, hp₂⟩ := hQ_sub_X3
      exact ⟨p₁ - p₂, by rw [hp₁, hp₂]; ring⟩
    have hdvd_all : X ^ 3 ∣ D.comp (1 - X) := by
      rw [hsplit]
      exact dvd_add (dvd_add (dvd_add hdvd_sub hσ1) hσ2) hσ3
    exact X_pow_dvd_iff.mp hdvd_all d hd
  have h1mX_dvd : (1 - X : ℂ[X]) ^ 3 ∣ D := by
    obtain ⟨R₀, hR₀⟩ := hX3_dvd
    have hcomp := congrArg (fun f : ℂ[X] ↦ f.comp (1 - X)) hR₀
    have hD_back : (D.comp (1 - X)).comp (1 - X) = D := by rw [comp_assoc]; simp
    rw [hD_back, mul_comp, pow_comp, X_comp] at hcomp
    exact ⟨R₀.comp (1 - X), hcomp⟩
  by_contra hD_ne0
  obtain ⟨R, hR⟩ := h1mX_dvd
  have hR_ne : R ≠ 0 := by
    rintro rfl; rw [mul_zero] at hR; exact hD_ne0 (sub_eq_zero.mp hR)
  have hD_monic : D = (X - 1) ^ 3 * (-R) := by
    rw [hR]; have : (1 - X : ℂ[X]) ^ 3 = -((X - 1) ^ 3) := by ring
    rw [this]; ring
  have hdeg_D : D.natDegree = 3 + (-R).natDegree := by
    have hm : ((X - C (1 : ℂ)) ^ 3).Monic := (monic_X_sub_C (1 : ℂ)).pow 3
    have hdeg1 : ((X - C (1 : ℂ)) ^ 3).natDegree = 3 := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [hD_monic, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
      hm.natDegree_mul' (neg_ne_zero.mpr hR_ne), hdeg1]
  have hR_deg : (-R).natDegree + 3 < a + b + c := by omega
  let S_c : Finset ℂ := (Finset.Ico 1 c).image (zetaC c)
  let S_b : Finset ℂ := (Finset.Ico 1 b).image (zetaC b)
  let S_a : Finset ℂ := (Finset.Ico 1 a).image (zetaC a)
  have hcard_c : S_c.card = c - 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦
        zetaC_injOn_range c (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hy).2)) hxy),
      Nat.card_Ico]
  have hcard_b : S_b.card = b - 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦
        zetaC_injOn_range b (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hy).2)) hxy),
      Nat.card_Ico]
  have hcard_a : S_a.card = a - 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦
        zetaC_injOn_range a (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hy).2)) hxy),
      Nat.card_Ico]
  have hdisj_of_coprime : ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ → Nat.Coprime d₁ d₂ →
      Disjoint ((Finset.Ico 1 d₁).image (zetaC d₁)) ((Finset.Ico 1 d₂).image (zetaC d₂)) := by
    intro d₁ d₂ hd₁ hd₂ hcop
    rw [Finset.disjoint_left]
    intro μ h₁ h₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp h₂
    rcases Finset.mem_Ico.mp hj₁ with ⟨hj₁1, hj₁d⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨_, hj₂d⟩
    have hp1 : zetaC d₁ j₁ ^ (d₁ : ℤ) = 1 := by rw [zpow_natCast]; exact zetaC_pow_nat_eq_one hd₁ j₁
    have hp2 : zetaC d₁ j₁ ^ (d₂ : ℤ) = 1 := by
      rw [← heq, zpow_natCast]; exact zetaC_pow_nat_eq_one hd₂ j₂
    obtain ⟨u, v, huv⟩ := hcop.isCoprime
    have hmu1 : zetaC d₁ j₁ = 1 := by
      calc zetaC d₁ j₁ = zetaC d₁ j₁ ^ ((d₁ : ℤ) * u + (d₂ : ℤ) * v) := by
            rw [show (d₁ : ℤ) * u + (d₂ : ℤ) * v = 1 by linear_combination huv, zpow_one]
        _ = (zetaC d₁ j₁ ^ (d₁ : ℤ)) ^ u * (zetaC d₁ j₁ ^ (d₂ : ℤ)) ^ v := by
            rw [zpow_add₀ (zetaC_ne_zero d₁ j₁), zpow_mul, zpow_mul]
        _ = 1 := by rw [hp1, hp2, one_zpow, one_zpow, mul_one]
    exact zetaC_ne_one hj₁1 hj₁d hmu1
  have hdisj_ab := hdisj_of_coprime ha hb hab
  have hdisj_ac := hdisj_of_coprime ha hc hac
  have hdisj_bc := hdisj_of_coprime hb hc hbc
  let S : Finset ℂ := S_a ∪ S_b ∪ S_c
  have hS_card : S.card = a + b + c - 3 := by
    have h1 : (S_a ∪ S_b).card = S_a.card + S_b.card := Finset.card_union_of_disjoint hdisj_ab
    have h2 : S.card = (S_a ∪ S_b).card + S_c.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ac, hdisj_bc⟩)
    omega
  have hS_roots : ∀ μ ∈ S, (-R).IsRoot μ := by
    intro μ hμ
    have eval_D_0 : D.eval μ = 0 ∧ μ ≠ 1 := by
      simp only [S, Finset.mem_union, S_a, S_b, S_c, Finset.mem_image, Finset.mem_Ico] at hμ
      rcases hμ with (⟨k, ⟨hk1, hka⟩, rfl⟩ | ⟨k, ⟨hk1, hkb⟩, rfl⟩) | ⟨k, ⟨hk1, hkc⟩, rfl⟩
      · have hne : zetaC a k ≠ 1 := zetaC_ne_one hk1 hka
        have hpa : zetaC a k ^ a = 1 := zetaC_pow_nat_eq_one ha k
        refine ⟨?_, hne⟩
        have hbdr : (bdrPolyPart a b c).eval (zetaC a k) = 0 := by
          dsimp only [bdrPolyPart]; simp [eval_unitGeomPoly_at_root hpa hne]
        have hs1 : (sigmaPoly a b c).eval (zetaC a k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one hc (Or.inl hpa)
        have hs2 : (sigmaPoly a c b).eval (zetaC a k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one hb (Or.inl hpa)
        have hs3 : (sigmaPoly b c a).eval (zetaC a k) = zetaC a k ^ (b + c) :=
          eval_sigmaPoly_self ha hab.symm hac.symm hk1 hka
        have hQev : Q.eval (zetaC a k) = zetaC a k ^ (b + c) := by
          dsimp only [Q]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, hpa, sub_self,
            zero_mul, zero_add]
          rw [show a + b + c = a + (b + c) by omega, pow_add, hpa, one_mul]
        dsimp only [D, P]; simp only [eval_sub, eval_add, hbdr, hs1, hs2, hs3, hQev]; ring
      · have hne : zetaC b k ≠ 1 := zetaC_ne_one hk1 hkb
        have hpb : zetaC b k ^ b = 1 := zetaC_pow_nat_eq_one hb k
        refine ⟨?_, hne⟩
        have hbdr : (bdrPolyPart a b c).eval (zetaC b k) = 0 := by
          dsimp only [bdrPolyPart]; simp [eval_unitGeomPoly_at_root hpb hne]
        have hs1 : (sigmaPoly a b c).eval (zetaC b k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one hc (Or.inr hpb)
        have hs2 : (sigmaPoly a c b).eval (zetaC b k) = zetaC b k ^ (a + c) :=
          eval_sigmaPoly_self hb hab hbc.symm hk1 hkb
        have hs3 : (sigmaPoly b c a).eval (zetaC b k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one ha (Or.inl hpb)
        have hQev : Q.eval (zetaC b k) = zetaC b k ^ (a + c) := by
          dsimp only [Q]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, hpb, sub_self,
            mul_zero, zero_mul, zero_add]
          rw [show a + b + c = b + (a + c) by omega, pow_add, hpb, one_mul]
        dsimp only [D, P]; simp only [eval_sub, eval_add, hbdr, hs1, hs2, hs3, hQev]; ring
      · have hne : zetaC c k ≠ 1 := zetaC_ne_one hk1 hkc
        have hpc : zetaC c k ^ c = 1 := zetaC_pow_nat_eq_one hc k
        refine ⟨?_, hne⟩
        have hbdr : (bdrPolyPart a b c).eval (zetaC c k) = 0 := by
          dsimp only [bdrPolyPart]; simp [eval_unitGeomPoly_at_root hpc hne]
        have hs1 : (sigmaPoly a b c).eval (zetaC c k) = zetaC c k ^ (a + b) :=
          eval_sigmaPoly_self hc hac hbc hk1 hkc
        have hs2 : (sigmaPoly a c b).eval (zetaC c k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one hb (Or.inr hpc)
        have hs3 : (sigmaPoly b c a).eval (zetaC c k) = 0 :=
          eval_sigmaPoly_eq_zero_of_pow_eq_one ha (Or.inr hpc)
        have hQev : Q.eval (zetaC c k) = zetaC c k ^ (a + b) := by
          dsimp only [Q]
          simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, hpc, sub_self,
            mul_zero, zero_add]
          rw [pow_add, hpc, mul_one]
        dsimp only [D, P]; simp only [eval_sub, eval_add, hbdr, hs1, hs2, hs3, hQev]; ring
    have hev := eval_D_0.1
    rw [hD_monic, eval_mul, eval_pow, eval_sub, eval_X, eval_one] at hev
    exact mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr eval_D_0.2))
      (hev.trans (mul_zero _).symm)
  have hS_sub : S.val ≤ (-R).roots :=
    (Multiset.le_iff_subset S.nodup).mpr fun μ hμ ↦
      (mem_roots (neg_ne_zero.mpr hR_ne)).mpr (hS_roots μ hμ)
  have hle_deg := (Multiset.card_le_card hS_sub).trans (card_roots' (-R))
  rw [Finset.card_val, hS_card] at hle_deg; omega

private lemma one_sub_C_mul_X_mul_geom_series (lam : ℂ) :
    (1 - PowerSeries.C lam * PowerSeries.X) * PowerSeries.mk (fun n : ℕ ↦ lam ^ n) = 1 := by
  ext (_ | n)
  · simp
  · rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    change lam ^ (n + 1) - lam * lam ^ n = 0; ring

private lemma one_sub_X_pow_mul_invOneSubPow_series (d k : ℕ) (hd : k ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ d * (PowerSeries.invOneSubPow ℂ k).val =
      (1 - PowerSeries.X : PowerSeries ℂ) ^ (d - k) := by
  simpa [Nat.sub_add_cancel hd] using
    PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℂ (d - k) k

private lemma mul_sigma_series_eq_sigmaPoly (a b c : ℕ) (hc : 0 < c) :
    ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ c) : PowerSeries ℂ) *
      PowerSeries.mk (fun t : ℕ ↦ fourierDedekindSum (t : ℤ) ![(a : ℤ), (b : ℤ)] c) =
      (sigmaPoly a b c : PowerSeries ℂ) := by
  rw [sigmaPoly, ite_eq_right hc.ne']
  have hser_sum : PowerSeries.mk (fun t : ℕ ↦ fourierDedekindSum (t : ℤ) ![(a : ℤ), (b : ℤ)] c) =
      PowerSeries.C ((c : ℂ)⁻¹) * ∑ j ∈ Finset.Ico 1 c,
        PowerSeries.C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
          PowerSeries.mk (fun t : ℕ ↦ zetaC c j ^ t) := by
    ext t
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rw [fourierDedekindSum_def, ite_eq_right hc.ne']
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (zetaC c j) ^ (t : ℤ) / ∏ i : Fin 2, ((zetaC c j) ^ (![(a : ℤ), (b : ℤ)] i) - 1) = _
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [hser_sum, mul_left_comm, Finset.mul_sum, Polynomial.coe_mul, Polynomial.coe_C]
  congr 1
  have hsum_coe : ((∑ j ∈ Finset.Ico 1 c, C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
      ((1 - X ^ a) * (1 - X ^ b) * ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k) : ℂ[X]) :
      PowerSeries ℂ) = ∑ j ∈ Finset.Ico 1 c,
        ((C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
          ((1 - X ^ a) * (1 - X ^ b) * ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k) : ℂ[X]) :
          PowerSeries ℂ) := map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _ _
  rw [hsum_coe]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let K : PowerSeries ℂ :=
    ((∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k : ℂ[X]) : PowerSeries ℂ)
  have hcoe : (1 - (PowerSeries.X : PowerSeries ℂ) ^ c) =
      (1 - PowerSeries.C (zetaC c j) * PowerSeries.X) * K := by
    have hpoly := congrArg (Polynomial.toPowerSeries (R := ℂ))
      (one_sub_lam_mul_X_mul_sum_geom (zetaC_pow_nat_eq_one hc j))
    simpa only [K, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_C] using hpoly.symm
  have hgeom := one_sub_C_mul_X_mul_geom_series (zetaC c j)
  have hrhs : ((C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
      ((1 - X ^ a) * (1 - X ^ b) *
        ∑ k ∈ Finset.range c, C (zetaC c j ^ k) * X ^ k) : ℂ[X]) : PowerSeries ℂ) =
      PowerSeries.C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
        ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * K) := by
    simp only [K, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
  rw [hrhs, hcoe]
  calc ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) *
          ((1 - PowerSeries.C (zetaC c j) * PowerSeries.X) * K)) *
        (PowerSeries.C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
          PowerSeries.mk (fun t : ℕ ↦ zetaC c j ^ t))
    _ = PowerSeries.C (((zetaC c j ^ a - 1) * (zetaC c j ^ b - 1))⁻¹) *
          ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) *
            (K * ((1 - PowerSeries.C (zetaC c j) * PowerSeries.X) *
              PowerSeries.mk (fun t : ℕ ↦ zetaC c j ^ t)))) := by ring
    _ = _ := by rw [hgeom, mul_one]

/-- **Beck–Diaz–Robins three-variable positive denumerant formula**:
for pairwise coprime positive natural numbers $a, b, c \ge 1$ and every $t \ge 1$,
\[
  p'_{\{a, b, c\}}(t)
  = \frac{t^2}{2 a b c} - \frac{t}{2}\left(\frac{1}{ab} + \frac{1}{ac} + \frac{1}{bc}\right)
  + \frac{1}{12}\left(\frac{3}{a} + \frac{3}{b} + \frac{3}{c}
    + \frac{a}{bc} + \frac{b}{ac} + \frac{c}{ab}\right)
  + \sigma_t(a, b; c) + \sigma_t(a, c; b) + \sigma_t(b, c; a).
\] -/
theorem posDenumerant_three_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    {t : ℕ} (ht : 0 < t) :
    (posDenumerant ![a, b, c] t : ℂ) =
      ((t : ℂ) ^ 2 / (2 * a * b * c) -
        (t : ℂ) / 2 * (1 / ((a : ℂ) * b) + 1 / ((a : ℂ) * c) + 1 / ((b : ℂ) * c)) +
        (1 / 12 : ℂ) * (3 / (a : ℂ) + 3 / b + 3 / c +
          (a : ℂ) / (b * c) + (b : ℂ) / (a * c) + (c : ℂ) / (a * b)) +
        GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (b : ℤ)] c +
        GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (c : ℤ)] b +
        GaussSum.fourierDedekindSum (t : ℤ) ![(b : ℤ), (c : ℤ)] a) := by
  let aC : ℂ := (a : ℂ)
  let bC : ℂ := (b : ℂ)
  let cC : ℂ := (c : ℂ)
  let alpha2 : ℂ := 1 / (2 * aC * bC * cC)
  let alpha1 : ℂ := -(1 / 2) * (1 / (aC * bC) + 1 / (aC * cC) + 1 / (bC * cC))
  let alpha0 : ℂ :=
    (1 / 12) * (3 / aC + 3 / bC + 3 / cC + aC / (bC * cC) + bC / (aC * cC) + cC / (aC * bC))
  let c2 : ℂ := 2 * alpha2
  let c1 : ℂ := alpha1 - 3 * alpha2
  let c0 : ℂ := alpha0 - alpha1 + alpha2
  let S_poly : PowerSeries ℂ :=
    PowerSeries.mk fun n : ℕ ↦ alpha2 * (n : ℂ) ^ 2 + alpha1 * (n : ℂ) + alpha0
  let S_σ1 : PowerSeries ℂ :=
    PowerSeries.mk fun n : ℕ ↦ GaussSum.fourierDedekindSum (n : ℤ) ![(a : ℤ), (b : ℤ)] c
  let S_σ2 : PowerSeries ℂ :=
    PowerSeries.mk fun n : ℕ ↦ GaussSum.fourierDedekindSum (n : ℤ) ![(a : ℤ), (c : ℤ)] b
  let S_σ3 : PowerSeries ℂ :=
    PowerSeries.mk fun n : ℕ ↦ GaussSum.fourierDedekindSum (n : ℤ) ![(b : ℤ), (c : ℤ)] a
  have hS_poly_inv : S_poly =
      PowerSeries.C c2 * (PowerSeries.invOneSubPow ℂ 3).val +
      PowerSeries.C c1 * (PowerSeries.invOneSubPow ℂ 2).val +
      PowerSeries.C c0 * (PowerSeries.invOneSubPow ℂ 1).val := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hc2 : ((Nat.choose (2 + n) 2 : ℕ) : ℂ) = ((n : ℂ) + 2) * ((n : ℂ) + 1) / 2 := by
      have h2 : Nat.choose (2 + n) 2 * 2 = (n + 2) * (n + 1) := by
        have hch := Nat.choose_eq_descFactorial_div_factorial (2 + n) 2
        have hd : Nat.descFactorial (2 + n) 2 = (n + 2) * (n + 1) := by
          simp [Nat.descFactorial_succ]; ring
        have hdiv : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
          · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
        rw [hch, hd, show Nat.factorial 2 = 2 by rfl, Nat.div_mul_cancel hdiv]
      have h2C : ((Nat.choose (2 + n) 2 : ℕ) : ℂ) * 2 = ((n : ℂ) + 2) * ((n : ℂ) + 1) := by
        exact_mod_cast h2
      linear_combination h2C / 2
    have hc1 : ((Nat.choose (1 + n) 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by
      simp [Nat.choose_one_right]; ring
    have hc0 : ((Nat.choose (0 + n) 0 : ℕ) : ℂ) = 1 := by simp
    rw [hc2, hc1, hc0]; dsimp only [c2, c1, c0]; ring
  let D3 : PowerSeries ℂ :=
    (1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ c)
  have hD3_poly : D3 * S_poly = (bdrPolyPart a b c : PowerSeries ℂ) := by
    have hD3_fact : D3 =
        ((unitGeomPoly a * unitGeomPoly b * unitGeomPoly c : ℂ[X]) : PowerSeries ℂ) *
          (1 - PowerSeries.X) ^ 3 := by
      have hpa := congrArg (Polynomial.toPowerSeries (R := ℂ)) (one_sub_X_mul_unitGeomPoly a)
      have hpb := congrArg (Polynomial.toPowerSeries (R := ℂ)) (one_sub_X_mul_unitGeomPoly b)
      have hpc := congrArg (Polynomial.toPowerSeries (R := ℂ)) (one_sub_X_mul_unitGeomPoly c)
      push_cast at hpa hpb hpc
      dsimp only [D3]; rw [← hpa, ← hpb, ← hpc]; push_cast; ring
    have hpow3 := one_sub_X_pow_mul_invOneSubPow_series 3 3 (le_refl 3)
    have hpow2 := one_sub_X_pow_mul_invOneSubPow_series 3 2 (by omega)
    have hpow1 := one_sub_X_pow_mul_invOneSubPow_series 3 1 (by omega)
    have hmul3 : (1 - PowerSeries.X : PowerSeries ℂ) ^ 3 * S_poly =
        PowerSeries.C c2 + PowerSeries.C c1 * (1 - PowerSeries.X) +
          PowerSeries.C c0 * (1 - PowerSeries.X) ^ 2 := by
      rw [hS_poly_inv, mul_add, mul_add]
      have ha3 : (1 - PowerSeries.X : PowerSeries ℂ) ^ 3 *
          (PowerSeries.C c2 * (PowerSeries.invOneSubPow ℂ 3).val) = PowerSeries.C c2 := by
        rw [mul_left_comm, hpow3]; simp
      have ha2 : (1 - PowerSeries.X : PowerSeries ℂ) ^ 3 *
          (PowerSeries.C c1 * (PowerSeries.invOneSubPow ℂ 2).val) =
          PowerSeries.C c1 * (1 - PowerSeries.X) := by
        rw [mul_left_comm, hpow2]; simp
      have ha1 : (1 - PowerSeries.X : PowerSeries ℂ) ^ 3 *
          (PowerSeries.C c0 * (PowerSeries.invOneSubPow ℂ 1).val) =
          PowerSeries.C c0 * (1 - PowerSeries.X) ^ 2 := by
        rw [mul_left_comm, hpow1]
      rw [ha3, ha2, ha1]
    rw [hD3_fact, mul_assoc, hmul3]; dsimp only [bdrPolyPart]; push_cast; ring
  have hD3_full : D3 * (S_poly + S_σ1 + S_σ2 + S_σ3) = D3 + PowerSeries.X ^ (a + b + c) := by
    have h1 := hD3_poly
    have h2 : D3 * S_σ1 = (sigmaPoly a b c : PowerSeries ℂ) :=
      mul_sigma_series_eq_sigmaPoly a b c hc
    have h3 : D3 * S_σ2 = (sigmaPoly a c b : PowerSeries ℂ) := by
      rw [show D3 = (1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ c) * (1 - PowerSeries.X ^ b) by
        dsimp only [D3]; ring]
      exact mul_sigma_series_eq_sigmaPoly a c b hb
    have h4 : D3 * S_σ3 = (sigmaPoly b c a : PowerSeries ℂ) := by
      rw [show D3 = (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ c) * (1 - PowerSeries.X ^ a) by
        dsimp only [D3]; ring]
      exact mul_sigma_series_eq_sigmaPoly b c a ha
    have hbdr_id := congrArg (Polynomial.toPowerSeries (R := ℂ))
      (bdr_poly_identity ha hb hc hab hac hbc)
    calc D3 * (S_poly + S_σ1 + S_σ2 + S_σ3)
      _ = D3 * S_poly + D3 * S_σ1 + D3 * S_σ2 + D3 * S_σ3 := by ring
      _ = (bdrPolyPart a b c : PowerSeries ℂ) + (sigmaPoly a b c : PowerSeries ℂ) +
            (sigmaPoly a c b : PowerSeries ℂ) + (sigmaPoly b c a : PowerSeries ℂ) := by
          rw [h1, h2, h3, h4]
      _ = ((1 - PowerSeries.X ^ a) * (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ c) +
            PowerSeries.X ^ (a + b + c) : PowerSeries ℂ) := by
          push_cast at hbdr_id; exact hbdr_id
      _ = D3 + PowerSeries.X ^ (a + b + c) := rfl
  have ha_pos : ∀ i : Fin 3, 0 < ![a, b, c] i := fun i ↦ by fin_cases i <;> assumption
  have heul : D3 * denumerantSeries ℂ ![a, b, c] = 1 := by
    have h := prod_one_sub_X_pow_mul_denumerantSeries ℂ ha_pos
    rw [Fin.prod_univ_three] at h; simpa [D3] using h
  have hmul_den := congrArg (denumerantSeries ℂ ![a, b, c] * ·) hD3_full
  have hassoc : denumerantSeries ℂ ![a, b, c] * (D3 * (S_poly + S_σ1 + S_σ2 + S_σ3)) =
      (D3 * denumerantSeries ℂ ![a, b, c]) * (S_poly + S_σ1 + S_σ2 + S_σ3) := by ring
  have hassoc2 : denumerantSeries ℂ ![a, b, c] * (D3 + PowerSeries.X ^ (a + b + c)) =
      D3 * denumerantSeries ℂ ![a, b, c] +
        PowerSeries.X ^ (a + b + c) * denumerantSeries ℂ ![a, b, c] := by ring
  rw [hassoc, hassoc2, heul, one_mul] at hmul_den
  have hcoeff := congrArg (PowerSeries.coeff t) hmul_den
  have h1_coeff : PowerSeries.coeff t (1 : PowerSeries ℂ) = 0 := by
    rw [PowerSeries.coeff_one, ite_eq_right ht.ne']
  rw [map_add, map_add, map_add, map_add, h1_coeff, zero_add] at hcoeff
  have hpos_coeff : PowerSeries.coeff t
      (PowerSeries.X ^ (a + b + c) * denumerantSeries ℂ ![a, b, c]) =
      (posDenumerant ![a, b, c] t : ℂ) := by
    rw [PowerSeries.coeff_X_pow_mul', posDenumerant_eq_denumerant_sub, Fin.sum_univ_three]
    have hsum3 : ((![a, b, c] 0 : ℕ) : ℤ) + (![a, b, c] 1 : ℕ) + (![a, b, c] 2 : ℕ) =
        (a : ℤ) + b + c := by simp
    rw [hsum3]
    split_ifs with hle
    · rw [coeff_denumerantSeries, show (t : ℤ) - ((a : ℤ) + b + c) = ((t - (a + b + c) : ℕ) : ℤ)
        by rw [Nat.cast_sub hle]; push_cast; ring]
    · rw [denumerant_of_neg _ (by omega), Nat.cast_zero]
  rw [hpos_coeff] at hcoeff
  rw [← hcoeff]
  simp only [S_poly, S_σ1, S_σ2, S_σ3, PowerSeries.coeff_mk]
  dsimp only [alpha2, alpha1, alpha0, aC, bC, cC]; ring

/-- Concrete positive denumerant witness: `posDenumerant ![2, 3, 5] 10 = 1`. -/
theorem posDenumerant_two_three_five_ten : posDenumerant ![2, 3, 5] 10 = 1 := by
  have hset : posDenumerantSet ![2, 3, 5] 10 = {![1, 1, 1]} := by
    ext x
    simp only [mem_posDenumerantSet_iff, Fin.sum_univ_three, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxpos, hsum⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i ↦ by fin_cases i <;> decide, by norm_num⟩⟩
    have h0 := hxpos 0; have h1 := hxpos 1; have h2 := hxpos 2
    have hsum' : 2 * (x 0 : ℤ) + 3 * (x 1 : ℤ) + 5 * (x 2 : ℤ) = 10 := by simpa using hsum
    ext i; fin_cases i <;> simp <;> omega
  rw [posDenumerant_def, hset, Set.ncard_singleton]

/-- Concrete positive denumerant witness: `posDenumerant ![2, 3, 5] 13 = 1`. -/
theorem posDenumerant_two_three_five_thirteen : posDenumerant ![2, 3, 5] 13 = 1 := by
  have hset : posDenumerantSet ![2, 3, 5] 13 = {![1, 2, 1]} := by
    ext x
    simp only [mem_posDenumerantSet_iff, Fin.sum_univ_three, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxpos, hsum⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i ↦ by fin_cases i <;> decide, by norm_num⟩⟩
    have h0 := hxpos 0; have h1 := hxpos 1; have h2 := hxpos 2
    have hsum' : 2 * (x 0 : ℤ) + 3 * (x 1 : ℤ) + 5 * (x 2 : ℤ) = 13 := by simpa using hsum
    ext i; fin_cases i <;> simp <;> omega
  rw [posDenumerant_def, hset, Set.ncard_singleton]

end BeckDiazRobinsThree

end Nat

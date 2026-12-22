module

public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Eisenstein's Sine–Cotangent Identity and Root-of-Unity Cotangent Product Sums

This module develops classical trigonometric cotangent sum identities and root-of-unity Cayley
partial-fraction summation formulas built on `Rat.periodicBernoulli_one_div_eq_sum_cot_mul_stdExp`
and `GaussSum.zagierDedekindSum_two_eq_neg_four_mul_dedekindSum`:

1. **Eisenstein's sine–cotangent identity** and its cosine–cotangent vanishing and half-angle
   sine-ratio companions, expressing $\sum_{j=1}^{n-1} \sin(2\pi k j / n)\,\cot(\pi j / n)$
   directly in terms of the first periodic Bernoulli function $\widetilde{B}_1(k / n)$.
2. **Rademacher's classical cotangent–Dedekind formula** and the cotangent-square evaluation
   $\sum_{j=1}^{p-1} \cot^2(\pi j / p) = (p - 1)(p - 2) / 3$.
3. **Cayley–cotangent identities and root-of-unity partial-fraction summation**: over any field
   $K$ with a primitive $N$-th root of unity $\zeta$, algebraic partial-fraction summation evaluates
   single-pole and two-pole Cayley sums $\sum_{k=0}^{N-1} \frac{\zeta^k w + 1}{\zeta^k w - 1}$ and
   $\sum_{k=0}^{N-1} \frac{(\zeta^k z_1 + 1)(\zeta^k z_2 + 1)}{(\zeta^k z_1 - 1)(\zeta^k z_2 - 1)}$.
   Specializing to $\mathbb{C}$ with $\zeta = e^{2\pi i / N}$, $z_1 = e^{i r}$, $z_2 = e^{i s}$
   yields the shifted cotangent-product summation formula on $\mathbb{R}$ and its opposite-angle
   specializations.

## Main declarations

- `GaussSum.sum_sin_mul_cot_eq_periodicBernoulli`,
  `GaussSum.sum_sin_mul_cot_eq_rat_periodicBernoulli`,
  `GaussSum.sum_cos_mul_cot_eq_zero`: Eisenstein's sine–cotangent identity and its cosine–cotangent
  vanishing companion.
- `GaussSum.sin_two_mul_div_one_sub_cos`,
  `GaussSum.sum_sin_mul_sin_div_one_sub_cos_eq_periodicBernoulli`: half-angle sine-ratio identity
  and Eisenstein sine-ratio summation formula.
- `GaussSum.sum_cot_mul_cot_eq_four_mul_dedekindSum`,
  `GaussSum.sum_cot_mul_cot_filter_not_dvd_eq_four_mul_dedekindSum`,
  `GaussSum.one_div_mul_sum_cot_mul_cot_eq_four_mul_dedekindSum`,
  `GaussSum.sum_cot_sq_Ioo`: Rademacher's classical cotangent–Dedekind formula (full and
  pole-filtered forms) and exact cotangent-square sum.
- `GaussSum.exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot`,
  `GaussSum.neg_exp_cayley_mul_eq_cot_mul_cot`: pointwise Cayley–cotangent identities on
  $\mathbb{C}$.
- `GaussSum.sum_cayley_primitiveRoot`, `GaussSum.cayley_mul_partial_fraction`,
  `GaussSum.neg_sum_cayley_mul_primitiveRoot`: single-pole and two-pole Cayley partial-fraction
  summation over primitive $N$-th roots of unity in any field.
- `GaussSum.sum_cot_add_pi_div_mul_cot_add_pi_div`,
  `GaussSum.sum_cot_sub_cot_opposite`,
  `GaussSum.sum_cot_sub_cot_opposite_two_mul`: shifted cotangent-product summation formula on
  $\mathbb{R}$ and its opposite-angle specializations.
-/

public section

open Finset

namespace GaussSum

/-! ### 1. Eisenstein's sine–cotangent identity and half-angle sine-ratio sum -/

section EisensteinSineCotangent

private lemma stdExp_mul_cot_mul_neg_two_mul_nat {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ((∑ j ∈ Finset.Ioo 0 n,
        Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
          Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) -
      Complex.I * ((∑ j ∈ Finset.Ioo 0 n,
        Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
          Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      ((-2 * (n : ℝ) * (Rat.periodicBernoulli 1 ((k : ℚ) / (n : ℚ)) : ℝ) : ℝ) : ℂ) := by
  have hB := Rat.periodicBernoulli_one_div_eq_sum_cot_mul_stdExp hn k
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmul :
      (-2 * (n : ℂ)) * (Rat.periodicBernoulli 1 ((k : ℚ) / (n : ℚ)) : ℂ) =
        -Complex.I * ∑ j ∈ Finset.Ioo 0 n,
          (Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℂ) *
            CircleMethod.stdExp ((j : ℝ) * (k : ℝ) / (n : ℝ)) := by
    rw [hB, ← mul_assoc,
      show (-2 * (n : ℂ)) * (Complex.I / (2 * (n : ℂ))) = -Complex.I by field_simp [hnC]]
  have hterm : ∀ j ∈ Finset.Ioo 0 n,
      -Complex.I * ((Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℂ) *
        CircleMethod.stdExp ((j : ℝ) * (k : ℝ) / (n : ℝ))) =
      (Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) *
        (Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℂ) -
      Complex.I * ((Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) : ℂ) *
        (Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) : ℂ)) := fun j _ ↦ by
    rw [CircleMethod.stdExp_def]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((j : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum] at hmul
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul]
  rw [← hmul]
  simp only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_ratCast]

/-- **Eisenstein's sine–cotangent identity** (rational Bernoulli cast form): for every $n \ge 1$
and $k \in \mathbb{Z}$,
$\sum_{j=1}^{n-1} \sin(2\pi k j / n)\,\cot(\pi j / n) = -2 n\,\widetilde{B}_1(k / n)$. -/
theorem sum_sin_mul_cot_eq_rat_periodicBernoulli {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j ∈ Finset.Ioo 0 n,
      Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
        Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) =
      -2 * (n : ℝ) * (Rat.periodicBernoulli 1 ((k : ℚ) / (n : ℚ)) : ℝ) := by
  have h := congrArg Complex.re (stdExp_mul_cot_mul_neg_two_mul_nat hn k)
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at h
  exact h

/-- **Eisenstein's sine–cotangent identity**: for every $n \ge 1$ and $k \in \mathbb{Z}$,
$\sum_{j=1}^{n-1} \sin(2\pi k j / n)\,\cot(\pi j / n) = -2 n\,\widetilde{B}_1(k / n)$. -/
theorem sum_sin_mul_cot_eq_periodicBernoulli {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j ∈ Finset.Ioo 0 n,
      Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
        Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) =
      -2 * (n : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) / (n : ℝ)) := by
  rw [sum_sin_mul_cot_eq_rat_periodicBernoulli hn k, Real.periodicBernoulli_ratCast]
  push_cast
  rfl

/-- Cosine–cotangent vanishing companion to Eisenstein's identity: for every $n \ge 1$ and
$k \in \mathbb{Z}$, $\sum_{j=1}^{n-1} \cos(2\pi k j / n)\,\cot(\pi j / n) = 0$. -/
theorem sum_cos_mul_cot_eq_zero {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j ∈ Finset.Ioo 0 n,
      Real.cos (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
        Real.cot (Real.pi * (j : ℝ) / (n : ℝ)) = 0 := by
  have h := congrArg Complex.im (stdExp_mul_cot_mul_neg_two_mul_nat hn k)
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, zero_sub,
    neg_eq_zero] at h
  exact h

/-- Half-angle sine-ratio representation of the cotangent: whenever $\sin \theta \ne 0$,
$\frac{\sin(2\theta)}{1 - \cos(2\theta)} = \cot \theta$. -/
theorem sin_two_mul_div_one_sub_cos {θ : ℝ} (h : Real.sin θ ≠ 0) :
    Real.sin (2 * θ) / (1 - Real.cos (2 * θ)) = Real.cot θ := by
  rw [Real.sin_two_mul, Real.cos_two_mul, Real.cot_eq_cos_div_sin]
  have h1 : 1 - (2 * Real.cos θ ^ 2 - 1) = 2 * Real.sin θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  rw [h1]
  field_simp [h]

/-- Half-angle sine-ratio form of Eisenstein's identity: for every $n \ge 1$ and
$k \in \mathbb{Z}$,
$\sum_{j=1}^{n-1} \frac{\sin(2\pi k j / n)\,\sin(2\pi j / n)}{1 - \cos(2\pi j / n)} =
-2 n\,\widetilde{B}_1(k / n)$. -/
theorem sum_sin_mul_sin_div_one_sub_cos_eq_periodicBernoulli {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j ∈ Finset.Ioo 0 n,
      Real.sin (2 * Real.pi * (k : ℝ) * (j : ℝ) / (n : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ)) /
        (1 - Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) =
      -2 * (n : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) / (n : ℝ)) := by
  rw [← sum_sin_mul_cot_eq_periodicBernoulli hn k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Ioo.mp hj with ⟨hj0, hjn⟩
  have hsin : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ≠ 0 := by
    have hnd : ¬ (n : ℤ) ∣ (j : ℤ) := fun hd ↦ by
      have := Int.le_of_dvd (by omega) hd; omega
    simpa using sin_pi_mul_div_ne_zero_of_not_dvd hn hnd
  rw [mul_div_assoc,
    show 2 * Real.pi * (j : ℝ) / (n : ℝ) = 2 * (Real.pi * (j : ℝ) / (n : ℝ)) by ring,
    sin_two_mul_div_one_sub_cos hsin]

end EisensteinSineCotangent

/-! ### 2. Rademacher's classical cotangent–Dedekind formula and cotangent-square sum -/

section RademacherCotangentDedekind

/-- **Rademacher's classical cotangent–Dedekind formula**: for every $p \ge 1$ and
$q \in \mathbb{Z}$,
$\sum_{j=1}^{p-1} \cot(\pi j / p)\,\cot(\pi q j / p) = 4 p\,s(q, p)$. -/
theorem sum_cot_mul_cot_eq_four_mul_dedekindSum {p : ℕ} (hp : 0 < p) (q : ℤ) :
    ∑ j ∈ Finset.Ioo 0 p,
      Real.cot (Real.pi * (j : ℝ) / (p : ℝ)) *
        Real.cot (Real.pi * (q : ℝ) * (j : ℝ) / (p : ℝ)) =
      4 * (p : ℝ) * (TauCeti.dedekindSum q (p : ℤ) : ℝ) := by
  have h := zagierDedekindSum_two_eq_neg_four_mul_dedekindSum hp q
  rw [zagierDedekindSum_def] at h
  have hprod : ∀ j ∈ Finset.Ioo 0 p,
      (∏ i : Fin 2, Real.cot (Real.pi * (((![q, 1] : Fin 2 → ℤ) i : ℝ) * (j : ℝ)) / (p : ℝ))) =
        Real.cot (Real.pi * (j : ℝ) / (p : ℝ)) *
          Real.cot (Real.pi * (q : ℝ) * (j : ℝ) / (p : ℝ)) := fun j _ ↦ by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul]
    ring_nf
  rw [Finset.sum_congr rfl hprod] at h
  norm_num at h
  linarith

/-- Normalized form of Rademacher's cotangent–Dedekind formula: for every $p \ge 1$ and
$q \in \mathbb{Z}$,
$\frac{1}{p} \sum_{j=1}^{p-1} \cot(\pi j / p)\,\cot(\pi q j / p) = 4\,s(q, p)$. -/
theorem one_div_mul_sum_cot_mul_cot_eq_four_mul_dedekindSum {p : ℕ} (hp : 0 < p) (q : ℤ) :
    (1 / (p : ℝ)) * ∑ j ∈ Finset.Ioo 0 p,
      Real.cot (Real.pi * (j : ℝ) / (p : ℝ)) *
        Real.cot (Real.pi * (q : ℝ) * (j : ℝ) / (p : ℝ)) =
      4 * (TauCeti.dedekindSum q (p : ℤ) : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [sum_cot_mul_cot_eq_four_mul_dedekindSum hp q]
  field_simp [hpR]

/-- Exact cotangent-square sum over $1 \le j \le p - 1$: for every $p \ge 1$,
$\sum_{j=1}^{p-1} \cot^2(\pi j / p) = \frac{(p - 1)(p - 2)}{3}$. -/
theorem sum_cot_sq_Ioo {p : ℕ} (hp : 0 < p) :
    ∑ j ∈ Finset.Ioo 0 p, Real.cot (Real.pi * (j : ℝ) / (p : ℝ)) ^ 2 =
      ((p : ℝ) - 1) * ((p : ℝ) - 2) / 3 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h := sum_cot_mul_cot_eq_four_mul_dedekindSum hp 1
  simp only [Int.cast_one, mul_one, ← sq] at h
  rw [h, TauCeti.dedekindSum_one_left (Nat.cast_nonneg p)]
  push_cast
  field_simp [hpR]
  ring

end RademacherCotangentDedekind

/-! ### 3. Cayley–cotangent identities and root-of-unity partial-fraction summation -/

section CayleyCotangent

/-- Pointwise Cayley–cotangent identity on $\mathbb{C}$: whenever $\sin(r / 2) \ne 0$,
$\frac{e^{i r} + 1}{e^{i r} - 1} = -i \cot(r / 2)$. -/
theorem exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot {r : ℝ} (hr : Real.sin (r / 2) ≠ 0) :
    (Complex.exp ((r : ℂ) * Complex.I) + 1) / (Complex.exp ((r : ℂ) * Complex.I) - 1) =
      -Complex.I * (Real.cot (r / 2) : ℂ) := by
  have hne : Complex.exp ((r : ℂ) * Complex.I) - 1 ≠ 0 := by
    intro h0
    have hexp : Complex.exp ((r : ℂ) * Complex.I) = 1 := sub_eq_zero.mp h0
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hrC : (r : ℂ) = 2 * (m : ℂ) * (Real.pi : ℂ) :=
      mul_right_cancel₀ hI (by rw [hm]; ring)
    have hrR : r = 2 * (m : ℝ) * Real.pi := by exact_mod_cast hrC
    apply hr
    rw [show r / 2 = (m : ℝ) * Real.pi by linarith, Real.sin_int_mul_pi]
  rw [Complex.ofReal_cot, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cot_eq_exp_ratio]
  have h2 : 2 * Complex.I * ((r : ℂ) / 2) = (r : ℂ) * Complex.I := by ring
  rw [h2]
  have h1sub : 1 - Complex.exp ((r : ℂ) * Complex.I) ≠ 0 := by
    intro h0; exact hne (by linear_combination -h0)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hne, h1sub, hI]
  ring

/-- Two-variable Cayley–cotangent product identity on $\mathbb{C}$: whenever $\sin(r / 2) \ne 0$
and $\sin(s / 2) \ne 0$,
$-\frac{(e^{i r} + 1)(e^{i s} + 1)}{(e^{i r} - 1)(e^{i s} - 1)} = \cot(r / 2)\,\cot(s / 2)$. -/
theorem neg_exp_cayley_mul_eq_cot_mul_cot {r s : ℝ} (hr : Real.sin (r / 2) ≠ 0)
    (hs : Real.sin (s / 2) ≠ 0) :
    -(((Complex.exp ((r : ℂ) * Complex.I) + 1) * (Complex.exp ((s : ℂ) * Complex.I) + 1)) /
        ((Complex.exp ((r : ℂ) * Complex.I) - 1) * (Complex.exp ((s : ℂ) * Complex.I) - 1))) =
      ((Real.cot (r / 2) * Real.cot (s / 2) : ℝ) : ℂ) := by
  rw [mul_div_mul_comm, exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hr,
    exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hs, Complex.ofReal_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma X_pow_sub_one_eq_prod_primitiveRoot {K : Type*} [Field K] {ζ : K} {N : ℕ}
    (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) :
    (Polynomial.X ^ N - 1 : Polynomial K) =
      ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
  have hmonic : (Polynomial.X ^ N - 1 : Polynomial K).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hN.ne'
  have hprod_monic : (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (ζ ^ k)
  have hprod_dvd :
      (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k))) ∣
        (Polynomial.X ^ N - 1 : Polynomial K) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ ?_)
      rw [sub_ne_zero]
      exact fun heq ↦ hij (hζ.injOn_pow hi hj heq)
    · intro k _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
        pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hprod_dvd
  have hdeg_lhs : (Polynomial.X ^ N - 1 : Polynomial K).natDegree = N := by
    rw [show (1 : Polynomial K) = Polynomial.C 1 by simp, Polynomial.natDegree_X_pow_sub_C]
  have hdeg_prod :
      (∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k))).natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (ζ ^ k)]
    have hdeg_each : ∀ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (ζ ^ k)).natDegree = 1 :=
      fun k _ ↦ Polynomial.natDegree_X_sub_C (ζ ^ k)
    rw [Finset.sum_congr rfl hdeg_each, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact hmonic.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hprod_monic.ne_zero hq0
    rw [← hq, hdeg_lhs, hdeg_prod] at hmul_deg
    omega
  have hq_monic : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hmonic.leadingCoeff, hprod_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hdeg_q
  rw [hq, hq1, mul_one]

/-- Single-pole Cayley partial-fraction summation over primitive $N$-th roots of unity: in any
field $K$, if $\zeta$ is a primitive $N$-th root of unity ($N > 0$) and $w^N \ne 1$, then
$\sum_{k=0}^{N-1} \frac{\zeta^k w + 1}{\zeta^k w - 1} = N\,\frac{w^N + 1}{w^N - 1}$. -/
theorem sum_cayley_primitiveRoot {K : Type*} [Field K] {ζ w : K} {N : ℕ} (hN : 0 < N)
    (hζ : IsPrimitiveRoot ζ N) (hw : w ^ N ≠ 1) :
    ∑ k ∈ Finset.range N, (ζ ^ k * w + 1) / (ζ ^ k * w - 1) =
      (N : K) * (w ^ N + 1) / (w ^ N - 1) := by
  by_cases hw0 : w = 0
  · subst hw0
    simp [zero_pow hN.ne']
    ring
  · have hfactor : ∀ k ∈ Finset.range N, ζ ^ k * w - 1 ≠ 0 := fun k _ h0 ↦ by
      have h1 : ζ ^ k * w = 1 := sub_eq_zero.mp h0
      have hpow := congrArg (· ^ N) h1
      rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        one_pow] at hpow
      exact hw hpow
    have hinv_sub : ∀ k ∈ Finset.range N, w⁻¹ - ζ ^ k ≠ 0 := fun k hk h0 ↦ by
      apply hfactor k hk
      have h1 : ζ ^ k = w⁻¹ := (sub_eq_zero.mp h0).symm
      rw [h1, inv_mul_cancel₀ hw0, sub_self]
    have hpoly := X_pow_sub_one_eq_prod_primitiveRoot hN hζ
    have hderiv := congrArg Polynomial.derivative hpoly
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_prod_finset] at hderiv
    have heval := congrArg (Polynomial.eval w⁻¹) hderiv
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at heval
    have hprod_eval :
        ∏ k ∈ Finset.range N, (w⁻¹ - ζ ^ k) = (w⁻¹) ^ N - 1 := by
      have h1 := congrArg (Polynomial.eval w⁻¹) hpoly
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod] at h1
      simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1.symm
    have hprod_ne : (w⁻¹) ^ N - 1 ≠ 0 := by
      rw [inv_pow]
      intro h0
      have h1 : (w ^ N)⁻¹ = 1 := sub_eq_zero.mp h0
      exact hw (by rw [← inv_inv (w ^ N), h1, inv_one])
    have hlogderiv :
        ∑ k ∈ Finset.range N, (w⁻¹ - ζ ^ k)⁻¹ =
          (N : K) * (w⁻¹) ^ (N - 1) / ((w⁻¹) ^ N - 1) := by
      rw [eq_div_iff hprod_ne, Finset.sum_mul, ← hprod_eval]
      have hterm : ∀ k ∈ Finset.range N,
          (w⁻¹ - ζ ^ k)⁻¹ * ∏ j ∈ Finset.range N, (w⁻¹ - ζ ^ j) =
            Polynomial.eval w⁻¹
              ((∏ j ∈ (Finset.range N).erase k, (Polynomial.X - Polynomial.C (ζ ^ j))) *
                Polynomial.derivative (Polynomial.X - Polynomial.C (ζ ^ k))) := fun k hk ↦ by
        rw [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.mul_prod_erase (Finset.range N) (fun j ↦ w⁻¹ - ζ ^ j) hk,
          inv_mul_cancel_left₀ (hinv_sub k hk)]
      rw [Finset.sum_congr rfl hterm, ← heval]
    have hrewrite : ∀ k ∈ Finset.range N,
        (ζ ^ k * w + 1) / (ζ ^ k * w - 1) = 1 - 2 * w⁻¹ * (w⁻¹ - ζ ^ k)⁻¹ := fun k hk ↦ by
      have hfk := hfactor k hk
      have hik := hinv_sub k hk
      have hmul_sub : w * (w⁻¹ - ζ ^ k) = 1 - ζ ^ k * w := by
        rw [mul_sub, mul_inv_cancel₀ hw0, mul_comm w]
      have h1sub : 1 - ζ ^ k * w ≠ 0 := by
        intro h0; exact hfk (by linear_combination -h0)
      have hterm_eq : w⁻¹ * (w⁻¹ - ζ ^ k)⁻¹ = (1 - ζ ^ k * w)⁻¹ := by
        rw [← mul_inv, hmul_sub]
      rw [mul_assoc, hterm_eq]
      field_simp [hfk, h1sub]
      ring
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hlogderiv]
    have hwn_sub : w ^ N - 1 ≠ 0 := sub_ne_zero.mpr hw
    have hpow_pred : w⁻¹ * (w⁻¹) ^ (N - 1) = (w⁻¹) ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    have hpow_ne : w ^ N ≠ 0 := pow_ne_zero N hw0
    calc (N : K) - 2 * w⁻¹ * ((N : K) * (w⁻¹) ^ (N - 1) / ((w⁻¹) ^ N - 1))
        = (N : K) - 2 * (N : K) * (w⁻¹ * (w⁻¹) ^ (N - 1)) / ((w⁻¹) ^ N - 1) := by ring
      _ = (N : K) - 2 * (N : K) * (w⁻¹) ^ N / ((w⁻¹) ^ N - 1) := by rw [hpow_pred]
      _ = (N : K) * (w ^ N + 1) / (w ^ N - 1) := by
          rw [inv_pow]
          have h1 : (w ^ N)⁻¹ - 1 = (1 - w ^ N) / w ^ N := by field_simp [hpow_ne]
          rw [h1]
          field_simp [hwn_sub, hpow_ne]
          ring

/-- Algebraic two-pole partial-fraction identity for products of Cayley transforms: in any field
$K$, whenever $z_1 \ne z_2$, $u z_1 \ne 1$, and $u z_2 \ne 1$,
$\frac{(u z_1 + 1)(u z_2 + 1)}{(u z_1 - 1)(u z_2 - 1)} =
1 - \frac{z_1 + z_2}{z_1 - z_2}\left(\frac{u z_1 + 1}{u z_1 - 1} -
\frac{u z_2 + 1}{u z_2 - 1}\right)$. -/
theorem cayley_mul_partial_fraction {K : Type*} [Field K] {u z₁ z₂ : K} (hz : z₁ ≠ z₂)
    (h1 : u * z₁ ≠ 1) (h2 : u * z₂ ≠ 1) :
    ((u * z₁ + 1) * (u * z₂ + 1)) / ((u * z₁ - 1) * (u * z₂ - 1)) =
      1 - ((z₁ + z₂) / (z₁ - z₂)) *
        ((u * z₁ + 1) / (u * z₁ - 1) - (u * z₂ + 1) / (u * z₂ - 1)) := by
  have h1' : u * z₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2' : u * z₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
  have hz' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
  field_simp [h1', h2', hz']
  ring

/-- Two-pole Cayley partial-fraction summation over primitive $N$-th roots of unity: in any field
$K$, if $\zeta$ is a primitive $N$-th root of unity ($N > 0$), $z_1 \ne z_2$, $z_1^N \ne 1$, and
$z_2^N \ne 1$, then
$-\sum_{k=0}^{N-1} \frac{(\zeta^k z_1 + 1)(\zeta^k z_2 + 1)}{(\zeta^k z_1 - 1)(\zeta^k z_2 - 1)}
= -N + N\,\frac{z_1 + z_2}{z_1 - z_2}\left(\frac{z_1^N + 1}{z_1^N - 1} -
\frac{z_2^N + 1}{z_2^N - 1}\right)$. -/
theorem neg_sum_cayley_mul_primitiveRoot {K : Type*} [Field K] {ζ z₁ z₂ : K} {N : ℕ} (hN : 0 < N)
    (hζ : IsPrimitiveRoot ζ N) (hz : z₁ ≠ z₂) (hz₁ : z₁ ^ N ≠ 1) (hz₂ : z₂ ^ N ≠ 1) :
    -∑ k ∈ Finset.range N,
        ((ζ ^ k * z₁ + 1) * (ζ ^ k * z₂ + 1)) / ((ζ ^ k * z₁ - 1) * (ζ ^ k * z₂ - 1)) =
      -(N : K) + (N : K) * ((z₁ + z₂) / (z₁ - z₂)) *
        ((z₁ ^ N + 1) / (z₁ ^ N - 1) - (z₂ ^ N + 1) / (z₂ ^ N - 1)) := by
  have hne : ∀ {z : K} (hzN : z ^ N ≠ 1) (k : ℕ), ζ ^ k * z ≠ 1 := fun {z} hzN k h0 ↦ by
    have hpow := congrArg (· ^ N) h0
    rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hζ.pow_eq_one, one_pow, one_mul, one_pow] at hpow
    exact hzN hpow
  have hterm : ∀ k ∈ Finset.range N,
      ((ζ ^ k * z₁ + 1) * (ζ ^ k * z₂ + 1)) / ((ζ ^ k * z₁ - 1) * (ζ ^ k * z₂ - 1)) =
        1 - ((z₁ + z₂) / (z₁ - z₂)) *
          ((ζ ^ k * z₁ + 1) / (ζ ^ k * z₁ - 1) - (ζ ^ k * z₂ + 1) / (ζ ^ k * z₂ - 1)) :=
    fun k _ ↦ cayley_mul_partial_fraction hz (hne hz₁ k) (hne hz₂ k)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_cayley_primitiveRoot hN hζ hz₁, sum_cayley_primitiveRoot hN hζ hz₂]
  ring

private lemma exp_I_pow_ne_one_of_sin_ne_zero {N : ℕ} {x : ℝ}
    (hxN : Real.sin ((N : ℝ) * x / 2) ≠ 0) :
    Complex.exp ((x : ℂ) * Complex.I) ^ N ≠ 1 := by
  intro h1
  rw [← Complex.exp_natCast_mul] at h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hC : (N : ℂ) * (x : ℂ) = 2 * (m : ℂ) * (Real.pi : ℂ) :=
    mul_right_cancel₀ hI (by rw [← mul_assoc] at hm; rw [hm]; ring)
  have hR : (N : ℝ) * x = 2 * (m : ℝ) * Real.pi := by exact_mod_cast hC
  apply hxN
  rw [show (N : ℝ) * x / 2 = (m : ℝ) * Real.pi by linarith, Real.sin_int_mul_pi]

private lemma sin_shift_ne_zero_of_sin_mul_ne_zero {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hxN : Real.sin ((N : ℝ) * x / 2) ≠ 0) (k : ℕ) :
    Real.sin (x / 2 + Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (N : ℝ) * x / 2 = (((N : ℤ) * m - (k : ℤ) : ℤ) : ℝ) * Real.pi := by
    have h1 := congrArg ((N : ℝ) * ·) hm
    field_simp [hNR] at h1
    push_cast
    linarith
  apply hxN
  rw [hmul, Real.sin_int_mul_pi]

/-- **Shifted cotangent-product summation formula on $\mathbb{R}$**: for every $N \ge 1$ and
$r, s \in \mathbb{R}$ with $\sin((r - s)/2) \ne 0$, $\sin(N r / 2) \ne 0$, and
$\sin(N s / 2) \ne 0$,
$\sum_{k=0}^{N-1} \cot\!\left(\frac{r}{2} + \frac{\pi k}{N}\right)
\cot\!\left(\frac{s}{2} + \frac{\pi k}{N}\right) =
-N - N \cot\!\left(\frac{r - s}{2}\right)\left(\cot\!\left(\frac{N r}{2}\right) -
\cot\!\left(\frac{N s}{2}\right)\right)$. -/
theorem sum_cot_add_pi_div_mul_cot_add_pi_div {N : ℕ} (hN : 0 < N) {r s : ℝ}
    (hrs : Real.sin ((r - s) / 2) ≠ 0)
    (hrN : Real.sin ((N : ℝ) * r / 2) ≠ 0)
    (hsN : Real.sin ((N : ℝ) * s / 2) ≠ 0) :
    ∑ k ∈ Finset.range N,
      Real.cot (r / 2 + Real.pi * (k : ℝ) / (N : ℝ)) *
        Real.cot (s / 2 + Real.pi * (k : ℝ) / (N : ℝ)) =
      -(N : ℝ) - (N : ℝ) * Real.cot ((r - s) / 2) *
        (Real.cot ((N : ℝ) * r / 2) - Real.cot ((N : ℝ) * s / 2)) := by
  apply Complex.ofReal_injective
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let z₁ : ℂ := Complex.exp ((r : ℂ) * Complex.I)
  let z₂ : ℂ := Complex.exp ((s : ℂ) * Complex.I)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hz₁ : z₁ ^ N ≠ 1 := exp_I_pow_ne_one_of_sin_ne_zero hrN
  have hz₂ : z₂ ^ N ≠ 1 := exp_I_pow_ne_one_of_sin_ne_zero hsN
  have hz : z₁ ≠ z₂ := by
    intro heq
    have h1 : Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr heq
    have hpow : Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) ^ 1 = 1 := by simpa using h1
    exact exp_I_pow_ne_one_of_sin_ne_zero (N := 1) (by simpa using hrs) hpow
  have hsum := neg_sum_cayley_mul_primitiveRoot hN hζ hz hz₁ hz₂
  have hLHS :
      -∑ k ∈ Finset.range N,
          ((ζ ^ k * z₁ + 1) * (ζ ^ k * z₂ + 1)) /
            ((ζ ^ k * z₁ - 1) * (ζ ^ k * z₂ - 1)) =
        ((∑ k ∈ Finset.range N,
          Real.cot (r / 2 + Real.pi * (k : ℝ) / (N : ℝ)) *
            Real.cot (s / 2 + Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hζk : ∀ x : ℝ, ζ ^ k * Complex.exp ((x : ℂ) * Complex.I) =
        Complex.exp (((x + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := fun x ↦ by
      dsimp [ζ]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have harg1 : (r + 2 * Real.pi * (k : ℝ) / (N : ℝ)) / 2 =
        r / 2 + Real.pi * (k : ℝ) / (N : ℝ) := by ring
    have harg2 : (s + 2 * Real.pi * (k : ℝ) / (N : ℝ)) / 2 =
        s / 2 + Real.pi * (k : ℝ) / (N : ℝ) := by ring
    have hrk : Real.sin ((r + 2 * Real.pi * (k : ℝ) / (N : ℝ)) / 2) ≠ 0 := by
      rw [harg1]; exact sin_shift_ne_zero_of_sin_mul_ne_zero hN hrN k
    have hsk : Real.sin ((s + 2 * Real.pi * (k : ℝ) / (N : ℝ)) / 2) ≠ 0 := by
      rw [harg2]; exact sin_shift_ne_zero_of_sin_mul_ne_zero hN hsN k
    dsimp [z₁, z₂]
    rw [hζk r, hζk s, neg_exp_cayley_mul_eq_cot_mul_cot hrk hsk, harg1, harg2]
  have hratio_diff : (z₁ + z₂) / (z₁ - z₂) = -Complex.I * (Real.cot ((r - s) / 2) : ℂ) := by
    have hmul : z₁ = Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) * z₂ := by
      dsimp [z₁, z₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hz₂_ne : z₂ ≠ 0 := Complex.exp_ne_zero _
    rw [hmul, show Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) * z₂ + z₂ =
          (Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) + 1) * z₂ by ring,
      show Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) * z₂ - z₂ =
          (Complex.exp (((r - s : ℝ) : ℂ) * Complex.I) - 1) * z₂ by ring,
      mul_div_mul_right _ _ hz₂_ne, exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hrs]
  have hpow_cot : ∀ {x : ℝ} (hxN : Real.sin ((N : ℝ) * x / 2) ≠ 0),
      (Complex.exp ((x : ℂ) * Complex.I) ^ N + 1) /
        (Complex.exp ((x : ℂ) * Complex.I) ^ N - 1) =
        -Complex.I * (Real.cot ((N : ℝ) * x / 2) : ℂ) := fun {x} hxN ↦ by
    rw [← Complex.exp_natCast_mul, show (N : ℂ) * ((x : ℂ) * Complex.I) =
        (((N : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact exp_add_one_div_exp_sub_one_eq_neg_I_mul_cot hxN
  rw [hLHS, hratio_diff, hpow_cot hrN, hpow_cot hsN] at hsum
  rw [hsum]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Opposite-angle even-modulus specialization of the shifted cotangent-product summation formula:
for every $m \ge 1$ and $\theta \in \mathbb{R}$ with $\sin \theta \ne 0$ and $\sin(m \theta) \ne 0$,
$\sum_{k=0}^{2m-1} \cot\!\left(\frac{\theta}{2} + \frac{\pi k}{2m}\right)
\cot\!\left(-\frac{\theta}{2} + \frac{\pi k}{2m}\right) =
-2 m - 4 m \cot \theta\,\cot(m \theta)$. -/
theorem sum_cot_sub_cot_opposite_two_mul {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (hmθ : Real.sin ((m : ℝ) * θ) ≠ 0) :
    ∑ k ∈ Finset.range (2 * m),
      Real.cot (θ / 2 + Real.pi * (k : ℝ) / (2 * (m : ℝ))) *
        Real.cot (-θ / 2 + Real.pi * (k : ℝ) / (2 * (m : ℝ))) =
      -2 * (m : ℝ) - 4 * (m : ℝ) * Real.cot θ * Real.cot ((m : ℝ) * θ) := by
  have h2m : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hrs : Real.sin ((θ - -θ) / 2) ≠ 0 := by
    rwa [show (θ - -θ) / 2 = θ by ring]
  have hrN : Real.sin (((2 * m : ℕ) : ℝ) * θ / 2) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (m : ℝ) * θ / 2 = (m : ℝ) * θ by ring]
    exact hmθ
  have hsN : Real.sin (((2 * m : ℕ) : ℝ) * (-θ) / 2) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (m : ℝ) * (-θ) / 2 = -((m : ℝ) * θ) by ring,
      Real.sin_neg]
    exact neg_ne_zero.mpr hmθ
  have hcot_neg : Real.cot (-((m : ℝ) * θ)) = -Real.cot ((m : ℝ) * θ) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  have h := sum_cot_add_pi_div_mul_cot_add_pi_div h2m hrs hrN hsN
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [show (θ - -θ) / 2 = θ by ring,
    show 2 * (m : ℝ) * θ / 2 = (m : ℝ) * θ by ring,
    show 2 * (m : ℝ) * -θ / 2 = -((m : ℝ) * θ) by ring,
    hcot_neg] at h
  rw [h]
  ring

/-- Concrete witness for `GaussSum.sum_cot_sub_cot_opposite_two_mul` at $m = 1$,
$\theta = \pi / 4$:
$\sum_{k=0}^{1} \cot(\pi / 8 + \pi k / 2)\,\cot(-\pi / 8 + \pi k / 2) = -6$. -/
theorem sum_cot_sub_cot_opposite_two_mul_one_pi_div_four :
    ∑ k ∈ Finset.range (2 * 1),
      Real.cot (Real.pi / 4 / 2 + Real.pi * (k : ℝ) / (2 * (1 : ℕ))) *
        Real.cot (-(Real.pi / 4) / 2 + Real.pi * (k : ℝ) / (2 * (1 : ℕ))) = -6 := by
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have h := sum_cot_sub_cot_opposite_two_mul (m := 1) (by decide) (θ := Real.pi / 4) hsin (by
    rw [Nat.cast_one, one_mul]; exact hsin)
  rw [Nat.cast_one, one_mul, hcot] at h
  simpa using h.trans (by norm_num)

end CayleyCotangent

end GaussSum

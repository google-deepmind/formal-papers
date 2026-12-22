module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Euler–Maclaurin Summation on the Unit Interval and Digamma Harmonic Differences

This module formalizes subinterval integration by parts with midpoint-regularized periodic
Bernoulli kernels (`Real.periodicBernoulli`), Lampret's Euler–Maclaurin summation formula on
$[0, 1]$ (`Bernoulli.euler_maclaurin_sum_range`) with integral remainder
(`Bernoulli.eulerMaclaurinRemainder`), and the finite shifted harmonic sum and Euler reflection
identities for the complex digamma function (`Complex.sum_Ico_inv_add_eq_digamma_sub`,
`Complex.digamma_one_sub_sub_digamma_one_add`).

## Main declarations

- `Bernoulli.eulerMaclaurinRemainder`, `Bernoulli.eulerMaclaurinRemainder_def`:
  Euler–Maclaurin integral remainder $R_{p, n}(g)$ on $[0, 1]$.
- `Bernoulli.hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo`,
  `Bernoulli.integral_periodicBernoulli_mul_eq_sum`,
  `Bernoulli.integral_periodicBernoulli_mul_deriv`: interior differentiability of iterated
  derivatives on $[0, 1]$ and subinterval integration by parts against $\widetilde{B}_k(-n x)$.
- `Bernoulli.euler_maclaurin_sum_range`: Lampret's Euler–Maclaurin summation formula on $[0, 1]$.
- `Complex.sum_Ico_inv_add_eq_digamma_sub`, `Complex.digamma_one_sub_sub_digamma_one_add`: finite
  shifted harmonic difference and shifted reflection identity for `Complex.digamma`.

## References

* Brian Nguyen, *Polynomial formulations of Multivariable Arithmetic Progressions of Alternating
  Powers*, arXiv:2312.00974 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section EulerMaclaurin

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Bernoulli

private lemma Icc_div_subset_Icc_zero_one {n j : ℕ} (hj : j < n) :
    Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ⊆ Icc 0 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  exact fun _ hx ↦ ⟨(div_nonneg (Nat.cast_nonneg j) hn.le).trans hx.1,
    hx.2.trans ((div_le_one hn).mpr (mod_cast hj))⟩

/-- If $g \colon \mathbb{R} \to \mathbb{R}$ is $C^p$ on $[0, 1]$ and $m < p$, then
`iteratedDerivWithin m g (Icc 0 1)` has derivative `iteratedDerivWithin (m + 1) g (Icc 0 1) x` at
every interior point $x \in (0, 1)$. -/
theorem hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo {p m : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffOn ℝ p g (Icc 0 1)) (hm : m < p) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (iteratedDerivWithin m g (Icc 0 1))
      (iteratedDerivWithin (m + 1) g (Icc 0 1) x) x := by
  rw [iteratedDerivWithin_succ]
  exact (hg.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hm)
    (uniqueDiffOn_Icc zero_lt_one) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- The Euler–Maclaurin integral remainder
$R_{p, n}(g) = -\frac{1}{n^p\, p!}
\int_0^1 \widetilde{B}_p(-n x)\, g^{(p)}_{[0,1]}(x)\, \mathrm{d}x$ on $[0, 1]$. -/
noncomputable def eulerMaclaurinRemainder (p n : ℕ) (g : ℝ → ℝ) : ℝ :=
  -(1 / ((n : ℝ) ^ p * (p.factorial : ℝ))) *
    ∫ x in (0 : ℝ)..1,
      Real.periodicBernoulli p (-(n : ℝ) * x) * iteratedDerivWithin p g (Icc 0 1) x

/-- Definitional unfolding of `Bernoulli.eulerMaclaurinRemainder`. -/
theorem eulerMaclaurinRemainder_def (p n : ℕ) (g : ℝ → ℝ) :
    eulerMaclaurinRemainder p n g =
      -(1 / ((n : ℝ) ^ p * (p.factorial : ℝ))) *
        ∫ x in (0 : ℝ)..1,
          Real.periodicBernoulli p (-(n : ℝ) * x) * iteratedDerivWithin p g (Icc 0 1) x :=
  rfl

/-- When $n \ge 1$ and $h$ is continuous on $[0, 1]$,
$\int_0^1 \widetilde{B}_p(-n x)\, h(x)\, \mathrm{d}x$ decomposes into
$\sum_{j=0}^{n - 1} \int_{j/n}^{(j + 1)/n} B_p(1 + j - n x)\, h(x)\, \mathrm{d}x$. -/
theorem integral_periodicBernoulli_mul_eq_sum {p n : ℕ} {h : ℝ → ℝ} (hn : 0 < n)
    (hh : ContinuousOn h (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, Real.periodicBernoulli p (-(n : ℝ) * x) * h x) =
      ∑ j ∈ Finset.range n,
        ∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n),
          bernoulliFun p (1 + (j : ℝ) - (n : ℝ) * x) * h x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_sub : ∀ k < n, IntervalIntegrable
      (fun x ↦ Real.periodicBernoulli p (-(n : ℝ) * x) * h x)
      volume ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) := by
    intro k hk; push_cast
    have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := by gcongr; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    have hcb : Continuous fun x : ℝ ↦ 1 + (k : ℝ) - (n : ℝ) * x := by fun_prop
    have hint := (((((continuous_bernoulliFun p).comp hcb).continuousOn).mul
      (hh.mono (Icc_div_subset_Icc_zero_one hk))).intervalIntegrable_of_Icc (μ := volume) hle).def'
    rw [uIoc_of_le hle] at hint
    exact (hint.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x hx ↦
        (congrArg (· * h x) (Real.periodicBernoulli_neg_mul_eq_of_mem_Ioo_nat hn hx)).symm)
      measurableSet_Ioo
  have hsum := sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / n) (n := n)
    (μ := volume) (f := fun x ↦ Real.periodicBernoulli p (-(n : ℝ) * x) * h x) hint_sub
  simp only [Nat.cast_zero, zero_div, div_self hn', Nat.cast_add, Nat.cast_one] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ integral_congr_Ioo_of_le (by gcongr; linarith) fun x hx ↦
    congrArg (· * h x) (Real.periodicBernoulli_neg_mul_eq_of_mem_Ioo_nat hn hx)

/-- When $k \ge 1$, $n \ge 1$, $f$ and $f'$ are continuous on $[0, 1]$, and $f$ has derivative
$f'(x)$ on $(0, 1)$, integration by parts expresses
$\int_0^1 \widetilde{B}_k(-n x)\, f'(x)\, \mathrm{d}x$ in terms of boundary values, the Riemann sum
when $k = 1$, and $\int_0^1 \widetilde{B}_{k - 1}(-n x)\, f(x)\, \mathrm{d}x$. -/
theorem integral_periodicBernoulli_mul_deriv {k n : ℕ} {f f' : ℝ → ℝ} (hk : 1 ≤ k) (hn : 0 < n)
    (hf : ContinuousOn f (Icc 0 1)) (hf' : ContinuousOn f' (Icc 0 1))
    (hdf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x) :
    (∫ x in (0 : ℝ)..1, Real.periodicBernoulli k (-(n : ℝ) * x) * f' x) =
      bernoulli k * (f 1 - f 0) -
        ite (k = 1) (∑ j ∈ Finset.range n, f ((j : ℝ) / n)) 0 +
        (n : ℝ) * (k : ℝ) *
          ∫ x in (0 : ℝ)..1, Real.periodicBernoulli (k - 1) (-(n : ℝ) * x) * f x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [integral_periodicBernoulli_mul_eq_sum hn hf', integral_periodicBernoulli_mul_eq_sum hn hf]
  have hcongr : ∀ j ∈ Finset.range n,
      (∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n),
          bernoulliFun k (1 + (j : ℝ) - (n : ℝ) * x) * f' x) =
        bernoulli k * (f (((j + 1 : ℕ) : ℝ) / n) - f ((j : ℝ) / n)) -
          ite (k = 1) (f ((j : ℝ) / n)) 0 +
          (n : ℝ) * (k : ℝ) *
            ∫ x in ((j : ℝ) / n)..(((j : ℝ) + 1) / n),
              bernoulliFun (k - 1) (1 + (j : ℝ) - (n : ℝ) * x) * f x := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hle : (j : ℝ) / n ≤ ((j : ℝ) + 1) / n := by gcongr; linarith
    have hsub : [[(j : ℝ) / n, ((j : ℝ) + 1) / n]] ⊆ Icc 0 1 := by
      rw [uIcc_of_le hle]; exact Icc_div_subset_Icc_zero_one hj_lt
    have hdu : ∀ x ∈ Ioo (min ((j : ℝ) / n) (((j : ℝ) + 1) / n))
        (max ((j : ℝ) / n) (((j : ℝ) + 1) / n)),
        HasDerivAt (fun t ↦ bernoulliFun k (1 + (j : ℝ) - (n : ℝ) * t))
          (-((n : ℝ) * (k : ℝ) * bernoulliFun (k - 1) (1 + (j : ℝ) - (n : ℝ) * x))) x := by
      intro x _
      have hbern := hasDerivAt_bernoulliFun (k - 1 + 1) (1 + (j : ℝ) - (n : ℝ) * x)
      rw [Nat.add_sub_cancel, Nat.sub_add_cancel hk] at hbern
      convert hbern.comp x
        ((hasDerivAt_const x (1 + (j : ℝ))).fun_sub ((hasDerivAt_id x).const_mul (n : ℝ))) using 1
      · rfl
      · ring
    have hdv : ∀ x ∈ Ioo (min ((j : ℝ) / n) (((j : ℝ) + 1) / n))
        (max ((j : ℝ) / n) (((j : ℝ) + 1) / n)), HasDerivAt f (f' x) x := by
      rw [min_eq_left hle, max_eq_right hle]
      exact fun x hx ↦ hdf x ⟨(div_nonneg (Nat.cast_nonneg j) hn_pos.le).trans_lt hx.1,
        hx.2.trans_le ((div_le_one hn_pos).mpr (mod_cast hj_lt))⟩
    have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (j : ℝ) / n) (b := ((j : ℝ) + 1) / n)
      (u := fun x ↦ bernoulliFun k (1 + (j : ℝ) - (n : ℝ) * x))
      (u' := fun x ↦ -((n : ℝ) * (k : ℝ) * bernoulliFun (k - 1) (1 + (j : ℝ) - (n : ℝ) * x)))
      (v := f) (v' := f')
      (((continuous_bernoulliFun k).comp (by fun_prop)).continuousOn) (hf.mono hsub) hdu hdv
      (((continuous_const.mul
        ((continuous_bernoulliFun (k - 1)).comp (by fun_prop))).neg).intervalIntegrable _ _)
      ((hf'.mono hsub).intervalIntegrable)
    simp_rw [hibp, (by field_simp; ring : 1 + (j : ℝ) - (n : ℝ) * (((j : ℝ) + 1) / n) = 0),
      (by field_simp; ring : 1 + (j : ℝ) - (n : ℝ) * ((j : ℝ) / n) = 1),
      bernoulliFun_eval_one, bernoulliFun_eval_zero, neg_mul, mul_assoc,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, Nat.cast_add,
      Nat.cast_one]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ ↦ f ((j : ℝ) / n)) n]
  simp only [Nat.cast_zero, zero_div, div_self hn']
  split_ifs <;> simp

/-- For $p \ge 1$, $n \ge 1$, and $g \in C^p([0, 1])$, Lampret's Euler–Maclaurin formula equates
$\sum_{j=0}^{n - 1} \frac{1}{n}\, g(j/n)$ to $\int_0^1 g(x)\, \mathrm{d}x$ plus the Bernoulli
boundary sum up to order $p$ and `Bernoulli.eulerMaclaurinRemainder p n g`. -/
theorem euler_maclaurin_sum_range {p n : ℕ} {g : ℝ → ℝ} (hp : 1 ≤ p) (hn : 0 < n)
    (hg : ContDiffOn ℝ p g (Icc 0 1)) :
    (∑ j ∈ Finset.range n, (1 / (n : ℝ)) * g ((j : ℝ) / n)) =
      (∫ x in (0 : ℝ)..1, g x) +
        (∑ l ∈ Finset.Icc 1 p,
          (1 / (n : ℝ) ^ l) * (bernoulli l / (l.factorial : ℝ)) *
            (iteratedDerivWithin (l - 1) g (Icc 0 1) 1 -
              iteratedDerivWithin (l - 1) g (Icc 0 1) 0)) +
        eulerMaclaurinRemainder p n g := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction p, hp using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      tsub_self, iteratedDerivWithin_zero]
    have hibp := integral_periodicBernoulli_mul_deriv (k := 1) le_rfl hn hg.continuousOn
      (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))
      (fun _ hx ↦ by
        simpa using hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo hg Nat.zero_lt_one hx)
    simp only [↓reduceIte, Nat.cast_one, mul_one, tsub_self, Real.periodicBernoulli_zero,
      one_mul] at hibp
    rw [eulerMaclaurinRemainder_def, hibp, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      ← Finset.mul_sum]
    field_simp; ring
  | succ k hk ih =>
    have hp1 : k + 1 ≠ 1 := by omega
    have hibp := integral_periodicBernoulli_mul_deriv (Nat.le_add_left 1 k) hn
      (hg.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.le_succ k))
        (uniqueDiffOn_Icc zero_lt_one))
      (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one))
      (fun _ hx ↦ hasDerivAt_iteratedDerivWithin_Icc_of_mem_Ioo hg (Nat.lt_succ_self k) hx)
    simp only [hp1, ↓reduceIte, sub_zero, Nat.add_sub_cancel] at hibp
    have hp_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hpf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrem : eulerMaclaurinRemainder k n g =
        (1 / (n : ℝ) ^ (k + 1)) * (bernoulli (k + 1) / ((k + 1).factorial : ℝ)) *
          (iteratedDerivWithin k g (Icc 0 1) 1 - iteratedDerivWithin k g (Icc 0 1) 0) +
          eulerMaclaurinRemainder (k + 1) n g := by
      rw [eulerMaclaurinRemainder_def, eulerMaclaurinRemainder_def, hibp, pow_succ,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    rw [ih (hg.of_le (Nat.cast_le.mpr (Nat.le_succ k))), hrem,
      Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), Nat.add_sub_cancel]
    ring

end Bernoulli

namespace Complex

/-- For $z \in \mathbb{C}$ with $1 + z \notin -\mathbb{N}$ and $n \ge 1$, the shifted harmonic sum
$\sum_{k=1}^{n - 1} \frac{1}{k + z}$ equals $\psi(n + z) - \psi(1 + z)$, where $\psi$ is the
complex digamma function. -/
theorem sum_Ico_inv_add_eq_digamma_sub {z : ℂ} (hz : ∀ m : ℕ, 1 + z ≠ -(m : ℂ)) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (1 / ((k : ℂ) + z)) =
      Complex.digamma (n + z) - Complex.digamma (1 + z) := by
  have h1 := Complex.digamma_apply_add_nat hz (n - 1)
  rw [(by rw [Nat.cast_sub hn]; ring : (1 + z) + ((n - 1 : ℕ) : ℂ) = (n : ℂ) + z)] at h1
  rw [h1, add_sub_cancel_left, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- For $z \in \mathbb{C} \setminus \mathbb{Z}$, the complex digamma function $\psi$ satisfies
$\psi(1 - z) - \psi(1 + z) = \pi \cot(\pi z) - \frac{1}{z}$. -/
theorem digamma_one_sub_sub_digamma_one_add {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    Complex.digamma (1 - z) - Complex.digamma (1 + z) =
      Real.pi * Complex.cot (Real.pi * z) - 1 / z := by
  rw [Complex.digamma_one_sub hz, add_comm 1 z,
    Complex.digamma_apply_add_one z (fun m ↦ by simpa using hz (-m)), one_div]
  ring

end Complex

end EulerMaclaurin

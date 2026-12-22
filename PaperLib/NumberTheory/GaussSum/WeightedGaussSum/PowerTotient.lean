module

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Power-Weighted Coprime Residue Sums and Weighted Ramanujan Averages

This module develops the power-weighted coprime residue sum
$\varphi_s(n) = \sum_{\substack{1 \le m \le n \\ \gcd(m, n) = 1}} m^s$
(`PaperLib.ArithmeticFunction.coprimePowSum`) together with its divisor-sum identity,
multiplicative Möbius prime-factor evaluations, the sharp closed-form formula for $\varphi_4(n)$,
and the quadratic and quartic weighted averages of Ramanujan's sum $c_k(j)$ in terms of Euler's
totient $\varphi(k)$ and Jordan's totients $J_2(k), J_4(k)$ under standard Lean axioms:

1. **Power-weighted coprime residue sum**: defines `PaperLib.ArithmeticFunction.coprimePowSum`,
   establishes its `_def`, `_apply`, `_zero_apply`, `_apply_of_ne_zero`, and `_one` evaluation
   API, and proves `PaperLib.ArithmeticFunction.coprimePowSum 0 = ArithmeticFunction.totient`.
2. **Divisor-sum and Möbius identities**: proves the gcd-fiber partition identity
   $\sum_{d \mid n} (n / d)^s \varphi_s(d) = \sum_{j = 1}^n j^s$ and its normalized rational form
   $\sum_{d \mid n} \varphi_s(d) / d^s = (\sum_{j = 1}^n j^s) / n^s$, as well as
   $\sum_{d \mid n} d^r \mu(d) = \prod_{p \mid n} (1 - p^r)$ over $\mathbb{Z}$, $\mathbb{Q}$, and
   $\mathbb{R}$.
3. **Closed form for $\varphi_4(n)$ and $n = 1$ boundary**: establishes
   `PaperLib.ArithmeticFunction.coprimePowSum_four_eq_of_pos` (and its $\mathbb{R}$-cast form) for
   $n \ge 1$ with the explicit boundary term $\frac{1}{2}\mathbf{1}_{n = 1}$, deduces the clean
   formula `PaperLib.ArithmeticFunction.coprimePowSum_four_eq` for $n \ge 2$, and witnesses
   sharpness at $n = 1$ (`PaperLib.ArithmeticFunction.not_coprimePowSum_four_eq_at_one`,
   $1 \neq \frac{1}{2}$).
4. **Weighted Ramanujan sums**: evaluates $\sum_{j = 1}^{k - 1} j^2 c_k(j)$ and
   $\sum_{j = 1}^{k - 1} j^4 c_k(j)$ for $k \ge 2$
   (`PaperLib.ArithmeticFunction.sum_Ico_sq_mul_ramanujanSum`,
   `PaperLib.ArithmeticFunction.sum_Ico_pow_four_mul_ramanujanSum`) via divisor-sum interchange
   and Faulhaber's formulas, together with $k = 1$ sharpness witnesses.

## Main definitions

- `PaperLib.ArithmeticFunction.coprimePowSum`: power-weighted coprime residue sum
  $\varphi_s(n) = \sum_{1 \le m \le n,\, \gcd(m, n) = 1} m^s$.

## Main results

- `PaperLib.ArithmeticFunction.coprimePowSum_def`,
  `PaperLib.ArithmeticFunction.coprimePowSum_apply`,
  `PaperLib.ArithmeticFunction.coprimePowSum_zero_apply`,
  `PaperLib.ArithmeticFunction.coprimePowSum_apply_of_ne_zero`,
  `PaperLib.ArithmeticFunction.coprimePowSum_one`,
  `PaperLib.ArithmeticFunction.coprimePowSum_zero_left`: basic evaluation API for
  `coprimePowSum`.
- `PaperLib.ArithmeticFunction.sum_divisors_pow_div_mul_coprimePowSum`,
  `PaperLib.ArithmeticFunction.sum_divisors_coprimePowSum_div_pow`: divisor-sum identities for
  `coprimePowSum`.
- `PaperLib.ArithmeticFunction.sum_divisors_pow_mul_moebius`,
  `PaperLib.ArithmeticFunction.sum_divisors_pow_mul_moebius_rat`,
  `PaperLib.ArithmeticFunction.sum_divisors_pow_mul_moebius_real`: Möbius prime-factor product
  formulas for $\sum_{d \mid n} d^r \mu(d)$.
- `PaperLib.ArithmeticFunction.coprimePowSum_four_eq_of_pos`,
  `PaperLib.ArithmeticFunction.coprimePowSum_four_eq_of_pos_real`,
  `PaperLib.ArithmeticFunction.coprimePowSum_four_eq`,
  `PaperLib.ArithmeticFunction.coprimePowSum_four_eq_real`,
  `PaperLib.ArithmeticFunction.not_coprimePowSum_four_eq_at_one`: closed forms for $\varphi_4(n)$
  and sharpness at $n = 1$.
- `PaperLib.ArithmeticFunction.sum_Ico_sq_mul_ramanujanSum`,
  `PaperLib.ArithmeticFunction.sum_Ico_pow_four_mul_ramanujanSum`,
  `PaperLib.ArithmeticFunction.not_sum_Ico_sq_mul_ramanujanSum_at_one`,
  `PaperLib.ArithmeticFunction.not_sum_Ico_pow_four_mul_ramanujanSum_at_one`: quadratic and
  quartic weighted Ramanujan sums for $k \ge 2$ and sharpness at $k = 1$.

## References

- E. Alkan, *On the mean square average of special values of $L$-functions*,
  J. Number Theory **131** (2011), 1470–1485, DOI: `10.1016/j.jnt.2011.02.013`.
- E. Alkan, *Values of Dirichlet $L$-functions, Gauss sums and trigonometric sums*,
  Ramanujan J. **26** (2011), 375–398, DOI: `10.1007/s11139-010-9292-8`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  DOI: `10.1007/978-1-4757-5579-4`.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008,
  DOI: `10.1093/oso/9780199219858.001.0001`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  GTM 84, Springer, 1990, DOI: `10.1007/978-1-4757-2103-4`.
* Neha Elizabeth Thomas, Arya Chandran, K Vishnu Namboothiri, *On two mean square averages of
  Dirichlet $L$-function*, arXiv:2102.08844 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ArithmeticFunction

open Finset _root_.ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! ### Definition and basic API of `PaperLib.ArithmeticFunction.coprimePowSum` -/

section Defs

/-- The power-weighted coprime residue sum
$\varphi_s(n) = \sum_{\substack{1 \le m \le n \\ \gcd(m, n) = 1}} m^s$ for $n \ge 1$,
with $\varphi_s(0) = 0$. -/
def coprimePowSum (s : ℕ) : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), m ^ s
  map_zero' := rfl

/-- Unfolded `ZeroHom` definition of `PaperLib.ArithmeticFunction.coprimePowSum`. -/
theorem coprimePowSum_def (s : ℕ) :
    coprimePowSum s =
      ⟨fun n ↦ if n = 0 then 0 else ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), m ^ s,
        rfl⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ArithmeticFunction.coprimePowSum` at `n : ℕ`. -/
@[simp, grind =]
theorem coprimePowSum_apply (s n : ℕ) :
    coprimePowSum s n =
      if n = 0 then 0 else ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), m ^ s := by
  rfl

/-- At `n = 0`, `coprimePowSum s 0 = 0`. -/
theorem coprimePowSum_zero_apply (s : ℕ) : coprimePowSum s 0 = 0 := by rfl

/-- For `n ≠ 0`, `coprimePowSum s n` is the sum of `m ^ s` over `1 ≤ m ≤ n` coprime to `n`. -/
theorem coprimePowSum_apply_of_ne_zero (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    coprimePowSum s n = ∑ m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), m ^ s :=
  ite_eq_right hn

/-- At `n = 1`, `coprimePowSum s 1 = 1` for every `s : ℕ`. -/
theorem coprimePowSum_one (s : ℕ) : coprimePowSum s 1 = 1 := by
  rw [coprimePowSum_apply_of_ne_zero s one_ne_zero]
  simp

/-- At `s = 0`, `coprimePowSum 0` equals Euler's totient `ArithmeticFunction.totient`. -/
@[simp]
theorem coprimePowSum_zero_left : coprimePowSum 0 = totient := by
  ext n
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    simp
  · simp
  · rw [coprimePowSum_apply_of_ne_zero 0 (by omega), totient_apply, Nat.totient_eq_card_coprime]
    have hfilt : (Finset.Icc 1 n).filter (Nat.Coprime · n) =
        (Finset.range n).filter (Nat.Coprime n) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm (m := n)]
      constructor
      · rintro ⟨⟨_, hmn⟩, hcop⟩
        refine ⟨lt_of_le_of_ne hmn fun hm_eq ↦ ?_, hcop⟩
        have h1 : n = 1 := by simpa [hm_eq] using hcop
        omega
      · rintro ⟨hmn, hcop⟩
        refine ⟨⟨Nat.pos_of_ne_zero fun hm0 ↦ ?_, hmn.le⟩, hcop⟩
        subst hm0
        have h1 : n = 1 := by simpa using hcop
        omega
    rw [hfilt]
    simp

end Defs

/-! ### Divisor-sum and Möbius inversion identities -/

section DivisorSumAndMoebius

/-- Integral gcd-fiber partition identity: for `s : ℕ` and `1 ≤ n`,
`∑ d ∈ n.divisors, (n / d) ^ s * coprimePowSum s d = ∑ j ∈ Finset.Icc 1 n, j ^ s`. -/
theorem sum_divisors_pow_div_mul_coprimePowSum (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (n / d) ^ s * coprimePowSum s d = ∑ j ∈ Finset.Icc 1 n, j ^ s := by
  have hn0 : n ≠ 0 := by omega
  have hsigma :
      ∑ d ∈ n.divisors, (n / d) ^ s * coprimePowSum s d =
        ∑ p ∈ n.divisors.sigma (fun d ↦ (Finset.Icc 1 d).filter (Nat.Coprime · d)),
          ((n / p.1) * p.2) ^ s := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    rw [coprimePowSum_apply_of_ne_zero s hd0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow]
  rw [hsigma]
  refine Finset.sum_nbij'
    (fun p ↦ (n / p.1) * p.2)
    (fun j ↦ ⟨n / j.gcd n, j / j.gcd n⟩)
    ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hd_dvd, _⟩, ⟨hm1, hmd⟩, _⟩
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd)
      (Nat.pos_of_dvd_of_pos hd_dvd hn)
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hnd_pos hm1, ?_⟩
    calc (n / d) * m ≤ (n / d) * d := Nat.mul_le_mul_left _ hmd
      _ = n := Nat.div_mul_cancel hd_dvd
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hg_pos : 0 < j.gcd n := Nat.gcd_pos_of_pos_right j hn
    have hg_dvd_j : j.gcd n ∣ j := Nat.gcd_dvd_left j n
    have hg_dvd_n : j.gcd n ∣ n := Nat.gcd_dvd_right j n
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.div_dvd_of_dvd hg_dvd_n, hn0⟩, ⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hj.1 hg_dvd_j) hg_pos
    · exact Nat.div_le_div_right hj.2
    · rw [Nat.Coprime, Nat.gcd_div hg_dvd_j hg_dvd_n, Nat.div_self hg_pos]
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hd_dvd, _⟩, ⟨_, _⟩, hm_cop⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
    have hgcd : ((n / d) * m).gcd n = n / d := by
      calc ((n / d) * m).gcd n
          = ((n / d) * m).gcd ((n / d) * d) := by rw [Nat.div_mul_cancel hd_dvd]
        _ = n / d := by rw [Nat.gcd_mul_left, hm_cop.gcd_eq_one, mul_one]
    ext
    · simp only [hgcd, Nat.div_div_self hd_dvd hn0]
    · simp only [hgcd, Nat.mul_div_cancel_left m hnd_pos, heq_eq_eq]
  · intro j _
    have hg_dvd_j : j.gcd n ∣ j := Nat.gcd_dvd_left j n
    have hg_dvd_n : j.gcd n ∣ n := Nat.gcd_dvd_right j n
    rw [Nat.div_div_self hg_dvd_n hn0, Nat.mul_div_cancel' hg_dvd_j]

/-- Normalized rational divisor-sum identity: for `s : ℕ` and `1 ≤ n`,
`∑ d ∈ n.divisors, (coprimePowSum s d : ℚ) / (d : ℚ) ^ s =`
`(∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ s) / (n : ℚ) ^ s`. -/
theorem sum_divisors_coprimePowSum_div_pow (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (coprimePowSum s d : ℚ) / (d : ℚ) ^ s =
      (∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ s) / (n : ℚ) ^ s := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hnat := congrArg (Nat.cast (R := ℚ)) (sum_divisors_pow_div_mul_coprimePowSum s hn)
  push_cast at hnat
  rw [← hnat, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  rw [Nat.cast_div hd_dvd hd_pos.ne', div_pow]
  field_simp [hn_pos.ne', hd_pos.ne']

/-- Euler prime-factor product over `ℤ` for `∑ d ∈ n.divisors, (d : ℤ) ^ r * μ d` when `1 ≤ n`. -/
theorem sum_divisors_pow_mul_moebius (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) ^ r * μ d = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ r) := by
  have hn0 : n ≠ 0 := by omega
  have hprod := IsMultiplicative.prodPrimeFactors_one_sub
    (ArithmeticFunction.pow r : ArithmeticFunction ℤ)
    (isMultiplicative_pow (k := r)).natCast hn0
  have hleft :
      ∏ p ∈ n.primeFactors, (1 - (ArithmeticFunction.pow r : ArithmeticFunction ℤ) p) =
        ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ r) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp [pow_apply, hp0]
  have hright :
      ∑ d ∈ n.divisors, μ d * (ArithmeticFunction.pow r : ArithmeticFunction ℤ) d =
        ∑ d ∈ n.divisors, (d : ℤ) ^ r * μ d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [pow_apply, hd0, mul_comm]
  exact hright.symm.trans (hprod.symm.trans hleft)

/-- Rational Euler prime-factor product for `∑ d ∈ n.divisors, (d : ℚ) ^ r * (μ d : ℚ)` when
`1 ≤ n`. -/
theorem sum_divisors_pow_mul_moebius_rat (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℚ) ^ r * (μ d : ℚ) = ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ r) := by
  have h := congrArg (Int.cast (R := ℚ)) (sum_divisors_pow_mul_moebius r hn)
  push_cast at h
  exact h

/-- Real Euler prime-factor product for `∑ d ∈ n.divisors, (d : ℝ) ^ r * (μ d : ℝ)` when
`1 ≤ n`. -/
theorem sum_divisors_pow_mul_moebius_real (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℝ) ^ r * (μ d : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ r) := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_divisors_pow_mul_moebius r hn)
  push_cast at h
  exact h

end DivisorSumAndMoebius

/-! ### Closed form for `coprimePowSum 4 n` and sharpness at `n = 1` -/

section PowerFourClosedForm

private lemma sum_Icc_sq_rat (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ 2 =
      (n : ℚ) ^ 3 / 3 + (n : ℚ) ^ 2 / 2 + (n : ℚ) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_Icc_pow_four_rat (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ 4 =
      (n : ℚ) ^ 5 / 5 + (n : ℚ) ^ 4 / 2 + (n : ℚ) ^ 3 / 3 - (n : ℚ) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_divisors_pow_mul_moebius_div_rat (r k : ℕ) :
    ∑ d ∈ k.divisors, (d : ℚ) ^ r * (μ (k / d) : ℚ) = (jordanTotient r k : ℚ) := by
  have hJ := congrArg (fun f : ArithmeticFunction ℚ ↦ f k)
    (coe_jordanTotient_eq_pow_mul_moebius (R := ℚ) r)
  rw [intCoe_apply, ArithmeticFunction.mul_apply] at hJ
  simp_rw [intCoe_apply] at hJ
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦
    (ArithmeticFunction.pow r : ArithmeticFunction ℚ) x * (μ y : ℚ))] at hJ
  refine Eq.trans ?_ hJ.symm
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [pow_apply, hd0]

private lemma sum_divisorsAntidiagonal_moebius_mul_rat (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) * (x.2 : ℚ) = (n.totient : ℚ) := by
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (μ x : ℚ) * (y : ℚ))]
  have h := sum_divisors_pow_mul_moebius_div_rat 1 n
  rw [jordanTotient_one_apply] at h
  simpa [mul_comm] using h

private lemma sum_divisorsAntidiagonal_moebius_rat (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) = if n = 1 then 1 else 0 := by
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x _ ↦ (μ x : ℚ))]
  have h := sum_divisors_pow_mul_moebius_div_rat 0 n
  rw [jordanTotient_zero_left] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma sum_divisorsAntidiagonal_moebius_div_pow_rat (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) / (x.2 : ℚ) ^ r =
      (∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ r)) / (n : ℚ) ^ r := by
  have hterm :
      ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) / (x.2 : ℚ) ^ r =
        ∑ x ∈ n.divisorsAntidiagonal, ((x.1 : ℚ) ^ r * (μ x.1 : ℚ)) / (n : ℚ) ^ r := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : (x.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hprod ▸ hn0))
    have hx2 : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hprod ▸ hn0))
    have hn_eq : (x.1 : ℚ) * (x.2 : ℚ) = (n : ℚ) := by exact_mod_cast hprod
    rw [← hn_eq, mul_pow]
    field_simp [hx1, hx2]
  rw [hterm, ← Finset.sum_div,
    Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ (x : ℚ) ^ r * (μ x : ℚ)),
    sum_divisors_pow_mul_moebius_rat r hn]

/-- Sharp rational closed form for `coprimePowSum 4 n` for all `1 ≤ n`, including the `n = 1`
boundary correction `1 / 2`. -/
theorem coprimePowSum_four_eq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (coprimePowSum 4 n : ℚ) =
      (if n = 1 then (1 / 2 : ℚ) else 0) +
        (n : ℚ) ^ 4 * (n.totient : ℚ) / 5 +
        (n : ℚ) ^ 3 * (∏ p ∈ n.primeFactors, (1 - (p : ℚ))) / 3 -
        (n : ℚ) * (∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ 3)) / 30 := by
  let f : ℕ → ℚ := fun d ↦ (coprimePowSum 4 d : ℚ) / (d : ℚ) ^ 4
  let g : ℕ → ℚ := fun m ↦
    (m : ℚ) / 5 + 1 / 2 + 1 / (3 * (m : ℚ)) - 1 / (30 * (m : ℚ) ^ 3)
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := fun m hm ↦ by
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    dsimp only [f, g]
    rw [sum_divisors_coprimePowSum_div_pow 4 hm, sum_Icc_pow_four_rat]
    field_simp [hm_ne]
  have hinv := (sum_eq_iff_sum_mul_moebius_eq.mp hfg) n hn
  have hf_eq :
      f n =
        (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) * (x.2 : ℚ)) / 5 +
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ)) / 2 +
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) / (x.2 : ℚ)) / 3 -
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℚ) / (x.2 : ℚ) ^ 3) / 30 := by
    rw [← hinv]
    simp only [g, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hdiv1 := sum_divisorsAntidiagonal_moebius_div_pow_rat 1 hn
  simp only [pow_one] at hdiv1
  rw [sum_divisorsAntidiagonal_moebius_mul_rat n, sum_divisorsAntidiagonal_moebius_rat n,
    hdiv1, sum_divisorsAntidiagonal_moebius_div_pow_rat 3 hn] at hf_eq
  dsimp only [f] at hf_eq
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow4 : (n : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hn_ne
  rw [div_eq_iff hpow4] at hf_eq
  rw [hf_eq]
  have h1 : (if n = 1 then (1 : ℚ) else 0) / 2 * (n : ℚ) ^ 4 =
      if n = 1 then (1 / 2 : ℚ) else 0 := by
    split_ifs with h <;> simp [h]
  rw [sub_mul, add_mul, add_mul, h1]
  field_simp [hn_ne]
  ring

/-- Sharp real closed form for `coprimePowSum 4 n` for all `1 ≤ n`. -/
theorem coprimePowSum_four_eq_of_pos_real {n : ℕ} (hn : 1 ≤ n) :
    (coprimePowSum 4 n : ℝ) =
      (if n = 1 then (1 / 2 : ℝ) else 0) +
        (n : ℝ) ^ 4 * (n.totient : ℝ) / 5 +
        (n : ℝ) ^ 3 * (∏ p ∈ n.primeFactors, (1 - (p : ℝ))) / 3 -
        (n : ℝ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ 3)) / 30 := by
  have h := congrArg (Rat.cast (K := ℝ)) (coprimePowSum_four_eq_of_pos hn)
  have hite : ((if n = 1 then (1 / 2 : ℚ) else 0 : ℚ) : ℝ) =
      if n = 1 then (1 / 2 : ℝ) else 0 := by
    split_ifs <;> norm_num
  push_cast at h
  rw [hite] at h
  exact h

/-- Rational closed form for `coprimePowSum 4 n` when `2 ≤ n`. -/
theorem coprimePowSum_four_eq {n : ℕ} (hn : 2 ≤ n) :
    (coprimePowSum 4 n : ℚ) =
      (n : ℚ) ^ 4 * (n.totient : ℚ) / 5 +
        (n : ℚ) ^ 3 * (∏ p ∈ n.primeFactors, (1 - (p : ℚ))) / 3 -
        (n : ℚ) * (∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ 3)) / 30 := by
  have h := coprimePowSum_four_eq_of_pos (by omega : 1 ≤ n)
  rw [ite_eq_right (by omega : n ≠ 1), zero_add] at h
  exact h

/-- Real closed form for `coprimePowSum 4 n` when `2 ≤ n`. -/
theorem coprimePowSum_four_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (coprimePowSum 4 n : ℝ) =
      (n : ℝ) ^ 4 * (n.totient : ℝ) / 5 +
        (n : ℝ) ^ 3 * (∏ p ∈ n.primeFactors, (1 - (p : ℝ))) / 3 -
        (n : ℝ) * (∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ 3)) / 30 := by
  have h := coprimePowSum_four_eq_of_pos_real (by omega : 1 ≤ n)
  rw [ite_eq_right (by omega : n ≠ 1), zero_add] at h
  exact h

/-- Sharpness at `n = 1`: `coprimePowSum 4 1 = 1` differs from the `n ≥ 2` closed form, which
evaluates to `1 / 2` at `n = 1`. -/
theorem not_coprimePowSum_four_eq_at_one :
    (coprimePowSum 4 1 : ℚ) ≠
      (1 : ℚ) ^ 4 * ((1 : ℕ).totient : ℚ) / 5 +
        (1 : ℚ) ^ 3 * (∏ p ∈ (1 : ℕ).primeFactors, (1 - (p : ℚ))) / 3 -
        (1 : ℚ) * (∏ p ∈ (1 : ℕ).primeFactors, (1 - (p : ℚ) ^ 3)) / 30 := by
  rw [coprimePowSum_one]
  norm_num

end PowerFourClosedForm

/-! ### Quadratic and quartic weighted averages of Ramanujan sums -/

section WeightedRamanujanSums

private lemma sum_Icc_pred_sq_rat {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), (j : ℚ) ^ 2 =
      (m : ℚ) ^ 3 / 3 - (m : ℚ) ^ 2 / 2 + (m : ℚ) / 6 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, sum_Icc_sq_rat]
  push_cast
  ring

private lemma sum_Icc_pred_pow_four_rat {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), (j : ℚ) ^ 4 =
      (m : ℚ) ^ 5 / 5 - (m : ℚ) ^ 4 / 2 + (m : ℚ) ^ 3 / 3 - (m : ℚ) / 30 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, sum_Icc_pow_four_rat]
  push_cast
  ring

private lemma sum_Icc_pred_pow_mul_intRamanujanSum_rat {k : ℕ} (hk : 1 ≤ k) (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℚ) ^ s * (ZMod.intRamanujanSum k j : ℚ) =
      ∑ d ∈ k.divisors, (d : ℚ) ^ (s + 1) * (μ (k / d) : ℚ) *
        ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ s := by
  have hk0 : k ≠ 0 := by omega
  have hram : ∀ j ∈ Finset.Icc 1 (k - 1),
      (j : ℚ) ^ s * (ZMod.intRamanujanSum k j : ℚ) =
        ∑ d ∈ k.divisors,
          if d ∣ j then (j : ℚ) ^ s * ((d : ℚ) * (μ (k / d) : ℚ)) else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hgcd_ne : j.gcd k ≠ 0 := Nat.gcd_ne_zero_right hk0
    have hfilt : (Int.gcd (j : ℤ) k).divisors = k.divisors.filter (· ∣ j) := by
      rw [Int.gcd_natCast_natCast]
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, hgcd_ne, hk0,
        ne_eq, not_false_eq_true, and_true]
      tauto
    rw [ZMod.intRamanujanSum_def, hfilt, Int.cast_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  calc
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℚ) ^ s * (ZMod.intRamanujanSum k j : ℚ)
      = ∑ j ∈ Finset.Icc 1 (k - 1), ∑ d ∈ k.divisors,
          if d ∣ j then (j : ℚ) ^ s * ((d : ℚ) * (μ (k / d) : ℚ)) else 0 :=
        Finset.sum_congr rfl hram
    _ = ∑ d ∈ k.divisors, ∑ j ∈ Finset.Icc 1 (k - 1),
          if d ∣ j then (j : ℚ) ^ s * ((d : ℚ) * (μ (k / d) : ℚ)) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ k.divisors, (d : ℚ) ^ (s + 1) * (μ (k / d) : ℚ) *
          ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ s := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter]
        have hmult :
            ∑ j ∈ (Finset.Icc 1 (k - 1)).filter (d ∣ ·), (j : ℚ) ^ s =
              (d : ℚ) ^ s * ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ s := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun t _ ↦ d * t) ?_ ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_Icc] at ht
            have hlt : t < k / d := by
              have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
              omega
            have hmul_lt : d * t < k := by
              calc d * t < d * (k / d) := Nat.mul_lt_mul_of_pos_left hlt hd_pos
                _ = k := Nat.mul_div_cancel' hd_dvd
            simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
            exact ⟨Nat.mul_pos hd_pos ht.1, by omega⟩
          · intro a _ b _ hab
            exact Nat.eq_of_mul_eq_mul_left hd_pos hab
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_Icc] at hj
            obtain ⟨t, rfl⟩ := hj.2
            have ht1 : 1 ≤ t := by
              by_contra ht0
              have ht_zero : t = 0 := by omega
              subst ht_zero
              omega
            have hlt : t < k / d := by
              have hdt_lt : d * t < d * (k / d) := by
                rw [Nat.mul_div_cancel' hd_dvd]
                omega
              exact Nat.lt_of_mul_lt_mul_left hdt_lt
            exact ⟨t, Finset.mem_Icc.mpr ⟨ht1, by omega⟩, rfl⟩
          · intro t _
            push_cast
            rw [mul_pow]
        calc
          ∑ j ∈ (Finset.Icc 1 (k - 1)).filter (d ∣ ·), (j : ℚ) ^ s * ((d : ℚ) * (μ (k / d) : ℚ))
            = (∑ j ∈ (Finset.Icc 1 (k - 1)).filter (d ∣ ·), (j : ℚ) ^ s) *
                ((d : ℚ) * (μ (k / d) : ℚ)) := (Finset.sum_mul _ _ _).symm
          _ = (d : ℚ) ^ s * (∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ s) *
                ((d : ℚ) * (μ (k / d) : ℚ)) := by rw [hmult]
          _ = (d : ℚ) ^ (s + 1) * (μ (k / d) : ℚ) *
                ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ s := by
              rw [pow_succ]; ring

private lemma sum_divisors_moebius_div_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ d ∈ k.divisors, (μ (k / d) : ℚ) = 0 := by
  have h := sum_divisors_pow_mul_moebius_div_rat 0 k
  rw [jordanTotient_zero_left] at h
  simpa [ArithmeticFunction.one_apply, show k ≠ 1 by omega] using h

private lemma sum_divisors_id_mul_moebius_div_eq (k : ℕ) :
    ∑ d ∈ k.divisors, (d : ℚ) * (μ (k / d) : ℚ) = (k.totient : ℚ) := by
  have h := sum_divisors_pow_mul_moebius_div_rat 1 k
  rw [jordanTotient_one_apply] at h
  simpa using h

/-- Quadratic weighted average of Ramanujan sums: for every `k ≥ 2`,
`∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * ZMod.ramanujanSum k (j : ZMod k) =`
`-(k : ℂ) ^ 2 * (k.totient : ℂ) / 2 + (k : ℂ) * (ArithmeticFunction.jordanTotient 2 k : ℂ) / 6`. -/
theorem sum_Ico_sq_mul_ramanujanSum {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 2 * ZMod.ramanujanSum k (j : ZMod k) =
      -(k : ℂ) ^ 2 * (k.totient : ℂ) / 2 +
        (k : ℂ) * (ArithmeticFunction.jordanTotient 2 k : ℂ) / 6 := by
  have hk1 : 1 ≤ k := by omega
  have hrat :
      ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℚ) ^ 2 * (ZMod.intRamanujanSum k j : ℚ) =
        -(k : ℚ) ^ 2 * (k.totient : ℚ) / 2 +
          (k : ℚ) * (ArithmeticFunction.jordanTotient 2 k : ℚ) / 6 := by
    rw [sum_Icc_pred_pow_mul_intRamanujanSum_rat hk1 2]
    have hterm : ∀ d ∈ k.divisors,
        (d : ℚ) ^ 3 * (μ (k / d) : ℚ) * ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ 2 =
          (k : ℚ) ^ 3 / 3 * (μ (k / d) : ℚ) -
            (k : ℚ) ^ 2 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
            (k : ℚ) / 6 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) := by
      intro d hd
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hm_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 hd_dvd)
        (Nat.pos_of_mem_divisors hd)
      have hdm : (d : ℚ) * ((k / d : ℕ) : ℚ) = (k : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd
      rw [sum_Icc_pred_sq_rat hm_pos]
      calc
        (d : ℚ) ^ 3 * (μ (k / d) : ℚ) *
            (((k / d : ℕ) : ℚ) ^ 3 / 3 - ((k / d : ℕ) : ℚ) ^ 2 / 2 + ((k / d : ℕ) : ℚ) / 6)
          = ((d : ℚ) * ((k / d : ℕ) : ℚ)) ^ 3 / 3 * (μ (k / d) : ℚ) -
              ((d : ℚ) * ((k / d : ℕ) : ℚ)) ^ 2 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
              ((d : ℚ) * ((k / d : ℕ) : ℚ)) / 6 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) := by ring
        _ = (k : ℚ) ^ 3 / 3 * (μ (k / d) : ℚ) -
              (k : ℚ) ^ 2 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
              (k : ℚ) / 6 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) := by rw [hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_divisors_moebius_div_eq_zero hk, sum_divisors_id_mul_moebius_div_eq k,
      sum_divisors_pow_mul_moebius_div_rat 2 k]
    ring
  have hcast := congrArg (Rat.cast (K := ℂ)) hrat
  push_cast at hcast
  simp_rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
  exact hcast

/-- Quartic weighted average of Ramanujan sums: for every `k ≥ 2`,
`∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 4 * ZMod.ramanujanSum k (j : ZMod k) =`
`-(k : ℂ) ^ 4 * (k.totient : ℂ) / 2 +`
`(k : ℂ) ^ 3 * (ArithmeticFunction.jordanTotient 2 k : ℂ) / 3 -`
`(k : ℂ) * (ArithmeticFunction.jordanTotient 4 k : ℂ) / 30`. -/
theorem sum_Ico_pow_four_mul_ramanujanSum {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℂ) ^ 4 * ZMod.ramanujanSum k (j : ZMod k) =
      -(k : ℂ) ^ 4 * (k.totient : ℂ) / 2 +
        (k : ℂ) ^ 3 * (ArithmeticFunction.jordanTotient 2 k : ℂ) / 3 -
        (k : ℂ) * (ArithmeticFunction.jordanTotient 4 k : ℂ) / 30 := by
  have hk1 : 1 ≤ k := by omega
  have hrat :
      ∑ j ∈ Finset.Icc 1 (k - 1), (j : ℚ) ^ 4 * (ZMod.intRamanujanSum k j : ℚ) =
        -(k : ℚ) ^ 4 * (k.totient : ℚ) / 2 +
          (k : ℚ) ^ 3 * (ArithmeticFunction.jordanTotient 2 k : ℚ) / 3 -
          (k : ℚ) * (ArithmeticFunction.jordanTotient 4 k : ℚ) / 30 := by
    rw [sum_Icc_pred_pow_mul_intRamanujanSum_rat hk1 4]
    have hterm : ∀ d ∈ k.divisors,
        (d : ℚ) ^ 5 * (μ (k / d) : ℚ) * ∑ t ∈ Finset.Icc 1 (k / d - 1), (t : ℚ) ^ 4 =
          (k : ℚ) ^ 5 / 5 * (μ (k / d) : ℚ) -
            (k : ℚ) ^ 4 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
            (k : ℚ) ^ 3 / 3 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) -
            (k : ℚ) / 30 * ((d : ℚ) ^ 4 * (μ (k / d) : ℚ)) := by
      intro d hd
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hm_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk1 hd_dvd)
        (Nat.pos_of_mem_divisors hd)
      have hdm : (d : ℚ) * ((k / d : ℕ) : ℚ) = (k : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd
      rw [sum_Icc_pred_pow_four_rat hm_pos]
      calc
        (d : ℚ) ^ 5 * (μ (k / d) : ℚ) *
            (((k / d : ℕ) : ℚ) ^ 5 / 5 - ((k / d : ℕ) : ℚ) ^ 4 / 2 +
              ((k / d : ℕ) : ℚ) ^ 3 / 3 - ((k / d : ℕ) : ℚ) / 30)
          = ((d : ℚ) * ((k / d : ℕ) : ℚ)) ^ 5 / 5 * (μ (k / d) : ℚ) -
              ((d : ℚ) * ((k / d : ℕ) : ℚ)) ^ 4 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
              ((d : ℚ) * ((k / d : ℕ) : ℚ)) ^ 3 / 3 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) -
              ((d : ℚ) * ((k / d : ℕ) : ℚ)) / 30 * ((d : ℚ) ^ 4 * (μ (k / d) : ℚ)) := by ring
        _ = (k : ℚ) ^ 5 / 5 * (μ (k / d) : ℚ) -
              (k : ℚ) ^ 4 / 2 * ((d : ℚ) * (μ (k / d) : ℚ)) +
              (k : ℚ) ^ 3 / 3 * ((d : ℚ) ^ 2 * (μ (k / d) : ℚ)) -
              (k : ℚ) / 30 * ((d : ℚ) ^ 4 * (μ (k / d) : ℚ)) := by rw [hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_divisors_moebius_div_eq_zero hk,
      sum_divisors_id_mul_moebius_div_eq k, sum_divisors_pow_mul_moebius_div_rat 2 k,
      sum_divisors_pow_mul_moebius_div_rat 4 k]
    ring
  have hcast := congrArg (Rat.cast (K := ℂ)) hrat
  push_cast at hcast
  simp_rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
  exact hcast

/-- Sharpness at `k = 1` for `sum_Ico_sq_mul_ramanujanSum`: the empty sum vanishes whereas the
right-hand side evaluates to `-1 / 3 ≠ 0`. -/
theorem not_sum_Ico_sq_mul_ramanujanSum_at_one :
    ∑ j ∈ Finset.Icc (1 : ℕ) (1 - 1), (j : ℂ) ^ 2 * ZMod.ramanujanSum 1 (j : ZMod 1) ≠
      -(1 : ℂ) ^ 2 * ((1 : ℕ).totient : ℂ) / 2 +
        (1 : ℂ) * (ArithmeticFunction.jordanTotient 2 1 : ℂ) / 6 := by
  rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  simp [jordanTotient_apply_one]
  norm_num

/-- Sharpness at `k = 1` for `sum_Ico_pow_four_mul_ramanujanSum`: the empty sum vanishes whereas
the right-hand side evaluates to `-1 / 5 ≠ 0`. -/
theorem not_sum_Ico_pow_four_mul_ramanujanSum_at_one :
    ∑ j ∈ Finset.Icc (1 : ℕ) (1 - 1), (j : ℂ) ^ 4 * ZMod.ramanujanSum 1 (j : ZMod 1) ≠
      -(1 : ℂ) ^ 4 * ((1 : ℕ).totient : ℂ) / 2 +
        (1 : ℂ) ^ 3 * (ArithmeticFunction.jordanTotient 2 1 : ℂ) / 3 -
        (1 : ℂ) * (ArithmeticFunction.jordanTotient 4 1 : ℂ) / 30 := by
  rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  simp [jordanTotient_apply_one]
  norm_num

end WeightedRamanujanSums

end PaperLib.ArithmeticFunction

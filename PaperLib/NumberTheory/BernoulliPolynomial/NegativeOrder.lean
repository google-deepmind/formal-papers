module

public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Integer-Order Poly-Bernoulli Numbers, Companion Series, and Duality

This module develops Kaneko's poly-Bernoulli numbers $B_n^{(k)} \in \mathbb{Q}$ and the
Arakawa–Kaneko companion poly-Bernoulli numbers $C_n^{(k)} \in \mathbb{Q}$ of integer order
$k \in \mathbb{Z}$, their formal polylogarithm and exponential generating series in
$\mathbb{Q}\llbracket X \rrbracket$, reciprocal binomial conversions, the step recurrence
$B_{n+1}^{(k)} = C_{n+1}^{(k)} + C_n^{(k-1)}$, Kaneko's symmetric Stirling expansions and
dualities $B_n^{(-m)} = B_m^{(-n)}$ and $C_n^{(-k-1)} = C_k^{(-n-1)}$, and the integer-valued
lifts $B_n^{[-k]}, C_n^{[-k]} \in \mathbb{Z}$ culminating in the Arakawa–Kaneko alternating
diagonal sum $\sum_{l=0}^n (-1)^l B_{n-l}^{(-l)} = 0$ ($n \ge 1$).

## Main declarations

- `PowerSeries.polylogSeries`, `PowerSeries.intPolyBernoulliSeries`,
  `PowerSeries.intPolyBernoulliCSeries`, `PowerSeries.subst_one_sub_exp_neg_polylogSeries`,
  `PowerSeries.subst_one_sub_exp_neg_polylogSeries_eq_exp_sub_one_mul`: formal polylogarithm and
  exponential generating series in $\mathbb{Q}\llbracket X \rrbracket$.
- `Bernoulli.intPolyBernoulli`, `Bernoulli.intPolyBernoulliC`,
  `Bernoulli.intPolyBernoulli_eq_sum_intPolyBernoulliC`,
  `Bernoulli.intPolyBernoulliC_eq_sum_intPolyBernoulli`,
  `Bernoulli.intPolyBernoulli_succ_eq_add_intPolyBernoulliC`: integer-order poly-Bernoulli and
  companion poly-Bernoulli numbers, binomial conversions, and step recurrence.
- `Bernoulli.intPolyBernoulli_neg_natCast`, `Bernoulli.intPolyBernoulli_neg_natCast_symm`,
  `Bernoulli.intPolyBernoulliC_neg_succ_natCast`,
  `Bernoulli.intPolyBernoulliC_neg_succ_natCast_symm`, `Bernoulli.intPolyBernoulliC_neg_one_left`:
  Kaneko's symmetric Stirling expansions, positivity, and dualities.
- `Bernoulli.negPolyBernoulli`, `Bernoulli.negPolyBernoulliC`, `Bernoulli.cast_negPolyBernoulli`,
  `Bernoulli.cast_negPolyBernoulliC`, `Bernoulli.sum_alternating_negPolyBernoulli`,
  `Bernoulli.sum_alternating_intPolyBernoulli_neg_natCast`: integer-valued lifts in $\mathbb{Z}$ and
  the Arakawa–Kaneko alternating diagonal sum.

## References

* Peter J. Cameron, C. A. Glass, Kamilla Rekvényi, R. U. Schumacher, *Acyclic orientations and
  poly-Bernoulli numbers*, arXiv:1412.3685 (2014) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Nat PowerSeries

/-! ### Formal polylogarithm series -/

namespace PowerSeries

/-- The formal polylogarithm power series
$\mathrm{Li}_k(X) = \sum_{m=1}^{\infty} X^m / m^k \in \mathbb{Q}\llbracket X \rrbracket$ of integer
order $k \in \mathbb{Z}$. -/
def polylogSeries (k : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else ((m : ℚ) ^ k)⁻¹

/-- Definitional unfolding of `PowerSeries.polylogSeries`. -/
theorem polylogSeries_def (k : ℤ) :
    polylogSeries k = PowerSeries.mk fun m ↦ if m = 0 then 0 else ((m : ℚ) ^ k)⁻¹ := rfl

/-- Constant coefficient of `PowerSeries.polylogSeries`: $[X^0]\mathrm{Li}_k(X) = 0$. -/
@[simp, grind =]
theorem constantCoeff_polylogSeries (k : ℤ) : constantCoeff (polylogSeries k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, polylogSeries_def, coeff_mk, ite_eq_left rfl]

/-- Zeroth coefficient of `PowerSeries.polylogSeries`: $[X^0]\mathrm{Li}_k(X) = 0$. -/
@[grind =]
theorem coeff_polylogSeries_zero (k : ℤ) : coeff 0 (polylogSeries k) = 0 := by simp

/-- Positive-degree coefficient $[X^{m+1}]\mathrm{Li}_k(X) = ((m + 1)^k)^{-1}$. -/
@[simp, grind =]
theorem coeff_polylogSeries_succ (k : ℤ) (m : ℕ) :
    coeff (m + 1) (polylogSeries k) = ((m + 1 : ℚ) ^ k)⁻¹ := by
  rw [polylogSeries_def, coeff_mk, ite_eq_right (Nat.succ_ne_zero m), Nat.cast_add_one]

/-- For every $k \in \mathbb{Z}$, the formal polylogarithm series $\mathrm{Li}_k(X)$ is nonzero. -/
theorem polylogSeries_ne_zero (k : ℤ) : polylogSeries k ≠ 0 := fun h ↦ by
  have h1 := congrArg (coeff 1) h; simp at h1

end PowerSeries

/-! ### Integer-order poly-Bernoulli numbers -/

namespace Bernoulli

/-- Kaneko's integer-order poly-Bernoulli number
$B_n^{(k)} = \sum_{m=0}^n (-1)^{n-m} \frac{m!\,S(n,m)}{(m+1)^k} \in \mathbb{Q}$. -/
def intPolyBernoulli (k : ℤ) (n : ℕ) : ℚ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) / ((m + 1 : ℚ) ^ k)

/-- Definitional unfolding of `Bernoulli.intPolyBernoulli`. -/
theorem intPolyBernoulli_def (k : ℤ) (n : ℕ) :
    intPolyBernoulli k n = ∑ m ∈ range (n + 1),
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) / ((m + 1 : ℚ) ^ k) :=
  rfl

/-- At nonnegative integer order $k \in \mathbb{N}$, `intPolyBernoulli` equals `polyBernoulli`. -/
@[simp, grind =]
theorem intPolyBernoulli_natCast (k n : ℕ) :
    intPolyBernoulli (k : ℤ) n = polyBernoulli k n := by
  rw [intPolyBernoulli_def, polyBernoulli_def]
  exact sum_congr rfl fun m _ ↦ by rw [zpow_natCast]

/-- For every $k \in \mathbb{Z}$, $B_0^{(k)} = 1$. -/
@[simp, grind =]
theorem intPolyBernoulli_zero_right (k : ℤ) : intPolyBernoulli k 0 = 1 := by
  simp [intPolyBernoulli_def]

/-- At order $k = 0$, every poly-Bernoulli number is $B_n^{(0)} = 1$. -/
@[simp, grind =]
theorem intPolyBernoulli_zero_left (n : ℕ) : intPolyBernoulli 0 n = 1 := by
  simpa using (intPolyBernoulli_natCast 0 n).trans (polyBernoulli_zero_left n)

/-- At order $k = 1$, $B_n^{(1)}$ equals `bernoulli'` at $n$ (with $B_1^+ = 1/2$). -/
theorem intPolyBernoulli_one_left (n : ℕ) : intPolyBernoulli 1 n = bernoulli' n := by
  simpa using (intPolyBernoulli_natCast 1 n).trans (polyBernoulli_one_left n)

/-- The Arakawa–Kaneko integer-order companion poly-Bernoulli number
$C_n^{(k)} = \sum_{m=0}^n (-1)^{n-m} \frac{m!\,S(n+1,m+1)}{(m+1)^k} \in \mathbb{Q}$. -/
def intPolyBernoulliC (k : ℤ) (n : ℕ) : ℚ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
      (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / ((m + 1 : ℚ) ^ k)

/-- Definitional unfolding of `Bernoulli.intPolyBernoulliC`. -/
theorem intPolyBernoulliC_def (k : ℤ) (n : ℕ) :
    intPolyBernoulliC k n = ∑ m ∈ range (n + 1),
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / ((m + 1 : ℚ) ^ k) :=
  rfl

/-- At nonnegative order $k \in \mathbb{N}$, `intPolyBernoulliC` equals `polyBernoulliC`. -/
@[simp, grind =]
theorem intPolyBernoulliC_natCast (k n : ℕ) :
    intPolyBernoulliC (k : ℤ) n = polyBernoulliC k n := by
  rw [intPolyBernoulliC_def, polyBernoulliC_def]
  exact sum_congr rfl fun m _ ↦ by rw [zpow_natCast]

/-- For every $k \in \mathbb{Z}$, $C_0^{(k)} = 1$. -/
@[simp, grind =]
theorem intPolyBernoulliC_zero_right (k : ℤ) : intPolyBernoulliC k 0 = 1 := by
  simp [intPolyBernoulliC_def, Nat.stirlingSecond_self]

/-- At order $k = 0$, $C_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem intPolyBernoulliC_zero_left (n : ℕ) :
    intPolyBernoulliC 0 n = if n = 0 then 1 else 0 := by
  simpa using (intPolyBernoulliC_natCast 0 n).trans (polyBernoulliC_zero_left n)

/-- At order $k = 1$, $C_n^{(1)}$ equals `_root_.bernoulli` at $n$ (with $B_1 = -1/2$). -/
theorem intPolyBernoulliC_one_left (n : ℕ) : intPolyBernoulliC 1 n = _root_.bernoulli n := by
  simpa using (intPolyBernoulliC_natCast 1 n).trans (polyBernoulliC_one_left n)

end Bernoulli

/-! ### Formal exponential generating series and polylogarithm composition -/

namespace PowerSeries

/-- Formal exponential generating series
$\mathcal{B}^{(k)}(X) = \sum_{n=0}^{\infty} B_n^{(k)} \frac{X^n}{n!} \in
\mathbb{Q}\llbracket X \rrbracket$. -/
def intPolyBernoulliSeries (k : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ Bernoulli.intPolyBernoulli k n / (n.factorial : ℚ)

/-- Definitional unfolding of `PowerSeries.intPolyBernoulliSeries`. -/
theorem intPolyBernoulliSeries_def (k : ℤ) :
    intPolyBernoulliSeries k =
      PowerSeries.mk fun n ↦ Bernoulli.intPolyBernoulli k n / (n.factorial : ℚ) := rfl

/-- Coefficient $[X^n]\mathcal{B}^{(k)}(X) = B_n^{(k)} / n!$. -/
@[simp, grind =]
theorem coeff_intPolyBernoulliSeries (k : ℤ) (n : ℕ) :
    coeff n (intPolyBernoulliSeries k) = Bernoulli.intPolyBernoulli k n / (n.factorial : ℚ) :=
  coeff_mk n _

/-- Constant coefficient $[X^0]\mathcal{B}^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_intPolyBernoulliSeries (k : ℤ) :
    constantCoeff (intPolyBernoulliSeries k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_intPolyBernoulliSeries]; simp

/-- Formal exponential generating series
$\mathcal{C}^{(k)}(X) = \sum_{n=0}^{\infty} C_n^{(k)} \frac{X^n}{n!} \in
\mathbb{Q}\llbracket X \rrbracket$. -/
def intPolyBernoulliCSeries (k : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ Bernoulli.intPolyBernoulliC k n / (n.factorial : ℚ)

/-- Definitional unfolding of `PowerSeries.intPolyBernoulliCSeries`. -/
theorem intPolyBernoulliCSeries_def (k : ℤ) :
    intPolyBernoulliCSeries k =
      PowerSeries.mk fun n ↦ Bernoulli.intPolyBernoulliC k n / (n.factorial : ℚ) := rfl

/-- Coefficient $[X^n]\mathcal{C}^{(k)}(X) = C_n^{(k)} / n!$. -/
@[simp, grind =]
theorem coeff_intPolyBernoulliCSeries (k : ℤ) (n : ℕ) :
    coeff n (intPolyBernoulliCSeries k) = Bernoulli.intPolyBernoulliC k n / (n.factorial : ℚ) :=
  coeff_mk n _

/-- Constant coefficient $[X^0]\mathcal{C}^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_intPolyBernoulliCSeries (k : ℤ) :
    constantCoeff (intPolyBernoulliCSeries k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_intPolyBernoulliCSeries]; simp

private lemma constantCoeff_one_sub_exp_neg_rat :
    constantCoeff (1 - evalNegHom (exp ℚ)) = 0 := by
  rw [map_sub, constantCoeff_one, evalNegHom, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_exp, sub_self]

/-- The formal power series $1 - \exp(-X) \in \mathbb{Q}\llbracket X \rrbracket$ has nilpotent
(indeed zero) constant term and therefore admits formal substitution into univariate power
series. -/
theorem hasSubst_one_sub_exp_neg : HasSubst (1 - evalNegHom (exp ℚ)) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp_neg_rat

private lemma derivative_one_sub_exp_neg_pow_rat (m : ℕ) :
    d⁄dX ((1 - evalNegHom (exp ℚ)) ^ (m + 1)) =
      PowerSeries.C (m + 1 : ℚ) * (evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m) := by
  have hneg : d⁄dX (evalNegHom (exp ℚ)) = -evalNegHom (exp ℚ) := by
    ext n
    rw [coeff_derivative, map_neg, evalNegHom, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
      factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add_one]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  rw [derivative_pow, Nat.add_sub_cancel, map_sub, derivative_one,
    hneg, zero_sub, neg_neg, map_add, map_natCast, map_one]
  push_cast; ring

private lemma coeff_one_sub_exp_neg_pow_rat (m n : ℕ) :
    coeff n ((1 - evalNegHom (exp ℚ)) ^ m) =
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) * (Nat.stirlingSecond n m : ℚ) /
        (n.factorial : ℚ) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_one_sub_exp_neg_rat,
        zero_pow (Nat.succ_ne_zero m), Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero,
        zero_div]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hderiv := congrArg (coeff n) (derivative_one_sub_exp_neg_pow_rat m)
      have hsplit : evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m =
          (1 - evalNegHom (exp ℚ)) ^ m - (1 - evalNegHom (exp ℚ)) ^ (m + 1) := by
        rw [_root_.pow_succ', sub_mul, one_mul, sub_sub_cancel]
      rw [hsplit, coeff_derivative, coeff_C_mul, map_sub, ih m, ih (m + 1)] at hderiv
      rw [← mul_left_inj' (mod_cast Nat.succ_ne_zero n : (n + 1 : ℚ) ≠ 0), hderiv]
      have hfac_n : ((n + 1).factorial : ℚ) = (n + 1 : ℚ) * (n.factorial : ℚ) := by
        rw [factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      have hfac_m : ((m + 1).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
        rw [factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      rcases lt_or_ge n m with hlt | hge
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt,
          Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_of_lt hlt),
          Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · simp only [Nat.sub_self, pow_zero, one_mul, Nat.stirlingSecond_self, Nat.cast_one,
            mul_one, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
            mul_zero, zero_div, sub_zero, hfac_n]
          field_simp
        · rw [Nat.add_sub_add_right, Nat.stirlingSecond_succ_succ, hfac_n, hfac_m,
            show n - m = (n - (m + 1)) + 1 by omega, pow_succ]
          push_cast; field_simp; ring

private lemma coeff_exp_neg_mul_one_sub_exp_neg_pow_rat (m n : ℕ) :
    coeff n (evalNegHom (exp ℚ) * (1 - evalNegHom (exp ℚ)) ^ m) =
      (-1 : ℚ) ^ (n - m) * (m.factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (m + 1) : ℚ) / (n.factorial : ℚ) := by
  have hderiv := congrArg (coeff n) (derivative_one_sub_exp_neg_pow_rat m)
  rw [coeff_derivative, coeff_C_mul, coeff_one_sub_exp_neg_pow_rat] at hderiv
  rw [← mul_right_inj' (mod_cast Nat.succ_ne_zero m : (m + 1 : ℚ) ≠ 0), ← hderiv,
    Nat.add_sub_add_right, factorial_succ n, factorial_succ m, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_add_one, Nat.cast_add_one]
  field_simp

private lemma coeff_sum_zpow_smul_one_sub_exp_neg_pow (k : ℤ) {N j : ℕ} (hj : j < N) :
    coeff j (∑ m ∈ range N, (((m + 1 : ℚ) ^ k)⁻¹) • (1 - evalNegHom (exp ℚ)) ^ m) =
      coeff j (intPolyBernoulliSeries k) := by
  rw [map_sum (coeff (R := ℚ) j), coeff_intPolyBernoulliSeries, Bernoulli.intPolyBernoulli_def,
    sum_div]
  trans ∑ m ∈ range (j + 1),
      coeff (R := ℚ) j ((((m + 1 : ℚ) ^ k)⁻¹) • (1 - evalNegHom (exp ℚ)) ^ m)
  · refine (sum_subset (range_mono (Nat.add_one_le_iff.mpr hj)) fun m _ hmj ↦ ?_).symm
    rw [map_smul, smul_eq_mul, coeff_one_sub_exp_neg_pow_rat,
      Nat.stirlingSecond_eq_zero_of_lt (by rw [mem_range] at hmj; omega)]; simp
  · exact sum_congr rfl fun m _ ↦ by
      rw [map_smul, smul_eq_mul, coeff_one_sub_exp_neg_pow_rat]; ring

/-- Kaneko's formal exponential generating series identity in $\mathbb{Q}\llbracket X \rrbracket$:
$\mathrm{Li}_k(1 - \exp(-X)) = (1 - \exp(-X))\,\mathcal{B}^{(k)}(X)$ for all $k \in \mathbb{Z}$. -/
theorem subst_one_sub_exp_neg_polylogSeries (k : ℤ) :
    subst (1 - evalNegHom (exp ℚ)) (polylogSeries k) =
      (1 - evalNegHom (exp ℚ)) * intPolyBernoulliSeries k := by
  let U : PowerSeries ℚ := 1 - evalNegHom (exp ℚ)
  ext n
  have hlhs : coeff n (subst U (polylogSeries k)) =
      ∑ m ∈ range n, (((m + 1 : ℚ) ^ k)⁻¹) * coeff n (U ^ (m + 1)) := by
    rw [coeff_subst' hasSubst_one_sub_exp_neg (polylogSeries k) n]
    have hsupp : Function.support
        (fun d : ℕ ↦ coeff d (polylogSeries k) • coeff n (U ^ d)) ⊆ range (n + 1) := fun d hd ↦ by
      rw [Function.mem_support, smul_eq_mul] at hd; by_contra hnot
      rw [Finset.mem_coe, mem_range] at hnot; apply hd
      rw [coeff_one_sub_exp_neg_pow_rat, Nat.stirlingSecond_eq_zero_of_lt (by omega)]; simp
    rw [finsum_eq_sum_of_support_subset _ hsupp, sum_range_succ']
    simp [coeff_polylogSeries_succ, smul_eq_mul]
  let Sn : PowerSeries ℚ := ∑ m ∈ range n, (((m + 1 : ℚ) ^ k)⁻¹) • U ^ m
  have hrhs_trunc : coeff n (U * intPolyBernoulliSeries k) = coeff n (U * Sn) := by
    rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun p hp ↦ ?_
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, coeff_zero_eq_constantCoeff_apply, constantCoeff_one_sub_exp_neg_rat,
        zero_mul, zero_mul]
    · rw [coeff_sum_zpow_smul_one_sub_exp_neg_pow k
        (by have := mem_antidiagonal.mp hp; omega : p.2 < n)]
  have hUSn : U * Sn = ∑ m ∈ range n, (((m + 1 : ℚ) ^ k)⁻¹) • U ^ (m + 1) := by
    dsimp only [Sn]; rw [mul_sum]
    exact sum_congr rfl fun m _ ↦ by rw [mul_smul_comm, _root_.pow_succ']
  rw [hlhs, hrhs_trunc, hUSn, map_sum]
  exact sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]

/-- Exponential shift relation $\mathcal{C}^{(k)}(X) = \exp(-X)\,\mathcal{B}^{(k)}(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem intPolyBernoulliCSeries_eq_exp_neg_mul_intPolyBernoulliSeries (k : ℤ) :
    intPolyBernoulliCSeries k = evalNegHom (exp ℚ) * intPolyBernoulliSeries k := by
  let U : PowerSeries ℚ := 1 - evalNegHom (exp ℚ)
  ext n
  let Tn : PowerSeries ℚ := ∑ m ∈ range (n + 1), (((m + 1 : ℚ) ^ k)⁻¹) • U ^ m
  have htrunc : coeff n (evalNegHom (exp ℚ) * intPolyBernoulliSeries k) =
      coeff n (evalNegHom (exp ℚ) * Tn) := by
    rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun p hp ↦ ?_
    rw [coeff_sum_zpow_smul_one_sub_exp_neg_pow k
      (by have := mem_antidiagonal.mp hp; omega : p.2 < n + 1)]
  rw [htrunc]; dsimp only [Tn, U]
  rw [mul_sum, map_sum, coeff_intPolyBernoulliCSeries, Bernoulli.intPolyBernoulliC_def, sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, coeff_exp_neg_mul_one_sub_exp_neg_pow_rat]; ring

/-- Exponential shift relation $\mathcal{B}^{(k)}(X) = \exp(X)\,\mathcal{C}^{(k)}(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem intPolyBernoulliSeries_eq_exp_mul_intPolyBernoulliCSeries (k : ℤ) :
    intPolyBernoulliSeries k = exp ℚ * intPolyBernoulliCSeries k := by
  rw [intPolyBernoulliCSeries_eq_exp_neg_mul_intPolyBernoulliSeries, ← mul_assoc,
    exp_mul_exp_neg_eq_one, one_mul]

/-- Arakawa–Kaneko formal exponential generating series identity in
$\mathbb{Q}\llbracket X \rrbracket$:
$\mathrm{Li}_k(1 - \exp(-X)) = (\exp(X) - 1)\,\mathcal{C}^{(k)}(X)$. -/
theorem subst_one_sub_exp_neg_polylogSeries_eq_exp_sub_one_mul (k : ℤ) :
    subst (1 - evalNegHom (exp ℚ)) (polylogSeries k) =
      (exp ℚ - 1) * intPolyBernoulliCSeries k := by
  rw [subst_one_sub_exp_neg_polylogSeries,
    intPolyBernoulliSeries_eq_exp_mul_intPolyBernoulliCSeries, ← mul_assoc]
  congr 1
  rw [sub_mul, one_mul, mul_comm (evalNegHom (exp ℚ)) (exp ℚ), exp_mul_exp_neg_eq_one]

end PowerSeries

/-! ### Reciprocal binomial conversions and step recurrence at integer order -/

namespace Bernoulli

private lemma egf_mul_rescale_exp (a b : ℕ → ℚ) (c : ℚ)
    (h : (PowerSeries.mk fun n ↦ a n / (n.factorial : ℚ)) =
      rescale c (exp ℚ) * PowerSeries.mk fun n ↦ b n / (n.factorial : ℚ)) (n : ℕ) :
    a n = ∑ m ∈ range (n + 1), (n.choose m : ℚ) * c ^ (n - m) * b m := by
  rw [← div_left_inj₀ (mod_cast Nat.factorial_ne_zero n : (n.factorial : ℚ) ≠ 0)]
  have hn := congrArg (coeff n) h
  rw [coeff_mk, mul_comm (rescale c (exp ℚ)), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  rw [hn, sum_div]; refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := mem_range_succ_iff.mp hm
  rw [coeff_mk, coeff_rescale, coeff_exp, choose_eq_factorial_div_factorial hmn,
    cast_div_charZero (factorial_mul_factorial_dvd_factorial hmn)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]; push_cast; field_simp

/-- Binomial conversion identity $B_n^{(k)} = \sum_{m=0}^n \binom{n}{m} C_m^{(k)}$ for every
$k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem intPolyBernoulli_eq_sum_intPolyBernoulliC (k : ℤ) (n : ℕ) :
    intPolyBernoulli k n = ∑ m ∈ range (n + 1), (n.choose m : ℚ) * intPolyBernoulliC k m := by
  have h := intPolyBernoulliSeries_eq_exp_mul_intPolyBernoulliCSeries k
  rw [intPolyBernoulliSeries_def, intPolyBernoulliCSeries_def,
    ← RingHom.id_apply (exp ℚ), ← rescale_one] at h
  simpa only [one_pow, mul_one] using egf_mul_rescale_exp _ _ 1 h n

/-- Binomial conversion identity $C_n^{(k)} = \sum_{m=0}^n \binom{n}{m} (-1)^{n-m} B_m^{(k)}$ for
every $k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem intPolyBernoulliC_eq_sum_intPolyBernoulli (k : ℤ) (n : ℕ) :
    intPolyBernoulliC k n =
      ∑ m ∈ range (n + 1), (n.choose m : ℚ) * (-1 : ℚ) ^ (n - m) * intPolyBernoulli k m :=
  egf_mul_rescale_exp _ _ (-1)
    (intPolyBernoulliCSeries_eq_exp_neg_mul_intPolyBernoulliSeries k) n

/-- Arakawa–Kaneko step recurrence $B_{n+1}^{(k)} = C_{n+1}^{(k)} + C_n^{(k-1)}$ for every
$k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem intPolyBernoulli_succ_eq_add_intPolyBernoulliC (k : ℤ) (n : ℕ) :
    intPolyBernoulli k (n + 1) = intPolyBernoulliC k (n + 1) + intPolyBernoulliC (k - 1) n := by
  have hC : intPolyBernoulliC k (n + 1) =
      -intPolyBernoulliC (k - 1) n + intPolyBernoulli k (n + 1) := by
    rw [intPolyBernoulliC_def, intPolyBernoulliC_def, intPolyBernoulli_def]
    have hsplit : ∀ m ∈ range (n + 2),
        (-1 : ℚ) ^ (n + 1 - m) * (m.factorial : ℚ) *
            (Nat.stirlingSecond (n + 2) (m + 1) : ℚ) / ((m + 1 : ℚ) ^ k) =
          (-1 : ℚ) ^ (n + 1 - m) * (m.factorial : ℚ) *
              ((m + 1 : ℚ) * (Nat.stirlingSecond (n + 1) (m + 1) : ℚ)) / ((m + 1 : ℚ) ^ k) +
            (-1 : ℚ) ^ (n + 1 - m) * (m.factorial : ℚ) *
              (Nat.stirlingSecond (n + 1) m : ℚ) / ((m + 1 : ℚ) ^ k) := fun m _ ↦ by
      rw [Nat.stirlingSecond_succ_succ (n + 1) m]; push_cast; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]; congr 1
    rw [sum_range_succ _ (n + 1), Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (n + 1)),
      Nat.cast_zero, mul_zero, mul_zero, zero_div, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm1 : (m + 1 : ℚ) ≠ 0 := mod_cast Nat.succ_ne_zero m
    have hzpow : (m + 1 : ℚ) ^ k = (m + 1 : ℚ) * (m + 1 : ℚ) ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by ring, zpow_add₀ hm1, zpow_one]
    rw [show n + 1 - m = (n - m) + 1 by rw [mem_range] at hm; omega, pow_succ, hzpow]; field_simp
  linarith

/-- Guarded step recurrence $B_n^{(k)} = C_n^{(k)} + C_{n-1}^{(k-1)}$ for $1 \le n$. -/
theorem intPolyBernoulli_eq_add_intPolyBernoulliC_of_pos (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    intPolyBernoulli k n = intPolyBernoulliC k n + intPolyBernoulliC (k - 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ m => exact intPolyBernoulli_succ_eq_add_intPolyBernoulliC k m

/-! ### Kaneko's negative-order symmetric Stirling formula and duality -/

/-- Shifted Stirling--binomial power expansion: for all $r, m \in \mathbb{N}$,
$(r + 1)^m = \sum_{j=0}^m j!\, S(m + 1, j + 1) \binom{r}{j}$. -/
theorem succ_pow_eq_sum_factorial_mul_stirlingSecond_succ_mul_choose (r m : ℕ) :
    (r + 1) ^ m =
      ∑ j ∈ range (m + 1),
        j.factorial * Nat.stirlingSecond (m + 1) (j + 1) * r.choose j := by
  apply Nat.mul_left_cancel (Nat.succ_pos r)
  have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (r + 1) (m + 1)
  rw [_root_.pow_succ'] at hpow
  rw [hpow, sum_range_succ' _ (m + 1), Nat.stirlingSecond_succ_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.succ_descFactorial_succ, Nat.succ_eq_add_one, Nat.descFactorial_eq_factorial_mul_choose]
  ring

private lemma succ_mul_succ_choose_sub_mul_choose (r k : ℕ) :
    (r + 1 : ℤ) * ((r + 1).choose (k + 1) : ℤ) - (r : ℤ) * (r.choose (k + 1) : ℤ) =
      (k + 2 : ℤ) * (r.choose (k + 1) : ℤ) + (k + 1 : ℤ) * (r.choose k : ℤ) := by
  have h1 : (r + 1) * r.choose k = (r.choose k + r.choose (k + 1)) * (k + 1) := by
    rw [← Nat.choose_succ_succ, Nat.add_one_mul_choose_eq]
  have h2z := congrArg (Nat.cast (R := ℤ)) (show (r + 1) * (r + 1).choose (k + 1) =
      (k + 2) * r.choose (k + 1) + (k + 1) * r.choose k + r * r.choose (k + 1) by
    rw [Nat.choose_succ_succ, mul_add, h1]; ring)
  push_cast at h2z; linarith

/-- Alternating Stirling--binomial identity: for all $n, j \in \mathbb{N}$,
$\sum_{r=0}^n (-1)^{n-r} r! \binom{r}{j} S(n, r) = j!\, S(n + 1, j + 1)$ in $\mathbb{Z}$. -/
theorem sum_neg_one_pow_mul_factorial_mul_choose_mul_stirlingSecond (n j : ℕ) :
    ∑ r ∈ range (n + 1),
        (-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) * (r.choose j : ℤ) *
          (Nat.stirlingSecond n r : ℤ) =
      (j.factorial : ℤ) * (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k => simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    rw [sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero,
      add_zero]
    have hsplit : ∀ r ∈ range (n + 1),
        (-1 : ℤ) ^ (n + 1 - (r + 1)) * ((r + 1).factorial : ℤ) * ((r + 1).choose j : ℤ) *
            (Nat.stirlingSecond (n + 1) (r + 1) : ℤ) =
          (-1 : ℤ) ^ (n - r) * (r + 1 : ℤ) * ((r + 1).factorial : ℤ) * ((r + 1).choose j : ℤ) *
              (Nat.stirlingSecond n (r + 1) : ℤ) +
            (-1 : ℤ) ^ (n - r) * (r + 1 : ℤ) * (r.factorial : ℤ) * ((r + 1).choose j : ℤ) *
              (Nat.stirlingSecond n r : ℤ) := fun r _ ↦ by
      rw [Nat.add_sub_add_right, Nat.stirlingSecond_succ_succ, factorial_succ r]
      push_cast; ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hshift :
        (∑ r ∈ range (n + 1),
            (-1 : ℤ) ^ (n - r) * (r + 1 : ℤ) * ((r + 1).factorial : ℤ) * ((r + 1).choose j : ℤ) *
              (Nat.stirlingSecond n (r + 1) : ℤ)) =
          -∑ s ∈ range (n + 1),
              (-1 : ℤ) ^ (n - s) * (s : ℤ) * (s.factorial : ℤ) * (s.choose j : ℤ) *
                (Nat.stirlingSecond n s : ℤ) := by
      rw [sum_range_succ _ n, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, mul_zero, add_zero, sum_range_succ' _ n]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, ← sum_neg_distrib]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [show n - r = (n - (r + 1)) + 1 by rw [mem_range] at hr; omega, pow_succ]
      push_cast; ring
    rw [hshift, ← sum_neg_distrib, ← sum_add_distrib]
    trans ∑ r ∈ range (n + 1), (-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) *
        ((r + 1 : ℤ) * ((r + 1).choose j : ℤ) - (r : ℤ) * (r.choose j : ℤ)) *
        (Nat.stirlingSecond n r : ℤ)
    · exact sum_congr rfl fun r _ ↦ by ring
    cases j with
    | zero =>
      have h0 : ∀ r ∈ range (n + 1),
          (-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) *
              ((r + 1 : ℤ) * ((r + 1).choose 0 : ℤ) - (r : ℤ) * (r.choose 0 : ℤ)) *
              (Nat.stirlingSecond n r : ℤ) =
            (-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) * (r.choose 0 : ℤ) *
              (Nat.stirlingSecond n r : ℤ) := fun r _ ↦ by simp
      rw [sum_congr rfl h0, ih 0, Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
    | succ k =>
      have hk : ∀ r ∈ range (n + 1),
          (-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) *
              ((r + 1 : ℤ) * ((r + 1).choose (k + 1) : ℤ) -
                (r : ℤ) * (r.choose (k + 1) : ℤ)) *
              (Nat.stirlingSecond n r : ℤ) =
            (k + 2 : ℤ) * ((-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) * (r.choose (k + 1) : ℤ) *
                (Nat.stirlingSecond n r : ℤ)) +
              (k + 1 : ℤ) * ((-1 : ℤ) ^ (n - r) * (r.factorial : ℤ) * (r.choose k : ℤ) *
                (Nat.stirlingSecond n r : ℤ)) := fun r _ ↦ by
        rw [succ_mul_succ_choose_sub_mul_choose]; ring
      rw [sum_congr rfl hk, sum_add_distrib, ← mul_sum, ← mul_sum, ih (k + 1), ih k,
        Nat.stirlingSecond_succ_succ (n + 1) (k + 1), factorial_succ k]
      push_cast; ring

private lemma sum_mul_succ_pow_eq_sum_min (f g : ℕ → ℚ) (n k : ℕ)
    (hf : ∀ j, ∑ r ∈ range (n + 1), f r * (r.choose j : ℚ) =
      g j * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ)) :
    ∑ r ∈ range (n + 1), f r * (r + 1 : ℚ) ^ k =
      ∑ j ∈ range (min n k + 1), g j * (j.factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) *
        (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := by
  have hterm : ∀ r ∈ range (n + 1), f r * (r + 1 : ℚ) ^ k =
      ∑ j ∈ range (k + 1), (f r * (r.choose j : ℚ)) *
        ((j.factorial : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ)) := fun r _ ↦ by
    have hpow := congrArg (Nat.cast (R := ℚ))
      (succ_pow_eq_sum_factorial_mul_stirlingSecond_succ_mul_choose r k)
    push_cast at hpow; rw [hpow, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [sum_congr rfl hterm, sum_comm]
  have heval : ∀ j ∈ range (k + 1),
      (∑ r ∈ range (n + 1), (f r * (r.choose j : ℚ)) *
          ((j.factorial : ℚ) * (Nat.stirlingSecond (k + 1) (j + 1) : ℚ))) =
        g j * (j.factorial : ℚ) * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := fun j _ ↦ by
    rw [← sum_mul, hf j]; ring
  rw [sum_congr rfl heval]
  refine (sum_subset (range_mono (Nat.succ_le_succ (min_le_right n k))) fun j hj hjk ↦ ?_).symm
  rw [mem_range] at hj hjk
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + 1 < j + 1)]; simp

/-- Kaneko's symmetric Stirling formula for poly-Bernoulli numbers of nonpositive integer order
($0$-indexed form):
$B_n^{(-m)} = \sum_{j=0}^{\min(n, m)} (j!)^2\, S(n + 1, j + 1)\, S(m + 1, j + 1)$. -/
theorem intPolyBernoulli_neg_natCast (m n : ℕ) :
    intPolyBernoulli (-(m : ℤ)) n =
      ∑ j ∈ range (min n m + 1),
        ((j.factorial : ℚ) ^ 2) * (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) *
          (Nat.stirlingSecond (m + 1) (j + 1) : ℚ) := by
  rw [intPolyBernoulli_def]
  trans ∑ r ∈ range (n + 1),
      ((-1 : ℚ) ^ (n - r) * (r.factorial : ℚ) * (Nat.stirlingSecond n r : ℚ)) * (r + 1 : ℚ) ^ m
  · exact sum_congr rfl fun r _ ↦ by rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
  rw [sum_mul_succ_pow_eq_sum_min _ (fun j ↦ (j.factorial : ℚ)) n m fun j ↦ by
    have h := congrArg (Int.cast (R := ℚ))
      (sum_neg_one_pow_mul_factorial_mul_choose_mul_stirlingSecond n j)
    push_cast at h; convert h using 1; exact sum_congr rfl fun r _ ↦ by ring]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Kaneko's symmetric Stirling formula ($1$-indexed form over `Finset.Icc`):
$B_n^{(-m)} = \sum_{j=1}^{\min(n+1, m+1)} ((j - 1)!)^2\, S(n + 1, j)\, S(m + 1, j)$. -/
theorem intPolyBernoulli_neg_natCast_eq_sum_Icc (m n : ℕ) :
    intPolyBernoulli (-(m : ℤ)) n =
      ∑ j ∈ Finset.Icc 1 (min (n + 1) (m + 1)),
        (((j - 1).factorial : ℚ) ^ 2) * (Nat.stirlingSecond (n + 1) j : ℚ) *
          (Nat.stirlingSecond (m + 1) j : ℚ) := by
  rw [intPolyBernoulli_neg_natCast]
  refine sum_nbij (· + 1) (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega)
    (fun i _ j _ hij ↦ by dsimp only at hij; omega)
    (fun k hk ↦ ⟨k - 1, by
      rw [Finset.mem_coe, mem_Icc] at hk; rw [Finset.mem_coe, mem_range]; dsimp only; omega⟩)
    (fun j _ ↦ by simp)

/-- Every poly-Bernoulli number of nonpositive integer order satisfies $B_n^{(-m)} \ge 1$. -/
theorem one_le_intPolyBernoulli_neg_natCast (m n : ℕ) :
    1 ≤ intPolyBernoulli (-(m : ℤ)) n := by
  rw [intPolyBernoulli_neg_natCast, sum_range_succ' _ (min n m)]
  have h0 : (((0 : ℕ).factorial : ℚ) ^ 2) * (Nat.stirlingSecond (n + 1) 1 : ℚ) *
      (Nat.stirlingSecond (m + 1) 1 : ℚ) = 1 := by simp [Nat.stirlingSecond_one_right]
  have hnonneg : 0 ≤ ∑ j ∈ range (min n m),
      (((j + 1).factorial : ℚ) ^ 2) * (Nat.stirlingSecond (n + 1) (j + 2) : ℚ) *
        (Nat.stirlingSecond (m + 1) (j + 2) : ℚ) := sum_nonneg fun j _ ↦ by positivity
  linarith

/-- Every poly-Bernoulli number of nonpositive integer order satisfies $B_n^{(-m)} > 0$. -/
theorem intPolyBernoulli_neg_natCast_pos (m n : ℕ) :
    0 < intPolyBernoulli (-(m : ℤ)) n :=
  lt_of_lt_of_le zero_lt_one (one_le_intPolyBernoulli_neg_natCast m n)

/-- Kaneko's duality at nonpositive integer order: $B_n^{(-m)} = B_m^{(-n)}$. -/
theorem intPolyBernoulli_neg_natCast_symm (m n : ℕ) :
    intPolyBernoulli (-(m : ℤ)) n = intPolyBernoulli (-(n : ℤ)) m := by
  rw [intPolyBernoulli_neg_natCast, intPolyBernoulli_neg_natCast, min_comm]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Closed form at order $k = -1$: $B_n^{(-1)} = 2^n$. -/
theorem intPolyBernoulli_neg_one_left (n : ℕ) : intPolyBernoulli (-1) n = (2 : ℚ) ^ n := by
  have h := intPolyBernoulli_neg_natCast_symm 1 n; simp only [Nat.cast_one] at h
  rw [h, intPolyBernoulli_def, sum_range_succ, sum_range_one]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_add, Nat.sub_self,
    pow_zero, factorial_one, Nat.cast_one, Nat.stirlingSecond_self, zpow_neg, zpow_natCast,
    div_inv_eq_mul]
  norm_num

/-- Closed form at order $k = -2$: $B_n^{(-2)} = 2 \cdot 3^n - 2^n$. -/
theorem intPolyBernoulli_neg_two_left (n : ℕ) :
    intPolyBernoulli (-2) n = 2 * (3 : ℚ) ^ n - (2 : ℚ) ^ n := by
  have h := intPolyBernoulli_neg_natCast_symm 2 n; norm_num at h
  rw [h, intPolyBernoulli_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_add,
    Nat.stirlingSecond_one_right 1, Nat.stirlingSecond_self 2, Nat.sub_self, pow_zero,
    factorial_one, factorial_two, zpow_neg, zpow_natCast, div_inv_eq_mul]
  norm_num; ring

/-- Concrete evaluation witness at negative order: $B_2^{(-2)} = 14$. -/
theorem intPolyBernoulli_neg_two_two : intPolyBernoulli (-2) 2 = 14 := by
  rw [intPolyBernoulli_neg_two_left]; norm_num

/-- Concrete evaluation $B_2^{(1)} = 1 / 6$. -/
theorem intPolyBernoulli_one_two : intPolyBernoulli 1 2 = 1 / 6 := by
  rw [intPolyBernoulli_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right 1,
    Nat.stirlingSecond_self 2, factorial_one, factorial_two, zpow_one]
  norm_num

/-- Concrete evaluation $B_1^{(2)} = 1 / 4$. -/
theorem intPolyBernoulli_two_one : intPolyBernoulli 2 1 = 1 / 4 := by
  rw [intPolyBernoulli_def, sum_range_succ, sum_range_one]
  simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self 1, factorial_one]; norm_num

/-- Sharpness witness for Kaneko's duality: $B_2^{(1)} = 1 / 6 \neq 1 / 4 = B_1^{(2)}$. -/
theorem intPolyBernoulli_one_two_ne_two_one :
    intPolyBernoulli 1 2 ≠ intPolyBernoulli 2 1 := by
  rw [intPolyBernoulli_one_two, intPolyBernoulli_two_one]; norm_num

/-! ### Kaneko's companion Stirling formula and companion duality -/

/-- Companion alternating Stirling--binomial identity: for all $n, j \in \mathbb{N}$,
$\sum_{r=0}^n (-1)^{n-r} (r + 1)! \binom{r}{j} S(n + 1, r + 1) = (j + 1)!\, S(n + 1, j + 1)$
in $\mathbb{Z}$. -/
theorem sum_neg_one_pow_mul_factorial_succ_mul_choose_mul_stirlingSecond_succ (n j : ℕ) :
    ∑ r ∈ range (n + 1),
        (-1 : ℤ) ^ (n - r) * ((r + 1).factorial : ℤ) * (r.choose j : ℤ) *
          (Nat.stirlingSecond (n + 1) (r + 1) : ℤ) =
      ((j + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) := by
  suffices h : ∀ d k, n + 1 - k = d →
      ∑ r ∈ range (n + 1),
          (-1 : ℤ) ^ (n - r) * ((r + 1).factorial : ℤ) * (r.choose k : ℤ) *
            (Nat.stirlingSecond (n + 1) (r + 1) : ℤ) =
        ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℤ) from
    h (n + 1 - j) j rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n + 1 < k + 1), Nat.cast_zero, mul_zero]
    exact sum_eq_zero fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hr; omega)]; simp
  | succ d ih =>
    intro k hk
    have ih_succ := ih (k + 1) (by omega)
    have hsum_add :
        (∑ r ∈ range (n + 1), (-1 : ℤ) ^ (n - r) * ((r + 1).factorial : ℤ) * (r.choose k : ℤ) *
            (Nat.stirlingSecond (n + 1) (r + 1) : ℤ)) +
          (∑ r ∈ range (n + 1), (-1 : ℤ) ^ (n - r) * ((r + 1).factorial : ℤ) *
            (r.choose (k + 1) : ℤ) * (Nat.stirlingSecond (n + 1) (r + 1) : ℤ)) =
          ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 2) (k + 2) : ℤ) := by
      rw [← sum_add_distrib,
        ← sum_neg_one_pow_mul_factorial_mul_choose_mul_stirlingSecond (n + 1) (k + 1),
        sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero,
        add_zero]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ r k]; push_cast; ring
    have hrhs : ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 2) (k + 2) : ℤ) =
        ((k + 2).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 2) : ℤ) +
          ((k + 1).factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℤ) := by
      rw [Nat.stirlingSecond_succ_succ (n + 1) (k + 1), factorial_succ (k + 1)]; push_cast; ring
    linarith

/-- Kaneko's symmetric Stirling formula for companion poly-Bernoulli numbers at negative order:
$C_n^{(-k-1)} = \sum_{j=0}^{\min(n, k)} j!\,(j + 1)!\, S(n + 1, j + 1)\, S(k + 1, j + 1)$. -/
theorem intPolyBernoulliC_neg_succ_natCast (k n : ℕ) :
    intPolyBernoulliC (-(k : ℤ) - 1) n =
      ∑ j ∈ range (min n k + 1),
        (j.factorial : ℚ) * ((j + 1).factorial : ℚ) *
          (Nat.stirlingSecond (n + 1) (j + 1) : ℚ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℚ) := by
  rw [intPolyBernoulliC_def]
  trans ∑ r ∈ range (n + 1),
      ((-1 : ℚ) ^ (n - r) * ((r + 1).factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (r + 1) : ℚ)) * (r + 1 : ℚ) ^ k
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      div_inv_eq_mul, _root_.pow_succ', factorial_succ r]
    push_cast; ring
  rw [sum_mul_succ_pow_eq_sum_min _ (fun j ↦ ((j + 1).factorial : ℚ)) n k fun j ↦ by
    have h := congrArg (Int.cast (R := ℚ))
      (sum_neg_one_pow_mul_factorial_succ_mul_choose_mul_stirlingSecond_succ n j)
    push_cast at h; convert h using 1; exact sum_congr rfl fun r _ ↦ by ring]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Every companion poly-Bernoulli number at negative order satisfies $C_n^{(-k-1)} \ge 1$. -/
theorem one_le_intPolyBernoulliC_neg_succ_natCast (k n : ℕ) :
    1 ≤ intPolyBernoulliC (-(k : ℤ) - 1) n := by
  rw [intPolyBernoulliC_neg_succ_natCast, sum_range_succ' _ (min n k)]
  have h0 : ((0 : ℕ).factorial : ℚ) * ((1 : ℕ).factorial : ℚ) *
      (Nat.stirlingSecond (n + 1) 1 : ℚ) * (Nat.stirlingSecond (k + 1) 1 : ℚ) = 1 := by
    simp [Nat.stirlingSecond_one_right]
  have hnonneg : 0 ≤ ∑ j ∈ range (min n k),
      ((j + 1).factorial : ℚ) * ((j + 2).factorial : ℚ) *
        (Nat.stirlingSecond (n + 1) (j + 2) : ℚ) *
        (Nat.stirlingSecond (k + 1) (j + 2) : ℚ) := sum_nonneg fun j _ ↦ by positivity
  linarith

/-- Every companion poly-Bernoulli number at negative order satisfies $C_n^{(-k-1)} > 0$. -/
theorem intPolyBernoulliC_neg_succ_natCast_pos (k n : ℕ) :
    0 < intPolyBernoulliC (-(k : ℤ) - 1) n :=
  lt_of_lt_of_le zero_lt_one (one_le_intPolyBernoulliC_neg_succ_natCast k n)

/-- Kaneko's companion duality at negative order: $C_n^{(-k-1)} = C_k^{(-n-1)}$. -/
theorem intPolyBernoulliC_neg_succ_natCast_symm (k n : ℕ) :
    intPolyBernoulliC (-(k : ℤ) - 1) n = intPolyBernoulliC (-(n : ℤ) - 1) k := by
  rw [intPolyBernoulliC_neg_succ_natCast, intPolyBernoulliC_neg_succ_natCast, min_comm]
  exact sum_congr rfl fun j _ ↦ by ring

/-- At order $k = -1$, every companion poly-Bernoulli number is $C_n^{(-1)} = 1$. -/
@[simp, grind =]
theorem intPolyBernoulliC_neg_one_left (n : ℕ) : intPolyBernoulliC (-1) n = 1 := by
  simpa using (intPolyBernoulliC_neg_succ_natCast_symm 0 n).trans
    (intPolyBernoulliC_zero_right (-(n : ℤ) - 1))

/-! ### Integer-valued poly-Bernoulli numbers at nonpositive order -/

/-- The integer-valued poly-Bernoulli number at nonpositive order $-k$:
$B_n^{[-k]} = \sum_{m=0}^n (-1)^{n-m} m!\, S(n, m)\,(m + 1)^k \in \mathbb{Z}$. -/
def negPolyBernoulli (k n : ℕ) : ℤ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℤ) ^ (n - m) * (m.factorial : ℤ) * (Nat.stirlingSecond n m : ℤ) * (m + 1 : ℤ) ^ k

/-- Definitional unfolding of `Bernoulli.negPolyBernoulli`. -/
theorem negPolyBernoulli_def (k n : ℕ) :
    negPolyBernoulli k n = ∑ m ∈ range (n + 1),
      (-1 : ℤ) ^ (n - m) * (m.factorial : ℤ) * (Nat.stirlingSecond n m : ℤ) * (m + 1 : ℤ) ^ k :=
  rfl

/-- The integer-valued companion poly-Bernoulli number at nonpositive order $-k$:
$C_n^{[-k]} = \sum_{m=0}^n (-1)^{n-m} m!\, S(n + 1, m + 1)\,(m + 1)^k \in \mathbb{Z}$. -/
def negPolyBernoulliC (k n : ℕ) : ℤ :=
  ∑ m ∈ range (n + 1),
    (-1 : ℤ) ^ (n - m) * (m.factorial : ℤ) *
      (Nat.stirlingSecond (n + 1) (m + 1) : ℤ) * (m + 1 : ℤ) ^ k

/-- Definitional unfolding of `Bernoulli.negPolyBernoulliC`. -/
theorem negPolyBernoulliC_def (k n : ℕ) :
    negPolyBernoulliC k n = ∑ m ∈ range (n + 1),
      (-1 : ℤ) ^ (n - m) * (m.factorial : ℤ) *
        (Nat.stirlingSecond (n + 1) (m + 1) : ℤ) * (m + 1 : ℤ) ^ k :=
  rfl

/-- Casting `Bernoulli.negPolyBernoulli k n` to $\mathbb{Q}$ gives `intPolyBernoulli (-k) n`. -/
@[simp, grind =]
theorem cast_negPolyBernoulli (k n : ℕ) :
    (negPolyBernoulli k n : ℚ) = intPolyBernoulli (-(k : ℤ)) n := by
  rw [negPolyBernoulli_def, intPolyBernoulli_def]; push_cast
  exact sum_congr rfl fun m _ ↦ by rw [zpow_neg, zpow_natCast, div_inv_eq_mul]

/-- Casting `Bernoulli.negPolyBernoulliC k n` to $\mathbb{Q}$ gives `intPolyBernoulliC (-k) n`. -/
@[simp, grind =]
theorem cast_negPolyBernoulliC (k n : ℕ) :
    (negPolyBernoulliC k n : ℚ) = intPolyBernoulliC (-(k : ℤ)) n := by
  rw [negPolyBernoulliC_def, intPolyBernoulliC_def]; push_cast
  exact sum_congr rfl fun m _ ↦ by rw [zpow_neg, zpow_natCast, div_inv_eq_mul]

/-- For every $k \in \mathbb{N}$, $B_0^{[-k]} = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem negPolyBernoulli_zero_right (k : ℕ) : negPolyBernoulli k 0 = 1 := by
  simp [negPolyBernoulli_def]

/-- For every $n \in \mathbb{N}$, $B_n^{[0]} = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem negPolyBernoulli_zero_left (n : ℕ) : negPolyBernoulli 0 n = 1 := by
  rw [← Int.cast_inj (α := ℚ)]; simp

/-- Kaneko's symmetric Stirling formula in $\mathbb{Z}$ for `Bernoulli.negPolyBernoulli`. -/
theorem negPolyBernoulli_eq_sum_stirlingSecond (k n : ℕ) :
    negPolyBernoulli k n =
      ∑ j ∈ range (min n k + 1),
        (j.factorial : ℤ) ^ 2 * (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℤ) := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulli, intPolyBernoulli_neg_natCast]
  push_cast; rfl

/-- Every integer-valued nonpositive-order poly-Bernoulli number satisfies $B_n^{[-k]} \ge 1$. -/
theorem one_le_negPolyBernoulli (k n : ℕ) : 1 ≤ negPolyBernoulli k n := by
  rw [← Int.cast_le (R := ℚ), Int.cast_one, cast_negPolyBernoulli]
  exact one_le_intPolyBernoulli_neg_natCast k n

/-- Kaneko's duality in $\mathbb{Z}$: $B_n^{[-k]} = B_k^{[-n]}$. -/
theorem negPolyBernoulli_symm (k n : ℕ) : negPolyBernoulli k n = negPolyBernoulli n k := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulli, cast_negPolyBernoulli]
  exact intPolyBernoulli_neg_natCast_symm k n

/-- Closed form in $\mathbb{Z}$ at order $-1$: $B_n^{[-1]} = 2^n$. -/
theorem negPolyBernoulli_one_left (n : ℕ) : negPolyBernoulli 1 n = 2 ^ n := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulli]; push_cast
  simpa using intPolyBernoulli_neg_one_left n

/-- For every $k \in \mathbb{N}$, $C_0^{[-k]} = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem negPolyBernoulliC_zero_right (k : ℕ) : negPolyBernoulliC k 0 = 1 := by
  simp [negPolyBernoulliC_def, Nat.stirlingSecond_self]

/-- At order $0$, $C_n^{[0]} = \delta_{n, 0}$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem negPolyBernoulliC_zero_left (n : ℕ) :
    negPolyBernoulliC 0 n = if n = 0 then 1 else 0 := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulliC]; split_ifs <;> simp [*]

/-- At order $-1$, $C_n^{[-1]} = 1$ in $\mathbb{Z}$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem negPolyBernoulliC_one_left (n : ℕ) : negPolyBernoulliC 1 n = 1 := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulliC]; simp

/-- Kaneko's symmetric Stirling formula in $\mathbb{Z}$ for `Bernoulli.negPolyBernoulliC`. -/
theorem negPolyBernoulliC_succ_eq_sum_stirlingSecond (k n : ℕ) :
    negPolyBernoulliC (k + 1) n =
      ∑ j ∈ range (min n k + 1),
        (j.factorial : ℤ) * ((j + 1).factorial : ℤ) *
          (Nat.stirlingSecond (n + 1) (j + 1) : ℤ) *
          (Nat.stirlingSecond (k + 1) (j + 1) : ℤ) := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulliC,
    show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring, intPolyBernoulliC_neg_succ_natCast]
  push_cast; rfl

/-- Every integer-valued negative-order companion poly-Bernoulli number satisfies
$C_n^{[-(k+1)]} \ge 1$. -/
theorem one_le_negPolyBernoulliC_succ (k n : ℕ) : 1 ≤ negPolyBernoulliC (k + 1) n := by
  rw [← Int.cast_le (R := ℚ), Int.cast_one, cast_negPolyBernoulliC,
    show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]
  exact one_le_intPolyBernoulliC_neg_succ_natCast k n

/-- Kaneko's companion duality in $\mathbb{Z}$: $C_n^{[-(k+1)]} = C_k^{[-(n+1)]}$. -/
theorem negPolyBernoulliC_succ_symm (k n : ℕ) :
    negPolyBernoulliC (k + 1) n = negPolyBernoulliC (n + 1) k := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulliC, cast_negPolyBernoulliC,
    show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
    show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
  exact intPolyBernoulliC_neg_succ_natCast_symm k n

/-- Step recurrence in $\mathbb{Z}$: $B_{n+1}^{[-k]} = C_{n+1}^{[-k]} + C_n^{[-(k+1)]}$. -/
theorem negPolyBernoulli_succ_eq_add_negPolyBernoulliC (k n : ℕ) :
    negPolyBernoulli k (n + 1) = negPolyBernoulliC k (n + 1) + negPolyBernoulliC (k + 1) n := by
  rw [← Int.cast_inj (α := ℚ), Int.cast_add, cast_negPolyBernoulli, cast_negPolyBernoulliC,
    cast_negPolyBernoulliC, show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]
  exact intPolyBernoulli_succ_eq_add_intPolyBernoulliC (-(k : ℤ)) n

/-- Guarded step recurrence in $\mathbb{Z}$: $B_n^{[-k]} = C_n^{[-k]} + C_{n-1}^{[-(k+1)]}$ for
$1 \le n$. -/
theorem negPolyBernoulli_eq_add_negPolyBernoulliC_of_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    negPolyBernoulli k n = negPolyBernoulliC k n + negPolyBernoulliC (k + 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ m => exact negPolyBernoulli_succ_eq_add_negPolyBernoulliC k m

/-- Binomial conversion in $\mathbb{Z}$: $B_n^{[-k]} = \sum_{m=0}^n \binom{n}{m} C_m^{[-k]}$. -/
theorem negPolyBernoulli_eq_sum_negPolyBernoulliC (k n : ℕ) :
    negPolyBernoulli k n = ∑ m ∈ range (n + 1), (n.choose m : ℤ) * negPolyBernoulliC k m := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulli, intPolyBernoulli_eq_sum_intPolyBernoulliC,
    Int.cast_sum]
  exact sum_congr rfl fun m _ ↦ by rw [Int.cast_mul, Int.cast_natCast, cast_negPolyBernoulliC]

/-- Binomial conversion in $\mathbb{Z}$:
$C_n^{[-k]} = \sum_{m=0}^n \binom{n}{m} (-1)^{n-m} B_m^{[-k]}$. -/
theorem negPolyBernoulliC_eq_sum_negPolyBernoulli (k n : ℕ) :
    negPolyBernoulliC k n =
      ∑ m ∈ range (n + 1), (n.choose m : ℤ) * (-1 : ℤ) ^ (n - m) * negPolyBernoulli k m := by
  rw [← Int.cast_inj (α := ℚ), cast_negPolyBernoulliC, intPolyBernoulliC_eq_sum_intPolyBernoulli,
    Int.cast_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast; rw [cast_negPolyBernoulli]

/-- Arakawa–Kaneko alternating diagonal sum in $\mathbb{Z}$: for $1 \le n$,
$\sum_{l=0}^n (-1)^l B_{n-l}^{[-l]} = 0$. -/
theorem sum_alternating_negPolyBernoulli {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ range (n + 1), (-1 : ℤ) ^ l * negPolyBernoulli l (n - l) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [sum_range_succ _ (m + 1), Nat.sub_self, negPolyBernoulli_zero_right, mul_one]
    have hstep : ∀ l ∈ range (m + 1),
        (-1 : ℤ) ^ l * negPolyBernoulli l (m + 1 - l) =
          (-1 : ℤ) ^ l * negPolyBernoulliC l (m + 1 - l) +
            (-1 : ℤ) ^ l * negPolyBernoulliC (l + 1) (m - l) := fun l hl ↦ by
      rw [mem_range] at hl
      rw [show m + 1 - l = (m - l) + 1 by omega,
        negPolyBernoulli_succ_eq_add_negPolyBernoulliC l (m - l), mul_add]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_range_succ' _ m, Nat.sub_zero,
      negPolyBernoulliC_zero_left, ite_eq_right (Nat.succ_ne_zero m), mul_zero, add_zero,
      sum_range_succ _ m, Nat.sub_self, negPolyBernoulliC_zero_right, mul_one]
    have htel :
        (∑ l ∈ range m, (-1 : ℤ) ^ (l + 1) * negPolyBernoulliC (l + 1) (m + 1 - (l + 1))) =
          -∑ l ∈ range m, (-1 : ℤ) ^ l * negPolyBernoulliC (l + 1) (m - l) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [Nat.add_sub_add_right, pow_succ]; ring
    rw [htel, pow_succ]; ring

/-- Arakawa–Kaneko alternating diagonal sum in $\mathbb{Q}$: for $1 \le n$,
$\sum_{l=0}^n (-1)^l B_{n-l}^{(-l)} = 0$. -/
theorem sum_alternating_intPolyBernoulli_neg_natCast {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ range (n + 1), (-1 : ℚ) ^ l * intPolyBernoulli (-(l : ℤ)) (n - l) = 0 := by
  have h := congrArg (Int.cast (R := ℚ)) (sum_alternating_negPolyBernoulli hn)
  push_cast at h
  simpa only [cast_negPolyBernoulli] using h

end Bernoulli

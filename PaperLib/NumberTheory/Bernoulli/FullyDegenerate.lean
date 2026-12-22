module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Topology.Algebra.Ring.Basic

import Mathlib.Topology.Algebra.Polynomial

/-!
# Fully Degenerate Bernoulli Numbers and Generating Series

This module develops the fully degenerate Bernoulli numbers $\beta_{n, \lambda}$ over arbitrary
commutative $\mathbb{Q}$-algebras under standard Lean axioms, defined algebraically via the formal
exponential generating series
$$
  \frac{L_\lambda(X)}{e_\lambda^1(X) - 1}
    = \sum_{n=0}^{\infty} \beta_{n, \lambda} \frac{X^n}{n!} \in R\llbracket X \rrbracket,
$$
where $e_\lambda^1(X) = \sum_{k=0}^\infty (1)_{k,\lambda} X^k / k!$ is the formal degenerate
exponential and $L_\lambda(X) = \sum_{n=1}^\infty (-\lambda)^{n-1} X^n / n$ is the formal
degenerate logarithm. Unlike Carlitz's degenerate Bernoulli numbers (whose generating numerator is
$X$), the numerator $L_\lambda(X)$ yields an exact reflection symmetry and polynomiality in
$\lambda$ specializing to the classical Bernoulli numbers $B_n$ at $\lambda = 0$.

## Main declarations

- `PaperLib.PowerSeries.degExpSubOneDivX`, `PaperLib.PowerSeries.degLogDivX`: shifted formal
  power series $(e_\lambda^1(X) - 1) / X$ and $L_\lambda(X) / X$ with unit constant term $1$.
- `PaperLib.PowerSeries.fullyDegBernoulli`: formal exponential generating series
  $\sum_{n=0}^\infty \beta_{n,\lambda} X^n / n!$, together with its functional equation
  $(e_\lambda^1(X) - 1) \mathcal{B}_\lambda(X) = L_\lambda(X)$, functoriality under ring
  homomorphisms, $\lambda = 0$ specialization to `bernoulliPowerSeries`, and formal reflection
  identity $\mathcal{B}_\lambda(X) - \mathcal{B}_{-\lambda}(-X) = -L_\lambda(X)$.
- `PaperLib.Bernoulli.fullyDegBernoulli`: $n$-th fully degenerate Bernoulli number
  $\beta_{n, \lambda} \in R$ with functoriality, closed forms for $n = 0, 1, 2$, classical
  $\lambda = 0$ specialization to `bernoulli n`, algebraic reflection symmetry
  $-(n - 1)!(-\lambda)^{n - 1} = \beta_{n, \lambda} - (-1)^n \beta_{n, -\lambda}$ for $n \ge 1$,
  universal polynomial representation via `Polynomial.aeval`, continuity, and classical limit
  $\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$ in any topological commutative
  $\mathbb{Q}$-algebra.

## References

* Taekyun Kim, Dae San Kim, Hye Kyung Kim, *Some identities on degenerate hyperbolic functions
  arising from $p$-adic integrals on $\mathbb{Z}_p$*, arXiv:2303.02295 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped PowerSeries Polynomial Topology

/-! ### 1. Shifted Formal Series and Exponential Generating Series -/

namespace PaperLib.PowerSeries

section FormalSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The shifted degenerate exponential series
$(e_\lambda^1(X) - 1) / X \in R\llbracket X \rrbracket$, with constant term $1$. -/
noncomputable def degExpSubOneDivX (lam : R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦
    _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degExp lam (1 : R))

/-- The shifted degenerate logarithm series $L_\lambda(X) / X \in R\llbracket X \rrbracket$,
with constant term $1$. -/
noncomputable def degLogDivX (lam : R) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦
    _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degLog lam)

/-- The formal exponential generating series
$\sum_{n=0}^{\infty} \beta_{n, \lambda} \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the fully
degenerate Bernoulli numbers, defined algebraically as
$(L_\lambda(X) / X) \cdot ((e_\lambda^1(X) - 1) / X)^{-1}$. -/
noncomputable def fullyDegBernoulli (lam : R) : R⟦X⟧ :=
  degLogDivX R lam * _root_.PowerSeries.invOfUnit (degExpSubOneDivX R lam) 1

variable {R}

/-- Unfolding identity for `PaperLib.PowerSeries.degExpSubOneDivX`. -/
theorem degExpSubOneDivX_def (lam : R) :
    degExpSubOneDivX R lam =
      _root_.PowerSeries.mk fun n ↦
        _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degExp lam (1 : R)) := by rfl

/-- Coefficient extraction for `PaperLib.PowerSeries.degExpSubOneDivX`. -/
@[simp] theorem coeff_degExpSubOneDivX (lam : R) (n : ℕ) :
    _root_.PowerSeries.coeff n (degExpSubOneDivX R lam) =
      _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degExp lam (1 : R)) := by
  rw [degExpSubOneDivX_def, _root_.PowerSeries.coeff_mk]

/-- The constant term of $(e_\lambda^1(X) - 1) / X$ is $1$. -/
@[simp] theorem constantCoeff_degExpSubOneDivX (lam : R) :
    _root_.PowerSeries.constantCoeff (degExpSubOneDivX R lam) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpSubOneDivX]
  simp [_root_.PowerSeries.coeff_degExp]

/-- Multiplying $(e_\lambda^1(X) - 1) / X$ by $X$ recovers $e_\lambda^1(X) - 1$. -/
theorem X_mul_degExpSubOneDivX (lam : R) :
    (_root_.PowerSeries.X : R⟦X⟧) * degExpSubOneDivX R lam =
      _root_.PowerSeries.degExp lam (1 : R) - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [_root_.PowerSeries.coeff_degExp]

/-- Ring homomorphisms preserve `PaperLib.PowerSeries.degExpSubOneDivX`. -/
@[simp] theorem map_degExpSubOneDivX {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    _root_.PowerSeries.map f (degExpSubOneDivX R lam) = degExpSubOneDivX S (f lam) := by
  ext n
  rw [_root_.PowerSeries.coeff_map, coeff_degExpSubOneDivX, coeff_degExpSubOneDivX,
    ← _root_.PowerSeries.coeff_map, _root_.PowerSeries.map_degExp, map_one]

/-- Unfolding identity for `PaperLib.PowerSeries.degLogDivX`. -/
theorem degLogDivX_def (lam : R) :
    degLogDivX R lam =
      _root_.PowerSeries.mk fun n ↦
        _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degLog lam) := by rfl

/-- Coefficient extraction for `PaperLib.PowerSeries.degLogDivX`. -/
@[simp] theorem coeff_degLogDivX (lam : R) (n : ℕ) :
    _root_.PowerSeries.coeff n (degLogDivX R lam) =
      _root_.PowerSeries.coeff (n + 1) (_root_.PowerSeries.degLog lam) := by
  rw [degLogDivX_def, _root_.PowerSeries.coeff_mk]

/-- The constant term of $L_\lambda(X) / X$ is $1$. -/
@[simp] theorem constantCoeff_degLogDivX (lam : R) :
    _root_.PowerSeries.constantCoeff (degLogDivX R lam) = 1 := by
  rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLogDivX,
    _root_.PowerSeries.coeff_degLog_succ]
  simp

/-- Multiplying $L_\lambda(X) / X$ by $X$ recovers $L_\lambda(X)$. -/
theorem X_mul_degLogDivX (lam : R) :
    (_root_.PowerSeries.X : R⟦X⟧) * degLogDivX R lam = _root_.PowerSeries.degLog lam := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- Ring homomorphisms preserve `PaperLib.PowerSeries.degLogDivX`. -/
@[simp] theorem map_degLogDivX {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    _root_.PowerSeries.map f (degLogDivX R lam) = degLogDivX S (f lam) := by
  ext n
  rw [_root_.PowerSeries.coeff_map, coeff_degLogDivX, coeff_degLogDivX,
    ← _root_.PowerSeries.coeff_map, _root_.PowerSeries.map_degLog]

/-- Unfolding identity for `PaperLib.PowerSeries.fullyDegBernoulli`. -/
theorem fullyDegBernoulli_def (lam : R) :
    fullyDegBernoulli R lam =
      degLogDivX R lam * _root_.PowerSeries.invOfUnit (degExpSubOneDivX R lam) 1 := by rfl

/-- The constant term of the fully degenerate Bernoulli generating series is $1$. -/
@[simp] theorem constantCoeff_fullyDegBernoulli (lam : R) :
    _root_.PowerSeries.constantCoeff (fullyDegBernoulli R lam) = 1 := by
  rw [fullyDegBernoulli_def, map_mul, constantCoeff_degLogDivX, one_mul,
    _root_.PowerSeries.constantCoeff_invOfUnit]
  simp

/-- Shifted defining relation $((e_\lambda^1(X) - 1) / X) \cdot \mathcal{B}_\lambda(X) =
L_\lambda(X) / X$. -/
theorem degExpSubOneDivX_mul_fullyDegBernoulli (lam : R) :
    degExpSubOneDivX R lam * fullyDegBernoulli R lam = degLogDivX R lam := by
  rw [fullyDegBernoulli_def, mul_left_comm,
    _root_.PowerSeries.mul_invOfUnit _ 1 (constantCoeff_degExpSubOneDivX lam), mul_one]

/-- Formal generating relation $(e_\lambda^1(X) - 1) \mathcal{B}_\lambda(X) = L_\lambda(X)$. -/
theorem degExp_sub_one_mul_fullyDegBernoulli (lam : R) :
    (_root_.PowerSeries.degExp lam (1 : R) - 1) * fullyDegBernoulli R lam =
      _root_.PowerSeries.degLog lam := by
  rw [← X_mul_degExpSubOneDivX, mul_assoc, degExpSubOneDivX_mul_fullyDegBernoulli,
    X_mul_degLogDivX]

/-- Ring homomorphisms preserve `PaperLib.PowerSeries.fullyDegBernoulli`. -/
@[simp] theorem map_fullyDegBernoulli {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    _root_.PowerSeries.map f (fullyDegBernoulli R lam) = fullyDegBernoulli S (f lam) := by
  have h1 := congrArg (_root_.PowerSeries.map f) (degExpSubOneDivX_mul_fullyDegBernoulli lam)
  rw [map_mul, map_degExpSubOneDivX, map_degLogDivX] at h1
  have h2 :=
    congrArg (fun g ↦ _root_.PowerSeries.invOfUnit (degExpSubOneDivX S (f lam)) 1 * g) h1
  rw [← mul_assoc, mul_comm (_root_.PowerSeries.invOfUnit (degExpSubOneDivX S (f lam)) 1),
    _root_.PowerSeries.mul_invOfUnit _ 1 (constantCoeff_degExpSubOneDivX (f lam)), one_mul,
    mul_comm] at h2
  exact h2.trans (fullyDegBernoulli_def (f lam)).symm

/-- Classical specialization at $\lambda = 0$: $\mathcal{B}_0(X) = \mathrm{bernoulliPowerSeries}$.
-/
@[simp] theorem fullyDegBernoulli_zero_left :
    fullyDegBernoulli R (0 : R) = bernoulliPowerSeries R := by
  have h1 :
      (_root_.PowerSeries.exp R - 1) * fullyDegBernoulli R 0 = (_root_.PowerSeries.X : R⟦X⟧) := by
    have h0 := degExp_sub_one_mul_fullyDegBernoulli (0 : R)
    rw [_root_.PowerSeries.degExp_zero_left, _root_.PowerSeries.rescale_one,
      _root_.PowerSeries.degLog_zero] at h0
    exact h0
  have h2 :
      (_root_.PowerSeries.exp R - 1) * bernoulliPowerSeries R = (_root_.PowerSeries.X : R⟦X⟧) := by
    rw [mul_comm, bernoulliPowerSeries_mul_exp_sub_one]
  have h3 := congrArg (fun g ↦ bernoulliPowerSeries R * g) (h1.trans h2.symm)
  rw [← mul_assoc, ← mul_assoc, bernoulliPowerSeries_mul_exp_sub_one] at h3
  exact _root_.PowerSeries.X_mul_inj.mp h3

private theorem rescale_neg_one_degLog (lam : R) :
    _root_.PowerSeries.rescale (-1 : R) (_root_.PowerSeries.degLog (-lam)) =
      -_root_.PowerSeries.degLog lam := by
  ext m
  cases m with
  | zero => simp
  | succ k =>
    simp only [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_degLog_succ, map_neg,
      neg_neg, one_div, pow_succ]
    ring

private theorem rescale_neg_one_degExp (lam : R) :
    _root_.PowerSeries.rescale (-1 : R) (_root_.PowerSeries.degExp (-lam) (1 : R)) =
      _root_.PowerSeries.degExp lam (-1 : R) := by
  ext m
  simp only [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_degExp, Algebra.smul_def]
  have hneg : degenerateDescFactorial lam (-1 : R) m =
      (-1 : R) ^ m * degenerateDescFactorial (-lam) (1 : R) m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, ih, pow_succ]
      ring
  rw [hneg]
  ring

/-- Formal reflection identity: $\mathcal{B}_\lambda(X) - \mathcal{B}_{-\lambda}(-X) =
-L_\lambda(X)$. -/
theorem fullyDegBernoulli_sub_rescale_neg_one (lam : R) :
    fullyDegBernoulli R lam -
        _root_.PowerSeries.rescale (-1 : R) (fullyDegBernoulli R (-lam)) =
      -_root_.PowerSeries.degLog lam := by
  have hinv := _root_.PowerSeries.degExp_mul_neg lam (1 : R)
  have h1 := degExp_sub_one_mul_fullyDegBernoulli lam
  have h2 := congrArg (_root_.PowerSeries.rescale (-1 : R))
    (degExp_sub_one_mul_fullyDegBernoulli (-lam))
  rw [map_mul, map_sub, map_one, rescale_neg_one_degExp, rescale_neg_one_degLog] at h2
  have hcomb : (_root_.PowerSeries.degExp lam (1 : R) - 1) *
      (fullyDegBernoulli R lam -
        _root_.PowerSeries.rescale (-1 : R) (fullyDegBernoulli R (-lam))) =
      -(_root_.PowerSeries.degExp lam (1 : R) - 1) * _root_.PowerSeries.degLog lam := by
    linear_combination h1 + _root_.PowerSeries.degExp lam (1 : R) * h2 -
      _root_.PowerSeries.rescale (-1 : R) (fullyDegBernoulli R (-lam)) * hinv
  have hinvE :
      degExpSubOneDivX R lam * _root_.PowerSeries.invOfUnit (degExpSubOneDivX R lam) 1 = 1 :=
    _root_.PowerSeries.mul_invOfUnit _ 1 (constantCoeff_degExpSubOneDivX lam)
  rw [← X_mul_degExpSubOneDivX] at hcomb
  refine _root_.PowerSeries.X_mul_inj.mp ?_
  linear_combination _root_.PowerSeries.invOfUnit (degExpSubOneDivX R lam) 1 * hcomb -
    (_root_.PowerSeries.X : R⟦X⟧) *
      (fullyDegBernoulli R lam -
        _root_.PowerSeries.rescale (-1 : R) (fullyDegBernoulli R (-lam)) +
        _root_.PowerSeries.degLog lam) * hinvE

end FormalSeries

end PaperLib.PowerSeries

/-! ### 2. Fully Degenerate Bernoulli Numbers -/

namespace PaperLib.Bernoulli

section Numbers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th fully degenerate Bernoulli number $\beta_{n, \lambda} \in R$, defined by
$\frac{L_\lambda(X)}{e_\lambda^1(X) - 1} = \sum_{n=0}^{\infty} \beta_{n, \lambda} \frac{X^n}{n!}$.
-/
noncomputable def fullyDegBernoulli (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * _root_.PowerSeries.coeff n (PaperLib.PowerSeries.fullyDegBernoulli R lam)

/-- Unfolding identity for `PaperLib.Bernoulli.fullyDegBernoulli`. -/
theorem fullyDegBernoulli_def (lam : R) (n : ℕ) :
    fullyDegBernoulli lam n =
      (n.factorial : R) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.fullyDegBernoulli R lam) := by rfl

/-- Ring homomorphisms preserve `PaperLib.Bernoulli.fullyDegBernoulli`. -/
@[simp, grind =] theorem map_fullyDegBernoulli {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (fullyDegBernoulli lam n) = fullyDegBernoulli (f lam) n := by
  rw [fullyDegBernoulli_def, fullyDegBernoulli_def, map_mul, map_natCast,
    ← _root_.PowerSeries.coeff_map, PaperLib.PowerSeries.map_fullyDegBernoulli]

/-- Universal polynomial representation: every $\beta_{n, \lambda}$ is the evaluation at $\lambda$
of the rational polynomial $\beta_{n, X} \in \mathbb{Q}[X]$. -/
theorem fullyDegBernoulli_eq_aeval (lam : R) (n : ℕ) :
    fullyDegBernoulli lam n =
      Polynomial.aeval lam (fullyDegBernoulli (Polynomial.X : ℚ[X]) n) := by
  have h := map_fullyDegBernoulli (Polynomial.aeval lam).toRingHom (Polynomial.X : ℚ[X]) n
  change Polynomial.aeval lam (fullyDegBernoulli Polynomial.X n) =
    fullyDegBernoulli (Polynomial.aeval lam Polynomial.X) n at h
  rw [Polynomial.aeval_X] at h
  exact h.symm

/-- Base value $\beta_{0, \lambda} = 1$. -/
@[simp, grind =] theorem fullyDegBernoulli_zero (lam : R) :
    fullyDegBernoulli lam 0 = 1 := by
  rw [fullyDegBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PaperLib.PowerSeries.constantCoeff_fullyDegBernoulli]

/-- First fully degenerate Bernoulli number: $\beta_{1, \lambda} = -1 / 2$. -/
@[simp, grind =] theorem fullyDegBernoulli_one (lam : R) :
    fullyDegBernoulli lam 1 = algebraMap ℚ R (-1 / 2) := by
  have hmul := congrArg (_root_.PowerSeries.coeff 1)
    (PaperLib.PowerSeries.degExpSubOneDivX_mul_fullyDegBernoulli lam)
  rw [_root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  norm_num [Finset.sum_range_succ, PaperLib.PowerSeries.coeff_degExpSubOneDivX,
    PaperLib.PowerSeries.coeff_degLogDivX, _root_.PowerSeries.coeff_degExp,
    _root_.PowerSeries.coeff_degLog_succ, Algebra.smul_def,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PaperLib.PowerSeries.constantCoeff_fullyDegBernoulli,
    degenerateDescFactorial_one, degenerateDescFactorial_two] at hmul
  rw [fullyDegBernoulli_def, Nat.factorial_one, Nat.cast_one, one_mul]
  have hneg : algebraMap ℚ R (-1 / 2 : ℚ) = -algebraMap ℚ R (1 / 2 : ℚ) := by
    rw [← map_neg]; congr 1; norm_num
  rw [hneg]
  linear_combination hmul

/-- Second fully degenerate Bernoulli number: $\beta_{2, \lambda} = \frac{1 + 3\lambda}{6}$. -/
theorem fullyDegBernoulli_two (lam : R) :
    fullyDegBernoulli lam 2 = algebraMap ℚ R (1 / 6) * (1 + 3 * lam) := by
  have hmul := congrArg (_root_.PowerSeries.coeff 2)
    (PaperLib.PowerSeries.degExpSubOneDivX_mul_fullyDegBernoulli lam)
  rw [_root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
  have hc1 : _root_.PowerSeries.coeff 1 (PaperLib.PowerSeries.fullyDegBernoulli R lam) =
      algebraMap ℚ R (-1 / 2) := by
    simpa [fullyDegBernoulli_def] using fullyDegBernoulli_one lam
  have hdesc3 : degenerateDescFactorial lam (1 : R) 3 = (1 - lam) * (1 - 2 * lam) := by
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_two]
    norm_num
  norm_num [Finset.sum_range_succ, PaperLib.PowerSeries.coeff_degExpSubOneDivX,
    PaperLib.PowerSeries.coeff_degLogDivX, _root_.PowerSeries.coeff_degExp,
    _root_.PowerSeries.coeff_degLog_succ, Algebra.smul_def,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PaperLib.PowerSeries.constantCoeff_fullyDegBernoulli,
    degenerateDescFactorial_one, degenerateDescFactorial_two, hdesc3, hc1,
    show (3 : ℕ).factorial = 6 from rfl] at hmul
  set a : R := algebraMap ℚ R (1 / 12)
  have ha2 : algebraMap ℚ R (1 / 6 : ℚ) = 2 * a := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; congr 1; norm_num
  have ha4 : algebraMap ℚ R (1 / 3 : ℚ) = 4 * a := by
    rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; congr 1; norm_num
  have ha_sq : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) = 3 * a := by
    rw [← map_mul, ← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; congr 1; norm_num
  rw [ha2, ha4, mul_right_comm (algebraMap ℚ R (1 / 2 : ℚ)) (1 - lam), ha_sq] at hmul
  rw [fullyDegBernoulli_def, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat, ha2]
  linear_combination 2 * hmul

/-- Classical specialization at $\lambda = 0$: $\beta_{n, 0} = B_n$. -/
@[simp, grind =] theorem fullyDegBernoulli_zero_left (n : ℕ) :
    fullyDegBernoulli (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [fullyDegBernoulli_def, PaperLib.PowerSeries.fullyDegBernoulli_zero_left,
    bernoulliPowerSeries, _root_.PowerSeries.coeff_mk, div_eq_mul_inv, map_mul,
    ← map_natCast (algebraMap ℚ R) n.factorial,
    mul_comm (algebraMap ℚ R (_root_.bernoulli n)), ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Evaluating the universal polynomial $\beta_{n, X} \in \mathbb{Q}[X]$ at $0$ recovers $B_n$. -/
theorem eval_zero_fullyDegBernoulli_X (n : ℕ) :
    (fullyDegBernoulli (Polynomial.X : ℚ[X]) n).eval 0 = _root_.bernoulli n := by
  have h := map_fullyDegBernoulli (Polynomial.evalRingHom (0 : ℚ)) (Polynomial.X : ℚ[X]) n
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_X, fullyDegBernoulli_zero_left,
    Algebra.algebraMap_self_apply] at h
  exact h

end Numbers

end PaperLib.Bernoulli

/-! ### 3. Coefficient Extraction and Algebraic Reflection Symmetry -/

namespace PaperLib.PowerSeries

/-- Coefficient formula for `PaperLib.PowerSeries.fullyDegBernoulli` in terms of
`PaperLib.Bernoulli.fullyDegBernoulli`. -/
theorem coeff_fullyDegBernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    _root_.PowerSeries.coeff n (PaperLib.PowerSeries.fullyDegBernoulli R lam) =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * PaperLib.Bernoulli.fullyDegBernoulli lam n := by
  rw [PaperLib.Bernoulli.fullyDegBernoulli_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) n.factorial,
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

end PaperLib.PowerSeries

namespace PaperLib.Bernoulli

section Reflection

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- At index $n = 0$, the reflection difference vanishes:
$\beta_{0, \lambda} - (-1)^0 \beta_{0, -\lambda} = 0$. -/
theorem fullyDegBernoulli_sub_neg_param_zero (lam : R) :
    fullyDegBernoulli lam 0 - (-1 : R) ^ 0 * fullyDegBernoulli (-lam) 0 = 0 := by
  simp

/-- Algebraic reflection symmetry for fully degenerate Bernoulli numbers: for every $n \ge 1$,
$-(n - 1)!(-\lambda)^{n - 1} = \beta_{n, \lambda} - (-1)^n \beta_{n, -\lambda}$. -/
theorem fullyDegBernoulli_sub_neg_param (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    -((n - 1).factorial : R) * (-lam) ^ (n - 1) =
      fullyDegBernoulli lam n - (-1 : R) ^ n * fullyDegBernoulli (-lam) n := by
  have hc := congrArg (_root_.PowerSeries.coeff n)
    (PaperLib.PowerSeries.fullyDegBernoulli_sub_rescale_neg_one lam)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [map_sub, map_neg, _root_.PowerSeries.coeff_rescale,
    PaperLib.PowerSeries.coeff_fullyDegBernoulli, _root_.PowerSeries.coeff_degLog_succ,
    one_div, Nat.succ_eq_add_one] at hc
  have hmul := congrArg (fun z : R ↦ ((m + 1).factorial : R) * z) hc
  rw [mul_sub, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (m + 1).factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), map_one, one_mul,
    mul_left_comm (algebraMap ℚ R ((m + 1).factorial : ℚ)),
    ← mul_assoc (algebraMap ℚ R ((m + 1).factorial : ℚ)), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), map_one,
    one_mul] at hmul
  have hinv : algebraMap ℚ R ((m + 1 : ℕ) : ℚ) * algebraMap ℚ R (((m : ℚ) + 1)⁻¹) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  simp only [Nat.succ_eq_add_one]
  rw [Nat.add_sub_cancel, hmul, mul_neg, Nat.factorial_succ, Nat.cast_mul,
    map_mul (algebraMap ℚ R), mul_right_comm (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)),
    mul_comm ((-lam) ^ m), ← mul_assoc (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)),
    hinv, one_mul, map_natCast, mul_comm]
  ring

end Reflection

/-! ### 4. Continuity, Classical Limit, and Non-Vacuity Witness -/

section Topology

variable {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Algebra ℚ K]

/-- In any topological commutative $\mathbb{Q}$-algebra $K$, the parameter map
$\lambda \mapsto \beta_{n, \lambda}$ is continuous. -/
theorem continuous_fullyDegBernoulli (n : ℕ) :
    Continuous (fun lam : K ↦ fullyDegBernoulli lam n) := by
  have heq : (fun lam : K ↦ fullyDegBernoulli lam n) =
      fun lam : K ↦ Polynomial.aeval lam (fullyDegBernoulli (Polynomial.X : ℚ[X]) n) :=
    funext fun lam ↦ fullyDegBernoulli_eq_aeval lam n
  rw [heq]
  exact Polynomial.continuous_aeval _

/-- Classical limit in any topological commutative $\mathbb{Q}$-algebra $K$:
$\lim_{\lambda \to 0} \beta_{n, \lambda} = B_n$. -/
theorem tendsto_fullyDegBernoulli_zero (n : ℕ) :
    Filter.Tendsto (fun lam : K ↦ fullyDegBernoulli lam n)
      (𝓝 (0 : K)) (𝓝 (algebraMap ℚ K (_root_.bernoulli n))) := by
  simpa [fullyDegBernoulli_zero_left] using (continuous_fullyDegBernoulli (K := K) n).tendsto 0

end Topology

/-- Non-vacuity and separation witness over $\mathbb{Q}$: $\beta_{1, 2} = -1 / 2$,
$\beta_{2, 2} = 7 / 6 \neq 1 / 6 = \beta_{2, 0}$, and the reflection identity holds at
$n = 2, \lambda = 2$. -/
private theorem exists_fullyDegBernoulli_witness :
    Nontrivial ℚ ∧
    fullyDegBernoulli (2 : ℚ) 1 = -1 / 2 ∧
    fullyDegBernoulli (2 : ℚ) 2 = 7 / 6 ∧
    fullyDegBernoulli (0 : ℚ) 2 = 1 / 6 ∧
    fullyDegBernoulli (2 : ℚ) 2 ≠ fullyDegBernoulli (0 : ℚ) 2 ∧
    fullyDegBernoulli (2 : ℚ) 2 - (-1 : ℚ) ^ 2 * fullyDegBernoulli (-2 : ℚ) 2 = 2 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fullyDegBernoulli_one]
  · rw [fullyDegBernoulli_two]
    norm_num
  · rw [fullyDegBernoulli_two]
    norm_num
  · rw [fullyDegBernoulli_two, fullyDegBernoulli_two]
    norm_num
  · rw [fullyDegBernoulli_two, fullyDegBernoulli_two]
    norm_num

end PaperLib.Bernoulli

end

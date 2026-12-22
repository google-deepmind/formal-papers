module

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Harper's Bernoulli Factorization, Poisson–Binomial Laws, and Darroch's Mode Inequality

This module develops generating-polynomial cumulant functionals, Harper's real-root Bernoulli
factorization and its measure-theoretic bridge to Poisson–binomial laws on $\mathbb{N}$, discrete
modes of measures on $\mathbb{N}$, binomial generating polynomials, binomial log-concavity, and
Darroch's mode localization bound $|m - n p| < 1$.

## Main declarations

- `ProbabilityTheory.polyMean`, `ProbabilityTheory.polyVariance`: normalized polynomial mean
  $\mu(P) = P'(1) / P(1)$ and polynomial variance $\sigma^2(P) = P''(1) / P(1) + \mu(P) - \mu(P)^2$
  for $P \in \mathbb{R}[X]$, with multiplicative additivity (`ProbabilityTheory.polyMean_mul`,
  `ProbabilityTheory.polyVariance_mul`) and nonzero scalar invariance
  (`ProbabilityTheory.polyMean_C_mul`, `ProbabilityTheory.polyVariance_C_mul`).
- `ProbabilityTheory.bernoulliFactor`, `ProbabilityTheory.bernoulliProd`,
  `ProbabilityTheory.bernoulliParams`, `ProbabilityTheory.harperUnitParams`: Bernoulli linear
  factors $(1 - p) + p X$, finite Bernoulli product polynomials, root-reciprocal parameter lists
  $L(P)$, and `[0, 1]`-valued parameter tuples for real-rooted nonnegative polynomials.
- `ProbabilityTheory.pgf_poissonBinomialMeasure_eq_eval_prod`,
  `ProbabilityTheory.eq_C_eval_one_mul_bernoulliProd`,
  `ProbabilityTheory.polyMean_eq_sum_bernoulliParams`,
  `ProbabilityTheory.polyVariance_eq_sum_bernoulliParams`,
  `ProbabilityTheory.pgf_poissonBinomialMeasure_harperUnitParams`,
  `ProbabilityTheory.poissonBinomialMeasure_harperUnitParams_real_singleton`: Harper's Bernoulli
  factorization and exact identification of unit-normalized real-rooted nonnegative polynomials
  with `TauCeti.Probability.poissonBinomialMeasure`.
- `ProbabilityTheory.IsDiscreteMode`, `ProbabilityTheory.exists_isDiscreteMode`,
  `ProbabilityTheory.isDiscreteMode_binomial_two_half_one`,
  `ProbabilityTheory.not_isDiscreteMode_binomial_two_half_zero`: discrete modes of measures on
  $\mathbb{N}$, general existence for finite measures, and separation witnesses on
  $\mathrm{Bin}(2, 1/2)$.
- `ProbabilityTheory.binomialGenPoly`, `ProbabilityTheory.coeff_binomialGenPoly`,
  `ProbabilityTheory.coeff_binomialGenPoly_eq_binomial_real_singleton`,
  `ProbabilityTheory.eval_binomialGenPoly_eq_pgf_binomial`: binomial generating polynomials
  $B_{n, p}(X) = ((1 - p) + p X)^n$, factorial moments, and bridges to
  `ProbabilityTheory.binomial` and `TauCeti.Probability.pgf`.
- `ProbabilityTheory.coeff_binomialGenPoly_succ_mul`,
  `ProbabilityTheory.binomial_real_singleton_succ_mul`,
  `ProbabilityTheory.binomial_real_singleton_mul_le_sq`,
  `ProbabilityTheory.isDiscreteMode_binomial_iff`,
  `ProbabilityTheory.le_add_of_isDiscreteMode_binomial`,
  `ProbabilityTheory.sub_le_of_isDiscreteMode_binomial`,
  `ProbabilityTheory.abs_sub_mean_lt_one_of_isDiscreteMode_binomial`: adjacent-term recurrence,
  log-concavity of binomial singleton masses, support characterization of binomial modes, and
  Darroch's mode inequality $|m - n p| < 1$.
-/

@[expose] public section

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section BernoulliFactorization

/-- The polynomial mean $\mu(P) = P'(1) / P(1)$ associated with a real polynomial
$P \in \mathbb{R}[X]$. -/
noncomputable def polyMean (P : ℝ[X]) : ℝ :=
  (derivative P).eval 1 / P.eval 1

/-- Unfolding formula for `ProbabilityTheory.polyMean`. -/
lemma polyMean_def (P : ℝ[X]) : polyMean P = (derivative P).eval 1 / P.eval 1 :=
  rfl

/-- The polynomial variance $\sigma^2(P) = P''(1) / P(1) + \mu(P) - \mu(P)^2$ associated with a
real polynomial $P \in \mathbb{R}[X]$. -/
noncomputable def polyVariance (P : ℝ[X]) : ℝ :=
  (derivative (derivative P)).eval 1 / P.eval 1 + polyMean P - (polyMean P) ^ 2

/-- Unfolding formula for `ProbabilityTheory.polyVariance`. -/
lemma polyVariance_def (P : ℝ[X]) :
    polyVariance P =
      (derivative (derivative P)).eval 1 / P.eval 1 + polyMean P - (polyMean P) ^ 2 :=
  rfl

/-- If two real polynomials evaluate to nonzero values at $X = 1$, then so does their product. -/
lemma eval_one_mul_ne_zero {P Q : ℝ[X]} (hP : P.eval 1 ≠ 0) (hQ : Q.eval 1 ≠ 0) :
    (P * Q).eval 1 ≠ 0 := by
  rw [eval_mul]
  exact mul_ne_zero hP hQ

/-- Multiplicative additivity of `ProbabilityTheory.polyMean` on polynomials nonvanishing at
$X = 1$: $\mu(P Q) = \mu(P) + \mu(Q)$. -/
theorem polyMean_mul {P Q : ℝ[X]} (hP : P.eval 1 ≠ 0) (hQ : Q.eval 1 ≠ 0) :
    polyMean (P * Q) = polyMean P + polyMean Q := by
  rw [polyMean_def, polyMean_def, polyMean_def, derivative_mul, eval_add, eval_mul, eval_mul,
    eval_mul, add_div, mul_div_mul_right _ _ hQ, mul_div_mul_left _ _ hP]

/-- Multiplicative additivity of `ProbabilityTheory.polyVariance` on polynomials nonvanishing at
$X = 1$: $\sigma^2(P Q) = \sigma^2(P) + \sigma^2(Q)$. -/
theorem polyVariance_mul {P Q : ℝ[X]} (hP : P.eval 1 ≠ 0) (hQ : Q.eval 1 ≠ 0) :
    polyVariance (P * Q) = polyVariance P + polyVariance Q := by
  have hd2 : (derivative (derivative (P * Q))).eval 1 =
      (derivative (derivative P)).eval 1 * Q.eval 1 +
        2 * (derivative P).eval 1 * (derivative Q).eval 1 +
        P.eval 1 * (derivative (derivative Q)).eval 1 := by
    rw [derivative_mul, derivative_add, derivative_mul, derivative_mul]
    simp only [eval_add, eval_mul]
    ring
  have hmid :
      2 * (derivative P).eval 1 * (derivative Q).eval 1 / (P.eval 1 * Q.eval 1) =
        2 * polyMean P * polyMean Q := by
    rw [polyMean_def, polyMean_def]
    field_simp [hP, hQ]
  rw [polyVariance_def, polyMean_mul hP hQ, polyVariance_def, polyVariance_def, hd2, eval_mul,
    add_div, add_div, mul_div_mul_right _ _ hQ, mul_div_mul_left _ _ hP, hmid]
  ring

/-- Scale invariance of `ProbabilityTheory.polyMean` under multiplication by a nonzero constant
$c \ne 0$: $\mu(c P) = \mu(P)$. -/
theorem polyMean_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) : polyMean (C c * P) = polyMean P := by
  rw [polyMean_def, polyMean_def, derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C,
    mul_div_mul_left _ _ hc]

/-- Scale invariance of `ProbabilityTheory.polyVariance` under multiplication by a nonzero
constant $c \ne 0$: $\sigma^2(c P) = \sigma^2(P)$. -/
theorem polyVariance_C_mul {c : ℝ} (hc : c ≠ 0) (P : ℝ[X]) :
    polyVariance (C c * P) = polyVariance P := by
  rw [polyVariance_def, polyVariance_def, polyMean_C_mul hc, derivative_C_mul, derivative_C_mul,
    eval_mul, eval_C, eval_mul, eval_C, mul_div_mul_left _ _ hc]

/-- The linear Bernoulli generating factor $F_p(X) = (1 - p) + p X \in \mathbb{R}[X]$ for a real
parameter $p \in \mathbb{R}$. -/
noncomputable def bernoulliFactor (p : ℝ) : ℝ[X] :=
  C (1 - p) + C p * X

/-- Unfolding formula for `ProbabilityTheory.bernoulliFactor`. -/
lemma bernoulliFactor_def (p : ℝ) : bernoulliFactor p = C (1 - p) + C p * X :=
  rfl

/-- Evaluation of `ProbabilityTheory.bernoulliFactor` at any real point $x \in \mathbb{R}$. -/
@[grind =]
lemma eval_bernoulliFactor (p x : ℝ) : (bernoulliFactor p).eval x = 1 - p + p * x := by
  simp [bernoulliFactor]

/-- Every Bernoulli linear factor evaluates to $1$ at $X = 1$. -/
@[simp, grind =]
lemma eval_one_bernoulliFactor (p : ℝ) : (bernoulliFactor p).eval 1 = 1 := by
  simp [bernoulliFactor]

/-- The derivative of `ProbabilityTheory.bernoulliFactor p` is the constant polynomial $p$. -/
@[simp, grind =]
lemma derivative_bernoulliFactor (p : ℝ) : derivative (bernoulliFactor p) = C p := by
  simp [bernoulliFactor]

/-- The polynomial mean of a single Bernoulli linear factor $(1 - p) + p X$ equals $p$. -/
@[simp, grind =]
lemma polyMean_bernoulliFactor (p : ℝ) : polyMean (bernoulliFactor p) = p := by
  simp [polyMean]

/-- The polynomial variance of a single Bernoulli linear factor $(1 - p) + p X$ equals
$p(1 - p)$. -/
@[simp, grind =]
lemma polyVariance_bernoulliFactor (p : ℝ) : polyVariance (bernoulliFactor p) = p * (1 - p) := by
  rw [polyVariance_def, derivative_bernoulliFactor, derivative_C, eval_zero,
    eval_one_bernoulliFactor, zero_div, zero_add, polyMean_bernoulliFactor]
  ring

/-- The product polynomial $F_L(X) = \prod_{p \in L} ((1 - p) + p X)$ associated with a finite
list $L$ of real Bernoulli parameters. -/
noncomputable def bernoulliProd (L : List ℝ) : ℝ[X] :=
  (L.map bernoulliFactor).prod

/-- Unfolding formula for `ProbabilityTheory.bernoulliProd`. -/
lemma bernoulliProd_def (L : List ℝ) : bernoulliProd L = (L.map bernoulliFactor).prod :=
  rfl

/-- The Bernoulli product of the empty parameter list is $1$. -/
@[simp, grind =]
lemma bernoulliProd_nil : bernoulliProd [] = 1 :=
  rfl

/-- Consing a parameter $p$ onto $L$ multiplies `ProbabilityTheory.bernoulliProd L` by
`ProbabilityTheory.bernoulliFactor p`. -/
@[simp, grind =]
lemma bernoulliProd_cons (p : ℝ) (L : List ℝ) :
    bernoulliProd (p :: L) = bernoulliFactor p * bernoulliProd L := by
  simp [bernoulliProd]

/-- Every Bernoulli product polynomial evaluates to $1$ at $X = 1$. -/
@[simp, grind =]
lemma eval_one_bernoulliProd (L : List ℝ) : (bernoulliProd L).eval 1 = 1 := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

/-- The polynomial mean of a Bernoulli product $F_L$ equals the sum $\sum_{p \in L} p$ of its
parameters. -/
@[simp, grind =]
theorem polyMean_bernoulliProd (L : List ℝ) : polyMean (bernoulliProd L) = L.sum := by
  induction L with
  | nil => simp [polyMean]
  | cons p L ih =>
    have h1 : (bernoulliFactor p).eval 1 ≠ 0 := by simp
    have h2 : (bernoulliProd L).eval 1 ≠ 0 := by simp
    rw [bernoulliProd_cons, polyMean_mul h1 h2, polyMean_bernoulliFactor, ih, List.sum_cons]

/-- The polynomial variance of a Bernoulli product $F_L$ equals $\sum_{p \in L} p(1 - p)$. -/
@[simp, grind =]
theorem polyVariance_bernoulliProd (L : List ℝ) :
    polyVariance (bernoulliProd L) = (L.map fun p ↦ p * (1 - p)).sum := by
  induction L with
  | nil => simp [polyVariance, polyMean]
  | cons p L ih =>
    have h1 : (bernoulliFactor p).eval 1 ≠ 0 := by simp
    have h2 : (bernoulliProd L).eval 1 ≠ 0 := by simp
    rw [bernoulliProd_cons, polyVariance_mul h1 h2, polyVariance_bernoulliFactor, ih,
      List.map_cons, List.sum_cons]

/-- The first derivative at $X = 1$ of a Bernoulli product $F_L$ equals $\sum_{p \in L} p$. -/
@[simp, grind =]
theorem eval_one_derivative_bernoulliProd (L : List ℝ) :
    (derivative (bernoulliProd L)).eval 1 = L.sum := by
  have h := polyMean_bernoulliProd L
  rwa [polyMean_def, eval_one_bernoulliProd, div_one] at h

/-- Second-cumulant identity for a Bernoulli product $F_L$:
$F_L''(1) + F_L'(1) - (F_L'(1))^2 = \sum_{p \in L} p(1 - p)$. -/
theorem eval_one_derivative_two_add_sub_sq_bernoulliProd (L : List ℝ) :
    (derivative (derivative (bernoulliProd L))).eval 1 + (derivative (bernoulliProd L)).eval 1 -
        ((derivative (bernoulliProd L)).eval 1) ^ 2 =
      (L.map fun p ↦ p * (1 - p)).sum := by
  have h := polyVariance_bernoulliProd L
  rwa [polyVariance_def, eval_one_bernoulliProd, div_one, polyMean_bernoulliProd,
    ← eval_one_derivative_bernoulliProd] at h

/-- For any finite family of success probabilities $p : \iota \to [0, 1]$, the probability
generating function of `TauCeti.Probability.poissonBinomialMeasure p` at $z \in \mathbb{R}$ equals
the evaluation of $\prod_{i \in \iota} F_{p(i)}$ at $z$. -/
theorem pgf_poissonBinomialMeasure_eq_eval_prod {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (z : ℝ) :
    TauCeti.Probability.pgf id (TauCeti.Probability.poissonBinomialMeasure p) z =
      (∏ i : ι, bernoulliFactor (p i : ℝ)).eval z := by
  rw [TauCeti.Probability.pgf_poissonBinomialMeasure, eval_prod]
  simp only [eval_bernoulliFactor]

/-- The list of Bernoulli parameters $L(P) = ((1 - r_1)^{-1}, \dots, (1 - r_m)^{-1})$ obtained from
the real root multiset of $P \in \mathbb{R}[X]$. -/
noncomputable def bernoulliParams (P : ℝ[X]) : List ℝ :=
  P.roots.toList.map fun r ↦ (1 - r)⁻¹

/-- Unfolding formula for `ProbabilityTheory.bernoulliParams`. -/
lemma bernoulliParams_def (P : ℝ[X]) :
    bernoulliParams P = P.roots.toList.map fun r ↦ (1 - r)⁻¹ :=
  rfl

/-- Any polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and $P(1) > 0$ evaluates
strictly positively at every $x > 0$. -/
theorem eval_pos_of_coeff_nonneg_of_eval_one_pos {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) {x : ℝ} (hx : 0 < x) :
    0 < P.eval x := by
  rw [eval_eq_sum_range] at h1 ⊢
  have hex : ∃ k ∈ Finset.range (P.natDegree + 1), 0 < P.coeff k := by
    by_contra! hall
    have hle : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * 1 ^ k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ by simpa using hall k hk
    linarith
  rcases hex with ⟨k, hk, hkpos⟩
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hcoeff j) (pow_nonneg hx.le j))
    ⟨k, hk, mul_pos hkpos (pow_pos hx k)⟩

/-- Every real root $r$ of a polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and
$P(1) > 0$ satisfies $r \le 0$. -/
theorem nonpos_of_isRoot_of_coeff_nonneg {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) {r : ℝ} (hr : P.IsRoot r) :
    r ≤ 0 := by
  by_contra! hrpos
  exact (eval_pos_of_coeff_nonneg_of_eval_one_pos hcoeff h1 hrpos).ne' hr

/-- For a polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and $P(1) > 0$, every
Bernoulli parameter $p \in L(P)$ lies in $(0, 1]$. -/
theorem mem_Ioc_of_mem_bernoulliParams {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) {p : ℝ} (hp : p ∈ bernoulliParams P) :
    p ∈ Set.Ioc 0 1 := by
  rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
  have hr_le : r ≤ 0 :=
    nonpos_of_isRoot_of_coeff_nonneg hcoeff h1 (mem_roots'.mp (Multiset.mem_toList.mp hr)).2
  have h1r : 1 ≤ 1 - r := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h1r⟩

/-- For a polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and $P(1) > 0$, every
Bernoulli parameter $p \in L(P)$ lies in $[0, 1]$. -/
theorem mem_Icc_of_mem_bernoulliParams {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) {p : ℝ} (hp : p ∈ bernoulliParams P) :
    p ∈ Set.Icc 0 1 :=
  Set.Ioc_subset_Icc_self (mem_Ioc_of_mem_bernoulliParams hcoeff h1 hp)

private lemma X_sub_C_eq_C_mul_bernoulliFactor {r : ℝ} (hr : r ≤ 0) :
    X - C r = C (1 - r) * bernoulliFactor (1 - r)⁻¹ := by
  have h1r : 1 - r ≠ 0 := by linarith
  rw [bernoulliFactor_def, mul_add, ← C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h1r, C_1,
    one_mul, mul_sub, mul_one, mul_inv_cancel₀ h1r, sub_eq_add_neg, add_comm, ← C_neg]
  ring_nf

private lemma list_prod_X_sub_C_eq_C_mul_bernoulliProd {R : List ℝ} (hR : ∀ r ∈ R, r ≤ 0) :
    (R.map fun r ↦ X - C r).prod =
      C ((R.map fun r ↦ 1 - r).prod) * bernoulliProd (R.map fun r ↦ (1 - r)⁻¹) := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      bernoulliProd_cons, X_sub_C_eq_C_mul_bernoulliFactor (hR r List.mem_cons_self),
      ih (fun x hx ↦ hR x (List.mem_cons_of_mem r hx)), C_mul]
    ring

/-- Harper's Bernoulli decomposition: if $P \in \mathbb{R}[X]$ splits over $\mathbb{R}$, has
nonnegative coefficients, and satisfies $P(1) > 0$, then $P = P(1) F_{L(P)}$. -/
theorem eq_C_eval_one_mul_bernoulliProd {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    P = C (P.eval 1) * bernoulliProd (bernoulliParams P) := by
  have hroots : ∀ r ∈ P.roots.toList, r ≤ 0 := fun r hr ↦
    nonpos_of_isRoot_of_coeff_nonneg hcoeff h1 (mem_roots'.mp (Multiset.mem_toList.mp hr)).2
  have hfact : P = C (P.leadingCoeff * (P.roots.toList.map fun r ↦ 1 - r).prod) *
      bernoulliProd (bernoulliParams P) := by
    conv_lhs =>
      rw [hsplit.eq_prod_roots, ← Multiset.coe_toList P.roots, Multiset.map_coe, Multiset.prod_coe]
    rw [list_prod_X_sub_C_eq_C_mul_bernoulliProd hroots, bernoulliParams_def, C_mul, mul_assoc]
  have heval1 : P.eval 1 = P.leadingCoeff * (P.roots.toList.map fun r ↦ 1 - r).prod := by
    have h := congrArg (Polynomial.eval 1) hfact
    simpa using h
  rwa [← heval1] at hfact

/-- For a real-splitting polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and
$P(1) > 0$, the polynomial mean equals $\sum_{p \in L(P)} p$. -/
theorem polyMean_eq_sum_bernoulliParams {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    polyMean P = (bernoulliParams P).sum := by
  conv_lhs => rw [eq_C_eval_one_mul_bernoulliProd hsplit hcoeff h1]
  rw [polyMean_C_mul h1.ne', polyMean_bernoulliProd]

/-- For a real-splitting polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and
$P(1) > 0$, the polynomial variance equals $\sum_{p \in L(P)} p(1 - p)$. -/
theorem polyVariance_eq_sum_bernoulliParams {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    polyVariance P = ((bernoulliParams P).map fun p ↦ p * (1 - p)).sum := by
  conv_lhs => rw [eq_C_eval_one_mul_bernoulliProd hsplit hcoeff h1]
  rw [polyVariance_C_mul h1.ne', polyVariance_bernoulliProd]

/-- The `[0, 1]`-valued Bernoulli parameter family indexed by `Fin (bernoulliParams P).length`
associated with a polynomial $P \in \mathbb{R}[X]$ having nonnegative coefficients and
$P(1) > 0$. -/
noncomputable def harperUnitParams {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1)
    (i : Fin (bernoulliParams P).length) : unitInterval :=
  ⟨(bernoulliParams P).get i, mem_Icc_of_mem_bernoulliParams hcoeff h1 (List.get_mem _ _)⟩

/-- Unfolding formula for `ProbabilityTheory.harperUnitParams`. -/
lemma harperUnitParams_def {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1)
    (i : Fin (bernoulliParams P).length) :
    harperUnitParams hcoeff h1 i =
      ⟨(bernoulliParams P).get i, mem_Icc_of_mem_bernoulliParams hcoeff h1 (List.get_mem _ _)⟩ :=
  rfl

/-- Coercion to $\mathbb{R}$ of `ProbabilityTheory.harperUnitParams`. -/
@[simp, grind =]
lemma coe_harperUnitParams {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1)
    (i : Fin (bernoulliParams P).length) :
    (harperUnitParams hcoeff h1 i : ℝ) = (bernoulliParams P).get i :=
  rfl

/-- If $P \in \mathbb{R}[X]$ splits over $\mathbb{R}$, has nonnegative coefficients, and satisfies
$P(1) = 1$, then the probability generating function of the Poisson–binomial measure associated with
`ProbabilityTheory.harperUnitParams` equals $z \mapsto P(z)$ for all $z \in \mathbb{R}$. -/
theorem pgf_poissonBinomialMeasure_harperUnitParams {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : P.eval 1 = 1) (z : ℝ) :
    TauCeti.Probability.pgf id
        (TauCeti.Probability.poissonBinomialMeasure
          (harperUnitParams hcoeff (h1.symm ▸ zero_lt_one))) z =
      P.eval z := by
  have h1pos : 0 < P.eval 1 := h1.symm ▸ zero_lt_one
  rw [pgf_poissonBinomialMeasure_eq_eval_prod]
  simp only [coe_harperUnitParams]
  have hprod : (∏ i : Fin (bernoulliParams P).length, bernoulliFactor ((bernoulliParams P).get i)) =
      bernoulliProd (bernoulliParams P) := by
    conv_rhs => rw [bernoulliProd_def, ← List.ofFn_get (bernoulliParams P)]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hprod]
  conv_rhs => rw [eq_C_eval_one_mul_bernoulliProd hsplit hcoeff h1pos]
  rw [h1, C_1, one_mul]

/-- If $P \in \mathbb{R}[X]$ splits over $\mathbb{R}$, has nonnegative coefficients, and satisfies
$P(1) = 1$, then the singleton mass at $k \in \mathbb{N}$ of the Poisson–binomial measure associated
with `ProbabilityTheory.harperUnitParams` equals the $X^k$-coefficient $P_k$. -/
theorem poissonBinomialMeasure_harperUnitParams_real_singleton {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : P.eval 1 = 1) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure
        (harperUnitParams hcoeff (h1.symm ▸ zero_lt_one))).real {k} =
      P.coeff k := by
  let μ : Measure ℕ :=
    ∑ m ∈ Finset.range (P.natDegree + 1), ENNReal.ofReal (P.coeff m) • Measure.dirac m
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun m _ ↦ ENNReal.ofReal_lt_top
  have hμ_pgf : ∀ z, TauCeti.Probability.pgf id μ z = P.eval z := by
    intro z
    dsimp only [μ]
    rw [TauCeti.Probability.pgf_def, integral_finsetSum_measure]
    · rw [eval_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, id_eq, ENNReal.toReal_ofReal (hcoeff m),
        smul_eq_mul]
    · intro m _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have heq :
      TauCeti.Probability.poissonBinomialMeasure
          (harperUnitParams hcoeff (h1.symm ▸ zero_lt_one)) = μ := by
    apply TauCeti.Probability.measure_eq_of_pgf_eqOn
    intro z _
    rw [pgf_poissonBinomialMeasure_harperUnitParams hsplit hcoeff h1 z, hμ_pgf z]
  rw [heq, measureReal_def]
  dsimp only [μ]
  rw [_root_.sum_apply]
  by_cases hk : k ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp [ENNReal.toReal_ofReal (hcoeff k)]
    · intro m _ hmk
      simp [Ne.symm hmk]
    · intro hk'
      exact False.elim (hk' hk)
  · rw [Finset.sum_eq_zero]
    · have hklt : P.natDegree < k := by
        rw [Finset.mem_range] at hk
        omega
      rw [ENNReal.toReal_zero, coeff_eq_zero_of_natDegree_lt hklt]
    · intro m hm
      have hmk : k ≠ m := fun h ↦ hk (h ▸ hm)
      simp [hmk]

end BernoulliFactorization

section DiscreteModeAndDarroch

/-- An integer $m \in \mathbb{N}$ is a discrete mode of a measure $\nu$ on $\mathbb{N}$ if
$\nu_{\mathrm{real}}(\{k\}) \le \nu_{\mathrm{real}}(\{m\})$ for every $k \in \mathbb{N}$. -/
def IsDiscreteMode (ν : Measure ℕ) (m : ℕ) : Prop :=
  ∀ k : ℕ, ν.real {k} ≤ ν.real {m}

/-- Unfolding formula for `ProbabilityTheory.IsDiscreteMode`. -/
lemma isDiscreteMode_def (ν : Measure ℕ) (m : ℕ) :
    IsDiscreteMode ν m = ∀ k : ℕ, ν.real {k} ≤ ν.real {m} :=
  rfl

/-- Characterization of `ProbabilityTheory.IsDiscreteMode`. -/
@[simp, grind =]
lemma isDiscreteMode_iff {ν : Measure ℕ} {m : ℕ} :
    IsDiscreteMode ν m ↔ ∀ k : ℕ, ν.real {k} ≤ ν.real {m} :=
  Iff.rfl

/-- Every finite measure $\nu$ on $\mathbb{N}$ possesses at least one discrete mode
$m \in \mathbb{N}$. -/
theorem exists_isDiscreteMode (ν : Measure ℕ) [IsFiniteMeasure ν] :
    ∃ m : ℕ, IsDiscreteMode ν m := by
  by_cases hzero : ∀ k : ℕ, ν.real {k} = 0
  · refine ⟨0, fun k ↦ ?_⟩
    rw [hzero k, hzero 0]
  · push Not at hzero
    rcases hzero with ⟨k₀, hk₀⟩
    have hpos : 0 < ν.real {k₀} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hk₀)
    have htend : Tendsto (fun k : ℕ ↦ ν.real {k}) atTop (𝓝 0) := by
      simpa only [one_pow, mul_one] using
        (TauCeti.Probability.hasSum_pgf ν (t := 1) (by norm_num)).summable.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    rcases htend (ν.real {k₀}) hpos with ⟨N, hN⟩
    let S : Finset ℕ := Finset.range (max N k₀ + 1)
    have hk₀_mem : k₀ ∈ S := Finset.mem_range.mpr (by omega)
    rcases S.exists_max_image (fun k : ℕ ↦ ν.real {k}) ⟨k₀, hk₀_mem⟩ with ⟨m, _, hmax⟩
    refine ⟨m, fun k ↦ ?_⟩
    by_cases hkS : k ∈ S
    · exact hmax k hkS
    · have hkN : N ≤ k := by
        rw [Finset.mem_range] at hkS
        omega
      have hk_lt : ν.real {k} < ν.real {k₀} := by
        have hd := hN k hkN
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
      exact hk_lt.le.trans (hmax k₀ hk₀_mem)

/-- Positive separation witness: $m = 1$ is a discrete mode of $\mathrm{Bin}(2, 1/2)$. -/
theorem isDiscreteMode_binomial_two_half_one :
    IsDiscreteMode (binomial 2 ⟨1 / 2, by norm_num⟩) 1 := by
  intro k
  rcases k with _ | _ | _ | k
  · norm_num [binomial_real_singleton]
  · norm_num [binomial_real_singleton]
  · norm_num [binomial_real_singleton]
  · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : 2 < k + 3)]
    norm_num [binomial_real_singleton]

/-- Negative separation witness: $m = 0$ is not a discrete mode of $\mathrm{Bin}(2, 1/2)$. -/
theorem not_isDiscreteMode_binomial_two_half_zero :
    ¬ IsDiscreteMode (binomial 2 ⟨1 / 2, by norm_num⟩) 0 := by
  intro h
  have h1 := h 1
  norm_num [binomial_real_singleton] at h1

/-- Existential positive witness: there exist a binomial measure on $\mathbb{N}$ and an integer that
is a discrete mode. -/
theorem exists_isDiscreteMode_binomial :
    ∃ (n : ℕ) (p : unitInterval) (m : ℕ), IsDiscreteMode (binomial n p) m :=
  ⟨2, ⟨1 / 2, by norm_num⟩, 1, isDiscreteMode_binomial_two_half_one⟩

/-- Existential negative witness: there exist a binomial measure on $\mathbb{N}$ and an integer that
is not a discrete mode. -/
theorem exists_not_isDiscreteMode_binomial :
    ∃ (n : ℕ) (p : unitInterval) (m : ℕ), ¬ IsDiscreteMode (binomial n p) m :=
  ⟨2, ⟨1 / 2, by norm_num⟩, 0, not_isDiscreteMode_binomial_two_half_zero⟩

/-- The binomial generating polynomial $B_{n, p}(X) = ((1 - p) + p X)^n \in \mathbb{R}[X]$ for
$n \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
noncomputable def binomialGenPoly (n : ℕ) (p : ℝ) : ℝ[X] :=
  bernoulliFactor p ^ n

/-- Unfolding formula for `ProbabilityTheory.binomialGenPoly`. -/
lemma binomialGenPoly_def (n : ℕ) (p : ℝ) : binomialGenPoly n p = bernoulliFactor p ^ n :=
  rfl

/-- The binomial generating polynomial equals the Bernoulli product of the replicated parameter list
`List.replicate n p`. -/
lemma binomialGenPoly_eq_bernoulliProd_replicate (n : ℕ) (p : ℝ) :
    binomialGenPoly n p = bernoulliProd (List.replicate n p) := by
  simp [binomialGenPoly, bernoulliProd]

/-- Pointwise evaluation of `ProbabilityTheory.binomialGenPoly`. -/
@[grind =]
lemma eval_binomialGenPoly (n : ℕ) (p x : ℝ) :
    (binomialGenPoly n p).eval x = (1 - p + p * x) ^ n := by
  simp [binomialGenPoly, eval_bernoulliFactor]

/-- At $X = 1$, `ProbabilityTheory.binomialGenPoly n p` evaluates to $1$. -/
@[simp, grind =]
lemma eval_one_binomialGenPoly (n : ℕ) (p : ℝ) : (binomialGenPoly n p).eval 1 = 1 := by
  simp [binomialGenPoly]

/-- First factorial moment of `ProbabilityTheory.binomialGenPoly`: $B_{n, p}'(1) = n p$. -/
@[simp, grind =]
theorem eval_one_derivative_binomialGenPoly (n : ℕ) (p : ℝ) :
    (derivative (binomialGenPoly n p)).eval 1 = (n : ℝ) * p := by
  rw [binomialGenPoly_eq_bernoulliProd_replicate, eval_one_derivative_bernoulliProd,
    List.sum_replicate, nsmul_eq_mul]

/-- Polynomial mean of `ProbabilityTheory.binomialGenPoly`: $\mu(B_{n, p}) = n p$. -/
@[simp, grind =]
theorem polyMean_binomialGenPoly (n : ℕ) (p : ℝ) :
    polyMean (binomialGenPoly n p) = (n : ℝ) * p := by
  rw [binomialGenPoly_eq_bernoulliProd_replicate, polyMean_bernoulliProd, List.sum_replicate,
    nsmul_eq_mul]

/-- Polynomial variance of `ProbabilityTheory.binomialGenPoly`:
$\sigma^2(B_{n, p}) = n p(1 - p)$. -/
@[simp, grind =]
theorem polyVariance_binomialGenPoly (n : ℕ) (p : ℝ) :
    polyVariance (binomialGenPoly n p) = (n : ℝ) * (p * (1 - p)) := by
  rw [binomialGenPoly_eq_bernoulliProd_replicate, polyVariance_bernoulliProd, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul]

/-- Second factorial moment of `ProbabilityTheory.binomialGenPoly`:
$B_{n, p}''(1) = n(n - 1) p^2$. -/
@[simp, grind =]
theorem eval_one_derivative_two_binomialGenPoly (n : ℕ) (p : ℝ) :
    (derivative (derivative (binomialGenPoly n p))).eval 1 =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  have hcum := eval_one_derivative_two_add_sub_sq_bernoulliProd (List.replicate n p)
  rw [← binomialGenPoly_eq_bernoulliProd_replicate, eval_one_derivative_binomialGenPoly,
    List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hcum
  linarith

/-- The $X^k$-coefficient of $B_{n, p}(X) = ((1 - p) + p X)^n$ equals
$\binom{n}{k} p^k (1 - p)^{n - k}$ for all $n, k \in \mathbb{N}$ and $p \in \mathbb{R}$. -/
@[simp, grind =]
theorem coeff_binomialGenPoly (n : ℕ) (p : ℝ) (k : ℕ) :
    (binomialGenPoly n p).coeff k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  have hpow : binomialGenPoly n p =
      ∑ m ∈ Finset.range (n + 1),
        C ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) * X ^ m := by
    rw [binomialGenPoly_def, bernoulliFactor_def, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← C_pow, ← C_pow, C_mul, C_mul, ← C_eq_natCast]
    ring
  rw [hpow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_lt.mp hk)]
    simp

/-- For $p \in [0, 1]$, the $X^k$-coefficient of `ProbabilityTheory.binomialGenPoly n p` equals the
real singleton mass `(binomial n p).real {k}`. -/
theorem coeff_binomialGenPoly_eq_binomial_real_singleton (n : ℕ) (p : unitInterval) (k : ℕ) :
    (binomialGenPoly n (p : ℝ)).coeff k = (binomial n p).real {k} := by
  rw [coeff_binomialGenPoly, binomial_real_singleton]

/-- For $p \in [0, 1]$, evaluating `ProbabilityTheory.binomialGenPoly n p` at $t \in \mathbb{R}$
agrees with the probability generating function `TauCeti.Probability.pgf id (binomial n p) t`. -/
theorem eval_binomialGenPoly_eq_pgf_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    (binomialGenPoly n (p : ℝ)).eval t = TauCeti.Probability.pgf id (binomial n p) t := by
  rw [eval_binomialGenPoly, TauCeti.Probability.pgf_binomial]

private lemma cast_choose_succ_mul (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
  have hcast : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
    rw [Nat.choose_succ_right_eq n k]
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hk] using hcast

/-- Adjacent-term recurrence for coefficients of `ProbabilityTheory.binomialGenPoly`: for $k < n$
and $p \in \mathbb{R}$, $(k + 1)(1 - p) b(n, p, k + 1) = (n - k) p\, b(n, p, k)$. -/
theorem coeff_binomialGenPoly_succ_mul {n k : ℕ} (hk : k < n) (p : ℝ) :
    ((k : ℝ) + 1) * (1 - p) * (binomialGenPoly n p).coeff (k + 1) =
      ((n : ℝ) - (k : ℝ)) * p * (binomialGenPoly n p).coeff k := by
  rw [coeff_binomialGenPoly, coeff_binomialGenPoly]
  have hchoose := cast_choose_succ_mul n k hk.le
  have hpow : (1 - p) ^ (n - k) = (1 - p) ^ (n - (k + 1)) * (1 - p) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [pow_succ, hpow]
  linear_combination p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * (1 - p) * hchoose

/-- Adjacent-term recurrence for singleton masses of `ProbabilityTheory.binomial`: for $k < n$ and
$p \in [0, 1]$,
$(k + 1)(1 - p)\,\mathrm{Bin}(n, p)(\{k + 1\}) = (n - k) p\,\mathrm{Bin}(n, p)(\{k\})$. -/
theorem binomial_real_singleton_succ_mul {n k : ℕ} (hk : k < n) (p : unitInterval) :
    ((k : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {k + 1} =
      ((n : ℝ) - (k : ℝ)) * (p : ℝ) * (binomial n p).real {k} := by
  rw [← coeff_binomialGenPoly_eq_binomial_real_singleton,
    ← coeff_binomialGenPoly_eq_binomial_real_singleton]
  exact coeff_binomialGenPoly_succ_mul hk (p : ℝ)

/-- Log-concavity of the singleton masses of `ProbabilityTheory.binomial`: for all
$n, k \in \mathbb{N}$ and $p \in [0, 1]$,
$\mathrm{Bin}(n, p)(\{k\})\,\mathrm{Bin}(n, p)(\{k + 2\}) \le \mathrm{Bin}(n, p)(\{k + 1\})^2$. -/
theorem binomial_real_singleton_mul_le_sq (n k : ℕ) (p : unitInterval) :
    (binomial n p).real {k} * (binomial n p).real {k + 2} ≤ (binomial n p).real {k + 1} ^ 2 := by
  rcases lt_or_ge n (k + 2) with hlt | hle
  · rw [binomial_real_singleton n (k + 2) p, Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    exact sq_nonneg _
  · rcases eq_or_lt_of_le p.property.1 with hp0 | hp0
    · rw [binomial_real_singleton n (k + 2) p, ← hp0, zero_pow (by positivity)]
      simp only [mul_zero, zero_mul]
      exact sq_nonneg _
    · rcases eq_or_lt_of_le p.property.2 with hp1 | hp1
      · have hsub : n - k ≠ 0 := by omega
        rw [binomial_real_singleton n k p, hp1, sub_self, zero_pow hsub]
        simp only [mul_zero, zero_mul]
        exact sq_nonneg _
      · have hk1 : k < n := by omega
        have hk2 : k + 1 < n := by omega
        have hr1 := binomial_real_singleton_succ_mul hk1 p
        have hr2 : (((k + 1 : ℕ) : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {k + 2} =
            ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) * (p : ℝ) * (binomial n p).real {k + 1} :=
          binomial_real_singleton_succ_mul hk2 p
        have hpos :
            0 < (((k + 1 : ℕ) : ℝ) + 1) * (1 - (p : ℝ)) * (((n : ℝ) - (k : ℝ)) * (p : ℝ)) := by
          have hn : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk1)
          have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
          positivity
        refine le_of_mul_le_mul_left ?_ hpos
        have hlhs :
            (((k + 1 : ℕ) : ℝ) + 1) * (1 - (p : ℝ)) * (((n : ℝ) - (k : ℝ)) * (p : ℝ)) *
                ((binomial n p).real {k} * (binomial n p).real {k + 2}) =
              (((k : ℝ) + 1) * (1 - (p : ℝ))) * (((n : ℝ) - ((k + 1 : ℕ) : ℝ)) * (p : ℝ)) *
                (binomial n p).real {k + 1} ^ 2 := by
          linear_combination
            -((((k + 1 : ℕ) : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {k + 2}) * hr1 +
              (((k : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {k + 1}) * hr2
        rw [hlhs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        push_cast
        nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)]

/-- Support characterization of discrete modes of `ProbabilityTheory.binomial`: an integer
$m \in \mathbb{N}$ is a discrete mode of $\mathrm{Bin}(n, p)$ if and only if $m \le n$ and
$\mathrm{Bin}(n, p)(\{k\}) \le \mathrm{Bin}(n, p)(\{m\})$ for all $k \le n$. -/
theorem isDiscreteMode_binomial_iff (n : ℕ) (p : unitInterval) (m : ℕ) :
    IsDiscreteMode (binomial n p) m ↔
      m ≤ n ∧ ∀ k ≤ n, (binomial n p).real {k} ≤ (binomial n p).real {m} := by
  constructor
  · intro hm
    refine ⟨?_, fun k _ ↦ hm k⟩
    by_contra! hgt
    have hm0 : (binomial n p).real {m} = 0 := by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hgt]
      simp
    have hk0 : ∀ k ≤ n, (binomial n p).real {k} = 0 := fun k _ ↦
      le_antisymm ((hm k).trans (le_of_eq hm0)) measureReal_nonneg
    have hsum : (1 : ℝ) = ∑ k ∈ Finset.Iic n, (binomial n p).real {k} := by
      have hp1 := TauCeti.Probability.pgf_binomial n p 1
      rw [TauCeti.Probability.pgf_def, integral_binomial] at hp1
      have hp2 : (1 - (p : ℝ) + (p : ℝ) * 1) ^ n = 1 := by ring
      rw [hp2] at hp1
      rw [← hp1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [binomial_real_singleton]
      simp
    have hsum0 : ∑ k ∈ Finset.Iic n, (binomial n p).real {k} = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hk0 k (Finset.mem_Iic.mp hk)
    linarith
  · rintro ⟨_, hdom⟩ k
    by_cases hk : k ≤ n
    · exact hdom k hk
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (not_le.mp hk)]
      simp only [Nat.cast_zero, zero_mul]
      exact measureReal_nonneg

private lemma binomial_real_singleton_pos_of_mem_Ioo {n k : ℕ} (hk : k ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < (binomial n p).real {k} := by
  rw [binomial_real_singleton]
  have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  positivity

/-- Darroch's upper mode bound for `ProbabilityTheory.binomial`: if $p \in (0, 1)$ and $m$ is a
discrete mode of $\mathrm{Bin}(n, p)$, then $m \le n p + p$. -/
theorem le_add_of_isDiscreteMode_binomial {n m : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hmode : IsDiscreteMode (binomial n p) m) :
    (m : ℝ) ≤ (n : ℝ) * (p : ℝ) + (p : ℝ) := by
  have hm_iff := (isDiscreteMode_binomial_iff n p m).mp hmode
  rcases m with _ | k
  · simp only [Nat.cast_zero]
    positivity
  · have hk : k < n := hm_iff.1
    have hrec := binomial_real_singleton_succ_mul hk p
    have hle : (binomial n p).real {k} ≤ (binomial n p).real {k + 1} := hm_iff.2 k hk.le
    have hpos : 0 < (binomial n p).real {k + 1} :=
      binomial_real_singleton_pos_of_mem_Ioo hm_iff.1 hp0 hp1
    have hnp : 0 ≤ ((n : ℝ) - (k : ℝ)) * (p : ℝ) := by
      have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
      have hsub : 0 < (n : ℝ) - (k : ℝ) := sub_pos.mpr hkn
      positivity
    have hmul :
        ((k : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {k + 1} ≤
          ((n : ℝ) - (k : ℝ)) * (p : ℝ) * (binomial n p).real {k + 1} := by
      rw [hrec]
      exact mul_le_mul_of_nonneg_left hle hnp
    have hcancel := le_of_mul_le_mul_right hmul hpos
    push_cast
    linarith

/-- Darroch's lower mode bound for `ProbabilityTheory.binomial`: if $p \in (0, 1)$ and $m$ is a
discrete mode of $\mathrm{Bin}(n, p)$, then $n p - (1 - p) \le m$. -/
theorem sub_le_of_isDiscreteMode_binomial {n m : ℕ} {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hmode : IsDiscreteMode (binomial n p) m) :
    (n : ℝ) * (p : ℝ) - (1 - (p : ℝ)) ≤ (m : ℝ) := by
  have hm_iff := (isDiscreteMode_binomial_iff n p m).mp hmode
  rcases eq_or_lt_of_le hm_iff.1 with rfl | hlt
  · have h1 : (m : ℝ) * (p : ℝ) ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hp1.le (Nat.cast_nonneg m)
    linarith
  · have hrec := binomial_real_singleton_succ_mul hlt p
    have hle : (binomial n p).real {m + 1} ≤ (binomial n p).real {m} := hm_iff.2 (m + 1) hlt
    have hpos : 0 < (binomial n p).real {m} :=
      binomial_real_singleton_pos_of_mem_Ioo hm_iff.1 hp0 hp1
    have h1p : 0 ≤ ((m : ℝ) + 1) * (1 - (p : ℝ)) := by
      have hsub : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      positivity
    have hmul :
        ((n : ℝ) - (m : ℝ)) * (p : ℝ) * (binomial n p).real {m} ≤
          ((m : ℝ) + 1) * (1 - (p : ℝ)) * (binomial n p).real {m} := by
      rw [← hrec]
      exact mul_le_mul_of_nonneg_left hle h1p
    have hcancel := le_of_mul_le_mul_right hmul hpos
    linarith

/-- Darroch's mode inequality for `ProbabilityTheory.binomial`: if $p \in (0, 1)$ and $m$ is a
discrete mode of $\mathrm{Bin}(n, p)$, then $|m - n p| < 1$. -/
theorem abs_sub_mean_lt_one_of_isDiscreteMode_binomial {n m : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hmode : IsDiscreteMode (binomial n p) m) :
    |(m : ℝ) - (n : ℝ) * (p : ℝ)| < 1 := by
  have hupper := le_add_of_isDiscreteMode_binomial hp0 hp1 hmode
  have hlower := sub_le_of_isDiscreteMode_binomial hp0 hp1 hmode
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

end DiscreteModeAndDarroch

end ProbabilityTheory

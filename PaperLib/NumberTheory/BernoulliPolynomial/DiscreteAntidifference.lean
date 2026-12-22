module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff


/-!
# Polynomial Discrete Antidifference Operators, Bernoulli Bases, and Positive-Cone Obstruction

This module develops the algebraic calculus of polynomial forward difference and discrete
antidifference operators on polynomial rings, following:
* the $R$-linear forward difference operator $\Delta : R[X] \to R[X]$
  (`Polynomial.fwdDiffLinearMap`) sending $P(X)$ to $P(X + 1) - P(X)$, and the Bernoulli discrete
  antidifference operators $\Sigma$ (`Polynomial.discreteAntidiff`), $\Sigma^+$
  (`Polynomial.inclusiveDiscreteAntidiff`), and $\Sigma^{[k]}$ (`Polynomial.iterDiscreteAntidiff`)
  on $\mathbb{Q}[X]$;
* the Discrete Fundamental Theorem of Calculus (telescoping summation for polynomial evaluations),
  the degree-shift and leading-coefficient laws for $\Sigma$, degree-indexed polynomial families
  (`Polynomial.IsDegreeIndexedFamily`), and the Bernoulli and iterated-antidifference bases
  (`Polynomial.bernoulliBasis`, `Polynomial.iterDiscreteAntidiffOneBasis`) of $\mathbb{Q}[X]$;
* the positive-cone leading-coefficient obstruction (`Polynomial.IsInPositiveAntidiffCone`) without
  negation, contrasted with full additive-subgroup generation of $\mathbb{Q}[X]$
  (`Polynomial.eq_top_of_one_mem_of_discreteAntidiff_mem`).

## Main declarations

- `Polynomial.fwdDiffLinearMap`, `Polynomial.bernoulliAntidiffMonomial`,
  `Polynomial.discreteAntidiff`, `Polynomial.inclusiveDiscreteAntidiff`,
  `Polynomial.iterDiscreteAntidiff`: polynomial forward difference and discrete antidifference maps
- `Polynomial.sum_range_eval_eq_eval_discreteAntidiff`,
  `Polynomial.sum_range_succ_eval_eq_eval_inclusiveDiscreteAntidiff`,
  `Polynomial.sum_Iic_eval_eq_eval_inclusiveDiscreteAntidiff`: Discrete Fundamental Theorem of
  Calculus for polynomial evaluations
- `Polynomial.IsDegreeIndexedFamily`, `Polynomial.bernoulliBasis`,
  `Polynomial.iterDiscreteAntidiffOneBasis`: degree-indexed families and $\mathbb{Q}$-bases
- `Polynomial.ratScaleDiv`, `Polynomial.IsInPositiveAntidiffCone`,
  `Polynomial.eq_top_of_one_mem_of_discreteAntidiff_mem`: positive-cone obstruction and signed
  additive-subgroup generation of $\mathbb{Q}[X]$

## References

* A. David Christopher, M. Davamani Christober, *On asymptotic formula of the partition function
  $p_A(n)$*, arXiv:2509.17193 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section ForwardDifferenceOperator

variable {R : Type*} [CommRing R]

/-- The $R$-linear forward difference $\Delta P = P(X + 1) - P(X)$ on $R[X]$. -/
noncomputable def fwdDiffLinearMap : R[X] →ₗ[R] R[X] where
  toFun P := P.comp (X + 1) - P
  map_add' P Q := by simp only [add_comp]; ring
  map_smul' c P := by simp only [smul_comp, smul_sub, RingHom.id_apply]

/-- Bundled `LinearMap` definition for `Polynomial.fwdDiffLinearMap`. -/
theorem fwdDiffLinearMap_def :
    (fwdDiffLinearMap : R[X] →ₗ[R] R[X]) =
      { toFun := fun P ↦ P.comp (X + 1) - P
        map_add' := fun P Q ↦ by simp only [add_comp]; ring
        map_smul' := fun c P ↦ by simp only [smul_comp, smul_sub, RingHom.id_apply] } := rfl

/-- Applying `Polynomial.fwdDiffLinearMap` to $P \in R[X]$ computes $P(X + 1) - P(X)$. -/
@[simp, grind =] theorem fwdDiffLinearMap_apply (P : R[X]) :
    fwdDiffLinearMap P = P.comp (X + 1) - P := rfl

/-- The forward difference of any constant polynomial $C(c) \in R[X]$ vanishes. -/
@[grind =] theorem fwdDiffLinearMap_C (c : R) : fwdDiffLinearMap (C c) = 0 := by simp

/-- The forward difference of the constant polynomial $1 \in R[X]$ vanishes. -/
@[grind =] theorem fwdDiffLinearMap_one : fwdDiffLinearMap (1 : R[X]) = 0 := by simp

/-- The forward difference of the indeterminate $X \in R[X]$ equals $1$. -/
@[grind =] theorem fwdDiffLinearMap_X : fwdDiffLinearMap (X : R[X]) = 1 := by simp

/-- Adding a constant polynomial preserves the forward difference: $\Delta(P + C(c)) = \Delta P$. -/
@[grind =] theorem fwdDiffLinearMap_add_C (P : R[X]) (c : R) :
    fwdDiffLinearMap (P + C c) = fwdDiffLinearMap P := by
  rw [map_add, fwdDiffLinearMap_C, add_zero]

/-- Subtracting a constant polynomial preserves $\Delta$: $\Delta(P - C(c)) = \Delta P$. -/
@[grind =] theorem fwdDiffLinearMap_sub_C (P : R[X]) (c : R) :
    fwdDiffLinearMap (P - C c) = fwdDiffLinearMap P := by
  rw [map_sub, fwdDiffLinearMap_C, sub_zero]

/-- Evaluating $\Delta P$ at $x \in R$ gives $P(x + 1) - P(x)$. -/
@[grind =] theorem eval_fwdDiffLinearMap (P : R[X]) (x : R) :
    (fwdDiffLinearMap P).eval x = P.eval (x + 1) - P.eval x := by simp

/-- Pointwise evaluation of `Polynomial.fwdDiffLinearMap` agrees with `_root_.fwdDiff 1`. -/
theorem eval_fwdDiffLinearMap_eq_fwdDiff (P : R[X]) (x : R) :
    (fwdDiffLinearMap P).eval x = _root_.fwdDiff 1 P.eval x := by
  rw [eval_fwdDiffLinearMap, _root_.fwdDiff]

end ForwardDifferenceOperator

section DiscreteAntidifference

/-- Monomial discrete antidifference $\Sigma(X^n) = \frac{1}{n+1}(B_{n+1}(X) - B_{n+1}(0))$. -/
noncomputable def bernoulliAntidiffMonomial (n : ℕ) : ℚ[X] :=
  (↑n + 1 : ℚ)⁻¹ • (Polynomial.bernoulli (n + 1) - C ((Polynomial.bernoulli (n + 1)).eval 0))

/-- Explicit definition of `Polynomial.bernoulliAntidiffMonomial`. -/
theorem bernoulliAntidiffMonomial_def (n : ℕ) :
    bernoulliAntidiffMonomial n =
      (↑n + 1 : ℚ)⁻¹ •
        (Polynomial.bernoulli (n + 1) - C ((Polynomial.bernoulli (n + 1)).eval 0)) := rfl

/-- Formula for $\Sigma(X^n)$ via `Polynomial.bernoulli (n + 1)` and `_root_.bernoulli (n + 1)`. -/
@[grind =] theorem bernoulliAntidiffMonomial_eq (n : ℕ) :
    bernoulliAntidiffMonomial n =
      (↑n + 1 : ℚ)⁻¹ • (Polynomial.bernoulli (n + 1) - C (_root_.bernoulli (n + 1))) := by
  rw [bernoulliAntidiffMonomial_def, bernoulli_eval_zero]

/-- At degree $0$, the monomial discrete antidifference $\Sigma(1)$ equals $X$. -/
@[simp, grind =] theorem bernoulliAntidiffMonomial_zero : bernoulliAntidiffMonomial 0 = X := by
  simp [bernoulliAntidiffMonomial_eq, _root_.bernoulli_one]

/-- Every monomial discrete antidifference $\Sigma(X^n)$ vanishes at $0$. -/
@[simp, grind =] theorem eval_zero_bernoulliAntidiffMonomial (n : ℕ) :
    (bernoulliAntidiffMonomial n).eval 0 = 0 := by simp [bernoulliAntidiffMonomial_eq]

/-- Forward difference of $B_{n+1}(X)$: $\Delta(B_{n+1}(X)) = (n + 1) X^n$. -/
@[grind =] theorem fwdDiffLinearMap_bernoulli_succ (n : ℕ) :
    fwdDiffLinearMap (Polynomial.bernoulli (n + 1)) = (↑n + 1 : ℚ) • X ^ n := by
  rw [fwdDiffLinearMap_apply, add_comm X 1, bernoulli_comp_one_add_X, add_tsub_cancel_right,
    add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ (n + 1) (X ^ n), Nat.cast_add, Nat.cast_one]

/-- Multiplicative form of the Bernoulli forward difference: $\Delta(B_{n+1}(X)) = (n + 1) X^n$. -/
theorem fwdDiffLinearMap_bernoulli_succ_eq_mul (n : ℕ) :
    fwdDiffLinearMap (Polynomial.bernoulli (n + 1)) = ((↑n : ℚ[X]) + 1) * X ^ n := by
  rw [fwdDiffLinearMap_bernoulli_succ, smul_eq_C_mul, C_add, C_eq_natCast, C_1]

/-- The forward difference of the monomial discrete antidifference $\Sigma(X^n)$ is $X^n$. -/
@[grind =] theorem fwdDiffLinearMap_bernoulliAntidiffMonomial (n : ℕ) :
    fwdDiffLinearMap (bernoulliAntidiffMonomial n) = X ^ n := by
  have hn : (↑n + 1 : ℚ) ≠ 0 := by positivity
  rw [bernoulliAntidiffMonomial_eq, LinearMap.map_smul, fwdDiffLinearMap_sub_C,
    fwdDiffLinearMap_bernoulli_succ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- The $\mathbb{Q}$-linear discrete antidifference $\Sigma : \mathbb{Q}[X] \to \mathbb{Q}[X]$. -/
noncomputable def discreteAntidiff : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℚ ℚ[X] (bernoulliAntidiffMonomial n)

/-- Explicit `Polynomial.lsum` definition of `Polynomial.discreteAntidiff`. -/
theorem discreteAntidiff_def :
    discreteAntidiff =
      lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℚ ℚ[X] (bernoulliAntidiffMonomial n) := rfl

/-- Applying $\Sigma$ to a scaled monomial $c X^n$ yields $c \Sigma(X^n)$. -/
@[simp, grind =] theorem discreteAntidiff_monomial (n : ℕ) (c : ℚ) :
    discreteAntidiff (monomial n c) = c • bernoulliAntidiffMonomial n := by
  simp [discreteAntidiff_def, lsum_apply]

/-- Applying $\Sigma$ to $X^n$ yields `Polynomial.bernoulliAntidiffMonomial n`. -/
@[simp, grind =] theorem discreteAntidiff_X_pow (n : ℕ) :
    discreteAntidiff (X ^ n) = bernoulliAntidiffMonomial n := by
  rw [← monomial_one_right_eq_X_pow, discreteAntidiff_monomial, one_smul]

/-- Applying $\Sigma$ to a constant polynomial $C(c)$ yields $c X$. -/
@[simp, grind =] theorem discreteAntidiff_C (c : ℚ) :
    discreteAntidiff (C c) = c • X := by
  rw [← monomial_zero_left, discreteAntidiff_monomial, bernoulliAntidiffMonomial_zero]

/-- The inclusive discrete antidifference $\Sigma^+(P) = \Sigma(P) + P$ on $\mathbb{Q}[X]$. -/
noncomputable def inclusiveDiscreteAntidiff : ℚ[X] →ₗ[ℚ] ℚ[X] := discreteAntidiff + LinearMap.id

/-- Bundled `LinearMap` definition of `Polynomial.inclusiveDiscreteAntidiff`. -/
theorem inclusiveDiscreteAntidiff_def :
    inclusiveDiscreteAntidiff = discreteAntidiff + LinearMap.id := rfl

/-- Applying `Polynomial.inclusiveDiscreteAntidiff` to $P$ gives $\Sigma P + P$. -/
@[grind =] theorem inclusiveDiscreteAntidiff_apply (P : ℚ[X]) :
    inclusiveDiscreteAntidiff P = discreteAntidiff P + P := rfl

/-- The $k$-fold iterated discrete antidifference $\Sigma^{[k]}(P)$ on $\mathbb{Q}[X]$. -/
noncomputable def iterDiscreteAntidiff (k : ℕ) (P : ℚ[X]) : ℚ[X] := (discreteAntidiff^[k]) P

/-- Explicit function-iterate definition of `Polynomial.iterDiscreteAntidiff`. -/
theorem iterDiscreteAntidiff_def (k : ℕ) (P : ℚ[X]) :
    iterDiscreteAntidiff k P = (discreteAntidiff^[k]) P := rfl

/-- The $0$-fold iterated discrete antidifference is the identity on $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem iterDiscreteAntidiff_zero (P : ℚ[X]) : iterDiscreteAntidiff 0 P = P := rfl

/-- Step recursion for $\Sigma^{[k+1]}$: $\Sigma^{[k+1]}(P) = \Sigma(\Sigma^{[k]}(P))$. -/
@[simp, grind =] theorem iterDiscreteAntidiff_succ (k : ℕ) (P : ℚ[X]) :
    iterDiscreteAntidiff (k + 1) P = discreteAntidiff (iterDiscreteAntidiff k P) :=
  Function.iterate_succ_apply' discreteAntidiff k P

/-- Every $k$-fold iterated discrete antidifference maps $0$ to $0$. -/
@[simp, grind =] theorem iterDiscreteAntidiff_zero_right (k : ℕ) :
    iterDiscreteAntidiff k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterDiscreteAntidiff_succ, ih, map_zero]

/-- For every $P \in \mathbb{Q}[X]$, $(\Sigma P)(0) = 0$. -/
@[simp, grind =] theorem eval_zero_discreteAntidiff (P : ℚ[X]) :
    (discreteAntidiff P).eval 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [discreteAntidiff_monomial]

/-- For every $P \in \mathbb{Q}[X]$, $(\Sigma^+ P)(0) = P(0)$. -/
@[simp, grind =] theorem eval_zero_inclusiveDiscreteAntidiff (P : ℚ[X]) :
    (inclusiveDiscreteAntidiff P).eval 0 = P.eval 0 := by simp [inclusiveDiscreteAntidiff_apply]

/-- For every $P \in \mathbb{Q}[X]$, $\Delta(\Sigma P) = P$. -/
@[grind =] theorem fwdDiffLinearMap_discreteAntidiff (P : ℚ[X]) :
    fwdDiffLinearMap (discreteAntidiff P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
    rw [discreteAntidiff_monomial, LinearMap.map_smul, fwdDiffLinearMap_bernoulliAntidiffMonomial,
      smul_X_eq_monomial]

/-- As $\mathbb{Q}$-linear maps on $\mathbb{Q}[X]$, $\Delta \circ \Sigma = \mathrm{id}$. -/
@[simp, grind =] theorem fwdDiffLinearMap_comp_discreteAntidiff :
    (fwdDiffLinearMap (R := ℚ)).comp discreteAntidiff = LinearMap.id :=
  LinearMap.ext fwdDiffLinearMap_discreteAntidiff

/-- The discrete antidifference operator $\Sigma : \mathbb{Q}[X] \to \mathbb{Q}[X]$ is injective. -/
theorem discreteAntidiff_injective : Function.Injective discreteAntidiff :=
  Function.LeftInverse.injective fwdDiffLinearMap_discreteAntidiff

/-- For $P \in \mathbb{Q}[X]$, $\Sigma P = 0$ if and only if $P = 0$. -/
@[simp, grind =] theorem discreteAntidiff_eq_zero {P : ℚ[X]} :
    discreteAntidiff P = 0 ↔ P = 0 :=
  map_eq_zero_iff discreteAntidiff discreteAntidiff_injective

private lemma eq_of_forall_natCast_eval_eq {P Q : ℚ[X]}
    (h : ∀ n : ℕ, P.eval ↑n = Q.eval ↑n) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨n, rfl⟩; exact h n

/-- If $\Delta Q = 0$ in $\mathbb{Q}[X]$, then $Q$ equals the constant polynomial $C(Q(0))$. -/
theorem eq_C_eval_zero_of_fwdDiffLinearMap_eq_zero {Q : ℚ[X]} (hQ : fwdDiffLinearMap Q = 0) :
    Q = C (Q.eval 0) := by
  refine eq_of_forall_natCast_eval_eq fun n ↦ ?_
  rw [eval_C]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : Q.eval ((↑n : ℚ) + 1) - Q.eval ↑n = 0 := by
      rw [← eval_fwdDiffLinearMap, hQ, eval_zero]
    push_cast; linarith

/-- For every $P \in \mathbb{Q}[X]$, $\Sigma(\Delta P) = P - C(P(0))$. -/
@[grind =] theorem discreteAntidiff_fwdDiffLinearMap (P : ℚ[X]) :
    discreteAntidiff (fwdDiffLinearMap P) = P - C (P.eval 0) := by
  have hdiff :
      fwdDiffLinearMap (discreteAntidiff (fwdDiffLinearMap P) - (P - C (P.eval 0))) = 0 := by
    rw [map_sub, fwdDiffLinearMap_discreteAntidiff, fwdDiffLinearMap_sub_C, sub_self]
  have hconst := eq_C_eval_zero_of_fwdDiffLinearMap_eq_zero hdiff
  rw [eval_sub, eval_zero_discreteAntidiff, eval_sub, eval_C, sub_self, sub_zero, C_0] at hconst
  exact sub_eq_zero.mp hconst

/-- Uniqueness of $\Sigma$: $\Delta Q = P$ and $Q(0) = 0$ imply $Q = \Sigma P$. -/
theorem eq_discreteAntidiff_of_fwdDiffLinearMap_eq {P Q : ℚ[X]} (hΔ : fwdDiffLinearMap Q = P)
    (h0 : Q.eval 0 = 0) : Q = discreteAntidiff P := by
  rw [← hΔ, discreteAntidiff_fwdDiffLinearMap, h0, C_0, sub_zero]

/-- Low-degree value of $\Sigma$ at $1$: $\Sigma(1) = X$. -/
@[simp, grind =] theorem discreteAntidiff_one : discreteAntidiff 1 = X := by
  simpa using discreteAntidiff_X_pow 0

/-- Low-degree value of $\Sigma^+$ at $1$: $\Sigma^+(1) = X + 1$. -/
@[simp, grind =] theorem inclusiveDiscreteAntidiff_one :
    inclusiveDiscreteAntidiff 1 = X + 1 := by
  rw [inclusiveDiscreteAntidiff_apply, discreteAntidiff_one]

/-- Low-degree value of $\Sigma$ at $X$: $\Sigma(X) = \frac{1}{2}X^2 - \frac{1}{2}X$. -/
@[simp, grind =] theorem discreteAntidiff_X :
    discreteAntidiff X = (2⁻¹ : ℚ) • X ^ 2 - (2⁻¹ : ℚ) • X := by
  symm
  refine eq_discreteAntidiff_of_fwdDiffLinearMap_eq ?_ (by simp)
  have h2 : C (2⁻¹ : ℚ) * 2 = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
  simp only [fwdDiffLinearMap_apply, smul_eq_C_mul, sub_comp, mul_comp, C_comp, pow_comp, X_comp]
  linear_combination X * h2

/-- Low-degree value of $\Sigma^+$ at $X$: $\Sigma^+(X) = \frac{1}{2}X^2 + \frac{1}{2}X$. -/
@[simp, grind =] theorem inclusiveDiscreteAntidiff_X :
    inclusiveDiscreteAntidiff X = (2⁻¹ : ℚ) • X ^ 2 + (2⁻¹ : ℚ) • X := by
  have h2 : C (2⁻¹ : ℚ) * 2 = 1 := by rw [← C_ofNat, ← map_mul]; norm_num
  rw [inclusiveDiscreteAntidiff_apply, discreteAntidiff_X]
  simp only [smul_eq_C_mul]
  linear_combination -X * h2

/-- Exclusive telescoping sum for $P \in \mathbb{Q}[X]$: $\sum_{m=0}^{n-1} P(m) = (\Sigma P)(n)$. -/
theorem sum_range_eval_eq_eval_discreteAntidiff (P : ℚ[X]) (n : ℕ) :
    ∑ m ∈ Finset.range n, P.eval ↑m = (discreteAntidiff P).eval ↑n := by
  induction n with
  | zero => simp [eval_zero_discreteAntidiff]
  | succ n ih =>
    have hstep :
        P.eval ↑n =
          (discreteAntidiff P).eval ((↑n : ℚ) + 1) - (discreteAntidiff P).eval ↑n := by
      rw [← eval_fwdDiffLinearMap, fwdDiffLinearMap_discreteAntidiff]
    rw [Finset.sum_range_succ, ih, hstep]; push_cast; ring

/-- Inclusive `Finset.range (n + 1)` sum: $\sum_{m=0}^n P(m) = (\Sigma^+ P)(n)$. -/
theorem sum_range_succ_eval_eq_eval_inclusiveDiscreteAntidiff (P : ℚ[X]) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), P.eval ↑m = (inclusiveDiscreteAntidiff P).eval ↑n := by
  rw [Finset.sum_range_succ, sum_range_eval_eq_eval_discreteAntidiff,
    inclusiveDiscreteAntidiff_apply, eval_add]

/-- Inclusive `Finset.Iic n` sum: $\sum_{m \le n} P(m) = (\Sigma^+ P)(n)$. -/
theorem sum_Iic_eval_eq_eval_inclusiveDiscreteAntidiff (P : ℚ[X]) (n : ℕ) :
    ∑ m ∈ Finset.Iic n, P.eval ↑m = (inclusiveDiscreteAntidiff P).eval ↑n := by
  rw [← Nat.range_succ_eq_Iic, sum_range_succ_eval_eq_eval_inclusiveDiscreteAntidiff]

end DiscreteAntidifference

section DegreeShift

private lemma coeff_bernoulli_self (n : ℕ) : (Polynomial.bernoulli n).coeff n = 1 := by
  rw [coeff_bernoulli, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_self, _root_.bernoulli_zero,
    Nat.cast_one, mul_one]

private lemma coeff_bernoulli_eq_zero_of_lt {n i : ℕ} (h : n < i) :
    (Polynomial.bernoulli n).coeff i = 0 := by
  rw [coeff_bernoulli, ite_eq_right (not_le.mpr h)]

/-- The Bernoulli polynomial $B_n(X) \in \mathbb{Q}[X]$ has natural degree $n$. -/
@[simp, grind =] theorem natDegree_bernoulli (n : ℕ) :
    (Polynomial.bernoulli n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ coeff_bernoulli_eq_zero_of_lt hi) ?_
  rw [coeff_bernoulli_self]; exact one_ne_zero

/-- The Bernoulli polynomial $B_n(X) \in \mathbb{Q}[X]$ has leading coefficient $1$. -/
@[simp, grind =] theorem leadingCoeff_bernoulli (n : ℕ) :
    (Polynomial.bernoulli n).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_bernoulli, coeff_bernoulli_self]

/-- Every Bernoulli polynomial $B_n(X) \in \mathbb{Q}[X]$ is monic. -/
theorem monic_bernoulli (n : ℕ) : (Polynomial.bernoulli n).Monic := leadingCoeff_bernoulli n

/-- Every Bernoulli polynomial $B_n(X) \in \mathbb{Q}[X]$ is non-zero. -/
@[simp] theorem bernoulli_ne_zero (n : ℕ) : Polynomial.bernoulli n ≠ 0 :=
  (monic_bernoulli n).ne_zero

/-- The Bernoulli polynomial $B_n(X) \in \mathbb{Q}[X]$ has degree $n$. -/
@[simp, grind =] theorem degree_bernoulli (n : ℕ) : (Polynomial.bernoulli n).degree = n := by
  rw [degree_eq_natDegree (bernoulli_ne_zero n), natDegree_bernoulli]

private lemma coeff_bernoulliAntidiffMonomial_succ (n : ℕ) :
    (bernoulliAntidiffMonomial n).coeff (n + 1) = (↑n + 1 : ℚ)⁻¹ := by
  rw [bernoulliAntidiffMonomial_eq, AddMonoidAlgebra.coeff_smul_apply, coeff_sub,
    coeff_bernoulli_self, coeff_C_of_ne_zero (Nat.succ_ne_zero n), sub_zero, smul_eq_mul, mul_one]

private lemma coeff_bernoulliAntidiffMonomial_eq_zero_of_lt {n i : ℕ} (h : n + 1 < i) :
    (bernoulliAntidiffMonomial n).coeff i = 0 := by
  rw [bernoulliAntidiffMonomial_eq, AddMonoidAlgebra.coeff_smul_apply, coeff_sub,
    coeff_bernoulli_eq_zero_of_lt h, coeff_C_of_ne_zero (by omega), sub_zero, smul_zero]

/-- The monomial discrete antidifference $\Sigma(X^n)$ has natural degree $n + 1$. -/
@[simp, grind =] theorem natDegree_bernoulliAntidiffMonomial (n : ℕ) :
    (bernoulliAntidiffMonomial n).natDegree = n + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
      coeff_bernoulliAntidiffMonomial_eq_zero_of_lt hi) ?_
  rw [coeff_bernoulliAntidiffMonomial_succ]; positivity

/-- The monomial discrete antidifference $\Sigma(X^n)$ has leading coefficient $\frac{1}{n + 1}$. -/
@[simp, grind =] theorem leadingCoeff_bernoulliAntidiffMonomial (n : ℕ) :
    (bernoulliAntidiffMonomial n).leadingCoeff = (↑n + 1 : ℚ)⁻¹ := by
  rw [leadingCoeff, natDegree_bernoulliAntidiffMonomial, coeff_bernoulliAntidiffMonomial_succ]

/-- Every monomial discrete antidifference $\Sigma(X^n) \in \mathbb{Q}[X]$ is non-zero. -/
@[simp] theorem bernoulliAntidiffMonomial_ne_zero (n : ℕ) : bernoulliAntidiffMonomial n ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_bernoulliAntidiffMonomial]; positivity

/-- Monomial expansion of $\Sigma(P)$ over $0 \le k \le \mathrm{natDegree}(P)$. -/
theorem discreteAntidiff_eq_sum_range (P : ℚ[X]) :
    discreteAntidiff P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • bernoulliAntidiffMonomial k := by
  conv_lhs => rw [P.as_sum_range]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ discreteAntidiff_monomial k (P.coeff k)

private lemma coeff_discreteAntidiff_eq_zero_of_lt (P : ℚ[X]) {i : ℕ} (hi : P.natDegree + 1 < i) :
    (discreteAntidiff P).coeff i = 0 := by
  rw [discreteAntidiff_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_bernoulliAntidiffMonomial_eq_zero_of_lt (by omega),
    smul_zero]

private lemma coeff_discreteAntidiff_natDegree_succ (P : ℚ[X]) :
    (discreteAntidiff P).coeff (P.natDegree + 1) = P.leadingCoeff / (↑P.natDegree + 1 : ℚ) := by
  rw [discreteAntidiff_eq_sum_range, Finset.sum_range_succ, coeff_add, finsetSum_coeff]
  have hlow :
      ∑ k ∈ Finset.range P.natDegree,
        (P.coeff k • bernoulliAntidiffMonomial k).coeff (P.natDegree + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_bernoulliAntidiffMonomial_eq_zero_of_lt (by omega),
      smul_zero]
  rw [hlow, zero_add, AddMonoidAlgebra.coeff_smul_apply, coeff_bernoulliAntidiffMonomial_succ,
    coeff_natDegree, smul_eq_mul, div_eq_mul_inv]

/-- For $P \neq 0$, $\Sigma(P)$ has natural degree $\mathrm{natDegree}(P) + 1$. -/
theorem natDegree_discreteAntidiff {P : ℚ[X]} (hP : P ≠ 0) :
    (discreteAntidiff P).natDegree = P.natDegree + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ coeff_discreteAntidiff_eq_zero_of_lt P hi) ?_
  rw [coeff_discreteAntidiff_natDegree_succ]
  exact div_ne_zero (leadingCoeff_ne_zero.mpr hP) (by positivity)

/-- For every non-zero $P \in \mathbb{Q}[X]$, $\Sigma(P)$ is non-zero. -/
theorem discreteAntidiff_ne_zero {P : ℚ[X]} (hP : P ≠ 0) : discreteAntidiff P ≠ 0 :=
  discreteAntidiff_eq_zero.not.mpr hP

/-- For non-zero $P \in \mathbb{Q}[X]$ of natural degree $d$, $\Sigma(P)$ has degree $d + 1$. -/
theorem degree_discreteAntidiff {P : ℚ[X]} (hP : P ≠ 0) :
    (discreteAntidiff P).degree = (P.natDegree + 1 : ℕ) := by
  rw [degree_eq_natDegree (discreteAntidiff_ne_zero hP), natDegree_discreteAntidiff hP]

/-- For $P \neq 0$ of natural degree $d$, $\mathrm{lc}(\Sigma P) = \mathrm{lc}(P) / (d + 1)$. -/
theorem leadingCoeff_discreteAntidiff {P : ℚ[X]} (hP : P ≠ 0) :
    (discreteAntidiff P).leadingCoeff = P.leadingCoeff / (↑P.natDegree + 1 : ℚ) := by
  rw [leadingCoeff, natDegree_discreteAntidiff hP, coeff_discreteAntidiff_natDegree_succ]

/-- The $k$-fold discrete antidifference $\Sigma^{[k]}(1) \in \mathbb{Q}[X]$ is non-zero. -/
@[simp] theorem iterDiscreteAntidiff_one_ne_zero (k : ℕ) : iterDiscreteAntidiff k 1 ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => rw [iterDiscreteAntidiff_succ]; exact discreteAntidiff_ne_zero ih

/-- The $k$-fold antidifference $\Sigma^{[k]}(1) \in \mathbb{Q}[X]$ has natural degree $k$. -/
@[simp, grind =] theorem natDegree_iterDiscreteAntidiff_one (k : ℕ) :
    (iterDiscreteAntidiff k 1).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterDiscreteAntidiff_succ,
      natDegree_discreteAntidiff (iterDiscreteAntidiff_one_ne_zero k), ih]

/-- The $k$-fold discrete antidifference $\Sigma^{[k]}(1) \in \mathbb{Q}[X]$ has degree $k$. -/
@[simp, grind =] theorem degree_iterDiscreteAntidiff_one (k : ℕ) :
    (iterDiscreteAntidiff k 1).degree = k := by
  rw [degree_eq_natDegree (iterDiscreteAntidiff_one_ne_zero k), natDegree_iterDiscreteAntidiff_one]

/-- The $k$-fold antidifference $\Sigma^{[k]}(1)$ has leading coefficient $\frac{1}{k!}$. -/
@[simp, grind =] theorem leadingCoeff_iterDiscreteAntidiff_one (k : ℕ) :
    (iterDiscreteAntidiff k 1).leadingCoeff = (↑k.factorial : ℚ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterDiscreteAntidiff_succ,
      leadingCoeff_discreteAntidiff (iterDiscreteAntidiff_one_ne_zero k),
      natDegree_iterDiscreteAntidiff_one, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, div_eq_mul_inv, mul_inv_rev, mul_comm]

end DegreeShift

section DegreeIndexedSemiring

variable {R : Type*} [Semiring R]

/-- A family $F : \mathbb{N} \to R[X]$ is *degree-indexed* if $\deg(F_k) = k$ and $F_k \neq 0$. -/
def IsDegreeIndexedFamily (F : ℕ → R[X]) : Prop :=
  ∀ k : ℕ, (F k).natDegree = k ∧ F k ≠ 0

/-- Characterization of `Polynomial.IsDegreeIndexedFamily`. -/
@[simp, grind =] theorem isDegreeIndexedFamily_iff (F : ℕ → R[X]) :
    IsDegreeIndexedFamily F ↔ ∀ k : ℕ, (F k).natDegree = k ∧ F k ≠ 0 := Iff.rfl

/-- For a degree-indexed family $F$, the $k$-th polynomial $F_k$ has natural degree $k$. -/
theorem IsDegreeIndexedFamily.natDegree_eq {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) (k : ℕ) :
    (F k).natDegree = k := (hF k).1

/-- For a degree-indexed family $F$, every polynomial $F_k$ is non-zero. -/
theorem IsDegreeIndexedFamily.ne_zero {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) (k : ℕ) :
    F k ≠ 0 := (hF k).2

/-- For a degree-indexed family $F$, the $k$-th polynomial $F_k$ has degree $k$. -/
theorem IsDegreeIndexedFamily.degree_eq {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) (k : ℕ) :
    (F k).degree = k := by
  rw [degree_eq_natDegree (hF.ne_zero k), hF.natDegree_eq k]

/-- Bundling a degree-indexed family $F : \mathbb{N} \to R[X]$ into a `Polynomial.Sequence R`. -/
def IsDegreeIndexedFamily.toSequence {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) :
    Polynomial.Sequence R where
  elems' := F
  degree_eq' := hF.degree_eq

/-- Explicit structure definition of `Polynomial.IsDegreeIndexedFamily.toSequence`. -/
theorem IsDegreeIndexedFamily.toSequence_def {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) :
    hF.toSequence = { elems' := F, degree_eq' := hF.degree_eq } := rfl

/-- Applying `Polynomial.IsDegreeIndexedFamily.toSequence` at index $k$ returns $F_k$. -/
@[simp, grind =] theorem IsDegreeIndexedFamily.toSequence_apply {F : ℕ → R[X]}
    (hF : IsDegreeIndexedFamily F) (k : ℕ) : hF.toSequence k = F k := rfl

/-- Negative non-tautology witness: $k \mapsto 1$ is not degree-indexed over any semiring $R$. -/
theorem not_isDegreeIndexedFamily_const_one :
    ¬ IsDegreeIndexedFamily (fun _ : ℕ ↦ (1 : R[X])) := fun hF ↦ by simpa using (hF 1).1

/-- Negative non-tautology witness: $k \mapsto 0$ is not degree-indexed over any semiring $R$. -/
theorem not_isDegreeIndexedFamily_zero :
    ¬ IsDegreeIndexedFamily (0 : ℕ → R[X]) := fun hF ↦ (hF 0).2 rfl

end DegreeIndexedSemiring

section DegreeIndexedDomain

variable {R : Type*} [Ring R] [IsDomain R]

/-- Any degree-indexed family $F$ over a domain $R$ is $R$-linearly independent. -/
theorem IsDegreeIndexedFamily.linearIndependent {F : ℕ → R[X]} (hF : IsDegreeIndexedFamily F) :
    LinearIndependent R F := hF.toSequence.linearIndependent

end DegreeIndexedDomain

section DegreeIndexedField

variable {K : Type*} [Field K]

/-- For a degree-indexed family $F$ over a field $K$, $\{F_0, \dots, F_d\}$ spans $K[X]_{\le d}$. -/
theorem IsDegreeIndexedFamily.span_image_Iic_eq_degreeLE {F : ℕ → K[X]}
    (hF : IsDegreeIndexedFamily F) (d : ℕ) :
    Submodule.span K (F '' Set.Iic d) = degreeLE K d :=
  hF.toSequence.span_degreeLE fun i _ ↦ IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (hF.ne_zero i))

/-- Any degree-indexed family $F : \mathbb{N} \to K[X]$ over a field $K$ spans all of $K[X]$. -/
theorem IsDegreeIndexedFamily.span_range_eq_top {F : ℕ → K[X]} (hF : IsDegreeIndexedFamily F) :
    Submodule.span K (Set.range F) = ⊤ :=
  hF.toSequence.span fun i ↦ IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (hF.ne_zero i))

/-- Any degree-indexed family $F$ over a field $K$ forms a $K$-basis of $K[X]$. -/
noncomputable def IsDegreeIndexedFamily.basis {F : ℕ → K[X]} (hF : IsDegreeIndexedFamily F) :
    Module.Basis ℕ K K[X] :=
  hF.toSequence.basis fun i ↦ IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (hF.ne_zero i))

/-- Explicit definition of `Polynomial.IsDegreeIndexedFamily.basis` via `Polynomial.Sequence`. -/
theorem IsDegreeIndexedFamily.basis_def {F : ℕ → K[X]} (hF : IsDegreeIndexedFamily F) :
    hF.basis =
      hF.toSequence.basis (fun i ↦ IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (hF.ne_zero i))) := rfl

/-- Applying the basis associated to a degree-indexed family $F$ at index $k$ yields $F_k$. -/
@[simp, grind =] theorem IsDegreeIndexedFamily.basis_apply {F : ℕ → K[X]}
    (hF : IsDegreeIndexedFamily F) (k : ℕ) : hF.basis k = F k :=
  hF.toSequence.basis_eq_self _ k

end DegreeIndexedField

section BernoulliAndIteratedAntidiffBases

/-- The Bernoulli family $\{B_k(X)\}_{k \in \mathbb{N}}$ is degree-indexed in $\mathbb{Q}[X]$. -/
theorem isDegreeIndexedFamily_bernoulli : IsDegreeIndexedFamily Polynomial.bernoulli :=
  fun k ↦ ⟨natDegree_bernoulli k, bernoulli_ne_zero k⟩

/-- The Bernoulli family $\{B_k(X)\}_{k \in \mathbb{N}}$ is $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_bernoulli : LinearIndependent ℚ Polynomial.bernoulli :=
  isDegreeIndexedFamily_bernoulli.linearIndependent

/-- For every $d \in \mathbb{N}$, $\{B_0(X), \dots, B_d(X)\}$ spans $\mathbb{Q}[X]_{\le d}$. -/
theorem span_bernoulli_Iic_eq_degreeLE (d : ℕ) :
    Submodule.span ℚ (Polynomial.bernoulli '' Set.Iic d) = degreeLE ℚ d :=
  isDegreeIndexedFamily_bernoulli.span_image_Iic_eq_degreeLE d

/-- The Bernoulli polynomial family $\{B_k(X)\}_{k \in \mathbb{N}}$ spans all of $\mathbb{Q}[X]$. -/
theorem span_range_bernoulli_eq_top : Submodule.span ℚ (Set.range Polynomial.bernoulli) = ⊤ :=
  isDegreeIndexedFamily_bernoulli.span_range_eq_top

/-- The $\mathbb{Q}$-vector space basis $\{B_k(X)\}_{k \in \mathbb{N}}$ of $\mathbb{Q}[X]$. -/
noncomputable def bernoulliBasis : Module.Basis ℕ ℚ ℚ[X] := isDegreeIndexedFamily_bernoulli.basis

/-- Explicit definition of `Polynomial.bernoulliBasis`. -/
theorem bernoulliBasis_def : bernoulliBasis = isDegreeIndexedFamily_bernoulli.basis := rfl

/-- Applying `Polynomial.bernoulliBasis` at index $k$ yields $B_k(X)$. -/
@[simp, grind =] theorem bernoulliBasis_apply (k : ℕ) :
    bernoulliBasis k = Polynomial.bernoulli k := isDegreeIndexedFamily_bernoulli.basis_apply k

/-- The family $\{\Sigma^{[k]}(1)\}_{k \in \mathbb{N}}$ is degree-indexed in $\mathbb{Q}[X]$. -/
theorem isDegreeIndexedFamily_iterDiscreteAntidiff_one :
    IsDegreeIndexedFamily (fun k ↦ iterDiscreteAntidiff k 1) :=
  fun k ↦ ⟨natDegree_iterDiscreteAntidiff_one k, iterDiscreteAntidiff_one_ne_zero k⟩

/-- The family $\{\Sigma^{[k]}(1)\}_{k \in \mathbb{N}}$ is $\mathbb{Q}$-linearly independent. -/
theorem linearIndependent_iterDiscreteAntidiff_one :
    LinearIndependent ℚ (fun k ↦ iterDiscreteAntidiff k 1) :=
  isDegreeIndexedFamily_iterDiscreteAntidiff_one.linearIndependent

/-- The prefix $\{\Sigma^{[0]}(1), \dots, \Sigma^{[d]}(1)\}$ spans $\mathbb{Q}[X]_{\le d}$. -/
theorem span_iterDiscreteAntidiff_one_Iic_eq_degreeLE (d : ℕ) :
    Submodule.span ℚ ((fun k ↦ iterDiscreteAntidiff k 1) '' Set.Iic d) = degreeLE ℚ d :=
  isDegreeIndexedFamily_iterDiscreteAntidiff_one.span_image_Iic_eq_degreeLE d

/-- The family $\{\Sigma^{[k]}(1)\}_{k \in \mathbb{N}}$ spans all of $\mathbb{Q}[X]$. -/
theorem span_range_iterDiscreteAntidiff_one_eq_top :
    Submodule.span ℚ (Set.range (fun k ↦ iterDiscreteAntidiff k 1)) = ⊤ :=
  isDegreeIndexedFamily_iterDiscreteAntidiff_one.span_range_eq_top

/-- The $\mathbb{Q}$-basis $\{\Sigma^{[k]}(1)\}_{k \in \mathbb{N}}$ of $\mathbb{Q}[X]$. -/
noncomputable def iterDiscreteAntidiffOneBasis : Module.Basis ℕ ℚ ℚ[X] :=
  isDegreeIndexedFamily_iterDiscreteAntidiff_one.basis

/-- Explicit definition of `Polynomial.iterDiscreteAntidiffOneBasis`. -/
theorem iterDiscreteAntidiffOneBasis_def :
    iterDiscreteAntidiffOneBasis = isDegreeIndexedFamily_iterDiscreteAntidiff_one.basis := rfl

/-- Applying `Polynomial.iterDiscreteAntidiffOneBasis` at index $k$ yields $\Sigma^{[k]}(1)$. -/
@[simp, grind =] theorem iterDiscreteAntidiffOneBasis_apply (k : ℕ) :
    iterDiscreteAntidiffOneBasis k = iterDiscreteAntidiff k 1 :=
  isDegreeIndexedFamily_iterDiscreteAntidiff_one.basis_apply k

/-- Non-vacuity witness: there exists a degree-indexed family in $\mathbb{Q}[X]$. -/
theorem exists_isDegreeIndexedFamily_rat : ∃ F : ℕ → ℚ[X], IsDegreeIndexedFamily F :=
  ⟨Polynomial.bernoulli, isDegreeIndexedFamily_bernoulli⟩

/-- Non-tautology witness: there exists a family in $\mathbb{Q}[X]$ that is not degree-indexed. -/
theorem exists_not_isDegreeIndexedFamily_rat : ∃ F : ℕ → ℚ[X], ¬ IsDegreeIndexedFamily F :=
  ⟨fun _ ↦ 1, not_isDegreeIndexedFamily_const_one⟩

end BernoulliAndIteratedAntidiffBases

section PositiveConeObstruction

/-- Rational subdivision operator $M_n(P) = \frac{1}{n} P$ on $\mathbb{Q}[X]$. -/
noncomputable def ratScaleDiv (n : ℕ) (P : ℚ[X]) : ℚ[X] := (↑n : ℚ)⁻¹ • P

/-- Explicit formula for the rational subdivision operator: $M_n(P) = \frac{1}{n} P$. -/
@[grind =] theorem ratScaleDiv_def (n : ℕ) (P : ℚ[X]) : ratScaleDiv n P = (↑n : ℚ)⁻¹ • P := rfl

/-- Rational subdivision by $1$ acts as the identity on $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem ratScaleDiv_one (P : ℚ[X]) : ratScaleDiv 1 P = P := by
  simp [ratScaleDiv_def]

/-- Rational subdivision by $0$ maps every polynomial to $0$. -/
@[simp, grind =] theorem ratScaleDiv_zero_left (P : ℚ[X]) : ratScaleDiv 0 P = 0 := by
  simp [ratScaleDiv_def]

/-- Rational subdivision maps the zero polynomial to $0$. -/
@[simp, grind =] theorem ratScaleDiv_zero_right (n : ℕ) : ratScaleDiv n 0 = 0 := by
  simp [ratScaleDiv_def]

/-- Leading coefficient of $M_n(P)$: $\mathrm{lc}(M_n P) = \frac{1}{n}\mathrm{lc}(P)$. -/
@[simp, grind =] theorem leadingCoeff_ratScaleDiv (n : ℕ) (P : ℚ[X]) :
    (ratScaleDiv n P).leadingCoeff = (↑n)⁻¹ * P.leadingCoeff := by
  rw [ratScaleDiv_def, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C]

/-- `Polynomial.IsInPositiveAntidiffCone P` holds if $P \in \mathbb{Q}[X]$ belongs to the smallest
subset $\mathcal{C}_+ \subset \mathbb{Q}[X]$ containing $1$ and closed under $\Sigma$, $M_n$
($n \ge 1$), and polynomial addition $+$. -/
inductive IsInPositiveAntidiffCone : ℚ[X] → Prop
  /-- The constant polynomial $1$ belongs to $\mathcal{C}_+$. -/
  | one : IsInPositiveAntidiffCone 1
  /-- Closure under the discrete antidifference $\Sigma$. -/
  | discreteAntidiff {P : ℚ[X]} :
      IsInPositiveAntidiffCone P → IsInPositiveAntidiffCone (discreteAntidiff P)
  /-- Closure under positive rational subdivision $M_n$ for $n \ge 1$. -/
  | ratScaleDiv {P : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) :
      IsInPositiveAntidiffCone P → IsInPositiveAntidiffCone (ratScaleDiv n P)
  /-- Closure under polynomial addition. -/
  | add {P Q : ℚ[X]} :
      IsInPositiveAntidiffCone P → IsInPositiveAntidiffCone Q →
        IsInPositiveAntidiffCone (P + Q)

/-- The constant polynomial $1$ belongs to the positive antidifference cone $\mathcal{C}_+$. -/
@[simp] theorem isInPositiveAntidiffCone_one : IsInPositiveAntidiffCone 1 := .one

private lemma leadingCoeff_add_pos_of_pos {P Q : ℚ[X]} (hP : 0 < P.leadingCoeff)
    (hQ : 0 < Q.leadingCoeff) : 0 < (P + Q).leadingCoeff := by
  rcases lt_trichotomy P.degree Q.degree with hlt | heq | hgt
  · rwa [leadingCoeff_add_of_degree_lt hlt]
  · rw [leadingCoeff_add_of_degree_eq heq (ne_of_gt (add_pos hP hQ))]
    exact add_pos hP hQ
  · rwa [add_comm, leadingCoeff_add_of_degree_lt hgt]

/-- Every $P \in \mathcal{C}_+$ has strictly positive leading coefficient $\mathrm{lc}(P) > 0$. -/
theorem IsInPositiveAntidiffCone.leadingCoeff_pos {P : ℚ[X]}
    (hP : IsInPositiveAntidiffCone P) : 0 < P.leadingCoeff := by
  induction hP with
  | one => simp
  | discreteAntidiff _ ih =>
    rw [leadingCoeff_discreteAntidiff (leadingCoeff_ne_zero.mp (ne_of_gt ih))]
    exact div_pos ih (by positivity)
  | @ratScaleDiv _ n hn _ ih =>
    rw [leadingCoeff_ratScaleDiv]
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
    exact mul_pos (inv_pos.mpr hn_pos) ih
  | add _ _ ihP ihQ => exact leadingCoeff_add_pos_of_pos ihP ihQ

/-- Every polynomial $P \in \mathcal{C}_+$ is non-zero. -/
theorem IsInPositiveAntidiffCone.ne_zero {P : ℚ[X]} (hP : IsInPositiveAntidiffCone P) : P ≠ 0 :=
  leadingCoeff_ne_zero.mp (ne_of_gt hP.leadingCoeff_pos)

/-- The zero polynomial does not belong to the positive antidifference cone $\mathcal{C}_+$. -/
@[simp] theorem not_isInPositiveAntidiffCone_zero : ¬ IsInPositiveAntidiffCone 0 :=
  fun h0 ↦ h0.ne_zero rfl

/-- The negative linear polynomial $-X \in \mathbb{Q}[X]$ does not belong to $\mathcal{C}_+$. -/
theorem not_isInPositiveAntidiffCone_neg_X : ¬ IsInPositiveAntidiffCone (-X) := by
  intro h
  have hpos := h.leadingCoeff_pos
  norm_num at hpos

/-- Non-vacuity witness for `Polynomial.IsInPositiveAntidiffCone` in $\mathbb{Q}[X]$. -/
theorem exists_isInPositiveAntidiffCone : ∃ P : ℚ[X], IsInPositiveAntidiffCone P := ⟨1, .one⟩

/-- Non-tautology witness for `Polynomial.IsInPositiveAntidiffCone` in $\mathbb{Q}[X]$. -/
theorem exists_not_isInPositiveAntidiffCone : ∃ P : ℚ[X], ¬ IsInPositiveAntidiffCone P :=
  ⟨-X, not_isInPositiveAntidiffCone_neg_X⟩

/-- Any additive subgroup $H \le \mathbb{Q}[X]$ containing $1$ and closed under $\Sigma$ and $M_n$
($n \ge 1$) equals $\top : \mathrm{AddSubgroup}\,\mathbb{Q}[X]$. -/
theorem eq_top_of_one_mem_of_discreteAntidiff_mem {H : AddSubgroup ℚ[X]}
    (hone : (1 : ℚ[X]) ∈ H)
    (hanti : ∀ P ∈ H, discreteAntidiff P ∈ H)
    (hscale : ∀ n : ℕ, 1 ≤ n → ∀ P ∈ H, ratScaleDiv n P ∈ H) :
    H = ⊤ := by
  let M : Submodule ℚ ℚ[X] :=
    { toAddSubmonoid := H.toAddSubmonoid
      smul_mem' := fun q P hP ↦ by
        have hq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by rw [← div_eq_mul_inv, Rat.num_div_den]
        have hstep : q • P = q.num • ratScaleDiv q.den P := by
          rw [ratScaleDiv_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← hq]
        rw [hstep]
        exact H.zsmul_mem (hscale q.den (Nat.succ_le_of_lt q.pos) P hP) q.num }
  have hiter : ∀ k : ℕ, iterDiscreteAntidiff k 1 ∈ M := fun k ↦ by
    induction k with
    | zero => exact hone
    | succ k ih => rw [iterDiscreteAntidiff_succ]; exact hanti (iterDiscreteAntidiff k 1) ih
  have htop : (⊤ : Submodule ℚ ℚ[X]) ≤ M := by
    rw [← span_range_iterDiscreteAntidiff_one_eq_top, Submodule.span_le]
    rintro _ ⟨k, rfl⟩; exact hiter k
  rw [AddSubgroup.eq_top_iff']
  exact fun _ ↦ htop Submodule.mem_top

end PositiveConeObstruction

end Polynomial

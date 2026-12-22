module

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Algebra.Polynomial.QDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Chen--Liu $q$-Differential Operator, Iterated Leibniz Rules, and Series Action

Reusable development of the factor-free Chen--Liu $q$-differential operator $D_q$ on univariate
polynomials $R[X]$ (extending `Polynomial.adaptedQDerivative`), formal power series
$R\llbracket X \rrbracket$, and scalar functions $\mathbb{k} \to \mathbb{k}$:

1. **Polynomial adapted $q$-derivative extensions**: evaluation identities, scaling equivariance,
   symmetric product rule, iterated monomial/coefficient formulas, and the exact iterated
   $q$-Leibniz rule for `Polynomial.adaptedQDerivative`.
2. **Formal power series Chen--Liu operator**: `chenLiuSeriesDeriv`, coefficient/monomial rules,
   polynomial coercion compatibility with `Polynomial.adaptedQDerivative`, shift identity,
   scaling equivariance, asymmetric product rules, iterated monomial/coefficient formulas,
   iterated $q$-Leibniz rule, and continuity in `PowerSeries.WithPiTopology`.
3. **Scalar-function Chen--Liu operator**: `chenLiuDeriv`, the universal bridge
   `chenLiuDeriv_eq_one_sub_mul_qDeriv`, elementary calculus rules (including the exact $x = 0$
   boundary), polynomial evaluation compatibility, iterated $q$-Leibniz rules away from $0$, and
   power-series-on-a-disk termwise differentiation at and around $0$.
4. **Iterated Chen--Liu derivatives of standard kernels**: closed-form expressions for
   $(D_q)^k(t \mapsto (a t; q)_\infty)$, $(D_q)^k(t \mapsto (a t; q)_\infty^{-1})$,
   $(D_q)^k(t \mapsto (c t; q)_{m+1}^{-1})$, and $(D_q)^k(t \mapsto (1 - y t)^{-1})$ across the
   full nonvanishing locus including $x = 0$ and $q = 0$.

## Main declarations

* `Polynomial.eval_mul_adaptedQDerivative`, `Polynomial.eval_adaptedQDerivative_zero`,
  `Polynomial.adaptedQDerivative_comp_C_mul_X`,
  `Polynomial.iterate_adaptedQDerivative_comp_C_mul_X`, `Polynomial.adaptedQDerivative_mul'`,
  `Polynomial.coeff_iterate_adaptedQDerivative`, `Polynomial.iterate_adaptedQDerivative_X_pow`,
  `Polynomial.iterate_adaptedQDerivative_mul`.
* `QCalculus.chenLiuSeriesDeriv`, `QCalculus.X_mul_chenLiuSeriesDeriv`,
  `QCalculus.chenLiuSeriesDeriv_mul`, `QCalculus.coeff_iterate_chenLiuSeriesDeriv`,
  `QCalculus.iterate_chenLiuSeriesDeriv_mul`, `QCalculus.continuous_chenLiuSeriesDeriv`,
  `QCalculus.chenLiuSeriesDeriv_tsum`.
* `QCalculus.chenLiuDeriv`, `QCalculus.chenLiuDeriv_eq_one_sub_mul_qDeriv`,
  `QCalculus.chenLiuDeriv_eval_poly`, `QCalculus.iterate_chenLiuDeriv_eval_poly`,
  `QCalculus.iterate_chenLiuDeriv_pow`, `QCalculus.iterate_chenLiuDeriv_mul_of_ne_zero`,
  `QCalculus.iterate_chenLiuDeriv_mul_comp_of_ne_zero`,
  `QCalculus.iterate_chenLiuDeriv_of_hasSum_pow`, `QCalculus.iterate_chenLiuDeriv_qPochhammerInf`,
  `QCalculus.iterate_chenLiuDeriv_inv_qPochhammerInf`,
  `QCalculus.iterate_chenLiuDeriv_inv_qPochhammer_succ`,
  `QCalculus.iterate_chenLiuDeriv_inv_one_sub_mul`.

## References

* Ronald Orozco López, *On the Heine Binomial Operators*, arXiv:2410.18058 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial PowerSeries

/-! ### Helper identities for $q$-binomials and $q$-Pochhammer symbols -/

section Helpers

private lemma qBinom_succ_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + 1) (k + 1) * (1 - q ^ (k + 1)) =
      (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k := by
  rw [← QAnalogue.one_sub_mul_qInt, ← QAnalogue.one_sub_mul_qInt]
  linear_combination (1 - q) * QAnalogue.qBinom_succ_mul_qInt q n k

private lemma qBinom_add_mul_qPochhammer {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    QAnalogue.qBinom q (n + k) k * TauCeti.qPochhammer q q k =
      TauCeti.qPochhammer (q ^ (n + 1)) q k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
      show QAnalogue.qBinom q ((n + k) + 1) (k + 1) *
          (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) =
        (QAnalogue.qBinom q ((n + k) + 1) (k + 1) * (1 - q ^ (k + 1))) *
          TauCeti.qPochhammer q q k by ring,
      qBinom_succ_mul_one_sub_pow q (n + k) k, mul_assoc, ih n,
      TauCeti.qPochhammer_succ (q ^ (n + 1)) q k, ← pow_add,
      show n + 1 + k = n + k + 1 by omega]
    ring

private lemma choose_two_succ' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (c : R) (p : R[X]) (n : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff n = c ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.add_comp, ih₁, ih₂, mul_add]
  | monomial k a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hnk : n = k
    · subst hnk; simp [mul_comm]
    · simp [hnk]

end Helpers

/-! ### Polynomial adapted $q$-derivative extensions on `R[X]` -/

namespace Polynomial

section AdaptedQDerivativeExtensions

variable {R : Type*} [CommRing R]

/-- Polynomial evaluation identity $x \cdot (D'_q p)(x) = p(x) - p(q x)$ over any commutative ring
`R`. -/
theorem eval_mul_adaptedQDerivative (q : R) (p : R[X]) (x : R) :
    x * (adaptedQDerivative q p).eval x = p.eval x - p.eval (q * x) := by
  have h := congrArg (eval x) (X_mul_adaptedQDerivative q p)
  simpa [eval_mul, eval_sub, eval_comp] using h

/-- Polynomial evaluation at `0`: $(D'_q p)(0) = (1 - q) \cdot p'(0)$. -/
theorem eval_adaptedQDerivative_zero (q : R) (p : R[X]) :
    (adaptedQDerivative q p).eval 0 = (1 - q) * (derivative p).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    coeff_adaptedQDerivative, coeff_derivative]
  simp

/-- Polynomial scaling equivariance $D'_q(p(c X)) = c \cdot (D'_q p)(c X)$. -/
theorem adaptedQDerivative_comp_C_mul_X (q c : R) (p : R[X]) :
    adaptedQDerivative q (p.comp (C c * X)) = c • (adaptedQDerivative q p).comp (C c * X) := by
  ext n
  rw [coeff_adaptedQDerivative, coeff_comp_C_mul_X, AddMonoidAlgebra.coeff_smul_apply,
    coeff_comp_C_mul_X, coeff_adaptedQDerivative, smul_eq_mul, pow_succ c n]
  ring

/-- Iterated polynomial scaling equivariance $(D'_q)^k(p(c X)) = c^k \cdot ((D'_q)^k p)(c X)$. -/
theorem iterate_adaptedQDerivative_comp_C_mul_X (q c : R) (k : ℕ) (p : R[X]) :
    (adaptedQDerivative q)^[k] (p.comp (C c * X)) =
      c ^ k • ((adaptedQDerivative q)^[k] p).comp (C c * X) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, adaptedQDerivative_comp_C_mul_X,
      smul_smul, pow_succ, Function.iterate_succ_apply']

/-- Symmetric companion product rule $D'_q(p \cdot r) = p \cdot D'_q(r) + D'_q(p) \cdot r(q X)$ on
$R[X]$. -/
theorem adaptedQDerivative_mul' (q : R) (p r : R[X]) :
    adaptedQDerivative q (p * r) =
      p * adaptedQDerivative q r + adaptedQDerivative q p * r.comp (C q * X) := by
  rw [mul_comm p r, adaptedQDerivative_mul]
  ring

/-- Coefficient of an iterated adapted $q$-derivative on $R[X]$:
$((D'_q)^k p)_n = \binom{n+k}{k}_q (q; q)_k p_{n+k}$. -/
@[simp, grind =]
theorem coeff_iterate_adaptedQDerivative (q : R) (k : ℕ) (p : R[X]) (n : ℕ) :
    ((adaptedQDerivative q)^[k] p).coeff n =
      QAnalogue.qBinom q (n + k) k * TauCeti.qPochhammer q q k * p.coeff (n + k) := by
  induction k generalizing p n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_adaptedQDerivative, ih, qBinom_add_mul_qPochhammer,
      qBinom_add_mul_qPochhammer, show n + (k + 1) = n + 1 + k by omega,
      TauCeti.qPochhammer_succ' (q ^ (n + 1)) q k, pow_succ q (n + 1)]
    ring

/-- Iterated adapted $q$-derivative of a monomial $X^m$:
$(D'_q)^k(X^m) = \binom{m}{k}_q (q; q)_k X^{m - k}$ (automatically $0$ for $m < k$). -/
@[simp, grind =]
theorem iterate_adaptedQDerivative_X_pow (q : R) (k m : ℕ) :
    (adaptedQDerivative q)^[k] (X ^ m) =
      C (QAnalogue.qBinom q m k * TauCeti.qPochhammer q q k) * X ^ (m - k) := by
  ext n
  rw [coeff_iterate_adaptedQDerivative, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  by_cases hkm : k ≤ m
  · by_cases hnm : n + k = m
    · subst hnm; simp
    · have hn : n ≠ m - k := by omega
      simp [hnm, hn]
  · have hlt : m < n + k := by omega
    have hlt' : m < k := by omega
    have hne : n + k ≠ m := ne_of_gt hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero,
      QAnalogue.qBinom_eq_zero_of_lt q hlt', zero_mul, zero_mul]

/-- Exact iterated $q$-Leibniz rule for `Polynomial.adaptedQDerivative` on $R[X]$:
$(D'_q)^n(p \cdot r) = \sum_{k=0}^n \binom{n}{k}_q ((D'_q)^k p) \cdot ((D'_q)^{n-k} r)(q^k X)$. -/
theorem iterate_adaptedQDerivative_mul (q : R) (n : ℕ) (p r : R[X]) :
    (adaptedQDerivative q)^[n] (p * r) =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((adaptedQDerivative q)^[k] p) *
            ((adaptedQDerivative q)^[n - k] r).comp (C (q ^ k) * X)) := by
  induction n with
  | zero =>
    simp [comp_X]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        adaptedQDerivative q (QAnalogue.qBinom q n k •
          (((adaptedQDerivative q)^[k] p) *
            ((adaptedQDerivative q)^[n - k] r).comp (C (q ^ k) * X))) =
        (q ^ k * QAnalogue.qBinom q n k) •
          (((adaptedQDerivative q)^[k] p) *
            ((adaptedQDerivative q)^[n + 1 - k] r).comp (C (q ^ k) * X)) +
        QAnalogue.qBinom q n k •
          (((adaptedQDerivative q)^[k + 1] p) *
            ((adaptedQDerivative q)^[n - k] r).comp (C (q ^ (k + 1)) * X)) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : (n - k).succ = n + 1 - k := by omega
      have hsub2 : k.succ = k + 1 := rfl
      rw [map_smul, adaptedQDerivative_mul', adaptedQDerivative_comp_C_mul_X,
        ← Function.iterate_succ_apply' (adaptedQDerivative q) k p,
        ← Function.iterate_succ_apply' (adaptedQDerivative q) (n - k) r,
        hsub1, hsub2, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← pow_succ q k,
        mul_smul_comm, smul_add, smul_smul, mul_comm (QAnalogue.qBinom q n k) (q ^ k)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1),
        (q ^ k * QAnalogue.qBinom q n k) •
          (((adaptedQDerivative q)^[k] p) *
            ((adaptedQDerivative q)^[n + 1 - k] r).comp (C (q ^ k) * X))) =
        ∑ k ∈ Finset.range (n + 2),
        (q ^ k * QAnalogue.qBinom q n k) •
          (((adaptedQDerivative q)^[k] p) *
            ((adaptedQDerivative q)^[n + 1 - k] r).comp (C (q ^ k) * X)) := by
      rw [Finset.sum_range_succ _ (n + 1), QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, zero_smul, add_zero]
    have h2 : (∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((adaptedQDerivative q)^[k + 1] p) *
            ((adaptedQDerivative q)^[n - k] r).comp (C (q ^ (k + 1)) * X))) =
        ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((adaptedQDerivative q)^[k + 1] p) *
            ((adaptedQDerivative q)^[n + 1 - (k + 1)] r).comp (C (q ^ (k + 1)) * X)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [h1, h2, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, Nat.sub_zero, one_smul,
      Nat.succ_sub_succ_eq_sub]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, QAnalogue.qBinom_succ_succ]

end AdaptedQDerivativeExtensions

end Polynomial

namespace QCalculus

/-! ### Formal power series Chen--Liu operator on `R⟦X⟧` -/

section PowerSeriesOperator

variable {R : Type*} [CommRing R]

/-- The factor-free Chen--Liu $q$-differential operator $D_q$ on formal power series
$R\llbracket X \rrbracket$, defined coefficientwise by
$(D_q f)_n = (1 - q^{n+1}) f_{n+1}$. -/
noncomputable def chenLiuSeriesDeriv (q : R) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp [mul_left_comm]

theorem chenLiuSeriesDeriv_apply (q : R) (f : R⟦X⟧) :
    chenLiuSeriesDeriv q f =
      PowerSeries.mk fun n ↦ (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) f :=
  rfl

@[simp, grind =]
theorem coeff_chenLiuSeriesDeriv (q : R) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (chenLiuSeriesDeriv q f) =
      (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) f := by
  rw [chenLiuSeriesDeriv_apply, PowerSeries.coeff_mk]

@[simp, grind =]
theorem chenLiuSeriesDeriv_C (q r : R) : chenLiuSeriesDeriv q (PowerSeries.C r) = 0 := by
  ext n; simp

@[simp, grind =]
theorem chenLiuSeriesDeriv_one (q : R) : chenLiuSeriesDeriv q (1 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp, grind =]
theorem chenLiuSeriesDeriv_X (q : R) :
    chenLiuSeriesDeriv q PowerSeries.X = PowerSeries.C (1 - q) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_X]

@[simp, grind =]
theorem chenLiuSeriesDeriv_X_pow (q : R) (m : ℕ) :
    chenLiuSeriesDeriv q (PowerSeries.X ^ m) =
      PowerSeries.C (1 - q ^ m) * PowerSeries.X ^ (m - 1) := by
  ext n
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_chenLiuSeriesDeriv, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, Nat.add_sub_cancel]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]

@[simp, grind =]
theorem chenLiuSeriesDeriv_coe (q : R) (p : R[X]) :
    chenLiuSeriesDeriv q (p : R⟦X⟧) = ((Polynomial.adaptedQDerivative q p : R[X]) : R⟦X⟧) := by
  ext n; simp

/-- Formal power series shift identity $X \cdot D_q(f) = f - f(q X)$ in $R\llbracket X \rrbracket$.
-/
theorem X_mul_chenLiuSeriesDeriv (q : R) (f : R⟦X⟧) :
    PowerSeries.X * chenLiuSeriesDeriv q f = f - PowerSeries.rescale q f := by
  ext n
  cases n with
  | zero =>
    have hc :
        PowerSeries.constantCoeff (PowerSeries.rescale q f) = PowerSeries.constantCoeff f := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
      simp
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      map_sub, hc, sub_self]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_chenLiuSeriesDeriv, map_sub, PowerSeries.coeff_rescale]
    ring

/-- Scaling equivariance $D_q(f(c X)) = c \cdot (D_q f)(c X)$ on $R\llbracket X \rrbracket$. -/
theorem chenLiuSeriesDeriv_rescale (q c : R) (f : R⟦X⟧) :
    chenLiuSeriesDeriv q (PowerSeries.rescale c f) =
      c • PowerSeries.rescale c (chenLiuSeriesDeriv q f) := by
  ext n
  rw [coeff_chenLiuSeriesDeriv, PowerSeries.coeff_rescale, map_smul, PowerSeries.coeff_rescale,
    coeff_chenLiuSeriesDeriv, smul_eq_mul, pow_succ c n]
  ring

/-- Asymmetric product rule $D_q(f \cdot g) = D_q(f) \cdot g + f(q X) \cdot D_q(g)$ on
$R\llbracket X \rrbracket$. -/
theorem chenLiuSeriesDeriv_mul (q : R) (f g : R⟦X⟧) :
    chenLiuSeriesDeriv q (f * g) =
      chenLiuSeriesDeriv q f * g + PowerSeries.rescale q f * chenLiuSeriesDeriv q g := by
  ext n
  have hmul_X : PowerSeries.X * chenLiuSeriesDeriv q (f * g) =
      PowerSeries.X *
        (chenLiuSeriesDeriv q f * g + PowerSeries.rescale q f * chenLiuSeriesDeriv q g) := by
    calc
      PowerSeries.X * chenLiuSeriesDeriv q (f * g)
          = f * g - PowerSeries.rescale q (f * g) := X_mul_chenLiuSeriesDeriv q (f * g)
      _ = (f - PowerSeries.rescale q f) * g +
            PowerSeries.rescale q f * (g - PowerSeries.rescale q g) := by
            rw [map_mul]; ring
      _ = PowerSeries.X *
            (chenLiuSeriesDeriv q f * g + PowerSeries.rescale q f * chenLiuSeriesDeriv q g) := by
            rw [← X_mul_chenLiuSeriesDeriv q f, ← X_mul_chenLiuSeriesDeriv q g]; ring
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hmul_X

/-- Symmetric companion product rule $D_q(f \cdot g) = f \cdot D_q(g) + D_q(f) \cdot g(q X)$ on
$R\llbracket X \rrbracket$. -/
theorem chenLiuSeriesDeriv_mul' (q : R) (f g : R⟦X⟧) :
    chenLiuSeriesDeriv q (f * g) =
      f * chenLiuSeriesDeriv q g + chenLiuSeriesDeriv q f * PowerSeries.rescale q g := by
  rw [mul_comm f g, chenLiuSeriesDeriv_mul]
  ring

/-- Coefficient of an iterated Chen--Liu derivative on $R\llbracket X \rrbracket$:
$((D_q)^k f)_n = \binom{n+k}{k}_q (q; q)_k f_{n+k}$. -/
@[simp, grind =]
theorem coeff_iterate_chenLiuSeriesDeriv (q : R) (k : ℕ) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n ((chenLiuSeriesDeriv q)^[k] f) =
      QAnalogue.qBinom q (n + k) k * TauCeti.qPochhammer q q k * PowerSeries.coeff (n + k) f := by
  induction k generalizing f n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_chenLiuSeriesDeriv, ih, qBinom_add_mul_qPochhammer,
      qBinom_add_mul_qPochhammer, show n + (k + 1) = n + 1 + k by omega,
      TauCeti.qPochhammer_succ' (q ^ (n + 1)) q k, pow_succ q (n + 1)]
    ring

/-- Iterated Chen--Liu derivative of a formal monomial $X^m$ in $R\llbracket X \rrbracket$:
$(D_q)^k(X^m) = \binom{m}{k}_q (q; q)_k X^{m - k}$. -/
@[simp, grind =]
theorem iterate_chenLiuSeriesDeriv_X_pow (q : R) (k m : ℕ) :
    (chenLiuSeriesDeriv q)^[k] (PowerSeries.X ^ m) =
      PowerSeries.C (QAnalogue.qBinom q m k * TauCeti.qPochhammer q q k) *
        PowerSeries.X ^ (m - k) := by
  ext n
  rw [coeff_iterate_chenLiuSeriesDeriv, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]
  by_cases hkm : k ≤ m
  · by_cases hnm : n + k = m
    · subst hnm; simp
    · have hn : n ≠ m - k := by omega
      simp [hnm, hn]
  · have hlt : m < n + k := by omega
    have hlt' : m < k := by omega
    have hne : n + k ≠ m := ne_of_gt hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero,
      QAnalogue.qBinom_eq_zero_of_lt q hlt', zero_mul, zero_mul]

/-- Exact iterated $q$-Leibniz rule for `chenLiuSeriesDeriv` on $R\llbracket X \rrbracket$:
$(D_q)^n(f \cdot g) = \sum_{k=0}^n \binom{n}{k}_q ((D_q)^k f) \cdot ((D_q)^{n-k} g)(q^k X)$. -/
theorem iterate_chenLiuSeriesDeriv_mul (q : R) (n : ℕ) (f g : R⟦X⟧) :
    (chenLiuSeriesDeriv q)^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((chenLiuSeriesDeriv q)^[k] f) *
            PowerSeries.rescale (q ^ k) ((chenLiuSeriesDeriv q)^[n - k] g)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        chenLiuSeriesDeriv q (QAnalogue.qBinom q n k •
          (((chenLiuSeriesDeriv q)^[k] f) *
            PowerSeries.rescale (q ^ k) ((chenLiuSeriesDeriv q)^[n - k] g))) =
        (q ^ k * QAnalogue.qBinom q n k) •
          (((chenLiuSeriesDeriv q)^[k] f) *
            PowerSeries.rescale (q ^ k) ((chenLiuSeriesDeriv q)^[n + 1 - k] g)) +
        QAnalogue.qBinom q n k •
          (((chenLiuSeriesDeriv q)^[k + 1] f) *
            PowerSeries.rescale (q ^ (k + 1)) ((chenLiuSeriesDeriv q)^[n - k] g)) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : (n - k).succ = n + 1 - k := by omega
      have hsub2 : k.succ = k + 1 := rfl
      have hresc : ∀ h : R⟦X⟧,
          PowerSeries.rescale q (PowerSeries.rescale (q ^ k) h) =
            PowerSeries.rescale (q ^ (k + 1)) h := fun h ↦ by
        ext m; simp [PowerSeries.coeff_rescale, pow_succ', mul_pow, mul_assoc]
      rw [map_smul, chenLiuSeriesDeriv_mul', chenLiuSeriesDeriv_rescale,
        ← Function.iterate_succ_apply' (chenLiuSeriesDeriv q) k f,
        ← Function.iterate_succ_apply' (chenLiuSeriesDeriv q) (n - k) g,
        hsub1, hsub2, hresc, mul_smul_comm,
        smul_add, smul_smul, mul_comm (QAnalogue.qBinom q n k) (q ^ k)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1),
        (q ^ k * QAnalogue.qBinom q n k) •
          (((chenLiuSeriesDeriv q)^[k] f) *
            PowerSeries.rescale (q ^ k) ((chenLiuSeriesDeriv q)^[n + 1 - k] g))) =
        ∑ k ∈ Finset.range (n + 2),
        (q ^ k * QAnalogue.qBinom q n k) •
          (((chenLiuSeriesDeriv q)^[k] f) *
            PowerSeries.rescale (q ^ k) ((chenLiuSeriesDeriv q)^[n + 1 - k] g)) := by
      rw [Finset.sum_range_succ _ (n + 1), QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, zero_smul, add_zero]
    have h2 : (∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((chenLiuSeriesDeriv q)^[k + 1] f) *
            PowerSeries.rescale (q ^ (k + 1)) ((chenLiuSeriesDeriv q)^[n - k] g))) =
        ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k •
          (((chenLiuSeriesDeriv q)^[k + 1] f) *
            PowerSeries.rescale (q ^ (k + 1)) ((chenLiuSeriesDeriv q)^[n + 1 - (k + 1)] g)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [h1, h2, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, Nat.sub_zero, one_smul,
      Nat.succ_sub_succ_eq_sub]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, QAnalogue.qBinom_succ_succ]

section PiTopology

open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace R] [ContinuousMul R]

/-- Continuity of `chenLiuSeriesDeriv` in the product (formal coefficientwise) topology on
$R\llbracket X \rrbracket$. -/
theorem continuous_chenLiuSeriesDeriv (q : R) :
    Continuous (chenLiuSeriesDeriv q : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simpa only [coeff_chenLiuSeriesDeriv] using
    tendsto_const_nhds.mul ((PowerSeries.WithPiTopology.continuous_coeff R (d + 1)).tendsto f)

/-- Termwise Chen--Liu differentiation of a summable family in $R\llbracket X \rrbracket$ equipped
with `PowerSeries.WithPiTopology`. -/
theorem chenLiuSeriesDeriv_tsum {ι : Type*} [T2Space R] (q : R)
    {g : ι → R⟦X⟧} (hg : Summable g) :
    chenLiuSeriesDeriv q (∑' i, g i) = ∑' i, chenLiuSeriesDeriv q (g i) := by
  have hhas : HasSum (fun i ↦ chenLiuSeriesDeriv q (g i)) (chenLiuSeriesDeriv q (∑' i, g i)) := by
    rw [HasSum]
    have hcomp := ((continuous_chenLiuSeriesDeriv q).tendsto (∑' i, g i)).comp hg.hasSum
    exact hcomp.congr fun s ↦ map_sum (chenLiuSeriesDeriv q) g s
  exact hhas.tsum_eq.symm

end PiTopology

end PowerSeriesOperator

/-! ### Scalar Chen--Liu operator on `𝕜 → 𝕜` -/

section ScalarOperator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The factor-free Chen--Liu $q$-differential operator on scalar functions $f : \mathbb{k} \to
\mathbb{k}$, given by $(D_q f)(x) = (f(x) - f(q x)) / x$ for $x \ne 0$ and
$(D_q f)(0) = (1 - q) f'(0)$ at $x = 0$. -/
noncomputable def chenLiuDeriv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  by classical exact if x = 0 then (1 - q) * deriv f 0 else (f x - f (q * x)) / x

theorem chenLiuDeriv_def (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenLiuDeriv q f x =
      (by classical exact if x = 0 then (1 - q) * deriv f 0 else (f x - f (q * x)) / x) :=
  rfl

theorem chenLiuDeriv_of_ne_zero {q : 𝕜} {f : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q f x = (f x - f (q * x)) / x := by
  classical simp [chenLiuDeriv_def, hx]

@[simp, grind =]
theorem chenLiuDeriv_zero (q : 𝕜) (f : 𝕜 → 𝕜) :
    chenLiuDeriv q f 0 = (1 - q) * deriv f 0 := by
  classical simp [chenLiuDeriv_def]

/-- Universal bridge `chenLiuDeriv q f x = (1 - q) * qDeriv q f x`, valid for every `q`, `f`, and
`x` (including $q = 1$ and $x = 0$). -/
theorem chenLiuDeriv_eq_one_sub_mul_qDeriv (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenLiuDeriv q f x = (1 - q) * qDeriv q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [chenLiuDeriv_of_ne_zero hx, qDeriv_of_ne_zero hx]
    by_cases hq : q = 1
    · subst hq; simp
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      field_simp [h1q, hx]

theorem chenLiuDeriv_eq_fun_one_sub_mul_qDeriv (q : 𝕜) (f : 𝕜 → 𝕜) :
    chenLiuDeriv q f = fun x ↦ (1 - q) * qDeriv q f x :=
  funext (chenLiuDeriv_eq_one_sub_mul_qDeriv q f)

/-- Unconditional shift identity $x \cdot (D_q f)(x) = f(x) - f(q x)$. -/
theorem mul_chenLiuDeriv_eq_sub (q : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    x * chenLiuDeriv q f x = f x - f (q * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [chenLiuDeriv_of_ne_zero hx, mul_div_cancel₀ _ hx]

@[simp, grind =]
theorem chenLiuDeriv_one_left (f : 𝕜 → 𝕜) (x : 𝕜) : chenLiuDeriv 1 f x = 0 := by
  rw [chenLiuDeriv_eq_one_sub_mul_qDeriv]; simp

@[simp]
theorem chenLiuDeriv_const (q c x : 𝕜) : chenLiuDeriv q (fun _ ↦ c) x = 0 := by
  rw [chenLiuDeriv_eq_one_sub_mul_qDeriv, qDeriv_const, mul_zero]

@[simp, grind =]
theorem chenLiuDeriv_id (q x : 𝕜) : chenLiuDeriv q id x = 1 - q := by
  by_cases hq : q = 1
  · subst hq; simp
  · rw [chenLiuDeriv_eq_one_sub_mul_qDeriv, qDeriv_id hq, mul_one]

/-- Additivity of `chenLiuDeriv` away from `0`. -/
theorem chenLiuDeriv_add_of_ne_zero (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q (fun t ↦ f t + g t) x = chenLiuDeriv q f x + chenLiuDeriv q g x := by
  simp only [chenLiuDeriv_of_ne_zero hx]; rw [← add_div]; congr 1; ring

/-- Everywhere additivity of `chenLiuDeriv` when `f` and `g` are differentiable at `0`. -/
theorem chenLiuDeriv_add (q : 𝕜) {f g : 𝕜 → 𝕜} (hf : DifferentiableAt 𝕜 f 0)
    (hg : DifferentiableAt 𝕜 g 0) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ f t + g t) x = chenLiuDeriv q f x + chenLiuDeriv q g x := by
  by_cases hx : x = 0
  · subst hx
    rw [chenLiuDeriv_zero, chenLiuDeriv_zero, chenLiuDeriv_zero]
    have hd : deriv (fun t ↦ f t + g t) 0 = deriv f 0 + deriv g 0 := deriv_add hf hg
    rw [hd, mul_add]
  · exact chenLiuDeriv_add_of_ne_zero q f g hx

/-- Left scalar linearity of `chenLiuDeriv` (valid everywhere, including $x = 0$). -/
theorem chenLiuDeriv_const_mul (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ c * f t) x = c * chenLiuDeriv q f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [chenLiuDeriv_zero]
    have hd : deriv (fun t ↦ c * f t) 0 = c * deriv f 0 := deriv_const_mul_field c
    rw [hd]; ring
  · simp only [chenLiuDeriv_of_ne_zero hx, ← mul_sub, mul_div_assoc']

/-- Right scalar linearity of `chenLiuDeriv` (valid everywhere, including $x = 0$). -/
theorem chenLiuDeriv_mul_const (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ f t * c) x = chenLiuDeriv q f x * c := by
  simp only [mul_comm _ c]; exact chenLiuDeriv_const_mul q c f x

/-- Iterated left scalar linearity of `chenLiuDeriv` (valid everywhere). -/
theorem iterate_chenLiuDeriv_const_mul (q c : 𝕜) (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun t ↦ c * f t) x = c * (chenLiuDeriv q)^[k] f x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    have hfun : chenLiuDeriv q (fun t ↦ c * f t) = fun t ↦ c * chenLiuDeriv q f t :=
      funext (chenLiuDeriv_const_mul q c f)
    rw [Function.iterate_succ_apply, hfun, ih, Function.iterate_succ_apply]

/-- Iterated Chen--Liu derivative of the identically zero function is `0`. -/
theorem iterate_chenLiuDeriv_zero_fun (q : 𝕜) (k : ℕ) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun _ : 𝕜 ↦ (0 : 𝕜)) x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hfun : chenLiuDeriv q (fun _ : 𝕜 ↦ (0 : 𝕜)) = fun _ : 𝕜 ↦ (0 : 𝕜) :=
      funext (chenLiuDeriv_const q 0)
    rw [Function.iterate_succ_apply, hfun, ih]

/-- Finite-sum linearity of `chenLiuDeriv` away from `0`. -/
theorem chenLiuDeriv_fun_sum_of_ne_zero {ι : Type*} (s : Finset ι) (q : 𝕜) (f : ι → 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, chenLiuDeriv q (f i) x := by
  simp only [chenLiuDeriv_of_ne_zero hx, ← Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Scaling rule $D_q(t \mapsto f(c t))(x) = c (D_q f)(c x)$ away from `0`. -/
theorem chenLiuDeriv_comp_mul_left_of_ne_zero (q c : 𝕜) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q (fun t ↦ f (c * t)) x = c * chenLiuDeriv q f (c * x) := by
  rw [chenLiuDeriv_eq_one_sub_mul_qDeriv, qDeriv_comp_mul_left q c f hx,
    chenLiuDeriv_eq_one_sub_mul_qDeriv]
  ring

/-- Everywhere scaling rule $D_q(t \mapsto f(c t))(x) = c (D_q f)(c x)$, valid unconditionally for
all $q, c, x \in \mathbb{k}$. -/
theorem chenLiuDeriv_comp_mul_left (q c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ f (c * t)) x = c * chenLiuDeriv q f (c * x) := by
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero, chenLiuDeriv_zero, chenLiuDeriv_zero]
    have hd : deriv (fun t ↦ f (c * t)) 0 = c * deriv f 0 := by
      simpa using deriv_comp_mul_left c f 0
    rw [hd]; ring
  · exact chenLiuDeriv_comp_mul_left_of_ne_zero q c f hx

/-- Iterated scaling rule $(D_q)^k(t \mapsto f(c t))(x) = c^k ((D_q)^k f)(c x)$, valid
unconditionally for all $q, c, x \in \mathbb{k}$ and $k \in \mathbb{N}$. -/
theorem iterate_chenLiuDeriv_comp_mul_left (q c : 𝕜) (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun t ↦ f (c * t)) x = c ^ k * (chenLiuDeriv q)^[k] f (c * x) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    have hfun : chenLiuDeriv q (fun t ↦ f (c * t)) = fun t ↦ c * chenLiuDeriv q f (c * t) :=
      funext (chenLiuDeriv_comp_mul_left q c f)
    rw [Function.iterate_succ_apply, hfun, iterate_chenLiuDeriv_const_mul, ih,
      Function.iterate_succ_apply, pow_succ']
    ring

/-- First asymmetric product rule $D_q(f g)(x) = (D_q f)(x) g(x) + f(q x) (D_q g)(x)$ for
$x \ne 0$. -/
theorem chenLiuDeriv_mul_of_ne_zero (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q (fun t ↦ f t * g t) x =
      chenLiuDeriv q f x * g x + f (q * x) * chenLiuDeriv q g x := by
  simp only [chenLiuDeriv_of_ne_zero hx]
  field_simp [hx]; ring

/-- Second asymmetric product rule $D_q(f g)(x) = f(x) (D_q g)(x) + (D_q f)(x) g(q x)$ for
$x \ne 0$. -/
theorem chenLiuDeriv_mul_of_ne_zero' (q : 𝕜) (f g : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    chenLiuDeriv q (fun t ↦ f t * g t) x =
      f x * chenLiuDeriv q g x + chenLiuDeriv q f x * g (q * x) := by
  simp only [chenLiuDeriv_of_ne_zero hx]
  field_simp [hx]; ring

/-- Local agreement of `chenLiuDeriv` on functions agreeing at `x` and `q * x` when $x \ne 0$. -/
theorem chenLiuDeriv_congr_of_ne_zero {q : 𝕜} {f g : 𝕜 → 𝕜} {x : 𝕜} (hx : x ≠ 0)
    (h1 : f x = g x) (h2 : f (q * x) = g (q * x)) :
    chenLiuDeriv q f x = chenLiuDeriv q g x := by
  rw [chenLiuDeriv_of_ne_zero hx, chenLiuDeriv_of_ne_zero hx, h1, h2]

/-- Polynomial evaluation compatibility: `chenLiuDeriv q (fun t ↦ p.eval t) x` agrees with
`(Polynomial.adaptedQDerivative q p).eval x` for every $q, x \in \mathbb{k}$ and
$p \in \mathbb{k}[X]$. -/
theorem chenLiuDeriv_eval_poly (q : 𝕜) (p : 𝕜[X]) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ p.eval t) x = (Polynomial.adaptedQDerivative q p).eval x := by
  by_cases hx : x = 0
  · subst hx
    rw [chenLiuDeriv_zero, Polynomial.eval_adaptedQDerivative_zero, p.deriv]
  · rw [chenLiuDeriv_of_ne_zero hx, ← Polynomial.eval_mul_adaptedQDerivative q p x,
      mul_div_cancel_left₀ _ hx]

/-- Iterated polynomial evaluation compatibility:
`(chenLiuDeriv q)^[k] (fun t ↦ p.eval t) x = ((Polynomial.adaptedQDerivative q)^[k] p).eval x` for
all $q, x \in \mathbb{k}$, $k \in \mathbb{N}$, and $p \in \mathbb{k}[X]$. -/
theorem iterate_chenLiuDeriv_eval_poly (q : 𝕜) (k : ℕ) (p : 𝕜[X]) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun t ↦ p.eval t) x =
      ((Polynomial.adaptedQDerivative q)^[k] p).eval x := by
  induction k generalizing p x with
  | zero => rfl
  | succ k ih =>
    have hfun : chenLiuDeriv q (fun t ↦ p.eval t) =
        fun t ↦ (Polynomial.adaptedQDerivative q p).eval t :=
      funext (chenLiuDeriv_eval_poly q p)
    rw [Function.iterate_succ_apply, hfun, ih, Function.iterate_succ_apply]

/-- Iterated Chen--Liu derivative of a scalar power $t \mapsto t^m$, valid unconditionally for all
$q, x \in \mathbb{k}$ and $k, m \in \mathbb{N}$:
$(D_q)^k(t \mapsto t^m)(x) = \binom{m}{k}_q (q; q)_k x^{m - k}$. -/
@[simp]
theorem iterate_chenLiuDeriv_pow (q : 𝕜) (k m : ℕ) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun t ↦ t ^ m) x =
      QAnalogue.qBinom q m k * TauCeti.qPochhammer q q k * x ^ (m - k) := by
  have h := iterate_chenLiuDeriv_eval_poly q k (Polynomial.X ^ m) x
  simpa [Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.iterate_adaptedQDerivative_X_pow] using h

/-- Power rule $D_q(t \mapsto t^m)(x) = (1 - q^m) x^{m - 1}$, valid unconditionally for all
$q, x \in \mathbb{k}$ and $m \in \mathbb{N}$. -/
theorem chenLiuDeriv_pow (q : 𝕜) (m : ℕ) (x : 𝕜) :
    chenLiuDeriv q (fun t ↦ t ^ m) x = (1 - q ^ m) * x ^ (m - 1) := by
  have h := chenLiuDeriv_eval_poly q (Polynomial.X ^ m) x
  simpa [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.adaptedQDerivative_X_pow] using h

/-- Exact iterated $q$-Leibniz rule for `chenLiuDeriv` away from `0` (with $(D_q)^{n-k} g$
evaluated at the shifted point $q^k x$ — note there is **no** extra $q^{k(n-k)}$ prefactor):
for $q \ne 0$ and $x \ne 0$,
$(D_q)^n(f g)(x) = \sum_{k=0}^n \binom{n}{k}_q (D_q^k f)(x) \cdot (D_q^{n-k} g)(q^k x)$. -/
theorem iterate_chenLiuDeriv_mul_of_ne_zero {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (f g : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    (chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k *
          (chenLiuDeriv q)^[k] f x * (chenLiuDeriv q)^[n - k] g (q ^ k * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hqx : q * x ≠ 0 := mul_ne_zero hq hx
    rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih hx, ih hqx]
    have hdiff :
        (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x *
              (chenLiuDeriv q)^[n - k] g (q ^ k * x)) -
          (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f (q * x) *
              (chenLiuDeriv q)^[n - k] g (q ^ k * (q * x))) =
        (∑ k ∈ Finset.range (n + 1),
            q ^ k * QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x *
              x * (chenLiuDeriv q)^[n + 1 - k] g (q ^ k * x)) +
        (∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n k * (x * (chenLiuDeriv q)^[k + 1] f x) *
              (chenLiuDeriv q)^[n - k] g (q ^ (k + 1) * x)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hshift_g :
          (chenLiuDeriv q)^[n - k] g (q ^ k * x) -
            (chenLiuDeriv q)^[n - k] g (q ^ k * (q * x)) =
          (q ^ k * x) * (chenLiuDeriv q)^[n + 1 - k] g (q ^ k * x) := by
        rw [show q ^ k * (q * x) = q * (q ^ k * x) by ring,
          show n + 1 - k = (n - k) + 1 by omega, Function.iterate_succ_apply',
          mul_chenLiuDeriv_eq_sub]
      have hshift_f :
          (chenLiuDeriv q)^[k] f x - (chenLiuDeriv q)^[k] f (q * x) =
            x * (chenLiuDeriv q)^[k + 1] f x := by
        rw [Function.iterate_succ_apply', mul_chenLiuDeriv_eq_sub]
      have hpow_x : q ^ k * (q * x) = q ^ (k + 1) * x := by rw [pow_succ]; ring
      calc
        QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x *
            (chenLiuDeriv q)^[n - k] g (q ^ k * x) -
          QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f (q * x) *
            (chenLiuDeriv q)^[n - k] g (q ^ k * (q * x))
            = QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x *
                ((chenLiuDeriv q)^[n - k] g (q ^ k * x) -
                  (chenLiuDeriv q)^[n - k] g (q ^ k * (q * x))) +
              QAnalogue.qBinom q n k *
                ((chenLiuDeriv q)^[k] f x - (chenLiuDeriv q)^[k] f (q * x)) *
                (chenLiuDeriv q)^[n - k] g (q ^ k * (q * x)) := by ring
        _ = _ := by rw [hshift_g, hshift_f, hpow_x]; ring
    rw [hdiff, add_div, Finset.sum_div, Finset.sum_div]
    have hdiv1 :
        (∑ k ∈ Finset.range (n + 1),
          q ^ k * QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x * x *
            (chenLiuDeriv q)^[n + 1 - k] g (q ^ k * x) / x) =
        ∑ k ∈ Finset.range (n + 2),
          q ^ k * QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k] f x *
            (chenLiuDeriv q)^[n + 1 - k] g (q ^ k * x) := by
      rw [Finset.sum_range_succ _ (n + 1), QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [hx]
    have hdiv2 :
        (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (x * (chenLiuDeriv q)^[k + 1] f x) *
            (chenLiuDeriv q)^[n - k] g (q ^ (k + 1) * x) / x) =
        ∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q n k * (chenLiuDeriv q)^[k + 1] f x *
            (chenLiuDeriv q)^[n + 1 - (k + 1)] g (q ^ (k + 1) * x) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
      field_simp [hx]
    rw [hdiv1, hdiv2, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QAnalogue.qBinom_succ_succ]
    ring

/-- Shifted-inside iterated $q$-Leibniz rule for `chenLiuDeriv` (differentiating the rescaled
function $t \mapsto g(q^k t)$ at $x$, which introduces the negative-exponent factor
$q^{-k(n-k)} = (q^{k(n-k)})^{-1}$): for $q \ne 0$ and $x \ne 0$,
$(D_q)^n(f g)(x) = \sum_{k=0}^n (q^{k(n-k)})^{-1} \binom{n}{k}_q (D_q^k f)(x)
\cdot D_q^{n-k}(t \mapsto g(q^k t))(x)$. -/
theorem iterate_chenLiuDeriv_mul_comp_of_ne_zero {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (f g : 𝕜 → 𝕜)
    {x : 𝕜} (hx : x ≠ 0) :
    (chenLiuDeriv q)^[n] (fun t ↦ f t * g t) x =
      ∑ k ∈ Finset.range (n + 1),
        (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k *
          (chenLiuDeriv q)^[k] f x *
          (chenLiuDeriv q)^[n - k] (fun t ↦ g (q ^ k * t)) x := by
  rw [iterate_chenLiuDeriv_mul_of_ne_zero hq n f g hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_chenLiuDeriv_comp_mul_left q (q ^ k) (n - k) g x, ← pow_mul]
  have hpow : q ^ (k * (n - k)) ≠ 0 := pow_ne_zero _ hq
  field_simp [hpow]

end ScalarOperator

/-! ### Power-series-on-a-disk differentiation and standard kernel formulas -/

section AnalyticKernels

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- If $f(t) = \sum_{m=0}^\infty c_m t^m$ converges absolutely on the open disk $\lVert t \rVert <
r$ ($r > 0$), then $f$ has classical derivative $c_1$ at $0$. -/
theorem hasDerivAt_zero_of_tsum_pow {c : ℕ → 𝕜} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, c m * t ^ m) :
    HasDerivAt f (c 1) 0 := by
  obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ := NormedField.exists_norm_lt 𝕜 hr
  set ρ : ℝ := ‖t₀‖
  have hsum_ρ : Summable fun m : ℕ ↦ ‖c m‖ * ρ ^ m := hsum t₀ ht₀_lt
  have htail_ρ : Summable fun m : ℕ ↦ ‖c (m + 2)‖ * ρ ^ m := by
    have hs2 : Summable fun m : ℕ ↦ ‖c (m + 2)‖ * ρ ^ (m + 2) :=
      (summable_nat_add_iff 2).mpr hsum_ρ
    refine (hs2.mul_right (ρ ^ 2)⁻¹).congr fun m ↦ ?_
    rw [pow_add]
    field_simp [pow_ne_zero 2 ht₀_pos.ne']
  set M : ℝ := ∑' m : ℕ, ‖c (m + 2)‖ * ρ ^ m
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ_pos : 0 < min ρ (ε / (M + 1)) := lt_min ht₀_pos (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min ρ (ε / (M + 1)), hδ_pos, fun {t} ht ↦ ?_⟩
  rw [dist_zero_right] at ht
  have ht_ρ : ‖t‖ < ρ := ht.trans_le (min_le_left _ _)
  have ht_r : ‖t‖ < r := ht_ρ.trans ht₀_lt
  have ht_ε : ‖t‖ ≤ ε / (M + 1) := ht.le.trans (min_le_right _ _)
  have hf0 : f 0 = c 0 := by
    rw [hf 0 (by simpa using hr), tsum_eq_single 0]
    · simp
    · intro m hm; rw [zero_pow hm, mul_zero]
  have hst : Summable fun m : ℕ ↦ c m * t ^ m :=
    Summable.of_norm ((hsum t ht_r).congr fun m ↦ by rw [norm_mul, norm_pow])
  have hst1 : Summable fun m : ℕ ↦ c (m + 1) * t ^ (m + 1) :=
    (summable_nat_add_iff 1).mpr hst
  have hdecomp : f t = c 0 + c 1 * t + t ^ 2 * ∑' m : ℕ, c (m + 2) * t ^ m := by
    rw [hf t ht_r, hst.tsum_eq_zero_add, hst1.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, zero_add, pow_one]
    rw [← tsum_mul_left, add_assoc]
    congr 2
    refine tsum_congr fun m ↦ ?_
    rw [pow_add t m 2]; ring
  have hsub : f (0 + t) - f 0 - t • c 1 = t ^ 2 * ∑' m : ℕ, c (m + 2) * t ^ m := by
    rw [zero_add, hf0, smul_eq_mul, hdecomp]; ring
  have hle_term : ∀ m : ℕ, ‖c (m + 2) * t ^ m‖ ≤ ‖c (m + 2)‖ * ρ ^ m := fun m ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_ρ.le m) (norm_nonneg _)
  have hnorm_tail : Summable fun m : ℕ ↦ ‖c (m + 2) * t ^ m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term htail_ρ
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun m ↦ by positivity
  have htail_le : ‖∑' m : ℕ, c (m + 2) * t ^ m‖ ≤ M :=
    (norm_tsum_le_tsum_norm hnorm_tail).trans (hnorm_tail.tsum_le_tsum hle_term htail_ρ)
  rw [hsub, norm_mul, norm_pow, sq]
  calc
    ‖t‖ * ‖t‖ * ‖∑' m : ℕ, c (m + 2) * t ^ m‖
        ≤ ‖t‖ * ‖t‖ * M := by gcongr
    _ ≤ ‖t‖ * (ε / (M + 1)) * (M + 1) := by
        have h1 : ‖t‖ * ‖t‖ ≤ ‖t‖ * (ε / (M + 1)) :=
          mul_le_mul_of_nonneg_left ht_ε (norm_nonneg t)
        have h2 : M ≤ M + 1 := by linarith
        exact mul_le_mul h1 h2 hM_nonneg (by positivity)
    _ = ε * ‖t‖ := by
        have hM1 : M + 1 ≠ 0 := by positivity
        field_simp [hM1]

/-- Single-step termwise Chen--Liu differentiation of an absolutely convergent power series
$f(t) = \sum_{m=0}^\infty c_m t^m$ on the open disk $\lVert t \rVert < r$ when $\lVert q \rVert \le
1$ (valid at $t = 0$ as well as $t \ne 0$). -/
theorem chenLiuDeriv_of_tsum_pow {q : 𝕜} (hq : ‖q‖ ≤ 1) {c : ℕ → 𝕜} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, c m * t ^ m) :
    (∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖(1 - q ^ (m + 1)) * c (m + 1)‖ * ‖t‖ ^ m) ∧
    (∀ t : 𝕜, ‖t‖ < r →
      chenLiuDeriv q f t = ∑' m : ℕ, ((1 - q ^ (m + 1)) * c (m + 1)) * t ^ m) := by
  have hsum' : ∀ t : 𝕜, ‖t‖ < r →
      Summable fun m : ℕ ↦ ‖(1 - q ^ (m + 1)) * c (m + 1)‖ * ‖t‖ ^ m := by
    intro t ht
    have hshift : Summable fun m : ℕ ↦ ‖c (m + 1)‖ * ‖t‖ ^ m := by
      by_cases ht0 : t = 0
      · subst ht0
        refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
        rw [Finset.mem_singleton] at hm
        rw [norm_zero, zero_pow hm, mul_zero]
      · have hs1 : Summable fun m : ℕ ↦ ‖c (m + 1)‖ * ‖t‖ ^ (m + 1) :=
          (summable_nat_add_iff 1).mpr (hsum t ht)
        refine (hs1.mul_right ‖t‖⁻¹).congr fun m ↦ ?_
        rw [pow_succ]
        field_simp [norm_ne_zero_iff.mpr ht0]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hshift.mul_left 2)
    rw [norm_mul]
    have hpow1 : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
    have h1q : ‖1 - q ^ (m + 1)‖ ≤ 2 := by
      calc ‖1 - q ^ (m + 1)‖
          ≤ 1 + ‖q ^ (m + 1)‖ := by simpa using norm_sub_le (1 : 𝕜) (q ^ (m + 1))
        _ ≤ 1 + 1 := by rw [norm_pow]; linarith
        _ = 2 := by norm_num
    calc ‖1 - q ^ (m + 1)‖ * ‖c (m + 1)‖ * ‖t‖ ^ m
        ≤ 2 * ‖c (m + 1)‖ * ‖t‖ ^ m := by gcongr
      _ = 2 * (‖c (m + 1)‖ * ‖t‖ ^ m) := by ring
  refine ⟨hsum', fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    rw [chenLiuDeriv_zero, (hasDerivAt_zero_of_tsum_pow hr hsum hf).deriv, tsum_eq_single 0]
    · simp
    · intro m hm; rw [zero_pow hm, mul_zero]
  · have hqt : ‖q * t‖ < r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg t) hq).trans_lt ht
    have hst : Summable fun m : ℕ ↦ c m * t ^ m :=
      Summable.of_norm ((hsum t ht).congr fun m ↦ by rw [norm_mul, norm_pow])
    have hsqt : Summable fun m : ℕ ↦ c m * (q * t) ^ m :=
      Summable.of_norm ((hsum (q * t) hqt).congr fun m ↦ by rw [← norm_pow, ← norm_mul])
    rw [chenLiuDeriv_of_ne_zero ht0, hf t ht, hf (q * t) hqt, ← hst.tsum_sub hsqt,
      (hst.sub hsqt).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, sub_self, zero_add]
    have hfactor : (∑' m : ℕ, (c (m + 1) * t ^ (m + 1) - c (m + 1) * (q * t) ^ (m + 1))) =
        t * ∑' m : ℕ, ((1 - q ^ (m + 1)) * c (m + 1)) * t ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow, pow_succ' t m]
      ring
    rw [hfactor, mul_div_cancel_left₀ _ ht0]

/-- Iterated termwise Chen--Liu differentiation of an absolutely convergent power series
$f(t) = \sum_{m=0}^\infty c_m t^m$ on the open disk $\lVert t \rVert < r$ when
$\lVert q \rVert \le 1$: for every $k \in \mathbb{N}$ and $\lVert t \rVert < r$ (including $t = 0$),
$(D_q)^k f(t) = \sum_{m=0}^\infty \binom{m+k}{k}_q (q; q)_k c_{m+k} t^m$. -/
theorem iterate_chenLiuDeriv_of_hasSum_pow {q : 𝕜} (hq : ‖q‖ ≤ 1) {c : ℕ → 𝕜} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, c m * t ^ m) (k : ℕ) :
    (∀ t : 𝕜, ‖t‖ < r →
      Summable fun m : ℕ ↦
        ‖QAnalogue.qBinom q (m + k) k * TauCeti.qPochhammer q q k * c (m + k)‖ * ‖t‖ ^ m) ∧
    (∀ t : 𝕜, ‖t‖ < r →
      (chenLiuDeriv q)^[k] f t =
        ∑' m : ℕ,
          (QAnalogue.qBinom q (m + k) k * TauCeti.qPochhammer q q k * c (m + k)) * t ^ m) := by
  induction k with
  | zero =>
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa using hsum t ht
    · simpa using hf t ht
  | succ k ih =>
    obtain ⟨hsum_k, hf_k⟩ := ih
    obtain ⟨hsum_step, hf_step⟩ := chenLiuDeriv_of_tsum_pow hq hr hsum_k hf_k
    have hcoeff_eq : ∀ m : ℕ,
        (1 - q ^ (m + 1)) *
          (QAnalogue.qBinom q (m + 1 + k) k * TauCeti.qPochhammer q q k * c (m + 1 + k)) =
        QAnalogue.qBinom q (m + (k + 1)) (k + 1) *
          TauCeti.qPochhammer q q (k + 1) * c (m + (k + 1)) := fun m ↦ by
      rw [qBinom_add_mul_qPochhammer, qBinom_add_mul_qPochhammer,
        TauCeti.qPochhammer_succ' (q ^ (m + 1)) q k, pow_succ q (m + 1),
        show m + 1 + k = m + (k + 1) by omega]
      ring
    refine ⟨fun t ht ↦ (hsum_step t ht).congr fun m ↦ by rw [hcoeff_eq], fun t ht ↦ ?_⟩
    rw [Function.iterate_succ_apply', hf_step t ht]
    exact tsum_congr fun m ↦ by rw [hcoeff_eq]

/-- Value at $0$ of the $k$-th iterated Chen--Liu derivative of a power series
$f(t) = \sum_{m=0}^\infty c_m t^m$ convergent on $\lVert t \rVert < r$:
$(D_q)^k f(0) = (q; q)_k c_k$. -/
theorem iterate_chenLiuDeriv_zero_of_hasSum_pow {q : 𝕜} (hq : ‖q‖ ≤ 1) {c : ℕ → 𝕜} {r : ℝ}
    (hr : 0 < r) (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖c m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, c m * t ^ m) (k : ℕ) :
    (chenLiuDeriv q)^[k] f 0 = TauCeti.qPochhammer q q k * c k := by
  have h := (iterate_chenLiuDeriv_of_hasSum_pow hq hr hsum hf k).2 0 (by simpa using hr)
  rw [h, tsum_eq_single 0]
  · simp
  · intro m hm; rw [zero_pow hm, mul_zero]

/-- Single-step Chen--Liu derivative of $t \mapsto (a t; q)_\infty$ for $\lVert q \rVert < 1$,
valid for **every** $a, x \in \mathbb{k}$ (including $x = 0$ and $q = 0$):
$D_q(t \mapsto (a t; q)_\infty)(x) = -a (a q x; q)_\infty$. -/
theorem chenLiuDeriv_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (a x : 𝕜) :
    chenLiuDeriv q (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      -a * TauCeti.qPochhammerInf (a * (q * x)) q := by
  by_cases hx : x = 0
  · subst hx
    have hsum : ∀ t : 𝕜, ‖t‖ < 1 →
        Summable fun m : ℕ ↦
          ‖(-1 : 𝕜) ^ m * q ^ m.choose 2 * a ^ m / TauCeti.qPochhammer q q m‖ * ‖t‖ ^ m := by
      intro t _
      refine (summable_norm_euler_qPochhammerInf hq (a * t)).congr fun m ↦ ?_
      simp only [norm_div, norm_mul, norm_pow]
      ring
    have hf : ∀ t : 𝕜, ‖t‖ < 1 →
        TauCeti.qPochhammerInf (a * t) q =
          ∑' m : ℕ,
            ((-1 : 𝕜) ^ m * q ^ m.choose 2 * a ^ m / TauCeti.qPochhammer q q m) * t ^ m := by
      intro t _
      rw [← tsum_euler_qPochhammerInf hq (a * t)]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]; ring
    have h0 := iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le zero_lt_one hsum hf 1
    rw [Function.iterate_one] at h0
    rw [h0, mul_zero, mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one,
      mul_div_cancel₀ _ (qPochhammer_self_ne_zero_of_norm_lt_one hq 1)]
    simp
  · rw [chenLiuDeriv_eq_one_sub_mul_qDeriv, qDeriv_qPochhammerInf_linear hq a hx]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    field_simp [h1q]

/-- Iterated Chen--Liu derivative of Euler's infinite product $t \mapsto (a t; q)_\infty$ for
$\lVert q \rVert < 1$, valid for **every** $a, x \in \mathbb{k}$ and $k \in \mathbb{N}$ (including
$x = 0$ and $q = 0$):
$(D_q)^k(t \mapsto (a t; q)_\infty)(x) = (-a)^k q^{\binom{k}{2}} (a q^k x; q)_\infty$. -/
theorem iterate_chenLiuDeriv_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (k : ℕ) (x : 𝕜) :
    (chenLiuDeriv q)^[k] (fun t ↦ TauCeti.qPochhammerInf (a * t) q) x =
      (-a) ^ k * q ^ k.choose 2 * TauCeti.qPochhammerInf (a * q ^ k * x) q := by
  induction k generalizing a x with
  | zero => simp
  | succ k ih =>
    have hfun : chenLiuDeriv q (fun t ↦ TauCeti.qPochhammerInf (a * t) q) =
        fun t ↦ -a * TauCeti.qPochhammerInf ((a * q) * t) q := by
      ext t
      rw [chenLiuDeriv_qPochhammerInf hq a t, mul_assoc]
    rw [Function.iterate_succ_apply, hfun, iterate_chenLiuDeriv_const_mul, ih (a * q) x,
      choose_two_succ', pow_add q (k.choose 2) k, pow_succ' (-a) k,
      show -(a * q) = (-a) * q by ring, mul_pow,
      show a * q * q ^ k * x = a * q ^ (k + 1) * x by rw [pow_succ' q k]; ring]
    ring

private lemma iterate_chenLiuDeriv_inv_qPochhammerInf_zero {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜)
    (k : ℕ) :
    (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) 0 = a ^ k := by
  by_cases ha : a = 0
  · subst ha
    cases k with
    | zero => simp
    | succ k =>
      have hconst : (fun t : 𝕜 ↦ (TauCeti.qPochhammerInf ((0 : 𝕜) * t) q)⁻¹) = fun _ ↦ 1 := by
        ext t; simp
      have hzero : chenLiuDeriv q (fun _ : 𝕜 ↦ (1 : 𝕜)) = fun _ : 𝕜 ↦ (0 : 𝕜) :=
        funext (chenLiuDeriv_const q 1)
      rw [hconst, Function.iterate_succ_apply, hzero, iterate_chenLiuDeriv_zero_fun,
        zero_pow (Nat.succ_ne_zero k)]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hr : 0 < ‖a‖⁻¹ := inv_pos.mpr ha_pos
    have hnorm_lt : ∀ t : 𝕜, ‖t‖ < ‖a‖⁻¹ → ‖a * t‖ < 1 := fun t ht ↦ by
      rw [norm_mul]
      calc ‖a‖ * ‖t‖ < ‖a‖ * ‖a‖⁻¹ := mul_lt_mul_of_pos_left ht ha_pos
        _ = 1 := mul_inv_cancel₀ ha_pos.ne'
    have hsum : ∀ t : 𝕜, ‖t‖ < ‖a‖⁻¹ →
        Summable fun m : ℕ ↦ ‖a ^ m / TauCeti.qPochhammer q q m‖ * ‖t‖ ^ m := by
      intro t ht
      refine (summable_norm_qBinomial_term 0 hq (hnorm_lt t ht)).congr fun m ↦ ?_
      simp only [TauCeti.qPochhammer_zero_left, norm_mul, norm_div, norm_pow, norm_one]
      ring
    have hf : ∀ t : 𝕜, ‖t‖ < ‖a‖⁻¹ →
        (TauCeti.qPochhammerInf (a * t) q)⁻¹ =
          ∑' m : ℕ, (a ^ m / TauCeti.qPochhammer q q m) * t ^ m := by
      intro t ht
      have hts := tsum_inv_qPochhammer_mul_pow hq (hnorm_lt t ht)
      rw [one_div] at hts
      rw [← hts]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]; ring
    have h0 := iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hr hsum hf k
    rw [h0, mul_div_cancel₀ _ (qPochhammer_self_ne_zero_of_norm_lt_one hq k)]

/-- Iterated Chen--Liu derivative of Euler's $q$-exponential kernel
$t \mapsto (a t; q)_\infty^{-1}$ for $\lVert q \rVert < 1$, valid at every $x \in \mathbb{k}$ with
$(a x; q)_\infty \ne 0$ (including $x = 0$ and $q = 0$):
$(D_q)^k(t \mapsto (a t; q)_\infty^{-1})(x) = a^k (a x; q)_\infty^{-1}$. -/
theorem iterate_chenLiuDeriv_inv_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (k : ℕ) {x : 𝕜}
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
      a ^ k * (TauCeti.qPochhammerInf (a * x) q)⁻¹ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    by_cases hx : x = 0
    · subst hx
      simp [iterate_chenLiuDeriv_inv_qPochhammerInf_zero hq a (k + 1)]
    · have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (a * x)
      rw [show a * x * q = a * (q * x) by ring] at hshift
      have h1 : 1 - a * x ≠ 0 := left_ne_zero_of_mul (hshift ▸ hax)
      have hqx_ne : TauCeti.qPochhammerInf (a * (q * x)) q ≠ 0 :=
        right_ne_zero_of_mul (hshift ▸ hax)
      rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih hax, ih hqx_ne, hshift,
        pow_succ]
      field_simp [hx, h1, hqx_ne]
      ring

/-- Single-step Chen--Liu derivative of $t \mapsto (a t; q)_\infty^{-1}$ for $\lVert q \rVert < 1$,
valid at every $x \in \mathbb{k}$ with $(a x; q)_\infty \ne 0$:
$D_q(t \mapsto (a t; q)_\infty^{-1})(x) = a (a x; q)_\infty^{-1}$. -/
theorem chenLiuDeriv_inv_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) {x : 𝕜}
    (hax : TauCeti.qPochhammerInf (a * x) q ≠ 0) :
    chenLiuDeriv q (fun t ↦ (TauCeti.qPochhammerInf (a * t) q)⁻¹) x =
      a * (TauCeti.qPochhammerInf (a * x) q)⁻¹ := by
  simpa using iterate_chenLiuDeriv_inv_qPochhammerInf hq a 1 hax

private lemma iterate_chenLiuDeriv_inv_qPochhammer_succ_zero {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜)
    (m k : ℕ) :
    (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammer (c * t) q (m + 1))⁻¹) 0 =
      c ^ k * TauCeti.qPochhammer (q ^ (m + 1)) q k := by
  by_cases hc : c = 0
  · subst hc
    cases k with
    | zero => simp
    | succ k =>
      have hconst : (fun t : 𝕜 ↦ (TauCeti.qPochhammer ((0 : 𝕜) * t) q (m + 1))⁻¹) = fun _ ↦ 1 := by
        ext t; simp
      have hzero : chenLiuDeriv q (fun _ : 𝕜 ↦ (1 : 𝕜)) = fun _ : 𝕜 ↦ (0 : 𝕜) :=
        funext (chenLiuDeriv_const q 1)
      rw [hconst, Function.iterate_succ_apply, hzero, iterate_chenLiuDeriv_zero_fun,
        zero_pow (Nat.succ_ne_zero k), zero_mul]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hr : 0 < ‖c‖⁻¹ := inv_pos.mpr hc_pos
    have hnorm_lt : ∀ t : 𝕜, ‖t‖ < ‖c‖⁻¹ → ‖c * t‖ < 1 := fun t ht ↦ by
      rw [norm_mul]
      calc ‖c‖ * ‖t‖ < ‖c‖ * ‖c‖⁻¹ := mul_lt_mul_of_pos_left ht hc_pos
        _ = 1 := mul_inv_cancel₀ hc_pos.ne'
    have hsum : ∀ t : 𝕜, ‖t‖ < ‖c‖⁻¹ →
        Summable fun j : ℕ ↦
          ‖TauCeti.qPochhammer (q ^ (m + 1)) q j / TauCeti.qPochhammer q q j * c ^ j‖ *
            ‖t‖ ^ j := by
      intro t ht
      refine (summable_norm_qBinomial_term (q ^ (m + 1)) hq (hnorm_lt t ht)).congr fun j ↦ ?_
      simp only [norm_mul, norm_pow]
      ring
    have hf : ∀ t : 𝕜, ‖t‖ < ‖c‖⁻¹ →
        (TauCeti.qPochhammer (c * t) q (m + 1))⁻¹ =
          ∑' j : ℕ,
            (TauCeti.qPochhammer (q ^ (m + 1)) q j / TauCeti.qPochhammer q q j * c ^ j) *
              t ^ j := by
      intro t ht
      have hts := tsum_qBinomial_pow (m + 1) hq (hnorm_lt t ht)
      rw [one_div] at hts
      rw [← hts]
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow]; ring
    have h0 := iterate_chenLiuDeriv_zero_of_hasSum_pow hq.le hr hsum hf k
    rw [h0]
    have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    field_simp [hqk]

/-- Iterated Chen--Liu derivative of the reciprocal finite $q$-Pochhammer kernel
$t \mapsto (c t; q)_{m+1}^{-1}$ for $\lVert q \rVert < 1$, valid at every $x \in \mathbb{k}$ with
$(c x; q)_{m+k+1} \ne 0$ (including $x = 0$, $q = 0$, and arbitrary $\lVert c x \rVert$ away from
poles):
$(D_q)^k(t \mapsto (c t; q)_{m+1}^{-1})(x) = \frac{c^k (q^{m+1}; q)_k}{(c x; q)_{m+k+1}}$. -/
theorem iterate_chenLiuDeriv_inv_qPochhammer_succ {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) (m k : ℕ)
    {x : 𝕜} (hcx : TauCeti.qPochhammer (c * x) q (m + k + 1) ≠ 0) :
    (chenLiuDeriv q)^[k] (fun t ↦ (TauCeti.qPochhammer (c * t) q (m + 1))⁻¹) x =
      c ^ k * TauCeti.qPochhammer (q ^ (m + 1)) q k /
        TauCeti.qPochhammer (c * x) q (m + k + 1) := by
  induction k generalizing x with
  | zero =>
    simp [one_div]
  | succ k ih =>
    by_cases hx : x = 0
    · subst hx
      simp [iterate_chenLiuDeriv_inv_qPochhammer_succ_zero hq c m (k + 1)]
    · rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by omega] at hcx ⊢
      have hsr := TauCeti.qPochhammer_succ (c * x) q (m + k + 1)
      have hsl := TauCeti.qPochhammer_succ' (c * x) q (m + k + 1)
      rw [show c * x * q = c * (q * x) by ring] at hsl
      have hcx_prev : TauCeti.qPochhammer (c * x) q (m + k + 1) ≠ 0 :=
        left_ne_zero_of_mul (hsr ▸ hcx)
      have h1cx_top : 1 - c * x * q ^ (m + k + 1) ≠ 0 :=
        right_ne_zero_of_mul (hsr ▸ hcx)
      have hqx_prev : TauCeti.qPochhammer (c * (q * x)) q (m + k + 1) ≠ 0 :=
        right_ne_zero_of_mul (hsl ▸ hcx)
      rw [Function.iterate_succ_apply', chenLiuDeriv_of_ne_zero hx, ih hcx_prev, ih hqx_prev]
      have hdiff_denom :
          TauCeti.qPochhammer (c * (q * x)) q (m + k + 1) -
            TauCeti.qPochhammer (c * x) q (m + k + 1) =
          c * x * (1 - q ^ (m + k + 1)) * TauCeti.qPochhammer (c * (q * x)) q (m + k) := by
        have h := qPochhammer_sub_mul_succ (c * x) q (m + k)
        rw [show c * x * q = c * (q * x) by ring] at h
        linear_combination -h
      have hqm_split :
          TauCeti.qPochhammer (c * (q * x)) q (m + k + 1) =
            TauCeti.qPochhammer (c * (q * x)) q (m + k) * (1 - c * x * q ^ (m + k + 1)) := by
        rw [TauCeti.qPochhammer_succ, show c * (q * x) * q ^ (m + k) = c * x * q ^ (m + k + 1) by
          rw [pow_succ' q (m + k)]; ring]
      have hqm_ne : TauCeti.qPochhammer (c * (q * x)) q (m + k) ≠ 0 :=
        left_ne_zero_of_mul (hqm_split ▸ hqx_prev)
      have hnum_step :
          TauCeti.qPochhammer (q ^ (m + 1)) q (k + 1) =
            TauCeti.qPochhammer (q ^ (m + 1)) q k * (1 - q ^ (m + k + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_add, show m + 1 + k = m + k + 1 by omega]
      have hsub_frac : ∀ A D₁ D₂ : 𝕜, D₁ ≠ 0 → D₂ ≠ 0 →
          A / D₁ - A / D₂ = A * (D₂ - D₁) / (D₁ * D₂) := fun A D₁ D₂ hD₁ hD₂ ↦ by
        field_simp [hD₁, hD₂]
      rw [hsub_frac _ _ _ hcx_prev hqx_prev, hdiff_denom, hqm_split, hsr, hnum_step, pow_succ c k]
      set P := TauCeti.qPochhammer (c * x) q (m + k + 1)
      set Q := TauCeti.qPochhammer (c * (q * x)) q (m + k)
      set F := 1 - c * x * q ^ (m + k + 1)
      field_simp [hx, hcx_prev, hqm_ne, h1cx_top]

/-- Iterated Chen--Liu derivative of the geometric kernel $t \mapsto (1 - c t)^{-1}$ for
$\lVert q \rVert < 1$, valid at every $x \in \mathbb{k}$ with $(c x; q)_{k+1} \ne 0$ (including
$x = 0$ and $q = 0$):
$(D_q)^k(t \mapsto (1 - c t)^{-1})(x) = \frac{c^k (q; q)_k}{(c x; q)_{k+1}}$. -/
theorem iterate_chenLiuDeriv_inv_one_sub_mul {q : 𝕜} (hq : ‖q‖ < 1) (c : 𝕜) (k : ℕ) {x : 𝕜}
    (hcx : TauCeti.qPochhammer (c * x) q (k + 1) ≠ 0) :
    (chenLiuDeriv q)^[k] (fun t ↦ (1 - c * t)⁻¹) x =
      c ^ k * TauCeti.qPochhammer q q k / TauCeti.qPochhammer (c * x) q (k + 1) := by
  have h := iterate_chenLiuDeriv_inv_qPochhammer_succ hq c 0 k (by simpa using hcx)
  simpa [TauCeti.qPochhammer_one] using h

end AnalyticKernels

end QCalculus

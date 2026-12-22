module

public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Higher-Order Bernoulli Bridges: Falling Factorials, Milne-Thomson Recurrence, and Stirling Sums

This module establishes algebraic and formal generating-series bridges connecting falling
factorials, higher-order Bernoulli (Nörlund) polynomials $B_k^{(n)}(X)$ and numbers $B_k^{(n)}$,
and signed Stirling numbers of the first kind $s(k, j)$ over arbitrary commutative
$\mathbb{Q}$-algebras $R$:

1. **Falling-factorial bridge**: $(x)_k = B_k^{(k+1)}(x + 1)$ for all $k \in \mathbb{N}$ and
   $x \in R$, together with the polynomial identity $X^{\underline{k}} = B_k^{(k+1)}(X + 1)$ in
   $\mathbb{Q}[X]$.
2. **Milne-Thomson order-increment recurrence**: for all integers $n \ge 1$ and $k \ge 1$,
   $$B_k^{(n+1)}(X) = \left(1 - \frac{k}{n}\right) B_k^{(n)}(X)
     + k\left(\frac{X}{n} - 1\right) B_{k-1}^{(n)}(X)$$
   in $\mathbb{Q}[X]$ and under evaluation at any $x \in R$.
3. **Lagrange–Bürmann Stirling–Bernoulli identities**: for $1 \le j \le k$,
   $$s(k, j) = \binom{k}{j} \frac{j}{k} B_{k-j}^{(k)},$$
   and for $k \ge 1$,
   $$(x)_k = \sum_{j=0}^k \binom{k}{j} \frac{j}{k} B_{k-j}^{(k)} x^j.$$

## Main declarations

- `Polynomial.descPochhammer_eq_higherOrderBernoulli_comp`,
  `Polynomial.descPochhammer_eval_eq_higherOrderBernoulli`: polynomial and $R$-algebra
  falling-factorial representation $(x)_k = B_k^{(k+1)}(x + 1)$.
- `Polynomial.higherOrderBernoulli_succ_order`, `Polynomial.aeval_higherOrderBernoulli_succ_order`:
  Milne-Thomson order-increment recurrence for higher-order Bernoulli polynomials.
- `Nat.signedStirlingFirst_eq_choose_mul_higherOrderBernoulli`,
  `Polynomial.descPochhammer_eval_eq_sum_higherOrderBernoulli`: Lagrange–Bürmann
  Stirling–Bernoulli closed form and falling-factorial expansion.
- `Polynomial.exists_bernoulliBridge_witness`: non-vacuity witness on $\mathbb{Q}$ and $k \ge 1$
  guard sharpness witness at $k = 0$.

## References

* Lahcen Oussi, *New type degenerate Simsek numbers and related aspects*, arXiv:2508.11720
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### 1. Falling-factorial bridge via higher-order Bernoulli polynomials -/

section FallingFactorialBridge

open scoped Polynomial PowerSeries

/-- Falling-factorial polynomial identity in $\mathbb{Q}[X]$:
$X^{\underline{k}} = B_k^{(k + 1)}(X + 1)$ for all $k \in \mathbb{N}$. -/
theorem Polynomial.descPochhammer_eq_higherOrderBernoulli_comp (k : ℕ) :
    descPochhammer ℚ k =
      (Polynomial.higherOrderBernoulli (k + 1) k).comp (Polynomial.X + 1) := by
  apply Polynomial.funext
  intro q
  have hbin : (k.factorial : ℚ) * PowerSeries.coeff k (PowerSeries.binomialSeries ℚ q) =
      (descPochhammer ℚ k).eval q :=
    PowerSeries.factorial_mul_coeff_binomialSeries q k
  have hber := PowerSeries.factorial_smul_coeff_logOverX_pow_mul_binomialSeries 0 k q
  simp only [pow_zero, one_mul, add_zero, smul_eq_mul, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id] at hber
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, ← hber,
    hbin]

/-- Falling-factorial evaluation via higher-order Bernoulli polynomials over any commutative
$\mathbb{Q}$-algebra $R$: $(x)_k = B_k^{(k + 1)}(x + 1)$ for all $k \in \mathbb{N}$ and
$x \in R$. -/
theorem Polynomial.descPochhammer_eval_eq_higherOrderBernoulli {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) (x : R) :
    (descPochhammer R k).eval x =
      Polynomial.aeval (x + 1) (Polynomial.higherOrderBernoulli (k + 1) k) := by
  have hmap : Polynomial.map (algebraMap ℚ R) (descPochhammer ℚ k) = descPochhammer R k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]
  have hcomp := congrArg (Polynomial.aeval x)
    (Polynomial.descPochhammer_eq_higherOrderBernoulli_comp k)
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_X, map_one] at hcomp
  exact hcomp

end FallingFactorialBridge

/-! ### 2. Milne-Thomson order-increment recurrence -/

section MilneThomsonRecurrence

open scoped Polynomial PowerSeries

private lemma X_mul_derivative_bernoulliPowerSeries_pow (n : ℕ) :
    PowerSeries.X * d⁄dX (bernoulliPowerSeries ℚ ^ n) =
      PowerSeries.C (n : ℚ) * bernoulliPowerSeries ℚ ^ n -
        PowerSeries.C (n : ℚ) * bernoulliPowerSeries ℚ ^ (n + 1) * PowerSeries.exp ℚ := by
  let G : ℚ⟦X⟧ := bernoulliPowerSeries ℚ
  let E : ℚ⟦X⟧ := PowerSeries.exp ℚ
  have h1 : G * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hderiv := congrArg (PowerSeries.derivative (R := ℚ)) h1
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    sub_zero, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at hderiv
  have hG : PowerSeries.X * d⁄dX G + G ^ 2 * E = G := by
    linear_combination G * hderiv - d⁄dX G * h1
  cases n with
  | zero => simp
  | succ m =>
    have hpow_deriv : d⁄dX (G ^ (m + 1)) = ((m + 1 : ℕ) : ℚ⟦X⟧) * G ^ m * d⁄dX G := by
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
    have hp1 : G ^ m * G = G ^ (m + 1) := (pow_succ G m).symm
    have hp2 : G ^ m * G ^ 2 = G ^ (m + 2) := (pow_add G m 2).symm
    have hC : ((m + 1 : ℕ) : ℚ⟦X⟧) = PowerSeries.C ((m + 1 : ℕ) : ℚ) := by
      rw [← map_natCast PowerSeries.C]
    calc
      PowerSeries.X * d⁄dX (G ^ (m + 1))
          = PowerSeries.C ((m + 1 : ℕ) : ℚ) * G ^ m * (PowerSeries.X * d⁄dX G) := by
            rw [hpow_deriv, ← hC]; ring
      _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * G ^ m * (G - G ^ 2 * E) := by
            rw [← eq_sub_of_add_eq hG]
      _ = PowerSeries.C ((m + 1 : ℕ) : ℚ) * G ^ (m + 1) -
            PowerSeries.C ((m + 1 : ℕ) : ℚ) * G ^ (m + 2) * E := by
            rw [mul_sub, mul_assoc _ (G ^ m) G, hp1]
            have hassoc : PowerSeries.C ((m + 1 : ℕ) : ℚ) * G ^ m * (G ^ 2 * E) =
                PowerSeries.C ((m + 1 : ℕ) : ℚ) * (G ^ m * G ^ 2) * E := by ring
            rw [hassoc, hp2]

private lemma derivative_rescale_exp (q : ℚ) :
    d⁄dX (PowerSeries.rescale q (PowerSeries.exp ℚ)) =
      PowerSeries.C q * PowerSeries.rescale q (PowerSeries.exp ℚ) := by
  ext m
  have hexp := congrArg (PowerSeries.coeff m) (PowerSeries.derivative_exp (A := ℚ))
  rw [PowerSeries.coeff_derivative] at hexp
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, pow_succ']
  linear_combination q ^ (m + 1) * hexp

private lemma C_natCast_mul_higherOrderBernoulliPoly_succ (n : ℕ) (q : ℚ) :
    PowerSeries.C (n : ℚ) * PowerSeries.higherOrderBernoulliPoly (n + 1) q =
      PowerSeries.C (n : ℚ) * PowerSeries.higherOrderBernoulliPoly n q -
        PowerSeries.X * d⁄dX (PowerSeries.higherOrderBernoulliPoly n q) +
        PowerSeries.C (q - (n : ℚ)) *
          (PowerSeries.X * PowerSeries.higherOrderBernoulliPoly n q) := by
  let G : ℚ⟦X⟧ := bernoulliPowerSeries ℚ
  let E : ℚ⟦X⟧ := PowerSeries.exp ℚ
  let Rq : ℚ⟦X⟧ := PowerSeries.rescale q E
  have h1 : G * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hHn : PowerSeries.higherOrderBernoulliPoly n q = G ^ n * Rq :=
    PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp n q
  have hHn1 : PowerSeries.higherOrderBernoulliPoly (n + 1) q = G ^ (n + 1) * Rq :=
    PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp (n + 1) q
  have hGpow := X_mul_derivative_bernoulliPowerSeries_pow n
  have hEres := derivative_rescale_exp q
  have hderiv : PowerSeries.X * d⁄dX (G ^ n * Rq) =
      PowerSeries.C q * (PowerSeries.X * (G ^ n * Rq)) +
        PowerSeries.C (n : ℚ) * (G ^ n * Rq) -
        PowerSeries.C (n : ℚ) * G ^ (n + 1) * E * Rq := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hEres]
    calc
      PowerSeries.X * (G ^ n * (PowerSeries.C q * Rq) + Rq * d⁄dX (G ^ n))
          = PowerSeries.C q * (PowerSeries.X * (G ^ n * Rq)) +
              Rq * (PowerSeries.X * d⁄dX (G ^ n)) := by ring
      _ = PowerSeries.C q * (PowerSeries.X * (G ^ n * Rq)) +
            Rq * (PowerSeries.C (n : ℚ) * G ^ n - PowerSeries.C (n : ℚ) * G ^ (n + 1) * E) := by
          rw [hGpow]
      _ = PowerSeries.C q * (PowerSeries.X * (G ^ n * Rq)) +
            PowerSeries.C (n : ℚ) * (G ^ n * Rq) -
            PowerSeries.C (n : ℚ) * G ^ (n + 1) * E * Rq := by ring
  have hshift : PowerSeries.C (n : ℚ) * (PowerSeries.X * (G ^ n * Rq)) =
      PowerSeries.C (n : ℚ) * G ^ (n + 1) * E * Rq -
        PowerSeries.C (n : ℚ) * (G ^ (n + 1) * Rq) := by
    calc
      PowerSeries.C (n : ℚ) * (PowerSeries.X * (G ^ n * Rq))
          = PowerSeries.C (n : ℚ) * (G * (E - 1)) * G ^ n * Rq := by rw [h1]; ring
      _ = PowerSeries.C (n : ℚ) * (G ^ n * G) * E * Rq -
            PowerSeries.C (n : ℚ) * (G ^ n * G) * Rq := by ring
      _ = PowerSeries.C (n : ℚ) * G ^ (n + 1) * E * Rq -
            PowerSeries.C (n : ℚ) * (G ^ (n + 1) * Rq) := by rw [← pow_succ G n]; ring
  rw [hHn, hHn1, map_sub]
  rw [pow_succ] at hderiv hshift ⊢
  linear_combination hderiv + hshift

private lemma eval_higherOrderBernoulli_succ_order (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (q : ℚ) :
    (Polynomial.higherOrderBernoulli (n + 1) k).eval q =
      (1 - (k : ℚ) / (n : ℚ)) * (Polynomial.higherOrderBernoulli n k).eval q +
        (k : ℚ) * (q / (n : ℚ) - 1) * (Polynomial.higherOrderBernoulli n (k - 1)).eval q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hc := congrArg (PowerSeries.coeff (m + 1)) (C_natCast_mul_higherOrderBernoulliPoly_succ n q)
  rw [map_add, map_sub, map_sub, ← map_sub PowerSeries.C] at hc
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative, PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hc
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac] at hc
  field_simp [hn0, hm0, hm1] at hc ⊢
  push_cast at hc ⊢
  linear_combination hc

private lemma polynomial_X_div_C_natCast {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X / Polynomial.C (n : ℚ) = Polynomial.C ((n : ℚ)⁻¹) * Polynomial.X := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : Polynomial.C (n : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hn0
  conv_rhs => rw [← mul_div_cancel_left₀ (Polynomial.C ((n : ℚ)⁻¹) * Polynomial.X) hC0]
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hn0, Polynomial.C_1, one_mul]

/-- Milne-Thomson's order-increment recurrence for higher-order Bernoulli polynomials in
$\mathbb{Q}[X]$: for all integers $n \ge 1$ and $k \ge 1$,
$B_k^{(n + 1)}(X) = \left(1 - \frac{k}{n}\right) B_k^{(n)}(X) +
k\left(\frac{X}{n} - 1\right) B_{k - 1}^{(n)}(X)$. -/
theorem Polynomial.higherOrderBernoulli_succ_order (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Polynomial.higherOrderBernoulli (n + 1) k =
      Polynomial.C (1 - (k : ℚ) / (n : ℚ)) * Polynomial.higherOrderBernoulli n k +
        Polynomial.C (k : ℚ) * (Polynomial.X / Polynomial.C (n : ℚ) - 1) *
          Polynomial.higherOrderBernoulli n (k - 1) := by
  rw [polynomial_X_div_C_natCast hn]
  apply Polynomial.funext
  intro q
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [eval_higherOrderBernoulli_succ_order n k hn hk q, inv_mul_eq_div]

/-- Milne-Thomson's order-increment recurrence evaluated at $x \in R$ in any commutative
$\mathbb{Q}$-algebra $R$ for $n \ge 1$ and $k \ge 1$. -/
theorem Polynomial.aeval_higherOrderBernoulli_succ_order {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (x : R) :
    Polynomial.aeval x (Polynomial.higherOrderBernoulli (n + 1) k) =
      algebraMap ℚ R (1 - (k : ℚ) / (n : ℚ)) *
          Polynomial.aeval x (Polynomial.higherOrderBernoulli n k) +
        (k : R) * (algebraMap ℚ R (n : ℚ)⁻¹ * x - 1) *
          Polynomial.aeval x (Polynomial.higherOrderBernoulli n (k - 1)) := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.higherOrderBernoulli_succ_order n k hn hk)
  rw [polynomial_X_div_C_natCast hn] at h
  simpa [map_add, map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    map_natCast] using h

end MilneThomsonRecurrence

/-! ### 3. Lagrange–Bürmann Stirling–Bernoulli identities -/

section LagrangeBurmannStirling

open scoped PowerSeries

private lemma subst_derivative_log_mul_exp :
    (d⁄dX (PowerSeries.log ℚ)).subst (PowerSeries.exp ℚ - 1) * PowerSeries.exp ℚ = 1 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
    PowerSeries.HasSubst.exp_sub_one
  have h := congrArg (PowerSeries.substAlgHom hsub)
    (PowerSeries.derivative_log_mul_one_add_X (A := ℚ))
  rw [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub,
    add_sub_cancel] at h
  exact h

/-- Lagrange–Bürmann closed-form representation of signed Stirling numbers of the first kind via
higher-order Bernoulli numbers: for all $1 \le j \le k$,
$s(k, j) = \binom{k}{j} \frac{j}{k} B_{k - j}^{(k)}$. -/
theorem Nat.signedStirlingFirst_eq_choose_mul_higherOrderBernoulli {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (Nat.signedStirlingFirst k j : ℚ) =
      (k.choose j : ℚ) * ((j : ℚ) / (k : ℚ)) * higherOrderBernoulli k (k - j) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hjk' : j' ≤ k' := Nat.succ_le_succ_iff.mp hjk
  let F : ℚ⟦X⟧ := PowerSeries.log ℚ ^ j' * d⁄dX (PowerSeries.log ℚ)
  have hlog := congrArg (PowerSeries.coeff k' ∘ PowerSeries.derivative (R := ℚ))
    (PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow (R := ℚ) (j' + 1))
  dsimp only [Function.comp_apply] at hlog
  rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, Derivation.map_smul,
    ← map_natCast (PowerSeries.C (R := ℚ)), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_derivative, PowerSeries.coeff_stirlingFirstPow,
    smul_eq_mul] at hlog
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
    PowerSeries.HasSubst.exp_sub_one
  have hF_sub : F.subst (PowerSeries.exp ℚ - 1) * PowerSeries.exp ℚ *
      bernoulliPowerSeries ℚ ^ (k' + 1) =
      PowerSeries.X ^ j' * bernoulliPowerSeries ℚ ^ (k' + 1) := by
    dsimp only [F]
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
      PowerSeries.subst_log_exp_sub_one ℚ]
    calc
      PowerSeries.X ^ j' * (d⁄dX (PowerSeries.log ℚ)).subst (PowerSeries.exp ℚ - 1) *
          PowerSeries.exp ℚ * bernoulliPowerSeries ℚ ^ (k' + 1)
          = PowerSeries.X ^ j' *
              ((d⁄dX (PowerSeries.log ℚ)).subst (PowerSeries.exp ℚ - 1) * PowerSeries.exp ℚ) *
              bernoulliPowerSeries ℚ ^ (k' + 1) := by ring
      _ = PowerSeries.X ^ j' * bernoulliPowerSeries ℚ ^ (k' + 1) := by
          rw [subst_derivative_log_mul_exp, mul_one]
  have hF_coeff : PowerSeries.coeff k' F =
      higherOrderBernoulli (k' + 1) (k' - j') / ((k' - j').factorial : ℚ) := by
    rw [PowerSeries.coeff_eq_coeff_subst_exp_sub_one_mul F k', hF_sub,
      PowerSeries.coeff_X_pow_mul', ite_eq_left hjk', higherOrderBernoulli_div_factorial]
  change ((j' + 1 : ℕ) : ℚ) * PowerSeries.coeff k' F = _ at hlog
  rw [hF_coeff] at hlog
  have hch : ((k' + 1).choose (j' + 1) : ℚ) * ((j' + 1).factorial : ℚ) *
      ((k' - j').factorial : ℚ) = ((k' + 1).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjk
    rw [Nat.succ_sub_succ] at hnat
    exact_mod_cast hnat
  have hj1_ne : ((j' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j')
  have hk1_ne : ((k' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
  have hjf_ne : ((j' + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j' + 1))
  have hkjf_ne : ((k' - j').factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k' - j'))
  have hch_ne : ((k' + 1).choose (j' + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hjk))
  simp only [Nat.succ_eq_add_one, Algebra.algebraMap_self, RingHom.id_apply] at hlog ⊢
  rw [Nat.add_sub_add_right]
  rw [← hch] at hlog
  field_simp [hj1_ne, hk1_ne, hjf_ne, hkjf_ne, hch_ne] at hlog ⊢
  push_cast at hlog ⊢
  linear_combination -hlog

/-- Falling-factorial expansion in terms of higher-order Bernoulli numbers over any commutative
$\mathbb{Q}$-algebra $R$: for every $k \ge 1$ and $x \in R$,
$(x)_k = \sum_{j=0}^k \binom{k}{j} \frac{j}{k} B_{k - j}^{(k)} x^j$. -/
theorem Polynomial.descPochhammer_eval_eq_sum_higherOrderBernoulli {R : Type*} [CommRing R]
    [Algebra ℚ R] {k : ℕ} (hk : 1 ≤ k) (x : R) :
    (descPochhammer R k).eval x =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : R) *
          algebraMap ℚ R (((j : ℚ) / (k : ℚ)) * _root_.higherOrderBernoulli k (k - j)) * x ^ j := by
  rw [descPochhammer_eq_sum_signedStirlingFirst R k, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, zsmul_eq_mul]
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.signedStirlingFirst_succ_zero]
  · have hq := Nat.signedStirlingFirst_eq_choose_mul_higherOrderBernoulli hj1 hjk
    have hmap := congrArg (algebraMap ℚ R) hq
    simpa [map_mul, map_intCast, map_natCast, mul_assoc] using hmap

end LagrangeBurmannStirling

/-! ### 4. Non-vacuity and guard sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on $\mathbb{Q}$ and guard sharpness witness at $k = 0$ showing that the
hypothesis $1 \le k$ in `Polynomial.descPochhammer_eval_eq_sum_higherOrderBernoulli` is
necessary. -/
theorem Polynomial.exists_bernoulliBridge_witness :
    Nontrivial ℚ ∧
      (descPochhammer ℚ 3).eval (5 : ℚ) =
        Polynomial.eval 6 (Polynomial.higherOrderBernoulli 4 3) ∧
      (descPochhammer ℚ 0).eval (1 : ℚ) ≠
        ∑ j ∈ Finset.range 1,
          (Nat.choose 0 j : ℚ) * ((j : ℚ) / (0 : ℚ)) * _root_.higherOrderBernoulli 0 (0 - j) *
            (1 : ℚ) ^ j := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have h := Polynomial.descPochhammer_eval_eq_higherOrderBernoulli (R := ℚ) 3 (5 : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at h
    norm_num at h
    exact h
  · simp

end Witnesses

module

public import PaperLib.Analysis.QCalculus.Basic

/-!
# Complex $q$-Numbers, $q$-Binomial Theorem, and Basic Hypergeometric Convergence

Foundational Layer 3 development of $q$-binomial identities, complex-order $q$-Pochhammer symbols,
the analytic Cauchy--Heine $q$-binomial theorem, Euler's first $q$-exponential, shifted column
summation formulas, and convergence of Gasper--Rahman basic hypergeometric series ${}_r\phi_s$ on
top of `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QAnalogue.qInt`, `QAnalogue.qFactorial`,
`QAnalogue.qBinom`, and `QCalculus.basicHypergeom`:

1. **Complex $q$-numbers and complex-order $q$-Pochhammer symbols**: `qNumber`,
   `complexQPochhammer`, boundary and natural-number specialization lemmas, additive shift laws,
   and nonvanishing criteria on $\mathbb{C}$.
2. **Algebraic $q$-Pochhammer and Gaussian $q$-binomial identities**: inversion/reversal formulas
   for $(q^{-n}; q)_k$ and $(t q^{-k}; q)_k$ over arbitrary fields, even-index duplication
   identities over commutative rings and their complex square-root specializations, the contiguous
   difference $(a; q)_{k+1} - (a q; q)_{k+1} = -a (1 - q^{k+1}) (a q; q)_k$, and the quotient
   representation $\binom{n}{k}_q = (q; q)_n / ((q; q)_k (q; q)_{n - k})$.
3. **Analytic $q$-binomial theorem, Euler $q$-exponential, shifted columns, and ${}_r\phi_s$
   convergence**: over any complete normed field `𝕜`, the $q$-binomial theorem
   ${}_1\phi_0(a; -; q, z) = \sum_{k=0}^\infty \frac{(a; q)_k}{(q; q)_k} z^k =
   \frac{(a z; q)_\infty}{(z; q)_\infty}$ for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$,
   Euler's first $q$-exponential $\sum_{n=0}^\infty \frac{t^n}{(q; q)_n} = \frac{1}{(t; q)_\infty}$,
   shifted column sums $\sum_{n=0}^\infty \frac{(q; q)_{r + n}}{(q; q)_n} t^n =
   \frac{(q; q)_r}{(t; q)_{r + 1}}$, and absolute convergence of ${}_r\phi_s$ for $r \le s$ (entire
   in $z$) and $r = s + 1$ ($\lVert z \rVert < 1$).
4. **Non-vacuity and sharpness witnesses**: concrete evaluations of `qNumber` and
   `complexQPochhammer`, a convergent nonzero $q$-binomial witness, general divergence for
   $\lVert z \rVert \ge 1$ when $(a; q)_\infty \ne 0$, and concrete divergence at $z = 1$.

## Main declarations

* `QCalculus.qNumber`, `QCalculus.qNumber_zero`, `QCalculus.qNumber_one`,
  `QCalculus.qNumber_natCast`, `QCalculus.qFactorial_eq_prod_qNumber`.
* `QCalculus.complexQPochhammer`, `QCalculus.complexQPochhammer_zero`,
  `QCalculus.complexQPochhammer_natCast`, `QCalculus.complexQPochhammer_natCast_of_norm_lt_one`,
  `QCalculus.complexQPochhammer_add`, `QCalculus.complexQPochhammer_add_nat`,
  `QCalculus.complexQPochhammer_ne_zero`, `QCalculus.complexQPochhammer_ne_zero_of_norm_lt_one`.
* `QCalculus.qPochhammer_two_mul`, `QCalculus.qPochhammer_sq_sq`,
  `QCalculus.qPochhammer_two_mul_of_sq`, `QCalculus.qPochhammer_sub_mul_succ`,
  `QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer`, `QCalculus.qPochhammer_inv_pow_mul`,
  `QCalculus.qPochhammer_inv_pow_eq`, `QCalculus.qPochhammer_inv_pow_mul_pow_succ`,
  `QCalculus.qPochhammer_mul_inv_pow_eq`, `QCalculus.qBinom_eq_qPochhammer_div`,
  `QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one`, `QCalculus.qPochhammer_self_two_mul`,
  `QCalculus.qPochhammer_mul_two_mul`, `QCalculus.qPochhammer_cube_two_mul`,
  `QCalculus.qPochhammer_three_add_two_mul`.
* `QCalculus.norm_qPochhammer_le_exp`, `QCalculus.summable_norm_qBinomial_term`,
  `QCalculus.summable_qBinomial_term`, `QCalculus.hasSum_qBinomial`, `QCalculus.tsum_qBinomial`,
  `QCalculus.basicHypergeom_one_zero_eq_tsum`, `QCalculus.basicHypergeom_one_zero`,
  `QCalculus.hasSum_inv_qPochhammer_mul_pow`, `QCalculus.tsum_inv_qPochhammer_mul_pow`,
  `QCalculus.hasSum_qBinomial_pow`, `QCalculus.tsum_qBinomial_pow`,
  `QCalculus.hasSum_qPochhammer_add_div_self_mul_pow`,
  `QCalculus.tsum_qPochhammer_add_div_self_mul_pow`, `QCalculus.hasSum_qBinomial_cpow`,
  `QCalculus.tsum_qBinomial_cpow`, `QCalculus.summable_norm_basicHypergeomTerm_of_le`,
  `QCalculus.summable_basicHypergeomTerm_of_le`,
  `QCalculus.summable_norm_basicHypergeomTerm_of_eq_succ`,
  `QCalculus.summable_basicHypergeomTerm_of_eq_succ`,
  `QCalculus.not_summable_qBinomial_of_one_le_norm`.
* `QCalculus.qNumber_one_half_two`, `QCalculus.complexQPochhammer_one_half_two`,
  `QCalculus.hasSum_qBinomial_witness`, `QCalculus.not_summable_qBinomial_witness_at_one`,
  `QCalculus.not_summable_basicHypergeomTerm_witness_at_one`.
-/

@[expose] public section

namespace QCalculus

/-! ### Complex $q$-numbers and complex-order $q$-Pochhammer symbols -/

section ComplexQNumberAndQPochhammer

/-- The complex $q$-number $[a]_q = (1 - q^a) / (1 - q)$ for $q, a \in \mathbb{C}$. -/
noncomputable def qNumber (q a : ℂ) : ℂ := (1 - q ^ a) / (1 - q)

/-- Defining quotient formula for `QCalculus.qNumber`. -/
theorem qNumber_def (q a : ℂ) : qNumber q a = (1 - q ^ a) / (1 - q) := rfl

/-- At order $a = 0$, the complex $q$-number $[0]_q$ equals $0$. -/
@[simp, grind =]
theorem qNumber_zero (q : ℂ) : qNumber q 0 = 0 := by simp [qNumber_def]

/-- At order $a = 1$, the complex $q$-number $[1]_q$ equals $1$ whenever $q \ne 1$. -/
theorem qNumber_one {q : ℂ} (hq : q ≠ 1) : qNumber q 1 = 1 := by
  rw [qNumber_def, Complex.cpow_one, div_self (sub_ne_zero.mpr hq.symm)]

/-- At a natural number $n \in \mathbb{N}$, `QCalculus.qNumber q n` agrees with
`QAnalogue.qInt q n` whenever $q \ne 1$. -/
theorem qNumber_natCast {q : ℂ} (hq : q ≠ 1) (n : ℕ) :
    qNumber q (n : ℂ) = QAnalogue.qInt q n := by
  rw [qNumber_def, Complex.cpow_natCast, qInt_eq_one_sub_pow_div hq]

/-- Product representation $[n]_q! = \prod_{k = 1}^n [k]_q$ in terms of `QCalculus.qNumber`
whenever $q \ne 1$. -/
theorem qFactorial_eq_prod_qNumber {q : ℂ} (hq : q ≠ 1) (n : ℕ) :
    QAnalogue.qFactorial q n = ∏ k ∈ Finset.Icc 1 n, qNumber q (k : ℂ) := by
  rw [QAnalogue.qFactorial_eq_prod_Icc]
  exact Finset.prod_congr rfl fun k _ ↦ (qNumber_natCast hq k).symm

/-- The complex-order $q$-Pochhammer symbol
$(a; q)_\lambda = (a; q)_\infty / (a q^\lambda; q)_\infty$ for $a, q, \lambda \in \mathbb{C}$. -/
noncomputable def complexQPochhammer (a q lam : ℂ) : ℂ :=
  TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ lam) q

/-- Defining quotient formula for `QCalculus.complexQPochhammer`. -/
theorem complexQPochhammer_def (a q lam : ℂ) :
    complexQPochhammer a q lam =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ lam) q := rfl

/-- At base argument $a = 0$, the complex-order $q$-Pochhammer symbol $(0; q)_\lambda$ is $1$. -/
@[simp, grind =]
theorem complexQPochhammer_zero_left (q lam : ℂ) : complexQPochhammer 0 q lam = 1 := by
  simp [complexQPochhammer_def]

/-- At order $\lambda = 0$, $(a; q)_0 = 1$ whenever $(a; q)_\infty \ne 0$. -/
theorem complexQPochhammer_zero {a q : ℂ} (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    complexQPochhammer a q 0 = 1 := by
  rw [complexQPochhammer_def, Complex.cpow_zero, mul_one, div_self ha]

/-- At a natural number order $n \in \mathbb{N}$, `QCalculus.complexQPochhammer a q n` reduces to
the finite symbol `TauCeti.qPochhammer a q n` whenever $\lVert q \rVert < 1$ and
$(a q^n; q)_\infty \ne 0$. -/
theorem complexQPochhammer_natCast {a q : ℂ} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    complexQPochhammer a q (n : ℂ) = TauCeti.qPochhammer a q n := by
  rw [complexQPochhammer_def, Complex.cpow_natCast,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n, mul_div_cancel_right₀ _ hn]

/-- At a natural number order $n \in \mathbb{N}$, `QCalculus.complexQPochhammer a q n` agrees with
`TauCeti.qPochhammer a q n` whenever $\lVert a \rVert < 1$ and $\lVert q \rVert < 1$. -/
theorem complexQPochhammer_natCast_of_norm_lt_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (n : ℕ) : complexQPochhammer a q (n : ℂ) = TauCeti.qPochhammer a q n := by
  refine complexQPochhammer_natCast hq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha

/-- Complex-order addition law $(a; q)_{\lambda + \mu} = (a; q)_\lambda (a q^\lambda; q)_\mu$
for $q \ne 0$ and $(a q^\lambda; q)_\infty \ne 0$. -/
theorem complexQPochhammer_add {a q : ℂ} (hq0 : q ≠ 0) (lam μ : ℂ)
    (hlam : TauCeti.qPochhammerInf (a * q ^ lam) q ≠ 0) :
    complexQPochhammer a q (lam + μ) =
      complexQPochhammer a q lam * complexQPochhammer (a * q ^ lam) q μ := by
  rw [complexQPochhammer_def, complexQPochhammer_def, complexQPochhammer_def,
    Complex.cpow_add lam μ hq0, ← mul_assoc, div_mul_div_cancel₀ hlam]

/-- Natural-number shift law $(a; q)_{\lambda + n} = (a; q)_\lambda (a q^\lambda; q)_n$ for
$q \ne 0$, $\lVert q \rVert < 1$, and $(a q^\lambda; q)_\infty \ne 0$. -/
theorem complexQPochhammer_add_nat {a q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (lam : ℂ) (n : ℕ)
    (hlam : TauCeti.qPochhammerInf (a * q ^ lam) q ≠ 0) :
    complexQPochhammer a q (lam + n) =
      complexQPochhammer a q lam * TauCeti.qPochhammer (a * q ^ lam) q n := by
  have hn : TauCeti.qPochhammerInf (a * q ^ lam * q ^ n) q ≠ 0 := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * q ^ lam) n] at hlam
    exact right_ne_zero_of_mul hlam
  rw [complexQPochhammer_add hq0 lam (n : ℂ) hlam, complexQPochhammer_natCast hq hn]

/-- Nonvanishing of `QCalculus.complexQPochhammer a q lam` whenever both infinite factors are
nonzero. -/
theorem complexQPochhammer_ne_zero {a q lam : ℂ} (ha : TauCeti.qPochhammerInf a q ≠ 0)
    (hlam : TauCeti.qPochhammerInf (a * q ^ lam) q ≠ 0) :
    complexQPochhammer a q lam ≠ 0 := div_ne_zero ha hlam

/-- Nonvanishing of `QCalculus.complexQPochhammer a q lam` when $\lVert q \rVert < 1$,
$\lVert a \rVert < 1$, and $\lVert a q^\lambda \rVert < 1$. -/
theorem complexQPochhammer_ne_zero_of_norm_lt_one {a q lam : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hlam : ‖a * q ^ lam‖ < 1) : complexQPochhammer a q lam ≠ 0 :=
  complexQPochhammer_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hlam)

end ComplexQNumberAndQPochhammer

/-! ### Algebraic $q$-Pochhammer and Gaussian $q$-binomial identities -/

section AlgebraicCommRing

variable {R : Type*} [CommRing R]

/-- Even-index duplication identity $(a; q)_{2k} = (a; q^2)_k (a q; q^2)_k$ in any commutative
ring `R`. -/
theorem qPochhammer_two_mul (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (2 * k) =
      TauCeti.qPochhammer a (q ^ 2) k * TauCeti.qPochhammer (a * q) (q ^ 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ← pow_mul, pow_succ q (2 * k)]
    ring

/-- Square-argument base-squaring identity $(u^2; q^2)_k = (u; q)_k (-u; q)_k$ in any commutative
ring `R`. -/
theorem qPochhammer_sq_sq (u q : R) (k : ℕ) :
    TauCeti.qPochhammer (u ^ 2) (q ^ 2) k =
      TauCeti.qPochhammer u q k * TauCeti.qPochhammer (-u) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
      ← pow_mul, mul_comm 2 k, pow_mul]
    ring

/-- Four-factor duplication identity: if $u^2 = a$ and $v^2 = a q$ in a commutative ring `R`, then
$(a; q)_{2k} = (u; q)_k (-u; q)_k (v; q)_k (-v; q)_k$. -/
theorem qPochhammer_two_mul_of_sq {a q u v : R} (hu : u ^ 2 = a) (hv : v ^ 2 = a * q) (k : ℕ) :
    TauCeti.qPochhammer a q (2 * k) =
      TauCeti.qPochhammer u q k * TauCeti.qPochhammer (-u) q k *
        TauCeti.qPochhammer v q k * TauCeti.qPochhammer (-v) q k := by
  rw [qPochhammer_two_mul, ← hv, ← hu, qPochhammer_sq_sq, qPochhammer_sq_sq]
  ring

/-- Contiguous finite $q$-Pochhammer difference identity
$(a; q)_{k + 1} - (a q; q)_{k + 1} = -a (1 - q^{k + 1}) (a q; q)_k$ in any commutative ring `R`. -/
theorem qPochhammer_sub_mul_succ (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (k + 1) - TauCeti.qPochhammer (a * q) q (k + 1) =
      -a * (1 - q ^ (k + 1)) * TauCeti.qPochhammer (a * q) q k := by
  rw [TauCeti.qPochhammer_succ' a q k, TauCeti.qPochhammer_succ (a * q) q k,
    mul_assoc a q (q ^ k), ← pow_succ' q k]
  ring

/-- Denominator-cleared $q$-Pochhammer identity for Gaussian $q$-binomial coefficients in any
commutative ring `R`: for $k \le n$, $\binom{n}{k}_q ((q; q)_k (q; q)_{n - k}) = (q; q)_n$. -/
theorem qBinom_mul_qPochhammer_mul_qPochhammer (q : R) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k * (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) =
      TauCeti.qPochhammer q q n := by
  simp only [qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc
    QAnalogue.qBinom q n k *
        ((1 - q) ^ k * QAnalogue.qFactorial q k *
          ((1 - q) ^ (n - k) * QAnalogue.qFactorial q (n - k)))
        = (1 - q) ^ (k + (n - k)) *
            (QAnalogue.qBinom q n k *
              (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (n - k))) := by
          rw [pow_add]; ring
    _ = (1 - q) ^ n * QAnalogue.qFactorial q n := by
          rw [Nat.add_sub_of_le hkn, QAnalogue.qBinom_mul_qFactorial q hkn]

end AlgebraicCommRing

section AlgebraicField

variable {K : Type*} [Field K]

/-- Denominator-cleared reversal identity for $(q^{-n}; q)_k$ over a field `K`: for $q \ne 0$ and
$k \le n$, $(q^{-n}; q)_k (q; q)_{n - k} q^{n k} = (-1)^k q^{\binom{k}{2}} (q; q)_n$. -/
theorem qPochhammer_inv_pow_mul {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer q q (n - k) * q ^ (n * k) =
      (-1 : K) ^ k * q ^ (k.choose 2) * TauCeti.qPochhammer q q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    have hqpow : q ^ n = q ^ k * (q * q ^ (n - (k + 1))) := by
      rw [← pow_succ', ← pow_add, show k + (n - (k + 1) + 1) = n by omega]
    have hfac : (1 - (q ^ n)⁻¹ * q ^ k) * q ^ n = -(1 - q * q ^ (n - (k + 1))) * q ^ k := by
      calc (1 - (q ^ n)⁻¹ * q ^ k) * q ^ n
          = q ^ n - (q ^ n)⁻¹ * q ^ n * q ^ k := by ring
        _ = q ^ n - q ^ k := by rw [inv_mul_cancel₀ (pow_ne_zero n hq), one_mul]
        _ = q ^ k * (q * q ^ (n - (k + 1))) - q ^ k := by rw [hqpow]
        _ = -(1 - q * q ^ (n - (k + 1))) * q ^ k := by ring
    calc
      TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * TauCeti.qPochhammer q q (n - (k + 1)) *
          q ^ (n * (k + 1))
          = TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer q q (n - (k + 1)) *
              q ^ (n * k) * ((1 - (q ^ n)⁻¹ * q ^ k) * q ^ n) := by
            rw [TauCeti.qPochhammer_succ, Nat.mul_succ, pow_add]; ring
      _ = -(TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
            (TauCeti.qPochhammer q q (n - (k + 1)) * (1 - q * q ^ (n - (k + 1)))) *
            q ^ (n * k)) * q ^ k := by rw [hfac]; ring
      _ = -((-1 : K) ^ k * q ^ (k.choose 2) * TauCeti.qPochhammer q q n) * q ^ k := by
            rw [← TauCeti.qPochhammer_succ, ← hsub, ih hkn']
      _ = (-1 : K) ^ (k + 1) * q ^ ((k + 1).choose 2) * TauCeti.qPochhammer q q n := by
            rw [pow_succ (-1 : K) k, hchoose, pow_add]; ring

/-- Reversal identity for $(q^{-n}; q)_k$ over a field `K`: for $q \ne 0$, $k \le n$, and
$(q; q)_{n - k} \ne 0$,
$(q^{-n}; q)_k = (-1)^k q^{\binom{k}{2}} (q^{n k})^{-1} \frac{(q; q)_n}{(q; q)_{n - k}}$. -/
theorem qPochhammer_inv_pow_eq {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (hnk : TauCeti.qPochhammer q q (n - k) ≠ 0) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k =
      (-1 : K) ^ k * q ^ (k.choose 2) * (q ^ (n * k))⁻¹ *
        (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k)) := by
  have hmul := qPochhammer_inv_pow_mul hq hkn
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero (n * k) hq
  rw [eq_comm]
  calc
    (-1 : K) ^ k * q ^ (k.choose 2) * (q ^ (n * k))⁻¹ *
        (TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - k))
        = ((-1 : K) ^ k * q ^ (k.choose 2) * TauCeti.qPochhammer q q n) /
            (TauCeti.qPochhammer q q (n - k) * q ^ (n * k)) := by field_simp [hnk, hqnk]
    _ = TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
          rw [← hmul, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hnk hqnk)]

/-- Combined reversal-shift identity over a field `K`: for $q \ne 0$, $k \le n$, and
$(q; q)_{n - k} \ne 0$,
$(q^{-n}; q)_k (q^{n + 1}; q)_k q^{n k} = (-1)^k q^{\binom{k}{2}}
\frac{(q; q)_{n + k}}{(q; q)_{n - k}}$. -/
theorem qPochhammer_inv_pow_mul_pow_succ {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (hnk : TauCeti.qPochhammer q q (n - k) ≠ 0) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (q ^ (n + 1)) q k * q ^ (n * k) =
      (-1 : K) ^ k * q ^ (k.choose 2) *
        (TauCeti.qPochhammer q q (n + k) / TauCeti.qPochhammer q q (n - k)) := by
  have hqnk : q ^ (n * k) ≠ 0 := pow_ne_zero (n * k) hq
  have hadd : TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ (n + 1)) q k =
      TauCeti.qPochhammer q q (n + k) := by rw [TauCeti.qPochhammer_add q q n k, pow_succ']
  rw [qPochhammer_inv_pow_eq hq hkn hnk]
  field_simp [hnk, hqnk]
  rw [← hadd]

/-- Reversal identity for $(t q^{-k}; q)_k$ over a field `K`: for $q \ne 0$ and $t \ne 0$,
$(t q^{-k}; q)_k = (-1)^k t^k (q^{\binom{k + 1}{2}})^{-1} (q / t; q)_k$. -/
theorem qPochhammer_mul_inv_pow_eq {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (t * (q ^ k)⁻¹) q k =
      (-1 : K) ^ k * t ^ k * (q ^ ((k + 1).choose 2))⁻¹ * TauCeti.qPochhammer (q / t) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : t * (q ^ (k + 1))⁻¹ * q = t * (q ^ k)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hq, mul_one]
    have hfac : 1 - t * (q ^ (k + 1))⁻¹ = (-t * (q ^ (k + 1))⁻¹) * (1 - (q / t) * q ^ k) := by
      have hqt : (-t * (q ^ (k + 1))⁻¹) * (-((q / t) * q ^ k)) = 1 := by
        rw [pow_succ']; field_simp [hq, ht, pow_ne_zero k hq]
      linear_combination -hqt
    have hch : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, add_comm]
    rw [TauCeti.qPochhammer_succ', hshift, ih, hfac, TauCeti.qPochhammer_succ (q / t) q k,
      hch, pow_add q ((k + 1).choose 2) (k + 1), mul_inv, pow_succ (-1 : K) k, pow_succ t k]
    ring

/-- Quotient formula for Gaussian $q$-binomial coefficients over a field `K`: for $k \le n$ with
$(q; q)_k \ne 0$ and $(q; q)_{n - k} \ne 0$,
$\binom{n}{k}_q = \frac{(q; q)_n}{(q; q)_k (q; q)_{n - k}}$. -/
theorem qBinom_eq_qPochhammer_div {q : K} {n k : ℕ} (hkn : k ≤ n)
    (hk : TauCeti.qPochhammer q q k ≠ 0) (hnk : TauCeti.qPochhammer q q (n - k) ≠ 0) :
    QAnalogue.qBinom q n k =
      TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) :=
  eq_div_of_mul_eq (mul_ne_zero hk hnk) (qBinom_mul_qPochhammer_mul_qPochhammer q hkn)

end AlgebraicField

section AlgebraicNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Quotient formula for Gaussian $q$-binomial coefficients in a normed field `𝕜` with
$\lVert q \rVert < 1$: for $k \le n$,
$\binom{n}{k}_q = \frac{(q; q)_n}{(q; q)_k (q; q)_{n - k}}$. -/
theorem qBinom_eq_qPochhammer_div_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q n k =
      TauCeti.qPochhammer q q n /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) :=
  qBinom_eq_qPochhammer_div hkn (qPochhammer_self_ne_zero_of_norm_lt_one hq k)
    (qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k))

end AlgebraicNormedField

section ComplexDuplication

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

/-- Even-index duplication identity for $(q; q)_{2k}$ over $\mathbb{C}$:
$(q; q)_{2k} = (q; q)_k (-q; q)_k (q^{1/2}; q)_k (-q^{1/2}; q)_k$. -/
theorem qPochhammer_self_two_mul (q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer q q (2 * k) =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-q) q k *
        TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q k *
        TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q k := by
  linear_combination qPochhammer_two_mul_of_sq (cpow_half_sq q) (sq q) k

/-- Even-index duplication identity for $(q t; q)_{2k}$ over $\mathbb{C}$:
$(q t; q)_{2k} = ((q t)^{1/2}; q)_k (-(q t)^{1/2}; q)_k (q t^{1/2}; q)_k (-q t^{1/2}; q)_k$. -/
theorem qPochhammer_mul_two_mul (q t : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (q * t) q (2 * k) =
      TauCeti.qPochhammer ((q * t) ^ (1 / 2 : ℂ)) q k *
        TauCeti.qPochhammer (-((q * t) ^ (1 / 2 : ℂ))) q k *
        TauCeti.qPochhammer (q * t ^ (1 / 2 : ℂ)) q k *
        TauCeti.qPochhammer (-(q * t ^ (1 / 2 : ℂ))) q k := by
  have hv : (q * t ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = q * t * q := by
    rw [mul_pow, cpow_half_sq]; ring
  exact qPochhammer_two_mul_of_sq (cpow_half_sq (q * t)) hv k

/-- Even-index duplication identity for $(q^3; q)_{2k}$ over $\mathbb{C}$:
$(q^3; q)_{2k} = (q^2; q)_k (-q^2; q)_k (q^{3/2}; q)_k (-q^{3/2}; q)_k$. -/
theorem qPochhammer_cube_two_mul (q : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (q ^ 3) q (2 * k) =
      TauCeti.qPochhammer (q ^ 2) q k * TauCeti.qPochhammer (-(q ^ 2)) q k *
        TauCeti.qPochhammer (q ^ (3 / 2 : ℂ)) q k *
        TauCeti.qPochhammer (-(q ^ (3 / 2 : ℂ))) q k := by
  have hu : (q ^ (3 / 2 : ℂ)) ^ (2 : ℕ) = q ^ 3 := by
    by_cases hq : q = 0
    · subst hq; rw [Complex.zero_cpow (by norm_num)]; norm_num
    · rw [← Complex.cpow_nat_mul, show (2 : ℕ) * (3 / 2 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        Complex.cpow_natCast]
  have hv : (q ^ 2) ^ (2 : ℕ) = q ^ 3 * q := by ring
  linear_combination qPochhammer_two_mul_of_sq hu hv k

/-- Shifted even-index duplication identity for $(t; q)_{3 + 2k}$ over $\mathbb{C}$:
$(t; q)_{3 + 2k} = (t; q)_3 ((q^3 t)^{1/2}; q)_k (-(q^3 t)^{1/2}; q)_k
(q^2 t^{1/2}; q)_k (-q^2 t^{1/2}; q)_k$. -/
theorem qPochhammer_three_add_two_mul (q t : ℂ) (k : ℕ) :
    TauCeti.qPochhammer t q (3 + 2 * k) =
      TauCeti.qPochhammer t q 3 *
        (TauCeti.qPochhammer ((q ^ 3 * t) ^ (1 / 2 : ℂ)) q k *
          TauCeti.qPochhammer (-((q ^ 3 * t) ^ (1 / 2 : ℂ))) q k *
          TauCeti.qPochhammer (q ^ 2 * t ^ (1 / 2 : ℂ)) q k *
          TauCeti.qPochhammer (-(q ^ 2 * t ^ (1 / 2 : ℂ))) q k) := by
  have hv : (q ^ 2 * t ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = q ^ 3 * t * q := by
    rw [mul_pow, cpow_half_sq]; ring
  rw [TauCeti.qPochhammer_add t q 3 (2 * k), mul_comm t (q ^ 3),
    qPochhammer_two_mul_of_sq (cpow_half_sq (q ^ 3 * t)) hv k]

end ComplexDuplication

/-! ### Analytic $q$-binomial theorem, Euler $q$-exponential, and ${}_r\phi_s$ convergence -/

section AnalyticNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Exponential norm bound $\lVert (a; q)_k \rVert \le \exp(\lVert a \rVert / (1 - \lVert q
\rVert))$ for $\lVert q \rVert < 1$ in any normed field `𝕜`. -/
theorem norm_qPochhammer_le_exp (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖TauCeti.qPochhammer a q k‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  calc
    (∏ j ∈ Finset.range k, ‖1 - a * q ^ j‖)
        ≤ ∏ j ∈ Finset.range k, Real.exp (‖a‖ * ‖q‖ ^ j) := by
          gcongr with j
          have htri : ‖1 - a * q ^ j‖ ≤ 1 + ‖a‖ * ‖q‖ ^ j := by
            simpa only [norm_one, norm_mul, norm_pow] using norm_sub_le (1 : 𝕜) (a * q ^ j)
          exact htri.trans ((add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _))
    _ = Real.exp (∑ j ∈ Finset.range k, ‖a‖ * ‖q‖ ^ j) := (Real.exp_sum (Finset.range k) _).symm
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          have hgeom : (∑ j ∈ Finset.range k, ‖q‖ ^ j) ≤ (1 - ‖q‖)⁻¹ := by
            rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq]
            exact (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum (Finset.range k)
              fun j _ ↦ pow_nonneg (norm_nonneg q) j
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hgeom (norm_nonneg a)

private lemma basicHypergeomTerm_one_zero (a q z : 𝕜) (k : ℕ) :
    basicHypergeomTerm ![a] ![] q z k =
      TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k := by
  rw [basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero]

/-- Explicit `tsum` formula for ${}_1\phi_0(a; -; q, z) = \sum_{k = 0}^\infty \frac{(a; q)_k}
{(q; q)_k} z^k$ over any normed field `𝕜`. -/
theorem basicHypergeom_one_zero_eq_tsum (a q z : 𝕜) :
    basicHypergeom ![a] ![] q z =
      ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k :=
  tsum_congr (basicHypergeomTerm_one_zero a q z)

private lemma summable_norm_pow_choose_two_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ k * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖q‖ ^ ((k + 1).choose 2) * ‖z‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc ‖q‖ ^ (k.choose 2) * ‖q‖ ^ k * (‖z‖ ^ k * ‖z‖)
      = (‖q‖ ^ k * ‖z‖) * (‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

private lemma one_sub_pow_succ_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    1 - q ^ (k + 1) ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma norm_pow_mul_lt_one {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (N : ℕ) :
    ‖q ^ N * z‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz

end AnalyticNormedField

section AnalyticCompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma tendsto_qPochhammer_ratio {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q : 𝕜}
    (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ (∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k))
      Filter.atTop
      (nhds ((∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
        (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q))) := by
  have hnum : Filter.Tendsto (fun k : ℕ ↦ ∏ i : Fin r, TauCeti.qPochhammer (a i) q k)
      Filter.atTop (nhds (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q)) :=
    tendsto_finsetProd Finset.univ fun i _ ↦ TauCeti.tendsto_qPochhammer hq (a i)
  have hden : Filter.Tendsto
      (fun k : ℕ ↦ TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)) :=
    (TauCeti.tendsto_qPochhammer hq q).mul
      (tendsto_finsetProd Finset.univ fun j _ ↦ TauCeti.tendsto_qPochhammer hq (b j))
  have hden_ne : TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.qPochhammerInf_ne_zero hq (hb j))
  exact hnum.div hden hden_ne

private lemma eventually_norm_qPochhammer_ratio_le {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ ≤ C := by
  set L := (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
    (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_qPochhammer_ratio a hq hb).eventually (Metric.ball_mem_nhds L one_pos)]
    with k hk
  change dist _ L < 1 at hk
  rw [dist_eq_norm] at hk
  linarith [norm_le_norm_sub_add
    ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
      (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)) L]

/-- Absolute summability of Gasper--Rahman basic hypergeometric series ${}_r\phi_s$ for $r \le s$,
$\lVert q \rVert < 1$, and nonvanishing denominator factors $b_j q^k \ne 1$, for all $z$. -/
theorem summable_norm_basicHypergeomTerm_of_le {r s : ℕ} (hrs : r ≤ s) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖basicHypergeomTerm a b q z k‖ := by
  obtain ⟨C, hC_pos, hC⟩ := eventually_norm_qPochhammer_ratio_le a hq hb
  let d : ℕ := 1 + s - r
  have hd_pos : 1 ≤ d := by omega
  have hd_eq : ((1 : ℤ) + (s : ℤ) - (r : ℤ)) = (d : ℤ) := by omega
  refine Summable.of_norm_bounded_eventually
    ((summable_norm_pow_choose_two_mul_pow hq z).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with k hk
  rw [norm_norm, basicHypergeomTerm_def, hd_eq, zpow_natCast, norm_mul, norm_mul, norm_pow,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
  have hqd : (‖q‖ ^ (k.choose 2)) ^ d ≤ ‖q‖ ^ (k.choose 2) := by
    simpa using pow_le_pow_of_le_one (pow_nonneg (norm_nonneg q) _)
      (pow_le_one₀ (norm_nonneg q) hq.le) hd_pos
  calc
    ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ *
        (‖q‖ ^ (k.choose 2)) ^ d * ‖z‖ ^ k
        ≤ C * ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by gcongr
    _ = C * (‖q‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring

/-- Summability of Gasper--Rahman basic hypergeometric series ${}_r\phi_s$ for $r \le s$,
$\lVert q \rVert < 1$, and $b_j q^k \ne 1$, for every $z$. -/
theorem summable_basicHypergeomTerm_of_le {r s : ℕ} (hrs : r ≤ s) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (z : 𝕜) :
    Summable (basicHypergeomTerm a b q z) :=
  (summable_norm_basicHypergeomTerm_of_le hrs a hq hb z).of_norm

/-- Absolute summability of Gasper--Rahman basic hypergeometric series ${}_{s + 1}\phi_s$ for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, and $b_j q^k \ne 1$. -/
theorem summable_norm_basicHypergeomTerm_of_eq_succ {r s : ℕ} (hrs : r = s + 1) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦ ‖basicHypergeomTerm a b q z k‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_le a hq hb
  have hexp : ((1 : ℤ) + (s : ℤ) - (r : ℤ)) = 0 := by omega
  refine Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with k hk
  rw [norm_norm, basicHypergeomTerm_def, hexp, zpow_zero, mul_one, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hk (pow_nonneg (norm_nonneg z) k)

/-- Summability of Gasper--Rahman basic hypergeometric series ${}_{s + 1}\phi_s$ for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, and $b_j q^k \ne 1$. -/
theorem summable_basicHypergeomTerm_of_eq_succ {r s : ℕ} (hrs : r = s + 1) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    Summable (basicHypergeomTerm a b q z) :=
  (summable_norm_basicHypergeomTerm_of_eq_succ hrs a hq hz hb).of_norm

/-- Absolute summability of the $q$-binomial series
$\sum_{k = 0}^\infty \frac{(a; q)_k}{(q; q)_k} z^k$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$. -/
theorem summable_norm_qBinomial_term (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ ‖TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k‖ :=
  (summable_norm_basicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl ![a] (b := ![]) hq hz
    (fun j ↦ Fin.elim0 j)).congr fun k ↦ by rw [basicHypergeomTerm_one_zero]

/-- Summability of the $q$-binomial series $\sum_{k = 0}^\infty \frac{(a; q)_k}{(q; q)_k} z^k$
for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$. -/
theorem summable_qBinomial_term (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k :=
  (summable_norm_qBinomial_term a hq hz).of_norm

private lemma qBinomial_tsum_sub_mul_q (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) -
      (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * (q * z) ^ k) =
      (1 - a) * z *
        ∑' k : ℕ, TauCeti.qPochhammer (a * q) q k / TauCeti.qPochhammer q q k * z ^ k := by
  have hqz : ‖q * z‖ < 1 := by simpa only [pow_one] using norm_pow_mul_lt_one hq hz 1
  have hs1 := summable_qBinomial_term a hq hz
  have hs2 := summable_qBinomial_term a hq hqz
  rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h1q : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq k
  have hqqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [TauCeti.qPochhammer_succ' a q k, TauCeti.qPochhammer_succ q q k, mul_pow, ← pow_succ' q k,
    pow_succ' z k]
  field_simp [hqqk, h1q]

private lemma qBinomial_tsum_sub_shift_a (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) -
      (∑' k : ℕ, TauCeti.qPochhammer (a * q) q k / TauCeti.qPochhammer q q k * z ^ k) =
      -(a * z) *
        ∑' k : ℕ, TauCeti.qPochhammer (a * q) q k / TauCeti.qPochhammer q q k * z ^ k := by
  have hs1 := summable_qBinomial_term a hq hz
  have hs2 := summable_qBinomial_term (a * q) hq hz
  rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, sub_self, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h1q : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq k
  have hqqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [← sub_mul, ← sub_div, qPochhammer_sub_mul_succ a q k, TauCeti.qPochhammer_succ q q k,
    ← pow_succ' q k, pow_succ' z k]
  field_simp [hqqk, h1q]

private lemma qBinomial_tsum_functional_eq (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) =
      (1 - a * z) *
        (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * (q * z) ^ k) := by
  have h1 := qBinomial_tsum_sub_mul_q a hq hz
  have h2 := qBinomial_tsum_sub_shift_a a hq hz
  linear_combination (1 - a * z) * h1 - (1 - a) * z * h2

private lemma qBinomial_tsum_iter (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (N : ℕ) :
    TauCeti.qPochhammer z q N *
        (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) =
      TauCeti.qPochhammer (a * z) q N *
        (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * (q ^ N * z) ^ k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := qBinomial_tsum_functional_eq a hq (norm_pow_mul_lt_one hq hz N)
    rw [show q * (q ^ N * z) = q ^ (N + 1) * z by rw [pow_succ']; ring] at hstep
    calc
      TauCeti.qPochhammer z q (N + 1) *
          (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k)
          = (1 - z * q ^ N) * (TauCeti.qPochhammer z q N *
              ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) := by
            rw [TauCeti.qPochhammer_succ]; ring
      _ = TauCeti.qPochhammer (a * z) q N *
            ((1 - q ^ N * z) *
              ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k *
                (q ^ N * z) ^ k) := by
            rw [ih, mul_comm (q ^ N) z]; ring
      _ = TauCeti.qPochhammer (a * z) q (N + 1) *
            ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k *
              (q ^ (N + 1) * z) ^ k := by
            rw [hstep, TauCeti.qPochhammer_succ, show a * (q ^ N * z) = a * z * q ^ N by ring]
            ring

private lemma tendsto_qBinomial_tsum_pow_mul (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k *
        (q ^ N * z) ^ k)
      Filter.atTop (nhds 1) := by
  have hM_sum : Summable fun k : ℕ ↦
      ‖TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1)‖ * ‖z‖ ^ k := by
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk; rw [norm_zero, zero_pow hk, mul_zero]
    · have hs := (summable_norm_qBinomial_term a hq hz).comp_injective Nat.succ_injective
      refine (hs.mul_right ‖z‖⁻¹).congr fun k ↦ ?_
      simp only [Function.comp_apply, norm_mul, norm_pow, pow_succ]
      field_simp [norm_ne_zero_iff.mpr hz0]
  set S : ℝ := ∑' k : ℕ,
    ‖TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1)‖ * ‖z‖ ^ k
  have hbound : Filter.Tendsto (fun N : ℕ ↦ ‖q ^ N * z‖ * S) Filter.atTop (nhds 0) := by
    have hqN : Filter.Tendsto (fun N : ℕ ↦ ‖q ^ N * z‖) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z).norm
    simpa using hqN.mul_const S
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound
  rw [(summable_qBinomial_term a hq (norm_pow_mul_lt_one hq hz N)).tsum_eq_zero_add]
  simp only [TauCeti.qPochhammer_zero, div_one, pow_zero, mul_one, add_sub_cancel_left]
  have htail :
      (∑' k : ℕ, TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
          (q ^ N * z) ^ (k + 1)) =
        (q ^ N * z) *
          ∑' k : ℕ, TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
            (q ^ N * z) ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  rw [htail, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hle_term : ∀ k : ℕ,
      ‖TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1) * (q ^ N * z) ^ k‖ ≤
        ‖TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer q q (k + 1)‖ * ‖z‖ ^ k := fun k ↦ by
    rw [norm_mul, norm_pow]
    have hqN_le : ‖q ^ N * z‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqN_le k) (norm_nonneg _)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hM_sum
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle_term hM_sum)

/-- The analytic $q$-binomial theorem (`HasSum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(a; q)_k}{(q; q)_k} z^k = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem hasSum_qBinomial (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k)
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) := by
  have hs := summable_qBinomial_term a hq hz
  set F := ∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k
  have hL : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer z q N * F)
      Filter.atTop (nhds (TauCeti.qPochhammerInf z q * F)) :=
    (TauCeti.tendsto_qPochhammer hq z).mul_const F
  have hR : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer z q N * F)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a * z) q)) := by
    have hmul := (TauCeti.tendsto_qPochhammer hq (a * z)).mul
      (tendsto_qBinomial_tsum_pow_mul a hq hz)
    rw [mul_one] at hmul
    exact hmul.congr fun N ↦ (qBinomial_tsum_iter a hq hz N).symm
  have heq : F * TauCeti.qPochhammerInf z q = TauCeti.qPochhammerInf (a * z) q := by
    rw [mul_comm]; exact tendsto_nhds_unique hL hR
  have hF : F = TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q :=
    eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz) heq
  exact hF ▸ hs.hasSum

/-- The analytic $q$-binomial theorem (`tsum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(a; q)_k}{(q; q)_k} z^k = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem tsum_qBinomial (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) =
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q :=
  (hasSum_qBinomial a hq hz).tsum_eq

/-- Basic hypergeometric form of the $q$-binomial theorem: for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$, ${}_1\phi_0(a; -; q, z) = \frac{(a z; q)_\infty}{(z; q)_\infty}$. -/
theorem basicHypergeom_one_zero (a : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    basicHypergeom ![a] ![] q z =
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q := by
  rw [basicHypergeom_one_zero_eq_tsum, tsum_qBinomial a hq hz]

/-- Euler's first $q$-exponential series (`HasSum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $\lVert t \rVert < 1$,
$\sum_{n = 0}^\infty \frac{t^n}{(q; q)_n} = \frac{1}{(t; q)_\infty}$. -/
theorem hasSum_inv_qPochhammer_mul_pow {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / TauCeti.qPochhammer q q n) (1 / TauCeti.qPochhammerInf t q) := by
  have h := hasSum_qBinomial (0 : 𝕜) hq ht
  rw [zero_mul, TauCeti.qPochhammerInf_zero_left] at h
  exact h.congr_fun fun n ↦ by rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]

/-- Euler's first $q$-exponential series (`tsum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $\lVert t \rVert < 1$,
$\sum_{n = 0}^\infty \frac{t^n}{(q; q)_n} = \frac{1}{(t; q)_\infty}$. -/
theorem tsum_inv_qPochhammer_mul_pow {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, t ^ n / TauCeti.qPochhammer q q n) = 1 / TauCeti.qPochhammerInf t q :=
  (hasSum_inv_qPochhammer_mul_pow hq ht).tsum_eq

/-- Natural-power $q$-binomial specialization (`HasSum` form): for $m \in \mathbb{N}$,
$\lVert q \rVert < 1$, and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(q^m; q)_k}{(q; q)_k} z^k = \frac{1}{(z; q)_m}$. -/
theorem hasSum_qBinomial_pow (m : ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ TauCeti.qPochhammer (q ^ m) q k / TauCeti.qPochhammer q q k * z ^ k)
      (1 / TauCeti.qPochhammer z q m) := by
  have h := hasSum_qBinomial (q ^ m) hq hz
  have hzm : TauCeti.qPochhammerInf (z * q ^ m) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (mul_comm z (q ^ m) ▸ norm_pow_mul_lt_one hq hz m)
  have hrhs : TauCeti.qPochhammerInf (q ^ m * z) q / TauCeti.qPochhammerInf z q =
      1 / TauCeti.qPochhammer z q m := by
    rw [mul_comm (q ^ m) z, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z m,
      div_mul_eq_div_div_swap, div_self hzm]
  rwa [hrhs] at h

/-- Natural-power $q$-binomial specialization (`tsum` form): for $m \in \mathbb{N}$,
$\lVert q \rVert < 1$, and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(q^m; q)_k}{(q; q)_k} z^k = \frac{1}{(z; q)_m}$. -/
theorem tsum_qBinomial_pow (m : ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer (q ^ m) q k / TauCeti.qPochhammer q q k * z ^ k) =
      1 / TauCeti.qPochhammer z q m :=
  (hasSum_qBinomial_pow m hq hz).tsum_eq

/-- Shifted $q$-binomial column series (`HasSum` form) over any complete normed field `𝕜`: for
$r \in \mathbb{N}$, $\lVert q \rVert < 1$, and $\lVert t \rVert < 1$,
$\sum_{n = 0}^\infty \frac{(q; q)_{r + n}}{(q; q)_n} t^n = \frac{(q; q)_r}{(t; q)_{r + 1}}$. -/
theorem hasSum_qPochhammer_add_div_self_mul_pow (r : ℕ) {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ TauCeti.qPochhammer q q (r + n) / TauCeti.qPochhammer q q n * t ^ n)
      (TauCeti.qPochhammer q q r / TauCeti.qPochhammer t q (r + 1)) := by
  have hb := (hasSum_qBinomial_pow (r + 1) hq ht).mul_left (TauCeti.qPochhammer q q r)
  rw [mul_one_div] at hb
  exact hb.congr_fun fun n ↦ by
    rw [TauCeti.qPochhammer_add q q r n, ← pow_succ' q r, mul_div_assoc, mul_assoc]

/-- Shifted $q$-binomial column series (`tsum` form) over any complete normed field `𝕜`: for
$r \in \mathbb{N}$, $\lVert q \rVert < 1$, and $\lVert t \rVert < 1$,
$\sum_{n = 0}^\infty \frac{(q; q)_{r + n}}{(q; q)_n} t^n = \frac{(q; q)_r}{(t; q)_{r + 1}}$. -/
theorem tsum_qPochhammer_add_div_self_mul_pow (r : ℕ) {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer q q (r + n) / TauCeti.qPochhammer q q n * t ^ n) =
      TauCeti.qPochhammer q q r / TauCeti.qPochhammer t q (r + 1) :=
  (hasSum_qPochhammer_add_div_self_mul_pow r hq ht).tsum_eq

/-- Sharpness of the convergence radius $\lVert z \rVert < 1$ for the $q$-binomial series: whenever
$\lVert q \rVert < 1$, $\lVert z \rVert \ge 1$, and $(a; q)_\infty \ne 0$, the terms do not tend to
zero and the series fails to be summable. -/
theorem not_summable_qBinomial_of_one_le_norm {a q z : 𝕜} (hq : ‖q‖ < 1) (hz : 1 ≤ ‖z‖)
    (ha : TauCeti.qPochhammerInf a q ≠ 0) :
    ¬ Summable fun k : ℕ ↦ TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k := by
  intro hs
  have hzero : Filter.Tendsto
      (fun k : ℕ ↦ ‖TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k‖)
      Filter.atTop (nhds 0) := by simpa using hs.tendsto_atTop_zero.norm
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ ‖TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k‖)
      Filter.atTop (nhds ‖TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q‖) :=
    ((TauCeti.tendsto_qPochhammer hq a).div (TauCeti.tendsto_qPochhammer hq q) hq_ne).norm
  have hle : ∀ k : ℕ, ‖TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k‖ ≤
      ‖TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k‖ := fun k ↦ by
    rw [norm_mul, norm_pow]; exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)
  have hnonpos : ‖TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf q q‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlim hzero (Filter.Eventually.of_forall hle)
  exact not_lt_of_ge hnonpos (norm_pos_iff.mpr (div_ne_zero ha hq_ne))

end AnalyticCompleteNormedField

section ComplexQBinomial

/-- Complex-order $q$-binomial theorem (`HasSum` form): for $\lambda \in \mathbb{C}$,
$\lVert q \rVert < 1$, and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(q^\lambda; q)_k}{(q; q)_k} z^k = \frac{1}{(z; q)_\lambda}$. -/
theorem hasSum_qBinomial_cpow (lam : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ TauCeti.qPochhammer (q ^ lam) q k / TauCeti.qPochhammer q q k * z ^ k)
      (1 / complexQPochhammer z q lam) := by
  have h := hasSum_qBinomial (q ^ lam) hq hz
  rwa [complexQPochhammer_def, one_div_div, mul_comm z (q ^ lam)]

/-- Complex-order $q$-binomial theorem (`tsum` form): for $\lambda \in \mathbb{C}$,
$\lVert q \rVert < 1$, and $\lVert z \rVert < 1$,
$\sum_{k = 0}^\infty \frac{(q^\lambda; q)_k}{(q; q)_k} z^k = \frac{1}{(z; q)_\lambda}$. -/
theorem tsum_qBinomial_cpow (lam : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' k : ℕ, TauCeti.qPochhammer (q ^ lam) q k / TauCeti.qPochhammer q q k * z ^ k) =
      1 / complexQPochhammer z q lam :=
  (hasSum_qBinomial_cpow lam hq hz).tsum_eq

end ComplexQBinomial

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation witness $[2]_{1/2} = 3 / 2$ for `QCalculus.qNumber` on $\mathbb{C}$. -/
theorem qNumber_one_half_two : qNumber (1 / 2 : ℂ) 2 = 3 / 2 := by
  have h := qNumber_natCast (q := (1 / 2 : ℂ)) (by norm_num) 2
  norm_num [QAnalogue.qInt_succ] at h ⊢
  exact h

/-- Concrete evaluation witness $(1/2; 1/2)_2 = 3 / 8$ for `QCalculus.complexQPochhammer` on
$\mathbb{C}$. -/
theorem complexQPochhammer_one_half_two :
    complexQPochhammer (1 / 2 : ℂ) (1 / 2) 2 = 3 / 8 := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h2 := complexQPochhammer_natCast_of_norm_lt_one hhalf hhalf 2
  norm_num [TauCeti.qPochhammer_succ] at h2 ⊢
  exact h2

/-- Concrete convergent witness for the $q$-binomial theorem on $\mathbb{C}$ at
$(a, q, z) = (1 / 4, 1 / 2, 1 / 2)$ together with nonvanishing of its sum. -/
theorem hasSum_qBinomial_witness :
    HasSum
      (fun k : ℕ ↦ TauCeti.qPochhammer (1 / 4 : ℂ) (1 / 2) k /
        TauCeti.qPochhammer (1 / 2) (1 / 2) k * (1 / 2) ^ k)
      (TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) / TauCeti.qPochhammerInf (1 / 2) (1 / 2)) ∧
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) / TauCeti.qPochhammerInf (1 / 2) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h18 : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  refine ⟨?_, div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h18)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)⟩
  have h := hasSum_qBinomial (1 / 4 : ℂ) hq hq
  rwa [show (1 / 4 : ℂ) * (1 / 2) = 1 / 8 by norm_num] at h

/-- Sharpness divergence witness at $z = 1$: the $q$-binomial series with $a = 0$ and $q = 1 / 2$
diverges at $z = 1$. -/
theorem not_summable_qBinomial_witness_at_one :
    ¬ Summable fun k : ℕ ↦
      TauCeti.qPochhammer (0 : ℂ) (1 / 2) k / TauCeti.qPochhammer (1 / 2) (1 / 2) k * (1 : ℂ) ^ k :=
  not_summable_qBinomial_of_one_le_norm (by norm_num) (by norm_num) (by simp)

/-- Sharpness divergence witness for ${}_1\phi_0(0; -; 1 / 2, 1)$ at the boundary $z = 1$. -/
theorem not_summable_basicHypergeomTerm_witness_at_one :
    ¬ Summable (basicHypergeomTerm ![(0 : ℂ)] ![] (1 / 2) 1) := fun hs ↦
  not_summable_qBinomial_witness_at_one <|
    hs.congr fun k ↦ basicHypergeomTerm_one_zero (0 : ℂ) (1 / 2) 1 k

end Witnesses

end QCalculus

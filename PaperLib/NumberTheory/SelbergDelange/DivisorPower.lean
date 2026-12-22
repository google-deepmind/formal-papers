module

public import Mathlib.RingTheory.Binomial
public import TauCeti.NumberTheory.LSeries.DirichletEulerLog

import TauCeti.Analysis.Analytic.Binomial
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Generalized Divisor Functions of Complex Order and Dirichlet Powers of Zeta

This module develops the algebraic, order-theoretic, and Dirichlet-series theory of generalized
divisor functions $\tau_z$ over commutative binomial rings and $\mathbb{C}$, together with the
canonical Euler-product logarithm $\mathcal{L}_\zeta(s)$ and holomorphic complex powers
$\zeta(s)^z = \exp(z\,\mathcal{L}_\zeta(s))$ of the Riemann zeta function on $\mathrm{Re}(s) > 1$:

* **Multichoose identities (`Ring`)**: Chu--Vandermonde (`Ring.add_multichoose_eq`), hockey-stick
  (`Ring.sum_range_multichoose`), and absorption (`Ring.mul_sum_range_multichoose`).
* **Generalized divisor functions (`ArithmeticFunction.divisorPow`)**: defined over any commutative
  binomial semiring by $\tau_z(0) = 0$ and $\tau_z(n) = \prod_{p \mid n} \mathrm{multichoose}(z,
  v_p(n))$ for $n \ge 1$, with multiplicativity, prime-power evaluations, ring-homomorphism
  transport, and specializations $\tau_0 = 1$, $\tau_1 = \zeta$, $\tau_2 = \sigma_0$,
  $\tau_{-1} = \mu$.
* **Chu--Vandermonde convolution group law**: $\tau_z * \tau_w = \tau_{z + w}$
  (`ArithmeticFunction.divisorPow_mul`), the Dirichlet unit `ArithmeticFunction.divisorPowUnit`,
  the group homomorphism `ArithmeticFunction.divisorPowMonoidHom`, $k$-fold powers
  $\tau_z^{*k} = \tau_{k \cdot z}$, and the Piltz specialization $\tau_k = \zeta^k$.
* **Selberg's logarithmic identity**: $\tau_z(n) \log n = z \sum_{d m = n} \tau_z(d)\,\Lambda(m)$
  for complex and real orders (`ArithmeticFunction.divisorPow_mul_log`,
  `ArithmeticFunction.divisorPow_real_mul_log`, `ArithmeticFunction.pmul_log_divisorPow`).
* **Norm domination and subpolynomial growth**: positivity and monotonicity in real orders,
  majorization $|\tau_z(n)| \le \tau_{|z|}(n)$ (`ArithmeticFunction.norm_divisorPow_le`), and
  subpolynomial growth $|\tau_z(n)| \le C_\varepsilon n^\varepsilon$
  (`ArithmeticFunction.exists_norm_divisorPow_le_mul_rpow`).
* **Canonical zeta logarithm, complex powers, and Euler product**: `Complex.logRiemannZeta` and
  `Complex.riemannZetaPow` on $\mathrm{Re}(s) > 1$, absolute convergence and exact abscissa at
  $r > 0$ (`ArithmeticFunction.LSeriesSummable_divisorPow_iff`), negative-binomial Euler product
  (`ArithmeticFunction.LSeries_divisorPow_eulerProduct_hasProd`), and $L(\tau_z, s) = \zeta(s)^z$
  (`ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow`).

## Main declarations

- `Ring.add_multichoose_eq`, `Ring.sum_range_multichoose`, `Ring.mul_sum_range_multichoose`
- `ArithmeticFunction.divisorPow`, `ArithmeticFunction.isMultiplicative_divisorPow`,
  `ArithmeticFunction.map_divisorPow`, `ArithmeticFunction.ofReal_divisorPow`
- `ArithmeticFunction.divisorPow_zero_left`, `ArithmeticFunction.divisorPow_one_left`,
  `ArithmeticFunction.divisorPow_two_left`, `ArithmeticFunction.divisorPow_neg_one_left`
- `ArithmeticFunction.divisorPow_mul`, `ArithmeticFunction.divisorPowUnit`,
  `ArithmeticFunction.divisorPowMonoidHom`, `ArithmeticFunction.divisorPow_pow`,
  `ArithmeticFunction.divisorPow_natCast`
- `ArithmeticFunction.divisorPow_mul_log`, `ArithmeticFunction.divisorPow_real_mul_log`,
  `ArithmeticFunction.divisorPow_real_mul_log_eq_mul_sum_divisorsAntidiagonal`,
  `ArithmeticFunction.pmul_log_divisorPow`
- `ArithmeticFunction.divisorPow_nonneg`, `ArithmeticFunction.divisorPow_mono_left`,
  `ArithmeticFunction.divisorPow_pos`, `ArithmeticFunction.norm_divisorPow_le`,
  `ArithmeticFunction.exists_norm_divisorPow_le_mul_rpow`
- `Complex.logRiemannZeta`, `Complex.riemannZetaPow`, `Complex.differentiableOn_logRiemannZeta`,
  `Complex.exp_logRiemannZeta`, `Complex.hasSum_primes_neg_log_logRiemannZeta`,
  `Complex.logRiemannZeta_eq_tsum_primes`
- `ArithmeticFunction.LSeriesSummable_divisorPow`,
  `ArithmeticFunction.LSeriesSummable_divisorPow_iff`,
  `ArithmeticFunction.LSeries_divisorPow_eulerProduct_hasProd`,
  `ArithmeticFunction.LSeries_divisorPow_eulerProduct_tprod`,
  `ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow`,
  `ArithmeticFunction.re_LSeries_divisorPow_ofReal`

## References

* Lawrence C. Washington, *Sums of Powers of Primes II*, arXiv:2209.12845 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.sigma Topology

/-! ### Multichoose Convolution and Hockey-Stick Identities in Binomial Rings -/

namespace Ring

/-- The Chu--Vandermonde identity for rising-factorial multichoose coefficients in any commutative
binomial ring $R$:
$\mathrm{multichoose}(z + w, k) = \sum_{i + j = k} \mathrm{multichoose}(z, i)\,
\mathrm{multichoose}(w, j)$. -/
theorem add_multichoose_eq {R : Type*} [CommRing R] [BinomialRing R] (z w : R) (k : ℕ) :
    Ring.multichoose (z + w) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose z ij.1 * Ring.multichoose w ij.2 := by
  have hneg (u : R) (n : ℕ) : Ring.multichoose u n = (n : ℤ).negOnePow • Ring.choose (-u) n := by
    rw [Ring.choose_neg', smul_smul, Int.units_mul_self, one_smul]
  rw [hneg (z + w) k, neg_add, Ring.add_choose_eq k (Commute.all _ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_add, Int.negOnePow_add, Ring.choose_neg',
    Ring.choose_neg', smul_mul_smul_comm, smul_smul, mul_mul_mul_comm, Int.units_mul_self,
    Int.units_mul_self, one_mul, one_smul]

/-- Parallel-addition hockey-stick identity for rising-factorial multichoose coefficients in any
commutative binomial semiring: for $k \ge 1$,
$\sum_{i = 0}^{k - 1} \mathrm{multichoose}(z, i) = \mathrm{multichoose}(z + 1, k - 1)$. -/
theorem sum_range_multichoose {R : Type*} [CommSemiring R] [BinomialRing R] (z : R) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, Ring.multichoose z i = Ring.multichoose (z + 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Ring.multichoose_succ_succ, add_comm]

attribute [local instance] BinomialRing.toHasUniqueDiv in
/-- Rising-factorial absorption identity in any commutative binomial semiring $R$:
$z \sum_{i = 0}^{k - 1} \mathrm{multichoose}(z, i) = k \cdot \mathrm{multichoose}(z, k)$
for every $z \in R$ and $k \in \mathbb{N}$. -/
theorem mul_sum_range_multichoose {R : Type*} [CommSemiring R] [BinomialRing R] (z : R) (k : ℕ) :
    z * ∑ i ∈ Finset.range k, Ring.multichoose z i = k * Ring.multichoose z k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [sum_range_multichoose z (Nat.succ_pos m), Nat.succ_sub_one,
    ← nsmul_right_inj m.factorial_ne_zero]
  have h1 : m.factorial • (z * Ring.multichoose (z + 1) m) =
      z * (m.factorial • Ring.multichoose (z + 1) m) := (mul_smul_comm m.factorial z _).symm
  have h2 : m.factorial • ((↑(m + 1) : R) * Ring.multichoose z (m + 1)) =
      (m + 1).factorial • Ring.multichoose z (m + 1) := by
    rw [← nsmul_eq_mul, smul_smul, mul_comm, ← Nat.factorial_succ]
  rw [h1, h2, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, ascPochhammer_succ_left,
    Polynomial.smeval_X_mul, Polynomial.smeval_comp, Polynomial.smeval_add, Polynomial.smeval_X,
    Polynomial.smeval_one, pow_one, pow_zero, one_smul]

end Ring

/-! ### Generalized Divisor Functions of Binomial-Ring Order -/

namespace ArithmeticFunction

section CommSemiring

variable {R : Type*} [CommSemiring R] [BinomialRing R]

/-- The generalized divisor function $\tau_z$ of order $z \in R$ over a commutative binomial
semiring $R$, sending $0 \mapsto 0$ and $n \ge 1$ to
$\prod_{p \mid n} \mathrm{multichoose}(z, v_p(n))$. -/
def divisorPow (z : R) : ArithmeticFunction R where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, Ring.multichoose z (n.factorization p)
  map_zero' := rfl

/-- Defining formula for `ArithmeticFunction.divisorPow`. -/
theorem divisorPow_def (z : R) (n : ℕ) :
    divisorPow z n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, Ring.multichoose z (n.factorization p) :=
  rfl

/-- For $n \ne 0$, `divisorPow z n` equals $\prod_{p \mid n} \mathrm{multichoose}(z, v_p(n))$. -/
theorem divisorPow_apply_of_ne_zero (z : R) {n : ℕ} (hn : n ≠ 0) :
    divisorPow z n = ∏ p ∈ n.primeFactors, Ring.multichoose z (n.factorization p) :=
  ite_eq_right hn

/-- Factorization-product presentation of `divisorPow z n` for $n \ne 0$. -/
theorem divisorPow_eq_factorization_prod (z : R) {n : ℕ} (hn : n ≠ 0) :
    divisorPow z n = n.factorization.prod fun _ k ↦ Ring.multichoose z k := by
  rw [divisorPow_apply_of_ne_zero z hn, Finsupp.prod, Nat.support_factorization]

/-- `divisorPow z` vanishes at $0$. -/
@[grind =]
theorem divisorPow_zero (z : R) : divisorPow z 0 = 0 := rfl

/-- `divisorPow z` evaluates to $1$ at $1$. -/
@[simp, grind =]
theorem divisorPow_one (z : R) : divisorPow z 1 = 1 := by
  simp [divisorPow_def]

/-- At any prime power $p^k$, `divisorPow z (p ^ k)` equals $\mathrm{multichoose}(z, k)$. -/
@[simp, grind =]
theorem divisorPow_prime_pow (z : R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorPow z (p ^ k) = Ring.multichoose z k := by
  rw [divisorPow_eq_factorization_prod z (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (h := fun _ k ↦ Ring.multichoose z k) (Ring.multichoose_zero_right z)]

/-- At any prime $p$, `divisorPow z p` equals $z$. -/
@[simp, grind =]
theorem divisorPow_prime (z : R) {p : ℕ} (hp : p.Prime) : divisorPow z p = z := by
  simpa [Ring.multichoose_one_right] using divisorPow_prime_pow z hp 1

/-- For every $z \in R$, the generalized divisor function $\tau_z$ is multiplicative. -/
@[arith_mult]
theorem isMultiplicative_divisorPow (z : R) : IsMultiplicative (divisorPow z) := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨divisorPow_one z, fun {m n} hm hn hmn ↦ ?_⟩
  rw [divisorPow_apply_of_ne_zero z (mul_ne_zero hm hn), divisorPow_apply_of_ne_zero z hm,
    divisorPow_apply_of_ne_zero z hn, Nat.primeFactors_mul hm hn,
    Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hmn.disjoint_primeFactors hp
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul hm hn, add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hmn.disjoint_primeFactors hp
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [Nat.factorization_mul hm hn, add_apply, h0, zero_add]

/-- Multiplicativity of `divisorPow z` on coprime natural numbers. -/
theorem divisorPow_mul_of_coprime (z : R) {m n : ℕ} (hmn : m.Coprime n) :
    divisorPow z (m * n) = divisorPow z m * divisorPow z n :=
  (isMultiplicative_divisorPow z).map_mul_of_coprime hmn

attribute [local instance] BinomialRing.toHasUniqueDiv in
private lemma map_multichoose_semiring {S F : Type*} [CommSemiring S] [BinomialRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (z : R) (k : ℕ) :
    f (Ring.multichoose z k) = Ring.multichoose (f z) k := by
  have heval (m : ℕ) :
      f ((ascPochhammer R m).eval z) = (ascPochhammer S m).eval (f z) := by
    induction m with
    | zero => simp
    | succ m ih => simp [ascPochhammer_succ_right, ih]
  rw [← nsmul_right_inj k.factorial_ne_zero, ← map_nsmul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, Polynomial.ascPochhammer_smeval_eq_eval, heval]

/-- Any semiring homomorphism between commutative binomial semirings intertwines `divisorPow`. -/
theorem map_divisorPow {S F : Type*} [CommSemiring S] [BinomialRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (z : R) (n : ℕ) :
    f (divisorPow z n) = divisorPow (f z) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [divisorPow_apply_of_ne_zero z hn, divisorPow_apply_of_ne_zero (f z) hn, map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ map_multichoose_semiring f z _

/-- Compatibility of `divisorPow` with the canonical embedding $\mathbb{R} \hookrightarrow
\mathbb{C}$. -/
@[simp, norm_cast]
theorem ofReal_divisorPow (r : ℝ) (n : ℕ) :
    ((divisorPow r n : ℝ) : ℂ) = divisorPow (r : ℂ) n :=
  map_divisorPow Complex.ofRealHom r n

/-- At order $0$, $\tau_0$ is the Dirichlet convolution identity $1 = \delta_{\cdot, 1}$. -/
@[simp]
theorem divisorPow_zero_left : divisorPow (0 : R) = 1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_divisorPow 0) _
    isMultiplicative_one]
  intro p k hp
  cases k with
  | zero => simp
  | succ k =>
    rw [divisorPow_prime_pow 0 hp (k + 1), Ring.multichoose_zero_succ,
      one_apply_ne (ne_of_gt (hp.one_lt.trans_le (Nat.le_self_pow (Nat.succ_ne_zero k) p)))]

/-- At order $1$, $\tau_1$ is the arithmetic zeta function $\zeta$ ($\mathbf{1}$ on positive
integers). -/
@[simp]
theorem divisorPow_one_left : divisorPow (1 : R) = (ζ : ArithmeticFunction R) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_divisorPow 1) _
    isMultiplicative_zeta.natCast]
  intro p k hp
  rw [divisorPow_prime_pow 1 hp k, Ring.multichoose_one, natCoe_apply,
    zeta_apply_ne (pow_ne_zero k hp.ne_zero), Nat.cast_one]

/-- At order $2$, $\tau_2$ equals the divisor-counting function $\sigma_0$. -/
theorem divisorPow_two_left : divisorPow (2 : R) = (σ 0 : ArithmeticFunction R) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_divisorPow 2) _
    isMultiplicative_sigma.natCast]
  intro p k hp
  rw [divisorPow_prime_pow 2 hp k, Ring.multichoose_two, natCoe_apply,
    sigma_zero_apply_prime_pow hp, Nat.cast_add, Nat.cast_one]

/-- Pointwise evaluation $\tau_2(n) = d(n)$ in any commutative binomial semiring $R$. -/
theorem divisorPow_two_apply (n : ℕ) : divisorPow (2 : R) n = (n.divisors.card : R) := by
  rw [divisorPow_two_left, natCoe_apply, sigma_zero_apply]

/-- The map $z \mapsto \tau_z$ is injective on any commutative binomial semiring $R$. -/
theorem divisorPow_injective : Function.Injective (divisorPow : R → ArithmeticFunction R) :=
  fun z w h ↦ by simpa [divisorPow_prime _ Nat.prime_two] using DFunLike.congr_fun h 2

/-- Over any nontrivial commutative binomial semiring $R$, $\tau_z \ne 0$ for every $z \in R$. -/
theorem divisorPow_ne_zero [Nontrivial R] (z : R) : divisorPow z ≠ 0 := by
  intro h
  have h1 : (1 : R) = 0 := by simpa using DFunLike.congr_fun h 1
  exact one_ne_zero h1

end CommSemiring

/-! ### Chu--Vandermonde Dirichlet Convolution Group Law -/

section CommRing

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- At order $-1$, $\tau_{-1}$ is the Möbius function $\mu$ in $R$. -/
@[simp]
theorem divisorPow_neg_one_left : divisorPow (-1 : R) = (μ : ArithmeticFunction R) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_divisorPow (-1)) _
    isMultiplicative_moebius.intCast]
  intro p k hp
  match k with
  | 0 => simp
  | 1 =>
    rw [pow_one, divisorPow_prime (-1) hp, intCoe_apply, moebius_apply_prime hp, Int.cast_neg,
      Int.cast_one]
  | k + 2 =>
    have h0 : Ring.multichoose (-1 : ℤ) (k + 2) = 0 :=
      Ring.multichoose_neg_of_lt 1 (k + 2) (by omega)
    have hmc : Ring.multichoose (-1 : R) (k + 2) = 0 := by
      simpa [h0] using (Ring.map_multichoose (Int.castRingHom R) (-1 : ℤ) (k + 2)).symm
    rw [divisorPow_prime_pow (-1) hp (k + 2), hmc, intCoe_apply,
      moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), Int.cast_zero]

/-- **Chu--Vandermonde Dirichlet convolution group law**: $\tau_z * \tau_w = \tau_{z + w}$ in the
Dirichlet ring of $R$-valued arithmetic functions. -/
@[simp]
theorem divisorPow_mul (z w : R) : divisorPow z * divisorPow w = divisorPow (z + w) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((isMultiplicative_divisorPow z).mul (isMultiplicative_divisorPow w)) _
    (isMultiplicative_divisorPow (z + w))]
  intro p k hp
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ divisorPow z x * divisorPow w y),
    Nat.divisors_prime_pow hp, Finset.sum_map, divisorPow_prime_pow (z + w) hp k,
    Ring.add_multichoose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.multichoose z i * Ring.multichoose w j)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
  simp [Nat.pow_div hik hp.pos, divisorPow_prime_pow _ hp]

/-- Bundled unit in `(ArithmeticFunction R)ˣ` corresponding to $\tau_z$, with explicit Dirichlet
inverse $\tau_{-z}$. -/
def divisorPowUnit (z : R) : (ArithmeticFunction R)ˣ where
  val := divisorPow z
  inv := divisorPow (-z)
  val_inv := by rw [divisorPow_mul, add_neg_cancel, divisorPow_zero_left]
  inv_val := by rw [divisorPow_mul, neg_add_cancel, divisorPow_zero_left]

/-- Coercion of `divisorPowUnit z` to `ArithmeticFunction R` recovers `divisorPow z`. -/
@[simp, grind =]
theorem val_divisorPowUnit (z : R) :
    ((divisorPowUnit z : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) = divisorPow z :=
  rfl

/-- Coercion of `(divisorPowUnit z)⁻¹` to `ArithmeticFunction R` recovers `divisorPow (-z)`. -/
@[simp, grind =]
theorem val_inv_divisorPowUnit (z : R) :
    (((divisorPowUnit z)⁻¹ : (ArithmeticFunction R)ˣ) : ArithmeticFunction R) = divisorPow (-z) :=
  rfl

/-- Explicit inversion formula `(divisorPowUnit z)⁻¹ = divisorPowUnit (-z)` in
`(ArithmeticFunction R)ˣ`. -/
theorem inv_divisorPowUnit (z : R) : (divisorPowUnit z)⁻¹ = divisorPowUnit (-z) := by
  ext; rfl

/-- At order $0$, `divisorPowUnit 0` is the identity unit $1$ in `(ArithmeticFunction R)ˣ`. -/
@[simp]
theorem divisorPowUnit_zero : divisorPowUnit (0 : R) = 1 := by
  ext; simp

/-- `divisorPowUnit` sends addition in $R$ to multiplication in `(ArithmeticFunction R)ˣ`. -/
theorem divisorPowUnit_add (z w : R) :
    divisorPowUnit (z + w) = divisorPowUnit z * divisorPowUnit w := by
  ext; simp

/-- At order $1$, `divisorPowUnit 1` equals `ArithmeticFunction.zetaUnit`. -/
theorem divisorPowUnit_one : divisorPowUnit (1 : R) = zetaUnit := by
  ext; simp

/-- Group homomorphism from `Multiplicative R` into the Dirichlet unit group
`(ArithmeticFunction R)ˣ` sending $\mathrm{ofAdd}(z) \mapsto \tau_z$. -/
def divisorPowMonoidHom : Multiplicative R →* (ArithmeticFunction R)ˣ where
  toFun x := divisorPowUnit x.toAdd
  map_one' := divisorPowUnit_zero
  map_mul' x y := divisorPowUnit_add x.toAdd y.toAdd

/-- Evaluation of `divisorPowMonoidHom` on `x : Multiplicative R`. -/
@[simp, grind =]
theorem divisorPowMonoidHom_apply (x : Multiplicative R) :
    divisorPowMonoidHom x = divisorPowUnit x.toAdd :=
  rfl

/-- Evaluation of `divisorPowMonoidHom` on `Multiplicative.ofAdd z`. -/
theorem divisorPowMonoidHom_ofAdd (z : R) :
    divisorPowMonoidHom (Multiplicative.ofAdd z) = divisorPowUnit z :=
  rfl

/-- The $k$-fold Dirichlet convolution power of $\tau_z$ equals $\tau_{k \cdot z}$. -/
theorem divisorPow_pow (z : R) (k : ℕ) : divisorPow z ^ k = divisorPow (k • z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, divisorPow_mul, succ_nsmul]

/-- At natural-number order $k \in \mathbb{N}$, $\tau_k = \zeta^k$ is the $k$-fold Piltz divisor
function. -/
theorem divisorPow_natCast (k : ℕ) : divisorPow (k : R) = (ζ : ArithmeticFunction R) ^ k := by
  rw [← divisorPow_one_left, divisorPow_pow, nsmul_one]

end CommRing

/-- Non-vacuity and distinctness witness in `ArithmeticFunction ℂ`: $\tau_1 \ne \tau_2$. -/
theorem divisorPow_one_ne_divisorPow_two_complex :
    divisorPow (1 : ℂ) ≠ divisorPow (2 : ℂ) := by
  intro h
  have h12 : (1 : ℂ) = 2 := divisorPow_injective h
  norm_num at h12

/-! ### Selberg's Logarithmic Identity for Generalized Divisor Powers -/

/-- **Selberg's logarithmic identity** (complex antidiagonal form): for every $z \in \mathbb{C}$
and $n \in \mathbb{N}$, $\tau_z(n) \log n = z \sum_{d m = n} \tau_z(d)\,\Lambda(m)$. -/
theorem divisorPow_mul_log (z : ℂ) (n : ℕ) :
    divisorPow z n * (Real.log n : ℂ) =
      z * ∑ x ∈ n.divisorsAntidiagonal, divisorPow z x.1 * (Λ x.2 : ℂ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    rw [divisorPow_prime_pow z hp k, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, ← mul_assoc, mul_comm (Ring.multichoose z k) (k : ℂ),
      ← Ring.mul_sum_range_multichoose, mul_assoc,
      Nat.sum_divisorsAntidiagonal (fun x y ↦ divisorPow z x * (Λ y : ℂ)),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ, Nat.div_self (pow_pos hp.pos k), vonMangoldt_apply_one,
      Complex.ofReal_zero, mul_zero, add_zero, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [Nat.pow_div hik.le hp.pos, divisorPow_prime_pow z hp i,
      vonMangoldt_apply_pow (Nat.sub_ne_zero_of_lt hik), vonMangoldt_apply_prime hp]
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
    have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
    have hsum (m : ℕ) :
        ∑ x ∈ m.divisorsAntidiagonal, divisorPow z x.1 * (Λ x.2 : ℂ) =
          ∑ d ∈ m.divisors with IsPrimePow d, divisorPow z (m / d) * (Λ d : ℂ) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun x y ↦ divisorPow z x * (Λ y : ℂ)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : IsPrimePow d
      · simp [hd]
      · simp [hd, vonMangoldt_eq_zero_iff.mpr hd]
    rw [divisorPow_mul_of_coprime z hab, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0),
      Complex.ofReal_add, mul_add, mul_right_comm (divisorPow z a) (divisorPow z b), iha,
      mul_assoc (divisorPow z a), ihb, hsum (a * b), hsum a, hsum b,
      Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hab), mul_add]
    congr 1
    · rw [mul_right_comm z _ (divisorPow z b), mul_assoc z (divisorPow z b), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hda : d ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [Nat.mul_div_right_comm hda,
        divisorPow_mul_of_coprime z (hab.coprime_div_left hda)]
      ring
    · rw [mul_left_comm (divisorPow z a) z, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdb : d ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [Nat.mul_div_assoc a hdb,
        divisorPow_mul_of_coprime z (hab.coprime_div_right hdb)]
      ring

/-- **Selberg's logarithmic identity** (real antidiagonal form): for every $r \in \mathbb{R}$ and
$n \in \mathbb{N}$, $\tau_r(n) \log n = r \sum_{d m = n} \tau_r(d)\,\Lambda(m)$. -/
theorem divisorPow_real_mul_log_eq_mul_sum_divisorsAntidiagonal (r : ℝ) (n : ℕ) :
    divisorPow r n * Real.log n =
      r * ∑ x ∈ n.divisorsAntidiagonal, divisorPow r x.1 * Λ x.2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, ofReal_divisorPow]
  exact divisorPow_mul_log (r : ℂ) n

/-- **Selberg's logarithmic identity** (real Dirichlet convolution form): for every
$r \in \mathbb{R}$ and $n \in \mathbb{N}$, $\tau_r(n) \log n = r\,(\tau_r * \Lambda)(n)$. -/
theorem divisorPow_real_mul_log (r : ℝ) (n : ℕ) :
    divisorPow r n * Real.log n = r * (divisorPow r * Λ) n :=
  divisorPow_real_mul_log_eq_mul_sum_divisorsAntidiagonal r n

/-- Bundled `ArithmeticFunction ℝ` form of Selberg's logarithmic identity:
$\mathrm{pmul}(\tau_r, \log) = r \cdot (\tau_r * \Lambda)$. -/
theorem pmul_log_divisorPow (r : ℝ) :
    (divisorPow r).pmul log = r • (divisorPow r * Λ) := by
  ext n
  exact divisorPow_real_mul_log r n

/-! ### Norm Domination and Subpolynomial Growth -/

private lemma multichoose_real_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (k : ℕ) :
    0 ≤ Ring.multichoose r₁ k ∧ Ring.multichoose r₁ k ≤ Ring.multichoose r₂ k := by
  have hpoch : 0 ≤ (ascPochhammer ℝ k).eval r₁ ∧
      (ascPochhammer ℝ k).eval r₁ ≤ (ascPochhammer ℝ k).eval r₂ := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast]
      exact ⟨mul_nonneg ih.1 (by positivity),
        mul_le_mul ih.2 (by linarith) (by positivity) (ih.1.trans ih.2)⟩
  have hf1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r₁ k
  have hf2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r₂ k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hf1 hf2
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  exact ⟨nonneg_of_mul_nonneg_right (hf1.symm ▸ hpoch.1) hfac,
    le_of_mul_le_mul_left (by linarith [hpoch.2]) hfac⟩

/-- For nonnegative real order $r \ge 0$, $\tau_r(n) \ge 0$ for every $n \in \mathbb{N}$. -/
theorem divisorPow_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ divisorPow r n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [divisorPow_apply_of_ne_zero r hn]
    exact Finset.prod_nonneg fun p _ ↦ (multichoose_real_mono hr le_rfl _).1

/-- Monotonicity of $\tau_r(n)$ with respect to nonnegative real orders $0 \le r_1 \le r_2$. -/
theorem divisorPow_mono_left {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (n : ℕ) :
    divisorPow r₁ n ≤ divisorPow r₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [divisorPow_apply_of_ne_zero r₁ hn, divisorPow_apply_of_ne_zero r₂ hn]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (multichoose_real_mono hr₁ hr _).1)
      fun p _ ↦ (multichoose_real_mono hr₁ hr _).2

/-- For positive real order $r > 0$ and $n \ne 0$, $\tau_r(n) > 0$. -/
theorem divisorPow_pos {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : n ≠ 0) : 0 < divisorPow r n := by
  rw [divisorPow_apply_of_ne_zero r hn]
  refine Finset.prod_pos fun p _ ↦ ?_
  have hf := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r (n.factorization p)
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hf
  exact pos_of_mul_pos_right (hf ▸ ascPochhammer_pos _ r hr)
    (Nat.cast_nonneg (n.factorization p).factorial)

/-- Complex norm majorization $|\tau_z(n)| \le \tau_{|z|}(n)$ for every $z \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
theorem norm_divisorPow_le (z : ℂ) (n : ℕ) : ‖divisorPow z n‖ ≤ divisorPow ‖z‖ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [divisorPow_apply_of_ne_zero z hn, divisorPow_apply_of_ne_zero ‖z‖ hn, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
  set k := n.factorization p
  have hpoch : ‖(ascPochhammer ℂ k).eval z‖ ≤ (ascPochhammer ℝ k).eval ‖z‖ := by
    induction k with
    | zero => simp
    | succ m ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, norm_mul]
      refine mul_le_mul ih ((norm_add_le z (m : ℂ)).trans_eq (by simp)) (norm_nonneg _) ?_
      exact (norm_nonneg _).trans ih
  have hf1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z k
  have hf2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖z‖ k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hf1 hf2
  have hnorm := congrArg (‖·‖) hf1
  rw [norm_mul, Complex.norm_natCast] at hnorm
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  exact le_of_mul_le_mul_left (by linarith) hfac

private lemma exists_divisorPow_natCast_le_mul_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, n ≠ 0 → divisorPow (m : ℝ) n ≤ C * (n : ℝ) ^ ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    rw [Nat.cast_zero, divisorPow_zero_left, one_mul]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hε.le
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · simp [hn1, h1.trans' zero_le_one]
  | succ m ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih (half_pos hε)
    obtain ⟨C₂, hC₂, h₂⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n hn ↦ ?_⟩
    have hconv : divisorPow ((m + 1 : ℕ) : ℝ) n = ∑ d ∈ n.divisors, divisorPow (m : ℝ) d := by
      rw [Nat.cast_add, Nat.cast_one, ← divisorPow_mul, divisorPow_one_left, coe_mul_zeta_apply]
    rw [hconv]
    calc
      ∑ d ∈ n.divisors, divisorPow (m : ℝ) d
        ≤ ∑ d ∈ n.divisors, (fun _ ↦ C₁ * (n : ℝ) ^ (ε / 2)) d := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          refine (h₁ d hd0).trans ?_
          gcongr
          exact_mod_cast Nat.divisor_le hd
      _ = (n.divisors.card : ℝ) * (C₁ * (n : ℝ) ^ (ε / 2)) := by simp
      _ ≤ (C₂ * (n : ℝ) ^ (ε / 2)) * (C₁ * (n : ℝ) ^ (ε / 2)) := by
          gcongr
          exact h₂ n
      _ = C₁ * C₂ * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
      _ = C₁ * C₂ * (n : ℝ) ^ ε := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), add_halves]

/-- **Subpolynomial growth of generalized divisor powers**: for every $z \in \mathbb{C}$ and
$\varepsilon > 0$, there exists $C > 0$ such that $|\tau_z(n)| \le C n^\varepsilon$ for all
$n \ge 1$. -/
theorem exists_norm_divisorPow_le_mul_rpow (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, n ≠ 0 → ‖divisorPow z n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_divisorPow_natCast_le_mul_rpow ⌈‖z‖⌉₊ hε
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  exact (norm_divisorPow_le z n).trans
    ((divisorPow_mono_left (norm_nonneg z) (Nat.le_ceil ‖z‖) n).trans (h n hn))

/-- Real-order specialization of `exists_norm_divisorPow_le_mul_rpow`: for every $r \in \mathbb{R}$
and $\varepsilon > 0$, there exists $C > 0$ such that $|\tau_r(n)| \le C n^\varepsilon$ for all
$n \ge 1$. -/
theorem exists_abs_divisorPow_le_mul_rpow (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, n ≠ 0 → |divisorPow r n| ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_norm_divisorPow_le_mul_rpow (r : ℂ) hε
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  simpa only [← ofReal_divisorPow, Complex.norm_real, Real.norm_eq_abs] using h n hn

end ArithmeticFunction

/-! ### Canonical Euler-Product Logarithm and Complex Powers of the Riemann Zeta Function -/

namespace Complex

/-- The canonical Euler-product logarithm $\mathcal{L}_\zeta(s) = \sum_{n=1}^\infty
\frac{\Lambda(n)}{\log n}\, n^{-s}$ of the Riemann zeta function on $\mathrm{Re}(s) > 1$. -/
noncomputable def logRiemannZeta (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (Λ n / Real.log n : ℂ)) s

/-- Defining formula for `Complex.logRiemannZeta`. -/
theorem logRiemannZeta_def (s : ℂ) :
    logRiemannZeta s = LSeries (fun n ↦ (Λ n / Real.log n : ℂ)) s :=
  rfl

/-- Bridge identifying `Complex.logRiemannZeta` with the `LSeries` of
`DirichletCharacter.eulerLogCoeff` for the trivial character modulo $1$. -/
theorem logRiemannZeta_eq_LSeries_eulerLogCoeff (s : ℂ) :
    logRiemannZeta s =
      LSeries (DirichletCharacter.eulerLogCoeff (1 : DirichletCharacter ℂ 1)) s := by
  rw [logRiemannZeta_def]
  congr 1 with n
  simp [DirichletCharacter.eulerLogCoeff_apply, MulChar.one_apply (isUnit_of_subsingleton _)]

/-- The canonical holomorphic complex power $\zeta(s)^z := \exp(z\,\mathcal{L}_\zeta(s))$ of the
Riemann zeta function on $\mathrm{Re}(s) > 1$. -/
noncomputable def riemannZetaPow (z s : ℂ) : ℂ :=
  Complex.exp (z * logRiemannZeta s)

/-- Defining formula for `Complex.riemannZetaPow`. -/
theorem riemannZetaPow_def (z s : ℂ) :
    riemannZetaPow z s = Complex.exp (z * logRiemannZeta s) :=
  rfl

/-- At exponent $0$, `riemannZetaPow 0 s = 1`. -/
@[simp, grind =]
theorem riemannZetaPow_zero_left (s : ℂ) : riemannZetaPow 0 s = 1 := by
  simp [riemannZetaPow_def]

/-- Addition of complex exponents in `Complex.riemannZetaPow` corresponds to multiplication. -/
@[simp]
theorem riemannZetaPow_add (z w s : ℂ) :
    riemannZetaPow (z + w) s = riemannZetaPow z s * riemannZetaPow w s := by
  rw [riemannZetaPow_def, riemannZetaPow_def, riemannZetaPow_def, add_mul, Complex.exp_add]

/-- Negating the exponent in `Complex.riemannZetaPow` takes the multiplicative inverse. -/
theorem riemannZetaPow_neg (z s : ℂ) :
    riemannZetaPow (-z) s = (riemannZetaPow z s)⁻¹ := by
  rw [riemannZetaPow_def, riemannZetaPow_def, neg_mul, Complex.exp_neg]

/-- `Complex.riemannZetaPow z s` never vanishes. -/
theorem riemannZetaPow_ne_zero (z s : ℂ) : riemannZetaPow z s ≠ 0 :=
  Complex.exp_ne_zero _

/-- `Complex.logRiemannZeta` is holomorphic on the open half-plane $\{s \in \mathbb{C} \mid
\mathrm{Re}(s) > 1\}$. -/
theorem differentiableOn_logRiemannZeta :
    DifferentiableOn ℂ logRiemannZeta {s : ℂ | 1 < s.re} := by
  simpa only [← funext logRiemannZeta_eq_LSeries_eulerLogCoeff] using
    DirichletCharacter.differentiableOn_LSeries_eulerLogCoeff (1 : DirichletCharacter ℂ 1)

/-- For every $z \in \mathbb{C}$, $s \mapsto \zeta(s)^z$ is holomorphic on
$\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1\}$. -/
theorem differentiableOn_riemannZetaPow (z : ℂ) :
    DifferentiableOn ℂ (riemannZetaPow z) {s : ℂ | 1 < s.re} :=
  (differentiableOn_logRiemannZeta.const_mul z).cexp

/-- On $\mathrm{Re}(s) > 1$, $\exp(\mathcal{L}_\zeta(s)) = \zeta(s)$. -/
theorem exp_logRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (logRiemannZeta s) = riemannZeta s :=
  riemannZeta_eq_exp_LSeries hs

/-- On $\mathrm{Re}(s) > 1$, `riemannZetaPow 1 s = riemannZeta s`. -/
@[simp]
theorem riemannZetaPow_one_left {s : ℂ} (hs : 1 < s.re) :
    riemannZetaPow 1 s = riemannZeta s := by
  rw [riemannZetaPow_def, one_mul, exp_logRiemannZeta hs]

/-- On $\mathrm{Re}(s) > 1$, $\mathcal{L}_\zeta(s) = \sum_p -\log(1 - p^{-s})$ over primes $p$. -/
theorem logRiemannZeta_eq_tsum_primes {s : ℂ} (hs : 1 < s.re) :
    logRiemannZeta s = ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s)) := by
  have h := (DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ 1) hs).symm
  simpa [logRiemannZeta_def, MulChar.one_apply (isUnit_of_subsingleton _)] using h

/-- Unconditional prime-series convergence `HasSum` for `Complex.logRiemannZeta` on
$\mathrm{Re}(s) > 1$. -/
theorem hasSum_primes_neg_log_logRiemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-s))) (logRiemannZeta s) := by
  have hp : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℂ) ^ (-s)) :=
    (summable_riemannZetaSummand hs).of_norm.subtype Nat.Prime
  rw [logRiemannZeta_eq_tsum_primes hs]
  exact hp.clog_one_sub.neg.hasSum

end Complex

/-! ### Dirichlet Series, Abscissa of Convergence, and Euler Product of `divisorPow` -/

namespace ArithmeticFunction

/-- For every $z \in \mathbb{C}$ and $\mathrm{Re}(s) > 1$, the Dirichlet series $L(\tau_z, s)$
converges absolutely. -/
theorem LSeriesSummable_divisorPow (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (divisorPow z ·) s := by
  set ε : ℝ := (s.re - 1) / 2 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC, hbound⟩ := exists_norm_divisorPow_le_mul_rpow z hε
  rw [LSeriesSummable, ← summable_norm_iff]
  refine ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; positivity
  · calc
      ‖divisorPow z n‖ / (n : ℝ) ^ s.re
        ≤ (C * (n : ℝ) ^ ε) / (n : ℝ) ^ s.re := by gcongr; exact hbound n hn
      _ = C * ((n : ℝ) ^ ε / (n : ℝ) ^ s.re) := mul_div_assoc C _ _
      _ = C * (n : ℝ) ^ (ε - s.re) := by
          rw [← Real.rpow_sub (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      _ = C * ((n : ℝ) ^ (1 + ε))⁻¹ := by
          rw [← Real.rpow_neg (Nat.cast_nonneg n)]
          congr 2; linarith

/-- **Exact abscissa of absolute convergence at positive real orders**: for $r > 0$ and
$s \in \mathbb{C}$, $L(\tau_r, s)$ is absolutely summable if and only if $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_divisorPow_iff {r : ℝ} (hr : 0 < r) {s : ℂ} :
    LSeriesSummable (divisorPow (r : ℂ) ·) s ↔ 1 < s.re := by
  refine ⟨fun hsum ↦ ?_, LSeriesSummable_divisorPow (r : ℂ)⟩
  have hp : Summable (fun p : Nat.Primes ↦ ‖LSeries.term (divisorPow (r : ℂ) ·) s (p : ℕ)‖) :=
    hsum.norm.subtype Nat.Prime
  have hp' : Summable (fun p : Nat.Primes ↦ r * (p : ℝ) ^ (-s.re)) := by
    refine hp.congr fun p ↦ ?_
    rw [LSeries.norm_term_eq, ite_eq_right p.prop.ne_zero, divisorPow_prime _ p.prop,
      Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg (p : ℕ))]
  have hp'' : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s.re)) := by
    simpa [inv_mul_cancel_left₀ hr.ne'] using hp'.mul_left r⁻¹
  linarith [Nat.Primes.summable_rpow.mp hp'']

/-- **Euler product for $L(\tau_z, s)$** (`HasProd` form): for $z \in \mathbb{C}$ and
$\mathrm{Re}(s) > 1$, $\prod_p (1 - p^{-s})^{-z}$ converges unconditionally to $L(\tau_z, s)$. -/
theorem LSeries_divisorPow_eulerProduct_hasProd (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) ^ (-z)) (LSeries (divisorPow z ·) s) := by
  let f : ℕ → ℂ := LSeries.term (divisorPow z ·) s
  have hf₀ : f 0 = 0 := LSeries.term_zero _ _
  have hf₁ : f 1 = 1 := by simp [f]
  have hmul {m n : ℕ} (hmn : m.Coprime n) : f (m * n) = f m * f n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [f]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    simp only [f, LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, divisorPow_mul_of_coprime z hmn, Nat.cast_mul]
    rw [Complex.natCast_mul_cpow, div_mul_div_comm]
  have hprod :=
    EulerProduct.eulerProduct_hasProd hf₁ hmul (LSeriesSummable_divisorPow z hs).norm hf₀
  suffices hfun :
      (fun p : Nat.Primes ↦ ∑' e : ℕ, f ((p : ℕ) ^ e)) =
        fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) ^ (-z) by
    rwa [hfun] at hprod
  ext p
  have hlocal : (fun e : ℕ ↦ f ((p : ℕ) ^ e)) =
      fun e : ℕ ↦ Ring.multichoose z e * ((p : ℂ) ^ (-s)) ^ e := by
    ext e
    have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
    have hpow := map_pow (riemannZetaSummandHom hs0) (p : ℕ) e
    simp only [riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk] at hpow
    dsimp only [f]
    rw [LSeries.term_of_ne_zero (pow_ne_zero e p.prop.ne_zero), divisorPow_prime_pow z p.prop e,
      div_eq_mul_inv, ← Complex.cpow_neg, hpow]
  have hpnorm : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    (Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
  rw [hlocal, (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one hpnorm).tsum_eq,
    one_div, ← Complex.cpow_neg]

/-- **Euler product for $L(\tau_z, s)$** (`tprod` form): for $z \in \mathbb{C}$ and
$\mathrm{Re}(s) > 1$, $\prod_p (1 - p^{-s})^{-z} = L(\tau_z, s)$. -/
theorem LSeries_divisorPow_eulerProduct_tprod (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) ^ (-z) = LSeries (divisorPow z ·) s :=
  (LSeries_divisorPow_eulerProduct_hasProd z hs).tprod_eq

/-- **Complex zeta-power identity**: for every $z \in \mathbb{C}$ and $\mathrm{Re}(s) > 1$,
$L(\tau_z, s) = \exp(z\,\mathcal{L}_\zeta(s)) = \zeta(s)^z$. -/
theorem LSeries_divisorPow_eq_riemannZetaPow (z : ℂ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (divisorPow z ·) s = Complex.riemannZetaPow z s := by
  have hlog := ((Complex.hasSum_primes_neg_log_logRiemannZeta hs).mul_left z).cexp
  have hcongr :
      (Complex.exp ∘ fun p : Nat.Primes ↦ z * -Complex.log (1 - (p : ℂ) ^ (-s))) =
        fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s)) ^ (-z) := by
    ext p
    simp only [Function.comp_apply]
    have hpnorm : ‖(p : ℂ) ^ (-s)‖ < 1 :=
      (Complex.norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
    have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 :=
      Units.val_oneSub _ hpnorm ▸ (Units.oneSub _ hpnorm).ne_zero
    rw [Complex.cpow_def_of_ne_zero hne]
    exact congrArg Complex.exp (by ring)
  rw [hcongr] at hlog
  exact (LSeries_divisorPow_eulerProduct_hasProd z hs).unique hlog

/-- For real order $r \in \mathbb{R}$ and real $s > 1$, $L(\tau_r, s)$ equals the positive real
power $(\mathrm{Re}\,\zeta(s))^r$ embedded in $\mathbb{C}$. -/
theorem LSeries_divisorPow_ofReal_eq_rpow (r : ℝ) {s : ℝ} (hs : 1 < s) :
    LSeries (divisorPow (r : ℂ) ·) (s : ℂ) = (((riemannZeta (s : ℂ)).re ^ r : ℝ) : ℂ) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hlog : Complex.logRiemannZeta (s : ℂ) = (Real.log (riemannZeta (s : ℂ)).re : ℂ) := by
    rw [log_riemannZeta_eq hs, Complex.logRiemannZeta_def, LSeries_def₀ (by simp),
      Complex.ofReal_tsum]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast, div_div, mul_comm (((n : ℂ) ^ (s : ℂ)))]
  have hzeta : 0 < (riemannZeta (s : ℂ)).re := by
    have hexp := Complex.exp_logRiemannZeta hs'
    rw [hlog, ← Complex.ofReal_exp] at hexp
    have hre := congrArg Complex.re hexp
    simpa [Complex.ofReal_re] using hre.symm ▸ Real.exp_pos _
  rw [LSeries_divisorPow_eq_riemannZetaPow (r : ℂ) hs', Complex.riemannZetaPow_def, hlog,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, Real.rpow_def_of_pos hzeta]

/-- Real part specialization of $L(\tau_r, s)$ for real order $r \in \mathbb{R}$ and real $s > 1$:
$\mathrm{Re}\,L(\tau_r, s) = (\mathrm{Re}\,\zeta(s))^r$. -/
theorem re_LSeries_divisorPow_ofReal (r : ℝ) {s : ℝ} (hs : 1 < s) :
    (LSeries (divisorPow (r : ℂ) ·) (s : ℂ)).re = (riemannZeta (s : ℂ)).re ^ r := by
  rw [LSeries_divisorPow_ofReal_eq_rpow r hs, Complex.ofReal_re]

end ArithmeticFunction

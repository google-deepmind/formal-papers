module

public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Analysis.CompactAbelianProjection.PolytorusAsymptotics
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Steinhaus Multiplicative Characters, Prime-Factor Shells, and Elementary Bounds

This module develops the foundational harmonic-analytic and multiplicative-number-theoretic core for
Steinhaus random multiplicative functions on the countable polytorus $\mathbb{T}^{\mathbb{N}} =
(\mathbb{N} \to \mathrm{Circle})$ equipped with its normalized Haar probability measure
`TauCeti.haarProb (ℕ → Circle)`:

1. **Prime enumeration, prime-exponent valuations, $\Omega$-shells, Steinhaus characters, and
   Dirichlet Sidon constants**: strictly increasing prime enumeration `nthPrime`, finitely supported
   prime-exponent vector `primeExpFinsupp`, homogeneous total-multiplicity shell `omegaShell` and
   ball `omegaBall`, Steinhaus monomial character `steinhausChar`, first absolute moments
   `steinhausFirstMoment` and `steinhausIntervalMoment`, character spectrum `dirichletSpectrum`,
   and finite Sidon constant `dirichletSidonConstant`.
2. **Finite-prime torus pushforward bridge**: coordinate truncation `truncTorus` pushing
   `TauCeti.haarProb (ℕ → Circle)` forward to `TauCeti.haarProb (Fin r → Circle)`, truncated
   exponent vectors `truncExpVec`, prime-index support bounds via `Nat.primeCounting`, and exact
   identifications of `steinhausFirstMoment` and `dirichletSidonConstant` with finite-dimensional
   polytorus integrals and `PontryaginDual.torusSpectrum` Sidon constants.
3. **Second moment, exact small-$x$ evaluations, and Weissler bounded-$\Omega$ bounds**: Parseval
   second-moment identity, $1 \le M_1(J) \le \sqrt{|J|}$ on nonempty subsets of $\mathbb{N}_+$,
   exact evaluations $M_1(\{1\}) = 1$ and $M_1(\{1, 2\}) = 4 / \pi$, and the universal Weissler
   hypercontractive lower bound $2^{-m/2}\sqrt{|J|} \le M_1(J) \le \sqrt{|J|}$ for $\Omega(n) \le m$
   on $J$.
4. **Hypothesis-sharpness obstructions at $m = 0$ and above $2 \log\log x$**: degeneration of
   `omegaShell 0 x` to `{1}`, exact evaluation along dyadic powers $x_m = 2^m$ where the
   Sathe–Selberg main term tends to $0$, and exponential blow-up inside the logarithmic scale
   $m = 8k + 1$, $x_k = \exp(\exp k)$.
5. **Elementary Dirichlet Sidon bounds and prime-shell Sidon exactness**: two-sided bounds
   $1 \le \mathrm{Sid}_{\mathrm{Dir}}(J) \le \sqrt{|J|}$ on nonempty subsets of $\mathbb{N}_+$ and
   exact evaluation $\mathrm{Sid}_{\mathrm{Dir}}(N_\Omega(1, x)) = 1$ for all $x \ge 2$.

## Main declarations

- `SteinhausMultiplicative.nthPrime`, `SteinhausMultiplicative.primeExpFinsupp`,
  `SteinhausMultiplicative.omegaShell`, `SteinhausMultiplicative.omegaBall`,
  `SteinhausMultiplicative.steinhausChar`, `SteinhausMultiplicative.steinhausFirstMoment`,
  `SteinhausMultiplicative.steinhausIntervalMoment`, `SteinhausMultiplicative.dirichletSpectrum`,
  `SteinhausMultiplicative.dirichletSidonConstant`
- `SteinhausMultiplicative.truncTorus`, `SteinhausMultiplicative.map_truncTorus_haarProb`,
  `SteinhausMultiplicative.truncExpVec`, `SteinhausMultiplicative.exists_prime_index_bound`,
  `SteinhausMultiplicative.steinhausFirstMoment_eq_torus_integral`,
  `SteinhausMultiplicative.dirichletSidonConstant_eq_torus_sidonConstant`,
  `SteinhausMultiplicative.image_truncExpVec_omegaShell_one`
- `SteinhausMultiplicative.integral_norm_sq_steinhausChar_sum`,
  `SteinhausMultiplicative.steinhausFirstMoment_bounds_of_nonempty`,
  `SteinhausMultiplicative.steinhausFirstMoment_pair_one_two`,
  `SteinhausMultiplicative.steinhausIntervalMoment_eq_four_div_pi`,
  `SteinhausMultiplicative.steinhausFirstMoment_bounds_of_cardFactors_le`
- `SteinhausMultiplicative.omegaShell_zero`,
  `SteinhausMultiplicative.tendsto_steinhausFirstMoment_omegaShell_zero_div_sqrt`,
  `SteinhausMultiplicative.omegaShell_two_pow`,
  `SteinhausMultiplicative.tendsto_satheSelberg_scale_two_pow_zero`,
  `SteinhausMultiplicative.tendsto_omegaShell_two_pow_ratio_atTop`,
  `SteinhausMultiplicative.tendsto_omegaShell_log_scale_ratio_atTop`
- `SteinhausMultiplicative.dirichletSidonConstant_bounds_of_nonempty`,
  `SteinhausMultiplicative.dirichletSidonConstant_omegaShell_one`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal Real

namespace SteinhausMultiplicative

/-! ### 1. Prime Enumeration, Prime-Exponent Vectors, $\Omega$-Shells, and Steinhaus Characters -/

/-- Strictly increasing $0$-indexed enumeration of the rational primes ($p_0 = 2, p_1 = 3, \dots$).
-/
def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- Defining formula for `nthPrime`. -/
theorem nthPrime_def (k : ℕ) : nthPrime k = Nat.nth Nat.Prime k := by rfl

/-- Every `nthPrime k` is a prime number. -/
theorem prime_nthPrime (k : ℕ) : (nthPrime k).Prime := Nat.prime_nth_prime k

/-- Every `nthPrime k` is at least `2`. -/
theorem two_le_nthPrime (k : ℕ) : 2 ≤ nthPrime k := (prime_nthPrime k).two_le

/-- The prime enumeration `nthPrime` is strictly monotone on `ℕ`. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- The $0$-th prime in `nthPrime` is `2`. -/
@[simp] theorem nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two

/-- The $1$-st prime in `nthPrime` is `3`. -/
@[simp] theorem nthPrime_one : nthPrime 1 = 3 := Nat.nth_prime_one_eq_three

/-- Every rational prime `p` occurs as `nthPrime k` for a natural index `k`. -/
theorem exists_nthPrime_eq_of_prime {p : ℕ} (hp : p.Prime) : ∃ k : ℕ, nthPrime k = p :=
  ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩

/-- A prime `nthPrime k` satisfies `nthPrime k ≤ N` if and only if `k < Nat.primeCounting N`. -/
theorem nthPrime_le_iff_lt_primeCounting {k N : ℕ} :
    nthPrime k ≤ N ↔ k < Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting']
  refine ⟨fun hle ↦ ?_, fun hlt ↦ Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hlt)⟩
  have hcnt := Nat.count_monotone Nat.Prime (Nat.add_le_add_right hle 1)
  rw [Nat.count_succ, nthPrime_def, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcnt
  simp only [Nat.prime_nth_prime k, ↓reduceIte] at hcnt
  omega

/-- Finitely supported prime-exponent valuation vector $k \mapsto v_{p_k}(n) \in \mathbb{Z}$
associated to a natural number `n` (sending both `0` and `1` to `0`). -/
def primeExpFinsupp (n : ℕ) : ℕ →₀ ℤ :=
  (n.factorization.comapDomain nthPrime nthPrime_strictMono.injective.injOn).mapRange
    Int.ofNat rfl

/-- Defining formula for `primeExpFinsupp`. -/
theorem primeExpFinsupp_def (n : ℕ) :
    primeExpFinsupp n =
      (n.factorization.comapDomain nthPrime nthPrime_strictMono.injective.injOn).mapRange
        Int.ofNat rfl := by rfl

/-- Pointwise evaluation of `primeExpFinsupp n` at prime index `k`. -/
@[simp, grind =]
theorem primeExpFinsupp_apply (n k : ℕ) :
    primeExpFinsupp n k = (n.factorization (nthPrime k) : ℤ) := by
  simp [primeExpFinsupp_def]

/-- Every coordinate of `primeExpFinsupp n` is nonnegative. -/
theorem primeExpFinsupp_nonneg (n k : ℕ) : 0 ≤ primeExpFinsupp n k := by
  rw [primeExpFinsupp_apply]; exact Int.natCast_nonneg _

/-- At `0`, `primeExpFinsupp` vanishes identically. -/
@[simp] theorem primeExpFinsupp_zero : primeExpFinsupp 0 = 0 := by ext k; simp

/-- At `1`, `primeExpFinsupp` vanishes identically. -/
@[simp] theorem primeExpFinsupp_one : primeExpFinsupp 1 = 0 := by ext k; simp

/-- Complete additivity of `primeExpFinsupp` on nonzero natural numbers:
$\alpha(a b) = \alpha(a) + \alpha(b)$. -/
theorem primeExpFinsupp_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeExpFinsupp (a * b) = primeExpFinsupp a + primeExpFinsupp b := by
  ext k; simp [Nat.factorization_mul ha hb]

/-- Power scaling of `primeExpFinsupp`: $\alpha(n^m) = m \cdot \alpha(n)$. -/
theorem primeExpFinsupp_pow (n m : ℕ) :
    primeExpFinsupp (n ^ m) = m • primeExpFinsupp n := by
  ext k; simp [Nat.factorization_pow]

/-- At the $k$-th prime `nthPrime k`, `primeExpFinsupp` equals the $k$-th standard basis vector
`Finsupp.single k 1`. -/
theorem primeExpFinsupp_prime (k : ℕ) :
    primeExpFinsupp (nthPrime k) = Finsupp.single k 1 := by
  ext j
  by_cases hkj : k = j
  · subst hkj; simp [(prime_nthPrime k).factorization]
  · have hne : nthPrime k ≠ nthPrime j := nthPrime_strictMono.injective.ne hkj
    simp [(prime_nthPrime k).factorization, hkj, hne]

/-- The sum of absolute prime-exponent entries of `primeExpFinsupp n` equals the total prime-factor
multiplicity `ArithmeticFunction.cardFactors n` ($\Omega(n)$). -/
theorem sum_primeExpFinsupp_eq_cardFactors (n : ℕ) :
    (∑ k ∈ (primeExpFinsupp n).support, (primeExpFinsupp n k).natAbs) =
      ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
  refine Finset.sum_bij (fun k _ ↦ nthPrime k) ?_ (fun _ _ _ _ h ↦ nthPrime_strictMono.injective h)
    ?_ (fun k _ ↦ by rw [primeExpFinsupp_apply, Int.natAbs_natCast])
  · intro k hk
    rw [Finsupp.mem_support_iff, primeExpFinsupp_apply, Nat.cast_ne_zero] at hk
    exact Finsupp.mem_support_iff.mpr hk
  · intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
    obtain ⟨k, rfl⟩ := exists_nthPrime_eq_of_prime hp_prime
    refine ⟨k, ?_, rfl⟩
    rw [Finsupp.mem_support_iff, primeExpFinsupp_apply, Nat.cast_ne_zero]
    exact Finsupp.mem_support_iff.mp hp

/-- Integer-valued sum of `primeExpFinsupp n` over its support equals
`(ArithmeticFunction.cardFactors n : ℤ)`. -/
theorem sum_coe_primeExpFinsupp_eq_cardFactors (n : ℕ) :
    (∑ k ∈ (primeExpFinsupp n).support, primeExpFinsupp n k) =
      (ArithmeticFunction.cardFactors n : ℤ) := by
  rw [← sum_primeExpFinsupp_eq_cardFactors n, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (Int.natAbs_of_nonneg (primeExpFinsupp_nonneg n k)).symm

/-- Unique prime factorization makes `primeExpFinsupp` injective on positive integers. -/
theorem primeExpFinsupp_eq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    primeExpFinsupp a = primeExpFinsupp b ↔ a = b := by
  refine ⟨fun h ↦ Nat.factorization_inj (Nat.pos_iff_ne_zero.mp ha)
    (Nat.pos_iff_ne_zero.mp hb) ?_, fun h ↦ h ▸ rfl⟩
  ext p
  by_cases hp : p.Prime
  · obtain ⟨k, rfl⟩ := exists_nthPrime_eq_of_prime hp
    simpa only [primeExpFinsupp_apply, Nat.cast_inj] using congrArg (fun f : ℕ →₀ ℤ ↦ f k) h
  · rw [Nat.factorization_eq_zero_of_not_prime a hp, Nat.factorization_eq_zero_of_not_prime b hp]

/-- Homogeneous total-multiplicity shell
$N_\Omega(m, x) = \{n \in \mathbb{N}_+ : n \le x \text{ and } \Omega(n) = m\}$. -/
def omegaShell (m : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ArithmeticFunction.cardFactors n = m

/-- Defining formula for `omegaShell`. -/
theorem omegaShell_def (m : ℕ) (x : ℝ) :
    omegaShell m x = (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ArithmeticFunction.cardFactors n = m := by
  rfl

private lemma mem_Icc_one_floor_iff {x : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ x := by
  rw [Finset.mem_Icc]
  refine ⟨fun ⟨hn1, hle⟩ ↦ ?_, fun ⟨hn1, hnx⟩ ↦ ⟨hn1, Nat.le_floor hnx⟩⟩
  have hx0 : 0 ≤ x := by
    by_contra hneg; rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hle; omega
  exact ⟨hn1, (Nat.cast_le.mpr hle).trans (Nat.floor_le hx0)⟩

/-- Membership characterization for `omegaShell m x`. -/
@[simp, grind =]
theorem mem_omegaShell {m : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ omegaShell m x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ArithmeticFunction.cardFactors n = m := by
  rw [omegaShell_def, Finset.mem_filter, mem_Icc_one_floor_iff, and_assoc]

/-- When $x < 1$, the homogeneous shell `omegaShell m x` is empty. -/
theorem omegaShell_of_lt_one {m : ℕ} {x : ℝ} (hx : x < 1) : omegaShell m x = ∅ := by
  ext n; simp only [mem_omegaShell, Finset.notMem_empty, iff_false, not_and]
  intro hn1 hnx; linarith [Nat.one_le_cast (α := ℝ).mpr hn1]

/-- Monotonicity of `omegaShell m x` in the cutoff `x`. -/
theorem omegaShell_mono {m : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    omegaShell m x ⊆ omegaShell m y := fun _ hn ↦ by
  obtain ⟨hn1, hnx, hΩ⟩ := mem_omegaShell.mp hn
  exact mem_omegaShell.mpr ⟨hn1, hnx.trans hxy, hΩ⟩

/-- Bounded total-multiplicity ball
$N_\Omega(\le m, x) = \{n \in \mathbb{N}_+ : n \le x \text{ and } \Omega(n) \le m\}$. -/
def omegaBall (m : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ArithmeticFunction.cardFactors n ≤ m

/-- Defining formula for `omegaBall`. -/
theorem omegaBall_def (m : ℕ) (x : ℝ) :
    omegaBall m x = (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ ArithmeticFunction.cardFactors n ≤ m := by
  rfl

/-- Membership characterization for `omegaBall m x`. -/
@[simp, grind =]
theorem mem_omegaBall {m : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ omegaBall m x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x ∧ ArithmeticFunction.cardFactors n ≤ m := by
  rw [omegaBall_def, Finset.mem_filter, mem_Icc_one_floor_iff, and_assoc]

/-- When $x < 1$, the bounded-multiplicity ball `omegaBall m x` is empty. -/
theorem omegaBall_of_lt_one {m : ℕ} {x : ℝ} (hx : x < 1) : omegaBall m x = ∅ := by
  ext n; simp only [mem_omegaBall, Finset.notMem_empty, iff_false, not_and]
  intro hn1 hnx; linarith [Nat.one_le_cast (α := ℝ).mpr hn1]

/-- Inclusion `omegaShell m x ⊆ omegaBall m x`. -/
theorem omegaShell_subset_omegaBall (m : ℕ) (x : ℝ) :
    omegaShell m x ⊆ omegaBall m x := fun _ hn ↦ by
  obtain ⟨hn1, hnx, hΩ⟩ := mem_omegaShell.mp hn
  exact mem_omegaBall.mpr ⟨hn1, hnx, hΩ.le⟩

/-- Joint monotonicity of `omegaBall m x` in both `m` and `x`. -/
theorem omegaBall_mono {m₁ m₂ : ℕ} {x y : ℝ} (hm : m₁ ≤ m₂) (hxy : x ≤ y) :
    omegaBall m₁ x ⊆ omegaBall m₂ y := fun _ hn ↦ by
  obtain ⟨hn1, hnx, hΩ⟩ := mem_omegaBall.mp hn
  exact mem_omegaBall.mpr ⟨hn1, hnx.trans hxy, hΩ.trans hm⟩

/-- The multiplicity-`1` shell `omegaShell 1 x` coincides with `Nat.primesLE ⌊x⌋₊`. -/
theorem omegaShell_one_eq_primesLE (x : ℝ) : omegaShell 1 x = Nat.primesLE ⌊x⌋₊ := by
  ext n
  rw [omegaShell_def, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE,
    ArithmeticFunction.cardFactors_eq_one_iff_prime]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩

/-- The cardinality of `omegaShell 1 x` equals `Nat.primeCounting ⌊x⌋₊`. -/
@[simp]
theorem card_omegaShell_one (x : ℝ) : (omegaShell 1 x).card = Nat.primeCounting ⌊x⌋₊ := by
  rw [omegaShell_one_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

/-- Steinhaus multiplicative character $\chi_n \in \widehat{\mathbb{T}^{\mathbb{N}}}$ sending
$z = (z_k)_{k \ge 0}$ to $\prod_{k \ge 0} z_k^{v_{p_k}(n)}$. -/
def steinhausChar (n : ℕ) : PontryaginDual (ℕ → Circle) :=
  PontryaginDual.piCircleMonomial (primeExpFinsupp n)

/-- Defining formula for `steinhausChar`. -/
theorem steinhausChar_def (n : ℕ) :
    steinhausChar n = PontryaginDual.piCircleMonomial (primeExpFinsupp n) := by rfl

/-- Evaluation of `steinhausChar n` at $z \in \mathbb{T}^{\mathbb{N}}$. -/
@[simp, grind =]
theorem steinhausChar_apply (n : ℕ) (z : ℕ → Circle) :
    steinhausChar n z = (primeExpFinsupp n).prod fun k e ↦ z k ^ e := by
  rw [steinhausChar_def, PontryaginDual.piCircleMonomial_apply]

/-- At `0`, `steinhausChar` is the trivial character `1`. -/
@[simp] theorem steinhausChar_zero : steinhausChar 0 = 1 := by
  rw [steinhausChar_def, primeExpFinsupp_zero, PontryaginDual.piCircleMonomial_zero]

/-- At `1`, `steinhausChar` is the trivial character `1`. -/
@[simp] theorem steinhausChar_one : steinhausChar 1 = 1 := by
  rw [steinhausChar_def, primeExpFinsupp_one, PontryaginDual.piCircleMonomial_zero]

/-- Complete multiplicativity of `steinhausChar` on nonzero natural numbers:
$\chi_{a b} = \chi_a \chi_b$. -/
theorem steinhausChar_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    steinhausChar (a * b) = steinhausChar a * steinhausChar b := by
  rw [steinhausChar_def, steinhausChar_def, steinhausChar_def, primeExpFinsupp_mul ha hb,
    PontryaginDual.piCircleMonomial_add]

/-- Power rule $\chi_{n^m} = \chi_n^m$ for all natural numbers `n` and `m`. -/
theorem steinhausChar_pow (n m : ℕ) : steinhausChar (n ^ m) = steinhausChar n ^ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [zero_pow hm]
  · induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, steinhausChar_mul (pow_ne_zero k hn) hn, ih, pow_succ]

/-- At the $k$-th prime `nthPrime k`, `steinhausChar (nthPrime k)` is the $k$-th coordinate
projection $z \mapsto z_k$. -/
theorem steinhausChar_nthPrime_apply (k : ℕ) (z : ℕ → Circle) :
    steinhausChar (nthPrime k) z = z k := by
  rw [steinhausChar_def, primeExpFinsupp_prime, PontryaginDual.piCircleMonomial_single_apply,
    zpow_one]

/-- Injectivity of `steinhausChar` on positive integers. -/
theorem steinhausChar_eq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    steinhausChar a = steinhausChar b ↔ a = b := by
  rw [steinhausChar_def, steinhausChar_def, PontryaginDual.piCircleMonomial_injective.eq_iff,
    primeExpFinsupp_eq_iff ha hb]

/-- Steinhaus first absolute moment
$M_1(J) = \int_{\mathbb{T}^{\mathbb{N}}} \|\sum_{n \in J} \chi_n(z)\|\,d\mu(z)$ over a finite
subset $J \subseteq \mathbb{N}$. -/
def steinhausFirstMoment (J : Finset ℕ) : ℝ :=
  ∫ z : ℕ → Circle, ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖ ∂TauCeti.haarProb (ℕ → Circle)

/-- Defining formula for `steinhausFirstMoment`. -/
theorem steinhausFirstMoment_def (J : Finset ℕ) :
    steinhausFirstMoment J =
      ∫ z : ℕ → Circle, ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖ ∂TauCeti.haarProb (ℕ → Circle) := by
  rfl

/-- Nonnegativity of `steinhausFirstMoment J`. -/
theorem steinhausFirstMoment_nonneg (J : Finset ℕ) : 0 ≤ steinhausFirstMoment J := by
  rw [steinhausFirstMoment_def]; exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Full-interval Steinhaus first moment $M_1(x) = M_1(\{n \in \mathbb{N}_+ : n \le x\})$. -/
def steinhausIntervalMoment (x : ℝ) : ℝ := steinhausFirstMoment (Finset.Icc 1 ⌊x⌋₊)

/-- Defining formula for `steinhausIntervalMoment`. -/
theorem steinhausIntervalMoment_def (x : ℝ) :
    steinhausIntervalMoment x = steinhausFirstMoment (Finset.Icc 1 ⌊x⌋₊) := by rfl

/-- Finite Steinhaus character spectrum $\{\chi_n : n \in J\} \subseteq
\widehat{\mathbb{T}^{\mathbb{N}}}$ attached to $J \subseteq \mathbb{N}$. -/
def dirichletSpectrum (J : Finset ℕ) : Finset (PontryaginDual (ℕ → Circle)) :=
  @Finset.image _ _ (Classical.decEq _) steinhausChar J

/-- Defining formula for `dirichletSpectrum`. -/
theorem dirichletSpectrum_def (J : Finset ℕ) :
    dirichletSpectrum J = @Finset.image _ _ (Classical.decEq _) steinhausChar J := by rfl

/-- Membership characterization for `dirichletSpectrum J`. -/
@[simp, grind =]
theorem mem_dirichletSpectrum_iff {J : Finset ℕ} {χ : PontryaginDual (ℕ → Circle)} :
    χ ∈ dirichletSpectrum J ↔ ∃ n ∈ J, steinhausChar n = χ := by
  rw [dirichletSpectrum_def, @Finset.mem_image]

/-- Identification of `dirichletSpectrum J` with `J.image steinhausChar` under any `DecidableEq`
instance on `PontryaginDual (ℕ → Circle)`. -/
theorem dirichletSpectrum_eq_image [DecidableEq (PontryaginDual (ℕ → Circle))] (J : Finset ℕ) :
    dirichletSpectrum J = J.image steinhausChar := by ext χ; simp

/-- The character spectrum of the empty index set is empty. -/
@[simp] theorem dirichletSpectrum_empty : dirichletSpectrum ∅ = ∅ := by ext χ; simp

/-- `dirichletSpectrum J` is nonempty if and only if `J` is nonempty. -/
theorem dirichletSpectrum_nonempty {J : Finset ℕ} :
    (dirichletSpectrum J).Nonempty ↔ J.Nonempty := by
  simp only [Finset.Nonempty, mem_dirichletSpectrum_iff]
  exact ⟨fun ⟨_, n, hn, _⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨steinhausChar n, n, hn, rfl⟩⟩

/-- Monotonicity of `dirichletSpectrum` under inclusion of index sets. -/
theorem dirichletSpectrum_mono {J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂) :
    dirichletSpectrum J₁ ⊆ dirichletSpectrum J₂ := fun _ hχ ↦ by
  obtain ⟨n, hn, rfl⟩ := mem_dirichletSpectrum_iff.mp hχ
  exact mem_dirichletSpectrum_iff.mpr ⟨n, h hn, rfl⟩

/-- When $J \subseteq \mathbb{N}_+$, `dirichletSpectrum J` has cardinality $|J|$. -/
theorem card_dirichletSpectrum {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    (dirichletSpectrum J).card = J.card := by
  classical
  rw [dirichletSpectrum_eq_image]
  exact Finset.card_image_of_injOn fun a ha b hb h ↦ (steinhausChar_eq_iff (hJ a ha) (hJ b hb)).mp h

/-- Sidon constant $\mathrm{Sid}_{\mathrm{Dir}}(J) = \mathrm{Sid}(\{\chi_n : n \in J\})$ of the
Steinhaus character spectrum supported on $J$. -/
def dirichletSidonConstant (J : Finset ℕ) : ℝ :=
  PontryaginDual.sidonConstant (dirichletSpectrum J)

/-- Defining formula for `dirichletSidonConstant`. -/
theorem dirichletSidonConstant_def (J : Finset ℕ) :
    dirichletSidonConstant J = PontryaginDual.sidonConstant (dirichletSpectrum J) := by rfl

/-- Agreement of `dirichletSidonConstant J` with
`PontryaginDual.sidonConstant (J.image steinhausChar)` under any `DecidableEq` instance. -/
theorem dirichletSidonConstant_eq_sidonConstant_image
    [DecidableEq (PontryaginDual (ℕ → Circle))] (J : Finset ℕ) :
    dirichletSidonConstant J = PontryaginDual.sidonConstant (J.image steinhausChar) := by
  rw [dirichletSidonConstant_def, dirichletSpectrum_eq_image]

/-- The Dirichlet Sidon constant of the empty set is `0`. -/
@[simp] theorem dirichletSidonConstant_empty : dirichletSidonConstant ∅ = 0 := by
  rw [dirichletSidonConstant_def, dirichletSpectrum_empty, PontryaginDual.sidonConstant_empty]

/-- Monotonicity of `dirichletSidonConstant` under subset inclusion. -/
theorem dirichletSidonConstant_mono {J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂) :
    dirichletSidonConstant J₁ ≤ dirichletSidonConstant J₂ :=
  PontryaginDual.sidonConstant_mono (dirichletSpectrum_mono h)

/-! ### 2. Finite-Prime Torus Pushforward Bridge -/

/-- Coordinate projection $\mathbb{T}^{\mathbb{N}} \to \mathbb{T}^r$ onto the first `r` prime
coordinates. -/
def truncTorus (r : ℕ) (z : ℕ → Circle) : Fin r → Circle := fun j ↦ z j.val

/-- Defining formula for `truncTorus`. -/
theorem truncTorus_def (r : ℕ) (z : ℕ → Circle) : truncTorus r z = fun j ↦ z j.val := by rfl

/-- Coordinate evaluation of `truncTorus r z`. -/
@[simp, grind =]
theorem truncTorus_apply (r : ℕ) (z : ℕ → Circle) (j : Fin r) : truncTorus r z j = z j.val := by rfl

/-- Continuity of the coordinate truncation `truncTorus r`. -/
theorem continuous_truncTorus (r : ℕ) : Continuous (truncTorus r) :=
  continuous_pi fun j ↦ continuous_apply j.val

private def extendTorus (r : ℕ) (w : Fin r → Circle) : ℕ → Circle :=
  fun k ↦ if hk : k < r then w ⟨k, hk⟩ else 1

private lemma truncTorus_extendTorus (r : ℕ) (w : Fin r → Circle) :
    truncTorus r (extendTorus r w) = w := by ext j; simp [extendTorus, j.isLt]

/-- Surjectivity of `truncTorus r`. -/
theorem truncTorus_surjective (r : ℕ) : Function.Surjective (truncTorus r) :=
  fun w ↦ ⟨extendTorus r w, truncTorus_extendTorus r w⟩

/-- Bundled continuous multiplicative homomorphism form of `truncTorus r`. -/
def truncTorusContinuousMonoidHom (r : ℕ) : (ℕ → Circle) →ₜ* (Fin r → Circle) where
  toFun := truncTorus r
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_truncTorus r

/-- Evaluation of `truncTorusContinuousMonoidHom r`. -/
@[simp]
theorem truncTorusContinuousMonoidHom_apply (r : ℕ) (z : ℕ → Circle) :
    truncTorusContinuousMonoidHom r z = truncTorus r z := by rfl

/-- Coordinate projection `truncTorus r` pushes `TauCeti.haarProb (ℕ → Circle)` forward to
`TauCeti.haarProb (Fin r → Circle)`. -/
theorem map_truncTorus_haarProb (r : ℕ) :
    Measure.map (truncTorus r) (TauCeti.haarProb (ℕ → Circle)) =
      TauCeti.haarProb (Fin r → Circle) := by
  let μ : Measure (Fin r → Circle) := (TauCeti.haarProb (ℕ → Circle)).map (truncTorus r)
  have hmeas : Measurable (truncTorus r) := (continuous_truncTorus r).measurable
  have : μ.IsMulLeftInvariant := ⟨fun w₀ ↦ by
    let z₀ : ℕ → Circle := extendTorus r w₀
    have hmeas_w : Measurable (fun w : Fin r → Circle ↦ w₀ * w) :=
      (continuous_const.mul continuous_id).measurable
    have hmeas_z : Measurable (fun z : ℕ → Circle ↦ z₀ * z) :=
      (continuous_const.mul continuous_id).measurable
    have hcomm : ((fun w : Fin r → Circle ↦ w₀ * w) ∘ truncTorus r) =
        (truncTorus r ∘ fun z : ℕ → Circle ↦ z₀ * z) := by
      funext z j; simp [z₀, extendTorus, j.isLt]
    calc μ.map (w₀ * ·)
        = (TauCeti.haarProb (ℕ → Circle)).map ((w₀ * ·) ∘ truncTorus r) :=
          Measure.map_map hmeas_w hmeas
      _ = (TauCeti.haarProb (ℕ → Circle)).map (truncTorus r ∘ (z₀ * ·)) := by rw [hcomm]
      _ = ((TauCeti.haarProb (ℕ → Circle)).map (z₀ * ·)).map (truncTorus r) :=
          (Measure.map_map hmeas hmeas_z).symm
      _ = μ := by rw [map_mul_left_eq_self]⟩
  have huniv : μ univ = (TauCeti.haarProb (Fin r → Circle)) univ := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  exact isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb (Fin r → Circle)) huniv

/-- Truncation of `primeExpFinsupp n` to its first `r` prime-index coordinates in `Fin r → ℤ`. -/
def truncExpVec (r : ℕ) (n : ℕ) : Fin r → ℤ := fun j ↦ primeExpFinsupp n j.val

/-- Defining formula for `truncExpVec`. -/
theorem truncExpVec_def (r : ℕ) (n : ℕ) : truncExpVec r n = fun j ↦ primeExpFinsupp n j.val := by
    rfl

/-- Coordinate evaluation of `truncExpVec r n`. -/
@[simp, grind =]
theorem truncExpVec_apply (r : ℕ) (n : ℕ) (j : Fin r) :
    truncExpVec r n j = primeExpFinsupp n j.val := by rfl

/-- For every natural number `n ≤ N`, all prime-exponent coordinates at indices
`k ≥ Nat.primeCounting N` vanish. -/
theorem primeExpFinsupp_eq_zero_of_le {n N k : ℕ} (hn : n ≤ N) (hk : Nat.primeCounting N ≤ k) :
    primeExpFinsupp n k = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [primeExpFinsupp_apply, Int.ofNat_eq_zero]
    by_contra hfac
    have hdvd : nthPrime k ∣ n :=
      Nat.dvd_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hfac)
    have hle : nthPrime k ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans hn
    exact absurd (nthPrime_le_iff_lt_primeCounting.mp hle) (not_lt.mpr hk)

/-- Every finite subset `J : Finset ℕ` admits a finite prime-index bound `r` beyond which
`primeExpFinsupp n` vanishes for all `n ∈ J` (specifically `r = Nat.primeCounting (J.sup id)`). -/
theorem exists_prime_index_bound (J : Finset ℕ) :
    ∃ r : ℕ, ∀ n ∈ J, ∀ k ≥ r, primeExpFinsupp n k = 0 :=
  ⟨Nat.primeCounting (J.sup id), fun _ hn _ hk ↦
    primeExpFinsupp_eq_zero_of_le (Finset.le_sup (f := id) hn) hk⟩

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Circle.coe_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

private lemma steinhausChar_eq_pullback_torus {r n : ℕ}
    (hr : ∀ k ≥ r, primeExpFinsupp n k = 0) (z : ℕ → Circle) :
    steinhausChar n z =
      PaperLib.PontryaginDual.piChar
        (fun j : Fin r ↦ PontryaginDual.zpowHom (truncExpVec r n j)) (truncTorus r z) := by
  rw [steinhausChar_apply, Finsupp.prod, PaperLib.PontryaginDual.piChar_apply]
  simp only [PontryaginDual.zpowHom_apply, truncTorus_apply, truncExpVec_apply]
  have hsub : (primeExpFinsupp n).support ⊆ Finset.univ.map Fin.valEmbedding := fun k hk ↦ by
    have hk_lt : k < r := by
      by_contra hge; exact Finsupp.mem_support_iff.mp hk (hr k (not_lt.mp hge))
    exact Finset.mem_map.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.prod_subset hsub (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zpow_zero]),
    Finset.prod_map]
  rfl

private lemma injOn_truncExpVec {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpFinsupp n k = 0) :
    Set.InjOn (truncExpVec r) (J : Set ℕ) := by
  intro a ha b hb heq
  refine (primeExpFinsupp_eq_iff (hJ a ha) (hJ b hb)).mp ?_
  ext k
  by_cases hk : k < r
  · exact congrFun heq ⟨k, hk⟩
  · rw [hr a ha k (not_lt.mp hk), hr b hb k (not_lt.mp hk)]

/-- **Finite-prime torus pushforward formula for `steinhausFirstMoment`:** if all prime factors of
elements of $J \subseteq \mathbb{N}_+$ have index $< r$, then $M_1(J)$ coincides with the
$r$-dimensional polytorus Dirichlet integral of `J.image (truncExpVec r)`. -/
theorem steinhausFirstMoment_eq_torus_integral {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpFinsupp n k = 0) :
    steinhausFirstMoment J =
      ∫ z : Fin r → Circle,
        ‖∑ α ∈ J.image (truncExpVec r), ∏ j : Fin r, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin r → Circle) := by
  let S : Finset (Fin r → ℤ) := J.image (truncExpVec r)
  have hF_cont : Continuous (fun w : Fin r → Circle ↦
      ‖PaperLib.PontryaginDual.dirichletKernel (PontryaginDual.torusSpectrum S) w‖) :=
    (PaperLib.PontryaginDual.dirichletKernel _).continuous.norm
  have hF_eq : (fun w : Fin r → Circle ↦ ‖∑ α ∈ S, ∏ j : Fin r, (w j : ℂ) ^ (α j)‖) =
      fun w ↦ ‖PaperLib.PontryaginDual.dirichletKernel (PontryaginDual.torusSpectrum S) w‖ := by
    funext w; rw [PontryaginDual.dirichletKernel_torusSpectrum_apply]
  rw [hF_eq, ← map_truncTorus_haarProb r,
    integral_map (continuous_truncTorus r).aemeasurable hF_cont.aestronglyMeasurable,
    steinhausFirstMoment_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [PontryaginDual.dirichletKernel_torusSpectrum_apply]
  congr 1
  rw [Finset.sum_image (injOn_truncExpVec hJ hr)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [steinhausChar_eq_pullback_torus (hr n hn) z, PaperLib.PontryaginDual.piChar_apply,
    circle_coe_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [PontryaginDual.zpowHom_apply, Circle.coe_zpow]

private lemma sidonConstant_map_surjective {G H : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (φ : G →ₜ* H) (hsurj : Function.Surjective φ) (Γ : Finset (PontryaginDual H)) :
    have hinj : Function.Injective (PontryaginDual.map φ) := fun ψ₁ ψ₂ h ↦
      PontryaginDual.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj y; exact congrArg (fun χ : PontryaginDual G ↦ χ x) h
    PontryaginDual.sidonConstant (Γ.map ⟨PontryaginDual.map φ, hinj⟩) =
      PontryaginDual.sidonConstant Γ := by
  intro hinj
  classical
  let emb : PontryaginDual H ↪ PontryaginDual G := ⟨PontryaginDual.map φ, hinj⟩
  set Γ' : Finset (PontryaginDual G) := Γ.map emb
  have hnorm_comp : ∀ f : C(H, ℂ), ‖f.comp φ.toContinuousMap‖ = ‖f‖ := fun f ↦
    le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm (φ x))
      ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj y; exact (f.comp φ.toContinuousMap).norm_coe_le_norm x)
  have hchar_comp : ∀ γ : PontryaginDual H,
      (PontryaginDual.toContinuousMap γ).comp φ.toContinuousMap =
        PontryaginDual.toContinuousMap (emb γ) := fun γ ↦ by ext x; simp [emb]
  refine le_antisymm ?_ ?_
  · rw [PontryaginDual.sidonConstant_le_iff (PontryaginDual.sidonConstant_nonneg Γ)]
    intro p'
    set c : PontryaginDual H → ℂ := fun γ ↦ PontryaginDual.fourierCoeff (p' : C(G, ℂ)) (emb γ)
    let q_fun : C(H, ℂ) := ∑ γ ∈ Γ, c γ • PontryaginDual.toContinuousMap γ
    let q : PaperLib.PontryaginDual.trigPolySubmodule Γ :=
      ⟨q_fun, PaperLib.PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule Γ c⟩
    have hcomp_eq : q_fun.comp φ.toContinuousMap = (p' : C(G, ℂ)) := by
      conv_rhs => rw [PaperLib.PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule
          p'.property]
      rw [Finset.sum_map]
      ext x
      simp only [q_fun, ContinuousMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [← ContinuousMap.comp_apply (PontryaginDual.toContinuousMap γ) φ.toContinuousMap,
          hchar_comp γ]
    have hq_norm : ‖q‖ = ‖p'‖ := by
      change ‖q_fun‖ = ‖(p' : C(G, ℂ))‖; rw [← hnorm_comp q_fun, hcomp_eq]
    have hl1 : ∑ χ ∈ Γ', ‖PontryaginDual.fourierCoeff (p' : C(G, ℂ)) χ‖ =
        ∑ γ ∈ Γ, ‖PontryaginDual.fourierCoeff (q : C(H, ℂ)) γ‖ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      change ‖c γ‖ = ‖PontryaginDual.fourierCoeff q_fun γ‖
      rw [PaperLib.PontryaginDual.fourierCoeff_sum_smul_toContinuousMap]
      simp only [hγ, ↓reduceIte]
    rw [hl1, ← hq_norm]
    exact PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm q
  · rw [PontryaginDual.sidonConstant_le_iff (PontryaginDual.sidonConstant_nonneg Γ')]
    intro q
    let c' : PontryaginDual G → ℂ :=
      Function.extend emb (PontryaginDual.fourierCoeff (q : C(H, ℂ))) (0 : PontryaginDual G → ℂ)
    have hc' : ∀ γ : PontryaginDual H, c' (emb γ) = PontryaginDual.fourierCoeff (q : C(H, ℂ)) γ :=
      hinj.extend_apply _ (0 : PontryaginDual G → ℂ)
    let p'_fun : C(G, ℂ) := ∑ χ ∈ Γ', c' χ • PontryaginDual.toContinuousMap χ
    let p' : PaperLib.PontryaginDual.trigPolySubmodule Γ' :=
      ⟨p'_fun, PaperLib.PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule Γ' c'⟩
    have hp'_eq_comp : p'_fun = (q : C(H, ℂ)).comp φ.toContinuousMap := by
      dsimp only [p'_fun]; rw [Finset.sum_map]; ext x
      conv_rhs =>
        rw [ContinuousMap.comp_apply,
          PaperLib.PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule q.property]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [hc' γ, ← hchar_comp γ, ContinuousMap.comp_apply]
    have hp'_norm : ‖p'‖ = ‖q‖ := by
      change ‖p'_fun‖ = ‖(q : C(H, ℂ))‖; rw [hp'_eq_comp, hnorm_comp]
    have hl1 : ∑ γ ∈ Γ, ‖PontryaginDual.fourierCoeff (q : C(H, ℂ)) γ‖ =
        ∑ χ ∈ Γ', ‖PontryaginDual.fourierCoeff (p' : C(G, ℂ)) χ‖ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hmem : emb γ ∈ Γ' := Finset.mem_map_of_mem emb hγ
      change ‖PontryaginDual.fourierCoeff (q : C(H, ℂ)) γ‖ =
        ‖PontryaginDual.fourierCoeff p'_fun (emb γ)‖
      rw [PaperLib.PontryaginDual.fourierCoeff_sum_smul_toContinuousMap]
      simp only [hmem, ↓reduceIte, hc' γ]
    rw [hl1, ← hp'_norm]
    exact PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm p'

/-- **Finite-prime torus bridge for `dirichletSidonConstant`:** when all prime factors of elements
of `J` have index `< r`, `dirichletSidonConstant J` equals the $r$-dimensional polytorus Sidon
constant of `PontryaginDual.torusSpectrum (J.image (truncExpVec r))`. -/
theorem dirichletSidonConstant_eq_torus_sidonConstant {r : ℕ} {J : Finset ℕ}
    (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpFinsupp n k = 0) :
    dirichletSidonConstant J =
      PontryaginDual.sidonConstant (PontryaginDual.torusSpectrum (J.image (truncExpVec r))) := by
  let φ : (ℕ → Circle) →ₜ* (Fin r → Circle) := truncTorusContinuousMonoidHom r
  have hsurj : Function.Surjective φ := truncTorus_surjective r
  have hinj : Function.Injective (PontryaginDual.map φ) := fun ψ₁ ψ₂ h ↦
    PontryaginDual.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y; exact congrArg (fun χ : PontryaginDual (ℕ → Circle) ↦ χ x) h
  have hspec : dirichletSpectrum J =
      (PontryaginDual.torusSpectrum (J.image (truncExpVec r))).map
        ⟨PontryaginDual.map φ, hinj⟩ := by
    ext χ
    simp only [mem_dirichletSpectrum_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
      PontryaginDual.mem_torusSpectrum_iff, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨PaperLib.PontryaginDual.piChar fun j ↦ PontryaginDual.zpowHom (truncExpVec r n j),
        ⟨truncExpVec r n, ⟨n, hn, rfl⟩, rfl⟩,
        PontryaginDual.ext fun z ↦ (steinhausChar_eq_pullback_torus (hr n hn) z).symm⟩
    · rintro ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, hn, PontryaginDual.ext fun z ↦ steinhausChar_eq_pullback_torus (hr n hn) z⟩
  rw [dirichletSidonConstant_def, hspec]
  exact sidonConstant_map_surjective φ hsurj _

/-- Under `truncExpVec (Nat.primeCounting ⌊x⌋₊)`, the prime shell `omegaShell 1 x` maps onto the
degree-`1` analytic simplex `torusAnalyticL1Sphere 1 (Nat.primeCounting ⌊x⌋₊)`. -/
theorem image_truncExpVec_omegaShell_one (x : ℝ) :
    (omegaShell 1 x).image (truncExpVec (Nat.primeCounting ⌊x⌋₊)) =
      torusAnalyticL1Sphere 1 (Nat.primeCounting ⌊x⌋₊) := by
  set r := Nat.primeCounting ⌊x⌋₊
  ext α
  rw [Finset.mem_image, mem_torusAnalyticL1Sphere_iff_natAbs]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [omegaShell_one_eq_primesLE, Nat.mem_primesLE] at hn
    obtain ⟨hn_le, hp⟩ := hn
    obtain ⟨k, rfl⟩ := exists_nthPrime_eq_of_prime hp
    have hk_lt : k < r := nthPrime_le_iff_lt_primeCounting.mp hn_le
    refine ⟨fun j ↦ primeExpFinsupp_nonneg _ _, ?_⟩
    rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
    · simp [truncExpVec_apply, primeExpFinsupp_prime]
    · intro j _ hj
      have hjk : j.val ≠ k := fun h ↦ hj (Fin.ext h)
      simp [truncExpVec_apply, primeExpFinsupp_prime, hjk]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rintro ⟨hpos, hsum⟩
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : Fin r, α j₀ ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    have hj₀_ge : 1 ≤ (α j₀).natAbs := Int.natAbs_pos.mpr hj₀_ne
    have hα_eq : ∀ j : Fin r, α j = if j = j₀ then 1 else 0 := fun j ↦ by
      split_ifs with hj
      · subst hj
        have hle : (α j).natAbs ≤ ∑ i : Fin r, (α i).natAbs :=
          Finset.single_le_sum (f := fun i : Fin r ↦ (α i).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hnat : (α j).natAbs = 1 := by omega
        have := hpos j; omega
      · have hpair : (α j).natAbs + (α j₀).natAbs ≤ ∑ i : Fin r, (α i).natAbs := by
          have hs := Finset.sum_le_sum_of_subset (f := fun i : Fin r ↦ (α i).natAbs)
            (Finset.subset_univ ({j, j₀} : Finset (Fin r)))
          rwa [Finset.sum_pair hj] at hs
        exact Int.natAbs_eq_zero.mp (by omega)
    refine ⟨nthPrime j₀.val, ?_, ?_⟩
    · rw [omegaShell_one_eq_primesLE, Nat.mem_primesLE]
      exact ⟨nthPrime_le_iff_lt_primeCounting.mpr j₀.isLt, prime_nthPrime j₀.val⟩
    · ext j
      rw [truncExpVec_apply, primeExpFinsupp_prime, Finsupp.single_apply, hα_eq j]
      by_cases hj : j = j₀
      · subst hj; simp
      · have hval : j.val ≠ j₀.val := fun h ↦ hj (Fin.ext h)
        simp [hj, hval]

/-! ### 3. Second Moment, Exact Small-$x$ Evaluations, and Weissler Bounded-$\Omega$ Bounds -/

private lemma dirichletKernel_dirichletSpectrum_apply {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n)
    (z : ℕ → Circle) :
    PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z =
      ∑ n ∈ J, (steinhausChar n z : ℂ) := by
  classical
  rw [PaperLib.PontryaginDual.dirichletKernel_apply, dirichletSpectrum_eq_image]
  exact Finset.sum_image fun a ha b hb h ↦ (steinhausChar_eq_iff (hJ a ha) (hJ b hb)).mp h

/-- When $J \subseteq \mathbb{N}_+$, `steinhausFirstMoment J` equals the $L^1$ norm of the
Dirichlet kernel of `dirichletSpectrum J`. -/
theorem steinhausFirstMoment_eq_integral_dirichletKernel {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    steinhausFirstMoment J =
      ∫ z : ℕ → Circle, ‖PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z‖
        ∂TauCeti.haarProb (ℕ → Circle) := by
  rw [steinhausFirstMoment_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [dirichletKernel_dirichletSpectrum_apply hJ]

/-- **Parseval second-moment identity for Steinhaus character sums:** for every finite
$J \subseteq \mathbb{N}_+$, $\int_{\mathbb{T}^{\mathbb{N}}} \|\sum_{n \in J} \chi_n(z)\|^2\,d\mu =
|J|$. -/
theorem integral_norm_sq_steinhausChar_sum {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    (∫ z : ℕ → Circle, ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖ ^ 2
      ∂TauCeti.haarProb (ℕ → Circle)) = J.card := by
  have heq : (fun z : ℕ → Circle ↦ ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖ ^ 2) =
      fun z ↦ ‖PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z‖ ^ 2 :=
    funext fun z ↦ by rw [dirichletKernel_dirichletSpectrum_apply hJ]
  rw [heq, PaperLib.PontryaginDual.integral_norm_sq_dirichletKernel, card_dirichletSpectrum hJ]

/-- The Steinhaus first moment of the empty set is `0`. -/
@[simp]
theorem steinhausFirstMoment_empty : steinhausFirstMoment ∅ = 0 := by
  simp [steinhausFirstMoment_def]

/-- Universal Cauchy–Schwarz upper bound $M_1(J) \le \sqrt{|J|}$ for every finite
$J \subseteq \mathbb{N}_+$. -/
theorem steinhausFirstMoment_le_sqrt_card {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    steinhausFirstMoment J ≤ √(J.card : ℝ) := by
  rw [steinhausFirstMoment_eq_integral_dirichletKernel hJ, ← card_dirichletSpectrum hJ]
  exact PaperLib.PontryaginDual.integral_norm_dirichletKernel_le_sqrt_card (dirichletSpectrum J)

/-- Two-sided elementary bounds $1 \le M_1(J) \le \sqrt{|J|}$ for every nonempty finite subset
$J \subseteq \mathbb{N}_+$. -/
theorem steinhausFirstMoment_bounds_of_nonempty {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n)
    (hne : J.Nonempty) :
    1 ≤ steinhausFirstMoment J ∧ steinhausFirstMoment J ≤ √(J.card : ℝ) := by
  refine ⟨?_, steinhausFirstMoment_le_sqrt_card hJ⟩
  classical
  obtain ⟨n₀, hn₀⟩ := hne
  have hmem : steinhausChar n₀ ∈ dirichletSpectrum J :=
    mem_dirichletSpectrum_iff.mpr ⟨n₀, hn₀, rfl⟩
  have hfour : PontryaginDual.fourierCoeff
      (PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J)) (steinhausChar n₀) = 1 := by
    have hsum : PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) =
        ∑ γ ∈ dirichletSpectrum J, (1 : ℂ) • PontryaginDual.toContinuousMap γ := by
      simp [PaperLib.PontryaginDual.dirichletKernel_def]
    rw [hsum, PaperLib.PontryaginDual.fourierCoeff_sum_smul_toContinuousMap]; simp [hmem]
  rw [steinhausFirstMoment_eq_integral_dirichletKernel hJ]
  calc (1 : ℝ)
      = ‖PontryaginDual.fourierCoeff
          (PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J))
          (steinhausChar n₀)‖ := by
        rw [hfour, norm_one]
    _ = ‖∫ z : ℕ → Circle, star (steinhausChar n₀ z : ℂ) *
          PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z
          ∂TauCeti.haarProb (ℕ → Circle)‖ := by rw [PontryaginDual.fourierCoeff_def]
    _ ≤ ∫ z : ℕ → Circle,
          ‖star (steinhausChar n₀ z : ℂ) *
            PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z‖
          ∂TauCeti.haarProb (ℕ → Circle) := norm_integral_le_integral_norm _
    _ = ∫ z : ℕ → Circle, ‖PaperLib.PontryaginDual.dirichletKernel (dirichletSpectrum J) z‖
          ∂TauCeti.haarProb (ℕ → Circle) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [norm_mul, norm_star, Circle.norm_coe, one_mul])

/-- Every singleton `{n}` has Steinhaus first moment `1`. -/
theorem steinhausFirstMoment_singleton (n : ℕ) : steinhausFirstMoment {n} = 1 := by
  simp [steinhausFirstMoment_def, Circle.norm_coe]

/-- Exact Steinhaus first moment on `{1}`: $M_1(\{1\}) = 1$. -/
@[simp]
theorem steinhausFirstMoment_singleton_one : steinhausFirstMoment {1} = 1 :=
  steinhausFirstMoment_singleton 1

/-- For every real $x \in [1, 2)$, `steinhausIntervalMoment x = 1`. -/
theorem steinhausIntervalMoment_eq_one {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x < 2) :
    steinhausIntervalMoment x = 1 := by
  have hfl : ⌊x⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [steinhausIntervalMoment_def, hfl, Finset.Icc_self, steinhausFirstMoment_singleton_one]

/-- Exact Steinhaus first moment on $\{1, 2\}$: $M_1(\{1, 2\}) = \frac{4}{\pi}$. -/
theorem steinhausFirstMoment_pair_one_two :
    steinhausFirstMoment {1, 2} = 4 / Real.pi := by
  have hJ : ∀ n ∈ ({1, 2} : Finset ℕ), 1 ≤ n := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  have hr : ∀ n ∈ ({1, 2} : Finset ℕ), ∀ k ≥ 1, primeExpFinsupp n k = 0 := fun n hn k hk ↦ by
    have hn_le : n ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    have hpc2 : Nat.primeCounting 2 = 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have hpr : Nat.primesLE 2 = {2} := by
        ext p; rw [Nat.mem_primesLE, Finset.mem_singleton]
        exact ⟨fun ⟨hle, hp⟩ ↦ by have := hp.two_le; omega,
          fun hp ↦ by subst hp; exact ⟨le_rfl, Nat.prime_two⟩⟩
      rw [hpr, Finset.card_singleton]
    exact primeExpFinsupp_eq_zero_of_le hn_le (hpc2 ▸ hk)
  rw [steinhausFirstMoment_eq_torus_integral hJ hr]
  have himg_sum : ∀ z : Fin 1 → Circle,
      (∑ α ∈ ({1, 2} : Finset ℕ).image (truncExpVec 1), ∏ j : Fin 1, (z j : ℂ) ^ (α j)) =
        1 + (z 0 : ℂ) := fun z ↦ by
    rw [Finset.sum_image (injOn_truncExpVec hJ hr), Finset.sum_pair (by omega)]
    have h2 : primeExpFinsupp 2 = Finsupp.single 0 1 := by
      simpa only [nthPrime_zero] using primeExpFinsupp_prime 0
    simp [truncExpVec_apply, h2]
  simp_rw [himg_sum]
  have hcont : Continuous fun z : Fin 1 → Circle ↦ ‖1 + (z 0 : ℂ)‖ :=
    (continuous_const.add (continuous_subtypeVal.comp (continuous_apply 0))).norm
  have h1d : (∫ z : Fin 1 → Circle, ‖1 + (z 0 : ℂ)‖ ∂TauCeti.haarProb (Fin 1 → Circle)) =
      ∫ w : Circle, ‖1 + (w : ℂ)‖ ∂TauCeti.haarProb Circle := by
    rw [Circle.integral_haarProb_pi_fin_succ
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)
  rw [h1d, Circle.integral_haarProb_eq_neg_pi_pi, smul_eq_mul]
  have hnorm_cos : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      ‖1 + (Circle.exp θ : ℂ)‖ = 2 * Real.cos (θ / 2) := fun θ hθ ↦ by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hfac : 1 + (Circle.exp θ : ℂ) =
        (Circle.exp (θ / 2) : ℂ) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      have hexp2 : (Circle.exp θ : ℂ) = (Circle.exp (θ / 2) : ℂ) * (Circle.exp (θ / 2) : ℂ) := by
        rw [← Circle.coe_mul, ← Circle.exp_add, add_halves]
      have h1_eq : (1 : ℂ) = (Circle.exp (θ / 2) : ℂ) * (Circle.exp (-(θ / 2)) : ℂ) := by
        rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
      have hcos : (Circle.exp (-(θ / 2)) : ℂ) + (Circle.exp (θ / 2) : ℂ) =
          ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
        rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_cos, Complex.cos]
        push_cast; ring
      calc 1 + (Circle.exp θ : ℂ)
          = (Circle.exp (θ / 2) : ℂ) *
              ((Circle.exp (-(θ / 2)) : ℂ) + (Circle.exp (θ / 2) : ℂ)) := by
            nth_rw 1 [h1_eq]; rw [hexp2, mul_add]
        _ = (Circle.exp (θ / 2) : ℂ) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by rw [hcos]
    have hcos_nn : 0 ≤ 2 * Real.cos (θ / 2) :=
      mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    rw [hfac, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg hcos_nn]
  rw [intervalIntegral.integral_congr hnorm_cos]
  have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ 4 * Real.sin (t / 2)) (2 * Real.cos (x / 2)) x := fun x _ ↦ by
    have hd := (((hasDerivAt_id' x).div_const 2).sin).const_mul 4
    convert hd using 1; ring
  have hint_cos : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.cos (t / 2)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).intervalIntegrable
      (-Real.pi) Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cos,
    show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  field_simp [Real.pi_pos.ne']; ring

/-- For every real $x \in [2, 3)$, `steinhausIntervalMoment x = 4 / Real.pi`. -/
theorem steinhausIntervalMoment_eq_four_div_pi {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x < 3) :
    steinhausIntervalMoment x = 4 / Real.pi := by
  have hfl : ⌊x⌋₊ = 2 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [steinhausIntervalMoment_def, hfl, hIcc, steinhausFirstMoment_pair_one_two]

/-- **Universal Weissler bounded-$\Omega$ inequality:** for every $m \in \mathbb{N}$ and every
finite subset $J \subseteq \mathbb{N}_+$ with $\Omega(n) \le m$ for all $n \in J$,
$2^{-m/2}\sqrt{|J|} \le M_1(J) \le \sqrt{|J|}$. -/
theorem steinhausFirstMoment_bounds_of_cardFactors_le {m : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hΩ : ∀ n ∈ J, ArithmeticFunction.cardFactors n ≤ m) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) * √(J.card : ℝ) ≤ steinhausFirstMoment J ∧
      steinhausFirstMoment J ≤ √(J.card : ℝ) := by
  obtain ⟨r, hr⟩ := exists_prime_index_bound J
  set S : Finset (Fin r → ℤ) := J.image (truncExpVec r)
  have hcard : S.card = J.card := Finset.card_image_of_injOn (injOn_truncExpVec hJ hr)
  have hsub : S ⊆ torusAnalyticL1Ball m r := by
    intro α hα
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hα
    rw [mem_torusAnalyticL1Ball_iff_natAbs]
    refine ⟨fun j ↦ primeExpFinsupp_nonneg n j.val, ?_⟩
    have hmap : (∑ j : Fin r, (primeExpFinsupp n j.val).natAbs) =
        ∑ k ∈ Finset.univ.map Fin.valEmbedding, (primeExpFinsupp n k).natAbs :=
      (Finset.sum_map Finset.univ Fin.valEmbedding fun k ↦ (primeExpFinsupp n k).natAbs).symm
    have hsum_le : (∑ j : Fin r, (primeExpFinsupp n j.val).natAbs) ≤
        ∑ k ∈ (primeExpFinsupp n).support, (primeExpFinsupp n k).natAbs := by
      rw [hmap]
      exact Finset.sum_le_sum_of_ne_zero fun k _ hk0 ↦
        Finsupp.mem_support_iff.mpr (Int.natAbs_ne_zero.mp hk0)
    exact hsum_le.trans ((sum_primeExpFinsupp_eq_cardFactors n).trans_le (hΩ n hn))
  rw [steinhausFirstMoment_eq_torus_integral hJ hr, ← hcard]
  exact Circle.analytic_l1_subset_bounds hsub

/-! ### 4. Sharpness Obstructions at $m = 0$ and Above $2 \log \log x$ -/

/-- For every real $x \ge 1$, the multiplicity-`0` shell `omegaShell 0 x` equals `{1}`. -/
theorem omegaShell_zero {x : ℝ} (hx : 1 ≤ x) : omegaShell 0 x = {1} := by
  ext n
  rw [mem_omegaShell, Finset.mem_singleton,
    ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
  refine ⟨fun ⟨hn1, _, h01⟩ ↦ by omega, fun hn ↦ ?_⟩
  subst hn; exact ⟨le_rfl, by simpa using hx, Or.inr rfl⟩

/-- For every real $x \ge 1$, `steinhausFirstMoment (omegaShell 0 x) = 1`. -/
theorem steinhausFirstMoment_omegaShell_zero {x : ℝ} (hx : 1 ≤ x) :
    steinhausFirstMoment (omegaShell 0 x) = 1 := by
  rw [omegaShell_zero hx, steinhausFirstMoment_singleton_one]

/-- At $m = 0$, $M_1(N_\Omega(0, x)) / \sqrt{x / \log x} \to 0$ as $x \to \infty$. -/
theorem tendsto_steinhausFirstMoment_omegaShell_zero_div_sqrt :
    Tendsto (fun x : ℝ ↦ steinhausFirstMoment (omegaShell 0 x) / √(x / Real.log x))
      atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
      div_pos (Real.log_pos hx) (zero_lt_one.trans hx)⟩
    exact ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).congr
      fun x ↦ by rw [Real.rpow_one]
  have hquot_atTop : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop :=
    hlog_div.inv_tendsto_nhdsGT_zero.congr fun x ↦ inv_div (Real.log x) x
  have hsqrt_atTop : Tendsto (fun x : ℝ ↦ √(x / Real.log x)) atTop atTop := by
    rw [tendsto_atTop] at hquot_atTop ⊢
    intro b
    filter_upwards [hquot_atTop (max b 0 ^ 2)] with x hx
    exact (le_max_left b 0).trans
      ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt hx))
  refine (tendsto_inv_atTop_zero.comp hsqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply, steinhausFirstMoment_omegaShell_zero hx, one_div]

private lemma list_two_pow_le_prod {L : List ℕ} (hL : ∀ p ∈ L, 2 ≤ p) : 2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simpa only [List.length_cons, List.prod_cons, pow_succ'] using
      Nat.mul_le_mul (hL p List.mem_cons_self) (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

/-- Along the dyadic powers $x_m = 2^m$, the homogeneous shell `omegaShell m (2 ^ m)` consists
solely of `{2 ^ m}`. -/
theorem omegaShell_two_pow (m : ℕ) : omegaShell m ((2 : ℝ) ^ m) = {2 ^ m} := by
  ext n
  rw [mem_omegaShell, Finset.mem_singleton]
  refine ⟨fun ⟨hn1, hnx, hΩ⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hn_le : n ≤ 2 ^ m := by exact_mod_cast hnx
    have hge : 2 ^ m ≤ n := by
      calc 2 ^ m = 2 ^ n.primeFactorsList.length := by
            rw [← ArithmeticFunction.cardFactors_apply, hΩ]
        _ ≤ n.primeFactorsList.prod :=
            list_two_pow_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le
        _ = n := Nat.prod_primeFactorsList (by omega)
    omega
  · subst hn
    exact ⟨Nat.one_le_two_pow, by simp,
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two⟩

/-- Along $x_m = 2^m$, the shell `omegaShell m (2 ^ m)` has cardinality `1`. -/
@[simp]
theorem card_omegaShell_two_pow (m : ℕ) : (omegaShell m ((2 : ℝ) ^ m)).card = 1 := by
  rw [omegaShell_two_pow, Finset.card_singleton]

/-- Along $x_m = 2^m$, `steinhausFirstMoment (omegaShell m (2 ^ m)) = 1`. -/
@[simp]
theorem steinhausFirstMoment_omegaShell_two_pow (m : ℕ) :
    steinhausFirstMoment (omegaShell m ((2 : ℝ) ^ m)) = 1 := by
  rw [omegaShell_two_pow, steinhausFirstMoment_singleton]

private lemma satheSelberg_scale_two_pow_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < (2 : ℝ) ^ m / Real.log ((2 : ℝ) ^ m) *
      (Real.log (Real.log ((2 : ℝ) ^ m))) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
  have hpow_ge : (8 : ℝ) ≤ (2 : ℝ) ^ m := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm; norm_num at h; exact h
  have hlog_gt1 : 1 < Real.log ((2 : ℝ) ^ m) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hll_pos : 0 < Real.log (Real.log ((2 : ℝ) ^ m)) := Real.log_pos hlog_gt1
  have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_pos (mul_pos (div_pos (by positivity) (zero_lt_one.trans hlog_gt1))
    (pow_pos hll_pos _)) hfac_pos

/-- Along $x_m = 2^m$, the Sathe–Selberg main term
$\frac{2^m}{\log(2^m)}\frac{(\log\log(2^m))^{m-1}}{(m-1)!}$ tends to $0$ as $m \to \infty$. -/
theorem tendsto_satheSelberg_scale_two_pow_zero :
    Tendsto
      (fun m : ℕ ↦
        (2 : ℝ) ^ m / Real.log ((2 : ℝ) ^ m) *
          (Real.log (Real.log ((2 : ℝ) ^ m))) ^ (m - 1) / ((m - 1).factorial : ℝ))
      atTop (𝓝 0) := by
  have hgeom : Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ (m - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2
    have hsub : Tendsto (fun m : ℕ ↦ m - 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.sub_le_sub_right hab 1)
        fun b ↦ ⟨b + 1, le_rfl⟩
    exact h1.comp hsub
  have hl2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with m hm
    exact (satheSelberg_scale_two_pow_pos hm).le
  · filter_upwards [eventually_ge_atTop 600] with m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : 599 ≤ k := by omega
    simp only [Nat.add_sub_cancel]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog2m : Real.log ((2 : ℝ) ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
      Real.log_pow 2 (k + 1)
    have hlog2m_ge1 : 1 ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
      rw [hlog2m]
      have hk1_ge : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
      calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
        _ ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul hk1_ge hl2_gt.le (by positivity) hk1_pos.le
    have hlog2m_le : Real.log ((2 : ℝ) ^ (k + 1)) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [hlog2m]
      exact (mul_le_mul_of_nonneg_left hl2_lt.le hk1_pos.le).trans_eq (mul_one _)
    have hll_nn : 0 ≤ Real.log (Real.log ((2 : ℝ) ^ (k + 1))) := Real.log_nonneg hlog2m_ge1
    have hll_le : Real.log (Real.log ((2 : ℝ) ^ (k + 1))) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by linarith) hlog2m_le
      have h2 : Real.log ((k + 1 : ℕ) : ℝ) = 2 * Real.log √((k + 1 : ℕ) : ℝ) := by
        rw [Real.log_sqrt hk1_pos.le]; ring
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk1_pos)
      linarith
    have hstirling : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hexp := Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
      have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]
      rw [hexp_pow, div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at hexp
      rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]
      linarith
    have hdiv1 : (2 : ℝ) ^ (k + 1) / Real.log ((2 : ℝ) ^ (k + 1)) ≤ 2 * (2 : ℝ) ^ k :=
      (div_le_div_of_nonneg_left (by positivity) zero_lt_one hlog2m_ge1).trans_eq
        (by rw [div_one, pow_succ'])
    have hbase_half : 2 * Real.exp 1 * (2 * √((k + 1 : ℕ) : ℝ)) / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hk_pos]
      have hsq : (24 * √((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk1_pos.le]
        have hnat1 : 576 * (k + 1) ≤ 599 * k := by omega
        have hnat2 : 599 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
        have hcast : 576 * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast (hnat1.trans hnat2)
        have h24sq : (24 : ℝ) ^ 2 = 576 := by norm_num
        rw [h24sq]; exact hcast
      have h24 : 24 * √((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) := le_of_sq_le_sq hsq hk_pos.le
      have hsqrt_nn : 0 ≤ √((k + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have hmul_e : 4 * Real.exp 1 * √((k + 1 : ℕ) : ℝ) ≤ 12 * √((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn
      linarith
    calc (2 : ℝ) ^ (k + 1) / Real.log ((2 : ℝ) ^ (k + 1)) *
            (Real.log (Real.log ((2 : ℝ) ^ (k + 1)))) ^ k / (k.factorial : ℝ)
        ≤ (2 * (2 : ℝ) ^ k) * (2 * √((k + 1 : ℕ) : ℝ)) ^ k /
            (((k : ℝ) / Real.exp 1) ^ k) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hdiv1 (pow_le_pow_left₀ hll_nn hll_le k) (pow_nonneg hll_nn k)
              (by positivity))
            (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k) hstirling
      _ = 2 * (2 * Real.exp 1 * (2 * √((k + 1 : ℕ) : ℝ)) / (k : ℝ)) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_div_assoc 2, ← div_pow]
          congr 2; field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ 2 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_half k) zero_le_two

/-- Along the dyadic sequence $x_m = 2^m$, the ratio of $|N_\Omega(m, 2^m)| = 1$ to the
Sathe–Selberg scale diverges to $+\infty$. -/
theorem tendsto_omegaShell_two_pow_ratio_atTop :
    Tendsto
      (fun m : ℕ ↦
        ((omegaShell m ((2 : ℝ) ^ m)).card : ℝ) /
          ((2 : ℝ) ^ m / Real.log ((2 : ℝ) ^ m) *
            (Real.log (Real.log ((2 : ℝ) ^ m))) ^ (m - 1) / ((m - 1).factorial : ℝ)))
      atTop atTop := by
  have hpos : Tendsto
      (fun m : ℕ ↦
        (2 : ℝ) ^ m / Real.log ((2 : ℝ) ^ m) *
          (Real.log (Real.log ((2 : ℝ) ^ m))) ^ (m - 1) / ((m - 1).factorial : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_satheSelberg_scale_two_pow_zero,
      (eventually_ge_atTop 3).mono fun _ hm ↦ satheSelberg_scale_two_pow_pos hm⟩
  refine hpos.inv_tendsto_nhdsGT_zero.congr fun m ↦ ?_
  rw [Pi.inv_apply, card_omegaShell_two_pow, Nat.cast_one, one_div]

/-- **Logarithmic-scale Sathe–Selberg blow-up above $2 \log\log x$:** along $m = 8k + 1$ and
$x_k = \exp(\exp k)$, the ratio of $|N_\Omega(8k + 1, x_k)|$ to the Sathe–Selberg scale
$\frac{x_k}{\log x_k}\frac{(\log\log x_k)^{8k}}{(8k)!}$ diverges to $+\infty$. -/
theorem tendsto_omegaShell_log_scale_ratio_atTop :
    Tendsto
      (fun k : ℕ ↦
        ((omegaShell (8 * k + 1) (Real.exp (Real.exp (k : ℝ)))).card : ℝ) /
          (Real.exp (Real.exp (k : ℝ)) / Real.log (Real.exp (Real.exp (k : ℝ))) *
            (Real.log (Real.log (Real.exp (Real.exp (k : ℝ))))) ^ (8 * k) /
              ((8 * k).factorial : ℝ)))
      atTop atTop := by
  let xSeq : ℕ → ℝ := fun k ↦ Real.exp (Real.exp (k : ℝ))
  let ySeq : ℕ → ℝ := fun k ↦ xSeq k / (2 : ℝ) ^ (8 * k)
  have hcard_prime : ∀ k : ℕ,
      Nat.primeCounting ⌊ySeq k⌋₊ ≤ (omegaShell (8 * k + 1) (xSeq k)).card := fun k ↦ by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hinj : Function.Injective (fun p : ℕ ↦ 2 ^ (8 * k) * p) :=
      mul_right_injective₀ (pow_ne_zero (8 * k) two_ne_zero)
    have hsub : (Nat.primesLE ⌊ySeq k⌋₊).map ⟨fun p ↦ 2 ^ (8 * k) * p, hinj⟩ ⊆
        omegaShell (8 * k + 1) (xSeq k) := by
      intro n hn
      obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_map.mp hn
      simp only [Function.Embedding.coeFn_mk]
      obtain ⟨hp_le, hp⟩ := Nat.mem_primesLE.mp hp_mem
      rw [mem_omegaShell]
      have hy_pos : 0 ≤ ySeq k := by dsimp [ySeq, xSeq]; positivity
      have hp_real : (p : ℝ) ≤ ySeq k := (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hy_pos)
      refine ⟨Nat.mul_pos (pow_pos zero_lt_two _) hp.pos, ?_, ?_⟩
      · calc ((2 ^ (8 * k) * p : ℕ) : ℝ)
            = (2 : ℝ) ^ (8 * k) * (p : ℝ) := by push_cast; rfl
          _ ≤ (2 : ℝ) ^ (8 * k) * ySeq k := mul_le_mul_of_nonneg_left hp_real (by positivity)
          _ = xSeq k := mul_div_cancel₀ _ (by positivity)
      · rw [ArithmeticFunction.cardFactors_mul (pow_ne_zero _ two_ne_zero) hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
          ArithmeticFunction.cardFactors_apply_prime hp]
    simpa using Finset.card_le_card hsub
  have hy_ge : ∀ k : ℕ, 32 ≤ k → Real.exp (Real.exp (k : ℝ) / 2) ≤ ySeq k := fun k hk ↦ by
    have hk_sq : 16 * (k : ℝ) ≤ Real.exp (k : ℝ) := by
      have hq := Real.quadratic_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
      have hkR : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have h2pow : (2 : ℝ) ^ (8 * k) ≤ Real.exp (Real.exp (k : ℝ) / 2) := by
      rw [← Real.exp_log (pow_pos zero_lt_two (8 * k)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [ySeq, xSeq]
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (Real.exp (k : ℝ) / 2) * (2 : ℝ) ^ (8 * k)
        ≤ Real.exp (Real.exp (k : ℝ) / 2) * Real.exp (Real.exp (k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
      _ = Real.exp (Real.exp (k : ℝ)) := by rw [← Real.exp_add, add_halves]
  have hy_atTop : Tendsto ySeq atTop atTop := by
    have hexp_half : Tendsto (fun k : ℕ ↦ Real.exp (Real.exp (k : ℝ) / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
    refine tendsto_atTop_mono' atTop ?_ hexp_half
    filter_upwards [eventually_ge_atTop 32] with k hk; exact hy_ge k hk
  have hpnt := Nat.tendsto_primeCounting_floor_div_div_log.comp hy_atTop
  have hev_pnt : ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ) * (ySeq k / Real.log (ySeq k)) ≤ (Nat.primeCounting ⌊ySeq k⌋₊ : ℝ) := by
    have half_lt := hpnt.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [half_lt, eventually_ge_atTop 32] with k hk_gt hk32
    have hy_gt1 : 1 < ySeq k :=
      (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (hy_ge k hk32)
    have hden_pos : 0 < ySeq k / Real.log (ySeq k) :=
      div_pos (zero_lt_one.trans hy_gt1) (Real.log_pos hy_gt1)
    exact (lt_div_iff₀ hden_pos).mp hk_gt |>.le
  have hgeom_atTop : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((4 / Real.exp 1) ^ (8 * k)))
      atTop atTop := by
    have h1 : 1 < 4 / Real.exp 1 :=
      (one_lt_div (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
    have hmul8 : Tendsto (fun k : ℕ ↦ 8 * k) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left 8 hab)
        fun b ↦ ⟨b, by omega⟩
    exact Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_pow_atTop_atTop_of_one_lt h1).comp hmul8)
  refine tendsto_atTop_mono' atTop ?_ hgeom_atTop
  filter_upwards [hev_pnt, eventually_ge_atTop 32] with k hk_pnt hk32
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hy_gt1 : 1 < ySeq k :=
    (Real.one_lt_exp_iff.mpr (by positivity)).trans_le (hy_ge k hk32)
  have hy_le_x : ySeq k ≤ xSeq k := div_le_self (Real.exp_pos _).le (one_le_pow₀ (by norm_num))
  have hlog_y_pos : 0 < Real.log (ySeq k) := Real.log_pos hy_gt1
  have hlog_y_le : Real.log (ySeq k) ≤ Real.exp (k : ℝ) :=
    (Real.log_le_log (zero_lt_one.trans hy_gt1) hy_le_x).trans_eq (Real.log_exp _)
  have hnum_ge : (1 / 2 : ℝ) * (xSeq k / Real.exp (k : ℝ)) * (2 : ℝ)⁻¹ ^ (8 * k) ≤
      ((omegaShell (8 * k + 1) (xSeq k)).card : ℝ) := by
    calc (1 / 2 : ℝ) * (xSeq k / Real.exp (k : ℝ)) * (2 : ℝ)⁻¹ ^ (8 * k)
        = (1 / 2 : ℝ) * (ySeq k / Real.exp (k : ℝ)) := by
          dsimp [ySeq]; rw [inv_pow, div_eq_mul_inv (xSeq k) ((2 : ℝ) ^ (8 * k))]; ring
      _ ≤ (1 / 2 : ℝ) * (ySeq k / Real.log (ySeq k)) := by gcongr
      _ ≤ (Nat.primeCounting ⌊ySeq k⌋₊ : ℝ) := hk_pnt
      _ ≤ ((omegaShell (8 * k + 1) (xSeq k)).card : ℝ) := Nat.cast_le.mpr (hcard_prime k)
  set D : ℝ := xSeq k / Real.log (xSeq k) *
    (Real.log (Real.log (xSeq k))) ^ (8 * k) / ((8 * k).factorial : ℝ)
  have hfac_pos : (0 : ℝ) < ((8 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hQ_pos : 0 < xSeq k / Real.exp (k : ℝ) := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hD_pos : 0 < D := by
    dsimp only [D, xSeq]; rw [Real.log_exp, Real.log_exp]; positivity
  have hD_le : D ≤ (xSeq k / Real.exp (k : ℝ)) * (Real.exp 1 / 8) ^ (8 * k) := by
    dsimp only [D, xSeq]; rw [Real.log_exp, Real.log_exp]
    have hexp_st := Real.pow_div_factorial_le_exp ((8 * k : ℕ) : ℝ) (Nat.cast_nonneg _) (8 * k)
    have hexp_pow : Real.exp ((8 * k : ℕ) : ℝ) = (Real.exp 1) ^ (8 * k) := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_pow] at hexp_st
    have hrew : (Real.exp (Real.exp (k : ℝ)) / Real.exp (k : ℝ)) *
        (k : ℝ) ^ (8 * k) / ((8 * k).factorial : ℝ) =
        (Real.exp (Real.exp (k : ℝ)) / Real.exp (k : ℝ)) * (8 : ℝ)⁻¹ ^ (8 * k) *
          ((((8 * k : ℕ) : ℝ) ^ (8 * k)) / ((8 * k).factorial : ℝ)) := by
      have h8k : ((8 * k : ℕ) : ℝ) ^ (8 * k) = (8 : ℝ) ^ (8 * k) * (k : ℝ) ^ (8 * k) := by
        push_cast; rw [mul_pow]
      rw [h8k, inv_pow]
      field_simp [(pow_pos (by positivity : (0 : ℝ) < 8) (8 * k)).ne']
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hexp_st (by positivity)).trans_eq
      (by rw [div_pow, inv_pow]; ring)
  set Q : ℝ := xSeq k / Real.exp (k : ℝ)
  calc (1 / 2 : ℝ) * (4 / Real.exp 1) ^ (8 * k)
      = ((1 / 2 : ℝ) * Q * (2 : ℝ)⁻¹ ^ (8 * k)) / (Q * (Real.exp 1 / 8) ^ (8 * k)) := by
        have h24 : (2 : ℝ) ^ (8 * k) * (4 : ℝ) ^ (8 * k) = (8 : ℝ) ^ (8 * k) := by
          rw [← mul_pow]; norm_num
        rw [div_pow, div_pow, inv_pow]
        field_simp [hQ_pos.ne', (pow_pos (Real.exp_pos 1) (8 * k)).ne']
        linear_combination (1 : ℝ) * h24
    _ ≤ ((omegaShell (8 * k + 1) (xSeq k)).card : ℝ) / D :=
        div_le_div₀ (Nat.cast_nonneg _) hnum_ge hD_pos hD_le

/-! ### 5. Elementary Sidon Bounds and Prime-Shell Sidon Exactness -/

/-- Universal Parseval–Cauchy–Schwarz upper bound $\mathrm{Sid}_{\mathrm{Dir}}(J) \le \sqrt{|J|}$
for any finite subset $J \subseteq \mathbb{N}$. -/
theorem dirichletSidonConstant_le_sqrt_card (J : Finset ℕ) :
    dirichletSidonConstant J ≤ √(J.card : ℝ) := by
  classical
  have hcard : ((dirichletSpectrum J).card : ℝ) ≤ (J.card : ℝ) := by
    rw [dirichletSpectrum_eq_image]; exact_mod_cast Finset.card_image_le
  exact (PontryaginDual.sidonConstant_le_sqrt_card (dirichletSpectrum J)).trans
    (Real.sqrt_le_sqrt hcard)

/-- **Elementary Dirichlet Sidon bounds:** for every nonempty finite subset
$J \subseteq \mathbb{N}_+$, $1 \le \mathrm{Sid}_{\mathrm{Dir}}(J) \le \sqrt{|J|}$. -/
theorem dirichletSidonConstant_bounds_of_nonempty {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n)
    (hne : J.Nonempty) :
    1 ≤ dirichletSidonConstant J ∧ dirichletSidonConstant J ≤ √(J.card : ℝ) := by
  refine ⟨PontryaginDual.one_le_sidonConstant_of_nonempty (dirichletSpectrum_nonempty.mpr hne), ?_⟩
  rw [dirichletSidonConstant_def, ← card_dirichletSpectrum hJ]
  exact PontryaginDual.sidonConstant_le_sqrt_card (dirichletSpectrum J)

/-- **Exact Sidon constant on the prime shell $N_\Omega(1, x)$:** for every real $x \ge 2$,
$\mathrm{Sid}_{\mathrm{Dir}}(N_\Omega(1, x)) = 1$. -/
theorem dirichletSidonConstant_omegaShell_one {x : ℝ} (hx : 2 ≤ x) :
    dirichletSidonConstant (omegaShell 1 x) = 1 := by
  have hr : ∀ n ∈ omegaShell 1 x, ∀ k ≥ Nat.primeCounting ⌊x⌋₊, primeExpFinsupp n k = 0 := by
    intro n hn k hk
    rw [omegaShell_def, Finset.mem_filter, Finset.mem_Icc] at hn
    exact primeExpFinsupp_eq_zero_of_le hn.1.2 hk
  have hpc_pos : 1 ≤ Nat.primeCounting ⌊x⌋₊ :=
    nthPrime_le_iff_lt_primeCounting.mp (by rw [nthPrime_zero]; exact Nat.le_floor hx)
  rw [dirichletSidonConstant_eq_torus_sidonConstant hr, image_truncExpVec_omegaShell_one,
    PontryaginDual.sidonConstant_torusAnalyticL1Sphere_one hpc_pos]

end SteinhausMultiplicative

end

end

module

public import Mathlib.NumberTheory.Chebyshev

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Rational Prime Number Theorem and Heath-Brown's Short-Interval Prime Asymptotics

This module develops short-interval prime-counting bridges, the classical rational Prime Number
Theorem specialized from the number-field Prime Ideal Theorem over $\mathbb{Q}$, and D. R.
Heath-Brown's short-interval prime asymptotic interface:
* parameterized short-interval prime asymptotic predicate `Nat.IsShortIntervalPrimeAsymptotic` at
  exponent $\theta \in \mathbb{R}$ and Heath-Brown's statement
  `Nat.HeathBrownShortIntervalPrimeAsymptotic` covering $\theta \in (7/12, 1]$;
* architectural overview: Heath-Brown's combinatorial
  Vaughan-type identity decomposing $\Lambda$ into $2k$-fold Dirichlet convolutions,
  Huxley--Ingham--Jutila zero-density estimates and twelfth-power / mean-value bounds for
  $\zeta(\frac{1}{2} + i t)$, Weyl--van der Corput exponential-sum and dispersion bounds for Type
  I/II bilinear forms down to $x^{7/12}$, and combination with the classical Prime Number Theorem
  across $[x / (\log x)^4, x]$;
* unconditional bridges between `Finset.Ioc` prime counts, `Nat.primeCounting` differences,
  `Finset.Icc` prime-count differences, `Chebyshev.theta` differences, prime-product logarithms,
  and the rational Prime Number Theorem `Nat.tendsto_primeCounting_floor_div_div_log`;
* monotonicity in $\theta$, non-tautology for $\theta \le 0$ via prime-free factorial intervals,
  and unconditional validity at $\theta = 1$ from `Nat.tendsto_primeCounting_floor_div_div_log`;
* conditional consequences of `Nat.HeathBrownShortIntervalPrimeAsymptotic`: prime-count ratio
  limits along interval-length functions $\Delta(x)$ and half-point intervals
  $(k / 2, k / 2 + \Delta(k)]$, short-interval Chebyshev $\vartheta$ and prime-product logarithm
  asymptotics, exponential prime-product lower bounds, and eventual existence of primes in
  $(x, x + y]$ and $(x, x + x^\theta]$.

## Main declarations

- `Nat.IsShortIntervalPrimeAsymptotic`, `Nat.HeathBrownShortIntervalPrimeAsymptotic`
- `Nat.card_primes_Ioc_floor_eq_primeCounting_sub`, `Nat.sum_log_primes_Ioc_floor_eq_theta_sub`,
  `Nat.log_prod_primes_Ioc_eq_sum_log`, `Nat.tendsto_primeCounting_floor_div_div_log`
- `Nat.IsShortIntervalPrimeAsymptotic.mono`, `Nat.not_isShortIntervalPrimeAsymptotic_of_nonpos`,
  `Nat.isShortIntervalPrimeAsymptotic_one`
- `Nat.tendsto_card_primes_shortInterval_div_of_heathBrown`,
  `Nat.tendsto_card_primes_half_shortInterval_div_of_heathBrown`
- `Nat.abs_sum_log_primes_shortInterval_sub_le_of_heathBrown`,
  `Nat.exp_one_sub_mul_le_prod_primes_shortInterval_of_heathBrown`,
  `Nat.exists_prime_shortInterval_of_heathBrown`,
  `Nat.exists_prime_gt_and_le_add_rpow_of_heathBrown`
-/

@[expose] public section

open Filter Finset
open scoped NumberField Topology

namespace Nat

/-! ### Short-Interval Prime Asymptotic Predicates and Prime-Counting Bridges -/

section DefinitionsAndBridges

/-- Parameterized short-interval prime asymptotic predicate: for a real exponent $\theta$,
`Nat.IsShortIntervalPrimeAsymptotic` at $\theta$ asserts that for every $\varepsilon > 0$ there
exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$, the number of
primes in $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ satisfies
$\bigl\lvert \#\{p \in (\lfloor x \rfloor_+, \lfloor x + y \rfloor_+] : p \text{ prime}\} -
\frac{y}{\log x} \bigr\rvert \le \varepsilon \frac{y}{\log x}$. -/
def IsShortIntervalPrimeAsymptotic (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
    |(((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) - y / Real.log x| ≤
      ε * (y / Real.log x)

/-- Unfolding characterization of `Nat.IsShortIntervalPrimeAsymptotic`. -/
@[grind =]
theorem isShortIntervalPrimeAsymptotic_iff {θ : ℝ} :
    IsShortIntervalPrimeAsymptotic θ ↔
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
        |(((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) - y / Real.log x| ≤
          ε * (y / Real.log x) :=
  Iff.rfl

/-- Heath-Brown's short-interval prime asymptotic statement (1988): for every real exponent
$\theta \in (7/12, 1]$, `Nat.IsShortIntervalPrimeAsymptotic` holds at $\theta$, i.e.,
$\pi(\lfloor x + y \rfloor_+) - \pi(\lfloor x \rfloor_+) = \frac{y}{\log x}(1 + o(1))$ uniformly
for $x^\theta \le y \le x$ as $x \to \infty$. -/
def HeathBrownShortIntervalPrimeAsymptotic : Prop :=
  ∀ θ : ℝ, 7 / 12 < θ → θ ≤ 1 → IsShortIntervalPrimeAsymptotic θ

/-- Unfolding characterization of `Nat.HeathBrownShortIntervalPrimeAsymptotic`. -/
@[grind =]
theorem heathBrownShortIntervalPrimeAsymptotic_iff :
    HeathBrownShortIntervalPrimeAsymptotic ↔
      ∀ θ : ℝ, 7 / 12 < θ → θ ≤ 1 → IsShortIntervalPrimeAsymptotic θ :=
  Iff.rfl

/-- Direct eliminator for `Nat.HeathBrownShortIntervalPrimeAsymptotic` at an exponent
$\theta \in (7/12, 1]$. -/
theorem isShortIntervalPrimeAsymptotic_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    IsShortIntervalPrimeAsymptotic θ :=
  hHB θ hθ_gt hθ_le

private lemma primesLE_sdiff_eq_filter_Ioc (a b : ℕ) :
    Nat.primesLE b \ Nat.primesLE a = (Ioc a b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  grind

/-- For any natural numbers $a \le b$, the number of primes in the half-open integer interval
$(a, b]$ equals $\pi(b) - \pi(a)$. -/
theorem card_primes_Ioc_eq_primeCounting_sub {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  rw [← primesLE_sdiff_eq_filter_Ioc, Finset.card_sdiff_of_subset (Nat.primesLE_mono hab),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- For any natural numbers $a \le b$, the number of primes in $(a, b]$ equals the difference of
prime counts on $[1, b]$ and $[1, a]$. -/
theorem card_primes_Ioc_eq_card_Icc_sub {a b : ℕ} (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card =
      ((Icc 1 b).filter Nat.Prime).card - ((Icc 1 a).filter Nat.Prime).card := by
  rw [card_primes_Ioc_eq_primeCounting_sub hab, ← Nat.primesLE_card_eq_primeCounting b,
    ← Nat.primesLE_card_eq_primeCounting a, Nat.primesLE_eq_filter_Icc_one,
    Nat.primesLE_eq_filter_Icc_one]

/-- For real $x$ and $y \ge 0$, the number of primes in
$(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ equals
$\pi(\lfloor x + y \rfloor_+) - \pi(\lfloor x \rfloor_+)$. -/
theorem card_primes_Ioc_floor_eq_primeCounting_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card =
      Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ :=
  card_primes_Ioc_eq_primeCounting_sub (Nat.floor_le_floor (by linarith))

/-- For real $x$ and $y \ge 0$, the number of primes in
$(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ equals the difference of prime counts on
$[1, \lfloor x + y \rfloor_+]$ and $[1, \lfloor x \rfloor_+]$. -/
theorem card_primes_Ioc_floor_eq_card_Icc_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card =
      ((Icc 1 ⌊x + y⌋₊).filter Nat.Prime).card - ((Icc 1 ⌊x⌋₊).filter Nat.Prime).card :=
  card_primes_Ioc_eq_card_Icc_sub (Nat.floor_le_floor (by linarith))

/-- Real-cast prime-counting difference identity on
$(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ for $y \ge 0$. -/
theorem cast_card_primes_Ioc_floor_eq_primeCounting_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hle : Nat.primeCounting ⌊x⌋₊ ≤ Nat.primeCounting ⌊x + y⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_le_floor (by linarith))
  rw [card_primes_Ioc_floor_eq_primeCounting_sub x hy, Nat.cast_sub hle]

/-- Real-cast $[1, \cdot]$ prime-counting difference identity on
$(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ for $y \ge 0$. -/
theorem cast_card_primes_Ioc_floor_eq_card_Icc_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) =
      (((Icc 1 ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) -
        (((Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  have hsub : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊x + y⌋₊).filter Nat.Prime :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_le_floor (by linarith)))
  rw [card_primes_Ioc_floor_eq_card_Icc_sub x hy, Nat.cast_sub (Finset.card_le_card hsub)]

/-- For $x \ge 0$ and $y \ge 0$, a natural number $p$ belongs to the filtered `Finset.Ioc` of primes
in $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ if and only if $p$ is prime and
$x < p \le x + y$. -/
theorem mem_primes_Ioc_floor_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime ↔ Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y := by
  simp only [mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith : 0 ≤ x + y)]
  tauto

/-- For real $x$ and $y \ge 0$, the sum of $\log p$ over primes in
$(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ equals the short-interval difference
$\vartheta(x + y) - \vartheta(x)$ of Chebyshev's first function. -/
theorem sum_log_primes_Ioc_floor_eq_theta_sub (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta (x + y) - Chebyshev.theta x := by
  have hab : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Chebyshev.theta_eq_sum_primesLE (x + y), Chebyshev.theta_eq_sum_primesLE x,
    ← primesLE_sdiff_eq_filter_Ioc, Finset.sum_sdiff_eq_sub (Nat.primesLE_mono hab)]

/-- For any natural numbers $a, b \in \mathbb{N}$, the logarithm of the product of primes in
$(a, b]$ equals the sum of $\log p$ over primes in $(a, b]$. -/
theorem log_prod_primes_Ioc_eq_sum_log (a b : ℕ) :
    Real.log ((∏ p ∈ (Ioc a b).filter Nat.Prime, p : ℕ) : ℝ) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero

private lemma image_natGenerator_primesLE_rat (u : ℝ) :
    (TauCeti.primesLE ℚ u).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊u⌋₊ := by
  ext p
  simp only [mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hu0 : 0 ≤ u := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hp_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hu0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma primeCount_rat_univ_eq_primeCounting_floor (u : ℝ) :
    TauCeti.primeCount ℚ Set.univ u = (Nat.primeCounting ⌊u⌋₊ : ℝ) := by
  rw [TauCeti.primeCount_apply, Set.indicator_univ, ← Nat.primesLE_card_eq_primeCounting,
    ← image_natGenerator_primesLE_rat u,
    Finset.card_image_of_injective _ (Rat.HeightOneSpectrum.natGenerator_injective (R := 𝓞 ℚ))]
  simp

/-- **The rational Prime Number Theorem**: $\frac{\pi(\lfloor u \rfloor_+)}{u / \log u} \to 1$ as
$u \to \infty$, specialized from `TauCeti.primeCount_univ_isEquivalent_div_log` over
$\mathbb{Q}$. -/
theorem tendsto_primeCounting_floor_div_div_log :
    Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ) / (u / Real.log u)) atTop (𝓝 1) := by
  have heq : TauCeti.primeCount ℚ Set.univ = fun u : ℝ ↦ (Nat.primeCounting ⌊u⌋₊ : ℝ) :=
    funext primeCount_rat_univ_eq_primeCounting_floor
  have hne : ∀ᶠ u : ℝ in atTop, u / Real.log u ≠ 0 :=
    (eventually_ge_atTop (2 : ℝ)).mono fun u hu ↦
      (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  have hequiv := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
  rw [heq, Asymptotics.isEquivalent_iff_tendsto_one hne] at hequiv
  exact hequiv

end DefinitionsAndBridges

/-! ### Exponent Monotonicity, Factorial Non-Tautology, and Full-Interval Non-Vacuity -/

section MonotonicityAndWitnesses

/-- Monotonicity of `Nat.IsShortIntervalPrimeAsymptotic` in the exponent: if
`Nat.IsShortIntervalPrimeAsymptotic` holds at $\theta_1$ and $\theta_1 \le \theta_2$, then
`Nat.IsShortIntervalPrimeAsymptotic` holds at $\theta_2$ since $[x^{\theta_2}, x] \subseteq
[x^{\theta_1}, x]$ for every $x \ge 1$. -/
theorem IsShortIntervalPrimeAsymptotic.mono {θ₁ θ₂ : ℝ}
    (h : IsShortIntervalPrimeAsymptotic θ₁) (hθ : θ₁ ≤ θ₂) :
    IsShortIntervalPrimeAsymptotic θ₂ := by
  intro ε hε
  obtain ⟨X₀, hX₀, hbound⟩ := h ε hε
  refine ⟨X₀, hX₀, fun x hx y hy_lo hy_hi ↦ hbound x hx y ?_ hy_hi⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ).trans hy_lo

/-- Non-tautology of `Nat.IsShortIntervalPrimeAsymptotic` for nonpositive exponents: for every
$\theta \le 0$, `Nat.IsShortIntervalPrimeAsymptotic` fails at $\theta$ because for arbitrarily
large composite numbers $n = (m + 2)! + 2$, the interval $(n - 1/2, n + 1/2]$ of length
$y = 1 \in [x^\theta, x]$ contains zero primes while $1 / \log x > 0$. -/
theorem not_isShortIntervalPrimeAsymptotic_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    ¬ IsShortIntervalPrimeAsymptotic θ := by
  intro h
  obtain ⟨X₀, hX₀, hbound⟩ := h (1 / 2) (by norm_num)
  let m : ℕ := ⌈X₀⌉₊ + 2
  let n : ℕ := m.factorial + 2
  have hm2 : 2 ≤ m := by omega
  have hfac_ge : m ≤ m.factorial := Nat.self_le_factorial m
  have hn_ge_m : m + 2 ≤ n := by dsimp only [n]; omega
  have hn_comp : ¬ Nat.Prime n := by
    have hdvd : 2 ∣ n := dvd_add (Nat.dvd_factorial (by decide) hm2) (dvd_refl 2)
    intro hp
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  let x : ℝ := (n : ℝ) - 1 / 2
  have hx_ge : X₀ ≤ x := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (show ⌈X₀⌉₊ + 4 ≤ n by omega)
    dsimp only [x]
    linarith
  have hx_gt1 : 1 < x := by linarith
  have hy_lo : x ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_gt1.le hθ
  have hy_hi : (1 : ℝ) ≤ x := hx_gt1.le
  have hfloor_x : ⌊x⌋₊ = n - 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_one]
    dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  have hfloor_xy : ⌊x + 1⌋₊ = n := by
    have hx1 : x + 1 = (n : ℝ) + 1 / 2 := by dsimp only [x]; ring
    rw [hx1, Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hempty : (Ioc ⌊x⌋₊ ⌊x + 1⌋₊).filter Nat.Prime = ∅ := by
    rw [hfloor_x, hfloor_xy, Finset.filter_eq_empty_iff]
    intro p hp
    rw [mem_Ioc] at hp
    have hpn : p = n := by omega
    exact hpn ▸ hn_comp
  have hb := hbound x hx_ge 1 hy_lo hy_hi
  rw [hempty, card_empty, Nat.cast_zero, zero_sub, abs_neg] at hb
  have hpos : 0 < 1 / Real.log x := _root_.div_pos one_pos (Real.log_pos hx_gt1)
  rw [abs_of_pos hpos] at hb
  linarith

/-- Non-tautology witness at $\theta = 0$: `Nat.IsShortIntervalPrimeAsymptotic` fails at $0$. -/
theorem not_isShortIntervalPrimeAsymptotic_zero : ¬ IsShortIntervalPrimeAsymptotic 0 :=
  not_isShortIntervalPrimeAsymptotic_of_nonpos le_rfl

/-- Existential non-tautology witness for `Nat.IsShortIntervalPrimeAsymptotic`. -/
theorem exists_not_isShortIntervalPrimeAsymptotic :
    ∃ θ : ℝ, ¬ IsShortIntervalPrimeAsymptotic θ :=
  ⟨0, not_isShortIntervalPrimeAsymptotic_zero⟩

private lemma tendsto_log_div_log_two_mul :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (2 * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log 2 * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log 2 * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log 2)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul two_ne_zero hx0.ne']
  field_simp [hlogx]

/-- Unconditional non-vacuity witness at $\theta = 1$: `Nat.IsShortIntervalPrimeAsymptotic` holds
unconditionally at $1$ by applying `Nat.tendsto_primeCounting_floor_div_div_log` to
$\pi(\lfloor 2 x \rfloor_+) - \pi(\lfloor x \rfloor_+)$, since $y \in [x^1, x]$ forces $y = x$. -/
theorem isShortIntervalPrimeAsymptotic_one : IsShortIntervalPrimeAsymptotic 1 := by
  intro ε hε
  have hPNT := tendsto_primeCounting_floor_div_div_log
  have hPNT2 :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) / ((2 * x) / Real.log (2 * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2_term : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 2) := by
    have hprod := (hPNT2.mul tendsto_log_div_log_two_mul).const_mul (2 : ℝ)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog2x : Real.log (2 * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, hlogx, hlog2x]
  have hdiff : Tendsto
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
        (x / Real.log x)) atTop (𝓝 1) := by
    have hsub := h2_term.sub hPNT
    norm_num at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdiff) ε hε)
  refine ⟨max 2 B, le_max_left 2 B, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 B).trans hx
  have hxB : B ≤ x := (le_max_right 2 B).trans hx
  have hy_eq : y = x := by
    rw [Real.rpow_one] at hy_lo
    linarith
  rw [hy_eq, cast_card_primes_Ioc_floor_eq_primeCounting_sub x (by linarith), ← two_mul]
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hlt : |((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
      (x / Real.log x) - 1| ≤ ε := by
    simpa only [Real.dist_eq] using (hB x hxB).le
  calc |(Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x|
      = |(((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
          (x / Real.log x) - 1) * (x / Real.log x)| := by
          rw [sub_mul, div_mul_cancel₀ _ hquot_pos.ne', one_mul]
    _ = |((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
          (x / Real.log x) - 1| * (x / Real.log x) := by
          rw [abs_mul, abs_of_pos hquot_pos]
    _ ≤ ε * (x / Real.log x) := mul_le_mul_of_nonneg_right hlt hquot_pos.le

/-- Existential non-vacuity witness for `Nat.IsShortIntervalPrimeAsymptotic`. -/
theorem exists_isShortIntervalPrimeAsymptotic :
    ∃ θ : ℝ, IsShortIntervalPrimeAsymptotic θ :=
  ⟨1, isShortIntervalPrimeAsymptotic_one⟩

end MonotonicityAndWitnesses

/-! ### Conditional Consequences of Heath-Brown's Short-Interval Asymptotic -/

section HeathBrownConsequences

private lemma eventually_rpow_le_const_mul_rpow {θ' θ c : ℝ} (hθ : θ' < θ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ θ' ≤ c * x ^ θ := by
  have hpos : 0 < θ - θ' := _root_.sub_pos.mpr hθ
  have htend : Tendsto (fun x : ℝ ↦ x ^ (θ - θ')) atTop atTop :=
    tendsto_rpow_atTop hpos
  filter_upwards [eventually_ge_atTop (1 : ℝ), htend.eventually_ge_atTop (c⁻¹)] with x hx1 hxc
  have hx_pos : 0 < x := by linarith
  have hc_inv : 1 ≤ c * x ^ (θ - θ') := by
    have hmul := mul_le_mul_of_nonneg_left hxc hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at hmul
  have hrpow_pos : 0 ≤ x ^ θ' := Real.rpow_nonneg hx_pos.le θ'
  calc x ^ θ'
      = 1 * x ^ θ' := (one_mul _).symm
    _ ≤ (c * x ^ (θ - θ')) * x ^ θ' := mul_le_mul_of_nonneg_right hc_inv hrpow_pos
    _ = c * (x ^ (θ - θ') * x ^ θ') := by ring
    _ = c * x ^ θ := by rw [← Real.rpow_add hx_pos, sub_add_cancel]

private lemma eventually_half_rpow_le_of_eventually_le {θ' θ c : ℝ} (hθ : θ' < θ) (hc : 0 < c)
    {Δ : ℕ → ℝ} (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k) :
    ∀ᶠ k : ℕ in atTop, ((k : ℝ) / 2) ^ θ' ≤ Δ k := by
  have hreal := eventually_rpow_le_const_mul_rpow hθ
    (mul_pos hc (Real.rpow_pos_of_pos two_pos θ))
  have hhalf_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const two_pos
  filter_upwards [eventually_ge_atTop 1, hhalf_atTop.eventually hreal, hΔ_lo] with k hk1 hrpow hlo
  have hx_pos : 0 < (k : ℝ) / 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    linarith
  have heq : (2 : ℝ) ^ θ * ((k : ℝ) / 2) ^ θ = (k : ℝ) ^ θ := by
    rw [← Real.mul_rpow two_pos.le hx_pos.le, mul_div_cancel₀ _ two_ne_zero]
  calc ((k : ℝ) / 2) ^ θ'
      ≤ c * (2 : ℝ) ^ θ * ((k : ℝ) / 2) ^ θ := hrpow
    _ = c * ((2 : ℝ) ^ θ * ((k : ℝ) / 2) ^ θ) := by ring
    _ = c * (k : ℝ) ^ θ := by rw [heq]
    _ ≤ Δ k := hlo

private lemma dist_div_one_lt_of_abs_sub_le {A B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hb : |A - B| ≤ (ε / 2) * B) :
    dist (A / B) 1 < ε := by
  rw [Real.dist_eq]
  have hdiv : |A / B - 1| = |A - B| / B := by
    calc |A / B - 1| = |(A - B) / B| := by rw [sub_div, div_self hB.ne']
      _ = |A - B| / B := by rw [abs_div, abs_of_pos hB]
  rw [hdiv, div_lt_iff₀ hB]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hB)

/-- Uniform short-interval prime count approximation for any interval-length function
$\Delta : \mathbb{R} \to \mathbb{R}$ satisfying $c x^\theta \le \Delta(x) \le x$ eventually:
assuming `Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$, $c > 0$,
and $\varepsilon > 0$, eventually as $x \to \infty$,
$\bigl\lvert \#\{p \in (\lfloor x \rfloor_+, \lfloor x + \Delta(x) \rfloor_+] : p \text{ prime}\} -
\frac{\Delta(x)}{\log x} \bigr\rvert \le \varepsilon \frac{\Delta(x)}{\log x}$. -/
theorem eventually_abs_card_primes_shortInterval_sub_le_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) (hε : 0 < ε) {Δ : ℝ → ℝ}
    (hΔ_lo : ∀ᶠ x : ℝ in atTop, c * x ^ θ ≤ Δ x) (hΔ_hi : ∀ᶠ x : ℝ in atTop, Δ x ≤ x) :
    ∀ᶠ x : ℝ in atTop,
      |(((Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime).card : ℝ) - Δ x / Real.log x| ≤
        ε * (Δ x / Real.log x) := by
  let θ' : ℝ := (7 / 12 + θ) / 2
  have hθ'_gt : 7 / 12 < θ' := by dsimp only [θ']; linarith
  have hθ'_lt : θ' < θ := by dsimp only [θ']; linarith
  obtain ⟨X₀, _, hbound⟩ := hHB θ' hθ'_gt (hθ'_lt.le.trans hθ_le) ε hε
  filter_upwards [eventually_ge_atTop X₀, eventually_rpow_le_const_mul_rpow hθ'_lt hc, hΔ_lo,
    hΔ_hi] with x hx hrpow hlo hhi
  exact hbound x hx (Δ x) (hrpow.trans hlo) hhi

/-- Asymptotic prime-count ratio along any real interval-length function $\Delta(x)$ satisfying
$c x^\theta \le \Delta(x) \le x$ eventually for $\theta \in (7/12, 1]$ and $c > 0$: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`,
$\frac{\#\{p \in (\lfloor x \rfloor_+, \lfloor x + \Delta(x) \rfloor_+] : p \text{ prime}\}}
{\Delta(x) / \log x} \to 1$ as $x \to \infty$. -/
theorem tendsto_card_primes_shortInterval_div_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℝ → ℝ}
    (hΔ_lo : ∀ᶠ x : ℝ in atTop, c * x ^ θ ≤ Δ x) (hΔ_hi : ∀ᶠ x : ℝ in atTop, Δ x ≤ x) :
    Tendsto
      (fun x : ℝ ↦ (((Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime).card : ℝ) / (Δ x / Real.log x))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev :=
    eventually_abs_card_primes_shortInterval_sub_le_of_heathBrown
      hHB hθ_gt hθ_le hc (half_pos hε) hΔ_lo hΔ_hi
  filter_upwards [eventually_ge_atTop (2 : ℝ), hΔ_lo, hev] with x hx2 hlo hb
  have hΔ_pos : 0 < Δ x := (mul_pos hc (Real.rpow_pos_of_pos (by linarith) θ)).trans_le hlo
  have hquot_pos : 0 < Δ x / Real.log x := _root_.div_pos hΔ_pos (Real.log_pos (by linarith))
  exact dist_div_one_lt_of_abs_sub_le hquot_pos hε hb

private lemma tendsto_half_shortInterval_div_of_bound {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2)
    (F G : ℝ → ℝ → ℝ)
    (hFG : ∀ θ' : ℝ, 7 / 12 < θ' → θ' ≤ 1 → ∀ δ : ℝ, 0 < δ →
      ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ' ≤ y → y ≤ x →
        |F x y - G x y| ≤ δ * G x y)
    (hG_pos : ∀ x : ℝ, 2 ≤ x → ∀ y : ℝ, 0 < y → 0 < G x y) :
    Tendsto (fun k : ℕ ↦ F ((k : ℝ) / 2) (Δ k) / G ((k : ℝ) / 2) (Δ k)) atTop (𝓝 1) := by
  let θ' : ℝ := (7 / 12 + θ) / 2
  have hθ'_gt : 7 / 12 < θ' := by dsimp only [θ']; linarith
  have hθ'_lt : θ' < θ := by dsimp only [θ']; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨X₀, hbound⟩ := hFG θ' hθ'_gt (hθ'_lt.le.trans hθ_le) (ε / 2) (half_pos hε)
  have hX₀_ev : ∀ᶠ k : ℕ in atTop, max 4 (2 * X₀) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 4 (2 * X₀))
  filter_upwards [hX₀_ev, eventually_half_rpow_le_of_eventually_le hθ'_lt hc hΔ_lo,
    hΔ_hi] with k hk hlo' hhi
  have hk2 : (2 : ℝ) ≤ (k : ℝ) / 2 := by
    have := (le_max_left 4 (2 * X₀)).trans hk
    linarith
  have hkX : X₀ ≤ (k : ℝ) / 2 := by
    have := (le_max_right 4 (2 * X₀)).trans hk
    linarith
  have hΔ_pos : 0 < Δ k := (Real.rpow_pos_of_pos (by linarith) θ').trans_le hlo'
  exact dist_div_one_lt_of_abs_sub_le (hG_pos _ hk2 _ hΔ_pos) hε
    (hbound ((k : ℝ) / 2) hkX (Δ k) hlo' hhi)

/-- Half-point short-interval prime count ratio with denominator $\Delta(k) / \log(k / 2)$:
assuming `Nat.HeathBrownShortIntervalPrimeAsymptotic`, for any sequence
$\Delta : \mathbb{N} \to \mathbb{R}$ satisfying $c k^\theta \le \Delta(k) \le k / 2$ eventually for
$\theta \in (7/12, 1]$ and $c > 0$,
$\frac{\#\{p \in (\lfloor k / 2 \rfloor_+, \lfloor k / 2 + \Delta(k) \rfloor_+] : p \text{ prime}\}}
{\Delta(k) / \log(k / 2)} \to 1$ as $k \to \infty$. -/
theorem tendsto_card_primes_half_shortInterval_div_log_half_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (((Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime).card : ℝ) /
          (Δ k / Real.log ((k : ℝ) / 2)))
      atTop (𝓝 1) :=
  tendsto_half_shortInterval_div_of_bound hθ_gt hθ_le hc hΔ_lo hΔ_hi
    (fun x y ↦ (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ))
    (fun x y ↦ y / Real.log x)
    (fun θ' hθ'_gt hθ'_le δ hδ ↦
      let ⟨X₀, _, hbound⟩ := hHB θ' hθ'_gt hθ'_le δ hδ; ⟨X₀, hbound⟩)
    (fun _ hx2 _ hy ↦ _root_.div_pos hy (Real.log_pos (by linarith)))

/-- Half-point short-interval prime count ratio with denominator $\Delta(k) / \log k$: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for any sequence $\Delta : \mathbb{N} \to \mathbb{R}$
satisfying $c k^\theta \le \Delta(k) \le k / 2$ eventually for $\theta \in (7/12, 1]$ and $c > 0$,
$\frac{\#\{p \in (\lfloor k / 2 \rfloor_+, \lfloor k / 2 + \Delta(k) \rfloor_+] : p \text{ prime}\}}
{\Delta(k) / \log k} \to 1$ as $k \to \infty$. -/
theorem tendsto_card_primes_half_shortInterval_div_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (((Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime).card : ℝ) /
          (Δ k / Real.log (k : ℝ)))
      atTop (𝓝 1) := by
  have hhalf :=
    tendsto_card_primes_half_shortInterval_div_log_half_of_heathBrown
      hHB hθ_gt hθ_le hc hΔ_lo hΔ_hi
  have hlog : Tendsto
      (fun k : ℕ ↦ Real.log ((k : ℝ) / 2) / Real.log (2 * ((k : ℝ) / 2))) atTop (𝓝 1) :=
    tendsto_log_div_log_two_mul.comp (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  have hquot := hhalf.div hlog one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 4, hΔ_lo] with k hk hlo
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hΔ_ne : Δ k ≠ 0 :=
    ((mul_pos hc (Real.rpow_pos_of_pos (by linarith) θ)).trans_le hlo).ne'
  have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog_half : Real.log ((k : ℝ) / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
  dsimp only [Pi.div_apply]
  rw [mul_div_cancel₀ (k : ℝ) two_ne_zero]
  field_simp [hΔ_ne, hlogk, hlog_half]

/-- Uniform short-interval Chebyshev $\vartheta$ asymptotic from
`Nat.IsShortIntervalPrimeAsymptotic`: if `Nat.IsShortIntervalPrimeAsymptotic` holds at $\theta$,
then for every $\varepsilon > 0$ there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all
$y \in [x^\theta, x]$,
$\bigl\lvert \sum_{p \in (\lfloor x \rfloor_+, \lfloor x + y \rfloor_+],\ p \text{ prime}} \log p -
y \bigr\rvert \le \varepsilon y$. -/
theorem abs_sum_log_primes_shortInterval_sub_le_of_isShortInterval {θ : ℝ}
    (hAsymp : IsShortIntervalPrimeAsymptotic θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - y| ≤ ε * y := by
  let δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_leε : δ ≤ ε / 3 := min_le_left _ _
  obtain ⟨X₁, hX₁, hbound⟩ := hAsymp δ hδ_pos
  let X₀ : ℝ := max X₁ (Real.exp (6 * Real.log 2 / ε))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁.trans (le_max_left _ _)
  refine ⟨X₀, hX₀_ge2, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp (6 * Real.log 2 / ε) ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := hX₁.trans hx1
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := (Real.rpow_pos_of_pos hx_pos θ).trans_le hy_lo
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_div : Real.log 2 / Real.log x ≤ ε / 6 := by
    have hlog_ge : 6 * Real.log 2 / ε ≤ Real.log x := by
      have hle := Real.log_le_log (Real.exp_pos _) hx_exp
      rwa [Real.log_exp] at hle
    rw [div_le_iff₀ hlogx_pos]
    have hmul := (div_le_iff₀ hε).mp hlog_ge
    linarith
  set S := (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  have hmem_bounds : ∀ p ∈ S, Real.log x ≤ Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.log x + Real.log 2 := by
    intro p hp
    obtain ⟨hp_prime, hxp, hpxy⟩ := (mem_primes_Ioc_floor_iff hx_pos.le hy_pos.le).mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlo_p : Real.log x ≤ Real.log (p : ℝ) := Real.log_le_log hx_pos hxp.le
    have hhi_p : Real.log (p : ℝ) ≤ Real.log x + Real.log 2 := by
      have hp2x : (p : ℝ) ≤ 2 * x := by linarith
      calc Real.log (p : ℝ)
          ≤ Real.log (2 * x) := Real.log_le_log hp_pos hp2x
        _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
        _ = Real.log x + Real.log 2 := add_comm _ _
    exact ⟨hlo_p, hhi_p⟩
  have hsum_lo : (S.card : ℝ) * Real.log x ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun p hp ↦ (hmem_bounds p hp).1
  have hsum_hi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * (Real.log x + Real.log 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun p hp ↦ (hmem_bounds p hp).2
  have hb := abs_sub_le_iff.mp (hbound x hx1 y hy_lo hy_hi)
  have hcard_lo : (1 - δ) * (y / Real.log x) ≤ (S.card : ℝ) := by linarith [hb.2]
  have hcard_hi : (S.card : ℝ) ≤ (1 + δ) * (y / Real.log x) := by linarith [hb.1]
  have hlo_final : (1 - ε) * y ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc (1 - ε) * y
        ≤ (1 - δ) * y := mul_le_mul_of_nonneg_right (by linarith) hy_pos.le
      _ = ((1 - δ) * (y / Real.log x)) * Real.log x := by
          rw [mul_assoc, div_mul_cancel₀ _ hlogx_pos.ne']
      _ ≤ (S.card : ℝ) * Real.log x := mul_le_mul_of_nonneg_right hcard_lo hlogx_pos.le
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := hsum_lo
  have hhi_final : ∑ p ∈ S, Real.log (p : ℝ) ≤ (1 + ε) * y := by
    have hlog_add_nn : 0 ≤ Real.log x + Real.log 2 :=
      add_nonneg hlogx_pos.le (Real.log_nonneg one_le_two)
    have hrewrite :
        ((1 + δ) * (y / Real.log x)) * (Real.log x + Real.log 2) =
          (1 + δ) * (1 + Real.log 2 / Real.log x) * y := by
      have hne : Real.log x ≠ 0 := hlogx_pos.ne'
      field_simp [hne]
    have h1δ_le2 : 1 + δ ≤ 2 := by linarith
    have hprod_le : (1 + δ) * (1 + Real.log 2 / Real.log x) ≤ 1 + ε := by
      have h1 : (1 + δ) * (1 + Real.log 2 / Real.log x) =
          1 + δ + (1 + δ) * (Real.log 2 / Real.log x) := by ring
      have h2 : (1 + δ) * (Real.log 2 / Real.log x) ≤ 2 * (ε / 6) :=
        mul_le_mul h1δ_le2 hlog2_div (div_nonneg (Real.log_nonneg one_le_two) hlogx_pos.le)
          two_pos.le
      linarith
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ (S.card : ℝ) * (Real.log x + Real.log 2) := hsum_hi
      _ ≤ ((1 + δ) * (y / Real.log x)) * (Real.log x + Real.log 2) :=
          mul_le_mul_of_nonneg_right hcard_hi hlog_add_nn
      _ = (1 + δ) * (1 + Real.log 2 / Real.log x) * y := hrewrite
      _ ≤ (1 + ε) * y := mul_le_mul_of_nonneg_right hprod_le hy_pos.le
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform short-interval Chebyshev $\vartheta$ asymptotic under
`Nat.HeathBrownShortIntervalPrimeAsymptotic`: for every $\theta \in (7/12, 1]$ and
$\varepsilon > 0$,
there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$,
$\bigl\lvert \sum_{p \in (\lfloor x \rfloor_+, \lfloor x + y \rfloor_+],\ p \text{ prime}} \log p -
y \bigr\rvert \le \varepsilon y$. -/
theorem abs_sum_log_primes_shortInterval_sub_le_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - y| ≤ ε * y :=
  abs_sum_log_primes_shortInterval_sub_le_of_isShortInterval (hHB θ hθ_gt hθ_le) hε

/-- Uniform short-interval difference asymptotic for `Chebyshev.theta`: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$ and
$\varepsilon > 0$,
there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$,
$\lvert \vartheta(x + y) - \vartheta(x) - y \rvert \le \varepsilon y$. -/
theorem abs_theta_add_sub_theta_sub_le_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤ ε * y := by
  obtain ⟨X₀, hX₀, hbound⟩ :=
    abs_sum_log_primes_shortInterval_sub_le_of_heathBrown hHB hθ_gt hθ_le hε
  refine ⟨X₀, hX₀, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hy_nn : 0 ≤ y := (Real.rpow_pos_of_pos hx_pos θ).le.trans hy_lo
  rw [← sum_log_primes_Ioc_floor_eq_theta_sub x hy_nn]
  exact hbound x hx y hy_lo hy_hi

/-- Uniform short-interval prime-product logarithm asymptotic: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$ and
$\varepsilon > 0$,
there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$, the prime
product $P(x, y)$ over $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ satisfies
$\lvert \log P(x, y) - y \rvert \le \varepsilon y$. -/
theorem abs_log_prod_primes_shortInterval_sub_le_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |Real.log ((∏ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, p : ℕ) : ℝ) - y| ≤ ε * y := by
  obtain ⟨X₀, hX₀, hbound⟩ :=
    abs_sum_log_primes_shortInterval_sub_le_of_heathBrown hHB hθ_gt hθ_le hε
  refine ⟨X₀, hX₀, fun x hx y hy_lo hy_hi ↦ ?_⟩
  rw [log_prod_primes_Ioc_eq_sum_log]
  exact hbound x hx y hy_lo hy_hi

private lemma exp_le_cast_prod_primes_Ioc_of_le_sum_log {a b : ℕ} {B : ℝ}
    (hB : B ≤ ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log (p : ℝ)) :
    Real.exp B ≤ ((∏ p ∈ (Ioc a b).filter Nat.Prime, p : ℕ) : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Ioc a b).filter Nat.Prime, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (mem_filter.mp hp).2.pos)
  rw [← log_prod_primes_Ioc_eq_sum_log] at hB
  exact (Real.exp_le_exp.mpr hB).trans_eq (Real.exp_log hprod_pos)

/-- Exponential lower bound on the product of primes in short intervals: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$ and $\eta > 0$, there
exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$, the prime product
over $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ is at least $\exp((1 - \eta) y)$. -/
theorem exp_one_sub_mul_le_prod_primes_shortInterval_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ η : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hη : 0 < η) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      Real.exp ((1 - η) * y) ≤
        ((∏ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, p : ℕ) : ℝ) := by
  obtain ⟨X₀, hX₀, hbound⟩ :=
    abs_sum_log_primes_shortInterval_sub_le_of_heathBrown hHB hθ_gt hθ_le hη
  refine ⟨X₀, hX₀, fun x hx y hy_lo hy_hi ↦ exp_le_cast_prod_primes_Ioc_of_le_sum_log ?_⟩
  linarith [(abs_le.mp (hbound x hx y hy_lo hy_hi)).1]

/-- Half-point short-interval Chebyshev $\vartheta$ asymptotic: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for any sequence $\Delta : \mathbb{N} \to \mathbb{R}$
satisfying $c k^\theta \le \Delta(k) \le k / 2$ eventually for $\theta \in (7/12, 1]$ and $c > 0$,
$\frac{\sum_{p \in (\lfloor k / 2 \rfloor_+, \lfloor k / 2 + \Delta(k) \rfloor_+],\ p \text{ prime}}
\log p}{\Delta(k)} \to 1$ as $k \to \infty$. -/
theorem tendsto_sum_log_primes_half_shortInterval_div_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (∑ p ∈ (Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime, Real.log (p : ℝ)) /
          Δ k)
      atTop (𝓝 1) :=
  tendsto_half_shortInterval_div_of_bound hθ_gt hθ_le hc hΔ_lo hΔ_hi
    (fun x y ↦ ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    (fun _ y ↦ y)
    (fun _ hθ'_gt hθ'_le _ hδ ↦
      let ⟨X₀, _, hbound⟩ :=
        abs_sum_log_primes_shortInterval_sub_le_of_heathBrown hHB hθ'_gt hθ'_le hδ
      ⟨X₀, hbound⟩)
    (fun _ _ _ hy ↦ hy)

/-- Half-point exponential prime-product lower bound: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for any $\theta \in (7/12, 1]$, $c > 0$, $\eta > 0$,
and sequence $\Delta : \mathbb{N} \to \mathbb{R}$ satisfying $c k^\theta \le \Delta(k) \le k / 2$
eventually, eventually as $k \to \infty$ the prime product over
$(\lfloor k / 2 \rfloor_+, \lfloor k / 2 + \Delta(k) \rfloor_+]$ is at least
$\exp((1 - \eta) \Delta(k))$. -/
theorem eventually_exp_one_sub_mul_le_prod_primes_half_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ c η : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) (hη : 0 < η) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp ((1 - η) * Δ k) ≤
        ((∏ p ∈ (Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime, p : ℕ) : ℝ) := by
  have htend :=
    tendsto_sum_log_primes_half_shortInterval_div_of_heathBrown hHB hθ_gt hθ_le hc hΔ_lo hΔ_hi
  filter_upwards [eventually_ge_atTop 4, hΔ_lo, (Metric.tendsto_nhds.mp htend) η hη] with
    k hk hlo hdist
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hΔ_pos : 0 < Δ k := (mul_pos hc (Real.rpow_pos_of_pos (by linarith) θ)).trans_le hlo
  rw [Real.dist_eq] at hdist
  refine exp_le_cast_prod_primes_Ioc_of_le_sum_log ((le_div_iff₀ hΔ_pos).mp ?_)
  linarith [(abs_lt.mp hdist).1]

/-- Eventual existence of primes in short intervals $(x, x + y]$ for $y \in [x^\theta, x]$: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$ there exists
$X_0 \ge 2$ such that for all $x \ge X_0$ and all $y \in [x^\theta, x]$, there exists a prime
$p \in \mathbb{N}$ satisfying $x < p \le x + y$. -/
theorem exists_prime_shortInterval_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y := by
  obtain ⟨X₀, hX₀, hbound⟩ := hHB θ hθ_gt hθ_le (1 / 2) (by norm_num)
  refine ⟨X₀, hX₀, fun x hx y hy_lo hy_hi ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := (Real.rpow_pos_of_pos hx_pos θ).trans_le hy_lo
  have hquot_pos : 0 < y / Real.log x := _root_.div_pos hy_pos (Real.log_pos (by linarith))
  have hb := (abs_sub_le_iff.mp (hbound x hx y hy_lo hy_hi)).2
  have hcard_pos : 0 < (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) := by linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  exact ⟨p, (mem_primes_Ioc_floor_iff hx_pos.le hy_pos.le).mp hp⟩

/-- Specialization of short-interval prime existence at $y = x^\theta$: assuming
`Nat.HeathBrownShortIntervalPrimeAsymptotic`, for every $\theta \in (7/12, 1]$ there exists
$X_0 \ge 2$ such that for all $x \ge X_0$, there exists a prime $p \in \mathbb{N}$ with
$x < p \le x + x^\theta$. -/
theorem exists_prime_gt_and_le_add_rpow_of_heathBrown
    (hHB : HeathBrownShortIntervalPrimeAsymptotic) {θ : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ θ := by
  obtain ⟨X₀, hX₀, hex⟩ := exists_prime_shortInterval_of_heathBrown hHB hθ_gt hθ_le
  refine ⟨X₀, hX₀, fun x hx ↦ hex x hx (x ^ θ) le_rfl ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_le).trans_eq (Real.rpow_one x)

end HeathBrownConsequences

end Nat

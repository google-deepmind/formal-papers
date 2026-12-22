module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Short-Interval Prime Density Predicates and Forward-Interval Bridges

This module develops lower-bound short-interval prime density theory at an arbitrary real exponent
$\theta \in \mathbb{R}$, unconditional base cases, hypothesis-sharpness counterexamples, and
forward-interval prime-sum bridges under standard Lean axioms:

1. **Short-interval prime density predicate**: `Nat.HasShortIntervalPrimeDensity θ` asserts that
   there exist $c > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$, the number of primes in the
   half-open interval $(\lfloor x - x^\theta \rfloor_+, \lfloor x \rfloor_+]$ is at least
   $c \, x^\theta / \log x$.
2. **Unconditional base case and boundary sharpness (standard Lean axioms)**:
   - At $\theta = 1$, `Nat.hasShortIntervalPrimeDensity_one` holds unconditionally from the rational
     Prime Number Theorem (`Nat.tendsto_primeCounting_floor_div_div_log`).
   - For $\theta \le 0$, `Nat.not_hasShortIntervalPrimeDensity_of_nonpos` refutes density via
     composite factorial intervals around $(m + 2)! + 2$.
   - For $\theta > 1$, `Nat.not_hasShortIntervalPrimeDensity_of_one_lt` refutes density since
     $\pi(\lfloor x \rfloor_+) \sim x / \log x = o(x^\theta / \log x)$.
3. **Backward-to-forward short-interval bridges**: for any $0 < \theta < 1$,
   `Nat.HasShortIntervalPrimeDensity θ` transfers via the Mean Value Theorem on $t \mapsto t^\theta$
   to a positive-proportion prime count in $(\lfloor x \rfloor_+, \lfloor x + x^\theta \rfloor_+]$,
   to a lower bound $\sum_{x < p \le x + x^\theta} \log p \ge c \, x^\theta$, and to eventual
   prime existence in $(x, x + x^\theta]$.

## Main declarations

- `Nat.HasShortIntervalPrimeDensity`, `Nat.hasShortIntervalPrimeDensity_def`,
  `Nat.hasShortIntervalPrimeDensity_iff`
- `Nat.hasShortIntervalPrimeDensity_one`, `Nat.not_hasShortIntervalPrimeDensity_of_nonpos`,
  `Nat.not_hasShortIntervalPrimeDensity_zero`, `Nat.not_hasShortIntervalPrimeDensity_of_one_lt`
- `Nat.exists_card_primes_Ioc_add_rpow_ge_of_hasDensity`,
  `Nat.exists_sum_log_primes_Ioc_add_rpow_ge_of_hasDensity`,
  `Nat.exists_prime_gt_and_le_add_rpow_of_hasDensity`

## References

* I. Bochkov, R. Romanov, *On zeroes and poles of Helson zeta functions*, arXiv:2106.15949
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

section Definitions

/-- Parameterized short-interval prime lower-bound density at real exponent $\theta$: there exist
$c > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$, the interval
$(\lfloor x - x^\theta \rfloor_+, \lfloor x \rfloor_+]$ contains at least $c \, x^\theta / \log x$
primes. -/
def HasShortIntervalPrimeDensity (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    c * (x ^ θ / Real.log x) ≤
      (((Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ)

/-- Definitional unfolding of `Nat.HasShortIntervalPrimeDensity`. -/
theorem hasShortIntervalPrimeDensity_def (θ : ℝ) :
    HasShortIntervalPrimeDensity θ =
      (∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
        c * (x ^ θ / Real.log x) ≤
          (((Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ)) := by
  rfl

/-- Unfolding characterization of `Nat.HasShortIntervalPrimeDensity`. -/
@[grind =]
theorem hasShortIntervalPrimeDensity_iff {θ : ℝ} :
    HasShortIntervalPrimeDensity θ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
        c * (x ^ θ / Real.log x) ≤
          (((Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  rfl

end Definitions

section BaseCaseAndSharpness

/-- Unconditional base case under standard Lean axioms at $\theta = 1$:
`Nat.HasShortIntervalPrimeDensity 1` holds by the rational Prime Number Theorem
(`Nat.tendsto_primeCounting_floor_div_div_log`). -/
theorem hasShortIntervalPrimeDensity_one : HasShortIntervalPrimeDensity 1 := by
  rw [hasShortIntervalPrimeDensity_iff]
  have htend := tendsto_primeCounting_floor_div_div_log
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num))
  refine ⟨1 / 2, by norm_num, max 2 B, le_max_left 2 B, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 B).trans hx
  have hxB : B ≤ x := (le_max_right 2 B).trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) hlog_pos
  have hdist : |(Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1| < 1 / 2 := by
    simpa only [Real.dist_eq] using hB x hxB
  have hlo : (1 / 2 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have h1 : 1 / 2 < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) := by
      linarith [(abs_lt.mp hdist).1]
    exact (le_div_iff₀ hquot_pos).mp h1.le
  have hcard :
      ((Ioc ⌊x - x ^ (1 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [Real.rpow_one, sub_self, Nat.floor_zero,
      card_primes_Ioc_eq_primeCounting_sub (Nat.zero_le _), Nat.primeCounting_zero, Nat.sub_zero]
  rw [hcard, Real.rpow_one]
  exact hlo

/-- Hypothesis-sharpness counterexample for nonpositive exponents: for every $\theta \le 0$,
`Nat.HasShortIntervalPrimeDensity θ` fails, witnessed by composite numbers $n = (m + 2)! + 2$
and evaluation points $x = n + 1/2$. -/
theorem not_hasShortIntervalPrimeDensity_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    ¬ HasShortIntervalPrimeDensity θ := by
  rw [hasShortIntervalPrimeDensity_iff]
  intro h
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := h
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
  let x : ℝ := (n : ℝ) + 1 / 2
  have hx_ge : X₀ ≤ x := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (show ⌈X₀⌉₊ + 4 ≤ n by omega)
    dsimp only [x]
    linarith
  have hx_gt1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hrpow_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have hrpow_le1 : x ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx_gt1.le hθ
  have hfloor_x : ⌊x⌋₊ = n := by
    rw [Nat.floor_eq_iff hx_pos.le]
    dsimp only [x]
    exact ⟨by linarith, by linarith⟩
  have hsub_ge : (n : ℝ) - 1 ≤ x - x ^ θ := by dsimp only [x]; linarith
  have hsub_nn : 0 ≤ x - x ^ θ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hfloor_lo : n - 1 ≤ ⌊x - x ^ θ⌋₊ := by
    rw [Nat.le_floor_iff hsub_nn]
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hn1, Nat.cast_one]
    exact hsub_ge
  have hempty : (Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime = ∅ := by
    rw [hfloor_x, Finset.filter_eq_empty_iff]
    intro p hp
    rw [mem_Ioc] at hp
    have hpn : p = n := by omega
    exact hpn ▸ hn_comp
  have hb := hbound x hx_ge
  rw [hempty, card_empty, Nat.cast_zero] at hb
  have hrhs_pos : 0 < c * (x ^ θ / Real.log x) :=
    mul_pos hc (_root_.div_pos hrpow_pos (Real.log_pos hx_gt1))
  linarith

/-- Non-tautology witness at $\theta = 0$: `Nat.HasShortIntervalPrimeDensity 0` fails. -/
theorem not_hasShortIntervalPrimeDensity_zero : ¬ HasShortIntervalPrimeDensity 0 :=
  not_hasShortIntervalPrimeDensity_of_nonpos le_rfl

/-- Hypothesis-sharpness counterexample for $\theta > 1$: `Nat.HasShortIntervalPrimeDensity θ`
fails whenever $1 < \theta$, because $\pi(\lfloor x \rfloor_+) \sim x / \log x = o(x^\theta /
\log x)$. -/
theorem not_hasShortIntervalPrimeDensity_of_one_lt {θ : ℝ} (hθ : 1 < θ) :
    ¬ HasShortIntervalPrimeDensity θ := by
  rw [hasShortIntervalPrimeDensity_iff]
  intro h
  obtain ⟨c, hc, X₀, hX₀, hbound⟩ := h
  have htend := tendsto_primeCounting_floor_div_div_log
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) 1 one_pos)
  have hrpow_top : Tendsto (fun x : ℝ ↦ x ^ (θ - 1)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hθ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hrpow_top.eventually_gt_atTop (2 / c))
  let x : ℝ := max (max X₀ B) (max M 2)
  have hxX₀ : X₀ ≤ x := (le_max_left X₀ B).trans (le_max_left _ _)
  have hxB : B ≤ x := (le_max_right X₀ B).trans (le_max_left _ _)
  have hxM : M ≤ x := (le_max_left M 2).trans (le_max_right _ _)
  have hx2 : 2 ≤ x := (le_max_right M 2).trans (le_max_right _ _)
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos hlog_pos
  have hdist : |(Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1| < 1 := by
    simpa only [Real.dist_eq] using hB x hxB
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * (x / Real.log x) := by
    have h1 : (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ≤ 2 := by
      linarith [(abs_lt.mp hdist).2]
    exact (div_le_iff₀ hquot_pos).mp h1
  have hcard_le : (((Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    have hsub : (Ioc ⌊x - x ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆
        (Ioc 0 ⌊x⌋₊).filter Nat.Prime :=
      filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))
    have hcard0 : ((Ioc 0 ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
      rw [card_primes_Ioc_eq_primeCounting_sub (Nat.zero_le _), Nat.primeCounting_zero,
        Nat.sub_zero]
    exact_mod_cast hcard0 ▸ Finset.card_le_card hsub
  have hrpow_gt : 2 < c * x ^ (θ - 1) := by
    have hlt := hM x hxM
    rwa [div_lt_iff₀ hc, mul_comm] at hlt
  have hsplit : c * (x ^ θ / Real.log x) = (c * x ^ (θ - 1)) * (x / Real.log x) := by
    have hpow : x ^ θ = x ^ (θ - 1) * x := by
      calc x ^ θ = x ^ ((θ - 1) + 1) := by rw [sub_add_cancel]
        _ = x ^ (θ - 1) * x ^ (1 : ℝ) := Real.rpow_add hx_pos _ _
        _ = x ^ (θ - 1) * x := by rw [Real.rpow_one]
    rw [hpow]
    ring
  have hb := hbound x hxX₀
  rw [hsplit] at hb
  have hlt_rhs : 2 * (x / Real.log x) < (c * x ^ (θ - 1)) * (x / Real.log x) :=
    mul_lt_mul_of_pos_right hrpow_gt hquot_pos
  linarith

end BaseCaseAndSharpness

section ForwardBridges

private lemma tendsto_log_mul_rpow_neg_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-η)) atTop (𝓝 0) := by
  have hlo := isLittleO_log_rpow_atTop hη
  have hdiv : Tendsto (fun x : ℝ ↦ Real.log x / x ^ η) atTop (𝓝 0) :=
    hlo.tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le, div_eq_mul_inv]

/-- Backward-to-forward short-interval transfer: if $0 < \theta < 1$ and
`Nat.HasShortIntervalPrimeDensity θ` holds, then for sufficiently large $x$, the forward
half-open interval $(\lfloor x \rfloor_+, \lfloor x + x^\theta \rfloor_+]$ contains at least
$c \, x^\theta / \log x$ primes for some constant $c > 0$. -/
theorem exists_card_primes_Ioc_add_rpow_ge_of_hasDensity
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hD : HasShortIntervalPrimeDensity θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * (x ^ θ / Real.log x) ≤
        (((Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime).card : ℝ) := by
  rw [hasShortIntervalPrimeDensity_iff] at hD
  obtain ⟨c₀, hc₀, X₁, hX₁, hdens⟩ := hD
  let η : ℝ := 1 - θ
  have hη : 0 < η := sub_pos.mpr hθ_lt
  have htail₁ : Tendsto (fun x : ℝ ↦ θ * (Real.log x * x ^ (-η))) atTop (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_neg_zero hη).const_mul θ
  have htail₂ : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-θ)) atTop (𝓝 0) :=
    tendsto_log_mul_rpow_neg_zero hθ_pos
  have hsum_tend := htail₁.add htail₂
  rw [add_zero] at hsum_tend
  obtain ⟨X₂, hX₂⟩ :=
    eventually_atTop.mp (hsum_tend.eventually_le_const (by positivity : (0 : ℝ) < c₀ / 4))
  let X₀ : ℝ := max (max X₁ X₂) 2
  have hX₀_ge2 : 2 ≤ X₀ := le_max_right _ _
  refine ⟨c₀ / 4, by positivity, X₀, hX₀_ge2, fun x hx ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx_ge2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have hrpow_le_x : x ^ θ ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_lt.le
  let z : ℝ := x + x ^ θ
  have hz_ge_x : x ≤ z := by dsimp only [z]; linarith
  have hz_le_2x : z ≤ 2 * x := by dsimp only [z]; linarith
  have hz_ge_X₁ : X₁ ≤ z := hx1.trans hz_ge_x
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_le : Real.log z ≤ 2 * Real.log x := by
    calc Real.log z ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hz_le_2x
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
      _ ≤ Real.log x + Real.log x := by linarith [Real.log_le_log zero_lt_two hx_ge2]
      _ = 2 * Real.log x := (two_mul _).symm
  have hzrpow_ge : x ^ θ ≤ z ^ θ :=
    Real.rpow_le_rpow hx_pos.le hz_ge_x hθ_pos.le
  have hdz := hdens z hz_ge_X₁
  have hlb_z : (c₀ / 2) * (x ^ θ / Real.log x) ≤
      (((Ioc ⌊z - z ^ θ⌋₊ ⌊z⌋₊).filter Nat.Prime).card : ℝ) := by
    refine le_trans ?_ hdz
    have h1 : x ^ θ / (2 * Real.log x) ≤ z ^ θ / Real.log z :=
      div_le_div₀ (hrpow_pos.trans_le hzrpow_ge).le hzrpow_ge hlogz_pos hlogz_le
    calc (c₀ / 2) * (x ^ θ / Real.log x)
        = c₀ * (x ^ θ / (2 * Real.log x)) := by ring
      _ ≤ c₀ * (z ^ θ / Real.log z) := mul_le_mul_of_nonneg_left h1 hc₀.le
  have hmvt : z ^ θ - x ^ θ ≤ θ * x ^ (2 * θ - 1) := by
    have hxz : x < z := by dsimp only [z]; linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc x z) := fun t ht ↦
      (Real.continuousAt_rpow_const t θ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x z,
        HasDerivAt (fun u : ℝ ↦ u ^ θ) (θ * t ^ (θ - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t : ℝ ↦ θ * t ^ (θ - 1)) hxz hcont hderiv
    have hξ_rpow : ξ ^ (θ - 1) ≤ x ^ (θ - 1) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hξ.1.le (by linarith)
    have hdiff_eq : z ^ θ - x ^ θ = θ * ξ ^ (θ - 1) * x ^ θ := by
      have hzx_ne : z - x ≠ 0 := sub_ne_zero.mpr hxz.ne'
      rw [eq_div_iff hzx_ne] at hslope
      have hzx : z - x = x ^ θ := by dsimp only [z]; ring
      rw [hzx] at hslope
      linarith [hslope]
    calc z ^ θ - x ^ θ
        = θ * ξ ^ (θ - 1) * x ^ θ := hdiff_eq
      _ ≤ θ * x ^ (θ - 1) * x ^ θ := by gcongr
      _ = θ * (x ^ (θ - 1) * x ^ θ) := by ring
      _ = θ * x ^ (2 * θ - 1) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hsub_le_x : z - z ^ θ ≤ x := by
    have h1 : x ^ θ ≤ z ^ θ := hzrpow_ge
    dsimp only [z]; linarith
  have hsub_nn : 0 ≤ z - z ^ θ := by
    have hgap : θ * x ^ (2 * θ - 1) ≤ x := by
      have hxθ_le : x ^ (2 * θ - 1) ≤ x := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith) (show (2 * θ - 1 : ℝ) ≤ 1 by linarith)
      exact (mul_le_mul hθ_lt.le hxθ_le (Real.rpow_nonneg hx_pos.le _) zero_le_one).trans
        (by linarith)
    have h2 : z - z ^ θ = x - (z ^ θ - x ^ θ) := by dsimp only [z]; ring
    linarith
  have hfloor_le : ⌊z - z ^ θ⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hsub_le_x
  have hfloor_x_le : ⌊x⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hz_ge_x
  have hcard_split :
      ((Ioc ⌊z - z ^ θ⌋₊ ⌊z⌋₊).filter Nat.Prime).card ≤
        ((Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card +
          ((Ioc ⌊x⌋₊ ⌊z⌋₊).filter Nat.Prime).card := by
    have hsub : (Ioc ⌊z - z ^ θ⌋₊ ⌊z⌋₊).filter Nat.Prime ⊆
        (Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime ∪
          (Ioc ⌊x⌋₊ ⌊z⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      rcases le_or_gt p ⌊x⌋₊ with hle | hgt
      · exact Or.inl ⟨⟨hp.1.1, hle⟩, hp.2⟩
      · exact Or.inr ⟨⟨hgt, hp.1.2⟩, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hleft_card :
      (((Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ θ * x ^ (2 * θ - 1) + 1 := by
    have h1 : ((Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card ≤
        (Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).card :=
      Finset.card_filter_le _ _
    have h2 : (Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).card = ⌊x⌋₊ - ⌊z - z ^ θ⌋₊ := Nat.card_Ioc _ _
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have h4 : z - z ^ θ - 1 < (⌊z - z ^ θ⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h5 : (((⌊x⌋₊ - ⌊z - z ^ θ⌋₊ : ℕ) : ℝ)) = (⌊x⌋₊ : ℝ) - (⌊z - z ^ θ⌋₊ : ℝ) := by
      rw [Nat.cast_sub hfloor_le]
    have h6 : (((Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤
        (⌊x⌋₊ : ℝ) - (⌊z - z ^ θ⌋₊ : ℝ) := by
      exact_mod_cast h2 ▸ h1
    have h7 : x - (z - z ^ θ) = z ^ θ - x ^ θ := by dsimp only [z]; ring
    linarith
  have herr_bd : θ * x ^ (2 * θ - 1) + 1 ≤ (c₀ / 4) * (x ^ θ / Real.log x) := by
    have hval := hX₂ x hx2
    have hmul := mul_le_mul_of_nonneg_right hval (_root_.div_pos hrpow_pos hlogx_pos).le
    have hrhs_eq :
        (θ * (Real.log x * x ^ (-η)) + Real.log x * x ^ (-θ)) * (x ^ θ / Real.log x) =
          θ * x ^ (2 * θ - 1) + 1 := by
      have hr1 : x ^ (-η) * x ^ θ = x ^ (2 * θ - 1) := by
        rw [← Real.rpow_add hx_pos, show -η + θ = 2 * θ - 1 by dsimp only [η]; ring]
      have hr2 : x ^ (-θ) * x ^ θ = 1 := by
        rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
      calc (θ * (Real.log x * x ^ (-η)) + Real.log x * x ^ (-θ)) * (x ^ θ / Real.log x)
          = θ * (x ^ (-η) * x ^ θ) * (Real.log x / Real.log x) +
              (x ^ (-θ) * x ^ θ) * (Real.log x / Real.log x) := by ring
        _ = θ * x ^ (2 * θ - 1) + 1 := by rw [hr1, hr2, div_self hlogx_pos.ne']; ring
    have hdiv_le :
        (c₀ / 4) * (x ^ θ / Real.log x) ≥
          (θ * (Real.log x * x ^ (-η)) + Real.log x * x ^ (-θ)) * (x ^ θ / Real.log x) :=
      hmul
    linarith
  have hcast_split :
      (((Ioc ⌊z - z ^ θ⌋₊ ⌊z⌋₊).filter Nat.Prime).card : ℝ) ≤
        (((Ioc ⌊z - z ^ θ⌋₊ ⌊x⌋₊).filter Nat.Prime).card : ℝ) +
          (((Ioc ⌊x⌋₊ ⌊z⌋₊).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard_split
  dsimp only [z] at hlb_z hcast_split
  linarith

/-- Forward short-interval Chebyshev sum lower bound: if $0 < \theta < 1$ and
`Nat.HasShortIntervalPrimeDensity θ` holds, then there exist $c > 0$ and $X_0 \ge 2$ such that for
all $x \ge X_0$, $\sum_{p \in (\lfloor x \rfloor_+, \lfloor x + x^\theta \rfloor_+]} \log p \ge
c \, x^\theta$. -/
theorem exists_sum_log_primes_Ioc_add_rpow_ge_of_hasDensity
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hD : HasShortIntervalPrimeDensity θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x ^ θ ≤ ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  obtain ⟨c, hc, X₀, hX₀, hcard⟩ :=
    exists_card_primes_Ioc_add_rpow_ge_of_hasDensity hθ_pos hθ_lt hD
  refine ⟨c, hc, X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have hterm : ∀ p ∈ (Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime,
      Real.log x ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_mem := (mem_primes_Ioc_floor_iff hx_pos.le hrpow_pos.le).mp hp
    exact Real.log_le_log hx_pos hp_mem.2.1.le
  have hsum_lo :
      (((Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime).card : ℝ) * Real.log x ≤
        ∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hmul := mul_le_mul_of_nonneg_right (hcard x hx) hlogx_pos.le
  rw [mul_assoc, div_mul_cancel₀ _ hlogx_pos.ne'] at hmul
  exact hmul.trans hsum_lo

/-- Eventual prime existence in $(x, x + x^\theta]$ from `Nat.HasShortIntervalPrimeDensity θ`
for $0 < \theta < 1$. -/
theorem exists_prime_gt_and_le_add_rpow_of_hasDensity
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hD : HasShortIntervalPrimeDensity θ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ θ := by
  obtain ⟨c, hc, X₀, hX₀, hcard⟩ :=
    exists_card_primes_Ioc_add_rpow_ge_of_hasDensity hθ_pos hθ_lt hD
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hpos : 0 < c * (x ^ θ / Real.log x) :=
    mul_pos hc (_root_.div_pos (Real.rpow_pos_of_pos hx_pos θ) (Real.log_pos (by linarith)))
  have hcard_pos : 0 < ((Ioc ⌊x⌋₊ ⌊x + x ^ θ⌋₊).filter Nat.Prime).card :=
    Nat.cast_pos.mp (hpos.trans_le (hcard x hx))
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨p, (mem_primes_Ioc_floor_iff hx_pos.le (Real.rpow_pos_of_pos hx_pos θ).le).mp hp⟩

end ForwardBridges

end Nat

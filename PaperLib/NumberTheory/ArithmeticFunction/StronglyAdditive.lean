module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Moments.CarlemanWeakConvergence
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Strongly Additive Arithmetic Functions and the Billingsley–Kubilius Central Limit Theorem

Develops real-valued strongly additive arithmetic functions, their prime-cutoff truncations,
discrete Slutsky perturbation and mean-scale transfer lemmas on initial integer intervals
`[1, ⌊x⌋₊]`, and the Billingsley–Kubilius method-of-moments central limit theorem for truncated
strongly additive functions under standard Lean axioms.

## Main declarations

* `ArithmeticFunction.stronglyAdditive`, `ArithmeticFunction.stronglyAdditive_def`,
  `ArithmeticFunction.stronglyAdditive_zero`, `ArithmeticFunction.stronglyAdditive_one`,
  `ArithmeticFunction.stronglyAdditive_prime`, `ArithmeticFunction.stronglyAdditive_prime_pow`,
  `ArithmeticFunction.stronglyAdditive_mul_of_coprime`,
  `ArithmeticFunction.stronglyAdditive_one_eq_cardDistinctFactors`: real-valued strongly additive
  arithmetic functions and their algebraic API.
* `ArithmeticFunction.stronglyAdditiveTrunc`, `ArithmeticFunction.stronglyAdditiveTrunc_def`,
  `ArithmeticFunction.stronglyAdditiveTrunc_zero`,
  `ArithmeticFunction.stronglyAdditiveTrunc_one`,
  `ArithmeticFunction.stronglyAdditiveTrunc_prime_of_le`,
  `ArithmeticFunction.stronglyAdditiveTrunc_prime_of_lt`,
  `ArithmeticFunction.abs_stronglyAdditive_sub_trunc_le`: prime-cutoff truncation, prime
  evaluation, and deterministic large-prime tail bound.
* `ArithmeticFunction.tendsto_card_Icc_le_of_tendsto_approx`,
  `ArithmeticFunction.tendsto_card_Icc_le_of_mean_scale_equiv`: discrete Slutsky perturbation and
  asymptotic mean-scale transfer against
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`.
* `ArithmeticFunction.tendsto_card_Icc_stronglyAdditiveTrunc_gaussian`: Billingsley–Kubilius
  method-of-moments central limit theorem for truncated strongly additive functions.

## References

* Sudhir Pujahari, Punya Plaban Satpathy, *Erdős-Kac type theorem for the number of scattering
  geodesics on modular surface*, arXiv:2506.07474 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ArithmeticFunction

/-! ### Part 1: Strongly Additive Functions and Prime-Cutoff Truncations -/

section StronglyAdditive

/-- The real-valued strongly additive arithmetic function determined by prime weights `c : ℕ → ℝ`,
given by `n ↦ ∑ p ∈ n.primeFactors, c p`. -/
noncomputable def stronglyAdditive (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, c p

/-- Definitional unfolding of `ArithmeticFunction.stronglyAdditive`. -/
lemma stronglyAdditive_def (c : ℕ → ℝ) (n : ℕ) :
    stronglyAdditive c n = ∑ p ∈ n.primeFactors, c p := by rfl

/-- `stronglyAdditive c` vanishes at `0`. -/
@[simp, grind =]
lemma stronglyAdditive_zero (c : ℕ → ℝ) : stronglyAdditive c 0 = 0 := by
  simp [stronglyAdditive_def]

/-- `stronglyAdditive c` vanishes at `1`. -/
@[simp, grind =]
lemma stronglyAdditive_one (c : ℕ → ℝ) : stronglyAdditive c 1 = 0 := by
  simp [stronglyAdditive_def]

/-- Evaluation of `stronglyAdditive c` at a prime `p`. -/
@[simp, grind =]
theorem stronglyAdditive_prime (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    stronglyAdditive c p = c p := by
  simp [stronglyAdditive_def, hp.primeFactors]

/-- Evaluation of `stronglyAdditive c` at a positive prime power `p ^ k` (`k ≠ 0`). -/
theorem stronglyAdditive_prime_pow (c : ℕ → ℝ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    stronglyAdditive c (p ^ k) = c p := by
  simp [stronglyAdditive_def, Nat.primeFactors_pow p hk, hp.primeFactors]

/-- Coprime additivity of `stronglyAdditive c` on positive natural numbers. -/
theorem stronglyAdditive_mul_of_coprime (c : ℕ → ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) :
    stronglyAdditive c (m * n) = stronglyAdditive c m + stronglyAdditive c n := by
  simp only [stronglyAdditive_def, Nat.primeFactors_mul hm hn,
    Finset.sum_union hmn.disjoint_primeFactors]

/-- Constant unit prime weight recovers `(ArithmeticFunction.cardDistinctFactors n : ℝ)`. -/
theorem stronglyAdditive_one_eq_cardDistinctFactors (n : ℕ) :
    stronglyAdditive (fun _ ↦ (1 : ℝ)) n = (ArithmeticFunction.cardDistinctFactors n : ℝ) := by
  simp [stronglyAdditive_def, cardDistinctFactors_eq_card_primeFactors]

/-- The prime-cutoff truncation of `stronglyAdditive c` summing over prime factors `p ≤ y`. -/
noncomputable def stronglyAdditiveTrunc (c : ℕ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y), c p

/-- Definitional unfolding of `ArithmeticFunction.stronglyAdditiveTrunc`. -/
lemma stronglyAdditiveTrunc_def (c : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    stronglyAdditiveTrunc c y n =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y), c p := by rfl

/-- `stronglyAdditiveTrunc c y` vanishes at `0`. -/
@[simp, grind =]
lemma stronglyAdditiveTrunc_zero (c : ℕ → ℝ) (y : ℝ) : stronglyAdditiveTrunc c y 0 = 0 := by
  simp [stronglyAdditiveTrunc_def]

/-- `stronglyAdditiveTrunc c y` vanishes at `1`. -/
@[simp, grind =]
lemma stronglyAdditiveTrunc_one (c : ℕ → ℝ) (y : ℝ) : stronglyAdditiveTrunc c y 1 = 0 := by
  simp [stronglyAdditiveTrunc_def]

/-- Evaluation of `stronglyAdditiveTrunc c y` at a prime `p ≤ y`. -/
theorem stronglyAdditiveTrunc_prime_of_le (c : ℕ → ℝ) {y : ℝ} {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) :
    stronglyAdditiveTrunc c y p = c p := by
  rw [stronglyAdditiveTrunc_def, hp.primeFactors, Finset.filter_singleton]
  simp [hpy]

/-- Evaluation of `stronglyAdditiveTrunc c y` at a prime `p > y`. -/
theorem stronglyAdditiveTrunc_prime_of_lt (c : ℕ → ℝ) {y : ℝ} {p : ℕ} (hp : p.Prime)
    (hyp : y < (p : ℝ)) :
    stronglyAdditiveTrunc c y p = 0 := by
  rw [stronglyAdditiveTrunc_def, hp.primeFactors, Finset.filter_singleton]
  simp [not_le.mpr hyp]

private lemma stronglyAdditiveTrunc_eq_sum_primesLE (c : ℕ → ℝ) (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    stronglyAdditiveTrunc c y n = ∑ p ∈ Nat.primesLE ⌊y⌋₊, if p ∣ n then c p else 0 := by
  classical
  rw [stronglyAdditiveTrunc_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, hn,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨⟨hp, hpn⟩, hpy⟩
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg p) hpy
    exact ⟨⟨(Nat.le_floor_iff hy0).mpr hpy, hp⟩, hpn⟩
  · rintro ⟨⟨hpf, hp⟩, hpn⟩
    have hy0 : 0 ≤ y := by
      by_contra hneg
      rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hpf
      exact absurd hpf (by have := hp.two_le; omega)
    exact ⟨⟨hp, hpn⟩, (Nat.le_floor_iff hy0).mp hpf⟩

/-- Deterministic large-prime tail bound: if `y > 1`, `1 ≤ n ≤ x`, and `|c p| ≤ M` on every prime
factor `p > y` of `n`, then `n` has at most `log x / log y` prime factors exceeding `y`, so
`|stronglyAdditive c n - stronglyAdditiveTrunc c y n| ≤ M * (log x / log y)`. -/
theorem abs_stronglyAdditive_sub_trunc_le {c : ℕ → ℝ} {y x M : ℝ} {n : ℕ}
    (hy : 1 < y) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hM : 0 ≤ M)
    (hc : ∀ p ∈ n.primeFactors, y < (p : ℝ) → |c p| ≤ M) :
    |stronglyAdditive c n - stronglyAdditiveTrunc c y n| ≤ M * (Real.log x / Real.log y) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlogy : 0 < Real.log y := Real.log_pos hy
  let S : Finset ℕ := n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)
  have hdiff : stronglyAdditive c n - stronglyAdditiveTrunc c y n = ∑ p ∈ S, c p := by
    rw [stronglyAdditive_def, stronglyAdditiveTrunc_def]
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ y) c
    linarith
  have hprod_dvd : ∏ p ∈ S, p ∣ n :=
    Finset.prod_primes_dvd n
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
      (fun p hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ x := by
    have hnat : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    calc (∏ p ∈ S, (p : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (n : ℝ) := by exact_mod_cast hnat
      _ ≤ x := hnx
  have hy_pow_le : y ^ S.card ≤ x := by
    calc y ^ S.card = ∏ _p ∈ S, y := by simp
      _ ≤ ∏ p ∈ S, (p : ℝ) := by
          gcongr with p hp
          exact (not_le.mp (Finset.mem_filter.mp hp).2).le
      _ ≤ x := hprod_le
  have hcard_le : (S.card : ℝ) ≤ Real.log x / Real.log y := by
    rw [le_div_iff₀ hlogy]
    have hlog := Real.log_le_log (pow_pos hy0 S.card) hy_pow_le
    rwa [Real.log_pow] at hlog
  rw [hdiff]
  calc |∑ p ∈ S, c p|
      ≤ ∑ p ∈ S, |c p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, M := Finset.sum_le_sum fun p hp ↦
        hc p (Finset.mem_filter.mp hp).1 (not_le.mp (Finset.mem_filter.mp hp).2)
    _ = M * (S.card : ℝ) := by simp [mul_comm]
    _ ≤ M * (Real.log x / Real.log y) := mul_le_mul_of_nonneg_left hcard_le hM

end StronglyAdditive

/-! ### Part 2: Slutsky Perturbation and Mean-Scale Transfer on `[1, ⌊x⌋₊]` -/

section SlutskyTransfer

/-- **Discrete Slutsky perturbation transfer on `[1, ⌊x⌋₊]`**: if `(F x n - A x) / B x` obeys a
standard Gaussian limit law on `[1, ⌊x⌋₊]` and `|G x n - F x n| / B x` converges in density to `0`,
then `(G x n - A x) / B x` obeys the same standard Gaussian limit law. -/
theorem tendsto_card_Icc_le_of_tendsto_approx
    {F G : ℝ → ℕ → ℝ} {A B : ℝ → ℝ}
    (hB : ∀ᶠ x in atTop, 0 < B x)
    (hF : ∀ a : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ a * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)))
    (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε * B x < |G x n - F x n|)).card : ℝ) / x)
      atTop (𝓝 0))
    (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hΦ_cont : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε_pos, hε_cont⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := a))
    (δ / 2) (by positivity)
  have hΦ_hi : Φ (a + ε / 2) - Φ a < δ / 2 := by
    have h := hε_cont (x := a + ε / 2) (by
      rw [Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  have hΦ_lo : Φ a - Φ (a - ε / 2) < δ / 2 := by
    have h := hε_cont (x := a - ε / 2) (by
      rw [Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq, abs_sub_comm] at h
    exact (le_abs_self _).trans_lt h
  have hhi_lim := (hF (a + ε / 2)).add (hdiff (ε / 2) (by positivity))
  have hlo_lim := (hF (a - ε / 2)).sub (hdiff (ε / 2) (by positivity))
  rw [add_zero] at hhi_lim
  rw [sub_zero] at hlo_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB,
    hhi_lim.eventually (gt_mem_nhds (by linarith : Φ (a + ε / 2) < Φ a + δ)),
    hlo_lim.eventually (lt_mem_nhds (by linarith : Φ a - δ < Φ (a - ε / 2)))]
    with x hx0 _ hhi hlo
  have hcard_hi :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card ≤
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ (a + ε / 2) * B x)).card +
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε / 2 * B x < |G x n - F x n|)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn ⊢
    by_cases herr : ε / 2 * B x < |G x n - F x n|
    · exact Or.inr ⟨hn.1, herr⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      have hle := (abs_le.mp (not_lt.mp herr)).1
      linarith [hn.2]
  have hcard_lo :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ (a - ε / 2) * B x)).card ≤
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card +
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε / 2 * B x < |G x n - F x n|)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter] at hn ⊢
    by_cases herr : ε / 2 * B x < |G x n - F x n|
    · exact Or.inr ⟨hn.1, herr⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      have hle := (abs_le.mp (not_lt.mp herr)).2
      linarith [hn.2]
  have hdiv_hi :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card : ℝ) / x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ (a + ε / 2) * B x)).card : ℝ) / x +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε / 2 * B x < |G x n - F x n|)).card : ℝ) / x := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_hi) hx0.le
  have hdiv_lo :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ (a - ε / 2) * B x)).card : ℝ) / x -
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε / 2 * B x < |G x n - F x n|)).card : ℝ) / x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card : ℝ) / x := by
    have hnat :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A x ≤ (a - ε / 2) * B x)).card : ℝ) / x ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ G x n - A x ≤ a * B x)).card : ℝ) / x +
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ε / 2 * B x < |G x n - F x n|)).card : ℝ) / x := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_lo) hx0.le
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Mean-scale equivalence transfer on `[1, ⌊x⌋₊]`**: if `(F x n - A₁ x) / B₁ x` obeys a
standard Gaussian limit law on `[1, ⌊x⌋₊]` with `(A₂ x - A₁ x) / B₁ x → 0` and `B₂ x / B₁ x → 1`,
then `(F x n - A₂ x) / B₂ x` obeys the same standard Gaussian limit law. -/
theorem tendsto_card_Icc_le_of_mean_scale_equiv
    {F : ℝ → ℕ → ℝ} {A₁ A₂ B₁ B₂ : ℝ → ℝ}
    (hB₁ : ∀ᶠ x in atTop, 0 < B₁ x)
    (hA : Tendsto (fun x : ℝ ↦ (A₂ x - A₁ x) / B₁ x) atTop (𝓝 0))
    (hB : Tendsto (fun x : ℝ ↦ B₂ x / B₁ x) atTop (𝓝 1))
    (hF : ∀ a : ℝ, Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₁ x ≤ a * B₁ x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)))
    (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₂ x ≤ a * B₂ x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hΦ_cont : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  let r : ℝ → ℝ := fun x ↦ (A₂ x - A₁ x) / B₁ x + a * (B₂ x / B₁ x)
  have hr : Tendsto r atTop (𝓝 a) := by
    simpa [r] using hA.add (hB.const_mul a)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε_pos, hε_cont⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := a))
    (δ / 2) (by positivity)
  have hΦ_hi : Φ (a + ε / 2) - Φ a < δ / 2 := by
    have h := hε_cont (x := a + ε / 2) (by
      rw [Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  have hΦ_lo : Φ a - Φ (a - ε / 2) < δ / 2 := by
    have h := hε_cont (x := a - ε / 2) (by
      rw [Real.dist_eq, show a - ε / 2 - a = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq, abs_sub_comm] at h
    exact (le_abs_self _).trans_lt h
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB₁,
    hr.eventually (gt_mem_nhds (by linarith : a < a + ε / 2)),
    hr.eventually (lt_mem_nhds (by linarith : a - ε / 2 < a)),
    (hF (a + ε / 2)).eventually (gt_mem_nhds (by linarith : Φ (a + ε / 2) < Φ a + δ)),
    (hF (a - ε / 2)).eventually (lt_mem_nhds (by linarith : Φ a - δ < Φ (a - ε / 2)))]
    with x hx0 hBx hr_hi hr_lo hhi hlo
  have hiff (n : ℕ) : F x n - A₂ x ≤ a * B₂ x ↔ F x n - A₁ x ≤ r x * B₁ x := by
    have hmul : r x * B₁ x = (A₂ x - A₁ x) + a * B₂ x := by
      dsimp only [r]
      field_simp [hBx.ne']
    rw [hmul]
    constructor <;> intro h <;> linarith
  have hcard_hi :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₂ x ≤ a * B₂ x)).card ≤
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₁ x ≤ (a + ε / 2) * B₁ x)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, ((hiff n).mp hn.2).trans (mul_le_mul_of_nonneg_right hr_hi.le hBx.le)⟩
  have hcard_lo :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₁ x ≤ (a - ε / 2) * B₁ x)).card ≤
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₂ x ≤ a * B₂ x)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, (hiff n).mpr (hn.2.trans (mul_le_mul_of_nonneg_right hr_lo.le hBx.le))⟩
  have hdiv_hi :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₂ x ≤ a * B₂ x)).card : ℝ) / x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₁ x ≤ (a + ε / 2) * B₁ x)).card : ℝ) / x :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_hi) hx0.le
  have hdiv_lo :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₁ x ≤ (a - ε / 2) * B₁ x)).card : ℝ) / x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ F x n - A₂ x ≤ a * B₂ x)).card : ℝ) / x :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_lo) hx0.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end SlutskyTransfer

/-! ### Part 3: Billingsley–Kubilius Method-of-Moments CLT -/

section BillingsleyKubilius

private lemma abs_pow_le_factorial_mul_exp_add_exp_neg (s : ℝ) (k : ℕ) :
    |s| ^ k ≤ (k.factorial : ℝ) * (Real.exp s + Real.exp (-s)) := by
  have h1 : |s| ^ k ≤ (k.factorial : ℝ) * Real.exp |s| := by
    have h := Real.pow_div_factorial_le_exp |s| (abs_nonneg s) k
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm] at h
  have h2 : Real.exp |s| ≤ Real.exp s + Real.exp (-s) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]; linarith [Real.exp_pos (-s)]
    · rw [abs_of_nonpos hs]; linarith [Real.exp_pos s]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private lemma exp_le_one_add_add_sq {v : ℝ} (hv : v ≤ 1) :
    Real.exp v ≤ 1 + v + v ^ 2 := by
  rcases le_total 0 v with hv0 | hv0
  · have h := Real.exp_bound' hv0 hv (by decide : 0 < 2)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two] at h
    norm_num at h
    nlinarith [sq_nonneg v]
  · have hu : 0 ≤ -v := by linarith
    have h := ProbabilityTheory.abs_one_sub_sub_exp_neg_le hu
    have hle := (abs_le.mp h).1
    rw [neg_neg] at hle
    nlinarith [sq_nonneg v]

private lemma isMomentDeterminate_gaussianReal_zero_one :
    IsMomentDeterminate (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  refine isMomentDeterminate_of_carleman (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) ?_
  refine satisfiesCarlemanSeries_of_le_pow
    (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) (A := 8) (by norm_num) fun n hn ↦ ?_
  have heven_nn (x : ℝ) : 0 ≤ x ^ (2 * n) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
  refine ⟨integral_nonneg heven_nn, ?_⟩
  have hi1 : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hi2 : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hmgf : ∫ x : ℝ, (Real.exp x + Real.exp (-x)) ∂(gaussianReal 0 1) ≤ 4 := by
    have h1 : ∫ x : ℝ, Real.exp x ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
      have hm := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
      simpa [mgf] using hm
    have h2 : ∫ x : ℝ, Real.exp (-x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
      have hm := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
      simpa [mgf] using hm
    rw [integral_add hi1 hi2, h1, h2]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq := exp_le_one_add_add_sq (v := (1 / 2 : ℝ)) (by norm_num)
      linarith
    linarith
  have hfac : ((2 * n).factorial : ℝ) ≤ (2 * (n : ℝ)) ^ (2 * n) := by
    exact_mod_cast Nat.factorial_le_pow (2 * n)
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (2 * n) := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc ∫ x : ℝ, x ^ (2 * n) ∂(gaussianReal 0 1)
      ≤ ∫ x : ℝ, ((2 * n).factorial : ℝ) * (Real.exp x + Real.exp (-x)) ∂(gaussianReal 0 1) := by
        refine integral_mono (TauCeti.integrable_pow_gaussianReal 0 1 (2 * n))
          ((hi1.add hi2).const_mul _) fun x ↦ ?_
        simpa only [(even_two_mul n).pow_abs] using
          abs_pow_le_factorial_mul_exp_add_exp_neg x (2 * n)
    _ = ((2 * n).factorial : ℝ) * ∫ x : ℝ, (Real.exp x + Real.exp (-x)) ∂(gaussianReal 0 1) :=
        integral_const_mul _ _
    _ ≤ (2 * (n : ℝ)) ^ (2 * n) * 4 :=
        mul_le_mul hfac hmgf (integral_nonneg fun x ↦ by positivity) (by positivity)
    _ ≤ (2 * (n : ℝ)) ^ (2 * n) * (4 : ℝ) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (8 * (n : ℝ)) ^ (2 * n) := by rw [← mul_pow]; ring_nf

private noncomputable def bernoulliBool (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBool {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBool q) := by
  refine ⟨?_⟩
  simp only [bernoulliBool, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_bernoulliBool {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂(bernoulliBool q) = q * f true + (1 - q) * f false := by
  have _ : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac true) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal (1 - q) • Measure.dirac false) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have h1 : Integrable f (ENNReal.ofReal q • Measure.dirac true) := Integrable.of_finite
  have h2 : Integrable f (ENNReal.ofReal (1 - q) • Measure.dirac false) := Integrable.of_finite
  rw [bernoulliBool, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), smul_eq_mul, smul_eq_mul]

private lemma bernoulliBool_singleton_true {q : ℝ} :
    bernoulliBool q {true} = ENNReal.ofReal q := by
  simp [bernoulliBool]

private lemma card_filter_dvd_Icc (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  have hbi : (Finset.Icc 1 (N / d)).image (fun m ↦ d * m) =
      (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (by omega))
      · exact (Nat.mul_le_mul_left d hmN).trans (Nat.mul_div_le N d)
    · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        have : m = 0 := by omega
        subst this; simp at hn1
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hnN)
  rw [← hbi, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc]
  simp

private lemma abs_div_nat_div_sub_inv_le {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N d
  have hhi : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ N hd
  have h1 : ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) := by
    rw [div_le_div_iff₀ hN0 hd0]; linarith
  have h2 : 1 / (d : ℝ) - ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd0 hN0]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma prod_indicator_dvd_eq_ite {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ)
    (hprime : ∀ i ∈ S, (g i).Prime) :
    (∏ i ∈ S, if g i ∣ n then (1 : ℝ) else 0) =
      if (∏ p ∈ S.image g, p) ∣ n then 1 else 0 := by
  classical
  by_cases hall : ∀ p ∈ S.image g, p ∣ n
  · have hdvd : (∏ p ∈ S.image g, p) ∣ n :=
      Finset.prod_primes_dvd n (fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact (hprime i hi).prime) hall
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdvd h']
    exact Finset.prod_eq_one fun i hi ↦
      ite_eq_left_iff.mpr fun h' ↦ absurd (hall (g i) (Finset.mem_image_of_mem g hi)) h'
  · have hndvd : ¬ (∏ p ∈ S.image g, p) ∣ n := by
      intro hdvd
      apply hall
      intro p hp
      exact (Finset.dvd_prod_of_mem _ hp).trans hdvd
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hndvd]
    push Not at hall
    obtain ⟨p, hp, hpn⟩ := hall
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.prod_eq_zero hi (ite_eq_right_iff.mpr fun h' ↦ absurd h' hpn)

private lemma prod_indicator_bool_eq_ite {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (g : ι → α) (ω : α → Bool) :
    (∏ i ∈ S, if ω (g i) then (1 : ℝ) else 0) =
      if ∀ a ∈ S.image g, ω a = true then 1 else 0 := by
  classical
  by_cases hall : ∀ a ∈ S.image g, ω a = true
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hall h']
    exact Finset.prod_eq_one fun i hi ↦
      ite_eq_left_iff.mpr fun h' ↦ absurd (hall (g i) (Finset.mem_image_of_mem g hi)) h'
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hall]
    push Not at hall
    obtain ⟨a, ha, hne⟩ := hall
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.prod_eq_zero hi (by simp [hne])

private lemma empirical_sub_model_moment_le
    {c : ℕ → ℝ} {y M B : ℝ} {N : ℕ} (hN : 0 < N) (hy0 : 0 ≤ y) (hB : 0 < B)
    (hM0 : 0 ≤ M) (hc : ∀ p ∈ Nat.primesLE ⌊y⌋₊, |c p| ≤ M) (k : ℕ) :
    let P := Nat.primesLE ⌊y⌋₊
    let e : Fin P.card ≃ P := P.equivFin.symm
    let pOf : Fin P.card → ℕ := fun i ↦ (e i : ℕ)
    let μCoord : Fin P.card → Measure Bool := fun i ↦ bernoulliBool (1 / (pOf i : ℝ))
    let μProd : Measure (Fin P.card → Bool) := Measure.pi μCoord
    let A : ℝ := ∑ p ∈ P, c p / (p : ℝ)
    let X : Fin P.card → (Fin P.card → Bool) → ℝ := fun i ω ↦
      (c (pOf i) / B) * ((if ω i then (1 : ℝ) else 0) - 1 / (pOf i : ℝ))
    |((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((stronglyAdditiveTrunc c y n - A) / B) ^ k) -
      ∫ ω, (∑ i : Fin P.card, X i ω) ^ k ∂μProd| ≤
      (2 * (M / B) * y) ^ k / (N : ℝ) := by
  classical
  intro P e pOf μCoord μProd A X
  have hp_prime (i : Fin P.card) : (pOf i).Prime := Nat.prime_of_mem_primesLE (e i).property
  have hp_two (i : Fin P.card) : 2 ≤ pOf i := (hp_prime i).two_le
  have hpOf_inj : Function.Injective pOf := Subtype.val_injective.comp e.injective
  have hq0 (i : Fin P.card) : 0 ≤ 1 / (pOf i : ℝ) := by positivity
  have hq1 (i : Fin P.card) : 1 / (pOf i : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by have := hp_two i; omega : 1 ≤ pOf i)) (by positivity)
  have _ : ∀ i : Fin P.card, IsProbabilityMeasure (μCoord i) :=
    fun i ↦ isProbabilityMeasure_bernoulliBool (hq0 i) (hq1 i)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let Y : Fin P.card → ℕ → ℝ := fun i n ↦
    (c (pOf i) / B) * ((if pOf i ∣ n then (1 : ℝ) else 0) - 1 / (pOf i : ℝ))
  have hY_sum (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (stronglyAdditiveTrunc c y n - A) / B = ∑ i : Fin P.card, Y i n := by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [stronglyAdditiveTrunc_eq_sum_primesLE c y hn0]
    dsimp only [A, Y]
    change (∑ p ∈ P, (if p ∣ n then c p else 0) - ∑ p ∈ P, c p / (p : ℝ)) / B = _
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    rw [← Fintype.sum_equiv e.symm
      (fun p : P ↦ ((if (p : ℕ) ∣ n then c p else 0) - c p / (p : ℝ)) / B)
      (fun i : Fin P.card ↦
        (c (pOf i) / B) * ((if pOf i ∣ n then (1 : ℝ) else 0) - 1 / (pOf i : ℝ)))
      (fun p ↦ by simp only [pOf, Equiv.apply_symm_apply]; split_ifs <;> ring)]
    exact (Finset.sum_coe_sort P _).symm
  have hemp_eq :
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((stronglyAdditiveTrunc c y n - A) / B) ^ k =
        ∑ g : Fin k → Fin P.card,
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, Y (g j) n := by
    have hcongr : ∑ n ∈ Finset.Icc 1 N, ((stronglyAdditiveTrunc c y n - A) / B) ^ k =
        ∑ n ∈ Finset.Icc 1 N, ∑ g : Fin k → Fin P.card, ∏ j : Fin k, Y (g j) n :=
      Finset.sum_congr rfl fun n hn ↦ by rw [hY_sum n hn, Fintype.sum_pow]
    rw [hcongr, Finset.sum_comm, Finset.mul_sum]
  have hmod_eq :
      ∫ ω, (∑ i : Fin P.card, X i ω) ^ k ∂μProd =
        ∑ g : Fin k → Fin P.card, ∫ ω, (∏ j : Fin k, X (g j) ω) ∂μProd := by
    simp_rw [Fintype.sum_pow]
    exact integral_finsetSum _ fun g _ ↦ Integrable.of_finite
  rw [hemp_eq, hmod_eq, ← Finset.sum_sub_distrib]
  have hterm (g : Fin k → Fin P.card) :
      |((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, Y (g j) n) -
        ∫ ω, (∏ j : Fin k, X (g j) ω) ∂μProd| ≤ (2 * (M / B)) ^ k / (N : ℝ) := by
    let Cg : ℝ := ∏ j : Fin k, (c (pOf (g j)) / B)
    let W (S : Finset (Fin k)) : ℝ := ∏ j ∈ Finset.univ \ S, (-(1 / (pOf (g j) : ℝ)))
    have hY_prod (n : ℕ) :
        ∏ j : Fin k, Y (g j) n =
          Cg * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (∏ j ∈ S, if pOf (g j) ∣ n then (1 : ℝ) else 0) * W S := by
      dsimp only [Y, Cg, W]
      rw [Finset.prod_mul_distrib]
      congr 1
      simpa only [sub_eq_add_neg] using
        Finset.prod_add (fun j : Fin k ↦ if pOf (g j) ∣ n then (1 : ℝ) else 0)
          (fun j : Fin k ↦ -(1 / (pOf (g j) : ℝ))) Finset.univ
    have hX_prod (ω : Fin P.card → Bool) :
        ∏ j : Fin k, X (g j) ω =
          Cg * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (∏ j ∈ S, if ω (g j) then (1 : ℝ) else 0) * W S := by
      dsimp only [X, Cg, W]
      rw [Finset.prod_mul_distrib]
      congr 1
      simpa only [sub_eq_add_neg] using
        Finset.prod_add (fun j : Fin k ↦ if ω (g j) then (1 : ℝ) else 0)
          (fun j : Fin k ↦ -(1 / (pOf (g j) : ℝ))) Finset.univ
    have hS_emp (S : Finset (Fin k)) :
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∏ j ∈ S, if pOf (g j) ∣ n then (1 : ℝ) else 0) =
          ((N / (∏ p ∈ S.image (pOf ∘ g), p) : ℕ) : ℝ) / (N : ℝ) := by
      have hcongr : ∑ n ∈ Finset.Icc 1 N, (∏ j ∈ S, if pOf (g j) ∣ n then (1 : ℝ) else 0) =
          ∑ n ∈ Finset.Icc 1 N, if (∏ p ∈ S.image (pOf ∘ g), p) ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun n _ ↦
          prod_indicator_dvd_eq_ite S (pOf ∘ g) n fun j _ ↦ hp_prime (g j)
      rw [hcongr, Finset.sum_boole]
      have hd_pos : 0 < ∏ p ∈ S.image (pOf ∘ g), p :=
        Finset.prod_pos fun p hp ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          exact (hp_prime (g j)).pos
      rw [card_filter_dvd_Icc N _ hd_pos, div_eq_inv_mul]
    have hS_mod (S : Finset (Fin k)) :
        ∫ ω, (∏ j ∈ S, if ω (g j) then (1 : ℝ) else 0) ∂μProd =
          1 / ((∏ p ∈ S.image (pOf ∘ g), p : ℕ) : ℝ) := by
      let Q : Finset (Fin P.card) := S.image g
      let E : Set (Fin P.card → Bool) := (Q : Set (Fin P.card)).pi fun _ ↦ ({true} : Set Bool)
      have hE_meas : MeasurableSet E :=
        MeasurableSet.pi Q.countable_toSet fun _ _ ↦ measurableSet_singleton true
      have hfun : (fun ω : Fin P.card → Bool ↦ ∏ j ∈ S, if ω (g j) then (1 : ℝ) else 0) =
          E.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        rw [prod_indicator_bool_eq_ite S g ω, Set.indicator]
        have hmem : ω ∈ E ↔ ∀ a ∈ S.image g, ω a = true := by simp [E, Q, Set.mem_pi]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (hmem.mpr h1) h2
        · exact absurd (hmem.mp h3) h1
        · rfl
      rw [hfun, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
      dsimp only [μProd, E]
      rw [Measure.pi_pi_finset (μ := μCoord) (fun _ ↦ ({true} : Set Bool)) Q]
      simp_rw [μCoord, bernoulliBool_singleton_true]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hq0 i),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hq0 i)]
      have himg : S.image (pOf ∘ g) = Q.image pOf := by
        dsimp only [Q]; rw [Finset.image_image]
      rw [himg, Finset.prod_image (fun a _ b _ h ↦ hpOf_inj h), Nat.cast_prod,
        Finset.prod_div_distrib, Finset.prod_const_one]
    have hemp_g :
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, Y (g j) n =
          Cg * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (((N / (∏ p ∈ S.image (pOf ∘ g), p) : ℕ) : ℝ) / (N : ℝ)) * W S := by
      simp_rw [hY_prod, ← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_mul, ← mul_assoc, hS_emp S]
    have hmod_g :
        ∫ ω, (∏ j : Fin k, X (g j) ω) ∂μProd =
          Cg * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (1 / ((∏ p ∈ S.image (pOf ∘ g), p : ℕ) : ℝ)) * W S := by
      simp_rw [hX_prod]
      rw [integral_const_mul, integral_finsetSum _ fun S _ ↦ Integrable.of_finite]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [integral_mul_const, hS_mod S]
    rw [hemp_g, hmod_g, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have hCg : |Cg| ≤ (M / B) ^ k := by
      dsimp only [Cg]
      rw [Finset.abs_prod]
      calc ∏ j : Fin k, |c (pOf (g j)) / B|
          ≤ ∏ _j : Fin k, (M / B) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
            rw [abs_div, abs_of_pos hB]
            exact div_le_div_of_nonneg_right (hc (pOf (g j)) (e (g j)).property) hB.le
        _ = (M / B) ^ k := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hW (S : Finset (Fin k)) : |W S| ≤ 1 := by
      dsimp only [W]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
        rw [abs_neg, abs_of_nonneg (hq0 (g j))]
        exact hq1 (g j)
    have hsum_le :
        |∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          ((((N / (∏ p ∈ S.image (pOf ∘ g), p) : ℕ) : ℝ) / (N : ℝ)) * W S -
            (1 / ((∏ p ∈ S.image (pOf ∘ g), p : ℕ) : ℝ)) * W S)| ≤ (2 : ℝ) ^ k / (N : ℝ) := by
      calc |∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, _|
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              |((((N / (∏ p ∈ S.image (pOf ∘ g), p) : ℕ) : ℝ) / (N : ℝ)) -
                1 / ((∏ p ∈ S.image (pOf ∘ g), p : ℕ) : ℝ)) * W S| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun S _ ↦ by rw [← sub_mul]
        _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin k)).powerset, (1 / (N : ℝ)) := by
            refine Finset.sum_le_sum fun S _ ↦ ?_
            rw [abs_mul]
            have hd_pos : 0 < ∏ p ∈ S.image (pOf ∘ g), p :=
              Finset.prod_pos fun p hp ↦ by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
                exact (hp_prime (g j)).pos
            exact (mul_le_mul (abs_div_nat_div_sub_inv_le hN hd_pos) (hW S)
              (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        _ = (2 : ℝ) ^ k / (N : ℝ) := by
            simp [Fintype.card_fin, div_eq_mul_inv]
    calc |Cg| * |∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, _|
        ≤ (M / B) ^ k * ((2 : ℝ) ^ k / (N : ℝ)) :=
          mul_le_mul hCg hsum_le (abs_nonneg _) (pow_nonneg (div_nonneg hM0 hB.le) k)
      _ = (2 * (M / B)) ^ k / (N : ℝ) := by rw [← mul_div_assoc, ← mul_pow, mul_comm (2 : ℝ)]
  have hP_le : (P.card : ℝ) ≤ y := by
    have hsub : P ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le, Nat.le_of_mem_primesLE hp⟩
    have hnat : P.card ≤ ⌊y⌋₊ := (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hy0)
  calc |∑ g : Fin k → Fin P.card, _|
      ≤ ∑ g : Fin k → Fin P.card,
          |((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, Y (g j) n) -
            ∫ ω, (∏ j : Fin k, X (g j) ω) ∂μProd| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : Fin k → Fin P.card, (2 * (M / B)) ^ k / (N : ℝ) :=
        Finset.sum_le_sum fun g _ ↦ hterm g
    _ = (P.card : ℝ) ^ k * ((2 * (M / B)) ^ k / (N : ℝ)) := by
        simp [Fintype.card_fin]
    _ ≤ y ^ k * ((2 * (M / B)) ^ k / (N : ℝ)) := by
        gcongr
    _ = (2 * (M / B) * y) ^ k / (N : ℝ) := by
        rw [← mul_div_assoc, ← mul_pow, mul_comm y]

private lemma tendsto_card_Icc_stronglyAdditiveTrunc_gaussian_seq
    {c : ℕ → ℝ} {y M B : ℝ → ℝ}
    (hy_pos : ∀ᶠ x in atTop, 0 ≤ y x)
    (hy_pow : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ (y x) ^ k / x) atTop (𝓝 0))
    (hB_pos : ∀ᶠ x in atTop, 0 < B x)
    (hc_bound : ∀ᶠ x in atTop, ∀ p ∈ Nat.primesLE ⌊y x⌋₊, |c p| ≤ M x)
    (hMB : Tendsto (fun x : ℝ ↦ M x / B x) atTop (𝓝 0))
    (hvar : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (c p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) / (B x) ^ 2)
      atTop (𝓝 1))
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) (a : ℝ) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 ⌊u n⌋₊).filter (fun r ↦
        stronglyAdditiveTrunc c (y (u n)) r -
          (∑ p ∈ Nat.primesLE ⌊y (u n)⌋₊, c p / (p : ℝ)) ≤ a * B (u n))).card : ℝ) / u n)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  classical
  have hM_nn : ∀ᶠ x in atTop, 0 ≤ M x := by
    filter_upwards [hB_pos, hc_bound, hvar.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with x hBx hcx hvx
    have hsum_pos : 0 < ∑ p ∈ Nat.primesLE ⌊y x⌋₊, (c p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ)) := by
      have hB2 : 0 < (B x) ^ 2 := sq_pos_of_pos hBx
      rwa [lt_div_iff₀ hB2, zero_mul] at hvx
    have hne : (Nat.primesLE ⌊y x⌋₊).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum_pos
    obtain ⟨p, hp⟩ := hne
    exact (abs_nonneg (c p)).trans (hcx p hp)
  have hev_all : ∀ᶠ n in atTop,
      1 ≤ u n ∧ 0 ≤ y (u n) ∧ 0 < B (u n) ∧ 0 ≤ M (u n) ∧
      (∀ p ∈ Nat.primesLE ⌊y (u n)⌋₊, |c p| ≤ M (u n)) ∧
      M (u n) / B (u n) ≤ 1 ∧
      (∑ p ∈ Nat.primesLE ⌊y (u n)⌋₊, (c p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) /
        (B (u n)) ^ 2 ≤ 2 := by
    filter_upwards [hu.eventually (eventually_ge_atTop (1 : ℝ)),
      hu.eventually hy_pos, hu.eventually hB_pos, hu.eventually hM_nn, hu.eventually hc_bound,
      (hMB.comp hu).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (hvar.comp hu).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6.le, h7.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  rw [← tendsto_add_atTop_iff_nat N₀]
  let v : ℕ → ℝ := fun n ↦ u (n + N₀)
  have hv_top : Tendsto v atTop atTop := hu.comp (tendsto_add_atTop_nat N₀)
  have hv_all (n : ℕ) := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let N : ℕ → ℕ := fun n ↦ ⌊v n⌋₊
  have hN_pos (n : ℕ) : 0 < N n := Nat.floor_pos.mpr (hv_all n).1
  let P : ℕ → Finset ℕ := fun n ↦ Nat.primesLE ⌊y (v n)⌋₊
  let m : ℕ → ℕ := fun n ↦ (P n).card
  let e : ∀ n, Fin (m n) ≃ P n := fun n ↦ (P n).equivFin.symm
  let pOf : ∀ n, Fin (m n) → ℕ := fun n i ↦ (e n i : ℕ)
  let A : ℕ → ℝ := fun n ↦ ∑ p ∈ P n, c p / (p : ℝ)
  let Ω : ℕ → Type := fun n ↦ Fin (m n) → Bool
  let μCoord : ∀ n, Fin (m n) → Measure Bool := fun n i ↦ bernoulliBool (1 / (pOf n i : ℝ))
  have hp_prime (n : ℕ) (i : Fin (m n)) : (pOf n i).Prime :=
      Nat.prime_of_mem_primesLE (e n i).property
  have hq0 (n : ℕ) (i : Fin (m n)) : 0 ≤ 1 / (pOf n i : ℝ) := by positivity
  have hq1 (n : ℕ) (i : Fin (m n)) : 1 / (pOf n i : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by have := (hp_prime n i).two_le; omega : 1 ≤ pOf n i))
      (by positivity)
  have _ : ∀ n, ∀ i : Fin (m n), IsProbabilityMeasure (μCoord n i) :=
    fun n i ↦ isProbabilityMeasure_bernoulliBool (hq0 n i) (hq1 n i)
  let Pmod : ∀ n, Measure (Ω n) := fun n ↦ Measure.pi (μCoord n)
  have _ : ∀ n, IsProbabilityMeasure (Pmod n) := fun n ↦ inferInstance
  let X' : ∀ n, Fin (m n) → Ω n → ℝ := fun n i ω ↦
    (c (pOf n i) / B (v n)) * ((if ω i then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ))
  let X : ∀ n, ℕ → Ω n → ℝ := fun n j ω ↦ if hj : j < m n then X' n ⟨j, hj⟩ ω else 0
  let S : ∀ n, Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (m n), X n j ω
  have hS_eq (n : ℕ) (ω : Ω n) : S n ω = ∑ i : Fin (m n), X' n i ω := by
    dsimp only [S, X]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left_of_eq_true (eq_true i.isLt)
  have hX'_abs (n : ℕ) (i : Fin (m n)) (ω : Ω n) : |X' n i ω| ≤ M (v n) / B (v n) := by
    dsimp only [X']
    rw [abs_mul, abs_div, abs_of_pos (hv_all n).2.2.1]
    have hfac : |(if ω i then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ)| ≤ 1 := by
      have h0 := hq0 n i
      have h1 := hq1 n i
      cases ω i <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
        exact ⟨by linarith, by linarith⟩
    have hc_le : |c (pOf n i)| / B (v n) ≤ M (v n) / B (v n) :=
      div_le_div_of_nonneg_right ((hv_all n).2.2.2.2.1 (pOf n i) (e n i).property)
          (hv_all n).2.2.1.le
    exact (mul_le_mul_of_nonneg_left hfac
      (div_nonneg (abs_nonneg _) (hv_all n).2.2.1.le)).trans (by simpa using hc_le)
  have hX'_meas (n : ℕ) (i : Fin (m n)) : Measurable (X' n i) := by
    have hf : Measurable (fun b : Bool ↦
        (c (pOf n i) / B (v n)) * ((if b then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ))) :=
      measurable_of_countable _
    exact hf.comp (measurable_pi_apply i)
  have hcoord_int (n : ℕ) (i : Fin (m n)) (f : Bool → ℝ) :
      ∫ ω, f (ω i) ∂(Pmod n) = ∫ b, f b ∂(μCoord n i) := by
    have hmap : (Pmod n).map (Function.eval i) = μCoord n i := by
      dsimp only [Pmod]
      rw [Measure.pi_map_eval (μ := μCoord n) i]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  have hX'_mean (n : ℕ) (i : Fin (m n)) : ∫ ω, X' n i ω ∂(Pmod n) = 0 := by
    let g : Bool → ℝ := fun b ↦
      (c (pOf n i) / B (v n)) * ((if b then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ))
    have hEq : ∫ ω, X' n i ω ∂(Pmod n) = ∫ ω, g (ω i) ∂(Pmod n) := rfl
    rw [hEq, hcoord_int n i g, integral_bernoulliBool (hq0 n i) (hq1 n i)]
    dsimp only [g]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hX'_sq (n : ℕ) (i : Fin (m n)) :
      ∫ ω, X' n i ω ^ 2 ∂(Pmod n) =
        ((c (pOf n i)) ^ 2 / (pOf n i : ℝ) * (1 - 1 / (pOf n i : ℝ))) / (B (v n)) ^ 2 := by
    let g : Bool → ℝ := fun b ↦
      ((c (pOf n i) / B (v n)) * ((if b then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ))) ^ 2
    have hEq : ∫ ω, X' n i ω ^ 2 ∂(Pmod n) = ∫ ω, g (ω i) ∂(Pmod n) := rfl
    rw [hEq, hcoord_int n i g, integral_bernoulliBool (hq0 n i) (hq1 n i)]
    dsimp only [g]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  have hvar_eq (n : ℕ) :
      ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂(Pmod n) =
        (∑ p ∈ P n, (c p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) / (B (v n)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∑ i : Fin (m n), ∫ ω, X n i ω ^ 2 ∂(Pmod n) =
        ∑ i : Fin (m n),
          ((c (pOf n i)) ^ 2 / (pOf n i : ℝ) * (1 - 1 / (pOf n i : ℝ))) / (B (v n)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hEq : (fun ω ↦ X n i ω ^ 2) = fun ω ↦ X' n i ω ^ 2 := by
          ext ω; dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
        rw [hEq, hX'_sq]
    rw [hcongr, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_coe_sort (P n)]
    exact Fintype.sum_equiv (e n) _ _ fun _ ↦ rfl
  have hLindeberg : IsLindebergArray X m Pmod := by
    refine isLindebergArray_iff.mpr ⟨fun n j hj ↦ ?_, fun ε hε ↦ ?_⟩
    · refine (memLp_two_iff_integrable_sq ?_).mpr Integrable.of_finite
      have hEq : X n j = X' n ⟨j, hj⟩ := by
        ext ω; dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true hj)]
      rw [hEq]
      exact (hX'_meas n ⟨j, hj⟩).aestronglyMeasurable
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hMB.comp hv_top).eventually (gt_mem_nhds hε)] with n hn
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j < m n := Finset.mem_range.mp hj
      have hempty : {ω : Ω n | ε < |X n j ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hEq : X n j ω = X' n ⟨j, hjm⟩ ω := dite_eq_left_of_eq_true (eq_true hjm)
        rw [hEq]
        exact (hX'_abs n ⟨j, hjm⟩ ω).trans hn.le
      rw [hempty, setIntegral_empty]
  have hindep' (n : ℕ) : iIndepFun (X' n) (Pmod n) :=
    iIndepFun_pi (μ := μCoord n)
      (X := fun i b ↦
        (c (pOf n i) / B (v n)) * ((if b then (1 : ℝ) else 0) - 1 / (pOf n i : ℝ)))
      fun i ↦ (measurable_of_countable _).aemeasurable
  have hindep (n : ℕ) : iIndepFun ((Finset.range (m n)).restrict (X n)) (Pmod n) := by
    let ι : (Finset.range (m n)) → Fin (m n) := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have hι : Function.Injective ι := fun j₁ j₂ h ↦ Subtype.ext (congr_arg Fin.val h)
    have hpre := (hindep' n).precomp hι
    have heq :
        (fun j : Finset.range (m n) ↦ X' n (ι j)) = (Finset.range (m n)).restrict (X n) := by
      funext j ω
      simp only [Finset.restrict, X, ι, dite_eq_left_of_eq_true (eq_true
          (Finset.mem_range.mp j.property))]
    rwa [heq] at hpre
  have hmean (n : ℕ) (j : ℕ) (hj : j < m n) : ∫ ω, X n j ω ∂(Pmod n) = 0 := by
    have hEq : X n j = X' n ⟨j, hj⟩ := by
      ext ω; dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true hj)]
    rw [hEq]
    exact hX'_mean n ⟨j, hj⟩
  have hvar_lim : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂(Pmod n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one]
    exact (hvar.comp hv_top).congr fun n ↦ (hvar_eq n).symm
  have hdist : TendstoInDistribution S atTop (id : ℝ → ℝ) Pmod (gaussianReal 0 1) :=
    hLindeberg.tendstoInDistribution_sum hindep hmean hvar_lim HasLaw.id
  have hmgf_le (n : ℕ) (t : ℝ) (ht : |t| ≤ 1) : mgf (S n) (Pmod n) t ≤ Real.exp 2 := by
    have hS_fun : S n = ∑ i : Fin (m n), X' n i := by
      ext ω; rw [hS_eq n ω, Finset.sum_apply]
    rw [hS_fun, (hindep' n).mgf_sum (hX'_meas n) Finset.univ]
    have hfac (i : Fin (m n)) :
        mgf (X' n i) (Pmod n) t ≤ Real.exp (∫ ω, X' n i ω ^ 2 ∂(Pmod n)) := by
      dsimp only [mgf]
      have hpt (ω : Ω n) :
          Real.exp (t * X' n i ω) ≤ 1 + t * X' n i ω + X' n i ω ^ 2 := by
        have hle1 : t * X' n i ω ≤ 1 := by
          calc t * X' n i ω ≤ |t * X' n i ω| := le_abs_self _
            _ = |t| * |X' n i ω| := abs_mul _ _
            _ ≤ 1 * (M (v n) / B (v n)) :=
                mul_le_mul ht (hX'_abs n i ω) (abs_nonneg _) zero_le_one
            _ ≤ 1 := by linarith [(hv_all n).2.2.2.2.2.1]
        have hsq : (t * X' n i ω) ^ 2 ≤ X' n i ω ^ 2 := by
          rw [mul_pow]
          have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
          exact mul_le_of_le_one_left (sq_nonneg _) ht2
        linarith [exp_le_one_add_add_sq hle1]
      have hlin_int : Integrable (fun ω : Ω n ↦ 1 + t * X' n i ω) (Pmod n) :=
        Integrable.of_finite
      calc ∫ ω, Real.exp (t * X' n i ω) ∂(Pmod n)
          ≤ ∫ ω, (1 + t * X' n i ω + X' n i ω ^ 2) ∂(Pmod n) :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = 1 + t * (∫ ω, X' n i ω ∂(Pmod n)) + ∫ ω, X' n i ω ^ 2 ∂(Pmod n) := by
            rw [integral_add hlin_int Integrable.of_finite,
              integral_add Integrable.of_finite Integrable.of_finite, integral_const,
              integral_const_mul]
            simp
        _ = 1 + ∫ ω, X' n i ω ^ 2 ∂(Pmod n) := by rw [hX'_mean n i, mul_zero, add_zero]
        _ ≤ Real.exp (∫ ω, X' n i ω ^ 2 ∂(Pmod n)) := by
            linarith [Real.add_one_le_exp (∫ ω, X' n i ω ^ 2 ∂(Pmod n))]
    calc ∏ i : Fin (m n), mgf (X' n i) (Pmod n) t
        ≤ ∏ i : Fin (m n), Real.exp (∫ ω, X' n i ω ^ 2 ∂(Pmod n)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg) fun i _ ↦ hfac i
      _ = Real.exp (∑ i : Fin (m n), ∫ ω, X' n i ω ^ 2 ∂(Pmod n)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_eq : ∑ i : Fin (m n), ∫ ω, X' n i ω ^ 2 ∂(Pmod n) =
              ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂(Pmod n) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hEq : (fun ω ↦ X n i ω ^ 2) = fun ω ↦ X' n i ω ^ 2 := by
              ext ω; dsimp only [X]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
            rw [hEq]
          rw [hsum_eq, hvar_eq]
          exact (hv_all n).2.2.2.2.2.2
  have hmod_mom (k : ℕ) :
      Tendsto (fun n ↦ ∫ ω, S n ω ^ k ∂(Pmod n)) atTop
        (𝓝 (∫ z : ℝ, z ^ k ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_pow_gaussianReal_of_tendstoInDistribution
      (q := ((k + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.lt_succ_self k) hdist HasLaw.id ?_
    refine ⟨2 * ((k + 1).factorial : ℝ) * Real.exp 2, Filter.Eventually.of_forall fun n ↦
      ⟨Integrable.of_finite, ?_⟩⟩
    have hpt (ω : Ω n) :
        |S n ω| ^ ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1).factorial : ℝ) * (Real.exp (1 * S n ω) + Real.exp ((-1) * S n ω)) := by
      rw [Real.rpow_natCast, one_mul, neg_one_mul]
      exact abs_pow_le_factorial_mul_exp_add_exp_neg (S n ω) (k + 1)
    calc ∫ ω, |S n ω| ^ ((k + 1 : ℕ) : ℝ) ∂(Pmod n)
        ≤ ∫ ω, ((k + 1).factorial : ℝ) * (Real.exp (1 * S n ω) + Real.exp ((-1) * S n ω))
            ∂(Pmod n) := integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = ((k + 1).factorial : ℝ) * (mgf (S n) (Pmod n) 1 + mgf (S n) (Pmod n) (-1)) := by
          rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
          rfl
      _ ≤ ((k + 1).factorial : ℝ) * (Real.exp 2 + Real.exp 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hmgf_le n 1 (by norm_num)) (hmgf_le n (-1) (by norm_num)))
            (Nat.cast_nonneg _)
      _ = 2 * ((k + 1).factorial : ℝ) * Real.exp 2 := by ring
  let Z : ℕ → ℕ → ℝ := fun n r ↦ (stronglyAdditiveTrunc c (y (v n)) r - A n) / B (v n)
  let μEmpRaw : ℕ → Measure ℝ := fun n ↦
    ((N n : ℝ≥0∞)⁻¹) • ∑ r ∈ Finset.Icc 1 (N n), Measure.dirac (Z n r)
  have hμEmp_prob (n : ℕ) : IsProbabilityMeasure (μEmpRaw n) := by
    refine ⟨?_⟩
    dsimp only [μEmpRaw]
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hN_pos n).ne') (ENNReal.natCast_ne_top _)
  let μEmp : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨μEmpRaw n, hμEmp_prob n⟩
  have hμEmp_int (n : ℕ) (f : ℝ → ℝ) :
      Integrable f (μEmp n : Measure ℝ) ∧
        ∫ z, f z ∂(μEmp n : Measure ℝ) =
          (N n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 (N n), f (Z n r) := by
    have hsum_int : Integrable f (∑ r ∈ Finset.Icc 1 (N n), Measure.dirac (Z n r)) :=
      integrable_finsetSum_measure.mpr fun r _ ↦ integrable_dirac (by simp)
    have hsmul_int : Integrable f (μEmp n : Measure ℝ) :=
      hsum_int.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (hN_pos n).ne'))
    refine ⟨hsmul_int, ?_⟩
    change ∫ z, f z ∂(((N n : ℝ≥0∞)⁻¹) • ∑ r ∈ Finset.Icc 1 (N n), Measure.dirac (Z n r)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_finsetSum_measure (fun r _ ↦ integrable_dirac (by simp))]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ integral_dirac f (Z n r)
  have hfloor_ratio : Tendsto (fun n ↦ (N n : ℝ) / v n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ 1 - 1 / v n) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hv_top)
      rwa [sub_zero] at hsub
    · filter_upwards [hv_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hvn
      have hlt : v n - 1 < (N n : ℝ) := by linarith [Nat.lt_floor_add_one (v n)]
      rw [sub_div' hvn.ne', div_le_div_iff_of_pos_right hvn]
      linarith
    · filter_upwards [hv_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hvn
      exact (div_le_one hvn).mpr (Nat.floor_le hvn.le)
  have hemp_mom (k : ℕ) :
      Tendsto (fun n ↦ ∫ z : ℝ, z ^ k ∂(μEmp n : Measure ℝ)) atTop
        (𝓝 (∫ z : ℝ, z ^ k ∂(gaussianReal 0 1))) := by
    have hdiff_zero :
        Tendsto (fun n ↦ (∫ z : ℝ, z ^ k ∂(μEmp n : Measure ℝ)) - ∫ ω, S n ω ^ k ∂(Pmod n))
          atTop (𝓝 0) := by
      have hbound_lim : Tendsto (fun n ↦ (y (v n)) ^ k / (N n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ((y (v n)) ^ k / v n) * ((N n : ℝ) / v n)⁻¹)
            atTop (𝓝 (0 * 1⁻¹)) :=
          ((hy_pow k).comp hv_top).mul (hfloor_ratio.inv₀ one_ne_zero)
        simp only [inv_one, mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [hv_top.eventually (eventually_gt_atTop (0 : ℝ))] with n hvn
        have hN_ne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN_pos n).ne'
        field_simp [hvn.ne', hN_ne]
      refine squeeze_zero_norm' ?_ hbound_lim
      filter_upwards [(hMB.comp hv_top).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hnMB
      rw [Real.norm_eq_abs, (hμEmp_int n (fun z ↦ z ^ k)).2]
      have hS_pow :
          ∫ ω, S n ω ^ k ∂(Pmod n) = ∫ ω, (∑ i : Fin (m n), X' n i ω) ^ k ∂(Pmod n) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hS_eq n ω])
      rw [hS_pow]
      have hle := empirical_sub_model_moment_le (c := c) (hN_pos n) (hv_all n).2.1
        (hv_all n).2.2.1 (hv_all n).2.2.2.1 (hv_all n).2.2.2.2.1 k
      refine hle.trans ?_
      have h2MB : 2 * (M (v n) / B (v n)) ≤ 1 := by
        dsimp only [Function.comp_apply] at hnMB
        linarith
      have hbase_nn : 0 ≤ 2 * (M (v n) / B (v n)) * y (v n) := by
        have h1 : 0 ≤ M (v n) / B (v n) := div_nonneg (hv_all n).2.2.2.1 (hv_all n).2.2.1.le
        exact mul_nonneg (by positivity) (hv_all n).2.1
      have hbase_le : 2 * (M (v n) / B (v n)) * y (v n) ≤ y (v n) :=
        mul_le_of_le_one_left (hv_all n).2.1 h2MB
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase_nn hbase_le k) (Nat.cast_nonneg _)
    simpa using hdiff_zero.add (hmod_mom k)
  have hweak : Tendsto μEmp atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminate isMomentDeterminate_gaussianReal_zero_one
      (fun k ↦ Filter.Eventually.of_forall fun n ↦ (hμEmp_int n (fun z ↦ z ^ k)).1) hemp_mom
  have hcdf_lim : Tendsto (fun n ↦ cdf (μEmp n : Measure ℝ) a) atTop
      (𝓝 (cdf (gaussianReal 0 1) a)) :=
    ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak
      ((lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.continuousAt (x := a))
  have hcdf_eq (n : ℕ) :
      cdf (μEmp n : Measure ℝ) a =
        (((Finset.Icc 1 (N n)).filter (fun r ↦
          stronglyAdditiveTrunc c (y (v n)) r - A n ≤ a * B (v n))).card : ℝ) / (N n : ℝ) := by
    rw [cdf_eq_real]
    change (μEmpRaw n).real (Set.Iic a) = _
    dsimp only [μEmpRaw]
    rw [Measure.real_def, smul_apply, smul_eq_mul, sum_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun r _ ↦ by
        rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator]
        split_ifs <;> simp)]
    have hterm_eq (r : ℕ) :
        (Measure.dirac (Z n r) (Set.Iic a)).toReal =
          if stronglyAdditiveTrunc c (y (v n)) r - A n ≤ a * B (v n) then (1 : ℝ) else 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator]
      have hiff : Z n r ∈ Set.Iic a ↔
          stronglyAdditiveTrunc c (y (v n)) r - A n ≤ a * B (v n) := by
        simp only [Set.mem_Iic, Z, v]
        exact div_le_iff₀ (hv_all n).2.2.1
      split_ifs with h1 h2 h3
      · simp
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · simp
    simp_rw [hterm_eq, Finset.sum_boole, div_eq_inv_mul]
  have hprod : Tendsto (fun n ↦ cdf (μEmp n : Measure ℝ) a * ((N n : ℝ) / v n)) atTop
      (𝓝 (cdf (gaussianReal 0 1) a * 1)) := hcdf_lim.mul hfloor_ratio
  rw [mul_one] at hprod
  refine hprod.congr fun n ↦ ?_
  rw [hcdf_eq n]
  have hN_ne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN_pos n).ne'
  dsimp only [v, N, A, P] at hN_ne ⊢
  field_simp [hN_ne]

/-- **Billingsley–Kubilius central limit theorem for truncated strongly additive functions**:
if `y x ≥ 0` grows slower than every power of `x` (`(y x)^k / x → 0` for all `k`), the prime
weights `c p` on `p ≤ y x` are uniformly bounded by `M x` with `M x / B x → 0`, and the
independent Bernoulli variance `∑_{p ≤ y x} (c p)^2 / p * (1 - 1 / p)` is asymptotic to `(B x)^2`,
then `(stronglyAdditiveTrunc c (y x) n - ∑_{p ≤ y x} c p / p) / B x` converges in distribution
on `[1, ⌊x⌋₊]` to `gaussianReal 0 1`. -/
theorem tendsto_card_Icc_stronglyAdditiveTrunc_gaussian
    {c : ℕ → ℝ} {y M B : ℝ → ℝ}
    (hy_pos : ∀ᶠ x in atTop, 0 ≤ y x)
    (hy_pow : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ (y x) ^ k / x) atTop (𝓝 0))
    (hB_pos : ∀ᶠ x in atTop, 0 < B x)
    (hc_bound : ∀ᶠ x in atTop, ∀ p ∈ Nat.primesLE ⌊y x⌋₊, |c p| ≤ M x)
    (hMB : Tendsto (fun x : ℝ ↦ M x / B x) atTop (𝓝 0))
    (hvar : Tendsto (fun x : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊y x⌋₊, (c p) ^ 2 / (p : ℝ) * (1 - 1 / (p : ℝ))) / (B x) ^ 2)
      atTop (𝓝 1))
    (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        stronglyAdditiveTrunc c (y x) n -
          (∑ p ∈ Nat.primesLE ⌊y x⌋₊, c p / (p : ℝ)) ≤ a * B x)).card : ℝ) / x)
      atTop (𝓝 (cdf (gaussianReal 0 1) a)) := by
  exact Filter.tendsto_iff_seq_tendsto.mpr fun _ hu ↦
    tendsto_card_Icc_stronglyAdditiveTrunc_gaussian_seq
      hy_pos hy_pow hB_pos hc_bound hMB hvar hu a

end BillingsleyKubilius

end ArithmeticFunction

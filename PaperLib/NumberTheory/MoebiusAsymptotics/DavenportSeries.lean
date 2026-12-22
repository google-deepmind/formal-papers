module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.NumberTheory.MoebiusAsymptotics.SawtoothApproximation
import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Davenport's Uniform Sawtooth Series for the Möbius Function

This module completes the proof of Davenport's (1937) uniform convergence theorem for the Möbius
sawtooth series $\sum_{k=1}^{\infty} (\mu(k) / k)\,\widetilde{B}_1(k\theta)$ on top of the uniform
dyadic block bound in `PaperLib.NumberTheory.MoebiusAsymptotics.SawtoothApproximation`:

1. **Uniform Cauchy convergence**: chains dyadic blocks from
   `Real.exists_abs_sum_Ioc_moebius_div_periodicBernoulli_le` against $\sum j^{-2} < \infty$ to
   establish uniform convergence of the partial sums
   $\sum_{k=1}^N (\mu(k)/k)\,\widetilde{B}_1(k\theta)$ on $\mathbb{R}$ to a $1$-periodic limit
   function.
2. **Continuity of the limit**: proves continuity at irrational multiples and at every rational
   point $\theta_0 = a/q$ via splitting into $q \nmid k$ (continuous) and $q \mid k$ (controlled by
   `ArithmeticFunction.tendsto_sum_Icc_moebius_coprime_div`).
3. **Fourier limit identification**: computes the Fourier coefficients of the partial sums via
   divisor-sum Möbius cancellation, passes to the uniform limit, and applies
   `ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero` to prove
   `Real.tendstoUniformly_moebius_div_periodicBernoulli_one`,
   `Real.tendsto_sum_Icc_moebius_div_periodicBernoulli_one`, and concrete evaluation witnesses at
   $\theta = 0$ and $\theta = 1/4$.

## Main declarations

- `Real.tendstoUniformly_moebius_div_periodicBernoulli_one`: uniform convergence of
  $\sum_{k=1}^N (\mu(k)/k)\,\widetilde{B}_1(k\theta)$ to $-\sin(2\pi\theta)/\pi$ on $\mathbb{R}$.
- `Real.tendsto_sum_Icc_moebius_div_periodicBernoulli_one`: pointwise conditional convergence for
  every $\theta \in \mathbb{R}$.
- `Real.sum_Icc_moebius_div_periodicBernoulli_one_zero`,
  `Real.tendsto_sum_Icc_moebius_div_periodicBernoulli_one_quarter`: concrete evaluation witnesses
  at $\theta = 0$ and $\theta = 1/4$.

## Source correspondence

- Davenport (1937), *On some infinite series involving arithmetical functions (II)*,
  Quart. J. Math. Oxford Ser. 8, 313–320.

## References

* Joel L. Schiff, *The Arithmetic Fourier Transform*, arXiv:2012.06963 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Metric Real Topology
open scoped ArithmeticFunction.Moebius

private lemma rat_isCoprime_num_den (r : ℚ) : IsCoprime r.num (r.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)

private lemma abs_moebius_real_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma abs_periodicBernoulli_one_le_half (t : ℝ) :
    |Real.periodicBernoulli 1 t| ≤ 1 / 2 := by
  rw [Real.periodicBernoulli_one]
  split_ifs
  · norm_num
  · have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have h1 : Int.fract t < 1 := Int.fract_lt_one t
    rw [abs_le]
    constructor <;> linarith

namespace Real

private noncomputable def davenportPartialSum (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)

private lemma davenportPartialSum_sub_eq_Ioc {M N : ℕ} (hMN : M ≤ N) (θ : ℝ) :
    davenportPartialSum N θ - davenportPartialSum M θ =
      ∑ k ∈ Finset.Ioc M N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    dsimp only [davenportPartialSum] at ih ⊢
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Finset.sum_Ioc_succ_top hMN]
    linarith

private lemma davenportPartialSum_add_one (N : ℕ) (θ : ℝ) :
    davenportPartialSum N (θ + 1) = davenportPartialSum N θ := by
  dsimp only [davenportPartialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (k : ℝ) * (θ + 1) = (k : ℝ) * θ + ((k : ℤ) : ℝ) := by push_cast; ring
  rw [h1, Real.periodicBernoulli_add_intCast]

private lemma davenportPartialSum_uniform_cauchy :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N → ∀ θ : ℝ,
      |davenportPartialSum N θ - davenportPartialSum M θ| < ε := by
  obtain ⟨C, hC, hdyad⟩ := exists_abs_sum_Ioc_moebius_div_periodicBernoulli_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℕ → ℝ := fun j ↦ (C / (Real.log 2) ^ 2) * (1 / (j : ℝ) ^ 2)
  have hB_nn : ∀ j : ℕ, 0 ≤ B j := fun j ↦ by dsimp only [B]; positivity
  have hB_sum : Summable B :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (C / (Real.log 2) ^ 2)
  have h_one_block : ∀ j : ℕ, 2 ≤ j → ∀ a b : ℕ, 2 ^ j ≤ a → a ≤ b → b ≤ 2 ^ (j + 1) → ∀ θ : ℝ,
      |∑ k ∈ Finset.Ioc a b,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ)| ≤ B j := by
    intro j hj a b ha hab hb θ
    have hK3 : 3 ≤ 2 ^ j := by
      have : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      omega
    have hb' : b ≤ 2 * 2 ^ j := by rw [pow_succ'] at hb; exact hb
    refine (hdyad (2 ^ j) a b hK3 ha hab hb' θ).trans_eq ?_
    have hlog : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    dsimp only [B]
    rw [hlog]
    field_simp
  have h_chain : ∀ d j a : ℕ, 2 ≤ j → 2 ^ j ≤ a → a ≤ 2 ^ (j + 1) → ∀ θ : ℝ,
      |∑ k ∈ Finset.Ioc a (2 ^ (j + 1 + d)),
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ)| ≤ ∑ r ∈ Finset.Icc j (j + d), B r := by
    intro d
    induction d with
    | zero =>
      intro j a hj ha hb θ
      simpa using h_one_block j hj a (2 ^ (j + 1)) ha hb le_rfl θ
    | succ d ih =>
      intro j a hj ha hb θ
      have hle1 : a ≤ 2 ^ (j + 1 + d) :=
        hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hle2 : 2 ^ (j + 1 + d) ≤ 2 ^ (j + 1 + (d + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit :
          ∑ k ∈ Finset.Ioc a (2 ^ (j + 1 + (d + 1))),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 ((k : ℝ) * θ) =
            (∑ k ∈ Finset.Ioc a (2 ^ (j + 1 + d)),
                (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                  Real.periodicBernoulli 1 ((k : ℝ) * θ)) +
              ∑ k ∈ Finset.Ioc (2 ^ (j + 1 + d)) (2 ^ (j + 1 + (d + 1))),
                (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                  Real.periodicBernoulli 1 ((k : ℝ) * θ) :=
        (Finset.sum_Ioc_consecutive _ hle1 hle2).symm
      rw [hsplit, show j + (d + 1) = (j + d) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : j ≤ j + d + 1)]
      have h2 := h_one_block (j + d + 1) (by omega) (2 ^ (j + 1 + d))
        (2 ^ (j + 1 + (d + 1))) (by rw [show j + 1 + d = j + d + 1 by omega]) hle2
        (by rw [show j + d + 1 + 1 = j + 1 + (d + 1) by omega]) θ
      linarith [abs_add_le
        (∑ k ∈ Finset.Ioc a (2 ^ (j + 1 + d)),
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ))
        (∑ k ∈ Finset.Ioc (2 ^ (j + 1 + d)) (2 ^ (j + 1 + (d + 1))),
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ)), ih j a hj ha hb θ]
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ :=
    Metric.cauchySeq_iff.mp hB_sum.hasSum.tendsto_sum_nat.cauchySeq (ε / 2) (by positivity)
  refine ⟨max 4 (2 ^ max 2 J₀), fun M N hM0 hMN θ ↦ ?_⟩
  rw [davenportPartialSum_sub_eq_Ioc hMN]
  have hM4 : 4 ≤ M := (le_max_left _ _).trans hM0
  let j₀ : ℕ := Nat.log 2 M
  let j₁ : ℕ := Nat.log 2 N
  have hj₀_ge2 : 2 ≤ j₀ :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega : M ≠ 0)).mpr (by simpa using hM4)
  have hj₀_geJ : max 2 J₀ ≤ j₀ :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega : M ≠ 0)).mpr ((le_max_right _ _).trans hM0)
  have hj₀_le : 2 ^ j₀ ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hj₁_le : 2 ^ j₁ ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (j₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hj₀_le_j₁ : j₀ ≤ j₁ := Nat.log_mono_right hMN
  have htail_lt : ∑ r ∈ Finset.Icc j₀ j₁, B r < ε / 2 := by
    have hsub : ∑ r ∈ Finset.Icc j₀ j₁, B r =
        ∑ r ∈ Finset.range (j₁ + 1), B r - ∑ r ∈ Finset.range j₀, B r := by
      have hIco : Finset.Ico j₀ (j₁ + 1) = Finset.Icc j₀ j₁ := by
        ext r; simp
      rw [← hIco, Finset.sum_Ico_eq_sub _ (by omega : j₀ ≤ j₁ + 1)]
    have hnn : 0 ≤ ∑ r ∈ Finset.Icc j₀ j₁, B r := Finset.sum_nonneg fun r _ ↦ hB_nn r
    have hdist := hJ₀ (j₁ + 1) (by omega) j₀ (by omega)
    rw [Real.dist_eq, ← hsub, abs_of_nonneg hnn] at hdist
    exact hdist
  by_cases hN_le : N ≤ 2 ^ (j₀ + 1)
  · have h1 := h_one_block j₀ hj₀_ge2 M N hj₀_le hMN hN_le θ
    have hmem : j₀ ∈ Finset.Icc j₀ j₁ := Finset.mem_Icc.mpr ⟨le_rfl, hj₀_le_j₁⟩
    have h2 : B j₀ ≤ ∑ r ∈ Finset.Icc j₀ j₁, B r :=
      Finset.single_le_sum (fun r _ ↦ hB_nn r) hmem
    linarith
  · have h2j_lt : 2 ^ (j₀ + 1) < N := Nat.not_le.mp hN_le
    have hj₀1_le_j₁ : j₀ + 1 ≤ j₁ :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega : N ≠ 0)).mpr h2j_lt.le
    set d : ℕ := j₁ - (j₀ + 1)
    have hj₁_eq : j₁ = j₀ + 1 + d := by omega
    have hM_le_2j : M ≤ 2 ^ (j₀ + 1 + d) :=
      hM_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2j_le_N : 2 ^ (j₀ + 1 + d) ≤ N := hj₁_eq ▸ hj₁_le
    have hsplit :
        ∑ k ∈ Finset.Ioc M N,
            (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
              Real.periodicBernoulli 1 ((k : ℝ) * θ) =
          (∑ k ∈ Finset.Ioc M (2 ^ (j₀ + 1 + d)),
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 ((k : ℝ) * θ)) +
            ∑ k ∈ Finset.Ioc (2 ^ (j₀ + 1 + d)) N,
              (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
                Real.periodicBernoulli 1 ((k : ℝ) * θ) :=
      (Finset.sum_Ioc_consecutive _ hM_le_2j h2j_le_N).symm
    rw [hsplit]
    have h1 := h_chain d j₀ M hj₀_ge2 hj₀_le hM_lt.le θ
    have h2 := h_one_block j₁ (by omega) (2 ^ (j₀ + 1 + d)) N
      (hj₁_eq ▸ le_rfl) h2j_le_N hN_lt.le θ
    have hsum_eq :
        (∑ r ∈ Finset.Icc j₀ (j₀ + d), B r) + B j₁ = ∑ r ∈ Finset.Icc j₀ j₁, B r := by
      rw [hj₁_eq, show j₀ + 1 + d = (j₀ + d) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : j₀ ≤ j₀ + d + 1)]
    linarith [abs_add_le
      (∑ k ∈ Finset.Ioc M (2 ^ (j₀ + 1 + d)),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
          Real.periodicBernoulli 1 ((k : ℝ) * θ))
      (∑ k ∈ Finset.Ioc (2 ^ (j₀ + 1 + d)) N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
          Real.periodicBernoulli 1 ((k : ℝ) * θ))]

private noncomputable def davenportLimit (θ : ℝ) : ℝ :=
  limUnder Filter.atTop (fun N ↦ davenportPartialSum N θ)

private lemma tendsto_davenportPartialSum_limit (θ : ℝ) :
    Tendsto (fun N ↦ davenportPartialSum N θ) Filter.atTop (𝓝 (davenportLimit θ)) := by
  have hcauchy : CauchySeq (fun N ↦ davenportPartialSum N θ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := davenportPartialSum_uniform_cauchy ε hε
    refine ⟨N₀, fun M hM N hN ↦ ?_⟩
    rcases le_total M N with hMN | hNM
    · rw [Real.dist_eq, abs_sub_comm]; exact hN₀ M N hM hMN θ
    · rw [Real.dist_eq]; exact hN₀ N M hN hNM θ
  exact hcauchy.tendsto_limUnder

private lemma tendstoUniformly_davenportLimit :
    TendstoUniformly davenportPartialSum davenportLimit Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := davenportPartialSum_uniform_cauchy (ε / 2) (by positivity)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun M hM θ ↦ ?_⟩
  have hlim : Tendsto (fun N ↦ |davenportPartialSum N θ - davenportPartialSum M θ|)
      Filter.atTop (𝓝 |davenportLimit θ - davenportPartialSum M θ|) :=
    ((tendsto_davenportPartialSum_limit θ).sub tendsto_const_nhds).abs
  have hle : |davenportLimit θ - davenportPartialSum M θ| ≤ ε / 2 := by
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    exact ⟨M, fun N hMN ↦ (hN₀ M N hM hMN θ).le⟩
  rw [Real.dist_eq]
  linarith

private lemma davenportLimit_add_one (θ : ℝ) : davenportLimit (θ + 1) = davenportLimit θ := by
  have h1 := tendsto_davenportPartialSum_limit (θ + 1)
  have h2 := tendsto_davenportPartialSum_limit θ
  simp_rw [davenportPartialSum_add_one] at h1
  exact tendsto_nhds_unique h1 h2

private lemma measurable_periodicBernoulli_one : Measurable (Real.periodicBernoulli 1) := by
  have h : Real.periodicBernoulli 1 = fun t ↦ if Int.fract t = 0 then 0 else Int.fract t - 1 / 2 :=
    funext Real.periodicBernoulli_one
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun measurable_fract measurable_const)
    measurable_const (measurable_fract.sub measurable_const)

private lemma continuousAt_periodicBernoulli_one_mul_of_fract_ne_zero {k : ℕ} {θ₀ : ℝ}
    (hfr : Int.fract ((k : ℝ) * θ₀) ≠ 0) :
    ContinuousAt (fun θ : ℝ ↦ Real.periodicBernoulli 1 ((k : ℝ) * θ)) θ₀ := by
  set x₀ : ℝ := (k : ℝ) * θ₀
  set z : ℤ := ⌊x₀⌋
  have hz_lt : (z : ℝ) < x₀ := by
    have hle : (z : ℝ) ≤ x₀ := Int.floor_le x₀
    have hne : x₀ ≠ (z : ℝ) := fun h ↦ hfr (by rw [Int.fract, h, Int.floor_intCast, sub_self])
    exact lt_of_le_of_ne hle hne.symm
  have hx₀_lt : x₀ < (z : ℝ) + 1 := Int.lt_floor_add_one x₀
  have hcont_x : ContinuousAt (fun x : ℝ ↦ Real.periodicBernoulli 1 x) x₀ := by
    have hev : ∀ᶠ x in 𝓝 x₀, Real.periodicBernoulli 1 x = x - (z : ℝ) - 1 / 2 := by
      filter_upwards [Ioo_mem_nhds hz_lt hx₀_lt] with x hx
      have hfl : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨hx.1.le, by exact_mod_cast hx.2⟩
      have hfr_x : Int.fract x = x - (z : ℝ) := by rw [Int.fract, hfl]
      have hfr_ne : Int.fract x ≠ 0 := by linarith [hx.1]
      rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hfr_ne), hfr_x]
    have hlin : ContinuousAt (fun x : ℝ ↦ x - (z : ℝ) - 1 / 2) x₀ :=
      ((continuous_id.sub continuous_const).sub continuous_const).continuousAt
    exact hlin.congr_of_eventuallyEq hev
  exact hcont_x.comp (by fun_prop : Continuous (fun θ : ℝ ↦ (k : ℝ) * θ)).continuousAt

private lemma tendsto_sum_Icc_moebius_mul_div (q : ℕ) [NeZero q] :
    Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)) Filter.atTop (𝓝 0) := by
  have h0 := (ArithmeticFunction.tendsto_sum_Icc_moebius_coprime_div q).const_mul
    (ArithmeticFunction.moebius q : ℝ)
  rw [mul_zero] at h0
  convert h0 using 2 with M
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hcop : Nat.Coprime m q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcop h),
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm, Int.cast_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcop)]
    have hnot_sf : ¬Squarefree (q * m) := by
      intro hsf
      have hgcd_dvd_q : Nat.gcd q m ∣ q := Nat.gcd_dvd_left q m
      have hgcd_dvd_m : Nat.gcd q m ∣ m := Nat.gcd_dvd_right q m
      have hsq_dvd : Nat.gcd q m * Nat.gcd q m ∣ q * m := mul_dvd_mul hgcd_dvd_q hgcd_dvd_m
      have hq1 : Nat.gcd q m = 1 := Nat.isUnit_iff.mp (hsf (Nat.gcd q m) hsq_dvd)
      exact hcop (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm, hq1]))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]
    simp

private lemma continuousAt_finset_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (θ₀ : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) θ₀) :
    ContinuousAt (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_davenportLimit : Continuous davenportLimit := by
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp tendstoUniformly_davenportLimit) (ε₁ / 4) (by positivity))
  by_cases hirr : ∀ k ∈ Finset.Icc 1 N₀, Int.fract ((k : ℝ) * θ₀) ≠ 0
  · have hcont_N₀ : ContinuousAt (davenportPartialSum N₀) θ₀ :=
      continuousAt_finset_sum_of_mem (Finset.Icc 1 N₀) _ θ₀ fun k hk ↦
        continuousAt_const.mul (continuousAt_periodicBernoulli_one_mul_of_fract_ne_zero (hirr k hk))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_N₀ (ε₁ / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
    have h1 : |davenportLimit θ - davenportPartialSum N₀ θ| < ε₁ / 4 := by
      have := hN₀ N₀ le_rfl θ; rw [Real.dist_eq] at this; exact this
    have h2 : |davenportPartialSum N₀ θ - davenportPartialSum N₀ θ₀| < ε₁ / 2 := hδ hθ
    have h3 : |davenportPartialSum N₀ θ₀ - davenportLimit θ₀| < ε₁ / 4 := by
      have := hN₀ N₀ le_rfl θ₀; rw [Real.dist_eq, abs_sub_comm] at this; exact this
    have hdecomp : davenportLimit θ - davenportLimit θ₀ =
        (davenportLimit θ - davenportPartialSum N₀ θ) +
          ((davenportPartialSum N₀ θ - davenportPartialSum N₀ θ₀) +
            (davenportPartialSum N₀ θ₀ - davenportLimit θ₀)) := by ring
    have habs1 := abs_add_le (davenportLimit θ - davenportPartialSum N₀ θ)
      ((davenportPartialSum N₀ θ - davenportPartialSum N₀ θ₀) +
        (davenportPartialSum N₀ θ₀ - davenportLimit θ₀))
    have habs2 := abs_add_le (davenportPartialSum N₀ θ - davenportPartialSum N₀ θ₀)
      (davenportPartialSum N₀ θ₀ - davenportLimit θ₀)
    rw [Real.dist_eq, hdecomp]
    linarith
  · push Not at hirr
    obtain ⟨k₀, hk₀_mem, hk₀_fr⟩ := hirr
    have hk₀_pos : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_mem).1
    have hk₀_ne : (k₀ : ℝ) ≠ 0 := by positivity
    have hθ₀_rat : θ₀ = ((⌊(k₀ : ℝ) * θ₀⌋ : ℤ) : ℝ) / (k₀ : ℝ) := by
      have hfl : (k₀ : ℝ) * θ₀ = (⌊(k₀ : ℝ) * θ₀⌋ : ℝ) := by
        have : (k₀ : ℝ) * θ₀ - (⌊(k₀ : ℝ) * θ₀⌋ : ℝ) = 0 := hk₀_fr
        linarith
      rw [← hfl, mul_div_cancel_left₀ _ hk₀_ne]
    let r : ℚ := (⌊(k₀ : ℝ) * θ₀⌋ : ℚ) / (k₀ : ℚ)
    let q : ℕ := r.den
    let a : ℤ := r.num
    have hq_pos : 1 ≤ q := r.pos
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hNe : NeZero q := ⟨by omega⟩
    have hcop : IsCoprime a (q : ℤ) := rat_isCoprime_num_den r
    have hθ₀_eq : θ₀ = (a : ℝ) / (q : ℝ) := by
      have hr_cast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
      rw [← hr_cast]
      dsimp only [r]
      push_cast
      exact hθ₀_rat
    have ht_div := (tendsto_sum_Icc_moebius_mul_div q).comp
      (Nat.tendsto_div_const_atTop (by omega : q ≠ 0))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht_div) (ε₁ / 8) (by positivity)
    set N : ℕ := max (max N₀ q) N₁
    have hN_ge0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hN_geq : q ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hN_ge1 : N₁ ≤ N := le_max_right _ _
    let S_nondiv : ℝ → ℝ := fun θ ↦
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ ¬q ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)
    let S_div : ℝ → ℝ := fun θ ↦
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ q ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) * Real.periodicBernoulli 1 ((k : ℝ) * θ)
    have hsplit_S : ∀ θ : ℝ, davenportPartialSum N θ = S_nondiv θ + S_div θ := fun θ ↦ by
      dsimp only [davenportPartialSum, S_nondiv, S_div]
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k ↦ q ∣ k)
        (fun k ↦ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
          Real.periodicBernoulli 1 ((k : ℝ) * θ))).symm
    have hcont_nondiv : ContinuousAt S_nondiv θ₀ := by
      refine continuousAt_finset_sum_of_mem _ _ θ₀ fun k hk ↦ ?_
      have hndvd : ¬q ∣ k := (Finset.mem_filter.mp hk).2
      have hfr_ne : Int.fract ((k : ℝ) * θ₀) ≠ 0 := by
        intro hfr0
        have hfl : (k : ℝ) * θ₀ = (⌊(k : ℝ) * θ₀⌋ : ℝ) := by
          have : (k : ℝ) * θ₀ - (⌊(k : ℝ) * θ₀⌋ : ℝ) = 0 := hfr0
          linarith
        conv_lhs at hfl => rw [hθ₀_eq]
        have hint : ((k : ℤ) * a : ℤ) = ((q : ℤ) * ⌊(k : ℝ) * θ₀⌋ : ℤ) := by
          have hreal : (((k : ℤ) * a : ℤ) : ℝ) = (((q : ℤ) * ⌊(k : ℝ) * θ₀⌋ : ℤ) : ℝ) := by
            push_cast
            calc (k : ℝ) * (a : ℝ) = ((k : ℝ) * ((a : ℝ) / (q : ℝ))) * (q : ℝ) := by field_simp
              _ = (⌊(k : ℝ) * θ₀⌋ : ℝ) * (q : ℝ) := by rw [hfl]
              _ = (q : ℝ) * (⌊(k : ℝ) * θ₀⌋ : ℝ) := by ring
          exact_mod_cast hreal
        have hdvd_z : (q : ℤ) ∣ (k : ℤ) :=
          hcop.symm.dvd_of_dvd_mul_right ⟨⌊(k : ℝ) * θ₀⌋, hint⟩
        exact hndvd (Int.ofNat_dvd.mp hdvd_z)
      exact continuousAt_const.mul
        (continuousAt_periodicBernoulli_one_mul_of_fract_ne_zero hfr_ne)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_nondiv (ε₁ / 8) (by positivity)
    set δ : ℝ := min δ₀ (ε₁ / (8 * ((N : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
    rw [Real.dist_eq] at hθ ⊢
    rcases eq_or_ne θ θ₀ with rfl | hne
    · simpa using hε
    · set h : ℝ := θ - θ₀
      have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
      have hh_lt : |h| < ε₁ / (8 * ((N : ℝ) + 1)) := lt_of_lt_of_le hθ (min_le_right _ _)
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (hq_pos.trans hN_geq)
      have hNh_lt : (N : ℝ) * |h| < 1 / 2 := by
        calc (N : ℝ) * |h| ≤ (N : ℝ) * (ε₁ / (8 * ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hh_lt.le hN_pos.le
          _ ≤ ((N : ℝ) + 1) * (1 / (8 * ((N : ℝ) + 1))) := by gcongr; linarith
          _ = 1 / 8 := by field_simp
          _ < 1 / 2 := by norm_num
      have hS_div_θ₀ : S_div θ₀ = 0 := by
        dsimp only [S_div]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases (Finset.mem_filter.mp hk).2 with ⟨m, rfl⟩
        have heq : ((q * m : ℕ) : ℝ) * θ₀ = (((m : ℤ) * a : ℤ) : ℝ) := by
          rw [hθ₀_eq]; push_cast; field_simp
        have hfr0 : Int.fract (((q * m : ℕ) : ℝ) * θ₀) = 0 := by
          rw [heq]; exact Int.fract_intCast _
        rw [Real.periodicBernoulli_one_of_fract_eq_zero hfr0, mul_zero]
      let s : ℝ := if 0 < h then -1 / 2 else 1 / 2
      have hs_abs : |s| = 1 / 2 := by
        dsimp only [s]; split_ifs <;> norm_num
      have hS_div_eq :
          S_div θ =
            h * (∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ)) +
              s * (q : ℝ)⁻¹ *
                (∑ m ∈ Finset.Icc 1 (N / q),
                  (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)) := by
        have hbij :
            S_div θ =
              ∑ m ∈ Finset.Icc 1 (N / q),
                (ArithmeticFunction.moebius (q * m) : ℝ) / ((q * m : ℕ) : ℝ) *
                  Real.periodicBernoulli 1 (((q * m : ℕ) : ℝ) * θ) := by
          dsimp only [S_div]
          symm
          refine Finset.sum_nbij (fun m ↦ q * m) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro m hm
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left q hmq).trans (Nat.mul_div_le N q)⟩,
              dvd_mul_right q m⟩
          · intro m₁ _ m₂ _ h_eq
            exact mul_left_cancel₀ (by omega : q ≠ 0) h_eq
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
            rcases hk with ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩⟩
            refine ⟨m, ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_Icc]
            refine ⟨?_, (Nat.le_div_iff_mul_le hq_pos).mpr (by linarith)⟩
            by_contra hm0
            have : m = 0 := by omega
            subst this; simp at hk1
        rw [hbij]
        have hterm : ∀ m ∈ Finset.Icc 1 (N / q),
            (ArithmeticFunction.moebius (q * m) : ℝ) / ((q * m : ℕ) : ℝ) *
              Real.periodicBernoulli 1 (((q * m : ℕ) : ℝ) * θ) =
            h * (ArithmeticFunction.moebius (q * m) : ℝ) +
              s * (q : ℝ)⁻¹ * ((ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)) := by
          intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
          have hm_pos : (0 : ℝ) < m := by positivity
          have hqm_le_N : ((q * m : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_left q hmq).trans (Nat.mul_div_le N q)
          have hqm_pos : (0 : ℝ) < ((q * m : ℕ) : ℝ) := by positivity
          have hshift : ((q * m : ℕ) : ℝ) * θ =
              ((q * m : ℕ) : ℝ) * h + (((m : ℤ) * a : ℤ) : ℝ) := by
            have hθ : θ = h + θ₀ := by dsimp only [h]; ring
            rw [hθ, mul_add, hθ₀_eq]
            push_cast
            field_simp
          rw [hshift, Real.periodicBernoulli_add_intCast]
          set x : ℝ := ((q * m : ℕ) : ℝ) * h
          have hx_abs : |x| < 1 / 2 := by
            dsimp only [x]
            rw [abs_mul, abs_of_pos hqm_pos]
            exact (mul_le_mul_of_nonneg_right hqm_le_N (abs_nonneg h)).trans_lt hNh_lt
          have hBx : Real.periodicBernoulli 1 x = x + s := by
            rcases lt_or_gt_of_ne hh_ne with hh_neg | hh_pos
            · have hx_neg : x < 0 := mul_neg_of_pos_of_neg hqm_pos hh_neg
              have hx_gt : -1 < x := by linarith [(abs_lt.mp hx_abs).1]
              have hfl : ⌊x⌋ = -1 :=
                Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hx_neg⟩
              have hfr : Int.fract x = x + 1 := by rw [Int.fract, hfl]; push_cast; ring
              have hfr_ne : Int.fract x ≠ 0 := by linarith
              have hs_eq : s = 1 / 2 :=
                ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (not_lt.mpr hh_neg.le))
              rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hfr_ne),
                hfr, hs_eq]
              ring
            · have hx_pos : 0 < x := mul_pos hqm_pos hh_pos
              have hx_lt1 : x < 1 := by linarith [(abs_lt.mp hx_abs).2]
              have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx_pos.le, hx_lt1⟩
              have hfr_ne : Int.fract x ≠ 0 := by linarith
              have hs_eq : s = -1 / 2 := ite_eq_left_iff.mpr (fun h0 ↦ absurd hh_pos h0)
              rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hfr_ne),
                hfr, hs_eq]
              ring
          rw [hBx]
          dsimp only [x]
          push_cast
          field_simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS_div_bd : |S_div θ - S_div θ₀| < ε₁ / 4 := by
        rw [hS_div_θ₀, sub_zero, hS_div_eq]
        have hterm1 : |h * ∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ)| ≤
            ε₁ / 8 := by
          rw [abs_mul]
          have hsum_bd : |∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ)| ≤
              ((N : ℝ) + 1) := by
            calc |∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ)|
                ≤ ∑ m ∈ Finset.Icc 1 (N / q), |(ArithmeticFunction.moebius (q * m) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _m ∈ Finset.Icc 1 (N / q), (1 : ℝ) :=
                  Finset.sum_le_sum fun m _ ↦ abs_moebius_real_le_one _
              _ = ((N / q : ℕ) : ℝ) := by simp
              _ ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.div_le_self N q)
              _ ≤ (N : ℝ) + 1 := by linarith
          calc |h| * |∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ)|
              ≤ (ε₁ / (8 * ((N : ℝ) + 1))) * ((N : ℝ) + 1) :=
                mul_le_mul hh_lt.le hsum_bd (abs_nonneg _) (by positivity)
            _ = ε₁ / 8 := by field_simp
        have hterm2 :
            |s * (q : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / q),
                (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)| < ε₁ / 8 := by
          have hN_tail := hN₁ N hN_ge1
          change dist (∑ m ∈ Finset.Icc 1 (N / q),
            (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)) 0 < ε₁ / 8 at hN_tail
          rw [Real.dist_eq, sub_zero] at hN_tail
          rw [abs_mul, abs_mul, hs_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hq_pos))]
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
          have hcoeff : (1 / 2 : ℝ) * (q : ℝ)⁻¹ ≤ 1 := by
            calc (1 / 2 : ℝ) * (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hq1) (by norm_num)
              _ ≤ 1 := by norm_num
          calc (1 / 2 : ℝ) * (q : ℝ)⁻¹ *
                |∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)|
              ≤ 1 * |∑ m ∈ Finset.Icc 1 (N / q),
                  (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)| :=
                mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
            _ = |∑ m ∈ Finset.Icc 1 (N / q),
                  (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ)| := one_mul _
            _ < ε₁ / 8 := hN_tail
        linarith [abs_add_le
          (h * ∑ m ∈ Finset.Icc 1 (N / q), (ArithmeticFunction.moebius (q * m) : ℝ))
          (s * (q : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N / q),
            (ArithmeticFunction.moebius (q * m) : ℝ) / (m : ℝ))]
      have hS_nondiv_bd : |S_nondiv θ - S_nondiv θ₀| < ε₁ / 8 :=
        hδ₀ (lt_of_lt_of_le hθ (min_le_left _ _))
      have h1 : |davenportLimit θ - davenportPartialSum N θ| < ε₁ / 4 := by
        have := hN₀ N hN_ge0 θ; rw [Real.dist_eq] at this; exact this
      have h3 : |davenportPartialSum N θ₀ - davenportLimit θ₀| < ε₁ / 4 := by
        have := hN₀ N hN_ge0 θ₀; rw [Real.dist_eq, abs_sub_comm] at this; exact this
      have hdecomp : davenportLimit θ - davenportLimit θ₀ =
          (davenportLimit θ - davenportPartialSum N θ) +
            ((S_nondiv θ - S_nondiv θ₀) + (S_div θ - S_div θ₀)) +
            (davenportPartialSum N θ₀ - davenportLimit θ₀) := by
        rw [hsplit_S θ, hsplit_S θ₀]; ring
      have habs1 := abs_add_le
        ((davenportLimit θ - davenportPartialSum N θ) +
          ((S_nondiv θ - S_nondiv θ₀) + (S_div θ - S_div θ₀)))
        (davenportPartialSum N θ₀ - davenportLimit θ₀)
      have habs2 := abs_add_le (davenportLimit θ - davenportPartialSum N θ)
        ((S_nondiv θ - S_nondiv θ₀) + (S_div θ - S_div θ₀))
      have habs3 := abs_add_le (S_nondiv θ - S_nondiv θ₀) (S_div θ - S_div θ₀)
      rw [hdecomp]
      linarith

private lemma hasDerivAt_exp_mul_div (c : ℂ) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
      (Complex.exp (c * (t : ℂ)) * c / c) t :=
    ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).div_const c
  rwa [mul_div_cancel_right₀ _ hc] at h2

private lemma integral_exp_two_pi_I_mul_int (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (t : ℂ)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    let c : ℂ := 2 * Real.pi * Complex.I * (n : ℝ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_exp_mul_div c hc t) hint]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      dsimp only [c]
      rw [Complex.ofReal_one, mul_one,
        show 2 * (Real.pi : ℂ) * Complex.I * (n : ℝ) = (n : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_periodicBernoulli_one_mul_exp_unit {r : ℤ} (hr : r ≠ 0) :
    ∫ u in (0 : ℝ)..1,
        (Real.periodicBernoulli 1 u : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (r : ℝ) * (u : ℂ)) =
      Complex.I / (2 * Real.pi * (r : ℝ)) := by
  let c : ℂ := -2 * Real.pi * Complex.I * (r : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hr))
  have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
      (Real.periodicBernoulli 1 u : ℂ) * Complex.exp (c * (u : ℂ)) =
        ((u - 1 / 2 : ℝ) : ℂ) * Complex.exp (c * (u : ℂ)) := by
    have hne01 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) ∧ u ≠ (1 : ℝ) :=
      Filter.Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))
    filter_upwards [hne01] with u ⟨hu0, hu1⟩ hu
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hu
    have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1.le, hu_lt⟩
    have hfr_ne : Int.fract u ≠ 0 := by linarith
    rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hfr_ne), hfr]
  rw [intervalIntegral.integral_congr_ae hae]
  let U : ℝ → ℂ := fun u ↦ ((u - 1 / 2 : ℝ) : ℂ)
  let V : ℝ → ℂ := fun u ↦ Complex.exp (c * (u : ℂ)) / c
  have hU_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt U 1 u := fun u _ ↦ by
    simpa [U] using (Complex.ofRealCLM.hasDerivAt (x := u)).sub_const ((1 / 2 : ℝ) : ℂ)
  have hV_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt V (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ hasDerivAt_exp_mul_div c hc u
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU_deriv hV_deriv
    (intervalIntegrable_const)
    ((by fun_prop : Continuous (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))).intervalIntegrable 0 1)
  have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
    dsimp only [c]
    rw [Complex.ofReal_one, mul_one,
      show -2 * (Real.pi : ℂ) * Complex.I * (r : ℝ) = (-r : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hV1 : V 1 = 1 / c := by dsimp only [V]; rw [hexp1, one_div]
  have hV0 : V 0 = 1 / c := by dsimp only [V]; simp [one_div]
  have hint_V : ∫ u in (0 : ℝ)..1, (1 : ℂ) * V u = 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hV_deriv
      ((by fun_prop : Continuous (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))).intervalIntegrable 0 1)
    have hdiv : ∫ u in (0 : ℝ)..1, (1 : ℂ) * V u =
        (∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ))) / c := by
      simp_rw [one_mul]
      exact intervalIntegral.integral_div c _
    rw [hdiv, h0, hV1, hV0, sub_self, zero_div]
  have heq : (∫ u in (0 : ℝ)..1, ((u - 1 / 2 : ℝ) : ℂ) * Complex.exp (c * (u : ℂ))) =
      ∫ u in (0 : ℝ)..1, U u * Complex.exp (c * (u : ℂ)) := rfl
  rw [heq, hibp, hint_V, sub_zero, hV1, hV0]
  dsimp only [U, c]
  push_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hr_ne : ((r : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  field_simp
  rw [Complex.I_sq]
  norm_num

private lemma intervalIntegrable_ofReal_periodicBernoulli_one_mul (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ)) volume a b := by
  have hm : Measurable (fun t : ℝ ↦ (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_periodicBernoulli_one.comp (measurable_const.mul measurable_id))
  have hbdd : ∀ t : ℝ, ‖(Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ)‖ ≤ 1 / 2 := fun t ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_periodicBernoulli_one_le_half _
  exact ⟨Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hbdd),
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hbdd)⟩

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_periodicBernoulli_one_mul_exp {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∫ t in (0 : ℝ)..1,
        (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) =
      if m ≠ 0 ∧ (k : ℤ) ∣ m then
        (k : ℂ) * (Complex.I / (2 * Real.pi * (m : ℝ)))
      else 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hkC_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℝ → ℂ := fun t ↦
    (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))
  have hint_f : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (intervalIntegrable_ofReal_periodicBernoulli_one_mul k a b).mul_continuousOn
      (by fun_prop : Continuous (fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)))).continuousOn
  let pts : ℕ → ℝ := fun j ↦ (j : ℝ) / (k : ℝ)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsk : pts k = 1 := by dsimp only [pts]; exact div_self hk_ne
  have hsum_pts :
      ∫ t in (0 : ℝ)..1, f t = ∑ j ∈ Finset.range k, ∫ t in pts j..pts (j + 1), f t := by
    rw [← hpts0, ← hptsk]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hint_f _ _).symm
  let z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) / (k : ℂ))
  have hsub_j : ∀ j : ℕ,
      ∫ t in pts j..pts (j + 1), f t =
        (k : ℂ)⁻¹ * z ^ j *
          ∫ u in (0 : ℝ)..1,
            (Real.periodicBernoulli 1 u : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (u : ℂ) / (k : ℂ)) := by
    intro j
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ f u) (a := (0 : ℝ)) (b := 1) (c := (k : ℝ)⁻¹) (d := pts j)
      (inv_ne_zero hk_ne)
    have ha_eq : (k : ℝ)⁻¹ * 0 + pts j = pts j := by ring
    have hb_eq : (k : ℝ)⁻¹ * 1 + pts j = pts (j + 1) := by
      dsimp only [pts]; push_cast; field_simp; ring
    rw [ha_eq, hb_eq, inv_inv, Complex.real_smul] at hcomp
    have hcomp' : ∫ t in pts j..pts (j + 1), f t =
        (k : ℂ)⁻¹ * ∫ u in (0 : ℝ)..1, f ((k : ℝ)⁻¹ * u + pts j) := by
      rw [hcomp]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hkC_ne, one_mul]
    rw [hcomp', mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f, pts, z]
    have hB_eq : Real.periodicBernoulli 1 ((k : ℝ) * ((k : ℝ)⁻¹ * u + (j : ℝ) / (k : ℝ))) =
        Real.periodicBernoulli 1 u := by
      have : (k : ℝ) * ((k : ℝ)⁻¹ * u + (j : ℝ) / (k : ℝ)) = u + ((j : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, Real.periodicBernoulli_add_intCast]
    rw [hB_eq]
    calc (Real.periodicBernoulli 1 u : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) *
            (((k : ℝ)⁻¹ * u + (j : ℝ) / (k : ℝ) : ℝ) : ℂ))
        = (Real.periodicBernoulli 1 u : ℂ) * (z ^ j *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (u : ℂ) / (k : ℂ))) := by
          refine congrArg ((Real.periodicBernoulli 1 u : ℂ) * ·) ?_
          rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
          congr 1; push_cast; field_simp; ring
      _ = z ^ j * ((Real.periodicBernoulli 1 u : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (u : ℂ) / (k : ℂ))) := by ring
  rw [hsum_pts]
  simp_rw [hsub_j, ← Finset.sum_mul, ← Finset.mul_sum]
  by_cases hdvd : (k : ℤ) ∣ m
  · rcases hdvd with ⟨r, rfl⟩
    have hz_one : z = 1 := by
      dsimp only [z]
      push_cast
      rw [show -2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * (r : ℂ)) / (k : ℂ) =
          (-r : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ j ∈ Finset.range k, z ^ j = (k : ℂ) := by simp [hz_one]
    rw [hgeom, inv_mul_cancel₀ hkC_ne, one_mul]
    have hexp_simpl :
        (∫ u in (0 : ℝ)..1,
            (Real.periodicBernoulli 1 u : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I *
                (((k : ℤ) * r : ℤ) : ℝ) * (u : ℂ) / (k : ℂ))) =
          ∫ u in (0 : ℝ)..1,
            (Real.periodicBernoulli 1 u : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (r : ℝ) * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      congr 2
      push_cast
      field_simp
    rw [hexp_simpl]
    by_cases hr : r = 0
    · subst hr
      simp only [mul_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Int.cast_zero,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
          (Real.periodicBernoulli 1 u : ℂ) = ((u - 1 / 2 : ℝ) : ℂ) := by
        have hne01 : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) ∧ u ≠ (1 : ℝ) :=
          Filter.Eventually.and (ae_iff.mpr (by simp)) (ae_iff.mpr (by simp))
        filter_upwards [hne01] with u ⟨hu0, hu1⟩ hu
        rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hu
        have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
        rw [Real.periodicBernoulli_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)), hfr]
      rw [intervalIntegral.integral_congr_ae hae]
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ ((((x * x - x) / 2 : ℝ) : ℂ))) ((u - 1 / 2 : ℝ) : ℂ) u :=
        fun u _ ↦ by
          have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u :=
            Complex.ofRealCLM.hasDerivAt (x := u)
          have hd0 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * (x : ℂ) - (x : ℂ)) / 2)
              ((1 * (u : ℂ) + (u : ℂ) * 1 - 1) / 2) u :=
            ((hof.mul hof).sub hof).div_const 2
          convert hd0 using 1
          · ext x; push_cast; ring
          · push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun u : ℝ ↦ ((u - 1 / 2 : ℝ) : ℂ))).intervalIntegrable 0 1)]
      norm_num
    · have hm_ne : (k : ℤ) * r ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr (by omega)) hr
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm_ne, dvd_mul_right _ _⟩ h),
        integral_periodicBernoulli_one_mul_exp_unit hr]
      push_cast
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hr_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
      field_simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hdvd)]
    have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨n, hn⟩
      have heq : ((m : ℤ) : ℂ) = (((-n : ℤ) * (k : ℤ) : ℤ) : ℂ) := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
        have hmul := congrArg (· * ((k : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))) hn
        push_cast at hmul ⊢
        field_simp at hmul
        linear_combination -hmul
      have hm_eq : m = (-n) * (k : ℤ) := by exact_mod_cast heq
      exact hdvd ⟨-n, by linarith⟩
    have hzk : z ^ k = 1 := by
      dsimp only [z]
      rw [← Complex.exp_natCast_mul,
        show (k : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (m : ℝ) / (k : ℂ)) =
          (-m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz_ne, hzk, sub_self, zero_div, mul_zero, zero_mul]

private lemma davenportLimit_eq_neg_sin_div_pi (θ : ℝ) :
    davenportLimit θ = -Real.sin (2 * Real.pi * θ) / Real.pi := by
  let hT : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let target : ℝ → ℝ := fun t ↦ -Real.sin (2 * Real.pi * t) / Real.pi
  let diffC : ℝ → ℂ := fun t ↦ ((davenportLimit t - target t : ℝ) : ℂ)
  have hdiff_per : diffC 0 = diffC 1 := by
    have h1 : davenportLimit 1 = davenportLimit 0 := by
      simpa using davenportLimit_add_one 0
    have h2 : target 1 = target 0 := by
      dsimp only [target]; simp [Real.sin_two_pi]
    dsimp only [diffC]; rw [h1, h2]
  have hdiff_cont : Continuous diffC :=
    Complex.continuous_ofReal.comp
      (continuous_davenportLimit.sub (by dsimp only [target]; fun_prop))
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 diffC,
      AddCircle.liftIco_zero_continuous hdiff_per hdiff_cont.continuousOn⟩
  have hF_coeff : ∀ m : ℤ, AddCircle.fourierCoeff (⇑F) m = 0 := by
    intro m
    let limC : ℝ → ℂ := Complex.ofReal ∘ davenportLimit
    let tgtC : ℝ → ℂ := fun t ↦ (target t : ℂ)
    have hcoeff_formula : ∀ g : ℝ → ℂ,
        AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 g) m =
          ∫ t in (0 : ℝ)..1, g t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) := by
      intro g
      rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
      simp only [zero_add, sub_zero, one_div, inv_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]
      congr 2
      norm_num
    have hF_eq : AddCircle.fourierCoeff (⇑F) m =
        AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 limC) m -
          AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 tgtC) m := by
      change AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 diffC) m = _
      rw [hcoeff_formula, hcoeff_formula, hcoeff_formula]
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ limC t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)))
          volume 0 1 :=
        ((Complex.continuous_ofReal.comp continuous_davenportLimit).mul
          (by fun_prop : Continuous (fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))))).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ tgtC t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)))
          volume 0 1 :=
        ((by dsimp only [tgtC, target]; fun_prop : Continuous tgtC).mul
          (by fun_prop : Continuous (fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))))).intervalIntegrable 0 1
      rw [eq_comm]
      refine (intervalIntegral.integral_sub hint1 hint2).symm.trans ?_
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [diffC, limC, tgtC, Function.comp_apply]
      rw [Complex.ofReal_sub, sub_mul]
    rw [hF_eq, sub_eq_zero]
    have htgt_coeff :
        AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 tgtC) m =
          if m = 1 then Complex.I / (2 * Real.pi)
          else if m = -1 then -Complex.I / (2 * Real.pi)
          else 0 := by
      rw [hcoeff_formula]
      have hdecomp : ∀ t : ℝ,
          tgtC t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) =
            (Complex.I / (2 * Real.pi)) *
                Complex.exp (2 * Real.pi * Complex.I * ((1 - m : ℤ) : ℝ) * (t : ℂ)) +
              (-Complex.I / (2 * Real.pi)) *
                Complex.exp (2 * Real.pi * Complex.I * ((-1 - m : ℤ) : ℝ) * (t : ℂ)) := by
        intro t
        dsimp only [tgtC, target]
        have hsin : ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) =
            (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) := by
          rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg]
          push_cast
          have hi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp
          ring
        rw [Complex.ofReal_div, Complex.ofReal_neg, hsin,
          show -((Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I)) /
              (Real.pi : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) =
            -(Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) -
              Complex.exp (((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) /
              (2 * Complex.I * (Real.pi : ℂ)) by ring,
          ← Complex.exp_add, ← Complex.exp_add]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
        push_cast
        have he1 : 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I +
            -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (1 - (m : ℂ)) * (t : ℂ) := by ring
        have he2 : -(2 * (Real.pi : ℂ) * (t : ℂ)) * Complex.I +
            -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (-1 - (m : ℂ)) * (t : ℂ) := by ring
        rw [he1, he2]
        field_simp
        rw [Complex.I_sq]
        ring
      simp_rw [hdecomp]
      have hint_e1 : IntervalIntegrable
          (fun t : ℝ ↦ (Complex.I / (2 * Real.pi)) *
            Complex.exp (2 * Real.pi * Complex.I * ((1 - m : ℤ) : ℝ) * (t : ℂ)))
          volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hint_e2 : IntervalIntegrable
          (fun t : ℝ ↦ (-Complex.I / (2 * Real.pi)) *
            Complex.exp (2 * Real.pi * Complex.I * ((-1 - m : ℤ) : ℝ) * (t : ℂ)))
          volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add hint_e1 hint_e2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_two_pi_I_mul_int, integral_exp_two_pi_I_mul_int]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · by_cases hmn1 : m = -1
        · subst hmn1; norm_num
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmn1)]
          ring
    have hlim_tendsto :
        Tendsto (fun N : ℕ ↦
            AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦
                (davenportPartialSum N t : ℂ))) m)
          Filter.atTop (𝓝 (AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 limC) m)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformly_iff.mp tendstoUniformly_davenportLimit) (ε / 2) (by positivity))
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hint_N : IntervalIntegrable (fun t : ℝ ↦
          (davenportPartialSum N t : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) volume 0 1 := by
        have hsum_eq : (fun t : ℝ ↦
            (davenportPartialSum N t : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) =
          fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
              ((Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) := by
          ext t; dsimp only [davenportPartialSum]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq]
        refine intervalIntegrable_finset_sum (Finset.Icc 1 N) _ 0 1 fun k _ ↦ ?_
        exact ((intervalIntegrable_ofReal_periodicBernoulli_one_mul k 0 1).mul_continuousOn
          (by fun_prop : Continuous (fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)))).continuousOn).const_mul _
      have hint_lim : IntervalIntegrable (fun t : ℝ ↦
          limC t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) volume 0 1 :=
        ((Complex.continuous_ofReal.comp continuous_davenportLimit).mul
          (by fun_prop : Continuous (fun t : ℝ ↦
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))))).intervalIntegrable 0 1
      rw [dist_eq_norm, hcoeff_formula, hcoeff_formula,
        ← intervalIntegral.integral_sub hint_N hint_lim]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(davenportPartialSum N t : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) -
            limC t * Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))‖ ≤ ε / 2 := by
        intro t _
        rw [← sub_mul, norm_mul,
          show -2 * (Real.pi : ℂ) * Complex.I * (m : ℝ) * (t : ℂ) =
            ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        dsimp only [limC, Function.comp_apply]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
        exact (hN₀ N hN t).le
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_one, mul_one] at hint_le
      linarith
    have hev_coeff : ∀ᶠ N : ℕ in Filter.atTop,
        AddCircle.fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun t ↦
            (davenportPartialSum N t : ℂ))) m =
          if m = 1 then Complex.I / (2 * Real.pi)
          else if m = -1 then -Complex.I / (2 * Real.pi)
          else 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨m.natAbs, fun N hN ↦ ?_⟩
      rw [hcoeff_formula]
      have hsum_int :
          (∫ t in (0 : ℝ)..1,
              (davenportPartialSum N t : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) =
            ∑ k ∈ Finset.Icc 1 N,
              ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
                ∫ t in (0 : ℝ)..1,
                  (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
                    Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) := by
        have hrew : (fun t : ℝ ↦
            (davenportPartialSum N t : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) =
          fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
              ((Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ))) := by
          ext t; dsimp only [davenportPartialSum]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hrew, integral_finset_sum_eq (Finset.Icc 1 N) _ 0 1]
        · refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
        · intro k _
          exact ((intervalIntegrable_ofReal_periodicBernoulli_one_mul k 0 1).mul_continuousOn
            (by fun_prop : Continuous (fun t : ℝ ↦
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)))).continuousOn).const_mul _
      rw [hsum_int]
      have hterm_int :
          ∑ k ∈ Finset.Icc 1 N,
              ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
                ∫ t in (0 : ℝ)..1,
                  (Real.periodicBernoulli 1 ((k : ℝ) * t) : ℂ) *
                    Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * (t : ℂ)) =
            ∑ k ∈ Finset.Icc 1 N,
              ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
                (if m ≠ 0 ∧ (k : ℤ) ∣ m then
                  (k : ℂ) * (Complex.I / (2 * Real.pi * (m : ℝ)))
                else 0) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [integral_periodicBernoulli_one_mul_exp (Finset.mem_Icc.mp hk).1 m]
      rw [hterm_int]
      by_cases hm0 : m = 0
      · subst hm0
        norm_num
      · have hfilt :
            ∑ k ∈ Finset.Icc 1 N,
                ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ)) *
                  (if m ≠ 0 ∧ (k : ℤ) ∣ m then
                    (k : ℂ) * (Complex.I / (2 * Real.pi * (m : ℝ)))
                  else 0) =
              (∑ k ∈ m.natAbs.divisors, (ArithmeticFunction.moebius k : ℂ)) *
                (Complex.I / (2 * Real.pi * (m : ℝ))) := by
          have hset : (Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ℤ) ∣ m) = m.natAbs.divisors := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Int.ofNat_dvd_left]
            constructor
            · rintro ⟨⟨_, _⟩, hdvd⟩
              exact ⟨hdvd, Int.natAbs_ne_zero.mpr hm0⟩
            · rintro ⟨hdvd, hne0⟩
              have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne0)
              have hkN : k ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd).trans hN
              exact ⟨⟨hk1, hkN⟩, hdvd⟩
          rw [← hset, Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : (k : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
          by_cases hdvd : (k : ℤ) ∣ m
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm0, hdvd⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
            field_simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hdvd),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), mul_zero]
        rw [hfilt]
        have hmoeb_sum : ∑ k ∈ m.natAbs.divisors, (ArithmeticFunction.moebius k : ℂ) =
            if m.natAbs = 1 then 1 else 0 := by
          have h1 := ArithmeticFunction.ext_iff.mp
            (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) m.natAbs
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
          rw [← h1, ← Nat.sum_divisorsAntidiagonal
            (f := fun k _ ↦ (ArithmeticFunction.moebius k : ℂ))]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul
            ((Nat.mem_divisorsAntidiagonal.mp hx).1.trans_ne (Int.natAbs_ne_zero.mpr hm0))
          have hzeta : (ArithmeticFunction.zeta x.2 : ℂ) = 1 := by
            simp [ArithmeticFunction.zeta_apply, hx2]
          change (ArithmeticFunction.moebius x.1 : ℂ) =
            (ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.zeta x.2 : ℂ)
          rw [hzeta, mul_one]
        rw [hmoeb_sum]
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · by_cases hmn1 : m = -1
          · subst hmn1
            norm_num
            ring
          · have hnat1 : m.natAbs ≠ 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnat1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hmn1), zero_mul]
    rw [htgt_coeff]
    exact tendsto_nhds_unique hlim_tendsto
      (tendsto_const_nhds.congr' (hev_coeff.mono fun _ h ↦ h.symm))
  have hF0 : F = 0 := (ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero F).mpr hF_coeff
  have hunit : ∀ t ∈ Set.Ico (0 : ℝ) 1, davenportLimit t = target t := by
    intro t ht
    have h0 : F (t : AddCircle (1 : ℝ)) = 0 := by rw [hF0]; rfl
    change AddCircle.liftIco (1 : ℝ) 0 diffC (t : AddCircle (1 : ℝ)) = 0 at h0
    rw [AddCircle.liftIco_coe_apply (by simpa using ht)] at h0
    dsimp only [diffC] at h0
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)
  have hper_diff : Function.Periodic (fun t ↦ davenportLimit t - target t) 1 := fun t ↦ by
    have h1 := davenportLimit_add_one t
    have h2 : target (t + 1) = target t := by
      dsimp only [target]
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + ((1 : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    linarith
  have hfract_mem : Int.fract θ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
  have hzero_fract : davenportLimit (Int.fract θ) - target (Int.fract θ) = 0 :=
    sub_eq_zero.mpr (hunit (Int.fract θ) hfract_mem)
  have hshift_back : davenportLimit θ - target θ =
      davenportLimit (Int.fract θ) - target (Int.fract θ) := by
    have hθ_eq : θ = Int.fract θ + ((⌊θ⌋ : ℤ) : ℝ) := by rw [Int.fract]; ring
    rw [hθ_eq]
    simpa using hper_diff.int_mul ⌊θ⌋ (Int.fract θ)
  exact sub_eq_zero.mp (hshift_back.trans hzero_fract)

/-- **Davenport's Uniform Sawtooth Series Theorem**: the partial sums
$\sum_{k=1}^{N} (\mu(k) / k)\,\widetilde{B}_1(k\theta)$ converge uniformly on $\mathbb{R}$ as
$N \to \infty$ to $-\sin(2\pi\theta) / \pi$. -/
theorem tendstoUniformly_moebius_div_periodicBernoulli_one :
    TendstoUniformly
      (fun N : ℕ ↦ fun θ : ℝ ↦
        ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ))
      (fun θ : ℝ ↦ -Real.sin (2 * Real.pi * θ) / Real.pi) Filter.atTop := by
  change TendstoUniformly davenportPartialSum
    (fun θ : ℝ ↦ -Real.sin (2 * Real.pi * θ) / Real.pi) Filter.atTop
  convert tendstoUniformly_davenportLimit using 1
  ext θ
  exact (davenportLimit_eq_neg_sin_div_pi θ).symm

/-- **Pointwise Conditional Convergence of Davenport's Sawtooth Series**: for every
$\theta \in \mathbb{R}$,
$\lim_{N \to \infty} \sum_{k=1}^{N} (\mu(k) / k)\,\widetilde{B}_1(k\theta) =
-\sin(2\pi\theta) / \pi$. -/
theorem tendsto_sum_Icc_moebius_div_periodicBernoulli_one (θ : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * θ))
      Filter.atTop (𝓝 (-Real.sin (2 * Real.pi * θ) / Real.pi)) :=
  tendstoUniformly_moebius_div_periodicBernoulli_one.tendsto_at θ

/-- At $\theta = 0$, every partial sum of Davenport's sawtooth series vanishes identically. -/
theorem sum_Icc_moebius_div_periodicBernoulli_one_zero (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
          Real.periodicBernoulli 1 ((k : ℝ) * 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hfr0 : Int.fract ((k : ℝ) * (0 : ℝ)) = 0 := by simp
  rw [Real.periodicBernoulli_one_of_fract_eq_zero hfr0, mul_zero]

/-- At $\theta = 1/4$, Davenport's sawtooth series converges to $-1 / \pi$. -/
theorem tendsto_sum_Icc_moebius_div_periodicBernoulli_one_quarter :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) *
            Real.periodicBernoulli 1 ((k : ℝ) * (1 / 4 : ℝ)))
      Filter.atTop (𝓝 (-(Real.pi)⁻¹)) := by
  have h := tendsto_sum_Icc_moebius_div_periodicBernoulli_one (1 / 4 : ℝ)
  have heval : -Real.sin (2 * Real.pi * (1 / 4 : ℝ)) / Real.pi = -(Real.pi)⁻¹ := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    ring
  rwa [heval] at h

end Real

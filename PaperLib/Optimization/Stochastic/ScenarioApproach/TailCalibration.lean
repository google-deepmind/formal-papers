module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Binomial-Beta Tail Calibration, Sample Complexity Growth, and Posterior Scenario Risk

Reusable analytic and probabilistic calibration infrastructure for scenario optimization
(`PaperLib.Optimization.scenarioBinomialTail`, `PaperLib.Optimization.minScenarioSampleSize`,
`PaperLib.Optimization.scenarioPosteriorRisk`, `PaperLib.Optimization.scenarioSampleBound`, and
`PaperLib.Optimization.hypergeomScenarioTail`):

1. **Scenario binomial tail polynomial and Beta upper-tail bridges**:
   `PaperLib.Optimization.scenarioBinomialTail` evaluates
   `B(N, h, ε) = ∑ i ∈ Finset.range h, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)`, with exact
   identities at boundary parameters (`h = 0`, `h = 1`, `ε = 0`, `ε = 1`, and `N < h`),
   nonnegativity and unit upper bound on `[0, 1]`, continuity on `ℝ`, equivalence with the lower
   tail of `ProbabilityTheory.binomial`, and exact bridges on `1 ≤ h ≤ N`, `ε ∈ [0, 1]` to
   `1 - TauCeti.regularizedIncompleteBeta h (N - h + 1) ε`, the upper tail of
   `ProbabilityTheory.betaMeasure h (N - h + 1)`, the normalized factorial Beta integral, and
   strict antitonicity on `[0, 1]`.
2. **Diagonal and Pascal recurrences, monotonicity, and asymptotic decay**:
   exact diagonal recurrence relating `B(N + 1, j + 1, ε)` to `B(N, j, ε)`, exact Pascal step
   relating `B(N + 1, j, ε)` to `B(N, j, ε)`, antitonicity in `N` (strict on `(0, 1)` for
   `1 ≤ h` and `h - 1 ≤ N`), monotonicity in `h` (strict on `(0, 1)` for `h₁ < h₂` and `h₁ ≤ N`),
   and geometric-polynomial decay `B(N, h, ε) → 0` as `N → ∞` for `ε ∈ (0, 1]`.
3. **Minimum scenario sample size and strict complexity growth**:
   `PaperLib.Optimization.minScenarioSampleSize` defines `N_min(h, ε, β) = sInf {N | B(N, h, ε) ≤
   β}`, with nonemptiness of the feasible sample-size set for `ε ∈ (0, 1]` and `0 < β`, exact
   threshold equivalence `N_min(h, ε, β) ≤ N ↔ B(N, h, ε) ≤ β`, support lower bound `h ≤ N_min(h,
   ε, β)` for `β ∈ (0, 1)`, antitonicity in `ε` and `β`, and strict growth `N_min(j, ε, β) <
   N_min(j + 1, ε, β)` (`StrictMono`) for `ε, β ∈ (0, 1)`.
4. **Exact a-posteriori scenario risk calibration**:
   `PaperLib.Optimization.scenarioPosteriorRisk` inverts `ε ↦ B(N, h, ε)` via
   `TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1) (1 - β)` for `1 ≤ h ≤ N` (with boundary
   values `0` at `h = 0` and `1` for `N < h`), establishing membership in `(0, 1)`, unique root
   characterization on `[0, 1]`, exact order-reversing Galois equivalences against
   `scenarioBinomialTail`, monotonicity in `h`, antitonicity in `N` and `β`, the closed-form
   root `1 - β ^ (1 / N)` at `h = 1`, and concrete rational benchmarks.
5. **Explicit Chernoff-type sample-complexity upper bounds**:
   `PaperLib.Optimization.scenarioSampleBound` defines `(2 / ε) * (h + log (1 / β))`, proving
   `B(N, h, ε) ≤ 2 ^ (h - 1) * (1 - ε / 2) ^ N ≤ exp ((h - 1) * log 2 - N * ε / 2)` for
   `1 ≤ h ≤ N` and `ε ∈ [0, 1]`, and `B(N, h, ε) < β` (`≤ β`) whenever
   `scenarioSampleBound h ε β ≤ N`.
6. **Hypergeometric scenario tail and binomial limit**:
   `PaperLib.Optimization.hypergeomScenarioTail` defines
   `G(M, N, h, k) = ∑ i ∈ Finset.range h, (k - 1 + i).choose i * (M - k - i).choose (N - i)`,
   proving the hockey-stick / Chu–Vandermonde summation identity and asymptotic convergence
   `G(M, N, h, k_M) / M.choose N → B(N, h, ε)` as `M → ∞` with `k_M / M → ε ∈ [0, 1]`.

## Main declarations

- `PaperLib.Optimization.scenarioBinomialTail`, `PaperLib.Optimization.scenarioBinomialTail_def`,
  `PaperLib.Optimization.scenarioBinomialTail_eq_binomial_lt`,
  `PaperLib.Optimization.scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta`,
  `PaperLib.Optimization.scenarioBinomialTail_eq_betaMeasure_Ioi`,
  `PaperLib.Optimization.scenarioBinomialTail_eq_factorial_integral`,
  `PaperLib.Optimization.strictAntiOn_scenarioBinomialTail`.
- `PaperLib.Optimization.scenarioBinomialTail_succ_succ`,
  `PaperLib.Optimization.scenarioBinomialTail_succ_left`,
  `PaperLib.Optimization.scenarioBinomialTail_anti_left`,
  `PaperLib.Optimization.scenarioBinomialTail_mono_right`,
  `PaperLib.Optimization.tendsto_scenarioBinomialTail_atTop`.
- `PaperLib.Optimization.minScenarioSampleSize`, `PaperLib.Optimization.minScenarioSampleSize_def`,
  `PaperLib.Optimization.nonempty_scenarioBinomialTail_le`,
  `PaperLib.Optimization.scenarioBinomialTail_minScenarioSampleSize_le`,
  `PaperLib.Optimization.minScenarioSampleSize_le_iff`,
  `PaperLib.Optimization.le_minScenarioSampleSize`,
  `PaperLib.Optimization.minScenarioSampleSize_lt_succ`,
  `PaperLib.Optimization.strictMono_minScenarioSampleSize`.
- `PaperLib.Optimization.scenarioPosteriorRisk`, `PaperLib.Optimization.scenarioPosteriorRisk_def`,
  `PaperLib.Optimization.scenarioPosteriorRisk_mem_Ioo`,
  `PaperLib.Optimization.scenarioBinomialTail_scenarioPosteriorRisk`,
  `PaperLib.Optimization.scenarioPosteriorRisk_le_iff`,
  `PaperLib.Optimization.lt_scenarioPosteriorRisk_iff`,
  `PaperLib.Optimization.scenarioPosteriorRisk_mono_right`,
  `PaperLib.Optimization.scenarioPosteriorRisk_anti_left`,
  `PaperLib.Optimization.scenarioPosteriorRisk_one_right`.
- `PaperLib.Optimization.scenarioSampleBound`, `PaperLib.Optimization.scenarioSampleBound_def`,
  `PaperLib.Optimization.scenarioSampleBound_one_right`,
  `PaperLib.Optimization.scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow`,
  `PaperLib.Optimization.scenarioBinomialTail_le_exp`,
  `PaperLib.Optimization.scenarioBinomialTail_lt_of_scenarioSampleBound_le`,
  `PaperLib.Optimization.scenarioBinomialTail_le_of_scenarioSampleBound_le`.
- `PaperLib.Optimization.hypergeomScenarioTail`, `PaperLib.Optimization.hypergeomScenarioTail_def`,
  `PaperLib.Optimization.hypergeomScenarioTail_zero_right`,
  `PaperLib.Optimization.hypergeomScenarioTail_eq_sum_Icc`,
  `PaperLib.Optimization.tendsto_hypergeomScenarioTail_div_choose`.

## References

- M. C. Campi and S. Garatti, *The Exact Feasibility of Randomized Solutions of Uncertain Convex
  Programs*, SIAM J. Optim. 19(3), 1211–1230 (2008), DOI: 10.1137/07069821x.
- M. C. Campi and S. Garatti, *A Sampling-and-Discarding Approach to Chance-Constrained
  Optimization: Feasibility and Optimality*, J. Optim. Theory Appl. 148, 257–280 (2010),
  DOI: 10.1007/s10957-010-9754-6.
* Qian Zhang, Apurv Shukla, Le Xie, *Efficient Scenario Generation for Chance-constrained
  Economic Dispatch Considering Ambient Wind Conditions*, arXiv:2311.02250 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Binomial tail polynomial and Beta upper-tail bridges -/

section BinomialTail

/-- The scenario binomial tail polynomial
`B(N, h, ε) = ∑ i ∈ Finset.range h, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)`. -/
def scenarioBinomialTail (N h : ℕ) (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.range h, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)

/-- Unfolded definition of `PaperLib.Optimization.scenarioBinomialTail`. -/
theorem scenarioBinomialTail_def (N h : ℕ) (ε : ℝ) :
    scenarioBinomialTail N h ε =
      ∑ i ∈ Finset.range h, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
  rfl

/-- At support threshold `h = 0`, the binomial tail polynomial vanishes identically. -/
@[simp]
theorem scenarioBinomialTail_zero_right (N : ℕ) (ε : ℝ) :
    scenarioBinomialTail N 0 ε = 0 := by
  simp [scenarioBinomialTail]

/-- Incrementing the support threshold `h` adds one binomial weight to `scenarioBinomialTail`. -/
theorem scenarioBinomialTail_succ_right (N h : ℕ) (ε : ℝ) :
    scenarioBinomialTail N (h + 1) ε =
      scenarioBinomialTail N h ε + (N.choose h : ℝ) * ε ^ h * (1 - ε) ^ (N - h) := by
  rw [scenarioBinomialTail, Finset.sum_range_succ, ← scenarioBinomialTail]

/-- At support threshold `h = 1`, `scenarioBinomialTail N 1 ε = (1 - ε) ^ N`. -/
@[simp]
theorem scenarioBinomialTail_one_right (N : ℕ) (ε : ℝ) :
    scenarioBinomialTail N 1 ε = (1 - ε) ^ N := by
  simp [scenarioBinomialTail]

/-- At `ε = 0`, the binomial tail polynomial equals `1` whenever `1 ≤ h`. -/
@[simp]
theorem scenarioBinomialTail_zero_eps {N h : ℕ} (hh : 1 ≤ h) :
    scenarioBinomialTail N h 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [scenarioBinomialTail, Finset.sum_range_succ']
  simp

/-- At `ε = 1` with `h ≤ N`, every summand of `scenarioBinomialTail` vanishes. -/
@[simp]
theorem scenarioBinomialTail_one_eps_of_le {N h : ℕ} (hhN : h ≤ N) :
    scenarioBinomialTail N h 1 = 0 := by
  rw [scenarioBinomialTail]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiN : N - i ≠ 0 := by
    rw [Finset.mem_range] at hi
    omega
  simp [zero_pow hiN]

/-- When the support threshold `h` strictly exceeds `N`, the binomial tail polynomial sums all
binomial weights `(N.choose i) * ε ^ i * (1 - ε) ^ (N - i)` (`0 ≤ i ≤ N`) and equals `1` for every
`ε : ℝ` by the binomial theorem. -/
@[simp]
theorem scenarioBinomialTail_eq_one_of_lt {N h : ℕ} (hNh : N < h) (ε : ℝ) :
    scenarioBinomialTail N h ε = 1 := by
  rw [scenarioBinomialTail, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hNh))]
  · have hbin := add_pow ε (1 - ε) N
    rw [add_sub_cancel, one_pow] at hbin
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hbin.symm
    ring
  · intro i _ hi'
    have hlt : N < i := by
      rw [Finset.mem_range, not_lt] at hi'
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- At `ε = 1` with `N < h`, the binomial tail polynomial equals `1`. -/
theorem scenarioBinomialTail_one_eps_of_lt {N h : ℕ} (hNh : N < h) :
    scenarioBinomialTail N h 1 = 1 :=
  scenarioBinomialTail_eq_one_of_lt hNh 1

private lemma binomial_term_nonneg (N i : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    0 ≤ (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε.1 _))
    (pow_nonneg (sub_nonneg.mpr hε.2) _)

/-- On `[0, 1]`, the binomial tail polynomial is nonnegative. -/
theorem scenarioBinomialTail_nonneg (N h : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    0 ≤ scenarioBinomialTail N h ε :=
  Finset.sum_nonneg fun i _ ↦ binomial_term_nonneg N i hε

/-- On `[0, 1]`, the binomial tail polynomial is bounded above by `1`. -/
theorem scenarioBinomialTail_le_one (N h : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h ε ≤ 1 := by
  rcases lt_or_ge N h with hNh | hhN
  · exact (scenarioBinomialTail_eq_one_of_lt hNh ε).le
  · calc
      scenarioBinomialTail N h ε ≤ scenarioBinomialTail N (N + 1) ε := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
        exact fun i _ _ ↦ binomial_term_nonneg N i hε
      _ = 1 := scenarioBinomialTail_eq_one_of_lt (Nat.lt_succ_self N) ε

/-- The binomial tail polynomial `ε ↦ scenarioBinomialTail N h ε` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_scenarioBinomialTail (N h : ℕ) :
    Continuous (scenarioBinomialTail N h) := by
  unfold scenarioBinomialTail
  fun_prop

/-- For `h ≤ N` and `ε ∈ [0, 1]`, the binomial tail polynomial equals the complementary
regularized incomplete beta value `1 - I_ε(h, N - h + 1)`. -/
theorem scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta {N h : ℕ} {ε : ℝ}
    (hhN : h ≤ N) (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h ε =
      1 - TauCeti.regularizedIncompleteBeta h (N - h + 1 : ℕ) ε := by
  let p : unitInterval := ⟨ε, hε⟩
  have hcast : ((N - h + 1 : ℕ) : ℝ) = (N : ℝ) - h + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hhN, Nat.cast_one]
  have htail := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    (n := N) (m := h) p
  change ∑ k ∈ Finset.Icc h N, (N.choose k : ℝ) * ε ^ k * (1 - ε) ^ (N - k) =
    TauCeti.regularizedIncompleteBeta h ((N : ℝ) - h + 1) ε at htail
  rw [← hcast] at htail
  have hunion : Finset.range h ∪ Finset.Icc h N = Finset.range (N + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range h) (Finset.Icc h N) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_range] at hk₁
    rw [Finset.mem_Icc] at hk₂
    omega
  have htotal : scenarioBinomialTail N h ε +
      ∑ k ∈ Finset.Icc h N, (N.choose k : ℝ) * ε ^ k * (1 - ε) ^ (N - k) = 1 := by
    rw [scenarioBinomialTail, ← Finset.sum_union hdisj, hunion, ← scenarioBinomialTail,
      scenarioBinomialTail_eq_one_of_lt (Nat.lt_succ_self N)]
  linarith

/-- For `p : unitInterval` and all `N, h : ℕ`, `scenarioBinomialTail N h p` is the probability mass
assigned by `ProbabilityTheory.binomial N p` to `{i | i < h}`. -/
theorem scenarioBinomialTail_eq_binomial_lt (N h : ℕ) (p : unitInterval) :
    scenarioBinomialTail N h (p : ℝ) = (binomial N p).real {i | i < h} := by
  have hcompl : ({i : ℕ | i < h})ᶜ = {i : ℕ | h ≤ i} := by
    ext i
    simp
  have hprob := measureReal_compl (μ := binomial N p) (s := {i : ℕ | i < h}) .of_discrete
  rw [hcompl, probReal_univ,
    TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta] at hprob
  rcases le_or_gt h N with hhN | hNh
  · have hcast : ((N - h + 1 : ℕ) : ℝ) = (N : ℝ) - h + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hhN, Nat.cast_one]
    rw [scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN
      ⟨unitInterval.nonneg p, unitInterval.le_one p⟩, hcast]
    linarith
  · have hb : (N : ℝ) - h + 1 ≤ 0 := by
      have : (N : ℝ) + 1 ≤ h := by exact_mod_cast hNh
      linarith
    rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos_right hb] at hprob
    rw [scenarioBinomialTail_eq_one_of_lt hNh]
    linarith

/-- For `1 ≤ h ≤ N` and `ε ∈ [0, 1]`, the binomial tail polynomial equals the upper tail mass of
`ProbabilityTheory.betaMeasure h (N - h + 1)` above `ε`. -/
theorem scenarioBinomialTail_eq_betaMeasure_Ioi {N h : ℕ} {ε : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h ε =
      (betaMeasure h (N - h + 1 : ℕ)).real (Ioi ε) := by
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  rw [scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN hε,
    TauCeti.Probability.measureReal_Ioi_betaMeasure ha hb]

/-- Beta upper-tail factorial integral identity: for `1 ≤ h ≤ N` and `ε ∈ [0, 1]`,
`B(N, h, ε) = (N! / ((h - 1)! * (N - h)!)) * ∫ t in ε..1, t ^ (h - 1) * (1 - t) ^ (N - h)`. -/
theorem scenarioBinomialTail_eq_factorial_integral {N h : ℕ} {ε : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h ε =
      (N.factorial : ℝ) / (((h - 1).factorial : ℝ) * ((N - h).factorial : ℝ)) *
        ∫ t in ε..1, t ^ (h - 1) * (1 - t) ^ (N - h) := by
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  have hint : ∫ t in ε..1, t ^ (h - 1) * (1 - t) ^ (N - h) =
      ∫ t in Ioo ε 1, t ^ ((h : ℝ) - 1) * (1 - t) ^ (((N - h + 1 : ℕ) : ℝ) - 1) := by
    rw [intervalIntegral.integral_of_le hε.2, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hexp₁ : (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hh, Nat.cast_one]
    have hexp₂ : ((N - h + 1 : ℕ) : ℝ) - 1 = ((N - h : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hexp₁, hexp₂, Real.rpow_natCast, Real.rpow_natCast]
  rw [hint, TauCeti.integral_Ioo_rpow_one_sub_rpow_tail_eq ha hb hε.1,
    ← scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN hε]
  have hbeta : beta (h : ℝ) ((N - h + 1 : ℕ) : ℝ) =
      (((h - 1).factorial : ℝ) * ((N - h).factorial : ℝ)) / (N.factorial : ℝ) := by
    have h₁ : (h : ℝ) = ((h - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hh, Nat.cast_one, sub_add_cancel]
    have h₂ : ((N - h + 1 : ℕ) : ℝ) = ((N - h : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have h₃ : (h : ℝ) + ((N - h + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
      rw [← Nat.cast_add, show h + (N - h + 1) = N + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [ProbabilityTheory.beta, h₃, Real.Gamma_nat_eq_factorial, h₁, Real.Gamma_nat_eq_factorial,
      h₂, Real.Gamma_nat_eq_factorial]
  have hf₁ : ((h - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₂ : ((N - h).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hbeta]
  field_simp [hf₁, hf₂, hfN]

/-- For `1 ≤ h ≤ N`, the binomial tail polynomial `ε ↦ scenarioBinomialTail N h ε` is strictly
decreasing on `[0, 1]`. -/
theorem strictAntiOn_scenarioBinomialTail {N h : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) :
    StrictAntiOn (scenarioBinomialTail N h) (Icc 0 1) := by
  intro x hx y hy hxy
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  rw [scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN hx,
    scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN hy]
  linarith [TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb hx hy hxy]

/-- For all `N, h : ℕ`, the binomial tail polynomial `ε ↦ scenarioBinomialTail N h ε` is antitone
on `[0, 1]`. -/
theorem antitoneOn_scenarioBinomialTail (N h : ℕ) :
    AntitoneOn (scenarioBinomialTail N h) (Icc 0 1) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · intro x _ y _ _
    simp
  · rcases lt_or_ge N h with hNh | hhN
    · intro x _ y _ _
      simp [scenarioBinomialTail_eq_one_of_lt hNh]
    · exact (strictAntiOn_scenarioBinomialTail (Nat.one_le_iff_ne_zero.mpr hh0) hhN).antitoneOn

end BinomialTail

/-! ### 2. Diagonal and Pascal recurrences, monotonicity, and asymptotic decay -/

section RecurrencesAndDecay

/-- Diagonal recurrence for the binomial tail polynomial: for `j ≤ N` and all `ε : ℝ`,
`B(N + 1, j + 1, ε) = B(N, j, ε) + (N.choose j) * ε ^ j * (1 - ε) ^ (N + 1 - j)`. -/
theorem scenarioBinomialTail_succ_succ {N j : ℕ} (hj : j ≤ N) (ε : ℝ) :
    scenarioBinomialTail (N + 1) (j + 1) ε =
      scenarioBinomialTail N j ε + (N.choose j : ℝ) * ε ^ j * (1 - ε) ^ (N + 1 - j) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj' : j ≤ N := Nat.le_of_succ_le hj
    rw [scenarioBinomialTail_succ_right, ih hj', scenarioBinomialTail_succ_right (N := N),
      Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub hj', Nat.succ_sub_succ_eq_sub,
      pow_succ, pow_succ]
    ring

/-- Pascal step identity for the binomial tail polynomial: for `1 ≤ j`, `j - 1 ≤ N`, and all
`ε : ℝ`, `B(N + 1, j, ε) = B(N, j, ε) - (N.choose (j - 1)) * ε ^ j * (1 - ε) ^ (N + 1 - j)`. -/
theorem scenarioBinomialTail_succ_left {N j : ℕ} (hj : 1 ≤ j) (hjN : j - 1 ≤ N) (ε : ℝ) :
    scenarioBinomialTail (N + 1) j ε =
      scenarioBinomialTail N j ε - (N.choose (j - 1) : ℝ) * ε ^ j * (1 - ε) ^ (N + 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel] at hjN ⊢
  rw [scenarioBinomialTail_succ_succ hjN, scenarioBinomialTail_succ_right (N := N),
    Nat.succ_sub_succ_eq_sub, Nat.succ_sub hjN, pow_succ, pow_succ]
  ring

/-- Single-step antitonicity of `scenarioBinomialTail` in the sample size `N` on `[0, 1]`. -/
theorem scenarioBinomialTail_succ_left_le (N h : ℕ) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail (N + 1) h ε ≤ scenarioBinomialTail N h ε := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
    rcases lt_or_ge N (h - 1) with hNh | hhN
    · rw [scenarioBinomialTail_eq_one_of_lt (N := N) (by omega)]
      exact scenarioBinomialTail_le_one (N + 1) h hε
    · rw [scenarioBinomialTail_succ_left hh hhN]
      have hterm : 0 ≤ (N.choose (h - 1) : ℝ) * ε ^ h * (1 - ε) ^ (N + 1 - h) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε.1 _))
          (pow_nonneg (sub_nonneg.mpr hε.2) _)
      linarith

/-- Antitonicity of `scenarioBinomialTail N h ε` in `N` for `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_anti_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (h : ℕ) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N₂ h ε ≤ scenarioBinomialTail N₁ h ε :=
  antitone_nat_of_succ_le (f := fun N ↦ scenarioBinomialTail N h ε)
    (fun N ↦ scenarioBinomialTail_succ_left_le N h hε) hN

/-- Strict single-step decrease of `scenarioBinomialTail N h ε` in `N` when `1 ≤ h`,
`h - 1 ≤ N`, and `ε ∈ (0, 1)`. -/
theorem scenarioBinomialTail_succ_left_lt {N h : ℕ} {ε : ℝ}
    (hh : 1 ≤ h) (hhN : h - 1 ≤ N) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    scenarioBinomialTail (N + 1) h ε < scenarioBinomialTail N h ε := by
  rw [scenarioBinomialTail_succ_left hh hhN]
  have hchoose : 0 < (N.choose (h - 1) : ℝ) := by exact_mod_cast Nat.choose_pos hhN
  have hpos : 0 < (N.choose (h - 1) : ℝ) * ε ^ h * (1 - ε) ^ (N + 1 - h) :=
    mul_pos (mul_pos hchoose (pow_pos hε.1 _)) (pow_pos (sub_pos.mpr hε.2) _)
  linarith

/-- Monotonicity of `scenarioBinomialTail N h ε` in `h` for `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_mono_right (N : ℕ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h₁ ε ≤ scenarioBinomialTail N h₂ ε :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hh) fun i _ _ ↦
    binomial_term_nonneg N i hε

/-- Strict monotonicity of `scenarioBinomialTail N h ε` in `h` when `h₁ < h₂`, `h₁ ≤ N`, and
`ε ∈ (0, 1)`. -/
theorem scenarioBinomialTail_lt_of_lt_right {N h₁ h₂ : ℕ} {ε : ℝ}
    (hh : h₁ < h₂) (hhN : h₁ ≤ N) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    scenarioBinomialTail N h₁ ε < scenarioBinomialTail N h₂ ε := by
  have hchoose : 0 < (N.choose h₁ : ℝ) := by exact_mod_cast Nat.choose_pos hhN
  have hterm : 0 < (N.choose h₁ : ℝ) * ε ^ h₁ * (1 - ε) ^ (N - h₁) :=
    mul_pos (mul_pos hchoose (pow_pos hε.1 _)) (pow_pos (sub_pos.mpr hε.2) _)
  calc
    scenarioBinomialTail N h₁ ε < scenarioBinomialTail N (h₁ + 1) ε := by
      rw [scenarioBinomialTail_succ_right]
      linarith
    _ ≤ scenarioBinomialTail N h₂ ε :=
      scenarioBinomialTail_mono_right N (Nat.succ_le_of_lt hh) ⟨hε.1.le, hε.2.le⟩

private lemma nat_choose_le_pow (N i : ℕ) : N.choose i ≤ N ^ i := by
  calc
    N.choose i ≤ i.factorial * N.choose i :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos i)
    _ = N.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose N i).symm
    _ ≤ N ^ i := Nat.descFactorial_le_pow N i

/-- Asymptotic decay of the binomial tail polynomial: for fixed `h : ℕ` and `ε ∈ (0, 1]`,
`scenarioBinomialTail N h ε → 0` as `N → ∞`. -/
theorem tendsto_scenarioBinomialTail_atTop (h : ℕ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun N ↦ scenarioBinomialTail N h ε) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop h] with N hN
    exact (scenarioBinomialTail_one_eps_of_le hN).symm
  · induction h with
    | zero =>
      simp
    | succ i ih =>
      simp only [scenarioBinomialTail_succ_right]
      have hq0 : 0 < 1 - ε := sub_pos.mpr hε1
      have hq1 : 1 - ε < 1 := by linarith [hε.1]
      have hbase : Tendsto (fun N : ℕ ↦ (ε ^ i * ((1 - ε) ^ i)⁻¹) * ((N : ℝ) ^ i * (1 - ε) ^ N))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one i hq0.le hq1).const_mul
          (ε ^ i * ((1 - ε) ^ i)⁻¹)
      have hterm : Tendsto (fun N : ℕ ↦ (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i))
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
        · filter_upwards with N
          exact binomial_term_nonneg N i ⟨hε.1.le, hε1.le⟩
        · filter_upwards [eventually_ge_atTop i] with N hNi
          have hpow : (1 - ε) ^ (N - i) = (1 - ε) ^ N * ((1 - ε) ^ i)⁻¹ := by
            have hsplit : (1 - ε) ^ N = (1 - ε) ^ (N - i) * (1 - ε) ^ i := by
              rw [← pow_add, Nat.sub_add_cancel hNi]
            rw [hsplit, mul_inv_cancel_right₀ (pow_ne_zero i hq0.ne')]
          have hchoose : (N.choose i : ℝ) ≤ (N : ℝ) ^ i := by exact_mod_cast nat_choose_le_pow N i
          calc
            (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)
                ≤ (N : ℝ) ^ i * ε ^ i * (1 - ε) ^ (N - i) := by
                  have hεi : 0 ≤ ε ^ i := pow_nonneg hε.1.le _
                  gcongr
            _ = (ε ^ i * ((1 - ε) ^ i)⁻¹) * ((N : ℝ) ^ i * (1 - ε) ^ N) := by
                  rw [hpow]
                  ring
      simpa using ih.add hterm

end RecurrencesAndDecay

/-! ### 3. Minimum scenario sample size and strict complexity growth -/

section MinSampleSize

/-- Minimum scenario sample size `N_min(h, ε, β) = sInf {N : ℕ | B(N, h, ε) ≤ β}`. -/
def minScenarioSampleSize (h : ℕ) (ε β : ℝ) : ℕ :=
  sInf {N : ℕ | scenarioBinomialTail N h ε ≤ β}

/-- Unfolded definition of `PaperLib.Optimization.minScenarioSampleSize`. -/
theorem minScenarioSampleSize_def (h : ℕ) (ε β : ℝ) :
    minScenarioSampleSize h ε β = sInf {N : ℕ | scenarioBinomialTail N h ε ≤ β} := by
  rfl

/-- For `ε ∈ (0, 1]` and `0 < β`, there exists a sample size `N : ℕ` satisfying
`scenarioBinomialTail N h ε ≤ β`. -/
theorem nonempty_scenarioBinomialTail_le (h : ℕ) {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) :
    {N : ℕ | scenarioBinomialTail N h ε ≤ β}.Nonempty := by
  have hev := (tendsto_scenarioBinomialTail_atTop h hε).eventually (Iio_mem_nhds hβ)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨N, le_of_lt hN⟩

/-- At `N* = minScenarioSampleSize h ε β`, the binomial tail bound `B(N*, h, ε) ≤ β` holds whenever
`ε ∈ (0, 1]` and `0 < β`. -/
theorem scenarioBinomialTail_minScenarioSampleSize_le (h : ℕ) {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) :
    scenarioBinomialTail (minScenarioSampleSize h ε β) h ε ≤ β :=
  Nat.sInf_mem (nonempty_scenarioBinomialTail_le h hε hβ)

/-- Any sample size `N` satisfying `scenarioBinomialTail N h ε ≤ β` is at least
`minScenarioSampleSize h ε β`. -/
theorem minScenarioSampleSize_le {h N : ℕ} {ε β : ℝ}
    (hN : scenarioBinomialTail N h ε ≤ β) :
    minScenarioSampleSize h ε β ≤ N :=
  Nat.sInf_le hN

/-- For `ε ∈ (0, 1]`, `0 < β`, and `N ≥ minScenarioSampleSize h ε β`, the binomial tail satisfies
`scenarioBinomialTail N h ε ≤ β`. -/
theorem scenarioBinomialTail_le_of_minScenarioSampleSize_le {h N : ℕ} {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) (hN : minScenarioSampleSize h ε β ≤ N) :
    scenarioBinomialTail N h ε ≤ β :=
  (scenarioBinomialTail_anti_left hN h ⟨hε.1.le, hε.2⟩).trans
    (scenarioBinomialTail_minScenarioSampleSize_le h hε hβ)

/-- Threshold characterization of `minScenarioSampleSize`: for `ε ∈ (0, 1]` and `0 < β`,
`minScenarioSampleSize h ε β ≤ N ↔ scenarioBinomialTail N h ε ≤ β`. -/
theorem minScenarioSampleSize_le_iff {h N : ℕ} {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) :
    minScenarioSampleSize h ε β ≤ N ↔ scenarioBinomialTail N h ε ≤ β :=
  ⟨scenarioBinomialTail_le_of_minScenarioSampleSize_le hε hβ, minScenarioSampleSize_le⟩

/-- Strict complementary characterization: for `ε ∈ (0, 1]` and `0 < β`,
`N < minScenarioSampleSize h ε β ↔ β < scenarioBinomialTail N h ε`. -/
theorem lt_minScenarioSampleSize_iff {h N : ℕ} {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) :
    N < minScenarioSampleSize h ε β ↔ β < scenarioBinomialTail N h ε := by
  rw [← not_le, minScenarioSampleSize_le_iff hε hβ, not_le]

/-- At support threshold `h = 0`, the minimum scenario sample size is `0` whenever `0 ≤ β`. -/
@[simp]
theorem minScenarioSampleSize_zero_left (ε : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    minScenarioSampleSize 0 ε β = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply minScenarioSampleSize_le
  simp [hβ]

/-- Support lower bound on sample size: for `ε ∈ (0, 1]` and `β ∈ (0, 1)`,
`h ≤ minScenarioSampleSize h ε β`. -/
theorem le_minScenarioSampleSize (h : ℕ) {ε β : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    h ≤ minScenarioSampleSize h ε β := by
  by_contra! hlt
  have h1 := scenarioBinomialTail_eq_one_of_lt hlt ε
  have hle := scenarioBinomialTail_minScenarioSampleSize_le h hε hβ.1
  linarith [hβ.2]

/-- At `ε = 1` and `β ∈ [0, 1)`, the minimum scenario sample size equals `h`. -/
@[simp]
theorem minScenarioSampleSize_one_eps (h : ℕ) {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 1) :
    minScenarioSampleSize h 1 β = h := by
  have hh_mem : h ∈ {N : ℕ | scenarioBinomialTail N h 1 ≤ β} := by
    rw [mem_ofPred_eq, scenarioBinomialTail_one_eps_of_le le_rfl]
    exact hβ.1
  apply le_antisymm
  · exact minScenarioSampleSize_le hh_mem
  · by_contra! hlt
    have hmem : scenarioBinomialTail (minScenarioSampleSize h 1 β) h 1 ≤ β :=
      Nat.sInf_mem ⟨h, hh_mem⟩
    rw [scenarioBinomialTail_eq_one_of_lt hlt] at hmem
    linarith [hβ.2]

/-- Strict complexity growth of `minScenarioSampleSize`: for `ε ∈ (0, 1)` and `β ∈ (0, 1)`,
`minScenarioSampleSize j ε β < minScenarioSampleSize (j + 1) ε β`. -/
theorem minScenarioSampleSize_lt_succ (j : ℕ) {ε β : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    minScenarioSampleSize j ε β < minScenarioSampleSize (j + 1) ε β := by
  set M := minScenarioSampleSize (j + 1) ε β
  have hjM : j + 1 ≤ M := le_minScenarioSampleSize (j + 1) ⟨hε.1, hε.2.le⟩ hβ
  have hN : j ≤ M - 1 := by omega
  have hM : (M - 1) + 1 = M := by omega
  have hdiag := scenarioBinomialTail_succ_succ hN ε
  rw [hM] at hdiag
  have hnonneg : 0 ≤ ((M - 1).choose j : ℝ) * ε ^ j * (1 - ε) ^ (M - j) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε.1.le _))
      (pow_nonneg (sub_nonneg.mpr hε.2.le) _)
  have hMle : scenarioBinomialTail M (j + 1) ε ≤ β :=
    scenarioBinomialTail_minScenarioSampleSize_le (j + 1) ⟨hε.1, hε.2.le⟩ hβ.1
  have hprev : scenarioBinomialTail (M - 1) j ε ≤ β := by linarith
  exact (minScenarioSampleSize_le hprev).trans_lt (by omega)

/-- For `ε ∈ (0, 1)` and `β ∈ (0, 1)`, `j ↦ minScenarioSampleSize j ε β` is strictly increasing. -/
theorem strictMono_minScenarioSampleSize {ε β : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    StrictMono (fun j ↦ minScenarioSampleSize j ε β) :=
  strictMono_nat_of_lt_succ fun j ↦ minScenarioSampleSize_lt_succ j hε hβ

/-- Antitonicity of `minScenarioSampleSize` in the violation level `ε` on `(0, 1]` for `0 < β`. -/
theorem minScenarioSampleSize_anti_eps (h : ℕ) {ε₁ ε₂ β : ℝ}
    (hε₁ : ε₁ ∈ Ioc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Ioc (0 : ℝ) 1) (hβ : 0 < β) (hε : ε₁ ≤ ε₂) :
    minScenarioSampleSize h ε₂ β ≤ minScenarioSampleSize h ε₁ β := by
  apply minScenarioSampleSize_le
  exact (antitoneOn_scenarioBinomialTail _ h ⟨hε₁.1.le, hε₁.2⟩ ⟨hε₂.1.le, hε₂.2⟩ hε).trans
    (scenarioBinomialTail_minScenarioSampleSize_le h hε₁ hβ)

/-- `ε ↦ minScenarioSampleSize h ε β` is antitone on `(0, 1]` whenever `0 < β`. -/
theorem antitoneOn_minScenarioSampleSize_eps (h : ℕ) {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun ε ↦ minScenarioSampleSize h ε β) (Ioc 0 1) :=
  fun _ hε₁ _ hε₂ hε ↦ minScenarioSampleSize_anti_eps h hε₁ hε₂ hβ hε

/-- Antitonicity of `minScenarioSampleSize` in the confidence parameter `β` for `ε ∈ (0, 1]` and
`0 < β₁ ≤ β₂`. -/
theorem minScenarioSampleSize_anti_beta (h : ℕ) {ε β₁ β₂ : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    minScenarioSampleSize h ε β₂ ≤ minScenarioSampleSize h ε β₁ :=
  minScenarioSampleSize_le ((scenarioBinomialTail_minScenarioSampleSize_le h hε hβ₁).trans hβ)

end MinSampleSize

/-! ### 4. Exact a-posteriori scenario risk calibration -/

section PosteriorRisk

/-- Exact a-posteriori scenario risk level `ε(N, h, β)` solving `B(N, h, ε) = β` via the inverse
regularized incomplete beta function: `0` at `h = 0`, `1` when `N < h`, and
`TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1) (1 - β)` for `1 ≤ h ≤ N`. -/
def scenarioPosteriorRisk (N h : ℕ) (β : ℝ) : ℝ :=
  if h = 0 then 0
  else if N < h then 1
  else TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1 : ℕ) (1 - β)

/-- Unfolded definition of `PaperLib.Optimization.scenarioPosteriorRisk`. -/
theorem scenarioPosteriorRisk_def (N h : ℕ) (β : ℝ) :
    scenarioPosteriorRisk N h β =
      if h = 0 then 0
      else if N < h then 1
      else TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1 : ℕ) (1 - β) := by
  rfl

/-- At `h = 0`, the calibrated posterior risk is `0`. -/
@[simp]
theorem scenarioPosteriorRisk_zero_right (N : ℕ) (β : ℝ) :
    scenarioPosteriorRisk N 0 β = 0 := by
  simp [scenarioPosteriorRisk]

/-- When `N < h`, the calibrated posterior risk takes the trivial upper bound `1`. -/
@[simp]
theorem scenarioPosteriorRisk_of_lt {N h : ℕ} (hNh : N < h) (β : ℝ) :
    scenarioPosteriorRisk N h β = 1 := by
  have hh : h ≠ 0 := by omega
  simp [scenarioPosteriorRisk, hh, hNh]

/-- On `1 ≤ h ≤ N`, `scenarioPosteriorRisk N h β` equals
`TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1) (1 - β)`. -/
theorem scenarioPosteriorRisk_eq_inverseRegularizedIncompleteBeta {N h : ℕ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (β : ℝ) :
    scenarioPosteriorRisk N h β =
      TauCeti.inverseRegularizedIncompleteBeta h (N - h + 1 : ℕ) (1 - β) := by
  have hh0 : h ≠ 0 := by omega
  have hnotlt : ¬ N < h := not_lt.mpr hhN
  simp [scenarioPosteriorRisk, hh0, hnotlt]

/-- For `1 ≤ h ≤ N` and `β ∈ (0, 1)`, the calibrated posterior risk lies strictly in `(0, 1)`. -/
theorem scenarioPosteriorRisk_mem_Ioo {N h : ℕ} {β : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N h β ∈ Ioo (0 : ℝ) 1 := by
  rw [scenarioPosteriorRisk_eq_inverseRegularizedIncompleteBeta hh hhN]
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  exact TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo ha hb (sub_pos.mpr hβ.2)
    (by linarith [hβ.1])

/-- For all `N, h : ℕ` and `β ∈ (0, 1)`, `scenarioPosteriorRisk N h β` lies in `[0, 1]`. -/
theorem scenarioPosteriorRisk_mem_Icc (N h : ℕ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N h β ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · rcases lt_or_ge N h with hNh | hhN
    · simp [hNh]
    · exact Ioo_subset_Icc_self
        (scenarioPosteriorRisk_mem_Ioo (Nat.one_le_iff_ne_zero.mpr hh0) hhN hβ)

/-- Exact inversion identity: for `1 ≤ h ≤ N` and `β ∈ (0, 1)`,
`scenarioBinomialTail N h (scenarioPosteriorRisk N h β) = β`. -/
@[simp]
theorem scenarioBinomialTail_scenarioPosteriorRisk {N h : ℕ} {β : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioBinomialTail N h (scenarioPosteriorRisk N h β) = β := by
  have hmem := Ioo_subset_Icc_self (scenarioPosteriorRisk_mem_Ioo hh hhN hβ)
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  rw [scenarioBinomialTail_eq_one_sub_regularizedIncompleteBeta hhN hmem,
    scenarioPosteriorRisk_eq_inverseRegularizedIncompleteBeta hh hhN,
    TauCeti.regularizedIncompleteBeta_inverse ha hb (sub_pos.mpr hβ.2) (by linarith [hβ.1])]
  ring

/-- Unique root characterization on `[0, 1]`: for `1 ≤ h ≤ N`, `β ∈ (0, 1)`, and `ε ∈ [0, 1]`,
`scenarioBinomialTail N h ε = β` if and only if `ε = scenarioPosteriorRisk N h β`. -/
theorem scenarioBinomialTail_eq_iff_eq_scenarioPosteriorRisk {N h : ℕ} {ε β : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioBinomialTail N h ε = β ↔ ε = scenarioPosteriorRisk N h β := by
  constructor
  · intro heq
    have hmem := Ioo_subset_Icc_self (scenarioPosteriorRisk_mem_Ioo hh hhN hβ)
    refine (strictAntiOn_scenarioBinomialTail hh hhN).injOn hε hmem ?_
    rw [heq, scenarioBinomialTail_scenarioPosteriorRisk hh hhN hβ]
  · rintro rfl
    exact scenarioBinomialTail_scenarioPosteriorRisk hh hhN hβ

/-- Left-inverse identity: for `1 ≤ h ≤ N` and `ε ∈ (0, 1)`,
`scenarioPosteriorRisk N h (scenarioBinomialTail N h ε) = ε`. -/
@[simp]
theorem scenarioPosteriorRisk_scenarioBinomialTail {N h : ℕ} {ε : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N h (scenarioBinomialTail N h ε) = ε := by
  have hanti := strictAntiOn_scenarioBinomialTail hh hhN
  have hβ0 : 0 < scenarioBinomialTail N h ε := by
    have := hanti ⟨hε.1.le, hε.2.le⟩ ⟨zero_le_one, le_rfl⟩ hε.2
    simpa [hhN] using this
  have hβ1 : scenarioBinomialTail N h ε < 1 := by
    have := hanti ⟨le_rfl, zero_le_one⟩ ⟨hε.1.le, hε.2.le⟩ hε.1
    simpa [hh] using this
  exact ((scenarioBinomialTail_eq_iff_eq_scenarioPosteriorRisk hh hhN ⟨hβ0, hβ1⟩
    ⟨hε.1.le, hε.2.le⟩).mp rfl).symm

/-- Order-reversing calibration equivalence: for `1 ≤ h ≤ N`, `β ∈ (0, 1)`, and `ε ∈ [0, 1]`,
`scenarioPosteriorRisk N h β ≤ ε ↔ scenarioBinomialTail N h ε ≤ β`. -/
theorem scenarioPosteriorRisk_le_iff {N h : ℕ} {ε β : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1) :
    scenarioPosteriorRisk N h β ≤ ε ↔ scenarioBinomialTail N h ε ≤ β := by
  have hmem := Ioo_subset_Icc_self (scenarioPosteriorRisk_mem_Ioo hh hhN hβ)
  nth_rw 2 [← scenarioBinomialTail_scenarioPosteriorRisk hh hhN hβ]
  exact ((strictAntiOn_scenarioBinomialTail hh hhN).le_iff_ge hε hmem).symm

/-- Strict calibration equivalence: for `1 ≤ h ≤ N`, `β ∈ (0, 1)`, and `ε ∈ [0, 1]`,
`ε < scenarioPosteriorRisk N h β ↔ β < scenarioBinomialTail N h ε`. -/
theorem lt_scenarioPosteriorRisk_iff {N h : ℕ} {ε β : ℝ}
    (hh : 1 ≤ h) (hhN : h ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Icc (0 : ℝ) 1) :
    ε < scenarioPosteriorRisk N h β ↔ β < scenarioBinomialTail N h ε := by
  rw [← not_le, scenarioPosteriorRisk_le_iff hh hhN hβ hε, not_le]

/-- Unrestricted-parameter calibration equivalence on `[0, 1)`: for any `N, h : ℕ`, `β ∈ (0, 1)`,
and `ε ∈ [0, 1)`, `scenarioPosteriorRisk N h β ≤ ε ↔ scenarioBinomialTail N h ε ≤ β`. -/
theorem scenarioPosteriorRisk_le_iff_of_mem_Ico (N h : ℕ) {ε β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ico (0 : ℝ) 1) :
    scenarioPosteriorRisk N h β ≤ ε ↔ scenarioBinomialTail N h ε ≤ β := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [hε.1, hβ.1.le]
  · rcases lt_or_ge N h with hNh | hhN
    · simp only [scenarioPosteriorRisk_of_lt hNh, scenarioBinomialTail_eq_one_of_lt hNh]
      exact ⟨fun h1 ↦ absurd h1 (not_le.mpr hε.2), fun h1 ↦ absurd h1 (not_le.mpr hβ.2)⟩
    · exact scenarioPosteriorRisk_le_iff (Nat.one_le_iff_ne_zero.mpr hh0) hhN hβ ⟨hε.1, hε.2.le⟩

/-- Unrestricted-parameter strict calibration equivalence on `[0, 1)`: for any `N, h : ℕ`,
`β ∈ (0, 1)`, and `ε ∈ [0, 1)`,
`ε < scenarioPosteriorRisk N h β ↔ β < scenarioBinomialTail N h ε`. -/
theorem lt_scenarioPosteriorRisk_iff_of_mem_Ico (N h : ℕ) {ε β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hε : ε ∈ Ico (0 : ℝ) 1) :
    ε < scenarioPosteriorRisk N h β ↔ β < scenarioBinomialTail N h ε := by
  rw [← not_le, scenarioPosteriorRisk_le_iff_of_mem_Ico N h hβ hε, not_le]

/-- When an observed compression order `h` satisfies `h ≤ j` at sample size
`N_j = minScenarioSampleSize j ε β` (`ε, β ∈ (0, 1)`), the posterior calibrated risk is at most
`ε`. -/
theorem scenarioPosteriorRisk_minScenarioSampleSize_le_of_le {h j : ℕ} {ε β : ℝ}
    (hhj : h ≤ j) (hε : ε ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk (minScenarioSampleSize j ε β) h β ≤ ε := by
  rw [scenarioPosteriorRisk_le_iff_of_mem_Ico _ h hβ ⟨hε.1.le, hε.2⟩]
  exact (scenarioBinomialTail_mono_right _ hhj ⟨hε.1.le, hε.2.le⟩).trans
    (scenarioBinomialTail_minScenarioSampleSize_le j ⟨hε.1, hε.2.le⟩ hβ.1)

/-- Monotonicity of `scenarioPosteriorRisk N h β` in `h` for `β ∈ (0, 1)`. -/
theorem scenarioPosteriorRisk_mono_right (N : ℕ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N h₁ β ≤ scenarioPosteriorRisk N h₂ β := by
  rcases eq_or_ne h₁ 0 with rfl | hh₁0
  · simpa using (scenarioPosteriorRisk_mem_Icc N h₂ hβ).1
  · rcases lt_or_ge N h₂ with hNh₂ | hh₂N
    · simpa [hNh₂] using (scenarioPosteriorRisk_mem_Icc N h₁ hβ).2
    · have hh₁ : 1 ≤ h₁ := Nat.one_le_iff_ne_zero.mpr hh₁0
      have hh₂ : 1 ≤ h₂ := hh₁.trans hh
      have hr₂ := Ioo_subset_Icc_self (scenarioPosteriorRisk_mem_Ioo hh₂ hh₂N hβ)
      rw [scenarioPosteriorRisk_le_iff hh₁ (hh.trans hh₂N) hβ hr₂]
      exact (scenarioBinomialTail_mono_right N hh hr₂).trans_eq
        (scenarioBinomialTail_scenarioPosteriorRisk hh₂ hh₂N hβ)

/-- Strict monotonicity of `scenarioPosteriorRisk N h β` in `h` when `h₁ < h₂`, `h₁ ≤ N`, and
`β ∈ (0, 1)`. -/
theorem scenarioPosteriorRisk_lt_of_lt_right {N h₁ h₂ : ℕ} {β : ℝ}
    (hh : h₁ < h₂) (hh₁N : h₁ ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N h₁ β < scenarioPosteriorRisk N h₂ β := by
  rcases eq_or_ne h₁ 0 with rfl | hh₁0
  · rw [scenarioPosteriorRisk_zero_right]
    rcases lt_or_ge N h₂ with hNh₂ | hh₂N
    · simp [hNh₂]
    · exact (scenarioPosteriorRisk_mem_Ioo (Nat.succ_le_of_lt hh) hh₂N hβ).1
  · have hh₁ : 1 ≤ h₁ := Nat.one_le_iff_ne_zero.mpr hh₁0
    rcases lt_or_ge N h₂ with hNh₂ | hh₂N
    · rw [scenarioPosteriorRisk_of_lt hNh₂]
      exact (scenarioPosteriorRisk_mem_Ioo hh₁ hh₁N hβ).2
    · have hh₂ : 1 ≤ h₂ := by omega
      have hr₁ := scenarioPosteriorRisk_mem_Ioo hh₁ hh₁N hβ
      rw [lt_scenarioPosteriorRisk_iff hh₂ hh₂N hβ ⟨hr₁.1.le, hr₁.2.le⟩]
      exact (scenarioBinomialTail_scenarioPosteriorRisk hh₁ hh₁N hβ).symm.trans_lt
        (scenarioBinomialTail_lt_of_lt_right hh hh₁N hr₁)

/-- Antitonicity of `scenarioPosteriorRisk N h β` in the sample size `N` for `β ∈ (0, 1)`. -/
theorem scenarioPosteriorRisk_anti_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (h : ℕ) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N₂ h β ≤ scenarioPosteriorRisk N₁ h β := by
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  · rcases lt_or_ge N₁ h with hN₁h | hhN₁
    · simpa [hN₁h] using (scenarioPosteriorRisk_mem_Icc N₂ h hβ).2
    · have hh : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
      have hr₁ := Ioo_subset_Icc_self (scenarioPosteriorRisk_mem_Ioo hh hhN₁ hβ)
      rw [scenarioPosteriorRisk_le_iff hh (hhN₁.trans hN) hβ hr₁]
      exact (scenarioBinomialTail_anti_left hN h hr₁).trans_eq
        (scenarioBinomialTail_scenarioPosteriorRisk hh hhN₁ hβ)

/-- Strict antitonicity of `scenarioPosteriorRisk N h β` in `β` on `(0, 1)` for `1 ≤ h ≤ N`. -/
theorem strictAntiOn_scenarioPosteriorRisk {N h : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) :
    StrictAntiOn (scenarioPosteriorRisk N h) (Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rw [scenarioPosteriorRisk_eq_inverseRegularizedIncompleteBeta hh hhN,
    scenarioPosteriorRisk_eq_inverseRegularizedIncompleteBeta hh hhN]
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  exact TauCeti.strictMonoOn_inverseRegularizedIncompleteBeta ha hb
    ⟨sub_pos.mpr hβ₂.2, by linarith [hβ₂.1]⟩
    ⟨sub_pos.mpr hβ₁.2, by linarith [hβ₁.1]⟩ (by linarith)

/-- Antitonicity of `scenarioPosteriorRisk N h β` in `β` on `(0, 1)` for all `N, h : ℕ`. -/
theorem antitoneOn_scenarioPosteriorRisk (N h : ℕ) :
    AntitoneOn (scenarioPosteriorRisk N h) (Ioo 0 1) := by
  rcases eq_or_ne h 0 with rfl | hh0
  · intro _ _ _ _ _
    simp
  · rcases lt_or_ge N h with hNh | hhN
    · intro _ _ _ _ _
      simp [hNh]
    · exact (strictAntiOn_scenarioPosteriorRisk (Nat.one_le_iff_ne_zero.mpr hh0) hhN).antitoneOn

/-- Closed-form calibration formula at support complexity `h = 1`: for `1 ≤ N` and `β ∈ (0, 1)`,
`scenarioPosteriorRisk N 1 β = 1 - β ^ (1 / (N : ℝ))`. -/
theorem scenarioPosteriorRisk_one_right {N : ℕ} {β : ℝ}
    (hN : 1 ≤ N) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    scenarioPosteriorRisk N 1 β = 1 - β ^ (1 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow_pos : 0 < β ^ (1 / (N : ℝ)) := Real.rpow_pos_of_pos hβ.1 _
  have hpow_lt : β ^ (1 / (N : ℝ)) < 1 := Real.rpow_lt_one hβ.1.le hβ.2 (one_div_pos.mpr hNpos)
  have hx_mem : 1 - β ^ (1 / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  symm
  rw [← scenarioBinomialTail_eq_iff_eq_scenarioPosteriorRisk le_rfl hN hβ hx_mem,
    scenarioBinomialTail_one_right, sub_sub_cancel, ← Real.rpow_natCast,
    ← Real.rpow_mul hβ.1.le, one_div_mul_cancel hNpos.ne', Real.rpow_one]

/-! ### 5. Concrete rational benchmarks -/

/-- Exact rational evaluation `B(4, 2, 1 / 2) = 5 / 16` and `B(3, 2, 1 / 2) = 1 / 2`. -/
theorem scenarioBinomialTail_four_two_half :
    scenarioBinomialTail 4 2 (1 / 2) = 5 / 16 ∧
      scenarioBinomialTail 3 2 (1 / 2) = 1 / 2 := by
  simp only [scenarioBinomialTail, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Concrete complexity-growth benchmark: at `ε = 1 / 2` and `β = 1 / 3`,
`minScenarioSampleSize 1 (1 / 2) (1 / 3) = 2` and `minScenarioSampleSize 2 (1 / 2) (1 / 3) = 4`. -/
theorem minScenarioSampleSize_half_third_benchmarks :
    minScenarioSampleSize 1 (1 / 2) (1 / 3) = 2 ∧
      minScenarioSampleSize 2 (1 / 2) (1 / 3) = 4 := by
  have hε : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  have hβ : (0 : ℝ) < 1 / 3 := by norm_num
  constructor
  · apply le_antisymm
    · apply minScenarioSampleSize_le
      norm_num [scenarioBinomialTail]
    · rw [← Nat.lt_iff_add_one_le, lt_minScenarioSampleSize_iff hε hβ]
      norm_num [scenarioBinomialTail]
  · apply le_antisymm
    · apply minScenarioSampleSize_le
      rw [scenarioBinomialTail_four_two_half.1]
      norm_num
    · rw [← Nat.lt_iff_add_one_le, lt_minScenarioSampleSize_iff hε hβ,
        scenarioBinomialTail_four_two_half.2]
      norm_num

/-- Concrete posterior risk benchmark: `scenarioPosteriorRisk 4 2 (5 / 16) = 1 / 2`. -/
theorem scenarioPosteriorRisk_four_two_five_sixteenths :
    scenarioPosteriorRisk 4 2 (5 / 16) = 1 / 2 := by
  symm
  rw [← scenarioBinomialTail_eq_iff_eq_scenarioPosteriorRisk (by decide) (by decide)
    (by constructor <;> norm_num) (by constructor <;> norm_num)]
  exact scenarioBinomialTail_four_two_half.1

end PosteriorRisk

/-! ### 6. Explicit Chernoff-type sample-complexity bound -/

section ChernoffSampleBound

/-- Explicit upper bound `(2 / ε) * (d + log (1 / β))` on the number of scenarios required for
`scenarioBinomialTail N d ε ≤ β`. -/
@[expose] def scenarioSampleBound (d : ℕ) (ε β : ℝ) : ℝ :=
  (2 / ε) * ((d : ℝ) + Real.log (1 / β))

/-- Unfolded definition of `PaperLib.Optimization.scenarioSampleBound`. -/
theorem scenarioSampleBound_def (d : ℕ) (ε β : ℝ) :
    scenarioSampleBound d ε β = (2 / ε) * ((d : ℝ) + Real.log (1 / β)) :=
  rfl

/-- At `β = 1`, `scenarioSampleBound d ε 1 = (2 / ε) * d`. -/
@[simp]
theorem scenarioSampleBound_one_right (d : ℕ) (ε : ℝ) :
    scenarioSampleBound d ε 1 = (2 / ε) * (d : ℝ) := by
  simp [scenarioSampleBound_def]

/-- Algebraic Chernoff-type upper bound `scenarioBinomialTail N d ε ≤ 2 ^ (d - 1) * (1 - ε / 2) ^ N`
for `1 ≤ d ≤ N` and `ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ (2 : ℝ) ^ (d - 1) * (1 - ε / 2) ^ N := by
  have hsub : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hhalf : 0 ≤ ε / 2 := by linarith
  rw [scenarioBinomialTail_def]
  calc
    ∑ i ∈ Finset.range d, (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)
      ≤ ∑ i ∈ Finset.range d,
          (2 : ℝ) ^ (d - 1) * ((N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hid : i ≤ d - 1 := by rw [Finset.mem_range] at hi; omega
        have h2pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hid
        have heps : ε ^ i ≤ (2 : ℝ) ^ (d - 1) * (ε / 2) ^ i := by
          calc
            ε ^ i = (2 : ℝ) ^ i * (ε / 2) ^ i := by rw [← mul_pow]; ring
            _ ≤ (2 : ℝ) ^ (d - 1) * (ε / 2) ^ i :=
              mul_le_mul_of_nonneg_right h2pow (pow_nonneg hhalf i)
        have hmul := mul_le_mul_of_nonneg_right heps
          (by positivity : 0 ≤ (N.choose i : ℝ) * (1 - ε) ^ (N - i))
        linarith
    _ = (2 : ℝ) ^ (d - 1) *
          ∑ i ∈ Finset.range d, (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i) := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (d - 1) *
          ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (N := ℝ)
          (Finset.range_mono (Nat.le_succ_of_le hdN)) fun i _ _ ↦ by positivity
    _ = (2 : ℝ) ^ (d - 1) * (1 - ε / 2) ^ N := by
        congr 1
        calc
          ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (ε / 2) ^ i * (1 - ε) ^ (N - i)
            = ∑ i ∈ Finset.range (N + 1), (ε / 2) ^ i * (1 - ε) ^ (N - i) * (N.choose i : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (ε / 2 + (1 - ε)) ^ N := (add_pow (ε / 2) (1 - ε) N).symm
          _ = (1 - ε / 2) ^ N := by ring

/-- Exponential Chernoff-type upper bound on `scenarioBinomialTail N d ε` for `1 ≤ d ≤ N` and
`ε ∈ [0, 1]`. -/
theorem scenarioBinomialTail_le_exp
    {N d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hdN : d ≤ N) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    scenarioBinomialTail N d ε ≤ Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2) := by
  refine (scenarioBinomialTail_le_two_pow_mul_one_sub_half_pow hd hdN hε0 hε1).trans ?_
  have hexp1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(ε / 2))
  have hpow : (1 - ε / 2) ^ N ≤ Real.exp (-(N : ℝ) * (ε / 2)) := by
    calc
      (1 - ε / 2) ^ N ≤ (Real.exp (-(ε / 2))) ^ N := pow_le_pow_left₀ (by linarith) hexp1 N
      _ = Real.exp ((N : ℝ) * (-(ε / 2))) := (Real.exp_natCast_mul N (-(ε / 2))).symm
      _ = Real.exp (-(N : ℝ) * (ε / 2)) := by ring_nf
  have h2pow : (2 : ℝ) ^ (d - 1) = Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [h2pow]
  refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Strict sample-complexity bound `scenarioBinomialTail N d ε < β` when `1 ≤ d`,
`ε, β ∈ (0, 1]`, and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_lt_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε < β := by
  have hlogβ_nonneg : 0 ≤ Real.log (1 / β) :=
    Real.log_nonneg (one_le_div hβ0 |>.mpr hβ1)
  have hdN_real : (d : ℝ) ≤ (N : ℝ) := by
    have h2 : (1 : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) + Real.log (1 / β) := by positivity
    calc
      (d : ℝ) ≤ 1 * ((d : ℝ) + Real.log (1 / β)) := by linarith
      _ ≤ (2 / ε) * ((d : ℝ) + Real.log (1 / β)) :=
        mul_le_mul_of_nonneg_right h2 hd_nonneg
      _ ≤ (N : ℝ) := hN
  have hdN : d ≤ N := Nat.cast_le.mp hdN_real
  refine (scenarioBinomialTail_le_exp hd hdN hε0.le hε1).trans_lt ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  have hd_log : ((d - 1 : ℕ) : ℝ) * Real.log 2 < (d : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc
      ((d - 1 : ℕ) : ℝ) * Real.log 2 ≤ ((d - 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 hnonneg
      _ = (d : ℝ) - 1 := by rw [mul_one, hd_sub]
      _ < (d : ℝ) := by linarith
  have hN_half : (d : ℝ) - Real.log β ≤ (N : ℝ) * ε / 2 := by
    rw [scenarioSampleBound_def, one_div, Real.log_inv] at hN
    have hmul := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ ε / 2)
    have hsimp : (2 / ε) * ((d : ℝ) + -Real.log β) * (ε / 2) = (d : ℝ) - Real.log β := by
      field_simp [hε0.ne']
      ring
    linarith
  have hexp_lt : ((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2 < Real.log β := by linarith
  calc
    Real.exp (((d - 1 : ℕ) : ℝ) * Real.log 2 - (N : ℝ) * ε / 2)
      < Real.exp (Real.log β) := Real.exp_lt_exp.mpr hexp_lt
    _ = β := Real.exp_log hβ0

/-- Explicit sample-complexity guarantee `scenarioBinomialTail N d ε ≤ β` whenever `ε, β ∈ (0, 1]`
and `scenarioSampleBound d ε β ≤ N`. -/
theorem scenarioBinomialTail_le_of_scenarioSampleBound_le
    {N d : ℕ} {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hN : scenarioSampleBound d ε β ≤ (N : ℝ)) :
    scenarioBinomialTail N d ε ≤ β := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hβ0.le]
  · exact (scenarioBinomialTail_lt_of_scenarioSampleBound_le hd hε0 hε1 hβ0 hβ1 hN).le

end ChernoffSampleBound

end PaperLib.Optimization

end -- noncomputable section

namespace PaperLib.Optimization

/-! ### 7. Hypergeometric scenario tail, Hockey-stick identity, and binomial limit -/

section HypergeometricTail

open Filter
open scoped Topology

/-- The hypergeometric scenario tail
`∑ i ∈ range d, (k - 1 + i).choose i * (M - k - i).choose (N - i)` governing the finite-pool
violation count on `M` scenarios when sampling `N` scenarios in dimension `d` at threshold `k`. -/
@[expose] def hypergeomScenarioTail (M N d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, (k - 1 + i).choose i * (M - k - i).choose (N - i)

/-- Unfolded definition of `PaperLib.Optimization.hypergeomScenarioTail`. -/
theorem hypergeomScenarioTail_def (M N d k : ℕ) :
    hypergeomScenarioTail M N d k =
      ∑ i ∈ Finset.range d, (k - 1 + i).choose i * (M - k - i).choose (N - i) :=
  rfl

/-- At support threshold `d = 0`, `hypergeomScenarioTail M N 0 k = 0`. -/
@[simp]
theorem hypergeomScenarioTail_zero_right (M N k : ℕ) :
    hypergeomScenarioTail M N 0 k = 0 := by
  simp [hypergeomScenarioTail_def]

/-- One-step downward recurrence of `hypergeomScenarioTail` in the violation threshold `k`. -/
private lemma hypergeomScenarioTail_step_k
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hk : 1 ≤ k) (hkMN : k + N ≤ M) :
    hypergeomScenarioTail M N d k =
      hypergeomScenarioTail M N d (k + 1) +
        (k + d - 1).choose (d - 1) * (M - d - k).choose (N - d) := by
  let u : ℕ → ℕ
    | 0 => 0
    | j + 1 => (k + j).choose j * (M - k - 1 - j).choose (N - 1 - j)
  have h_step : ∀ i ∈ Finset.range d,
      (k - 1 + i).choose i * (M - k - i).choose (N - i) + u i =
        (k + 1 - 1 + i).choose i * (M - (k + 1) - i).choose (N - i) + u (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.add_sub_cancel]
    cases i with
    | zero =>
      simp only [u, Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul]
      have hM : M - k = (M - k - 1) + 1 := by omega
      have hN : N = (N - 1) + 1 := by omega
      have hMk1 : M - (k + 1) = M - k - 1 := by omega
      nth_rw 1 [hM]
      nth_rw 1 [hN]
      rw [Nat.choose_succ_succ', hMk1, ← hN, add_comm]
    | succ j =>
      simp only [u]
      have hk1 : k - 1 + (j + 1) = k + j := by omega
      have hM1 : M - k - (j + 1) = M - k - 1 - j := by omega
      have hN1 : N - (j + 1) = N - 1 - j := by omega
      have hM2 : M - (k + 1) - (j + 1) = M - k - 1 - (j + 1) := by omega
      rw [hk1, hM1, hN1, hM2]
      have hlhs :
          (k + j).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) +
              (k + j).choose j * (M - k - 1 - j).choose (N - 1 - j) =
            (k + (j + 1)).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) := by
        rw [← add_mul, add_comm ((k + j).choose (j + 1)), ← Nat.choose_succ_succ' (k + j) j]
        ring_nf
      have hrhs :
          (k + (j + 1)).choose (j + 1) * (M - k - 1 - (j + 1)).choose (N - 1 - j) +
              (k + (j + 1)).choose (j + 1) * (M - k - 1 - (j + 1)).choose (N - 1 - (j + 1)) =
            (k + (j + 1)).choose (j + 1) * (M - k - 1 - j).choose (N - 1 - j) := by
        rw [← mul_add]
        congr 1
        have hMa : M - k - 1 - j = (M - k - 1 - (j + 1)) + 1 := by omega
        have hNa : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
        rw [hMa]
        nth_rw 2 [hNa]
        rw [Nat.choose_succ_succ', ← hNa, add_comm]
      exact hlhs.trans hrhs.symm
  have hsum := Finset.sum_congr rfl h_step
  simp only [Finset.sum_add_distrib, ← hypergeomScenarioTail_def] at hsum
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Finset.sum_range_succ' u m, Finset.sum_range_succ (fun i ↦ u (i + 1)) m] at hsum
  have hu0 : u 0 = 0 := rfl
  have hud :
      u (m + 1) =
        (k + (m + 1) - 1).choose (m + 1 - 1) * (M - (m + 1) - k).choose (N - (m + 1)) := by
    simp only [u, Nat.add_sub_cancel]
    congr 2 <;> omega
  rw [hu0, add_zero, hud] at hsum
  omega

/-- Hockey-stick / Chu--Vandermonde summation identity expressing `hypergeomScenarioTail M N d k`
as `∑ r ∈ Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d)`. -/
theorem hypergeomScenarioTail_eq_sum_Icc
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k) :
    hypergeomScenarioTail M N d k =
      ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) := by
  suffices ∀ t k : ℕ, 1 ≤ k → M + 1 - N - k ≤ t →
      hypergeomScenarioTail M N d k =
        ∑ r ∈ Finset.Icc k (M - N), (r + d - 1).choose (d - 1) * (M - d - r).choose (N - d) by
    exact this (M + 1 - N - k) k hk le_rfl
  intro t
  induction t with
  | zero =>
    intro k hk _
    have hk_gt : M - N < k := (Nat.sub_lt_iff_lt_add hNM).mpr (by omega)
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hypergeomScenarioTail_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hlt : M - k - i < N - i := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  | succ t ih =>
    intro k hk htk
    rcases lt_or_ge (M - N) k with hk_gt | hk_le
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hypergeomScenarioTail_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hlt : M - k - i < N - i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · have hkMN : k + N ≤ M := by
        have := (Nat.le_sub_iff_add_le hNM).mp hk_le
        omega
      rw [hypergeomScenarioTail_step_k hd hdN hk hkMN,
        ih (k + 1) (by omega) (by omega),
        ← Finset.Ico_add_one_right_eq_Icc k (M - N),
        ← Finset.Ico_add_one_right_eq_Icc (k + 1) (M - N),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k < M - N + 1), add_comm]

/-- Real falling-factorial representation `(r! : ℝ) * (n.choose r : ℝ) = ∏ j ∈ range r, (n - j)`. -/
private lemma factorial_mul_choose_eq_prod_sub (n r : ℕ) :
    (r.factorial : ℝ) * (n.choose r : ℝ) = ∏ j ∈ Finset.range r, ((n : ℝ) - (j : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h := Nat.choose_succ_right_eq n r
    rcases lt_or_ge n r with hnr | hrn
    · have h1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hnr
      have h2 : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
    · have hcast : ((n.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((n.choose r * (n - r) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub hrn] at hcast
      rw [Nat.factorial_succ]
      push_cast
      linear_combination (r.factorial : ℝ) * hcast

/-- Finite-range product limit helper on `ℝ`. -/
private lemma tendsto_prod_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (r : ℕ)
    (hf : ∀ j ∈ Finset.range r, Tendsto (fun M ↦ f j M) atTop (𝓝 (g j))) :
    Tendsto (fun M ↦ ∏ j ∈ Finset.range r, f j M) atTop (𝓝 (∏ j ∈ Finset.range r, g j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.prod_range_succ]
    refine (ih fun j hj ↦ hf j (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))).mul
      (hf r (Finset.mem_range.mpr (Nat.lt_succ_self r)))

/-- Finite-range sum limit helper on `ℝ`. -/
private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (d : ℕ)
    (hf : ∀ i ∈ Finset.range d, Tendsto (fun M ↦ f i M) atTop (𝓝 (g i))) :
    Tendsto (fun M ↦ ∑ i ∈ Finset.range d, f i M) atTop (𝓝 (∑ i ∈ Finset.range d, g i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.sum_range_succ]
    refine (ih fun i hi ↦ hf i (Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))).add
      (hf d (Finset.mem_range.mpr (Nat.lt_succ_self d)))

/-- Normalized polynomial limit `(n M).choose r / M ^ r → c ^ r / r!` whenever `n M / M → c`. -/
private lemma tendsto_choose_div_pow
    {n : ℕ → ℕ} {c : ℝ} (r : ℕ)
    (hn : Tendsto (fun M ↦ (n M : ℝ) / (M : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun M ↦ ((n M).choose r : ℝ) / (M : ℝ) ^ r) atTop
      (𝓝 (c ^ r / (r.factorial : ℝ))) := by
  have hprod :
      Tendsto (fun M : ℕ ↦ (∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ))) /
          (r.factorial : ℝ))
        atTop (𝓝 ((∏ _j ∈ Finset.range r, (c - 0)) / (r.factorial : ℝ))) := by
    refine Tendsto.div_const ?_ _
    refine tendsto_prod_range r fun j _ ↦ hn.sub ?_
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simp only [sub_zero, Finset.prod_const, Finset.card_range] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hfac0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hprod_eq :
      ∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ)) =
        (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / (M : ℝ) ^ r := by
    calc
      ∏ j ∈ Finset.range r, ((n M : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ))
        = ∏ j ∈ Finset.range r, (((n M : ℝ) - (j : ℝ)) / (M : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [sub_div]
      _ = (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / ∏ _j ∈ Finset.range r, (M : ℝ) :=
          Finset.prod_div_distrib _ _
      _ = (∏ j ∈ Finset.range r, ((n M : ℝ) - (j : ℝ))) / (M : ℝ) ^ r := by
          simp
  rw [hprod_eq, ← factorial_mul_choose_eq_prod_sub]
  field_simp [hM0, hfac0]

/-- Limit `(M - k M - i : ℕ) / M → 1 - ε` under truncated natural subtraction when `ε ≤ 1`. -/
private lemma tendsto_natSub_div_atTop
    {k : ℕ → ℕ} {ε : ℝ} (hε1 : ε ≤ 1) (i : ℕ)
    (hk_lim : Tendsto (fun M ↦ (k M : ℝ) / (M : ℝ)) atTop (𝓝 ε)) :
    Tendsto (fun M : ℕ ↦ ((M - k M - i : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 (1 - ε)) := by
  have h_in : Tendsto (fun M : ℕ ↦ 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ))
      atTop (𝓝 (1 - ε - 0)) :=
    (tendsto_const_nhds.sub hk_lim).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h_in
  have h_max := h_in.max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left (sub_nonneg.mpr hε1)] at h_max
  refine h_max.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  rcases le_or_gt (k M + i) M with hle | hgt
  · have hcast : ((M - k M - i : ℕ) : ℝ) = (M : ℝ) - (k M : ℝ) - (i : ℝ) := by
      rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add]; ring
    have hdiv : ((M : ℝ) - (k M : ℝ) - (i : ℝ)) / (M : ℝ) =
        1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) := by field_simp [hM_ne]
    have hnonneg : 0 ≤ 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) := by
      rw [← hdiv, ← hcast]; exact div_nonneg (Nat.cast_nonneg _) hM_pos.le
    rw [hcast, hdiv, max_eq_left hnonneg]
  · have hzero : M - k M - i = 0 := by omega
    have hneg : 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) ≤ 0 := by
      have hlt_real : (M : ℝ) < (k M : ℝ) + (i : ℝ) := by exact_mod_cast hgt
      have hdiv : 1 - (k M : ℝ) / (M : ℝ) - (i : ℝ) / (M : ℝ) =
          ((M : ℝ) - ((k M : ℝ) + (i : ℝ))) / (M : ℝ) := by field_simp [hM_ne]; ring
      rw [hdiv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
    simp [hzero, max_eq_right hneg]

/-- Asymptotic convergence `hypergeomScenarioTail M N d (k M) / M.choose N →
scenarioBinomialTail N d ε` as `M → ∞` whenever `1 ≤ k M ≤ M` eventually and
`k M / M → ε ∈ [0, 1]`. -/
theorem tendsto_hypergeomScenarioTail_div_choose
    {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {k : ℕ → ℕ} (hk1 : ∀ᶠ M in Filter.atTop, 1 ≤ k M ∧ k M ≤ M)
    (hk_lim : Filter.Tendsto (fun M ↦ (k M : ℝ) / (M : ℝ)) Filter.atTop (𝓝 ε)) :
    Filter.Tendsto
      (fun M ↦ (hypergeomScenarioTail M N d (k M) : ℝ) / (M.choose N : ℝ))
      Filter.atTop (𝓝 (scenarioBinomialTail N d ε)) := by
  have hM_lim : Tendsto (fun M : ℕ ↦ (M.choose N : ℝ) / (M : ℝ) ^ N) atTop
      (𝓝 (1 / (N.factorial : ℝ))) := by
    simpa only [one_pow] using tendsto_choose_div_pow N
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (by
        filter_upwards [eventually_gt_atTop 0] with M hM
        exact (div_self (Nat.cast_ne_zero.mpr hM.ne')).symm))
  have hNfac_ne : (1 : ℝ) / (N.factorial : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  have hterm : ∀ i ∈ Finset.range d,
      Tendsto (fun M : ℕ ↦
        (((k M - 1 + i).choose i : ℝ) * ((M - k M - i).choose (N - i) : ℝ)) /
          (M.choose N : ℝ))
        atTop (𝓝 ((N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i))) := by
    intro i hi
    have hiN : i ≤ N := le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hdN)
    have ha : Tendsto (fun M : ℕ ↦ ((k M - 1 + i : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 ε) := by
      have h_in : Tendsto (fun M : ℕ ↦ (k M : ℝ) / (M : ℝ) - 1 / (M : ℝ))
          atTop (𝓝 (ε - 0)) :=
        hk_lim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h_in
      have h_max := (h_in.max (tendsto_const_nhds (x := (0 : ℝ)))).add
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [max_eq_left hε0, add_zero] at h_max
      refine h_max.congr' ?_
      filter_upwards [hk1, eventually_gt_atTop 0] with M hM1 hM0
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM0
      have hnonneg : 0 ≤ (k M : ℝ) / (M : ℝ) - 1 / (M : ℝ) := by
        rw [← sub_div]
        exact div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hM1.1)) hM_pos.le
      rw [max_eq_left hnonneg, Nat.cast_add, Nat.cast_sub hM1.1, Nat.cast_one]
      field_simp [hM_pos.ne']
    have hb := tendsto_natSub_div_atTop hε1 i hk_lim
    have h_quot := ((tendsto_choose_div_pow i ha).mul (tendsto_choose_div_pow (N - i) hb)).div
      hM_lim hNfac_ne
    have h_target :
        (ε ^ i / (i.factorial : ℝ) * ((1 - ε) ^ (N - i) / ((N - i).factorial : ℝ))) /
            (1 / (N.factorial : ℝ)) =
          (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
      have hi_fac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hNi_fac : ((N - i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))
      have hN_fac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hchoose : (N.choose i : ℝ) * (i.factorial : ℝ) * ((N - i).factorial : ℝ) =
          (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hiN
      field_simp [hi_fac, hNi_fac, hN_fac]
      linear_combination ε ^ i * (1 - ε) ^ (N - i) * hchoose.symm
    rw [h_target] at h_quot
    refine h_quot.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM0
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
    have hpow_eq : (M : ℝ) ^ i * (M : ℝ) ^ (N - i) = (M : ℝ) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hiN]
    change (((k M - 1 + i).choose i : ℝ) / (M : ℝ) ^ i *
        (((M - k M - i).choose (N - i) : ℝ) / (M : ℝ) ^ (N - i))) /
        ((M.choose N : ℝ) / (M : ℝ) ^ N) = _
    rw [div_mul_div_comm, hpow_eq]
    exact div_div_div_cancel_right₀ (pow_ne_zero N hM_ne) _ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [scenarioBinomialTail_def]
  refine (tendsto_sum_range (m + 1) hterm).congr fun M ↦ ?_
  simp only [hypergeomScenarioTail_def, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]

end HypergeometricTail

end PaperLib.Optimization


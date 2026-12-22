module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial

/-!
# Continuous-Time Markov Branching Process Rates, Infinitesimal PGF, and Extinction Root

This module develops the foundational analytical theory of continuous-time monotype Markov
branching process (MBP) intensity sequences $a = (a_j)_{j \in \mathbb{N}}$, their infinitesimal
generating functions $f(s) = \sum_{j = 0}^\infty a_j s^j$, criticality classification via the
infinitesimal mean $\mu = f'(1) = \sum_{j = 0}^\infty j a_j$, the extinction probability root
$q = \inf \{s \in (0, 1] : f(s) = 0\}$, the exponential decay base $\beta = e^{f'(q)}$, and the
Harris–Sevastyanov scaled infinitesimal generating function $\widehat{f}(s) = f(q s) / q$.

## Main declarations

- `ProbabilityTheory.IsMarkovBranchingRates`, `ProbabilityTheory.HasFiniteBranchingMean`,
  `ProbabilityTheory.branchingMean`, `ProbabilityTheory.IsSubcriticalMBP`,
  `ProbabilityTheory.IsCriticalMBP`, `ProbabilityTheory.IsSupercriticalMBP`.
- `ProbabilityTheory.mbpInfinitesimalPGF`, `ProbabilityTheory.mbpInfinitesimalPGFDeriv`,
  `ProbabilityTheory.mbpInfinitesimalPGFDeriv2`,
  `ProbabilityTheory.hasDerivAt_mbpInfinitesimalPGF`,
  `ProbabilityTheory.hasDerivAt_mbpInfinitesimalPGFDeriv`,
  `ProbabilityTheory.strictConvexOn_mbpInfinitesimalPGF`,
  `ProbabilityTheory.hasDerivWithinAt_mbpInfinitesimalPGF_Icc`,
  `ProbabilityTheory.abs_mbpInfinitesimalPGF_sub_le`,
  `ProbabilityTheory.exists_lipschitz_mbpInfinitesimalPGF_Icc`.
- `ProbabilityTheory.mbpExtinctionProb`, `ProbabilityTheory.mbpDecayBase`,
  `ProbabilityTheory.mbpScaledInfinitesimalPGF`, `ProbabilityTheory.isLeast_mbpExtinctionProb`,
  `ProbabilityTheory.mbpExtinctionProb_eq_one_iff`,
  `ProbabilityTheory.mbpExtinctionProb_lt_one_iff`, `ProbabilityTheory.mbpDecayBase_lt_one_iff`,
  `ProbabilityTheory.neg_mbpInfinitesimalPGFDeriv_mul_sub_le_mbpInfinitesimalPGF`,
  `ProbabilityTheory.mbpInfinitesimalPGF_le_div_mbpExtinctionProb_mul_sub`,
  `ProbabilityTheory.neg_log_mbpDecayBase_mul_one_sub_le_mbpScaledInfinitesimalPGF`,
  `ProbabilityTheory.mbpScaledInfinitesimalPGF_le_div_mbpExtinctionProb_mul_one_sub`.
- `ProbabilityTheory.binaryMBPRates`, `ProbabilityTheory.mbpExtinctionProb_binaryMBPRates`,
  `ProbabilityTheory.powerLawCriticalMBPRates`,
  `ProbabilityTheory.isCriticalMBP_powerLawCriticalMBPRates`,
  `ProbabilityTheory.mbpInfinitesimalPGF_powerLawCriticalMBPRates`,
  `ProbabilityTheory.tendsto_mbpInfinitesimalPGFDeriv2_powerLawCriticalMBPRates_atTop`.

## References

* Azam Imomov, *On conditioned limit structure of the Markov branching process without finite
  second moment*, arXiv:2201.01941 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace ProbabilityTheory

/-! ### 1. Rate predicates and criticality regimes -/

section RatesAndCriticality

/-- Intensity sequence $(a_j)_{j \in \mathbb{N}}$ of a non-trivial continuous-time Markov branching
process: $a_0 > 0$, $a_j \ge 0$ for $j \ne 1$, summable with $\sum_{j=0}^\infty a_j = 0$, and
$a_0 < -a_1$. -/
@[expose] def IsMarkovBranchingRates (a : ℕ → ℝ) : Prop :=
  0 < a 0 ∧ (∀ j ≠ 1, 0 ≤ a j) ∧ Summable a ∧ (∑' j : ℕ, a j = 0) ∧ a 0 < -a 1

/-- Definitional unfolding of `ProbabilityTheory.IsMarkovBranchingRates`. -/
theorem isMarkovBranchingRates_def (a : ℕ → ℝ) :
    IsMarkovBranchingRates a =
      (0 < a 0 ∧ (∀ j ≠ 1, 0 ≤ a j) ∧ Summable a ∧ (∑' j : ℕ, a j = 0) ∧ a 0 < -a 1) := rfl

/-- Characterization of `ProbabilityTheory.IsMarkovBranchingRates`. -/
theorem isMarkovBranchingRates_iff (a : ℕ → ℝ) :
    IsMarkovBranchingRates a ↔
      0 < a 0 ∧ (∀ j ≠ 1, 0 ≤ a j) ∧ Summable a ∧ (∑' j : ℕ, a j = 0) ∧ a 0 < -a 1 := Iff.rfl

namespace IsMarkovBranchingRates

/-- Strict positivity of the per-particle death intensity $a_0 > 0$. -/
theorem a_zero_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : 0 < a 0 := ha.1

/-- Nonnegativity of off-diagonal transformation intensities $a_j \ge 0$ for $j \ne 1$. -/
theorem nonneg_of_ne_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {j : ℕ} (hj : j ≠ 1) :
    0 ≤ a j := ha.2.1 j hj

/-- Summability of $(a_j)_{j \in \mathbb{N}}$. -/
theorem summable {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : Summable a := ha.2.2.1

/-- Zero-sum conservation identity $\sum_{j = 0}^\infty a_j = 0$. -/
theorem tsum_eq_zero {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : ∑' j : ℕ, a j = 0 := ha.2.2.2.1

/-- Strict dominance $a_0 < -a_1$. -/
theorem a_zero_lt_neg_a_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : a 0 < -a 1 := ha.2.2.2.2

/-- Strict positivity of the total exit intensity $-a_1 > 0$. -/
theorem neg_a_one_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : 0 < -a 1 :=
  ha.a_zero_pos.trans ha.a_zero_lt_neg_a_one

/-- Strict negativity of the diagonal intensity $a_1 < 0$. -/
theorem a_one_lt_zero {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : a 1 < 0 :=
  neg_pos.mp ha.neg_a_one_pos

/-- Absolute summability $\sum_{j = 0}^\infty |a_j| < \infty$. -/
theorem summable_abs {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : Summable (fun j : ℕ ↦ |a j|) :=
  ha.summable.abs

/-- Off-diagonal intensity balance $\sum_{j \ne 1} a_j = -a_1$. -/
theorem tsum_ite_ne_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    (∑' j : ℕ, if j = 1 then 0 else a j) = -a 1 := by
  have hfin : Summable (fun j : ℕ ↦ if j = 1 then a 1 else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by
      simp only [Finset.mem_singleton] at hj; simp [hj]
  have heq : (fun j : ℕ ↦ if j = 1 then 0 else a j) =
      fun j : ℕ ↦ a j - if j = 1 then a 1 else 0 := by
    ext j; by_cases hj : j = 1 <;> simp [hj]
  rw [heq, ha.summable.tsum_sub hfin, ha.tsum_eq_zero, tsum_ite_eq]; ring

/-- Existence of a strictly positive branching intensity $a_m > 0$ with $m \ge 2$. -/
theorem exists_ge_two_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) : ∃ m ≥ 2, 0 < a m := by
  by_contra! hle
  have hzero : ∀ m ≥ 2, a m = 0 := fun m hm ↦
    le_antisymm (hle m hm) (ha.nonneg_of_ne_one (by omega))
  have htsum : (∑' j : ℕ, if j = 1 then 0 else a j) = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj0; by_cases hj1 : j = 1
      · simp [hj1]
      · simp [hj1, hzero j (by omega)]
  exact ha.a_zero_lt_neg_a_one.ne (htsum ▸ ha.tsum_ite_ne_one)

end IsMarkovBranchingRates

/-- Predicate asserting `IsMarkovBranchingRates a` and $\sum_{j = 0}^\infty |j a_j| < \infty$. -/
@[expose] def HasFiniteBranchingMean (a : ℕ → ℝ) : Prop :=
  IsMarkovBranchingRates a ∧ Summable (fun j : ℕ ↦ (j : ℝ) * a j)

/-- Definitional unfolding of `ProbabilityTheory.HasFiniteBranchingMean`. -/
theorem hasFiniteBranchingMean_def (a : ℕ → ℝ) :
    HasFiniteBranchingMean a =
      (IsMarkovBranchingRates a ∧ Summable (fun j : ℕ ↦ (j : ℝ) * a j)) := rfl

/-- Characterization of `ProbabilityTheory.HasFiniteBranchingMean`. -/
@[grind =]
theorem hasFiniteBranchingMean_iff (a : ℕ → ℝ) :
    HasFiniteBranchingMean a ↔
      IsMarkovBranchingRates a ∧ Summable (fun j : ℕ ↦ (j : ℝ) * a j) := Iff.rfl

namespace HasFiniteBranchingMean
/-- Underlying `IsMarkovBranchingRates` of a finite-mean branching rate sequence. -/
theorem isMarkovBranchingRates {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    IsMarkovBranchingRates a := ha.1

/-- Summability of $(j a_j)_{j \in \mathbb{N}}$. -/
theorem summable_mul {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    Summable (fun j : ℕ ↦ (j : ℝ) * a j) := ha.2

/-- Absolute summability $\sum_{j = 0}^\infty |j a_j| < \infty$. -/
theorem summable_abs_mul {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    Summable (fun j : ℕ ↦ |(j : ℝ) * a j|) := ha.2.abs
end HasFiniteBranchingMean

/-- Infinitesimal net offspring mean $\mu = \sum_{j = 0}^\infty j a_j$. -/
noncomputable def branchingMean (a : ℕ → ℝ) : ℝ := ∑' j : ℕ, (j : ℝ) * a j

/-- Definitional unfolding of `ProbabilityTheory.branchingMean`. -/
theorem branchingMean_def (a : ℕ → ℝ) : branchingMean a = ∑' j : ℕ, (j : ℝ) * a j := by rfl

/-- Subcritical Markov branching intensity regime ($\mathrm{branchingMean}(a) < 0$). -/
@[expose] def IsSubcriticalMBP (a : ℕ → ℝ) : Prop := HasFiniteBranchingMean a ∧ branchingMean a < 0

/-- Definitional unfolding of `ProbabilityTheory.IsSubcriticalMBP`. -/
theorem isSubcriticalMBP_def (a : ℕ → ℝ) :
    IsSubcriticalMBP a = (HasFiniteBranchingMean a ∧ branchingMean a < 0) := rfl

/-- Characterization of `ProbabilityTheory.IsSubcriticalMBP`. -/
@[grind =]
theorem isSubcriticalMBP_iff (a : ℕ → ℝ) :
    IsSubcriticalMBP a ↔ HasFiniteBranchingMean a ∧ branchingMean a < 0 := Iff.rfl

/-- Underlying `HasFiniteBranchingMean` of a subcritical MBP rate sequence. -/
theorem IsSubcriticalMBP.hasFiniteBranchingMean {a : ℕ → ℝ} (ha : IsSubcriticalMBP a) :
    HasFiniteBranchingMean a := ha.1

/-- Strict negativity of `branchingMean` in the subcritical regime. -/
theorem IsSubcriticalMBP.branchingMean_lt_zero {a : ℕ → ℝ} (ha : IsSubcriticalMBP a) :
    branchingMean a < 0 := ha.2

/-- Critical Markov branching intensity regime ($\mathrm{branchingMean}(a) = 0$). -/
@[expose] def IsCriticalMBP (a : ℕ → ℝ) : Prop := HasFiniteBranchingMean a ∧ branchingMean a = 0

/-- Definitional unfolding of `ProbabilityTheory.IsCriticalMBP`. -/
theorem isCriticalMBP_def (a : ℕ → ℝ) :
    IsCriticalMBP a = (HasFiniteBranchingMean a ∧ branchingMean a = 0) := rfl

/-- Characterization of `ProbabilityTheory.IsCriticalMBP`. -/
@[grind =]
theorem isCriticalMBP_iff (a : ℕ → ℝ) :
    IsCriticalMBP a ↔ HasFiniteBranchingMean a ∧ branchingMean a = 0 := Iff.rfl

/-- Underlying `HasFiniteBranchingMean` of a critical MBP rate sequence. -/
theorem IsCriticalMBP.hasFiniteBranchingMean {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    HasFiniteBranchingMean a := ha.1

/-- Vanishing of `branchingMean` in the critical regime. -/
theorem IsCriticalMBP.branchingMean_eq_zero {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    branchingMean a = 0 := ha.2

/-- Supercritical Markov branching intensity regime ($0 < \mathrm{branchingMean}(a)$). -/
@[expose] def IsSupercriticalMBP (a : ℕ → ℝ) : Prop :=
  HasFiniteBranchingMean a ∧ 0 < branchingMean a

/-- Definitional unfolding of `ProbabilityTheory.IsSupercriticalMBP`. -/
theorem isSupercriticalMBP_def (a : ℕ → ℝ) :
    IsSupercriticalMBP a = (HasFiniteBranchingMean a ∧ 0 < branchingMean a) := rfl

/-- Characterization of `ProbabilityTheory.IsSupercriticalMBP`. -/
@[grind =]
theorem isSupercriticalMBP_iff (a : ℕ → ℝ) :
    IsSupercriticalMBP a ↔ HasFiniteBranchingMean a ∧ 0 < branchingMean a := Iff.rfl

/-- Underlying `HasFiniteBranchingMean` of a supercritical MBP rate sequence. -/
theorem IsSupercriticalMBP.hasFiniteBranchingMean {a : ℕ → ℝ} (ha : IsSupercriticalMBP a) :
    HasFiniteBranchingMean a := ha.1

/-- Strict positivity of `branchingMean` in the supercritical regime. -/
theorem IsSupercriticalMBP.branchingMean_pos {a : ℕ → ℝ} (ha : IsSupercriticalMBP a) :
    0 < branchingMean a := ha.2

end RatesAndCriticality

/-! ### 2. Infinitesimal PGF, derivatives, strict convexity, and regularity -/

section InfinitesimalPGF

/-- Infinitesimal generating function $f(s) = \sum_{j = 0}^\infty a_j s^j$. -/
@[expose] noncomputable def mbpInfinitesimalPGF (a : ℕ → ℝ) (s : ℝ) : ℝ := ∑' j : ℕ, a j * s ^ j

/-- Definitional unfolding of `ProbabilityTheory.mbpInfinitesimalPGF`. -/
theorem mbpInfinitesimalPGF_def (a : ℕ → ℝ) :
    mbpInfinitesimalPGF a = fun s ↦ ∑' j : ℕ, a j * s ^ j := by rfl

@[grind =]
theorem mbpInfinitesimalPGF_apply (a : ℕ → ℝ) (s : ℝ) :
    mbpInfinitesimalPGF a s = ∑' j : ℕ, a j * s ^ j := by rfl

/-- Formal first-derivative power series $f'(s) = \sum_{j = 0}^\infty j a_j s^{j - 1}$. -/
noncomputable def mbpInfinitesimalPGFDeriv (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * a j * s ^ (j - 1)

/-- Definitional unfolding of `ProbabilityTheory.mbpInfinitesimalPGFDeriv`. -/
theorem mbpInfinitesimalPGFDeriv_def (a : ℕ → ℝ) :
    mbpInfinitesimalPGFDeriv a = fun s ↦ ∑' j : ℕ, (j : ℝ) * a j * s ^ (j - 1) := by rfl

@[grind =]
theorem mbpInfinitesimalPGFDeriv_apply (a : ℕ → ℝ) (s : ℝ) :
    mbpInfinitesimalPGFDeriv a s = ∑' j : ℕ, (j : ℝ) * a j * s ^ (j - 1) := by rfl

/-- Formal second-derivative power series $f''(s) = \sum_{j = 0}^\infty j (j - 1) a_j s^{j - 2}$. -/
noncomputable def mbpInfinitesimalPGFDeriv2 (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * a j * s ^ (j - 2)

/-- Definitional unfolding of `ProbabilityTheory.mbpInfinitesimalPGFDeriv2`. -/
theorem mbpInfinitesimalPGFDeriv2_def (a : ℕ → ℝ) :
    mbpInfinitesimalPGFDeriv2 a =
      fun s ↦ ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * a j * s ^ (j - 2) := by rfl

@[grind =]
theorem mbpInfinitesimalPGFDeriv2_apply (a : ℕ → ℝ) (s : ℝ) :
    mbpInfinitesimalPGFDeriv2 a s =
      ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * a j * s ^ (j - 2) := by rfl

/-- At $s = 0$, `mbpInfinitesimalPGF a 0` evaluates to $a_0$. -/
@[simp, grind =]
theorem mbpInfinitesimalPGF_zero (a : ℕ → ℝ) : mbpInfinitesimalPGF a 0 = a 0 := by
  rw [mbpInfinitesimalPGF_apply, tsum_eq_single 0]
  · simp
  · intro j hj; simp [zero_pow hj]

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGF a 1 = 0`. -/
theorem mbpInfinitesimalPGF_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    mbpInfinitesimalPGF a 1 = 0 := by
  simpa [mbpInfinitesimalPGF_apply] using ha.tsum_eq_zero

/-- At $s = 0$, `mbpInfinitesimalPGFDeriv a 0` evaluates to $a_1$. -/
@[simp, grind =]
theorem mbpInfinitesimalPGFDeriv_zero (a : ℕ → ℝ) : mbpInfinitesimalPGFDeriv a 0 = a 1 := by
  rw [mbpInfinitesimalPGFDeriv_apply, tsum_eq_single 1]
  · simp
  · intro j hj1
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp [zero_pow (by omega : j - 1 ≠ 0)]

/-- At $s = 0$, `mbpInfinitesimalPGFDeriv2 a 0` evaluates to $2 a_2$. -/
@[simp, grind =]
theorem mbpInfinitesimalPGFDeriv2_zero (a : ℕ → ℝ) :
    mbpInfinitesimalPGFDeriv2 a 0 = 2 * a 2 := by
  rw [mbpInfinitesimalPGFDeriv2_apply, tsum_eq_single 2]
  · norm_num
  · intro j hj2
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rcases eq_or_ne j 1 with rfl | hj1
      · simp
      · simp [zero_pow (by omega : j - 2 ≠ 0)]

/-- Under `HasFiniteBranchingMean a`, `mbpInfinitesimalPGFDeriv a 1 = branchingMean a`. -/
theorem mbpInfinitesimalPGFDeriv_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpInfinitesimalPGFDeriv a 1 = branchingMean a := by
  have hsum : HasSum (fun j : ℕ ↦ (j : ℝ) * a j * (1 : ℝ) ^ (j - 1)) (branchingMean a) := by
    simpa [branchingMean_def] using ha.summable_mul.hasSum
  exact hsum.tsum_eq

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGF a s` is summable for $|s| \le 1$. -/
theorem summable_mbpInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun j : ℕ ↦ a j * s ^ j) := by
  refine Summable.of_norm_bounded ha.summable_abs fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGF a` is continuous on $[-1, 1]$. -/
theorem continuousOn_mbpInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    ContinuousOn (mbpInfinitesimalPGF a) (Icc (-1 : ℝ) 1) := by
  rw [mbpInfinitesimalPGF_def]
  refine continuousOn_tsum (fun j ↦ (continuous_const.mul (continuous_pow j)).continuousOn)
    ha.summable_abs fun j s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hs))

private lemma exists_radius_between {s : ℝ} (hs : |s| < 1) :
    ∃ r : ℝ, 0 < r ∧ ‖r‖ < 1 ∧ s ∈ Ioo (-r) r := by
  refine ⟨(|s| + 1) / 2, by positivity, ?_, abs_lt.mp (by linarith)⟩
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith

private lemma norm_derivTerm_le {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {r t : ℝ} (hr0 : 0 < r) (ht : |t| ≤ r) (j : ℕ) :
    ‖(j : ℝ) * a j * t ^ (j - 1)‖ ≤
      ((∑' k : ℕ, |a k|) * r⁻¹) * ((j : ℝ) ^ 1 * r ^ j) := by
  have haj : |a j| ≤ ∑' k : ℕ, |a k| := ha.summable_abs.le_tsum j fun _ _ ↦ abs_nonneg _
  have hC : 0 ≤ ∑' k : ℕ, |a k| := tsum_nonneg fun _ ↦ abs_nonneg _
  rcases j with _ | m
  · simp
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_pow,
      Nat.add_sub_cancel, pow_one]
    have hpow : |t| ^ m ≤ r⁻¹ * r ^ (m + 1) := by
      have h2 : r⁻¹ * r ^ (m + 1) = r ^ m := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      rw [h2]; exact pow_le_pow_left₀ (abs_nonneg _) ht m
    calc ((m + 1 : ℕ) : ℝ) * |a (m + 1)| * |t| ^ m
        ≤ ((m + 1 : ℕ) : ℝ) * (∑' k : ℕ, |a k|) * (r⁻¹ * r ^ (m + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left haj (Nat.cast_nonneg _)) hpow
            (pow_nonneg (abs_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) hC)
      _ = ((∑' k : ℕ, |a k|) * r⁻¹) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := by ring

private lemma norm_deriv2Term_le {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {r t : ℝ} (hr0 : 0 < r) (ht : |t| ≤ r) (j : ℕ) :
    ‖(j : ℝ) * ((j : ℝ) - 1) * a j * t ^ (j - 2)‖ ≤
      ((∑' k : ℕ, |a k|) * (r ^ 2)⁻¹) * ((j : ℝ) ^ 2 * r ^ j) := by
  have haj : |a j| ≤ ∑' k : ℕ, |a k| := ha.summable_abs.le_tsum j fun _ _ ↦ abs_nonneg _
  have hC : 0 ≤ ∑' k : ℕ, |a k| := tsum_nonneg fun _ ↦ abs_nonneg _
  rcases j with _ | _ | m
  · simp
  · norm_num
    exact mul_nonneg (mul_nonneg hC (by positivity)) hr0.le
  · have hm_nonneg : 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) := by
      have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      positivity
    have hm_le_sq : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm_nonneg, abs_pow,
      show m + 2 - 2 = m by omega]
    have hpow : |t| ^ m ≤ (r ^ 2)⁻¹ * r ^ (m + 2) := by
      have h2 : (r ^ 2)⁻¹ * r ^ (m + 2) = r ^ m := by
        rw [pow_add, mul_comm (r ^ m) (r ^ 2), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 hr0.ne'), one_mul]
      rw [h2]; exact pow_le_pow_left₀ (abs_nonneg _) ht m
    calc ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * |a (m + 2)| * |t| ^ m
        ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (∑' k : ℕ, |a k|) * ((r ^ 2)⁻¹ * r ^ (m + 2)) :=
          mul_le_mul (mul_le_mul hm_le_sq haj (abs_nonneg _) (sq_nonneg _)) hpow
            (pow_nonneg (abs_nonneg _) _) (mul_nonneg (sq_nonneg _) hC)
      _ = ((∑' k : ℕ, |a k|) * (r ^ 2)⁻¹) * (((m + 2 : ℕ) : ℝ) ^ 2 * r ^ (m + 2)) := by ring

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGFDeriv a s` is summable for $|s| < 1$. -/
theorem summable_mbpInfinitesimalPGFDeriv_of_abs_lt_one {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * a j * s ^ (j - 1)) := by
  obtain ⟨r, hr0, hr1, hmem⟩ := exists_radius_between hs
  exact Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr1).mul_left ((∑' k : ℕ, |a k|) * r⁻¹))
    (norm_derivTerm_le ha hr0 (abs_lt.mpr hmem).le)

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGFDeriv2 a s` is summable for $|s| < 1$. -/
theorem summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs : |s| < 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * a j * s ^ (j - 2)) := by
  obtain ⟨r, hr0, hr1, hmem⟩ := exists_radius_between hs
  exact Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hr1).mul_left ((∑' k : ℕ, |a k|) * (r ^ 2)⁻¹))
    (norm_deriv2Term_le ha hr0 (abs_lt.mpr hmem).le)

/-- Termwise first derivative of `mbpInfinitesimalPGF a` on $(-1, 1)$. -/
theorem hasDerivAt_mbpInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (mbpInfinitesimalPGF a) (mbpInfinitesimalPGFDeriv a s) s := by
  obtain ⟨r, hr0, hr1, hmem⟩ := exists_radius_between hs
  have hu := (summable_pow_mul_geometric_of_norm_lt_one 1 hr1).mul_left ((∑' k : ℕ, |a k|) * r⁻¹)
  have hg : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ ↦ a j * z ^ j) ((j : ℝ) * a j * y ^ (j - 1)) y := fun j y _ ↦
    ((hasDerivAt_pow j y).const_mul (a j)).congr_deriv (by ring)
  have hg' : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖(j : ℝ) * a j * y ^ (j - 1)‖ ≤
        ((∑' k : ℕ, |a k|) * r⁻¹) * ((j : ℝ) ^ 1 * r ^ j) := fun j y hy ↦
    norm_derivTerm_le ha hr0 (abs_lt.mpr hy).le j
  rw [mbpInfinitesimalPGF_def, mbpInfinitesimalPGFDeriv_apply]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hmem
    (summable_mbpInfinitesimalPGF ha hs.le) hmem

/-- Termwise second derivative: `mbpInfinitesimalPGFDeriv a` has derivative
`mbpInfinitesimalPGFDeriv2 a s` on $(-1, 1)$. -/
theorem hasDerivAt_mbpInfinitesimalPGFDeriv {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (mbpInfinitesimalPGFDeriv a) (mbpInfinitesimalPGFDeriv2 a s) s := by
  obtain ⟨r, hr0, hr1, hmem⟩ := exists_radius_between hs
  have hu :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 hr1).mul_left ((∑' k : ℕ, |a k|) * (r ^ 2)⁻¹)
  have hg : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ ↦ (j : ℝ) * a j * z ^ (j - 1))
        ((j : ℝ) * ((j : ℝ) - 1) * a j * y ^ (j - 2)) y := by
    intro j y _
    refine ((hasDerivAt_pow (j - 1) y).const_mul ((j : ℝ) * a j)).congr_deriv ?_
    rcases j with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [show m + 1 - 2 = m - 1 by omega]; ring
  have hg' : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖(j : ℝ) * ((j : ℝ) - 1) * a j * y ^ (j - 2)‖ ≤
        ((∑' k : ℕ, |a k|) * (r ^ 2)⁻¹) * ((j : ℝ) ^ 2 * r ^ j) := fun j y hy ↦
    norm_deriv2Term_le ha hr0 (abs_lt.mpr hy).le j
  rw [mbpInfinitesimalPGFDeriv_def, mbpInfinitesimalPGFDeriv2_apply]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hmem
    (summable_mbpInfinitesimalPGFDeriv_of_abs_lt_one ha hs) hmem

/-- Strict positivity $f''(s) > 0$ on $(0, 1)$ under `IsMarkovBranchingRates a`. -/
theorem mbpInfinitesimalPGFDeriv2_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < mbpInfinitesimalPGFDeriv2 a s := by
  obtain ⟨m, hm2, ham⟩ := ha.exists_ge_two_pos
  have hsum := summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one ha
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hnonneg : ∀ j : ℕ, 0 ≤ (j : ℝ) * ((j : ℝ) - 1) * a j * s ^ (j - 2) := by
    intro j; rcases j with _ | _ | k
    · simp
    · simp
    · have hk1 : 0 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk1)
        (ha.nonneg_of_ne_one (by omega))) (pow_nonneg hs.1.le _)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) * a m * s ^ (m - 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hm_gt1)) ham) (pow_pos hs.1 _)
  rw [mbpInfinitesimalPGFDeriv2_apply]
  exact hm_pos.trans_le (hsum.le_tsum m fun j _ ↦ hnonneg j)

/-- Strict monotonicity of $f'$ on $[0, 1)$ under `IsMarkovBranchingRates a`. -/
theorem strictMonoOn_mbpInfinitesimalPGFDeriv {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    StrictMonoOn (mbpInfinitesimalPGFDeriv a) (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun s hs ↦ (hasDerivAt_mbpInfinitesimalPGFDeriv ha
      (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).continuousAt.continuousWithinAt) ?_
  intro s hs; rw [interior_Ico] at hs
  rw [(hasDerivAt_mbpInfinitesimalPGFDeriv ha (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).deriv]
  exact mbpInfinitesimalPGFDeriv2_pos ha hs

/-- Strict convexity of `mbpInfinitesimalPGF a` on $[0, 1]$ under `IsMarkovBranchingRates a`. -/
theorem strictConvexOn_mbpInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (mbpInfinitesimalPGF a) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
    ((continuousOn_mbpInfinitesimalPGF ha).mono (Icc_subset_Icc (by norm_num) le_rfl)) ?_
  rw [interior_Icc]; intro x hx y hy hxy
  rw [(hasDerivAt_mbpInfinitesimalPGF ha (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).deriv,
    (hasDerivAt_mbpInfinitesimalPGF ha (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)).deriv]
  exact strictMonoOn_mbpInfinitesimalPGFDeriv ha ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy

/-- Under `HasFiniteBranchingMean a`, `mbpInfinitesimalPGFDeriv a s` is summable for $|s| \le 1$. -/
theorem summable_mbpInfinitesimalPGFDeriv {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun j : ℕ ↦ (j : ℝ) * a j * s ^ (j - 1)) := by
  refine Summable.of_norm_bounded ha.summable_abs_mul fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)

/-- Under `HasFiniteBranchingMean a`, `mbpInfinitesimalPGFDeriv a` is continuous on $[-1, 1]$. -/
theorem continuousOn_mbpInfinitesimalPGFDeriv {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ContinuousOn (mbpInfinitesimalPGFDeriv a) (Icc (-1 : ℝ) 1) := by
  rw [mbpInfinitesimalPGFDeriv_def]
  refine continuousOn_tsum (fun j ↦ (continuous_const.mul (continuous_pow (j - 1))).continuousOn)
    ha.summable_abs_mul fun j s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hs))

/-- Strict monotonicity of $f'$ on $[0, 1]$ under `HasFiniteBranchingMean a`. -/
theorem strictMonoOn_mbpInfinitesimalPGFDeriv_Icc {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    StrictMonoOn (mbpInfinitesimalPGFDeriv a) (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    ((continuousOn_mbpInfinitesimalPGFDeriv ha).mono (Icc_subset_Icc (by norm_num) le_rfl)) ?_
  intro s hs; rw [interior_Icc] at hs
  rw [(hasDerivAt_mbpInfinitesimalPGFDeriv ha.isMarkovBranchingRates
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)).deriv]
  exact mbpInfinitesimalPGFDeriv2_pos ha.isMarkovBranchingRates hs

/-- Left-hand limit $\lim_{s \to 1^-} f'(s) = \mathrm{branchingMean}(a)$ under
`HasFiniteBranchingMean a`. -/
theorem tendsto_mbpInfinitesimalPGFDeriv_nhdsLT_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    Tendsto (mbpInfinitesimalPGFDeriv a) (𝓝[<] 1) (𝓝 (branchingMean a)) := by
  rw [← mbpInfinitesimalPGFDeriv_one ha]
  exact (continuousOn_mbpInfinitesimalPGFDeriv ha 1 (by norm_num)).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)

/-- Derivative within $[-1, 1]$ of `mbpInfinitesimalPGF a` on $[-1, 1]$ under
`HasFiniteBranchingMean a`. -/
theorem hasDerivWithinAt_mbpInfinitesimalPGF_Icc {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (mbpInfinitesimalPGF a) (mbpInfinitesimalPGFDeriv a s) (Icc (-1 : ℝ) 1) s := by
  have hU_clos : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 :=
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  have hf_diff : DifferentiableOn ℝ (mbpInfinitesimalPGF a) (Ioo (-1 : ℝ) 1) :=
    fun t ht ↦ (hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates
      (abs_lt.mpr ht)).differentiableAt.differentiableWithinAt
  have hf_cont : ∀ t ∈ closure (Ioo (-1 : ℝ) 1),
      ContinuousWithinAt (mbpInfinitesimalPGF a) (Ioo (-1 : ℝ) 1) t := fun t ht ↦
    (continuousOn_mbpInfinitesimalPGF ha.isMarkovBranchingRates t (hU_clos ▸ ht)).mono
      Ioo_subset_Icc_self
  have h_tendsto : Tendsto (fun t ↦ fderiv ℝ (mbpInfinitesimalPGF a) t) (𝓝[Ioo (-1 : ℝ) 1] s)
      (𝓝 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (mbpInfinitesimalPGFDeriv a s))) := by
    have hsmul := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous
    refine (hsmul.continuousAt.comp_continuousWithinAt
      ((continuousOn_mbpInfinitesimalPGFDeriv ha s hs).mono Ioo_subset_Icc_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates
      (abs_lt.mpr ht)).hasFDerivAt.fderiv.symm
  have h_clos := hasFDerivWithinAt_closure_of_tendsto_fderiv hf_diff (convex_Ioo (-1 : ℝ) 1)
    isOpen_Ioo hf_cont h_tendsto
  rw [hU_clos] at h_clos
  simpa using h_clos.hasDerivWithinAt

/-- Explicit global Lipschitz bound for `mbpInfinitesimalPGF a` on $[-1, 1]$ with constant
$\sum_{j = 0}^\infty |j a_j|$ under `HasFiniteBranchingMean a`. -/
theorem abs_mbpInfinitesimalPGF_sub_le {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |mbpInfinitesimalPGF a x - mbpInfinitesimalPGF a y| ≤
      (∑' j : ℕ, |(j : ℝ) * a j|) * |x - y| := by
  have hbound : ∀ z ∈ Icc (-1 : ℝ) 1,
      ‖mbpInfinitesimalPGFDeriv a z‖ ≤ ∑' j : ℕ, |(j : ℝ) * a j| := by
    intro z hz
    have hsz := summable_mbpInfinitesimalPGFDeriv ha (abs_le.mpr hz)
    rw [mbpInfinitesimalPGFDeriv_apply]
    refine (norm_tsum_le_tsum_norm hsz.norm).trans
      (hsz.norm.tsum_le_tsum (fun j ↦ ?_) ha.summable_abs_mul)
    rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hz))
  have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ hasDerivWithinAt_mbpInfinitesimalPGF_Icc ha hz) hbound hy hx
  simpa only [Real.norm_eq_abs] using hmvt

/-- Global Lipschitz regularity of `mbpInfinitesimalPGF a` on $[-1, 1]$ with a strictly positive
Lipschitz constant under `HasFiniteBranchingMean a`. -/
theorem exists_lipschitz_mbpInfinitesimalPGF_Icc {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ∃ L > 0, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |mbpInfinitesimalPGF a x - mbpInfinitesimalPGF a y| ≤ L * |x - y| := by
  refine ⟨∑' j : ℕ, |(j : ℝ) * a j|, ?_, fun x hx y hy ↦ abs_mbpInfinitesimalPGF_sub_le ha hx hy⟩
  have h1_pos : 0 < |((1 : ℕ) : ℝ) * a 1| := by
    rw [Nat.cast_one, one_mul, abs_of_neg ha.isMarkovBranchingRates.a_one_lt_zero]
    exact ha.isMarkovBranchingRates.neg_a_one_pos
  exact h1_pos.trans_le (ha.summable_abs_mul.le_tsum 1 fun _ _ ↦ abs_nonneg _)

end InfinitesimalPGF

/-! ### 3. Extinction probability $q$, decay base $\beta$, and scaled PGF $\widehat{f}$ -/

section ExtinctionAndScaling

/-- Extinction probability root $q = \inf \{s \in (0, 1] : f(s) = 0\}$. -/
noncomputable def mbpExtinctionProb (a : ℕ → ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Ioc (0 : ℝ) 1 ∧ mbpInfinitesimalPGF a s = 0}

/-- Definitional unfolding of `ProbabilityTheory.mbpExtinctionProb`. -/
theorem mbpExtinctionProb_def (a : ℕ → ℝ) :
    mbpExtinctionProb a = sInf {s : ℝ | s ∈ Ioc (0 : ℝ) 1 ∧ mbpInfinitesimalPGF a s = 0} := by rfl

/-- Asymptotic exponential decay base $\beta = \exp(f'(q))$ at the extinction root $q$. -/
noncomputable def mbpDecayBase (a : ℕ → ℝ) : ℝ :=
  Real.exp (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a))

/-- Definitional unfolding of `ProbabilityTheory.mbpDecayBase`. -/
theorem mbpDecayBase_def (a : ℕ → ℝ) :
    mbpDecayBase a = Real.exp (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)) := by rfl

/-- Harris–Sevastyanov scaled infinitesimal generating function $\widehat{f}(s) = f(q s) / q$. -/
noncomputable def mbpScaledInfinitesimalPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  mbpInfinitesimalPGF a (mbpExtinctionProb a * s) / mbpExtinctionProb a

/-- Definitional unfolding of `ProbabilityTheory.mbpScaledInfinitesimalPGF`. -/
theorem mbpScaledInfinitesimalPGF_def (a : ℕ → ℝ) :
    mbpScaledInfinitesimalPGF a =
      fun s ↦ mbpInfinitesimalPGF a (mbpExtinctionProb a * s) / mbpExtinctionProb a := by rfl

@[grind =]
theorem mbpScaledInfinitesimalPGF_apply (a : ℕ → ℝ) (s : ℝ) :
    mbpScaledInfinitesimalPGF a s =
      mbpInfinitesimalPGF a (mbpExtinctionProb a * s) / mbpExtinctionProb a := by rfl

/-- Under `IsMarkovBranchingRates a`, `mbpExtinctionProb a` is the least root of
`mbpInfinitesimalPGF a` in $(0, 1]$. -/
theorem isLeast_mbpExtinctionProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    IsLeast {s : ℝ | s ∈ Ioc (0 : ℝ) 1 ∧ mbpInfinitesimalPGF a s = 0} (mbpExtinctionProb a) := by
  let S : Set ℝ := {s : ℝ | s ∈ Ioc (0 : ℝ) 1 ∧ mbpInfinitesimalPGF a s = 0}
  let S' : Set ℝ := Icc (0 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' {0}
  have hSS' : S = S' := by
    ext s
    simp only [S, S', Set.mem_ofPred_eq, mem_inter_iff, mem_Ioc, mem_Icc, mem_preimage,
      mem_singleton_iff]
    refine ⟨fun ⟨⟨hs0, hs1⟩, hf⟩ ↦ ⟨⟨hs0.le, hs1⟩, hf⟩, fun ⟨⟨hs0, hs1⟩, hf⟩ ↦ ⟨⟨?_, hs1⟩, hf⟩⟩
    rcases eq_or_lt_of_le hs0 with rfl | hpos
    · rw [mbpInfinitesimalPGF_zero] at hf; exact absurd hf ha.a_zero_pos.ne'
    · exact hpos
  have hclosed : IsClosed S' :=
    ((continuousOn_mbpInfinitesimalPGF ha).mono
      (Icc_subset_Icc (by norm_num) le_rfl)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  rw [mbpExtinctionProb_def]; change IsLeast S (sInf S); rw [hSS']
  exact hclosed.isLeast_csInf ⟨1, ⟨by norm_num, mbpInfinitesimalPGF_one ha⟩⟩ ⟨0, fun _ hs ↦ hs.1.1⟩

/-- Under `IsMarkovBranchingRates a`, `mbpExtinctionProb a ∈ (0, 1]`. -/
theorem mbpExtinctionProb_mem_Ioc {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    mbpExtinctionProb a ∈ Ioc (0 : ℝ) 1 := (isLeast_mbpExtinctionProb ha).1.1

/-- Under `IsMarkovBranchingRates a`, `0 < mbpExtinctionProb a`. -/
theorem mbpExtinctionProb_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    0 < mbpExtinctionProb a := (mbpExtinctionProb_mem_Ioc ha).1

/-- Under `IsMarkovBranchingRates a`, `mbpExtinctionProb a ≤ 1`. -/
theorem mbpExtinctionProb_le_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    mbpExtinctionProb a ≤ 1 := (mbpExtinctionProb_mem_Ioc ha).2

/-- Under `IsMarkovBranchingRates a`, `mbpInfinitesimalPGF a (mbpExtinctionProb a) = 0`. -/
@[grind =]
theorem mbpInfinitesimalPGF_mbpExtinctionProb {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    mbpInfinitesimalPGF a (mbpExtinctionProb a) = 0 := (isLeast_mbpExtinctionProb ha).1.2

/-- Strict positivity $f(s) > 0$ for $0 \le s < q$ under `IsMarkovBranchingRates a`. -/
theorem mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    0 < mbpInfinitesimalPGF a s := by
  by_contra! hle
  have hs1 : s ≤ 1 := hsq.le.trans (mbpExtinctionProb_le_one ha)
  have hcont : ContinuousOn (mbpInfinitesimalPGF a) (Icc 0 s) :=
    (continuousOn_mbpInfinitesimalPGF ha).mono (Icc_subset_Icc (by norm_num) hs1)
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc' hs0 hcont
    ⟨hle, by rw [mbpInfinitesimalPGF_zero]; exact ha.a_zero_pos.le⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hpos
    · rw [mbpInfinitesimalPGF_zero] at hfr; exact absurd hfr ha.a_zero_pos.ne'
    · exact hpos
  have hq_le := (isLeast_mbpExtinctionProb ha).2 ⟨⟨hr_pos, hr_mem.2.trans hs1⟩, hfr⟩
  linarith [hr_mem.2]

/-- Strict negativity $f(s) < 0$ for $q < s < 1$ under `IsMarkovBranchingRates a`. -/
theorem mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hqs : mbpExtinctionProb a < s) (hs1 : s < 1) :
    mbpInfinitesimalPGF a s < 0 := by
  let q := mbpExtinctionProb a
  have hq_lt_one : q < 1 := hqs.trans hs1
  let t : ℝ := (s - q) / (1 - q)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hqs) (sub_pos.mpr hq_lt_one)
  have h1mt : 0 < 1 - t := by
    have heq : 1 - t = (1 - s) / (1 - q) := by
      dsimp [t]; field_simp [(sub_pos.mpr hq_lt_one).ne']; ring
    rw [heq]; exact div_pos (sub_pos.mpr hs1) (sub_pos.mpr hq_lt_one)
  have hcomb : (1 - t) • q + t • (1 : ℝ) = s := by
    rw [smul_eq_mul, smul_eq_mul]; dsimp [t]; field_simp [(sub_pos.mpr hq_lt_one).ne']; ring
  have hsc := (strictConvexOn_mbpInfinitesimalPGF ha).2
    ⟨(mbpExtinctionProb_pos ha).le, mbpExtinctionProb_le_one ha⟩ (by norm_num)
    hq_lt_one.ne h1mt ht0 (sub_add_cancel 1 t)
  rw [hcomb, mbpInfinitesimalPGF_mbpExtinctionProb ha, mbpInfinitesimalPGF_one ha,
    smul_zero, smul_zero, add_zero] at hsc
  exact hsc

/-- Root classification on $[0, 1]$ under `IsMarkovBranchingRates a`:
$f(s) = 0 \iff s = q \vee s = 1$. -/
theorem mbpInfinitesimalPGF_eq_zero_iff_of_mem_Icc {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mbpInfinitesimalPGF a s = 0 ↔ s = mbpExtinctionProb a ∨ s = 1 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ h.elim (fun hq ↦ hq ▸ mbpInfinitesimalPGF_mbpExtinctionProb ha)
    (fun h1 ↦ h1 ▸ mbpInfinitesimalPGF_one ha)⟩
  rcases lt_trichotomy s (mbpExtinctionProb a) with hlt | rfl | hgt
  · exact absurd hf (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hs.1 hlt).ne'
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact Or.inr rfl
    · exact absurd hf (mbpInfinitesimalPGF_neg_of_gt_mbpExtinctionProb ha hgt hs1).ne

/-- Strict antitonicity of `mbpInfinitesimalPGF a` on $[0, q]$ under `IsMarkovBranchingRates a`. -/
theorem strictAntiOn_mbpInfinitesimalPGF_Icc_mbpExtinctionProb {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) :
    StrictAntiOn (mbpInfinitesimalPGF a) (Icc 0 (mbpExtinctionProb a)) := by
  intro x hx y hy hxy
  let q := mbpExtinctionProb a
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one ha
  rcases eq_or_lt_of_le hy.2 with rfl | hyq
  · rw [mbpInfinitesimalPGF_mbpExtinctionProb ha]
    exact mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hx.1 hxy
  · have hxq : x < q := hxy.trans hyq
    let t : ℝ := (y - x) / (q - x)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hxq)
    have h1mt : 0 < 1 - t := by
      have heq : 1 - t = (q - y) / (q - x) := by
        dsimp [t]; field_simp [(sub_pos.mpr hxq).ne']; ring
      rw [heq]; exact div_pos (sub_pos.mpr hyq) (sub_pos.mpr hxq)
    have hcomb : (1 - t) • x + t • q = y := by
      rw [smul_eq_mul, smul_eq_mul]; dsimp [t]; field_simp [(sub_pos.mpr hxq).ne']; ring
    have hconv := (strictConvexOn_mbpInfinitesimalPGF ha).2 ⟨hx.1, hx.2.trans hq1⟩
      ⟨(mbpExtinctionProb_pos ha).le, hq1⟩ hxq.ne h1mt ht0 (sub_add_cancel 1 t)
    rw [hcomb, mbpInfinitesimalPGF_mbpExtinctionProb ha, smul_zero, add_zero, smul_eq_mul] at hconv
    have hfx_pos := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hx.1 hxq
    linarith [mul_lt_mul_of_pos_right (by linarith : 1 - t < 1) hfx_pos]

/-- Under `HasFiniteBranchingMean a`, $q = 1 \iff \mathrm{branchingMean}(a) \le 0$. -/
theorem mbpExtinctionProb_eq_one_iff {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpExtinctionProb a = 1 ↔ branchingMean a ≤ 0 := by
  refine ⟨fun hq ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hpos
    have htend := tendsto_mbpInfinitesimalPGFDeriv_nhdsLT_one ha
    obtain ⟨s₀, hderiv_pos, hs₀_pos, hs₀_lt1⟩ :=
      ((htend.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hmono_s₀ : StrictMonoOn (mbpInfinitesimalPGF a) (Icc s₀ 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc s₀ 1)
        ((continuousOn_mbpInfinitesimalPGF ha.isMarkovBranchingRates).mono
          (Icc_subset_Icc (by linarith) le_rfl)) ?_
      intro x hx; rw [interior_Icc] at hx
      rw [(hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates
        (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).deriv]
      exact hderiv_pos.trans (strictMonoOn_mbpInfinitesimalPGFDeriv ha.isMarkovBranchingRates
        ⟨hs₀_pos.le, hs₀_lt1⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1)
    have hfs₀_neg : mbpInfinitesimalPGF a s₀ < 0 := by
      have := hmono_s₀ ⟨le_rfl, hs₀_lt1.le⟩ ⟨hs₀_lt1.le, le_rfl⟩ hs₀_lt1
      rwa [mbpInfinitesimalPGF_one ha.isMarkovBranchingRates] at this
    linarith [mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha.isMarkovBranchingRates
      hs₀_pos.le (hq ▸ hs₀_lt1)]
  · have hanti : StrictAntiOn (mbpInfinitesimalPGF a) (Icc (0 : ℝ) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        ((continuousOn_mbpInfinitesimalPGF ha.isMarkovBranchingRates).mono
          (Icc_subset_Icc (by norm_num) le_rfl)) ?_
      intro x hx; rw [interior_Icc] at hx
      rw [(hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates
        (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)).deriv]
      have hlt := strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha
        ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2
      rw [mbpInfinitesimalPGFDeriv_one ha] at hlt
      exact hlt.trans_le hle
    by_contra hne
    have hq_lt := lt_of_le_of_ne (mbpExtinctionProb_le_one ha.isMarkovBranchingRates) hne
    have hpos := hanti ⟨(mbpExtinctionProb_pos ha.isMarkovBranchingRates).le, hq_lt.le⟩
      ⟨zero_le_one, le_rfl⟩ hq_lt
    rw [mbpInfinitesimalPGF_mbpExtinctionProb ha.isMarkovBranchingRates,
      mbpInfinitesimalPGF_one ha.isMarkovBranchingRates] at hpos
    exact lt_irrefl 0 hpos

/-- Under `HasFiniteBranchingMean a`, $q < 1 \iff 0 < \mathrm{branchingMean}(a)$. -/
theorem mbpExtinctionProb_lt_one_iff {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpExtinctionProb a < 1 ↔ 0 < branchingMean a := by
  rw [lt_iff_le_and_ne, and_iff_right (mbpExtinctionProb_le_one ha.isMarkovBranchingRates),
    not_iff_comm, not_lt, mbpExtinctionProb_eq_one_iff ha]

private lemma mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_of_lt_one
    {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (hq : mbpExtinctionProb a < 1) :
    mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 := by
  let q := mbpExtinctionProb a
  have hq_pos : 0 < q := mbpExtinctionProb_pos ha
  have hcont : ContinuousOn (mbpInfinitesimalPGF a) (Icc q 1) :=
    (continuousOn_mbpInfinitesimalPGF ha).mono (Icc_subset_Icc (by linarith) le_rfl)
  have heq : mbpInfinitesimalPGF a q = mbpInfinitesimalPGF a 1 := by
    rw [mbpInfinitesimalPGF_mbpExtinctionProb ha, mbpInfinitesimalPGF_one ha]
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_deriv_eq_zero hq hcont heq
  rw [(hasDerivAt_mbpInfinitesimalPGF ha
    (abs_lt.mpr ⟨by linarith [hc_mem.1], hc_mem.2⟩)).deriv] at hc_zero
  have hlt := strictMonoOn_mbpInfinitesimalPGFDeriv ha
    ⟨hq_pos.le, hq⟩ ⟨by linarith [hc_mem.1], hc_mem.2⟩ hc_mem.1
  rwa [hc_zero] at hlt

/-- Under `HasFiniteBranchingMean a`, $f'(q) \le 0$. -/
theorem mbpInfinitesimalPGFDeriv_mbpExtinctionProb_nonpos {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) ≤ 0 := by
  rcases le_or_gt (branchingMean a) 0 with hle | hgt
  · rw [(mbpExtinctionProb_eq_one_iff ha).mpr hle, mbpInfinitesimalPGFDeriv_one ha]; exact hle
  · exact (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_of_lt_one ha.isMarkovBranchingRates
      ((mbpExtinctionProb_lt_one_iff ha).mpr hgt)).le

/-- Under `HasFiniteBranchingMean a`, $f'(q) = 0 \iff \mathrm{branchingMean}(a) = 0$. -/
theorem mbpInfinitesimalPGFDeriv_mbpExtinctionProb_eq_zero_iff {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) = 0 ↔ branchingMean a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rcases lt_trichotomy (branchingMean a) 0 with hlt | heq | hgt
    · rw [(mbpExtinctionProb_eq_one_iff ha).mpr hlt.le, mbpInfinitesimalPGFDeriv_one ha] at h0
      exact absurd h0 hlt.ne
    · exact heq
    · exact absurd h0 (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_of_lt_one
        ha.isMarkovBranchingRates ((mbpExtinctionProb_lt_one_iff ha).mpr hgt)).ne
  · rw [(mbpExtinctionProb_eq_one_iff ha).mpr h0.le, mbpInfinitesimalPGFDeriv_one ha, h0]

/-- Under `HasFiniteBranchingMean a`, $f'(q) < 0 \iff \mathrm{branchingMean}(a) \ne 0$. -/
theorem mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 ↔ branchingMean a ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_nonpos ha),
    ne_eq, mbpInfinitesimalPGFDeriv_mbpExtinctionProb_eq_zero_iff ha]

/-- Strict positivity of the asymptotic decay base $\beta = \exp(f'(q)) > 0$. -/
theorem mbpDecayBase_pos (a : ℕ → ℝ) : 0 < mbpDecayBase a := Real.exp_pos _

/-- Under `HasFiniteBranchingMean a`, $\beta = \exp(f'(q)) \le 1$. -/
theorem mbpDecayBase_le_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) : mbpDecayBase a ≤ 1 :=
  Real.exp_le_one_iff.mpr (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_nonpos ha)

/-- Under `HasFiniteBranchingMean a`, $\beta < 1 \iff \mathrm{branchingMean}(a) \ne 0$. -/
theorem mbpDecayBase_lt_one_iff {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpDecayBase a < 1 ↔ branchingMean a ≠ 0 := by
  rw [mbpDecayBase_def, Real.exp_lt_one_iff,
    mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha]

/-- Under `HasFiniteBranchingMean a`, $\beta = 1 \iff \mathrm{branchingMean}(a) = 0$. -/
theorem mbpDecayBase_eq_one_iff {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpDecayBase a = 1 ↔ branchingMean a = 0 := by
  rw [mbpDecayBase_def, Real.exp_eq_one_iff,
    mbpInfinitesimalPGFDeriv_mbpExtinctionProb_eq_zero_iff ha]

/-- Convexity lower bound $-f'(q) (q - s) \le f(s)$ on $[0, q]$ under `HasFiniteBranchingMean a`. -/
theorem neg_mbpInfinitesimalPGFDeriv_mul_sub_le_mbpInfinitesimalPGF
    {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Icc 0 (mbpExtinctionProb a)) :
    -mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) * (mbpExtinctionProb a - s) ≤
      mbpInfinitesimalPGF a s := by
  let q := mbpExtinctionProb a
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one ha.isMarkovBranchingRates
  rcases eq_or_lt_of_le hs.2 with rfl | hsq
  · simp [mbpInfinitesimalPGF_mbpExtinctionProb ha.isMarkovBranchingRates]
  · have hcont : ContinuousOn (mbpInfinitesimalPGF a) (Icc s q) :=
      (continuousOn_mbpInfinitesimalPGF ha.isMarkovBranchingRates).mono
        (Icc_subset_Icc (by linarith [hs.1]) hq1)
    have hdiff : DifferentiableOn ℝ (mbpInfinitesimalPGF a) (Ioo s q) := fun x hx ↦
      have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hs.1, hx.1], hx.2.trans_le hq1⟩
      (hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates
        hx_abs).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (mbpInfinitesimalPGF a) hsq hcont hdiff
    have hc_abs : |c| < 1 := abs_lt.mpr ⟨by linarith [hs.1, hc_mem.1], hc_mem.2.trans_le hq1⟩
    rw [(hasDerivAt_mbpInfinitesimalPGF ha.isMarkovBranchingRates hc_abs).deriv,
      mbpInfinitesimalPGF_mbpExtinctionProb ha.isMarkovBranchingRates, zero_sub] at hc_eq
    have hlt := strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha
      ⟨by linarith [hs.1, hc_mem.1], (hc_mem.2.trans_le hq1).le⟩
      ⟨(mbpExtinctionProb_pos ha.isMarkovBranchingRates).le, hq1⟩ hc_mem.2
    rw [hc_eq, div_lt_iff₀ (sub_pos.mpr hsq)] at hlt
    linarith

/-- Convexity secant upper bound $f(s) \le (a_0 / q) (q - s)$ on $[0, q]$ under
`IsMarkovBranchingRates a`. -/
theorem mbpInfinitesimalPGF_le_div_mbpExtinctionProb_mul_sub
    {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Icc 0 (mbpExtinctionProb a)) :
    mbpInfinitesimalPGF a s ≤ a 0 / mbpExtinctionProb a * (mbpExtinctionProb a - s) := by
  let q := mbpExtinctionProb a
  have hq_pos : 0 < q := mbpExtinctionProb_pos ha
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one ha
  let t : ℝ := s / q
  have ht0 : 0 ≤ t := div_nonneg hs.1 hq_pos.le
  have h1mt : 0 ≤ 1 - t := by
    have heq : 1 - t = (q - s) / q := by dsimp [t]; field_simp [hq_pos.ne']
    rw [heq]; exact div_nonneg (sub_nonneg.mpr hs.2) hq_pos.le
  have hcomb : (1 - t) • (0 : ℝ) + t • q = s := by
    rw [smul_zero, zero_add, smul_eq_mul]; exact div_mul_cancel₀ s hq_pos.ne'
  have hconv := (strictConvexOn_mbpInfinitesimalPGF ha).convexOn.2
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨hq_pos.le, hq1⟩ h1mt ht0 (sub_add_cancel 1 t)
  rw [hcomb, mbpInfinitesimalPGF_zero, mbpInfinitesimalPGF_mbpExtinctionProb ha,
    smul_zero, add_zero, smul_eq_mul] at hconv
  refine hconv.trans_eq ?_
  dsimp only [t]; rw [one_sub_div hq_pos.ne']; ring

/-- At $s = 0$, `mbpScaledInfinitesimalPGF a 0` evaluates to $a_0 / q$. -/
@[simp, grind =]
theorem mbpScaledInfinitesimalPGF_zero (a : ℕ → ℝ) :
    mbpScaledInfinitesimalPGF a 0 = a 0 / mbpExtinctionProb a := by
  simp [mbpScaledInfinitesimalPGF_apply]

/-- Under `IsMarkovBranchingRates a`, `mbpScaledInfinitesimalPGF a 1 = 0`. -/
@[grind =]
theorem mbpScaledInfinitesimalPGF_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    mbpScaledInfinitesimalPGF a 1 = 0 := by
  simp [mbpScaledInfinitesimalPGF_apply, mbpInfinitesimalPGF_mbpExtinctionProb ha]

/-- Strict positivity $\widehat{f}(s) > 0$ on $[0, 1)$ under `IsMarkovBranchingRates a`. -/
theorem mbpScaledInfinitesimalPGF_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 < mbpScaledInfinitesimalPGF a s := by
  have hq_pos : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos ha
  rw [mbpScaledInfinitesimalPGF_apply]
  exact div_pos (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha (mul_nonneg hq_pos.le hs.1)
    (mul_lt_of_lt_one_right hq_pos hs.2)) hq_pos

/-- Continuity of `mbpScaledInfinitesimalPGF a` on $[-1, 1]$ under `IsMarkovBranchingRates a`. -/
theorem continuousOn_mbpScaledInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    ContinuousOn (mbpScaledInfinitesimalPGF a) (Icc (-1 : ℝ) 1) := by
  rw [mbpScaledInfinitesimalPGF_def]
  have hmaps : MapsTo (fun s : ℝ ↦ mbpExtinctionProb a * s) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro s hs
    have hq0 : 0 ≤ mbpExtinctionProb a := (mbpExtinctionProb_pos ha).le
    have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one ha
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right hq0 (abs_le.mpr hs)).trans hq1
  exact ((continuousOn_mbpInfinitesimalPGF ha).comp
    (continuous_const.mul continuous_id).continuousOn hmaps).div_const _

/-- Strict antitonicity of `mbpScaledInfinitesimalPGF a` on $[0, 1]$ under
`IsMarkovBranchingRates a`. -/
theorem strictAntiOn_mbpScaledInfinitesimalPGF_Icc {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    StrictAntiOn (mbpScaledInfinitesimalPGF a) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hq_pos : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos ha
  rw [mbpScaledInfinitesimalPGF_apply, mbpScaledInfinitesimalPGF_apply]
  exact div_lt_div_of_pos_right (strictAntiOn_mbpInfinitesimalPGF_Icc_mbpExtinctionProb ha
    ⟨mul_nonneg hq_pos.le hx.1, mul_le_of_le_one_right hq_pos.le hx.2⟩
    ⟨mul_nonneg hq_pos.le hy.1, mul_le_of_le_one_right hq_pos.le hy.2⟩
    (mul_lt_mul_of_pos_left hxy hq_pos)) hq_pos

/-- Interior derivative of `mbpScaledInfinitesimalPGF a` whenever $|q s| < 1$ under
`IsMarkovBranchingRates a`. -/
theorem hasDerivAt_mbpScaledInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |mbpExtinctionProb a * s| < 1) :
    HasDerivAt (mbpScaledInfinitesimalPGF a)
      (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ mbpExtinctionProb a * t) (mbpExtinctionProb a) s := by
    simpa using (hasDerivAt_id s).const_mul (mbpExtinctionProb a)
  rw [mbpScaledInfinitesimalPGF_def]
  exact (((hasDerivAt_mbpInfinitesimalPGF ha hs).comp s hlin).div_const
    (mbpExtinctionProb a)).congr_deriv (mul_div_cancel_right₀ _ (mbpExtinctionProb_pos ha).ne')

/-- Derivative within $[0, 1]$ of `mbpScaledInfinitesimalPGF a` on $[0, 1]$ under
`HasFiniteBranchingMean a`. -/
theorem hasDerivWithinAt_mbpScaledInfinitesimalPGF_Icc {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (mbpScaledInfinitesimalPGF a)
      (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s)) (Icc (0 : ℝ) 1) s := by
  let q := mbpExtinctionProb a
  have hq_pos : 0 < q := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one ha.isMarkovBranchingRates
  have hmaps : MapsTo (fun t : ℝ ↦ q * t) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun t ht ↦
    ⟨by linarith [mul_nonneg hq_pos.le ht.1], (mul_le_of_le_one_right hq_pos.le ht.2).trans hq1⟩
  have hlin : HasDerivWithinAt (fun t : ℝ ↦ q * t) q (Icc (0 : ℝ) 1) s := by
    simpa using ((hasDerivAt_id s).const_mul q).hasDerivWithinAt
  rw [mbpScaledInfinitesimalPGF_def]
  exact (((hasDerivWithinAt_mbpInfinitesimalPGF_Icc ha (hmaps hs)).comp s hlin hmaps).div_const
    q).congr_deriv (mul_div_cancel_right₀ _ hq_pos.ne')

/-- Convexity lower bound $-\log(\beta) (1 - s) \le \widehat{f}(s)$ on $[0, 1]$ under
`HasFiniteBranchingMean a`. -/
theorem neg_log_mbpDecayBase_mul_one_sub_le_mbpScaledInfinitesimalPGF
    {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    -Real.log (mbpDecayBase a) * (1 - s) ≤ mbpScaledInfinitesimalPGF a s := by
  let q := mbpExtinctionProb a
  have hq_pos : 0 < q := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hlow := neg_mbpInfinitesimalPGFDeriv_mul_sub_le_mbpInfinitesimalPGF ha
    ⟨mul_nonneg hq_pos.le hs.1, mul_le_of_le_one_right hq_pos.le hs.2⟩
  rw [mbpDecayBase_def, Real.log_exp, mbpScaledInfinitesimalPGF_apply, le_div_iff₀ hq_pos]
  calc -mbpInfinitesimalPGFDeriv a q * (1 - s) * q
      = -mbpInfinitesimalPGFDeriv a q * (q - q * s) := by ring
    _ ≤ mbpInfinitesimalPGF a (q * s) := hlow

/-- Convexity secant upper bound $\widehat{f}(s) \le (a_0 / q) (1 - s)$ on $[0, 1]$ under
`IsMarkovBranchingRates a`. -/
theorem mbpScaledInfinitesimalPGF_le_div_mbpExtinctionProb_mul_one_sub
    {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mbpScaledInfinitesimalPGF a s ≤ a 0 / mbpExtinctionProb a * (1 - s) := by
  let q := mbpExtinctionProb a
  have hq_pos : 0 < q := mbpExtinctionProb_pos ha
  have hupp := mbpInfinitesimalPGF_le_div_mbpExtinctionProb_mul_sub ha
    ⟨mul_nonneg hq_pos.le hs.1, mul_le_of_le_one_right hq_pos.le hs.2⟩
  rw [mbpScaledInfinitesimalPGF_apply, div_le_iff₀ hq_pos]
  calc mbpInfinitesimalPGF a (q * s)
      ≤ a 0 / q * (q - q * s) := hupp
    _ = a 0 / q * (1 - s) * q := by ring

end ExtinctionAndScaling

/-! ### 4. Canonical binary and power-law critical benchmarks and sharpness witnesses -/

section Benchmarks

/-- Binary birth-death Markov branching intensity sequence with death rate $a_0$, binary fission
rate $a_2$, diagonal exit rate $-(a_0 + a_2)$, and zero intensity for $j \ge 3$. -/
def binaryMBPRates (a₀ a₂ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => -(a₀ + a₂)
  | 2 => a₂
  | _ + 3 => 0

/-- Definitional unfolding of `ProbabilityTheory.binaryMBPRates`. -/
theorem binaryMBPRates_def (a₀ a₂ : ℝ) :
    binaryMBPRates a₀ a₂ = fun
      | 0 => a₀
      | 1 => -(a₀ + a₂)
      | 2 => a₂
      | _ + 3 => 0 := by rfl

@[simp, grind =]
theorem binaryMBPRates_zero (a₀ a₂ : ℝ) : binaryMBPRates a₀ a₂ 0 = a₀ := by rfl

@[simp, grind =]
theorem binaryMBPRates_one (a₀ a₂ : ℝ) : binaryMBPRates a₀ a₂ 1 = -(a₀ + a₂) := by rfl

@[simp, grind =]
theorem binaryMBPRates_two (a₀ a₂ : ℝ) : binaryMBPRates a₀ a₂ 2 = a₂ := by rfl

@[simp, grind =]
theorem binaryMBPRates_of_ge_three (a₀ a₂ : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    binaryMBPRates a₀ a₂ j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

/-- For $a_0 > 0$ and $a_2 > 0$, `binaryMBPRates a₀ a₂` satisfies `IsMarkovBranchingRates`. -/
theorem isMarkovBranchingRates_binaryMBPRates {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂) :
    IsMarkovBranchingRates (binaryMBPRates a₀ a₂) := by
  have hsupp : ∀ j ∉ ({0, 1, 2} : Finset ℕ), binaryMBPRates a₀ a₂ j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact binaryMBPRates_of_ge_three a₀ a₂ (by omega)
  refine ⟨ha₀, fun j hj1 ↦ ?_, summable_of_ne_finset_zero hsupp, ?_, by simp; linarith⟩
  · rcases j with _ | _ | _ | k
    · exact ha₀.le
    · exact absurd rfl hj1
    · exact ha₂.le
    · exact le_rfl
  · rw [tsum_eq_sum hsupp]; simp [Finset.sum_insert]

/-- For $a_0 > 0$ and $a_2 > 0$, `binaryMBPRates a₀ a₂` has finite branching mean. -/
theorem hasFiniteBranchingMean_binaryMBPRates {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂) :
    HasFiniteBranchingMean (binaryMBPRates a₀ a₂) := by
  refine ⟨isMarkovBranchingRates_binaryMBPRates ha₀ ha₂, ?_⟩
  refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [binaryMBPRates_of_ge_three a₀ a₂ (by omega), mul_zero]

/-- Quadratic infinitesimal PGF $f(s) = a_0 - (a_0 + a_2) s + a_2 s^2$ of `binaryMBPRates a₀ a₂`. -/
theorem mbpInfinitesimalPGF_binaryMBPRates (a₀ a₂ s : ℝ) :
    mbpInfinitesimalPGF (binaryMBPRates a₀ a₂) s = a₀ - (a₀ + a₂) * s + a₂ * s ^ 2 := by
  rw [mbpInfinitesimalPGF_apply, tsum_eq_sum (s := {0, 1, 2})]
  · simp [Finset.sum_insert]; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [binaryMBPRates_of_ge_three a₀ a₂ (by omega), zero_mul]

/-- Closed-form net branching mean $a_2 - a_0$ of `binaryMBPRates a₀ a₂`. -/
theorem branchingMean_binaryMBPRates (a₀ a₂ : ℝ) :
    branchingMean (binaryMBPRates a₀ a₂) = a₂ - a₀ := by
  rw [branchingMean_def, tsum_eq_sum (s := {0, 1, 2})]
  · simp [Finset.sum_insert]; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [binaryMBPRates_of_ge_three a₀ a₂ (by omega), mul_zero]

/-- Closed-form extinction probability $q = \min(1, a_0 / a_2)$ for `binaryMBPRates a₀ a₂` with
$a_0 > 0$ and $a_2 > 0$. -/
theorem mbpExtinctionProb_binaryMBPRates {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂) :
    mbpExtinctionProb (binaryMBPRates a₀ a₂) = min 1 (a₀ / a₂) := by
  have hm := hasFiniteBranchingMean_binaryMBPRates ha₀ ha₂
  rcases le_or_gt a₂ a₀ with hle | hgt
  · have hmean : branchingMean (binaryMBPRates a₀ a₂) ≤ 0 := by
      rw [branchingMean_binaryMBPRates]; linarith
    rw [(mbpExtinctionProb_eq_one_iff hm).mpr hmean, eq_comm, min_eq_left_iff, one_le_div ha₂]
    exact hle
  · have hdiv_pos : 0 < a₀ / a₂ := div_pos ha₀ ha₂
    have hdiv_lt : a₀ / a₂ < 1 := (div_lt_one ha₂).mpr hgt
    rw [min_eq_right hdiv_lt.le]
    have hroot : mbpInfinitesimalPGF (binaryMBPRates a₀ a₂) (a₀ / a₂) = 0 := by
      rw [mbpInfinitesimalPGF_binaryMBPRates]; field_simp [ha₂.ne']; ring
    rcases (mbpInfinitesimalPGF_eq_zero_iff_of_mem_Icc hm.isMarkovBranchingRates
      ⟨hdiv_pos.le, hdiv_lt.le⟩).mp hroot with heq | heq1
    · exact heq.symm
    · exact absurd heq1 hdiv_lt.ne

/-- Subcriticality of `binaryMBPRates a₀ a₂` when $0 < a_2 < a_0$. -/
theorem isSubcriticalMBP_binaryMBPRates {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hlt : a₂ < a₀) : IsSubcriticalMBP (binaryMBPRates a₀ a₂) :=
  ⟨hasFiniteBranchingMean_binaryMBPRates ha₀ ha₂, by rw [branchingMean_binaryMBPRates]; linarith⟩

/-- Criticality of `binaryMBPRates a₀ a₀` when $0 < a_0$. -/
theorem isCriticalMBP_binaryMBPRates {a₀ : ℝ} (ha₀ : 0 < a₀) :
    IsCriticalMBP (binaryMBPRates a₀ a₀) :=
  ⟨hasFiniteBranchingMean_binaryMBPRates ha₀ ha₀, by rw [branchingMean_binaryMBPRates, sub_self]⟩

/-- Supercriticality of `binaryMBPRates a₀ a₂` when $0 < a_0 < a_2$. -/
theorem isSupercriticalMBP_binaryMBPRates {a₀ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hgt : a₀ < a₂) : IsSupercriticalMBP (binaryMBPRates a₀ a₂) :=
  ⟨hasFiniteBranchingMean_binaryMBPRates ha₀ ha₂, by rw [branchingMean_binaryMBPRates]; linarith⟩

/-- Power-law critical Markov branching intensity sequence
$a_j^{(\nu)} = \mathrm{multichoose}(-(1 + \nu), j)$ realizing $f(s) = (1 - s)^{1 + \nu}$ on
$[0, 1]$ for $\nu \in (0, 1]$. -/
noncomputable def powerLawCriticalMBPRates (ν : ℝ) (j : ℕ) : ℝ := Ring.multichoose (-(1 + ν)) j

/-- Definitional unfolding of `ProbabilityTheory.powerLawCriticalMBPRates`. -/
theorem powerLawCriticalMBPRates_def (ν : ℝ) :
    powerLawCriticalMBPRates ν = fun j ↦ Ring.multichoose (-(1 + ν)) j := by rfl

@[grind =]
theorem powerLawCriticalMBPRates_apply (ν : ℝ) (j : ℕ) :
    powerLawCriticalMBPRates ν j = Ring.multichoose (-(1 + ν)) j := by rfl

@[simp, grind =]
theorem powerLawCriticalMBPRates_zero (ν : ℝ) : powerLawCriticalMBPRates ν 0 = 1 :=
  Ring.multichoose_zero_right _

@[simp, grind =]
theorem powerLawCriticalMBPRates_one (ν : ℝ) : powerLawCriticalMBPRates ν 1 = -(1 + ν) :=
  Ring.multichoose_one_right _

private lemma mul_powerLawCriticalMBPRates_succ (ν : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * powerLawCriticalMBPRates ν (j + 1) =
      ((j : ℝ) - 1 - ν) * powerLawCriticalMBPRates ν j := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-(1 + ν)) (j + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-(1 + ν)) j
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast] at h1
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h2
  rw [← h2] at h1
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [powerLawCriticalMBPRates_apply, powerLawCriticalMBPRates_apply]
  linear_combination h1

@[simp, grind =]
theorem powerLawCriticalMBPRates_two (ν : ℝ) :
    powerLawCriticalMBPRates ν 2 = ν * (1 + ν) / 2 := by
  have h := mul_powerLawCriticalMBPRates_succ ν 1
  rw [Nat.cast_one, powerLawCriticalMBPRates_one] at h; linarith

/-- Explicit product closed form for `powerLawCriticalMBPRates ν (m + 2)`. -/
theorem powerLawCriticalMBPRates_eq_prod (ν : ℝ) (m : ℕ) :
    powerLawCriticalMBPRates ν (m + 2) =
      (1 + ν) * ν * (∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν)) /
        ((m + 2).factorial : ℝ) := by
  induction m with
  | zero => simp [powerLawCriticalMBPRates_two]; ring
  | succ m ih =>
    have hrec := mul_powerLawCriticalMBPRates_succ ν (m + 2)
    have hm3 : ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hfac : ((m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
    rw [show m + 1 + 2 = m + 2 + 1 by omega]
    apply mul_left_cancel₀ hm3
    rw [hrec, ih, Finset.prod_range_succ, Nat.factorial_succ (m + 2)]
    push_cast
    field_simp [hm3, hfac]
    ring

/-- Strict positivity `0 < powerLawCriticalMBPRates ν j` for `j ≥ 2` and `0 < ν < 1`. -/
theorem powerLawCriticalMBPRates_pos_of_ge_two {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {j : ℕ} (hj : 2 ≤ j) : 0 < powerLawCriticalMBPRates ν j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [powerLawCriticalMBPRates_eq_prod]
  have hprod : 0 < ∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν) :=
    Finset.prod_pos fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfact : (0 : ℝ) < ((m + 2).factorial : ℝ) := Nat.cast_pos.mpr (m + 2).factorial_pos
  positivity

private lemma powerLawCriticalMBPRates_nonneg_of_ge_two {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    ∀ j ≥ 2, 0 ≤ powerLawCriticalMBPRates ν j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => rw [zero_add, powerLawCriticalMBPRates_two]; have := hν.1; positivity
  | succ m ih =>
    have hrec := mul_powerLawCriticalMBPRates_succ ν (m + 2)
    have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1 := by positivity
    have hcoef : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 - ν := by
      have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      linarith [hν.2]
    have hprod : 0 ≤ (((m + 2 : ℕ) : ℝ) + 1) * powerLawCriticalMBPRates ν (m + 1 + 2) := by
      rw [show m + 1 + 2 = m + 2 + 1 by omega, hrec]
      exact mul_nonneg hcoef (ih (by omega))
    exact nonneg_of_mul_nonneg_right hprod hpos

private lemma sum_powerLawCriticalMBPRates_telescoping (ν : ℝ) (N : ℕ) :
    (1 + ν) * (∑ j ∈ Finset.range N, powerLawCriticalMBPRates ν j) =
      -(N : ℝ) * powerLawCriticalMBPRates ν N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec := mul_powerLawCriticalMBPRates_succ ν n; push_cast; linarith

private lemma sum_mul_powerLawCriticalMBPRates_telescoping (ν : ℝ) (N : ℕ) :
    ν * (∑ j ∈ Finset.range N, (j : ℝ) * powerLawCriticalMBPRates ν j) =
      -(N : ℝ) * ((N : ℝ) - 1) * powerLawCriticalMBPRates ν N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec := congrArg ((n : ℝ) * ·) (mul_powerLawCriticalMBPRates_succ ν n)
    push_cast; linarith

private lemma summable_mul_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * powerLawCriticalMBPRates ν j) := by
  rw [← summable_nat_add_iff 2]
  refine summable_of_sum_range_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _)
      (powerLawCriticalMBPRates_nonneg_of_ge_two hν (k + 2) (by omega)))
    (c := 1 + ν) fun M ↦ ?_
  have htel := sum_mul_powerLawCriticalMBPRates_telescoping ν (M + 2)
  have hM1 : 0 ≤ ((M + 2 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 2)
    linarith
  have hrhs : -((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
      powerLawCriticalMBPRates ν (M + 2) ≤ 0 := by
    have hprod : 0 ≤ ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
        powerLawCriticalMBPRates ν (M + 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM1)
        (powerLawCriticalMBPRates_nonneg_of_ge_two hν (M + 2) (by omega))
    linarith
  have hsum_split : (∑ j ∈ Finset.range (M + 2), (j : ℝ) * powerLawCriticalMBPRates ν j) =
      -(1 + ν) + ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) * powerLawCriticalMBPRates ν (k + 2) := by
    rw [add_comm M 2, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    simp [powerLawCriticalMBPRates_one, add_comm 2]
  rw [hsum_split] at htel
  linarith [nonpos_of_mul_nonpos_right (htel.trans_le hrhs) hν.1]

/-- For every $\nu \in (0, 1]$, `powerLawCriticalMBPRates ν` satisfies `IsMarkovBranchingRates`. -/
theorem isMarkovBranchingRates_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    IsMarkovBranchingRates (powerLawCriticalMBPRates ν) := by
  have hsum_mul := summable_mul_powerLawCriticalMBPRates hν
  have hsum_a : Summable (powerLawCriticalMBPRates ν) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le
      (fun k ↦ powerLawCriticalMBPRates_nonneg_of_ge_two hν (k + 2) (by omega))
      (fun k ↦ ?_) ((summable_nat_add_iff 2).mpr hsum_mul)
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    exact le_mul_of_one_le_left
      (powerLawCriticalMBPRates_nonneg_of_ge_two hν (k + 2) (by omega)) hk1
  have hhasSum : HasSum (powerLawCriticalMBPRates ν) 0 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_a.abs]
    have h1ν_ne : (1 + ν : ℝ) ≠ 0 := by linarith [hν.1]
    have heq : (fun N : ℕ ↦ ∑ j ∈ Finset.range N, powerLawCriticalMBPRates ν j) =
        fun N : ℕ ↦ -(1 + ν)⁻¹ * ((N : ℝ) * powerLawCriticalMBPRates ν N) := by
      ext N; have htel := sum_powerLawCriticalMBPRates_telescoping ν N
      field_simp [h1ν_ne]; linarith
    rw [heq]; simpa using hsum_mul.tendsto_atTop_zero.const_mul (-(1 + ν)⁻¹)
  refine ⟨by simp, fun j hj1 ↦ ?_, hsum_a, hhasSum.tsum_eq, by simp [hν.1]⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · exact powerLawCriticalMBPRates_nonneg_of_ge_two hν j (by omega)

/-- For every $\nu \in (0, 1]$, `powerLawCriticalMBPRates ν` satisfies `IsCriticalMBP`. -/
theorem isCriticalMBP_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    IsCriticalMBP (powerLawCriticalMBPRates ν) := by
  have hsum_mul := summable_mul_powerLawCriticalMBPRates hν
  refine ⟨⟨isMarkovBranchingRates_powerLawCriticalMBPRates hν, hsum_mul⟩, ?_⟩
  let b : ℕ → ℝ := fun k ↦
    ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * powerLawCriticalMBPRates ν (k + 2)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ by
    have h1 : 0 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      linarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1)
      (powerLawCriticalMBPRates_nonneg_of_ge_two hν (k + 2) (by omega))
  have hb_anti : Antitone b := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp [b]; rw [show k + 1 + 2 = k + 2 + 1 by omega]
    have hrec := mul_powerLawCriticalMBPRates_succ ν (k + 2)
    have hstep : (((k + 2 + 1 : ℕ) : ℝ) * (((k + 2 + 1 : ℕ) : ℝ) - 1) *
        powerLawCriticalMBPRates ν (k + 2 + 1)) =
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1 - ν) *
          powerLawCriticalMBPRates ν (k + 2) := by
      push_cast at hrec ⊢; linear_combination ((k : ℝ) + 2) * hrec
    rw [hstep]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hν.1]) (Nat.cast_nonneg _))
      (powerLawCriticalMBPRates_nonneg_of_ge_two hν (k + 2) (by omega))
  have hb_tendsto := tendsto_atTop_ciInf hb_anti ⟨0, forall_mem_range.mpr hb_nonneg⟩
  have hinf_eq_zero : (⨅ k : ℕ, b k) = 0 := by
    apply le_antisymm _ (le_ciInf hb_nonneg)
    by_contra! hpos
    set L := ⨅ k : ℕ, b k
    have hL_le : ∀ k : ℕ, L ≤ b k := ciInf_le ⟨0, forall_mem_range.mpr hb_nonneg⟩
    have hharm : Summable (fun k : ℕ ↦ L * (1 / ((k + 2 : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_nat_add_iff 2).mpr hsum_mul)
      have hbk := hL_le k; dsimp [b] at hbk
      have hk1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        linarith
      calc L * (1 / ((k + 2 : ℕ) : ℝ))
          ≤ L * (1 / (((k + 2 : ℕ) : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hk1_pos (by linarith)) hpos.le
        _ ≤ (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              powerLawCriticalMBPRates ν (k + 2)) * (1 / (((k + 2 : ℕ) : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hbk (by positivity)
        _ = ((k + 2 : ℕ) : ℝ) * powerLawCriticalMBPRates ν (k + 2) := by
            field_simp [hk1_pos.ne']
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 2).mp ((summable_mul_left_iff hpos.ne').mp hharm))
  rw [hinf_eq_zero] at hb_tendsto
  have hhasSum : HasSum (fun j : ℕ ↦ (j : ℝ) * powerLawCriticalMBPRates ν j) 0 := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_mul.abs, ← tendsto_add_atTop_iff_nat 2]
    have heq : (fun k : ℕ ↦
        ∑ j ∈ Finset.range (k + 2), (j : ℝ) * powerLawCriticalMBPRates ν j) =
        fun k : ℕ ↦ -ν⁻¹ * b k := by
      ext k; have htel := sum_mul_powerLawCriticalMBPRates_telescoping ν (k + 2)
      dsimp [b]; field_simp [hν.1.ne']; linarith
    rw [heq]; simpa using hb_tendsto.const_mul (-ν⁻¹)
  rw [branchingMean_def]; exact hhasSum.tsum_eq

/-- For $\nu \in (0, 1]$ and $s \in [0, 1]$, `mbpInfinitesimalPGF (powerLawCriticalMBPRates ν) s`
equals $(1 - s)^{1 + \nu}$. -/
theorem mbpInfinitesimalPGF_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mbpInfinitesimalPGF (powerLawCriticalMBPRates ν) s = (1 - s) ^ (1 + ν) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [mbpInfinitesimalPGF_one (isMarkovBranchingRates_powerLawCriticalMBPRates hν), sub_self,
      Real.zero_rpow (by linarith [hν.1])]
  · have hsum := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := -(1 + ν))
      (abs_lt.mpr ⟨by linarith [hs.1], hs1⟩)
    rw [mbpInfinitesimalPGF_apply, powerLawCriticalMBPRates_def, hsum.tsum_eq, one_div,
      Real.rpow_neg (by linarith [hs1]), inv_inv]

/-- Closed-form first derivative $f'(s) = -(1 + \nu) (1 - s)^\nu$ on $[0, 1)$ for
`powerLawCriticalMBPRates ν` with $\nu \in (0, 1]$. -/
theorem mbpInfinitesimalPGFDeriv_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    mbpInfinitesimalPGFDeriv (powerLawCriticalMBPRates ν) s = -(1 + ν) * (1 - s) ^ ν := by
  have ha := isMarkovBranchingRates_powerLawCriticalMBPRates hν
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp [Real.one_rpow]
  · have hd1 := hasDerivAt_mbpInfinitesimalPGF ha (abs_lt.mpr ⟨by linarith, hs.2⟩)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 + ν)) (-(1 + ν) * (1 - s) ^ ν) s := by
      refine (((hasDerivAt_id' s).const_sub (1 : ℝ)).rpow_const
        (Or.inl (sub_pos.mpr hs.2).ne')).congr_deriv ?_
      rw [show 1 + ν - 1 = ν by ring]; ring
    have hev : (fun t : ℝ ↦ (1 - t) ^ (1 + ν)) =ᶠ[𝓝 s]
        mbpInfinitesimalPGF (powerLawCriticalMBPRates ν) := by
      filter_upwards [Ioo_mem_nhds hs0 hs.2] with t ht
      exact (mbpInfinitesimalPGF_powerLawCriticalMBPRates hν ⟨ht.1.le, ht.2.le⟩).symm
    exact (hd1.congr_of_eventuallyEq hev).unique hd2

/-- Closed-form second derivative $f''(s) = \nu (1 + \nu) (1 - s)^{\nu - 1}$ on $(0, 1)$ for
`powerLawCriticalMBPRates ν` with $\nu \in (0, 1]$. -/
theorem mbpInfinitesimalPGFDeriv2_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mbpInfinitesimalPGFDeriv2 (powerLawCriticalMBPRates ν) s =
      ν * (1 + ν) * (1 - s) ^ (ν - 1) := by
  have ha := isMarkovBranchingRates_powerLawCriticalMBPRates hν
  have hd1 := hasDerivAt_mbpInfinitesimalPGFDeriv ha (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(1 + ν) * (1 - t) ^ ν)
      (ν * (1 + ν) * (1 - s) ^ (ν - 1)) s :=
    ((((hasDerivAt_id' s).const_sub (1 : ℝ)).rpow_const
      (Or.inl (sub_pos.mpr hs.2).ne')).const_mul (-(1 + ν))).congr_deriv (by ring)
  have hev : (fun t : ℝ ↦ -(1 + ν) * (1 - t) ^ ν) =ᶠ[𝓝 s]
      mbpInfinitesimalPGFDeriv (powerLawCriticalMBPRates ν) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact (mbpInfinitesimalPGFDeriv_powerLawCriticalMBPRates hν ⟨ht.1.le, ht.2⟩).symm
  exact (hd1.congr_of_eventuallyEq hev).unique hd2

/-- Infinite second-moment divergence: for $\nu \in (0, 1)$,
$\lim_{s \to 1^-} f''(s) = +\infty$ for `powerLawCriticalMBPRates ν`. -/
theorem tendsto_mbpInfinitesimalPGFDeriv2_powerLawCriticalMBPRates_atTop
    {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    Tendsto (mbpInfinitesimalPGFDeriv2 (powerLawCriticalMBPRates ν)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
      (s := Iio 1) (t := Ioi 0) (x := 1) fun s hs ↦ sub_pos.mpr hs
  have hrpow : Tendsto (fun s : ℝ ↦ (1 - s) ^ (ν - 1)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hν.2)).comp hsub
  have hc_pos : 0 < ν * (1 + ν) := by have := hν.1; positivity
  refine (Tendsto.const_mul_atTop hc_pos hrpow).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  exact (mbpInfinitesimalPGFDeriv2_powerLawCriticalMBPRates ⟨hν.1, hν.2.le⟩ hs).symm

/-- For $\nu \in (0, 1)$, the factorial second moment
$\sum_{j = 0}^\infty j (j - 1) a_j^{(\nu)}$ is not summable. -/
theorem not_summable_second_moment_powerLawCriticalMBPRates {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    ¬ Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * powerLawCriticalMBPRates ν j) := by
  intro hsum
  have ha := isMarkovBranchingRates_powerLawCriticalMBPRates ⟨hν.1, hν.2.le⟩
  have htop := tendsto_mbpInfinitesimalPGFDeriv2_powerLawCriticalMBPRates_atTop hν
  obtain ⟨s, hgt, hs⟩ := ((htop.eventually_gt_atTop
    (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * powerLawCriticalMBPRates ν j)).and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hsum_s := summable_mbpInfinitesimalPGFDeriv2_of_abs_lt_one ha
    (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hle : mbpInfinitesimalPGFDeriv2 (powerLawCriticalMBPRates ν) s ≤
      ∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * powerLawCriticalMBPRates ν j := by
    rw [mbpInfinitesimalPGFDeriv2_apply]
    refine hsum_s.tsum_le_tsum (fun j ↦ ?_) hsum
    rcases j with _ | _ | k
    · simp
    · simp
    · have hk1 : 0 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
        linarith
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk1)
        (powerLawCriticalMBPRates_nonneg_of_ge_two ⟨hν.1, hν.2.le⟩ (k + 2) (by omega)))
        (pow_le_one₀ hs.1.le hs.2.le)
  exact hgt.not_ge hle

/-- Negative/sharpness witness: pure-death rates `binaryMBPRates 1 0` fail
`IsMarkovBranchingRates` because $a_0 = -a_1$. -/
theorem exists_not_isMarkovBranchingRates : ∃ a : ℕ → ℝ, ¬ IsMarkovBranchingRates a :=
  ⟨binaryMBPRates 1 0, fun h ↦ by have := h.a_zero_lt_neg_a_one; simp at this⟩

/-- Separation witness: there exists a valid `IsMarkovBranchingRates` sequence failing
`HasFiniteBranchingMean`. -/
theorem exists_isMarkovBranchingRates_not_hasFiniteBranchingMean :
    ∃ a : ℕ → ℝ, IsMarkovBranchingRates a ∧ ¬ HasFiniteBranchingMean a := by
  let a : ℕ → ℝ
    | 0 => 1 / 4
    | 1 => -(3 / 4)
    | n + 2 => (1 / 2) * (1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ))))
  have htel : HasSum (fun n : ℕ ↦ 1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ)))) 1 := by
    have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (((n + 1 : ℝ)) * ((n + 2 : ℝ)))) =
        1 - 1 / ((N + 1 : ℝ)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
    simp_rw [hsum_eq]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ha_tail : HasSum (fun n : ℕ ↦ a (n + 2)) (1 / 2) := by
    simpa [a] using htel.mul_left (1 / 2 : ℝ)
  have ha_sum : Summable a := (summable_nat_add_iff 2).mp ha_tail.summable
  have ha_tsum : ∑' j : ℕ, a j = 0 := by
    have hsplit := ha_sum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, ha_tail.tsum_eq] at hsplit
    dsimp [a] at hsplit; linarith
  have ha_rates : IsMarkovBranchingRates a := by
    refine ⟨by dsimp [a]; norm_num, fun j hj1 ↦ ?_, ha_sum, ha_tsum, by dsimp [a]; norm_num⟩
    rcases j with _ | _ | n
    · dsimp [a]; norm_num
    · exact absurd rfl hj1
    · dsimp [a]; positivity
  refine ⟨a, ha_rates, fun hfin ↦ ?_⟩
  have hshift := (summable_nat_add_iff 2).mpr hfin.summable_mul
  have heq : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * a (n + 2)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by
    ext n; dsimp [a]; push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [heq] at hshift
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp ((summable_mul_left_iff (by norm_num)).mp hshift))

end Benchmarks

end ProbabilityTheory

module

public import PaperLib.Probability.BranchingProcess.ContinuousTime

/-!
# Heavy-Tailed Critical Branching Intensity Sequences

This module constructs explicit heavy-tailed critical transformation intensity families on `ℕ`
(`ProbabilityTheory.IsCriticalMBP` and `ProbabilityTheory.IsCriticalBranchingIntensity`),
factoring them onto `ProbabilityTheory.powerLawCriticalMBPRates` from
`PaperLib.Probability.BranchingProcess.ContinuousTime.Defs`:

1. **Fractional-binomial intensity sequence**:
   `ProbabilityTheory.fractionalBinomialIntensity` scales `powerLawCriticalMBPRates ν` by `a₀`,
   giving the exact Taylor coefficients of $f_{\nu, a_0}(s) = a_0 (1 - s)^{1 + \nu}$
   ($0 < \nu < 1$, $0 < a_0$) on $[0, 1]$, satisfying $a_0 > 0$, $a_j > 0$ for all $j \ge 2$,
   $a_0 < -a_1 = a_0(1 + \nu)$, $\sum_{j=0}^\infty a_j = 0$, and criticality
   $\sum_{j=0}^\infty j a_j = 0$.
2. **Two-term fractional intensity sequence**:
   `ProbabilityTheory.twoTermFractionalIntensity` gives the two-scale superposition
   $f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ ($0 < \nu < 1/2$, $c_1, c_2 > 0$),
   yielding a critical branching intensity with nontrivial slow-variation remainder.

## Main declarations

- `ProbabilityTheory.fractionalBinomialIntensity`: scaled power-law critical intensity sequence
  generating $a_0 (1 - s)^{1 + \nu}$ for $0 < \nu < 1$ and $0 < a_0$.
- `ProbabilityTheory.isMarkovBranchingRates_fractionalBinomialIntensity`,
  `ProbabilityTheory.isCriticalMBP_fractionalBinomialIntensity`,
  `ProbabilityTheory.isCriticalBranchingIntensity_fractionalBinomialIntensity`,
  `ProbabilityTheory.infinitesimalPGF_fractionalBinomialIntensity`: canonical rates, criticality,
  and closed-form infinitesimal generating function for `fractionalBinomialIntensity`.
- `ProbabilityTheory.twoTermFractionalIntensity`,
  `ProbabilityTheory.isMarkovBranchingRates_twoTermFractionalIntensity`,
  `ProbabilityTheory.isCriticalMBP_twoTermFractionalIntensity`,
  `ProbabilityTheory.isCriticalBranchingIntensity_twoTermFractionalIntensity`,
  `ProbabilityTheory.infinitesimalPGF_twoTermFractionalIntensity`: two-term fractional critical
  intensity sequence and closed-form infinitesimal generating function.

## References

* A. Imomov, A. Meyliyev, *On application of slowly varying functions with remainder in the
  theory of Markov branching processes with mean one and infinite variance*, arXiv:2108.12180
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Fractional-binomial critical intensity family -/

section FractionalBinomial

/-- Transformation intensity sequence corresponding to $f_{\nu, a_0}(s) = a_0 (1 - s)^{1 + \nu}$
for $\nu \in (0, 1)$ and $a_0 > 0$, defined as
$a_0 \cdot \mathrm{powerLawCriticalMBPRates}(\nu)$. -/
@[expose]
def fractionalBinomialIntensity (ν a₀ : ℝ) (j : ℕ) : ℝ :=
  a₀ * powerLawCriticalMBPRates ν j

/-- Identification `fractionalBinomialIntensity ν a₀ j = a₀ * powerLawCriticalMBPRates ν j`. -/
theorem fractionalBinomialIntensity_eq_mul_powerLawCriticalMBPRates (ν a₀ : ℝ) (j : ℕ) :
    fractionalBinomialIntensity ν a₀ j = a₀ * powerLawCriticalMBPRates ν j := rfl

/-- Definitional piecewise unfolding of `ProbabilityTheory.fractionalBinomialIntensity`. -/
theorem fractionalBinomialIntensity_def (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ = fun
      | 0 => a₀
      | 1 => -a₀ * (1 + ν)
      | j => a₀ * (1 + ν) * ν *
          (∏ m ∈ Finset.range (j - 2), ((m + 1 : ℝ) - ν)) / (j.factorial : ℝ) := by
  ext j
  rcases j with _ | _ | m
  · simp [fractionalBinomialIntensity]
  · simp [fractionalBinomialIntensity]
    ring
  · change fractionalBinomialIntensity ν a₀ (m + 2) = a₀ * (1 + ν) * ν *
        (∏ i ∈ Finset.range (m + 2 - 2), ((i + 1 : ℝ) - ν)) / (((m + 2).factorial : ℝ))
    simp only [fractionalBinomialIntensity, powerLawCriticalMBPRates_eq_prod, Nat.add_sub_cancel]
    ring

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 0$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_zero (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ 0 = a₀ := by
  simp [fractionalBinomialIntensity]

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 1$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_one (ν a₀ : ℝ) :
    fractionalBinomialIntensity ν a₀ 1 = -a₀ * (1 + ν) := by
  simp [fractionalBinomialIntensity]
  ring

/-- Value of `ProbabilityTheory.fractionalBinomialIntensity` at $j = m + 2$. -/
@[simp, grind =]
theorem fractionalBinomialIntensity_add_two (ν a₀ : ℝ) (m : ℕ) :
    fractionalBinomialIntensity ν a₀ (m + 2) =
      a₀ * (1 + ν) * ν * (∏ i ∈ Finset.range m, ((i + 1 : ℝ) - ν)) / ((m + 2).factorial : ℝ) := by
  simp only [fractionalBinomialIntensity, powerLawCriticalMBPRates_eq_prod]
  ring

/-- Strict positivity of `ProbabilityTheory.fractionalBinomialIntensity` at $j = 0$
for $a_0 > 0$. -/
theorem fractionalBinomialIntensity_zero_pos {ν a₀ : ℝ} (ha₀ : 0 < a₀) :
    0 < fractionalBinomialIntensity ν a₀ 0 := by
  simpa using ha₀

/-- Strict positivity of `ProbabilityTheory.fractionalBinomialIntensity` for all $j \ge 2$ when
$0 < \nu < 1$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_pos_of_two_le {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) {j : ℕ} (hj : 2 ≤ j) :
    0 < fractionalBinomialIntensity ν a₀ j :=
  mul_pos ha₀ (powerLawCriticalMBPRates_pos_of_ge_two hν0 hν1 hj)

/-- Nonnegativity of `ProbabilityTheory.fractionalBinomialIntensity` at all $j \ne 1$ when
$0 < \nu < 1$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_nonneg_of_ne_one {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) (j : ℕ) (hj : j ≠ 1) :
    0 ≤ fractionalBinomialIntensity ν a₀ j := by
  rcases j with _ | _ | m
  · simp [ha₀.le]
  · exact absurd rfl hj
  · exact (fractionalBinomialIntensity_pos_of_two_le hν0 hν1 ha₀ (by omega)).le

/-- Strict inequality $a_0 < -a_1$ for `ProbabilityTheory.fractionalBinomialIntensity` when
$0 < \nu$ and $0 < a_0$. -/
theorem fractionalBinomialIntensity_zero_lt_neg_one {ν a₀ : ℝ} (hν0 : 0 < ν) (ha₀ : 0 < a₀) :
    fractionalBinomialIntensity ν a₀ 0 < -fractionalBinomialIntensity ν a₀ 1 := by
  simp only [fractionalBinomialIntensity_zero, fractionalBinomialIntensity_one]; nlinarith

/-- Summability of `ProbabilityTheory.fractionalBinomialIntensity` for $0 < \nu < 1$ and
$0 < a_0$. -/
theorem summable_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : Summable (fractionalBinomialIntensity ν a₀) := by
  rw [← summable_nat_add_iff 2]
  exact Summable.of_nonneg_of_le
    (fun m ↦ (fractionalBinomialIntensity_pos_of_two_le hν0 hν1 ha₀ (by omega)).le)
    (fun _ ↦ le_rfl)
    ((summable_nat_add_iff 2).mpr
      ((isMarkovBranchingRates_powerLawCriticalMBPRates ⟨hν0, hν1.le⟩).summable.mul_left a₀))

/-- Zero-sum conservation $\sum_{j=0}^\infty a_j = 0$ for
`ProbabilityTheory.fractionalBinomialIntensity` when $0 < \nu < 1$ and $0 < a_0$. -/
theorem tsum_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : ∑' j : ℕ, fractionalBinomialIntensity ν a₀ j = 0 := by
  have hsum := summable_fractionalBinomialIntensity hν0 hν1 ha₀
  have h0 :=
    (isMarkovBranchingRates_powerLawCriticalMBPRates ⟨hν0, hν1.le⟩).summable.hasSum.mul_left a₀
  rw [(isMarkovBranchingRates_powerLawCriticalMBPRates ⟨hν0, hν1.le⟩).tsum_eq_zero, mul_zero] at h0
  exact hsum.hasSum.unique h0

/-- `IsMarkovBranchingRates` verification for `ProbabilityTheory.fractionalBinomialIntensity`
when $0 < \nu < 1$ and $0 < a_0$. -/
theorem isMarkovBranchingRates_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : IsMarkovBranchingRates (fractionalBinomialIntensity ν a₀) :=
  ⟨fractionalBinomialIntensity_zero_pos ha₀,
    fractionalBinomialIntensity_nonneg_of_ne_one hν0 hν1 ha₀,
    summable_fractionalBinomialIntensity hν0 hν1 ha₀,
    tsum_fractionalBinomialIntensity hν0 hν1 ha₀,
    fractionalBinomialIntensity_zero_lt_neg_one hν0 ha₀⟩

/-- `IsCriticalMBP` verification for `ProbabilityTheory.fractionalBinomialIntensity` when
$0 < \nu < 1$ and $0 < a_0$. -/
theorem isCriticalMBP_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) : IsCriticalMBP (fractionalBinomialIntensity ν a₀) := by
  have hcrit := isCriticalMBP_powerLawCriticalMBPRates ⟨hν0, hν1.le⟩
  have heq : (fun j : ℕ ↦ (j : ℝ) * fractionalBinomialIntensity ν a₀ j) =
      fun j : ℕ ↦ a₀ * ((j : ℝ) * powerLawCriticalMBPRates ν j) := by
    ext j; rw [fractionalBinomialIntensity_eq_mul_powerLawCriticalMBPRates]; ring
  refine ⟨⟨isMarkovBranchingRates_fractionalBinomialIntensity hν0 hν1 ha₀, ?_⟩, ?_⟩
  · rw [heq]; exact hcrit.hasFiniteBranchingMean.summable_mul.mul_left a₀
  · rw [branchingMean_def, heq, tsum_mul_left, ← branchingMean_def, hcrit.branchingMean_eq_zero,
      mul_zero]

/-- Closed-form identity $f(s) = a_0 (1 - s)^{1 + \nu}$ on $[0, 1]$ for
`ProbabilityTheory.fractionalBinomialIntensity` when $0 < \nu < 1$ and $0 < a_0$. -/
theorem infinitesimalPGF_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (ha₀ : 0 < a₀) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF (fractionalBinomialIntensity ν a₀) s = a₀ * (1 - s) ^ (1 + ν) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · simp [infinitesimalPGF_def, tsum_fractionalBinomialIntensity hν0 hν1 ha₀,
      Real.zero_rpow (by positivity : (1 + ν) ≠ 0)]
  · have heq : (fun j : ℕ ↦ fractionalBinomialIntensity ν a₀ j * s ^ j) =
        fun j : ℕ ↦ a₀ * (powerLawCriticalMBPRates ν j * s ^ j) := by
      ext j; rw [fractionalBinomialIntensity_eq_mul_powerLawCriticalMBPRates]; ring
    rw [infinitesimalPGF_def, heq, tsum_mul_left, ← mbpInfinitesimalPGF_apply,
      mbpInfinitesimalPGF_powerLawCriticalMBPRates ⟨hν0, hν1.le⟩ ⟨hs.1, hs1.le⟩]

/-- Criticality (`IsCriticalBranchingIntensity`, i.e. $\sum_{j=0}^\infty j a_j = 0$) of
`ProbabilityTheory.fractionalBinomialIntensity` for $0 < \nu < 1$ and $0 < a_0$. -/
theorem isCriticalBranchingIntensity_fractionalBinomialIntensity {ν a₀ : ℝ} (hν0 : 0 < ν)
    (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    IsCriticalBranchingIntensity (fractionalBinomialIntensity ν a₀) :=
  (isCriticalMBP_fractionalBinomialIntensity hν0 hν1 ha₀).isCriticalBranchingIntensity

end FractionalBinomial

/-! ### 2. Two-term fractional critical intensity family -/

section TwoTermFractional

/-- Two-term fractional critical intensity sequence corresponding to
$f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ for $\nu \in (0, 1/2)$ and
$c_1, c_2 > 0$. -/
@[expose]
def twoTermFractionalIntensity (ν c₁ c₂ : ℝ) (j : ℕ) : ℝ :=
  fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j

/-- Definitional unfolding of `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem twoTermFractionalIntensity_def (ν c₁ c₂ : ℝ) :
    twoTermFractionalIntensity ν c₁ c₂ = fun j ↦
      fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoTermFractionalIntensity`. -/
@[simp, grind =]
theorem twoTermFractionalIntensity_apply (ν c₁ c₂ : ℝ) (j : ℕ) :
    twoTermFractionalIntensity ν c₁ c₂ j =
      fractionalBinomialIntensity ν c₁ j + fractionalBinomialIntensity (2 * ν) c₂ j := rfl

/-- Strict positivity of `ProbabilityTheory.twoTermFractionalIntensity` at $j = 0$. -/
theorem twoTermFractionalIntensity_zero_pos {ν c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < twoTermFractionalIntensity ν c₁ c₂ 0 := by
  simp only [twoTermFractionalIntensity_apply, fractionalBinomialIntensity_zero]; linarith

/-- Nonnegativity of `ProbabilityTheory.twoTermFractionalIntensity` at all $j \ne 1$. -/
theorem twoTermFractionalIntensity_nonneg_of_ne_one {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (j : ℕ) (hj : j ≠ 1) :
    0 ≤ twoTermFractionalIntensity ν c₁ c₂ j :=
  add_nonneg (fractionalBinomialIntensity_nonneg_of_ne_one hν0 (by linarith) hc₁ j hj)
    (fractionalBinomialIntensity_nonneg_of_ne_one (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂ j hj)

/-- Strict inequality $a_0 < -a_1$ for `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem twoTermFractionalIntensity_zero_lt_neg_one {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    twoTermFractionalIntensity ν c₁ c₂ 0 < -twoTermFractionalIntensity ν c₁ c₂ 1 := by
  simp only [twoTermFractionalIntensity_apply, fractionalBinomialIntensity_zero,
    fractionalBinomialIntensity_one]; nlinarith

/-- Summability of `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem summable_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : Summable (twoTermFractionalIntensity ν c₁ c₂) :=
  (summable_fractionalBinomialIntensity hν0 (by linarith) hc₁).add
    (summable_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂)

/-- Zero-sum conservation $\sum_{j=0}^\infty a_j = 0$ for
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem tsum_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : ∑' j : ℕ, twoTermFractionalIntensity ν c₁ c₂ j = 0 := by
  rw [twoTermFractionalIntensity_def,
    Summable.tsum_add (summable_fractionalBinomialIntensity hν0 (by linarith) hc₁)
      (summable_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
        (by linarith : 2 * ν < 1) hc₂),
    tsum_fractionalBinomialIntensity hν0 (by linarith) hc₁,
    tsum_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂, add_zero]

/-- `IsMarkovBranchingRates` verification for `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem isMarkovBranchingRates_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsMarkovBranchingRates (twoTermFractionalIntensity ν c₁ c₂) :=
  ⟨twoTermFractionalIntensity_zero_pos hc₁ hc₂,
    twoTermFractionalIntensity_nonneg_of_ne_one hν0 hν2 hc₁ hc₂,
    summable_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂,
    tsum_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂,
    twoTermFractionalIntensity_zero_lt_neg_one hν0 hc₁ hc₂⟩

/-- `IsCriticalMBP` verification for `ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem isCriticalMBP_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCriticalMBP (twoTermFractionalIntensity ν c₁ c₂) := by
  have hm1 := (isCriticalMBP_fractionalBinomialIntensity hν0 (by linarith) hc₁)
  have hm2 := (isCriticalMBP_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
    (by linarith : 2 * ν < 1) hc₂)
  have heq : (fun j : ℕ ↦ (j : ℝ) * twoTermFractionalIntensity ν c₁ c₂ j) =
      fun j : ℕ ↦ (j : ℝ) * fractionalBinomialIntensity ν c₁ j +
        (j : ℝ) * fractionalBinomialIntensity (2 * ν) c₂ j := by
    ext j; simp only [twoTermFractionalIntensity_apply, mul_add]
  refine ⟨⟨isMarkovBranchingRates_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂, ?_⟩, ?_⟩
  · rw [heq]
    exact hm1.hasFiniteBranchingMean.summable_mul.add hm2.hasFiniteBranchingMean.summable_mul
  · rw [branchingMean_def, heq,
      Summable.tsum_add hm1.hasFiniteBranchingMean.summable_mul
        hm2.hasFiniteBranchingMean.summable_mul,
      ← branchingMean_def, ← branchingMean_def, hm1.branchingMean_eq_zero,
      hm2.branchingMean_eq_zero, add_zero]

/-- Criticality (`IsCriticalBranchingIntensity`) of
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem isCriticalBranchingIntensity_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν)
    (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsCriticalBranchingIntensity (twoTermFractionalIntensity ν c₁ c₂) :=
  (isCriticalMBP_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂).isCriticalBranchingIntensity

/-- Closed-form identity $f(s) = c_1 (1 - s)^{1 + \nu} + c_2 (1 - s)^{1 + 2\nu}$ on $[0, 1]$ for
`ProbabilityTheory.twoTermFractionalIntensity`. -/
theorem infinitesimalPGF_twoTermFractionalIntensity {ν c₁ c₂ : ℝ} (hν0 : 0 < ν) (hν2 : ν < 1 / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF (twoTermFractionalIntensity ν c₁ c₂) s =
      c₁ * (1 - s) ^ (1 + ν) + c₂ * (1 - s) ^ (1 + 2 * ν) := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have h1 := summable_mbpInfinitesimalPGF
    (isMarkovBranchingRates_fractionalBinomialIntensity hν0 (by linarith) hc₁) hs_abs
  have h2 := summable_mbpInfinitesimalPGF
    (isMarkovBranchingRates_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂) hs_abs
  have heq : (fun j : ℕ ↦ twoTermFractionalIntensity ν c₁ c₂ j * s ^ j) =
      fun j ↦ fractionalBinomialIntensity ν c₁ j * s ^ j +
        fractionalBinomialIntensity (2 * ν) c₂ j * s ^ j :=
    funext fun j ↦ by simp only [twoTermFractionalIntensity_apply, add_mul]
  rw [infinitesimalPGF_def, heq, h1.tsum_add h2, ← infinitesimalPGF_def, ← infinitesimalPGF_def,
    infinitesimalPGF_fractionalBinomialIntensity hν0 (by linarith) hc₁ hs,
    infinitesimalPGF_fractionalBinomialIntensity (by positivity : 0 < 2 * ν)
      (by linarith : 2 * ν < 1) hc₂ hs]

end TwoTermFractional

end ProbabilityTheory

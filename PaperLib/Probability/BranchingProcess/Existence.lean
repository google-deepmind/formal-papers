module

public import PaperLib.Probability.BranchingProcess.ContinuousTime
public import PaperLib.Probability.BranchingProcess.FractionalIntensity

/-!
# Existence of Continuous-Time Markov Branching Semigroups

This module provides existence witnesses for homogeneous continuous-time Markov branching semigroups
`ProbabilityTheory.IsMarkovBranchingSemigroup` by delegating to the canonical minimal
Feller–Duhamel transition measure family `ProbabilityTheory.mbpTransitionMeasure` constructed in
`PaperLib.Probability.BranchingProcess.ContinuousTime.Semigroup`:

1. **General existence from finite branching mean and criticality**:
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean` and
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_critical` instantiate
   `HasFiniteBranchingMean.isMarkovBranchingSemigroup_mbpTransitionMeasure` for any
   `HasFiniteBranchingMean` or critical intensity sequence `a : ℕ → ℝ`.
2. **Concrete heavy-tailed critical semigroup witnesses**:
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity` and
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity` instantiate
   existence on the heavy-tailed critical intensity sequences from
   `PaperLib.Probability.BranchingProcess.FractionalIntensity`.

## Main declarations

- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean`: existence of a
  continuous-time Markov branching semigroup `P : ℝ → ℕ → Measure ℕ` for any finite-mean Markov
  branching rate sequence `a`.
- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_critical`: existence of a continuous-time
  Markov branching semigroup `P : ℝ → ℕ → Measure ℕ` for any critical intensity sequence `a`.
- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity`: existence
  witness for $f_{\nu, a_0}(s) = a_0(1 - s)^{1 + \nu}$ ($0 < \nu < 1$, $0 < a_0$).
- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity`: existence
  witness for $f(s) = c_1(1 - s)^{1 + \nu} + c_2(1 - s)^{1 + 2\nu}$ ($0 < \nu < 1/2$,
  $c_1, c_2 > 0$).

## References

* A. Imomov, A. Meyliyev, *On application of slowly varying functions with remainder in the
  theory of Markov branching processes with mean one and infinite variance*, arXiv:2108.12180
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Existence of continuous-time Markov branching semigroups -/

section SemigroupExistence

/-- **Existence of continuous-time Markov branching semigroups from finite branching mean**:
any finite-mean Markov branching rate sequence `a : ℕ → ℝ` admits a transition family
`P : ℝ → ℕ → Measure ℕ` satisfying `ProbabilityTheory.IsMarkovBranchingSemigroup P a`. -/
theorem exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    ∃ P : ℝ → ℕ → Measure ℕ, IsMarkovBranchingSemigroup P a :=
  ⟨fun t i ↦ mbpTransitionMeasure a i t, ha.isMarkovBranchingSemigroup_mbpTransitionMeasure⟩

/-- **Existence of continuous-time Markov branching semigroups from critical intensities**:
for any intensity sequence `a : ℕ → ℝ` satisfying $0 < a_0 < -a_1 = \sum_{j \ne 1} a_j < \infty$
and criticality $\sum_{j=0}^\infty j a_j = 0$, there exists a transition family
`P : ℝ → ℕ → Measure ℕ` satisfying `ProbabilityTheory.IsMarkovBranchingSemigroup P a`. -/
theorem exists_isMarkovBranchingSemigroup_of_critical {a : ℕ → ℝ}
    (ha0 : 0 < a 0) (haj : ∀ j : ℕ, j ≠ 1 → 0 ≤ a j) (ha01 : a 0 < -a 1)
    (hsumm : Summable a) (htsum : ∑' j : ℕ, a j = 0)
    (hcrit : IsCriticalBranchingIntensity a) :
    ∃ P : ℝ → ℕ → Measure ℕ, IsMarkovBranchingSemigroup P a :=
  exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean
    ⟨⟨ha0, haj, hsumm, htsum, ha01⟩, hcrit.summable_nat_mul⟩

/-- Existence of a continuous-time Markov branching semigroup for
`ProbabilityTheory.fractionalBinomialIntensity` ($0 < \nu < 1$, $0 < a_0$). -/
theorem exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity {ν a₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    ∃ P : ℝ → ℕ → Measure ℕ, IsMarkovBranchingSemigroup P (fractionalBinomialIntensity ν a₀) :=
  exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean
    (isCriticalMBP_fractionalBinomialIntensity hν0 hν1 ha₀).hasFiniteBranchingMean

/-- Existence of a continuous-time Markov branching semigroup for
`ProbabilityTheory.twoTermFractionalIntensity` ($0 < \nu < 1/2$, $0 < c_1$, $0 < c_2$). -/
theorem exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ P : ℝ → ℕ → Measure ℕ,
      IsMarkovBranchingSemigroup P (twoTermFractionalIntensity ν c₁ c₂) :=
  exists_isMarkovBranchingSemigroup_of_hasFiniteBranchingMean
    (isCriticalMBP_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂).hasFiniteBranchingMean

end SemigroupExistence

end ProbabilityTheory

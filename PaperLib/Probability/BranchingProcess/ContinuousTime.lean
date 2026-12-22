module

public import PaperLib.Probability.BranchingProcess.ContinuousTime.Semigroup
public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Continuous-Time Markov Branching Semigroups and Kolmogorov Differential Equations
This module develops the analytical and measure-theoretic foundation of homogeneous continuous-time
Markov branching processes on canonical transition measures `P : ℝ → ℕ → Measure ℕ` and discrete
offspring intensities `a : ℕ → ℝ`, unifying the semigroup class interface with the canonical
rate/PGF hierarchy from `PaperLib.Probability.BranchingProcess.ContinuousTime.Defs` and
`PaperLib.Probability.BranchingProcess.ContinuousTime.Semigroup`:

1. **Continuous-time branching semigroups and infinitesimal generating functions**:
   `ProbabilityTheory.IsMarkovBranchingSemigroup` encoding the transition probability semigroup law,
   branching convolution-power identity $P_{ij}(t) = P_{1j}^{\ast i}(t)$, intensity balance
   $0 < a_0 < -a_1 = \sum_{j \ne 1} a_j < \infty$, and right derivative at $t = 0$;
   `ProbabilityTheory.IsCriticalBranchingIntensity` encoding finite zero net mean
   $\sum_{j=0}^\infty j a_j = 0$; canonical bridges to `IsMarkovBranchingRates`,
   `HasFiniteBranchingMean`, and `IsCriticalMBP` (including
   `HasFiniteBranchingMean.isMarkovBranchingSemigroup_mbpTransitionMeasure`); and real/complex
   generating functions `ProbabilityTheory.infinitesimalPGF` (factored onto
   `mbpInfinitesimalPGF`), `ProbabilityTheory.infinitesimalCPGF`, `ProbabilityTheory.mbpCPGF`,
   `ProbabilityTheory.mbpSurvivalPGF`, and `ProbabilityTheory.mbpSurvivalProb`.
2. **Discrete Scheffé $\ell^1(\mathbb{N})$ convergence and Kolmogorov equations**:
   $\ell^1(\mathbb{N})$ convergence of the difference quotients at $0^+$ yielding uniform
   convergence $(F_{\mathbb{C}}(\varepsilon; z) - z) / \varepsilon \to f_{\mathbb{C}}(z)$ on
   $\|z\| \le 1$, functional semigroup composition $F_{\mathbb{C}}(t + s; z) =
   F_{\mathbb{C}}(t; F_{\mathbb{C}}(s; z))$, the backward Kolmogorov differential equation
   $\partial_t F(t; z) = f(F(t; z))$ with global Gronwall uniqueness, the tail-sum factorization
   $f_{\mathbb{C}}(z) = (1 - z)(a_0 - \sum_{k \ge 1} c_k z^k)$, the forward Kolmogorov identity
   $f_{\mathbb{C}}(F_{\mathbb{C}}(t; z)) = f_{\mathbb{C}}(z)\,\partial_z F_{\mathbb{C}}(t; z)$ on
   $\|z\| < 1$, and $P_{11}(t) = f(1 - q(t)) / a_0$.

## Main declarations
- `ProbabilityTheory.IsMarkovBranchingSemigroup`,
  `ProbabilityTheory.IsCriticalBranchingIntensity`: continuous-time Markov branching semigroup and
  critical intensity predicates, with canonical bridges
  `ProbabilityTheory.IsMarkovBranchingSemigroup.isMarkovBranchingRates`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.hasFiniteBranchingMean`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.isCriticalMBP`,
  `ProbabilityTheory.IsCriticalMBP.isCriticalBranchingIntensity`, and
  `ProbabilityTheory.HasFiniteBranchingMean.isMarkovBranchingSemigroup_mbpTransitionMeasure`.
- `ProbabilityTheory.infinitesimalPGF`, `ProbabilityTheory.infinitesimalCPGF`,
  `ProbabilityTheory.mbpCPGF`, `ProbabilityTheory.mbpSurvivalPGF`,
  `ProbabilityTheory.mbpSurvivalProb`, `ProbabilityTheory.tailSumCoeff`: infinitesimal and
  transition generating functions, survival probabilities, and tail-sum coefficients.
- `ProbabilityTheory.IsMarkovBranchingSemigroup.tendsto_tsum_abs_mbp_sub_div_nhdsGT_zero`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.tendstoUniformlyOn_mbpCPGF_sub_div_closedBall`:
  $\ell^1(\mathbb{N})$ Scheffé convergence and uniform generating-function expansion at $0^+$.
- `ProbabilityTheory.IsMarkovBranchingSemigroup.mbpCPGF_add`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.hasDerivWithinAt_mbpCPGF_Ici`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.eqOn_Ici_of_hasDerivWithinAt_infinitesimalCPGF`:
  semigroup composition, backward Kolmogorov ODE, and global Gronwall uniqueness.
- `ProbabilityTheory.IsMarkovBranchingSemigroup.infinitesimalCPGF_eq_one_sub_mul`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.infinitesimalCPGF_mbpCPGF_eq_mul_deriv`,
  `ProbabilityTheory.IsMarkovBranchingSemigroup.mbp_real_one_one_eq_div`: tail-sum factorization,
  forward Kolmogorov identity, and exact formula for $P_{11}(t)$.

## References
* A. Imomov, A. Meyliyev, *On application of slowly varying functions with remainder in the
  theory of Markov branching processes with mean one and infinite variance*, arXiv:2108.12180
  (2021) (source licensed under CC BY 4.0). -/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Semigroup definitions, generating functions, and basic properties -/

section Definitions

/-- Predicate class asserting that `P : ℝ → ℕ → Measure ℕ` is a homogeneous continuous-time Markov
branching semigroup with transformation intensities `a : ℕ → ℝ`. -/
class IsMarkovBranchingSemigroup (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) : Prop where
  /-- Each transition measure at nonnegative time is a probability measure on `ℕ`. -/
  isProbabilityMeasure : ∀ t ≥ 0, ∀ i : ℕ, IsProbabilityMeasure (P t i)
  /-- Initial condition at `t = 0`: `P 0 i = δ_i`. -/
  zero_apply : ∀ i : ℕ, P 0 i = Measure.dirac i
  /-- Chapman–Kolmogorov semigroup equation for `t, s ≥ 0`. -/
  semigroup : ∀ t ≥ 0, ∀ s ≥ 0, ∀ i : ℕ, P (t + s) i = (P t i).bind (P s)
  /-- Continuous-time branching property `P_ij(t) = P_{1j}^{*i}(t)`. -/
  branching : ∀ t ≥ 0, ∀ i : ℕ, P t i = (P t 1).convolutionPower i
  /-- Positive extinction intensity `a_0 > 0`. -/
  a_zero_pos : 0 < a 0
  /-- Nonnegativity of off-diagonal intensities `a_j ≥ 0` for `j ≠ 1`. -/
  a_nonneg_of_ne_one : ∀ j : ℕ, j ≠ 1 → 0 ≤ a j
  /-- Strict upper bound `a_0 < -a_1` guaranteeing nontrivial branching (`∑_{j ≥ 2} a_j > 0`). -/
  a_zero_lt_neg_a_one : a 0 < -a 1
  /-- Absolute summability of the intensity sequence `a`. -/
  summable_a : Summable a
  /-- Conservation of total intensity mass `∑' j, a_j = 0`. -/
  tsum_a : ∑' j : ℕ, a j = 0
  /-- Infinitesimal transition expansion `P_{1j}(ε) = δ_{1j} + a_j ε + o(ε)` as `ε ↓ 0`. -/
  hasDerivWithinAt_zero :
    ∀ j : ℕ, HasDerivWithinAt (fun t : ℝ ↦ (P t 1).real {j}) (a j) (Set.Ici 0) 0

/-- Characterization of `ProbabilityTheory.IsMarkovBranchingSemigroup` by its defining axioms. -/
@[simp, grind =]
theorem isMarkovBranchingSemigroup_iff (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) :
    IsMarkovBranchingSemigroup P a ↔
      (∀ t ≥ 0, ∀ i : ℕ, IsProbabilityMeasure (P t i)) ∧
      (∀ i : ℕ, P 0 i = Measure.dirac i) ∧
      (∀ t ≥ 0, ∀ s ≥ 0, ∀ i : ℕ, P (t + s) i = (P t i).bind (P s)) ∧
      (∀ t ≥ 0, ∀ i : ℕ, P t i = (P t 1).convolutionPower i) ∧
      0 < a 0 ∧ (∀ j : ℕ, j ≠ 1 → 0 ≤ a j) ∧ a 0 < -a 1 ∧
      Summable a ∧ (∑' j : ℕ, a j = 0) ∧
      (∀ j : ℕ, HasDerivWithinAt (fun t : ℝ ↦ (P t 1).real {j}) (a j) (Set.Ici 0) 0) :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.zero_apply, h.semigroup, h.branching, h.a_zero_pos,
      h.a_nonneg_of_ne_one, h.a_zero_lt_neg_a_one, h.summable_a, h.tsum_a, h.hasDerivWithinAt_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Predicate class asserting that an intensity sequence `a : ℕ → ℝ` is critical (`m = 0`), i.e.
`j ↦ j * a_j` is summable with total sum `0`. -/
class IsCriticalBranchingIntensity (a : ℕ → ℝ) : Prop where
  /-- Summability of `j ↦ j * a_j`. -/
  summable_nat_mul : Summable (fun j : ℕ ↦ (j : ℝ) * a j)
  /-- Criticality identity `∑' j, j * a_j = 0`. -/
  tsum_nat_mul : ∑' j : ℕ, (j : ℝ) * a j = 0

/-- Characterization of `ProbabilityTheory.IsCriticalBranchingIntensity`. -/
@[simp, grind =]
theorem isCriticalBranchingIntensity_iff (a : ℕ → ℝ) :
    IsCriticalBranchingIntensity a ↔
      Summable (fun j : ℕ ↦ (j : ℝ) * a j) ∧ ∑' j : ℕ, (j : ℝ) * a j = 0 :=
  ⟨fun h ↦ ⟨h.summable_nat_mul, h.tsum_nat_mul⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Extract the canonical `IsMarkovBranchingRates` predicate from an
`IsMarkovBranchingSemigroup`. -/
theorem IsMarkovBranchingSemigroup.isMarkovBranchingRates {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) : IsMarkovBranchingRates a :=
  ⟨hP.a_zero_pos, hP.a_nonneg_of_ne_one, hP.summable_a, hP.tsum_a, hP.a_zero_lt_neg_a_one⟩

/-- Extract `HasFiniteBranchingMean` from an `IsMarkovBranchingSemigroup` with critical
intensity. -/
theorem IsMarkovBranchingSemigroup.hasFiniteBranchingMean {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    HasFiniteBranchingMean a :=
  ⟨hP.isMarkovBranchingRates, hcrit.summable_nat_mul⟩

/-- Extract the canonical `IsCriticalMBP` predicate from an `IsMarkovBranchingSemigroup` with
`IsCriticalBranchingIntensity`. -/
theorem IsMarkovBranchingSemigroup.isCriticalMBP {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    IsCriticalMBP a :=
  ⟨hP.hasFiniteBranchingMean hcrit, (branchingMean_def a).trans hcrit.tsum_nat_mul⟩

/-- Extract `IsCriticalBranchingIntensity` from the canonical `IsCriticalMBP` predicate. -/
theorem IsCriticalMBP.isCriticalBranchingIntensity {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    IsCriticalBranchingIntensity a :=
  ⟨ha.hasFiniteBranchingMean.summable_mul,
    (branchingMean_def a).symm.trans ha.branchingMean_eq_zero⟩

/-- Equivalence between `IsCriticalMBP a` and the conjunction of `IsMarkovBranchingRates a` and
`IsCriticalBranchingIntensity a`. -/
theorem isCriticalMBP_iff_isMarkovBranchingRates_and_isCriticalBranchingIntensity (a : ℕ → ℝ) :
    IsCriticalMBP a ↔ IsMarkovBranchingRates a ∧ IsCriticalBranchingIntensity a :=
  ⟨fun h ↦ ⟨h.hasFiniteBranchingMean.isMarkovBranchingRates, h.isCriticalBranchingIntensity⟩,
    fun ⟨hr, hc⟩ ↦ ⟨⟨hr, hc.summable_nat_mul⟩, (branchingMean_def a).trans hc.tsum_nat_mul⟩⟩

/-- Any finite-mean Markov branching rate sequence `a` induces an `IsMarkovBranchingSemigroup`
via the minimal Duhamel transition measures `mbpTransitionMeasure`. -/
theorem HasFiniteBranchingMean.isMarkovBranchingSemigroup_mbpTransitionMeasure {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) :
    IsMarkovBranchingSemigroup (fun t i ↦ mbpTransitionMeasure a i t) a := by
  refine ⟨fun t ht i ↦ isProbabilityMeasure_mbpTransitionMeasure ha i ht,
    fun i ↦ mbpTransitionMeasure_zero_time a i,
    fun t ht s hs i ↦ (mbpTransitionMeasure_add_time ha i ht hs).symm,
    fun t _ i ↦ by rw [mbpTransitionMeasure_def, mbpTransitionMeasure_one_ancestor],
    ha.isMarkovBranchingRates.a_zero_pos,
    fun j hj ↦ ha.isMarkovBranchingRates.nonneg_of_ne_one hj,
    ha.isMarkovBranchingRates.a_zero_lt_neg_a_one,
    ha.isMarkovBranchingRates.summable,
    ha.isMarkovBranchingRates.tsum_eq_zero,
    fun j ↦ ?_⟩
  simpa [mbpTransitionProb_def] using
    hasDerivWithinAt_mbpTransitionProb_one_zero ha.isMarkovBranchingRates j

/-- The real infinitesimal generating function $f(s) = \sum_{j=0}^\infty a_j s^j$. -/
@[expose] def infinitesimalPGF (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  mbpInfinitesimalPGF a s

/-- Definitional unfolding of `ProbabilityTheory.infinitesimalPGF`. -/
theorem infinitesimalPGF_def (a : ℕ → ℝ) (s : ℝ) :
    infinitesimalPGF a s = ∑' j : ℕ, a j * s ^ j :=
  mbpInfinitesimalPGF_apply a s

/-- Identification `infinitesimalPGF a s = mbpInfinitesimalPGF a s`. -/
theorem infinitesimalPGF_eq_mbpInfinitesimalPGF (a : ℕ → ℝ) (s : ℝ) :
    infinitesimalPGF a s = mbpInfinitesimalPGF a s := rfl

/-- The complex infinitesimal generating function
$f_{\mathbb{C}}(z) = \sum_{j=0}^\infty a_j z^j$. -/
@[expose] def infinitesimalCPGF (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (a j : ℂ) * z ^ j

/-- Definitional unfolding of `ProbabilityTheory.infinitesimalCPGF`. -/
theorem infinitesimalCPGF_def (a : ℕ → ℝ) (z : ℂ) :
    infinitesimalCPGF a z = ∑' j : ℕ, (a j : ℂ) * z ^ j := rfl

/-- The complex transition generating function
$F_{\mathbb{C}}(t; z) = \sum_{j=0}^\infty P_{1j}(t) z^j$ starting from one ancestor. -/
@[expose] def mbpCPGF (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, ((P t 1).real {j} : ℂ) * z ^ j

/-- Definitional unfolding of `ProbabilityTheory.mbpCPGF`. -/
theorem mbpCPGF_def (P : ℝ → ℕ → Measure ℕ) (t : ℝ) (z : ℂ) :
    mbpCPGF P t z = ∑' j : ℕ, ((P t 1).real {j} : ℂ) * z ^ j := rfl

/-- The survival generating function $R(t; s) = 1 - F(t; s)$ of a continuous-time Markov branching
semigroup. -/
@[expose] def mbpSurvivalPGF (P : ℝ → ℕ → Measure ℕ) (t s : ℝ) : ℝ :=
  1 - TauCeti.Probability.pgf id (P t 1) s

/-- Definitional unfolding of `ProbabilityTheory.mbpSurvivalPGF`. -/
theorem mbpSurvivalPGF_def (P : ℝ → ℕ → Measure ℕ) (t s : ℝ) :
    mbpSurvivalPGF P t s = 1 - TauCeti.Probability.pgf id (P t 1) s := rfl

/-- The survival probability $q(t) = R(t; 0) = 1 - P_{10}(t)$ at time $t$. -/
@[expose] def mbpSurvivalProb (P : ℝ → ℕ → Measure ℕ) (t : ℝ) : ℝ :=
  mbpSurvivalPGF P t 0

/-- Definitional unfolding of `ProbabilityTheory.mbpSurvivalProb`. -/
theorem mbpSurvivalProb_def (P : ℝ → ℕ → Measure ℕ) (t : ℝ) :
    mbpSurvivalProb P t = mbpSurvivalPGF P t 0 := rfl

end Definitions

section BasicAPI

private lemma summable_ite_eq_self {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    (k : ℕ) (c : G) : Summable (fun j : ℕ ↦ if j = k then c else 0) :=
  summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by simp_all

lemma IsMarkovBranchingSemigroup.a_one_neg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : a 1 < 0 :=
  hP.isMarkovBranchingRates.a_one_lt_zero

private lemma norm_a_eq_add_ite {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) (j : ℕ) :
    ‖a j‖ = a j + if j = 1 then 2 * (-a 1) else 0 := by
  by_cases hj : j = 1
  · subst hj; simp only [Real.norm_eq_abs, abs_of_neg ha.a_one_lt_zero, ↓reduceIte]; ring
  · simp only [Real.norm_eq_abs, abs_of_nonneg (ha.nonneg_of_ne_one hj), hj, ↓reduceIte, add_zero]

/-- Absolute summability of the transformation intensities `a` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.summable_norm_a {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    Summable (fun j : ℕ ↦ ‖a j‖) := by
  simpa only [Real.norm_eq_abs] using ha.summable_abs

/-- Absolute summability of the transformation intensities `a` in a Markov branching semigroup. -/
theorem IsMarkovBranchingSemigroup.summable_norm_a {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : Summable (fun j : ℕ ↦ ‖a j‖) :=
  hP.isMarkovBranchingRates.summable_norm_a

/-- Total $\ell^1$ mass of the transformation intensities: $\sum_{j=0}^\infty |a_j| = -2 a_1$. -/
theorem IsMarkovBranchingRates.tsum_norm_a {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    ∑' j : ℕ, ‖a j‖ = 2 * (-a 1) := by
  rw [tsum_congr (norm_a_eq_add_ite ha),
    Summable.tsum_add ha.summable (summable_ite_eq_self 1 (2 * (-a 1))), ha.tsum_eq_zero,
    zero_add, tsum_ite_eq 1 (fun _ ↦ 2 * (-a 1))]

/-- Total $\ell^1$ mass of the transformation intensities: $\sum_{j=0}^\infty |a_j| = -2 a_1$. -/
theorem IsMarkovBranchingSemigroup.tsum_norm_a {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : ∑' j : ℕ, ‖a j‖ = 2 * (-a 1) :=
  hP.isMarkovBranchingRates.tsum_norm_a

/-- Summability of `j ↦ a_j * s^j` for `|s| ≤ 1` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.summable_a_mul_pow {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |s| ≤ 1) : Summable (fun j : ℕ ↦ a j * s ^ j) :=
  summable_mbpInfinitesimalPGF ha hs

/-- Summability of `j ↦ a_j * s^j` for `|s| ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.summable_a_mul_pow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {s : ℝ} (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ a j * s ^ j) :=
  hP.isMarkovBranchingRates.summable_a_mul_pow hs

/-- Summability of `j ↦ (a_j : ℂ) * z^j` on `‖z‖ ≤ 1` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.summable_a_cpow {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable (fun j : ℕ ↦ (a j : ℂ) * z ^ j) :=
  Summable.of_norm <| ha.summable_norm_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Summability of `j ↦ (a_j : ℂ) * z^j` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.summable_a_cpow {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun j : ℕ ↦ (a j : ℂ) * z ^ j) :=
  hP.isMarkovBranchingRates.summable_a_cpow hz

@[simp, grind =]
theorem infinitesimalPGF_zero (a : ℕ → ℝ) : infinitesimalPGF a 0 = a 0 :=
  mbpInfinitesimalPGF_zero a

theorem IsMarkovBranchingRates.infinitesimalPGF_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    infinitesimalPGF a 1 = 0 := mbpInfinitesimalPGF_one ha

theorem IsMarkovBranchingSemigroup.infinitesimalPGF_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : infinitesimalPGF a 1 = 0 :=
  hP.isMarkovBranchingRates.infinitesimalPGF_one

@[simp, grind =]
theorem infinitesimalCPGF_zero (a : ℕ → ℝ) : infinitesimalCPGF a 0 = a 0 := by
  rw [infinitesimalCPGF_def, tsum_eq_single 0]; exacts [by simp, fun j hj ↦ by simp [hj]]

theorem IsMarkovBranchingRates.infinitesimalCPGF_one {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    infinitesimalCPGF a 1 = 0 := by
  simp only [infinitesimalCPGF_def, one_pow, mul_one, ← Complex.ofReal_tsum, ha.tsum_eq_zero,
    Complex.ofReal_zero]

theorem IsMarkovBranchingSemigroup.infinitesimalCPGF_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : infinitesimalCPGF a 1 = 0 :=
  hP.isMarkovBranchingRates.infinitesimalCPGF_one

/-- Real-to-complex bridge for `infinitesimalCPGF` on `ℝ` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.infinitesimalCPGF_ofReal {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs : |s| ≤ 1) : infinitesimalCPGF a (s : ℂ) = (infinitesimalPGF a s : ℂ) := by
  rw [infinitesimalCPGF_def, infinitesimalPGF_def]
  have hsum := Complex.ofRealCLM.map_tsum (ha.summable_a_mul_pow hs)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using hsum.symm

/-- Real-to-complex bridge for `infinitesimalCPGF` on `ℝ`. -/
theorem IsMarkovBranchingSemigroup.infinitesimalCPGF_ofReal {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {s : ℝ} (hs : |s| ≤ 1) :
    infinitesimalCPGF a (s : ℂ) = (infinitesimalPGF a s : ℂ) :=
  hP.isMarkovBranchingRates.infinitesimalCPGF_ofReal hs

/-- Norm bound `‖infinitesimalCPGF a z‖ ≤ -2 a_1` on `‖z‖ ≤ 1` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.norm_infinitesimalCPGF_le {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖infinitesimalCPGF a z‖ ≤ 2 * (-a 1) := by
  rw [infinitesimalCPGF_def, ← ha.tsum_norm_a]
  refine (norm_tsum_le_tsum_norm (ha.summable_a_cpow hz).norm).trans ?_
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (ha.summable_a_cpow hz).norm ha.summable_norm_a
  rw [norm_mul, Complex.norm_real, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- Norm bound `‖infinitesimalCPGF a z‖ ≤ -2 a_1` on `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.norm_infinitesimalCPGF_le {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖infinitesimalCPGF a z‖ ≤ 2 * (-a 1) :=
  hP.isMarkovBranchingRates.norm_infinitesimalCPGF_le hz

/-- Continuity of `infinitesimalCPGF a` on the closed unit disk `‖z‖ ≤ 1` under
`IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.continuousOn_infinitesimalCPGF {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) :
    ContinuousOn (infinitesimalCPGF a) (Metric.closedBall (0 : ℂ) 1) := by
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ j ∈ s, (a j : ℂ) * z ^ j)
      (infinitesimalCPGF a) atTop (Metric.closedBall (0 : ℂ) 1) := by
    refine tendstoUniformlyOn_tsum ha.summable_norm_a fun j z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  exact hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun j _ ↦ continuousOn_const.mul (continuousOn_pow j)).frequently)

/-- Continuity of `infinitesimalCPGF a` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.continuousOn_infinitesimalCPGF {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) :
    ContinuousOn (infinitesimalCPGF a) (Metric.closedBall (0 : ℂ) 1) :=
  hP.isMarkovBranchingRates.continuousOn_infinitesimalCPGF

private lemma summable_measureReal_cpow (ν : Measure ℕ) [IsFiniteMeasure ν] {z : ℂ}
    (hz : ‖z‖ ≤ 1) : Summable (fun j : ℕ ↦ (ν.real {j} : ℂ) * z ^ j) := by
  have h1 : Summable (fun j : ℕ ↦ ν.real {j}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := ν) (1 : ℝ))
  refine Summable.of_norm <| h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg _) hz)

/-- Real-to-complex bridge identifying `mbpCPGF P t (s : ℂ)` with `TauCeti.Probability.pgf` on
`[-1, 1]`. -/
theorem IsMarkovBranchingSemigroup.mbpCPGF_ofReal {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    mbpCPGF P t (s : ℂ) = (TauCeti.Probability.pgf id (P t 1) s : ℂ) := by
  let _ := hP.isProbabilityMeasure t ht 1
  rw [mbpCPGF_def, TauCeti.Probability.pgf_eq_tsum (P t 1) hs]
  have hsum : Summable (fun j : ℕ ↦ (P t 1).real {j} * s ^ j) :=
    (TauCeti.Probability.hasSum_pgf (P t 1) hs).summable
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
    (Complex.ofRealCLM.map_tsum hsum).symm

/-- Contraction bound `‖mbpCPGF P t z‖ ≤ 1` on `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.norm_mbpCPGF_le_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖mbpCPGF P t z‖ ≤ 1 := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hsum : Summable (fun j : ℕ ↦ (P t 1).real {j}) := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P t 1) (1 : ℝ))
  have htsum : ∑' j : ℕ, (P t 1).real {j} = 1 := by
    simpa [TauCeti.Probability.pgf_one] using
      (TauCeti.Probability.hasSum_pgf (P t 1) (t := 1) (by simp)).tsum_eq
  rw [mbpCPGF_def, ← htsum]
  refine (norm_tsum_le_tsum_norm (summable_measureReal_cpow (P t 1) hz).norm).trans ?_
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_measureReal_cpow (P t 1) hz).norm hsum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg _) hz)

theorem IsMarkovBranchingSemigroup.mbpCPGF_zero_time {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (z : ℂ) : mbpCPGF P 0 z = z := by
  rw [mbpCPGF_def, hP.zero_apply 1, tsum_eq_single 1]
  · simp
  · intro j hj; simp [Ne.symm hj]

theorem IsMarkovBranchingSemigroup.mbpCPGF_one {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) : mbpCPGF P t 1 = 1 := by
  let _ := hP.isProbabilityMeasure t ht 1
  simpa only [TauCeti.Probability.pgf_one, probReal_univ, Complex.ofReal_one] using
    hP.mbpCPGF_ofReal ht (s := 1) (by norm_num)

theorem IsMarkovBranchingSemigroup.mbpSurvivalPGF_zero_time {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (s : ℝ) : mbpSurvivalPGF P 0 s = 1 - s := by
  simp [mbpSurvivalPGF_def, hP.zero_apply 1, TauCeti.Probability.pgf_def]

theorem IsMarkovBranchingSemigroup.mbpSurvivalProb_zero_time {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : mbpSurvivalProb P 0 = 1 := by
  simp [mbpSurvivalProb_def, hP.mbpSurvivalPGF_zero_time]

theorem IsMarkovBranchingSemigroup.mbpSurvivalPGF_one_eq_zero {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) :
    mbpSurvivalPGF P t 1 = 0 := by
  let _ := hP.isProbabilityMeasure t ht 1
  simp [mbpSurvivalPGF_def]

/-- Global Lipschitz bound on the closed unit disk for `infinitesimalCPGF a` under
`IsCriticalMBP a`. -/
theorem IsCriticalMBP.lipschitzOn_infinitesimalCPGF {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    LipschitzOnWith (Real.toNNReal (2 * (-a 1))) (infinitesimalCPGF a)
      (Metric.closedBall (0 : ℂ) 1) := by
  have hr := ha.hasFiniteBranchingMean.isMarkovBranchingRates
  have hsum_j : Summable (fun j : ℕ ↦ (j : ℝ) * ‖a j‖) := by
    have heq : (fun j : ℕ ↦ (j : ℝ) * ‖a j‖) =
        fun j : ℕ ↦ (j : ℝ) * a j + if j = 1 then 2 * (-a 1) else 0 := by
      funext j
      rw [norm_a_eq_add_ite hr j, mul_add]
      congr 1
      split_ifs with hj
      · subst hj; ring
      · simp
    rw [heq]
    exact ha.hasFiniteBranchingMean.summable_mul.add (summable_ite_eq_self 1 (2 * (-a 1)))
  have htsum_j : ∑' j : ℕ, (j : ℝ) * ‖a j‖ = 2 * (-a 1) := by
    have heq : (fun j : ℕ ↦ (j : ℝ) * ‖a j‖) =
        fun j : ℕ ↦ (j : ℝ) * a j + if j = 1 then 2 * (-a 1) else 0 := by
      funext j
      rw [norm_a_eq_add_ite hr j, mul_add]
      congr 1
      split_ifs with hj
      · subst hj; ring
      · simp
    rw [heq, Summable.tsum_add ha.hasFiniteBranchingMean.summable_mul
        (summable_ite_eq_self 1 (2 * (-a 1))),
      ← branchingMean_def, ha.branchingMean_eq_zero, zero_add,
      tsum_ite_eq 1 (fun _ ↦ 2 * (-a 1))]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro w₁ hw₁ w₂ hw₂
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  rw [Complex.dist_eq, infinitesimalCPGF_def, infinitesimalCPGF_def,
    ← Summable.tsum_sub (hr.summable_a_cpow hw₁) (hr.summable_a_cpow hw₂),
    Real.coe_toNNReal _ (by linarith [hr.a_one_lt_zero]), ← htsum_j, ← tsum_mul_right]
  have hdiff_summ : Summable (fun j : ℕ ↦ (a j : ℂ) * (w₁ ^ j - w₂ ^ j)) :=
    ((hr.summable_a_cpow hw₁).sub (hr.summable_a_cpow hw₂)).congr fun j ↦ by ring
  have hsub_eq : (∑' j : ℕ, ((a j : ℂ) * w₁ ^ j - (a j : ℂ) * w₂ ^ j)) =
      ∑' j : ℕ, (a j : ℂ) * (w₁ ^ j - w₂ ^ j) := tsum_congr fun j ↦ by ring
  rw [hsub_eq]
  refine (norm_tsum_le_tsum_norm hdiff_summ.norm).trans ?_
  refine Summable.tsum_le_tsum (fun j ↦ ?_) hdiff_summ.norm (hsum_j.mul_right _)
  rw [norm_mul, Complex.norm_real]
  have hpow_le : ‖w₁ ^ j - w₂ ^ j‖ ≤ (j : ℝ) * ‖w₁ - w₂‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, show w₁ ^ j * w₁ - w₂ ^ j * w₂ =
        (w₁ ^ j - w₂ ^ j) * w₁ + w₂ ^ j * (w₁ - w₂) by ring]
      calc ‖(w₁ ^ j - w₂ ^ j) * w₁ + w₂ ^ j * (w₁ - w₂)‖
          ≤ ‖(w₁ ^ j - w₂ ^ j) * w₁‖ + ‖w₂ ^ j * (w₁ - w₂)‖ := norm_add_le _ _
        _ = ‖w₁ ^ j - w₂ ^ j‖ * ‖w₁‖ + ‖w₂‖ ^ j * ‖w₁ - w₂‖ := by rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ((j : ℝ) * ‖w₁ - w₂‖) * 1 + 1 * ‖w₁ - w₂‖ :=
            add_le_add (mul_le_mul ih hw₁ (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw₂) (norm_nonneg _))
        _ = ((j + 1 : ℕ) : ℝ) * ‖w₁ - w₂‖ := by push_cast; ring
  calc ‖a j‖ * ‖w₁ ^ j - w₂ ^ j‖
      ≤ ‖a j‖ * ((j : ℝ) * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    _ = (j : ℝ) * ‖a j‖ * dist w₁ w₂ := by rw [Complex.dist_eq]; ring

/-- Global Lipschitz bound on the closed unit disk for `infinitesimalCPGF a` when `a` has critical
finite mean. -/
theorem IsMarkovBranchingSemigroup.lipschitzOn_infinitesimalCPGF {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    LipschitzOnWith (Real.toNNReal (2 * (-a 1))) (infinitesimalCPGF a)
      (Metric.closedBall (0 : ℂ) 1) :=
  (hP.isCriticalMBP hcrit).lipschitzOn_infinitesimalCPGF

end BasicAPI

/-! ### 2. Discrete Scheffé convergence, semigroup composition, and backward Kolmogorov ODE -/

section ScheffeAndBackwardODE

/-- Discrete Scheffé convergence in $\ell^1(\mathbb{N})$ at $t = 0^+$:
$\sum_{j=0}^\infty \left|\frac{P_{1j}(\varepsilon) - \delta_{1j}}{\varepsilon} - a_j\right| \to 0$
as $\varepsilon \to 0^+$. -/
theorem IsMarkovBranchingSemigroup.tendsto_tsum_abs_mbp_sub_div_nhdsGT_zero
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) :
    Tendsto (fun ε : ℝ ↦ ∑' j : ℕ,
      |((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let d : ℝ → ℕ → ℝ := fun ε j ↦ ((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε
  have hpt : ∀ j : ℕ, Tendsto (fun ε : ℝ ↦ d ε j) (𝓝[>] (0 : ℝ)) (𝓝 (a j)) := fun j ↦ by
    have hd := (hasDerivWithinAt_iff_tendsto_slope.mp (hP.hasDerivWithinAt_zero j)).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {(0 : ℝ)} from
        fun x hx ↦ ⟨hx.le, hx.ne'⟩))
    refine hd.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [d]
    simp only [slope_def_module, sub_zero, hP.zero_apply 1, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul, div_eq_inv_mul,
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    by_cases hj : j = 1 <;> simp [hj, eq_comm]
  have hsum_d : ∀ ε > (0 : ℝ), Summable (fun j : ℕ ↦ d ε j) ∧ ∑' j : ℕ, d ε j = 0 := fun ε hε ↦ by
    let _ := hP.isProbabilityMeasure ε hε.le 1
    have hP1 : Summable (fun j : ℕ ↦ (P ε 1).real {j}) := by
      simpa using summable_measureReal_mul_norm_of_integrable
        (integrable_const (μ := P ε 1) (1 : ℝ))
    have hP1_tsum : ∑' j : ℕ, (P ε 1).real {j} = 1 := by
      simpa [TauCeti.Probability.pgf_one] using
        (TauCeti.Probability.hasSum_pgf (P ε 1) (t := 1) (by simp)).tsum_eq
    have heq : (fun j : ℕ ↦ d ε j) =
        fun j ↦ ((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) * ε⁻¹ := by
      funext j; simp only [d, div_eq_mul_inv]
    rw [heq]
    have hsub := hP1.sub (summable_ite_eq_self 1 (1 : ℝ))
    refine ⟨hsub.mul_right ε⁻¹, ?_⟩
    rw [tsum_mul_right, hP1.tsum_sub (summable_ite_eq_self 1 (1 : ℝ)), hP1_tsum,
      tsum_ite_eq 1 (fun _ ↦ (1 : ℝ)), sub_self, zero_mul]
  let g : ℝ → ℕ → ℝ := fun ε j ↦ if j = 1 then 0 else max (a j - d ε j) 0
  have hg_le : ∀ ε > (0 : ℝ), ∀ j : ℕ, ‖g ε j‖ ≤ ‖a j‖ := fun ε hε j ↦ by
    dsimp only [g]
    split_ifs with hj
    · rw [norm_zero]; exact norm_nonneg _
    · have hd_nn : 0 ≤ d ε j := by
        simp only [d, hj, ↓reduceIte, sub_zero]
        exact div_nonneg measureReal_nonneg hε.le
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs,
        abs_of_nonneg (hP.a_nonneg_of_ne_one j hj)]
      exact max_le (by linarith) (hP.a_nonneg_of_ne_one j hj)
  have hg_tend : Tendsto (fun ε : ℝ ↦ ∑' j : ℕ, g ε j) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' j : ℕ, (0 : ℝ) := tsum_zero.symm
    conv_rhs => rw [h0]
    refine tendsto_tsum_of_dominated_convergence (bound := fun j ↦ ‖a j‖) hP.summable_norm_a
      (fun j ↦ ?_) ?_
    · dsimp only [g]
      split_ifs with hj
      · exact tendsto_const_nhds
      · simpa only [sub_self, max_self] using ((tendsto_const_nhds (x := a j)).sub (hpt j)).max
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hg_le ε hε
  have hidentity : ∀ ε > (0 : ℝ),
      (∑' j : ℕ, |d ε j - a j|) = |d ε 1 - a 1| - (d ε 1 - a 1) + 2 * ∑' j : ℕ, g ε j := by
    intro ε hε
    have hd_summ := (hsum_d ε hε).1
    have hd_tsum := (hsum_d ε hε).2
    have h_2g_summ : Summable (fun j : ℕ ↦ 2 * g ε j) :=
      (hP.summable_norm_a.of_nonneg_of_le (fun j ↦ by
        dsimp only [g]; split_ifs <;> [exact le_rfl; exact le_max_right _ _])
        (fun j ↦ by
          have := hg_le ε hε j
          rwa [Real.norm_of_nonneg (by
            dsimp only [g]
            split_ifs <;> [exact le_rfl; exact le_max_right _ _])] at this)).mul_left 2
    have h_term : ∀ j : ℕ, |d ε j - a j| =
        (if j = 1 then |d ε 1 - a 1| - (d ε 1 - a 1) else 0) + (d ε j - a j) + 2 * g ε j := by
      intro j
      dsimp only [g]
      split_ifs with hj
      · subst hj; ring
      · have hd_nn : 0 ≤ d ε j := by
          simp only [d, hj, ↓reduceIte, sub_zero]
          exact div_nonneg measureReal_nonneg hε.le
        rcases le_total (d ε j) (a j) with hda | had
        · rw [abs_of_nonpos (sub_nonpos.mpr hda), max_eq_left (sub_nonneg.mpr hda)]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr had), max_eq_right (sub_nonpos.mpr had)]; ring
    rw [tsum_congr h_term, Summable.tsum_add
        ((summable_ite_eq_self 1 _).add (hd_summ.sub hP.summable_a)) h_2g_summ,
      Summable.tsum_add (summable_ite_eq_self 1 _) (hd_summ.sub hP.summable_a),
      tsum_ite_eq 1 _, hd_summ.tsum_sub hP.summable_a, hd_tsum,
      hP.tsum_a, sub_self, add_zero, tsum_mul_left]
  have h1 : Tendsto (fun ε : ℝ ↦ |d ε 1 - a 1| - (d ε 1 - a 1) + 2 * ∑' j : ℕ, g ε j)
      (𝓝[>] (0 : ℝ)) (𝓝 (|a 1 - a 1| - (a 1 - a 1) + 2 * 0)) :=
    (((hpt 1).sub_const _).abs.sub ((hpt 1).sub_const _)).add (hg_tend.const_mul 2)
  rw [sub_self, abs_zero, sub_zero, mul_zero, add_zero] at h1
  exact h1.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ (hidentity ε hε).symm)

/-- Uniform convergence of `(F_ℂ(ε; z) - z) / ε` to `f_ℂ(z)` on the closed unit disk as `ε → 0⁺`. -/
theorem IsMarkovBranchingSemigroup.tendstoUniformlyOn_mbpCPGF_sub_div_closedBall
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) :
    TendstoUniformlyOn (fun ε z ↦ (mbpCPGF P ε z - z) / (ε : ℂ)) (infinitesimalCPGF a)
      (𝓝[>] (0 : ℝ)) (Metric.closedBall (0 : ℂ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin,
    hP.tendsto_tsum_abs_mbp_sub_div_nhdsGT_zero.eventually (gt_mem_nhds hδ)] with ε (hε : 0 < ε)
    hsum z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let _ := hP.isProbabilityMeasure ε hε.le 1
  have hP1_sum : Summable (fun j : ℕ ↦ ((P ε 1).real {j} : ℂ) * z ^ j) :=
    summable_measureReal_cpow (P ε 1) hz
  have hite_sum : Summable (fun j : ℕ ↦ (if j = 1 then (1 : ℂ) else 0) * z ^ j) :=
    (summable_ite_eq_self 1 z).congr fun j ↦ by split_ifs with hj <;> simp [hj]
  have hite_val : ∑' j : ℕ, (if j = 1 then (1 : ℂ) else 0) * z ^ j = z := by
    rw [tsum_eq_single 1]
    · simp
    · intro j hj; simp [hj]
  have hquot : (mbpCPGF P ε z - z) / (ε : ℂ) =
      ∑' j : ℕ, ((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε : ℝ) : ℂ) * z ^ j := by
    rw [mbpCPGF_def]
    nth_rw 2 [← hite_val]
    rw [← hP1_sum.tsum_sub hite_sum, ← tsum_div_const]
    refine tsum_congr fun j ↦ ?_
    split_ifs with hj
    · subst hj; simp; ring
    · simp; ring
  have hq_sum : Summable (fun j : ℕ ↦
      ((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε : ℝ) : ℂ) * z ^ j) :=
    ((hP1_sum.sub hite_sum).div_const (ε : ℂ)).congr fun j ↦ by
      split_ifs with hj
      · subst hj; simp; ring
      · simp; ring
  have hdiff_sum : Summable (fun j : ℕ ↦
      (((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j : ℝ) : ℂ) * z ^ j)) :=
    (hq_sum.sub (hP.summable_a_cpow hz)).congr fun j ↦ by push_cast; ring
  have hnorm_sum : Summable (fun j : ℕ ↦
      |((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j|) := by
    have hP1r : Summable (fun j : ℕ ↦ (P ε 1).real {j}) := by
      simpa using summable_measureReal_mul_norm_of_integrable
        (integrable_const (μ := P ε 1) (1 : ℝ))
    have hd : Summable (fun j : ℕ ↦
        ((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε) :=
      (hP1r.sub (summable_ite_eq_self 1 (1 : ℝ))).div_const ε
    exact (hd.sub hP.summable_a).abs
  rw [dist_comm, Complex.dist_eq, hquot, infinitesimalCPGF_def,
    ← hq_sum.tsum_sub (hP.summable_a_cpow hz)]
  calc ‖∑' j : ℕ, (((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε : ℝ) : ℂ) * z ^ j -
        (a j : ℂ) * z ^ j)‖
      = ‖∑' j : ℕ,
          (((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j : ℝ) : ℂ) * z ^ j)‖ := by
        congr 1; exact tsum_congr fun j ↦ by push_cast; ring
    _ ≤ ∑' j : ℕ,
          ‖(((((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j : ℝ) : ℂ) * z ^ j)‖ :=
        norm_tsum_le_tsum_norm hdiff_sum.norm
    _ ≤ ∑' j : ℕ, |((P ε 1).real {j} - (if j = 1 then (1 : ℝ) else 0)) / ε - a j| := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hdiff_sum.norm hnorm_sum
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ < δ := hsum

private lemma integral_cpow_eq_mbpCPGF (ν : Measure ℕ) [IsProbabilityMeasure ν] {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ∫ j : ℕ, z ^ j ∂ν = ∑' j : ℕ, (ν.real {j} : ℂ) * z ^ j := by
  have hint : Integrable (fun j : ℕ ↦ z ^ j) ν :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun j ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hz)
  rw [integral_countable hint]
  refine tsum_congr fun j ↦ ?_
  rw [Complex.real_smul]

private lemma integral_cpow_conv (μ ν : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∫ j : ℕ, z ^ j ∂(μ ∗ ν) = (∫ j : ℕ, z ^ j ∂μ) * (∫ j : ℕ, z ^ j ∂ν) := by
  have hint : Integrable (fun j : ℕ ↦ z ^ j) (μ ∗ ν) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun j ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hz)
  rw [integral_conv hint]
  simp_rw [pow_add, integral_const_mul, integral_mul_const]

private lemma integral_cpow_convolutionPower (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∫ j : ℕ, z ^ j ∂(μ.convolutionPower k) = (∫ j : ℕ, z ^ j ∂μ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Measure.convolutionPower_succ, integral_cpow_conv _ _ hz, ih, pow_succ]

/-- Semigroup functional composition identity for `mbpCPGF`:
$F_{\mathbb{C}}(t + s; z) = F_{\mathbb{C}}(t; F_{\mathbb{C}}(s; z))$ for `t, s ≥ 0` and
`‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.mbpCPGF_add {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    mbpCPGF P (t + s) z = mbpCPGF P t (mbpCPGF P s z) := by
  let _ := hP.isProbabilityMeasure t ht 1
  let _ := hP.isProbabilityMeasure s hs 1
  let _ := hP.isProbabilityMeasure (t + s) (add_nonneg ht hs) 1
  have hint : Integrable (fun j : ℕ ↦ z ^ j) (P (t + s) 1) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun j ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hz)
  rw [mbpCPGF_def, ← integral_cpow_eq_mbpCPGF (P (t + s) 1) hz, hP.semigroup t ht s hs 1]
  rw [Measure.integral_bind (measurable_of_countable _).aemeasurable (by
    rwa [← hP.semigroup t ht s hs 1])]
  have hinner : ∀ k : ℕ, ∫ m : ℕ, z ^ m ∂P s k = (mbpCPGF P s z) ^ k := fun k ↦ by
    rw [hP.branching s hs k, integral_cpow_convolutionPower (P s 1) k hz,
      integral_cpow_eq_mbpCPGF (P s 1) hz, ← mbpCPGF_def]
  simp_rw [hinner]
  rw [integral_cpow_eq_mbpCPGF (P t 1) (hP.norm_mbpCPGF_le_one hs hz), ← mbpCPGF_def]

/-- Real semigroup composition identity for `TauCeti.Probability.pgf` of a continuous-time
Markov branching semigroup on `[-1, 1]`. -/
theorem IsMarkovBranchingSemigroup.pgf_mbp_add {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {r : ℝ}
    (hr : |r| ≤ 1) :
    TauCeti.Probability.pgf id (P (t + s) 1) r =
      TauCeti.Probability.pgf id (P t 1) (TauCeti.Probability.pgf id (P s 1) r) := by
  let _ := hP.isProbabilityMeasure s hs 1
  have hr' : |TauCeti.Probability.pgf id (P s 1) r| ≤ 1 := abs_pgf_le_one (P s 1) hr
  have hC := hP.mbpCPGF_add ht hs (z := (r : ℂ)) (by simpa [Complex.norm_real] using hr)
  rw [hP.mbpCPGF_ofReal (add_nonneg ht hs) hr, hP.mbpCPGF_ofReal hs hr,
    hP.mbpCPGF_ofReal ht hr'] at hC
  exact Complex.ofReal_injective hC

private lemma hasDerivWithinAt_mbpCPGF_right {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpCPGF P u z) (infinitesimalCPGF a (mbpCPGF P t z))
      (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope : Tendsto (fun u : ℝ ↦ (mbpCPGF P (u - t) (mbpCPGF P t z) - mbpCPGF P t z) /
      ((u - t : ℝ) : ℂ)) (𝓝[>] t) (𝓝 (infinitesimalCPGF a (mbpCPGF P t z))) := by
    have hunif := Metric.tendstoUniformlyOn_iff.mp hP.tendstoUniformlyOn_mbpCPGF_sub_div_closedBall
    have hpt : Tendsto (fun ε : ℝ ↦ (mbpCPGF P ε (mbpCPGF P t z) - mbpCPGF P t z) / (ε : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (infinitesimalCPGF a (mbpCPGF P t z))) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      obtain ⟨r, hr, hball⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hunif δ hδ))
      refine ⟨r, hr, fun ε hε_pos hε_lt ↦ ?_⟩
      rw [dist_comm]
      exact hball (by simpa using hε_lt) hε_pos (mbpCPGF P t z)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hP.norm_mbpCPGF_le_one ht hz)
    have hshift : Tendsto (fun u : ℝ ↦ u - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨?_, eventually_mem_nhdsWithin.mono fun u hu ↦ sub_pos.mpr hu⟩
      simpa only [id_eq, sub_self] using
        ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).sub
          (tendsto_const_nhds (x := t))).mono_left nhdsWithin_le_nhds
    exact hpt.comp hshift
  refine (hslope.mono_left (nhdsWithin_mono t (show Set.Ici t \ {t} ⊆ Set.Ioi t from
    fun u hu ↦ hu.1.lt_of_ne (Ne.symm hu.2)))).congr'
    (eventually_mem_nhdsWithin.mono fun u (hu : u ∈ Set.Ici t \ {t}) ↦ ?_)
  have hut : t < u := hu.1.lt_of_ne (Ne.symm hu.2)
  dsimp only [Function.comp_apply, slope_def_module]
  rw [← hP.mbpCPGF_add (sub_pos.mpr hut).le ht hz, sub_add_cancel, Complex.real_smul,
    Complex.ofReal_inv, div_eq_inv_mul]

/-- **Backward Kolmogorov differential equation** on `[0, ∞)` for `mbpCPGF`:
$\partial_t F_{\mathbb{C}}(t; z) = f_{\mathbb{C}}(F_{\mathbb{C}}(t; z))$ for all `t ≥ 0` and
`‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.hasDerivWithinAt_mbpCPGF_Ici {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpCPGF P u z) (infinitesimalCPGF a (mbpCPGF P t z))
      (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hasDerivWithinAt_mbpCPGF_right hP le_rfl hz
  have hright := hasDerivWithinAt_mbpCPGF_right hP ht_pos.le hz
  have hunif := Metric.tendstoUniformlyOn_iff.mp hP.tendstoUniformlyOn_mbpCPGF_sub_div_closedBall
  have hleft : HasDerivWithinAt (fun u : ℝ ↦ mbpCPGF P u z) (infinitesimalCPGF a (mbpCPGF P t z))
      (Set.Iic t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hcont : ContinuousWithinAt (infinitesimalCPGF a) (Metric.closedBall (0 : ℂ) 1)
        (mbpCPGF P t z) :=
      hP.continuousOn_infinitesimalCPGF (mbpCPGF P t z)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hP.norm_mbpCPGF_le_one ht hz)
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.mp hcont (δ / 2) (half_pos hδ)
    obtain ⟨r₁, hr₁, hr₁_unif⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hunif (min (δ / 2) 1) (lt_min (half_pos hδ) one_pos)))
    let M : ℝ := 2 * (-a 1) + 1
    have hM_pos : 0 < M := by linarith [hP.a_one_neg]
    refine ⟨min (min t r₁) (η / M), lt_min (lt_min ht_pos hr₁) (div_pos hη hM_pos),
      fun u hu_lt hu_dist ↦ ?_⟩
    have hut : u < t := lt_of_le_of_ne hu_lt.1 hu_lt.2
    have hε_pos : 0 < t - u := sub_pos.mpr hut
    have hdist_eq : dist u t = t - u := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hut)]; ring
    rw [hdist_eq] at hu_dist
    have hε_lt_min : t - u < min t r₁ := lt_of_lt_of_le hu_dist (min_le_left _ _)
    have hu_nn : 0 ≤ u := by linarith [min_le_left t r₁]
    have hε_lt_r₁ : t - u < r₁ := lt_of_lt_of_le hε_lt_min (min_le_right _ _)
    have hε_lt_ηM : (t - u) * M < η :=
      (lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le hu_dist (min_le_right _ _))
    let w : ℂ := mbpCPGF P u z
    have hw_mem : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hP.norm_mbpCPGF_le_one hu_nn hz
    have h1 := hr₁_unif (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_r₁) hε_pos w hw_mem
    have hdiff_mem : ‖mbpCPGF P (t - u) w - w‖ / (t - u) - ‖infinitesimalCPGF a w‖ ≤ 1 := by
      have hsub := norm_sub_norm_le ((mbpCPGF P (t - u) w - w) / ((t - u : ℝ) : ℂ))
        (infinitesimalCPGF a w)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] at hsub
      have h1' : ‖(mbpCPGF P (t - u) w - w) / ((t - u : ℝ) : ℂ) - infinitesimalCPGF a w‖ < 1 := by
        rw [dist_comm, Complex.dist_eq] at h1
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      linarith
    have hw_dist : dist w (mbpCPGF P t z) < η := by
      have htw : mbpCPGF P t z = mbpCPGF P (t - u) w := by
        rw [← hP.mbpCPGF_add hε_pos.le hu_nn hz, sub_add_cancel]
      rw [dist_comm, Complex.dist_eq, htw]
      have hbd := hP.norm_infinitesimalCPGF_le
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem)
      have hdiv_le : ‖mbpCPGF P (t - u) w - w‖ / (t - u) ≤ M := by linarith
      calc ‖mbpCPGF P (t - u) w - w‖ = (‖mbpCPGF P (t - u) w - w‖ / (t - u)) * (t - u) := by
            field_simp [hε_pos.ne']
        _ ≤ M * (t - u) := mul_le_mul_of_nonneg_right hdiv_le hε_pos.le
        _ = (t - u) * M := mul_comm _ _
        _ < η := hε_lt_ηM
    have h2 : dist (infinitesimalCPGF a w) (infinitesimalCPGF a (mbpCPGF P t z)) < δ / 2 :=
      hη_cont hw_mem hw_dist
    have hslope_eq : slope (fun v : ℝ ↦ mbpCPGF P v z) t u =
        (mbpCPGF P (t - u) w - w) / ((t - u : ℝ) : ℂ) := by
      rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv,
        ← hP.mbpCPGF_add hε_pos.le hu_nn hz, sub_add_cancel]
      simp only [w, div_eq_inv_mul]
      push_cast
      rw [show (u : ℂ) - (t : ℂ) = -((t : ℂ) - (u : ℂ)) by ring, inv_neg]
      ring
    rw [hslope_eq]
    calc dist ((mbpCPGF P (t - u) w - w) / ((t - u : ℝ) : ℂ)) (infinitesimalCPGF a (mbpCPGF P t z))
        ≤ dist ((mbpCPGF P (t - u) w - w) / ((t - u : ℝ) : ℂ)) (infinitesimalCPGF a w) +
          dist (infinitesimalCPGF a w) (infinitesimalCPGF a (mbpCPGF P t z)) := dist_triangle _ _ _
      _ < min (δ / 2) 1 + δ / 2 := add_lt_add (by rwa [dist_comm]) h2
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) le_rfl
      _ = δ := add_halves δ
  have hall : HasDerivWithinAt (fun u : ℝ ↦ mbpCPGF P u z) (infinitesimalCPGF a (mbpCPGF P t z))
      Set.univ t := (Set.Iic_union_Ici (a := t)) ▸ hleft.union hright
  exact (hasDerivWithinAt_univ.mp hall).hasDerivWithinAt

/-- Backward Kolmogorov differential equation (interior `HasDerivAt` for `t > 0`). -/
theorem IsMarkovBranchingSemigroup.hasDerivAt_mbpCPGF {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun u : ℝ ↦ mbpCPGF P u z) (infinitesimalCPGF a (mbpCPGF P t z)) t :=
  (hP.hasDerivWithinAt_mbpCPGF_Ici ht.le hz).hasDerivAt (Ici_mem_nhds ht)

/-- Real backward Kolmogorov ODE on `[0, ∞)` for `TauCeti.Probability.pgf id (P t 1) s`:
$\partial_t F(t; s) = f(F(t; s))$ for `t ≥ 0` and `|s| ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.hasDerivWithinAt_pgf_mbp_Ici {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : |s| ≤ 1) :
    HasDerivWithinAt (fun u : ℝ ↦ TauCeti.Probability.pgf id (P u 1) s)
      (infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s)) (Set.Ici 0) t := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hs_C : ‖(s : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hs
  have hC := hP.hasDerivWithinAt_mbpCPGF_Ici ht hs_C
  have hre : HasDerivWithinAt (fun u : ℝ ↦ (mbpCPGF P u (s : ℂ)).re)
      (infinitesimalCPGF a (mbpCPGF P t (s : ℂ))).re (Set.Ici 0) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hC
  have hFt : |TauCeti.Probability.pgf id (P t 1) s| ≤ 1 := abs_pgf_le_one (P t 1) hs
  have hval : (infinitesimalCPGF a (mbpCPGF P t (s : ℂ))).re =
      infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s) := by
    rw [hP.mbpCPGF_ofReal ht hs, hP.infinitesimalCPGF_ofReal hFt, Complex.ofReal_re]
  rw [hval] at hre
  exact hre.congr (fun u (hu : 0 ≤ u) ↦ by rw [hP.mbpCPGF_ofReal hu hs, Complex.ofReal_re])
    (by rw [hP.mbpCPGF_ofReal ht hs, Complex.ofReal_re])

/-- Real backward Kolmogorov ODE for the survival generating function `mbpSurvivalPGF`:
$\partial_t R(t; s) = -f(1 - R(t; s))$ for `t ≥ 0` and `|s| ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.hasDerivWithinAt_mbpSurvivalPGF_Ici {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : |s| ≤ 1) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpSurvivalPGF P u s)
      (-infinitesimalPGF a (1 - mbpSurvivalPGF P t s)) (Set.Ici 0) t := by
  have h := (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).sub
    (hP.hasDerivWithinAt_pgf_mbp_Ici ht hs)
  refine h.congr_deriv ?_
  simp only [mbpSurvivalPGF_def, sub_sub_cancel, zero_sub]

/-- Global Gronwall uniqueness on `[0, ∞)` for backward Kolmogorov solutions remaining in the
closed unit disk under `IsCriticalBranchingIntensity`. -/
theorem IsMarkovBranchingSemigroup.eqOn_Ici_of_hasDerivWithinAt_infinitesimalCPGF
    {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a)
    (hcrit : IsCriticalBranchingIntensity a) {y₁ y₂ : ℝ → ℂ}
    (hy₁_mem : ∀ t ≥ 0, ‖y₁ t‖ ≤ 1) (hy₂_mem : ∀ t ≥ 0, ‖y₂ t‖ ≤ 1)
    (hy₁ : ∀ t ≥ 0, HasDerivWithinAt y₁ (infinitesimalCPGF a (y₁ t)) (Set.Ici 0) t)
    (hy₂ : ∀ t ≥ 0, HasDerivWithinAt y₂ (infinitesimalCPGF a (y₂ t)) (Set.Ici 0) t)
    (h0 : y₁ 0 = y₂ 0) : Set.EqOn y₁ y₂ (Set.Ici 0) := by
  intro t ht
  set L : ℝ := 2 * (-a 1)
  have hL : 0 ≤ L := by linarith [hP.a_one_neg]
  have hlip := hP.lipschitzOn_infinitesimalCPGF hcrit
  let g : ℝ → ℝ := fun v ↦ Real.exp (-(2 * L) * v) * ‖y₁ v - y₂ v‖ ^ 2
  have hnorm_diff : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt g
        (Real.exp (-(2 * L) * u) *
          (-(2 * L) * ‖y₁ u - y₂ u‖ ^ 2 +
            2 * @inner ℝ ℂ _ (y₁ u - y₂ u)
              (infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u))))
        (Set.Icc 0 t) u := fun u hu ↦ by
    have hu0 : 0 ≤ u := hu.1
    have hd : HasDerivWithinAt (fun v : ℝ ↦ y₁ v - y₂ v)
        (infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u)) (Set.Icc 0 t) u :=
      ((hy₁ u hu0).sub (hy₂ u hu0)).mono Set.Icc_subset_Ici_self
    have hsq : HasDerivWithinAt (fun v : ℝ ↦ ‖y₁ v - y₂ v‖ ^ 2)
        (2 * @inner ℝ ℂ _ (y₁ u - y₂ u)
          (infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u))) (Set.Icc 0 t) u := by
      have hinner_d := HasDerivWithinAt.inner ℝ hd hd
      refine (hinner_d.congr (fun v _ ↦ (real_inner_self_eq_norm_sq _).symm)
        (real_inner_self_eq_norm_sq _).symm).congr_deriv ?_
      rw [real_inner_comm]
      ring
    have hexp : HasDerivWithinAt (fun v : ℝ ↦ Real.exp (-(2 * L) * v))
        (-(2 * L) * Real.exp (-(2 * L) * u)) (Set.Icc 0 t) u := by
      refine (((hasDerivAt_id u).const_mul (-(2 * L))).exp).hasDerivWithinAt.congr_deriv ?_
      simp only [id_eq]
      ring
    refine (hexp.mul hsq).congr_deriv ?_
    ring
  have hnonpos : ∀ u ∈ Set.Icc (0 : ℝ) t,
      Real.exp (-(2 * L) * u) * (-(2 * L) * ‖y₁ u - y₂ u‖ ^ 2 +
        2 * @inner ℝ ℂ _ (y₁ u - y₂ u)
          (infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u))) ≤ 0 := fun u hu ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hinner : @inner ℝ ℂ _ (y₁ u - y₂ u)
        (infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u)) ≤
        ‖y₁ u - y₂ u‖ * ‖infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u)‖ :=
      real_inner_le_norm _ _
    have hdlip := hlip.dist_le_mul (y₁ u)
      (Metric.mem_closedBall.mpr <| by simpa [dist_zero_right] using hy₁_mem u hu.1)
      (y₂ u) (Metric.mem_closedBall.mpr <| by simpa [dist_zero_right] using hy₂_mem u hu.1)
    rw [Complex.dist_eq, Complex.dist_eq, Real.coe_toNNReal _ hL] at hdlip
    have hmul : ‖y₁ u - y₂ u‖ * ‖infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u)‖ ≤
        L * ‖y₁ u - y₂ u‖ ^ 2 := by
      calc ‖y₁ u - y₂ u‖ * ‖infinitesimalCPGF a (y₁ u) - infinitesimalCPGF a (y₂ u)‖
          ≤ ‖y₁ u - y₂ u‖ * (L * ‖y₁ u - y₂ u‖) :=
            mul_le_mul_of_nonneg_left hdlip (norm_nonneg _)
        _ = L * ‖y₁ u - y₂ u‖ ^ 2 := by ring
    linarith
  have hcont : ContinuousOn g (Set.Icc 0 t) :=
    fun u hu ↦ (hnorm_diff u hu).continuousWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont
      (fun u hu ↦ (hnorm_diff u (interior_subset hu)).mono interior_subset)
      (fun u hu ↦ hnonpos u (interior_subset hu))
  have hle0 : g t ≤ g 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hgnn : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hsq0 : ‖y₁ t - y₂ t‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm (hle0.trans_eq hg0) hgnn)).resolve_left (Real.exp_ne_zero _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end ScheffeAndBackwardODE

/-! ### 3. Tail-sum factorization and forward Kolmogorov equation -/

section FactorizationAndForwardODE

/-- Tail-sum coefficient $c_k = \sum_{n=0}^\infty a_{n + k + 1} = \sum_{j=k+1}^\infty a_j$
for the $(1 - z)$ factorization of `infinitesimalCPGF`. -/
@[expose] def tailSumCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, a (n + k + 1)

/-- Definitional unfolding of `ProbabilityTheory.tailSumCoeff`. -/
theorem tailSumCoeff_def (a : ℕ → ℝ) (k : ℕ) :
    tailSumCoeff a k = ∑' n : ℕ, a (n + k + 1) := rfl

/-- Zero-index identity `tailSumCoeff a 0 = -a 0` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.tailSumCoeff_zero {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    tailSumCoeff a 0 = -a 0 := by
  have hsum : 0 = a 0 + ∑' n : ℕ, a (n + 1) := by
    rw [← ha.tsum_eq_zero]
    exact ha.summable.tsum_eq_zero_add
  rw [tailSumCoeff_def]
  simp only [add_zero]
  linarith

lemma IsMarkovBranchingSemigroup.tailSumCoeff_zero {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) : tailSumCoeff a 0 = -a 0 :=
  hP.isMarkovBranchingRates.tailSumCoeff_zero

/-- Recurrence `tailSumCoeff a k - tailSumCoeff a (k + 1) = a (k + 1)` under
`IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.tailSumCoeff_sub_succ {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (k : ℕ) : tailSumCoeff a k - tailSumCoeff a (k + 1) = a (k + 1) := by
  have hsum : Summable (fun n : ℕ ↦ a (n + (k + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr ha.summable
  have hsplit := hsum.tsum_eq_zero_add
  simp only [zero_add] at hsplit
  have h1 : (∑' n : ℕ, a (n + 1 + (k + 1))) = tailSumCoeff a (k + 1) := by
    rw [tailSumCoeff_def]
    exact tsum_congr fun n ↦ by ring_nf
  rw [tailSumCoeff_def]
  have h0 : (∑' n : ℕ, a (n + k + 1)) = ∑' n : ℕ, a (n + (k + 1)) :=
    tsum_congr fun n ↦ by ring_nf
  linarith [h0, hsplit, h1]

lemma IsMarkovBranchingSemigroup.tailSumCoeff_sub_succ {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (k : ℕ) :
    tailSumCoeff a k - tailSumCoeff a (k + 1) = a (k + 1) :=
  hP.isMarkovBranchingRates.tailSumCoeff_sub_succ k

/-- Nonnegativity `0 ≤ tailSumCoeff a k` for `1 ≤ k` under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.tailSumCoeff_nonneg {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {k : ℕ} (hk : 1 ≤ k) : 0 ≤ tailSumCoeff a k := by
  rw [tailSumCoeff_def]
  exact tsum_nonneg fun n ↦ ha.nonneg_of_ne_one (by omega)

theorem IsMarkovBranchingSemigroup.tailSumCoeff_nonneg {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ tailSumCoeff a k :=
  hP.isMarkovBranchingRates.tailSumCoeff_nonneg hk

/-- Under `IsCriticalMBP a`, $\sum_{k=1}^\infty c_k = a_0$ with summable terms. -/
theorem IsCriticalMBP.hasSum_tailSumCoeff_succ {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    HasSum (fun k : ℕ ↦ tailSumCoeff a (k + 1)) (a 0) := by
  have hr := ha.hasFiniteBranchingMean.isMarkovBranchingRates
  have hsumm_mul := ha.hasFiniteBranchingMean.summable_mul
  have htsum_mul : ∑' j : ℕ, (j : ℝ) * a j = 0 :=
    (branchingMean_def a).symm.trans ha.branchingMean_eq_zero
  have hid : ∀ N : ℕ, (∑ k ∈ Finset.range N, tailSumCoeff a (k + 1)) =
      a 0 + (∑ j ∈ Finset.range (N + 1), (j : ℝ) * a j) -
        (∑ j ∈ Finset.range (N + 1), a j) + (N : ℝ) * tailSumCoeff a N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hadd : (N : ℝ) * tailSumCoeff a N - (N : ℝ) * tailSumCoeff a (N + 1) =
          (N : ℝ) * a (N + 1) := by
        linear_combination (N : ℝ) * hr.tailSumCoeff_sub_succ N
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1),
        Finset.sum_range_succ (f := a) (n := N + 1)]
      push_cast
      linarith
  have htail_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) * tailSumCoeff a N) atTop (𝓝 0) := by
    have hrem : Tendsto (fun N : ℕ ↦
        (∑' j : ℕ, (j : ℝ) * a j) - ∑ j ∈ Finset.range (N + 1), (j : ℝ) * a j) atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (j : ℝ) * a j) atTop
          (𝓝 (∑' j : ℕ, (j : ℝ) * a j)) :=
        (hsumm_mul.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, (j : ℝ) * a j)).sub ht
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hrem
    · cases N with
      | zero => simp
      | succ m => exact mul_nonneg (Nat.cast_nonneg _) (hr.tailSumCoeff_nonneg (by omega))
    · cases N with
      | zero =>
        simp [htsum_mul]
      | succ m =>
        have hsum_j := (summable_nat_add_iff (m + 2)).mpr hsumm_mul
        have hsum_t := (summable_nat_add_iff (m + 2)).mpr hr.summable
        have hrem_eq : (∑' j : ℕ, (j : ℝ) * a j) -
            ∑ j ∈ Finset.range (m + 2), (j : ℝ) * a j =
            ∑' n : ℕ, ((n + (m + 2) : ℕ) : ℝ) * a (n + (m + 2)) := by
          have hsp := hsumm_mul.sum_add_tsum_nat_add (m + 2)
          linarith
        rw [hrem_eq, tailSumCoeff_def, ← tsum_mul_left]
        have h1 : (∑' n : ℕ, ((m + 1 : ℕ) : ℝ) * a (n + (m + 1) + 1)) =
            ∑' n : ℕ, ((m + 1 : ℕ) : ℝ) * a (n + (m + 2)) :=
          tsum_congr fun n ↦ by ring_nf
        rw [h1]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_t.mul_left _) hsum_j
        have ha_nn : 0 ≤ a (n + (m + 2)) := hr.nonneg_of_ne_one (by omega)
        refine mul_le_mul_of_nonneg_right ?_ ha_nn
        exact_mod_cast (by omega : m + 1 ≤ n + (m + 2))
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (j : ℝ) * a j) atTop (𝓝 0) := by
    rw [← htsum_mul]
    exact (hsumm_mul.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), a j) atTop (𝓝 0) := by
    rw [← hr.tsum_eq_zero]
    exact (hr.summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine (hasSum_iff_tendsto_nat_of_nonneg (f := fun k : ℕ ↦ tailSumCoeff a (k + 1))
    (fun k ↦ hr.tailSumCoeff_nonneg (by omega)) (a 0)).mpr ?_
  have hlim : Tendsto (fun N : ℕ ↦ a 0 + (∑ j ∈ Finset.range (N + 1), (j : ℝ) * a j) -
      (∑ j ∈ Finset.range (N + 1), a j) + (N : ℝ) * tailSumCoeff a N) atTop
      (𝓝 (a 0 + 0 - 0 + 0)) := ((tendsto_const_nhds.add ht1).sub ht2).add htail_tend
  rw [add_zero, sub_zero, add_zero] at hlim
  exact hlim.congr fun N ↦ (hid N).symm

/-- Under critical finite mean, $\sum_{k=1}^\infty c_k = a_0$ with summable terms. -/
theorem IsMarkovBranchingSemigroup.hasSum_tailSumCoeff_succ {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    HasSum (fun k : ℕ ↦ tailSumCoeff a (k + 1)) (a 0) :=
  (hP.isCriticalMBP hcrit).hasSum_tailSumCoeff_succ

/-- Summability of `k ↦ tailSumCoeff a (k + 1)` under `IsCriticalMBP a`. -/
theorem IsCriticalMBP.summable_tailSumCoeff_succ {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    Summable (fun k : ℕ ↦ tailSumCoeff a (k + 1)) :=
  ha.hasSum_tailSumCoeff_succ.summable

/-- Summability of `k ↦ tailSumCoeff a (k + 1)` under critical finite mean. -/
theorem IsMarkovBranchingSemigroup.summable_tailSumCoeff_succ {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    Summable (fun k : ℕ ↦ tailSumCoeff a (k + 1)) :=
  (hP.isCriticalMBP hcrit).summable_tailSumCoeff_succ

/-- Total sum identity $\sum_{k=0}^\infty c_{k+1} = a_0$ under `IsCriticalMBP a`. -/
theorem IsCriticalMBP.tsum_tailSumCoeff_succ {a : ℕ → ℝ} (ha : IsCriticalMBP a) :
    ∑' k : ℕ, tailSumCoeff a (k + 1) = a 0 :=
  ha.hasSum_tailSumCoeff_succ.tsum_eq

/-- Total sum identity $\sum_{k=0}^\infty c_{k+1} = a_0$ under critical finite mean. -/
theorem IsMarkovBranchingSemigroup.tsum_tailSumCoeff_succ {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) :
    ∑' k : ℕ, tailSumCoeff a (k + 1) = a 0 :=
  (hP.isCriticalMBP hcrit).tsum_tailSumCoeff_succ

/-- Tail-sum factorization on the closed unit disk under `IsCriticalMBP a`:
$f_{\mathbb{C}}(z) = (1 - z)\bigl(a_0 - \sum_{k=0}^\infty c_{k+1} z^{k+1}\bigr)$ for `‖z‖ ≤ 1`. -/
theorem IsCriticalMBP.infinitesimalCPGF_eq_one_sub_mul {a : ℕ → ℝ} (ha : IsCriticalMBP a)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    infinitesimalCPGF a z =
      (1 - z) * ((a 0 : ℂ) - ∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) := by
  have hr := ha.hasFiniteBranchingMean.isMarkovBranchingRates
  have hid : ∀ N : ℕ, (1 - z) * ((a 0 : ℂ) -
      ∑ k ∈ Finset.range N, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) =
      (∑ j ∈ Finset.range (N + 1), (a j : ℂ) * z ^ j) +
        (tailSumCoeff a N : ℂ) * z ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.range_one, Finset.sum_singleton,
        pow_zero, mul_one, pow_one, hr.tailSumCoeff_zero, Complex.ofReal_neg]
      ring
    | succ N ih =>
      have hsplit : (1 - z) * ((a 0 : ℂ) -
          ∑ k ∈ Finset.range (N + 1), (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) =
          (1 - z) * ((a 0 : ℂ) - ∑ k ∈ Finset.range N, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) -
            (1 - z) * ((tailSumCoeff a (N + 1) : ℂ) * z ^ (N + 1)) := by
        rw [Finset.sum_range_succ]; ring
      rw [hsplit, ih, Finset.sum_range_succ (n := N + 1)]
      have hsub : (a (N + 1) : ℂ) = (tailSumCoeff a N : ℂ) - (tailSumCoeff a (N + 1) : ℂ) := by
        exact_mod_cast (hr.tailSumCoeff_sub_succ N).symm
      rw [hsub]
      ring
  have hsum_c : Summable (fun k : ℕ ↦ (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) := by
    refine Summable.of_norm (ha.summable_tailSumCoeff_succ.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.tailSumCoeff_nonneg (by omega)),
      norm_pow]
    exact mul_le_of_le_one_right (hr.tailSumCoeff_nonneg (by omega))
      (pow_le_one₀ (norm_nonneg _) hz)
  have hlim_lhs : Tendsto (fun N : ℕ ↦ (1 - z) * ((a 0 : ℂ) -
      ∑ k ∈ Finset.range N, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1))) atTop
      (𝓝 ((1 - z) * ((a 0 : ℂ) - ∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum_c.hasSum.tendsto_sum_nat)
  have hrem0 : Tendsto (fun N : ℕ ↦ (tailSumCoeff a N : ℂ) * z ^ (N + 1)) atTop (𝓝 0) := by
    have hT0 : Tendsto (fun N : ℕ ↦ tailSumCoeff a (N + 1)) atTop (𝓝 0) :=
      ha.summable_tailSumCoeff_succ.tendsto_atTop_zero
    have hT0' : Tendsto (fun N : ℕ ↦ tailSumCoeff a N) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).mp hT0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using hT0'.norm))
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (N + 1), (a j : ℂ) * z ^ j) +
      (tailSumCoeff a N : ℂ) * z ^ (N + 1)) atTop (𝓝 (infinitesimalCPGF a z)) := by
    have hmain : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1), (a j : ℂ) * z ^ j) atTop
        (𝓝 (infinitesimalCPGF a z)) :=
      ((hr.summable_a_cpow hz).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa only [add_zero] using hmain.add hrem0
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr hid)

/-- Tail-sum factorization on the closed unit disk under critical finite mean:
$f_{\mathbb{C}}(z) = (1 - z)\bigl(a_0 - \sum_{k=0}^\infty c_{k+1} z^{k+1}\bigr)$ for `‖z‖ ≤ 1`. -/
theorem IsMarkovBranchingSemigroup.infinitesimalCPGF_eq_one_sub_mul {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    infinitesimalCPGF a z =
      (1 - z) * ((a 0 : ℂ) - ∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) :=
  (hP.isCriticalMBP hcrit).infinitesimalCPGF_eq_one_sub_mul hz

/-- Nonvanishing of `infinitesimalCPGF a z` on the open unit disk `‖z‖ < 1` under
`IsCriticalMBP a`. -/
theorem IsCriticalMBP.infinitesimalCPGF_ne_zero {a : ℕ → ℝ} (ha : IsCriticalMBP a) {z : ℂ}
    (hz : ‖z‖ < 1) : infinitesimalCPGF a z ≠ 0 := by
  have hr := ha.hasFiniteBranchingMean.isMarkovBranchingRates
  rw [ha.infinitesimalCPGF_eq_one_sub_mul hz.le]
  refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz; exact lt_irrefl 1 hz) ?_
  have hsum_c : Summable (fun k : ℕ ↦ (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)) := by
    refine Summable.of_norm (ha.summable_tailSumCoeff_succ.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.tailSumCoeff_nonneg (by omega)),
      norm_pow]
    exact mul_le_of_le_one_right (hr.tailSumCoeff_nonneg (by omega))
      (pow_le_one₀ (norm_nonneg _) hz.le)
  have hnorm_lt : ‖∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)‖ < a 0 := by
    calc ‖∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_c.norm
      _ ≤ ∑' k : ℕ, tailSumCoeff a (k + 1) * ‖z‖ := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_c.norm
            (ha.summable_tailSumCoeff_succ.mul_right ‖z‖)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.tailSumCoeff_nonneg (by omega)),
            norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hz.le (by omega))
            (hr.tailSumCoeff_nonneg (by omega))
      _ = (∑' k : ℕ, tailSumCoeff a (k + 1)) * ‖z‖ := tsum_mul_right
      _ = a 0 * ‖z‖ := by rw [ha.tsum_tailSumCoeff_succ]
      _ < a 0 * 1 := mul_lt_mul_of_pos_left hz hr.a_zero_pos
      _ = a 0 := mul_one _
  intro h0
  have h_eq : (a 0 : ℂ) = ∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * z ^ (k + 1) := sub_eq_zero.mp h0
  have hnorm_eq : ‖(a 0 : ℂ)‖ = a 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.a_zero_pos.le]
  linarith [congrArg norm h_eq]

/-- Nonvanishing of `infinitesimalCPGF a z` on the open unit disk `‖z‖ < 1` under critical
finite mean. -/
theorem IsMarkovBranchingSemigroup.infinitesimalCPGF_ne_zero {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) {z : ℂ}
    (hz : ‖z‖ < 1) : infinitesimalCPGF a z ≠ 0 :=
  (hP.isCriticalMBP hcrit).infinitesimalCPGF_ne_zero hz

/-- Lower bound $f(s) \ge a_0 (1 - s)^2$ on `[0, 1]` under `IsCriticalMBP a`. -/
theorem IsCriticalMBP.infinitesimalPGF_ge_mul_sq {a : ℕ → ℝ} (ha : IsCriticalMBP a) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : a 0 * (1 - s) ^ 2 ≤ infinitesimalPGF a s := by
  have hr := ha.hasFiniteBranchingMean.isMarkovBranchingRates
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have hC := ha.infinitesimalCPGF_eq_one_sub_mul (z := (s : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hs_abs)
  rw [hr.infinitesimalCPGF_ofReal hs_abs] at hC
  have hsum_c : Summable (fun k : ℕ ↦ tailSumCoeff a (k + 1) * s ^ (k + 1)) :=
    ha.summable_tailSumCoeff_succ.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hr.tailSumCoeff_nonneg (by omega)) (pow_nonneg hs.1 _))
      fun k ↦ mul_le_of_le_one_right (hr.tailSumCoeff_nonneg (by omega))
        (pow_le_one₀ hs.1 hs.2)
  have hsum_c_C : (∑' k : ℕ, (tailSumCoeff a (k + 1) : ℂ) * (s : ℂ) ^ (k + 1)) =
      ((∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1) : ℝ) : ℂ) := by
    have hm := Complex.ofRealCLM.map_tsum hsum_c
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using hm.symm
  rw [hsum_c_C] at hC
  have hR : infinitesimalPGF a s =
      (1 - s) * (a 0 - ∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1)) := by exact_mod_cast hC
  have hsum_le : ∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1) ≤ a 0 * s := by
    calc ∑' k : ℕ, tailSumCoeff a (k + 1) * s ^ (k + 1)
        ≤ ∑' k : ℕ, tailSumCoeff a (k + 1) * s := Summable.tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_of_le_one hs.1 hs.2 (by omega))
            (hr.tailSumCoeff_nonneg (by omega))) hsum_c (ha.summable_tailSumCoeff_succ.mul_right s)
      _ = (∑' k : ℕ, tailSumCoeff a (k + 1)) * s := tsum_mul_right
      _ = a 0 * s := by rw [ha.tsum_tailSumCoeff_succ]
  rw [hR]; nlinarith [sub_nonneg.mpr hs.2]

/-- Lower bound $f(s) \ge a_0 (1 - s)^2$ on `[0, 1]` under critical finite mean. -/
theorem IsMarkovBranchingSemigroup.infinitesimalPGF_ge_mul_sq {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : a 0 * (1 - s) ^ 2 ≤ infinitesimalPGF a s :=
  (hP.isCriticalMBP hcrit).infinitesimalPGF_ge_mul_sq hs

/-- Strict positivity $f(s) > 0$ on `[0, 1)` under `IsCriticalMBP a`. -/
theorem IsCriticalMBP.infinitesimalPGF_pos {a : ℕ → ℝ} (ha : IsCriticalMBP a) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 < infinitesimalPGF a s :=
  lt_of_lt_of_le (mul_pos ha.hasFiniteBranchingMean.isMarkovBranchingRates.a_zero_pos
    (sq_pos_of_pos (sub_pos.mpr hs.2))) (ha.infinitesimalPGF_ge_mul_sq ⟨hs.1, hs.2.le⟩)

/-- Strict positivity $f(s) > 0$ on `[0, 1)` under critical finite mean. -/
theorem IsMarkovBranchingSemigroup.infinitesimalPGF_pos {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : 0 < infinitesimalPGF a s :=
  (hP.isCriticalMBP hcrit).infinitesimalPGF_pos hs

/-- Upper bound $f(w) \le -a_1 (1 - w)$ for $w \in [0, 1]$ under `IsMarkovBranchingRates`. -/
theorem IsMarkovBranchingRates.infinitesimalPGF_le_neg_mul {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF a w ≤ (-a 1) * (1 - w) := by
  have hw_abs : |w| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have hsum : Summable (fun j : ℕ ↦ a j * w ^ j) := ha.summable_a_mul_pow hw_abs
  have hsum_top : Summable (fun j : ℕ ↦ a (j + 2) * w ^ (j + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have hsum_2 : Summable (fun j : ℕ ↦ a (j + 2)) := (summable_nat_add_iff 2).mpr ha.summable
  have hsplit_a : 0 = a 0 + a 1 + ∑' j : ℕ, a (j + 2) := by
    rw [← ha.tsum_eq_zero, ha.summable.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr ha.summable).tsum_eq_zero_add]
    have hsh : (∑' n : ℕ, a (n + 1 + 1)) = ∑' j : ℕ, a (j + 2) := tsum_congr fun n ↦ rfl
    linarith
  have hsplit_f : infinitesimalPGF a w = a 0 + a 1 * w + ∑' j : ℕ, a (j + 2) * w ^ (j + 2) := by
    rw [infinitesimalPGF_def, hsum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    have hsh : (∑' n : ℕ, a (n + 1 + 1) * w ^ (n + 1 + 1)) =
        ∑' j : ℕ, a (j + 2) * w ^ (j + 2) := tsum_congr fun n ↦ rfl
    simp [hsh]; ring
  have hle : ∑' j : ℕ, a (j + 2) * w ^ (j + 2) ≤ ∑' j : ℕ, a (j + 2) :=
    Summable.tsum_le_tsum (fun j ↦ mul_le_of_le_one_right
      (ha.nonneg_of_ne_one (by omega)) (pow_le_one₀ hw.1 hw.2)) hsum_top hsum_2
  linarith

/-- Upper bound $f(w) \le -a_1 (1 - w)$ for $w \in [0, 1]$. -/
theorem IsMarkovBranchingSemigroup.infinitesimalPGF_le_neg_mul {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    infinitesimalPGF a w ≤ (-a 1) * (1 - w) :=
  hP.isMarkovBranchingRates.infinitesimalPGF_le_neg_mul hw

/-- Exponential lower bound $(1 - s) e^{a_1 t} \le R(t; s)$ for $t \ge 0$ and $s \in [0, 1]$,
so in particular $R(t; s) > 0$ for $s \in [0, 1)$ and $q(t) \ge e^{a_1 t} > 0$. -/
theorem IsMarkovBranchingSemigroup.one_sub_mul_exp_le_mbpSurvivalPGF {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 - s) * Real.exp (a 1 * t) ≤ mbpSurvivalPGF P t s := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a 1 * u) * mbpSurvivalPGF P u s
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g
      (Real.exp (-a 1 * u) * ((-a 1) * mbpSurvivalPGF P u s -
        infinitesimalPGF a (TauCeti.Probability.pgf id (P u 1) s))) (Set.Icc 0 t) u := fun u hu ↦ by
    have hd1 : HasDerivWithinAt (fun v : ℝ ↦ Real.exp (-a 1 * v))
        ((-a 1) * Real.exp (-a 1 * u)) (Set.Icc 0 t) u := by
      refine (((hasDerivAt_id u).const_mul (-a 1)).exp).hasDerivWithinAt.congr_deriv ?_
      simp only [id_eq]; ring
    have hd2 := (hP.hasDerivWithinAt_mbpSurvivalPGF_Ici hu.1 hs_abs).mono
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    refine (hd1.mul hd2).congr_deriv ?_; simp only [mbpSurvivalPGF_def, sub_sub_cancel]; ring
  have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ Real.exp (-a 1 * u) *
      ((-a 1) * mbpSurvivalPGF P u s -
        infinitesimalPGF a (TauCeti.Probability.pgf id (P u 1) s)) := fun u hu ↦ by
    refine mul_nonneg (Real.exp_pos _).le ?_
    let _ := hP.isProbabilityMeasure u hu.1 1
    have hF_nn : 0 ≤ TauCeti.Probability.pgf id (P u 1) s := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_nonneg fun k ↦ pow_nonneg hs.1 k
    have hF_le : TauCeti.Probability.pgf id (P u 1) s ≤ 1 :=
      (le_abs_self _).trans (abs_pgf_le_one (P u 1) hs_abs)
    have hbd := hP.infinitesimalPGF_le_neg_mul ⟨hF_nn, hF_le⟩
    rw [mbpSurvivalPGF_def]
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hderiv u hu).continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
      (fun u hu ↦ hnonneg u (interior_subset hu))
  have hg0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, mul_zero, Real.exp_zero, one_mul, hP.mbpSurvivalPGF_zero_time] at hg0
  have heq : Real.exp (a 1 * t) * Real.exp (-a 1 * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 - s) * Real.exp (a 1 * t)
      ≤ (Real.exp (-a 1 * t) * mbpSurvivalPGF P t s) * Real.exp (a 1 * t) :=
        mul_le_mul_of_nonneg_right hg0 (Real.exp_pos _).le
    _ = mbpSurvivalPGF P t s * (Real.exp (a 1 * t) * Real.exp (-a 1 * t)) := by ring
    _ = mbpSurvivalPGF P t s := by rw [heq, mul_one]

/-- Formal power series expansion of `mbpCPGF P t` on the open unit disk `‖z‖ < 1`. -/
theorem IsMarkovBranchingSemigroup.hasFPowerSeriesOnBall_mbpCPGF {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) :
    HasFPowerSeriesOnBall (mbpCPGF P t)
      (FormalMultilinearSeries.ofScalars ℂ fun j : ℕ ↦ ((P t 1).real {j} : ℂ)) 0 1 := by
  let _ := hP.isProbabilityMeasure t ht 1
  set p := FormalMultilinearSeries.ofScalars ℂ fun j : ℕ ↦ ((P t 1).real {j} : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    have hgeom : Summable (fun n : ℕ ↦ (r : ℝ) ^ n) :=
      summable_geometric_of_lt_one r.val_nonneg hr_lt
    have hnorm : Summable (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) := by
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (pow_nonneg r.val_nonneg n) measureReal_le_one
    exact p.le_radius_of_summable_norm hnorm
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
  have hy_lt : ‖y‖ < 1 := by
    rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
    exact hy
  have hsum := summable_measureReal_cpow (P t 1) hy_lt.le
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mbpCPGF_def]
    using hsum.hasSum

/-- Complex spatial derivative of `mbpCPGF P t` on the open unit disk `‖z‖ < 1`. -/
theorem IsMarkovBranchingSemigroup.hasDerivAt_mbpCPGF_space {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ mbpCPGF P t w)
      (∑' j : ℕ, (j : ℂ) * ((P t 1).real {j} : ℂ) * z ^ (j - 1)) z := by
  have hfps := hP.hasFPowerSeriesOnBall_mbpCPGF ht
  have hz_e : ‖z‖ₑ < 1 := by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hz
  have hdiff : DifferentiableAt ℂ (mbpCPGF P t) z :=
    (hfps.analyticOnNhd.differentiableOn).differentiableAt
      (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz_e))
  have hderiv := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_e 1
  simp only [iteratedDeriv_one, Nat.descFactorial_one] at hderiv
  exact hderiv ▸ hdiff.hasDerivAt

/-- **Forward Kolmogorov differential identity** on the open unit disk `‖z‖ < 1`:
$f_{\mathbb{C}}(F_{\mathbb{C}}(t; z)) = f_{\mathbb{C}}(z)\,\partial_z F_{\mathbb{C}}(t; z)$. -/
theorem IsMarkovBranchingSemigroup.infinitesimalCPGF_mbpCPGF_eq_mul_deriv {P : ℝ → ℕ → Measure ℕ}
    {a : ℕ → ℝ} (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : ‖z‖ < 1) :
    infinitesimalCPGF a (mbpCPGF P t z) = infinitesimalCPGF a z * deriv (mbpCPGF P t) z := by
  have hd_lhs : HasDerivWithinAt (fun h : ℝ ↦ mbpCPGF P (t + h) z)
      (infinitesimalCPGF a (mbpCPGF P t z)) (Set.Ici 0) 0 := by
    have ht_add : HasDerivWithinAt (fun h : ℝ ↦ t + h) (1 : ℝ) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_add t |>.congr (fun _ _ ↦ rfl) rfl
    have hmaps : Set.MapsTo (fun h : ℝ ↦ t + h) (Set.Ici 0) (Set.Ici 0) :=
      fun h hh ↦ add_nonneg ht hh
    have h_outer : HasDerivWithinAt (fun u : ℝ ↦ mbpCPGF P u z)
        (infinitesimalCPGF a (mbpCPGF P t z)) (Set.Ici 0) (t + 0) := by
      simpa only [add_zero] using hP.hasDerivWithinAt_mbpCPGF_Ici ht hz.le
    simpa only [Function.comp_def, one_smul] using h_outer.scomp (0 : ℝ) ht_add hmaps
  have hd_rhs : HasDerivWithinAt (fun h : ℝ ↦ mbpCPGF P t (mbpCPGF P h z))
      (deriv (mbpCPGF P t) z * infinitesimalCPGF a z) (Set.Ici 0) 0 := by
    have hz_e : ‖z‖ₑ < 1 := by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hz
    have hdiff_C : DifferentiableAt ℂ (mbpCPGF P t) z :=
      ((hP.hasFPowerSeriesOnBall_mbpCPGF ht).analyticOnNhd.differentiableOn).differentiableAt
        (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hz_e))
    have h0_eq : mbpCPGF P 0 z = z := hP.mbpCPGF_zero_time z
    have h_space : HasDerivAt (mbpCPGF P t) (deriv (mbpCPGF P t) z) (mbpCPGF P 0 z) := by
      simpa only [h0_eq] using hdiff_C.hasDerivAt
    have h_time : HasDerivWithinAt (fun h : ℝ ↦ mbpCPGF P h z) (infinitesimalCPGF a z)
        (Set.Ici 0) 0 := by
      simpa only [h0_eq] using hP.hasDerivWithinAt_mbpCPGF_Ici le_rfl hz.le
    exact h_space.comp_hasDerivWithinAt 0 h_time
  have heq : Set.EqOn (fun h : ℝ ↦ mbpCPGF P (t + h) z)
      (fun h : ℝ ↦ mbpCPGF P t (mbpCPGF P h z)) (Set.Ici 0) := fun h hh ↦ hP.mbpCPGF_add ht hh hz.le
  have hd_rhs' := hd_rhs.congr heq (heq (by simp))
  have huniq : infinitesimalCPGF a (mbpCPGF P t z) =
      deriv (mbpCPGF P t) z * infinitesimalCPGF a z :=
    (hd_lhs.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hd_rhs'.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  simpa only [mul_comm] using huniq

/-- Real spatial derivative of `TauCeti.Probability.pgf id (P t 1)` on `(-1, 1)`. -/
theorem IsMarkovBranchingSemigroup.hasDerivAt_pgf_mbp_space {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| < 1) :
    HasDerivAt (fun r : ℝ ↦ TauCeti.Probability.pgf id (P t 1) r)
      (∑' j : ℕ, (j : ℝ) * (P t 1).real {j} * s ^ (j - 1)) s := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hfps := TauCeti.Probability.hasFPowerSeriesOnBall_pgf (P t 1)
  have hs_e : ‖s‖ₑ < 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one]; simpa [Real.norm_eq_abs] using hs
  have hdiff : DifferentiableAt ℝ (TauCeti.Probability.pgf id (P t 1)) s :=
    (TauCeti.Probability.analyticOnNhd_pgf (P t 1)).differentiableOn.differentiableAt
      (Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2)
  have hderiv := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hs_e 1
  simp only [iteratedDeriv_one, Nat.descFactorial_one] at hderiv; exact hderiv ▸ hdiff.hasDerivAt

/-- Forward Kolmogorov quotient formula on `(-1, 1)` under critical finite mean:
$\partial_s F(t; s) = f(F(t; s)) / f(s)$. -/
theorem IsMarkovBranchingSemigroup.deriv_pgf_mbp_eq_div {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : |s| < 1) :
    deriv (TauCeti.Probability.pgf id (P t 1)) s =
      infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s) / infinitesimalPGF a s := by
  let _ := hP.isProbabilityMeasure t ht 1
  have hs_C : ‖(s : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hs
  have hs_e : ‖(s : ℂ)‖ₑ < 1 := by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hs_C
  have hC := hP.infinitesimalCPGF_mbpCPGF_eq_mul_deriv ht hs_C
  have hdiff_C : DifferentiableAt ℂ (mbpCPGF P t) (s : ℂ) :=
    ((hP.hasFPowerSeriesOnBall_mbpCPGF ht).analyticOnNhd.differentiableOn).differentiableAt
      (Metric.isOpen_eball.mem_nhds (mem_eball_zero_iff.mpr hs_e))
  have hd_C : HasDerivAt (fun r : ℝ ↦ mbpCPGF P t (r : ℂ)) (deriv (mbpCPGF P t) (s : ℂ)) s :=
    hdiff_C.hasDerivAt.comp_ofReal
  have hdiff_R : DifferentiableAt ℝ (TauCeti.Probability.pgf id (P t 1)) s :=
    (TauCeti.Probability.analyticOnNhd_pgf (P t 1)).differentiableOn.differentiableAt
      (Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2)
  let dR : ℝ := deriv (TauCeti.Probability.pgf id (P t 1)) s
  have hd_R : HasDerivAt (fun r : ℝ ↦ (TauCeti.Probability.pgf id (P t 1) r : ℂ)) (dR : ℂ) s := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdiff_R.hasDerivAt
  have hev : (fun r : ℝ ↦ mbpCPGF P t (r : ℂ)) =ᶠ[𝓝 s]
      fun r : ℝ ↦ (TauCeti.Probability.pgf id (P t 1) r : ℂ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2] with r hr
    exact hP.mbpCPGF_ofReal ht (abs_lt.mpr hr).le
  have h_eq_deriv : deriv (mbpCPGF P t) (s : ℂ) = (dR : ℂ) :=
    (hd_C.congr_of_eventuallyEq hev.symm).unique hd_R
  have hFs : |TauCeti.Probability.pgf id (P t 1) s| ≤ 1 := abs_pgf_le_one (P t 1) hs.le
  rw [hP.mbpCPGF_ofReal ht hs.le, hP.infinitesimalCPGF_ofReal hFs,
    hP.infinitesimalCPGF_ofReal hs.le, h_eq_deriv] at hC
  have h_ne : (infinitesimalPGF a s : ℂ) ≠ 0 := by
    rw [← hP.infinitesimalCPGF_ofReal hs.le]; exact hP.infinitesimalCPGF_ne_zero hcrit hs_C
  have hR : (infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s) : ℂ) =
      ((infinitesimalPGF a s * dR : ℝ) : ℂ) := by simpa only [Complex.ofReal_mul] using hC
  have hR' : infinitesimalPGF a (TauCeti.Probability.pgf id (P t 1) s) =
      infinitesimalPGF a s * dR := Complex.ofReal_injective hR
  have hne_R : infinitesimalPGF a s ≠ 0 := fun h0 ↦ h_ne (by simp [h0])
  exact (eq_div_iff hne_R).mpr (by linarith)

/-- Exact formula $P_{11}(t) = f(1 - q(t)) / a_0$ for `t ≥ 0` under critical finite mean. -/
theorem IsMarkovBranchingSemigroup.mbp_real_one_one_eq_div {P : ℝ → ℕ → Measure ℕ} {a : ℕ → ℝ}
    (hP : IsMarkovBranchingSemigroup P a) (hcrit : IsCriticalBranchingIntensity a)
    {t : ℝ} (ht : 0 ≤ t) :
    (P t 1).real {1} = infinitesimalPGF a (1 - mbpSurvivalProb P t) / a 0 := by
  let _ := hP.isProbabilityMeasure t ht 1
  have h0 := hP.deriv_pgf_mbp_eq_div hcrit ht (s := 0) (by norm_num)
  rw [TauCeti.Probability.deriv_pgf_zero, TauCeti.Probability.pgf_zero, infinitesimalPGF_zero] at h0
  rw [mbpSurvivalProb_def, mbpSurvivalPGF_def, TauCeti.Probability.pgf_zero]
  simpa only [sub_sub_cancel] using h0

end FactorizationAndForwardODE

end ProbabilityTheory

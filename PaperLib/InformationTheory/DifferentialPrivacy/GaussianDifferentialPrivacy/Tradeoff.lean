module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Properties of Hypothesis-Testing Tradeoff Functions and Post-Processing

This module proves the foundational analytic, Neyman–Pearson, data-processing, and mixture-convexity
theorems for hypothesis-testing tradeoff functions `PaperLib.InformationTheory.tradeoff` and
$f$-differential privacy `PaperLib.InformationTheory.IsFDP`:

1. **Bounds, boundary values, and self-tradeoff**: nonnegativity, upper bounds by $1$ and
   $1 - \alpha$, vanishing for $\alpha \ge 1$, the self-tradeoff identity $T(P, P)(\alpha) =
   1 - \alpha$ on $[0, 1]$, and exact characterization $T(P, Q)(0) = 1 \iff Q \ll P$.
2. **Neyman–Pearson characterizations**: attainment of $T(P, Q)(\alpha) = 1 - \beta_{\varphi^*}(Q)$
   at every most powerful test, quantile-calibrated threshold evaluation on $(0, 1)$,
   singular-support evaluation at $\alpha = 0$, and unconditional existence on $[0, 1]$.
3. **Analytic tradeoff-function axioms**: antitonicity on $[0, \infty)$, convexity on $[0, \infty)$,
   full continuity on $[0, 1]$ (via `ConvexOn.continuousOn_interior` on $(0, 1)$, sandwiching at
   $\alpha = 1$, and Neyman–Pearson excess-power convergence at $\alpha = 0$), establishing
   `PaperLib.InformationTheory.isTradeoffFunction_tradeoff`.
4. **Data processing and mixture Jensen lower bound**: post-processing invariance under measurable
   maps (`Measure.map`), Markov kernels (`Measure.bind` and `ProbabilityTheory.Kernel.comp`),
   `PaperLib.InformationTheory.IsFDP.map`, `PaperLib.InformationTheory.IsFDP.bind`, a convex-mixture
   Jensen lower bound `PaperLib.InformationTheory.le_tradeoff_bind_of_convexOn`, and
   `PaperLib.InformationTheory.IsFDP.bind_const`.
5. **Concrete witnesses on `Bool`**: exact evaluations for mutually singular Dirac measures and an
   asymmetric piecewise-linear Bernoulli tradeoff witness `max ((1 - α) / 2) (1 - 2 * α)`.

## Main declarations

- `PaperLib.InformationTheory.tradeoff_nonneg`, `PaperLib.InformationTheory.tradeoff_le_one`,
  `PaperLib.InformationTheory.tradeoff_le_one_sub`, `PaperLib.InformationTheory.tradeoff_mem_Icc`,
  `PaperLib.InformationTheory.tradeoff_eq_zero_of_one_le`,
  `PaperLib.InformationTheory.tradeoff_one`, `PaperLib.InformationTheory.tradeoff_self`,
  `PaperLib.InformationTheory.tradeoff_zero_eq_one_iff`: bounds, boundary values, and self-tradeoff.
- `PaperLib.InformationTheory.tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest`,
  `PaperLib.InformationTheory.le_tradeoff_of_isMostPowerfulTest`,
  `PaperLib.InformationTheory.exists_isMostPowerfulTest_and_tradeoff_eq`,
  `PaperLib.InformationTheory.tradeoff_npTest_eq`,
  `PaperLib.InformationTheory.tradeoff_npTest_npQuantile_eq`,
  `PaperLib.InformationTheory.tradeoff_zero_eq_one_sub_testPower_npSingularTest`: Neyman–Pearson
  identities.
- `PaperLib.InformationTheory.tradeoff_antitoneOn`, `PaperLib.InformationTheory.tradeoff_convexOn`,
  `PaperLib.InformationTheory.continuousOn_tradeoff`,
  `PaperLib.InformationTheory.isTradeoffFunction_tradeoff`: analytic properties of `tradeoff P Q`.
- `PaperLib.InformationTheory.tradeoff_le_tradeoff_map`,
  `PaperLib.InformationTheory.tradeoff_le_tradeoff_bind`,
  `PaperLib.InformationTheory.tradeoff_le_tradeoff_comp_kernel`,
  `PaperLib.InformationTheory.IsFDP.map`, `PaperLib.InformationTheory.IsFDP.bind`,
  `PaperLib.InformationTheory.IsFDP.comp_kernel`, `PaperLib.InformationTheory.isFDP_const`,
  `PaperLib.InformationTheory.le_tradeoff_bind_of_convexOn`,
  `PaperLib.InformationTheory.IsFDP.bind_const`: post-processing and mixture preservation.
- `PaperLib.InformationTheory.tradeoff_dirac_false_dirac_true`: concrete singular-Dirac
  tradeoff evaluation on `Bool`.

## References

* E Chen, Yang Cao, Yifei Ge, *Renyi Differential Privacy in the Shuffle Model: Enhanced
  Amplification Bounds*, arXiv:2401.04306 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Basic bounds, boundary values, and self-tradeoff -/

section BoundsAndBoundaries

private lemma testPower_le_measureReal_univ {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsFiniteMeasure Q] {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ Q ≤ Q.real univ := by
  rw [testPower_def]
  have h1 : Integrable (fun _ : X ↦ (1 : ℝ)) Q := integrable_const 1
  have hle := integral_mono (hφ.integrable Q) h1 hφ.le_one
  simpa [smul_eq_mul] using hle

private lemma tradeoff_bddBelow {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure Q] (α : ℝ) :
    BddBelow ((fun φ ↦ 1 - testPower φ Q) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}) := by
  refine ⟨1 - Q.real univ, ?_⟩
  rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩
  linarith [testPower_le_measureReal_univ Q hφ]

/-- Every randomized test with $\beta_\varphi(P) \le \alpha$ upper-bounds `tradeoff P Q α` by
$1 - \beta_\varphi(Q)$. -/
lemma tradeoff_le_one_sub_testPower {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure Q] {α : ℝ} {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (hφP : testPower φ P ≤ α) :
    tradeoff P Q α ≤ 1 - testPower φ Q := by
  rw [tradeoff_def]
  exact csInf_le (tradeoff_bddBelow P Q α) ⟨φ, ⟨hφ, hφP⟩, rfl⟩

/-- For any probability measure $Q$, `tradeoff P Q α` is nonnegative for all
$\alpha \in \mathbb{R}$. -/
theorem tradeoff_nonneg {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure Q] (α : ℝ) : 0 ≤ tradeoff P Q α := by
  rw [tradeoff_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨φ, ⟨hφ, _⟩, rfl⟩
  linarith [hφ.testPower_le_one Q]

/-- For any finite measure $Q$, `tradeoff P Q α ≤ 1` for all $\alpha \in \mathbb{R}$. -/
theorem tradeoff_le_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure Q] (α : ℝ) : tradeoff P Q α ≤ 1 := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeoff_of_neg P Q hα]
    exact zero_le_one
  · have h0 : IsRandomizedTest (0 : X → ℝ) := isRandomizedTest_const ⟨le_rfl, zero_le_one⟩
    have hle := tradeoff_le_one_sub_testPower P Q h0 (by simpa using hα)
    simpa using hle

/-- For probability measures $P, Q$ and $\alpha \in [0, 1]$, `tradeoff P Q α ≤ 1 - α`. -/
theorem tradeoff_le_one_sub {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff P Q α ≤ 1 - α := by
  have hconst : IsRandomizedTest (fun _ : X ↦ α) := isRandomizedTest_const hα
  have hP : testPower (fun _ : X ↦ α) P ≤ α := by
    rw [testPower_const, probReal_univ, mul_one]
  have hQ : testPower (fun _ : X ↦ α) Q = α := by
    rw [testPower_const, probReal_univ, mul_one]
  simpa [hQ] using tradeoff_le_one_sub_testPower P Q hconst hP

/-- For a probability measure $Q$, `tradeoff P Q α` lies in $[0, 1]$ for all
$\alpha \in \mathbb{R}$. -/
theorem tradeoff_mem_Icc {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure Q] (α : ℝ) : tradeoff P Q α ∈ Icc (0 : ℝ) 1 :=
  ⟨tradeoff_nonneg P Q α, tradeoff_le_one P Q α⟩

/-- For probability measures $P, Q$ and $\alpha \ge 1$, `tradeoff P Q α = 0`. -/
theorem tradeoff_eq_zero_of_one_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) :
    tradeoff P Q α = 0 := by
  refine le_antisymm ?_ (tradeoff_nonneg P Q α)
  have h1 : IsRandomizedTest (1 : X → ℝ) := isRandomizedTest_const ⟨zero_le_one, le_rfl⟩
  have hP : testPower (1 : X → ℝ) P ≤ α := by simpa using hα
  simpa using tradeoff_le_one_sub_testPower P Q h1 hP

/-- For probability measures $P, Q$, `tradeoff P Q 1 = 0`. -/
@[simp, grind =] theorem tradeoff_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : tradeoff P Q 1 = 0 :=
  tradeoff_eq_zero_of_one_le P Q le_rfl

/-- For any probability measure $P$ and $\alpha \in [0, 1]$, `tradeoff P P α = 1 - α`. -/
theorem tradeoff_self {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff P P α = 1 - α := by
  refine le_antisymm (tradeoff_le_one_sub P P hα) ?_
  rw [tradeoff_def]
  refine le_csInf
    ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩, by simp⟩ ?_
  rintro _ ⟨φ, ⟨_, hφP⟩, rfl⟩
  linarith

end BoundsAndBoundaries

/-! ### Neyman–Pearson characterizations of the tradeoff curve -/

section NeymanPearsonTradeoff

/-- Any level-$\alpha$ most powerful test $\varphi^*$ minimizes $1 - \beta_\varphi(Q)$ over all
randomized tests with $\beta_\varphi(P) \le \alpha$. -/
theorem isLeast_one_sub_testPower_of_isMostPowerfulTest {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {α : ℝ} {φStar : X → ℝ} (hmp : IsMostPowerfulTest P Q α φStar) :
    IsLeast ((fun φ ↦ 1 - testPower φ Q) '' {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α})
      (1 - testPower φStar Q) := by
  rcases isMostPowerfulTest_iff.mp hmp with ⟨hφ, hle, hmax⟩
  refine ⟨⟨φStar, ⟨hφ, hle⟩, rfl⟩, ?_⟩
  rintro _ ⟨φ, ⟨hφ', hle'⟩, rfl⟩
  linarith [hmax φ hφ' hle']

/-- Any level-$\alpha$ most powerful test $\varphi^*$ attains
$T(P, Q)(\alpha) = 1 - \beta_{\varphi^*}(Q)$. -/
theorem tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {α : ℝ} {φStar : X → ℝ} (hmp : IsMostPowerfulTest P Q α φStar) :
    tradeoff P Q α = 1 - testPower φStar Q := by
  rw [tradeoff_def]
  exact (isLeast_one_sub_testPower_of_isMostPowerfulTest hmp).csInf_eq

/-- A level-$\alpha'$ most powerful test with $0 \le \alpha \le \alpha'$ lower-bounds
$T(P, Q)(\alpha)$ by $1 - \beta_{\varphi^*}(Q)$. -/
theorem le_tradeoff_of_isMostPowerfulTest {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} {α α' : ℝ} {φStar : X → ℝ} (hα : 0 ≤ α) (hαα' : α ≤ α')
    (hmp : IsMostPowerfulTest P Q α' φStar) :
    1 - testPower φStar Q ≤ tradeoff P Q α := by
  rcases isMostPowerfulTest_iff.mp hmp with ⟨_, _, hmax⟩
  rw [tradeoff_def]
  refine le_csInf
    ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, by simp⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  linarith [hmax φ hφ (hφP.trans hαα')]

/-- For probability measures $P, Q$ and every $\alpha \in [0, 1]$, there exists a level-$\alpha$
most powerful test $\varphi^*$ with exact size $\beta_{\varphi^*}(P) = \alpha$ attaining
$T(P, Q)(\alpha) = 1 - \beta_{\varphi^*}(Q)$. -/
theorem exists_isMostPowerfulTest_and_tradeoff_eq {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : X → ℝ, IsMostPowerfulTest P Q α φStar ∧ testPower φStar P = α ∧
      tradeoff P Q α = 1 - testPower φStar Q := by
  obtain ⟨φStar, hmp, hP⟩ := exists_isMostPowerfulTest_and_testPower_eq P Q hα
  exact ⟨φStar, hmp, hP, tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest hmp⟩

/-- For finite measures $P, Q$, $k \ge 0$, and $\gamma \in [0, 1]$, the Neyman–Pearson threshold
test `npTest P Q k γ` achieves $T(P, Q)(\beta_{\varphi^*}(P)) = 1 - \beta_{\varphi^*}(Q)$. -/
theorem tradeoff_npTest_eq {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {k γ : ℝ} (hk : 0 ≤ k)
    (hγ : γ ∈ Icc (0 : ℝ) 1) :
    tradeoff P Q (testPower (npTest P Q k γ) P) = 1 - testPower (npTest P Q k γ) Q :=
  tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest (isMostPowerfulTest_npTest P Q hk hγ)

/-- For probability measures $P, Q$ and $\alpha \in (0, 1)$, the quantile-calibrated Neyman–Pearson
test attains $T(P, Q)(\alpha)$. -/
theorem tradeoff_npTest_npQuantile_eq {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeoff P Q α =
      1 - testPower (npTest P Q (npQuantileThreshold P Q α) (npQuantileWeight P Q α)) Q :=
  tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest
    (isMostPowerfulTest_npTest_npQuantile P Q hα)

/-- For finite measures $P, Q$, $T(P, Q)(0) = 1 - \beta_{\varphi^{\mathrm{sing}}}(Q)$. -/
theorem tradeoff_zero_eq_one_sub_testPower_npSingularTest {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tradeoff P Q 0 = 1 - testPower (npSingularTest P Q) Q :=
  tradeoff_eq_one_sub_testPower_of_isMostPowerfulTest (isMostPowerfulTest_npSingularTest P Q)

/-- For finite measures $P, Q$, $T(P, Q)(0) = 1$ if and only if $Q \ll P$. -/
theorem tradeoff_zero_eq_one_iff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tradeoff P Q 0 = 1 ↔ Q ≪ P := by
  refine ⟨fun htr ↦ Measure.AbsolutelyContinuous.mk fun E hE hPE ↦ ?_, fun hQP ↦ ?_⟩
  · have hφ : IsRandomizedTest (E.indicator 1) := isRandomizedTest_indicator_one hE
    have hφP : testPower (E.indicator 1) P ≤ 0 := by
      rw [testPower_indicator_one hE, measureReal_def, hPE, ENNReal.toReal_zero]
    have hle := tradeoff_le_one_sub_testPower P Q hφ hφP
    rw [htr, testPower_indicator_one hE] at hle
    have hQ0 : Q.real E = 0 := le_antisymm (by linarith) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top Q E)).mp hQ0
  · have hacP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
    have haeP : ∀ᵐ x ∂P, 0 < (P.rnDeriv (P + Q) x).toReal := by
      filter_upwards [Measure.rnDeriv_pos hacP, hacP.ae_le (P.rnDeriv_lt_top (P + Q))] with
        x hx0 hxt
      exact ENNReal.toReal_pos hx0.ne' hxt.ne
    have hsing : testPower (npSingularTest P Q) Q = 0 := by
      rw [testPower_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hQP haeP] with x hx
      simp [npSingularTest_apply, hx.ne']
    rw [tradeoff_zero_eq_one_sub_testPower_npSingularTest, hsing, sub_zero]

/-- If $Q \ll P$ for finite measures $P, Q$, then $T(P, Q)(0) = 1$. -/
theorem tradeoff_zero_eq_one_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q ≪ P) :
    tradeoff P Q 0 = 1 :=
  (tradeoff_zero_eq_one_iff P Q).mpr hQP

end NeymanPearsonTradeoff

/-! ### Antitonicity, convexity, continuity, and tradeoff axioms -/

section AnalyticProperties

/-- For any finite measure $Q$, `tradeoff P Q` is antitone on $[0, \infty)$. -/
theorem tradeoff_antitoneOn_Ici {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure Q] : AntitoneOn (tradeoff P Q) (Ici (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  rw [tradeoff_def, tradeoff_def]
  refine csInf_le_csInf (tradeoff_bddBelow P Q α₂)
    ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα₁⟩, by simp⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  exact ⟨φ, ⟨hφ, hφP.trans h₁₂⟩, rfl⟩

/-- For any finite measure $Q$, `tradeoff P Q` is antitone on $[0, 1]$. -/
theorem tradeoff_antitoneOn {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure Q] : AntitoneOn (tradeoff P Q) (Icc (0 : ℝ) 1) :=
  (tradeoff_antitoneOn_Ici P Q).mono Icc_subset_Ici_self

/-- For probability measures $P, Q$, `tradeoff P Q` is convex on $[0, \infty)$. -/
theorem tradeoff_convexOn_Ici {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConvexOn ℝ (Ici (0 : ℝ)) (tradeoff P Q) := by
  refine ⟨convex_Ici 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  have hex : ∀ α : ℝ, 0 ≤ α →
      ∃ φ : X → ℝ, IsRandomizedTest φ ∧ testPower φ P ≤ α ∧
        tradeoff P Q α = 1 - testPower φ Q := by
    intro α hα
    rcases le_or_gt α 1 with hle1 | hgt1
    · obtain ⟨φ, hmp, hP, hT⟩ := exists_isMostPowerfulTest_and_tradeoff_eq P Q ⟨hα, hle1⟩
      exact ⟨φ, (isMostPowerfulTest_iff.mp hmp).1, hP.le, hT⟩
    · refine ⟨1, isRandomizedTest_const ⟨zero_le_one, le_rfl⟩, by simpa using hgt1.le, ?_⟩
      rw [tradeoff_eq_zero_of_one_le P Q hgt1.le]
      simp
  obtain ⟨φ₁, hφ₁, hP₁, hT₁⟩ := hex α₁ hα₁
  obtain ⟨φ₂, hφ₂, hP₂, hT₂⟩ := hex α₂ hα₂
  let φ : X → ℝ := fun x ↦ a * φ₁ x + b * φ₂ x
  have hφ : IsRandomizedTest φ := by
    refine isRandomizedTest_iff.mpr
      ⟨(hφ₁.measurable.const_mul a).add (hφ₂.measurable.const_mul b), fun x ↦ ⟨?_, ?_⟩⟩
    · exact add_nonneg (mul_nonneg ha (hφ₁.nonneg x)) (mul_nonneg hb (hφ₂.nonneg x))
    · nlinarith [hφ₁.le_one x, hφ₂.le_one x]
  have hφP : testPower φ P ≤ a * α₁ + b * α₂ := by
    rw [testPower_def, integral_add ((hφ₁.integrable P).const_mul a)
        ((hφ₂.integrable P).const_mul b),
      integral_const_mul, integral_const_mul, ← testPower_def, ← testPower_def]
    exact add_le_add (mul_le_mul_of_nonneg_left hP₁ ha) (mul_le_mul_of_nonneg_left hP₂ hb)
  have hφQ : 1 - testPower φ Q = a * (1 - testPower φ₁ Q) + b * (1 - testPower φ₂ Q) := by
    rw [testPower_def, integral_add ((hφ₁.integrable Q).const_mul a)
        ((hφ₂.integrable Q).const_mul b),
      integral_const_mul, integral_const_mul, ← testPower_def, ← testPower_def]
    nlinarith
  have hle := tradeoff_le_one_sub_testPower P Q hφ hφP
  rw [← hT₁, ← hT₂] at hφQ
  simp only [smul_eq_mul]
  linarith

/-- For probability measures $P, Q$, `tradeoff P Q` is convex on $[0, 1]$. -/
theorem tradeoff_convexOn {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (tradeoff P Q) :=
  (tradeoff_convexOn_Ici P Q).subset Icc_subset_Ici_self (convex_Icc 0 1)

/-- Right-continuity of `tradeoff P Q` at $\alpha = 0$ on $[0, 1]$. -/
theorem continuousWithinAt_tradeoff_zero {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ContinuousWithinAt (tradeoff P Q) (Icc (0 : ℝ) 1) 0 := by
  let p₀ : X → ℝ := fun x ↦ (P.rnDeriv (P + Q) x).toReal
  let p₁ : X → ℝ := fun x ↦ (Q.rnDeriv (P + Q) x).toReal
  have hm0 : Measurable p₀ := (Measure.measurable_rnDeriv P (P + Q)).ennreal_toReal
  have hm1 : Measurable p₁ := (Measure.measurable_rnDeriv Q (P + Q)).ennreal_toReal
  let A : ℕ → Set X := fun n ↦ {x | (n : ℝ) * p₀ x < p₁ x}
  have hAm : ∀ n : ℕ, MeasurableSet (A n) :=
    fun n ↦ measurableSet_lt (measurable_const.mul hm0) hm1
  have hAanti : Antitone A := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmn' ENNReal.toReal_nonneg) hx
  have hAiInter : (⋂ n : ℕ, A n) = {x | p₀ x = 0 ∧ 0 < p₁ x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, A]
    refine ⟨fun h ↦ ?_, fun ⟨hp0, hp1⟩ n ↦ by simpa [hp0] using hp1⟩
    have hp1 : 0 < p₁ x := by simpa using h 0
    refine ⟨?_, hp1⟩
    by_contra hp0_ne
    have hp0_pos : 0 < p₀ x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0_ne)
    obtain ⟨n, hn⟩ := exists_nat_gt (p₁ x / p₀ x)
    exact not_lt_of_gt ((div_lt_iff₀ hp0_pos).mp hn) (h n)
  have hsing_meas : MeasurableSet {x | p₀ x = 0 ∧ 0 < p₁ x} :=
    (measurableSet_eq_fun hm0 measurable_const).inter (measurableSet_lt measurable_const hm1)
  have hsing_ind : npSingularTest P Q = {x | p₀ x = 0 ∧ 0 < p₁ x}.indicator 1 := by
    ext x
    rw [npSingularTest_apply]
    by_cases h : p₀ x = 0 ∧ 0 < p₁ x <;> simp [p₀, p₁, h]
  have hnp_ind : ∀ n : ℕ, npTest P Q n 0 = (A n).indicator 1 := by
    intro n
    ext x
    rw [npTest_apply]
    by_cases h : (n : ℝ) * p₀ x < p₁ x
    · have h' : (n : ℝ) * (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal := h
      rw [ite_eq_left h', indicator_of_mem (h : x ∈ A n), Pi.one_apply]
    · have h' : ¬ (n : ℝ) * (P.rnDeriv (P + Q) x).toReal < (Q.rnDeriv (P + Q) x).toReal := h
      rw [ite_eq_right h', indicator_of_notMem (h : x ∉ A n)]
      split_ifs <;> rfl
  have htend_meas : Tendsto (fun n : ℕ ↦ Q (A n)) atTop (𝓝 (Q (⋂ n : ℕ, A n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hAm n).nullMeasurableSet) hAanti
      ⟨0, measure_ne_top Q (A 0)⟩
  have htend_real : Tendsto (fun n : ℕ ↦ Q.real (A n)) atTop (𝓝 (Q.real (⋂ n : ℕ, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top Q (⋂ n : ℕ, A n))).comp htend_meas
  have htend : Tendsto (fun n : ℕ ↦ 1 - testPower (npTest P Q n 0) Q) atTop
      (𝓝 (tradeoff P Q 0)) := by
    have hlim_eq : 1 - Q.real (⋂ n : ℕ, A n) = tradeoff P Q 0 := by
      rw [hAiInter, ← testPower_indicator_one hsing_meas, ← hsing_ind,
        tradeoff_zero_eq_one_sub_testPower_npSingularTest]
    have hfn_eq : (fun n : ℕ ↦ 1 - testPower (npTest P Q n 0) Q) = fun n : ℕ ↦ 1 - Q.real (A n) :=
      funext fun n ↦ by rw [hnp_ind n, testPower_indicator_one (hAm n)]
    rw [hfn_eq, ← hlim_eq]
    exact tendsto_const_nhds.sub htend_real
  have hlower : ∀ (n : ℕ) {α : ℝ}, 0 ≤ α →
      1 - testPower (npTest P Q n 0) Q - (n : ℝ) * α ≤ tradeoff P Q α := by
    intro n α hα
    rw [tradeoff_def]
    refine le_csInf
      ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
    have hex := npTest_excess_power_le P Q (n : ℝ) (left_mem_Icc.mpr zero_le_one) hφ
    have hnp0 : 0 ≤ testPower (npTest P Q n 0) P :=
      (isRandomizedTest_npTest P Q (n : ℝ) (left_mem_Icc.mpr zero_le_one)).testPower_nonneg P
    have hmul : (n : ℝ) * (-α) ≤ (n : ℝ) * (testPower (npTest P Q n 0) P - testPower φ P) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  have hN0 := hN N le_rfl
  rw [Real.dist_eq] at hN0
  refine ⟨ε / (2 * ((N : ℝ) + 1)), div_pos hε (by positivity), fun {α} hα hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hα.1] at hdist
  have hNα : (N : ℝ) * α ≤ ε / 2 := by
    have hmul : (N : ℝ) * α ≤ (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg N)
    have hfrac : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    exact hmul.trans hfrac
  have hup : tradeoff P Q α ≤ tradeoff P Q 0 :=
    tradeoff_antitoneOn P Q (left_mem_Icc.mpr zero_le_one) hα hα.1
  have hlow := hlower N hα.1
  rw [Real.dist_eq, abs_sub_lt_iff]
  refine ⟨by linarith, by linarith [(abs_lt.mp hN0).1]⟩

/-- Left-continuity of `tradeoff P Q` at $\alpha = 1$ on $[0, 1]$. -/
theorem continuousWithinAt_tradeoff_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ContinuousWithinAt (tradeoff P Q) (Icc (0 : ℝ) 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {α} hα hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hα.2)] at hdist
  rw [tradeoff_one, Real.dist_eq, sub_zero, abs_of_nonneg (tradeoff_nonneg P Q α)]
  exact (tradeoff_le_one_sub P Q hα).trans_lt hdist

/-- For probability measures $P, Q$, `tradeoff P Q` is continuous on $[0, 1]$. -/
theorem continuousOn_tradeoff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ContinuousOn (tradeoff P Q) (Icc (0 : ℝ) 1) := by
  intro α hα
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · exact continuousWithinAt_tradeoff_zero P Q
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact continuousWithinAt_tradeoff_one P Q
    · have hint : α ∈ interior (Icc (0 : ℝ) 1) := by
        rw [interior_Icc]
        exact ⟨hα0, hα1⟩
      exact (((tradeoff_convexOn P Q).continuousOn_interior α hint).continuousAt
        (isOpen_interior.mem_nhds hint)).continuousWithinAt

/-- For any two probability measures $P, Q$, `tradeoff P Q` satisfies
`PaperLib.InformationTheory.IsTradeoffFunction`. -/
theorem isTradeoffFunction_tradeoff {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsTradeoffFunction (tradeoff P Q) :=
  isTradeoffFunction_iff.mpr ⟨tradeoff_convexOn P Q, tradeoff_antitoneOn P Q,
    continuousOn_tradeoff P Q, fun α hα ↦ ⟨tradeoff_nonneg P Q α, tradeoff_le_one_sub P Q hα⟩⟩

end AnalyticProperties

/-! ### Post-processing data processing and mixture preservation -/

section PostProcessingAndMixtures

/-- **Post-processing inequality for measurable maps**: for any finite measure $Q$ (and arbitrary
$P$) and measurable map $f : X \to Y$, $T(P, Q)(\alpha) \le T(f_* P, f_* Q)(\alpha)$. -/
theorem tradeoff_le_tradeoff_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure Q] {f : X → Y} (hf : Measurable f) (α : ℝ) :
    tradeoff P Q α ≤ tradeoff (P.map f) (Q.map f) α := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeoff_of_neg _ _ hα, tradeoff_of_neg _ _ hα]
  · rw [tradeoff_def, tradeoff_def]
    refine csInf_le_csInf (tradeoff_bddBelow P Q α)
      ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
    have hcomp : IsRandomizedTest (φ ∘ f) :=
      isRandomizedTest_iff.mpr ⟨hφ.measurable.comp hf, fun x ↦ hφ.mem_Icc (f x)⟩
    have hpowP : testPower (φ ∘ f) P = testPower φ (P.map f) := by
      rw [testPower_def, testPower_def,
        integral_map hf.aemeasurable hφ.measurable.aestronglyMeasurable]
      rfl
    have hpowQ : testPower (φ ∘ f) Q = testPower φ (Q.map f) := by
      rw [testPower_def, testPower_def,
        integral_map hf.aemeasurable hφ.measurable.aestronglyMeasurable]
      rfl
    exact ⟨φ ∘ f, ⟨hcomp, hpowP.symm ▸ hφP⟩, congrArg (1 - ·) hpowQ⟩

private lemma isFiniteMeasure_bind_of_isProbabilityMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (R : Measure X) [IsFiniteMeasure R]
    {κ : X → Measure Y} (hκ : AEMeasurable κ R) (hProb : ∀ᵐ x ∂R, IsProbabilityMeasure (κ x)) :
    IsFiniteMeasure (R.bind κ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hκ]
  have hae : (fun x ↦ κ x univ) =ᵐ[R] fun _ ↦ 1 :=
    hProb.mono fun x hx ↦ hx.measure_univ
  rw [lintegral_congr_ae hae, lintegral_const, one_mul]
  exact measure_lt_top R univ

/-- **Post-processing inequality for Markov kernels (`Measure.bind`)**: for finite measures $P, Q$
and a measurable family of probability measures $\kappa : X \to \mathrm{Measure}\,Y$,
$T(P, Q)(\alpha) \le T(P.\mathrm{bind}\,\kappa, Q.\mathrm{bind}\,\kappa)(\alpha)$. -/
theorem tradeoff_le_tradeoff_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {κ : X → Measure Y}
    (hκ : Measurable κ) (hProb : ∀ x, IsProbabilityMeasure (κ x)) (α : ℝ) :
    tradeoff P Q α ≤ tradeoff (P.bind κ) (Q.bind κ) α := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeoff_of_neg _ _ hα, tradeoff_of_neg _ _ hα]
  · have _ : IsFiniteMeasure (P.bind κ) :=
      isFiniteMeasure_bind_of_isProbabilityMeasure P hκ.aemeasurable (ae_of_all P hProb)
    have _ : IsFiniteMeasure (Q.bind κ) :=
      isFiniteMeasure_bind_of_isProbabilityMeasure Q hκ.aemeasurable (ae_of_all Q hProb)
    rw [tradeoff_def, tradeoff_def]
    refine csInf_le_csInf (tradeoff_bddBelow P Q α)
      ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩, by simp⟩ ?_
    rintro _ ⟨ψ, ⟨hψ, hψP⟩, rfl⟩
    let φ : X → ℝ := fun x ↦ testPower ψ (κ x)
    have hmφ : Measurable φ := by
      have heq : φ = fun x ↦ (∫⁻ y, ENNReal.ofReal (ψ y) ∂(κ x)).toReal := by
        ext x
        dsimp only [φ]
        rw [testPower_def]
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ.nonneg)
          hψ.measurable.aestronglyMeasurable
      rw [heq]
      exact ((Measure.measurable_lintegral hψ.measurable.ennreal_ofReal).comp hκ).ennreal_toReal
    have hφ : IsRandomizedTest φ :=
      isRandomizedTest_iff.mpr ⟨hmφ, fun x ↦ hψ.testPower_mem_Icc (κ x)⟩
    have hpowP : testPower φ P = testPower ψ (P.bind κ) := by
      rw [testPower_def, testPower_def,
        Measure.integral_bind hκ.aemeasurable (hψ.integrable (P.bind κ))]
      simp only [φ, testPower_def]
    have hpowQ : testPower φ Q = testPower ψ (Q.bind κ) := by
      rw [testPower_def, testPower_def,
        Measure.integral_bind hκ.aemeasurable (hψ.integrable (Q.bind κ))]
      simp only [φ, testPower_def]
    exact ⟨φ, ⟨hφ, hpowP.symm ▸ hψP⟩, congrArg (1 - ·) hpowQ⟩

/-- **Post-processing inequality for `ProbabilityTheory.Kernel`**: for finite measures $P, Q$
and a Markov kernel $\kappa$, $T(P, Q)(\alpha) \le T(\kappa \circ_m P, \kappa \circ_m Q)(\alpha)$.
-/
theorem tradeoff_le_tradeoff_comp_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ : Kernel X Y) [IsMarkovKernel κ]
    (α : ℝ) :
    tradeoff P Q α ≤ tradeoff (κ ∘ₘ P) (κ ∘ₘ Q) α :=
  tradeoff_le_tradeoff_bind P Q κ.measurable IsMarkovKernel.isProbabilityMeasure α

/-- Post-processing invariance of $f$-differential privacy under measurable maps. -/
theorem IsFDP.map {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {f : ℝ → ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsFDP f M) {g : Y → Y'} (hg : Measurable g) :
    IsFDP f (fun S ↦ (M S).map g) :=
  isFDP_iff.mpr fun _ _ hAdj α hα ↦
    ((isFDP_iff.mp h) hAdj α hα).trans (tradeoff_le_tradeoff_map _ _ hg α)

/-- Post-processing invariance of $f$-differential privacy under measurable Markov kernels
(`Measure.bind`). -/
theorem IsFDP.bind {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {f : ℝ → ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsFDP f M) {κ : Y → Measure Y'} (hκ : Measurable κ)
    (hProb : ∀ y, IsProbabilityMeasure (κ y)) :
    IsFDP f (fun S ↦ (M S).bind κ) :=
  isFDP_iff.mpr fun _ _ hAdj α hα ↦
    ((isFDP_iff.mp h) hAdj α hα).trans (tradeoff_le_tradeoff_bind _ _ hκ hProb α)

/-- Post-processing invariance of $f$-differential privacy under `ProbabilityTheory.Kernel`. -/
theorem IsFDP.comp_kernel {Z : Type*} {n : ℕ} {Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {f : ℝ → ℝ} {M : (Fin n → Z) → Measure Y} [∀ S, IsFiniteMeasure (M S)]
    (h : IsFDP f M) (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsFDP f (fun S ↦ κ ∘ₘ M S) :=
  h.bind κ.measurable IsMarkovKernel.isProbabilityMeasure

/-- Any dataset-independent probability mechanism satisfies $f$-differential privacy whenever
$f(\alpha) \le 1 - \alpha$ on $[0, 1]$ (in particular, for every `IsTradeoffFunction f`). -/
theorem isFDP_const {Z : Type*} {n : ℕ} {Y : Type*} [MeasurableSpace Y] {f : ℝ → ℝ}
    (hf : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ 1 - α) (P : Measure Y) [IsProbabilityMeasure P] :
    IsFDP f (fun (_ : Fin n → Z) ↦ P) :=
  isFDP_iff.mpr fun _ _ _ α hα ↦ (hf α hα).trans_eq (tradeoff_self P hα).symm

/-- **Mixture Jensen lower bound**: if $\nu$ is a probability measure on $Z$, $\kappa_0, \kappa_1$
are $\nu$-a.e. measurable families of probability measures, and $f$ is convex, antitone, and
continuous on $[0, 1]$ with $f(a) \le T(\kappa_0(z), \kappa_1(z))(a)$ for $\nu$-a.e. $z$ and all
$a \in [0, 1]$, then
$f(\alpha) \le T(\nu.\mathrm{bind}\,\kappa_0, \nu.\mathrm{bind}\,\kappa_1)(\alpha)$ for all
$\alpha \in [0, 1]$. -/
theorem le_tradeoff_bind_of_convexOn {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {ν : Measure Z} [IsProbabilityMeasure ν] {κ₀ κ₁ : Z → Measure Y}
    (hκ₀ : AEMeasurable κ₀ ν) (hκ₁ : AEMeasurable κ₁ ν)
    (hProb₀ : ∀ᵐ z ∂ν, IsProbabilityMeasure (κ₀ z))
    (hProb₁ : ∀ᵐ z ∂ν, IsProbabilityMeasure (κ₁ z))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1)) (hf_anti : AntitoneOn f (Icc (0 : ℝ) 1))
    (hle : ∀ᵐ z ∂ν, ∀ a ∈ Icc (0 : ℝ) 1, f a ≤ tradeoff (κ₀ z) (κ₁ z) a)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    f α ≤ tradeoff (ν.bind κ₀) (ν.bind κ₁) α := by
  have _ : IsProbabilityMeasure (ν.bind κ₀) := isProbabilityMeasure_bind hκ₀ hProb₀
  have _ : IsProbabilityMeasure (ν.bind κ₁) := isProbabilityMeasure_bind hκ₁ hProb₁
  rw [tradeoff_def]
  refine le_csInf
    ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩, by simp⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  let p₀ : Z → ℝ := fun z ↦ testPower φ (κ₀ z)
  let p₁ : Z → ℝ := fun z ↦ testPower φ (κ₁ z)
  have hp₀_int : Integrable p₀ ν := by
    dsimp only [p₀]
    simp_rw [testPower_def]
    exact Measure.integrable_integral_bind hκ₀ (hφ.integrable (ν.bind κ₀))
  have hp₁_int : Integrable p₁ ν := by
    dsimp only [p₁]
    simp_rw [testPower_def]
    exact Measure.integrable_integral_bind hκ₁ (hφ.integrable (ν.bind κ₁))
  have hp₀_mem : ∀ᵐ z ∂ν, p₀ z ∈ Icc (0 : ℝ) 1 :=
    hProb₀.mono fun z hz ↦ by
      have _ := hz
      exact hφ.testPower_mem_Icc (κ₀ z)
  have hfp₀_int : Integrable (fun z ↦ f (p₀ z)) ν := by
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 :=
      fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg_cont : Continuous (fun t : ℝ ↦ f (clamp t)) :=
      hf_cont.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    have hgp₀ : Integrable (fun z ↦ f (clamp (p₀ z))) ν :=
      Integrable.of_bound (hg_cont.comp_aestronglyMeasurable hp₀_int.aestronglyMeasurable) C
        (ae_of_all ν fun z ↦ hC _ (hclamp_mem (p₀ z)))
    refine hgp₀.congr ?_
    filter_upwards [hp₀_mem] with z hz
    simp only [clamp, min_eq_right hz.2, max_eq_right hz.1]
  have hmean₀ : ∫ z, p₀ z ∂ν = testPower φ (ν.bind κ₀) := by
    dsimp only [p₀]
    simp_rw [testPower_def]
    exact (Measure.integral_bind hκ₀ (hφ.integrable (ν.bind κ₀))).symm
  have hmean₁ : ∫ z, p₁ z ∂ν = testPower φ (ν.bind κ₁) := by
    dsimp only [p₁]
    simp_rw [testPower_def]
    exact (Measure.integral_bind hκ₁ (hφ.integrable (ν.bind κ₁))).symm
  have hpt : ∀ᵐ z ∂ν, f (p₀ z) ≤ 1 - p₁ z := by
    filter_upwards [hProb₀, hProb₁, hle] with z hz₀ hz₁ hfz
    have _ := hz₀
    have _ := hz₁
    have hmem0 : p₀ z ∈ Icc (0 : ℝ) 1 := hφ.testPower_mem_Icc (κ₀ z)
    have htr : tradeoff (κ₀ z) (κ₁ z) (p₀ z) ≤ 1 - p₁ z :=
      tradeoff_le_one_sub_testPower (κ₀ z) (κ₁ z) hφ le_rfl
    exact (hfz (p₀ z) hmem0).trans htr
  have hjensen : f (∫ z, p₀ z ∂ν) ≤ ∫ z, f (p₀ z) ∂ν :=
    hf_conv.map_integral_le hf_cont isClosed_Icc hp₀_mem hp₀_int hfp₀_int
  have hint_mono : ∫ z, f (p₀ z) ∂ν ≤ ∫ z, (1 - p₁ z) ∂ν :=
    integral_mono_ae hfp₀_int ((integrable_const 1).sub hp₁_int) hpt
  have hanti : f α ≤ f (testPower φ (ν.bind κ₀)) :=
    hf_anti (hφ.testPower_mem_Icc (ν.bind κ₀)) hα hφP
  calc
    f α ≤ f (testPower φ (ν.bind κ₀)) := hanti
    _ = f (∫ z, p₀ z ∂ν) := by rw [hmean₀]
    _ ≤ ∫ z, f (p₀ z) ∂ν := hjensen
    _ ≤ ∫ z, (1 - p₁ z) ∂ν := hint_mono
    _ = 1 - testPower φ (ν.bind κ₁) := by
      rw [integral_sub (integrable_const 1) hp₁_int, integral_const, probReal_univ,
        smul_eq_mul, mul_one, hmean₁]

/-- Mixing a family of $f$-differentially private probability mechanisms over a probability measure
$\nu$ preserves $f$-differential privacy whenever $f$ is a canonical tradeoff function
(`PaperLib.InformationTheory.IsTradeoffFunction`). -/
theorem IsFDP.bind_const {S Z Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ] {n : ℕ}
    {ν : Measure S} [IsProbabilityMeasure ν] {A : S → (Fin n → Z) → Measure Θ} {f : ℝ → ℝ}
    (hf : IsTradeoffFunction f) (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hProb : ∀ s x, IsProbabilityMeasure (A s x)) (hFDP : ∀ s, IsFDP f (A s)) :
    IsFDP f (fun x ↦ ν.bind fun s ↦ A s x) := by
  refine isFDP_iff.mpr fun x x' hAdj α hα ↦ ?_
  exact le_tradeoff_bind_of_convexOn (hAm x) (hAm x') (ae_of_all ν fun s ↦ hProb s x)
    (ae_of_all ν fun s ↦ hProb s x') hf.convexOn hf.continuousOn hf.antitoneOn
    (ae_of_all ν fun s ↦ (fun a ha ↦ (hFDP s).le_tradeoff hAdj ha)) hα

end PostProcessingAndMixtures

/-! ### Concrete tradeoff evaluations and privacy witnesses on `Bool` -/

section ConcreteWitnesses

/-- Mutually singular Dirac measures $\delta_{\mathrm{false}}$ and $\delta_{\mathrm{true}}$ have
identically zero tradeoff on $[0, 1]$. -/
theorem tradeoff_dirac_false_dirac_true {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff (Measure.dirac false) (Measure.dirac true) α = 0 := by
  refine le_antisymm ?_ (tradeoff_nonneg _ _ α)
  let φ : Bool → ℝ := ({true} : Set Bool).indicator 1
  have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one (MeasurableSet.singleton true)
  have hP : testPower φ (Measure.dirac false) ≤ α := by
    simp only [φ, testPower_indicator_one (MeasurableSet.singleton true), measureReal_def,
      Measure.dirac_apply' _ (MeasurableSet.singleton true), mem_singleton_iff,
      Bool.false_eq_true, indicator_of_notMem, not_false_eq_true, ENNReal.toReal_zero]
    exact hα.1
  have hQ : testPower φ (Measure.dirac true) = 1 := by
    dsimp only [φ]
    rw [testPower_indicator_one (MeasurableSet.singleton true)]
    simp
  have hle := tradeoff_le_one_sub_testPower (Measure.dirac false) (Measure.dirac true) hφ hP
  linarith

private lemma isProbabilityMeasure_boolMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac false +
      ENNReal.ofReal b • Measure.dirac true) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma testPower_boolMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ : Bool → ℝ) :
    testPower φ (ENNReal.ofReal a • Measure.dirac false +
      ENNReal.ofReal b • Measure.dirac true) = a * φ false + b * φ true := by
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac false) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac true) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  rw [testPower_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Asymmetric Bernoulli tradeoff witness: the $(2/3, 1/3)$ vs $(1/3, 2/3)$ distributions on
`Bool` have exact piecewise-linear tradeoff curve $\max\bigl((1 - \alpha)/2, 1 - 2\alpha\bigr)$ on
$[0, 1]$. -/
private theorem tradeoff_bernoulli_witness {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    let P : Measure Bool :=
      ENNReal.ofReal (2 / 3) • Measure.dirac false + ENNReal.ofReal (1 / 3) • Measure.dirac true
    let Q : Measure Bool :=
      ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true
    tradeoff P Q α = max ((1 - α) / 2) (1 - 2 * α) := by
  intro P Q
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_boolMix (by norm_num) (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_boolMix (by norm_num) (by norm_num) (by norm_num)
  refine le_antisymm ?_ ?_
  · rcases le_total α (1 / 3) with hle | hge
    · let φ : Bool → ℝ := fun b ↦ if b then 3 * α else 0
      have hφ : IsRandomizedTest φ := by
        refine isRandomizedTest_iff.mpr ⟨.of_discrete, fun b ↦ ?_⟩
        cases b
        · simp [φ]
        · simp only [φ, ↓reduceIte]
          exact ⟨by linarith [hα.1], by linarith⟩
      have hP : testPower φ P ≤ α := by
        rw [testPower_boolMix (by norm_num) (by norm_num)]
        simp only [φ, Bool.false_eq_true, ↓reduceIte]
        linarith
      have hQ : 1 - testPower φ Q = 1 - 2 * α := by
        rw [testPower_boolMix (by norm_num) (by norm_num)]
        simp only [φ, Bool.false_eq_true, ↓reduceIte]
        ring
      have hmax : max ((1 - α) / 2) (1 - 2 * α) = 1 - 2 * α := max_eq_right (by linarith)
      rw [hmax, ← hQ]
      exact tradeoff_le_one_sub_testPower P Q hφ hP
    · let φ : Bool → ℝ := fun b ↦ if b then 1 else (3 * α - 1) / 2
      have hφ : IsRandomizedTest φ := by
        refine isRandomizedTest_iff.mpr ⟨.of_discrete, fun b ↦ ?_⟩
        cases b
        · simp only [φ, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by linarith, by linarith [hα.2]⟩
        · simp [φ]
      have hP : testPower φ P ≤ α := by
        rw [testPower_boolMix (by norm_num) (by norm_num)]
        simp only [φ, Bool.false_eq_true, ↓reduceIte]
        linarith
      have hQ : 1 - testPower φ Q = (1 - α) / 2 := by
        rw [testPower_boolMix (by norm_num) (by norm_num)]
        simp only [φ, Bool.false_eq_true, ↓reduceIte]
        ring
      have hmax : max ((1 - α) / 2) (1 - 2 * α) = (1 - α) / 2 := max_eq_left (by linarith)
      rw [hmax, ← hQ]
      exact tradeoff_le_one_sub_testPower P Q hφ hP
  · rw [tradeoff_def]
    refine le_csInf
      ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩, by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
    dsimp only [P] at hφP
    dsimp only [Q]
    rw [testPower_boolMix (by norm_num) (by norm_num)] at hφP
    rw [testPower_boolMix (by norm_num) (by norm_num)]
    exact max_le (by linarith [hφ.le_one true]) (by linarith [hφ.nonneg false])

/-- Non-trivial dataset-dependent `IsFDP` witness: perturbing a Boolean dataset via
$(2/3, 1/3)$ / $(1/3, 2/3)$ Bernoulli distributions satisfies
$\max\bigl((1 - \alpha)/2, 1 - 2\alpha\bigr)$-DP while failing $(1 - \alpha)$-DP. -/
private theorem isFDP_bernoulli_witness :
    let P : Measure Bool :=
      ENNReal.ofReal (2 / 3) • Measure.dirac false + ENNReal.ofReal (1 / 3) • Measure.dirac true
    let Q : Measure Bool :=
      ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true
    let f : ℝ → ℝ := fun α ↦ max ((1 - α) / 2) (1 - 2 * α)
    let M : (Fin 2 → Bool) → Measure Bool := fun S ↦ if S 0 then P else Q
    IsTradeoffFunction f ∧ IsFDP f M ∧ ¬ IsFDP (fun α ↦ 1 - α) M := by
  intro P Q f M
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_boolMix (by norm_num) (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure Q :=
    isProbabilityMeasure_boolMix (by norm_num) (by norm_num) (by norm_num)
  have hPQ : ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) 1 → tradeoff P Q α = f α :=
    fun hα ↦ tradeoff_bernoulli_witness hα
  have hsymm : ∀ {α : ℝ}, α ∈ Icc (0 : ℝ) 1 → tradeoff Q P α = f α := by
    intro α hα
    have hmap2 : P.map (! ·) = Q := by
      ext s hs
      rw [Measure.map_apply Measurable.of_discrete hs]
      simp only [P, Q, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (Measurable.of_discrete hs), Measure.dirac_apply' _ hs]
      have hf : (!false) = true := rfl
      have ht : (!true) = false := rfl
      by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;>
        simp [hf, ht, h0, h1, add_comm]
    have hmap1 : Q.map (! ·) = P := by
      rw [← hmap2, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have hcomp : ((fun x : Bool ↦ !x) ∘ fun x : Bool ↦ !x) = id := funext Bool.not_not
      rw [hcomp, Measure.map_id]
    refine le_antisymm ?_ ?_
    · refine (tradeoff_le_tradeoff_map Q P
        (Measurable.of_discrete : Measurable fun x : Bool ↦ !x) α).trans_eq ?_
      rw [hmap1, hmap2, hPQ hα]
    · rw [← hPQ hα]
      refine (tradeoff_le_tradeoff_map P Q
        (Measurable.of_discrete : Measurable fun x : Bool ↦ !x) α).trans_eq ?_
      rw [hmap2, hmap1]
  refine ⟨?_, ?_, ?_⟩
  · have hlin1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α : ℝ ↦ (1 - α) / 2) :=
      ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
    have hlin2 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun α : ℝ ↦ 1 - 2 * α) :=
      ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
    refine isTradeoffFunction_iff.mpr ⟨hlin1.sup hlin2,
      fun x _ y _ hxy ↦ max_le_max (by linarith) (by linarith),
      (((continuous_const.sub continuous_id).div_const 2).max
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn,
      fun α hα ↦ ⟨le_trans (by linarith [hα.2]) (le_max_left _ _),
        max_le (by linarith [hα.2]) (by linarith [hα.1])⟩⟩
  · refine isFDP_iff.mpr fun S S' _ α hα ↦ ?_
    by_cases h0 : S 0 <;> by_cases h1 : S' 0
    · simp only [M, h0, h1, ↓reduceIte, tradeoff_self _ hα]
      exact max_le (by linarith [hα.2]) (by linarith [hα.1])
    · simp only [M, h0, h1, ↓reduceIte, Bool.false_eq_true, hPQ hα]
      exact le_rfl
    · simp only [M, h0, h1, ↓reduceIte, Bool.false_eq_true, hsymm hα]
      exact le_rfl
    · simp only [M, h0, h1, tradeoff_self _ hα]
      exact max_le (by linarith [hα.2]) (by linarith [hα.1])
  · intro hFDP
    let S : Fin 2 → Bool := fun _ ↦ true
    let S' : Fin 2 → Bool := Function.update S 0 false
    have hle := (isFDP_iff.mp hFDP) (adjacentDatasets_update S 0 false) (1 / 3)
      ⟨by norm_num, by norm_num⟩
    have hS : M S = P := by simp [M, S]
    have hS' : M S' = Q := by simp [M, S']
    rw [hS, hS', hPQ ⟨by norm_num, by norm_num⟩] at hle
    dsimp only [f] at hle
    norm_num at hle

end ConcreteWitnesses

end PaperLib.InformationTheory

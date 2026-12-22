module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Random-Weight Lyapunov Central Limit Theorem and Asymptotic Gaussian Testing

This module develops three reusable probabilistic tools on varying probability spaces `(Ω n, P n)`:

1. **Varying-space convergence-in-probability calculus and guarded Slutsky division**:
   equivalences between `ℝ≥0∞`-measure and `Measure.real` tail limits and strict/weak thresholds,
   algebraic closure (`+`, `-`, scalar multiplication, `*`, `/`), continuous mapping, positivity
   probability bounds, guarded Slutsky quotients `if 0 < S i ω then W i ω / S i ω else 0`, and
   Gaussian mean-shift transfer.
2. **Random-weight Lyapunov central limit theorem**: for independent random weight vectors
   `a n : Ω n → Fin (m n) → ℝ` and mutually independent centered fourth-moment-bounded errors
   `ε n : Ω n → Fin (m n) → ℝ` (`σSq > 0`, fourth moment `≤ M₄`), convergence in probability of
   `σSq * ∑ i, (a n ω i)^2 → v > 0` and `∑ i, (a n ω i)^4 → 0` implies weak convergence of
   `∑ i, a n ω i * ε n ω i` to `gaussianReal 0 ⟨v, hv.le⟩`.
3. **Asymptotic level, local power, and consistency of two-sided Gaussian tests**: exact two-sided
   rejection limits at `(gaussianReal 0 1).quantile (1 - α / 2)`, consistency (`→ 1`) under
   diverging shifts `W i + S i * d i` (`S i → c ≠ 0`, `|d i| → ∞`), and `[Nontrivial]` witnesses.

## Main declarations

* `ProbabilityTheory.tendsto_measure_zero_iff_tendsto_measureReal_zero`, `tendsto_prob_lt_iff_le`,
  `tendsto_prob_continuousAt`, `tendsto_prob_add`, `tendsto_prob_sub`, `tendsto_prob_const_mul`,
  `tendsto_prob_mul`, `tendsto_prob_div`, `tendsto_prob_nonpos_of_tendsto_prob_pos`,
  `tendstoInDistribution_ite_pos_div`, `tendstoInDistribution_ite_pos_div_sqrt_gaussianReal`,
  `tendstoInDistribution_add_const_of_tendsto_prob`.
* `ProbabilityTheory.tendsto_charFun_weightedSum_gaussianReal`,
  `ProbabilityTheory.tendstoInDistribution_weightedSum_gaussianReal`.
* `ProbabilityTheory.cdf_zero_of_isNegInvariant`,
  `tendsto_measureReal_abs_gt_of_tendstoInDistribution`,
  `tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution`,
  `tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution`,
  `tendsto_measure_abs_gt_gaussianQuantile_of_tendstoInDistribution`,
  `tendsto_prob_abs_gt_one_of_shift_atTop`, `tendsto_measure_abs_gt_one_of_shift_atTop`.
* `ProbabilityTheory.exists_randomWeightLyapunov_rademacher_witness`,
  `ProbabilityTheory.exists_twoSidedGaussianTest_level_and_power_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Varying-Space Convergence-in-Probability Calculus and Guarded Slutsky Transfer -/

section VaryingSpaceProbCalculus

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} {l : Filter ι}

/-- On finite measure spaces `(Ω i, P i)`, vanishing of `ℝ≥0∞`-valued event probabilities
`P i (E i) → 0` is equivalent to vanishing of real-valued event probabilities
`(P i).real (E i) → 0`. -/
theorem tendsto_measure_zero_iff_tendsto_measureReal_zero [∀ i, IsFiniteMeasure (P i)]
    {E : (i : ι) → Set (Ω i)} :
    Tendsto (fun i ↦ P i (E i)) l (𝓝 0) ↔ Tendsto (fun i ↦ (P i).real (E i)) l (𝓝 0) where
  mp h := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  mpr h :=
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h :
      Tendsto (fun i ↦ ENNReal.ofReal ((P i).real (E i))) l (𝓝 0)).congr
        fun _ ↦ MeasureTheory.ofReal_measureReal

/-- Convergence to zero in probability across varying spaces is equivalent under strict (`ε < f`)
and weak (`ε ≤ f`) threshold events. -/
theorem tendsto_prob_lt_iff_le {f : (i : ι) → Ω i → ℝ} :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < f i ω}) l (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε ≤ f i ω}) l (𝓝 0) where
  mp h ε hε :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ ↦ bot_le) fun i ↦ measure_mono fun _ (hω : ε ≤ f i _) ↦ (half_lt_self hε).trans_le hω
  mpr h ε hε :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ bot_le)
      fun i ↦ measure_mono fun _ (hω : ε < f i _) ↦ le_of_lt hω

/-- **Continuous mapping theorem in probability across varying spaces**: on pseudometric spaces
`E` and `F`, if `X i → c` in `(P i)`-probability along `l` and `g : E → F` is continuous at `c`,
then `g ∘ X i → g c` in `(P i)`-probability along `l`. -/
theorem tendsto_prob_continuousAt {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : (i : ι) → Ω i → E} {c : E} {g : E → F}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < dist (X i ω) c}) l (𝓝 0))
    (hg : ContinuousAt g c) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < dist (g (X i ω)) (g c)}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX (δ / 2) (half_pos hδ))
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  by_contra hnot
  exact not_lt_of_ge (le_of_lt (hδg ((not_lt.mp hnot).trans_lt (half_lt_self hδ)))) hω

/-- **Sum rule for convergence in probability across varying spaces**: if `X i → a` and `Y i → b`
in `(P i)`-probability along `l`, then `X i + Y i → a + b` in `(P i)`-probability along `l`. -/
theorem tendsto_prob_add {X Y : (i : ι) → Ω i → ℝ} {a b : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω - a|}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |Y i ω - b|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |(X i ω + Y i ω) - (a + b)|}) l (𝓝 0) := by
  intro ε hε
  have hsum : Tendsto (fun i ↦ P i {ω | ε / 2 < |X i ω - a|} + P i {ω | ε / 2 < |Y i ω - b|})
      l (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  change ε < |(X i ω + Y i ω) - (a + b)| at hω; by_contra hnot
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot; push Not at hnot
  have htri : |(X i ω + Y i ω) - (a + b)| ≤ |X i ω - a| + |Y i ω - b| := by
    rw [show (X i ω + Y i ω) - (a + b) = (X i ω - a) + (Y i ω - b) by ring]; exact abs_add_le _ _
  linarith

/-- **Difference rule for convergence in probability across varying spaces**: if `X i → a` and
`Y i → b` in `(P i)`-probability along `l`, then `X i - Y i → a - b` in `(P i)`-probability. -/
theorem tendsto_prob_sub {X Y : (i : ι) → Ω i → ℝ} {a b : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω - a|}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |Y i ω - b|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |(X i ω - Y i ω) - (a - b)|}) l (𝓝 0) := by
  have hneg : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |-Y i ω - (-b)|}) l (𝓝 0) :=
    fun ε hε ↦ (hY ε hε).congr fun i ↦ by
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, show -Y i ω - -b = -(Y i ω - b) by ring, abs_neg]
  intro ε hε; simpa only [sub_eq_add_neg] using tendsto_prob_add hX hneg ε hε

/-- **Scalar-multiplication rule for convergence in probability across varying spaces**: if
`X i → a` in `(P i)`-probability along `l`, then `c * X i → c * a` in `(P i)`-probability. -/
theorem tendsto_prob_const_mul {X : (i : ι) → Ω i → ℝ} {a : ℝ} (c : ℝ)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω - a|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |c * X i ω - c * a|}) l (𝓝 0) := by
  simpa only [Real.dist_eq] using tendsto_prob_continuousAt (g := fun x : ℝ ↦ c * x)
    (by simpa only [Real.dist_eq] using hX) (continuous_const.mul continuous_id).continuousAt

/-- **Product rule for convergence in probability across varying spaces**: if `X i → a` and
`Y i → b` in `(P i)`-probability along `l`, then `X i * Y i → a * b` in `(P i)`-probability. -/
theorem tendsto_prob_mul {X Y : (i : ι) → Ω i → ℝ} {a b : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω - a|}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |Y i ω - b|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω * Y i ω - a * b|}) l (𝓝 0) := by
  intro ε hε
  let M : ℝ := |a| + |b| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hsum : Tendsto (fun i ↦ P i {ω | δ < |X i ω - a|} + P i {ω | δ < |Y i ω - b|})
      l (𝓝 0) := by simpa only [add_zero] using (hX δ hδ).add (hY δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  change ε < |X i ω * Y i ω - a * b| at hω; by_contra hnot
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot; push Not at hnot
  have hY_bdd : |Y i ω| ≤ |b| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (Y i ω) b, hnot.2.trans (min_le_left _ _)]
  have hprod : |X i ω * Y i ω - a * b| ≤ |X i ω - a| * |Y i ω| + |a| * |Y i ω - b| := by
    rw [show X i ω * Y i ω - a * b = (X i ω - a) * Y i ω + a * (Y i ω - b) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h1 := mul_le_mul hnot.1 hY_bdd (abs_nonneg _) hδ.le
  have h2 : |a| * |Y i ω - b| ≤ δ * |a| :=
    (mul_comm |a| _).trans_le (mul_le_mul_of_nonneg_right hnot.2 (abs_nonneg _))
  have hδM : δ * M ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
  have hM_eq : δ * (|b| + 1) + δ * |a| = δ * M := by dsimp only [M]; ring
  linarith

/-- **Quotient rule for convergence in probability across varying spaces**: if `X i → a` and
`Y i → b` (`b ≠ 0`) in `(P i)`-probability along `l`, then `X i / Y i → a / b` in
`(P i)`-probability along `l`. -/
theorem tendsto_prob_div {X Y : (i : ι) → Ω i → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω - a|}) l (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |Y i ω - b|}) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |X i ω / Y i ω - a / b|}) l (𝓝 0) := by
  have hinv : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |(Y i ω)⁻¹ - b⁻¹|}) l (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_prob_continuousAt (g := fun x : ℝ ↦ x⁻¹)
      (by simpa only [Real.dist_eq] using hY) (continuousAt_inv₀ hb)
  simpa only [div_eq_mul_inv] using tendsto_prob_mul hX hinv

/-- If `S i → c` in `(P i)`-probability with `0 < c`, then the nonpositivity event
`{ω | S i ω ≤ 0}` has `(P i)`-probability tending to `0`. -/
theorem tendsto_prob_nonpos_of_tendsto_prob_pos {S : (i : ι) → Ω i → ℝ} {c : ℝ} (hc : 0 < c)
    (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |S i ω - c|}) l (𝓝 0)) :
    Tendsto (fun i ↦ P i {ω | S i ω ≤ 0}) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS (c / 2) (half_pos hc))
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω (hω : S i ω ≤ 0) ↦ by
      change c / 2 < |S i ω - c|; rw [abs_of_neg (by linarith)]; linarith

/-- **Guarded Slutsky quotient across varying spaces**: if `W i → Z` in distribution along a
countably generated filter `l`, each `S i` is `(P i)`-a.e. measurable, and `S i → c` in
`(P i)`-probability with `0 < c`, then the `0`-guarded quotient
`fun i ω ↦ if 0 < S i ω then W i ω / S i ω else 0` converges in distribution to `Z / c`. -/
theorem tendstoInDistribution_ite_pos_div {Ω' : Type*} [MeasurableSpace Ω']
    [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [l.IsCountablyGenerated] {W S : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ} (hc : 0 < c)
    (hWZ : TendstoInDistribution W l Z P P') (hS : ∀ i, AEMeasurable (S i) (P i))
    (hSc : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |S i ω - c|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ if 0 < S i ω then W i ω / S i ω else 0) l
      (fun ω' ↦ Z ω' / c) P P' := by
  have hSc_real : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |S i ω - c|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mp (tendsto_prob_lt_iff_le.mp hSc ε hε)
  have hdiv := hWZ.div_of_tendsto_measure_abs_sub_ge hc.ne' hS hSc_real
  have hmeas_ite : ∀ i, AEMeasurable (fun ω ↦ if 0 < S i ω then W i ω / S i ω else 0) (P i) := by
    intro i
    rw [show (fun ω ↦ if 0 < S i ω then W i ω / S i ω else 0) =
      {ω | 0 < S i ω}.indicator (fun ω ↦ W i ω / S i ω) by
        ext ω; by_cases hω : 0 < S i ω <;> simp [hω]]
    exact ((hWZ.forall_aemeasurable i).div (hS i)).indicator₀
      (nullMeasurableSet_lt aemeasurable_const (hS i))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge' hdiv hmeas_ite fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_nonpos_of_tendsto_prob_pos hc hSc) (fun _ ↦ bot_le) fun i ↦
      measure_mono fun ω hω ↦ ?_
  by_contra hpos; change ¬ S i ω ≤ 0 at hpos
  simp only [Set.mem_ofPred_eq, ite_eq_left (lt_of_not_ge hpos), dist_self] at hω
  exact not_le_of_gt hε hω

/-- **Guarded Studentized Gaussian Slutsky theorem across varying spaces**: if `W i → Z` in
distribution where `HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P'` (`0 < v`), each `V i` is
`(P i)`-a.e. measurable, `V i → v` in `(P i)`-probability, and `HasLaw Y (gaussianReal 0 1) P''`,
then `fun i ω ↦ if 0 < V i ω then W i ω / √(V i ω) else 0` converges in distribution to `Y`. -/
theorem tendstoInDistribution_ite_pos_div_sqrt_gaussianReal {Ω' Ω'' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω''] [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    [l.IsCountablyGenerated] {W V : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {Y : Ω'' → ℝ} {v : ℝ}
    (hv : 0 < v) (hWZ : TendstoInDistribution W l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P') (hV : ∀ i, AEMeasurable (V i) (P i))
    (hVv : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |V i ω - v|}) l (𝓝 0))
    (hY : HasLaw Y (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun i ω ↦ if 0 < V i ω then W i ω / √(V i ω) else 0) l Y P P'' := by
  have hsqrt_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |√(V i ω) - √v|}) l (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_prob_continuousAt (g := Real.sqrt)
      (by simpa only [Real.dist_eq] using hVv) Real.continuous_sqrt.continuousAt
  have hV_sqrt : ∀ i, AEMeasurable (fun ω ↦ √(V i ω)) (P i) :=
    fun i ↦ Real.continuous_sqrt.measurable.comp_aemeasurable (hV i)
  have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv
  have hdiv := tendstoInDistribution_ite_pos_div hsqrt_pos hWZ hV_sqrt hsqrt_prob
  rw [show (fun i ω ↦ if 0 < √(V i ω) then W i ω / √(V i ω) else 0) =
    fun i ω ↦ if 0 < V i ω then W i ω / √(V i ω) else 0 by ext i ω; simp only [Real.sqrt_pos]]
    at hdiv
  have hZ_law : HasLaw (fun ω' ↦ Z ω' / √v) (gaussianReal 0 1) P' := by
    have hv_eq : (⟨v, hv.le⟩ : ℝ≥0) = NNReal.mk ((√v) ^ 2) (sq_nonneg _) := by
      ext; exact (Real.sq_sqrt hv.le).symm
    have hv_ne : NNReal.mk ((√v) ^ 2) (sq_nonneg _) ≠ 0 :=
      NNReal.coe_ne_zero.mp (sq_pos_of_pos hsqrt_pos).ne'
    exact congrArg₂ gaussianReal (zero_div (√v)) (div_self hv_ne) ▸
      gaussianReal_div_const (hv_eq ▸ hZ) (√v)
  exact ⟨hdiv.forall_aemeasurable, hY.aemeasurable,
    (Measure.toProbabilityMeasure_inj _ _).mpr (hZ_law.map_eq.trans hY.map_eq.symm) ▸
      hdiv.tendsto⟩

/-- **Gaussian mean-shift Slutsky theorem across varying spaces**: if `W i → Z` in distribution
along a countably generated filter `l` where `HasLaw Z (gaussianReal 0 v) P'`, each `D i` is
`(P i)`-a.e. measurable, `D i → μ` in `(P i)`-probability, and `HasLaw Y (gaussianReal μ v) P''`,
then `W i + D i → Y` in distribution along `l`. -/
theorem tendstoInDistribution_add_const_of_tendsto_prob {Ω' Ω'' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω''] [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    [l.IsCountablyGenerated] {W D : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {Y : Ω'' → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hWZ : TendstoInDistribution W l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 v) P') (hD : ∀ i, AEMeasurable (D i) (P i))
    (hDμ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |D i ω - μ|}) l (𝓝 0))
    (hY : HasLaw Y (gaussianReal μ v) P'') :
    TendstoInDistribution (fun i ω ↦ W i ω + D i ω) l Y P P'' := by
  have hD_real : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (D i ω) μ}) l (𝓝 0) := fun ε hε ↦ by
    simpa only [Real.dist_eq] using
      tendsto_measure_zero_iff_tendsto_measureReal_zero.mp (tendsto_prob_lt_iff_le.mp hDμ ε hε)
  have hadd := hWZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ p.1 + p.2) continuous_add hD hD_real
  have hZ_shift : HasLaw (fun ω' ↦ Z ω' + μ) (gaussianReal μ v) P' := by
    simpa only [zero_add] using gaussianReal_add_const hZ μ
  exact ⟨hadd.forall_aemeasurable, hY.aemeasurable,
    (Measure.toProbabilityMeasure_inj _ _).mpr (hZ_shift.map_eq.trans hY.map_eq.symm) ▸
      hadd.tendsto⟩

end VaryingSpaceProbCalculus

/-! ### Random-Weight Lyapunov Central Limit Theorem -/

section RandomWeightLyapunov

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hlin : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
  have hnn : 0 ≤ 1 - Real.exp (-(y - x)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  exact hfac ▸ (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hlin hnn zero_le_one).trans_eq
    (one_mul _)

private lemma integrable_pow_le_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Y : Ω₀ → ℝ} (hY : AEMeasurable Y P₀)
    (hY4 : Integrable (fun ω ↦ Y ω ^ 4) P₀) :
    Integrable Y P₀ ∧ Integrable (fun ω ↦ Y ω ^ 2) P₀ ∧ Integrable (fun ω ↦ |Y ω| ^ 3) P₀ := by
  have hdom : Integrable (fun ω ↦ 1 + Y ω ^ 4) P₀ := (integrable_const (1 : ℝ)).add hY4
  have hbound : ∀ {k : ℕ}, k ≤ 4 → ∀ x : ℝ, |x| ^ k ≤ 1 + x ^ 4 := fun {k} hk x ↦ by
    rcases le_or_gt |x| 1 with hle | hgt
    · linarith [pow_le_one₀ (n := k) (abs_nonneg x) hle, show 0 ≤ x ^ 4 by positivity]
    · have h4 : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      linarith [pow_le_pow_right₀ hgt.le hk]
  refine ⟨hdom.mono' hY.aestronglyMeasurable (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, pow_one] using hbound (k := 1) (by omega) (Y ω)),
    hdom.mono' (hY.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg _), sq_abs] using
        hbound (k := 2) (by omega) (Y ω)),
    hdom.mono' ((continuous_abs.measurable.comp_aemeasurable hY).pow_const 3).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        simpa only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)] using
          hbound (k := 3) (by omega) (Y ω))⟩

private lemma integral_abs_cube_le_sqrt_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Y : Ω₀ → ℝ} {σSq M₄ : ℝ} (hσSq : 0 < σSq)
    (hY : AEMeasurable Y P₀) (hY4 : Integrable (fun ω ↦ Y ω ^ 4) P₀)
    (hvar : ∫ ω, Y ω ^ 2 ∂P₀ = σSq) (hfourth : ∫ ω, Y ω ^ 4 ∂P₀ ≤ M₄) :
    ∫ ω, |Y ω| ^ 3 ∂P₀ ≤ √(σSq * M₄) := by
  obtain ⟨_, hY2, hY3⟩ := integrable_pow_le_four hY hY4
  set B : ℝ := ∫ ω, Y ω ^ 4 ∂P₀
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ by positivity
  have hquad : ∀ c : ℝ, 0 < c → 2 * c * (∫ ω, |Y ω| ^ 3 ∂P₀) ≤ c ^ 2 * σSq + B := fun c _ ↦ by
    have hpt : ∀ ω, 2 * c * |Y ω| ^ 3 ≤ c ^ 2 * Y ω ^ 2 + Y ω ^ 4 := fun ω ↦ by
      have h3 : |Y ω| * Y ω ^ 2 = |Y ω| ^ 3 := by rw [← sq_abs (Y ω)]; ring
      nlinarith [sq_nonneg (c * |Y ω| - Y ω ^ 2), sq_abs (Y ω),
        show (Y ω ^ 2) ^ 2 = Y ω ^ 4 by ring]
    have hmono := integral_mono (hY3.const_mul (2 * c))
      (show Integrable (fun ω ↦ c ^ 2 * Y ω ^ 2 + Y ω ^ 4) P₀ from (hY2.const_mul (c ^ 2)).add hY4)
      hpt
    rwa [integral_const_mul, integral_add (hY2.const_mul (c ^ 2)) hY4, integral_const_mul,
      hvar] at hmono
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · have hle0 : ∫ ω, |Y ω| ^ 3 ∂P₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have h := hquad ((∫ ω, |Y ω| ^ 3 ∂P₀) / σSq) (div_pos hpos hσSq)
      rw [← hB0, add_zero, show ((∫ ω, |Y ω| ^ 3 ∂P₀) / σSq) ^ 2 * σSq =
        (∫ ω, |Y ω| ^ 3 ∂P₀) ^ 2 / σSq by field_simp [hσSq.ne'],
        show 2 * ((∫ ω, |Y ω| ^ 3 ∂P₀) / σSq) * (∫ ω, |Y ω| ^ 3 ∂P₀) =
          2 * ((∫ ω, |Y ω| ^ 3 ∂P₀) ^ 2 / σSq) by ring] at h
      linarith [div_pos (sq_pos_of_pos hpos) hσSq]
    exact hle0.trans (Real.sqrt_nonneg _)
  · let c : ℝ := √(B / σSq)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hBpos hσSq)
    have hc2 : c ^ 2 * σSq = B := by
      dsimp only [c]; rw [Real.sq_sqrt (div_nonneg hB_nn hσSq.le)]; field_simp [hσSq.ne']
    have hle_div : ∫ ω, |Y ω| ^ 3 ∂P₀ ≤ B / c := (le_div_iff₀' hc).mpr (by linarith [hquad c hc])
    have hdiv_eq : B / c = √(σSq * B) := by
      dsimp only [c]
      rw [Real.sqrt_div hB_nn, div_div_eq_mul_div, Real.sqrt_mul hσSq.le, mul_comm (√σSq) (√B)]
      have hne : √B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
      rw [← Real.mul_self_sqrt hB_nn]; field_simp [hne]; rw [Real.sqrt_sq (Real.sqrt_nonneg B)]
    exact (hle_div.trans_eq hdiv_eq).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfourth hσSq.le))

private lemma norm_charFun_map_sub_exp_fourth_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y : Ω₀ → ℝ} {σSq M₄ : ℝ}
    (hσSq : 0 < σSq) (hY : AEMeasurable Y P₀) (hY4 : Integrable (fun ω ↦ Y ω ^ 4) P₀)
    (hmean : ∫ ω, Y ω ∂P₀ = 0) (hvar : ∫ ω, Y ω ^ 2 ∂P₀ = σSq)
    (hfourth : ∫ ω, Y ω ^ 4 ∂P₀ ≤ M₄) (u : ℝ) :
    ‖charFun (P₀.map Y) u - Complex.exp (-(u ^ 2 * σSq / 2))‖ ≤
      |u| ^ 3 * √(σSq * M₄) / 6 + u ^ 4 * σSq ^ 2 / 8 := by
  obtain ⟨hY1, hY2, hY3⟩ := integrable_pow_le_four hY hY4
  have hchar : charFun (P₀.map Y) u = ∫ ω, Complex.exp ((u * Y ω : ℝ) * Complex.I) ∂P₀ := by
    rw [charFun_apply_real, integral_map hY (by fun_prop)]; simp only [Complex.ofReal_mul]
  have hint_exp : Integrable (fun ω ↦ Complex.exp ((u * Y ω : ℝ) * Complex.I)) P₀ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).comp_aestronglyMeasurable
        hY.aestronglyMeasurable) (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hlin : Integrable (fun ω ↦ ((u * Y ω : ℝ) : ℂ) * Complex.I) P₀ :=
    (Complex.ofRealCLM.integrable_comp (hY1.const_mul u)).mul_const Complex.I
  have h1lin : Integrable (fun ω ↦ (1 : ℂ) + (u * Y ω : ℝ) * Complex.I) P₀ :=
    (integrable_const (1 : ℂ)).add hlin
  have hreal : Integrable (fun ω ↦ (u * Y ω) ^ 2 / 2) P₀ :=
    ((hY2.const_mul (u ^ 2)).div_const 2).congr (.of_forall fun _ ↦ by ring)
  have hsq : Integrable (fun ω ↦ ((u * Y ω : ℝ) : ℂ) ^ 2 / 2) P₀ :=
    (Complex.ofRealCLM.integrable_comp hreal).congr (.of_forall fun _ ↦ by simp)
  have hint_quad :
      Integrable (fun ω ↦ (1 : ℂ) + (u * Y ω : ℝ) * Complex.I - (u * Y ω : ℝ) ^ 2 / 2) P₀ :=
    h1lin.sub hsq
  have hint_quad_eq : ∫ ω, ((1 : ℂ) + (u * Y ω : ℝ) * Complex.I - (u * Y ω : ℝ) ^ 2 / 2) ∂P₀ =
      1 - ((u ^ 2 * σSq / 2 : ℝ) : ℂ) := by
    rw [integral_sub h1lin hsq, integral_add (integrable_const (1 : ℂ)) hlin,
      show (fun ω ↦ ((u * Y ω : ℝ) : ℂ) * Complex.I) = fun ω ↦ (Y ω : ℂ) * (u * Complex.I) by
        ext ω; push_cast; ring,
      integral_mul_const, integral_complex_ofReal, hmean, Complex.ofReal_zero, zero_mul,
      show (fun ω ↦ ((u * Y ω : ℝ) : ℂ) ^ 2 / 2) = fun ω ↦ (((u ^ 2 / 2) * Y ω ^ 2 : ℝ) : ℂ) by
        ext ω; push_cast; ring,
      integral_complex_ofReal, integral_const_mul, hvar]
    push_cast; simp; ring
  have hfirst : ‖charFun (P₀.map Y) u - (1 - ((u ^ 2 * σSq / 2 : ℝ) : ℂ))‖ ≤
      |u| ^ 3 * √(σSq * M₄) / 6 := by
    rw [hchar, ← hint_quad_eq, ← integral_sub hint_exp hint_quad]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint_exp.sub hint_quad).norm
      (hY3.const_mul (|u| ^ 3 / 6)) fun ω ↦
        (norm_exp_mul_I_sub_quadratic_le_cube (u * Y ω)).trans_eq
          (by rw [abs_mul, mul_pow]; ring)).trans ?_)
    rw [integral_const_mul]
    nlinarith [integral_abs_cube_le_sqrt_mul hσSq hY hY4 hvar hfourth,
      show (0 : ℝ) ≤ |u| ^ 3 / 6 by positivity]
  have hsecond : ‖(1 - ((u ^ 2 * σSq / 2 : ℝ) : ℂ)) - Complex.exp (-(u ^ 2 * σSq / 2))‖ ≤
      u ^ 4 * σSq ^ 2 / 8 := by
    rw [show (1 - ((u ^ 2 * σSq / 2 : ℝ) : ℂ)) - Complex.exp (-(u ^ 2 * σSq / 2)) =
      (((1 - u ^ 2 * σSq / 2) - Real.exp (-(u ^ 2 * σSq / 2)) : ℝ) : ℂ) by
        rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_one_sub_sub_exp_neg_le (by positivity)).trans_eq (by ring)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 - ((u ^ 2 * σSq / 2 : ℝ) : ℂ)) _).trans
    (add_le_add hfirst hsecond)

private lemma norm_charFun_fixedWeight_sub_exp_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {k : ℕ} {ε : Ω₀ → Fin k → ℝ}
    {σSq M₄ : ℝ} (hσSq : 0 < σSq) (hε_meas : ∀ i, AEMeasurable (fun ω ↦ ε ω i) P₀)
    (hε_indep : iIndepFun (fun i ω ↦ ε ω i) P₀)
    (hε_int4 : ∀ i, Integrable (fun ω ↦ (ε ω i) ^ 4) P₀) (hε_mean : ∀ i, ∫ ω, ε ω i ∂P₀ = 0)
    (hε_var : ∀ i, ∫ ω, (ε ω i) ^ 2 ∂P₀ = σSq) (hε_fourth : ∀ i, ∫ ω, (ε ω i) ^ 4 ∂P₀ ≤ M₄)
    (w : Fin k → ℝ) (t : ℝ) :
    ‖charFun (P₀.map (fun ω ↦ ∑ i : Fin k, w i * ε ω i)) t -
        Complex.exp (-(t ^ 2 * (σSq * ∑ i : Fin k, (w i) ^ 2) / 2))‖ ≤
      (|t| ^ 3 * √(σSq * M₄) / 6) * (√(∑ i : Fin k, (w i) ^ 2) * √(∑ i : Fin k, (w i) ^ 4)) +
        (t ^ 4 * σSq ^ 2 / 8) * (∑ i : Fin k, (w i) ^ 4) := by
  have hind_w : iIndepFun (fun i ω ↦ w i * ε ω i) P₀ :=
    hε_indep.comp (fun i y ↦ w i * y) fun i ↦ measurable_const_mul (w i)
  have hmeas_w : ∀ i, AEMeasurable (fun ω ↦ w i * ε ω i) P₀ := fun i ↦ (hε_meas i).const_mul (w i)
  have hprod_char : charFun (P₀.map (fun ω ↦ ∑ i : Fin k, w i * ε ω i)) t =
      ∏ i : Fin k, charFun (P₀.map (fun ω ↦ ε ω i)) (t * w i) := by
    have h1 := congr_fun (hind_w.charFun_map_fun_sum_eq_prod hmeas_w) t
    rw [Finset.prod_apply] at h1
    refine h1.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [charFun_apply_real, integral_map (hmeas_w i) (by fun_prop),
      charFun_apply_real, integral_map (hε_meas i) (by fun_prop)]
    congr 1; ext ω; congr 1; push_cast; ring
  have hprod_exp : Complex.exp (-(t ^ 2 * (σSq * ∑ i : Fin k, (w i) ^ 2) / 2)) =
      ∏ i : Fin k, Complex.exp (-(((t * w i : ℝ) : ℂ) ^ 2 * σSq / 2)) := by
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hprod_char, hprod_exp]
  have htele := TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ
    (a := fun i : Fin k ↦ charFun (P₀.map (fun ω ↦ ε ω i)) (t * w i))
    (b := fun i : Fin k ↦ Complex.exp (-(((t * w i : ℝ) : ℂ) ^ 2 * σSq / 2)))
    (fun _ _ ↦ norm_charFun_le_one _) fun i _ ↦ by
      rw [show Complex.exp (-(((t * w i : ℝ) : ℂ) ^ 2 * σSq / 2)) =
        ((Real.exp (-((t * w i) ^ 2 * σSq / 2)) : ℝ) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg (t * w i)]
  refine htele.trans ?_
  have hsum_le : ∑ i : Fin k, ‖charFun (P₀.map (fun ω ↦ ε ω i)) (t * w i) -
        Complex.exp (-(((t * w i : ℝ) : ℂ) ^ 2 * σSq / 2))‖ ≤
      (|t| ^ 3 * √(σSq * M₄) / 6) * (∑ i : Fin k, |w i| ^ 3) +
        (t ^ 4 * σSq ^ 2 / 8) * (∑ i : Fin k, (w i) ^ 4) := by
    refine (Finset.sum_le_sum fun i _ ↦
      norm_charFun_map_sub_exp_fourth_le hσSq (hε_meas i) (hε_int4 i) (hε_mean i)
        (hε_var i) (hε_fourth i) (t * w i)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [abs_mul, mul_pow]; ring
    · rw [mul_pow]; ring
  have hcs : ∑ i : Fin k, |w i| ^ 3 ≤ √(∑ i : Fin k, (w i) ^ 2) * √(∑ i : Fin k, (w i) ^ 4) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin k ↦ |w i|)
      (fun i : Fin k ↦ (w i) ^ 2)
    rwa [show ∑ i : Fin k, |w i| * (w i) ^ 2 = ∑ i : Fin k, |w i| ^ 3 from
        Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (w i)]; ring,
      show ∑ i : Fin k, |w i| ^ 2 = ∑ i : Fin k, (w i) ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ sq_abs (w i),
      show ∑ i : Fin k, ((w i) ^ 2) ^ 2 = ∑ i : Fin k, (w i) ^ 4 from
        Finset.sum_congr rfl fun i _ ↦ by ring] at h
  exact hsum_le.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ |t| ^ 3 * √(σSq * M₄) / 6)) _)

/-- **Random-weight Lyapunov central limit theorem (characteristic-function form)**:
if `a n : Ω n → Fin (m n) → ℝ` and `ε n : Ω n → Fin (m n) → ℝ` are independent, the coordinates
`ε n · i` are mutually independent with mean `0`, variance `σSq > 0`, and integrable fourth moment
bounded by `M₄`, and in probability `σSq * ∑ i, (a n ω i)^2 → v > 0` and `∑ i, (a n ω i)^4 → 0`,
then the characteristic functions of `∑ i, a n ω i * ε n ω i` converge pointwise to
`charFun (gaussianReal 0 ⟨v, hv.le⟩)`. -/
theorem tendsto_charFun_weightedSum_gaussianReal {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {a ε : ∀ n, Ω n → Fin (m n) → ℝ} {σSq M₄ v : ℝ} (hσSq : 0 < σSq) (hv : 0 < v)
    (ha_meas : ∀ n, AEMeasurable (a n) (P n))
    (hε_meas : ∀ n i, AEMeasurable (fun ω ↦ ε n ω i) (P n))
    (hε_indep : ∀ n, iIndepFun (fun i ω ↦ ε n ω i) (P n))
    (haε_indep : ∀ n, IndepFun (a n) (ε n) (P n))
    (hε_int4 : ∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n))
    (hε_mean : ∀ n i, ∫ ω, ε n ω i ∂(P n) = 0) (hε_var : ∀ n i, ∫ ω, (ε n ω i) ^ 2 ∂(P n) = σSq)
    (hε_fourth : ∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n) ≤ M₄)
    (hvar_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v|}) atTop (𝓝 0))
    (hfourth_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | δ < ∑ i : Fin (m n), (a n ω i) ^ 4}) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ i : Fin (m n), a n ω i * ε n ω i)) t)
      atTop (𝓝 (charFun (gaussianReal 0 ⟨v, hv.le⟩) t)) := by
  have hgauss : charFun (gaussianReal 0 ⟨v, hv.le⟩) t = Complex.exp (-(v * t ^ 2 / 2)) := by
    rw [show (⟨v, hv.le⟩ : ℝ≥0) = NNReal.mk v hv.le from rfl, charFun_gaussianReal]; simp
  rw [hgauss, Metric.tendsto_nhds]; intro η hη
  let B : ℝ → ℝ := fun δ ↦ (|t| ^ 3 * √(σSq * M₄) / 6) * (√((v + δ) / σSq) * √δ) +
    (t ^ 4 * σSq ^ 2 / 8) * δ + (t ^ 2 / 2) * δ
  have hB_lim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous B := by fun_prop
    simpa [B] using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds)
  obtain ⟨δ, hδ_pos, hB_lt⟩ :=
    (eventually_nhdsWithin_iff.mp (hB_lim.eventually (gt_mem_nhds (half_pos hη)))).exists_gt
  have hbad_lim : Tendsto (fun n ↦
      2 * ((P n).real {ω | δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v|} +
        (P n).real {ω | δ < ∑ i : Fin (m n), (a n ω i) ^ 4})) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_measure_zero_iff_tendsto_measureReal_zero.mp (hvar_prob δ hδ_pos)).add
        (tendsto_measure_zero_iff_tendsto_measureReal_zero.mp (hfourth_prob δ hδ_pos))).const_mul 2
  filter_upwards [hbad_lim.eventually (gt_mem_nhds (half_pos hη))] with n hn
  rw [dist_eq_norm]
  have hε_vec : AEMeasurable (ε n) (P n) := .of_eval (hε_meas n)
  have hW_meas : AEMeasurable (fun ω ↦ ∑ i : Fin (m n), a n ω i * ε n ω i) (P n) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable (ha_meas n)).mul (hε_meas n i)
  let μa : Measure (Fin (m n) → ℝ) := (P n).map (a n)
  let με : Measure (Fin (m n) → ℝ) := (P n).map (ε n)
  let g : (Fin (m n) → ℝ) → (Fin (m n) → ℝ) → ℂ := fun w x ↦
    Complex.exp (((t * ∑ i : Fin (m n), w i * x i : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous fun p : (Fin (m n) → ℝ) × (Fin (m n) → ℝ) ↦
      Complex.exp (((t * ∑ i : Fin (m n), p.1 i * p.2 i : ℝ) : ℂ) * Complex.I)
    fun_prop
  have hg_int : Integrable (Function.uncurry g) (μa.prod με) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hg_cont.aestronglyMeasurable
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  let F : (Fin (m n) → ℝ) → ℂ := fun w ↦
    charFun ((P n).map (fun ω' ↦ ∑ i : Fin (m n), w i * ε n ω' i)) t
  have hF_norm : ∀ w, ‖F w‖ ≤ 1 := fun _ ↦ norm_charFun_le_one t
  have hF_eq : F = fun w ↦ ∫ x, g w x ∂με := funext fun w ↦ by
    have hgw_cont : Continuous (g w) := hg_cont.comp (continuous_const.prodMk continuous_id)
    dsimp only [F, με]
    rw [charFun_apply_real, integral_map (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hε_meas n i).const_mul (w i)) (by fun_prop),
      integral_map hε_vec hgw_cont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [g]; simp only [Complex.ofReal_mul])
  have hF_sm : StronglyMeasurable F := hF_eq ▸ hg_cont.stronglyMeasurable.integral_prod_right
  have hchar_eq : charFun ((P n).map (fun ω ↦ ∑ i : Fin (m n), a n ω i * ε n ω i)) t =
      ∫ ω, F (a n ω) ∂(P n) := by
    rw [charFun_apply_real, integral_map hW_meas (by fun_prop)]
    have hstep1 : ∫ ω, Complex.exp (((t * ∑ i : Fin (m n), a n ω i * ε n ω i : ℝ) : ℂ) *
          Complex.I) ∂(P n) =
        ∫ p, Function.uncurry g p ∂((P n).map (fun ω ↦ (a n ω, ε n ω))) :=
      (integral_map ((ha_meas n).prodMk hε_vec) hg_cont.aestronglyMeasurable).symm
    have hstep2 := (haε_indep n).map_prod_eq_prod_map_map (ha_meas n) hε_vec
    have hstep3 : ∫ p, Function.uncurry g p ∂(μa.prod με) = ∫ w, F w ∂μa := by
      rw [integral_prod (Function.uncurry g) hg_int, hF_eq]; rfl
    simpa only [Complex.ofReal_mul] using hstep1.trans
      ((congrArg (integral · (Function.uncurry g)) hstep2).trans
        (hstep3.trans (integral_map (ha_meas n) hF_sm.aestronglyMeasurable)))
  have hexp_norm : ‖Complex.exp (-(v * t ^ 2 / 2))‖ ≤ 1 := by
    rw [show Complex.exp (-(v * t ^ 2 / 2)) = ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  let E₁ : Set (Ω n) := {ω | δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v|}
  let E₂ : Set (Ω n) := {ω | δ < ∑ i : Fin (m n), (a n ω i) ^ 4}
  let G : Set (Ω n) := (E₁ ∪ E₂)ᶜ
  have hS2_meas : AEMeasurable (fun ω ↦ ∑ i : Fin (m n), (a n ω i) ^ 2) (P n) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable (ha_meas n)).pow_const 2
  have hS4_meas : AEMeasurable (fun ω ↦ ∑ i : Fin (m n), (a n ω i) ^ 4) (P n) :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable (ha_meas n)).pow_const 4
  have hG_meas : NullMeasurableSet G (P n) :=
    ((nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_const.mul hS2_meas).sub aemeasurable_const))).union
      (nullMeasurableSet_lt aemeasurable_const hS4_meas)).compl
  have hF_int : Integrable (fun ω ↦ F (a n ω)) (P n) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (hF_sm.aestronglyMeasurable.comp_aemeasurable (ha_meas n))
      (.of_forall fun ω ↦ hF_norm (a n ω))
  have hdiff_int : Integrable (fun ω ↦ ‖F (a n ω) - Complex.exp (-(v * t ^ 2 / 2))‖) (P n) :=
    (hF_int.sub (integrable_const (Complex.exp (-(v * t ^ 2 / 2))))).norm
  have hgood_bound : ∀ ω ∈ G, ‖F (a n ω) - Complex.exp (-(v * t ^ 2 / 2))‖ ≤ B δ := by
    intro ω hω
    have hnot : ¬ (δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v| ∨
        δ < ∑ i : Fin (m n), (a n ω i) ^ 4) := hω
    push Not at hnot; obtain ⟨hvar_le, hfour_le⟩ := hnot
    have hS2_le : ∑ i : Fin (m n), (a n ω i) ^ 2 ≤ (v + δ) / σSq := by
      rw [le_div_iff₀' hσSq]; linarith [(abs_le.mp hvar_le).2]
    have hpt1 := norm_charFun_fixedWeight_sub_exp_le hσSq (hε_meas n) (hε_indep n)
      (hε_int4 n) (hε_mean n) (hε_var n) (hε_fourth n) (a n ω) t
    have hpt2 : ‖Complex.exp (-(t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2)) -
          Complex.exp (-(v * t ^ 2 / 2))‖ ≤ (t ^ 2 / 2) * δ := by
      rw [show Complex.exp (-(t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2)) -
            Complex.exp (-(v * t ^ 2 / 2)) =
          ((Real.exp (-(t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2)) -
            Real.exp (-(t ^ 2 * v / 2)) : ℝ) : ℂ) by
          rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp]
          congr 1 <;> (congr 1; push_cast; ring), Complex.norm_real, Real.norm_eq_abs]
      refine (abs_exp_neg_sub_exp_neg_le
        (by positivity : 0 ≤ t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2)
        (by positivity)).trans ?_
      rw [show t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2 - t ^ 2 * v / 2 =
          (t ^ 2 / 2) * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2 - v) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      exact mul_le_mul_of_nonneg_left hvar_le (by positivity)
    have htri := norm_sub_le_norm_sub_add_norm_sub (F (a n ω))
      (Complex.exp (-(t ^ 2 * (σSq * ∑ i : Fin (m n), (a n ω i) ^ 2) / 2)))
      (Complex.exp (-(v * t ^ 2 / 2)))
    have hprod_sqrt := mul_le_mul (Real.sqrt_le_sqrt hS2_le) (Real.sqrt_le_sqrt hfour_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp only [B]
    linarith [mul_le_mul_of_nonneg_left hprod_sqrt (by positivity : 0 ≤ |t| ^ 3 * √(σSq * M₄) / 6),
      mul_le_mul_of_nonneg_left hfour_le (by positivity : 0 ≤ t ^ 4 * σSq ^ 2 / 8)]
  have hmain : ‖charFun ((P n).map (fun ω ↦ ∑ i : Fin (m n), a n ω i * ε n ω i)) t -
        Complex.exp (-(v * t ^ 2 / 2))‖ ≤ B δ + 2 * ((P n).real E₁ + (P n).real E₂) := by
    rw [hchar_eq, show (∫ ω, F (a n ω) ∂(P n)) - Complex.exp (-(v * t ^ 2 / 2)) =
      ∫ ω, (F (a n ω) - Complex.exp (-(v * t ^ 2 / 2))) ∂(P n) by
        rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h2 : ∫ ω, ‖F (a n ω) - Complex.exp (-(v * t ^ 2 / 2))‖ ∂(P n) ≤
        (P n).real G * B δ + (P n).real Gᶜ * 2 := by
      rw [← integral_add_compl₀ hG_meas hdiff_int]
      refine (add_le_add
        (setIntegral_mono_on₀ hdiff_int.integrableOn (integrableOn_const (C := B δ)) hG_meas
          hgood_bound)
        (setIntegral_mono hdiff_int.integrableOn (integrableOn_const (C := (2 : ℝ))) fun ω ↦
          (norm_sub_le _ _).trans (by linarith [hF_norm (a n ω), hexp_norm]))).trans_eq ?_
      simp only [setIntegral_const, smul_eq_mul]
    have hB_nn : 0 ≤ B δ := by dsimp only [B]; positivity
    have hGc_le : (P n).real Gᶜ ≤ (P n).real E₁ + (P n).real E₂ :=
      (compl_compl (E₁ ∪ E₂)) ▸ measureReal_union_le E₁ E₂
    nlinarith [measureReal_le_one (μ := P n) (s := G)]
  linarith [hB_lt hδ_pos]

/-- **Random-weight Lyapunov central limit theorem (`TendstoInDistribution` form)**:
under independent random weights `a n : Ω n → Fin (m n) → ℝ` and mutually independent centered
fourth-moment-bounded errors `ε n : Ω n → Fin (m n) → ℝ` with variance `σSq > 0` and fourth moment
at most `M₄`, if `σSq * ∑ i, (a n ω i)^2 → v > 0` and `∑ i, (a n ω i)^4 → 0` in probability,
then `∑ i, a n ω i * ε n ω i` converges in distribution to any `Z` with law
`gaussianReal 0 ⟨v, hv.le⟩`. -/
theorem tendstoInDistribution_weightedSum_gaussianReal {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {m : ℕ → ℕ} {a ε : ∀ n, Ω n → Fin (m n) → ℝ} {σSq M₄ v : ℝ}
    (hσSq : 0 < σSq) (hv : 0 < v) (ha_meas : ∀ n, AEMeasurable (a n) (P n))
    (hε_meas : ∀ n i, AEMeasurable (fun ω ↦ ε n ω i) (P n))
    (hε_indep : ∀ n, iIndepFun (fun i ω ↦ ε n ω i) (P n))
    (haε_indep : ∀ n, IndepFun (a n) (ε n) (P n))
    (hε_int4 : ∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n))
    (hε_mean : ∀ n i, ∫ ω, ε n ω i ∂(P n) = 0) (hε_var : ∀ n i, ∫ ω, (ε n ω i) ^ 2 ∂(P n) = σSq)
    (hε_fourth : ∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n) ≤ M₄)
    (hvar_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | δ < |σSq * (∑ i : Fin (m n), (a n ω i) ^ 2) - v|}) atTop (𝓝 0))
    (hfourth_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | δ < ∑ i : Fin (m n), (a n ω i) ^ 4}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i : Fin (m n), a n ω i * ε n ω i) atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable (ha_meas n)).mul (hε_meas n i))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_weightedSum_gaussianReal hσSq hv ha_meas hε_meas hε_indep haε_indep
    hε_int4 hε_mean hε_var hε_fourth hvar_prob hfourth_prob t

end RandomWeightLyapunov

/-! ### Two-Sided Gaussian Test Level, Local Power, and Consistency -/

section TwoSidedGaussianTesting

private lemma nullSingletonClass_map_abs {μ : Measure ℝ} [NullSingletonClass μ] :
    NullSingletonClass (μ.map (|·|)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton x)]
  refine measure_mono_null (s := (|·| : ℝ → ℝ) ⁻¹' {x}) (t := {x} ∪ {-x}) (fun y hy ↦ ?_)
    (measure_union_null (measure_singleton x) (measure_singleton (-x)))
  rcases eq_or_eq_neg_of_abs_eq (Set.mem_singleton_iff.mp hy) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every symmetric atomless probability measure `μ` on `ℝ` satisfies `cdf μ 0 = 1 / 2`. -/
theorem cdf_zero_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    [NullSingletonClass μ] : cdf μ 0 = 1 / 2 := by
  have h1 : μ.real (Iio 0) = 1 - cdf μ 0 := by simpa using μ.measureReal_Iio_neg 0
  have h2 : μ.real (Iio 0) = cdf μ 0 := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0))]
  linarith

/-- **Two-sided exceedance limit for atomless distributional limits**: if `T i → Z` in distribution
along a filter `l` where `P'.map Z` is atomless and `0 ≤ q`, then
`(P i).real {ω | q < |T i ω|} → 1 - cdf (P'.map Z) q + cdf (P'.map Z) (-q)`. -/
theorem tendsto_measureReal_abs_gt_of_tendstoInDistribution {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [NullSingletonClass (P'.map Z)] (hT : TendstoInDistribution T l Z P P') {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun i ↦ (P i).real {ω | q < |T i ω|}) l
      (𝓝 (1 - cdf (P'.map Z) q + cdf (P'.map Z) (-q))) := by
  have habs := hT.continuous_comp continuous_abs
  have hmap : P'.map (abs ∘ Z) = (P'.map Z).map (|·|) :=
    (AEMeasurable.map_map_of_aemeasurable continuous_abs.measurable.aemeasurable
      hT.aemeasurable_limit).symm
  have : NullSingletonClass (P'.map (abs ∘ Z)) := hmap ▸ nullSingletonClass_map_abs
  have hcdf_lim := habs.tendsto_cdf_of_continuousAt
    ((Measure.continuous_cdf_of_noAtoms (P'.map (abs ∘ Z))).continuousAt (x := q))
  rw [show cdf (P'.map (abs ∘ Z)) q = cdf (P'.map Z) q - cdf (P'.map Z) (-q) by
    rw [hmap, Measure.cdf_map_abs_of_nonneg (P'.map Z) hq,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-q))), ← cdf_eq_real]] at hcdf_lim
  have hsub_lim : Tendsto (fun i ↦ 1 - cdf ((P i).map (abs ∘ T i)) q) l
      (𝓝 (1 - cdf (P'.map Z) q + cdf (P'.map Z) (-q))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf_lim
    rwa [show 1 - (cdf (P'.map Z) q - cdf (P'.map Z) (-q)) =
      1 - cdf (P'.map Z) q + cdf (P'.map Z) (-q) by ring] at h1
  refine hsub_lim.congr fun i ↦ ?_
  have hTi_abs : AEMeasurable (fun ω ↦ |T i ω|) (P i) :=
    continuous_abs.measurable.comp_aemeasurable (hT.forall_aemeasurable i)
  rw [Measure.cdf_map (P i) (abs ∘ T i) hTi_abs q,
    show {ω | q < |T i ω|} = {ω | |T i ω| ≤ q}ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_le hTi_abs aemeasurable_const)]; rfl

/-- **Two-sided local asymptotic power for shifted Gaussian limits**: if `T i → Z` in distribution
along `l` where `HasLaw Z (gaussianReal μ 1) P'` and `0 ≤ q`, then `(P i).real {ω | q < |T i ω|}`
converges to `1 - cdf (gaussianReal 0 1) (q - μ) + cdf (gaussianReal 0 1) (-q - μ)`. -/
theorem tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} {μ q : ℝ} (hq : 0 ≤ q)
    (hT : TendstoInDistribution T l Z P P') (hZ : HasLaw Z (gaussianReal μ 1) P') :
    Tendsto (fun i ↦ (P i).real {ω | q < |T i ω|}) l
      (𝓝 (1 - cdf (gaussianReal 0 1) (q - μ) + cdf (gaussianReal 0 1) (-q - μ))) := by
  have : NullSingletonClass (P'.map Z) :=
    hZ.map_eq.symm ▸ nullSingletonClass_gaussianReal one_ne_zero
  have hlim := tendsto_measureReal_abs_gt_of_tendstoInDistribution hT hq
  have hshift (x : ℝ) : cdf (P'.map Z) x = cdf (gaussianReal 0 1) (x - μ) := by
    rw [show P'.map Z = (gaussianReal 0 1).map (· + μ) by
      rw [hZ.map_eq, gaussianReal_map_add_const, zero_add],
      Measure.cdf_map (gaussianReal 0 1) (· + μ) (by fun_prop) x, cdf_eq_real]
    congr 1; ext y; simp [le_sub_iff_add_le]
  rwa [hshift q, hshift (-q)] at hlim

/-- **Two-sided Gaussian test asymptotic level (`Measure.real` form)**: if `T i → Z` in
distribution along `l` where `HasLaw Z (gaussianReal 0 1) P'` and `α ∈ Set.Ioo (0 : ℝ) 1`, then
`(P i).real {ω | (gaussianReal 0 1).quantile (1 - α / 2) < |T i ω|} → α`. -/
theorem tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} {α : ℝ}
    (hT : TendstoInDistribution T l Z P P') (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ (P i).real {ω | (gaussianReal 0 1).quantile (1 - α / 2) < |T i ω|})
      l (𝓝 α) := by
  have : (gaussianReal 0 1).IsNegInvariant :=
    ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  set q : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  have hu0 : 0 < 1 - α / 2 := by linarith [hα.1, hα.2]
  have hu1 : 1 - α / 2 < 1 := by linarith [hα.1]
  have hq_pos : 0 < q := by
    rw [Measure.lt_quantile_iff (gaussianReal 0 1) hu0 hu1,
      cdf_zero_of_isNegInvariant (gaussianReal 0 1)]; linarith [hα.2]
  have hcdf_q : cdf (gaussianReal 0 1) q = 1 - α / 2 :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu0 hu1
  have hcdf_neg_q : cdf (gaussianReal 0 1) (-q) = α / 2 := by
    have h1 := (gaussianReal 0 1).measureReal_Iio_neg q
    rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-q)))]; linarith
  simpa only [sub_zero, hcdf_q, hcdf_neg_q, show (1 : ℝ) - (1 - α / 2) + α / 2 = α by ring] using
    tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution hq_pos.le hT hZ

/-- **Two-sided Gaussian test asymptotic level (`ℝ≥0∞` measure form)**: if `T i → Z` in
distribution along `l` where `HasLaw Z (gaussianReal 0 1) P'` and `α ∈ Set.Ioo (0 : ℝ) 1`, then
`P i {ω | (gaussianReal 0 1).quantile (1 - α / 2) < |T i ω|} → ENNReal.ofReal α`. -/
theorem tendsto_measure_abs_gt_gaussianQuantile_of_tendstoInDistribution {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} {α : ℝ}
    (hT : TendstoInDistribution T l Z P P') (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ P i {ω | (gaussianReal 0 1).quantile (1 - α / 2) < |T i ω|})
      l (𝓝 (ENNReal.ofReal α)) :=
  (ENNReal.tendsto_ofReal
    (tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution hT hZ hα)).congr
      fun _ ↦ MeasureTheory.ofReal_measureReal

/-- **Consistency of two-sided tests under diverging shifts (`Measure.real` form)**: if
`W i → Z` in distribution along `l`, `S i → c` (`c ≠ 0`) in `(P i)`-probability, and
`|d i| → ∞` along `l`, then for every threshold `q : ℝ`,
`(P i).real {ω | q < |W i ω + S i ω * d i|} → 1`. -/
theorem tendsto_prob_abs_gt_one_of_shift_atTop {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W S : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {d : ι → ℝ} {l : Filter ι} {c : ℝ} (hc : c ≠ 0)
    (hW : TendstoInDistribution W l Z P P')
    (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |S i ω - c|}) l (𝓝 0))
    (hd : Tendsto (fun i ↦ |d i|) l atTop) (q : ℝ) :
    Tendsto (fun i ↦ (P i).real {ω | q < |W i ω + S i ω * d i|}) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let ν : Measure ℝ := P'.map (abs ∘ Z)
  obtain ⟨M₀, hM₀⟩ :=
    ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (by linarith : 1 - η / 4 < 1))).exists
  have hdense : Dense {x : ℝ | ContinuousAt (cdf ν) x} := by
    simpa only [Set.compl_ofPred, not_not] using
      ((cdf ν).mono.countable_not_continuousAt).dense_compl ℝ
  obtain ⟨M, ⟨hM_lo, _⟩, hM_cont⟩ :=
    hdense.inter_open_nonempty (Ioo (max M₀ 0) (max M₀ 0 + 1)) isOpen_Ioo
      ⟨max M₀ 0 + 1 / 2, by linarith, by linarith⟩
  have hM_cdf : 1 - η / 4 < cdf ν M :=
    hM₀.trans_le (monotone_cdf ν ((le_max_left M₀ 0).trans hM_lo.le))
  have hW_ev := ((hW.continuous_comp continuous_abs).tendsto_cdf_of_continuousAt hM_cont).eventually
    (lt_mem_nhds hM_cdf)
  have hS_ev := (tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
    (hS (|c| / 2) (half_pos (abs_pos.mpr hc)))).eventually (gt_mem_nhds (by positivity : 0 < η / 4))
  filter_upwards [hW_ev, hS_ev, hd.eventually (eventually_gt_atTop (2 * (|q| + M) / |c|))]
    with i hWi hSi hdi
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (measureReal_le_one (μ := P i))), neg_sub]
  have hW_tail : (P i).real {ω | M < |W i ω|} < η / 4 := by
    have hWi_abs : AEMeasurable (fun ω ↦ |W i ω|) (P i) :=
      continuous_abs.measurable.comp_aemeasurable (hW.forall_aemeasurable i)
    rw [Measure.cdf_map (P i) (abs ∘ W i) hWi_abs M] at hWi
    change 1 - η / 4 < (P i).real {ω | |W i ω| ≤ M} at hWi
    rw [show {ω | M < |W i ω|} = {ω | |W i ω| ≤ M}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub₀ (nullMeasurableSet_le hWi_abs aemeasurable_const)]; linarith
  let A : Set (Ω i) := {ω | q < |W i ω + S i ω * d i|}
  have hcompl_sub : Aᶜ ⊆ {ω | M < |W i ω|} ∪ {ω | |c| / 2 < |S i ω - c|} := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hnot; push Not at hnot
    have hS_lb : |c| / 2 ≤ |S i ω| := by
      linarith [abs_sub_comm c (S i ω) ▸ abs_sub_abs_le_abs_sub c (S i ω), hnot.2]
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hSd : |q| + M < |S i ω * d i| := by
      rw [abs_mul]
      have h1 : |q| + M < (|c| / 2) * |d i| := by
        have hmul := mul_lt_mul_of_pos_left hdi (half_pos hc_pos)
        rwa [show (|c| / 2) * (2 * (|q| + M) / |c|) = |q| + M by field_simp [hc_pos.ne']] at hmul
      exact h1.trans_le (mul_le_mul_of_nonneg_right hS_lb (abs_nonneg _))
    have htri : |S i ω * d i| - |W i ω| ≤ |W i ω + S i ω * d i| := by
      have := abs_sub_abs_le_abs_sub (S i ω * d i) (-W i ω)
      rwa [abs_neg, sub_neg_eq_add, add_comm] at this
    exact hω (show q < |W i ω + S i ω * d i| by linarith [le_abs_self q, hnot.1])
  have h1_le : (1 : ℝ) ≤ (P i).real A + (P i).real Aᶜ :=
    (by rw [Set.union_compl_self, probReal_univ] : (1 : ℝ) = (P i).real (A ∪ Aᶜ)).trans_le
      (measureReal_union_le A Aᶜ)
  have hAc_lt : (P i).real Aᶜ < η / 2 :=
    ((measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  linarith

/-- **Consistency of two-sided tests under diverging shifts (`ℝ≥0∞` measure form)**: if
`W i → Z` in distribution along `l`, `S i → c` (`c ≠ 0`) in `(P i)`-probability, and
`|d i| → ∞` along `l`, then for every threshold `q : ℝ`,
`P i {ω | q < |W i ω + S i ω * d i|} → 1`. -/
theorem tendsto_measure_abs_gt_one_of_shift_atTop {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W S : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {d : ι → ℝ} {l : Filter ι} {c : ℝ} (hc : c ≠ 0)
    (hW : TendstoInDistribution W l Z P P')
    (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P i {ω | ε < |S i ω - c|}) l (𝓝 0))
    (hd : Tendsto (fun i ↦ |d i|) l atTop) (q : ℝ) :
    Tendsto (fun i ↦ P i {ω | q < |W i ω + S i ω * d i|}) l (𝓝 1) := by
  have h := ENNReal.tendsto_ofReal (tendsto_prob_abs_gt_one_of_shift_atTop hc hW hS hd q)
  rw [ENNReal.ofReal_one] at h; exact h.congr fun _ ↦ MeasureTheory.ofReal_measureReal

end TwoSidedGaussianTesting

/-! ### `[Nontrivial]` Non-Vacuity Witnesses -/

section Witnesses

/-- Active `[Nontrivial]` witness for `tendstoInDistribution_weightedSum_gaussianReal`:
deterministic uniform weights `(√(n + 1))⁻¹` paired with mutually independent Rademacher errors on
`Fin (n + 1) → ℝ` satisfy every hypothesis of the random-weight Lyapunov CLT with `σSq = M₄ = v = 1`
and converge in distribution to `gaussianReal 0 1`. -/
theorem exists_randomWeightLyapunov_rademacher_witness :
    Nontrivial ℝ ∧ (∀ n : ℕ, Nontrivial (Fin (n + 1) → ℝ)) ∧
      ∃ (P : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → ℝ))
        (a ε : ∀ n : ℕ, (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
        (∀ n, AEMeasurable (a n) (P n : Measure (Fin (n + 1) → ℝ))) ∧
        (∀ n i, AEMeasurable (fun ω ↦ ε n ω i) (P n : Measure (Fin (n + 1) → ℝ))) ∧
        (∀ n, iIndepFun (fun i ω ↦ ε n ω i) (P n : Measure (Fin (n + 1) → ℝ))) ∧
        (∀ n, IndepFun (a n) (ε n) (P n : Measure (Fin (n + 1) → ℝ))) ∧
        (∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n : Measure (Fin (n + 1) → ℝ))) ∧
        (∀ n i, ∫ ω, ε n ω i ∂(P n : Measure (Fin (n + 1) → ℝ)) = 0) ∧
        (∀ n i, ∫ ω, (ε n ω i) ^ 2 ∂(P n : Measure (Fin (n + 1) → ℝ)) = 1) ∧
        (∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n : Measure (Fin (n + 1) → ℝ)) ≤ 1) ∧
        (∀ δ > 0, Tendsto (fun n ↦ (P n : Measure (Fin (n + 1) → ℝ))
          {ω | δ < |1 * (∑ i : Fin (n + 1), (a n ω i) ^ 2) - 1|}) atTop (𝓝 0)) ∧
        (∀ δ > 0, Tendsto (fun n ↦ (P n : Measure (Fin (n + 1) → ℝ))
          {ω | δ < ∑ i : Fin (n + 1), (a n ω i) ^ 4}) atTop (𝓝 0)) ∧
        TendstoInDistribution (fun n ω ↦ ∑ i : Fin (n + 1), a n ω i * ε n ω i) atTop
          (id : ℝ → ℝ) (fun n ↦ (P n : Measure (Fin (n + 1) → ℝ))) (gaussianReal 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → ℝ) :=
    fun n ↦ ⟨Measure.pi fun _ : Fin (n + 1) ↦ ρ, inferInstance⟩
  let a : ∀ n : ℕ, (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun n _ _ ↦ (√((n : ℝ) + 1))⁻¹
  let ε : ∀ n : ℕ, (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun _ ω ↦ ω
  have ha_meas : ∀ n, AEMeasurable (a n) (P n : Measure _) := fun _ ↦ aemeasurable_const
  have hε_meas : ∀ n i, AEMeasurable (fun ω ↦ ε n ω i) (P n : Measure _) :=
    fun _ i ↦ (measurable_pi_apply i).aemeasurable
  have hε_indep : ∀ n, iIndepFun (fun i ω ↦ ε n ω i) (P n : Measure _) := fun n ↦
    iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have haε_indep : ∀ n, IndepFun (a n) (ε n) (P n : Measure _) :=
    fun n ↦ indepFun_const_left (fun _ : Fin (n + 1) ↦ (√((n : ℝ) + 1))⁻¹) (ε n)
  have hmp : ∀ n i, MeasurePreserving (fun ω ↦ ε n ω i) (P n : Measure _) ρ :=
    fun n i ↦ measurePreserving_eval (fun _ : Fin (n + 1) ↦ ρ) i
  have hε_int4 : ∀ n i, Integrable (fun ω ↦ (ε n ω i) ^ 4) (P n : Measure _) :=
    fun n i ↦ (integrable_map_measure (measurable_id.pow_const 4).aestronglyMeasurable
      (hε_meas n i)).mp ((hmp n i).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hmom : ∀ {g : ℝ → ℝ}, Continuous g → ∀ n i,
      ∫ ω, g (ε n ω i) ∂(P n : Measure _) = ∫ u, g u ∂ρ := fun {g} hg n i ↦
    (hmp n i).map_eq ▸ (integral_map (hε_meas n i) hg.aestronglyMeasurable).symm
  have hε_mean : ∀ n i, ∫ ω, ε n ω i ∂(P n : Measure _) = 0 := fun n i ↦
    (hmom continuous_id n i).trans TauCeti.Probability.integral_id_rademacherMeasure
  have hε_var : ∀ n i, ∫ ω, (ε n ω i) ^ 2 ∂(P n : Measure _) = 1 := fun n i ↦ by
    rw [hmom (g := fun u ↦ u ^ 2) (by fun_prop), TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hε_fourth : ∀ n i, ∫ ω, (ε n ω i) ^ 4 ∂(P n : Measure _) ≤ 1 := fun n i ↦ by
    rw [hmom (g := fun u ↦ u ^ 4) (by fun_prop), TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  have hvar_prob : ∀ δ > 0, Tendsto (fun n ↦ (P n : Measure _)
      {ω | δ < |1 * (∑ i : Fin (n + 1), (a n ω i) ^ 2) - 1|}) atTop (𝓝 0) :=
    fun δ hδ ↦ tendsto_const_nhds.congr fun n ↦ by
      have hsum : ∑ _ : Fin (n + 1), ((√((n : ℝ) + 1))⁻¹) ^ 2 = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
          Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]; field_simp
      rw [show {ω : Fin (n + 1) → ℝ | δ < |1 * (∑ i : Fin (n + 1), (a n ω i) ^ 2) - 1|} = ∅ by
        ext _; simp only [a, hsum, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        norm_num; exact hδ.le, measure_empty]
  have hfourth_prob : ∀ δ > 0, Tendsto (fun n ↦ (P n : Measure _)
      {ω | δ < ∑ i : Fin (n + 1), (a n ω i) ^ 4}) atTop (𝓝 0) :=
    fun δ hδ ↦ tendsto_const_nhds.congr' <|
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsum : ∑ _ : Fin (n + 1), ((√((n : ℝ) + 1))⁻¹) ^ 4 = 1 / ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le, Nat.cast_add, Nat.cast_one]
          field_simp [hpos.ne']
        change 0 = (P n : Measure _) {ω | δ < ∑ i : Fin (n + 1), (a n ω i) ^ 4}
        rw [show {ω : Fin (n + 1) → ℝ | δ < ∑ i : Fin (n + 1), (a n ω i) ^ 4} = ∅ by
          ext _; simp only [a, hsum, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact hn.le, measure_empty]
  exact ⟨inferInstance, fun _ ↦ Function.nontrivial, P, a, ε, ha_meas, hε_meas, hε_indep,
    haε_indep, hε_int4, hε_mean, hε_var, hε_fourth, hvar_prob, hfourth_prob,
    tendstoInDistribution_weightedSum_gaussianReal zero_lt_one zero_lt_one ha_meas hε_meas hε_indep
      haε_indep hε_int4 hε_mean hε_var hε_fourth hvar_prob hfourth_prob HasLaw.id⟩

/-- Active `[Nontrivial]` witness on `ℝ` for two-sided Gaussian test level and shift consistency:
standard normal observations satisfy exact rejection probability `1 / 2` at the two-sided
`1 - (1 / 2) / 2` quantile and consistency `→ 1` under the diverging shift `d n = n + 1`. -/
theorem exists_twoSidedGaussianTest_level_and_power_witness :
    Nontrivial ℝ ∧ ∃ (T S : ℕ → ℝ → ℝ) (d : ℕ → ℝ) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 ∧
      TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
      Tendsto (fun n ↦ (gaussianReal 0 1).real
          {ω | (gaussianReal 0 1).quantile (1 - α / 2) < |T n ω|}) atTop (𝓝 α) ∧
      ∀ q : ℝ, Tendsto (fun n ↦ (gaussianReal 0 1).real {ω | q < |T n ω + S n ω * d n|})
        atTop (𝓝 1) := by
  let T : ℕ → ℝ → ℝ := fun _ ω ↦ ω
  let S : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  let d : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1)
      (gaussianReal 0 1) := ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
  have hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (gaussianReal 0 1) {ω | ε < |S n ω - 1|})
      atTop (𝓝 0) := fun ε hε ↦ tendsto_const_nhds.congr fun _ ↦ by
        rw [show {ω : ℝ | ε < |(1 : ℝ) - 1|} = ∅ by ext _; simp [not_lt.mpr hε.le], measure_empty]
  have hd : Tendsto (fun n ↦ |d n|) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr
      fun n ↦ (abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)).symm
  exact ⟨inferInstance, T, S, d, 1 / 2, by norm_num, hT,
    tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution hT HasLaw.id (by norm_num),
    fun q ↦ tendsto_prob_abs_gt_one_of_shift_atTop one_ne_zero hT hS hd q⟩

end Witnesses

end ProbabilityTheory

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Functions, Weighted-Sum Laws, and Companion Compound Poisson Distributions

Foundational definitions and unconditional (Lean with standard axioms) APIs for multivariate Lévy
concentration functions, covering inequalities, symmetrized weighted-sum distributions, tail and
weighted-integral functionals, and companion compound Poisson distributions $H^b$.

## Main declarations

* `ProbabilityTheory.concFunc`: Euclidean/seminormed concentration function
  $Q(F, \tau) = \sup_{x} F(\overline{B}(x, \tau / 2))$ with monotonicity, positivity, convolution
  contraction, marginal monotonicity, rescaling, and 1D / $d$-dimensional covering inequalities
  (`concFunc_le_mul_real`, `concFunc_le_mul_euclidean`, `concFunc_le_mul_euclidean_ceil`).
* `ProbabilityTheory.symmLaw`, `ProbabilityTheory.weightedSumLaw`,
  `ProbabilityTheory.weightedSumLawReal`, `ProbabilityTheory.symmTailProb`,
  `ProbabilityTheory.symmLambda`, `ProbabilityTheory.symmTruncMoment`,
  `ProbabilityTheory.symmSpectralMeasure`, `ProbabilityTheory.companionInfDivLaw`:
  symmetrization, i.i.d. weighted-sum distributions, tail/integral/truncated-moment functionals
  $p(\delta)$, $\lambda_d(u)$, $M(\tau)$, and companion compound Poisson laws $H^b$.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Concentration Functions and Covering Inequalities -/

section ConcFunc

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- The Lévy concentration function of a measure `F` on a seminormed additive group `E` at
scale `τ`: $Q(F, \tau) = \sup_{x \in E} F(\overline{B}(x, \tau / 2))$. -/
def concFunc (F : Measure E) (τ : ℝ) : ℝ :=
  ⨆ x : E, F.real (Metric.closedBall x (τ / 2))

/-- Definitional unfolding of `ProbabilityTheory.concFunc`. -/
theorem concFunc_def (F : Measure E) (τ : ℝ) :
    concFunc F τ = ⨆ x : E, F.real (Metric.closedBall x (τ / 2)) := rfl

/-- The concentration function is always nonnegative. -/
theorem concFunc_nonneg (F : Measure E) (τ : ℝ) : 0 ≤ concFunc F τ :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- For a finite measure `F`, `concFunc F τ ≤ F.real Set.univ`. -/
theorem concFunc_le_univ (F : Measure E) [IsFiniteMeasure F] (τ : ℝ) :
    concFunc F τ ≤ F.real Set.univ :=
  ciSup_le fun _ ↦ measureReal_mono (Set.subset_univ _)

/-- For a probability measure `F`, `concFunc F τ ≤ 1`. -/
theorem concFunc_le_one (F : Measure E) [IsProbabilityMeasure F] (τ : ℝ) :
    concFunc F τ ≤ 1 := by
  simpa using concFunc_le_univ F τ

/-- Every closed ball of radius `τ / 2` has real measure at most `concFunc F τ`. -/
theorem measureReal_closedBall_le_concFunc (F : Measure E) [IsFiniteMeasure F] (x : E) (τ : ℝ) :
    F.real (Metric.closedBall x (τ / 2)) ≤ concFunc F τ :=
  le_ciSup (f := fun y : E ↦ F.real (Metric.closedBall y (τ / 2)))
    ⟨F.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ x

/-- Pointwise upper bound criterion for `concFunc F τ`. -/
theorem concFunc_le_of_forall {F : Measure E} {τ b : ℝ}
    (h : ∀ x : E, F.real (Metric.closedBall x (τ / 2)) ≤ b) :
    concFunc F τ ≤ b :=
  ciSup_le h

/-- Monotonicity of `concFunc` in the scale parameter `τ`. -/
theorem concFunc_mono (F : Measure E) [IsFiniteMeasure F] {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    concFunc F τ₁ ≤ concFunc F τ₂ :=
  concFunc_le_of_forall fun x ↦
    (measureReal_mono (Metric.closedBall_subset_closedBall (by linarith))).trans
      (measureReal_closedBall_le_concFunc F x τ₂)

/-- For negative scale `τ < 0`, `concFunc F τ = 0`. -/
theorem concFunc_neg (F : Measure E) {τ : ℝ} (hτ : τ < 0) : concFunc F τ = 0 := by
  have hempty : ∀ x : E, Metric.closedBall x (τ / 2) = ∅ :=
    fun x ↦ Metric.closedBall_eq_empty.mpr (by linarith)
  simp [concFunc_def, hempty]

/-- At scale `τ = 0`, `concFunc F 0 = ⨆ x, F.real {x}` (for normed groups). -/
theorem concFunc_zero {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] (F : Measure G) :
    concFunc F 0 = ⨆ x : G, F.real {x} := by
  simp [concFunc_def]

/-- Dirac measures have concentration function `1` at every nonnegative scale `τ ≥ 0`. -/
theorem concFunc_dirac (a : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    concFunc (Measure.dirac a) τ = 1 := by
  refine le_antisymm (concFunc_le_one _ _) ?_
  have hmem : a ∈ Metric.closedBall a (τ / 2) := Metric.mem_closedBall_self (by linarith)
  have h1 : (Measure.dirac a).real (Metric.closedBall a (τ / 2)) = 1 := by
    rw [measureReal_def, Measure.dirac_apply_of_mem hmem]; simp
  rw [← h1]
  exact measureReal_closedBall_le_concFunc (Measure.dirac a) a τ

/-- For any probability measure on a second-countable seminormed group and `τ > 0`,
`0 < concFunc F τ`. -/
theorem concFunc_pos [SecondCountableTopology E] (F : Measure E) [IsProbabilityMeasure F]
    {τ : ℝ} (hτ : 0 < τ) : 0 < concFunc F τ := by
  by_contra hle
  push Not at hle
  have hzero : concFunc F τ = 0 := le_antisymm hle (concFunc_nonneg F τ)
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hcov : (Set.univ : Set E) ⊆ ⋃ x ∈ s, Metric.closedBall x (τ / 2) := by
    intro y _
    obtain ⟨x, hxs, hxy⟩ := Metric.mem_closure_iff.mp (hs_dense y) (τ / 2) (by linarith)
    exact Set.mem_biUnion hxs (Metric.mem_closedBall.mpr hxy.le)
  have hball0 : ∀ x : E, F (Metric.closedBall x (τ / 2)) = 0 := fun x ↦ by
    have h1 : F.real (Metric.closedBall x (τ / 2)) ≤ 0 :=
      (measureReal_closedBall_le_concFunc F x τ).trans_eq hzero
    have h2 : F.real (Metric.closedBall x (τ / 2)) = 0 := le_antisymm h1 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (F (Metric.closedBall x (τ / 2)))).mp h2 |>.resolve_right
      (measure_ne_top F _)
  have huniv0 : F Set.univ = 0 :=
    le_antisymm ((measure_mono hcov).trans ((measure_biUnion_le F hs_cnt _).trans (by
      simp [hball0]))) bot_le
  have h10 : (1 : ℝ≥0∞) = 0 := (measure_univ (μ := F)).symm.trans huniv0
  exact one_ne_zero h10

/-- Convolution with a probability measure does not increase `concFunc` (left factor). -/
theorem concFunc_conv_le_left [BorelSpace E] [SecondCountableTopology E]
    (F G : Measure E) [IsProbabilityMeasure F] [IsProbabilityMeasure G] (τ : ℝ) :
    concFunc (F ∗ G) τ ≤ concFunc F τ := by
  refine concFunc_le_of_forall fun x ↦ ?_
  have hmeas : MeasurableSet (Metric.closedBall x (τ / 2)) :=
    Metric.isClosed_closedBall.measurableSet
  have hconv : (F ∗ G) (Metric.closedBall x (τ / 2)) =
      ∫⁻ y, F ((· + y) ⁻¹' Metric.closedBall x (τ / 2)) ∂G := by
    rw [← lintegral_indicator_one hmeas, Measure.lintegral_conv (measurable_one.indicator hmeas)]
    have hm : Measurable (Function.uncurry fun z y : E ↦
        (Metric.closedBall x (τ / 2)).indicator (1 : E → ℝ≥0∞) (z + y)) :=
      (measurable_one.indicator hmeas).comp measurable_add
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    rw [← lintegral_indicator_one (hmeas.preimage (measurable_add_const y))]
    refine lintegral_congr fun z ↦ ?_
    simp [Set.indicator]
  have hle : (F ∗ G) (Metric.closedBall x (τ / 2)) ≤ ENNReal.ofReal (concFunc F τ) := by
    rw [hconv]
    calc ∫⁻ y, F ((· + y) ⁻¹' Metric.closedBall x (τ / 2)) ∂G
        ≤ ∫⁻ _y, ENNReal.ofReal (concFunc F τ) ∂G := by
          refine lintegral_mono fun y ↦ ?_
          have hpre : (· + y) ⁻¹' Metric.closedBall x (τ / 2) =
              Metric.closedBall (x - y) (τ / 2) := by
            ext z
            simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
            rw [show z + y - x = z - (x - y) by abel]
          rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top F _)]
          exact ENNReal.ofReal_le_ofReal (measureReal_closedBall_le_concFunc F (x - y) τ)
      _ = ENNReal.ofReal (concFunc F τ) := by simp
  rw [measureReal_def, ← ENNReal.toReal_ofReal (concFunc_nonneg F τ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Convolution with a probability measure does not increase `concFunc` (right factor). -/
theorem concFunc_conv_le_right [BorelSpace E] [SecondCountableTopology E]
    (F G : Measure E) [IsProbabilityMeasure F] [IsProbabilityMeasure G] (τ : ℝ) :
    concFunc (F ∗ G) τ ≤ concFunc G τ := by
  rw [Measure.conv_comm]
  exact concFunc_conv_le_left G F τ

/-- Projecting onto a Euclidean coordinate cannot decrease the concentration function. -/
theorem concFunc_le_map_coord {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure F] (j : Fin d) (τ : ℝ) :
    concFunc F τ ≤ concFunc (F.map fun x : EuclideanSpace ℝ (Fin d) ↦ x j) τ := by
  refine concFunc_le_of_forall fun x ↦ ?_
  have hsub : Metric.closedBall x (τ / 2) ⊆
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ⁻¹' Metric.closedBall (x j) (τ / 2) := by
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    exact (PiLp.norm_apply_le (y - x) j).trans hy
  have hmeas : MeasurableSet (Metric.closedBall (x j) (τ / 2)) :=
    Metric.isClosed_closedBall.measurableSet
  have hcoord : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) :=
    (EuclideanSpace.proj j).continuous.measurable
  have h1 : F.real (Metric.closedBall x (τ / 2)) ≤
      (F.map fun y : EuclideanSpace ℝ (Fin d) ↦ y j).real (Metric.closedBall (x j) (τ / 2)) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hcoord hmeas]
    exact ENNReal.toReal_mono (measure_ne_top F _) (measure_mono hsub)
  have : IsFiniteMeasure (F.map fun y : EuclideanSpace ℝ (Fin d) ↦ y j) :=
    Measure.isFiniteMeasure_map F _
  exact h1.trans (measureReal_closedBall_le_concFunc _ (x j) τ)

/-- Scaling a measure on a real normed space by `c ≠ 0` rescales `concFunc` by `|c|⁻¹`. -/
theorem concFunc_map_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (F : Measure V) {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    concFunc (F.map (c • ·)) τ = concFunc F (τ / |c|) := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hmeas_smul : Measurable (fun x : V ↦ c • x) := continuous_const_smul c |>.measurable
  have hset : ∀ x : V,
      (fun y : V ↦ c • y) ⁻¹' Metric.closedBall x (τ / 2) =
        Metric.closedBall (c⁻¹ • x) ((τ / |c|) / 2) := fun x ↦ by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have hmul : c • y - x = c • (y - c⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hc]
    rw [hmul, norm_smul, Real.norm_eq_abs, show (τ / |c|) / 2 = (τ / 2) / |c| by ring,
      le_div_iff₀' hc_abs]
  simp_rw [concFunc_def, measureReal_def,
    Measure.map_apply hmeas_smul Metric.isClosed_closedBall.measurableSet, hset, ← measureReal_def]
  let e : V ≃ V :=
    { toFun := fun x ↦ c⁻¹ • x
      invFun := fun y ↦ c • y
      left_inv := fun x ↦ smul_inv_smul₀ hc x
      right_inv := fun y ↦ inv_smul_smul₀ hc y }
  exact e.iSup_comp (g := fun y : V ↦ F.real (Metric.closedBall y ((τ / |c|) / 2)))

/-- One-dimensional covering inequality for concentration functions:
`Q(F, μ) ≤ (1 + ⌊μ / λ⌋) Q(F, λ)` for any finite measure `F` on `ℝ` and `λ > 0`. -/
theorem concFunc_le_mul_real (F : Measure ℝ) [IsFiniteMeasure F] {μ lam : ℝ}
    (hlam : 0 < lam) :
    concFunc F μ ≤ (1 + (⌊μ / lam⌋₊ : ℝ)) * concFunc F lam := by
  set N : ℕ := 1 + ⌊μ / lam⌋₊
  have hN_gt : μ < (N : ℝ) * lam := by
    have hlt : μ / lam < (⌊μ / lam⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (μ / lam)
    have hNcast : (N : ℝ) = (⌊μ / lam⌋₊ : ℝ) + 1 := by simp [N, add_comm]
    rw [hNcast]
    exact (div_lt_iff₀ hlam).mp hlt
  refine concFunc_le_of_forall fun x ↦ ?_
  let c : Fin N → ℝ := fun k ↦ x - μ / 2 + ((k : ℝ) + 1 / 2) * lam
  have hcov : Metric.closedBall x (μ / 2) ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin N)), Metric.closedBall (c k) (lam / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    set t : ℝ := y - (x - μ / 2)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [hy.1]
    have htμ : t ≤ μ := by dsimp only [t]; linarith [hy.2]
    set k₀ : ℕ := ⌊t / lam⌋₊
    have hk₀_lt : k₀ < N := by
      have hle : (k₀ : ℝ) ≤ t / lam := Nat.floor_le (div_nonneg ht0 hlam.le)
      have hlt_N : (k₀ : ℝ) < (N : ℝ) := by
        have h1 : t / lam < (N : ℝ) := (div_lt_iff₀ hlam).mpr (htμ.trans_lt hN_gt)
        exact hle.trans_lt h1
      exact_mod_cast hlt_N
    refine Set.mem_biUnion (Finset.mem_univ ⟨k₀, hk₀_lt⟩) ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hfl : (k₀ : ℝ) * lam ≤ t := (le_div_iff₀ hlam).mp (Nat.floor_le (div_nonneg ht0 hlam.le))
    have hfl' : t < ((k₀ : ℝ) + 1) * lam := (div_lt_iff₀ hlam).mp (Nat.lt_floor_add_one (t / lam))
    dsimp only [c, t] at hfl hfl' ⊢
    constructor <;> linarith
  calc F.real (Metric.closedBall x (μ / 2))
      ≤ F.real (⋃ k ∈ (Finset.univ : Finset (Fin N)), Metric.closedBall (c k) (lam / 2)) :=
        measureReal_mono hcov (measure_ne_top F _)
    _ ≤ ∑ k : Fin N, F.real (Metric.closedBall (c k) (lam / 2)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k : Fin N, concFunc F lam :=
        Finset.sum_le_sum fun k _ ↦ measureReal_closedBall_le_concFunc F (c k) lam
    _ = (1 + (⌊μ / lam⌋₊ : ℝ)) * concFunc F lam := by
        simp [N, Finset.sum_const, nsmul_eq_mul]

/-- Multivariate Euclidean covering inequality for concentration functions:
`Q(F, μ) ≤ (1 + ⌊√d * μ / λ⌋)^d * Q(F, λ)` for any finite measure `F` on `ℝ^d` and `μ, λ > 0`. -/
theorem concFunc_le_mul_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure F] {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    concFunc F μ ≤ (1 + (⌊Real.sqrt d * μ / lam⌋₊ : ℝ)) ^ d * concFunc F lam := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [pow_zero, one_mul]
    refine concFunc_le_of_forall fun x ↦ ?_
    have hsub : Metric.closedBall x (μ / 2) ⊆ Metric.closedBall x (lam / 2) := by
      intro y _
      have hxy : y = x := Subsingleton.elim y x
      subst hxy
      exact Metric.mem_closedBall_self (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_closedBall_le_concFunc F x lam)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    set step : ℝ := lam / Real.sqrt d
    have hstep_pos : 0 < step := div_pos hlam hsd_pos
    set M : ℕ := 1 + ⌊Real.sqrt d * μ / lam⌋₊
    have hM_gt : μ < (M : ℝ) * step := by
      have hdiv : μ / step = Real.sqrt d * μ / lam := by
        dsimp only [step]; field_simp [hsd_pos.ne', hlam.ne']
      have hlt : μ / step < (⌊Real.sqrt d * μ / lam⌋₊ : ℝ) + 1 := by
        rw [hdiv]; exact Nat.lt_floor_add_one _
      have hMcast : (M : ℝ) = (⌊Real.sqrt d * μ / lam⌋₊ : ℝ) + 1 := by simp [M, add_comm]
      rw [hMcast]
      exact (div_lt_iff₀ hstep_pos).mp hlt
    refine concFunc_le_of_forall fun x ↦ ?_
    let ctr : (Fin d → Fin M) → EuclideanSpace ℝ (Fin d) := fun k ↦
      WithLp.toLp 2 fun j ↦ x j - μ / 2 + ((k j : ℝ) + 1 / 2) * step
    have hcov : Metric.closedBall x (μ / 2) ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin d → Fin M)), Metric.closedBall (ctr k) (lam / 2) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hcoord : ∀ j : Fin d, |y j - x j| ≤ μ / 2 := fun j ↦ by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - x) j).trans hy
      have hk_lt : ∀ j : Fin d, ⌊(y j - (x j - μ / 2)) / step⌋₊ < M := fun j ↦ by
        have ht0 : 0 ≤ y j - (x j - μ / 2) := by linarith [(abs_le.mp (hcoord j)).1]
        have htμ : y j - (x j - μ / 2) ≤ μ := by linarith [(abs_le.mp (hcoord j)).2]
        have hle : (⌊(y j - (x j - μ / 2)) / step⌋₊ : ℝ) ≤ (y j - (x j - μ / 2)) / step :=
          Nat.floor_le (div_nonneg ht0 hstep_pos.le)
        have hlt_M : (⌊(y j - (x j - μ / 2)) / step⌋₊ : ℝ) < (M : ℝ) :=
          hle.trans_lt ((div_lt_iff₀ hstep_pos).mpr (htμ.trans_lt hM_gt))
        exact_mod_cast hlt_M
      let k : Fin d → Fin M := fun j ↦ ⟨⌊(y j - (x j - μ / 2)) / step⌋₊, hk_lt j⟩
      refine Set.mem_biUnion (Finset.mem_univ k) ?_
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq_coord : ∀ j : Fin d, ‖(y - ctr k) j‖ ^ 2 ≤ (step / 2) ^ 2 := fun j ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have ht0 : 0 ≤ y j - (x j - μ / 2) := by linarith [(abs_le.mp (hcoord j)).1]
        have hfl : ((k j : ℕ) : ℝ) * step ≤ y j - (x j - μ / 2) :=
          (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht0 hstep_pos.le))
        have hfl' : y j - (x j - μ / 2) < (((k j : ℕ) : ℝ) + 1) * step :=
          (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
        have habs : |y j - ctr k j| ≤ step / 2 := by
          rw [abs_le]
          dsimp only [ctr]
          constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at this
      have hsum_le : ∑ j : Fin d, ‖(y - ctr k) j‖ ^ 2 ≤ (lam / 2) ^ 2 := by
        calc ∑ j : Fin d, ‖(y - ctr k) j‖ ^ 2
            ≤ ∑ _j : Fin d, (step / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ hsq_coord j
          _ = (d : ℝ) * (step / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (lam / 2) ^ 2 := by
              dsimp only [step]
              rw [div_div, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              field_simp [hd_pos.ne']
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by linarith))
    calc F.real (Metric.closedBall x (μ / 2))
        ≤ F.real (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin M)),
            Metric.closedBall (ctr k) (lam / 2)) := measureReal_mono hcov (measure_ne_top F _)
      _ ≤ ∑ k : Fin d → Fin M, F.real (Metric.closedBall (ctr k) (lam / 2)) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k : Fin d → Fin M, concFunc F lam :=
          Finset.sum_le_sum fun k _ ↦ measureReal_closedBall_le_concFunc F (ctr k) lam
      _ = (1 + (⌊Real.sqrt d * μ / lam⌋₊ : ℝ)) ^ d * concFunc F lam := by
          simp [M, Finset.sum_const, nsmul_eq_mul]

/-- Dimension-factored Euclidean covering inequality:
`Q(F, μ) ≤ (max(1, ⌈√d⌉) * (1 + ⌊μ / λ⌋))^d * Q(F, λ)`. -/
theorem concFunc_le_mul_euclidean_ceil {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure F] {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    concFunc F μ ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊μ / lam⌋₊ : ℝ))) ^ d * concFunc F lam := by
  refine (concFunc_le_mul_euclidean F hμ hlam).trans ?_
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d) (concFunc_nonneg F lam)
  set K : ℝ := max 1 (Nat.ceil (Real.sqrt d))
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hKsd : Real.sqrt d ≤ K := (Nat.le_ceil _).trans (le_max_right _ _)
  have hfl1 : (⌊Real.sqrt d * μ / lam⌋₊ : ℝ) ≤ Real.sqrt d * (μ / lam) := by
    rw [mul_div_assoc]; exact Nat.floor_le (by positivity)
  have hfl2 : μ / lam < (⌊μ / lam⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (μ / lam)
  have hfl3 : (⌊Real.sqrt d * μ / lam⌋₊ : ℝ) ≤ K * ((⌊μ / lam⌋₊ : ℝ) + 1) - 1 := by
    have hKnat : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) = K := by
      refine ⟨max 1 (Nat.ceil (Real.sqrt d)), le_max_left _ _, ?_⟩
      simp [K]
    rcases hKnat with ⟨m, hm1, hmK⟩
    have hlt_nat : ⌊Real.sqrt d * μ / lam⌋₊ < m * (1 + ⌊μ / lam⌋₊) := by
      have hlt_real : (⌊Real.sqrt d * μ / lam⌋₊ : ℝ) < (m * (1 + ⌊μ / lam⌋₊) : ℕ) := by
        push_cast
        rw [hmK]
        calc (⌊Real.sqrt d * μ / lam⌋₊ : ℝ)
            ≤ Real.sqrt d * (μ / lam) := hfl1
          _ ≤ K * (μ / lam) := mul_le_mul_of_nonneg_right hKsd (div_nonneg hμ.le hlam.le)
          _ < K * (1 + (⌊μ / lam⌋₊ : ℝ)) :=
              mul_lt_mul_of_pos_left (by linarith) (by linarith)
      exact_mod_cast hlt_real
    have hle_nat : ⌊Real.sqrt d * μ / lam⌋₊ + 1 ≤ m * (1 + ⌊μ / lam⌋₊) := hlt_nat
    have hle_real : ((⌊Real.sqrt d * μ / lam⌋₊ + 1 : ℕ) : ℝ) ≤ ((m * (1 + ⌊μ / lam⌋₊) : ℕ) : ℝ) :=
      by exact_mod_cast hle_nat
    push_cast at hle_real
    rw [hmK] at hle_real
    linarith
  linarith

/-- Scale comparison `Q(F, c * λ) ≤ (max(1, ⌈√d⌉) * (1 + ⌊c⌋))^d * Q(F, λ)` for `c, λ > 0`. -/
theorem concFunc_scale_le_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure F] {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    concFunc F (c * lam) ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊c⌋₊ : ℝ))) ^ d * concFunc F lam := by
  simpa [mul_div_cancel_right₀ c hlam.ne'] using
    concFunc_le_mul_euclidean_ceil F (mul_pos hc hlam) hlam

end ConcFunc

/-! ### 2. Symmetrization, Weighted Sums, Tail/Lambda Functionals, and Companion Laws -/

section WeightedSumsAndCompanion

/-- Symmetrized law $G = \mu \ast \mu^-$ of $\widetilde{X} = X_1 - X_2$ for i.i.d.
$X_1, X_2 \sim \mu$. -/
def symmLaw (μ : Measure ℝ) : Measure ℝ :=
  μ ∗ (μ.map fun x ↦ -x)

/-- Definitional unfolding of `ProbabilityTheory.symmLaw`. -/
theorem symmLaw_def (μ : Measure ℝ) : symmLaw μ = μ ∗ (μ.map fun x ↦ -x) := rfl

instance isProbabilityMeasure_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmLaw μ) := by
  rw [symmLaw_def]
  have : IsProbabilityMeasure (μ.map fun x : ℝ ↦ -x) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  infer_instance

/-- For independent random variables `X₁, X₂` with common law `μ`, `X₁ - X₂` has law `symmLaw μ`. -/
theorem symmLaw_eq_map_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ μ P) (hX₂ : HasLaw X₂ μ P) (hind : IndepFun X₁ X₂ P) :
    P.map (fun ω ↦ X₁ ω - X₂ ω) = symmLaw μ := by
  have : IsProbabilityMeasure μ := hX₁.isProbabilityMeasure_iff.mp inferInstance
  have hneg : HasLaw (fun ω ↦ -X₂ ω) (μ.map fun x ↦ -x) P :=
    ⟨measurable_neg.comp_aemeasurable hX₂.aemeasurable, by
      rw [← hX₂.map_eq, AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        hX₂.aemeasurable]
      rfl⟩
  have hind' : IndepFun X₁ (fun ω ↦ -X₂ ω) P := hind.comp measurable_id measurable_neg
  have hadd : HasLaw (fun ω ↦ X₁ ω + (-X₂ ω)) (μ ∗ (μ.map fun x ↦ -x)) P :=
    hind'.hasLaw_add hX₁ hneg
  simpa [sub_eq_add_neg, symmLaw_def] using hadd.map_eq

/-- `symmLaw μ` is symmetric under negation. -/
theorem symmLaw_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (symmLaw μ).map (fun x : ℝ ↦ -x) = symmLaw μ := by
  rw [symmLaw_def]
  have : IsProbabilityMeasure (μ.map fun x : ℝ ↦ -x) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have h1 := Measure.map_conv_addMonoidHom (μ := μ) (ν := μ.map fun x : ℝ ↦ -x)
    (negAddMonoidHom : ℝ →+ ℝ) measurable_neg
  rw [coe_negAddMonoidHom] at h1
  rw [h1, Measure.map_map measurable_neg measurable_neg]
  have hid : ((fun x : ℝ ↦ -x) ∘ fun x : ℝ ↦ -x) = id := by ext x; simp
  rw [hid, Measure.map_id, Measure.conv_comm]

/-- The characteristic function of `symmLaw μ` equals `‖charFun μ t‖²`. -/
theorem charFun_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (symmLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  rw [symmLaw_def]
  have : IsProbabilityMeasure (μ.map fun x : ℝ ↦ -x) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg : charFun (μ.map fun x : ℝ ↦ -x) t = starRingEnd ℂ (charFun μ t) := by
    rw [show (fun x : ℝ ↦ -x) = ((-1 : ℝ) • ·) by ext x; simp,
      charFun_map_smul, neg_one_smul, charFun_neg]
  rw [charFun_conv, hneg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The characteristic function of `symmLaw μ` equals `∫ z, cos (t * z) ∂symmLaw μ`. -/
theorem charFun_symmLaw_eq_integral_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (symmLaw μ) t = ((∫ z : ℝ, Real.cos (t * z) ∂symmLaw μ : ℝ) : ℂ) := by
  have hreal : charFun (symmLaw μ) t = ((charFun (symmLaw μ) t).re : ℂ) := by
    rw [charFun_symmLaw]
    norm_cast
  rw [hreal]
  congr 1
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) (symmLaw μ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  change Complex.reCLM (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂symmLaw μ) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).re = Real.cos (t * x)
  rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Distribution $F_a = \mathcal{L}(\sum_{k=1}^n X_k a_k)$ on $\mathbb{R}^d$ for i.i.d. real
variables with law $\mu$ and vector weights $a : \mathrm{Fin}\,n \to \mathbb{R}^d$. -/
def weightedSumLaw {d n : ℕ} (μ : Measure ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin n ↦ μ).map fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k

/-- Definitional unfolding of `ProbabilityTheory.weightedSumLaw`. -/
theorem weightedSumLaw_def {d n : ℕ} (μ : Measure ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    weightedSumLaw μ a =
      (Measure.pi fun _ : Fin n ↦ μ).map fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k := rfl

instance isProbabilityMeasure_weightedSumLaw {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (weightedSumLaw μ a) := by
  rw [weightedSumLaw_def]
  have hm : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Distribution $F_a = \mathcal{L}(\sum_{k=1}^n X_k a_k)$ on $\mathbb{R}$ for i.i.d. real
variables with law $\mu$ and scalar weights $a : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def weightedSumLawReal {n : ℕ} (μ : Measure ℝ) (a : Fin n → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n ↦ μ).map fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k * a k

/-- Definitional unfolding of `ProbabilityTheory.weightedSumLawReal`. -/
theorem weightedSumLawReal_def {n : ℕ} (μ : Measure ℝ) (a : Fin n → ℝ) :
    weightedSumLawReal μ a =
      (Measure.pi fun _ : Fin n ↦ μ).map fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k * a k := rfl

instance isProbabilityMeasure_weightedSumLawReal {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → ℝ) :
    IsProbabilityMeasure (weightedSumLawReal μ a) := by
  rw [weightedSumLawReal_def]
  have hm : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k * a k) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- For i.i.d. random variables `X k ~ μ`, the weighted sum `∑ k, X k ω • a k` has law
`weightedSumLaw μ a`. -/
theorem hasLaw_weightedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} {μ : Measure ℝ}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ ∑ k : Fin n, X k ω • a k) (weightedSumLaw μ a) P := by
  have hpi : P.map (fun ω k ↦ X k ω) = Measure.pi fun _ : Fin n ↦ μ := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hlaw k).aemeasurable)).mp hind
    simpa only [fun k ↦ (hlaw k).map_eq] using h1
  have hmeas_vec : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by fun_prop
  refine ⟨hmeas_sum.comp_aemeasurable hmeas_vec, ?_⟩
  rw [weightedSumLaw_def, ← hpi,
    AEMeasurable.map_map_of_aemeasurable hmeas_sum.aemeasurable hmeas_vec]
  rfl

/-- For i.i.d. random variables `X k ~ μ`, the scalar weighted sum `∑ k, X k ω * a k` has law
`weightedSumLawReal μ a`. -/
theorem hasLaw_weightedSumReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℝ}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) μ P)
    (a : Fin n → ℝ) :
    HasLaw (fun ω ↦ ∑ k : Fin n, X k ω * a k) (weightedSumLawReal μ a) P := by
  have hpi : P.map (fun ω k ↦ X k ω) = Measure.pi fun _ : Fin n ↦ μ := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hlaw k).aemeasurable)).mp hind
    simpa only [fun k ↦ (hlaw k).map_eq] using h1
  have hmeas_vec : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw k).aemeasurable
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k * a k) := by fun_prop
  refine ⟨hmeas_sum.comp_aemeasurable hmeas_vec, ?_⟩
  rw [weightedSumLawReal_def, ← hpi,
    AEMeasurable.map_map_of_aemeasurable hmeas_sum.aemeasurable hmeas_vec]
  rfl

/-- The `j`-th coordinate marginal of `weightedSumLaw μ a` is
`weightedSumLawReal μ (fun k ↦ a k j)`. -/
theorem weightedSumLaw_map_coord_eq_real {d n : ℕ} (μ : Measure ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (weightedSumLaw μ a).map (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) =
      weightedSumLawReal μ (fun k ↦ a k j) := by
  have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
    (EuclideanSpace.proj j).continuous.measurable
  have h2 : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by fun_prop
  rw [weightedSumLaw_def, weightedSumLawReal_def, Measure.map_map h1 h2]
  congr 1
  ext x
  change EuclideanSpace.proj j (∑ k : Fin n, x k • a k) = ∑ k : Fin n, x k * a k j
  simp [map_sum, map_smul, smul_eq_mul]

/-- Characteristic function of `weightedSumLaw μ a`:
$\widehat{F_a}(t) = \prod_{k=1}^n \widehat{\mu}(\langle a_k, t \rangle)$. -/
theorem charFun_weightedSumLaw {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (weightedSumLaw μ a) t = ∏ k : Fin n, charFun μ (inner ℝ (a k) t) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hm : Measurable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k • a k) := by fun_prop
  rw [weightedSumLaw_def, charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have hexp : ∀ x : Fin n → ℝ,
      Complex.exp ((inner ℝ (∑ k : Fin n, x k • a k) t : ℝ) * Complex.I) =
        ∏ k : Fin n, Complex.exp ((x k * inner ℝ (a k) t : ℝ) * Complex.I) := fun x ↦ by
    rw [← Complex.exp_sum, sum_inner]
    congr 1
    simp only [real_inner_smul_left, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hexp]
  have hind : iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) ↦ x k) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [hind.integral_fun_prod_comp (fun k ↦ (measurable_pi_apply k).aemeasurable)
    (fun k ↦ (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp ((y * inner ℝ (a k) t : ℝ) * Complex.I)).aestronglyMeasurable)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x k) P μ := measurePreserving_eval _ k
  have hcomp : ∫ ω : Fin n → ℝ, Complex.exp ((ω k * inner ℝ (a k) t : ℝ) * Complex.I) ∂P =
      ∫ y : ℝ, Complex.exp ((y * inner ℝ (a k) t : ℝ) * Complex.I) ∂μ := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp ((y * inner ℝ (a k) t : ℝ) * Complex.I)).aestronglyMeasurable]
  rw [hcomp, charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  congr 1
  push_cast
  ring

/-- Characteristic function of `weightedSumLawReal μ a`:
$\widehat{F_a}(t) = \prod_{k=1}^n \widehat{\mu}(t \cdot a_k)$. -/
theorem charFun_weightedSumLawReal {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : Fin n → ℝ) (t : ℝ) :
    charFun (weightedSumLawReal μ a) t = ∏ k : Fin n, charFun μ (t * a k) := by
  let a' : Fin n → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 fun _ ↦ a k
  have hmap : (weightedSumLaw μ a').map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      weightedSumLawReal μ a := by
    simpa [a'] using weightedSumLaw_map_coord_eq_real μ a' 0
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj 0).continuous.measurable
  rw [← hmap, charFun_apply_real, integral_map hproj_meas.aemeasurable (by fun_prop)]
  let t' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
  have hcf : (∫ x : EuclideanSpace ℝ (Fin 1),
      Complex.exp ((t : ℂ) * (x 0 : ℂ) * Complex.I) ∂weightedSumLaw μ a') =
      charFun (weightedSumLaw μ a') t' := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    simp [t', PiLp.inner_apply]
  rw [hcf, charFun_weightedSumLaw]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 1
  simp [a', t', PiLp.inner_apply]

/-- Symmetrized tail probability $p(\delta) = G(\{z : |z| > \delta\})$. -/
def symmTailProb (G : Measure ℝ) (δ : ℝ) : ℝ :=
  G.real {z : ℝ | δ < |z|}

/-- Definitional unfolding of `ProbabilityTheory.symmTailProb`. -/
theorem symmTailProb_def (G : Measure ℝ) (δ : ℝ) :
    symmTailProb G δ = G.real {z : ℝ | δ < |z|} := rfl

theorem symmTailProb_nonneg (G : Measure ℝ) (δ : ℝ) : 0 ≤ symmTailProb G δ :=
  measureReal_nonneg

theorem symmTailProb_le_one (G : Measure ℝ) [IsProbabilityMeasure G] (δ : ℝ) :
    symmTailProb G δ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem symmTailProb_anti (G : Measure ℝ) [IsFiniteMeasure G] {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    symmTailProb G δ₂ ≤ symmTailProb G δ₁ :=
  measureReal_mono fun _ hz ↦ lt_of_le_of_lt hδ hz

/-- Integrand of Götze--Zaitsev's weighted functional $\lambda_d(u)$:
$z \mapsto (1 + \lfloor u / |z| \rfloor)^{-d}$ for $z \neq 0$, and $0$ at $z = 0$. -/
def symmLambdaIntegrand (d : ℕ) (u z : ℝ) : ℝ :=
  if z = 0 then 0 else ((1 + (⌊u / |z|⌋₊ : ℝ)) ^ d)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.symmLambdaIntegrand`. -/
theorem symmLambdaIntegrand_def (d : ℕ) (u z : ℝ) :
    symmLambdaIntegrand d u z = if z = 0 then 0 else ((1 + (⌊u / |z|⌋₊ : ℝ)) ^ d)⁻¹ := rfl

theorem symmLambdaIntegrand_nonneg (d : ℕ) (u z : ℝ) : 0 ≤ symmLambdaIntegrand d u z := by
  rw [symmLambdaIntegrand_def]; split_ifs <;> positivity

theorem symmLambdaIntegrand_le_one (d : ℕ) (u z : ℝ) : symmLambdaIntegrand d u z ≤ 1 := by
  rw [symmLambdaIntegrand_def]
  split_ifs
  · exact zero_le_one
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) ⌊u / |z|⌋₊]))

/-- `symmLambdaIntegrand d u` is measurable. -/
theorem measurable_symmLambdaIntegrand (d : ℕ) (u : ℝ) :
    Measurable (symmLambdaIntegrand d u) := by
  unfold symmLambdaIntegrand
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  have h1 : Measurable (fun z : ℝ ↦ u / |z|) := measurable_const.div continuous_abs.measurable
  have h2 : Measurable (fun z : ℝ ↦ (⌊u / |z|⌋₊ : ℝ)) :=
    measurable_from_nat.comp (Nat.measurable_floor.comp h1)
  exact ((measurable_const.add h2).pow_const d).inv

/-- `symmLambdaIntegrand d u` is integrable against any finite measure `G`. -/
theorem integrable_symmLambdaIntegrand (d : ℕ) (G : Measure ℝ) [IsFiniteMeasure G] (u : ℝ) :
    Integrable (symmLambdaIntegrand d u) G :=
  (integrable_const (1 : ℝ)).mono' (measurable_symmLambdaIntegrand d u).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (symmLambdaIntegrand_nonneg d u z)]
      exact symmLambdaIntegrand_le_one d u z)

/-- Götze--Zaitsev's weighted integral functional
$\lambda_d(u) = \int (1 + \lfloor u / |z| \rfloor)^{-d}\,G(dz)$. -/
def symmLambda (d : ℕ) (G : Measure ℝ) (u : ℝ) : ℝ :=
  ∫ z : ℝ, symmLambdaIntegrand d u z ∂G

/-- Definitional unfolding of `ProbabilityTheory.symmLambda`. -/
theorem symmLambda_def (d : ℕ) (G : Measure ℝ) (u : ℝ) :
    symmLambda d G u = ∫ z : ℝ, symmLambdaIntegrand d u z ∂G := rfl

theorem symmLambda_nonneg (d : ℕ) (G : Measure ℝ) (u : ℝ) : 0 ≤ symmLambda d G u :=
  integral_nonneg fun z ↦ symmLambdaIntegrand_nonneg d u z

theorem symmLambda_le_one (d : ℕ) (G : Measure ℝ) [IsProbabilityMeasure G] (u : ℝ) :
    symmLambda d G u ≤ 1 :=
  (integral_mono (integrable_symmLambdaIntegrand d G u) (integrable_const 1)
    (symmLambdaIntegrand_le_one d u)).trans_eq (by simp)

/-- Comparison $p(u) \le \lambda_d(u)$ for $u > 0$: on $|z| > u$ we have $\lfloor u/|z| \rfloor = 0$
so the integrand equals $1$. -/
theorem symmTailProb_le_symmLambda (d : ℕ) (G : Measure ℝ) [IsFiniteMeasure G]
    {u : ℝ} (hu : 0 < u) :
    symmTailProb G u ≤ symmLambda d G u := by
  let S : Set ℝ := {z : ℝ | u < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ z : ℝ, S.indicator (1 : ℝ → ℝ) z ≤ symmLambdaIntegrand d u z := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Pi.one_apply, symmLambdaIntegrand_def]
      have hz_abs : 0 < |z| := hu.trans hz
      have hz_ne : z ≠ 0 := abs_pos.mp hz_abs
      have hdiv_lt : u / |z| < 1 := (div_lt_one hz_abs).mpr hz
      have hfl : ⌊u / |z|⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv_lt
      simp [hz_ne, hfl]
    · rw [Set.indicator_of_notMem hz]
      exact symmLambdaIntegrand_nonneg d u z
  have hmono : ∫ z : ℝ, S.indicator (1 : ℝ → ℝ) z ∂G ≤ ∫ z : ℝ, symmLambdaIntegrand d u z ∂G :=
    integral_mono ((integrable_const (1 : ℝ)).indicator hS)
      (integrable_symmLambdaIntegrand d G u) hpt
  rw [integral_indicator_one hS] at hmono
  exact hmono

/-- For any non-degenerate finite measure `G` (`G {0}ᶜ ≠ 0`) and any `u`, `0 < symmLambda d G u`. -/
theorem symmLambda_pos_of_measure_ne_zero (d : ℕ) (G : Measure ℝ) [IsFiniteMeasure G]
    (hG : G ({0} : Set ℝ)ᶜ ≠ 0) (u : ℝ) :
    0 < symmLambda d G u := by
  rw [symmLambda_def]
  refine (integral_pos_iff_support_of_nonneg (symmLambdaIntegrand_nonneg d u)
    (integrable_symmLambdaIntegrand d G u)).mpr ?_
  have hsub : ({0} : Set ℝ)ᶜ ⊆ Function.support (symmLambdaIntegrand d u) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp only [Function.mem_support, symmLambdaIntegrand_def, hz, ↓reduceIte]
    positivity
  exact pos_iff_ne_zero.mpr fun h0 ↦ hG (le_antisymm ((measure_mono hsub).trans_eq h0) bot_le)

/-- Truncated second moment $M(\tau) = \int \min(z^2 / \tau^2, 1)\,G(dz)$. -/
def symmTruncMoment (G : Measure ℝ) (τ : ℝ) : ℝ :=
  ∫ z : ℝ, min (z ^ 2 / τ ^ 2) 1 ∂G

/-- Definitional unfolding of `ProbabilityTheory.symmTruncMoment`. -/
theorem symmTruncMoment_def (G : Measure ℝ) (τ : ℝ) :
    symmTruncMoment G τ = ∫ z : ℝ, min (z ^ 2 / τ ^ 2) 1 ∂G := rfl

theorem integrable_min_div_sq_one (G : Measure ℝ) [IsFiniteMeasure G] (τ : ℝ) :
    Integrable (fun z : ℝ ↦ min (z ^ 2 / τ ^ 2) 1) G :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    exact min_le_right _ _)

theorem symmTruncMoment_nonneg (G : Measure ℝ) (τ : ℝ) : 0 ≤ symmTruncMoment G τ :=
  integral_nonneg fun _ ↦ le_min (by positivity) zero_le_one

theorem symmTruncMoment_le_one (G : Measure ℝ) [IsProbabilityMeasure G] (τ : ℝ) :
    symmTruncMoment G τ ≤ 1 :=
  (integral_mono (integrable_min_div_sq_one G τ) (integrable_const 1)
    fun _ ↦ min_le_right _ _).trans_eq (by simp)

/-- Comparison $p(\tau) \le M(\tau)$ for $\tau > 0$. -/
theorem symmTailProb_le_symmTruncMoment (G : Measure ℝ) [IsFiniteMeasure G]
    {τ : ℝ} (hτ : 0 < τ) :
    symmTailProb G τ ≤ symmTruncMoment G τ := by
  let S : Set ℝ := {z : ℝ | τ < |z|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ z : ℝ, S.indicator (1 : ℝ → ℝ) z ≤ min (z ^ 2 / τ ^ 2) 1 := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      refine le_min ?_ le_rfl
      rw [one_le_div (sq_pos_of_pos hτ), ← sq_abs z]
      exact pow_le_pow_left₀ hτ.le (Set.mem_ofPred.mp hz).le 2
    · rw [Set.indicator_of_notMem hz]
      exact le_min (by positivity) zero_le_one
  have hmono : ∫ z : ℝ, S.indicator (1 : ℝ → ℝ) z ∂G ≤ ∫ z : ℝ, min (z ^ 2 / τ ^ 2) 1 ∂G :=
    integral_mono ((integrable_const (1 : ℝ)).indicator hS)
      (integrable_min_div_sq_one G τ) hpt
  rw [integral_indicator_one hS] at hmono
  exact hmono

/-- Symmetrized empirical spectral measure
$M^* = \frac{1}{2n}\sum_{k=1}^n (\delta_{a_k} + \delta_{-a_k})$. -/
def symmSpectralMeasure {E : Type*} [AddCommGroup E] [MeasurableSpace E] {n : ℕ}
    (a : Fin n → E) : Measure E :=
  (((2 * n : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin n, (Measure.dirac (a k) + Measure.dirac (-a k))

/-- Definitional unfolding of `ProbabilityTheory.symmSpectralMeasure`. -/
theorem symmSpectralMeasure_def {E : Type*} [AddCommGroup E] [MeasurableSpace E] {n : ℕ}
    (a : Fin n → E) :
    symmSpectralMeasure a =
      (((2 * n : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin n, (Measure.dirac (a k) + Measure.dirac (-a k)) := rfl

private lemma finset_sum_measure_apply {E : Type*} [MeasurableSpace E] {ι : Type*}
    (s : Finset ι) (f : ι → Measure E) (A : Set E) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- When `0 < n`, `symmSpectralMeasure a` is a probability measure. -/
theorem isProbabilityMeasure_symmSpectralMeasure {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) :
    IsProbabilityMeasure (symmSpectralMeasure a) := by
  refine ⟨?_⟩
  rw [symmSpectralMeasure_def, _root_.smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [_root_.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2n : ((2 * n : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) * (1 + 1) := by
    push_cast; ring
  rw [← h2n, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)]

/-- For a measurable symmetric set `S` and `0 < n`, `n * (symmSpectralMeasure a).real Sᶜ` counts
the indices `k` with `a k ∉ S`. -/
theorem symmSpectralMeasure_real_compl_of_symm {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {n : ℕ} (hn : 0 < n) (a : Fin n → E) {S : Set E} (hS : MeasurableSet S)
    (hsymm : ∀ x : E, -x ∈ S ↔ x ∈ S) :
    (n : ℝ) * (symmSpectralMeasure a).real Sᶜ =
      ({k : Fin n | a k ∉ S}.ncard : ℝ) := by
  classical
  have hncard : {k : Fin n | a k ∉ S}.ncard =
      (Finset.univ.filter fun k : Fin n ↦ a k ∉ S).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext k; simp
  rw [hncard, measureReal_def, symmSpectralMeasure_def, _root_.smul_apply, smul_eq_mul,
    finset_sum_measure_apply]
  have hterm : ∀ k : Fin n,
      (Measure.dirac (a k) + Measure.dirac (-a k)) Sᶜ =
        if a k ∉ S then (2 : ℝ≥0∞) else 0 := fun k ↦ by
    rw [_root_.add_apply, Measure.dirac_apply' _ hS.compl, Measure.dirac_apply' _ hS.compl]
    by_cases hk : a k ∈ S
    · have hnk : -a k ∈ S := (hsymm (a k)).mpr hk
      simp [hk, hnk]
    · have hnk : -a k ∉ S := fun h ↦ hk ((hsymm (a k)).mp h)
      simp [hk, hnk, one_add_one_eq_two]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp [hn_ne]

/-- The companion symmetric compound Poisson distribution $H^b = e(\frac{n b}{2} M^*)$ associated
with weights $a : \mathrm{Fin}\,n \to E$ and rate $b \in \mathbb{R}_{\ge 0}$. -/
def companionInfDivLaw {E : Type*} [AddCommGroup E] [MeasurableSpace E] {n : ℕ}
    (a : Fin n → E) (b : ℝ≥0) : Measure E :=
  if n = 0 then Measure.dirac 0
  else TauCeti.Probability.compoundPoissonMeasure (((n : ℝ≥0) * b) / 2) (symmSpectralMeasure a)

/-- Definitional unfolding of `ProbabilityTheory.companionInfDivLaw`. -/
theorem companionInfDivLaw_def {E : Type*} [AddCommGroup E] [MeasurableSpace E] {n : ℕ}
    (a : Fin n → E) (b : ℝ≥0) :
    companionInfDivLaw a b =
      if n = 0 then Measure.dirac 0
      else TauCeti.Probability.compoundPoissonMeasure (((n : ℝ≥0) * b) / 2)
        (symmSpectralMeasure a) := rfl

instance isProbabilityMeasure_companionInfDivLaw {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {n : ℕ} (a : Fin n → E) (b : ℝ≥0) :
    IsProbabilityMeasure (companionInfDivLaw a b) := by
  rw [companionInfDivLaw_def]
  split_ifs with hn
  · infer_instance
  · have : IsProbabilityMeasure (symmSpectralMeasure a) :=
      isProbabilityMeasure_symmSpectralMeasure (Nat.pos_of_ne_zero hn) a
    infer_instance

/-- At rate `b = 0`, `companionInfDivLaw a 0 = Measure.dirac 0`. -/
@[simp, grind =]
theorem companionInfDivLaw_zero_rate {E : Type*} [AddCommGroup E] [MeasurableSpace E] {n : ℕ}
    (a : Fin n → E) : companionInfDivLaw a 0 = Measure.dirac 0 := by
  rw [companionInfDivLaw_def]
  split_ifs <;> simp

/-- Semigroup property $H^{b_1} \ast H^{b_2} = H^{b_1 + b_2}$. -/
theorem companionInfDivLaw_conv {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {n : ℕ} (a : Fin n → E) (b₁ b₂ : ℝ≥0) :
    companionInfDivLaw a b₁ ∗ companionInfDivLaw a b₂ = companionInfDivLaw a (b₁ + b₂) := by
  rw [companionInfDivLaw_def, companionInfDivLaw_def, companionInfDivLaw_def]
  split_ifs with hn
  · simp
  · have : IsProbabilityMeasure (symmSpectralMeasure a) :=
      isProbabilityMeasure_symmSpectralMeasure (Nat.pos_of_ne_zero hn) a
    rw [TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure]
    congr 1
    ext
    simp [mul_add, add_div]

/-- `concFunc (companionInfDivLaw a b) τ` is antitone in `b ≥ 0`. -/
theorem concFunc_companionInfDivLaw_anti {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {n : ℕ} (a : Fin n → E) {b₁ b₂ : ℝ≥0}
    (hb : b₁ ≤ b₂) (τ : ℝ) :
    concFunc (companionInfDivLaw a b₂) τ ≤ concFunc (companionInfDivLaw a b₁) τ := by
  have heq : b₂ = b₁ + (b₂ - b₁) := (add_tsub_cancel_of_le hb).symm
  rw [heq, ← companionInfDivLaw_conv]
  exact concFunc_conv_le_left _ _ τ

private lemma integrable_finset_sum_measure {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {ι : Type*} (s : Finset ι) (μ : ι → Measure E) (g : E → F)
    (hg : ∀ i ∈ s, Integrable g (μ i)) : Integrable g (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (g : E → F) (hg : ∀ i ∈ s, Integrable g (μ i)) :
    ∫ x, g x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, g x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s μ g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Characteristic function of `companionInfDivLaw a b` on a finite-dimensional real inner product
space:
$\widehat{H^b}(t) = \exp\bigl(-\frac{b}{2}\sum_{k=1}^n (1 - \cos\langle t, a_k \rangle)\bigr)$. -/
theorem charFun_companionInfDivLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
    (a : Fin n → E) (b : ℝ≥0) (t : E) :
    charFun (companionInfDivLaw a b) t =
      ((Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k)))) : ℝ) : ℂ) := by
  rw [companionInfDivLaw_def]
  split_ifs with hn
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have : IsProbabilityMeasure (symmSpectralMeasure a) :=
      isProbabilityMeasure_symmSpectralMeasure hn_pos a
    rw [TauCeti.Probability.charFun_compoundPoissonMeasure]
    have hM_cf : charFun (symmSpectralMeasure a) t =
        (((((n : ℝ)⁻¹ : ℝ) * ∑ k : Fin n, Real.cos (inner ℝ t (a k))) : ℝ) : ℂ) := by
      rw [charFun_apply, symmSpectralMeasure_def, integral_smul_measure]
      have hint_sum : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun x : E ↦ Complex.exp ((inner ℝ x t : ℝ) * Complex.I))
            (Measure.dirac (a k) + Measure.dirac (-a k)) := fun k _ ↦
        (integrable_dirac' (by fun_prop) (by simp)).add_measure
          (integrable_dirac' (by fun_prop) (by simp))
      rw [integral_finset_sum_measure_aux Finset.univ _ _ hint_sum]
      have hterm : ∀ k : Fin n,
          ∫ x : E, Complex.exp ((inner ℝ x t : ℝ) * Complex.I)
              ∂(Measure.dirac (a k) + Measure.dirac (-a k)) =
            ((2 * Real.cos (inner ℝ t (a k)) : ℝ) : ℂ) := fun k ↦ by
        rw [integral_add_measure (integrable_dirac' (by fun_prop) (by simp))
          (integrable_dirac' (by fun_prop) (by simp)),
          integral_dirac' _ _ (by fun_prop), integral_dirac' _ _ (by fun_prop)]
        rw [inner_neg_left, real_inner_comm t (a k)]
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast
        ring
      simp_rw [hterm]
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, ← Complex.ofReal_sum]
      push_cast
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [← Finset.mul_sum]
      field_simp [hn_ne]
    rw [hM_cf, Complex.ofReal_exp]
    congr 1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum1 : ∑ k : Fin n, (1 - Real.cos (inner ℝ t (a k))) =
        (n : ℝ) - ∑ k : Fin n, Real.cos (inner ℝ t (a k)) := by
      simp [Finset.sum_sub_distrib]
    rw [hsum1]
    push_cast
    field_simp [hn_ne]
    ring

/-- One-dimensional specialization of `charFun_companionInfDivLaw` on `ℝ`. -/
theorem charFun_companionInfDivLaw_real {n : ℕ} (a : Fin n → ℝ) (b : ℝ≥0) (t : ℝ) :
    charFun (companionInfDivLaw a b) t =
      ((Real.exp (-((b : ℝ) / 2) * ∑ k : Fin n, (1 - Real.cos (t * a k))) : ℝ) : ℂ) := by
  simpa [RCLike.inner_apply, conj_trivial, mul_comm] using charFun_companionInfDivLaw a b t

end WeightedSumsAndCompanion

end ProbabilityTheory

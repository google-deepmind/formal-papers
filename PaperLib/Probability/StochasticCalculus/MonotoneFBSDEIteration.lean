module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iteration, Carathéodory, and $L^2$ Limit Infrastructure for Monotone FBSDE Continuation

This module provides reusable predictability, Carathéodory measurability, $L^2$ convergence, and
Picard limit-extraction tools together with the Peng--Wu homotopy continuation invariant on a
filtered probability space driven by a finite family of independent continuous filtered Brownian
motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`.

## Main declarations

* `ProbabilityTheory.measurable_predictable_euclidean`,
  `ProbabilityTheory.stronglyMeasurable_caratheodory_euclidean`: predictability and Carathéodory
  measurability bridges on `EuclideanSpace`.
* `ProbabilityTheory.integral_sq_tendsto_of_eLpNorm_tendsto`,
  `ProbabilityTheory.ae_eq_of_tendsto_integral_norm_sq`,
  `ProbabilityTheory.cauchySeq_toLp_of_integral_sq_le`,
  `ProbabilityTheory.memLp_and_integral_norm_sq_add_setIntegral_Ioc_le`: $L^2$ convergence and
  backward time-integral estimates.
* `ProbabilityTheory.brownianIntegrable_phaseVec_comp`: `BrownianIntegrable` closure for Lipschitz
  phase-space triples `(X, Y, Z)`.
* `ProbabilityTheory.HasMonotoneContinuation`,
  `ProbabilityTheory.hasMonotoneContinuation_def`,
  `ProbabilityTheory.hasMonotoneContinuation_iff`,
  `ProbabilityTheory.hasMonotoneContinuation_zero`: homotopy continuation invariant and $\alpha = 0$
  base step.
* `ProbabilityTheory.exists_monotoneContinuation_picard_limits`: uniform $L^2$ limit extraction
  from geometrically contracting FBSDE iteration sequences.

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Phase-Space, Predictability, Carathéodory, and $L^2$ Helpers -/

section Helpers

private abbrev DualVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))

private abbrev PhaseVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × DualVec n ι)

private abbrev mkPhaseVec {n ι : Type*} (x y : EuclideanSpace ℝ n)
    (z : EuclideanSpace ℝ (n × ι)) : PhaseVec n ι :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, z))

private abbrev pvX {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ n := (WithLp.ofLp w).1

private abbrev pvY {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ n :=
  (WithLp.ofLp (WithLp.ofLp w).2).1

private abbrev pvZ {n ι : Type*} (w : PhaseVec n ι) : EuclideanSpace ℝ (n × ι) :=
  (WithLp.ofLp (WithLp.ofLp w).2).2

private lemma mkPhaseVec_sub {n ι : Type*} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ n)
    (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    mkPhaseVec (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) =
      mkPhaseVec x₁ y₁ z₁ - mkPhaseVec x₂ y₂ z₂ := by rfl

private lemma inner_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ n) (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    ⟪mkPhaseVec x₁ y₁ z₁, mkPhaseVec x₂ y₂ z₂⟫_ℝ =
      ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  change ⟪x₁, x₂⟫_ℝ + (⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ) = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ
  ring

private lemma norm_sq_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x y : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ (n × ι)) :
    ‖mkPhaseVec x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhaseVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma norm_pvX_le {n ι : Type*} [Fintype n] [Fintype ι] (w : PhaseVec n ι) :
    ‖pvX w‖ ≤ ‖w‖ := by
  have hsq : ‖pvX w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have heq : mkPhaseVec (pvX w) (pvY w) (pvZ w) = w := rfl
    rw [← heq, norm_sq_mkPhaseVec]
    linarith [sq_nonneg ‖pvY w‖, sq_nonneg ‖pvZ w‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma norm_pvY_le {n ι : Type*} [Fintype n] [Fintype ι] (w : PhaseVec n ι) :
    ‖pvY w‖ ≤ ‖w‖ := by
  have hsq : ‖pvY w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have heq : mkPhaseVec (pvX w) (pvY w) (pvZ w) = w := rfl
    rw [← heq, norm_sq_mkPhaseVec]
    linarith [sq_nonneg ‖pvX w‖, sq_nonneg ‖pvZ w‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma norm_pvZ_le {n ι : Type*} [Fintype n] [Fintype ι] (w : PhaseVec n ι) :
    ‖pvZ w‖ ≤ ‖w‖ := by
  have hsq : ‖pvZ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have heq : mkPhaseVec (pvX w) (pvY w) (pvZ w) = w := rfl
    rw [← heq, norm_sq_mkPhaseVec]
    linarith [sq_nonneg ‖pvX w‖, sq_nonneg ‖pvY w‖]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma memLp_mkPhaseVec {α n ι : Type*} [Fintype n] [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {X Y : α → EuclideanSpace ℝ n} {Z : α → EuclideanSpace ℝ (n × ι)}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    MemLp (fun p ↦ mkPhaseVec (X p) (Y p) (Z p)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun p ↦ mkPhaseVec (X p) (Y p) (Z p)) μ :=
    (WithLp.prod_continuous_toLp (p := 2) _ _).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk
        ((WithLp.prod_continuous_toLp (p := 2) _ _).comp_aestronglyMeasurable
          (hY.aestronglyMeasurable.prodMk hZ.aestronglyMeasurable)))
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hint : Integrable (fun p ↦ ‖X p‖ ^ 2 + ‖Y p‖ ^ 2 + ‖Z p‖ ^ 2) μ :=
    (((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).add
      ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY)).add
      ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ)
  exact hint.congr (.of_forall fun p ↦ (norm_sq_mkPhaseVec (X p) (Y p) (Z p)).symm)

/-- A coordinatewise strongly predictable `EuclideanSpace ℝ m`-valued process is measurable with
respect to the predictable σ-algebra `ℱ.predictable`. -/
theorem measurable_predictable_euclidean {Ω m : Type*} [Finite m]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hU : ∀ i : m, IsStronglyPredictable ℱ (fun t ω ↦ (U t ω).ofLp i)) :
    @Measurable (ℝ≥0 × Ω) (EuclideanSpace ℝ m) ℱ.predictable _ (Function.uncurry U) := by
  let _ := Fintype.ofFinite m
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (isStronglyPredictable_euclidean_iff.mpr hU).measurable

private lemma measurable_predictable_phaseVec {Ω ι n : Type*} [Finite ι] [Finite n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX : ∀ i : n, IsStronglyPredictable ℱ (fun t ω ↦ (X t ω).ofLp i))
    (hY : ∀ i : n, IsStronglyPredictable ℱ (fun t ω ↦ (Y t ω).ofLp i))
    (hZ : ∀ i : n, ∀ j : ι, IsStronglyPredictable ℱ (fun t ω ↦ (Z t ω).ofLp (i, j))) :
    @Measurable (ℝ≥0 × Ω) (PhaseVec n ι) ℱ.predictable _
      (Function.uncurry fun t ω ↦ mkPhaseVec (X t ω) (Y t ω) (Z t ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hx := measurable_predictable_euclidean hX
  have hy := measurable_predictable_euclidean hY
  have hz := measurable_predictable_euclidean (m := n × ι) (fun q ↦ hZ q.1 q.2)
  exact (WithLp.measurable_toLp 2 _).comp
    (hx.prodMk ((WithLp.measurable_toLp 2 _).comp (hy.prodMk hz)))

/-- Vector-valued Carathéodory strong measurability for maps `Ω → EuclideanSpace ℝ n`. -/
theorem stronglyMeasurable_caratheodory_euclidean {Ω n : Type*} [Finite n]
    {m : MeasurableSpace Ω}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {X : Ω → EuclideanSpace ℝ n}
    (hg_sm : ∀ x, StronglyMeasurable[m] (fun ω ↦ g ω x))
    (hg_cont : ∀ ω, Continuous (g ω))
    (hX_sm : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ g ω (X ω)) := by
  let _ := Fintype.ofFinite n
  refine stronglyMeasurable_euclidean_iff.mpr fun i ↦ ?_
  exact stronglyMeasurable_caratheodory_comp (S := Ω) (W := EuclideanSpace ℝ n)
    (F := fun ω x ↦ (g ω x).ofLp i)
    (fun x ↦ (EuclideanSpace.proj i).continuous.measurable.comp (hg_sm x).measurable)
    (fun ω ↦ (EuclideanSpace.proj i).continuous.comp (hg_cont ω))
    hX_sm.measurable

/-- Coordinatewise `L²` convergence in `eLpNorm` implies convergence of expected squared
Euclidean norms. -/
theorem integral_sq_tendsto_of_eLpNorm_tendsto {α m : Type*} [Fintype m]
    [MeasurableSpace α] {μ : Measure α}
    {U_seq : ℕ → α → EuclideanSpace ℝ m} {U_lim : α → EuclideanSpace ℝ m}
    (hU_lp : ∀ k, MemLp (U_seq k) 2 μ) (hLim_lp : MemLp U_lim 2 μ)
    (hcoord : ∀ i : m, Tendsto (fun k ↦ eLpNorm
      (fun p ↦ (U_seq k p).ofLp i - (U_lim p).ofLp i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ p, ‖U_seq k p - U_lim p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have heq (k : ℕ) : ∫ p, ‖U_seq k p - U_lim p‖ ^ 2 ∂μ =
      ∑ i : m, ∫ p, ((U_seq k p).ofLp i - (U_lim p).ofLp i) ^ 2 ∂μ := by
    have hint (i : m) : Integrable (fun p ↦ ((U_seq k p).ofLp i - (U_lim p).ofLp i) ^ 2) μ :=
      (((memLp_two_euclidean_iff.mp (hU_lp k)) i).sub
        ((memLp_two_euclidean_iff.mp hLim_lp) i)).integrable_sq
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖(U_seq k p).ofLp i - (U_lim p).ofLp i‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
  have hsq_i (i : m) :
      Tendsto (fun k ↦ ∫ p, ((U_seq k p).ofLp i - (U_lim p).ofLp i) ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq_i (k : ℕ) : ∫ p, ((U_seq k p).ofLp i - (U_lim p).ofLp i) ^ 2 ∂μ =
        (eLpNorm (fun p ↦ (U_seq k p).ofLp i - (U_lim p).ofLp i) 2 μ).toReal ^ 2 := by
      have hm : MemLp (fun p ↦ (U_seq k p).ofLp i - (U_lim p).ofLp i) 2 μ :=
        ((memLp_two_euclidean_iff.mp (hU_lp k)) i).sub ((memLp_two_euclidean_iff.mp hLim_lp) i)
      rw [eLpNorm_two_toReal_eq_sqrt hm, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [heq_i]
    have ht0 : Tendsto (fun k ↦
        (eLpNorm (fun p ↦ (U_seq k p).ofLp i - (U_lim p).ofLp i) 2 μ).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hcoord i)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht0.pow 2
  simp_rw [heq]
  simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hsq_i i

private lemma tendsto_integral_sq_phaseVec_of_coord {α n ι : Type*} [Fintype n] [Fintype ι]
    [MeasurableSpace α] {μ : Measure α}
    {X_seq Y_seq : ℕ → α → EuclideanSpace ℝ n} {Z_seq : ℕ → α → EuclideanSpace ℝ (n × ι)}
    {X_lim Y_lim : α → EuclideanSpace ℝ n} {Z_lim : α → EuclideanSpace ℝ (n × ι)}
    (hX_lp : ∀ k, MemLp (X_seq k) 2 μ) (hY_lp : ∀ k, MemLp (Y_seq k) 2 μ)
    (hZ_lp : ∀ k, MemLp (Z_seq k) 2 μ)
    (hX_lim : MemLp X_lim 2 μ) (hY_lim : MemLp Y_lim 2 μ) (hZ_lim : MemLp Z_lim 2 μ)
    (hX_t : ∀ i : n, Tendsto (fun k ↦ eLpNorm
      (fun p ↦ (X_seq k p).ofLp i - (X_lim p).ofLp i) 2 μ) atTop (𝓝 0))
    (hY_t : ∀ i : n, Tendsto (fun k ↦ eLpNorm
      (fun p ↦ (Y_seq k p).ofLp i - (Y_lim p).ofLp i) 2 μ) atTop (𝓝 0))
    (hZ_t : ∀ q : n × ι, Tendsto (fun k ↦ eLpNorm
      (fun p ↦ (Z_seq k p).ofLp q - (Z_lim p).ofLp q) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ p, ‖mkPhaseVec (X_seq k p) (Y_seq k p) (Z_seq k p) -
      mkPhaseVec (X_lim p) (Y_lim p) (Z_lim p)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have heq (k : ℕ) : ∫ p, ‖mkPhaseVec (X_seq k p) (Y_seq k p) (Z_seq k p) -
        mkPhaseVec (X_lim p) (Y_lim p) (Z_lim p)‖ ^ 2 ∂μ =
      (∫ p, ‖X_seq k p - X_lim p‖ ^ 2 ∂μ) + (∫ p, ‖Y_seq k p - Y_lim p‖ ^ 2 ∂μ) +
        (∫ p, ‖Z_seq k p - Z_lim p‖ ^ 2 ∂μ) := by
    have hix : Integrable (fun p ↦ ‖X_seq k p - X_lim p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm ((hX_lp k).sub hX_lim).aestronglyMeasurable).mp
        ((hX_lp k).sub hX_lim)
    have hiy : Integrable (fun p ↦ ‖Y_seq k p - Y_lim p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm ((hY_lp k).sub hY_lim).aestronglyMeasurable).mp
        ((hY_lp k).sub hY_lim)
    have hiz : Integrable (fun p ↦ ‖Z_seq k p - Z_lim p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm ((hZ_lp k).sub hZ_lim).aestronglyMeasurable).mp
        ((hZ_lp k).sub hZ_lim)
    have hxy : Integrable (fun p ↦ ‖X_seq k p - X_lim p‖ ^ 2 + ‖Y_seq k p - Y_lim p‖ ^ 2) μ :=
      hix.add hiy
    rw [← integral_add hix hiy, ← integral_add hxy hiz]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [← mkPhaseVec_sub]
    exact norm_sq_mkPhaseVec _ _ _
  simp_rw [heq]
  have h1 := integral_sq_tendsto_of_eLpNorm_tendsto hX_lp hX_lim hX_t
  have h2 := integral_sq_tendsto_of_eLpNorm_tendsto hY_lp hY_lim hY_t
  have h3 := integral_sq_tendsto_of_eLpNorm_tendsto hZ_lp hZ_lim hZ_t
  simpa only [add_zero] using (h1.add h2).add h3

/-- Two `L²(μ)` limits of the same sequence `u_seq` in squared-norm mean agree `μ`-a.e. -/
theorem ae_eq_of_tendsto_integral_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u_seq : ℕ → α → E} {u₁ u₂ : α → E}
    (hu₁_lp : MemLp u₁ 2 μ) (hu₂_lp : MemLp u₂ 2 μ) (hseq_lp : ∀ k, MemLp (u_seq k) 2 μ)
    (ht₁ : Tendsto (fun k ↦ ∫ p, ‖u_seq k p - u₁ p‖ ^ 2 ∂μ) atTop (𝓝 0))
    (ht₂ : Tendsto (fun k ↦ ∫ p, ‖u_seq k p - u₂ p‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    u₁ =ᵐ[μ] u₂ := by
  have h12_int : Integrable (fun p ↦ ‖u₁ p - u₂ p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hu₁_lp.sub hu₂_lp).aestronglyMeasurable).mp
      (hu₁_lp.sub hu₂_lp)
  have hle (k : ℕ) : ∫ p, ‖u₁ p - u₂ p‖ ^ 2 ∂μ ≤
      2 * (∫ p, ‖u_seq k p - u₁ p‖ ^ 2 ∂μ) + 2 * (∫ p, ‖u_seq k p - u₂ p‖ ^ 2 ∂μ) := by
    have hk1_int : Integrable (fun p ↦ ‖u_seq k p - u₁ p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm ((hseq_lp k).sub hu₁_lp).aestronglyMeasurable).mp
        ((hseq_lp k).sub hu₁_lp)
    have hk2_int : Integrable (fun p ↦ ‖u_seq k p - u₂ p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm ((hseq_lp k).sub hu₂_lp).aestronglyMeasurable).mp
        ((hseq_lp k).sub hu₂_lp)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hk1_int.const_mul 2) (hk2_int.const_mul 2)]
    refine integral_mono_ae h12_int ((hk1_int.const_mul 2).add (hk2_int.const_mul 2))
      (.of_forall fun p ↦ ?_)
    have htr : ‖u₁ p - u₂ p‖ ≤ ‖u_seq k p - u₁ p‖ + ‖u_seq k p - u₂ p‖ := by
      simpa only [norm_sub_rev (u_seq k p) (u₁ p)] using
        norm_sub_le_norm_sub_add_norm_sub (u₁ p) (u_seq k p) (u₂ p)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖u_seq k p - u₁ p‖ - ‖u_seq k p - u₂ p‖)]
  have hrhs : Tendsto (fun k ↦
      2 * (∫ p, ‖u_seq k p - u₁ p‖ ^ 2 ∂μ) + 2 * (∫ p, ‖u_seq k p - u₂ p‖ ^ 2 ∂μ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (ht₁.const_mul 2).add (ht₂.const_mul 2)
  have hzero : ∫ p, ‖u₁ p - u₂ p‖ ^ 2 ∂μ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs (.of_forall hle))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h12_int).mp hzero]
    with p hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))

/-- Geometric decay of successive squared `L²(μ)` differences implies `CauchySeq` in `Lp ℝ 2 μ`. -/
theorem cauchySeq_toLp_of_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ} (hu_lp : ∀ k, MemLp (u k) 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ k, ∫ p, (u (k + 1) p - u k p) ^ 2 ∂μ ≤ (C * (1 / 2 : ℝ) ^ k) ^ 2) :
    CauchySeq fun k ↦ (hu_lp k).toLp (u k) := by
  refine cauchySeq_of_le_geometric_two (C := 2 * C) fun k ↦ ?_
  have hdist : dist ((hu_lp k).toLp (u k)) ((hu_lp (k + 1)).toLp (u (k + 1))) =
      Real.sqrt (∫ p, (u (k + 1) p - u k p) ^ 2 ∂μ) := by
    rw [Lp.dist_edist, Lp.edist_toLp_toLp _ _ (hu_lp k) (hu_lp (k + 1)),
      eLpNorm_two_toReal_eq_sqrt ((hu_lp k).sub (hu_lp (k + 1)))]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change (u k p - u (k + 1) p) ^ 2 = (u (k + 1) p - u k p) ^ 2
    ring
  rw [hdist]
  calc Real.sqrt (∫ p, (u (k + 1) p - u k p) ^ 2 ∂μ)
      ≤ Real.sqrt ((C * (1 / 2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt (hle k)
    _ = C * (1 / 2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
    _ = 2 * C / 2 / 2 ^ k := by rw [one_div, inv_pow]; ring

/-- Joint `L²(P)` membership and Cauchy–Schwarz second-moment estimate for backward BSDE sums
`ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume`. -/
theorem memLp_and_integral_norm_sq_add_setIntegral_Ioc_le {Ω n : Type*} [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {ξ : Ω → EuclideanSpace ℝ n} (hξ : MemLp ξ 2 P)
    {h : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hh : ∀ i : n, BrownianIntegrable ℱ P (fun s ω ↦ (h s ω).ofLp i)) :
    MemLp (fun ω ↦ ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume) 2 P ∧
      ∫ ω, ‖ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ^ 2 ∂P ≤
        2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
          2 * (T : ℝ) * ∫ p, ‖h p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hh_lp : MemLp (Function.uncurry h) 2 μ := (forall_brownianIntegrable_ofLp_iff.mp hh).2 T
  have hh_sq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ‖h p.1 p.2‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh_lp.aestronglyMeasurable).mp hh_lp
  have hh_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ h s ω) (Set.Ioc 0 T) nnvolume := by
    have hcoord_ae (i : n) :
        ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (h s ω).ofLp i) (Set.Ioc 0 T) nnvolume := by
      filter_upwards [(hh i).locallyBrownianIntegrable.ae_integrableOn] with ω hω
      exact hω T
    filter_upwards [ae_all_iff.mpr hcoord_ae] with ω hω
    have hsm : AEStronglyMeasurable (fun s ↦ h s ω) (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hm_eval : AEMeasurable (fun s (i : n) ↦ (h s ω).ofLp i)
          (nnvolume.restrict (Set.Ioc 0 T)) :=
        AEMeasurable.of_eval fun i ↦ (hω i).aestronglyMeasurable.aemeasurable
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using
        (PiLp.continuous_toLp 2 fun _ : n ↦ ℝ).comp_aestronglyMeasurable
          hm_eval.aestronglyMeasurable
    have hdom : IntegrableOn (fun s ↦ ∑ i : n, |(h s ω).ofLp i|) (Set.Ioc 0 T) nnvolume :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hω i).norm
    refine Integrable.mono hdom hsm (.of_forall fun s ↦ ?_)
    have hle : ‖h s ω‖ ≤ ∑ i : n, |(h s ω).ofLp i| := by
      have hsq : ‖h s ω‖ ^ 2 ≤ (∑ i : n, |(h s ω).ofLp i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : n, ‖(h s ω).ofLp i‖ ^ 2
            = ∑ i : n, |(h s ω).ofLp i| ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
          _ ≤ (∑ i : n, |(h s ω).ofLp i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      simpa only [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hint_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc t T, h s ω ∂nnvolume) 2 P := by
    have heq_vec : (fun ω ↦ ∫ s in Set.Ioc t T, h s ω ∂nnvolume) =ᵐ[P]
        fun ω ↦ WithLp.toLp 2 fun i : n ↦ ∫ s in Set.Ioc t T, (h s ω).ofLp i ∂nnvolume := by
      filter_upwards [hh_int_ae] with ω hω
      ext i
      change (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ)
          (∫ s in Set.Ioc t T, h s ω ∂nnvolume) =
        ∫ s in Set.Ioc t T, (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ) (h s ω) ∂nnvolume
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).integral_comp_comm
        (hω.mono_set (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))).symm
    have hcoord_lp (i : n) :
        MemLp (fun ω ↦ ∫ s in Set.Ioc t T, (h s ω).ofLp i ∂nnvolume) 2 P := by
      have heq : (fun ω ↦ ∫ s in Set.Ioc t T, (h s ω).ofLp i ∂nnvolume) =ᵐ[P]
          fun ω ↦ (∫ s in Set.Ioc 0 T, (h s ω).ofLp i ∂nnvolume) -
            ∫ s in Set.Ioc 0 t, (h s ω).ofLp i ∂nnvolume := by
        filter_upwards [(hh i).locallyBrownianIntegrable.ae_integrableOn] with ω hω
        have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioc t T) :=
          Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
        have hsplit := setIntegral_union hdisj measurableSet_Ioc
          (hω t) ((hω T).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le ht] at hsplit
        linarith
      exact ((memLp_integral_Ioc_of_brownianIntegrable (hh i) T).sub
        (memLp_integral_Ioc_of_brownianIntegrable (hh i) t)).ae_eq heq.symm
    exact (memLp_two_euclidean_iff.mpr hcoord_lp).ae_eq heq_vec.symm
  have hsum_lp : MemLp (fun ω ↦ ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume) 2 P := hξ.add hint_lp
  refine ⟨hsum_lp, ?_⟩
  have hsq_sum_int : Integrable
      (fun ω ↦ ‖ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
  have hsq_ξ_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hξ.aestronglyMeasurable).mp hξ
  have hsq_h_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hh_sq_prod.integral_prod_right
  have hle_ae : ∀ᵐ ω ∂P, ‖ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ^ 2 ≤
      2 * ‖ξ ω‖ ^ 2 + 2 * (T : ℝ) * ∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume := by
    have hnorm_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ‖h p.1 p.2‖) μ :=
      (hh_lp.integrable one_le_two).norm
    filter_upwards [hh_int_ae, hh_sq_prod.prod_left_ae, hnorm_prod.prod_left_ae]
      with ω hωint hωsq hωnorm
    have hn1 : ‖∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ≤
        ∫ s in Set.Ioc 0 T, ‖h s ω‖ ∂nnvolume :=
      (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        (hωint.norm) (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)).eventuallySubset)
    have hcs : (∫ s in Set.Ioc 0 T, ‖h s ω‖ ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume := by
      have hm_abs : MemLp (fun s ↦ ‖h s ω‖) 2 (timeMeasure T) :=
        (memLp_two_iff_integrable_sq hωnorm.aestronglyMeasurable).mpr
          (by simpa only [Function.uncurry_apply_pair] using hωsq)
      have hsq := sq_setIntegral_Ioc_abs_le hm_abs
      simpa only [abs_of_nonneg (norm_nonneg _)] using hsq
    have hn2 : ‖∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume :=
      (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans hcs
    have htr : ‖ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ≤
        ‖ξ ω‖ + ‖∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ := norm_add_le _ _
    have htr2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖ξ ω‖ - ‖∫ s in Set.Ioc t T, h s ω ∂nnvolume‖)]
  calc ∫ ω, ‖ξ ω + ∫ s in Set.Ioc t T, h s ω ∂nnvolume‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖ξ ω‖ ^ 2 + 2 * (T : ℝ) * ∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae hsq_sum_int ((hsq_ξ_int.const_mul 2).add
          (hsq_h_int.const_mul (2 * (T : ℝ)))) hle_ae
    _ = 2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
          2 * (T : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 T, ‖h s ω‖ ^ 2 ∂nnvolume) ∂P := by
        rw [integral_add (hsq_ξ_int.const_mul 2) (hsq_h_int.const_mul (2 * (T : ℝ))),
          integral_const_mul, integral_const_mul]
    _ = 2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) + 2 * (T : ℝ) * ∫ p, ‖h p.1 p.2‖ ^ 2 ∂μ := by
        congr 2; rw [← timeMeasure_eq_nnvolume_restrict, integral_prod_symm _ hh_sq_prod]

private lemma lip_projections_of_A {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {T : ℝ≥0} {β₁ : ℝ}
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι,
      ‖mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')‖ ≤ β₁ * ‖w - w'‖) :
    (∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖b t ω w - b t ω w'‖ ≤ β₁ * ‖w - w'‖) ∧
    (∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖σ t ω w - σ t ω w'‖ ≤ β₁ * ‖w - w'‖) ∧
    (∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖f t ω w - f t ω w'‖ ≤ β₁ * ‖w - w'‖) := by
  refine ⟨fun t ht ω w w' ↦ ?_, fun t ht ω w w' ↦ ?_, fun t ht ω w w' ↦ ?_⟩
  · have h1 := norm_pvY_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
      mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
    rw [← mkPhaseVec_sub] at h1
    exact h1.trans (hA_lip t ht ω w w')
  · have h1 := norm_pvZ_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
      mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
    rw [← mkPhaseVec_sub] at h1
    exact h1.trans (hA_lip t ht ω w w')
  · have h1 := norm_pvX_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
      mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
    rw [← mkPhaseVec_sub] at h1
    change ‖-f t ω w - -f t ω w'‖ ≤ _ at h1
    rw [← norm_neg (-f t ω w - -f t ω w'),
      show -(-f t ω w - -f t ω w') = f t ω w - f t ω w' by abel] at h1
    exact h1.trans (hA_lip t ht ω w w')

/-- Coordinatewise `BrownianIntegrable` closure for stopped-at-`T` compositions with a coupled
Lipschitz triple `(b, σ, f)` evaluated along `BrownianIntegrable` processes `(X, Y, Z)`. -/
theorem brownianIntegrable_phaseVec_comp {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {β₁ : ℝ}
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))), ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤ β₁ * ‖w - w'‖)
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hY_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i))
    (hZ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) :
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp i
        else 0)) ∧
    (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp (i, j)
        else 0)) ∧
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦
      if t ≤ T then (f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))).ofLp i
        else 0)) := by
  let w : ℝ≥0 → Ω → PhaseVec n ι := fun t ω ↦ mkPhaseVec (X t ω) (Y t ω) (Z t ω)
  have hw_meas : @Measurable (ℝ≥0 × Ω) (PhaseVec n ι) ℱ.predictable _ (Function.uncurry w) :=
    measurable_predictable_phaseVec (fun i ↦ (hX_bi i).isStronglyPredictable)
      (fun i ↦ (hY_bi i).isStronglyPredictable)
      (fun i j ↦ (hZ_bi i j).isStronglyPredictable)
  have hw_lp : MemLp (fun p : ℝ≥0 × Ω ↦ w p.1 p.2) 2 ((timeMeasure T).prod P) :=
    memLp_mkPhaseVec ((forall_brownianIntegrable_ofLp_iff.mp hX_bi).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp hY_bi).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_bi q.1 q.2).2 T)
  obtain ⟨hb_lip, hσ_lip, hf_lip⟩ := lip_projections_of_A hA_lip
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact brownianIntegrable_caratheodory_comp hb_pred hb_lip hb_zero hw_meas hw_lp i
  · exact brownianIntegrable_caratheodory_comp (m := n × ι) (fun w' q ↦ hσ_pred w' q.1 q.2)
      hσ_lip (fun q ↦ hσ_zero q.1 q.2) hw_meas hw_lp (i, j)
  · exact brownianIntegrable_caratheodory_comp hf_pred hf_lip hf_zero hw_meas hw_lp i

end Helpers

/-! ### 2. Homotopy Continuation Invariant and Base Case (`α = 0`) -/

section ContinuationBase

/-- **Peng--Wu continuation invariant** at homotopy parameter `α : ℝ`: every arbitrary forcing
tuple `(φ, γ, ψ)` in `BrownianIntegrable` and `L²(ℱ T)` terminal perturbation `ξ` admits a
strong $L^2$ solution `(X, Y, Z)` (with `Z t ω = 0` for `t > T`) of the `α`-interpolated
monotone coupled FBSDE. -/
def HasMonotoneContinuation {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (s : ℝ)
    (b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι))
    (f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (a : Ω → EuclideanSpace ℝ n) (α : ℝ) : Prop :=
  ∀ (φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (ξ : Ω → EuclideanSpace ℝ n),
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i)) →
    (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j))) →
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i)) →
    StronglyMeasurable[ℱ T] ξ → MemLp ξ 2 P →
    ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
        (fun t ω ↦ if t ≤ T then (1 - α) • (s • Y t ω) +
          α • b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) + φ t ω else 0)
        (fun j t ω ↦ if t ≤ T then
          WithLp.toLp 2 (fun i ↦ ((1 - α) • (s • Z t ω) +
            α • σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) +
              ψ t ω).ofLp (i, j)) else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -((1 - α) • (-(s • X t ω)) +
          α • f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))) - γ t ω else 0)
        (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ ((1 - α) • (-(s • X T ω)) + α • g ω (X T ω)) + ξ ω) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z t ω = 0)

/-- Definitional unfolding of `HasMonotoneContinuation`. -/
theorem hasMonotoneContinuation_def {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (s : ℝ)
    (b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι))
    (f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (a : Ω → EuclideanSpace ℝ n) (α : ℝ) :
    HasMonotoneContinuation hB T s b σ f g a α =
      (∀ (φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
        (ξ : Ω → EuclideanSpace ℝ n),
        (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i)) →
        (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j))) →
        (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i)) →
        StronglyMeasurable[ℱ T] ξ → MemLp ξ 2 P →
        ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
          IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
            (fun t ω ↦ if t ≤ T then (1 - α) • (s • Y t ω) +
              α • b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) + φ t ω else 0)
            (fun j t ω ↦ if t ≤ T then
              WithLp.toLp 2 (fun i ↦ ((1 - α) • (s • Z t ω) +
                α • σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) +
                  ψ t ω).ofLp (i, j)) else 0) ∧
          IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
            (fun t ω ↦ if t ≤ T then -((1 - α) • (-(s • X t ω)) +
              α • f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))) - γ t ω else 0)
            (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
          (Y T =ᵐ[P] fun ω ↦ ((1 - α) • (-(s • X T ω)) + α • g ω (X T ω)) + ξ ω) ∧
          (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
          (∀ t ω, T < t → Z t ω = 0)) := by rfl

/-- Definitional `↔` characterization of `HasMonotoneContinuation`. -/
@[simp]
theorem hasMonotoneContinuation_iff {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (s : ℝ)
    (b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι))
    (f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (a : Ω → EuclideanSpace ℝ n) (α : ℝ) :
    HasMonotoneContinuation hB T s b σ f g a α ↔
      ∀ (φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
        (ξ : Ω → EuclideanSpace ℝ n),
        (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i)) →
        (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j))) →
        (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i)) →
        StronglyMeasurable[ℱ T] ξ → MemLp ξ 2 P →
        ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
          IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
            (fun t ω ↦ if t ≤ T then (1 - α) • (s • Y t ω) +
              α • b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) + φ t ω else 0)
            (fun j t ω ↦ if t ≤ T then
              WithLp.toLp 2 (fun i ↦ ((1 - α) • (s • Z t ω) +
                α • σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) +
                  ψ t ω).ofLp (i, j)) else 0) ∧
          IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
            (fun t ω ↦ if t ≤ T then -((1 - α) • (-(s • X t ω)) +
              α • f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω)))) - γ t ω else 0)
            (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) else 0) ∧
          (Y T =ᵐ[P] fun ω ↦ ((1 - α) • (-(s • X T ω)) + α • g ω (X T ω)) + ξ ω) ∧
          (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
          (∀ t ω, T < t → Z t ω = 0) := by rfl

/-- **Base step (`α = 0`) of the Peng--Wu continuation method**: `HasMonotoneContinuation` holds
at `α = 0` directly from `ProbabilityTheory.exists_affineMonotoneFBSDESolution`. -/
theorem hasMonotoneContinuation_zero {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι))
    (f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    {a : Ω → EuclideanSpace ℝ n} (ha_sm : StronglyMeasurable[ℱ 0] a) (ha_lp : MemLp a 2 P) :
    HasMonotoneContinuation hB T s b σ f g a 0 := by
  intro φ γ ψ ξ hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp
  obtain ⟨X, Y, Z, hX, hY, hYT, hZ, hZ_gt⟩ := exists_affineMonotoneFBSDESolution
    hB hc hmeas T hnat hs ha_sm ha_lp hφ_bi hγ_bi hψ_bi hξ_sm hξ_lp
  refine ⟨X, Y, Z, ?_, ?_, ?_, hZ, hZ_gt⟩
  · have hb_eq : (fun t ω ↦ if t ≤ T then s • Y t ω + φ t ω else 0) =
        fun t ω ↦ if t ≤ T then (1 - (0 : ℝ)) • (s • Y t ω) +
          (0 : ℝ) • b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + φ t ω else 0 := by
      ext t ω i; by_cases ht : t ≤ T <;> simp [ht]
    have hσ_eq : (fun j t ω ↦ if t ≤ T then
          s • WithLp.toLp 2 (fun i ↦ (Z t ω).ofLp (i, j)) +
            WithLp.toLp 2 (fun i ↦ (ψ t ω).ofLp (i, j)) else 0) =
        fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ ((1 - (0 : ℝ)) • (s • Z t ω) +
          (0 : ℝ) • σ t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + ψ t ω).ofLp (i, j)) else 0 := by
      ext j t ω i; by_cases ht : t ≤ T <;> simp [ht]
    rwa [← hb_eq, ← hσ_eq]
  · have hf_eq : (fun t ω ↦ if t ≤ T then s • X t ω - γ t ω else 0) =
        fun t ω ↦ if t ≤ T then -((1 - (0 : ℝ)) • (-(s • X t ω)) +
          (0 : ℝ) • f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω))) - γ t ω else 0 := by
      ext t ω i; by_cases ht : t ≤ T <;> simp [ht]
    rwa [← hf_eq]
  · simpa only [sub_zero, one_smul, zero_smul, add_zero] using hYT

end ContinuationBase

/-! ### 3. Picard Limit Extraction for Continuation Sequences -/

section PicardLimits

private lemma cauchySeq_coord_of_energy_le {Ω m : Type*} [Fintype m]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {U : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ m}
    (hU_bi : ∀ k, ∀ i : m, BrownianIntegrable ℱ P (fun t ω ↦ (U k t ω).ofLp i))
    {en : ℕ → ℝ} {C0 : ℝ} (hC0 : 0 ≤ C0) (hC0_sq : ∀ k, en k ≤ (C0 * (1 / 2 : ℝ) ^ k) ^ 2)
    (hle : ∀ k, ∫ p, ‖U (k + 1) p.1 p.2 - U k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤ en k)
    (i : m) :
    CauchySeq fun k ↦
      ((hU_bi k i).memLp_timeMeasure T).toLp (fun p : ℝ≥0 × Ω ↦ (U k p.1 p.2).ofLp i) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  refine cauchySeq_toLp_of_integral_sq_le _ hC0 fun k ↦ le_trans ?_ ((hle k).trans (hC0_sq k))
  have hU_lp (m' : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ U m' p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff.mp (hU_bi m')).2 T
  have hdiff_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖U (k + 1) p.1 p.2 - U k p.1 p.2‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm
      ((hU_lp (k + 1)).sub (hU_lp k)).aestronglyMeasurable).mp ((hU_lp (k + 1)).sub (hU_lp k))
  have hcoord_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ((U (k + 1) p.1 p.2).ofLp i - (U k p.1 p.2).ofLp i) ^ 2) μ :=
    (((hU_bi (k + 1) i).memLp_timeMeasure T).sub
      ((hU_bi k i).memLp_timeMeasure T)).integrable_sq
  refine integral_mono_ae hcoord_int hdiff_int (.of_forall fun p ↦ ?_)
  have h1 : ‖(U (k + 1) p.1 p.2 - U k p.1 p.2).ofLp i‖ ≤ ‖U (k + 1) p.1 p.2 - U k p.1 p.2‖ :=
    PiLp.norm_apply_le _ i
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h2
  exact h2

/-- Extract uniform `L²((timeMeasure T).prod P)` and terminal `L²(P)` limits from a 0-indexed
geometrically contracting FBSDE iteration sequence `(seqX, seqY, seqZ)`. -/
theorem exists_monotoneContinuation_picard_limits {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ≥0)
    {seqX seqY : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {seqZ : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqX k t ω).ofLp i))
    (hY_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqY k t ω).ofLp i))
    (hZ_bi : ∀ k, ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (seqZ k t ω).ofLp (i, j)))
    (hXT_sm : ∀ k, StronglyMeasurable[ℱ T] (seqX k T))
    (hXT_lp : ∀ k, MemLp (seqX k T) 2 P)
    (hcontr : ∀ k : ℕ,
      (∫ ω, ‖seqX (k + 2) T ω - seqX (k + 1) T ω‖ ^ 2 ∂P) +
        ∫ p : ℝ≥0 × Ω, (‖seqX (k + 2) p.1 p.2 - seqX (k + 1) p.1 p.2‖ ^ 2 +
          ‖seqY (k + 2) p.1 p.2 - seqY (k + 1) p.1 p.2‖ ^ 2 +
          ‖seqZ (k + 2) p.1 p.2 - seqZ (k + 1) p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) ≤
      (1 / 4 : ℝ) *
        ((∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
          ∫ p : ℝ≥0 × Ω, (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
            ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
            ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P))) :
    ∃ (X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n)
      (Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
      (XT_lim : Ω → EuclideanSpace ℝ n),
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X_raw t ω).ofLp i)) ∧
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y_raw t ω).ofLp i)) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z_lim t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z_lim t ω = 0) ∧
      StronglyMeasurable[ℱ T] XT_lim ∧ MemLp XT_lim 2 P ∧
      Tendsto (fun k ↦ ∫ p, ‖WithLp.toLp 2 (seqX k p.1 p.2,
          WithLp.toLp 2 (seqY k p.1 p.2, seqZ k p.1 p.2)) -
        WithLp.toLp 2 (X_raw p.1 p.2, WithLp.toLp 2 (Y_raw p.1 p.2, Z_lim p.1 p.2))‖ ^ 2
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖seqX k T ω - XT_lim ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  let en (k : ℕ) : ℝ :=
    (∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
      ∫ p : ℝ≥0 × Ω, (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
        ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
        ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ
  have hen_geom (k : ℕ) : en k ≤ (1 / 4 : ℝ) ^ k * en 0 := by
    induction k with
    | zero => simp
    | succ m ih =>
      calc en (m + 1) ≤ (1 / 4 : ℝ) * en m := hcontr m
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * en 0) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 4 : ℝ) ^ (m + 1) * en 0 := by ring
  let C0 : ℝ := Real.sqrt (en 0)
  have hC0 : 0 ≤ C0 := Real.sqrt_nonneg _
  have hC0_sq (k : ℕ) : en k ≤ (C0 * (1 / 2 : ℝ) ^ k) ^ 2 := by
    have he0 : 0 ≤ en 0 :=
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
    have hpow : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc en k ≤ (1 / 4 : ℝ) ^ k * en 0 := hen_geom k
      _ = ((1 / 2 : ℝ) ^ k) ^ 2 * (Real.sqrt (en 0)) ^ 2 := by rw [hpow, Real.sq_sqrt he0]
      _ = (C0 * (1 / 2 : ℝ) ^ k) ^ 2 := by ring
  have hst_int (k : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
        ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
        ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) μ := by
    have hx_d := ((forall_brownianIntegrable_ofLp_iff.mp (hX_bi (k + 1))).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp (hX_bi k)).2 T)
    have hy_d := ((forall_brownianIntegrable_ofLp_iff.mp (hY_bi (k + 1))).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp (hY_bi k)).2 T)
    have hz_d := ((forall_brownianIntegrable_ofLp_iff.mp
      fun q : n × ι ↦ hZ_bi (k + 1) q.1 q.2).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_bi k q.1 q.2).2 T)
    exact (((memLp_two_iff_integrable_sq_norm hx_d.aestronglyMeasurable).mp hx_d).add
      ((memLp_two_iff_integrable_sq_norm hy_d.aestronglyMeasurable).mp hy_d)).add
      ((memLp_two_iff_integrable_sq_norm hz_d.aestronglyMeasurable).mp hz_d)
  have hXT_cauchy : ∀ i : n, CauchySeq fun k ↦
      ((memLp_two_euclidean_iff.mp (hXT_lp k)) i).toLp (fun ω ↦ (seqX k T ω).ofLp i) := fun i ↦ by
    refine cauchySeq_toLp_of_integral_sq_le _ hC0 fun k ↦ le_trans ?_ (hC0_sq k)
    refine le_trans ?_ (le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity))
    have hdiff_int : Integrable (fun ω ↦ ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        ((hXT_lp (k + 1)).sub (hXT_lp k)).aestronglyMeasurable).mp ((hXT_lp (k + 1)).sub (hXT_lp k))
    have hcoord_int : Integrable (fun ω ↦
        ((seqX (k + 1) T ω).ofLp i - (seqX k T ω).ofLp i) ^ 2) P :=
      (((memLp_two_euclidean_iff.mp (hXT_lp (k + 1))) i).sub
        ((memLp_two_euclidean_iff.mp (hXT_lp k)) i)).integrable_sq
    refine integral_mono_ae hcoord_int hdiff_int (.of_forall fun ω ↦ ?_)
    have h1 : ‖(seqX (k + 1) T ω - seqX k T ω).ofLp i‖ ≤ ‖seqX (k + 1) T ω - seqX k T ω‖ :=
      PiLp.norm_apply_le _ i
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at h2
    exact h2
  obtain ⟨XT_lim, hXT_sm', hXT_lp', hXT_tend⟩ :=
    exists_stronglyMeasurable_vec_ae_eq_of_tendsto_eLpNorm hXT_sm hXT_lp hXT_cauchy
  have hX_cauchy := cauchySeq_coord_of_energy_le hX_bi hC0 hC0_sq fun k ↦ by
    refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))
    have hx_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (((forall_brownianIntegrable_ofLp_iff.mp
        (hX_bi (k + 1))).2 T).sub ((forall_brownianIntegrable_ofLp_iff.mp
        (hX_bi k)).2 T)).aestronglyMeasurable).mp (((forall_brownianIntegrable_ofLp_iff.mp
        (hX_bi (k + 1))).2 T).sub ((forall_brownianIntegrable_ofLp_iff.mp (hX_bi k)).2 T))
    refine integral_mono_ae hx_int (hst_int k) (.of_forall fun p ↦ ?_)
    linarith [sq_nonneg ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖,
      sq_nonneg ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖]
  have hY_cauchy := cauchySeq_coord_of_energy_le hY_bi hC0 hC0_sq fun k ↦ by
    refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))
    have hy_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (((forall_brownianIntegrable_ofLp_iff.mp
        (hY_bi (k + 1))).2 T).sub ((forall_brownianIntegrable_ofLp_iff.mp
        (hY_bi k)).2 T)).aestronglyMeasurable).mp (((forall_brownianIntegrable_ofLp_iff.mp
        (hY_bi (k + 1))).2 T).sub ((forall_brownianIntegrable_ofLp_iff.mp (hY_bi k)).2 T))
    refine integral_mono_ae hy_int (hst_int k) (.of_forall fun p ↦ ?_)
    linarith [sq_nonneg ‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖,
      sq_nonneg ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖]
  have hZ_cauchy := cauchySeq_coord_of_energy_le (fun k (q : n × ι) ↦ hZ_bi k q.1 q.2)
    hC0 hC0_sq fun k ↦ by
      refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))
      have hz_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (((forall_brownianIntegrable_ofLp_iff.mp
          fun q : n × ι ↦ hZ_bi (k + 1) q.1 q.2).2 T).sub ((forall_brownianIntegrable_ofLp_iff.mp
          fun q : n × ι ↦ hZ_bi k q.1 q.2).2 T)).aestronglyMeasurable).mp
          (((forall_brownianIntegrable_ofLp_iff.mp
            fun q : n × ι ↦ hZ_bi (k + 1) q.1 q.2).2 T).sub
            ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_bi k q.1 q.2).2 T))
      refine integral_mono_ae hz_int (hst_int k) (.of_forall fun p ↦ ?_)
      linarith [sq_nonneg ‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖,
        sq_nonneg ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖]
  obtain ⟨X_raw, hX_raw_bi, _, hX_raw_tend⟩ :=
    exists_brownianIntegrable_vec_ae_eq_of_tendsto_eLpNorm hX_bi hX_cauchy
  obtain ⟨Y_raw, hY_raw_bi, _, hY_raw_tend⟩ :=
    exists_brownianIntegrable_vec_ae_eq_of_tendsto_eLpNorm hY_bi hY_cauchy
  obtain ⟨Z_lim, hZ_lim_bi, hZ_lim_gt, hZ_lim_tend⟩ :=
    exists_brownianIntegrable_vec_ae_eq_of_tendsto_eLpNorm
      (fun k q ↦ hZ_bi k q.1 q.2) hZ_cauchy
  refine ⟨X_raw, Y_raw, Z_lim, XT_lim, hX_raw_bi, hY_raw_bi,
    fun i j ↦ hZ_lim_bi (i, j), hZ_lim_gt, hXT_sm', hXT_lp', ?_, ?_⟩
  · exact tendsto_integral_sq_phaseVec_of_coord
      (fun k ↦ (forall_brownianIntegrable_ofLp_iff.mp (hX_bi k)).2 T)
      (fun k ↦ (forall_brownianIntegrable_ofLp_iff.mp (hY_bi k)).2 T)
      (fun k ↦ (forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_bi k q.1 q.2).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp hX_raw_bi).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp hY_raw_bi).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_lim_bi q).2 T)
      hX_raw_tend hY_raw_tend hZ_lim_tend
  · have heq (k : ℕ) : ∫ ω, ‖seqX k T ω - XT_lim ω‖ ^ 2 ∂P =
        (eLpNorm (seqX k T - XT_lim) 2 P).toReal ^ 2 := by
      have hm : MemLp (fun ω ↦ ‖seqX k T ω - XT_lim ω‖) 2 P := ((hXT_lp k).sub hXT_lp').norm
      have he1 : eLpNorm (seqX k T - XT_lim) 2 P =
          eLpNorm (fun ω ↦ ‖seqX k T ω - XT_lim ω‖) 2 P :=
        eLpNorm_congr_norm_ae ((hXT_lp k).sub hXT_lp').aestronglyMeasurable
          hm.aestronglyMeasurable (.of_forall fun ω ↦ (norm_norm _).symm)
      rw [he1, eLpNorm_two_toReal_eq_sqrt hm, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [heq]
    have ht0 : Tendsto (fun k ↦ (eLpNorm (seqX k T - XT_lim) 2 P).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hXT_tend
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht0.pow 2

end PicardLimits

end ProbabilityTheory

end

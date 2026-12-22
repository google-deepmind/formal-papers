module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEIteration
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Contraction and Residual Estimates for Monotone FBSDE Continuation

This module establishes the homotopy monotonicity interpolation, next-forcing `BrownianIntegrable`
regularity, uniform $1/4$-energy contraction of Picard iterates, and $L^2$ residual vanishing for
the Peng--Wu continuation method on coupled Lipschitz monotone FBSDEs under both monotonicity signs
`s = 1` and `s = -1`.

## Main declarations

* `ProbabilityTheory.monotoneContinuationCoeff_mono`: preservation of strong monotonicity with
  constant `min 1 β₂` under the $\alpha$-interpolation `(1 - α) • (± s • ·) + α • A`.
* `ProbabilityTheory.monotoneContinuationForcing_regularity`: `BrownianIntegrable` and `L²(ℱ T)`
  closure of the single-step $\delta$-forcing updates.
* `ProbabilityTheory.monotoneContinuation_energy_contraction`: uniform $1/4$-factor contraction of
  successive continuation iterates for `0 ≤ δ ≤ min 1 β₂ / (2 * (β₁ + 1))`.
* `ProbabilityTheory.monotoneContinuation_residual_tendsto_zero`: $L^2(\mu_T)$ and $L^2(\mathbb{P})$
  vanishing of the drift, diffusion, and terminal residuals along convergent continuation iterates.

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

/-! ### 1. Phase-Space and Algebraic Contraction Helpers -/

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

private abbrev colVec {n ι : Type*} (z : EuclideanSpace ℝ (n × ι)) (j : ι) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i : n ↦ z.ofLp (i, j)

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

private lemma norm_sq_colVec_sum {n ι : Type*} [Fintype n] [Fintype ι]
    (z : EuclideanSpace ℝ (n × ι)) :
    ∑ j : ι, ‖colVec z j‖ ^ 2 = ‖z‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type_right]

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

private lemma memLp_lipschitz_comp {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {g : α → E → F} {X : α → E} {L : ℝ}
    (hsm : AEStronglyMeasurable (fun ω ↦ g ω (X ω)) μ)
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 μ) (hX_lp : MemLp X 2 μ)
    (hg_lip : ∀ ω x x', ‖g ω x - g ω x'‖ ≤ L * ‖x - x'‖) :
    MemLp (fun ω ↦ g ω (X ω)) 2 μ := by
  refine (hg_zero.norm.add (hX_lp.norm.const_mul (max L 0))).mono hsm (.of_forall fun ω ↦ ?_)
  have h1 : ‖g ω (X ω)‖ ≤ ‖g ω 0‖ + max L 0 * ‖X ω‖ := by
    have htr := norm_le_norm_sub_add (g ω (X ω)) (g ω 0)
    have hl := hg_lip ω (X ω) 0
    rw [sub_zero] at hl
    have hm : L * ‖X ω‖ ≤ max L 0 * ‖X ω‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith
  rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  exact h1

private lemma norm_sub_combo_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] {u₁ u₂ u₃ u₄ : E} {w₁ w₀ : F} {α δ L : ℝ}
    (h1mα : |1 - α| ≤ 1) (hα : |α| ≤ 1) (hδ : |δ| ≤ 1)
    (h1 : ‖u₁‖ ≤ ‖w₁‖) (h2 : ‖u₂‖ ≤ L * ‖w₁‖)
    (h3 : ‖u₃‖ ≤ L * ‖w₀‖) (h4 : ‖u₄‖ ≤ ‖w₀‖) :
    ‖(1 - α) • u₁ + α • u₂ + δ • u₃ - δ • u₄‖ ≤ (L + 1) * ‖w₁‖ + (L + 1) * ‖w₀‖ := by
  have hu1 : ‖(1 - α) • u₁‖ ≤ ‖w₁‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1mα).trans h1
  have hu2 : ‖α • u₂‖ ≤ L * ‖w₁‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans h2
  have hu3 : ‖δ • u₃‖ ≤ L * ‖w₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ).trans h3
  have hu4 : ‖δ • u₄‖ ≤ ‖w₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ).trans h4
  have ht1 := norm_sub_le ((1 - α) • u₁ + α • u₂ + δ • u₃) (δ • u₄)
  have ht2 := norm_add_le ((1 - α) • u₁ + α • u₂) (δ • u₃)
  have ht3 := norm_add_le ((1 - α) • u₁) (α • u₂)
  linarith

private lemma tendsto_integral_sq_of_le_add {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D : ℕ → α → E} {W : ℕ → α → F} {C : ℝ}
    (hD_lp : ∀ k, MemLp (D k) 2 μ) (hW_lp : ∀ k, MemLp (W k) 2 μ)
    (hD_pw : ∀ k, ∀ᵐ p ∂μ, ‖D k p‖ ≤ C * ‖W (k + 1) p‖ + C * ‖W k p‖)
    (hW_tend : Tendsto (fun k ↦ ∫ p, ‖W k p‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ p, ‖D k p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hle (k : ℕ) : ∫ p, ‖D k p‖ ^ 2 ∂μ ≤
      2 * C ^ 2 * (∫ p, ‖W (k + 1) p‖ ^ 2 ∂μ) + 2 * C ^ 2 * (∫ p, ‖W k p‖ ^ 2 ∂μ) := by
    have hintL : Integrable (fun p ↦ ‖D k p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hD_lp k).aestronglyMeasurable).mp (hD_lp k)
    have hintR1 : Integrable (fun p ↦ ‖W (k + 1) p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hW_lp (k + 1)).aestronglyMeasurable).mp (hW_lp (k + 1))
    have hintR0 : Integrable (fun p ↦ ‖W k p‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hW_lp k).aestronglyMeasurable).mp (hW_lp k)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hintR1.const_mul _) (hintR0.const_mul _)]
    refine integral_mono_ae hintL ((hintR1.const_mul _).add (hintR0.const_mul _)) ?_
    filter_upwards [hD_pw k] with p hp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    nlinarith [sq_nonneg (C * ‖W (k + 1) p‖ - C * ‖W k p‖)]
  have hrhs : Tendsto (fun k ↦ 2 * C ^ 2 * (∫ p, ‖W (k + 1) p‖ ^ 2 ∂μ) +
      2 * C ^ 2 * (∫ p, ‖W k p‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      ((hW_tend.comp (tendsto_add_atTop_nat 1)).const_mul _).add (hW_tend.const_mul _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle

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

private abbrev bCont {Ω ι n : Type*} (s α : ℝ)
    (b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) :
    ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n :=
  fun t ω w ↦ (1 - α) • (s • pvY w) + α • b t ω w

private abbrev σCont {Ω ι n : Type*} (s α : ℝ)
    (σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)) :
    ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι) :=
  fun t ω w ↦ (1 - α) • (s • pvZ w) + α • σ t ω w

private abbrev fCont {Ω ι n : Type*} (s α : ℝ)
    (f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) :
    ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n :=
  fun t ω w ↦ (1 - α) • (-(s • pvX w)) + α • f t ω w

private abbrev gCont {Ω n : Type*} (s α : ℝ)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun ω x ↦ (1 - α) • (-(s • x)) + α • g ω x

private abbrev nextPhi {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (φ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ if t ≤ T then
    δ • (b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) - s • Y t ω) + φ t ω else 0

private abbrev nextPsi {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι))
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι) :=
  fun t ω ↦ if t ≤ T then
    δ • (σ t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) - s • Z t ω) + ψ t ω else 0

private abbrev nextGam {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (γ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ if t ≤ T then
    δ • (f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + s • X t ω) + γ t ω else 0

private abbrev nextXi {Ω n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (ξ : Ω → EuclideanSpace ℝ n)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    Ω → EuclideanSpace ℝ n :=
  fun ω ↦ δ • (g ω (X T ω) + s • X T ω) + ξ ω

end Helpers

/-! ### 2. Homotopy Monotonicity and Forcing Regularity -/

section MonotonicityAndRegularity

/-- Strong monotonicity with constant `min 1 β₂` is preserved along the Peng--Wu homotopy
interpolation `(1 - α) • (± s • ·) + α • A` for every `α ∈ [0, 1]` and `s ∈ {1, -1}`. -/
theorem monotoneContinuationCoeff_mono {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {T : ℝ≥0} {s β₂ α : ℝ} (hs : s = 1 ∨ s = -1) (_hβ₂ : 0 < β₂) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ) :
    (∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      min 1 β₂ * ‖w - w'‖ ^ 2 ≤
        s * ⟪WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w).1)) + α • f t ω w),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).1) + α • b t ω w,
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).2) + α • σ t ω w)) -
          WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w').1)) + α • f t ω w'),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).1) + α • b t ω w',
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).2) + α • σ t ω w')),
          w - w'⟫_ℝ) ∧
    (∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      min 1 β₂ * ‖x - x'‖ ^ 2 ≤
        -s * ⟪((1 - α) • (-(s • x)) + α • g ω x) -
          ((1 - α) • (-(s • x')) + α • g ω x'), x - x'⟫_ℝ) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  constructor
  · intro t ht ω w w'
    have hA_eq (u : PhaseVec n ι) :
        mkPhaseVec (-fCont s α f t ω u) (bCont s α b t ω u) (σCont s α σ t ω u) =
          (1 - α) • (s • u) + α • mkPhaseVec (-f t ω u) (b t ω u) (σ t ω u) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
      · ext i
        simp only [fCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
          PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · ext i
        simp only [bCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
          Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · ext q
        simp only [σCont, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.snd_add, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change min 1 β₂ * ‖w - w'‖ ^ 2 ≤
      s * ⟪mkPhaseVec (-fCont s α f t ω w) (bCont s α b t ω w) (σCont s α σ t ω w) -
        mkPhaseVec (-fCont s α f t ω w') (bCont s α b t ω w') (σCont s α σ t ω w'),
        w - w'⟫_ℝ
    rw [hA_eq w, hA_eq w',
      show ((1 - α) • (s • w) + α • mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w)) -
        ((1 - α) • (s • w') + α • mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')) =
        (1 - α) • (s • (w - w')) + α • (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
          mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')) by
        simp only [smul_sub]; abel,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_add]
    have hlin : s * ((1 - α) * (s * ‖w - w'‖ ^ 2)) = (1 - α) * ‖w - w'‖ ^ 2 := by
      calc s * ((1 - α) * (s * ‖w - w'‖ ^ 2)) = (1 - α) * ((s * s) * ‖w - w'‖ ^ 2) := by ring
        _ = (1 - α) * ‖w - w'‖ ^ 2 := by rw [hs2, one_mul]
    rw [hlin, mul_left_comm s α]
    have h1 : (1 - α) * min 1 β₂ * ‖w - w'‖ ^ 2 ≤ (1 - α) * ‖w - w'‖ ^ 2 := by
      calc (1 - α) * min 1 β₂ * ‖w - w'‖ ^ 2
          = ((1 - α) * ‖w - w'‖ ^ 2) * min 1 β₂ := by ring
        _ ≤ ((1 - α) * ‖w - w'‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (1 - α) * ‖w - w'‖ ^ 2 := mul_one _
    have h2 : α * min 1 β₂ * ‖w - w'‖ ^ 2 ≤
        α * (s * ⟪mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
          mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'), w - w'⟫_ℝ) := by
      have hm := hA_mono t ht ω w w'
      have hb : min 1 β₂ * ‖w - w'‖ ^ 2 ≤ β₂ * ‖w - w'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb.trans hm) hα0
    linarith
  · intro ω x x'
    have hdiff : gCont s α g ω x - gCont s α g ω x' =
        (1 - α) • (-(s • (x - x'))) + α • (g ω x - g ω x') := by
      simp only [gCont, smul_sub, smul_neg]; abel
    change min 1 β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪gCont s α g ω x - gCont s α g ω x', x - x'⟫_ℝ
    rw [hdiff, inner_add_left, real_inner_smul_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_add]
    have hlin : -s * ((1 - α) * -(s * ‖x - x'‖ ^ 2)) = (1 - α) * ‖x - x'‖ ^ 2 := by
      calc -s * ((1 - α) * -(s * ‖x - x'‖ ^ 2)) = (1 - α) * ((s * s) * ‖x - x'‖ ^ 2) := by ring
        _ = (1 - α) * ‖x - x'‖ ^ 2 := by rw [hs2, one_mul]
    rw [hlin, mul_left_comm (-s) α]
    have h1 : (1 - α) * min 1 β₂ * ‖x - x'‖ ^ 2 ≤ (1 - α) * ‖x - x'‖ ^ 2 := by
      calc (1 - α) * min 1 β₂ * ‖x - x'‖ ^ 2
          = ((1 - α) * ‖x - x'‖ ^ 2) * min 1 β₂ := by ring
        _ ≤ ((1 - α) * ‖x - x'‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (1 - α) * ‖x - x'‖ ^ 2 := mul_one _
    have h2 : α * min 1 β₂ * ‖x - x'‖ ^ 2 ≤ α * (-s * ⟪g ω x - g ω x', x - x'⟫_ℝ) := by
      have hm := hg_mono ω x x'
      have hb : min 1 β₂ * ‖x - x'‖ ^ 2 ≤ β₂ * ‖x - x'‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb.trans hm) hα0
    linarith

/-- Single-step $\delta$-forcing regularity: whenever `(X, Y, Z)` is coordinatewise
`BrownianIntegrable` with `X T ∈ L²(ℱ T)`, the updated forcing terms for the next Picard
continuation iterate are coordinatewise `BrownianIntegrable` and `L²(ℱ T)`. -/
theorem monotoneContinuationForcing_regularity {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {s β₁ δ : ℝ}
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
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
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {ξ : Ω → EuclideanSpace ℝ n}
    (hφ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hψ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    (hγ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i))
    (hY_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i))
    (hZ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)))
    (hXT_sm : StronglyMeasurable[ℱ T] (X T)) (hXT_lp : MemLp (X T) 2 P) :
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (b t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) - s • Y t ω) + φ t ω
      else 0).ofLp i)) ∧
    (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (σ t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) - s • Z t ω) + ψ t ω
      else 0).ofLp (i, j))) ∧
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (f t ω (WithLp.toLp 2 (X t ω, WithLp.toLp 2 (Y t ω, Z t ω))) + s • X t ω) + γ t ω
      else 0).ofLp i)) ∧
    StronglyMeasurable[ℱ T] (fun ω ↦ δ • (g ω (X T ω) + s • X T ω) + ξ ω) ∧
    MemLp (fun ω ↦ δ • (g ω (X T ω) + s • X T ω) + ξ ω) 2 P := by
  obtain ⟨hb_c, hσ_c, hf_c⟩ := brownianIntegrable_phaseVec_comp hb_pred hσ_pred hf_pred hA_lip
    hb_zero hσ_zero hf_zero hX_bi hY_bi hZ_bi
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have heq : (fun t ω ↦ (nextPhi T s δ b φ X Y Z t ω).ofLp i) = fun t ω ↦
        δ * ((if t ≤ T then (b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω))).ofLp i else 0) -
          s * (if t ≤ T then (Y t ω).ofLp i else 0)) +
          (if t ≤ T then (φ t ω).ofLp i else 0) := by
      ext t ω; dsimp only [nextPhi]
      by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · simp [ht]
    rw [heq]
    exact (((hb_c i).sub (((hY_bi i).ite_le_const T).const_mul s)).const_mul δ).add
      ((hφ_bi i).ite_le_const T)
  · have heq : (fun t ω ↦ (nextPsi T s δ σ ψ X Y Z t ω).ofLp (i, j)) = fun t ω ↦
        δ * ((if t ≤ T then (σ t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω))).ofLp (i, j)
            else 0) - s * (if t ≤ T then (Z t ω).ofLp (i, j) else 0)) +
          (if t ≤ T then (ψ t ω).ofLp (i, j) else 0) := by
      ext t ω; dsimp only [nextPsi]
      by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · simp [ht]
    rw [heq]
    exact (((hσ_c i j).sub (((hZ_bi i j).ite_le_const T).const_mul s)).const_mul δ).add
      ((hψ_bi i j).ite_le_const T)
  · have heq : (fun t ω ↦ (nextGam T s δ f γ X Y Z t ω).ofLp i) = fun t ω ↦
        δ * ((if t ≤ T then (f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω))).ofLp i else 0) +
          s * (if t ≤ T then (X t ω).ofLp i else 0)) +
          (if t ≤ T then (γ t ω).ofLp i else 0) := by
      ext t ω; dsimp only [nextGam]
      by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · simp [ht]
    rw [heq]
    exact (((hf_c i).add (((hX_bi i).ite_le_const T).const_mul s)).const_mul δ).add
      ((hγ_bi i).ite_le_const T)
  · exact (((stronglyMeasurable_caratheodory_euclidean hg_sm hg_cont hXT_sm).add
      (hXT_sm.const_smul s)).const_smul δ).add hξ_sm
  · have hg_lp : MemLp (fun ω ↦ g ω (X T ω)) 2 P :=
      memLp_lipschitz_comp ((stronglyMeasurable_caratheodory_euclidean hg_sm hg_cont
        hXT_sm).mono (ℱ.le T)).aestronglyMeasurable hg_zero hXT_lp hg_lip
    exact ((hg_lp.add (hXT_lp.const_smul s)).const_smul δ).add hξ_lp

end MonotonicityAndRegularity

/-! ### 3. Energy Contraction and Residual Vanishing -/

section ContractionAndResiduals

/-- **Uniform $1/4$-energy contraction** of the Peng--Wu Picard continuation sequence whenever
`0 ≤ δ ≤ min 1 β₂ / (2 * (β₁ + 1))`. -/
theorem monotoneContinuation_energy_contraction {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {s α δ β₁ β₂ : ℝ} (hs : s = 1 ∨ s = -1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ min 1 β₂ / (2 * (β₁ + 1)))
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hAα_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      min 1 β₂ * ‖w - w'‖ ^ 2 ≤
        s * ⟪WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w).1)) + α • f t ω w),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).1) + α • b t ω w,
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w).2).2) + α • σ t ω w)) -
          WithLp.toLp 2 (
            -((1 - α) • (-(s • (WithLp.ofLp w').1)) + α • f t ω w'),
            WithLp.toLp 2 (
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).1) + α • b t ω w',
              (1 - α) • (s • (WithLp.ofLp (WithLp.ofLp w').2).2) + α • σ t ω w')),
          w - w'⟫_ℝ)
    (hgα_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      min 1 β₂ * ‖x - x'‖ ^ 2 ≤
        -s * ⟪((1 - α) • (-(s • x)) + α • g ω x) -
          ((1 - α) • (-(s • x')) + α • g ω x'), x - x'⟫_ℝ)
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤ β₁ * ‖w - w'‖)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    {a : Ω → EuclideanSpace ℝ n} {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {ξ : Ω → EuclideanSpace ℝ n}
    {seqX seqY : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {seqZ : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqX k t ω).ofLp i))
    (hY_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqY k t ω).ofLp i))
    (hZ_bi : ∀ k, ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (seqZ k t ω).ofLp (i, j)))
    (hXT_lp : ∀ k, MemLp (seqX k T) 2 P)
    (hX_ito : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqX (k + 1)) a
      (fun t ω ↦ if t ≤ T then (1 - α) • (s • seqY (k + 1) t ω) + α • b t ω (WithLp.toLp 2
        (seqX (k + 1) t ω, WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (b t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqY k t ω) + φ t ω else 0) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ ((1 - α) • (s • seqZ (k + 1) t ω) +
        α • σ t ω (WithLp.toLp 2 (seqX (k + 1) t ω,
          WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (σ t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqZ k t ω) + ψ t ω else 0)).ofLp (i, j))
        else 0))
    (hY_ito : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqY (k + 1)) (seqY (k + 1) 0)
      (fun t ω ↦ if t ≤ T then -((1 - α) • (-(s • seqX (k + 1) t ω)) + α • f t ω (WithLp.toLp 2
        (seqX (k + 1) t ω, WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω)))) -
        (if t ≤ T then δ • (f t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) + s • seqX k t ω) + γ t ω else 0) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (seqZ (k + 1) t ω).ofLp (i, j)) else 0))
    (hYT : ∀ k, seqY (k + 1) T =ᵐ[P] fun ω ↦
      ((1 - α) • (-(s • seqX (k + 1) T ω)) + α • g ω (seqX (k + 1) T ω)) +
      (δ • (g ω (seqX k T ω) + s • seqX k T ω) + ξ ω))
    (hphi_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (b t ω (WithLp.toLp 2 (seqX k t ω, WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) -
        s • seqY k t ω) + φ t ω else 0).ofLp i))
    (hpsi_bi : ∀ k, ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (σ t ω (WithLp.toLp 2 (seqX k t ω, WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) -
        s • seqZ k t ω) + ψ t ω else 0).ofLp (i, j)))
    (hgam_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      δ • (f t ω (WithLp.toLp 2 (seqX k t ω, WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) +
        s • seqX k t ω) + γ t ω else 0).ofLp i))
    (hxi_lp : ∀ k, MemLp (fun ω ↦ δ • (g ω (seqX k T ω) + s • seqX k T ω) + ξ ω) 2 P)
    (k : ℕ) :
    (∫ ω, ‖seqX (k + 2) T ω - seqX (k + 1) T ω‖ ^ 2 ∂P) +
      ∫ p : ℝ≥0 × Ω,
        (‖seqX (k + 2) p.1 p.2 - seqX (k + 1) p.1 p.2‖ ^ 2 +
          ‖seqY (k + 2) p.1 p.2 - seqY (k + 1) p.1 p.2‖ ^ 2 +
          ‖seqZ (k + 2) p.1 p.2 - seqZ (k + 1) p.1 p.2‖ ^ 2)
        ∂((timeMeasure T).prod P) ≤
      (1 / 4 : ℝ) *
        ((∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
          ∫ p : ℝ≥0 × Ω,
            (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
              ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
              ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2)
            ∂((timeMeasure T).prod P)) := by
  have := hB.isProbabilityMeasure
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hβ₀ : 0 < min 1 β₂ := lt_min zero_lt_one hβ₂
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hIoc_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ≤ T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hp.2
  have hen := monotoneFBSDE_energy_sub_le hB hc hs hβ₀ hAα_mono hgα_mono EventuallyEq.rfl
    (hphi_bi (k + 1)) (hphi_bi k) (hpsi_bi (k + 1)) (hpsi_bi k)
    (hgam_bi (k + 1)) (hgam_bi k) (hxi_lp (k + 1)) (hxi_lp k)
    (hX_ito (k + 1)) (hY_ito (k + 1)) (hYT (k + 1)) (hZ_bi (k + 2))
    (hX_ito k) (hY_ito k) (hYT k) (hZ_bi (k + 1))
  have hxi_diff :
      ∫ ω, ‖nextXi T s δ g ξ (seqX (k + 1)) ω - nextXi T s δ g ξ (seqX k) ω‖ ^ 2 ∂P ≤
        δ ^ 2 * (β₁ + 1) ^ 2 * ∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P := by
    have hintL : Integrable (fun ω ↦ ‖nextXi T s δ g ξ (seqX (k + 1)) ω -
        nextXi T s δ g ξ (seqX k) ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        ((hxi_lp (k + 1)).sub (hxi_lp k)).aestronglyMeasurable).mp
        ((hxi_lp (k + 1)).sub (hxi_lp k))
    have hintR : Integrable (fun ω ↦ ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        ((hXT_lp (k + 1)).sub (hXT_lp k)).aestronglyMeasurable).mp
        ((hXT_lp (k + 1)).sub (hXT_lp k))
    rw [← integral_const_mul]
    refine integral_mono_ae hintL (hintR.const_mul _) (.of_forall fun ω ↦ ?_)
    have hpw : ‖nextXi T s δ g ξ (seqX (k + 1)) ω - nextXi T s δ g ξ (seqX k) ω‖ ≤
        δ * (β₁ + 1) * ‖seqX (k + 1) T ω - seqX k T ω‖ := by
      dsimp only [nextXi]
      rw [show (δ • (g ω (seqX (k + 1) T ω) + s • seqX (k + 1) T ω) + ξ ω) -
          (δ • (g ω (seqX k T ω) + s • seqX k T ω) + ξ ω) =
          δ • ((g ω (seqX (k + 1) T ω) - g ω (seqX k T ω)) +
            s • (seqX (k + 1) T ω - seqX k T ω)) by
          simp only [smul_add, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hδ0]
      have hs_norm : ‖s • (seqX (k + 1) T ω - seqX k T ω)‖ ≤
          1 * ‖seqX (k + 1) T ω - seqX k T ω‖ := by
        rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      have htri := (norm_add_le _ _).trans
        (add_le_add (hg_lip ω (seqX (k + 1) T ω) (seqX k T ω)) hs_norm)
      nlinarith [mul_le_mul_of_nonneg_left htri hδ0]
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hpw 2
  have hst_int : Integrable (fun p : ℝ≥0 × Ω ↦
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
  have hcoeff_diff : ∫ p : ℝ≥0 × Ω,
      (‖nextGam T s δ f γ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
          nextGam T s δ f γ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2 +
        ‖nextPhi T s δ b φ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
          nextPhi T s δ b φ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2 +
        ‖nextPsi T s δ σ ψ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
          nextPsi T s δ σ ψ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2) ∂μ ≤
      δ ^ 2 * (β₁ + 1) ^ 2 * ∫ p : ℝ≥0 × Ω,
        (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
          ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
          ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ := by
    have hg_d := ((forall_brownianIntegrable_ofLp_iff.mp (hgam_bi (k + 1))).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp (hgam_bi k)).2 T)
    have hp_d := ((forall_brownianIntegrable_ofLp_iff.mp (hphi_bi (k + 1))).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp (hphi_bi k)).2 T)
    have hps_d := ((forall_brownianIntegrable_ofLp_iff.mp
      fun q : n × ι ↦ hpsi_bi (k + 1) q.1 q.2).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hpsi_bi k q.1 q.2).2 T)
    have hintL : Integrable (fun p : ℝ≥0 × Ω ↦
        ‖nextGam T s δ f γ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
            nextGam T s δ f γ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2 +
          ‖nextPhi T s δ b φ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
            nextPhi T s δ b φ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2 +
          ‖nextPsi T s δ σ ψ (seqX (k + 1)) (seqY (k + 1)) (seqZ (k + 1)) p.1 p.2 -
            nextPsi T s δ σ ψ (seqX k) (seqY k) (seqZ k) p.1 p.2‖ ^ 2) μ :=
      (((memLp_two_iff_integrable_sq_norm hg_d.aestronglyMeasurable).mp hg_d).add
        ((memLp_two_iff_integrable_sq_norm hp_d.aestronglyMeasurable).mp hp_d)).add
        ((memLp_two_iff_integrable_sq_norm hps_d.aestronglyMeasurable).mp hps_d)
    rw [← integral_const_mul]
    refine integral_mono_ae hintL (hst_int.const_mul _) ?_
    filter_upwards [hIoc_ae] with p hpT
    dsimp only [nextGam, nextPhi, nextPsi]
    simp only [ite_eq_left hpT]
    let w1 := mkPhaseVec (seqX (k + 1) p.1 p.2) (seqY (k + 1) p.1 p.2) (seqZ (k + 1) p.1 p.2)
    let w0 := mkPhaseVec (seqX k p.1 p.2) (seqY k p.1 p.2) (seqZ k p.1 p.2)
    have hvec : ‖(δ • (f p.1 p.2 w1 + s • seqX (k + 1) p.1 p.2) + γ p.1 p.2) -
          (δ • (f p.1 p.2 w0 + s • seqX k p.1 p.2) + γ p.1 p.2)‖ ^ 2 +
        ‖(δ • (b p.1 p.2 w1 - s • seqY (k + 1) p.1 p.2) + φ p.1 p.2) -
          (δ • (b p.1 p.2 w0 - s • seqY k p.1 p.2) + φ p.1 p.2)‖ ^ 2 +
        ‖(δ • (σ p.1 p.2 w1 - s • seqZ (k + 1) p.1 p.2) + ψ p.1 p.2) -
          (δ • (σ p.1 p.2 w0 - s • seqZ k p.1 p.2) + ψ p.1 p.2)‖ ^ 2 =
        δ ^ 2 * ‖(mkPhaseVec (-f p.1 p.2 w1) (b p.1 p.2 w1) (σ p.1 p.2 w1) -
          mkPhaseVec (-f p.1 p.2 w0) (b p.1 p.2 w0) (σ p.1 p.2 w0)) - s • (w1 - w0)‖ ^ 2 := by
      have h1 : ‖(δ • (f p.1 p.2 w1 + s • seqX (k + 1) p.1 p.2) + γ p.1 p.2) -
            (δ • (f p.1 p.2 w0 + s • seqX k p.1 p.2) + γ p.1 p.2)‖ =
          δ * ‖(-f p.1 p.2 w1 - -f p.1 p.2 w0) - s • (seqX (k + 1) p.1 p.2 -
            seqX k p.1 p.2)‖ := by
        calc ‖(δ • (f p.1 p.2 w1 + s • seqX (k + 1) p.1 p.2) + γ p.1 p.2) -
              (δ • (f p.1 p.2 w0 + s • seqX k p.1 p.2) + γ p.1 p.2)‖
            = ‖-(δ • ((-f p.1 p.2 w1 - -f p.1 p.2 w0) - s • (seqX (k + 1) p.1 p.2 -
                seqX k p.1 p.2)))‖ := by
                congr 1; simp only [smul_add, smul_sub, smul_neg]; abel
          _ = δ * ‖(-f p.1 p.2 w1 - -f p.1 p.2 w0) - s • (seqX (k + 1) p.1 p.2 -
                seqX k p.1 p.2)‖ := by
                rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ0]
      have h2 : ‖(δ • (b p.1 p.2 w1 - s • seqY (k + 1) p.1 p.2) + φ p.1 p.2) -
            (δ • (b p.1 p.2 w0 - s • seqY k p.1 p.2) + φ p.1 p.2)‖ =
          δ * ‖(b p.1 p.2 w1 - b p.1 p.2 w0) - s • (seqY (k + 1) p.1 p.2 -
            seqY k p.1 p.2)‖ := by
        calc ‖(δ • (b p.1 p.2 w1 - s • seqY (k + 1) p.1 p.2) + φ p.1 p.2) -
              (δ • (b p.1 p.2 w0 - s • seqY k p.1 p.2) + φ p.1 p.2)‖
            = ‖δ • ((b p.1 p.2 w1 - b p.1 p.2 w0) - s • (seqY (k + 1) p.1 p.2 -
                seqY k p.1 p.2))‖ := by
                congr 1; simp only [smul_sub]; abel
          _ = δ * ‖(b p.1 p.2 w1 - b p.1 p.2 w0) - s • (seqY (k + 1) p.1 p.2 -
                seqY k p.1 p.2)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hδ0]
      have h3 : ‖(δ • (σ p.1 p.2 w1 - s • seqZ (k + 1) p.1 p.2) + ψ p.1 p.2) -
            (δ • (σ p.1 p.2 w0 - s • seqZ k p.1 p.2) + ψ p.1 p.2)‖ =
          δ * ‖(σ p.1 p.2 w1 - σ p.1 p.2 w0) - s • (seqZ (k + 1) p.1 p.2 -
            seqZ k p.1 p.2)‖ := by
        calc ‖(δ • (σ p.1 p.2 w1 - s • seqZ (k + 1) p.1 p.2) + ψ p.1 p.2) -
              (δ • (σ p.1 p.2 w0 - s • seqZ k p.1 p.2) + ψ p.1 p.2)‖
            = ‖δ • ((σ p.1 p.2 w1 - σ p.1 p.2 w0) - s • (seqZ (k + 1) p.1 p.2 -
                seqZ k p.1 p.2))‖ := by
                congr 1; simp only [smul_sub]; abel
          _ = δ * ‖(σ p.1 p.2 w1 - σ p.1 p.2 w0) - s • (seqZ (k + 1) p.1 p.2 -
                seqZ k p.1 p.2)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hδ0]
      rw [h1, h2, h3, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, ← norm_sq_mkPhaseVec]
      congr 2
    have hbd : ‖(mkPhaseVec (-f p.1 p.2 w1) (b p.1 p.2 w1) (σ p.1 p.2 w1) -
          mkPhaseVec (-f p.1 p.2 w0) (b p.1 p.2 w0) (σ p.1 p.2 w0)) - s • (w1 - w0)‖ ≤
        (β₁ + 1) * ‖w1 - w0‖ := by
      have hs_norm : ‖s • (w1 - w0)‖ ≤ 1 * ‖w1 - w0‖ := by
        rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      have htr := (norm_sub_le _ _).trans (add_le_add (hA_lip p.1 hpT p.2 w1 w0) hs_norm)
      linarith
    have hsq : ‖(mkPhaseVec (-f p.1 p.2 w1) (b p.1 p.2 w1) (σ p.1 p.2 w1) -
          mkPhaseVec (-f p.1 p.2 w0) (b p.1 p.2 w0) (σ p.1 p.2 w0)) - s • (w1 - w0)‖ ^ 2 ≤
        (β₁ + 1) ^ 2 * ‖w1 - w0‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hw_sq : ‖w1 - w0‖ ^ 2 =
        ‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
          ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
          ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2 := by
      change ‖mkPhaseVec (seqX (k + 1) p.1 p.2 - seqX k p.1 p.2)
        (seqY (k + 1) p.1 p.2 - seqY k p.1 p.2)
        (seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2)‖ ^ 2 = _
      exact norm_sq_mkPhaseVec _ _ _
    rw [hvec, ← hw_sq]
    calc δ ^ 2 * ‖(mkPhaseVec (-f p.1 p.2 w1) (b p.1 p.2 w1) (σ p.1 p.2 w1) -
            mkPhaseVec (-f p.1 p.2 w0) (b p.1 p.2 w0) (σ p.1 p.2 w0)) - s • (w1 - w0)‖ ^ 2
        ≤ δ ^ 2 * ((β₁ + 1) ^ 2 * ‖w1 - w0‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg δ)
      _ = δ ^ 2 * (β₁ + 1) ^ 2 * ‖w1 - w0‖ ^ 2 := by ring
  have hq_le : (1 / min 1 β₂ ^ 2) * (δ ^ 2 * (β₁ + 1) ^ 2) ≤ (1 / 4 : ℝ) := by
    have h1 : δ * (β₁ + 1) / min 1 β₂ ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ₀]
      calc δ * (β₁ + 1) ≤ (min 1 β₂ / (2 * (β₁ + 1))) * (β₁ + 1) :=
            mul_le_mul_of_nonneg_right hδ_le (by positivity)
        _ = 1 / 2 * min 1 β₂ := by field_simp [show β₁ + 1 ≠ 0 by positivity]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have hlin : (1 / min 1 β₂ ^ 2) * (δ ^ 2 * (β₁ + 1) ^ 2) =
        (δ * (β₁ + 1) / min 1 β₂) ^ 2 := by ring
    rw [hlin]; linarith [hsq]
  have hcomb := hen.trans (mul_le_mul_of_nonneg_left (add_le_add hxi_diff hcoeff_diff)
    (by positivity))
  have henn : 0 ≤ (∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
      ∫ p : ℝ≥0 × Ω,
        (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
          ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
          ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  calc (∫ ω, ‖seqX (k + 2) T ω - seqX (k + 1) T ω‖ ^ 2 ∂P) +
        ∫ p : ℝ≥0 × Ω,
          (‖seqX (k + 2) p.1 p.2 - seqX (k + 1) p.1 p.2‖ ^ 2 +
            ‖seqY (k + 2) p.1 p.2 - seqY (k + 1) p.1 p.2‖ ^ 2 +
            ‖seqZ (k + 2) p.1 p.2 - seqZ (k + 1) p.1 p.2‖ ^ 2) ∂μ
      ≤ (1 / min 1 β₂ ^ 2) * (δ ^ 2 * (β₁ + 1) ^ 2 *
          ((∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
            ∫ p : ℝ≥0 × Ω,
              (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
                ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
                ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ)) := by
          simpa only [← mul_add] using hcomb
    _ = ((1 / min 1 β₂ ^ 2) * (δ ^ 2 * (β₁ + 1) ^ 2)) *
          ((∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
            ∫ p : ℝ≥0 × Ω,
              (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
                ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
                ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ) := by ring
    _ ≤ (1 / 4 : ℝ) *
          ((∫ ω, ‖seqX (k + 1) T ω - seqX k T ω‖ ^ 2 ∂P) +
            ∫ p : ℝ≥0 × Ω,
              (‖seqX (k + 1) p.1 p.2 - seqX k p.1 p.2‖ ^ 2 +
                ‖seqY (k + 1) p.1 p.2 - seqY k p.1 p.2‖ ^ 2 +
                ‖seqZ (k + 1) p.1 p.2 - seqZ k p.1 p.2‖ ^ 2) ∂μ) :=
          mul_le_mul_of_nonneg_right hq_le henn

/-- Residual $L^2(\mu_T)$ and $L^2(P)$ convergence to zero between the continuation iterates and
the target `(α + δ)`-system evaluated along the raw limit `(X_raw, Y_raw, Z_lim, XT_lim)`. -/
theorem monotoneContinuation_residual_tendsto_zero {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {s α δ β₁ : ℝ} (hs : s = 1 ∨ s = -1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖b t ω w - b t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hσ_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖σ t ω w - σ t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hf_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖f t ω w - f t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    {a : Ω → EuclideanSpace ℝ n} {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {ξ : Ω → EuclideanSpace ℝ n}
    {seqX seqY : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {seqZ : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqX k t ω).ofLp i))
    (hY_bi : ∀ k, ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (seqY k t ω).ofLp i))
    (hZ_bi : ∀ k, ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (seqZ k t ω).ofLp (i, j)))
    (hXT_lp : ∀ k, MemLp (seqX k T) 2 P)
    (hX_ito : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqX (k + 1)) a
      (fun t ω ↦ if t ≤ T then (1 - α) • (s • seqY (k + 1) t ω) + α • b t ω (WithLp.toLp 2
        (seqX (k + 1) t ω, WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (b t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqY k t ω) + φ t ω else 0) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ ((1 - α) • (s • seqZ (k + 1) t ω) +
        α • σ t ω (WithLp.toLp 2 (seqX (k + 1) t ω,
          WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (σ t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqZ k t ω) + ψ t ω else 0)).ofLp (i, j))
        else 0))
    (hY_ito : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqY (k + 1)) (seqY (k + 1) 0)
      (fun t ω ↦ if t ≤ T then -((1 - α) • (-(s • seqX (k + 1) t ω)) + α • f t ω (WithLp.toLp 2
        (seqX (k + 1) t ω, WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω)))) -
        (if t ≤ T then δ • (f t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) + s • seqX k t ω) + γ t ω else 0) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (seqZ (k + 1) t ω).ofLp (i, j)) else 0))
    (hYT : ∀ k, seqY (k + 1) T =ᵐ[P] fun ω ↦
      ((1 - α) • (-(s • seqX (k + 1) T ω)) + α • g ω (seqX (k + 1) T ω)) +
      (δ • (g ω (seqX k T ω) + s • seqX k T ω) + ξ ω))
    {X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {XT_lim : Ω → EuclideanSpace ℝ n}
    (hX_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X_raw t ω).ofLp i))
    (hY_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y_raw t ω).ofLp i))
    (hZ_lim_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z_lim t ω).ofLp (i, j)))
    (hXT_lim_lp : MemLp XT_lim 2 P)
    (hw_tend : Tendsto (fun k ↦ ∫ p, ‖WithLp.toLp 2 (seqX k p.1 p.2,
        WithLp.toLp 2 (seqY k p.1 p.2, seqZ k p.1 p.2)) -
      WithLp.toLp 2 (X_raw p.1 p.2, WithLp.toLp 2 (Y_raw p.1 p.2, Z_lim p.1 p.2))‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hXT_sq_tend : Tendsto (fun k ↦ ∫ ω, ‖seqX k T ω - XT_lim ω‖ ^ 2 ∂P) atTop (𝓝 0))
    {XInf YInf : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ZInf : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hXInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) XInf a
      (fun t ω ↦ if t ≤ T then (1 - (α + δ)) • (s • Y_raw t ω) +
        (α + δ) • b t ω (WithLp.toLp 2 (X_raw t ω, WithLp.toLp 2 (Y_raw t ω, Z_lim t ω))) +
        φ t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ ((1 - (α + δ)) • (s • Z_lim t ω) +
        (α + δ) • σ t ω (WithLp.toLp 2 (X_raw t ω, WithLp.toLp 2 (Y_raw t ω, Z_lim t ω))) +
        ψ t ω).ofLp (i, j)) else 0))
    (hYInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) YInf
      (YInf 0)
      (fun t ω ↦ if t ≤ T then -((1 - (α + δ)) • (-(s • X_raw t ω)) +
        (α + δ) • f t ω (WithLp.toLp 2 (X_raw t ω, WithLp.toLp 2 (Y_raw t ω, Z_lim t ω)))) -
        γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 (fun i ↦ (ZInf t ω).ofLp (i, j)) else 0))
    (hYTInf : YInf T =ᵐ[P] fun ω ↦
      ((1 - (α + δ)) • (-(s • XT_lim ω)) + (α + δ) • g ω (XT_lim ω)) + ξ ω) :
    let db := fun (k : ℕ) (t : ℝ≥0) (ω : Ω) ↦
      ((1 - α) • (s • seqY (k + 1) t ω) + α • b t ω (WithLp.toLp 2 (seqX (k + 1) t ω,
        WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (b t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqY k t ω) + φ t ω else 0)) -
      ((1 - (α + δ)) • (s • Y_raw t ω) + (α + δ) • b t ω (WithLp.toLp 2 (X_raw t ω,
        WithLp.toLp 2 (Y_raw t ω, Z_lim t ω))) + φ t ω)
    let dσ := fun (k : ℕ) (t : ℝ≥0) (ω : Ω) ↦
      ((1 - α) • (s • seqZ (k + 1) t ω) + α • σ t ω (WithLp.toLp 2 (seqX (k + 1) t ω,
        WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω))) +
        (if t ≤ T then δ • (σ t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) - s • seqZ k t ω) + ψ t ω else 0)) -
      ((1 - (α + δ)) • (s • Z_lim t ω) + (α + δ) • σ t ω (WithLp.toLp 2 (X_raw t ω,
        WithLp.toLp 2 (Y_raw t ω, Z_lim t ω))) + ψ t ω)
    let df := fun (k : ℕ) (t : ℝ≥0) (ω : Ω) ↦
      (-((1 - α) • (-(s • seqX (k + 1) t ω)) + α • f t ω (WithLp.toLp 2 (seqX (k + 1) t ω,
        WithLp.toLp 2 (seqY (k + 1) t ω, seqZ (k + 1) t ω)))) -
        (if t ≤ T then δ • (f t ω (WithLp.toLp 2 (seqX k t ω,
          WithLp.toLp 2 (seqY k t ω, seqZ k t ω))) + s • seqX k t ω) + γ t ω else 0)) -
      (-((1 - (α + δ)) • (-(s • X_raw t ω)) + (α + δ) • f t ω (WithLp.toLp 2 (X_raw t ω,
        WithLp.toLp 2 (Y_raw t ω, Z_lim t ω)))) - γ t ω)
    let dξ := fun (k : ℕ) (ω : Ω) ↦
      (((1 - α) • (-(s • seqX (k + 1) T ω)) + α • g ω (seqX (k + 1) T ω)) +
        (δ • (g ω (seqX k T ω) + s • seqX k T ω) + ξ ω)) -
      (((1 - (α + δ)) • (-(s • XT_lim ω)) + (α + δ) • g ω (XT_lim ω)) + ξ ω)
    (∀ k, MemLp (fun p : ℝ≥0 × Ω ↦ db k p.1 p.2) 2 ((timeMeasure T).prod P)) ∧
    (∀ k, MemLp (fun p : ℝ≥0 × Ω ↦ dσ k p.1 p.2) 2 ((timeMeasure T).prod P)) ∧
    (∀ k, MemLp (fun p : ℝ≥0 × Ω ↦ df k p.1 p.2) 2 ((timeMeasure T).prod P)) ∧
    (∀ k, MemLp (dξ k) 2 P) ∧
    Tendsto (fun k ↦ ∫ p, ‖db k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ p, ‖dσ k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ p, ‖df k p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ ω, ‖dξ k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have := hB.isProbabilityMeasure
  intro db dσ df dξ
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1mα_abs : |1 - α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα_abs : |α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ_abs : |δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hIoc_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ≤ T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hp.2
  let wk (k : ℕ) (p : ℝ≥0 × Ω) :=
    mkPhaseVec (seqX k p.1 p.2) (seqY k p.1 p.2) (seqZ k p.1 p.2)
  let w_raw (p : ℝ≥0 × Ω) := mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)
  have hw_lp (k : ℕ) : MemLp (fun p ↦ wk k p - w_raw p) 2 μ :=
    (memLp_mkPhaseVec ((forall_brownianIntegrable_ofLp_iff.mp (hX_bi k)).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp (hY_bi k)).2 T)
      ((forall_brownianIntegrable_ofLp_iff.mp
        fun q : n × ι ↦ hZ_bi k q.1 q.2).2 T)).sub
      (memLp_mkPhaseVec ((forall_brownianIntegrable_ofLp_iff.mp hX_raw_bi).2 T)
        ((forall_brownianIntegrable_ofLp_iff.mp hY_raw_bi).2 T)
        ((forall_brownianIntegrable_ofLp_iff.mp fun q : n × ι ↦ hZ_lim_bi q.1 q.2).2 T))
  have hXk_diff (k : ℕ) := (hX_ito k).sub hc hXInf
  have hYk_diff (k : ℕ) := (hY_ito k).sub hc hYInf
  have hdb_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ db k p.1 p.2) 2 μ := by
    have h1 := ((forall_brownianIntegrable_ofLp_iff.mp fun i ↦
      (hXk_diff k i).brownianIntegrable_drift).2 T)
    refine h1.ae_eq (hIoc_ae.mono fun p hp ↦ ?_)
    dsimp only [Function.uncurry, Pi.sub_apply, db]
    simp only [hp, ↓reduceIte]
  have hdσ_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ dσ k p.1 p.2) 2 μ := by
    have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ dσ k p.1 p.2) μ := by
      have hm : AEMeasurable (fun (p : ℝ≥0 × Ω) (q : n × ι) ↦ (dσ k p.1 p.2).ofLp q) μ :=
        AEMeasurable.of_eval fun q ↦ by
          have hq := ((forall_brownianIntegrable_ofLp_iff.mp fun i ↦
            (hXk_diff k i).brownianIntegrable_diff q.2).2 T)
          have hqi := ((memLp_two_euclidean_iff.mp hq) q.1).aestronglyMeasurable
          refine (hqi.congr (hIoc_ae.mono fun p hp ↦ ?_)).aemeasurable
          dsimp only [Function.uncurry, Pi.sub_apply, dσ]
          simp only [hp, ↓reduceIte, PiLp.sub_apply]
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using
        (PiLp.continuous_toLp 2 fun _ : n × ι ↦ ℝ).comp_aestronglyMeasurable hm.aestronglyMeasurable
    have hcol (j : ι) : MemLp (fun p : ℝ≥0 × Ω ↦ colVec (dσ k p.1 p.2) j) 2 μ := by
      have h1 := ((forall_brownianIntegrable_ofLp_iff.mp fun i ↦
        (hXk_diff k i).brownianIntegrable_diff j).2 T)
      refine h1.ae_eq (hIoc_ae.mono fun p hp ↦ ?_)
      ext i
      dsimp only [Function.uncurry, Pi.sub_apply, colVec, dσ]
      simp only [hp, ↓reduceIte, PiLp.sub_apply]
    have hsum : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : ι, ‖colVec (dσ k p.1 p.2) j‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq_norm (hcol j).aestronglyMeasurable).mp (hcol j)
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr (hsum.mono' (haesm.norm.pow 2) ?_)
    exact .of_forall fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_colVec_sum]
  have hdf_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ df k p.1 p.2) 2 μ := by
    have h1 := ((forall_brownianIntegrable_ofLp_iff.mp fun i ↦
      (hYk_diff k i).brownianIntegrable_drift).2 T)
    refine h1.ae_eq (hIoc_ae.mono fun p hp ↦ ?_)
    dsimp only [Function.uncurry, Pi.sub_apply, df]
    simp only [hp, ↓reduceIte]
  have hdξ_lp (k : ℕ) : MemLp (dξ k) 2 P :=
    (((hY_ito k).memLp T).sub (hYInf.memLp T)).ae_eq (by
      filter_upwards [hYT k, hYTInf] with ω h1 h2
      dsimp only [dξ]; rw [← h1, ← h2]; rfl)
  refine ⟨hdb_lp, hdσ_lp, hdf_lp, hdξ_lp, ?_, ?_, ?_, ?_⟩
  · refine tendsto_integral_sq_of_le_add (C := β₁ + 1) hdb_lp hw_lp (fun k ↦ ?_) hw_tend
    filter_upwards [hIoc_ae] with p hpT
    have hde : db k p.1 p.2 =
        (1 - α) • (s • (seqY (k + 1) p.1 p.2 - Y_raw p.1 p.2)) +
          α • (b p.1 p.2 (wk (k + 1) p) - b p.1 p.2 (w_raw p)) +
          δ • (b p.1 p.2 (wk k p) - b p.1 p.2 (w_raw p)) -
          δ • (s • (seqY k p.1 p.2 - Y_raw p.1 p.2)) := by
      dsimp only [db, wk, w_raw]; rw [ite_eq_left hpT]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 : ‖s • (seqY (k + 1) p.1 p.2 - Y_raw p.1 p.2)‖ ≤ ‖wk (k + 1) p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvY_le (wk (k + 1) p - w_raw p)
    have h4 : ‖s • (seqY k p.1 p.2 - Y_raw p.1 p.2)‖ ≤ ‖wk k p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvY_le (wk k p - w_raw p)
    rw [hde]
    exact norm_sub_combo_le h1mα_abs hα_abs hδ_abs h1
      (hb_lip p.1 hpT p.2 (wk (k + 1) p) (w_raw p))
      (hb_lip p.1 hpT p.2 (wk k p) (w_raw p)) h4
  · refine tendsto_integral_sq_of_le_add (C := β₁ + 1) hdσ_lp hw_lp (fun k ↦ ?_) hw_tend
    filter_upwards [hIoc_ae] with p hpT
    have hde : dσ k p.1 p.2 =
        (1 - α) • (s • (seqZ (k + 1) p.1 p.2 - Z_lim p.1 p.2)) +
          α • (σ p.1 p.2 (wk (k + 1) p) - σ p.1 p.2 (w_raw p)) +
          δ • (σ p.1 p.2 (wk k p) - σ p.1 p.2 (w_raw p)) -
          δ • (s • (seqZ k p.1 p.2 - Z_lim p.1 p.2)) := by
      dsimp only [dσ, wk, w_raw]; rw [ite_eq_left hpT]
      ext q; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 : ‖s • (seqZ (k + 1) p.1 p.2 - Z_lim p.1 p.2)‖ ≤ ‖wk (k + 1) p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvZ_le (wk (k + 1) p - w_raw p)
    have h4 : ‖s • (seqZ k p.1 p.2 - Z_lim p.1 p.2)‖ ≤ ‖wk k p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvZ_le (wk k p - w_raw p)
    rw [hde]
    exact norm_sub_combo_le h1mα_abs hα_abs hδ_abs h1
      (hσ_lip p.1 hpT p.2 (wk (k + 1) p) (w_raw p))
      (hσ_lip p.1 hpT p.2 (wk k p) (w_raw p)) h4
  · refine tendsto_integral_sq_of_le_add (C := β₁ + 1) hdf_lp hw_lp (fun k ↦ ?_) hw_tend
    filter_upwards [hIoc_ae] with p hpT
    have hde : df k p.1 p.2 =
        (1 - α) • (s • (seqX (k + 1) p.1 p.2 - X_raw p.1 p.2)) +
          α • (-(f p.1 p.2 (wk (k + 1) p) - f p.1 p.2 (w_raw p))) +
          δ • (-(f p.1 p.2 (wk k p) - f p.1 p.2 (w_raw p))) -
          δ • (s • (seqX k p.1 p.2 - X_raw p.1 p.2)) := by
      dsimp only [df, wk, w_raw]; rw [ite_eq_left hpT]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]; ring
    have h1 : ‖s • (seqX (k + 1) p.1 p.2 - X_raw p.1 p.2)‖ ≤ ‖wk (k + 1) p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvX_le (wk (k + 1) p - w_raw p)
    have h4 : ‖s • (seqX k p.1 p.2 - X_raw p.1 p.2)‖ ≤ ‖wk k p - w_raw p‖ := by
      rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
      exact norm_pvX_le (wk k p - w_raw p)
    rw [hde]
    exact norm_sub_combo_le h1mα_abs hα_abs hδ_abs h1
      (by rw [norm_neg]; exact hf_lip p.1 hpT p.2 (wk (k + 1) p) (w_raw p))
      (by rw [norm_neg]; exact hf_lip p.1 hpT p.2 (wk k p) (w_raw p)) h4
  · refine tendsto_integral_sq_of_le_add (C := β₁ + 1) hdξ_lp
      (fun k ↦ (hXT_lp k).sub hXT_lim_lp) (fun k ↦ .of_forall fun ω ↦ ?_) hXT_sq_tend
    have hde : dξ k ω =
        (1 - α) • (-(s • (seqX (k + 1) T ω - XT_lim ω))) +
          α • (g ω (seqX (k + 1) T ω) - g ω (XT_lim ω)) +
          δ • (g ω (seqX k T ω) - g ω (XT_lim ω)) -
          δ • (-(s • (seqX k T ω - XT_lim ω))) := by
      dsimp only [dξ]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]; ring
    have h1 : ‖-(s • (seqX (k + 1) T ω - XT_lim ω))‖ ≤ ‖seqX (k + 1) T ω - XT_lim ω‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
    have h4 : ‖-(s • (seqX k T ω - XT_lim ω))‖ ≤ ‖seqX k T ω - XT_lim ω‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
    rw [hde]
    exact norm_sub_combo_le h1mα_abs hα_abs hδ_abs h1
      (hg_lip ω (seqX (k + 1) T ω) (XT_lim ω))
      (hg_lip ω (seqX k T ω) (XT_lim ω)) h4

end ContractionAndResiduals

end ProbabilityTheory

end

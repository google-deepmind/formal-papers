module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEIteration
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDE
import PaperLib.Probability.StochasticCalculus.MonotoneFBSDEContraction
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Inductive Continuation Step for Coupled Monotone FBSDEs

This module proves the inductive homotopy continuation step
`ProbabilityTheory.hasMonotoneContinuation_step` ($\alpha \mapsto \alpha + \delta$ for
$0 \le \delta \le \min(1, \beta_2) / (2(\beta_1 + 1))$) of the Peng--Wu method of continuation for
coupled Lipschitz monotone forward-backward stochastic differential equations driven by a finite
family of independent continuous filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` under both monotonicity sign conventions
$s \in \{1, -1\}$.

## Main declarations

* `ProbabilityTheory.hasMonotoneContinuation_step`: contraction induction step
  $\alpha \mapsto \alpha + \delta$ for `HasMonotoneContinuation`.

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

/-! ### 1. Continuation Iteration State and Limit Identification -/

section ContStepHelpers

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

private lemma sum_inner_colVec {n ι : Type*} [Fintype n] [Fintype ι]
    (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    ∑ j : ι, ⟪colVec z₁ j, colVec z₂ j⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [PiLp.inner_apply]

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

private structure ContState {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) where
  X : ℝ≥0 → Ω → EuclideanSpace ℝ n
  Y : ℝ≥0 → Ω → EuclideanSpace ℝ n
  Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)
  hX_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X t ω).ofLp i)
  hY_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y t ω).ofLp i)
  hZ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))
  hXT_sm : StronglyMeasurable[ℱ T] (X T)
  hXT_lp : MemLp (X T) 2 P

private abbrev nextPhi {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (φ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [Fintype ι] [Fintype n] (st : ContState ℱ P T (n := n) (ι := ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ if t ≤ T then
    δ • (b t ω (mkPhaseVec (st.X t ω) (st.Y t ω) (st.Z t ω)) - s • st.Y t ω) + φ t ω else 0

private abbrev nextPsi {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι))
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [Fintype ι] [Fintype n] (st : ContState ℱ P T (n := n) (ι := ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι) :=
  fun t ω ↦ if t ≤ T then
    δ • (σ t ω (mkPhaseVec (st.X t ω) (st.Y t ω) (st.Z t ω)) - s • st.Z t ω) + ψ t ω else 0

private abbrev nextGam {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (γ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [Fintype ι] [Fintype n] (st : ContState ℱ P T (n := n) (ι := ι)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ if t ≤ T then
    δ • (f t ω (mkPhaseVec (st.X t ω) (st.Y t ω) (st.Z t ω)) + s • st.X t ω) + γ t ω else 0

private abbrev nextXi {Ω ι n : Type*} (T : ℝ≥0) (s δ : ℝ)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (ξ : Ω → EuclideanSpace ℝ n)
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [Fintype ι] [Fintype n] (st : ContState ℱ P T (n := n) (ι := ι)) :
    Ω → EuclideanSpace ℝ n :=
  fun ω ↦ δ • (g ω (st.X T ω) + s • st.X T ω) + ξ ω

private structure ContIter {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0) (s α δ : ℝ)
    (b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n)
    (σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι))
    (f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (a : Ω → EuclideanSpace ℝ n) (φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)) (ξ : Ω → EuclideanSpace ℝ n)
    (prev : ContState ℱ P T (n := n) (ι := ι)) where
  state : ContState ℱ P T (n := n) (ι := ι)
  hX : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) state.X a
    (fun t ω ↦ if t ≤ T then bCont s α b t ω
      (mkPhaseVec (state.X t ω) (state.Y t ω) (state.Z t ω)) +
      nextPhi T s δ b φ prev t ω else 0)
    (fun j t ω ↦ if t ≤ T then colVec (σCont s α σ t ω
      (mkPhaseVec (state.X t ω) (state.Y t ω) (state.Z t ω)) +
      nextPsi T s δ σ ψ prev t ω) j else 0)
  hY : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
    state.Y (state.Y 0)
    (fun t ω ↦ if t ≤ T then -fCont s α f t ω
      (mkPhaseVec (state.X t ω) (state.Y t ω) (state.Z t ω)) -
      nextGam T s δ f γ prev t ω else 0)
    (fun j t ω ↦ if t ≤ T then colVec (state.Z t ω) j else 0)
  hYT : state.Y T =ᵐ[P] fun ω ↦ gCont s α g ω (state.X T ω) + nextXi T s δ g ξ prev ω
  hZ_gt : ∀ t ω, T < t → state.Z t ω = 0

private abbrev dbStep {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) (s α δ : ℝ)
    (b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (φ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
    (X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (k : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
  (bCont s α b t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
    ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) + nextPhi T s δ b φ (seqState k) t ω) -
  (bCont s (α + δ) b t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) + φ t ω)

private abbrev dσStep {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) (s α δ : ℝ)
    (σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι))
    (ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
    (X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (k : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (n × ι) :=
  (σCont s α σ t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
    ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) + nextPsi T s δ σ ψ (seqState k) t ω) -
  (σCont s (α + δ) σ t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) + ψ t ω)

private abbrev dfStep {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) (s α δ : ℝ)
    (f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n) (γ : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
    (X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
    (k : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
  (-fCont s α f t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
    ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) - nextGam T s δ f γ (seqState k) t ω) -
  (-fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) - γ t ω)

private abbrev dξStep {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (T : ℝ≥0) (s α δ : ℝ)
    (g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (ξ : Ω → EuclideanSpace ℝ n)
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι)) (XT_lim : Ω → EuclideanSpace ℝ n)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ n :=
  (gCont s α g ω ((seqState (k + 1)).X T ω) + nextXi T s δ g ξ (seqState k) ω) -
  (gCont s (α + δ) g ω (XT_lim ω) + ξ ω)

private lemma contLimit_ae_eq {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (horth : IsCrossOrthogonalBrownian ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j))
    {T : ℝ≥0} {s α δ : ℝ}
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {a : Ω → EuclideanSpace ℝ n} {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {ξ : Ω → EuclideanSpace ℝ n}
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
    (it : ∀ k, ContIter hB T s α δ b σ f g a φ γ ψ ξ (seqState k))
    (hstep : ∀ k, (it k).state = seqState (k + 1))
    {X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {XT_lim : Ω → EuclideanSpace ℝ n}
    (hX_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X_raw t ω).ofLp i))
    (hY_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y_raw t ω).ofLp i))
    (hZ_lim_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z_lim t ω).ofLp (i, j)))
    (hXT_lp : MemLp XT_lim 2 P)
    (hw_tend : Tendsto (fun k ↦ ∫ p, ‖mkPhaseVec ((seqState k).X p.1 p.2)
      ((seqState k).Y p.1 p.2) ((seqState k).Z p.1 p.2) -
      mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hXT_sq_tend : Tendsto (fun k ↦ ∫ ω, ‖(seqState k).X T ω - XT_lim ω‖ ^ 2 ∂P) atTop (𝓝 0))
    {XInf YInf : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ZInf : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hXInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) XInf a
      (fun t ω ↦ if t ≤ T then bCont s (α + δ) b t ω
        (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) + φ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (σCont s (α + δ) σ t ω
        (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) + ψ t ω) j else 0))
    (hYInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) YInf
      (YInf 0)
      (fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω
        (mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)) - γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0))
    (hZInf_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ZInf t ω).ofLp (i, j)))
    (hYTInf : YInf T =ᵐ[P] fun ω ↦ gCont s (α + δ) g ω (XT_lim ω) + ξ ω)
    (hdb_lp : ∀ k, MemLp
      (fun p : ℝ≥0 × Ω ↦ dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2)
      2 ((timeMeasure T).prod P))
    (hdσ_lp : ∀ k, MemLp
      (fun p : ℝ≥0 × Ω ↦ dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2)
      2 ((timeMeasure T).prod P))
    (hdf_lp : ∀ k, MemLp
      (fun p : ℝ≥0 × Ω ↦ dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2)
      2 ((timeMeasure T).prod P))
    (hdξ_lp : ∀ k, MemLp (dξStep T s α δ g ξ seqState XT_lim k) 2 P)
    (hdb_tend : Tendsto (fun k ↦ ∫ p,
      ‖dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hdσ_tend : Tendsto (fun k ↦ ∫ p,
      ‖dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hdf_tend : Tendsto (fun k ↦ ∫ p,
      ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hdξ_tend : Tendsto (fun k ↦ ∫ ω,
      ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    (XInf T =ᵐ[P] XT_lim) ∧
    (Function.uncurry XInf =ᵐ[(timeMeasure T).prod P] Function.uncurry X_raw) ∧
    (Function.uncurry YInf =ᵐ[(timeMeasure T).prod P] Function.uncurry Y_raw) ∧
    (Function.uncurry ZInf =ᵐ[(timeMeasure T).prod P] Function.uncurry Z_lim) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hXk_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState k).X p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := (seqState k).X).mp (seqState k).hX_bi).2 T
  have hYk_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState k).Y p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := (seqState k).Y).mp (seqState k).hY_bi).2 T
  have hZk_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState k).Z p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := (seqState k).Z).mp
      fun ⟨i, j⟩ ↦ (seqState k).hZ_bi i j).2 T
  have hX_raw_lp : MemLp (fun p : ℝ≥0 × Ω ↦ X_raw p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := X_raw).mp hX_raw_bi).2 T
  have hY_raw_lp : MemLp (fun p : ℝ≥0 × Ω ↦ Y_raw p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := Y_raw).mp hY_raw_bi).2 T
  have hZ_lim_lp : MemLp (fun p : ℝ≥0 × Ω ↦ Z_lim p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := Z_lim).mp fun ⟨i, j⟩ ↦ hZ_lim_bi i j).2 T
  have hZInf_lp : MemLp (fun p : ℝ≥0 × Ω ↦ ZInf p.1 p.2) 2 μ :=
    (forall_brownianIntegrable_ofLp_iff (H := ZInf).mp fun ⟨i, j⟩ ↦ hZInf_bi i j).2 T
  have hwk_diff_lp (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦
      mkPhaseVec ((seqState k).X p.1 p.2) ((seqState k).Y p.1 p.2) ((seqState k).Z p.1 p.2) -
        mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) 2 μ :=
    (memLp_mkPhaseVec (hXk_lp k) (hYk_lp k) (hZk_lp k)).sub
      (memLp_mkPhaseVec hX_raw_lp hY_raw_lp hZ_lim_lp)
  have hIoc_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ≤ T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hp.2
  have hXk_diff (k : ℕ) := (it k).hX.sub hc hXInf
  have hYk_diff (k : ℕ) := (it k).hY.sub hc hYInf
  have hX_sSup_tend (i : n) : Tendsto (fun k ↦ ∫ ω,
      (sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T)) ^ 2 ∂P)
      atTop (𝓝 0) := by
    have hle (k : ℕ) : ∫ ω,
        (sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * (T : ℝ) * (∫ p, ‖dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ) +
          12 * (Fintype.card ι : ℝ) *
            (∫ p, ‖dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ) := by
      have hsup := (hXk_diff k i).integral_sq_sSup_abs_le hc T
      have h0 : (∫ ω, ((a - a) ω).ofLp i ^ 2 ∂P) = 0 := by simp
      rw [h0, mul_zero, zero_add] at hsup
      have h1 : ∫ p, ((if p.1 ≤ T then bCont s α b p.1 p.2 (mkPhaseVec ((it k).state.X p.1 p.2)
            ((it k).state.Y p.1 p.2) ((it k).state.Z p.1 p.2)) +
            nextPhi T s δ b φ (seqState k) p.1 p.2 else 0) -
            (if p.1 ≤ T then bCont s (α + δ) b p.1 p.2
              (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + φ p.1 p.2
              else 0)).ofLp i ^ 2 ∂μ ≤
          ∫ p, ‖dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ := by
        have hL_int : Integrable (fun p : ℝ≥0 × Ω ↦ ((if p.1 ≤ T then bCont s α b p.1 p.2
              (mkPhaseVec ((it k).state.X p.1 p.2) ((it k).state.Y p.1 p.2)
                ((it k).state.Z p.1 p.2)) + nextPhi T s δ b φ (seqState k) p.1 p.2 else 0) -
              (if p.1 ≤ T then bCont s (α + δ) b p.1 p.2
                (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + φ p.1 p.2
                else 0)).ofLp i ^ 2) μ :=
          ((hXk_diff k i).brownianIntegrable_drift.memLp_timeMeasure T).integrable_sq
        have hR_int : Integrable
            (fun p : ℝ≥0 × Ω ↦ ‖dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2) μ :=
          (memLp_two_iff_integrable_sq_norm (hdb_lp k).aestronglyMeasurable).mp (hdb_lp k)
        refine integral_mono_ae hL_int hR_int (hIoc_ae.mono fun p hp ↦ ?_)
        dsimp only
        rw [show (if p.1 ≤ T then bCont s α b p.1 p.2 (mkPhaseVec ((it k).state.X p.1 p.2)
            ((it k).state.Y p.1 p.2) ((it k).state.Z p.1 p.2)) +
            nextPhi T s δ b φ (seqState k) p.1 p.2 else 0) -
            (if p.1 ≤ T then bCont s (α + δ) b p.1 p.2
              (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + φ p.1 p.2
              else 0) = dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2 by
            dsimp only [dbStep]; rw [hstep k, ite_eq_left hp, ite_eq_left hp]]
        have hn := PiLp.norm_apply_le (dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2) i
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
      have h2 : (∑ j : ι, ∫ p, ((if p.1 ≤ T then colVec (σCont s α σ p.1 p.2
            (mkPhaseVec ((it k).state.X p.1 p.2) ((it k).state.Y p.1 p.2)
              ((it k).state.Z p.1 p.2)) + nextPsi T s δ σ ψ (seqState k) p.1 p.2) j else 0) -
            (if p.1 ≤ T then colVec (σCont s (α + δ) σ p.1 p.2
              (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + ψ p.1 p.2) j
              else 0)).ofLp i ^ 2 ∂μ) ≤
          ∫ p, ‖dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ := by
        have hint_j (j : ι) : Integrable (fun p : ℝ≥0 × Ω ↦ ((if p.1 ≤ T then colVec
              (σCont s α σ p.1 p.2 (mkPhaseVec ((it k).state.X p.1 p.2) ((it k).state.Y p.1 p.2)
                ((it k).state.Z p.1 p.2)) + nextPsi T s δ σ ψ (seqState k) p.1 p.2) j else 0) -
              (if p.1 ≤ T then colVec (σCont s (α + δ) σ p.1 p.2
                (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + ψ p.1 p.2) j
                else 0)).ofLp i ^ 2) μ :=
          ((hXk_diff k i).brownianIntegrable_diff j |>.memLp_timeMeasure T).integrable_sq
        have hR_int : Integrable (fun p : ℝ≥0 × Ω ↦
            ‖dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2) μ :=
          (memLp_two_iff_integrable_sq_norm (hdσ_lp k).aestronglyMeasurable).mp (hdσ_lp k)
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
        refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) hR_int
          (hIoc_ae.mono fun p hp ↦ ?_)
        have heq_j (j : ι) : ((if p.1 ≤ T then colVec (σCont s α σ p.1 p.2
              (mkPhaseVec ((it k).state.X p.1 p.2) ((it k).state.Y p.1 p.2)
                ((it k).state.Z p.1 p.2)) + nextPsi T s δ σ ψ (seqState k) p.1 p.2) j else 0) -
              (if p.1 ≤ T then colVec (σCont s (α + δ) σ p.1 p.2
                (mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2)) + ψ p.1 p.2) j
                else 0)).ofLp i =
            (dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2).ofLp (i, j) := by
          dsimp only [dσStep]; rw [hstep k, ite_eq_left hp, ite_eq_left hp]; rfl
        simp_rw [heq_j]
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ j : ι, (dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2).ofLp (i, j) ^ 2
            = ∑ j : ι,
                ‖(dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2).ofLp (i, j)‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ i' : n, ∑ j : ι,
                ‖(dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2).ofLp (i', j)‖ ^ 2 :=
              Finset.single_le_sum (f := fun i' : n ↦ ∑ j : ι,
                ‖(dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2).ofLp (i', j)‖ ^ 2)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hsup.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hrhs : Tendsto (fun k ↦ 3 * (T : ℝ) *
        (∫ p, ‖dbStep T s α δ b φ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ) +
        12 * (Fintype.card ι : ℝ) *
          (∫ p, ‖dσStep T s α δ σ ψ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hdb_tend.const_mul (3 * (T : ℝ))).add (hdσ_tend.const_mul (12 * (Fintype.card ι : ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
  have hXInfT_sq : Tendsto (fun k ↦ ∫ ω, ‖(seqState (k + 1)).X T ω - XInf T ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    have hcoord (i : n) :
        Tendsto (fun k ↦ ∫ ω, (((seqState (k + 1)).X T ω - XInf T ω).ofLp i) ^ 2 ∂P)
          atTop (𝓝 0) := by
      have hle (k : ℕ) : ∫ ω, (((seqState (k + 1)).X T ω - XInf T ω).ofLp i) ^ 2 ∂P ≤
          ∫ ω, (sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T)) ^ 2
            ∂P := by
        have hm := ((memLp_two_euclidean_iff.mp ((hXk_diff k).memLp T)) i).integrable_sq
        rw [hstep k] at hm
        refine integral_mono_ae hm ((hXk_diff k i).memLp_sSup_abs_Icc hc T).integrable_sq ?_
        filter_upwards [(hXk_diff k i).ae_continuous_X] with ω hω
        have hbd : BddAbove ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T) :=
          (isCompact_Icc.image hω.abs).bddAbove
        have hmem : |((it k).state.X T ω - XInf T ω).ofLp i| ≤
            sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T) :=
          le_csSup hbd ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩
        conv_lhs at hmem => rw [hstep k]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmem 2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX_sSup_tend i)
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
    have hsum : Tendsto (fun k ↦ ∑ i : n,
        ∫ ω, (((seqState (k + 1)).X T ω - XInf T ω).ofLp i) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
    exact hsum.congr fun k ↦ by
      have hrew := (integral_norm_sq_euclidean_eq ((hXk_diff k).memLp T)).symm
      rw [hstep k] at hrew; exact hrew
  have hXInf_T_ae : XInf T =ᵐ[P] XT_lim :=
    ae_eq_of_tendsto_integral_norm_sq (hXInf.memLp T) hXT_lp
      (fun k ↦ (seqState (k + 1)).hXT_lp) hXInfT_sq (hXT_sq_tend.comp (tendsto_add_atTop_nat 1))
  have hXInf_sq : Tendsto (fun k ↦ ∫ p, ‖(seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hcoord (i : n) : Tendsto (fun k ↦
        ∫ p, (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hle (k : ℕ) : ∫ p, (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2 ∂μ ≤
          (T : ℝ) * ∫ ω, (sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) ''
            Set.Icc 0 T)) ^ 2 ∂P := by
        let Sfn (ω : Ω) : ℝ :=
          sSup ((fun s ↦ |((it k).state.X s ω - XInf s ω).ofLp i|) '' Set.Icc 0 T)
        have hR_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (Sfn p.2) ^ 2) μ :=
          (((hXk_diff k i).memLp_sSup_abs_Icc hc T).comp_snd (timeMeasure T)).integrable_sq
        have hL_prod : Integrable (fun p : ℝ≥0 × Ω ↦
            (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2) μ := by
          have hl := ((hXk_diff k i).memLp_timeMeasure hc T).integrable_sq
          rw [hstep k] at hl; exact hl
        have hmono : ∫ p, (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2 ∂μ ≤
            ∫ p, (Sfn p.2) ^ 2 ∂μ := by
          refine integral_mono_ae hL_prod hR_prod ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
            (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc),
            Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
              (hXk_diff k i).ae_continuous_X] with ⟨s, ω⟩ hs hω
          have hbd : BddAbove ((fun u ↦ |((it k).state.X u ω - XInf u ω).ofLp i|) ''
              Set.Icc 0 T) :=
            (isCompact_Icc.image hω.abs).bddAbove
          have hmem : |((it k).state.X s ω - XInf s ω).ofLp i| ≤ Sfn ω :=
            le_csSup hbd ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
          rw [hstep k] at hmem
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmem 2
        calc ∫ p, (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2 ∂μ
            ≤ ∫ p, (Sfn p.2) ^ 2 ∂μ := hmono
          _ = (T : ℝ) * ∫ ω, (Sfn ω) ^ 2 ∂P := by
              rw [integral_prod _ hR_prod]; dsimp only
              rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using (hX_sSup_tend i).const_mul (T : ℝ))
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
    have hsum : Tendsto (fun k ↦ ∑ i : n,
        ∫ p, (((seqState (k + 1)).X p.1 p.2 - XInf p.1 p.2).ofLp i) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
    exact hsum.congr fun k ↦ by
      have hrew := (integral_norm_sq_euclidean_eq ((hXk_diff k).memLp_timeMeasure hc T)).symm
      rw [hstep k] at hrew; exact hrew
  have hX_raw_sq : Tendsto
      (fun k ↦ ∫ p, ‖(seqState k).X p.1 p.2 - X_raw p.1 p.2‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hX_sub := (hXk_lp k).sub hX_raw_lp
    have hL := (memLp_two_iff_integrable_sq_norm hX_sub.aestronglyMeasurable).mp hX_sub
    have hR := (memLp_two_iff_integrable_sq_norm (hwk_diff_lp k).aestronglyMeasurable).mp
      (hwk_diff_lp k)
    refine integral_mono_ae hL hR (.of_forall fun p ↦ ?_)
    have h1 := norm_pvX_le (mkPhaseVec ((seqState k).X p.1 p.2) ((seqState k).Y p.1 p.2)
      ((seqState k).Z p.1 p.2) - mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hXInf_ae : Function.uncurry XInf =ᵐ[μ] Function.uncurry X_raw :=
    ae_eq_of_tendsto_integral_norm_sq (hXInf.memLp_timeMeasure hc T) hX_raw_lp
      (fun k ↦ hXk_lp (k + 1)) hXInf_sq (hX_raw_sq.comp (tendsto_add_atTop_nat 1))
  have hYInf_sq : Tendsto (fun k ↦ ∫ p, ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    let hneg_df (k : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n :=
      if t ≤ T then -dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k t ω else 0
    have hneg_df_bi (k : ℕ) (i : n) :
        BrownianIntegrable ℱ P (fun t ω ↦ (hneg_df k t ω).ofLp i) := by
      have heq : (fun t ω ↦ (hneg_df k t ω).ofLp i) =
          fun t ω ↦ (-1 : ℝ) * ((if t ≤ T then -fCont s α f t ω (mkPhaseVec ((it k).state.X t ω)
              ((it k).state.Y t ω) ((it k).state.Z t ω)) - nextGam T s δ f γ (seqState k) t ω
              else 0) - (if t ≤ T then -fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω)
              (Z_lim t ω)) - γ t ω else 0)).ofLp i := by
        ext t ω
        dsimp only [hneg_df, dfStep]
        rw [hstep k]
        by_cases ht : t ≤ T <;> simp [ht]
      rw [heq]
      exact ((hYk_diff k i).brownianIntegrable_drift).const_mul (-1)
    have hpt (k : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
        ∫ ω, ‖(seqState (k + 1)).Y t ω - YInf t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
            2 * (T : ℝ) *
              (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ) := by
      have hYTd : ((it k).state.Y - YInf) T =ᵐ[P] dξStep T s α δ g ξ seqState XT_lim k := by
        filter_upwards [(it k).hYT, hYTInf] with ω h1 h2
        dsimp only [Pi.sub_apply, dξStep]; rw [h1, h2, hstep k]
      have hY_neg : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
          ((it k).state.Y - YInf) (((it k).state.Y - YInf) 0)
          (fun t ω ↦ if t ≤ T then -hneg_df k t ω else 0)
          (fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω - ZInf t ω) j else 0) := by
        have hdr_eq : (fun t ω ↦ if t ≤ T then -hneg_df k t ω else 0) =
            (fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((it k).state.X t ω)
              ((it k).state.Y t ω) ((it k).state.Z t ω)) - nextGam T s δ f γ (seqState k) t ω
              else 0) -
            fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω)
              (Z_lim t ω)) - γ t ω else 0 := by
          ext t ω i; dsimp only [hneg_df, dfStep]; rw [hstep k]
          by_cases ht' : t ≤ T <;> simp [ht']
        have hdz_eq : (fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω - ZInf t ω) j
              else 0) =
            (fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω) j else 0) -
            fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0 := by
          ext j t ω i; simp only [Pi.sub_apply]; by_cases ht' : t ≤ T <;> simp [ht']
        rw [hdr_eq, hdz_eq]
        exact hYk_diff k
      have hce := linearBSDE_zero_condExp_ae_eq hB hc hY_neg hYTd ht
      let U (ω : Ω) : EuclideanSpace ℝ n :=
        dξStep T s α δ g ξ seqState XT_lim k ω + ∫ s in Set.Ioc t T, hneg_df k s ω ∂nnvolume
      obtain ⟨hU_lp, hU_sq⟩ :=
        memLp_and_integral_norm_sq_add_setIntegral_Ioc_le ht (hdξ_lp k) (hneg_df_bi k)
      have hU_rpow : Integrable (fun ω ↦ ‖U ω‖ ^ (2 : ℝ)) P := by
        simpa only [Real.rpow_two] using
          (memLp_two_iff_integrable_sq_norm hU_lp.aestronglyMeasurable).mp hU_lp
      have hjensen : ∫ ω, ‖P[U | ℱ t] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P := by
        simpa only [Real.rpow_two] using
          integral_norm_condExp_rpow_le (m := ℱ t) (by norm_num : (1 : ℝ) ≤ 2) hU_rpow
      have hLHS_eq : ∫ ω, ‖(seqState (k + 1)).Y t ω - YInf t ω‖ ^ 2 ∂P =
          ∫ ω, ‖P[U | ℱ t] ω‖ ^ 2 ∂P := by
        refine integral_congr_ae (hce.mono fun ω hω ↦ ?_)
        change ‖(seqState (k + 1)).Y t ω - YInf t ω‖ ^ 2 = _
        rw [← hstep k]; exact congrArg (fun v : EuclideanSpace ℝ n ↦ ‖v‖ ^ 2) hω
      have hneg_sq : ∫ p, ‖hneg_df k p.1 p.2‖ ^ 2 ∂μ =
          ∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ := by
        refine integral_congr_ae (hIoc_ae.mono fun p hp ↦ ?_)
        dsimp only [hneg_df]; rw [ite_eq_left hp, norm_neg]
      rw [hneg_sq] at hU_sq
      exact hLHS_eq.symm ▸ hjensen.trans hU_sq
    have hle (k : ℕ) : ∫ p, ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2 ∂μ ≤
        (T : ℝ) * (2 * (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
          2 * (T : ℝ) *
            (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ)) := by
      have hY_lp : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2) 2 μ := by
        have hl := (hYk_diff k).memLp_timeMeasure hc T
        rw [hstep k] at hl; exact hl
      have hY_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hY_lp.aestronglyMeasurable).mp hY_lp
      let M := 2 * (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
        2 * (T : ℝ) * (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ)
      rw [integral_prod _ hY_int]
      have hmono := integral_mono_ae hY_int.integral_prod_left (integrable_const M) (by
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hpt k s hs.2)
      refine hmono.trans_eq ?_
      rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
    have hrhs : Tendsto (fun k ↦ (T : ℝ) *
        (2 * (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
          2 * (T : ℝ) *
            (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hdξ_tend.const_mul 2).add (hdf_tend.const_mul (2 * (T : ℝ)))).const_mul (T : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
  have hY_raw_sq : Tendsto
      (fun k ↦ ∫ p, ‖(seqState k).Y p.1 p.2 - Y_raw p.1 p.2‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hY_sub := (hYk_lp k).sub hY_raw_lp
    have hL := (memLp_two_iff_integrable_sq_norm hY_sub.aestronglyMeasurable).mp hY_sub
    have hR := (memLp_two_iff_integrable_sq_norm (hwk_diff_lp k).aestronglyMeasurable).mp
      (hwk_diff_lp k)
    refine integral_mono_ae hL hR (.of_forall fun p ↦ ?_)
    have h1 := norm_pvY_le (mkPhaseVec ((seqState k).X p.1 p.2) ((seqState k).Y p.1 p.2)
      ((seqState k).Z p.1 p.2) - mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hYInf_ae : Function.uncurry YInf =ᵐ[μ] Function.uncurry Y_raw :=
    ae_eq_of_tendsto_integral_norm_sq (hYInf.memLp_timeMeasure hc T) hY_raw_lp
      (fun k ↦ hYk_lp (k + 1)) hYInf_sq (hY_raw_sq.comp (tendsto_add_atTop_nat 1))
  have hZInf_sq : Tendsto (fun k ↦ ∫ p, ‖(seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hle (k : ℕ) : ∫ p, ‖(seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2‖ ^ 2 ∂μ ≤
        (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
          (∫ p, ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2 ∂μ) +
          (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ) := by
      have hibp := (hYk_diff k).integral_inner_sub_eq hc horth (hYk_diff k) T
      have hU_lp : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2) 2 μ := by
        have hl := (hYk_diff k).memLp_timeMeasure hc T
        rw [hstep k] at hl; exact hl
      have hZ_lp : MemLp (fun p : ℝ≥0 × Ω ↦ (seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2) 2 μ :=
        (hZk_lp (k + 1)).sub hZInf_lp
      have hZ_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ ‖(seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp
      have hU_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hU_lp.aestronglyMeasurable).mp hU_lp
      have hdf_int : Integrable
          (fun p : ℝ≥0 × Ω ↦ ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (hdf_lp k).aestronglyMeasurable).mp (hdf_lp k)
      have hibp_int := (hYk_diff k).integrable_inner_ibp hc (hYk_diff k) T
      have hLHS_le : (∫ ω, ⟪((it k).state.Y - YInf) T ω, ((it k).state.Y - YInf) T ω⟫_ℝ ∂P) -
          (∫ ω, ⟪((it k).state.Y - YInf) 0 ω, ((it k).state.Y - YInf) 0 ω⟫_ℝ ∂P) ≤
          ∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P := by
        have hT_eq : ∫ ω, ⟪((it k).state.Y - YInf) T ω, ((it k).state.Y - YInf) T ω⟫_ℝ ∂P =
            ∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [(it k).hYT, hYTInf] with ω h1 h2
          simp only [Pi.sub_apply, real_inner_self_eq_norm_sq, dξStep]
          rw [h1, h2, hstep k]
        have h0_nn : 0 ≤
            ∫ ω, ⟪((it k).state.Y - YInf) 0 ω, ((it k).state.Y - YInf) 0 ω⟫_ℝ ∂P :=
          integral_nonneg fun ω ↦ real_inner_self_nonneg
        linarith
      have hpw_le : ∀ᵐ p : ℝ≥0 × Ω ∂μ, ‖(seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2‖ ^ 2 ≤
          (⟪((it k).state.Y - YInf) p.1 p.2,
              ((fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((it k).state.X t ω)
                  ((it k).state.Y t ω) ((it k).state.Z t ω)) - nextGam T s δ f γ (seqState k) t ω
                  else 0) -
                fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω)
                  (Z_lim t ω)) - γ t ω else 0) p.1 p.2⟫_ℝ +
            ⟪((it k).state.Y - YInf) p.1 p.2,
              ((fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((it k).state.X t ω)
                  ((it k).state.Y t ω) ((it k).state.Z t ω)) - nextGam T s δ f γ (seqState k) t ω
                  else 0) -
                fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω)
                  (Z_lim t ω)) - γ t ω else 0) p.1 p.2⟫_ℝ +
            ∑ j : ι, ⟪((fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω) j else 0) -
                fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0) j p.1 p.2,
              ((fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω) j else 0) -
                fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0) j p.1 p.2⟫_ℝ) +
            (‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2 +
              ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2) := by
        filter_upwards [hIoc_ae] with p hpT
        have hdr_p : ((fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((it k).state.X t ω)
              ((it k).state.Y t ω) ((it k).state.Z t ω)) - nextGam T s δ f γ (seqState k) t ω
              else 0) -
            fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (mkPhaseVec (X_raw t ω) (Y_raw t ω)
              (Z_lim t ω)) - γ t ω else 0) p.1 p.2 =
            dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2 := by
          simp only [Pi.sub_apply, ite_eq_left hpT, dfStep]; rw [hstep k]
        have hcol_p (j : ι) :
            ((fun j t ω ↦ if t ≤ T then colVec ((it k).state.Z t ω) j else 0) -
              fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0) j p.1 p.2 =
            colVec ((seqState (k + 1)).Z p.1 p.2 - ZInf p.1 p.2) j := by
          simp only [Pi.sub_apply, ite_eq_left hpT]; rw [hstep k]; ext i; rfl
        have hy_p :
            ((it k).state.Y - YInf) p.1 p.2 = (seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2 := by
          simp only [Pi.sub_apply]; rw [hstep k]
        rw [hdr_p, hy_p]
        simp_rw [hcol_p, sum_inner_colVec, real_inner_self_eq_norm_sq]
        have hnn : 0 ≤ ‖((seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2) +
            dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real] at hnn
        linarith
      have hint_ibp_add := integral_add hibp_int (hU_int.add hdf_int)
      have hint_u_add := integral_add hU_int hdf_int
      have hint_mono := integral_mono_ae hZ_int (hibp_int.add (hU_int.add hdf_int)) hpw_le
      dsimp only [Pi.add_apply] at hint_mono hint_ibp_add
      rw [hint_ibp_add, hint_u_add, ← hibp] at hint_mono
      dsimp only [Pi.sub_apply] at hint_mono hLHS_le
      exact (hint_mono.trans (add_le_add_left hLHS_le _)).trans_eq (by ring)
    have hrhs : Tendsto (fun k ↦ (∫ ω, ‖dξStep T s α δ g ξ seqState XT_lim k ω‖ ^ 2 ∂P) +
        (∫ p, ‖(seqState (k + 1)).Y p.1 p.2 - YInf p.1 p.2‖ ^ 2 ∂μ) +
        (∫ p, ‖dfStep T s α δ f γ seqState X_raw Y_raw Z_lim k p.1 p.2‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa only [add_zero] using (hdξ_tend.add hYInf_sq).add hdf_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
  have hZ_lim_sq : Tendsto
      (fun k ↦ ∫ p, ‖(seqState k).Z p.1 p.2 - Z_lim p.1 p.2‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_tend
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have hZ_sub := (hZk_lp k).sub hZ_lim_lp
    have hL := (memLp_two_iff_integrable_sq_norm hZ_sub.aestronglyMeasurable).mp hZ_sub
    have hR := (memLp_two_iff_integrable_sq_norm (hwk_diff_lp k).aestronglyMeasurable).mp
      (hwk_diff_lp k)
    refine integral_mono_ae hL hR (.of_forall fun p ↦ ?_)
    have h1 := norm_pvZ_le (mkPhaseVec ((seqState k).X p.1 p.2) ((seqState k).Y p.1 p.2)
      ((seqState k).Z p.1 p.2) - mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hZInf_ae : Function.uncurry ZInf =ᵐ[μ] Function.uncurry Z_lim :=
    ae_eq_of_tendsto_integral_norm_sq hZInf_lp hZ_lim_lp (fun k ↦ hZk_lp (k + 1))
      hZInf_sq (hZ_lim_sq.comp (tendsto_add_atTop_nat 1))
  exact ⟨hXInf_T_ae, hXInf_ae, hYInf_ae, hZInf_ae⟩

private lemma contForcing_reg {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {s β₁ δ : ℝ}
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : PhaseVec n ι, ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι,
      ‖mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')‖ ≤ β₁ * ‖w - w'‖)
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
    (st : ContState ℱ P T (n := n) (ι := ι)) :
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (nextPhi T s δ b φ st t ω).ofLp i)) ∧
    (∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ (nextPsi T s δ σ ψ st t ω).ofLp (i, j))) ∧
    (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (nextGam T s δ f γ st t ω).ofLp i)) ∧
    StronglyMeasurable[ℱ T] (nextXi T s δ g ξ st) ∧ MemLp (nextXi T s δ g ξ st) 2 P :=
  monotoneContinuationForcing_regularity (s := s) (δ := δ) hb_pred hσ_pred hf_pred hA_lip
    hb_zero hσ_zero hf_zero hg_sm hg_zero hg_lip hg_cont hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp
    st.hX_bi st.hY_bi st.hZ_bi st.hXT_sm st.hXT_lp

@[irreducible]
private noncomputable def buildContIter {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0} {s α δ β₁ : ℝ}
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : PhaseVec n ι, ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι,
      ‖mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')‖ ≤ β₁ * ‖w - w'‖)
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    {a : Ω → EuclideanSpace ℝ n} {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {ξ : Ω → EuclideanSpace ℝ n}
    (hφ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hψ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    (hγ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    (hCont : ∀ (φ' γ' : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ψ' : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
        (ξ' : Ω → EuclideanSpace ℝ n),
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ' t ω).ofLp i)) →
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ' t ω).ofLp (i, j))) →
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ' t ω).ofLp i)) →
      StronglyMeasurable[ℱ T] ξ' → MemLp ξ' 2 P →
      ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
        IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
          (fun t ω ↦ if t ≤ T then bCont s α b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) +
            φ' t ω else 0)
          (fun j t ω ↦ if t ≤ T then colVec (σCont s α σ t ω
            (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + ψ' t ω) j else 0) ∧
        IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
          (fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) -
            γ' t ω else 0)
          (fun j t ω ↦ if t ≤ T then colVec (Z t ω) j else 0) ∧
        (Y T =ᵐ[P] fun ω ↦ gCont s α g ω (X T ω) + ξ' ω) ∧
        (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
        (∀ t ω, T < t → Z t ω = 0))
    (prev : ContState ℱ P T (n := n) (ι := ι)) :
    ContIter hB T s α δ b σ f g a φ γ ψ ξ prev := by
  classical
  have hr := contForcing_reg (s := s) (δ := δ) hb_pred hσ_pred hf_pred hA_lip hb_zero hσ_zero
    hf_zero hg_sm hg_zero hg_lip hg_cont hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp prev
  have hex := hCont (nextPhi T s δ b φ prev) (nextGam T s δ f γ prev)
    (nextPsi T s δ σ ψ prev) (nextXi T s δ g ξ prev) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  let Xn := hex.choose
  let Yn := hex.choose_spec.choose
  let Zn := hex.choose_spec.choose_spec.choose
  obtain ⟨hXn, hYn, hYTn, hZn, hZn_gt⟩ := hex.choose_spec.choose_spec.choose_spec
  exact
    { state :=
        { X := Xn, Y := Yn, Z := Zn
          hX_bi := fun i ↦ hXn.brownianIntegrable_coord hc i
          hY_bi := fun i ↦ hYn.brownianIntegrable_coord hc i
          hZ_bi := hZn
          hXT_sm := hXn.isStronglyPredictable.stronglyAdapted T
          hXT_lp := hXn.memLp T }
      hX := hXn, hY := hYn, hYT := hYTn, hZ_gt := hZn_gt }

private lemma exists_contIter_seq {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0} {s α δ β₁ : ℝ}
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : PhaseVec n ι, ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι,
      ‖mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')‖ ≤ β₁ * ‖w - w'‖)
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    {a : Ω → EuclideanSpace ℝ n} {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {ξ : Ω → EuclideanSpace ℝ n}
    (hφ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hψ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    (hγ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    (hCont : ∀ (φ' γ' : ℝ≥0 → Ω → EuclideanSpace ℝ n) (ψ' : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι))
        (ξ' : Ω → EuclideanSpace ℝ n),
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ' t ω).ofLp i)) →
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ' t ω).ofLp (i, j))) →
      (∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ' t ω).ofLp i)) →
      StronglyMeasurable[ℱ T] ξ' → MemLp ξ' 2 P →
      ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
        IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
          (fun t ω ↦ if t ≤ T then bCont s α b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) +
            φ' t ω else 0)
          (fun j t ω ↦ if t ≤ T then colVec (σCont s α σ t ω
            (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + ψ' t ω) j else 0) ∧
        IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
          (fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) -
            γ' t ω else 0)
          (fun j t ω ↦ if t ≤ T then colVec (Z t ω) j else 0) ∧
        (Y T =ᵐ[P] fun ω ↦ gCont s α g ω (X T ω) + ξ' ω) ∧
        (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
        (∀ t ω, T < t → Z t ω = 0)) :
    ∃ (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
      (it : ∀ k, ContIter hB T s α δ b σ f g a φ γ ψ ξ (seqState k)),
      (∀ k, (it k).state = seqState (k + 1)) ∧
      (∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        (seqState (k + 1)).X a
        (fun t ω ↦ if t ≤ T then bCont s α b t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
          ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) +
          nextPhi T s δ b φ (seqState k) t ω else 0)
        (fun j t ω ↦ if t ≤ T then colVec (σCont s α σ t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
          ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) +
          nextPsi T s δ σ ψ (seqState k) t ω) j else 0)) ∧
      (∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
        (seqState (k + 1)).Y ((seqState (k + 1)).Y 0)
        (fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
          ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) -
          nextGam T s δ f γ (seqState k) t ω else 0)
        (fun j t ω ↦ if t ≤ T then colVec ((seqState (k + 1)).Z t ω) j else 0)) ∧
      (∀ k, (seqState (k + 1)).Y T =ᵐ[P] fun ω ↦
        gCont s α g ω ((seqState (k + 1)).X T ω) + nextXi T s δ g ξ (seqState k) ω) := by
  have hbi0 : ∀ i : n, BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := fun _ ↦
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  let st0 : ContState ℱ P T (n := n) (ι := ι) :=
    { X := 0, Y := 0, Z := 0
      hX_bi := hbi0, hY_bi := hbi0, hZ_bi := fun i _ ↦ hbi0 i
      hXT_sm := stronglyMeasurable_zero, hXT_lp := MemLp.zero }
  let stepFn (prev : ContState ℱ P T (n := n) (ι := ι)) :
      ContIter hB T s α δ b σ f g a φ γ ψ ξ prev :=
    buildContIter hB hc hb_pred hσ_pred hf_pred hA_lip hb_zero hσ_zero hf_zero hg_sm hg_zero
      hg_lip hg_cont hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp hCont prev
  let seqState : ℕ → ContState ℱ P T (n := n) (ι := ι) :=
    Nat.rec st0 (fun _ st ↦ (stepFn st).state)
  exact ⟨seqState, fun k ↦ stepFn (seqState k), fun _ ↦ rfl,
    fun k ↦ (stepFn (seqState k)).hX, fun k ↦ (stepFn (seqState k)).hY,
    fun k ↦ (stepFn (seqState k)).hYT⟩

private lemma contStep_limit_solves {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω)) (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    (horth : IsCrossOrthogonalBrownian ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j))
    {s α δ β₁ : ℝ} (hs : s = 1 ∨ s = -1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (b t ω w).ofLp i else 0))
    (hσ_pred : ∀ w : PhaseVec n ι, ∀ i : n, ∀ j : ι,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (σ t ω w).ofLp (i, j) else 0))
    (hf_pred : ∀ w : PhaseVec n ι, ∀ i : n,
      IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then (f t ω w).ofLp i else 0))
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι,
      ‖mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w')‖ ≤ β₁ * ‖w - w'‖)
    (hb_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖b t ω w - b t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hσ_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖σ t ω w - σ t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hf_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖f t ω w - f t ω w'‖ ≤ β₁ * ‖w - w'‖)
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_cont : ∀ ω : Ω, Continuous (g ω))
    {a : Ω → EuclideanSpace ℝ n} (ha_sm : StronglyMeasurable[ℱ 0] a) (ha_lp : MemLp a 2 P)
    {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {ξ : Ω → EuclideanSpace ℝ n}
    (hφ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hψ_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    (hγ_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    (hξ_sm : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    (seqState : ℕ → ContState ℱ P T (n := n) (ι := ι))
    (it : ∀ k, ContIter hB T s α δ b σ f g a φ γ ψ ξ (seqState k))
    (hstep : ∀ k, (it k).state = seqState (k + 1))
    (hX_seq : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqState (k + 1)).X a
      (fun t ω ↦ if t ≤ T then bCont s α b t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
        ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) +
        nextPhi T s δ b φ (seqState k) t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (σCont s α σ t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
        ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) +
        nextPsi T s δ σ ψ (seqState k) t ω) j else 0))
    (hY_seq : ∀ k, IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (seqState (k + 1)).Y ((seqState (k + 1)).Y 0)
      (fun t ω ↦ if t ≤ T then -fCont s α f t ω (mkPhaseVec ((seqState (k + 1)).X t ω)
        ((seqState (k + 1)).Y t ω) ((seqState (k + 1)).Z t ω)) -
        nextGam T s δ f γ (seqState k) t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec ((seqState (k + 1)).Z t ω) j else 0))
    (hYT_seq : ∀ k, (seqState (k + 1)).Y T =ᵐ[P] fun ω ↦
      gCont s α g ω ((seqState (k + 1)).X T ω) + nextXi T s δ g ξ (seqState k) ω)
    {X_raw Y_raw : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z_lim : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)} {XT_lim : Ω → EuclideanSpace ℝ n}
    (hX_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (X_raw t ω).ofLp i))
    (hY_raw_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (Y_raw t ω).ofLp i))
    (hZ_lim_bi : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z_lim t ω).ofLp (i, j)))
    (hXT_sm : StronglyMeasurable[ℱ T] XT_lim) (hXT_lp : MemLp XT_lim 2 P)
    (hw_tend : Tendsto (fun k ↦ ∫ p, ‖WithLp.toLp 2 ((seqState k).X p.1 p.2,
        WithLp.toLp 2 ((seqState k).Y p.1 p.2, (seqState k).Z p.1 p.2)) -
      WithLp.toLp 2 (X_raw p.1 p.2, WithLp.toLp 2 (Y_raw p.1 p.2, Z_lim p.1 p.2))‖ ^ 2
      ∂((timeMeasure T).prod P)) atTop (𝓝 0))
    (hXT_sq_tend : Tendsto (fun k ↦ ∫ ω, ‖(seqState k).X T ω - XT_lim ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    ∃ (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)),
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X a
        (fun t ω ↦ if t ≤ T then bCont s (α + δ) b t ω
          (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + φ t ω else 0)
        (fun j t ω ↦ if t ≤ T then colVec (σCont s (α + δ) σ t ω
          (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + ψ t ω) j else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω
          (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) - γ t ω else 0)
        (fun j t ω ↦ if t ≤ T then colVec (Z t ω) j else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ gCont s (α + δ) g ω (X T ω) + ξ ω) ∧
      (∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) ∧
      (∀ t ω, T < t → Z t ω = 0) := by
  let w_raw (t : ℝ≥0) (ω : Ω) := mkPhaseVec (X_raw t ω) (Y_raw t ω) (Z_lim t ω)
  let bInf : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
    fun t ω ↦ if t ≤ T then bCont s (α + δ) b t ω (w_raw t ω) + φ t ω else 0
  let σInf : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n :=
    fun j t ω ↦ if t ≤ T then colVec (σCont s (α + δ) σ t ω (w_raw t ω) + ψ t ω) j else 0
  let hInf : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
    fun t ω ↦ if t ≤ T then fCont s (α + δ) f t ω (w_raw t ω) + γ t ω else 0
  let ξInf : Ω → EuclideanSpace ℝ n := fun ω ↦ gCont s (α + δ) g ω (XT_lim ω) + ξ ω
  obtain ⟨hb_raw, hσ_raw, hf_raw⟩ :=
    brownianIntegrable_phaseVec_comp hb_pred hσ_pred hf_pred hA_lip hb_zero hσ_zero hf_zero
      hX_raw_bi hY_raw_bi hZ_lim_bi
  have hbInf_bi (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (bInf t ω).ofLp i) := by
    have heq : (fun t ω ↦ (bInf t ω).ofLp i) = fun t ω ↦
        (1 - (α + δ)) * (s * (if t ≤ T then (Y_raw t ω).ofLp i else 0)) +
          (α + δ) * (if t ≤ T then (b t ω (w_raw t ω)).ofLp i else 0) +
          (if t ≤ T then (φ t ω).ofLp i else 0) := by
      ext t ω; dsimp only [bInf, bCont, w_raw, mkPhaseVec, pvY]
      by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((((hY_raw_bi i).ite_le_const T).const_mul s).const_mul _).add
      ((hb_raw i).const_mul _)).add ((hφ_bi i).ite_le_const T)
  have hσInf_bi (j : ι) (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (σInf j t ω).ofLp i) := by
    have heq : (fun t ω ↦ (σInf j t ω).ofLp i) = fun t ω ↦
        (1 - (α + δ)) * (s * (if t ≤ T then (Z_lim t ω).ofLp (i, j) else 0)) +
          (α + δ) * (if t ≤ T then (σ t ω (w_raw t ω)).ofLp (i, j) else 0) +
          (if t ≤ T then (ψ t ω).ofLp (i, j) else 0) := by
      ext t ω; dsimp only [σInf, σCont, w_raw, mkPhaseVec, pvZ, colVec]
      by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((((hZ_lim_bi i j).ite_le_const T).const_mul s).const_mul _).add
      ((hσ_raw i j).const_mul _)).add ((hψ_bi i j).ite_le_const T)
  have hhInf_bi (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (hInf t ω).ofLp i) := by
    have heq : (fun t ω ↦ (hInf t ω).ofLp i) = fun t ω ↦
        (1 - (α + δ)) * ((-s) * (if t ≤ T then (X_raw t ω).ofLp i else 0)) +
          (α + δ) * (if t ≤ T then (f t ω (w_raw t ω)).ofLp i else 0) +
          (if t ≤ T then (γ t ω).ofLp i else 0) := by
      ext t ω; dsimp only [hInf, fCont, w_raw, mkPhaseVec, pvX]
      by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((((hX_raw_bi i).ite_le_const T).const_mul (-s)).const_mul _).add
      ((hf_raw i).const_mul _)).add ((hγ_bi i).ite_le_const T)
  have hgXT_sm : StronglyMeasurable[ℱ T] (fun ω ↦ g ω (XT_lim ω)) :=
    stronglyMeasurable_caratheodory_euclidean hg_sm hg_cont hXT_sm
  have hξInf_eq : ξInf = ((1 - (α + δ)) • (-(s • XT_lim)) +
      (α + δ) • (fun ω ↦ g ω (XT_lim ω))) + ξ := by
    ext ω; rfl
  have hξInf_sm : StronglyMeasurable[ℱ T] ξInf := by
    rw [hξInf_eq]
    exact (((hXT_sm.const_smul s).neg.const_smul (1 - (α + δ))).add
      (hgXT_sm.const_smul (α + δ))).add hξ_sm
  have hξInf_lp : MemLp ξInf 2 P := by
    rw [hξInf_eq]
    exact (((hXT_lp.const_smul s).neg.const_smul (1 - (α + δ))).add
      ((memLp_lipschitz_comp (hgXT_sm.mono (ℱ.le T)).aestronglyMeasurable
        hg_zero hXT_lp hg_lip).const_smul (α + δ))).add hξ_lp
  let A0 : ℝ≥0 → Matrix n n ℝ := fun _ ↦ 0
  let C0m : ι → ℝ≥0 → Matrix n n ℝ := fun _ _ ↦ 0
  obtain ⟨XInf, hXInf_lin, _⟩ := exists_isLinearItoSDESolution
    (fun j ↦ hB.coord_isFilteredPreBrownianReal j) hc (A := A0) measurable_const
    (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [A0]⟩) hbInf_bi
    (C := C0m) (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [C0m]⟩) hσInf_bi ha_sm ha_lp
  have hXInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      XInf a bInf σInf := by
    have htmp := hXInf_lin.isVectorMultiItoProcess
    have hA_eq : (fun s ω ↦ WithLp.toLp 2 ((A0 s).mulVec (XInf s ω).ofLp) + bInf s ω) =
        bInf := by
      ext s ω i; simp [A0, zero_add]
    have hC_eq : (fun j s ω ↦ WithLp.toLp 2 ((C0m j s).mulVec (XInf s ω).ofLp) + σInf j s ω) =
        σInf := by
      ext j s ω i; simp [C0m, zero_add]
    rwa [hA_eq, hC_eq] at htmp
  obtain ⟨YInf, ZInf, hYInf_raw, hZInf_bi, hZInf_gt, hYTInf⟩ := exists_linearBSDE_solution
    hB hc hmeas T hnat 0 hξInf_sm hξInf_lp hhInf_bi
  have hYInf : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      YInf (YInf 0) (fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (w_raw t ω) - γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0) := by
    have hrew : (fun t ω ↦ if t ≤ T then (0 : ℝ) • YInf t ω - hInf t ω else 0) =
        fun t ω ↦ if t ≤ T then -fCont s (α + δ) f t ω (w_raw t ω) - γ t ω else 0 := by
      ext t ω i; dsimp only [hInf, fCont]
      by_cases ht : t ≤ T
      · simp only [ht, ↓reduceIte, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
          zero_mul, zero_sub, PiLp.add_apply]
        ring
      · simp [ht]
    rwa [hrew] at hYInf_raw
  obtain ⟨hdb_lp, hdσ_lp, hdf_lp, hdξ_lp, hdb_tend, hdσ_tend, hdf_tend, hdξ_tend⟩ :=
    monotoneContinuation_residual_tendsto_zero hB hc hs hα0 hα1 hδ0 hδ1 hb_lip hσ_lip hf_lip
      hg_lip (seqX := fun m ↦ (seqState m).X) (seqY := fun m ↦ (seqState m).Y)
      (seqZ := fun m ↦ (seqState m).Z) (fun m ↦ (seqState m).hX_bi) (fun m ↦ (seqState m).hY_bi)
      (fun m ↦ (seqState m).hZ_bi) (fun m ↦ (seqState m).hXT_lp) hX_seq hY_seq hYT_seq
      hX_raw_bi hY_raw_bi hZ_lim_bi hXT_lp hw_tend hXT_sq_tend hXInf hYInf hYTInf
  obtain ⟨hXInf_T_ae, hXInf_ae, hYInf_ae, hZInf_ae⟩ :=
    contLimit_ae_eq hB hc horth seqState it hstep hX_raw_bi hY_raw_bi hZ_lim_bi hXT_lp
      hw_tend hXT_sq_tend hXInf hYInf hZInf_bi hYTInf
      hdb_lp hdσ_lp hdf_lp hdξ_lp hdb_tend hdσ_tend hdf_tend hdξ_tend
  have hwInf_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      mkPhaseVec (X_raw p.1 p.2) (Y_raw p.1 p.2) (Z_lim p.1 p.2) =
      mkPhaseVec (XInf p.1 p.2) (YInf p.1 p.2) (ZInf p.1 p.2) := by
    filter_upwards [hXInf_ae, hYInf_ae, hZInf_ae] with p hx hy hz
    dsimp only [Function.uncurry] at hx hy hz
    rw [hx, hy, hz]
  obtain ⟨hb_inf, hσ_inf, hf_inf⟩ := brownianIntegrable_phaseVec_comp hb_pred hσ_pred hf_pred hA_lip
    hb_zero hσ_zero hf_zero (fun i ↦ hXInf.brownianIntegrable_coord hc i)
    (fun i ↦ hYInf.brownianIntegrable_coord hc i) hZInf_bi
  have hb_t_bi (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then (1 - (α + δ)) •
      (s • YInf t ω) + (α + δ) • b t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) +
      φ t ω else 0).ofLp i) := by
    have heq : (fun t ω ↦ (if t ≤ T then (1 - (α + δ)) • (s • YInf t ω) +
          (α + δ) • b t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) + φ t ω else 0).ofLp i) =
        fun t ω ↦ (1 - (α + δ)) * (s * (if t ≤ T then (YInf t ω).ofLp i else 0)) +
          (α + δ) * (if t ≤ T then (b t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))).ofLp i
            else 0) + (if t ≤ T then (φ t ω).ofLp i else 0) := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((((hYInf.brownianIntegrable_coord hc i).ite_le_const T).const_mul s).const_mul _).add
      ((hb_inf i).const_mul _)).add ((hφ_bi i).ite_le_const T)
  have hσ_t_bi (j : ι) (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then
      colVec (σCont s (α + δ) σ t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) + ψ t ω) j
      else 0).ofLp i) := by
    have heq : (fun t ω ↦ (if t ≤ T then
          colVec (σCont s (α + δ) σ t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) + ψ t ω) j
          else 0).ofLp i) =
        fun t ω ↦ (1 - (α + δ)) * (s * (if t ≤ T then (ZInf t ω).ofLp (i, j) else 0)) +
          (α + δ) * (if t ≤ T then (σ t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))).ofLp (i, j)
            else 0) + (if t ≤ T then (ψ t ω).ofLp (i, j) else 0) := by
      ext t ω; dsimp only [σCont, colVec, mkPhaseVec, pvZ]; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact (((((hZInf_bi i j).ite_le_const T).const_mul s).const_mul _).add
      ((hσ_inf i j).const_mul _)).add ((hψ_bi i j).ite_le_const T)
  have hf_t_bi (i : n) : BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then -((1 - (α + δ)) •
      (-(s • XInf t ω)) + (α + δ) • f t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))) -
      γ t ω else 0).ofLp i) := by
    have heq : (fun t ω ↦ (if t ≤ T then -((1 - (α + δ)) • (-(s • XInf t ω)) +
          (α + δ) • f t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))) - γ t ω else 0).ofLp i) =
        fun t ω ↦ (-1 : ℝ) * ((1 - (α + δ)) * ((-s) * (if t ≤ T then (XInf t ω).ofLp i else 0)) +
          (α + δ) * (if t ≤ T then (f t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))).ofLp i
            else 0)) - (if t ≤ T then (γ t ω).ofLp i else 0) := by
      ext t ω; by_cases ht : t ≤ T <;> simp [ht]
    rw [heq]
    exact ((((((hXInf.brownianIntegrable_coord hc i).ite_le_const T).const_mul (-s)).const_mul
      _).add ((hf_inf i).const_mul _)).const_mul (-1)).sub ((hγ_bi i).ite_le_const T)
  have hX_fin : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      XInf a
      (fun t ω ↦ if t ≤ T then (1 - (α + δ)) • (s • YInf t ω) +
        (α + δ) • b t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) + φ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (σCont s (α + δ) σ t ω
        (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω)) + ψ t ω) j else 0) := by
    refine hXInf.congr_ite_drift_diff hc hb_t_bi hσ_t_bi ?_ fun j ↦ ?_
    · filter_upwards [hYInf_ae, hwInf_ae] with p hy hw
      dsimp only [Function.uncurry] at hy ⊢
      dsimp only [bInf, bCont]
      by_cases hp : p.1 ≤ T
      · simp only [hp, ↓reduceIte]; rw [← hw]; dsimp only [w_raw, pvY]; rw [hy]
      · simp [hp]
    · filter_upwards [hZInf_ae, hwInf_ae] with p hz hw
      dsimp only [Function.uncurry] at hz ⊢
      dsimp only [σInf, σCont]
      by_cases hp : p.1 ≤ T
      · simp only [hp, ↓reduceIte]; rw [← hw]
      · simp [hp]
  have hY_fin : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      YInf (YInf 0)
      (fun t ω ↦ if t ≤ T then -((1 - (α + δ)) • (-(s • XInf t ω)) +
        (α + δ) • f t ω (mkPhaseVec (XInf t ω) (YInf t ω) (ZInf t ω))) - γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (ZInf t ω) j else 0) := by
    refine hYInf.congr_ite_drift_diff hc hf_t_bi
      (fun j i ↦ (hYInf i).brownianIntegrable_diff j) ?_ (fun _ ↦ .rfl)
    filter_upwards [hXInf_ae, hwInf_ae] with p hx hw
    dsimp only [Function.uncurry] at hx ⊢
    dsimp only [fCont]
    by_cases hp : p.1 ≤ T
    · simp only [hp, ↓reduceIte]; rw [← hw]; dsimp only [w_raw, pvX]; rw [hx]
    · simp [hp]
  have hYT_fin : YInf T =ᵐ[P] fun ω ↦
      ((1 - (α + δ)) • (-(s • XInf T ω)) + (α + δ) • g ω (XInf T ω)) + ξ ω := by
    filter_upwards [hYTInf, hXInf_T_ae] with ω h1 h2
    dsimp only [ξInf, gCont] at h1
    rw [h1, h2]
  exact ⟨XInf, YInf, ZInf, hX_fin, hY_fin, hYT_fin, hZInf_bi, hZInf_gt⟩

end ContStepHelpers

/-! ### 2. Main Contraction Induction Step Theorem -/

/-- **Contraction induction step (`α ↦ α + δ`) of the Peng--Wu continuation method**: if
`HasMonotoneContinuation` holds at `α ∈ [0, 1]` and `0 ≤ δ ≤ min 1 β₂ / (2 * (β₁ + 1))` with
`α + δ ≤ 1`, then `HasMonotoneContinuation` holds at `α + δ`. -/
theorem hasMonotoneContinuation_step {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (j : ι) ↦ B j t ω))
    (T : ℝ≥0)
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω j ↦ B j u ω) hmeas).nullAugment P T)
    {s β₁ β₂ : ℝ} (hs : s = 1 ∨ s = -1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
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
    (hb_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (b t ω 0).ofLp i else 0))
    (hσ_zero : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (σ t ω 0).ofLp (i, j) else 0))
    (hf_zero : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then (f t ω 0).ofLp i else 0))
    (hA_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      ‖WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w'))‖ ≤ β₁ * ‖w - w'‖)
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤ s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
        WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_sm : ∀ x : EuclideanSpace ℝ n, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x))
    (hg_zero : MemLp (fun ω ↦ g ω 0) 2 P)
    (hg_lip : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n, ‖g ω x - g ω x'‖ ≤ β₁ * ‖x - x'‖)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ)
    (a : Ω → EuclideanSpace ℝ n) (ha_sm : StronglyMeasurable[ℱ 0] a) (ha_lp : MemLp a 2 P)
    {α δ : ℝ} (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ) (hαδ : α + δ ≤ 1)
    (hδ_le : δ ≤ min 1 β₂ / (2 * (β₁ + 1)))
    (hCont : HasMonotoneContinuation hB T s b σ f g a α) :
    HasMonotoneContinuation hB T s b σ f g a (α + δ) := by
  have := hB.isProbabilityMeasure
  rw [hasMonotoneContinuation_iff] at hCont ⊢
  intro φ γ ψ ξ hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp
  have hα1 : α ≤ 1 := by linarith
  have hδ1 : δ ≤ 1 := by
    have hle1 : min 1 β₂ / (2 * (β₁ + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm1 : min 1 β₂ ≤ 1 := min_le_left _ _
      nlinarith
    linarith
  have horth : IsCrossOrthogonalBrownian ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) := by
    rw [isCrossOrthogonalBrownian_iff]
    intro j₁ j₂ hne H₁ H₂ hH₁ hH₂ t
    exact hB.integral_itoIntegral_mul_of_ne hne (hc j₁) (hc j₂) hH₁ hH₂ t
  have hb_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖b t ω w - b t ω w'‖ ≤ β₁ * ‖w - w'‖ :=
    fun t ht ω w w' ↦ by
      have h1 := norm_pvY_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
      rw [← mkPhaseVec_sub] at h1; exact h1.trans (hA_lip t ht ω w w')
  have hσ_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖σ t ω w - σ t ω w'‖ ≤ β₁ * ‖w - w'‖ :=
    fun t ht ω w w' ↦ by
      have h1 := norm_pvZ_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
      rw [← mkPhaseVec_sub] at h1; exact h1.trans (hA_lip t ht ω w w')
  have hf_lip : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : PhaseVec n ι, ‖f t ω w - f t ω w'‖ ≤ β₁ * ‖w - w'‖ :=
    fun t ht ω w w' ↦ by
      have h1 := norm_pvX_le (mkPhaseVec (-f t ω w) (b t ω w) (σ t ω w) -
        mkPhaseVec (-f t ω w') (b t ω w') (σ t ω w'))
      rw [← mkPhaseVec_sub] at h1
      change ‖-f t ω w - -f t ω w'‖ ≤ _ at h1
      rw [← norm_neg (-f t ω w - -f t ω w'),
        show -(-f t ω w - -f t ω w') = f t ω w - f t ω w' by abel] at h1
      exact h1.trans (hA_lip t ht ω w w')
  obtain ⟨hAα_mono, hgα_mono⟩ :=
    monotoneContinuationCoeff_mono hs hβ₂ hα0 hα1 hA_mono hg_mono
  have hg_cont (ω : Ω) : Continuous (g ω) :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (β₁ + 1), div_pos hε (by positivity),
      fun x' hx' ↦ (hg_lip ω x' x).trans_lt (by
        have h1 : β₁ * ‖x' - x‖ ≤ (β₁ + 1) * dist x' x := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (x' - x)]
        calc β₁ * ‖x' - x‖ ≤ (β₁ + 1) * dist x' x := h1
          _ < (β₁ + 1) * (ε / (β₁ + 1)) := mul_lt_mul_of_pos_left hx' (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity))⟩
  have hreg (st : ContState ℱ P T (n := n) (ι := ι)) :=
    contForcing_reg (s := s) (δ := δ) hb_pred hσ_pred hf_pred hA_lip hb_zero hσ_zero hf_zero
      hg_sm hg_zero hg_lip hg_cont hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp st
  obtain ⟨seqState, it, hstep, hX_seq, hY_seq, hYT_seq⟩ := exists_contIter_seq hB hc hb_pred
    hσ_pred hf_pred hA_lip hb_zero hσ_zero hf_zero hg_sm hg_zero hg_lip hg_cont hφ_bi hψ_bi
    hγ_bi hξ_sm hξ_lp hCont
  have hcontr (k : ℕ) :=
    monotoneContinuation_energy_contraction hB hc hs hβ₁ hβ₂ hδ0 hδ_le hAα_mono hgα_mono hA_lip
      hg_lip (seqX := fun m ↦ (seqState m).X) (seqY := fun m ↦ (seqState m).Y)
      (seqZ := fun m ↦ (seqState m).Z) (fun m ↦ (seqState m).hX_bi) (fun m ↦ (seqState m).hY_bi)
      (fun m ↦ (seqState m).hZ_bi) (fun m ↦ (seqState m).hXT_lp) hX_seq hY_seq hYT_seq
      (fun m ↦ (hreg (seqState m)).1) (fun m ↦ (hreg (seqState m)).2.1)
      (fun m ↦ (hreg (seqState m)).2.2.1) (fun m ↦ (hreg (seqState m)).2.2.2.2) k
  obtain ⟨X_raw, Y_raw, Z_lim, XT_lim, hX_raw_bi, hY_raw_bi, hZ_lim_bi, hZ_lim_gt,
      hXT_sm, hXT_lp, hw_tend, hXT_sq_tend⟩ :=
    exists_monotoneContinuation_picard_limits T
      (fun k ↦ (seqState k).hX_bi) (fun k ↦ (seqState k).hY_bi) (fun k ↦ (seqState k).hZ_bi)
      (fun k ↦ (seqState k).hXT_sm) (fun k ↦ (seqState k).hXT_lp) hcontr
  exact contStep_limit_solves hB hc hmeas T hnat horth hs hα0 hα1 hδ0 hδ1 hb_pred hσ_pred hf_pred
    hb_zero hσ_zero hf_zero hA_lip hb_lip hσ_lip hf_lip hg_sm hg_zero hg_lip hg_cont ha_sm ha_lp
    hφ_bi hψ_bi hγ_bi hξ_sm hξ_lp seqState it hstep hX_seq hY_seq hYT_seq
    hX_raw_bi hY_raw_bi hZ_lim_bi hXT_sm hXT_lp hw_tend hXT_sq_tend

end ProbabilityTheory

end

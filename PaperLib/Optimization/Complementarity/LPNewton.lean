module

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Quadratic Convergence of the LP-Newton Method

Reusable local convergence theory for the LP-Newton method solving piecewise smooth equation
systems `F : E → G` over constrained domains `Ω : Set E` represented as a finite selection
`∀ z ∈ Ω, ∃ p : ι, F z = pieces p z`:

1. **Selection index sets, LP-Newton subproblems, and Armijo line search**:
   `Optimization.activeSelection`, `Optimization.LPNewtonSubproblemFeasible`,
   `Optimization.IsLPNewtonSubproblemSol`, `Optimization.lpNewtonDelta`,
   `Optimization.SatisfiesArmijoCondition`, `Optimization.IsMinArmijoStep`, and
   `Optimization.IsLPNewtonTrajectory`.
2. **Local Q-quadratic convergence and unit-step acceptance**:
   `Optimization.tendsto_lpNewton_quadratic_of_lipschitzFDeriv` (general real normed spaces under
   uniform Lipschitz Fréchet derivatives and uniformly bounded-below piece Jacobians at `zStar`),
   and `Optimization.tendsto_lpNewton_quadratic_of_contDiffAt` (finite-dimensional `ContDiffAt ℝ 2`
   and injective-Jacobian specialization).
3. **Positive and negative sharpness witnesses on `Fin 2 → ℝ`** (endowed with the `ℓ^∞` norm):
   a genuine 2-piece nonsmooth `IsLPNewtonTrajectory` converging Q-quadratically with unit steps
   `m k = 0` for all `k`, and a smooth `IsLPNewtonTrajectory` with singular Jacobian at the limit
   converging only Q-linearly (`a_{k+1} / a_k ≥ 1 / 2`) and failing Q-superlinear convergence.

## References

* Yaru Qian, Qingna Li, Alain Zemkoho, *Global relaxation-based LP-Newton method for multiple
  hyperparameter selection in support vector classification with feature selection*,
  arXiv:2312.10848 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Metric
open scoped Topology BigOperators

namespace Optimization

/-! ### 1. Selection Sets, LP-Newton Subproblem, and Armijo Line Search -/

section Definitions

variable {E G ι : Type*}

/-- Active selection indices `p : ι` for which `F z = pieces p z`. -/
def activeSelection (F : E → G) (pieces : ι → E → G) (z : E) : Set ι :=
  {p | F z = pieces p z}

/-- Definitional equality unfolding `Optimization.activeSelection`. -/
lemma activeSelection_def (F : E → G) (pieces : ι → E → G) (z : E) :
    activeSelection F pieces z = {p | F z = pieces p z} := rfl

/-- Membership characterization for `Optimization.activeSelection`. -/
@[simp, grind =]
lemma mem_activeSelection_iff {F : E → G} {pieces : ι → E → G} {z : E} {p : ι} :
    p ∈ activeSelection F pieces z ↔ F z = pieces p z := Iff.rfl

/-- Active-selection upper semicontinuity: for a finite family of continuous pieces with `F`
continuous at `zStar`, every active selection near `zStar` is already active at `zStar`. -/
theorem eventually_activeSelection_subset_of_continuousAt [TopologicalSpace E]
    [TopologicalSpace G] [T2Space G] [Finite ι] {F : E → G} {pieces : ι → E → G} {zStar : E}
    (hF : ContinuousAt F zStar) (hpieces : ∀ p, ContinuousAt (pieces p) zStar) :
    ∀ᶠ z in 𝓝 zStar, activeSelection F pieces z ⊆ activeSelection F pieces zStar := by
  have hnot : ∀ p : ι, ∀ᶠ z in 𝓝 zStar,
      p ∉ activeSelection F pieces zStar → p ∉ activeSelection F pieces z := fun p ↦ by
    by_cases hp : p ∈ activeSelection F pieces zStar
    · exact Eventually.of_forall fun _ h ↦ absurd hp h
    · exact ((hF.prodMk (hpieces p)).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hp)).mono
        fun _ hne _ hpz ↦ hne hpz
  exact (Filter.eventually_all.2 hnot).mono fun _ hz p hp ↦
    by_contra fun hnot_p ↦ hz p hnot_p hp

section SubproblemNormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Feasibility of `(η, d)` for the LP-Newton subproblem at `z` with Jacobian `J` over `Ω`. -/
def LPNewtonSubproblemFeasible (F : E → G) (Ω : Set E) (z : E) (J : E →L[ℝ] G) (η : ℝ)
    (d : E) : Prop :=
  ‖F z + J d‖ ≤ η * ‖F z‖ ^ 2 ∧ ‖d‖ ≤ η * ‖F z‖ ∧ z + d ∈ Ω

/-- Definitional equality unfolding `Optimization.LPNewtonSubproblemFeasible`. -/
lemma lpNewtonSubproblemFeasible_def (F : E → G) (Ω : Set E) (z : E) (J : E →L[ℝ] G) (η : ℝ)
    (d : E) :
    LPNewtonSubproblemFeasible F Ω z J η d =
      (‖F z + J d‖ ≤ η * ‖F z‖ ^ 2 ∧ ‖d‖ ≤ η * ‖F z‖ ∧ z + d ∈ Ω) := rfl

/-- Simplification characterization of `Optimization.LPNewtonSubproblemFeasible`. -/
@[simp, grind =]
lemma lpNewtonSubproblemFeasible_iff {F : E → G} {Ω : Set E} {z : E} {J : E →L[ℝ] G} {η : ℝ}
    {d : E} :
    LPNewtonSubproblemFeasible F Ω z J η d ↔
      ‖F z + J d‖ ≤ η * ‖F z‖ ^ 2 ∧ ‖d‖ ≤ η * ‖F z‖ ∧ z + d ∈ Ω := Iff.rfl

/-- Any feasible multiplier `η` at a non-root point `F z ≠ 0` is nonnegative. -/
theorem LPNewtonSubproblemFeasible.nonneg_of_ne_zero {F : E → G} {Ω : Set E} {z : E}
    {J : E →L[ℝ] G} {η : ℝ} {d : E} (hne : F z ≠ 0)
    (h : LPNewtonSubproblemFeasible F Ω z J η d) : 0 ≤ η := by
  have hnorm : 0 < ‖F z‖ := norm_pos_iff.mpr hne
  exact nonneg_of_mul_nonneg_left ((norm_nonneg d).trans h.2.1) hnorm

/-- Optimality of `(η, d)` for the LP-Newton linear program at `(z, J)`. -/
def IsLPNewtonSubproblemSol (F : E → G) (Ω : Set E) (z : E) (J : E →L[ℝ] G) (η : ℝ)
    (d : E) : Prop :=
  LPNewtonSubproblemFeasible F Ω z J η d ∧
    ∀ η' d', LPNewtonSubproblemFeasible F Ω z J η' d' → η ≤ η'

/-- Definitional equality unfolding `Optimization.IsLPNewtonSubproblemSol`. -/
lemma isLPNewtonSubproblemSol_def (F : E → G) (Ω : Set E) (z : E) (J : E →L[ℝ] G) (η : ℝ)
    (d : E) :
    IsLPNewtonSubproblemSol F Ω z J η d =
      (LPNewtonSubproblemFeasible F Ω z J η d ∧
        ∀ η' d', LPNewtonSubproblemFeasible F Ω z J η' d' → η ≤ η') := rfl

/-- Simplification characterization of `Optimization.IsLPNewtonSubproblemSol`. -/
@[simp, grind =]
lemma isLPNewtonSubproblemSol_iff {F : E → G} {Ω : Set E} {z : E} {J : E →L[ℝ] G} {η : ℝ}
    {d : E} :
    IsLPNewtonSubproblemSol F Ω z J η d ↔
      LPNewtonSubproblemFeasible F Ω z J η d ∧
        ∀ η' d', LPNewtonSubproblemFeasible F Ω z J η' d' → η ≤ η' := Iff.rfl

/-- At any feasible point `z ∈ Ω`, an optimal LP-Newton subproblem solution forces `F z ≠ 0`
(matching the inner stopping rule `‖F z‖ = 0`). -/
theorem IsLPNewtonSubproblemSol.ne_zero_of_mem {F : E → G} {Ω : Set E} {z : E}
    {J : E →L[ℝ] G} {η : ℝ} {d : E} (hz : z ∈ Ω)
    (h : IsLPNewtonSubproblemSol F Ω z J η d) : F z ≠ 0 := by
  intro h0
  have hfeas : LPNewtonSubproblemFeasible F Ω z J (η - 1) 0 := by
    simp [LPNewtonSubproblemFeasible, h0, hz]
  linarith [h.2 (η - 1) 0 hfeas]

/-- At any feasible point `z ∈ Ω`, an optimal LP-Newton subproblem value `η` is nonnegative. -/
theorem IsLPNewtonSubproblemSol.nonneg_of_mem {F : E → G} {Ω : Set E} {z : E}
    {J : E →L[ℝ] G} {η : ℝ} {d : E} (hz : z ∈ Ω)
    (h : IsLPNewtonSubproblemSol F Ω z J η d) : 0 ≤ η :=
  h.1.nonneg_of_ne_zero (h.ne_zero_of_mem hz)

/-- Upper bound on the optimal LP-Newton value `η` from any feasible competitor `(η', d')`. -/
theorem IsLPNewtonSubproblemSol.le_of_feasible {F : E → G} {Ω : Set E} {z : E}
    {J : E →L[ℝ] G} {η : ℝ} {d : E} (h : IsLPNewtonSubproblemSol F Ω z J η d)
    {η' : ℝ} {d' : E} (h' : LPNewtonSubproblemFeasible F Ω z J η' d') : η ≤ η' :=
  h.2 η' d' h'

end SubproblemNormed

section ArmijoDelta

variable [SeminormedAddCommGroup G]

/-- Directional-derivative merit proxy `Δ := -‖F z‖ * (1 - η * ‖F z‖)`. -/
noncomputable def lpNewtonDelta (F : E → G) (z : E) (η : ℝ) : ℝ :=
  -(‖F z‖ * (1 - η * ‖F z‖))

/-- Definitional equality unfolding `Optimization.lpNewtonDelta`. -/
lemma lpNewtonDelta_def (F : E → G) (z : E) (η : ℝ) :
    lpNewtonDelta F z η = -(‖F z‖ * (1 - η * ‖F z‖)) := rfl

/-- Armijo sufficient-decrease bound when `0 ≤ σ₁` and `0 ≤ η`. -/
lemma norm_add_mul_lpNewtonDelta_ge {F : E → G} {z : E} {η σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hη : 0 ≤ η) :
    (1 - σ₁) * ‖F z‖ ≤ ‖F z‖ + σ₁ * lpNewtonDelta F z η := by
  rw [lpNewtonDelta_def]
  have hsq : 0 ≤ σ₁ * η * ‖F z‖ ^ 2 := mul_nonneg (mul_nonneg hσ₁ hη) (sq_nonneg _)
  linarith [show ‖F z‖ + σ₁ * -(‖F z‖ * (1 - η * ‖F z‖)) =
    (1 - σ₁) * ‖F z‖ + σ₁ * η * ‖F z‖ ^ 2 by ring]

end ArmijoDelta

section ArmijoStep

variable [AddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup G]

/-- Armijo sufficient-decrease condition at exponent `m` with backtracking factor `θ` and parameter
`σ₁`. -/
def SatisfiesArmijoCondition (F : E → G) (z d : E) (η σ₁ θ : ℝ) (m : ℕ) : Prop :=
  ‖F (z + (θ ^ m) • d)‖ ≤ ‖F z‖ + σ₁ * (θ ^ m) * lpNewtonDelta F z η

/-- Definitional equality unfolding `Optimization.SatisfiesArmijoCondition`. -/
lemma satisfiesArmijoCondition_def (F : E → G) (z d : E) (η σ₁ θ : ℝ) (m : ℕ) :
    SatisfiesArmijoCondition F z d η σ₁ θ m =
      (‖F (z + (θ ^ m) • d)‖ ≤ ‖F z‖ + σ₁ * (θ ^ m) * lpNewtonDelta F z η) := rfl

/-- Simplification characterization of `Optimization.SatisfiesArmijoCondition`. -/
@[simp, grind =]
lemma satisfiesArmijoCondition_iff {F : E → G} {z d : E} {η σ₁ θ : ℝ} {m : ℕ} :
    SatisfiesArmijoCondition F z d η σ₁ θ m ↔
      ‖F (z + (θ ^ m) • d)‖ ≤ ‖F z‖ + σ₁ * (θ ^ m) * lpNewtonDelta F z η := Iff.rfl

/-- Unit-step (`m = 0`) Armijo acceptance characterization. -/
lemma satisfiesArmijoCondition_zero_iff {F : E → G} {z d : E} {η σ₁ θ : ℝ} :
    SatisfiesArmijoCondition F z d η σ₁ θ 0 ↔
      ‖F (z + d)‖ ≤ ‖F z‖ + σ₁ * lpNewtonDelta F z η := by
  simp [SatisfiesArmijoCondition]

/-- Minimal nonnegative integer `m` satisfying the Armijo condition. -/
def IsMinArmijoStep (F : E → G) (z d : E) (η σ₁ θ : ℝ) (m : ℕ) : Prop :=
  SatisfiesArmijoCondition F z d η σ₁ θ m ∧
    ∀ m' < m, ¬ SatisfiesArmijoCondition F z d η σ₁ θ m'

/-- Definitional equality unfolding `Optimization.IsMinArmijoStep`. -/
lemma isMinArmijoStep_def (F : E → G) (z d : E) (η σ₁ θ : ℝ) (m : ℕ) :
    IsMinArmijoStep F z d η σ₁ θ m =
      (SatisfiesArmijoCondition F z d η σ₁ θ m ∧
        ∀ m' < m, ¬ SatisfiesArmijoCondition F z d η σ₁ θ m') := rfl

/-- Simplification characterization of `Optimization.IsMinArmijoStep`. -/
@[simp, grind =]
lemma isMinArmijoStep_iff {F : E → G} {z d : E} {η σ₁ θ : ℝ} {m : ℕ} :
    IsMinArmijoStep F z d η σ₁ θ m ↔
      SatisfiesArmijoCondition F z d η σ₁ θ m ∧
        ∀ m' < m, ¬ SatisfiesArmijoCondition F z d η σ₁ θ m' := Iff.rfl

/-- Whenever the unit step `m = 0` satisfies the Armijo condition, it is the minimal Armijo step. -/
lemma isMinArmijoStep_zero_iff {F : E → G} {z d : E} {η σ₁ θ : ℝ} :
    IsMinArmijoStep F z d η σ₁ θ 0 ↔ SatisfiesArmijoCondition F z d η σ₁ θ 0 := by
  simp [IsMinArmijoStep]

/-- Forcing `m = 0` from unit-step Armijo acceptance. -/
theorem IsMinArmijoStep.eq_zero_of_zero {F : E → G} {z d : E} {η σ₁ θ : ℝ} {m : ℕ}
    (hmin : IsMinArmijoStep F z d η σ₁ θ m)
    (h0 : SatisfiesArmijoCondition F z d η σ₁ θ 0) : m = 0 := by
  by_contra hne
  exact hmin.2 0 (Nat.pos_of_ne_zero hne) h0

end ArmijoStep

section TrajectoryNormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A trajectory `(z, p, η, d, m)` generated by the LP-Newton method on `F` over `Ω` with active
selection indices `p k`, optimal subproblem pairs `(η k, d k)`, minimal Armijo backtracking
exponents `m k`, and updates `z (k + 1) = z k + (θ ^ m k) • d k`. -/
def IsLPNewtonTrajectory (F : E → G) (pieces : ι → E → G) (Ω : Set E) (σ₁ θ : ℝ)
    (z : ℕ → E) (p : ℕ → ι) (η : ℕ → ℝ) (d : ℕ → E) (m : ℕ → ℕ) : Prop :=
  ∀ k : ℕ,
    z k ∈ Ω ∧
    p k ∈ activeSelection F pieces (z k) ∧
    IsLPNewtonSubproblemSol F Ω (z k) (fderiv ℝ (pieces (p k)) (z k)) (η k) (d k) ∧
    IsMinArmijoStep F (z k) (d k) (η k) σ₁ θ (m k) ∧
    z (k + 1) = z k + (θ ^ m k) • d k

/-- Definitional equality unfolding `Optimization.IsLPNewtonTrajectory`. -/
lemma isLPNewtonTrajectory_def (F : E → G) (pieces : ι → E → G) (Ω : Set E) (σ₁ θ : ℝ)
    (z : ℕ → E) (p : ℕ → ι) (η : ℕ → ℝ) (d : ℕ → E) (m : ℕ → ℕ) :
    IsLPNewtonTrajectory F pieces Ω σ₁ θ z p η d m =
      (∀ k : ℕ,
        z k ∈ Ω ∧
        p k ∈ activeSelection F pieces (z k) ∧
        IsLPNewtonSubproblemSol F Ω (z k) (fderiv ℝ (pieces (p k)) (z k)) (η k) (d k) ∧
        IsMinArmijoStep F (z k) (d k) (η k) σ₁ θ (m k) ∧
        z (k + 1) = z k + (θ ^ m k) • d k) := rfl

/-- Simplification characterization of `Optimization.IsLPNewtonTrajectory`. -/
@[simp, grind =]
lemma isLPNewtonTrajectory_iff {F : E → G} {pieces : ι → E → G} {Ω : Set E} {σ₁ θ : ℝ}
    {z : ℕ → E} {p : ℕ → ι} {η : ℕ → ℝ} {d : ℕ → E} {m : ℕ → ℕ} :
    IsLPNewtonTrajectory F pieces Ω σ₁ θ z p η d m ↔
      ∀ k : ℕ,
        z k ∈ Ω ∧
        p k ∈ activeSelection F pieces (z k) ∧
        IsLPNewtonSubproblemSol F Ω (z k) (fderiv ℝ (pieces (p k)) (z k)) (η k) (d k) ∧
        IsMinArmijoStep F (z k) (d k) (η k) σ₁ θ (m k) ∧
        z (k + 1) = z k + (θ ^ m k) • d k := Iff.rfl

/-- Constructor for `IsLPNewtonTrajectory` on convex feasible sets `Ω`: starting at `z 0 ∈ Ω`
with `0 ≤ θ ≤ 1` automatically keeps all subsequent iterates in `Ω`. -/
theorem isLPNewtonTrajectory_of_convex {F : E → G} {pieces : ι → E → G} {Ω : Set E} {σ₁ θ : ℝ}
    (hΩ : Convex ℝ Ω) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {z : ℕ → E} {p : ℕ → ι} {η : ℕ → ℝ} {d : ℕ → E} {m : ℕ → ℕ}
    (hz₀ : z 0 ∈ Ω)
    (hstep : ∀ k : ℕ,
      p k ∈ activeSelection F pieces (z k) ∧
      IsLPNewtonSubproblemSol F Ω (z k) (fderiv ℝ (pieces (p k)) (z k)) (η k) (d k) ∧
      IsMinArmijoStep F (z k) (d k) (η k) σ₁ θ (m k) ∧
      z (k + 1) = z k + (θ ^ m k) • d k) :
    IsLPNewtonTrajectory F pieces Ω σ₁ θ z p η d m := by
  have hmem : ∀ k : ℕ, z k ∈ Ω := by
    intro k
    induction k with
    | zero => exact hz₀
    | succ k ih =>
      obtain ⟨_, hsol, _, hupd⟩ := hstep k
      have hzd : z k + d k ∈ Ω := hsol.1.2.2
      have hpow₀ : 0 ≤ θ ^ m k := pow_nonneg hθ₀ _
      have hpow₁ : θ ^ m k ≤ 1 := pow_le_one₀ hθ₀ hθ₁
      have hcomb : (1 - θ ^ m k) • z k + (θ ^ m k) • (z k + d k) ∈ Ω :=
        hΩ ih hzd (sub_nonneg.mpr hpow₁) hpow₀ (sub_add_cancel _ _)
      have heq : (1 - θ ^ m k) • z k + (θ ^ m k) • (z k + d k) = z (k + 1) := by
        rw [hupd, sub_smul, one_smul, smul_add]; abel
      rwa [heq] at hcomb
  exact fun k ↦ ⟨hmem k, hstep k⟩

end TrajectoryNormed

end Definitions

/-! ### 2. Local Q-Quadratic Convergence of the LP-Newton Method -/

section Convergence

variable {E G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma segment_mem_ball_of_half {zStar z : E} {ρ : ℝ}
    (hz : z ∈ Metric.ball zStar (ρ / 2)) :
    ∀ t ∈ Icc (0 : ℝ) 1, zStar + t • (z - zStar) ∈ Metric.ball zStar ρ := by
  intro t ht
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  have hρ : 0 < ρ := by
    have : 0 ≤ dist z zStar := dist_nonneg
    linarith [Metric.mem_ball.mp hz]
  have h1 : t * ‖z - zStar‖ ≤ 1 * ‖z - zStar‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  rw [one_mul] at h1
  have h2 : ‖z - zStar‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  linarith

private lemma segment_mem_ball_between {zStar x y : E} {ρ : ℝ}
    (hx : x ∈ Metric.ball zStar ρ) (hy : y ∈ Metric.ball zStar ρ) :
    ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Metric.ball zStar ρ := by
  intro t ht
  have hmem : (1 - t) • x + t • y ∈ Metric.ball zStar ρ :=
    (convex_ball zStar ρ) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have heq : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rwa [heq] at hmem

/-- Local Q-quadratic convergence and unit-step acceptance of the LP-Newton method over general
real normed spaces under uniform Lipschitz Fréchet derivatives and uniformly bounded-below active
piece Jacobians at the root `zStar ∈ Ω`. -/
theorem tendsto_lpNewton_quadratic_of_lipschitzFDeriv [Finite ι]
    {F : E → G} {pieces : ι → E → G} {Ω : Set E} {zStar : E} {ρ L σ σ₁ θ : ℝ}
    (hzStar : zStar ∈ Ω) (hFzStar : F zStar = 0)
    (hselect : ∀ z ∈ Ω, ∃ p : ι, F z = pieces p z)
    (hF_cont : ContinuousAt F zStar) (hp_cont : ∀ p : ι, ContinuousAt (pieces p) zStar)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdiff : ∀ p ∈ activeSelection F pieces zStar,
      ∀ z ∈ Metric.ball zStar ρ, DifferentiableAt ℝ (pieces p) z)
    (hlip : ∀ p ∈ activeSelection F pieces zStar,
      ∀ x ∈ Metric.ball zStar ρ, ∀ y ∈ Metric.ball zStar ρ,
        ‖fderiv ℝ (pieces p) x - fderiv ℝ (pieces p) y‖ ≤ L * ‖x - y‖)
    (hσ : 0 < σ)
    (hbound : ∀ p ∈ activeSelection F pieces zStar, ∀ h : E,
      σ * ‖h‖ ≤ ‖fderiv ℝ (pieces p) zStar h‖)
    (hσ₁ : 0 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ r > 0, ∃ C > 0, ∀ {z : ℕ → E} {p : ℕ → ι} {η : ℕ → ℝ} {d : ℕ → E} {m : ℕ → ℕ},
      IsLPNewtonTrajectory F pieces Ω σ₁ θ z p η d m → z 0 ∈ Metric.ball zStar r →
        Tendsto z atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
          (∀ k, m k = 0) ∧ (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 2) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let A : Set ι := activeSelection F pieces zStar
  have hsub_nhds : ∀ᶠ z in 𝓝 zStar, activeSelection F pieces z ⊆ A :=
    eventually_activeSelection_subset_of_continuousAt hF_cont hp_cont
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hsub_nhds
  let M₀ : ℝ := 1 + ∑ p : ι, ‖fderiv ℝ (pieces p) zStar‖
  have hM₀_pos : 0 < M₀ := by
    have hsum_nn : 0 ≤ ∑ p : ι, ‖fderiv ℝ (pieces p) zStar‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hM₀_bound : ∀ p : ι, ‖fderiv ℝ (pieces p) zStar‖ ≤ M₀ := fun p ↦ by
    have hle : ‖fderiv ℝ (pieces p) zStar‖ ≤ ∑ q : ι, ‖fderiv ℝ (pieces q) zStar‖ :=
      Finset.single_le_sum (f := fun q : ι ↦ ‖fderiv ℝ (pieces q) zStar‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)
    linarith
  let r₁ : ℝ := min r₀ (min (ρ / 2) (σ / (2 * (L + 1))))
  have hr₁_pos : 0 < r₁ :=
    lt_min hr₀ (lt_min (half_pos hρ) (div_pos hσ (by linarith)))
  let c₀ : ℝ := 4 / (3 * σ)
  have hc₀_pos : 0 < c₀ := div_pos (by norm_num) (by linarith)
  let M_F : ℝ := M₀ + σ / 4
  have hM_F_pos : 0 < M_F := by positivity
  have hpiece_bounds : ∀ p ∈ A, ∀ z ∈ Metric.ball zStar r₁,
      ‖z - zStar‖ ≤ c₀ * ‖pieces p z‖ ∧ ‖pieces p z‖ ≤ M_F * ‖z - zStar‖ := by
    intro p hp z hz
    have hp0 : pieces p zStar = 0 := by simpa [A, hFzStar] using hp.symm
    have hz_half : z ∈ Metric.ball zStar (ρ / 2) := by
      have : r₁ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact Metric.ball_subset_ball this hz
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, zStar + t • (z - zStar) ∈ Metric.ball zStar ρ :=
      segment_mem_ball_of_half hz_half
    have htay := norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one hseg
      (hdiff p hp) (hlip p hp)
    simp only [one_smul, add_sub_cancel, hp0, sub_zero, one_pow, mul_one] at htay
    have hz_bound : ‖z - zStar‖ ≤ σ / (2 * (L + 1)) := by
      have h1 : ‖z - zStar‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact h1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrem : (L / 2) * ‖z - zStar‖ ^ 2 ≤ (σ / 4) * ‖z - zStar‖ := by
      have hL1 : L / 2 ≤ (L + 1) / 2 := by linarith
      have hmul : (L / 2) * ‖z - zStar‖ ≤ (L + 1) / 2 * (σ / (2 * (L + 1))) :=
        mul_le_mul hL1 hz_bound (norm_nonneg _) (by linarith)
      have hq : (L + 1) / 2 * (σ / (2 * (L + 1))) = σ / 4 := by
        have hne : L + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hq] at hmul
      calc (L / 2) * ‖z - zStar‖ ^ 2
          = ((L / 2) * ‖z - zStar‖) * ‖z - zStar‖ := by ring
        _ ≤ (σ / 4) * ‖z - zStar‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    have hdiff_le : ‖pieces p z - fderiv ℝ (pieces p) zStar (z - zStar)‖ ≤
        (σ / 4) * ‖z - zStar‖ := htay.trans hrem
    have hlow_deriv : σ * ‖z - zStar‖ ≤ ‖fderiv ℝ (pieces p) zStar (z - zStar)‖ :=
      hbound p hp (z - zStar)
    have htri1 : ‖fderiv ℝ (pieces p) zStar (z - zStar)‖ ≤
        ‖pieces p z‖ + ‖pieces p z - fderiv ℝ (pieces p) zStar (z - zStar)‖ := by
      have h1 := norm_sub_le (pieces p z) (pieces p z - fderiv ℝ (pieces p) zStar (z - zStar))
      simpa using h1
    have hlow : (3 * σ / 4) * ‖z - zStar‖ ≤ ‖pieces p z‖ := by linarith
    have hlow' : ‖z - zStar‖ ≤ c₀ * ‖pieces p z‖ := by
      dsimp only [c₀]
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hcalc : (4 / (3 * σ)) * ((3 * σ / 4) * ‖z - zStar‖) = ‖z - zStar‖ := by
        field_simp [hσ_ne]
      calc ‖z - zStar‖ = (4 / (3 * σ)) * ((3 * σ / 4) * ‖z - zStar‖) := hcalc.symm
        _ ≤ (4 / (3 * σ)) * ‖pieces p z‖ := mul_le_mul_of_nonneg_left hlow (by positivity)
    have hup_deriv : ‖fderiv ℝ (pieces p) zStar (z - zStar)‖ ≤ M₀ * ‖z - zStar‖ := by
      exact ((fderiv ℝ (pieces p) zStar).le_opNorm (z - zStar)).trans
        (mul_le_mul_of_nonneg_right (hM₀_bound p) (norm_nonneg _))
    have htri2 : ‖pieces p z‖ ≤
        ‖fderiv ℝ (pieces p) zStar (z - zStar)‖ +
          ‖pieces p z - fderiv ℝ (pieces p) zStar (z - zStar)‖ := by
      have h2 := norm_add_le (fderiv ℝ (pieces p) zStar (z - zStar))
        (pieces p z - fderiv ℝ (pieces p) zStar (z - zStar))
      simpa using h2
    have hup' : ‖pieces p z‖ ≤ M_F * ‖z - zStar‖ := by
      dsimp only [M_F]; linarith
    exact ⟨hlow', hup'⟩
  let C_η : ℝ := max c₀ ((L / 2) * c₀ ^ 2)
  have hC_η_pos : 0 < C_η := lt_of_lt_of_le hc₀_pos (le_max_left _ _)
  let C_p : ℝ := C_η * M_F ^ 2 + (L / 2) * (C_η * M_F) ^ 2
  have hC_p_pos : 0 < C_p := by positivity
  let C_z : ℝ := c₀ * C_p
  have hC_z_pos : 0 < C_z := mul_pos hc₀_pos hC_p_pos
  let C_F : ℝ := M_F * C_z * c₀ ^ 2
  have hC_F_nn : 0 ≤ C_F := by positivity
  let r : ℝ := min (r₁ / (1 + C_η * M_F))
    (min (1 / (2 * (C_z + 1))) ((1 - σ₁) / (C_F * M_F + 1)))
  have hr_pos : 0 < r :=
    lt_min (div_pos hr₁_pos (by positivity))
      (lt_min (div_pos zero_lt_one (by linarith))
        (div_pos (sub_pos.mpr hσ₁_lt) (by positivity)))
  refine ⟨r, hr_pos, C_z, hC_z_pos, ?_⟩
  intro z p η d m htraj hz0
  have h_r_le_r1 : r ≤ r₁ := by
    have h1 : 1 ≤ 1 + C_η * M_F := le_add_of_nonneg_right (mul_nonneg hC_η_pos.le hM_F_pos.le)
    have h2 : r₁ / (1 + C_η * M_F) ≤ r₁ := div_le_self hr₁_pos.le h1
    exact (min_le_left _ _).trans h2
  have hstep : ∀ z0 ∈ Ω, z0 ∈ Metric.ball zStar r →
      ∀ p0 ∈ activeSelection F pieces z0, ∀ η0 d0 m0,
        IsLPNewtonSubproblemSol F Ω z0 (fderiv ℝ (pieces p0) z0) η0 d0 →
        IsMinArmijoStep F z0 d0 η0 σ₁ θ m0 →
        m0 = 0 ∧ z0 + d0 ∈ Metric.ball zStar r ∧
          ‖(z0 + d0) - zStar‖ ≤ C_z * ‖z0 - zStar‖ ^ 2 ∧
          ‖(z0 + d0) - zStar‖ ≤ (1 / 2) * ‖z0 - zStar‖ := by
    intro z0 hz0_mem hz0_ball p0 hp0 η0 d0 m0 hsol hmin
    have hz0_r1 : z0 ∈ Metric.ball zStar r₁ := Metric.ball_subset_ball h_r_le_r1 hz0_ball
    have hz0_r0 : z0 ∈ Metric.ball zStar r₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hz0_r1
    have hz0_ρ : z0 ∈ Metric.ball zStar ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by linarith))) hz0_r1
    have hp0A : p0 ∈ A := hr₀_sub hz0_r0 hp0
    have hF0_eq : F z0 = pieces p0 z0 := hp0
    have hz0_F := hpiece_bounds p0 hp0A z0 hz0_r1
    rw [← hF0_eq] at hz0_F
    have hcomp_feas : LPNewtonSubproblemFeasible F Ω z0 (fderiv ℝ (pieces p0) z0) C_η
        (zStar - z0) := by
      refine ⟨?_, ?_, ?_⟩
      · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z0 + t • (zStar - z0) ∈ Metric.ball zStar ρ :=
          segment_mem_ball_between hz0_ρ (Metric.mem_ball_self hρ)
        have htay := norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one hseg
          (hdiff p0 hp0A) (hlip p0 hp0A)
        have hp0_star : pieces p0 zStar = 0 := by simpa [A, hFzStar] using hp0A.symm
        simp only [one_smul, add_sub_cancel, hp0_star, ← hF0_eq, zero_sub, one_pow,
          mul_one] at htay
        have heq_neg : ‖-F z0 - (fderiv ℝ (pieces p0) z0) (zStar - z0)‖ =
            ‖F z0 + (fderiv ℝ (pieces p0) z0) (zStar - z0)‖ := by
          rw [show -F z0 - (fderiv ℝ (pieces p0) z0) (zStar - z0) =
            -(F z0 + (fderiv ℝ (pieces p0) z0) (zStar - z0)) by abel, norm_neg]
        rw [heq_neg] at htay
        calc ‖F z0 + (fderiv ℝ (pieces p0) z0) (zStar - z0)‖
            ≤ (L / 2) * ‖zStar - z0‖ ^ 2 := htay
          _ = (L / 2) * ‖z0 - zStar‖ ^ 2 := by rw [norm_sub_rev]
          _ ≤ (L / 2) * (c₀ * ‖F z0‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz0_F.1 2)
              (by linarith)
          _ = ((L / 2) * c₀ ^ 2) * ‖F z0‖ ^ 2 := by ring
          _ ≤ C_η * ‖F z0‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      · rw [norm_sub_rev]
        exact hz0_F.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · simpa using hzStar
    have hη_le : η0 ≤ C_η := hsol.le_of_feasible hcomp_feas
    have hη_nn : 0 ≤ η0 := hsol.nonneg_of_mem hz0_mem
    have hd_norm : ‖d0‖ ≤ C_η * M_F * ‖z0 - zStar‖ := by
      calc ‖d0‖ ≤ η0 * ‖F z0‖ := hsol.1.2.1
        _ ≤ C_η * ‖F z0‖ := mul_le_mul_of_nonneg_right hη_le (norm_nonneg _)
        _ ≤ C_η * (M_F * ‖z0 - zStar‖) := mul_le_mul_of_nonneg_left hz0_F.2 hC_η_pos.le
        _ = C_η * M_F * ‖z0 - zStar‖ := by ring
    have hz0d_r1 : z0 + d0 ∈ Metric.ball zStar r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hz0_lt : ‖z0 - zStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz0_ball
      have hr_bound : r ≤ r₁ / (1 + C_η * M_F) := min_le_left _ _
      have hr1_bound : (1 + C_η * M_F) * r ≤ r₁ :=
        (le_div_iff₀' (by positivity : 0 < 1 + C_η * M_F)).mp hr_bound
      calc ‖(z0 + d0) - zStar‖ = ‖(z0 - zStar) + d0‖ := by rw [add_sub_right_comm]
        _ ≤ ‖z0 - zStar‖ + ‖d0‖ := norm_add_le _ _
        _ ≤ ‖z0 - zStar‖ + C_η * M_F * ‖z0 - zStar‖ := add_le_add le_rfl hd_norm
        _ = (1 + C_η * M_F) * ‖z0 - zStar‖ := by ring
        _ < (1 + C_η * M_F) * r := mul_lt_mul_of_pos_left hz0_lt (by positivity)
        _ ≤ r₁ := hr1_bound
    have hz0d_ρ : z0 + d0 ∈ Metric.ball zStar ρ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by linarith))) hz0d_r1
    have hpd : ‖pieces p0 (z0 + d0)‖ ≤ C_p * ‖z0 - zStar‖ ^ 2 := by
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z0 + t • d0 ∈ Metric.ball zStar ρ := by
        simpa [add_sub_cancel_left] using segment_mem_ball_between hz0_ρ hz0d_ρ
      have htay := norm_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one hseg
        (hdiff p0 hp0A) (hlip p0 hp0A)
      simp only [one_smul, one_pow, mul_one] at htay
      have htri : ‖pieces p0 (z0 + d0)‖ ≤
          ‖pieces p0 (z0 + d0) - pieces p0 z0 - (fderiv ℝ (pieces p0) z0) d0‖ +
            ‖pieces p0 z0 + (fderiv ℝ (pieces p0) z0) d0‖ := by
        have h := norm_add_le
          (pieces p0 (z0 + d0) - pieces p0 z0 - (fderiv ℝ (pieces p0) z0) d0)
          (pieces p0 z0 + (fderiv ℝ (pieces p0) z0) d0)
        simpa [sub_add_cancel] using h
      have hlin : ‖pieces p0 z0 + (fderiv ℝ (pieces p0) z0) d0‖ ≤
          C_η * M_F ^ 2 * ‖z0 - zStar‖ ^ 2 := by
        rw [← hF0_eq]
        calc ‖F z0 + (fderiv ℝ (pieces p0) z0) d0‖
            ≤ η0 * ‖F z0‖ ^ 2 := hsol.1.1
          _ ≤ C_η * ‖F z0‖ ^ 2 := mul_le_mul_of_nonneg_right hη_le (sq_nonneg _)
          _ ≤ C_η * (M_F * ‖z0 - zStar‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz0_F.2 2)
              hC_η_pos.le
          _ = C_η * M_F ^ 2 * ‖z0 - zStar‖ ^ 2 := by ring
      have hquad : (L / 2) * ‖d0‖ ^ 2 ≤ (L / 2) * (C_η * M_F) ^ 2 * ‖z0 - zStar‖ ^ 2 := by
        calc (L / 2) * ‖d0‖ ^ 2
            ≤ (L / 2) * (C_η * M_F * ‖z0 - zStar‖) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd_norm 2)
                (by linarith)
          _ = (L / 2) * (C_η * M_F) ^ 2 * ‖z0 - zStar‖ ^ 2 := by ring
      calc ‖pieces p0 (z0 + d0)‖
          ≤ (L / 2) * ‖d0‖ ^ 2 + C_η * M_F ^ 2 * ‖z0 - zStar‖ ^ 2 :=
            htri.trans (add_le_add htay hlin)
        _ ≤ (L / 2) * (C_η * M_F) ^ 2 * ‖z0 - zStar‖ ^ 2 +
              C_η * M_F ^ 2 * ‖z0 - zStar‖ ^ 2 := add_le_add hquad le_rfl
        _ = C_p * ‖z0 - zStar‖ ^ 2 := by dsimp only [C_p]; ring
    have hz0d_quad : ‖(z0 + d0) - zStar‖ ≤ C_z * ‖z0 - zStar‖ ^ 2 := by
      have h1 := (hpiece_bounds p0 hp0A (z0 + d0) hz0d_r1).1
      calc ‖(z0 + d0) - zStar‖ ≤ c₀ * ‖pieces p0 (z0 + d0)‖ := h1
        _ ≤ c₀ * (C_p * ‖z0 - zStar‖ ^ 2) := mul_le_mul_of_nonneg_left hpd hc₀_pos.le
        _ = C_z * ‖z0 - zStar‖ ^ 2 := by dsimp only [C_z]; ring
    have hz0_lt : ‖z0 - zStar‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz0_ball
    have hhalf_le : C_z * ‖z0 - zStar‖ ≤ 1 / 2 := by
      have hr_le : r ≤ 1 / (2 * (C_z + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hCz1 : 2 * C_z * r ≤ 1 := by
        have h' : (2 * (C_z + 1)) * r ≤ 1 :=
          (le_div_iff₀' (by linarith : 0 < 2 * (C_z + 1))).mp hr_le
        linarith
      have h1 : C_z * ‖z0 - zStar‖ ≤ C_z * r := mul_le_mul_of_nonneg_left hz0_lt.le hC_z_pos.le
      linarith
    have hz0d_half : ‖(z0 + d0) - zStar‖ ≤ (1 / 2) * ‖z0 - zStar‖ := by
      calc ‖(z0 + d0) - zStar‖ ≤ C_z * ‖z0 - zStar‖ ^ 2 := hz0d_quad
        _ = (C_z * ‖z0 - zStar‖) * ‖z0 - zStar‖ := by ring
        _ ≤ (1 / 2) * ‖z0 - zStar‖ := mul_le_mul_of_nonneg_right hhalf_le (norm_nonneg _)
    have hz0d_ball : z0 + d0 ∈ Metric.ball zStar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      by_cases h0 : ‖z0 - zStar‖ = 0
      · have : ‖(z0 + d0) - zStar‖ = 0 :=
          le_antisymm (by simpa [h0] using hz0d_half) (norm_nonneg _)
        rwa [this]
      · have hpos : 0 < ‖z0 - zStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        linarith
    obtain ⟨q, hq_eq⟩ := hselect (z0 + d0) hsol.1.2.2
    have hz0d_r0 : z0 + d0 ∈ Metric.ball zStar r₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hz0d_r1
    have hqA : q ∈ A := hr₀_sub hz0d_r0 hq_eq
    have hFq : ‖F (z0 + d0)‖ ≤ M_F * ‖(z0 + d0) - zStar‖ := by
      rw [hq_eq]
      exact (hpiece_bounds q hqA (z0 + d0) hz0d_r1).2
    have hF_quad : ‖F (z0 + d0)‖ ≤ C_F * ‖F z0‖ ^ 2 := by
      calc ‖F (z0 + d0)‖ ≤ M_F * ‖(z0 + d0) - zStar‖ := hFq
        _ ≤ M_F * (C_z * ‖z0 - zStar‖ ^ 2) := mul_le_mul_of_nonneg_left hz0d_quad hM_F_pos.le
        _ ≤ M_F * (C_z * (c₀ * ‖F z0‖) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz0_F.1 2)
              hC_z_pos.le) hM_F_pos.le
        _ = C_F * ‖F z0‖ ^ 2 := by dsimp only [C_F]; ring
    have hArmijo0 : SatisfiesArmijoCondition F z0 d0 η0 σ₁ θ 0 := by
      rw [satisfiesArmijoCondition_zero_iff]
      have hr_arm : r ≤ (1 - σ₁) / (C_F * M_F + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hprod : (C_F * M_F + 1) * r ≤ 1 - σ₁ :=
        (le_div_iff₀' (by positivity : 0 < C_F * M_F + 1)).mp hr_arm
      have hCF_Fz : C_F * ‖F z0‖ ≤ 1 - σ₁ := by
        calc C_F * ‖F z0‖ ≤ C_F * (M_F * ‖z0 - zStar‖) :=
              mul_le_mul_of_nonneg_left hz0_F.2 hC_F_nn
          _ ≤ C_F * (M_F * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz0_lt.le hM_F_pos.le) hC_F_nn
          _ ≤ (C_F * M_F + 1) * r := by nlinarith [hr_pos]
          _ ≤ 1 - σ₁ := hprod
      have h1 : ‖F (z0 + d0)‖ ≤ (1 - σ₁) * ‖F z0‖ := by
        calc ‖F (z0 + d0)‖ ≤ C_F * ‖F z0‖ ^ 2 := hF_quad
          _ = (C_F * ‖F z0‖) * ‖F z0‖ := by ring
          _ ≤ (1 - σ₁) * ‖F z0‖ := mul_le_mul_of_nonneg_right hCF_Fz (norm_nonneg _)
      exact h1.trans (norm_add_mul_lpNewtonDelta_ge hσ₁.le hη_nn)
    exact ⟨hmin.eq_zero_of_zero hArmijo0, hz0d_ball, hz0d_quad, hz0d_half⟩
  have hind : ∀ k : ℕ, z k ∈ Metric.ball zStar r ∧ m k = 0 ∧
      ‖z (k + 1) - zStar‖ ≤ C_z * ‖z k - zStar‖ ^ 2 ∧
      ‖z (k + 1) - zStar‖ ≤ (1 / 2) * ‖z k - zStar‖ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hz_mem, hp_mem, hsol, hmin, hupd⟩ := htraj 0
      obtain ⟨hm0, _, hquad, hhalf⟩ := hstep (z 0) hz_mem hz0 (p 0) hp_mem (η 0) (d 0) (m 0)
        hsol hmin
      have hz1_eq : z 1 = z 0 + d 0 := by rw [hupd, hm0, pow_zero, one_smul]
      rw [← hz1_eq] at hquad hhalf
      exact ⟨hz0, hm0, hquad, hhalf⟩
    | succ k ih =>
      obtain ⟨hz_k_ball, hm_k, _, _⟩ := ih
      obtain ⟨hz_k_mem, hp_k_mem, hsol_k, hmin_k, hupd_k⟩ := htraj k
      have hzk1_ball : z (k + 1) ∈ Metric.ball zStar r := by
        have hstep_k := hstep (z k) hz_k_mem hz_k_ball (p k) hp_k_mem (η k) (d k) (m k)
          hsol_k hmin_k
        have heq : z (k + 1) = z k + d k := by rw [hupd_k, hm_k, pow_zero, one_smul]
        simpa [heq] using hstep_k.2.1
      obtain ⟨hz_mem, hp_mem, hsol, hmin, hupd⟩ := htraj (k + 1)
      obtain ⟨hm1, _, hquad, hhalf⟩ := hstep (z (k + 1)) hz_mem hzk1_ball (p (k + 1)) hp_mem
        (η (k + 1)) (d (k + 1)) (m (k + 1)) hsol hmin
      have hz2_eq : z (k + 2) = z (k + 1) + d (k + 1) := by rw [hupd, hm1, pow_zero, one_smul]
      rw [← hz2_eq] at hquad hhalf
      exact ⟨hzk1_ball, hm1, hquad, hhalf⟩
  have hlin : ConvergesQLinearlyTo z zStar (1 / 2) :=
    ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using (hind k).2.2.2⟩
  have hlim : Tendsto z atTop (𝓝 zStar) := hlin.tendsto
  have hsup : ConvergesQSuperlinearlyTo z zStar :=
    convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlim (Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using (hind k).2.2.1)
  exact ⟨hlim, hsup, fun k ↦ (hind k).2.1, fun k ↦ (hind k).2.2.1⟩

private lemma exists_lower_bound_of_ker_eq_bot [FiniteDimensional ℝ E]
    {L : E →L[ℝ] G} (hker : LinearMap.ker (L : E →ₗ[ℝ] G) = ⊥) :
    ∃ σ > 0, ∀ h : E, σ * ‖h‖ ≤ ‖L h‖ := by
  by_cases hE : Nontrivial E
  · have hs_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      simp [norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hs_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      hs_cpt.exists_isMinOn hs_ne L.continuous.norm.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
    have hLv₀_pos : 0 < ‖L v₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hv₀_ne ?_
      exact (LinearMap.ker_eq_bot'.mp hker) v₀ h0
    refine ⟨‖L v₀‖, hLv₀_pos, fun h ↦ ?_⟩
    by_cases hh : h = 0
    · simp [hh]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      let u : E := ‖h‖⁻¹ • h
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, norm_inv, inv_mul_cancel₀ hh_pos.ne']
      have hmin : ‖L v₀‖ ≤ ‖L u‖ := hv₀_min hu_mem
      have hLu : ‖L u‖ = ‖h‖⁻¹ * ‖L h‖ := by
        simp [u, map_smul, norm_smul, norm_inv]
      rw [hLu, le_inv_mul_iff₀ hh_pos, mul_comm] at hmin
      exact hmin
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨1, zero_lt_one, fun h ↦ ?_⟩
    rw [Subsingleton.elim h 0, norm_zero, mul_zero]; exact norm_nonneg _

/-- Finite-dimensional `ContDiffAt ℝ 2` and injective-Jacobian (`LinearMap.ker = ⊥`) specialization
of local Q-quadratic convergence and unit-step acceptance for the LP-Newton method. -/
theorem tendsto_lpNewton_quadratic_of_contDiffAt [FiniteDimensional ℝ E] [Finite ι]
    {F : E → G} {pieces : ι → E → G} {Ω : Set E} {zStar : E} {σ₁ θ : ℝ}
    (hzStar : zStar ∈ Ω) (hFzStar : F zStar = 0)
    (hselect : ∀ z ∈ Ω, ∃ p : ι, F z = pieces p z)
    (hF_cont : ContinuousAt F zStar) (hp_cont : ∀ p : ι, ContinuousAt (pieces p) zStar)
    (hp_c2 : ∀ p ∈ activeSelection F pieces zStar, ContDiffAt ℝ 2 (pieces p) zStar)
    (hp_ker : ∀ p ∈ activeSelection F pieces zStar,
      LinearMap.ker (fderiv ℝ (pieces p) zStar : E →ₗ[ℝ] G) = ⊥)
    (hσ₁ : 0 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ r > 0, ∃ C > 0, ∀ {z : ℕ → E} {p : ℕ → ι} {η : ℕ → ℝ} {d : ℕ → E} {m : ℕ → ℕ},
      IsLPNewtonTrajectory F pieces Ω σ₁ θ z p η d m → z 0 ∈ Metric.ball zStar r →
        Tendsto z atTop (𝓝 zStar) ∧ ConvergesQSuperlinearlyTo z zStar ∧
          (∀ k, m k = 0) ∧ (∀ k, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 2) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Nonempty ι := ⟨(hselect zStar hzStar).choose⟩
  have hpiece_loc : ∀ p : ι, ∃ (r_p : ℝ) (L_p : ℝ) (σ_p : ℝ),
      0 < r_p ∧ 0 ≤ L_p ∧ 0 < σ_p ∧
      (p ∈ activeSelection F pieces zStar →
        ∀ z ∈ Metric.ball zStar r_p, DifferentiableAt ℝ (pieces p) z) ∧
      (p ∈ activeSelection F pieces zStar →
        ∀ x ∈ Metric.ball zStar r_p, ∀ y ∈ Metric.ball zStar r_p,
          ‖fderiv ℝ (pieces p) x - fderiv ℝ (pieces p) y‖ ≤ L_p * ‖x - y‖) ∧
      (p ∈ activeSelection F pieces zStar →
        ∀ h : E, σ_p * ‖h‖ ≤ ‖fderiv ℝ (pieces p) zStar h‖) := by
    intro p
    by_cases hp : p ∈ activeSelection F pieces zStar
    · have hc2 := hp_c2 p hp
      have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (pieces p)) zStar :=
        hc2.fderiv_right (m := 1) (by norm_num)
      obtain ⟨K, t, ht_mem, htlip⟩ := hc1.exists_lipschitzOnWith
      have hev_c2 : ∀ᶠ z in 𝓝 zStar, ContDiffAt ℝ 2 (pieces p) z :=
        hc2.eventually (by simp)
      have hev_diff : ∀ᶠ z in 𝓝 zStar, DifferentiableAt ℝ (pieces p) z :=
        hev_c2.mono fun z hz ↦ hz.differentiableAt (by norm_num)
      obtain ⟨r_p, hr_p, hball⟩ := Metric.mem_nhds_iff.mp (hev_diff.and ht_mem)
      obtain ⟨σ_p, hσ_p, hσ_bd⟩ := exists_lower_bound_of_ker_eq_bot (hp_ker p hp)
      refine ⟨r_p, (K : ℝ), σ_p, hr_p, K.coe_nonneg, hσ_p,
        fun _ z hz ↦ (hball hz).1, fun _ x hx y hy ↦ ?_, fun _ ↦ hσ_bd⟩
      simpa only [dist_eq_norm] using htlip.dist_le_mul x (hball hx).2 y (hball hy).2
    · exact ⟨1, 0, 1, zero_lt_one, le_rfl, zero_lt_one, fun h ↦ absurd h hp,
        fun h ↦ absurd h hp, fun h ↦ absurd h hp⟩
  choose r_p L_p σ_p hr_p hL_p hσ_p hdiff_p hlip_p hbd_p using hpiece_loc
  let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : ι ↦ r_p p)
  have hρ : 0 < ρ := by rw [Finset.lt_inf'_iff]; exact fun p _ ↦ hr_p p
  let L : ℝ := ∑ p : ι, L_p p
  have hL : 0 ≤ L := Finset.sum_nonneg fun p _ ↦ hL_p p
  let σ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty σ_p)
  have hσ : 0 < σ := lt_min zero_lt_one (by rw [Finset.lt_inf'_iff]; exact fun p _ ↦ hσ_p p)
  have hdiff : ∀ p ∈ activeSelection F pieces zStar,
      ∀ z ∈ Metric.ball zStar ρ, DifferentiableAt ℝ (pieces p) z := by
    intro p hp z hz
    have hle : ρ ≤ r_p p := Finset.inf'_le _ (Finset.mem_univ p)
    exact hdiff_p p hp z (Metric.ball_subset_ball hle hz)
  have hlip : ∀ p ∈ activeSelection F pieces zStar,
      ∀ x ∈ Metric.ball zStar ρ, ∀ y ∈ Metric.ball zStar ρ,
        ‖fderiv ℝ (pieces p) x - fderiv ℝ (pieces p) y‖ ≤ L * ‖x - y‖ := by
    intro p hp x hx y hy
    have hle : ρ ≤ r_p p := Finset.inf'_le _ (Finset.mem_univ p)
    have hLp : L_p p ≤ L := Finset.single_le_sum (fun q _ ↦ hL_p q) (Finset.mem_univ p)
    exact (hlip_p p hp x (Metric.ball_subset_ball hle hx) y
      (Metric.ball_subset_ball hle hy)).trans (mul_le_mul_of_nonneg_right hLp (norm_nonneg _))
  have hbound : ∀ p ∈ activeSelection F pieces zStar, ∀ h : E,
      σ * ‖h‖ ≤ ‖fderiv ℝ (pieces p) zStar h‖ := by
    intro p hp h
    have hσle : σ ≤ σ_p p := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ p))
    exact (mul_le_mul_of_nonneg_right hσle (norm_nonneg _)).trans (hbd_p p hp h)
  exact tendsto_lpNewton_quadratic_of_lipschitzFDeriv hzStar hFzStar hselect hF_cont hp_cont hρ hL
    hdiff hlip hσ hbound hσ₁ hσ₁_lt

end Convergence

/-! ### 3. Positive and Negative Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private noncomputable def lpnPosSeq : ℕ → ℝ
  | 0 => 1 / 10
  | k + 1 => let a := lpnPosSeq k; (2 * a ^ 2 + a ^ 3) / (1 + 3 * a + a ^ 2)

private lemma lpnPosSeq_bounds (k : ℕ) : 0 < lpnPosSeq k ∧ lpnPosSeq k ≤ 1 / 10 := by
  induction k with
  | zero => simp [lpnPosSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    dsimp only [lpnPosSeq]
    have hden : 0 < 1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2 := by positivity
    refine ⟨div_pos (by positivity) hden, ?_⟩
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (lpnPosSeq k)]

private lemma lpnPosSeq_quad (k : ℕ) :
    lpnPosSeq (k + 1) ≤ 3 * lpnPosSeq k ^ 2 := by
  obtain ⟨hpos, hle⟩ := lpnPosSeq_bounds k
  dsimp only [lpnPosSeq]
  have hden : 1 ≤ 1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2 := by nlinarith
  calc (2 * lpnPosSeq k ^ 2 + lpnPosSeq k ^ 3) / (1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2)
      ≤ 2 * lpnPosSeq k ^ 2 + lpnPosSeq k ^ 3 := div_le_self (by positivity) hden
    _ ≤ 3 * lpnPosSeq k ^ 2 := by nlinarith

private noncomputable def lpnSingSeq : ℕ → ℝ
  | 0 => 1 / 10
  | k + 1 => let a := lpnSingSeq k; a * (1 + a) / (2 + a)

private lemma lpnSingSeq_bounds (k : ℕ) : 0 < lpnSingSeq k ∧ lpnSingSeq k ≤ 1 / 10 := by
  induction k with
  | zero => simp [lpnSingSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := ih
    dsimp only [lpnSingSeq]
    have hden : 0 < 2 + lpnSingSeq k := by linarith
    refine ⟨div_pos (by positivity) hden, ?_⟩
    rw [div_le_iff₀ hden]
    nlinarith

private lemma lpnSingSeq_half_le (k : ℕ) :
    (1 / 2 : ℝ) * lpnSingSeq k ≤ lpnSingSeq (k + 1) := by
  obtain ⟨hpos, _⟩ := lpnSingSeq_bounds k
  dsimp only [lpnSingSeq]
  have hden : 0 < 2 + lpnSingSeq k := by linarith
  rw [le_div_iff₀ hden]
  nlinarith

private lemma lpnSingSeq_le_geom (k : ℕ) :
    lpnSingSeq k ≤ (3 / 5 : ℝ) ^ k * (1 / 10) := by
  induction k with
  | zero => simp [lpnSingSeq]
  | succ k ih =>
    obtain ⟨hpos, hle⟩ := lpnSingSeq_bounds k
    dsimp only [lpnSingSeq]
    have hden : 0 < 2 + lpnSingSeq k := by linarith
    have hstep : lpnSingSeq k * (1 + lpnSingSeq k) / (2 + lpnSingSeq k) ≤
        (3 / 5 : ℝ) * lpnSingSeq k := by
      rw [div_le_iff₀ hden]
      nlinarith
    calc lpnSingSeq k * (1 + lpnSingSeq k) / (2 + lpnSingSeq k)
        ≤ (3 / 5 : ℝ) * lpnSingSeq k := hstep
      _ ≤ (3 / 5 : ℝ) * ((3 / 5 : ℝ) ^ k * (1 / 10)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 / 5 : ℝ) ^ (k + 1) * (1 / 10) := by ring

private lemma fin2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_fin2_pair_eq (a : ℝ) (ha : 0 ≤ a) :
    ‖(![a, 0] : Fin 2 → ℝ)‖ = a := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg ha]
    intro i; fin_cases i <;> simp [abs_of_nonneg ha, ha]
  · simpa [abs_of_nonneg ha] using norm_le_pi_norm (![a, 0] : Fin 2 → ℝ) 0

private lemma fderiv_fin2_pos_piece0 (z : Fin 2 → ℝ) :
    fderiv ℝ (fun w : Fin 2 → ℝ ↦ ![w 0 + w 0 ^ 2, w 1]) z =
      ContinuousLinearMap.pi ![
        (1 + 2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![(1 + 2 * z 0) • p0, p1]
  have hf : HasFDerivAt (fun w : Fin 2 → ℝ ↦ ![w 0 + w 0 ^ 2, w 1]) L z := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p0 z := p0.hasFDerivAt
      have hsq : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2) ((2 * z 0) • p0) z := by
        simpa [pow_two, two_smul, add_smul, mul_comm, mul_smul] using h0.fun_mul h0
      have hsum : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 + w 0 ^ 2)
          ((1 + 2 * z 0) • p0) z := by
        simpa [add_smul, one_smul] using h0.fun_add hsq
      simpa [L, p0] using hsum
    · have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p1 z := p1.hasFDerivAt
      simpa [L, p1] using h1
  exact hf.fderiv

private lemma fderiv_fin2_sing (z : Fin 2 → ℝ) :
    fderiv ℝ (fun w : Fin 2 → ℝ ↦ ![w 0 ^ 2, w 1]) z =
      ContinuousLinearMap.pi ![
        (2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![(2 * z 0) • p0, p1]
  have hf : HasFDerivAt (fun w : Fin 2 → ℝ ↦ ![w 0 ^ 2, w 1]) L z := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) p0 z := p0.hasFDerivAt
      have hsq : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 ^ 2) ((2 * z 0) • p0) z := by
        simpa [pow_two, two_smul, add_smul, mul_comm, mul_smul] using h0.fun_mul h0
      simpa [L, p0] using hsq
    · have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) p1 z := p1.hasFDerivAt
      simpa [L, p1] using h1
  exact hf.fderiv

/-- **Positive 2D nonsmooth LP-Newton witness** on `Fin 2 → ℝ`:
for `F z = ![z 0 + z 0 ^ 2, min (z 1) (2 * z 1 + z 0)]` over `Ω = {z | 0 ≤ z 0 ∧ 0 ≤ z 1}`,
both pieces are active at `zStar = 0`, yet the trajectory starting from `z 0 = ![1 / 10, 0]`
converges Q-quadratically to `0` with unit Armijo steps `m k = 0` for all `k`. -/
theorem exists_lpNewton_quadratic_witness_fin2 :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pieces : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (Ω : Set (Fin 2 → ℝ)) (z : ℕ → (Fin 2 → ℝ)) (p : ℕ → Fin 2)
      (η : ℕ → ℝ) (d : ℕ → (Fin 2 → ℝ)) (m : ℕ → ℕ),
      (0 : Fin 2) ∈ activeSelection F pieces 0 ∧ (1 : Fin 2) ∈ activeSelection F pieces 0 ∧
      IsLPNewtonTrajectory F pieces Ω (1 / 4) (1 / 2) z p η d m ∧
      Tendsto z atTop (𝓝 0) ∧ ConvergesQSuperlinearlyTo z 0 ∧
      (∀ k, m k = 0) ∧ (∀ k, ‖z (k + 1) - 0‖ ≤ 3 * ‖z k - 0‖ ^ 2) := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0 + z 0 ^ 2, min (z 1) (2 * z 1 + z 0)]
  let pieces : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q z ↦
    if q = 0 then ![z 0 + z 0 ^ 2, z 1] else ![z 0 + z 0 ^ 2, 2 * z 1 + z 0]
  let Ω : Set (Fin 2 → ℝ) := {z | 0 ≤ z 0 ∧ 0 ≤ z 1}
  let z : ℕ → (Fin 2 → ℝ) := fun k ↦ ![lpnPosSeq k, 0]
  let η : ℕ → ℝ := fun k ↦ let a := lpnPosSeq k; 1 / (1 + 3 * a + a ^ 2)
  let d : ℕ → (Fin 2 → ℝ) := fun k ↦
    let a := lpnPosSeq k; ![-(a + a ^ 2) / (1 + 3 * a + a ^ 2), 0]
  have hF_Ω : ∀ w ∈ Ω, F w = pieces 0 w := fun w hw ↦
    fin2_ext rfl (by simp only [F, pieces, ite_true]; exact min_eq_left (by linarith [hw.1, hw.2]))
  have hact0 : (0 : Fin 2) ∈ activeSelection F pieces 0 := by
    ext i; fin_cases i <;> simp [F, pieces]
  have hact1 : (1 : Fin 2) ∈ activeSelection F pieces 0 := by
    ext i; fin_cases i <;> simp [F, pieces]
  have htraj : IsLPNewtonTrajectory F pieces Ω (1 / 4) (1 / 2) z (fun _ ↦ 0) η d (fun _ ↦ 0) := by
    intro k
    obtain ⟨ha_pos, ha_le⟩ := lpnPosSeq_bounds k
    obtain ⟨ha1_pos, _⟩ := lpnPosSeq_bounds (k + 1)
    set a := lpnPosSeq k
    have hden_pos : 0 < 1 + 3 * a + a ^ 2 := by positivity
    have hstep_a : lpnPosSeq (k + 1) = a + -(a + a ^ 2) / (1 + 3 * a + a ^ 2) := by
      have hden_ne : (1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2 : ℝ) ≠ 0 := by positivity
      change (2 * lpnPosSeq k ^ 2 + lpnPosSeq k ^ 3) / (1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2) =
        lpnPosSeq k + -(lpnPosSeq k + lpnPosSeq k ^ 2) / (1 + 3 * lpnPosSeq k + lpnPosSeq k ^ 2)
      rw [eq_comm, add_div' _ _ _ hden_ne]
      exact congrArg (· / _) (by ring)
    have hzk_mem : z k ∈ Ω := ⟨ha_pos.le, le_rfl⟩
    have hpk_mem : (0 : Fin 2) ∈ activeSelection F pieces (z k) := hF_Ω (z k) hzk_mem
    have hFzk_eq : F (z k) = ![a + a ^ 2, 0] := by
      rw [hF_Ω (z k) hzk_mem]; simp [pieces, z, a]
    have hFzk_norm : ‖F (z k)‖ = a + a ^ 2 := by
      rw [hFzk_eq]; exact norm_fin2_pair_eq (a + a ^ 2) (by positivity)
    have hJ_eq : ∀ w : Fin 2 → ℝ,
        fderiv ℝ (pieces 0) (z k) w = ![(1 + 2 * a) * w 0, w 1] := fun w ↦ by
      have hfd := fderiv_fin2_pos_piece0 (z k)
      have hfun : pieces 0 = fun u : Fin 2 → ℝ ↦ ![u 0 + u 0 ^ 2, u 1] := rfl
      rw [hfun, hfd]
      ext i; fin_cases i <;> simp [z, a]
    have hsol_feas :
        LPNewtonSubproblemFeasible F Ω (z k) (fderiv ℝ (pieces 0) (z k)) (η k) (d k) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hFzk_norm]
        have hres : F (z k) + (fderiv ℝ (pieces 0) (z k)) (d k) =
            ![(a + a ^ 2) ^ 2 / (1 + 3 * a + a ^ 2), 0] := by
          rw [hFzk_eq, hJ_eq]
          refine fin2_ext ?_ (by simp [d])
          change (a + a ^ 2) + (1 + 2 * a) * (-(a + a ^ 2) / (1 + 3 * a + a ^ 2)) =
            (a + a ^ 2) ^ 2 / (1 + 3 * a + a ^ 2)
          field_simp [hden_pos.ne']; ring
        rw [hres, norm_fin2_pair_eq _ (div_nonneg (sq_nonneg _) hden_pos.le)]
        simp only [η]; rw [one_div_mul_eq_div]
      · rw [hFzk_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg zero_le_one hden_pos.le)
            (by positivity))]
        intro i; fin_cases i
        · change ‖-(a + a ^ 2) / (1 + 3 * a + a ^ 2)‖ ≤ 1 / (1 + 3 * a + a ^ 2) * (a + a ^ 2)
          rw [Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_nonneg (by positivity : 0 ≤ a + a ^ 2), abs_of_pos hden_pos, one_div_mul_eq_div]
        · change ‖(0 : ℝ)‖ ≤ 1 / (1 + 3 * a + a ^ 2) * (a + a ^ 2)
          rw [norm_zero]
          exact mul_nonneg (div_nonneg zero_le_one hden_pos.le) (by positivity)
      · refine ⟨?_, by simp [z, d]⟩
        change a + -(a + a ^ 2) / (1 + 3 * a + a ^ 2) ≥ 0
        rw [← hstep_a]; exact ha1_pos.le
    have hupd : z (k + 1) = z k + ((1 / 2 : ℝ) ^ 0) • d k := by
      rw [pow_zero, one_smul]
      refine fin2_ext ?_ (by simp [z, d])
      exact hstep_a
    have hArmijo : IsMinArmijoStep F (z k) (d k) (η k) (1 / 4) (1 / 2) 0 := by
      rw [isMinArmijoStep_zero_iff, satisfiesArmijoCondition_zero_iff]
      have hzd_eq : z k + d k = z (k + 1) := by simpa using hupd.symm
      have hz1_mem : z (k + 1) ∈ Ω := ⟨ha1_pos.le, le_rfl⟩
      have hFz1 : F (z (k + 1)) = ![lpnPosSeq (k + 1) + lpnPosSeq (k + 1) ^ 2, 0] := by
        rw [hF_Ω (z (k + 1)) hz1_mem]; simp [pieces, z]
      have hFz1_norm : ‖F (z (k + 1))‖ = lpnPosSeq (k + 1) + lpnPosSeq (k + 1) ^ 2 := by
        rw [hFz1]; exact norm_fin2_pair_eq _ (by positivity)
      rw [hzd_eq, hFz1_norm]
      have hquad : lpnPosSeq (k + 1) ≤ 3 * a ^ 2 := lpnPosSeq_quad k
      have hle_rhs : lpnPosSeq (k + 1) + lpnPosSeq (k + 1) ^ 2 ≤ (3 / 4 : ℝ) * (a + a ^ 2) := by
        nlinarith
      have hη_nn : 0 ≤ η k := div_nonneg zero_le_one hden_pos.le
      have hdelta := norm_add_mul_lpNewtonDelta_ge (F := F) (z := z k) (η := η k)
        (σ₁ := (1 / 4 : ℝ)) (by norm_num) hη_nn
      rw [hFzk_norm] at hdelta
      linarith
    have hopt : ∀ η' d', LPNewtonSubproblemFeasible F Ω (z k) (fderiv ℝ (pieces 0) (z k)) η' d' →
        η k ≤ η' := by
      intro η' d' ⟨h1, h2, _⟩
      rw [hFzk_norm, hFzk_eq, hJ_eq] at h1
      rw [hFzk_norm] at h2
      have hd0_abs : |d' 0| ≤ η' * (a + a ^ 2) := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm d' 0).trans h2
      have hd0_lo : -(η' * (a + a ^ 2)) ≤ d' 0 := (abs_le.mp hd0_abs).1
      have hres_abs : |a + a ^ 2 + (1 + 2 * a) * d' 0| ≤ η' * (a + a ^ 2) ^ 2 := by
        have hcomp := norm_le_pi_norm (![a + a ^ 2, 0] + ![(1 + 2 * a) * d' 0, d' 1]) 0
        simpa [Real.norm_eq_abs] using hcomp.trans h1
      have hres_hi : a + a ^ 2 + (1 + 2 * a) * d' 0 ≤ η' * (a + a ^ 2) ^ 2 :=
        (abs_le.mp hres_abs).2
      have hcomb : a + a ^ 2 ≤ η' * ((1 + 2 * a) * (a + a ^ 2) + (a + a ^ 2) ^ 2) := by
        nlinarith [show (0 : ℝ) < 1 + 2 * a by linarith]
      have hfac : (1 + 2 * a) * (a + a ^ 2) + (a + a ^ 2) ^ 2 =
          (a + a ^ 2) * (1 + 3 * a + a ^ 2) := by ring
      rw [hfac] at hcomb
      have haa : 0 < a + a ^ 2 := by positivity
      have hdiv : 1 ≤ η' * (1 + 3 * a + a ^ 2) :=
        (mul_le_mul_iff_right₀ haa).mp (by nlinarith)
      exact (div_le_iff₀ hden_pos).mpr (by simpa [η] using hdiv)
    exact ⟨hzk_mem, hpk_mem, ⟨hsol_feas, hopt⟩, hArmijo, hupd⟩
  have hquad : ∀ k, ‖z (k + 1) - 0‖ ≤ 3 * ‖z k - 0‖ ^ 2 := fun k ↦ by
    obtain ⟨ha_pos, _⟩ := lpnPosSeq_bounds k
    obtain ⟨ha1_pos, _⟩ := lpnPosSeq_bounds (k + 1)
    rw [sub_zero, sub_zero, norm_fin2_pair_eq _ ha1_pos.le, norm_fin2_pair_eq _ ha_pos.le]
    exact lpnPosSeq_quad k
  have hnorm_half : ∀ k, ‖z k‖ ≤ (1 / 2 : ℝ) ^ k * (1 / 10) := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, one_mul, norm_fin2_pair_eq _ (lpnPosSeq_bounds 0).1.le]
      simp [lpnPosSeq]
    | succ k ih =>
      obtain ⟨ha_pos, ha_le⟩ := lpnPosSeq_bounds k
      have hz_norm : ‖z k‖ = lpnPosSeq k := norm_fin2_pair_eq _ ha_pos.le
      calc ‖z (k + 1)‖ = ‖z (k + 1) - 0‖ := by rw [sub_zero]
        _ ≤ 3 * ‖z k - 0‖ ^ 2 := hquad k
        _ = 3 * ‖z k‖ ^ 2 := by rw [sub_zero]
        _ ≤ (1 / 2 : ℝ) * ‖z k‖ := by
          have h3 : 3 * lpnPosSeq k ≤ 1 / 2 := by linarith
          rw [hz_norm]
          calc 3 * lpnPosSeq k ^ 2 = (3 * lpnPosSeq k) * lpnPosSeq k := by ring
            _ ≤ (1 / 2 : ℝ) * lpnPosSeq k := mul_le_mul_of_nonneg_right h3 ha_pos.le
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 10)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (1 / 10) := by ring
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 10)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 10 : ℝ)
  have hlim : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_half hpow_lim)
  have hsup : ConvergesQSuperlinearlyTo z 0 :=
    convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlim
      (Eventually.of_forall fun k ↦ by simpa [dist_eq_norm] using hquad k)
  exact ⟨F, pieces, Ω, z, fun _ ↦ 0, η, d, fun _ ↦ 0, hact0, hact1, htraj, hlim, hsup,
    fun _ ↦ rfl, hquad⟩

/-- **Negative singular-Jacobian sharpness witness** on `Fin 2 → ℝ`:
the smooth system `F z = ![z 0 ^ 2, z 1]` has singular Jacobian at `zStar = 0`, and admits an
exact `IsLPNewtonTrajectory` over `Set.univ` starting at `![1 / 10, 0]` that converges to `0`
with unit steps `m k = 0` yet obeys `(1 / 2) * ‖z k - 0‖ ≤ ‖z (k + 1) - 0‖` (`a_{k+1} / a_k ≥ 1/2`),
failing Q-superlinear convergence. -/
theorem exists_lpNewton_singular_not_superlinear_fin2 :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (pieces : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (Ω : Set (Fin 2 → ℝ)) (z : ℕ → (Fin 2 → ℝ)) (p : ℕ → Fin 1)
      (η : ℕ → ℝ) (d : ℕ → (Fin 2 → ℝ)) (m : ℕ → ℕ),
      IsLPNewtonTrajectory F pieces Ω (1 / 4) (1 / 2) z p η d m ∧
      Tendsto z atTop (𝓝 0) ∧ (∀ k, m k = 0) ∧
      (∀ k, (1 / 2 : ℝ) * ‖z k - 0‖ ≤ ‖z (k + 1) - 0‖) ∧
      ¬ ConvergesQSuperlinearlyTo z 0 := by
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0 ^ 2, z 1]
  let pieces : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ F
  let Ω : Set (Fin 2 → ℝ) := Set.univ
  let z : ℕ → (Fin 2 → ℝ) := fun k ↦ ![lpnSingSeq k, 0]
  let η : ℕ → ℝ := fun k ↦ let a := lpnSingSeq k; 1 / (2 * a + a ^ 2)
  let d : ℕ → (Fin 2 → ℝ) := fun k ↦
    let a := lpnSingSeq k; ![-a / (2 + a), 0]
  have htraj : IsLPNewtonTrajectory F pieces Ω (1 / 4) (1 / 2) z (fun _ ↦ 0) η d (fun _ ↦ 0) := by
    intro k
    obtain ⟨ha_pos, ha_le⟩ := lpnSingSeq_bounds k
    obtain ⟨ha1_pos, _⟩ := lpnSingSeq_bounds (k + 1)
    set a := lpnSingSeq k
    have h2a_pos : 0 < 2 + a := by linarith
    have hden_pos : 0 < 2 * a + a ^ 2 := by positivity
    have hstep_a : lpnSingSeq (k + 1) = a + -a / (2 + a) := by
      have h2k_ne : (2 + lpnSingSeq k : ℝ) ≠ 0 := by
        have := (lpnSingSeq_bounds k).1; linarith
      change lpnSingSeq k * (1 + lpnSingSeq k) / (2 + lpnSingSeq k) =
        lpnSingSeq k + -lpnSingSeq k / (2 + lpnSingSeq k)
      rw [eq_comm, add_div' _ _ _ h2k_ne]
      exact congrArg (· / _) (by ring)
    have hFzk_eq : F (z k) = ![a ^ 2, 0] := by simp [F, z, a]
    have hFzk_norm : ‖F (z k)‖ = a ^ 2 := by
      rw [hFzk_eq]; exact norm_fin2_pair_eq (a ^ 2) (sq_nonneg a)
    have hJ_eq : ∀ w : Fin 2 → ℝ,
        fderiv ℝ (pieces 0) (z k) w = ![(2 * a) * w 0, w 1] := fun w ↦ by
      have hfd := fderiv_fin2_sing (z k)
      change (fderiv ℝ (fun u : Fin 2 → ℝ ↦ ![u 0 ^ 2, u 1]) (z k)) w = _
      rw [hfd]
      ext i; fin_cases i <;> simp [z, a]
    have hsol : IsLPNewtonSubproblemSol F Ω (z k) (fderiv ℝ (pieces 0) (z k)) (η k) (d k) := by
      refine ⟨⟨?_, ?_, mem_univ _⟩, ?_⟩
      · rw [hFzk_norm]
        have hres : F (z k) + (fderiv ℝ (pieces 0) (z k)) (d k) =
            ![a ^ 3 / (2 + a), 0] := by
          rw [hFzk_eq, hJ_eq]
          refine fin2_ext ?_ (by simp [d])
          change a ^ 2 + (2 * a) * (-a / (2 + a)) = a ^ 3 / (2 + a)
          field_simp [h2a_pos.ne']; ring
        rw [hres, norm_fin2_pair_eq _ (div_nonneg (pow_nonneg ha_pos.le 3) h2a_pos.le)]
        simp only [η]
        have heq : a ^ 3 / (2 + a) = 1 / (2 * a + a ^ 2) * (a ^ 2) ^ 2 := by
          field_simp [h2a_pos.ne', hden_pos.ne']
        exact heq.le
      · rw [hFzk_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg zero_le_one hden_pos.le)
            (sq_nonneg a))]
        intro i; fin_cases i
        · change ‖-a / (2 + a)‖ ≤ 1 / (2 * a + a ^ 2) * a ^ 2
          rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ha_pos, abs_of_pos h2a_pos]
          have heq : a / (2 + a) = 1 / (2 * a + a ^ 2) * a ^ 2 := by
            field_simp [h2a_pos.ne', hden_pos.ne']
          exact heq.le
        · change ‖(0 : ℝ)‖ ≤ 1 / (2 * a + a ^ 2) * a ^ 2
          rw [norm_zero]
          exact mul_nonneg (div_nonneg zero_le_one hden_pos.le) (sq_nonneg a)
      · intro η' d' ⟨h1, h2, _⟩
        rw [hFzk_norm, hFzk_eq, hJ_eq] at h1
        rw [hFzk_norm] at h2
        have hd0_abs : |d' 0| ≤ η' * a ^ 2 := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm d' 0).trans h2
        have hd0_lo : -(η' * a ^ 2) ≤ d' 0 := (abs_le.mp hd0_abs).1
        have hres_abs : |a ^ 2 + (2 * a) * d' 0| ≤ η' * (a ^ 2) ^ 2 := by
          have hcomp := norm_le_pi_norm (![a ^ 2, 0] + ![(2 * a) * d' 0, d' 1]) 0
          simpa [Real.norm_eq_abs] using hcomp.trans h1
        have hres_hi : a ^ 2 + (2 * a) * d' 0 ≤ η' * (a ^ 2) ^ 2 :=
          (abs_le.mp hres_abs).2
        have hcomb : a ^ 2 ≤ η' * (2 * a * a ^ 2 + (a ^ 2) ^ 2) := by nlinarith
        have hfac : 2 * a * a ^ 2 + (a ^ 2) ^ 2 = a ^ 2 * (2 * a + a ^ 2) := by ring
        rw [hfac] at hcomb
        have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
        have hdiv : 1 ≤ η' * (2 * a + a ^ 2) :=
          (mul_le_mul_iff_right₀ ha2_pos).mp (by nlinarith)
        exact (div_le_iff₀ hden_pos).mpr (by simpa [η] using hdiv)
    have hupd : z (k + 1) = z k + ((1 / 2 : ℝ) ^ 0) • d k := by
      rw [pow_zero, one_smul]
      refine fin2_ext ?_ (by simp [z, d])
      exact hstep_a
    have hArmijo : IsMinArmijoStep F (z k) (d k) (η k) (1 / 4) (1 / 2) 0 := by
      rw [isMinArmijoStep_zero_iff, satisfiesArmijoCondition_zero_iff]
      have hzd_eq : z k + d k = z (k + 1) := by simpa using hupd.symm
      have hFz1_norm : ‖F (z (k + 1))‖ = lpnSingSeq (k + 1) ^ 2 := by
        simp only [F, z]; exact norm_fin2_pair_eq (lpnSingSeq (k + 1) ^ 2) (sq_nonneg _)
      rw [hzd_eq, hFz1_norm]
      have hle_step : lpnSingSeq (k + 1) ≤ (3 / 5 : ℝ) * a := by
        dsimp only [lpnSingSeq]; rw [div_le_iff₀ h2a_pos]; nlinarith
      have hle_rhs : lpnSingSeq (k + 1) ^ 2 ≤ (3 / 4 : ℝ) * a ^ 2 := by nlinarith
      have hη_nn : 0 ≤ η k := div_nonneg zero_le_one hden_pos.le
      have hdelta := norm_add_mul_lpNewtonDelta_ge (F := F) (z := z k) (η := η k)
        (σ₁ := (1 / 4 : ℝ)) (by norm_num) hη_nn
      rw [hFzk_norm] at hdelta
      linarith
    exact ⟨mem_univ _, rfl, hsol, hArmijo, hupd⟩
  have hnorm_ge : ∀ k, (1 / 2 : ℝ) * ‖z k - 0‖ ≤ ‖z (k + 1) - 0‖ := fun k ↦ by
    obtain ⟨ha_pos, _⟩ := lpnSingSeq_bounds k
    obtain ⟨ha1_pos, _⟩ := lpnSingSeq_bounds (k + 1)
    rw [sub_zero, sub_zero, norm_fin2_pair_eq _ ha_pos.le, norm_fin2_pair_eq _ ha1_pos.le]
    exact lpnSingSeq_half_le k
  have hnorm_le : ∀ k, ‖z k‖ ≤ (3 / 5 : ℝ) ^ k * (1 / 10) := fun k ↦ by
    rw [norm_fin2_pair_eq _ (lpnSingSeq_bounds k).1.le]
    exact lpnSingSeq_le_geom k
  have hpow_lim : Tendsto (fun k : ℕ ↦ (3 / 5 : ℝ) ^ k * (1 / 10)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 5 : ℝ) < 1)).mul_const (1 / 10 : ℝ)
  have hlim : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hpow_lim)
  have hnot_sup : ¬ ConvergesQSuperlinearlyTo z 0 := by
    intro hsup
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsup (1 / 4) (by norm_num))
    have h1 := hN N le_rfl
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 := hnorm_ge N
    have hpos : 0 < ‖z N - 0‖ := by
      rw [sub_zero, norm_fin2_pair_eq _ (lpnSingSeq_bounds N).1.le]
      exact (lpnSingSeq_bounds N).1
    linarith
  exact ⟨F, pieces, Ω, z, fun _ ↦ 0, η, d, fun _ ↦ 0, htraj, hlim, fun _ ↦ rfl, hnorm_ge,
    hnot_sup⟩

end Witnesses

end Optimization

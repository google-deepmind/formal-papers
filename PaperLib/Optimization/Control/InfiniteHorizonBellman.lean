module

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite-Horizon Discrete Bellman Equations, CLFs, and First-Hitting Approximations

Infinite-horizon discrete-time nonlinear optimal control, Bellman optimality equations, discrete
Control Lyapunov Functions (CLFs), global asymptotic stability (GAS), free-final-time first-hitting
approximations, composite outer-hitting/local-Lyapunov stabilization, and scalar quadratic
benchmarks and sharpness counterexamples:

1. **Autonomous rollout and stationary feedback iteration (`Dynamics.autonomousRollout`,
   `Dynamics.feedbackControlSeq`)**: specialization of `PaperLib.Dynamics.stateRollout` to
   time-invariant transition maps `f : X → U → X`, strict control causality, Markov time-shift, and
   exact rollout identification `(fun z ↦ f z (π z))^[t] x₀` along stationary feedback sequences.
2. **Extended-real and real infinite-horizon optimal cost (`Dynamics.infiniteHorizonCost`,
   `Dynamics.infiniteHorizonValue`, `Dynamics.infiniteHorizonOptCost`)**: `ℝ≥0∞` series formulation
   and guarded `ℝ` projection, `0`-step and `T`-step horizon splits, summability equivalences,
   zero-equilibrium pinning, and extended-real and real Bellman optimality equations.
3. **Bellman functions, policies, discrete CLFs, and global asymptotic stability
   (`Dynamics.IsBellmanFunction`, `Dynamics.IsBellmanPolicy`, `Dynamics.IsDiscreteCLF`,
   `Dynamics.IsDiscreteLyapunovStableAtZero`, `Dynamics.IsDiscreteGAS`)**: implication from Bellman
   policy to Bellman function, equilibrium pinning `π 0 = 0` and `f 0 0 = 0`, strict positivity,
   CLF property, closed-loop telescoping identity, stage-cost summability and decay to `0`, and GAS
   on normed additive commutative groups under continuity at `0` and radial stage-cost separation.
4. **Free-final-time first-hitting optimal control (`Dynamics.hittingLevelSet`,
   `Dynamics.hittingCost`, `Dynamics.hittingFeasible`, `Dynamics.hittingLevelValue`)**: sublevel
   target sets `{x | W x ≤ M}`, lower bounds and interior value `M`, outer Bellman optimality
   outside `hittingLevelSet W M`, finite-time entry under outer Bellman policies, two-sided
   non-asymptotic cost sandwich against `infiniteHorizonOptCost`, `M → 0⁺` convergence, and
   composite outer-hitting + local-Lyapunov GAS (`Dynamics.isDiscreteGAS_compositePolicy`).
5. **Closed-form scalar benchmark and nonnegativity sharpness counterexample**: exact scalar
   quadratic benchmark (`f x u = u`, `c x u = x ^ 2 + u ^ 2`) instantiating the full pipeline, and
   the indefinite Riccati root `J x = (2 - √5) * x ^ 2` on `f x u = 2 * x + u` proving that
   `IsBellmanPolicy` with `J 0 = 0` and positive-definite `c` fails to imply `IsDiscreteGAS` when
   `0 ≤ J` is dropped.

## Main declarations

- `Dynamics.autonomousRollout`, `Dynamics.autonomousRollout_def`,
  `Dynamics.autonomousRollout_zero`, `Dynamics.autonomousRollout_succ`,
  `Dynamics.autonomousRollout_add`, `Dynamics.autonomousRollout_congr_control`,
  `Dynamics.feedbackControlSeq`, `Dynamics.feedbackControlSeq_def`,
  `Dynamics.feedbackControlSeq_apply`, `Dynamics.autonomousRollout_feedbackControlSeq`.
- `Dynamics.infiniteHorizonCost`, `Dynamics.infiniteHorizonValue`,
  `Dynamics.infiniteHorizonOptCost`, `Dynamics.infiniteHorizonCost_zero_step_split`,
  `Dynamics.infiniteHorizonCost_split_horizon`,
  `Dynamics.infiniteHorizonCost_ne_top_iff_summable`, `Dynamics.toReal_infiniteHorizonCost`,
  `Dynamics.infiniteHorizonValue_ne_top_iff`, `Dynamics.infiniteHorizonOptCost_nonneg`,
  `Dynamics.infiniteHorizonOptCost_eq_sInf`, `Dynamics.infiniteHorizonOptCost_le_tsum`,
  `Dynamics.infiniteHorizonValue_zero`, `Dynamics.infiniteHorizonOptCost_zero`,
  `Dynamics.infiniteHorizonValue_eq_bellman`, `Dynamics.infiniteHorizonValue_le_sum_add`,
  `Dynamics.infiniteHorizonOptCost_eq_ciInf`, `Dynamics.infiniteHorizonOptCost_le_sum_add`.
- `Dynamics.IsBellmanFunction`, `Dynamics.IsBellmanPolicy`,
  `Dynamics.IsBellmanPolicy.isBellmanFunction`, `Dynamics.IsDiscreteCLF`,
  `Dynamics.IsDiscreteLyapunovStableAtZero`, `Dynamics.IsDiscreteGAS`,
  `Dynamics.IsBellmanPolicy.apply_zero_eq_zero`, `Dynamics.IsBellmanPolicy.pos_of_ne_zero`,
  `Dynamics.IsBellmanPolicy.step_zero_eq_zero`, `Dynamics.IsBellmanPolicy.isDiscreteCLF`,
  `Dynamics.IsBellmanPolicy.sum_stageCost_eq_sub`, `Dynamics.IsBellmanPolicy.summable_stageCost`,
  `Dynamics.IsBellmanPolicy.tsum_stageCost_le`,
  `Dynamics.IsBellmanPolicy.tendsto_stageCost_zero`, `Dynamics.IsBellmanPolicy.isDiscreteGAS`.
- `Dynamics.hittingLevelSet`, `Dynamics.hittingCost`, `Dynamics.hittingFeasible`,
  `Dynamics.hittingLevelValue`, `Dynamics.bddBelow_image_hittingCost`,
  `Dynamics.le_hittingLevelValue`, `Dynamics.hittingLevelValue_eq_of_mem`,
  `Dynamics.hittingLevelValue_eq_ciInf_of_notMem`,
  `Dynamics.exists_mem_hittingLevelSet_of_outerBellman`,
  `Dynamics.exists_mem_hittingLevelSet_of_summable_of_le`,
  `Dynamics.exists_mem_hittingLevelSet_of_summable_of_lt`,
  `Dynamics.exists_mem_hittingLevelSet_of_summable_of_metric`,
  `Dynamics.infiniteHorizonOptCost_add_sub_sSup_le_hittingLevelValue`,
  `Dynamics.hittingLevelValue_le_infiniteHorizonOptCost_add`,
  `Dynamics.tendsto_hittingLevelValue_nhdsWithin_zero`,
  `Dynamics.isPositiveInvariantSet_compositePolicy`, `Dynamics.isDiscreteGAS_compositePolicy`.
- `Dynamics.scalarDirectBenchmark`, `Dynamics.exists_bellmanPolicy_neg_not_isDiscreteGAS`.

## References

* Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman Sharma, Suman Chakravorty, *Optimal Control
  with Lyapunov Stability Guarantees for Space Applications*, arXiv:2510.08854 (2025) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Filter
open PaperLib.Dynamics (stateRollout stateRollout_congr_control stateRollout_add)
open scoped Topology ENNReal NNReal

namespace Dynamics

/-! ### 1. Autonomous rollout and stationary feedback iteration -/

section AutonomousRollout
variable {X U : Type*}

/-- Time-invariant discrete-time state rollout `t ↦ autonomousRollout f x₀ u t` under transition
map `f : X → U → X`, initial state `x₀ : X`, and control sequence `u : ℕ → U`, defined by
specializing `PaperLib.Dynamics.stateRollout` to `fun _ ↦ f`. -/
def autonomousRollout (f : X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X :=
  stateRollout (fun _ ↦ f) x₀ u

/-- Definitional bridge from `Dynamics.autonomousRollout` to `PaperLib.Dynamics.stateRollout`. -/
theorem autonomousRollout_def (f : X → U → X) (x₀ : X) (u : ℕ → U) :
    autonomousRollout f x₀ u = stateRollout (fun _ ↦ f) x₀ u := rfl

@[simp, grind =]
lemma autonomousRollout_zero (f : X → U → X) (x₀ : X) (u : ℕ → U) :
    autonomousRollout f x₀ u 0 = x₀ := rfl

@[simp, grind =]
lemma autonomousRollout_succ (f : X → U → X) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    autonomousRollout f x₀ u (t + 1) = f (autonomousRollout f x₀ u t) (u t) := rfl

/-- **Strict control causality** of `Dynamics.autonomousRollout`: the state at step `k` depends
only on control inputs `u t` at strictly earlier times `t < k`. -/
theorem autonomousRollout_congr_control {f : X → U → X} {x₀ : X} {u₁ u₂ : ℕ → U} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) :
    autonomousRollout f x₀ u₁ k = autonomousRollout f x₀ u₂ k :=
  stateRollout_congr_control hu

/-- **Time-shift semigroup identity** for `Dynamics.autonomousRollout`: advancing `m + n` steps
from `x₀` under `u` equals advancing `n` steps from `autonomousRollout f x₀ u m` under the shifted
control `k ↦ u (m + k)`. -/
theorem autonomousRollout_add (f : X → U → X) (x₀ : X) (u : ℕ → U) (m n : ℕ) :
    autonomousRollout f x₀ u (m + n) =
      autonomousRollout f (autonomousRollout f x₀ u m) (fun k ↦ u (m + k)) n :=
  stateRollout_add (fun _ ↦ f) x₀ u m n

/-- Open-loop control sequence generated by iterating stationary feedback `π : X → U` along the
closed-loop map `z ↦ f z (π z)` from initial state `x₀ : X`. -/
def feedbackControlSeq (f : X → U → X) (π : X → U) (x₀ : X) (t : ℕ) : U :=
  π ((fun z ↦ f z (π z))^[t] x₀)

/-- Function-level definitional identity for `Dynamics.feedbackControlSeq`. -/
theorem feedbackControlSeq_def (f : X → U → X) (π : X → U) (x₀ : X) :
    feedbackControlSeq f π x₀ = fun t ↦ π ((fun z ↦ f z (π z))^[t] x₀) := rfl

@[simp, grind =]
lemma feedbackControlSeq_apply (f : X → U → X) (π : X → U) (x₀ : X) (t : ℕ) :
    feedbackControlSeq f π x₀ t = π ((fun z ↦ f z (π z))^[t] x₀) := rfl

/-- Rolling out `Dynamics.autonomousRollout` under `Dynamics.feedbackControlSeq f π x₀` coincides
at every step `t : ℕ` with the `t`-fold closed-loop iterate `(fun z ↦ f z (π z))^[t] x₀`. -/
@[simp]
theorem autonomousRollout_feedbackControlSeq (f : X → U → X) (π : X → U) (x₀ : X) (t : ℕ) :
    autonomousRollout f x₀ (feedbackControlSeq f π x₀) t = (fun z ↦ f z (π z))^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [autonomousRollout_succ, ih, feedbackControlSeq_apply, Function.iterate_succ_apply']

end AutonomousRollout

/-! ### 2. Extended-real and real infinite-horizon optimal cost and Bellman principle -/

section InfiniteHorizonCost
variable {X U : Type*}

/-- Extended-real cumulative cost `∑' t : ℕ, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))`
in `ℝ≥0∞` from initial state `x : X` under open-loop control `u : ℕ → U`. -/
noncomputable def infiniteHorizonCost (f : X → U → X) (c : X → U → ℝ) (x : X)
    (u : ℕ → U) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))

/-- Definitional characterization of `Dynamics.infiniteHorizonCost`. -/
theorem infiniteHorizonCost_def (f : X → U → X) (c : X → U → ℝ) (x : X) (u : ℕ → U) :
    infiniteHorizonCost f c x u =
      ∑' t : ℕ, ENNReal.ofReal (c (autonomousRollout f x u t) (u t)) := rfl

@[simp, grind =]
lemma infiniteHorizonCost_apply (f : X → U → X) (c : X → U → ℝ) (x : X) (u : ℕ → U) :
    infiniteHorizonCost f c x u =
      ∑' t : ℕ, ENNReal.ofReal (c (autonomousRollout f x u t) (u t)) := rfl

/-- Extended-real infinite-horizon value function `⨅ u : ℕ → U, infiniteHorizonCost f c x u` in
`ℝ≥0∞`. -/
noncomputable def infiniteHorizonValue (f : X → U → X) (c : X → U → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ u : ℕ → U, infiniteHorizonCost f c x u

/-- Definitional characterization of `Dynamics.infiniteHorizonValue`. -/
theorem infiniteHorizonValue_def (f : X → U → X) (c : X → U → ℝ) (x : X) :
    infiniteHorizonValue f c x = ⨅ u : ℕ → U, infiniteHorizonCost f c x u := rfl

/-- Real-valued infinite-horizon optimal cost `(infiniteHorizonValue f c x).toReal`. -/
noncomputable def infiniteHorizonOptCost (f : X → U → X) (c : X → U → ℝ) (x : X) : ℝ :=
  (infiniteHorizonValue f c x).toReal

/-- Definitional characterization of `Dynamics.infiniteHorizonOptCost`. -/
theorem infiniteHorizonOptCost_def (f : X → U → X) (c : X → U → ℝ) (x : X) :
    infiniteHorizonOptCost f c x = (infiniteHorizonValue f c x).toReal := rfl

private lemma autonomousRollout_one_add (f : X → U → X) (x : X) (u : ℕ → U) (t : ℕ) :
    autonomousRollout f x u (t + 1) =
      autonomousRollout f (f x (u 0)) (fun k ↦ u (k + 1)) t := by
  simpa [Nat.add_comm] using autonomousRollout_add f x u 1 t

/-- One-step recursive decomposition of `Dynamics.infiniteHorizonCost` into the initial stage cost
at `(x, u 0)` plus the tail cost from `f x (u 0)` under `t ↦ u (t + 1)`. -/
theorem infiniteHorizonCost_zero_step_split (f : X → U → X) (c : X → U → ℝ) (x : X)
    (u : ℕ → U) :
    infiniteHorizonCost f c x u =
      ENNReal.ofReal (c x (u 0)) + infiniteHorizonCost f c (f x (u 0)) (fun t ↦ u (t + 1)) := by
  rw [infiniteHorizonCost_def, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [autonomousRollout_zero, autonomousRollout_one_add, infiniteHorizonCost_def]

/-- `T`-step horizon decomposition of `Dynamics.infiniteHorizonCost` into the finite sum over
`Finset.range T` plus the infinite tail cost from `autonomousRollout f x u T`. -/
theorem infiniteHorizonCost_split_horizon (f : X → U → X) (c : X → U → ℝ) (x : X)
    (u : ℕ → U) (T : ℕ) :
    infiniteHorizonCost f c x u =
      (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) +
        infiniteHorizonCost f c (autonomousRollout f x u T) (fun t ↦ u (T + t)) := by
  rw [infiniteHorizonCost_def, ← Summable.sum_add_tsum_nat_add' CompleteLattice.summable]
  congr 1
  rw [infiniteHorizonCost_def]
  refine tsum_congr fun t ↦ ?_
  rw [Nat.add_comm t T, autonomousRollout_add]

/-- Under nonnegative stage cost `∀ x u, 0 ≤ c x u`, `Dynamics.infiniteHorizonCost f c x u` is
finite (`≠ ⊤`) if and only if the real stage-cost sequence is `Summable`. -/
theorem infiniteHorizonCost_ne_top_iff_summable {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) (x : X) (u : ℕ → U) :
    infiniteHorizonCost f c x u ≠ ⊤ ↔ Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) := by
  refine ⟨fun htop ↦ ?_, fun hsum ↦ hsum.tsum_ofReal_ne_top⟩
  let g : ℕ → ℝ≥0 := fun t ↦ ⟨c (autonomousRollout f x u t) (u t), hc _ _⟩
  have hcoe : (fun t ↦ ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) =
      fun t ↦ (g t : ℝ≥0∞) := by
    funext t
    exact ENNReal.ofReal_eq_coe_nnreal (hc _ _)
  rw [infiniteHorizonCost_def, hcoe, ENNReal.tsum_coe_ne_top_iff_summable_coe] at htop
  exact htop

/-- Under nonnegative stage cost and summability of the stage-cost sequence,
`(infiniteHorizonCost f c x u).toReal` equals the real `tsum` of stage costs. -/
theorem toReal_infiniteHorizonCost {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) {x : X} {u : ℕ → U}
    (hsum : Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    (infiniteHorizonCost f c x u).toReal = ∑' t, c (autonomousRollout f x u t) (u t) := by
  rw [infiniteHorizonCost_def, ← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ hc _ _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun t ↦ hc _ _)]

/-- Under nonnegative stage cost, `Dynamics.infiniteHorizonValue f c x` is finite (`≠ ⊤`) if and
only if there exists a control sequence `u : ℕ → U` with summable real stage cost. -/
theorem infiniteHorizonValue_ne_top_iff {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) (x : X) :
    infiniteHorizonValue f c x ≠ ⊤ ↔
      ∃ u : ℕ → U, Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) := by
  simp_rw [infiniteHorizonValue_def, Ne, iInf_eq_top, not_forall,
    infiniteHorizonCost_ne_top_iff_summable hc]

/-- `Dynamics.infiniteHorizonOptCost` is unconditionally nonnegative. -/
theorem infiniteHorizonOptCost_nonneg (f : X → U → X) (c : X → U → ℝ) (x : X) :
    0 ≤ infiniteHorizonOptCost f c x :=
  ENNReal.toReal_nonneg

/-- When `c` is nonnegative and at least one control sequence has summable stage cost from `x`,
`Dynamics.infiniteHorizonOptCost f c x` equals the conditional real `sInf` of `∑' t, c (x_t) (u_t)`
over all summable control sequences. -/
theorem infiniteHorizonOptCost_eq_sInf {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) {x : X}
    (hex : ∃ u : ℕ → U, Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    infiniteHorizonOptCost f c x =
      sInf ((fun u : ℕ → U ↦ ∑' t : ℕ, c (autonomousRollout f x u t) (u t)) ''
        {u | Summable (fun t ↦ c (autonomousRollout f x u t) (u t))}) := by
  let S : Set (ℕ → U) := {u | Summable (fun t ↦ c (autonomousRollout f x u t) (u t))}
  let T_set : Set ℝ := (fun u : ℕ → U ↦ ∑' t : ℕ, c (autonomousRollout f x u t) (u t)) '' S
  have hS_ne : S.Nonempty := hex
  have hT_ne : T_set.Nonempty := hS_ne.image _
  have hT_bdd : BddBelow T_set := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    exact tsum_nonneg fun t ↦ hc _ _
  have hfin_val : infiniteHorizonValue f c x ≠ ⊤ := (infiniteHorizonValue_ne_top_iff hc x).mpr hex
  apply le_antisymm
  · refine le_csInf hT_ne ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [infiniteHorizonOptCost_def, ← toReal_infiniteHorizonCost hc hu]
    exact ENNReal.toReal_mono ((infiniteHorizonCost_ne_top_iff_summable hc x u).mpr hu)
      (iInf_le (infiniteHorizonCost f c x) u)
  · rw [infiniteHorizonOptCost_def, ← ENNReal.ofReal_le_iff_le_toReal hfin_val,
      infiniteHorizonValue_def]
    refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ S
    · have hle : sInf T_set ≤ ∑' t : ℕ, c (autonomousRollout f x u t) (u t) :=
        csInf_le hT_bdd ⟨u, hu, rfl⟩
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ hc _ _) hu)
    · have htop : infiniteHorizonCost f c x u = ⊤ :=
        not_ne_iff.mp (mt (infiniteHorizonCost_ne_top_iff_summable hc x u).mp hu)
      rw [htop]
      exact le_top

/-- Under nonnegative stage cost, `Dynamics.infiniteHorizonOptCost f c x` is bounded above by the
cumulative stage cost of every summable open-loop control sequence `u : ℕ → U`. -/
theorem infiniteHorizonOptCost_le_tsum {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) {x : X} {u : ℕ → U}
    (hsum : Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    infiniteHorizonOptCost f c x ≤ ∑' t, c (autonomousRollout f x u t) (u t) := by
  rw [infiniteHorizonOptCost_def, ← toReal_infiniteHorizonCost hc hsum]
  exact ENNReal.toReal_mono ((infiniteHorizonCost_ne_top_iff_summable hc x u).mpr hsum)
    (iInf_le (infiniteHorizonCost f c x) u)

/-- At an equilibrium `f 0 0 = 0` with `c 0 0 = 0`, the extended-real value
`Dynamics.infiniteHorizonValue f c 0` vanishes. -/
theorem infiniteHorizonValue_zero [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    (hf0 : f 0 0 = 0) (hc0 : c 0 0 = 0) :
    infiniteHorizonValue f c 0 = 0 := by
  have hroll : ∀ t, autonomousRollout f 0 (fun _ ↦ (0 : U)) t = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [autonomousRollout_succ, ih, hf0]
  refine le_antisymm ?_ bot_le
  calc
    infiniteHorizonValue f c 0 ≤ infiniteHorizonCost f c 0 (fun _ ↦ 0) :=
      iInf_le (infiniteHorizonCost f c 0) (fun _ ↦ 0)
    _ = 0 := by simp [hroll, hc0]

/-- At an equilibrium `f 0 0 = 0` with `c 0 0 = 0`, the real optimal cost
`Dynamics.infiniteHorizonOptCost f c 0` vanishes. -/
theorem infiniteHorizonOptCost_zero [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    (hf0 : f 0 0 = 0) (hc0 : c 0 0 = 0) :
    infiniteHorizonOptCost f c 0 = 0 := by
  rw [infiniteHorizonOptCost_def, infiniteHorizonValue_zero hf0 hc0, ENNReal.toReal_zero]

private def consControl (u₀ : U) (w : ℕ → U) : ℕ → U
  | 0 => u₀
  | t + 1 => w t

/-- **Extended-real Bellman optimality equation**: for any autonomous system `f` and stage cost `c`,
`infiniteHorizonValue f c x = ⨅ u : U, (ENNReal.ofReal (c x u) + infiniteHorizonValue f c (f x u))`
unconditionally in `ℝ≥0∞`. -/
theorem infiniteHorizonValue_eq_bellman (f : X → U → X) (c : X → U → ℝ) (x : X) :
    infiniteHorizonValue f c x =
      ⨅ u : U, (ENNReal.ofReal (c x u) + infiniteHorizonValue f c (f x u)) := by
  apply le_antisymm
  · refine le_iInf fun u₀ ↦ ?_
    rw [infiniteHorizonValue_def (x := f x u₀), ENNReal.add_iInf]
    refine le_iInf fun w ↦ ?_
    have hsplit := infiniteHorizonCost_zero_step_split f c x (consControl u₀ w)
    exact (iInf_le (infiniteHorizonCost f c x) (consControl u₀ w)).trans_eq hsplit
  · rw [infiniteHorizonValue_def]
    refine le_iInf fun u ↦ ?_
    rw [infiniteHorizonCost_zero_step_split]
    exact iInf_le_of_le (u 0) (add_le_add le_rfl (iInf_le _ (fun t ↦ u (t + 1))))

/-- **Multi-step dynamic programming inequality in `ℝ≥0∞`**: along any open-loop control `u` and
horizon `T`, `infiniteHorizonValue f c x` is bounded above by the `T`-step stage cost plus the
terminal value at `autonomousRollout f x u T`. -/
theorem infiniteHorizonValue_le_sum_add (f : X → U → X) (c : X → U → ℝ) (x : X)
    (u : ℕ → U) (T : ℕ) :
    infiniteHorizonValue f c x ≤
      (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) +
        infiniteHorizonValue f c (autonomousRollout f x u T) := by
  rw [infiniteHorizonValue_def (x := autonomousRollout f x u T), ENNReal.add_iInf]
  refine le_iInf fun w ↦ ?_
  let uw : ℕ → U := fun k ↦ if k < T then u k else w (k - T)
  have hcongr : ∀ t ≤ T, autonomousRollout f x uw t = autonomousRollout f x u t := fun t ht ↦
    autonomousRollout_congr_control fun s hs ↦ ite_eq_left (lt_of_lt_of_le hs ht)
  have hsum : (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x uw t) (uw t))) =
      ∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have huwt : uw t = u t := by simp [uw, htT]
    rw [hcongr t htT.le, huwt]
  have htail : (fun t ↦ uw (T + t)) = w := by
    funext t
    simp [uw]
  calc
    infiniteHorizonValue f c x ≤ infiniteHorizonCost f c x uw := iInf_le _ uw
    _ = (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) +
          infiniteHorizonCost f c (autonomousRollout f x u T) w := by
      rw [infiniteHorizonCost_split_horizon f c x uw T, hsum, hcongr T le_rfl, htail]

/-- **Real Bellman optimality equation**: when `c` is nonnegative and `infiniteHorizonValue f c` is
everywhere finite, the one-step Bellman objective is bounded below and `infiniteHorizonOptCost`
satisfies `J*(x) = ⨅ u : U, (c x u + J*(f x u))`. -/
theorem infiniteHorizonOptCost_eq_ciInf {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) (hfin : ∀ z, infiniteHorizonValue f c z ≠ ⊤) (x : X) :
    BddBelow (Set.range fun u : U ↦ c x u + infiniteHorizonOptCost f c (f x u)) ∧
      infiniteHorizonOptCost f c x =
        ⨅ u : U, (c x u + infiniteHorizonOptCost f c (f x u)) := by
  have hbdd : BddBelow (Set.range fun u : U ↦ c x u + infiniteHorizonOptCost f c (f x u)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact add_nonneg (hc x u) (infiniteHorizonOptCost_nonneg f c (f x u))
  refine ⟨hbdd, ?_⟩
  have hterm_ne_top : ∀ u : U,
      ENNReal.ofReal (c x u) + infiniteHorizonValue f c (f x u) ≠ ⊤ :=
    fun u ↦ ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin (f x u)⟩
  rw [infiniteHorizonOptCost_def, infiniteHorizonValue_eq_bellman f c x,
    ENNReal.toReal_iInf hterm_ne_top]
  refine iInf_congr fun u ↦ ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin (f x u)),
    ENNReal.toReal_ofReal (hc x u), infiniteHorizonOptCost_def]

/-- **Real `T`-step dynamic programming inequality**: when `c` is nonnegative and the terminal
state `autonomousRollout f x u T` has finite `infiniteHorizonValue`, the initial state `x` also has
finite `infiniteHorizonValue` and satisfies the `T`-step real suboptimality bound. -/
theorem infiniteHorizonOptCost_le_sum_add {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ x u, 0 ≤ c x u) {x : X} {u : ℕ → U} {T : ℕ}
    (hfinT : infiniteHorizonValue f c (autonomousRollout f x u T) ≠ ⊤) :
    infiniteHorizonValue f c x ≠ ⊤ ∧
      infiniteHorizonOptCost f c x ≤
        (∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t)) +
          infiniteHorizonOptCost f c (autonomousRollout f x u T) := by
  have hle := infiniteHorizonValue_le_sum_add f c x u T
  have hsum_eq : (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) =
      ENNReal.ofReal (∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ hc _ _]
  have hrhs_ne_top :
      (∑ t ∈ Finset.range T, ENNReal.ofReal (c (autonomousRollout f x u t) (u t))) +
        infiniteHorizonValue f c (autonomousRollout f x u T) ≠ ⊤ := by
    rw [hsum_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfinT⟩
  have hfinx : infiniteHorizonValue f c x ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne_top hle
  refine ⟨hfinx, ?_⟩
  rw [infiniteHorizonOptCost_def, infiniteHorizonOptCost_def]
  have hreal := ENNReal.toReal_mono hrhs_ne_top hle
  rwa [hsum_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hfinT,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun t _ ↦ hc _ _)] at hreal

end InfiniteHorizonCost

/-! ### 3. Bellman policies, Control Lyapunov Functions, and global asymptotic stability -/

section BellmanPredicates
variable {X U : Type*}

/-- `J : X → ℝ` is a stationary *Bellman function* for `(f, c)` if at every state `x : X`, the
one-step objective `u ↦ c x u + J (f x u)` is bounded below and has infimum `J x`. -/
def IsBellmanFunction (f : X → U → X) (c : X → U → ℝ) (J : X → ℝ) : Prop :=
  (∀ x, BddBelow (Set.range fun u : U ↦ c x u + J (f x u))) ∧
    ∀ x, J x = ⨅ u : U, (c x u + J (f x u))

/-- Definitional characterization of `Dynamics.IsBellmanFunction`. -/
theorem isBellmanFunction_def (f : X → U → X) (c : X → U → ℝ) (J : X → ℝ) :
    IsBellmanFunction f c J =
      ((∀ x, BddBelow (Set.range fun u : U ↦ c x u + J (f x u))) ∧
        ∀ x, J x = ⨅ u : U, (c x u + J (f x u))) := rfl

@[simp, grind =]
lemma isBellmanFunction_iff {f : X → U → X} {c : X → U → ℝ} {J : X → ℝ} :
    IsBellmanFunction f c J ↔
      (∀ x, BddBelow (Set.range fun u : U ↦ c x u + J (f x u))) ∧
        ∀ x, J x = ⨅ u : U, (c x u + J (f x u)) := Iff.rfl

/-- `π : X → U` is a stationary *Bellman policy* associated with `J : X → ℝ` for `(f, c)` if at
every state `x : X`, `π x` attains `J x = c x (π x) + J (f x (π x))` and minimizes
`u ↦ c x u + J (f x u)`. -/
def IsBellmanPolicy (f : X → U → X) (c : X → U → ℝ) (J : X → ℝ) (π : X → U) : Prop :=
  ∀ x, J x = c x (π x) + J (f x (π x)) ∧ ∀ u : U, J x ≤ c x u + J (f x u)

/-- Definitional characterization of `Dynamics.IsBellmanPolicy`. -/
theorem isBellmanPolicy_def (f : X → U → X) (c : X → U → ℝ) (J : X → ℝ) (π : X → U) :
    IsBellmanPolicy f c J π =
      (∀ x, J x = c x (π x) + J (f x (π x)) ∧ ∀ u : U, J x ≤ c x u + J (f x u)) := rfl

@[simp, grind =]
lemma isBellmanPolicy_iff {f : X → U → X} {c : X → U → ℝ} {J : X → ℝ} {π : X → U} :
    IsBellmanPolicy f c J π ↔
      ∀ x, J x = c x (π x) + J (f x (π x)) ∧ ∀ u : U, J x ≤ c x u + J (f x u) := Iff.rfl

/-- Every `Dynamics.IsBellmanPolicy` witnesses that `J` is a `Dynamics.IsBellmanFunction`. -/
theorem IsBellmanPolicy.isBellmanFunction {f : X → U → X} {c : X → U → ℝ} {J : X → ℝ}
    {π : X → U} (hB : IsBellmanPolicy f c J π) :
    IsBellmanFunction f c J := by
  have hbdd : ∀ x, BddBelow (Set.range fun u : U ↦ c x u + J (f x u)) := by
    intro x
    refine ⟨J x, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hB x).2 u
  refine ⟨hbdd, fun x ↦ ?_⟩
  have : Nonempty U := ⟨π x⟩
  exact le_antisymm (le_ciInf fun u ↦ (hB x).2 u)
    ((ciInf_le (hbdd x) (π x)).trans_eq (hB x).1.symm)

/-- `V : X → ℝ` is a *discrete-time Control Lyapunov Function (CLF)* for `f : X → U → X` around
`0 : X` if `V 0 = 0`, `V` is strictly positive away from `0`, and every nonzero state admits a
control input strictly decreasing `V` in one step. -/
def IsDiscreteCLF [Zero X] (f : X → U → X) (V : X → ℝ) : Prop :=
  V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧ ∀ x, x ≠ 0 → ∃ u : U, V (f x u) < V x

/-- Definitional characterization of `Dynamics.IsDiscreteCLF`. -/
theorem isDiscreteCLF_def [Zero X] (f : X → U → X) (V : X → ℝ) :
    IsDiscreteCLF f V =
      (V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧ ∀ x, x ≠ 0 → ∃ u : U, V (f x u) < V x) := rfl

@[simp, grind =]
lemma isDiscreteCLF_iff [Zero X] {f : X → U → X} {V : X → ℝ} :
    IsDiscreteCLF f V ↔
      V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧ ∀ x, x ≠ 0 → ∃ u : U, V (f x u) < V x := Iff.rfl

/-- Discrete-time Lyapunov stability at `0` for an autonomous map `g : X → X` on a pseudometric
space. -/
def IsDiscreteLyapunovStableAtZero [PseudoMetricSpace X] [Zero X] (g : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x 0 < δ → ∀ t : ℕ, dist (g^[t] x) 0 < ε

/-- Definitional characterization of `Dynamics.IsDiscreteLyapunovStableAtZero`. -/
theorem isDiscreteLyapunovStableAtZero_def [PseudoMetricSpace X] [Zero X] (g : X → X) :
    IsDiscreteLyapunovStableAtZero g =
      (∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x 0 < δ → ∀ t : ℕ, dist (g^[t] x) 0 < ε) := rfl

@[simp, grind =]
lemma isDiscreteLyapunovStableAtZero_iff [PseudoMetricSpace X] [Zero X] {g : X → X} :
    IsDiscreteLyapunovStableAtZero g ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x 0 < δ → ∀ t : ℕ, dist (g^[t] x) 0 < ε := Iff.rfl

/-- Global asymptotic stability (GAS) at `0` for a discrete-time map `g : X → X`: equilibrium
invariance `g 0 = 0`, Lyapunov stability at `0`, and global convergence `g^[t] x → 0` as `t → ∞`. -/
def IsDiscreteGAS [PseudoMetricSpace X] [Zero X] (g : X → X) : Prop :=
  g 0 = 0 ∧ IsDiscreteLyapunovStableAtZero g ∧ ∀ x : X, Tendsto (fun t : ℕ ↦ g^[t] x) atTop (𝓝 0)

/-- Definitional characterization of `Dynamics.IsDiscreteGAS`. -/
theorem isDiscreteGAS_def [PseudoMetricSpace X] [Zero X] (g : X → X) :
    IsDiscreteGAS g =
      (g 0 = 0 ∧ IsDiscreteLyapunovStableAtZero g ∧
        ∀ x : X, Tendsto (fun t : ℕ ↦ g^[t] x) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isDiscreteGAS_iff [PseudoMetricSpace X] [Zero X] {g : X → X} :
    IsDiscreteGAS g ↔
      g 0 = 0 ∧ IsDiscreteLyapunovStableAtZero g ∧
        ∀ x : X, Tendsto (fun t : ℕ ↦ g^[t] x) atTop (𝓝 0) := Iff.rfl

end BellmanPredicates

section BellmanCLFGAS
variable {X U : Type*}

/-- Under positive-definite stage cost `c` and nonnegative `J` with `J 0 = 0`, any Bellman policy
`π` satisfies `π 0 = 0`. -/
theorem IsBellmanPolicy.apply_zero_eq_zero [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ0 : J 0 = 0)
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π) :
    π 0 = 0 := by
  by_contra hπ0
  have hpos : 0 < c 0 (π 0) := hc_pos 0 (π 0) fun hpair ↦ hπ0 (Prod.mk.inj hpair).2
  have h0 := (hB 0).1
  linarith [hJ_nonneg (f 0 (π 0))]

/-- Under positive-definite stage cost `c`, `c 0 0 = 0`, and nonnegative `J` with `J 0 = 0`, any
Bellman policy forces `J (f 0 0) = 0`. -/
theorem IsBellmanPolicy.value_step_zero_eq_zero [Zero X] [Zero U] {f : X → U → X}
    {c : X → U → ℝ} {J : X → ℝ} {π : X → U} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ0 : J 0 = 0)
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π) :
    J (f 0 0) = 0 := by
  have hπ0 := hB.apply_zero_eq_zero hc_pos hJ0 hJ_nonneg
  have h0 := (hB 0).1
  rw [hJ0, hπ0, hc0, zero_add] at h0
  exact h0.symm

/-- Under positive-definite stage cost `c` and nonnegative `J`, any Bellman policy witnesses strict
positivity `0 < J x` for all `x ≠ 0`. -/
theorem IsBellmanPolicy.pos_of_ne_zero [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u)
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π) {x : X} (hx : x ≠ 0) :
    0 < J x := by
  have hpos : 0 < c x (π x) := hc_pos x (π x) fun hpair ↦ hx (Prod.mk.inj hpair).1
  have hxB := (hB x).1
  linarith [hJ_nonneg (f x (π x))]

/-- Under positive-definite stage cost `c`, `c 0 0 = 0`, and nonnegative `J` with `J 0 = 0`, the
existence of a Bellman policy automatically forces open-loop and closed-loop equilibrium invariance
`f 0 0 = 0`. -/
theorem IsBellmanPolicy.step_zero_eq_zero [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ0 : J 0 = 0)
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π) :
    f 0 0 = 0 := by
  by_contra hf0
  have hpos := hB.pos_of_ne_zero hc_pos hJ_nonneg hf0
  have hzero := hB.value_step_zero_eq_zero hc0 hc_pos hJ0 hJ_nonneg
  linarith

/-- **Bellman-to-CLF theorem**: any nonnegative function `J` with `J 0 = 0` admitting a Bellman
policy under a positive-definite stage cost `c` is a discrete-time Control Lyapunov Function
(`Dynamics.IsDiscreteCLF f J`). -/
theorem IsBellmanPolicy.isDiscreteCLF [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ0 : J 0 = 0)
    (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π) :
    IsDiscreteCLF f J := by
  refine ⟨hJ0, fun x hx ↦ hB.pos_of_ne_zero hc_pos hJ_nonneg hx, fun x hx ↦ ⟨π x, ?_⟩⟩
  have hpos : 0 < c x (π x) := hc_pos x (π x) fun hpair ↦ hx (Prod.mk.inj hpair).1
  linarith [(hB x).1]

/-- **Closed-loop telescoping identity** along a Bellman policy `π`: summing the stage cost over `N`
closed-loop steps equals `J x - J ((fun z ↦ f z (π z))^[N] x)`. -/
theorem IsBellmanPolicy.sum_stageCost_eq_sub {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hB : IsBellmanPolicy f c J π) (x : X) (N : ℕ) :
    (∑ t ∈ Finset.range N,
      c ((fun z ↦ f z (π z))^[t] x) (π ((fun z ↦ f z (π z))^[t] x))) =
      J x - J ((fun z ↦ f z (π z))^[N] x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    linarith [(hB ((fun z ↦ f z (π z))^[N] x)).1]

private lemma stageCost_nonneg_of_pos [Zero X] [Zero U] {c : X → U → ℝ} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (x : X) (u : U) :
    0 ≤ c x u := by
  by_cases h : (x, u) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hc0.ge
  · exact (hc_pos x u h).le

/-- Under positive-definite `c` (`c 0 0 = 0`) and nonnegative `J`, the closed-loop stage-cost
sequence generated by a Bellman policy `π` is `Summable` from every initial state `x : X`. -/
theorem IsBellmanPolicy.summable_stageCost [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hB : IsBellmanPolicy f c J π) (x : X) :
    Summable (fun t : ℕ ↦ c ((fun z ↦ f z (π z))^[t] x) (π ((fun z ↦ f z (π z))^[t] x))) := by
  refine summable_of_sum_range_le (c := J x)
    (fun t ↦ stageCost_nonneg_of_pos hc0 hc_pos _ _) fun N ↦ ?_
  rw [hB.sum_stageCost_eq_sub x N]
  linarith [hJ_nonneg ((fun z ↦ f z (π z))^[N] x)]

/-- Under positive-definite `c` (`c 0 0 = 0`) and nonnegative `J`, the infinite cumulative
closed-loop stage cost along a Bellman policy `π` is bounded above by `J x`. -/
theorem IsBellmanPolicy.tsum_stageCost_le [Zero X] [Zero U] {f : X → U → X} {c : X → U → ℝ}
    {J : X → ℝ} {π : X → U} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hB : IsBellmanPolicy f c J π) (x : X) :
    (∑' t : ℕ, c ((fun z ↦ f z (π z))^[t] x) (π ((fun z ↦ f z (π z))^[t] x))) ≤ J x := by
  have hsum := hB.summable_stageCost hc0 hc_pos hJ_nonneg x
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [hB.sum_stageCost_eq_sub x N]
  linarith [hJ_nonneg ((fun z ↦ f z (π z))^[N] x)]

/-- Under positive-definite `c` (`c 0 0 = 0`) and nonnegative `J`, the closed-loop stage cost along
a Bellman policy `π` converges to `0` as `t → ∞`. -/
theorem IsBellmanPolicy.tendsto_stageCost_zero [Zero X] [Zero U] {f : X → U → X}
    {c : X → U → ℝ} {J : X → ℝ} {π : X → U} (hc0 : c 0 0 = 0)
    (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hB : IsBellmanPolicy f c J π) (x : X) :
    Tendsto (fun t : ℕ ↦ c ((fun z ↦ f z (π z))^[t] x) (π ((fun z ↦ f z (π z))^[t] x)))
      atTop (𝓝 0) :=
  (hB.summable_stageCost hc0 hc_pos hJ_nonneg x).tendsto_atTop_zero

/-- **Global asymptotic stability of Bellman policies on normed groups**: if `J` is nonnegative,
continuous at `0` with `J 0 = 0`, `(J, π)` is a Bellman policy, and `c` is positive definite with
radial separation `∀ r > 0, ∃ η > 0, ∀ x u, r ≤ ‖x‖ → η ≤ c x u`, then `x ↦ f x (π x)` is
globally asymptotically stable (`Dynamics.IsDiscreteGAS`). -/
theorem IsBellmanPolicy.isDiscreteGAS {X U : Type*} [NormedAddCommGroup X] [Zero U]
    {f : X → U → X} {c : X → U → ℝ} {J : X → ℝ} {π : X → U}
    (hc0 : c 0 0 = 0) (hc_pos : ∀ x u, (x, u) ≠ (0, 0) → 0 < c x u)
    (hJ0 : J 0 = 0) (hJ_nonneg : ∀ x, 0 ≤ J x) (hB : IsBellmanPolicy f c J π)
    (hJ_cont : ContinuousAt J 0)
    (hc_sep : ∀ r > 0, ∃ η > 0, ∀ x u, r ≤ ‖x‖ → η ≤ c x u) :
    IsDiscreteGAS (fun x ↦ f x (π x)) := by
  let g : X → X := fun x ↦ f x (π x)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hB.apply_zero_eq_zero hc_pos hJ0 hJ_nonneg,
      hB.step_zero_eq_zero hc0 hc_pos hJ0 hJ_nonneg]
  have hJ_mono : ∀ z, J (g z) ≤ J z := fun z ↦ by
    have hc_nn := stageCost_nonneg_of_pos hc0 hc_pos z (π z)
    linarith [(hB z).1]
  have hJ_iter_le : ∀ x t, J (g^[t] x) ≤ J x := fun x t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [Function.iterate_succ_apply']; exact (hJ_mono _).trans ih
  have hstab : IsDiscreteLyapunovStableAtZero g := by
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hc_sep ε hε
    have hcont : ∀ᶠ x in 𝓝 (0 : X), dist (J x) (J 0) < η :=
      Metric.tendsto_nhds.mp hJ_cont.tendsto η hη_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcont
    refine ⟨δ, hδ_pos, fun x hx t ↦ ?_⟩
    have hJx : J x < η := by
      have hd := hδ hx
      rw [hJ0, Real.dist_0_eq_abs] at hd
      exact (le_abs_self (J x)).trans_lt hd
    have hJt : J (g^[t] x) < η := (hJ_iter_le x t).trans_lt hJx
    rw [dist_zero_right]
    by_contra hge
    push Not at hge
    have hc_ge : η ≤ c (g^[t] x) (π (g^[t] x)) := hη (g^[t] x) (π (g^[t] x)) hge
    have hJB := (hB (g^[t] x)).1
    linarith [hJ_nonneg (g (g^[t] x))]
  have hattr : ∀ x : X, Tendsto (fun t : ℕ ↦ g^[t] x) atTop (𝓝 0) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hc_sep ε hε
    have hdecay := Metric.tendsto_atTop.mp (hB.tendsto_stageCost_zero hc0 hc_pos hJ_nonneg x)
      η hη_pos
    obtain ⟨T, hT⟩ := hdecay
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    push Not at hge
    have hlt := hT t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg (stageCost_nonneg_of_pos hc0 hc_pos _ _)] at hlt
    linarith [hη (g^[t] x) (π (g^[t] x)) hge]
  exact ⟨hg0, hstab, hattr⟩

end BellmanCLFGAS

/-! ### 4. Free-final-time first-hitting-set optimal control and sublevel convergence -/

section HittingLevelValue
variable {X U : Type*}

/-- Sublevel target set `{x : X | W x ≤ M}` of a terminal penalty function `W : X → ℝ` at level
`M : ℝ`. -/
def hittingLevelSet (W : X → ℝ) (M : ℝ) : Set X :=
  {x | W x ≤ M}

/-- Definitional characterization of `Dynamics.hittingLevelSet`. -/
theorem hittingLevelSet_def (W : X → ℝ) (M : ℝ) :
    hittingLevelSet W M = {x | W x ≤ M} := rfl

@[simp, grind =]
lemma mem_hittingLevelSet_iff {W : X → ℝ} {M : ℝ} {x : X} :
    x ∈ hittingLevelSet W M ↔ W x ≤ M := Iff.rfl

/-- Regularized finite-horizon hitting cost combining the `T`-step stage-cost sum and terminal
penalty `max (W (autonomousRollout f x u T)) M`. -/
def hittingCost (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ) (x : X) (T : ℕ)
    (u : ℕ → U) : ℝ :=
  (∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t)) +
    max (W (autonomousRollout f x u T)) M

/-- Definitional characterization of `Dynamics.hittingCost`. -/
theorem hittingCost_def (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ) (x : X) (T : ℕ)
    (u : ℕ → U) :
    hittingCost f c W M x T u =
      (∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t)) +
        max (W (autonomousRollout f x u T)) M := rfl

@[simp, grind =]
lemma hittingCost_zero (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ) (x : X) (u : ℕ → U) :
    hittingCost f c W M x 0 u = max (W x) M := by
  simp [hittingCost]

/-- One-step recursion for `Dynamics.hittingCost` at horizon `T + 1`. -/
lemma hittingCost_succ (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ) (x : X) (T : ℕ)
    (u : ℕ → U) :
    hittingCost f c W M x (T + 1) u =
      c x (u 0) + hittingCost f c W M (f x (u 0)) T (fun t ↦ u (t + 1)) := by
  rw [hittingCost_def, Finset.sum_range_succ', autonomousRollout_zero, autonomousRollout_one_add,
    hittingCost_def]
  have hsum : (∑ k ∈ Finset.range T, c (autonomousRollout f x u (k + 1)) (u (k + 1))) =
      ∑ k ∈ Finset.range T,
        c (autonomousRollout f (f x (u 0)) (fun t ↦ u (t + 1)) k) (u (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [autonomousRollout_one_add]
  rw [hsum]
  ring

/-- Set of horizon-and-control pairs `(T, u) : ℕ × (ℕ → U)` steering `x` into `Ω : Set X` at step
`T`. -/
def hittingFeasible (f : X → U → X) (Ω : Set X) (x : X) : Set (ℕ × (ℕ → U)) :=
  {p | autonomousRollout f x p.2 p.1 ∈ Ω}

/-- Definitional characterization of `Dynamics.hittingFeasible`. -/
theorem hittingFeasible_def (f : X → U → X) (Ω : Set X) (x : X) :
    hittingFeasible f Ω x = {p | autonomousRollout f x p.2 p.1 ∈ Ω} := rfl

@[simp, grind =]
lemma mem_hittingFeasible_iff {f : X → U → X} {Ω : Set X} {x : X} {p : ℕ × (ℕ → U)} :
    p ∈ hittingFeasible f Ω x ↔ autonomousRollout f x p.2 p.1 ∈ Ω := Iff.rfl

/-- Free-final-time first-hitting optimal value function `J_∞^M(x)` over all pairs
`(T, u) ∈ hittingFeasible f (hittingLevelSet W M) x`. -/
noncomputable def hittingLevelValue (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ)
    (x : X) : ℝ :=
  sInf ((fun p : ℕ × (ℕ → U) ↦ hittingCost f c W M x p.1 p.2) ''
    hittingFeasible f (hittingLevelSet W M) x)

/-- Definitional characterization of `Dynamics.hittingLevelValue`. -/
theorem hittingLevelValue_def (f : X → U → X) (c : X → U → ℝ) (W : X → ℝ) (M : ℝ) (x : X) :
    hittingLevelValue f c W M x =
      sInf ((fun p : ℕ × (ℕ → U) ↦ hittingCost f c W M x p.1 p.2) ''
        hittingFeasible f (hittingLevelSet W M) x) := rfl

private lemma le_hittingCost_of_nonneg {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) (W : X → ℝ) (M : ℝ) (x : X) (T : ℕ) (u : ℕ → U) :
    M ≤ hittingCost f c W M x T u := by
  rw [hittingCost_def]
  have hsum : 0 ≤ ∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t) :=
    Finset.sum_nonneg fun t _ ↦ hc _ _
  linarith [le_max_right (W (autonomousRollout f x u T)) M]

/-- Under nonnegative stage cost `∀ z v, 0 ≤ c z v`, the feasible hitting-cost image is bounded
below (by `M`). -/
theorem bddBelow_image_hittingCost {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) (W : X → ℝ) (M : ℝ) (x : X) :
    BddBelow ((fun p : ℕ × (ℕ → U) ↦ hittingCost f c W M x p.1 p.2) ''
      hittingFeasible f (hittingLevelSet W M) x) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨T, u⟩, -, rfl⟩
  exact le_hittingCost_of_nonneg hc W M x T u

/-- Under nonnegative stage cost and nonemptiness of `hittingFeasible`, `hittingLevelValue` is at
least `M`. -/
theorem le_hittingLevelValue {f : X → U → X} {c : X → U → ℝ} (hc : ∀ z v, 0 ≤ c z v)
    {W : X → ℝ} {M : ℝ} {x : X}
    (hfeas : (hittingFeasible f (hittingLevelSet W M) x).Nonempty) :
    M ≤ hittingLevelValue f c W M x := by
  rw [hittingLevelValue_def]
  refine le_csInf (hfeas.image _) ?_
  rintro _ ⟨⟨T, u⟩, -, rfl⟩
  exact le_hittingCost_of_nonneg hc W M x T u

/-- Whenever `x ∈ hittingLevelSet W M` and `U` is nonempty (so open-loop sequences exist),
`hittingLevelValue f c W M x = M` under nonnegative stage cost. -/
theorem hittingLevelValue_eq_of_mem [Nonempty U] {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) {W : X → ℝ} {M : ℝ} {x : X} (hx : x ∈ hittingLevelSet W M) :
    hittingLevelValue f c W M x = M := by
  classical
  let u₀ : ℕ → U := fun _ ↦ Classical.arbitrary U
  have hmem : (0, u₀) ∈ hittingFeasible f (hittingLevelSet W M) x := hx
  apply le_antisymm
  · rw [hittingLevelValue_def]
    calc
      sInf ((fun p : ℕ × (ℕ → U) ↦ hittingCost f c W M x p.1 p.2) ''
          hittingFeasible f (hittingLevelSet W M) x)
        ≤ hittingCost f c W M x 0 u₀ :=
          csInf_le (bddBelow_image_hittingCost hc W M x) ⟨(0, u₀), hmem, rfl⟩
      _ = M := by simp [hittingCost_zero, max_eq_right (mem_hittingLevelSet_iff.mp hx)]
  · exact le_hittingLevelValue hc ⟨(0, u₀), hmem⟩

/-- **Outer Bellman optimality equation** for `Dynamics.hittingLevelValue`: if every state can be
steered into `hittingLevelSet W M`, `c` is nonnegative, and `x ∉ hittingLevelSet W M`, then the
one-step Bellman range at `x` is bounded below and
`hittingLevelValue f c W M x = ⨅ u : U, (c x u + hittingLevelValue f c W M (f x u))`. -/
theorem hittingLevelValue_eq_ciInf_of_notMem {f : X → U → X} {c : X → U → ℝ} {W : X → ℝ}
    {M : ℝ} (hfeas : ∀ z, (hittingFeasible f (hittingLevelSet W M) z).Nonempty)
    (hc : ∀ z v, 0 ≤ c z v) {x : X} (hx : x ∉ hittingLevelSet W M) :
    BddBelow (Set.range fun u : U ↦ c x u + hittingLevelValue f c W M (f x u)) ∧
      hittingLevelValue f c W M x =
        ⨅ u : U, (c x u + hittingLevelValue f c W M (f x u)) := by
  obtain ⟨⟨_, u_wit⟩, -⟩ := hfeas x
  have : Nonempty U := ⟨u_wit 0⟩
  have hbdd : BddBelow (Set.range fun u : U ↦ c x u + hittingLevelValue f c W M (f x u)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hM := le_hittingLevelValue hc (hfeas (f x u))
    linarith [hc x u]
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · refine le_ciInf fun u₀ ↦ ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt := exists_lt_of_csInf_lt ((hfeas (f x u₀)).image
      (fun p : ℕ × (ℕ → U) ↦ hittingCost f c W M (f x u₀) p.1 p.2))
      (lt_add_of_pos_right (hittingLevelValue f c W M (f x u₀)) hε)
    rcases hlt with ⟨_, ⟨⟨S, w⟩, hSw, rfl⟩, hcost⟩
    have hcons_feas : (S + 1, consControl u₀ w) ∈ hittingFeasible f (hittingLevelSet W M) x := by
      rw [mem_hittingFeasible_iff, autonomousRollout_one_add]
      exact hSw
    have hle : hittingLevelValue f c W M x ≤ hittingCost f c W M x (S + 1) (consControl u₀ w) :=
      csInf_le (bddBelow_image_hittingCost hc W M x) ⟨(S + 1, consControl u₀ w), hcons_feas, rfl⟩
    have hsucc : hittingCost f c W M x (S + 1) (consControl u₀ w) =
        c x u₀ + hittingCost f c W M (f x u₀) S w := hittingCost_succ f c W M x S (consControl u₀ w)
    linarith
  · rw [hittingLevelValue_def]
    refine le_csInf ((hfeas x).image _) ?_
    rintro _ ⟨⟨T, u⟩, hTu, rfl⟩
    dsimp only
    cases T with
    | zero => exact False.elim (hx hTu)
    | succ S =>
      rw [hittingCost_succ]
      have hS_feas : (S, fun t ↦ u (t + 1)) ∈
          hittingFeasible f (hittingLevelSet W M) (f x (u 0)) := by
        rw [mem_hittingFeasible_iff] at hTu ⊢
        rwa [← autonomousRollout_one_add]
      have hval_le : hittingLevelValue f c W M (f x (u 0)) ≤
          hittingCost f c W M (f x (u 0)) S (fun t ↦ u (t + 1)) :=
        csInf_le (bddBelow_image_hittingCost hc W M (f x (u 0)))
          ⟨(S, fun t ↦ u (t + 1)), hS_feas, rfl⟩
      exact (ciInf_le hbdd (u 0)).trans (add_le_add_right hval_le (c x (u 0)))

/-- **Finite-time entry guarantee** under an outer Bellman policy: if `π` satisfies the outer
Bellman decrease inequality outside `hittingLevelSet W M` and `c` is bounded below by `δ > 0`
outside `hittingLevelSet W M`, then every initial state `x₀ : X` enters `hittingLevelSet W M` in
finite time under `z ↦ f z (π z)`. -/
theorem exists_mem_hittingLevelSet_of_outerBellman {f : X → U → X} {c : X → U → ℝ}
    {W : X → ℝ} {M : ℝ} {π : X → U}
    (hB_out : ∀ x ∉ hittingLevelSet W M,
      c x (π x) + hittingLevelValue f c W M (f x (π x)) ≤ hittingLevelValue f c W M x)
    (hfeas : ∀ z, (hittingFeasible f (hittingLevelSet W M) z).Nonempty)
    (hc : ∀ z v, 0 ≤ c z v)
    (hfloor : ∃ δ > 0, ∀ x ∉ hittingLevelSet W M, ∀ u, δ ≤ c x u) (x₀ : X) :
    ∃ T : ℕ, (fun z ↦ f z (π z))^[T] x₀ ∈ hittingLevelSet W M := by
  by_contra hno
  push Not at hno
  obtain ⟨δ, hδ_pos, hδ⟩ := hfloor
  let g : X → X := fun z ↦ f z (π z)
  have hdec : ∀ N : ℕ,
      hittingLevelValue f c W M (g^[N] x₀) ≤ hittingLevelValue f c W M x₀ - N * δ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hnot : g^[N] x₀ ∉ hittingLevelSet W M := hno N
      have hstep := hB_out (g^[N] x₀) hnot
      have hcN := hδ (g^[N] x₀) hnot (π (g^[N] x₀))
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((hittingLevelValue f c W M x₀ - M) / δ)
  have hgt : hittingLevelValue f c W M x₀ - M < N * δ := (div_lt_iff₀ hδ_pos).mp hN
  have hlow : M ≤ hittingLevelValue f c W M (g^[N] x₀) :=
    le_hittingLevelValue hc (hfeas (g^[N] x₀))
  linarith [hdec N]

/-- **Exterior-floor summable entry helper (`δ ≤ c z v`)**: if `c` has a positive lower bound
`δ > 0` outside `hittingLevelSet W M`, every control sequence with summable stage cost reaches
`hittingLevelSet W M` at some finite step `T : ℕ`. -/
theorem exists_mem_hittingLevelSet_of_summable_of_le {f : X → U → X} {c : X → U → ℝ}
    {W : X → ℝ} {M : ℝ} (hfloor : ∃ δ > 0, ∀ z ∉ hittingLevelSet W M, ∀ v, δ ≤ c z v)
    {x : X} {u : ℕ → U} (hsum : Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet W M := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hfloor
  have htend := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero δ hδ_pos
  obtain ⟨T, hT⟩ := htend
  refine ⟨T, ?_⟩
  by_contra hnot
  have hlt := hT T le_rfl
  rw [Real.dist_0_eq_abs] at hlt
  have hge := hδ (autonomousRollout f x u T) hnot (u T)
  linarith [le_abs_self (c (autonomousRollout f x u T) (u T))]

/-- **Strict-gap summable entry helper (`δ < c z v`)**: if `∃ δ > 0, ∀ z ∉ hittingLevelSet W M,
∀ v, δ < c z v`, every control sequence with summable stage cost enters `hittingLevelSet W M` at
some finite step `T : ℕ`. -/
theorem exists_mem_hittingLevelSet_of_summable_of_lt {f : X → U → X} {c : X → U → ℝ}
    {W : X → ℝ} {M : ℝ} (hgap : ∃ δ > 0, ∀ z ∉ hittingLevelSet W M, ∀ v, δ < c z v)
    {x : X} {u : ℕ → U} (hsum : Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet W M := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hgap
  exact exists_mem_hittingLevelSet_of_summable_of_le ⟨δ, hδ_pos, fun z hz v ↦ (hδ z hz v).le⟩ hsum

/-- **Metric-coercivity summable entry helper**: if `hittingLevelSet W M` contains an open ball
`{z | dist z 0 < r}` and `c` is bounded below by `η > 0` whenever `r ≤ dist z 0`, then every
control sequence with summable stage cost enters `hittingLevelSet W M` in finite time. -/
theorem exists_mem_hittingLevelSet_of_summable_of_metric [PseudoMetricSpace X] [Zero X]
    {f : X → U → X} {c : X → U → ℝ} {W : X → ℝ} {M r : ℝ}
    (hball : ∀ z : X, dist z 0 < r → z ∈ hittingLevelSet W M)
    (hsep : ∃ η > 0, ∀ z : X, ∀ v : U, r ≤ dist z 0 → η ≤ c z v)
    {x : X} {u : ℕ → U} (hsum : Summable (fun t ↦ c (autonomousRollout f x u t) (u t))) :
    ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet W M := by
  obtain ⟨η, hη_pos, hη⟩ := hsep
  refine exists_mem_hittingLevelSet_of_summable_of_le ⟨η, hη_pos, fun z hz v ↦ ?_⟩ hsum
  refine hη z v ?_
  by_contra hlt
  push Not at hlt
  exact hz (hball z hlt)

/-- **Lower non-asymptotic sandwich bound**: when `c` is nonnegative, `infiniteHorizonValue` is
finite on `hittingLevelSet W M`, `infiniteHorizonOptCost` is bounded above on `hittingLevelSet W M`,
and `x` can reach `hittingLevelSet W M`, `infiniteHorizonValue f c x` is finite and
`J*(x) + M - sSup (J* '' hittingLevelSet W M) ≤ J_∞^M(x)`. -/
theorem infiniteHorizonOptCost_add_sub_sSup_le_hittingLevelValue {f : X → U → X}
    {c : X → U → ℝ} (hc : ∀ z v, 0 ≤ c z v) {W : X → ℝ} {M : ℝ} {x : X}
    (hfin_set : ∀ z ∈ hittingLevelSet W M, infiniteHorizonValue f c z ≠ ⊤)
    (hbdd_set : BddAbove (infiniteHorizonOptCost f c '' hittingLevelSet W M))
    (hfeas : (hittingFeasible f (hittingLevelSet W M) x).Nonempty) :
    infiniteHorizonValue f c x ≠ ⊤ ∧
      infiniteHorizonOptCost f c x + M - sSup (infiniteHorizonOptCost f c '' hittingLevelSet W M) ≤
        hittingLevelValue f c W M x := by
  have hfeas' := hfeas
  obtain ⟨⟨T₀, u₀⟩, hT₀⟩ := hfeas
  obtain ⟨hfinx, -⟩ := infiniteHorizonOptCost_le_sum_add hc (hfin_set _ hT₀)
  refine ⟨hfinx, ?_⟩
  rw [hittingLevelValue_def]
  refine le_csInf (hfeas'.image _) ?_
  rintro _ ⟨⟨T, u⟩, hTu, rfl⟩
  dsimp only
  obtain ⟨-, hdp⟩ := infiniteHorizonOptCost_le_sum_add hc (hfin_set _ hTu)
  dsimp only at hdp
  have hsup : infiniteHorizonOptCost f c (autonomousRollout f x u T) ≤
      sSup (infiniteHorizonOptCost f c '' hittingLevelSet W M) :=
    le_csSup hbdd_set ⟨autonomousRollout f x u T, hTu, rfl⟩
  have hmax : max (W (autonomousRollout f x u T)) M = M :=
    max_eq_right (mem_hittingLevelSet_iff.mp hTu)
  rw [hittingCost_def, hmax]
  linarith

/-- **Upper non-asymptotic sandwich bound**: when `c` is nonnegative, `infiniteHorizonValue f c x`
is finite, and every summable trajectory from `x` enters `hittingLevelSet W M`, `hittingFeasible`
is nonempty at `x` and `J_∞^M(x) ≤ J*(x) + M`. -/
theorem hittingLevelValue_le_infiniteHorizonOptCost_add {f : X → U → X} {c : X → U → ℝ}
    (hc : ∀ z v, 0 ≤ c z v) {W : X → ℝ} {M : ℝ} {x : X}
    (hfinx : infiniteHorizonValue f c x ≠ ⊤)
    (hentry : ∀ u : ℕ → U, Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) →
      ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet W M) :
    (hittingFeasible f (hittingLevelSet W M) x).Nonempty ∧
      hittingLevelValue f c W M x ≤ infiniteHorizonOptCost f c x + M := by
  have hex : ∃ u : ℕ → U, Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) :=
    (infiniteHorizonValue_ne_top_iff hc x).mp hfinx
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨T₀, hT₀⟩ := hentry u₀ hu₀
  have hfeas : (hittingFeasible f (hittingLevelSet W M) x).Nonempty := ⟨(T₀, u₀), hT₀⟩
  refine ⟨hfeas, ?_⟩
  have hbound : ∀ u : ℕ → U, Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) →
      hittingLevelValue f c W M x - M ≤ ∑' t : ℕ, c (autonomousRollout f x u t) (u t) := by
    intro u hu
    obtain ⟨T, hT⟩ := hentry u hu
    have hval_le : hittingLevelValue f c W M x ≤ hittingCost f c W M x T u :=
      csInf_le (bddBelow_image_hittingCost hc W M x) ⟨(T, u), hT, rfl⟩
    have hmax : max (W (autonomousRollout f x u T)) M = M :=
      max_eq_right (mem_hittingLevelSet_iff.mp hT)
    have hpart : (∑ t ∈ Finset.range T, c (autonomousRollout f x u t) (u t)) ≤
        ∑' t : ℕ, c (autonomousRollout f x u t) (u t) :=
      hu.sum_le_tsum (Finset.range T) fun t _ ↦ hc _ _
    rw [hittingCost_def, hmax] at hval_le
    linarith
  have hsInf_ge : hittingLevelValue f c W M x - M ≤ infiniteHorizonOptCost f c x := by
    rw [infiniteHorizonOptCost_eq_sInf hc ⟨u₀, hu₀⟩]
    refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hbound u hu
  linarith

/-- **Sublevel hitting-cost convergence as `M → 0⁺`**: if `infiniteHorizonOptCost f c` is
continuous at `0` (`f 0 0 = 0`, `c 0 0 = 0`, `0 ≤ c`), `infiniteHorizonValue` is finite near `0`
and at `x`, `hittingLevelSet W M` shrinks to `0` as `M → 0⁺`, and summable trajectories from `x`
enter `hittingLevelSet W M` for small `M > 0`, then `hittingLevelValue f c W M x →
infiniteHorizonOptCost f c x` along `𝓝[>] 0`. -/
theorem tendsto_hittingLevelValue_nhdsWithin_zero [PseudoMetricSpace X] [Zero X] [Zero U]
    {f : X → U → X} {c : X → U → ℝ} {W : X → ℝ} {x : X}
    (hc : ∀ z v, 0 ≤ c z v) (hf0 : f 0 0 = 0) (hc0 : c 0 0 = 0)
    (hcont0 : ContinuousAt (infiniteHorizonOptCost f c) 0)
    (hfin_loc : ∃ r₀ > 0, ∀ z : X, dist z 0 < r₀ → infiniteHorizonValue f c z ≠ ⊤)
    (hshrink : ∀ r > 0, ∃ μ > 0, ∀ M, 0 < M → M < μ → ∀ z ∈ hittingLevelSet W M, dist z 0 < r)
    (hentry : ∃ μ₀ > 0, ∀ M, 0 < M → M < μ₀ → ∀ u : ℕ → U,
      Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) →
      ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet W M)
    (hfinx : infiniteHorizonValue f c x ≠ ⊤) :
    Tendsto (fun M : ℝ ↦ hittingLevelValue f c W M x) (𝓝[>] 0)
      (𝓝 (infiniteHorizonOptCost f c x)) := by
  have hJ0 : infiniteHorizonOptCost f c 0 = 0 := infiniteHorizonOptCost_zero hf0 hc0
  obtain ⟨r₀, hr₀_pos, hfin_r₀⟩ := hfin_loc
  obtain ⟨μ₀, hμ₀_pos, hentry_μ₀⟩ := hentry
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcont_ev : ∀ᶠ z in 𝓝 (0 : X), dist (infiniteHorizonOptCost f c z)
      (infiniteHorizonOptCost f c 0) < ε / 2 :=
    Metric.tendsto_nhds.mp hcont0.tendsto (ε / 2) hε2
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hcont_ev
  let r : ℝ := min r₀ δ₁
  have hr_pos : 0 < r := lt_min hr₀_pos hδ₁_pos
  obtain ⟨μ₁, hμ₁_pos, hμ₁⟩ := hshrink r hr_pos
  let μ : ℝ := min μ₀ (min μ₁ (ε / 2))
  have hμ_pos : 0 < μ := lt_min hμ₀_pos (lt_min hμ₁_pos hε2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨μ, hμ_pos, fun M hM_dist hM_pos ↦ ?_⟩
  rw [Set.mem_Ioi] at hM_pos
  have hM_lt_μ : M < μ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hM_pos] at hM_dist
    exact hM_dist
  have hM_μ₀ : M < μ₀ := hM_lt_μ.trans_le (min_le_left _ _)
  have hM_μ₁ : M < μ₁ :=
    (hM_lt_μ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hM_ε2 : M < ε / 2 :=
    (hM_lt_μ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨hfeasM, hupper⟩ := hittingLevelValue_le_infiniteHorizonOptCost_add hc hfinx
    (hentry_μ₀ M hM_pos hM_μ₀)
  have hfeasM' := hfeasM
  have hfin_set : ∀ z ∈ hittingLevelSet W M, infiniteHorizonValue f c z ≠ ⊤ := fun z hz ↦
    hfin_r₀ z ((hμ₁ M hM_pos hM_μ₁ z hz).trans_le (min_le_left _ _))
  have hub_set : ∀ z ∈ hittingLevelSet W M, infiniteHorizonOptCost f c z ≤ ε / 2 := by
    intro z hz
    have hdz : dist z 0 < δ₁ := (hμ₁ M hM_pos hM_μ₁ z hz).trans_le (min_le_right _ _)
    have hdJ := hδ₁ hdz
    rw [hJ0, Real.dist_0_eq_abs, abs_of_nonneg (infiniteHorizonOptCost_nonneg f c z)] at hdJ
    exact hdJ.le
  have hbdd_set : BddAbove (infiniteHorizonOptCost f c '' hittingLevelSet W M) := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hub_set z hz
  obtain ⟨⟨T_w, u_w⟩, hTw⟩ := hfeasM
  have hΩ_ne : (hittingLevelSet W M).Nonempty := ⟨autonomousRollout f x u_w T_w, hTw⟩
  have hsSup_le : sSup (infiniteHorizonOptCost f c '' hittingLevelSet W M) ≤ ε / 2 := by
    refine csSup_le (hΩ_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hub_set z hz
  obtain ⟨-, hlower⟩ := infiniteHorizonOptCost_add_sub_sSup_le_hittingLevelValue hc
    hfin_set hbdd_set hfeasM'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end HittingLevelValue

/-! ### 5. Composite outer-hitting and local-Lyapunov global stabilization -/

section CompositePolicy

/-- If `π_loc` maps `Ω` into `Ω` under `f`, then `Ω` is positively invariant inside `Set.univ`
under the switched policy `x ↦ if x ∈ Ω then π_loc x else π_out x`. -/
theorem isPositiveInvariantSet_compositePolicy {X U : Type*} {Ω : Set X} [DecidablePred (· ∈ Ω)]
    {f : X → U → X} {π_loc : X → U} (π_out : X → U)
    (hinv : ∀ x ∈ Ω, f x (π_loc x) ∈ Ω) :
    IsPositiveInvariantSet (fun x ↦ f x (if x ∈ Ω then π_loc x else π_out x)) Set.univ Ω := by
  refine ⟨Set.subset_univ Ω, fun x hx ↦ ?_⟩
  simp only [hx, ↓reduceIte]
  exact hinv x hx

/-- **Composite outer-hitting + local-Lyapunov GAS theorem**: if `Ω` contains `0` in its interior,
`π_loc` renders `Ω` positively invariant with `f 0 (π_loc 0) = 0` and decreases a local Lyapunov
function `W` on `Ω` (continuous at `0` with `W 0 = 0`, radial positivity, and radial strict
decrease on `Ω`), and `π_out` drives every initial state into `Ω` in finite time, then the
composite closed-loop map `x ↦ f x (if x ∈ Ω then π_loc x else π_out x)` is globally asymptotically
stable (`Dynamics.IsDiscreteGAS`). -/
theorem isDiscreteGAS_compositePolicy {X U : Type*} [NormedAddCommGroup X] {Ω : Set X}
    [DecidablePred (· ∈ Ω)] {f : X → U → X} {π_loc π_out : X → U} {W : X → ℝ}
    (h0_int : (0 : X) ∈ interior Ω)
    (hΩ_inv : ∀ x ∈ Ω, f x (π_loc x) ∈ Ω)
    (hf0 : f 0 (π_loc 0) = 0)
    (hW_cont : ContinuousAt W 0) (hW0 : W 0 = 0)
    (hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x)
    (hW_mono : ∀ x ∈ Ω, W (f x (π_loc x)) ≤ W x)
    (hW_pos : ∀ r > 0, ∃ η > 0, ∀ x ∈ Ω, r ≤ ‖x‖ → η ≤ W x)
    (hW_dec : ∀ r > 0, ∃ η > 0, ∀ x ∈ Ω, r ≤ ‖x‖ → η ≤ W x - W (f x (π_loc x)))
    (hout : ∀ x₀ : X, ∃ T : ℕ, (fun z ↦ f z (π_out z))^[T] x₀ ∈ Ω) :
    IsDiscreteGAS (fun x ↦ f x (if x ∈ Ω then π_loc x else π_out x)) := by
  let g : X → X := fun x ↦ f x (if x ∈ Ω then π_loc x else π_out x)
  let g_out : X → X := fun z ↦ f z (π_out z)
  have h0_mem : (0 : X) ∈ Ω := interior_subset h0_int
  have hg0 : g 0 = 0 := by simp [g, h0_mem, hf0]
  have hpinv : IsPositiveInvariantSet g Set.univ Ω :=
    isPositiveInvariantSet_compositePolicy π_out hΩ_inv
  have hg_mem : ∀ y ∈ Ω, ∀ k : ℕ, g^[k] y ∈ Ω := fun y hy k ↦ by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpinv.mapsTo ih
  have hg_loc_eq : ∀ y ∈ Ω, g y = f y (π_loc y) := fun y hy ↦ by simp [g, hy]
  have hW_iter_le : ∀ y ∈ Ω, ∀ k : ℕ, W (g^[k] y) ≤ W y := fun y hy k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk_mem := hg_mem y hy k
      rw [Function.iterate_succ_apply', hg_loc_eq _ hk_mem]
      exact (hW_mono _ hk_mem).trans ih
  have hg_enter : ∀ x₀ : X, ∃ T : ℕ, g^[T] x₀ ∈ Ω := by
    intro x₀
    classical
    let T_star : ℕ := Nat.find (hout x₀)
    have hT_mem : g_out^[T_star] x₀ ∈ Ω := Nat.find_spec (hout x₀)
    have hagree : ∀ k ≤ T_star, g^[k] x₀ = g_out^[k] x₀ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk_lt : k < T_star := Nat.lt_of_succ_le hk
        have hnot : g_out^[k] x₀ ∉ Ω := Nat.find_min (hout x₀) hk_lt
        have heqk : g^[k] x₀ = g_out^[k] x₀ := ih hk_lt.le
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heqk]
        simp [g, g_out, hnot]
    exact ⟨T_star, (hagree T_star le_rfl).symm ▸ hT_mem⟩
  have hattr_Ω : ∀ y ∈ Ω, Tendsto (fun k : ℕ ↦ g^[k] y) atTop (𝓝 0) := by
    intro y hy
    let Δ : ℕ → ℝ := fun k ↦ W (g^[k] y) - W (g^[k + 1] y)
    have hΔ_eq : ∀ k, Δ k = W (g^[k] y) - W (f (g^[k] y) (π_loc (g^[k] y))) := fun k ↦ by
      have hk_mem := hg_mem y hy k
      change W (g^[k] y) - W (g^[k + 1] y) = _
      rw [Function.iterate_succ_apply', hg_loc_eq _ hk_mem]
    have hΔ_nonneg : ∀ k, 0 ≤ Δ k := fun k ↦ by
      rw [hΔ_eq k]
      linarith [hW_mono _ (hg_mem y hy k)]
    have hΔ_tel : ∀ N : ℕ, (∑ k ∈ Finset.range N, Δ k) = W y - W (g^[N] y) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        change W y - W (g^[N] y) + (W (g^[N] y) - W (g^[N + 1] y)) = W y - W (g^[N + 1] y)
        ring
    have hΔ_sum : Summable Δ := by
      refine summable_of_sum_range_le (c := W y) hΔ_nonneg fun N ↦ ?_
      rw [hΔ_tel N]
      linarith [hW_nonneg (g^[N] y) (hg_mem y hy N)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hW_dec ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hΔ_sum.tendsto_atTop_zero η hη_pos
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hge
    push Not at hge
    have hk_mem := hg_mem y hy k
    have hlt := hK k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hΔ_nonneg k)] at hlt
    have hge_dec : η ≤ Δ k := by
      rw [hΔ_eq k]
      exact hη (g^[k] y) hk_mem hge
    linarith
  have hattr : ∀ x₀ : X, Tendsto (fun t : ℕ ↦ g^[t] x₀) atTop (𝓝 0) := by
    intro x₀
    obtain ⟨T, hT⟩ := hg_enter x₀
    rw [← tendsto_add_atTop_iff_nat T]
    have hshift : (fun k : ℕ ↦ g^[k + T] x₀) = fun k : ℕ ↦ g^[k] (g^[T] x₀) := by
      funext k
      exact Function.iterate_add_apply g k T x₀
    rw [hshift]
    exact hattr_Ω (g^[T] x₀) hT
  have hstab : IsDiscreteLyapunovStableAtZero g := by
    obtain ⟨r_Ω, hr_Ω_pos, hr_Ω⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hW_pos ε hε
    have hcont : ∀ᶠ x in 𝓝 (0 : X), dist (W x) (W 0) < η :=
      Metric.tendsto_nhds.mp hW_cont.tendsto η hη_pos
    obtain ⟨δ_W, hδ_W_pos, hδ_W⟩ := Metric.eventually_nhds_iff.mp hcont
    refine ⟨min r_Ω δ_W, lt_min hr_Ω_pos hδ_W_pos, fun x hx t ↦ ?_⟩
    have hx_Ω : x ∈ Ω := hr_Ω (hx.trans_le (min_le_left _ _))
    have hWx : W x < η := by
      have hd := hδ_W (hx.trans_le (min_le_right _ _))
      rw [hW0, Real.dist_0_eq_abs] at hd
      exact (le_abs_self (W x)).trans_lt hd
    have hWt : W (g^[t] x) < η := (hW_iter_le x hx_Ω t).trans_lt hWx
    rw [dist_zero_right]
    by_contra hge
    push Not at hge
    linarith [hη (g^[t] x) (hg_mem x hx_Ω t) hge]
  exact ⟨hg0, hstab, hattr⟩

end CompositePolicy

/-! ### 6. Closed-form scalar benchmark and nonnegativity sharpness counterexample -/

section Benchmarks

/-- **Positive scalar benchmark** (`f x u = u`, `c x u = x ^ 2 + u ^ 2`, `W x = x ^ 2`):
jointly instantiates `infiniteHorizonValue ≠ ⊤`, `infiniteHorizonOptCost = fun x ↦ x ^ 2`,
`IsBellmanPolicy`, `IsDiscreteCLF`, `IsDiscreteGAS`, and `M → 0⁺` convergence of
`hittingLevelValue`. -/
theorem scalarDirectBenchmark :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ u
    let c : ℝ → ℝ → ℝ := fun x u ↦ x ^ 2 + u ^ 2
    let J : ℝ → ℝ := fun x ↦ x ^ 2
    let π : ℝ → ℝ := fun _ ↦ 0
    (∀ x : ℝ, infiniteHorizonValue f c x ≠ ⊤) ∧
      (∀ x : ℝ, infiniteHorizonOptCost f c x = J x) ∧
      IsBellmanPolicy f c J π ∧
      IsDiscreteCLF f J ∧
      IsDiscreteGAS (fun x ↦ f x (π x)) ∧
      ∀ x : ℝ, Tendsto (fun M : ℝ ↦ hittingLevelValue f c J M x) (𝓝[>] 0)
        (𝓝 (infiniteHorizonOptCost f c x)) := by
  intro f c J π
  have hc_nn : ∀ x u : ℝ, 0 ≤ c x u := fun x u ↦ by dsimp [c]; positivity
  have hc0 : c 0 0 = 0 := by simp [c]
  have hc_pos : ∀ x u : ℝ, (x, u) ≠ (0, 0) → 0 < c x u := by
    intro x u hne
    dsimp [c]
    by_cases hx : x = 0
    · have hu : u ≠ 0 := fun hu ↦ hne (Prod.ext hx hu)
      subst hx; positivity
    · positivity
  have hzero_hasSum : ∀ x : ℝ,
      HasSum (fun t : ℕ ↦ c (autonomousRollout f x (fun _ ↦ (0 : ℝ)) t) (0 : ℝ)) (x ^ 2) := by
    intro x
    have hsingle : HasSum (fun t : ℕ ↦ c (autonomousRollout f x (fun _ ↦ (0 : ℝ)) t) (0 : ℝ))
        (c (autonomousRollout f x (fun _ ↦ (0 : ℝ)) 0) (0 : ℝ)) := by
      refine hasSum_single (0 : ℕ) fun t ht ↦ ?_
      cases t with
      | zero => exact False.elim (ht rfl)
      | succ k => simp [c, f]
    simpa [c] using hsingle
  have hfin : ∀ x : ℝ, infiniteHorizonValue f c x ≠ ⊤ := fun x ↦
    (infiniteHorizonValue_ne_top_iff hc_nn x).mpr ⟨fun _ ↦ 0, (hzero_hasSum x).summable⟩
  have hopt : ∀ x : ℝ, infiniteHorizonOptCost f c x = J x := by
    intro x
    apply le_antisymm
    · calc
        infiniteHorizonOptCost f c x
          ≤ ∑' t : ℕ, c (autonomousRollout f x (fun _ ↦ (0 : ℝ)) t) (0 : ℝ) :=
            infiniteHorizonOptCost_le_tsum hc_nn (hzero_hasSum x).summable
        _ = J x := (hzero_hasSum x).tsum_eq
    · rw [infiniteHorizonOptCost_eq_sInf hc_nn ⟨fun _ ↦ 0, (hzero_hasSum x).summable⟩]
      refine le_csInf ⟨x ^ 2, ⟨fun _ ↦ 0, (hzero_hasSum x).summable, (hzero_hasSum x).tsum_eq⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have h0 : c (autonomousRollout f x u 0) (u 0) ≤
          ∑' t : ℕ, c (autonomousRollout f x u t) (u t) :=
        hu.le_tsum 0 fun t _ ↦ hc_nn _ _
      have hx2 : J x ≤ c (autonomousRollout f x u 0) (u 0) := by
        dsimp [J, c]; nlinarith [sq_nonneg (u 0)]
      exact hx2.trans h0
  have hB : IsBellmanPolicy f c J π := by
    intro x
    refine ⟨by simp [J, c, f, π], fun u ↦ ?_⟩
    dsimp [J, c, f]
    nlinarith [sq_nonneg u]
  have hJ0 : J 0 = 0 := by simp [J]
  have hJ_nn : ∀ x : ℝ, 0 ≤ J x := fun x ↦ sq_nonneg x
  have hCLF : IsDiscreteCLF f J := hB.isDiscreteCLF hc_pos hJ0 hJ_nn
  have hc_sep : ∀ r : ℝ, r > 0 → ∃ η > 0, ∀ x u : ℝ, r ≤ ‖x‖ → η ≤ c x u := by
    intro r hr
    refine ⟨r ^ 2, sq_pos_of_pos hr, fun x u hx ↦ ?_⟩
    have hx2 : r ^ 2 ≤ x ^ 2 := by
      rw [Real.norm_eq_abs] at hx
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hr.le hx 2
    dsimp [c]
    linarith [sq_nonneg u]
  have hJ_cont : ContinuousAt J 0 := (continuous_pow 2).continuousAt
  have hGAS : IsDiscreteGAS (fun x ↦ f x (π x)) :=
    hB.isDiscreteGAS hc0 hc_pos hJ0 hJ_nn hJ_cont hc_sep
  have htend : ∀ x : ℝ, Tendsto (fun M : ℝ ↦ hittingLevelValue f c J M x) (𝓝[>] 0)
      (𝓝 (infiniteHorizonOptCost f c x)) := by
    intro x
    have hcont_opt : ContinuousAt (infiniteHorizonOptCost f c) 0 := by
      have heq : infiniteHorizonOptCost f c = J := funext hopt
      rw [heq]
      exact hJ_cont
    have hshrink : ∀ r : ℝ, r > 0 → ∃ μ > 0, ∀ M : ℝ, 0 < M → M < μ →
        ∀ z ∈ hittingLevelSet J M, dist z 0 < r := by
      intro r hr
      refine ⟨r ^ 2, sq_pos_of_pos hr, fun M _ hM z hz ↦ ?_⟩
      rw [mem_hittingLevelSet_iff] at hz
      have hz2 : |z| ^ 2 < r ^ 2 := by simpa [J, sq_abs] using hz.trans_lt hM
      rw [Real.dist_0_eq_abs]
      nlinarith [abs_nonneg z]
    have hentry : ∃ μ₀ > 0, ∀ M : ℝ, 0 < M → M < μ₀ → ∀ u : ℕ → ℝ,
        Summable (fun t ↦ c (autonomousRollout f x u t) (u t)) →
        ∃ T : ℕ, autonomousRollout f x u T ∈ hittingLevelSet J M := by
      refine ⟨1, zero_lt_one, fun M hM _ u hu ↦ ?_⟩
      have hsepM : ∃ η > 0, ∀ z v : ℝ, Real.sqrt M ≤ dist z 0 → η ≤ c z v := by
        obtain ⟨η, hη_pos, hη⟩ := hc_sep (Real.sqrt M) (Real.sqrt_pos.mpr hM)
        exact ⟨η, hη_pos, fun z v hdist ↦ hη z v (by simpa [dist_zero_right] using hdist)⟩
      refine exists_mem_hittingLevelSet_of_summable_of_metric (fun z hz ↦ ?_) hsepM hu
      rw [mem_hittingLevelSet_iff]
      rw [Real.dist_0_eq_abs] at hz
      have hsq : |z| ^ 2 ≤ (Real.sqrt M) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg z) hz.le 2
      simpa [J, sq_abs, Real.sq_sqrt hM.le] using hsq
    exact tendsto_hittingLevelValue_nhdsWithin_zero hc_nn rfl hc0 hcont_opt
      ⟨1, zero_lt_one, fun z _ ↦ hfin z⟩ hshrink hentry (hfin x)
  exact ⟨hfin, hopt, hB, hCLF, hGAS, htend⟩

/-- **Sharpness counterexample (`¬ IsDiscreteGAS` without `0 ≤ J`)**: on the controllable scalar
system `f x u = 2 * x + u` with positive-definite quadratic cost `c x u = x ^ 2 + u ^ 2`, the
negative Riccati solution `J x = (2 - √5) * x ^ 2` and gain
`π x = -(2 * (2 - √5) / (3 - √5)) * x` satisfy `c 0 0 = 0`, `∀ (x, u) ≠ (0, 0), 0 < c x u`,
`J 0 = 0`, and `IsBellmanPolicy f c J π`, yet `J 1 < 0` and
`¬ IsDiscreteGAS (fun x ↦ f x (π x))`. -/
theorem exists_bellmanPolicy_neg_not_isDiscreteGAS :
    let f : ℝ → ℝ → ℝ := fun x u ↦ 2 * x + u
    let c : ℝ → ℝ → ℝ := fun x u ↦ x ^ 2 + u ^ 2
    let J : ℝ → ℝ := fun x ↦ (2 - Real.sqrt 5) * x ^ 2
    let π : ℝ → ℝ := fun x ↦ -(2 * (2 - Real.sqrt 5) / (3 - Real.sqrt 5)) * x
    c 0 0 = 0 ∧
      (∀ x u : ℝ, (x, u) ≠ (0, 0) → 0 < c x u) ∧
      J 0 = 0 ∧
      IsBellmanPolicy f c J π ∧
      J 1 < 0 ∧
      ¬ IsDiscreteGAS (fun x ↦ f x (π x)) := by
  intro f c J π
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hden_pos : 0 < (3 : ℝ) - Real.sqrt 5 := sub_pos.mpr hsqrt5_lt3
  have hden_ne : (3 : ℝ) - Real.sqrt 5 ≠ 0 := hden_pos.ne'
  have hc0 : c 0 0 = 0 := by simp [c]
  have hc_pos : ∀ x u : ℝ, (x, u) ≠ (0, 0) → 0 < c x u := by
    intro x u hne
    dsimp [c]
    by_cases hx : x = 0
    · have hu : u ≠ 0 := fun hu ↦ hne (Prod.ext hx hu)
      subst hx; positivity
    · positivity
  have hJ0 : J 0 = 0 := by simp [J]
  have hsq_id : ∀ x u : ℝ,
      c x u + J (f x u) - J x = (3 - Real.sqrt 5) * (u - π x) ^ 2 := by
    intro x u
    dsimp [c, J, f, π]
    field_simp [hden_ne]
    nlinarith [hsq5]
  have hB : IsBellmanPolicy f c J π := by
    intro x
    refine ⟨?_, fun u ↦ ?_⟩
    · have h0 := hsq_id x (π x)
      rw [sub_self, zero_pow two_ne_zero, mul_zero] at h0
      linarith
    · have hu := hsq_id x u
      have hnn : 0 ≤ (3 - Real.sqrt 5) * (u - π x) ^ 2 :=
        mul_nonneg hden_pos.le (sq_nonneg _)
      linarith
  have hJ1 : J 1 < 0 := by dsimp [J]; linarith
  have hnot_gas : ¬ IsDiscreteGAS (fun x ↦ f x (π x)) := by
    intro hgas
    let g : ℝ → ℝ := fun x ↦ f x (π x)
    let r : ℝ := 2 / (3 - Real.sqrt 5)
    have hr_gt1 : 1 < r := by
      dsimp [r]
      rw [one_lt_div hden_pos]
      linarith
    have hg_eq : ∀ x : ℝ, g x = r * x := by
      intro x
      dsimp [g, f, π, r]
      field_simp [hden_ne]
      ring
    have hg_iter : ∀ t : ℕ, g^[t] 1 = r ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, hg_eq, pow_succ']
    have htend := Metric.tendsto_atTop.mp (hgas.2.2 1) 1 zero_lt_one
    obtain ⟨T, hT⟩ := htend
    have hlt := hT T le_rfl
    have hge1 : 1 ≤ r ^ T := one_le_pow₀ hr_gt1.le
    rw [hg_iter T, Real.dist_0_eq_abs, abs_of_nonneg (zero_le_one.trans hge1)] at hlt
    linarith
  exact ⟨hc0, hc_pos, hJ0, hB, hJ1, hnot_gas⟩

end Benchmarks

end Dynamics

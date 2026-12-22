module

public import PaperLib.Combinatorics.Digraph.PathComplete
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.Control.SwitchedLqr
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Switched Bellman Equations, Path-Complete LQR Certificates, and Robust MPC

Infinite-horizon and finite-horizon robust Bellman theory for discrete-time switched control
systems $x_{k+1} = f(\sigma_k, x_k, u_k)$ over arbitrary mode, state, and input spaces:

1. **Closed-loop switched trajectories and extended-real value functions**:
   `Dynamics.closedLoopTrajectory`, `StateRollout` and `Matrix.controlTrajectory` recovery,
   Markov shift `Dynamics.closedLoopTrajectory_add`, `Dynamics.switchedCostToGo`,
   `Dynamics.closedLoopValue`, and `Dynamics.optimalValue`.
2. **Robust Bellman equation and Bellman inequality**:
   `Dynamics.closedLoopValue_eq_bellman`, `Dynamics.closedLoopValue_le_of_bellmanIneq`, and
   `ENNReal.ofReal`-lifted real stage-cost summability and value bounds.
3. **Path-complete Bellman certificates and specializations**:
   `Dynamics.graphBellmanValue`, `Dynamics.graphPolicy`, `Dynamics.graphPolicyMinimizer`,
   `Dynamics.bellmanIneq_of_reachabilityGraph`, `Dynamics.closedLoopValue_le_graphBellmanValue`,
   and complete/cocomplete specializations via `Digraph.IsComplete.isReachabilityGraph_singleton`
   and `Digraph.IsCocomplete.isReachabilityGraph_univ`.
4. **Switched LQR Bellman certificates and exponential stabilization**:
   bridge `Dynamics.ofReal_quadMinMax_eq_graphBellmanValue` to `Matrix.quadMinMax`, LQR
   performance bounds, and exponential stabilization via `TauCeti.exists_uniform_quadratic_bounds`
   and `Matrix.exists_pos_smul_lqrBellmanResidual_posSemidef`.
5. **Causal scenario-tree robust MPC and recursive optimal cost decrease**:
   `Dynamics.CausalTreePolicy`, `Dynamics.causalTreeState`, `Dynamics.rmpcOptValue`, horizon
   monotonicity `Dynamics.rmpcOptValue_succ_le_of_bellmanIneq`, recursive optimal cost decrease
   `Dynamics.rmpcOptValue_recursive_decrease`, `Dynamics.rmpcOptValue_bellman_ineq_inf`, and
   non-vacuity witnesses (`Dynamics.switchedLqr_fin_two_bellman_witness`,
   `Dynamics.rmpc_scalar_witness`).

## Main declarations

- **Trajectories & values**: `Dynamics.closedLoopTrajectory` (`_def`, `_zero`, `_succ`,
  `_eq_stateRollout`, `_add`, `_linear_eq_controlTrajectory`, `_const_eq_controlTrajectory`),
  `Dynamics.switchedCostToGo` (`_def`, `_eq_iSup_sum`, `_succ`), `Dynamics.closedLoopValue`
  (`_def`, `switchedCostToGo_le_closedLoopValue`), `Dynamics.optimalValue`
  (`_def`, `optimalValue_le_closedLoopValue`).
- **Bellman equation & real bounds**: `Dynamics.closedLoopValue_eq_bellman`,
  `Dynamics.closedLoopValue_le_of_bellmanIneq`,
  `Dynamics.closedLoopValue_ofReal_le_of_bellmanIneq`,
  `Dynamics.closedLoopValue_ne_top_of_bellmanIneq`,
  `Dynamics.toReal_closedLoopValue_le_of_bellmanIneq`,
  `Dynamics.summable_stageCost_of_bellmanIneq`, `Dynamics.tsum_stageCost_le_of_bellmanIneq`.
- **Path-complete certificates**: `Dynamics.graphBellmanValue` (`_def`, `_le_sup'`,
  `le_graphBellmanValue_iff`), `Dynamics.graphPolicy` (`_def`, `_apply`),
  `Dynamics.graphPolicyMinimizer` (`_spec`), `Dynamics.bellmanIneq_of_reachabilityGraph`,
  `Dynamics.closedLoopValue_le_graphBellmanValue`,
  `Dynamics.toReal_closedLoopValue_le_graphBellmanValue`, `Dynamics.completeBellmanValue`,
  `Dynamics.completePolicy`, `Dynamics.completePolicyMinimizer`,
  `Dynamics.closedLoopValue_le_completeBellmanValue`, `Dynamics.cocompleteBellmanValue`,
  `Dynamics.closedLoopValue_le_cocompleteBellmanValue`.
- **Switched LQR & stabilization**: `Dynamics.ofReal_quadMinMax_eq_graphBellmanValue`,
  `Dynamics.quadMinMaxMinimizer` (`_spec`), `Dynamics.closedLoopValue_le_quadMinMax`,
  `Dynamics.toReal_closedLoopValue_le_quadMinMax`, `Dynamics.optimalValue_le_quadMinMax`,
  `Dynamics.quadMinMax_closedLoopTrajectory_le_pow`,
  `Dynamics.tendsto_zero_closedLoopTrajectory_of_stabilization`,
  `Dynamics.exists_pos_toReal_closedLoopValue_le_mul_quadMinMax_of_stabilization`.
- **Causal RMPC & witnesses**: `Dynamics.CausalTreePolicy`, `Dynamics.causalTreePrefix`,
  `Dynamics.causalTreeState`, `Dynamics.rmpcHorizonCost`, `Dynamics.rmpcWorstCaseCost`,
  `Dynamics.rmpcOptValue` (`_zero`, `_succ_le_of_bellmanIneq`, `_le_vf_of_bellmanIneq`,
  `_next_le_of_shift`, `_recursive_decrease`, `_bellman_ineq_inf`), `Dynamics.rmpcExtendPolicy`,
  `Dynamics.rmpcShiftPolicy`, `Dynamics.switchedLqr_fin_two_bellman_witness`,
  `Dynamics.rmpc_scalar_witness`.

## References

* Léa Ninite, Adrien Banse, Guillaume O. Berger, Raphaël M. Jungers, *Robust Optimal Control of
  Arbitrarily Switched Systems: A Path-Complete Framework*, arXiv:2607.15055 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Dynamics

open PaperLib.Dynamics (stateRollout stateRollout_linear_eq_controlTrajectory stateRollout_succ
  stateRollout_zero)

section PrivateHelpers

private lemma add_iSup_le_of_forall {ι : Type*} [Nonempty ι] {a b : ℝ≥0∞} {g : ι → ℝ≥0∞}
    (h : ∀ i : ι, a + g i ≤ b) : a + ⨆ i : ι, g i ≤ b := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases ha : a = ⊤
  · have htop := h i₀; rw [ha, top_add, top_le_iff] at htop; rw [ha, top_add, htop]
  · calc a + ⨆ i : ι, g i ≤ a + (b - a) :=
        add_le_add le_rfl (iSup_le fun i ↦ ENNReal.le_sub_of_add_le_left ha (h i))
      _ = b := add_tsub_cancel_of_le (le_trans le_self_add (h i₀))

private lemma add_sup'_eq_sup'_add {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : ℝ≥0∞)
    (g : α → ℝ≥0∞) : a + s.sup' hs g = s.sup' hs (fun x ↦ a + g x) := by
  have hm : Monotone (fun r : ℝ≥0∞ ↦ a + r) := fun _ _ hr ↦ add_le_add le_rfl hr
  simpa only [Function.comp_def] using
    Finset.apply_sup'_eq_sup'_comp hs (fun r : ℝ≥0∞ ↦ a + r) hm.map_sup (f := g)

private lemma ofReal_sup'_eq_sup'_ofReal {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    ENNReal.ofReal (s.sup' hs g) = s.sup' hs (fun x ↦ ENNReal.ofReal (g x)) := by
  have hm : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  simpa only [Function.comp_def] using
    Finset.apply_sup'_eq_sup'_comp hs ENNReal.ofReal hm.map_sup (f := g)

private lemma ofReal_inf'_eq_inf'_ofReal {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    ENNReal.ofReal (s.inf' hs g) = s.inf' hs (fun x ↦ ENNReal.ofReal (g x)) := by
  have hm : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  simpa only [Function.comp_def] using
    Finset.apply_inf'_eq_inf'_comp hs ENNReal.ofReal hm.map_inf (f := g)

private lemma dotProduct_quad_of_stab_posSemidef {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P_src P_dst : Matrix n n ℝ} {γ : ℝ}
    {K : Matrix m n ℝ}
    (hStab : (γ • P_src - (A + B * K)ᵀ * P_dst * (A + B * K)).PosSemidef) (y : n → ℝ) :
    (A *ᵥ y + B *ᵥ (K *ᵥ y)) ⬝ᵥ (P_dst *ᵥ (A *ᵥ y + B *ᵥ (K *ᵥ y))) ≤
      γ * (y ⬝ᵥ (P_src *ᵥ y)) := by
  have h0 : 0 ≤ star y ⬝ᵥ ((γ • P_src - (A + B * K)ᵀ * P_dst * (A + B * K)) *ᵥ y) :=
    hStab.dotProduct_mulVec_nonneg y
  have hquad : y ⬝ᵥ (((A + B * K)ᵀ * P_dst * (A + B * K)) *ᵥ y) =
      (A *ᵥ y + B *ᵥ (K *ᵥ y)) ⬝ᵥ (P_dst *ᵥ (A *ᵥ y + B *ᵥ (K *ᵥ y))) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec y (A + B * K)ᵀ, Matrix.vecMul_transpose, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hquad, sub_nonneg] at h0
  exact h0

end PrivateHelpers

/-! ### Section 1: Closed-Loop Switched Trajectories and Value Functions -/

section TrajectoriesAndValues
variable {Mode State Input : Type*}

/-- Closed-loop switched state trajectory starting at `x : State` under transition map
`f : Mode → State → Input → State`, stationary feedback policy `φ : State → Input`, and
switching signal `σ : ℕ → Mode`: `0 ↦ x` and `k + 1 ↦ f (σ k) (x k) (φ (x k))`. -/
def closedLoopTrajectory (f : Mode → State → Input → State) (φ : State → Input)
    (x : State) (σ : ℕ → Mode) : ℕ → State
  | 0 => x
  | k + 1 => f (σ k) (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k))

theorem closedLoopTrajectory_def (f : Mode → State → Input → State) (φ : State → Input)
    (x : State) (σ : ℕ → Mode) :
    closedLoopTrajectory f φ x σ = Nat.rec x (fun k xk ↦ f (σ k) xk (φ xk)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [closedLoopTrajectory, ih]

@[simp, grind =]
lemma closedLoopTrajectory_zero (f : Mode → State → Input → State) (φ : State → Input)
    (x : State) (σ : ℕ → Mode) : closedLoopTrajectory f φ x σ 0 = x := rfl

@[simp, grind =]
lemma closedLoopTrajectory_succ (f : Mode → State → Input → State) (φ : State → Input)
    (x : State) (σ : ℕ → Mode) (k : ℕ) : closedLoopTrajectory f φ x σ (k + 1) =
      f (σ k) (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) := rfl

/-- Equivalence between `Dynamics.closedLoopTrajectory` and `PaperLib.Dynamics.stateRollout`
evaluated at the induced closed-loop control sequence
`k ↦ φ (closedLoopTrajectory f φ x σ k)`. -/
theorem closedLoopTrajectory_eq_stateRollout (f : Mode → State → Input → State)
    (φ : State → Input) (x : State) (σ : ℕ → Mode) :
    closedLoopTrajectory f φ x σ = stateRollout (fun k y u ↦ f (σ k) y u) x
      (fun k ↦ φ (closedLoopTrajectory f φ x σ k)) := by
  funext k; induction k with
  | zero => rw [closedLoopTrajectory_zero, stateRollout_zero]
  | succ k ih => rw [closedLoopTrajectory_succ, stateRollout_succ, ← ih]

/-- Markov semigroup / time-shift property for `Dynamics.closedLoopTrajectory`. -/
theorem closedLoopTrajectory_add (f : Mode → State → Input → State) (φ : State → Input)
    (x : State) (σ : ℕ → Mode) (m n : ℕ) :
    closedLoopTrajectory f φ x σ (m + n) =
      closedLoopTrajectory f φ (closedLoopTrajectory f φ x σ m) (fun k ↦ σ (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, closedLoopTrajectory_succ, closedLoopTrajectory_succ, ih]

private lemma closedLoopTrajectory_shift_one (f : Mode → State → Input → State)
    (φ : State → Input) (x : State) (σ : ℕ → Mode) (k : ℕ) :
    closedLoopTrajectory f φ x σ (k + 1) =
      closedLoopTrajectory f φ (f (σ 0) x (φ x)) (fun j ↦ σ (j + 1)) k := by
  rw [Nat.add_comm k 1, closedLoopTrajectory_add, closedLoopTrajectory_succ,
    closedLoopTrajectory_zero]
  congr 1; funext j; rw [Nat.add_comm 1 j]

/-- Infinite-horizon cumulative extended-real stage cost along the closed-loop trajectory under
policy `φ`, switching signal `σ`, and initial state `x`. -/
noncomputable def switchedCostToGo (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (σ : ℕ → Mode) (x : State) : ℝ≥0∞ :=
  ∑' k : ℕ, c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k))

theorem switchedCostToGo_def (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (σ : ℕ → Mode) (x : State) :
    switchedCostToGo f c φ σ x =
      ∑' k : ℕ, c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) := rfl

/-- Characterization of `Dynamics.switchedCostToGo` as the supremum of finite-horizon partial
sums. -/
theorem switchedCostToGo_eq_iSup_sum (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (σ : ℕ → Mode) (x : State) :
    switchedCostToGo f c φ σ x =
      ⨆ H : ℕ, ∑ k ∈ Finset.range H,
        c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) := by
  rw [switchedCostToGo_def, ENNReal.tsum_eq_iSup_nat]

/-- One-step Bellman decomposition of `Dynamics.switchedCostToGo` along switching signal `σ`. -/
theorem switchedCostToGo_succ (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (σ : ℕ → Mode) (x : State) :
    switchedCostToGo f c φ σ x =
      c x (φ x) + switchedCostToGo f c φ (fun k ↦ σ (k + 1)) (f (σ 0) x (φ x)) := by
  rw [switchedCostToGo_def, tsum_eq_zero_add' CompleteLattice.summable, closedLoopTrajectory_zero]
  congr 1; rw [switchedCostToGo_def]
  exact tsum_congr fun k ↦ by rw [closedLoopTrajectory_shift_one]

/-- Worst-case infinite-horizon closed-loop value of a stationary policy `φ` at initial state `x`,
taking the supremum of `Dynamics.switchedCostToGo` over all switching signals `σ : ℕ → Mode`. -/
noncomputable def closedLoopValue (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (x : State) : ℝ≥0∞ :=
  ⨆ σ : ℕ → Mode, switchedCostToGo f c φ σ x

theorem closedLoopValue_def (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (x : State) :
    closedLoopValue f c φ x = ⨆ σ : ℕ → Mode, switchedCostToGo f c φ σ x := rfl

/-- Every switching-signal cost-to-go is bounded above by `Dynamics.closedLoopValue`. -/
theorem switchedCostToGo_le_closedLoopValue (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (σ : ℕ → Mode) (x : State) :
    switchedCostToGo f c φ σ x ≤ closedLoopValue f c φ x :=
  le_iSup (fun τ ↦ switchedCostToGo f c φ τ x) σ

/-- Optimal infinite-horizon minimax value function at `x : State`, minimizing
`Dynamics.closedLoopValue` over all stationary feedback policies `φ : State → Input`. -/
noncomputable def optimalValue (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  ⨅ φ : State → Input, closedLoopValue f c φ x

theorem optimalValue_def (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (x : State) :
    optimalValue f c x = ⨅ φ : State → Input, closedLoopValue f c φ x := rfl

/-- `Dynamics.optimalValue` is bounded above by the closed-loop value of any feedback policy
`φ`. -/
theorem optimalValue_le_closedLoopValue (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (φ : State → Input) (x : State) :
    optimalValue f c x ≤ closedLoopValue f c φ x :=
  iInf_le (fun ψ ↦ closedLoopValue f c ψ x) φ

end TrajectoriesAndValues

section LinearRecovery
variable {Mode : Type*}

/-- Linear recovery bridge connecting switched linear dynamics `f i x u = A i *ᵥ x + B i *ᵥ u`
over a semiring `R` to `PaperLib.Dynamics.stateRollout`. -/
theorem closedLoopTrajectory_linear_eq_controlTrajectory {R n m : Type*} [Semiring R]
    [Fintype n] [Fintype m] (A : Mode → Matrix n n R) (B : Mode → Matrix n m R)
    (φ : (n → R) → (m → R)) (x₀ : n → R) (σ : ℕ → Mode) :
    closedLoopTrajectory (fun i x u ↦ A i *ᵥ x + B i *ᵥ u) φ x₀ σ =
      stateRollout (fun k x u ↦ A (σ k) *ᵥ x + B (σ k) *ᵥ u) x₀
        (fun k ↦ φ (closedLoopTrajectory (fun i x u ↦ A i *ᵥ x + B i *ᵥ u) φ x₀ σ k)) :=
  closedLoopTrajectory_eq_stateRollout (fun i x u ↦ A i *ᵥ x + B i *ᵥ u) φ x₀ σ

/-- Mode-independent linear recovery connecting `Dynamics.closedLoopTrajectory` to
`Matrix.controlTrajectory` over a commutative ring `R`. -/
theorem closedLoopTrajectory_const_eq_controlTrajectory {R n m : Type*} [CommRing R]
    [Fintype n] [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (φ : (n → R) → (m → R)) (x₀ : n → R) (σ : ℕ → Mode) :
    closedLoopTrajectory (fun _ x u ↦ A *ᵥ x + B *ᵥ u) φ x₀ σ =
      Matrix.controlTrajectory A B x₀
        (fun k ↦ φ (closedLoopTrajectory (fun _ x u ↦ A *ᵥ x + B *ᵥ u) φ x₀ σ k)) := by
  nth_rw 1 [closedLoopTrajectory_eq_stateRollout, stateRollout_linear_eq_controlTrajectory]

end LinearRecovery

/-! ### Section 2: Robust Bellman Equation and Robust Bellman Inequality -/

section BellmanEquationAndInequality
variable {Mode State Input : Type*}

/-- **Robust Bellman fixed-point equation**: for any nonempty mode alphabet and stationary
policy `φ`, `Dynamics.closedLoopValue f c φ x` equals the stage cost `c x (φ x)` plus the
worst-case successor value `⨆ i : Mode, closedLoopValue f c φ (f i x (φ x))`. -/
theorem closedLoopValue_eq_bellman [Nonempty Mode]
    (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (φ : State → Input) (x : State) :
    closedLoopValue f c φ x =
      c x (φ x) + ⨆ i : Mode, closedLoopValue f c φ (f i x (φ x)) := by
  refine le_antisymm ?_ ?_
  · rw [closedLoopValue_def]
    refine iSup_le fun σ ↦ ?_
    rw [switchedCostToGo_succ]
    exact add_le_add le_rfl
      (le_trans (switchedCostToGo_le_closedLoopValue f c φ (fun k ↦ σ (k + 1)) (f (σ 0) x (φ x)))
        (le_iSup (fun i ↦ closedLoopValue f c φ (f i x (φ x))) (σ 0)))
  · refine add_iSup_le_of_forall fun i ↦ ?_
    rw [closedLoopValue_def]
    refine add_iSup_le_of_forall fun τ ↦ ?_
    let σ : ℕ → Mode := fun k ↦ match k with | 0 => i | k + 1 => τ k
    calc c x (φ x) + switchedCostToGo f c φ τ (f i x (φ x))
        = switchedCostToGo f c φ σ x := by nth_rw 2 [switchedCostToGo_succ]
      _ ≤ closedLoopValue f c φ x := switchedCostToGo_le_closedLoopValue f c φ σ x

/-- **Robust Bellman inequality sufficiency**: any extended-real Lyapunov/value function
`V : State → ℝ≥0∞` satisfying the pointwise Bellman inequality dominates
`Dynamics.closedLoopValue f c φ` everywhere. -/
theorem closedLoopValue_le_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (φ : State → Input) (V : State → ℝ≥0∞)
    (hV : ∀ x : State, c x (φ x) + (⨆ i : Mode, V (f i x (φ x))) ≤ V x) :
    ∀ x : State, closedLoopValue f c φ x ≤ V x := by
  have hsum : ∀ (H : ℕ) (x : State) (σ : ℕ → Mode),
      ∑ k ∈ Finset.range H,
        c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) ≤ V x := by
    intro H; induction H with
    | zero => intro x σ; simp
    | succ H ih =>
      intro x σ; rw [Finset.sum_range_succ', closedLoopTrajectory_zero, add_comm]
      have htail : ∑ k ∈ Finset.range H, c (closedLoopTrajectory f φ x σ (k + 1))
          (φ (closedLoopTrajectory f φ x σ (k + 1))) ≤ V (f (σ 0) x (φ x)) := by
        simp_rw [closedLoopTrajectory_shift_one]; exact ih (f (σ 0) x (φ x)) (fun j ↦ σ (j + 1))
      exact le_trans
        (add_le_add le_rfl (le_trans htail (le_iSup (fun i ↦ V (f i x (φ x))) (σ 0)))) (hV x)
  intro x; rw [closedLoopValue_def]; refine iSup_le fun σ ↦ ?_
  rw [switchedCostToGo_eq_iSup_sum]; exact iSup_le fun H ↦ hsum H x σ

/-- Real-valued Bellman inequality certificate in `ℝ≥0∞`: if `c y (φ y) ≥ 0`, `V y ≥ 0`, and
`c y (φ y) + V (f i y (φ y)) ≤ V y` for all `y` and `i`, then the `ENNReal.ofReal`-lifted
`Dynamics.closedLoopValue` is bounded above by `ENNReal.ofReal (V x)`. -/
theorem closedLoopValue_ofReal_le_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hc : ∀ y : State, 0 ≤ c y (φ y)) (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y) (x : State) :
    closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) φ x ≤ ENNReal.ofReal (V x) := by
  by_cases hMode : Nonempty Mode
  · refine closedLoopValue_le_of_bellmanIneq f (fun y u ↦ ENNReal.ofReal (c y u)) φ
      (fun y ↦ ENNReal.ofReal (V y)) (fun y ↦ add_iSup_le_of_forall fun i ↦ ?_) x
    rw [← ENNReal.ofReal_add (hc y) (hV_nonneg (f i y (φ y)))]
    exact ENNReal.ofReal_le_ofReal (hV y i)
  · rw [closedLoopValue_def]; exact iSup_le fun σ ↦ absurd ⟨σ 0⟩ hMode

/-- Finiteness (`≠ ⊤`) of the `ENNReal.ofReal`-lifted `Dynamics.closedLoopValue` under a
real-valued Bellman inequality certificate. -/
theorem closedLoopValue_ne_top_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hc : ∀ y : State, 0 ≤ c y (φ y)) (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y) (x : State) :
    closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) φ x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (closedLoopValue_ofReal_le_of_bellmanIneq f c φ V hc hV_nonneg hV x)

/-- Real-valued upper bound `(closedLoopValue ...).toReal ≤ V x` under a real-valued Bellman
inequality certificate. -/
theorem toReal_closedLoopValue_le_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hc : ∀ y : State, 0 ≤ c y (φ y)) (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y) (x : State) :
    (closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) φ x).toReal ≤ V x :=
  ENNReal.toReal_le_of_le_ofReal (hV_nonneg x)
    (closedLoopValue_ofReal_le_of_bellmanIneq f c φ V hc hV_nonneg hV x)

private lemma sum_range_stageCost_le_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y) :
    ∀ (H : ℕ) (x : State) (σ : ℕ → Mode),
      ∑ k ∈ Finset.range H,
        c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) ≤ V x := by
  intro H; induction H with
  | zero => intro x σ; simpa using hV_nonneg x
  | succ H ih =>
    intro x σ; rw [Finset.sum_range_succ', closedLoopTrajectory_zero, add_comm]
    have htail : ∑ k ∈ Finset.range H, c (closedLoopTrajectory f φ x σ (k + 1))
        (φ (closedLoopTrajectory f φ x σ (k + 1))) ≤ V (f (σ 0) x (φ x)) := by
      simp_rw [closedLoopTrajectory_shift_one]; exact ih (f (σ 0) x (φ x)) (fun j ↦ σ (j + 1))
    linarith [hV x (σ 0)]

/-- Real-valued summability of stage costs along any switching signal `σ` under a Bellman
inequality certificate. -/
theorem summable_stageCost_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hc : ∀ y : State, 0 ≤ c y (φ y)) (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y)
    (σ : ℕ → Mode) (x : State) :
    Summable fun k : ℕ ↦
      c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) :=
  summable_of_sum_range_le (fun k ↦ hc (closedLoopTrajectory f φ x σ k))
    (fun H ↦ sum_range_stageCost_le_of_bellmanIneq f c φ V hV_nonneg hV H x σ)

/-- Infinite-horizon real-valued `tsum` stage-cost bound along any switching signal `σ` under a
Bellman inequality certificate. -/
theorem tsum_stageCost_le_of_bellmanIneq
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (φ : State → Input) (V : State → ℝ)
    (hc : ∀ y : State, 0 ≤ c y (φ y)) (hV_nonneg : ∀ y : State, 0 ≤ V y)
    (hV : ∀ (y : State) (i : Mode), c y (φ y) + V (f i y (φ y)) ≤ V y)
    (σ : ℕ → Mode) (x : State) :
    ∑' k : ℕ,
      c (closedLoopTrajectory f φ x σ k) (φ (closedLoopTrajectory f φ x σ k)) ≤ V x :=
  Real.tsum_le_of_sum_range_le (fun k ↦ hc (closedLoopTrajectory f φ x σ k))
    (fun H ↦ sum_range_stageCost_le_of_bellmanIneq f c φ V hV_nonneg hV H x σ)

end BellmanEquationAndInequality

/-! ### Section 3: Path-Complete Bellman Value, Policies, and Specializations -/

section PathCompleteBellman

/-- Min-max graph Bellman value function `min_{A ∈ nodes} max_{α ∈ A} V α x` in `ℝ≥0∞`. -/
noncomputable def graphBellmanValue {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  nodes.attach.inf' hne.attach fun A ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x

theorem graphBellmanValue_def {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) :
    graphBellmanValue nodes hne hnodes V x =
      nodes.attach.inf' hne.attach fun A ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x := rfl

/-- `Dynamics.graphBellmanValue` is bounded above by the node supremum at every `A : ↥nodes`. -/
theorem graphBellmanValue_le_sup' {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) (A : ↥nodes) :
    graphBellmanValue nodes hne hnodes V x ≤ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x :=
  Finset.inf'_le (fun B : ↥nodes ↦ B.val.sup' (hnodes B.val B.property) fun α ↦ V α x)
    (Finset.mem_attach nodes A)

/-- Characterization of lower bounds on `Dynamics.graphBellmanValue`. -/
theorem le_graphBellmanValue_iff {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) (r : ℝ≥0∞) :
    r ≤ graphBellmanValue nodes hne hnodes V x ↔
      ∀ A : ↥nodes, r ≤ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x := by
  rw [graphBellmanValue_def, Finset.le_inf'_iff]
  exact ⟨fun h A ↦ h A (Finset.mem_attach nodes A), fun h A _ ↦ h A⟩

/-- Feedback policy synthesized from a node-indexed policy family `π : ↥nodes → State → Input`
and a node selector `Astar : State → ↥nodes`. -/
def graphPolicy {S State Input : Type*} {nodes : Finset (Finset S)}
    (π : ↥nodes → State → Input) (Astar : State → ↥nodes) (x : State) : Input := π (Astar x) x

theorem graphPolicy_def {S State Input : Type*} {nodes : Finset (Finset S)}
    (π : ↥nodes → State → Input) (Astar : State → ↥nodes) :
    graphPolicy π Astar = fun x ↦ π (Astar x) x := rfl

@[simp, grind =]
lemma graphPolicy_apply {S State Input : Type*} {nodes : Finset (Finset S)}
    (π : ↥nodes → State → Input) (Astar : State → ↥nodes) (x : State) :
    graphPolicy π Astar x = π (Astar x) x := rfl

/-- Canonical node selector attaining `Dynamics.graphBellmanValue` at state `x`. -/
noncomputable def graphPolicyMinimizer {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) : ↥nodes :=
  (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x) hne.attach).choose

/-- Attainment specification for `Dynamics.graphPolicyMinimizer`. -/
theorem graphPolicyMinimizer_spec {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty)
    (hnodes : ∀ A ∈ nodes, A.Nonempty) (V : S → State → ℝ≥0∞) (x : State) :
    ((graphPolicyMinimizer nodes hne hnodes V x).val.sup'
      (hnodes _ (graphPolicyMinimizer nodes hne hnodes V x).property) fun α ↦ V α x) =
      graphBellmanValue nodes hne hnodes V x := by
  have hspec := (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x) hne.attach).choose_spec
  refine le_antisymm ?_ (graphBellmanValue_le_sup' nodes hne hnodes V x _)
  rw [le_graphBellmanValue_iff]; exact fun B ↦ hspec.2 B (Finset.mem_attach nodes B)

/-- **Reachability-graph Bellman inequality**: along any reachability graph `(nodes, H)` for `G`,
edgewise Bellman inequalities along `G` yield the robust Bellman inequality for
`Dynamics.graphBellmanValue` under `Dynamics.graphPolicy π Astar`. -/
theorem bellmanIneq_of_reachabilityGraph {Mode S State Input : Type*} [Nonempty Mode]
    {G : Mode → Digraph S} {nodes : Finset (Finset S)} {H : Mode → Digraph ↥nodes}
    (hH : Digraph.IsReachabilityGraph G nodes H) {hne : nodes.Nonempty}
    {hnodes : ∀ A ∈ nodes, A.Nonempty} (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (V : S → State → ℝ≥0∞) (π : ↥nodes → State → Input)
    (Astar : State → ↥nodes)
    (hAstar : ∀ x : State, ((Astar x).val.sup' (hnodes _ (Astar x).property) fun α ↦ V α x) =
      graphBellmanValue nodes hne hnodes V x)
    (hedge : ∀ (x : State) (A : ↥nodes) (α β : S) (i : Mode),
      α ∈ A.val → (G i).Adj α β → c x (π A x) + V β (f i x (π A x)) ≤ V α x) :
    ∀ x : State, c x (graphPolicy π Astar x) +
        ⨆ i : Mode, graphBellmanValue nodes hne hnodes V (f i x (graphPolicy π Astar x)) ≤
        graphBellmanValue nodes hne hnodes V x := by
  obtain ⟨_, _, hH_comp, hH_back⟩ := (Digraph.isReachabilityGraph_iff G nodes H).mp hH
  intro x; rw [graphPolicy_apply]; refine add_iSup_le_of_forall fun i ↦ ?_
  obtain ⟨B, hAB⟩ := hH_comp (Astar x) i
  calc c x (π (Astar x) x) + graphBellmanValue nodes hne hnodes V (f i x (π (Astar x) x))
      ≤ c x (π (Astar x) x) +
          B.val.sup' (hnodes B.val B.property) fun β ↦ V β (f i x (π (Astar x) x)) :=
        add_le_add le_rfl (graphBellmanValue_le_sup' nodes hne hnodes V _ B)
    _ = B.val.sup' (hnodes B.val B.property) fun β ↦ c x (π (Astar x) x) +
        V β (f i x (π (Astar x) x)) :=
        add_sup'_eq_sup'_add B.val (hnodes B.val B.property) _ _
    _ ≤ (Astar x).val.sup' (hnodes _ (Astar x).property) fun α ↦ V α x := by
        refine Finset.sup'_le (hnodes B.val B.property) _ fun β hβ ↦ ?_
        obtain ⟨α, hα, hαβ⟩ := hH_back (Astar x) B i hAB β hβ
        exact le_trans (hedge x (Astar x) α β i hα hαβ) (Finset.le_sup' (fun α' ↦ V α' x) hα)
    _ = graphBellmanValue nodes hne hnodes V x := hAstar x

/-- Infinite-horizon closed-loop value bound by `Dynamics.graphBellmanValue` along any
reachability graph `(nodes, H)` for `G`. -/
theorem closedLoopValue_le_graphBellmanValue {Mode S State Input : Type*}
    {G : Mode → Digraph S} {nodes : Finset (Finset S)} {H : Mode → Digraph ↥nodes}
    (hH : Digraph.IsReachabilityGraph G nodes H) {hne : nodes.Nonempty}
    {hnodes : ∀ A ∈ nodes, A.Nonempty} (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (V : S → State → ℝ≥0∞) (π : ↥nodes → State → Input)
    (Astar : State → ↥nodes)
    (hAstar : ∀ x : State, ((Astar x).val.sup' (hnodes _ (Astar x).property) fun α ↦ V α x) =
      graphBellmanValue nodes hne hnodes V x)
    (hedge : ∀ (x : State) (A : ↥nodes) (α β : S) (i : Mode),
      α ∈ A.val → (G i).Adj α β → c x (π A x) + V β (f i x (π A x)) ≤ V α x) (x : State) :
    closedLoopValue f c (graphPolicy π Astar) x ≤ graphBellmanValue nodes hne hnodes V x := by
  by_cases hMode : Nonempty Mode
  · exact closedLoopValue_le_of_bellmanIneq f c (graphPolicy π Astar)
      (graphBellmanValue nodes hne hnodes V)
      (bellmanIneq_of_reachabilityGraph hH f c V π Astar hAstar hedge) x
  · rw [closedLoopValue_def]; exact iSup_le fun σ ↦ absurd ⟨σ 0⟩ hMode

private lemma graphBellmanValue_ofReal_eq {S State : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (V : S → State → ℝ) (y : State) :
    graphBellmanValue nodes hne hnodes (fun α z ↦ ENNReal.ofReal (V α z)) y =
      ENNReal.ofReal
        (nodes.attach.inf' hne.attach fun A ↦ A.val.sup'
            (hnodes A.val A.property) fun α ↦ V α y) := by
  rw [ofReal_inf'_eq_inf'_ofReal, graphBellmanValue_def]
  congr 1; funext A; exact (ofReal_sup'_eq_sup'_ofReal A.val (hnodes A.val A.property)
      (fun α ↦ V α y)).symm

/-- Real-valued reachability-graph upper bound `(closedLoopValue ...).toReal` by
`min_{A ∈ nodes} max_{α ∈ A} V α x`. -/
theorem toReal_closedLoopValue_le_graphBellmanValue {Mode S State Input : Type*}
    {G : Mode → Digraph S} {nodes : Finset (Finset S)} {H : Mode → Digraph ↥nodes}
    (hH : Digraph.IsReachabilityGraph G nodes H) {hne : nodes.Nonempty}
    {hnodes : ∀ A ∈ nodes, A.Nonempty} (f : Mode → State → Input → State)
    (c : State → Input → ℝ) (V : S → State → ℝ) (π : ↥nodes → State → Input)
    (Astar : State → ↥nodes) (hc : ∀ (y : State) (A : ↥nodes), 0 ≤ c y (π A y))
    (hV_nonneg : ∀ (α : S) (y : State), 0 ≤ V α y)
    (hAstar : ∀ y : State, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ V α y) =
      nodes.attach.inf' hne.attach fun A ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α y)
    (hedge : ∀ (y : State) (A : ↥nodes) (α β : S) (i : Mode),
      α ∈ A.val → (G i).Adj α β → c y (π A y) + V β (f i y (π A y)) ≤ V α y) (x : State) :
    (closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) (graphPolicy π Astar) x).toReal ≤
      nodes.attach.inf' hne.attach fun A ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x := by
  have hAstar_enn : ∀ y : State,
      ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ ENNReal.ofReal (V α y)) =
        graphBellmanValue nodes hne hnodes (fun α z ↦ ENNReal.ofReal (V α z)) y := fun y ↦ by
    rw [graphBellmanValue_ofReal_eq, ← ofReal_sup'_eq_sup'_ofReal, hAstar y]
  have hedge_enn : ∀ (y : State) (A : ↥nodes) (α β : S) (i : Mode), α ∈ A.val → (G i).Adj α β →
      ENNReal.ofReal (c y (π A y)) + ENNReal.ofReal (V β (f i y (π A y))) ≤
        ENNReal.ofReal (V α y) := fun y A α β i hα hαβ ↦ by
    rw [← ENNReal.ofReal_add (hc y A) (hV_nonneg β (f i y (π A y)))]
    exact ENNReal.ofReal_le_ofReal (hedge y A α β i hα hαβ)
  have hbound : closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) (graphPolicy π Astar) x ≤
      ENNReal.ofReal (nodes.attach.inf' hne.attach
        fun A ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ V α x) := by
    rw [← graphBellmanValue_ofReal_eq]
    exact closedLoopValue_le_graphBellmanValue hH f (fun y u ↦ ENNReal.ofReal (c y u))
      (fun α z ↦ ENNReal.ofReal (V α z)) π Astar hAstar_enn hedge_enn x
  refine ENNReal.toReal_le_of_le_ofReal (Finset.le_inf' _ _ fun A _ ↦ ?_) hbound
  obtain ⟨α, hα⟩ := hnodes A.val A.property
  exact le_trans (hV_nonneg α x) (Finset.le_sup' (fun β ↦ V β x) hα)

/-- Complete-graph specialization of the Bellman value function: `min_{α ∈ S} V α x`. -/
noncomputable def completeBellmanValue {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α x

theorem completeBellmanValue_def {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) :
    completeBellmanValue V x = Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α x := rfl

lemma singletonNodes_nonempty_mem {S : Type*} [Fintype S] [DecidableEq S]
    (A : Finset S) (hA : A ∈ Digraph.singletonNodes S) : A.Nonempty := by
  obtain ⟨α, rfl⟩ := Digraph.mem_singletonNodes_iff.mp hA; exact ⟨α, Finset.mem_singleton_self α⟩

/-- Equality between `Dynamics.completeBellmanValue` and `Dynamics.graphBellmanValue` over
`Digraph.singletonNodes S`. -/
theorem completeBellmanValue_eq_graphBellmanValue {S State : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] (V : S → State → ℝ≥0∞) (x : State) :
    completeBellmanValue V x = graphBellmanValue (Digraph.singletonNodes S)
      Digraph.singletonNodes_nonempty singletonNodes_nonempty_mem V x := by
  refine le_antisymm ?_ ?_
  · rw [le_graphBellmanValue_iff]; intro A
    obtain ⟨α, hα⟩ := Digraph.mem_singletonNodes_iff.mp A.property
    have hsup : A.val.sup' (singletonNodes_nonempty_mem A.val A.property) (fun β ↦ V β x) =
        V α x := by
      simp only [← hα, Finset.sup'_singleton]
    rw [hsup, completeBellmanValue_def]; exact Finset.inf'_le (fun β ↦ V β x) (Finset.mem_univ α)
  · rw [completeBellmanValue_def]; refine Finset.le_inf' _ _ fun α _ ↦ ?_
    let A : ↥(Digraph.singletonNodes S) := ⟨{α}, Digraph.mem_singletonNodes_iff.mpr ⟨α, rfl⟩⟩
    exact le_trans (graphBellmanValue_le_sup' _ _ _ V x A)
      (le_of_eq (Finset.sup'_singleton (fun β ↦ V β x)))

/-- Feedback policy synthesized from a vertex-indexed policy `π : S → State → Input` and a
vertex selector `αstar : State → S`. -/
def completePolicy {S State Input : Type*}
    (π : S → State → Input) (αstar : State → S) (x : State) : Input := π (αstar x) x

theorem completePolicy_def {S State Input : Type*} (π : S → State → Input) (αstar : State → S) :
    completePolicy π αstar = fun x ↦ π (αstar x) x := rfl

@[simp, grind =]
lemma completePolicy_apply {S State Input : Type*}
    (π : S → State → Input) (αstar : State → S) (x : State) :
    completePolicy π αstar x = π (αstar x) x := rfl

/-- Canonical vertex minimizer attaining `Dynamics.completeBellmanValue` at `x`. -/
noncomputable def completePolicyMinimizer {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) : S :=
  (Finset.univ.exists_min_image (fun α ↦ V α x) Finset.univ_nonempty).choose

/-- Attainment specification for `Dynamics.completePolicyMinimizer`. -/
theorem completePolicyMinimizer_spec {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) :
    V (completePolicyMinimizer V x) x = completeBellmanValue V x := by
  have hspec := (Finset.univ.exists_min_image (fun α ↦ V α x) Finset.univ_nonempty).choose_spec
  exact le_antisymm (Finset.le_inf' _ _ fun α _ ↦ hspec.2 α (Finset.mem_univ α))
    (Finset.inf'_le (fun α ↦ V α x) (Finset.mem_univ _))

/-- Closed-loop value bound over a complete labeled digraph `G` via
`Digraph.IsComplete.isReachabilityGraph_singleton`. -/
theorem closedLoopValue_le_completeBellmanValue {Mode S State Input : Type*} [Fintype S]
    [Nonempty S] {G : Mode → Digraph S} (hG : Digraph.IsComplete G)
    (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞) (V : S → State → ℝ≥0∞)
    (π : S → State → Input) (αstar : State → S)
    (hαstar : ∀ y : State, V (αstar y) y = completeBellmanValue V y)
    (hedge : ∀ (y : State) (α β : S) (i : Mode),
      (G i).Adj α β → c y (π α y) + V β (f i y (π α y)) ≤ V α y) (x : State) :
    closedLoopValue f c (completePolicy π αstar) x ≤ completeBellmanValue V x := by
  classical
  let πSing : ↥(Digraph.singletonNodes S) → State → Input :=
    fun A y ↦ π (Digraph.mem_singletonNodes_iff.mp A.property).choose y
  let Astar : State → ↥(Digraph.singletonNodes S) :=
    fun y ↦ ⟨{αstar y}, Digraph.mem_singletonNodes_iff.mpr ⟨αstar y, rfl⟩⟩
  have hpol : graphPolicy πSing Astar = completePolicy π αstar := by
    funext y; rw [graphPolicy_apply, completePolicy_apply]; dsimp [πSing]
    exact congrArg (fun α ↦ π α y)
      (Finset.singleton_injective (Digraph.mem_singletonNodes_iff.mp
          (Astar y).property).choose_spec)
  have hAstar_spec : ∀ y : State,
      ((Astar y).val.sup' (singletonNodes_nonempty_mem _ (Astar y).property) fun α ↦ V α y) =
        graphBellmanValue (Digraph.singletonNodes S) Digraph.singletonNodes_nonempty
          singletonNodes_nonempty_mem V y := fun y ↦ by
    rw [← completeBellmanValue_eq_graphBellmanValue V y, ← hαstar y]
    exact Finset.sup'_singleton (fun α ↦ V α y)
  have hedge_sing : ∀ (y : State) (A : ↥(Digraph.singletonNodes S)) (α β : S) (i : Mode),
      α ∈ A.val → (G i).Adj α β → c y (πSing A y) + V β (f i y (πSing A y)) ≤ V α y := by
    intro y A α β i hα hαβ
    have hch : (Digraph.mem_singletonNodes_iff.mp A.property).choose = α := by
      have heq := (Digraph.mem_singletonNodes_iff.mp A.property).choose_spec
      rw [← heq, Finset.mem_singleton] at hα; exact hα.symm
    dsimp [πSing]; rw [hch]; exact hedge y α β i hαβ
  rw [← hpol, completeBellmanValue_eq_graphBellmanValue]
  exact closedLoopValue_le_graphBellmanValue hG.isReachabilityGraph_singleton f c V
    πSing Astar hAstar_spec hedge_sing x

/-- Real-valued closed-loop value bound over a complete labeled digraph `G`. -/
theorem toReal_closedLoopValue_le_completeBellmanValue {Mode S State Input : Type*} [Fintype S]
    [Nonempty S] {G : Mode → Digraph S} (hG : Digraph.IsComplete G)
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (V : S → State → ℝ)
    (π : S → State → Input) (αstar : State → S) (hc : ∀ (y : State) (α : S), 0 ≤ c y (π α y))
    (hV_nonneg : ∀ (α : S) (y : State), 0 ≤ V α y)
    (hαstar : ∀ y : State, V (αstar y) y = Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α y)
    (hedge : ∀ (y : State) (α β : S) (i : Mode),
      (G i).Adj α β → c y (π α y) + V β (f i y (π α y)) ≤ V α y) (x : State) :
    (closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) (completePolicy π αstar) x).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty fun α ↦ V α x := by
  let V_enn : S → State → ℝ≥0∞ := fun α y ↦ ENNReal.ofReal (V α y)
  have hαstar_enn : ∀ y : State, V_enn (αstar y) y = completeBellmanValue V_enn y := fun y ↦ by
    dsimp [V_enn]; rw [completeBellmanValue_def, ← ofReal_inf'_eq_inf'_ofReal, hαstar y]
  have hedge_enn : ∀ (y : State) (α β : S) (i : Mode), (G i).Adj α β →
      ENNReal.ofReal (c y (π α y)) + V_enn β (f i y (π α y)) ≤ V_enn α y := fun y α β i hαβ ↦ by
    dsimp [V_enn]; rw [← ENNReal.ofReal_add (hc y α) (hV_nonneg β (f i y (π α y)))]
    exact ENNReal.ofReal_le_ofReal (hedge y α β i hαβ)
  have hbound := closedLoopValue_le_completeBellmanValue hG f
    (fun y u ↦ ENNReal.ofReal (c y u)) V_enn π αstar hαstar_enn hedge_enn x
  rw [completeBellmanValue_def, ← ofReal_inf'_eq_inf'_ofReal] at hbound
  exact ENNReal.toReal_le_of_le_ofReal (Finset.le_inf' _ _ fun α _ ↦ hV_nonneg α x) hbound

/-- Cocomplete-graph specialization of the Bellman value function: `max_{α ∈ S} V α x`. -/
noncomputable def cocompleteBellmanValue {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) : ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty fun α ↦ V α x

theorem cocompleteBellmanValue_def {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) :
    cocompleteBellmanValue V x = Finset.univ.sup' Finset.univ_nonempty fun α ↦ V α x := rfl

lemma univNodes_nonempty_mem {S : Type*} [Fintype S] [Nonempty S]
    (A : Finset S) (hA : A ∈ Digraph.univNodes S) : A.Nonempty := by
  rw [Digraph.mem_univNodes_iff.mp hA]; exact Finset.univ_nonempty

/-- Equality between `Dynamics.cocompleteBellmanValue` and `Dynamics.graphBellmanValue` over
`Digraph.univNodes S`. -/
theorem cocompleteBellmanValue_eq_graphBellmanValue {S State : Type*} [Fintype S] [Nonempty S]
    (V : S → State → ℝ≥0∞) (x : State) :
    cocompleteBellmanValue V x = graphBellmanValue (Digraph.univNodes S)
      Digraph.univNodes_nonempty univNodes_nonempty_mem V x := by
  refine le_antisymm ?_ ?_
  · rw [le_graphBellmanValue_iff]; intro A
    have hAu : A.val = Finset.univ := Digraph.mem_univNodes_iff.mp A.property
    rw [cocompleteBellmanValue_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦
      Finset.le_sup' (fun β ↦ V β x) (by rw [hAu]; exact Finset.mem_univ α)
  · exact graphBellmanValue_le_sup' _ _ _ V x ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩

/-- Closed-loop value bound over a cocomplete labeled digraph `G` via
`Digraph.IsCocomplete.isReachabilityGraph_univ`. -/
theorem closedLoopValue_le_cocompleteBellmanValue {Mode S State Input : Type*} [Fintype S]
    [Nonempty S] {G : Mode → Digraph S} (hG : Digraph.IsCocomplete G)
    (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞) (V : S → State → ℝ≥0∞)
    (φ : State → Input) (hedge : ∀ (y : State) (α β : S) (i : Mode),
      (G i).Adj α β → c y (φ y) + V β (f i y (φ y)) ≤ V α y) (x : State) :
    closedLoopValue f c φ x ≤ cocompleteBellmanValue V x := by
  let πUniv : ↥(Digraph.univNodes S) → State → Input := fun _ y ↦ φ y
  let Astar : State → ↥(Digraph.univNodes S) :=
    fun _ ↦ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩
  have hAstar : ∀ y : State,
      ((Astar y).val.sup' (univNodes_nonempty_mem _ (Astar y).property) fun α ↦ V α y) =
        graphBellmanValue (Digraph.univNodes S) Digraph.univNodes_nonempty
          univNodes_nonempty_mem V y := fun y ↦ by
    rw [← cocompleteBellmanValue_eq_graphBellmanValue V y, cocompleteBellmanValue_def]
  rw [show φ = graphPolicy πUniv Astar from rfl, cocompleteBellmanValue_eq_graphBellmanValue]
  exact closedLoopValue_le_graphBellmanValue hG.isReachabilityGraph_univ f c V
    πUniv Astar hAstar (fun y _ α β i _ hαβ ↦ hedge y α β i hαβ) x

/-- Real-valued closed-loop value bound over a cocomplete labeled digraph `G`. -/
theorem toReal_closedLoopValue_le_cocompleteBellmanValue {Mode S State Input : Type*} [Fintype S]
    [Nonempty S] {G : Mode → Digraph S} (hG : Digraph.IsCocomplete G)
    (f : Mode → State → Input → State) (c : State → Input → ℝ) (V : S → State → ℝ)
    (φ : State → Input) (hc : ∀ y : State, 0 ≤ c y (φ y))
    (hV_nonneg : ∀ (α : S) (y : State), 0 ≤ V α y)
    (hedge : ∀ (y : State) (α β : S) (i : Mode),
      (G i).Adj α β → c y (φ y) + V β (f i y (φ y)) ≤ V α y) (x : State) :
    (closedLoopValue f (fun y u ↦ ENNReal.ofReal (c y u)) φ x).toReal ≤
      Finset.univ.sup' Finset.univ_nonempty fun α ↦ V α x := by
  let V_enn : S → State → ℝ≥0∞ := fun α y ↦ ENNReal.ofReal (V α y)
  have hedge_enn : ∀ (y : State) (α β : S) (i : Mode), (G i).Adj α β →
      ENNReal.ofReal (c y (φ y)) + V_enn β (f i y (φ y)) ≤ V_enn α y := fun y α β i hαβ ↦ by
    dsimp [V_enn]; rw [← ENNReal.ofReal_add (hc y) (hV_nonneg β (f i y (φ y)))]
    exact ENNReal.ofReal_le_ofReal (hedge y α β i hαβ)
  have hbound := closedLoopValue_le_cocompleteBellmanValue hG f
    (fun y u ↦ ENNReal.ofReal (c y u)) V_enn φ hedge_enn x
  rw [cocompleteBellmanValue_def, ← ofReal_sup'_eq_sup'_ofReal] at hbound
  exact ENNReal.toReal_le_of_le_ofReal
    (le_trans (hV_nonneg (Classical.arbitrary S) x)
      (Finset.le_sup' (fun α ↦ V α x) (Finset.mem_univ _))) hbound

end PathCompleteBellman

/-! ### Section 4: Switched LQR Bellman Certificate and Exponential Stabilization -/

section SwitchedLqrCertificate

/-- Bridge identifying `ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x)` with
`Dynamics.graphBellmanValue` of the lifted quadratic forms
`y ↦ ENNReal.ofReal (y ⬝ᵥ (P α *ᵥ y))`. -/
theorem ofReal_quadMinMax_eq_graphBellmanValue {n S : Type*} [Fintype n]
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix n n ℝ) (x : n → ℝ) :
    ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x) =
      graphBellmanValue nodes hne hnodes (fun α y ↦ ENNReal.ofReal (y ⬝ᵥ (P α *ᵥ y))) x := by
  rw [Matrix.quadMinMax_def, ofReal_inf'_eq_inf'_ofReal, graphBellmanValue_def]
  congr 1; funext A
  exact ofReal_sup'_eq_sup'_ofReal A.val (hnodes A.val A.property) (fun α ↦ x ⬝ᵥ (P α *ᵥ x))

/-- Canonical node minimizer attaining `Matrix.quadMinMax nodes hne id hnodes P x`. -/
noncomputable def quadMinMaxMinimizer {n S : Type*} [Fintype n]
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix n n ℝ) (x : n → ℝ) : ↥nodes :=
  (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ x ⬝ᵥ
        (P α *ᵥ x)) hne.attach).choose

/-- Attainment specification for `Dynamics.quadMinMaxMinimizer`. -/
theorem quadMinMaxMinimizer_spec {n S : Type*} [Fintype n]
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix n n ℝ) (x : n → ℝ) :
    ((quadMinMaxMinimizer nodes hne hnodes P x).val.sup'
      (hnodes _ (quadMinMaxMinimizer nodes hne hnodes P x).property) fun α ↦ x ⬝ᵥ (P α *ᵥ x)) =
      Matrix.quadMinMax nodes hne id hnodes P x := by
  have hspec := (nodes.attach.exists_min_image
    (fun A : ↥nodes ↦ A.val.sup' (hnodes A.val A.property) fun α ↦ x ⬝ᵥ
        (P α *ᵥ x)) hne.attach).choose_spec
  rw [Matrix.quadMinMax_def]
  refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_attach nodes _))
  exact Finset.le_inf' _ _ fun B _ ↦ hspec.2 B (Finset.mem_attach nodes B)

section SwitchedLqrShared
variable {n m S Mode : Type*} [Fintype n] [Fintype m]
  {G : Mode → Digraph S} {nodes : Finset (Finset S)} {H : Mode → Digraph ↥nodes}
  {hne : nodes.Nonempty} {hnodes : ∀ a ∈ nodes, a.Nonempty}

/-- **Switched LQR Bellman certificate in `ℝ≥0∞`**: along a reachability graph `(nodes, H)` for `G`
with positive semidefinite `Q`, `R`, `P α` and LQR Bellman residuals, the closed-loop LQR cost is
bounded above by `ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x₀)`. -/
theorem closedLoopValue_le_quadMinMax (hH : Digraph.IsReachabilityGraph G nodes H)
    (A : Mode → Matrix n n ℝ) (B : Mode → Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : S → Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : ∀ α, (P α).PosSemidef)
    (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hRes : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef) (x₀ : n → ℝ) :
    closedLoopValue (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
        (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)))
        (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀ ≤
      ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x₀) := by
  let V_enn : S → (n → ℝ) → ℝ≥0∞ := fun α y ↦ ENNReal.ofReal (y ⬝ᵥ (P α *ᵥ y))
  have hc_nn : ∀ (y : n → ℝ) (u : m → ℝ), 0 ≤ y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u) := fun y u ↦
    add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg y)
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)
  have hP_nn : ∀ (α : S) (y : n → ℝ), 0 ≤ y ⬝ᵥ (P α *ᵥ y) := fun α y ↦ by
    simpa only [star_trivial] using (hP α).dotProduct_mulVec_nonneg y
  have hAstar_enn : ∀ y : n → ℝ,
      ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ V_enn α y) =
        graphBellmanValue nodes hne hnodes V_enn y := fun y ↦ by
    dsimp [V_enn]
    rw [← ofReal_sup'_eq_sup'_ofReal, hAstar y, ofReal_quadMinMax_eq_graphBellmanValue]
  have hedge_enn : ∀ (y : n → ℝ) (a : ↥nodes) (α β : S) (i : Mode),
      α ∈ a.val → (G i).Adj α β →
        ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + (K a *ᵥ y) ⬝ᵥ (R *ᵥ (K a *ᵥ y))) +
          V_enn β (A i *ᵥ y + B i *ᵥ (K a *ᵥ y)) ≤ V_enn α y := by
    intro y a α β i hα hαβ; dsimp [V_enn]
    rw [← ENNReal.ofReal_add (hc_nn y (K a *ᵥ y)) (hP_nn β _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hres := (hRes a α β i hα hαβ).dotProduct_mulVec_nonneg y
    rw [star_trivial, Matrix.dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hres; linarith
  rw [ofReal_quadMinMax_eq_graphBellmanValue]
  exact closedLoopValue_le_graphBellmanValue hH (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
    (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u))) V_enn
    (fun a y ↦ K a *ᵥ y) Astar hAstar_enn hedge_enn x₀

/-- Real-valued switched LQR performance certificate:
`(closedLoopValue ...).toReal ≤ Matrix.quadMinMax nodes hne id hnodes P x₀`. -/
theorem toReal_closedLoopValue_le_quadMinMax (hH : Digraph.IsReachabilityGraph G nodes H)
    (A : Mode → Matrix n n ℝ) (B : Mode → Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : S → Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : ∀ α, (P α).PosSemidef)
    (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hRes : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef) (x₀ : n → ℝ) :
    (closedLoopValue (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
        (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)))
        (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀).toReal ≤
      Matrix.quadMinMax nodes hne id hnodes P x₀ :=
  ENNReal.toReal_le_of_le_ofReal (Matrix.quadMinMax_nonneg nodes hne id hnodes hP x₀)
    (closedLoopValue_le_quadMinMax hH A B hQ hR hP K Astar hAstar hRes x₀)

/-- Upper bound on the infinite-horizon switched LQR `Dynamics.optimalValue` by
`ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x₀)`. -/
theorem optimalValue_le_quadMinMax (hH : Digraph.IsReachabilityGraph G nodes H)
    (A : Mode → Matrix n n ℝ) (B : Mode → Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : S → Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : ∀ α, (P α).PosSemidef)
    (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hRes : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef) (x₀ : n → ℝ) :
    optimalValue (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
        (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u))) x₀ ≤
      ENNReal.ofReal (Matrix.quadMinMax nodes hne id hnodes P x₀) :=
  le_trans (optimalValue_le_closedLoopValue _ _ _ _)
    (closedLoopValue_le_quadMinMax hH A B hQ hR hP K Astar hAstar hRes x₀)

/-- **Exponential Lyapunov decay along switched trajectories**: under edgewise stabilization
inequalities `(γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef` with
`0 ≤ γ`, `Matrix.quadMinMax` decays by `γ ^ k` along every closed-loop trajectory. -/
theorem quadMinMax_closedLoopTrajectory_le_pow (hH : Digraph.IsReachabilityGraph G nodes H)
    (A : Mode → Matrix n n ℝ) (B : Mode → Matrix n m ℝ)
    {P : S → Matrix n n ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hStab : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef)
    (x₀ : n → ℝ) (σ : ℕ → Mode) (k : ℕ) :
    Matrix.quadMinMax nodes hne id hnodes P (closedLoopTrajectory (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
        (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀ σ k) ≤
      γ ^ k * Matrix.quadMinMax nodes hne id hnodes P x₀ := by
  obtain ⟨_, _, hH_comp, hH_back⟩ := (Digraph.isReachabilityGraph_iff G nodes H).mp hH
  have hstep : ∀ (y : n → ℝ) (i : Mode),
      Matrix.quadMinMax nodes hne id hnodes P (A i *ᵥ y + B i *ᵥ (K (Astar y) *ᵥ y)) ≤
        γ * Matrix.quadMinMax nodes hne id hnodes P y := by
    intro y i; obtain ⟨b, hab⟩ := hH_comp (Astar y) i; rw [Matrix.quadMinMax_def]
    refine le_trans (Finset.inf'_le _ (Finset.mem_attach nodes b))
      (Finset.sup'_le (hnodes b.val b.property) _ fun β hβ ↦ ?_)
    obtain ⟨α, hα, hαβ⟩ := hH_back (Astar y) b i hab β hβ
    have hle : y ⬝ᵥ (P α *ᵥ y) ≤ Matrix.quadMinMax nodes hne id hnodes P y := by
      rw [← hAstar y]; exact Finset.le_sup' (fun α' ↦ y ⬝ᵥ (P α' *ᵥ y)) hα
    exact le_trans (dotProduct_quad_of_stab_posSemidef (hStab (Astar y) α β i hα hαβ) y)
      (mul_le_mul_of_nonneg_left hle hγ0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [closedLoopTrajectory_succ, graphPolicy_apply, pow_succ', mul_assoc]
    exact le_trans (hstep _ (σ k)) (mul_le_mul_of_nonneg_left ih hγ0)

/-- **Global exponential stabilization to the origin**: when `0 ≤ γ < 1`, every `P α` is strictly
positive definite, and the edgewise stabilization inequalities hold along a reachability graph
`(nodes, H)` for `G`, every closed-loop trajectory converges to `0` as `k → ∞`. -/
theorem tendsto_zero_closedLoopTrajectory_of_stabilization
    (hH : Digraph.IsReachabilityGraph G nodes H) (A : Mode → Matrix n n ℝ)
    (B : Mode → Matrix n m ℝ) {P : S → Matrix n n ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP : ∀ α, (P α).PosDef) (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hStab : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef)
    (x₀ : n → ℝ) (σ : ℕ → Mode) :
    Filter.Tendsto (closedLoopTrajectory (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
      (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀ σ) Filter.atTop (nhds 0) := by
  classical
  let U := Σ a : ↥nodes, ↥a.val
  let _ : TopologicalSpace U := ⊥; have _ : DiscreteTopology U := ⟨rfl⟩
  have _ : CompactSpace U := Finite.compactSpace
  obtain ⟨a_lo, _, ha_pos, _, ha_bound⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun u : U ↦ P u.2.val) continuous_of_discreteTopology (fun u ↦ hP u.2.val)
  have hlower : ∀ y : n → ℝ,
      a_lo * ‖WithLp.toLp 2 y‖ ^ 2 ≤ Matrix.quadMinMax nodes hne id hnodes P y := by
    intro y; rw [Matrix.quadMinMax_def]; refine Finset.le_inf' _ _ fun a _ ↦ ?_
    obtain ⟨α, hα⟩ := hnodes a.val a.property
    refine le_trans ?_ (Finset.le_sup' (fun β ↦ y ⬝ᵥ (P β *ᵥ y)) hα)
    have hq := (ha_bound ⟨a, ⟨α, hα⟩⟩ (WithLp.toLp 2 y)).1
    rwa [Matrix.toQuadraticForm'_apply] at hq
  let x := closedLoopTrajectory (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
    (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀ σ
  rw [tendsto_pi_nhds]; intro j
  have hsq_le : ∀ k : ℕ,
      (x k j) ^ 2 ≤ (Matrix.quadMinMax nodes hne id hnodes P x₀ / a_lo) * γ ^ k := fun k ↦ by
    have hcoord : (x k j) ^ 2 ≤ ‖WithLp.toLp 2 (x k)‖ ^ 2 := by
      have h1 : |x k j| ≤ ‖WithLp.toLp 2 (x k)‖ := by
        simpa using PiLp.norm_apply_le (WithLp.toLp 2 (x k)) j
      calc (x k j) ^ 2 = |x k j| ^ 2 := (sq_abs (x k j)).symm
        _ ≤ ‖WithLp.toLp 2 (x k)‖ ^ 2 := by gcongr
    have hax : a_lo * (x k j) ^ 2 ≤ γ ^ k * Matrix.quadMinMax nodes hne id hnodes P x₀ :=
      le_trans (mul_le_mul_of_nonneg_left hcoord ha_pos.le) (le_trans (hlower (x k))
        (quadMinMax_closedLoopTrajectory_le_pow hH A B hγ0 K Astar hAstar hStab x₀ σ k))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]; linarith
  have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ (Matrix.quadMinMax nodes hne id hnodes P x₀ /
      a_lo) * γ ^ k) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul _
  have htend_abs : Filter.Tendsto (fun k : ℕ ↦ |x k j|) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (squeeze_zero (fun k ↦ sq_nonneg (x k j)) hsq_le htend_rhs)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using htend_abs)

/-- Combined stabilization-to-LQR rescaling certificate: from edgewise contraction `γ < 1`
with positive definite `P α` on finite `S`, there exists `c > 0` yielding a finite LQR cost bound
`≤ c * Matrix.quadMinMax nodes hne id hnodes P x₀`. -/
theorem exists_pos_toReal_closedLoopValue_le_mul_quadMinMax_of_stabilization [Finite S]
    (hH : Digraph.IsReachabilityGraph G nodes H) (A : Mode → Matrix n n ℝ)
    (B : Mode → Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : S → Matrix n n ℝ}
    {γ : ℝ} (hP : ∀ α, (P α).PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ1 : γ < 1)
    (K : ↥nodes → Matrix m n ℝ) (Astar : (n → ℝ) → ↥nodes)
    (hAstar : ∀ y : n →
        ℝ, ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
      Matrix.quadMinMax nodes hne id hnodes P y)
    (hStab : ∀ (a : ↥nodes) (α β : S) (i : Mode), α ∈ a.val → (G i).Adj α β →
      (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x₀ : n → ℝ,
      (closedLoopValue (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
          (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)))
          (graphPolicy (fun a y ↦ K a *ᵥ y) Astar) x₀).toReal ≤
        c * Matrix.quadMinMax nodes hne id hnodes P x₀ := by
  obtain ⟨c, hc_pos, hc_res⟩ := Matrix.exists_pos_smul_lqrBellmanResidual_posSemidef
    (A_sys := A) (B_sys := B) (K := K) hP hQ hR hγ1
  have hc_nn : 0 ≤ c := hc_pos.le
  have hm : Monotone (fun r : ℝ ↦ c * r) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc_nn
  have hdot : ∀ (α : S) (y : n → ℝ), y ⬝ᵥ ((c • P α) *ᵥ y) = c * (y ⬝ᵥ (P α *ᵥ y)) := fun α y ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsup_smul : ∀ (s : Finset S) (hs : s.Nonempty) (y : n → ℝ),
      (s.sup' hs fun α ↦ y ⬝ᵥ ((c • P α) *ᵥ y)) = c * (s.sup' hs fun α ↦ y ⬝ᵥ (P α *ᵥ y)) :=
    fun s hs y ↦ by simpa only [Function.comp_def, hdot] using (Finset.apply_sup'_eq_sup'_comp hs
      (fun r : ℝ ↦ c * r) hm.map_sup (f := fun α ↦ y ⬝ᵥ (P α *ᵥ y))).symm
  have hquad_smul : ∀ y : n → ℝ,
      Matrix.quadMinMax nodes hne id hnodes (fun α ↦ c • P α) y =
        c * Matrix.quadMinMax nodes hne id hnodes P y := fun y ↦ by
    rw [Matrix.quadMinMax_def, Matrix.quadMinMax_def]; simp_rw [hsup_smul]
    simpa only [Function.comp_def] using (Finset.apply_inf'_eq_inf'_comp hne.attach
      (fun r : ℝ ↦ c * r) hm.map_inf
      (f := fun a : ↥nodes ↦ (id a.val).sup' (hnodes a.val a.property) fun α ↦ y ⬝ᵥ
          (P α *ᵥ y))).symm
  refine ⟨c, hc_pos, fun x₀ ↦ ?_⟩
  rw [← hquad_smul x₀]
  exact toReal_closedLoopValue_le_quadMinMax hH A B hQ hR (fun α ↦ (hP α).posSemidef.smul hc_nn)
    K Astar (fun y ↦ by rw [hsup_smul, hAstar y, hquad_smul y])
    (fun a α β i hα hαβ ↦ hc_res a α β i (hStab a α β i hα hαβ)) x₀

end SwitchedLqrShared

end SwitchedLqrCertificate

/-! ### Section 5: Causal Scenario-Tree Robust MPC and Recursive Decrease -/

section CausalTreeRobustMPC
variable {Mode State Input : Type*}

/-- Non-anticipative causal scenario-tree policy of horizon `N`: at each stage `k : Fin N`,
chooses a control input depending strictly on the past mode sequence `Fin k → Mode`. -/
abbrev CausalTreePolicy (Mode Input : Type*) (N : ℕ) : Type _ :=
  ∀ k : Fin N, (Fin k → Mode) → Input

/-- Prefix truncation of an `N`-step mode sequence `w : Fin N → Mode` to length `k ≤ N`. -/
def causalTreePrefix {k N : ℕ} (hk : k ≤ N) (w : Fin N → Mode) : Fin k → Mode :=
  fun j ↦ w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

theorem causalTreePrefix_def {k N : ℕ} (hk : k ≤ N) (w : Fin N → Mode) :
    causalTreePrefix hk w = fun j ↦ w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := rfl

@[simp, grind =]
lemma causalTreePrefix_apply {k N : ℕ} (hk : k ≤ N) (w : Fin N → Mode) (j : Fin k) :
    causalTreePrefix hk w j = w ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := rfl

private lemma causalTreePrefix_cons {k N : ℕ} (hk : k ≤ N) (i : Mode) (w : Fin N → Mode) :
    causalTreePrefix (Nat.succ_le_succ hk) (Fin.cons i w) = Fin.cons i (causalTreePrefix hk w) := by
  ext j; cases j using Fin.cases with | zero => rfl | succ r => rfl

private lemma causalTreePrefix_le_succ {k N : ℕ} (hk : k ≤ N) (w : Fin (N + 1) → Mode) :
    causalTreePrefix (Nat.le_trans hk (Nat.le_succ N)) w = causalTreePrefix hk (Fin.init w) := rfl

private lemma causalTreePolicy_zero_apply {N : ℕ} (π : CausalTreePolicy Mode Input (N + 1))
    (h : Fin (0 : Fin (N + 1)).val → Mode) : π 0 h = π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0 := by
  have h1 : ∀ (k : Fin (N + 1)) (_ : k.val = 0) (g : Fin k.val → Mode),
      π k g = π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0 := by
    rintro ⟨k, hk⟩ rfl g; exact congrArg (π ⟨0, Nat.zero_lt_succ N⟩) (Subsingleton.elim g Fin.elim0)
  exact h1 0 (Fin.val_zero _) h

/-- Causal state trajectory generated by a scenario-tree policy `π : CausalTreePolicy Mode Input N`
along mode sequence `w : Fin N → Mode`, freezing after step `N`. -/
def causalTreeState (f : Mode → State → Input → State) (x₀ : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (w : Fin N → Mode) : ℕ → State
  | 0 => x₀
  | k + 1 =>
    if hk : k < N then
      f (w ⟨k, hk⟩) (causalTreeState f x₀ π w k) (π ⟨k, hk⟩ (causalTreePrefix hk.le w))
    else causalTreeState f x₀ π w k

@[simp, grind =]
lemma causalTreeState_zero (f : Mode → State → Input → State) (x₀ : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (w : Fin N → Mode) : causalTreeState f x₀ π w 0 = x₀ := rfl

lemma causalTreeState_succ_of_lt (f : Mode → State → Input → State) (x₀ : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (w : Fin N → Mode) {k : ℕ} (hk : k < N) :
    causalTreeState f x₀ π w (k + 1) =
      f (w ⟨k, hk⟩) (causalTreeState f x₀ π w k) (π ⟨k, hk⟩ (causalTreePrefix hk.le w)) := by
  simp only [causalTreeState, hk, ↓reduceDIte]

lemma causalTreeState_succ_of_le (f : Mode → State → Input → State) (x₀ : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (w : Fin N → Mode) {k : ℕ} (hk : N ≤ k) :
    causalTreeState f x₀ π w (k + 1) = causalTreeState f x₀ π w k := by
  simp only [causalTreeState, Nat.not_lt_of_le hk, ↓reduceDIte]

/-- Strict causality of `Dynamics.causalTreeState`: the state at step `k` depends only on mode
entries `w j` with `j.1 < k`. -/
theorem causalTreeState_congr (f : Mode → State → Input → State) (x₀ : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) {w₁ w₂ : Fin N → Mode} {k : ℕ}
    (hw : ∀ j : Fin N, j.val < k → w₁ j = w₂ j) :
    causalTreeState f x₀ π w₁ k = causalTreeState f x₀ π w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N
    · rw [causalTreeState_succ_of_lt _ _ _ _ hk, causalTreeState_succ_of_lt _ _ _ _ hk,
        ih fun j hj ↦ hw j (Nat.lt_succ_of_lt hj), hw ⟨k, hk⟩ (Nat.lt_succ_self k)]
      have hpre : causalTreePrefix hk.le w₁ = causalTreePrefix hk.le w₂ := by
        ext j; exact hw ⟨j.val, lt_of_lt_of_le j.isLt hk.le⟩ (Nat.lt_succ_of_lt j.isLt)
      rw [hpre]
    · have hk' : N ≤ k := Nat.le_of_not_lt hk
      rw [causalTreeState_succ_of_le _ _ _ _ hk', causalTreeState_succ_of_le _ _ _ _ hk']
      exact ih fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)

/-- Finite-horizon robust MPC cost of causal policy `π` along scenario `w : Fin N → Mode` with
stage cost `c` and terminal cost `Vf`. -/
noncomputable def rmpcHorizonCost (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (N : ℕ) (x : State)
    (π : CausalTreePolicy Mode Input N) (w : Fin N → Mode) : ℝ≥0∞ :=
  (∑ k : Fin N, c (causalTreeState f x π w k.val) (π k (causalTreePrefix k.isLt.le w))) +
    Vf (causalTreeState f x π w N)

theorem rmpcHorizonCost_def (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (Vf : State → ℝ≥0∞) (N : ℕ) (x : State) (π : CausalTreePolicy Mode Input N)
    (w : Fin N → Mode) : rmpcHorizonCost f c Vf N x π w =
      (∑ k : Fin N, c (causalTreeState f x π w k.val) (π k (causalTreePrefix k.isLt.le w))) +
        Vf (causalTreeState f x π w N) := rfl

/-- Worst-case `N`-step robust MPC cost of policy `π` at state `x` over all scenarios
`w : Fin N → Mode`. -/
noncomputable def rmpcWorstCaseCost (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (N : ℕ) (x : State)
    (π : CausalTreePolicy Mode Input N) : ℝ≥0∞ :=
  ⨆ w : Fin N → Mode, rmpcHorizonCost f c Vf N x π w

theorem rmpcWorstCaseCost_def (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (Vf : State → ℝ≥0∞) (N : ℕ) (x : State) (π : CausalTreePolicy Mode Input N) :
    rmpcWorstCaseCost f c Vf N x π = ⨆ w : Fin N → Mode, rmpcHorizonCost f c Vf N x π w := rfl

/-- Optimal `N`-step robust MPC value function `V_N(x) = inf_π sup_w J_N(x, π, w)`. -/
noncomputable def rmpcOptValue (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (N : ℕ) (x : State) : ℝ≥0∞ :=
  ⨅ π : CausalTreePolicy Mode Input N, rmpcWorstCaseCost f c Vf N x π

theorem rmpcOptValue_def (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (Vf : State → ℝ≥0∞) (N : ℕ) (x : State) : rmpcOptValue f c Vf N x =
      ⨅ π : CausalTreePolicy Mode Input N, rmpcWorstCaseCost f c Vf N x π := rfl

/-- Extend an `N`-step causal policy `π` to an `(N + 1)`-step causal policy by appending a
terminal feedback controller `φ` at step `N`. -/
def rmpcExtendPolicy (f : Mode → State → Input → State) (x : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (φ : State → Input) :
    CausalTreePolicy Mode Input (N + 1) :=
  Fin.lastCases (fun w : Fin N → Mode ↦ φ (causalTreeState f x π w N))
    (fun k : Fin N ↦ fun h : Fin k.val → Mode ↦ π k h)

theorem rmpcExtendPolicy_def (f : Mode → State → Input → State) (x : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (φ : State → Input) : rmpcExtendPolicy f x π φ =
      Fin.lastCases (fun w : Fin N → Mode ↦ φ (causalTreeState f x π w N))
        (fun k : Fin N ↦ fun h : Fin k.val → Mode ↦ π k h) := rfl

@[simp, grind =]
lemma rmpcExtendPolicy_castSucc (f : Mode → State → Input → State) (x : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (φ : State → Input) (k : Fin N) (h : Fin k.val → Mode) :
    rmpcExtendPolicy f x π φ k.castSucc h = π k h := by
  dsimp only [rmpcExtendPolicy]; rw [Fin.lastCases_castSucc]

@[simp, grind =]
lemma rmpcExtendPolicy_last (f : Mode → State → Input → State) (x : State) {N : ℕ}
    (π : CausalTreePolicy Mode Input N) (φ : State → Input) (w : Fin N → Mode) :
    rmpcExtendPolicy f x π φ (Fin.last N) w = φ (causalTreeState f x π w N) := by
  dsimp only [rmpcExtendPolicy]; rw [Fin.lastCases_last]

/-- Shift an `(N + 1)`-step causal policy `π` forward by fixing the first mode `w 0 = i`. -/
def rmpcShiftPolicy {N : ℕ} (π : CausalTreePolicy Mode Input (N + 1)) (i : Mode) :
    CausalTreePolicy Mode Input N := fun (k : Fin N) h ↦ π k.succ (Fin.cons i h)

theorem rmpcShiftPolicy_def {N : ℕ} (π : CausalTreePolicy Mode Input (N + 1)) (i : Mode) :
    rmpcShiftPolicy π i = fun (k : Fin N) h ↦ π k.succ (Fin.cons i h) := rfl

@[simp, grind =]
lemma rmpcShiftPolicy_apply {N : ℕ} (π : CausalTreePolicy Mode Input (N + 1)) (i : Mode)
    (k : Fin N) (h : Fin k.val → Mode) : rmpcShiftPolicy π i k h = π k.succ (Fin.cons i h) := rfl

private lemma causalTreeState_extend_le (f : Mode → State → Input → State) (x : State)
    {N : ℕ} (π : CausalTreePolicy Mode Input N) (φ : State → Input) (w : Fin (N + 1) → Mode) :
    ∀ k ≤ N, causalTreeState f x (rmpcExtendPolicy f x π φ) w k =
      causalTreeState f x π (Fin.init w) k := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hkN : k < N := hk; have hkN1 : k < N + 1 := Nat.lt_succ_of_lt hkN
    rw [causalTreeState_succ_of_lt _ _ _ _ hkN1, causalTreeState_succ_of_lt _ _ _ _ hkN, ih hkN.le]
    have hstep : ∀ (j : Fin (N + 1)) (k' : Fin N) (_ : j = k'.castSucc) (hj' : j.val < N + 1)
        (hk'lt : k'.val < N), f (w j) (causalTreeState f x π (Fin.init w) k)
          (rmpcExtendPolicy f x π φ j (causalTreePrefix hj'.le w)) = f (Fin.init w k')
          (causalTreeState f x π (Fin.init w) k)
          (π k' (causalTreePrefix hk'lt.le (Fin.init w))) := by
      rintro j k' rfl hj' hk'lt; rw [rmpcExtendPolicy_castSucc]; rfl
    exact hstep ⟨k, hkN1⟩ ⟨k, hkN⟩ rfl hkN1 hkN

private lemma causalTreeState_extend_succ (f : Mode → State → Input → State) (x : State)
    {N : ℕ} (π : CausalTreePolicy Mode Input N) (φ : State → Input) (w : Fin (N + 1) → Mode) :
    causalTreeState f x (rmpcExtendPolicy f x π φ) w (N + 1) =
      f (w (Fin.last N)) (causalTreeState f x π (Fin.init w) N)
        (φ (causalTreeState f x π (Fin.init w) N)) := by
  rw [causalTreeState_succ_of_lt _ _ _ _ (Nat.lt_succ_self N),
    causalTreeState_extend_le f x π φ w N le_rfl]
  have hpi : rmpcExtendPolicy f x π φ ⟨N, Nat.lt_succ_self N⟩ (causalTreePrefix
      (Nat.lt_succ_self N).le w) = φ (causalTreeState f x π (Fin.init w) N) :=
    rmpcExtendPolicy_last f x π φ (Fin.init w)
  rw [hpi]; rfl

private lemma causalTreeState_cons_succ (f : Mode → State → Input → State) (x : State)
    {N : ℕ} (π : CausalTreePolicy Mode Input (N + 1)) (i : Mode) (w : Fin N → Mode) (k : ℕ) :
    causalTreeState f x π (Fin.cons i w) (k + 1) = causalTreeState f
      (f i x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0)) (rmpcShiftPolicy π i) w k := by
  induction k with
  | zero =>
    rw [causalTreeState_succ_of_lt _ _ _ _ (Nat.zero_lt_succ N), causalTreeState_zero,
      causalTreeState_zero, Subsingleton.elim (causalTreePrefix _ (Fin.cons i w)) Fin.elim0]; rfl
  | succ k ih =>
    by_cases hk : k < N
    · have hk1 : k + 1 < N + 1 := Nat.succ_lt_succ hk
      rw [causalTreeState_succ_of_lt _ _ _ _ hk1, causalTreeState_succ_of_lt _ _ _ _ hk, ih]
      let xk := causalTreeState f (f i x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0))
        (rmpcShiftPolicy π i) w k
      have hstep : ∀ (j : Fin (N + 1)) (k' : Fin N) (_ : j = k'.succ) (hj' : j.val < N + 1)
          (hk'lt : k'.val < N), f ((Fin.cons (α := fun _ ↦ Mode) i w) j) xk
            (π j (causalTreePrefix hj'.le (Fin.cons i w))) =
          f (w k') xk (rmpcShiftPolicy π i k' (causalTreePrefix hk'lt.le w)) := by
        rintro j k' rfl hj' hk'lt
        rw [Fin.cons_succ (α := fun _ ↦ Mode) i w k', rmpcShiftPolicy_apply,
          causalTreePrefix_cons hk'lt.le i w]
      exact hstep ⟨k + 1, hk1⟩ ⟨k, hk⟩ rfl hk1 hk
    · have hk' : N ≤ k := Nat.le_of_not_lt hk
      rw [causalTreeState_succ_of_le _ _ _ _ (Nat.succ_le_succ hk'),
        causalTreeState_succ_of_le _ _ _ _ hk', ih]

private lemma rmpcHorizonCost_cons (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (Vf : State → ℝ≥0∞) (N : ℕ) (x : State) (π : CausalTreePolicy Mode Input (N + 1))
    (i : Mode) (w : Fin N → Mode) :
    rmpcHorizonCost f c Vf (N + 1) x π (Fin.cons i w) =
      c x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0) + rmpcHorizonCost f c Vf N
        (f i x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0)) (rmpcShiftPolicy π i) w := by
  rw [rmpcHorizonCost_def, Fin.sum_univ_succ, rmpcHorizonCost_def, add_assoc]
  have hhead : c (causalTreeState f x π (Fin.cons i w) (0 : Fin (N + 1)).val)
      (π 0 (causalTreePrefix (0 : Fin (N + 1)).isLt.le (Fin.cons i w))) =
      c x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0) := by
    rw [show causalTreeState f x π (Fin.cons i w) (0 : Fin (N + 1)).val = x by
      rw [Fin.val_zero, causalTreeState_zero], causalTreePolicy_zero_apply π _]
  have hsum : (∑ k : Fin N, c (causalTreeState f x π (Fin.cons i w) k.succ.val)
      (π k.succ (causalTreePrefix k.succ.isLt.le (Fin.cons i w)))) =
      ∑ k : Fin N, c (causalTreeState f (f i x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0))
          (rmpcShiftPolicy π i) w k.val) (rmpcShiftPolicy π i k
              (causalTreePrefix k.isLt.le w)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change c (causalTreeState f x π (Fin.cons i w) (k.val + 1)) _ = _
    rw [causalTreeState_cons_succ, rmpcShiftPolicy_apply, causalTreePrefix_cons k.isLt.le i w]
  rw [hhead, hsum, causalTreeState_cons_succ f x π i w N]

/-- At horizon `0`, the optimal robust MPC value equals the terminal cost `Vf x`. -/
theorem rmpcOptValue_zero (f : Mode → State → Input → State) (c : State → Input → ℝ≥0∞)
    (Vf : State → ℝ≥0∞) (x : State) : rmpcOptValue f c Vf 0 x = Vf x := by
  have hcost : ∀ (π : CausalTreePolicy Mode Input 0) (w : Fin 0 → Mode),
      rmpcHorizonCost f c Vf 0 x π w = Vf x := fun π w ↦ by
    rw [rmpcHorizonCost_def, Finset.univ_eq_empty, Finset.sum_empty, zero_add, causalTreeState_zero]
  rw [rmpcOptValue_def]; simp_rw [rmpcWorstCaseCost_def, hcost, iSup_const, iInf_const]

/-- **Horizon monotonicity under a terminal Bellman inequality**: if `φ` certifies the robust
Bellman inequality for `Vf`, then `rmpcOptValue` is nonincreasing in the horizon `N`. -/
theorem rmpcOptValue_succ_le_of_bellmanIneq (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (φ : State → Input)
    (hVf : ∀ z : State, c z (φ z) + (⨆ i : Mode, Vf (f i z (φ z))) ≤ Vf z)
    (N : ℕ) (x : State) : rmpcOptValue f c Vf (N + 1) x ≤ rmpcOptValue f c Vf N x := by
  rw [rmpcOptValue_def]; refine le_iInf fun π ↦ le_trans (iInf_le _ (rmpcExtendPolicy f x π φ)) ?_
  rw [rmpcWorstCaseCost_def, rmpcWorstCaseCost_def]
  refine iSup_le fun w ↦ le_trans ?_
    (le_iSup (fun v ↦ rmpcHorizonCost f c Vf N x π v) (Fin.init w))
  rw [rmpcHorizonCost_def, Fin.sum_univ_castSucc, rmpcHorizonCost_def, add_assoc]
  have hsum_eq : ∑ k : Fin N, c (causalTreeState f x (rmpcExtendPolicy f x π φ) w k.castSucc.val)
      (rmpcExtendPolicy f x π φ k.castSucc (causalTreePrefix k.castSucc.isLt.le w)) =
      ∑ k : Fin N, c (causalTreeState f x π (Fin.init w) k.val)
        (π k (causalTreePrefix k.isLt.le (Fin.init w))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change c (causalTreeState f x (rmpcExtendPolicy f x π φ) w k.val) _ = _
    rw [causalTreeState_extend_le f x π φ w k.val k.isLt.le, rmpcExtendPolicy_castSucc]; rfl
  have hlast_val : c (causalTreeState f x (rmpcExtendPolicy f x π φ) w (Fin.last N).val)
        (rmpcExtendPolicy f x π φ (Fin.last N) (causalTreePrefix (Fin.last N).isLt.le w)) +
        Vf (causalTreeState f x (rmpcExtendPolicy f x π φ) w (N + 1)) =
      c (causalTreeState f x π (Fin.init w) N) (φ (causalTreeState f x π (Fin.init w) N)) +
        Vf (f (w (Fin.last N)) (causalTreeState f x π (Fin.init w) N)
          (φ (causalTreeState f x π (Fin.init w) N))) := by
    change c (causalTreeState f x (rmpcExtendPolicy f x π φ) w N) _ + _ = _
    rw [causalTreeState_extend_le f x π φ w N le_rfl, causalTreeState_extend_succ,
      rmpcExtendPolicy_last]; rfl
  rw [hsum_eq, hlast_val]; refine add_le_add le_rfl ?_
  let z := causalTreeState f x π (Fin.init w) N
  exact le_trans (add_le_add le_rfl (le_iSup (fun i ↦ Vf (f i z (φ z))) (w (Fin.last N)))) (hVf z)

/-- By induction on `N`, a terminal Bellman inequality keeps `rmpcOptValue` bounded above by
`Vf x` at every horizon. -/
theorem rmpcOptValue_le_vf_of_bellmanIneq (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (φ : State → Input)
    (hVf : ∀ z : State, c z (φ z) + (⨆ i : Mode, Vf (f i z (φ z))) ≤ Vf z)
    (N : ℕ) (x : State) : rmpcOptValue f c Vf N x ≤ Vf x := by
  induction N with
  | zero => rw [rmpcOptValue_zero]
  | succ N ih => exact le_trans (rmpcOptValue_succ_le_of_bellmanIneq f c Vf φ hVf N x) ih

/-- **One-step causal policy-shift inequality**: for any `(N + 1)`-step policy `π` and mode
`i : Mode`, with initial input `u₀ := π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0`,
`c x u₀ + rmpcOptValue f c Vf N (f i x u₀) ≤ rmpcWorstCaseCost f c Vf (N + 1) x π`. -/
theorem rmpcOptValue_next_le_of_shift (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (N : ℕ) (x : State)
    (π : CausalTreePolicy Mode Input (N + 1)) (i : Mode) :
    c x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0) +
        rmpcOptValue f c Vf N (f i x (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0)) ≤
      rmpcWorstCaseCost f c Vf (N + 1) x π := by
  have _ : Nonempty (Fin N → Mode) := ⟨fun _ ↦ i⟩
  refine le_trans (add_le_add le_rfl (iInf_le _ (rmpcShiftPolicy π i))) ?_
  rw [rmpcWorstCaseCost_def]
  refine add_iSup_le_of_forall fun w ↦ ?_
  rw [← rmpcHorizonCost_cons f c Vf N x π i w, rmpcWorstCaseCost_def]
  exact le_iSup (fun v ↦ rmpcHorizonCost f c Vf (N + 1) x π v) (Fin.cons i w)

/-- **Recursive optimal cost decrease for robust MPC**: when `φ` certifies the Bellman inequality
for `Vf` and `πOpt` attains `rmpcOptValue f c Vf (N + 1) x`, its initial control
`u₀ = πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0` satisfies
`c x u₀ + rmpcOptValue f c Vf (N + 1) (f i x u₀) ≤ rmpcOptValue f c Vf (N + 1) x` for every `i`. -/
theorem rmpcOptValue_recursive_decrease (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (φ : State → Input)
    (hVf : ∀ z : State, c z (φ z) + (⨆ i : Mode, Vf (f i z (φ z))) ≤ Vf z)
    (N : ℕ) (x : State) (πOpt : CausalTreePolicy Mode Input (N + 1))
    (hopt : rmpcWorstCaseCost f c Vf (N + 1) x πOpt = rmpcOptValue f c Vf (N + 1) x) (i : Mode) :
    c x (πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0) +
        rmpcOptValue f c Vf (N + 1) (f i x (πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0)) ≤
      rmpcOptValue f c Vf (N + 1) x := by
  have hmono := rmpcOptValue_succ_le_of_bellmanIneq f c Vf φ hVf N
    (f i x (πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0))
  have hshift := rmpcOptValue_next_le_of_shift f c Vf N x πOpt i
  rw [hopt] at hshift; exact le_trans (add_le_add le_rfl hmono) hshift

/-- **Unconditional infimal Bellman inequality for `Dynamics.rmpcOptValue`**: without assuming
existence of an optimal policy, `rmpcOptValue f c Vf (N + 1)` satisfies
`⨅ u, (c x u + ⨆ i, rmpcOptValue ... (f i x u)) ≤ rmpcOptValue ... x`. -/
theorem rmpcOptValue_bellman_ineq_inf [Nonempty Mode] (f : Mode → State → Input → State)
    (c : State → Input → ℝ≥0∞) (Vf : State → ℝ≥0∞) (φ : State → Input)
    (hVf : ∀ z : State, c z (φ z) + (⨆ i : Mode, Vf (f i z (φ z))) ≤ Vf z) (N : ℕ) (x : State) :
    ⨅ u : Input, (c x u + ⨆ i : Mode, rmpcOptValue f c Vf (N + 1) (f i x u)) ≤
      rmpcOptValue f c Vf (N + 1) x := by
  rw [rmpcOptValue_def]
  refine le_iInf fun π ↦ le_trans (iInf_le _ (π ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0)) ?_
  refine add_iSup_le_of_forall fun i ↦ le_trans
    (add_le_add le_rfl (rmpcOptValue_succ_le_of_bellmanIneq f c Vf φ hVf N _))
    (rmpcOptValue_next_le_of_shift f c Vf N x π i)

/-! ### Non-vacuity and sharpness witnesses -/

private lemma switchedLqr_fin_two_stab_aux :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1 / 2) else (if j = 0 then 0 else 1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 50 else 40) else -15
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -2 / 5 else -3 / 10
    P.PosDef ∧ (Matrix.lqrBellmanResidual A B 1 1 P P K).PosSemidef ∧
      ((69 / 70 : ℝ) • P - (A + B * K)ᵀ * P * (A + B * K)).PosSemidef := by
  intro A B P K; obtain ⟨hP, hRes, -⟩ := Matrix.switchedLqr_fin_two_witness
  have hM_symm : ((69 / 70 : ℝ) • P - (A + B * K)ᵀ * P * (A + B * K)).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, P, K, Matrix.mul_apply, Function.swap, Fin.sum_univ_two] <;> norm_num
  refine ⟨hP, hRes.posSemidef, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hM_symm) fun x ↦ ?_⟩
  have hx : 0 ≤ x ⬝ᵥ ((Matrix.lqrBellmanResidual A B 1 1 P P K) *ᵥ x) := by
    simpa only [star_trivial] using hRes.posSemidef.dotProduct_mulVec_nonneg x
  rw [Matrix.dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hx
  have hK_nn : 0 ≤ (K *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (K *ᵥ x)) := by
    simpa only [star_trivial] using
      (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef.dotProduct_mulVec_nonneg (K *ᵥ x)
  have hP_le : x ⬝ᵥ (P *ᵥ x) ≤ 70 * (x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) := by
    have hquad : 70 * (x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) =
        20 * (x 0) ^ 2 + 30 * x 0 * x 1 + 30 * (x 1) ^ 2 := by
      simp [P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hsq : 0 ≤ 20 * (x 0 + (3 / 4 : ℝ) * x 1) ^ 2 + (75 / 4 : ℝ) * (x 1) ^ 2 := by positivity
    linarith
  have hquad_cl : x ⬝ᵥ (((A + B * K)ᵀ * P * (A + B * K)) *ᵥ x) =
      (A *ᵥ x + B *ᵥ (K *ᵥ x)) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ (K *ᵥ x))) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x (A + B * K)ᵀ, Matrix.vecMul_transpose, Matrix.add_mulVec,
      Matrix.mulVec_mulVec]
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hquad_cl]; linarith

/-- **Concrete `Fin 2` switched LQR Bellman and stabilization witness**: applying the switched
Bellman LQR theorems to the `Fin 2` witness from `SwitchedLqr` proves finite closed-loop cost
`≤ x₀ ⬝ᵥ (P *ᵥ x₀)` and exponential stabilization to `0` for every initial state `x₀`. -/
theorem switchedLqr_fin_two_bellman_witness (x₀ : Fin 2 → ℝ) (σ : ℕ → Fin 1) :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1 / 2) else (if j = 0 then 0 else 1)
    let B : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let P : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i j ↦
      if i = j then (if i = 0 then 50 else 40) else -15
    let K_mat : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦
      if j = 0 then -2 / 5 else -3 / 10
    let nodes := Digraph.singletonNodes (Fin 1)
    let Astar : (Fin 2 → ℝ) → ↥nodes :=
      fun _ ↦ ⟨{0}, Digraph.mem_singletonNodes_iff.mpr ⟨0, rfl⟩⟩
    (closedLoopValue (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
        (fun y u ↦ ENNReal.ofReal (y ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) +
          u ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u)))
        (graphPolicy (fun _ y ↦ K_mat *ᵥ y) Astar) x₀).toReal ≤ x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      Filter.Tendsto (closedLoopTrajectory (fun i y u ↦ A i *ᵥ y + B i *ᵥ u)
          (graphPolicy (fun _ y ↦ K_mat *ᵥ y) Astar) x₀ σ) Filter.atTop (nhds 0) := by
  intro A B P K_mat nodes Astar
  obtain ⟨hP0, hRes0, hStab0⟩ := switchedLqr_fin_two_stab_aux
  let G : Fin 1 → Digraph (Fin 1) := fun _ ↦ ⟨fun _ _ ↦ True⟩
  have hG_comp : Digraph.IsComplete G := fun _ _ ↦ ⟨0, trivial⟩
  have hH : Digraph.IsReachabilityGraph G nodes (Digraph.singletonReachabilityGraph G) :=
    hG_comp.isReachabilityGraph_singleton
  have hne : nodes.Nonempty := hH.1; have hnodes : ∀ a ∈ nodes, a.Nonempty := hH.2.1
  have hquad : ∀ y : Fin 2 → ℝ,
      Matrix.quadMinMax nodes hne id hnodes P y = y ⬝ᵥ (P 0 *ᵥ y) := fun y ↦ by
    rw [Matrix.quadMinMax_def]
    refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_attach nodes (Astar y)))
        (le_of_eq (Finset.sup'_singleton _))) (Finset.le_inf' _ _ fun a _ ↦ ?_)
    obtain ⟨α, hα⟩ := Digraph.mem_singletonNodes_iff.mp a.property
    obtain rfl : α = 0 := Subsingleton.elim α 0
    exact le_of_eq (by simp only [id_eq, ← hα, Finset.sup'_singleton])
  have hAstar : ∀ y : Fin 2 → ℝ,
      ((Astar y).val.sup' (hnodes _ (Astar y).property) fun α ↦ y ⬝ᵥ (P α *ᵥ y)) =
        Matrix.quadMinMax nodes hne id hnodes P y := fun y ↦ by
    rw [hquad y]; exact Finset.sup'_singleton _
  have hcost := toReal_closedLoopValue_le_quadMinMax hH A B
    (Matrix.PosDef.one (R := ℝ) (n := Fin 2)).posSemidef
    (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef (fun _ ↦ hP0.posSemidef)
    (fun _ ↦ K_mat) Astar hAstar (fun _ _ _ _ _ _ ↦ hRes0) x₀
  rw [hquad x₀] at hcost
  exact ⟨hcost, tendsto_zero_closedLoopTrajectory_of_stabilization hH A B
    (γ := 69 / 70) (by norm_num) (by norm_num) (fun _ ↦ hP0)
    (fun _ ↦ K_mat) Astar hAstar (fun _ _ _ _ _ _ ↦ hStab0) x₀ σ⟩

/-- **Concrete 1-D switched robust MPC witness**: on `Mode = Bool`, `State = Input = ℝ`,
`f b x u = (if b then 1/2 else -1/2) * x + u`, quadratic cost
`c x u = ENNReal.ofReal (x^2 + u^2)`, and terminal cost `Vf x = ENNReal.ofReal (2 * x^2)`,
`φ z = 0` certifies the Bellman inequality for `Vf`, `πOpt _ _ = 0` attains
`rmpcOptValue f c Vf 1 x = ENNReal.ofReal ((3/2) * x^2)` (strictly improving on `Vf 2` at `x = 2`),
and recursive cost decrease holds. -/
theorem rmpc_scalar_witness (x : ℝ) :
    let f : Bool → ℝ → ℝ → ℝ := fun b z u ↦ (if b then (1 / 2 : ℝ) else -1 / 2) * z + u
    let c : ℝ → ℝ → ℝ≥0∞ := fun z u ↦ ENNReal.ofReal (z ^ 2 + u ^ 2)
    let Vf : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (2 * z ^ 2)
    let πOpt : CausalTreePolicy Bool ℝ 1 := fun _ _ ↦ 0
    rmpcWorstCaseCost f c Vf 1 x πOpt = ENNReal.ofReal (3 / 2 * x ^ 2) ∧
      rmpcOptValue f c Vf 1 x = ENNReal.ofReal (3 / 2 * x ^ 2) ∧
      (∀ b : Bool, c x (πOpt ⟨0, zero_lt_one⟩ Fin.elim0) +
          rmpcOptValue f c Vf 1 (f b x (πOpt ⟨0, zero_lt_one⟩ Fin.elim0)) ≤
          rmpcOptValue f c Vf 1 x) ∧
      rmpcOptValue f c Vf 1 2 < Vf 2 := by
  intro f c Vf πOpt
  have hVf : ∀ z : ℝ, c z 0 + (⨆ b : Bool, Vf (f b z 0)) ≤ Vf z := fun z ↦
    add_iSup_le_of_forall fun b ↦ by
      dsimp [c, Vf, f]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith [sq_nonneg z]
  have hcost_piOpt : ∀ (z : ℝ) (w : Fin 1 → Bool),
      rmpcHorizonCost f c Vf 1 z πOpt w = ENNReal.ofReal (3 / 2 * z ^ 2) := fun z w ↦ by
    rw [rmpcHorizonCost_def, Fin.sum_univ_one]
    change c (causalTreeState f z πOpt w 0) _ + Vf (causalTreeState f z πOpt w 1) = _
    rw [causalTreeState_zero, causalTreeState_succ_of_lt _ _ _ _ zero_lt_one, causalTreeState_zero]
    dsimp [πOpt, c, Vf, f]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; cases w 0 <;> simp <;> ring
  have hwc_all : ∀ z : ℝ, rmpcWorstCaseCost f c Vf 1 z πOpt = ENNReal.ofReal (3 / 2 * z ^ 2) :=
    fun z ↦ by rw [rmpcWorstCaseCost_def]; simp_rw [hcost_piOpt z, iSup_const]
  have hopt_all : ∀ z : ℝ, rmpcOptValue f c Vf 1 z = ENNReal.ofReal (3 / 2 * z ^ 2) := fun z ↦ by
    refine le_antisymm (by rw [← hwc_all z, rmpcOptValue_def]; exact iInf_le _ πOpt) ?_
    rw [rmpcOptValue_def]; refine le_iInf fun π ↦ ?_
    let u₀ : ℝ := π ⟨0, zero_lt_one⟩ Fin.elim0
    have hEval : ∀ (b : Bool) (w : Fin 1 → Bool), w 0 = b → rmpcHorizonCost f c Vf 1 z π w =
        ENNReal.ofReal (z ^ 2 + u₀ ^ 2 +
          2 * ((if b then (1 / 2 : ℝ) else -1 / 2) * z + u₀) ^ 2) := by
      intro b w hwb; rw [rmpcHorizonCost_def, Fin.sum_univ_one]
      change c (causalTreeState f z π w 0) (π 0 _) + Vf (causalTreeState f z π w 1) = _
      rw [causalTreeState_zero, causalTreeState_succ_of_lt _ _ _ _ zero_lt_one,
        causalTreeState_zero]
      have hpi : ∀ k (h : Fin k.val → Bool), π k h = u₀ := fun k h ↦ by
        obtain rfl : k = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
        exact congrArg (π _) (Subsingleton.elim _ _)
      simp_rw [hpi]; have hw0 : w ⟨0, zero_lt_one⟩ = b := hwb
      rw [hw0]; dsimp [c, Vf, f]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rcases le_total (z ^ 2 + u₀ ^ 2 + 2 * ((1 / 2 : ℝ) * z + u₀) ^ 2)
        (z ^ 2 + u₀ ^ 2 + 2 * ((-1 / 2 : ℝ) * z + u₀) ^ 2) with hle | hle
    · have hev := hEval false (fun _ ↦ false) rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      refine le_trans (ENNReal.ofReal_le_ofReal (show 3 / 2 * z ^ 2 ≤
          z ^ 2 + u₀ ^ 2 + 2 * (-1 / 2 * z + u₀) ^ 2 by nlinarith [sq_nonneg u₀])) ?_
      rw [← hev, rmpcWorstCaseCost_def]; exact le_iSup _ _
    · have hev := hEval true (fun _ ↦ true) rfl
      simp only [↓reduceIte] at hev
      refine le_trans (ENNReal.ofReal_le_ofReal (show 3 / 2 * z ^ 2 ≤
          z ^ 2 + u₀ ^ 2 + 2 * (1 / 2 * z + u₀) ^ 2 by nlinarith [sq_nonneg u₀])) ?_
      rw [← hev, rmpcWorstCaseCost_def]; exact le_iSup _ _
  exact ⟨hwc_all x, hopt_all x, fun b ↦ rmpcOptValue_recursive_decrease f c Vf (fun _ ↦ 0)
    hVf 0 x πOpt ((hwc_all x).trans (hopt_all x).symm) b, by
    rw [hopt_all 2]; dsimp [Vf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)⟩

end CausalTreeRobustMPC

end Dynamics

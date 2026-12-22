module

public import PaperLib.Optimization.StochasticProgramming.IndependentScenarioTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Separable Multi-Stage Dynamic Programming and Two-Stage Reformulation

Reusable, universe-polymorphic theory of multi-stage stochastic programs with block-separable
recourse over finite independent scenario trees, extending
`PaperLib.Optimization.StochasticProgramming.IndependentScenarioTree` in
`namespace Optimization`.

1. **Block-separable DP structure and policies (`Optimization.BlockSeparableDP`,
   `Optimization.AggPolicy`, `Optimization.aggPolicyState`, `Optimization.parentState`,
   `Optimization.IsNonAdaptivePolicy`)**: multi-stage stochastic program data where past detailed
   decisions do not enter subsequent stages' feasibility or costs, extensive-form aggregate
   policies, state rollouts, and non-adaptivity.
2. **Dynamic programming recursion and reachability (`Optimization.BlockSeparableDP.detRecourse`,
   `Optimization.BlockSeparableDP.dpValueFrom`, `Optimization.BlockSeparableDP.dpStageStep`,
   `Optimization.BlockSeparableDP.multiStageOptVal`,
   `Optimization.BlockSeparableDP.IsReachableState`,
   `Optimization.BlockSeparableDP.IsFeasibleAggPolicy`)**: detailed recourse value function,
   backward Bellman value function, stagewise minimization, state reachability, and aggregate
   policy feasibility.
3. **Two-stage reformulation and stage splitting
   (`Optimization.BlockSeparableDP.twoStageReformObj`,
   `Optimization.BlockSeparableDP.twoStageReformOptVal`,
   `Optimization.BlockSeparableDP.nonAdaptiveOptVal`,
   `Optimization.BlockSeparableDP.dpStageStep_eq_sInf_agg_add_detRecourse`,
   `Optimization.BlockSeparableDP.dpStageStep_split_of_preRealization`,
   `Optimization.BlockSeparableDP.twoStageReformObj_eq_children_sum`,
   `Optimization.BlockSeparableDP.bddBelow_twoStageReformObj`,
   `Optimization.BlockSeparableDP.twoStageReformOptVal_le_eval`,
   `Optimization.BlockSeparableDP.twoStageReformOptVal_le_nonAdaptive`)**: separation of
   detailed recourse, additive stage splitting under strict pre-realization recourse, lower
   boundedness of the reformulation, and upper bounds via feasible and non-adaptive policies.

## Main declarations

- **Model & policies**: `BlockSeparableDP`, `AggPolicy`, `aggPolicyState`, `aggPolicyState_zero`,
  `aggPolicyState_succ`, `parentState`, `parentState_def`, `parentState_append`,
  `IsNonAdaptivePolicy`, `isNonAdaptivePolicy_def`, `isNonAdaptivePolicy_iff`.
- **Recourse & DP**: `BlockSeparableDP.detRecourse`, `BlockSeparableDP.detRecourse_def`,
  `BlockSeparableDP.detRecourse_apply`, `BlockSeparableDP.dpValueFrom`,
  `BlockSeparableDP.dpStageStep`, `BlockSeparableDP.dpStageStep_def`,
  `BlockSeparableDP.dpStageStep_apply`, `BlockSeparableDP.dpValueFrom_top`,
  `BlockSeparableDP.dpValueFrom_lt`, `BlockSeparableDP.multiStageOptVal`,
  `BlockSeparableDP.multiStageOptVal_def`, `BlockSeparableDP.multiStageOptVal_apply`.
- **Reachability & feasibility**: `BlockSeparableDP.IsReachableState`,
  `BlockSeparableDP.isReachableState_zero_iff`, `BlockSeparableDP.isReachableState_succ_iff`,
  `BlockSeparableDP.IsFeasibleAggPolicy`, `BlockSeparableDP.isFeasibleAggPolicy_def`,
  `BlockSeparableDP.isFeasibleAggPolicy_iff`,
  `BlockSeparableDP.isReachableState_of_isFeasibleAggPolicy`.
- **Two-stage reformulation & theorems**: `BlockSeparableDP.twoStageReformObj`,
  `BlockSeparableDP.twoStageReformObj_def`, `BlockSeparableDP.twoStageReformObj_apply`,
  `BlockSeparableDP.twoStageReformOptVal`, `BlockSeparableDP.twoStageReformOptVal_def`,
  `BlockSeparableDP.twoStageReformOptVal_apply`, `BlockSeparableDP.nonAdaptiveOptVal`,
  `BlockSeparableDP.nonAdaptiveOptVal_def`, `BlockSeparableDP.nonAdaptiveOptVal_apply`,
  `BlockSeparableDP.dpStageStep_eq_sInf_agg_add_detRecourse`,
  `BlockSeparableDP.dpStageStep_split_of_preRealization`,
  `BlockSeparableDP.twoStageReformObj_eq_children_sum`,
  `BlockSeparableDP.bddBelow_twoStageReformObj`,
  `BlockSeparableDP.twoStageReformOptVal_le_eval`,
  `BlockSeparableDP.twoStageReformOptVal_le_nonAdaptive`.

## References

* Si Zhang, Paul Mingzheng Tang, Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem with
  Bounded Flexibility and Demand Uncertainty*, arXiv:2505.22124 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Optimization

universe u v₀ v w

/-! ### 1. Block-separable dynamic programming definitions -/

section BlockSeparableDPDefs

/-- A multi-stage stochastic program with block-separable recourse over horizon `H`, stage
realization alphabets `Ξ`, stage-0 decision space `X₀`, aggregate state spaces `Z`, and detailed
recourse decision spaces `Y`. Past detailed decisions do not enter subsequent stages' feasibility
or costs. -/
structure BlockSeparableDP (H : ℕ) (Ξ : Fin H → Type u) (X₀ : Type v₀)
    (Z : Fin (H + 1) → Type v) (Y : Fin H → Type w) where
  /-- Stage probability weights on each realization alphabet `Ξ h`. -/
  pBar : (h : Fin H) → Ξ h → ℝ
  /-- Stage-0 feasible decision set. -/
  S₀ : Set X₀
  /-- Stage-0 deterministic cost function. -/
  c₀ : X₀ → ℝ
  /-- Initial aggregate state extracted from the stage-0 decision. -/
  z₀ : X₀ → Z 0
  /-- Stage-`h` aggregate feasible set depending on scenario node `ω`, `x₀`, and `zPrev`. -/
  aggFeas : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → X₀ → Z h.castSucc → Set (Z h.succ)
  /-- Stage-`h` detailed recourse feasible set depending on `ω`, `x₀`, `zPrev`, and `zCurr`. -/
  detFeas :
    (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → X₀ → Z h.castSucc → Z h.succ → Set (Y h)
  /-- Stage-`h` aggregate decision cost. -/
  aggCost : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → Z h.succ → ℝ
  /-- Stage-`h` detailed recourse cost. -/
  detCost : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → Y h → ℝ

variable {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
variable {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}

/-- An extensive-form aggregate policy specifying an aggregate decision `zPol h ω : Z h.succ` at
every stage `h : Fin H` and depth-`h + 1` scenario node `ω`. -/
abbrev AggPolicy (Ξ : Fin H → Type u) (Z : Fin (H + 1) → Type v) : Type (max u v) :=
  (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → Z h.succ

/-- Aggregate state produced by an initial state `zInit : Z 0` and aggregate policy `zPol` at depth
`k ≤ H` and scenario node `ω`. -/
def aggPolicyState (zInit : Z 0) (zPol : AggPolicy Ξ Z) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → Z ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, _ => zInit
  | k + 1, hk, ω => zPol ⟨k, hk⟩ ω

@[simp, grind =] lemma aggPolicyState_zero (zInit : Z 0) (zPol : AggPolicy Ξ Z)
    (hk : 0 ≤ H) (ω : ScenarioNode Ξ 0 hk) :
    aggPolicyState zInit zPol 0 hk ω = zInit := rfl

@[simp, grind =] lemma aggPolicyState_succ (zInit : Z 0) (zPol : AggPolicy Ξ Z)
    (k : ℕ) (hk : k + 1 ≤ H) (ω : ScenarioNode Ξ (k + 1) hk) :
    aggPolicyState zInit zPol (k + 1) hk ω = zPol ⟨k, hk⟩ ω := rfl

/-- Parent aggregate state entering stage `h` at scenario node `ω` under initial state `zInit` and
aggregate policy `zPol`. -/
def parentState (zInit : Z 0) (zPol : AggPolicy Ξ Z)
    (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) : Z h.castSucc :=
  aggPolicyState zInit zPol h.val (Nat.le_of_lt h.isLt) (scenarioParent ω)

lemma parentState_def (zInit : Z 0) (zPol : AggPolicy Ξ Z)
    (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) :
    parentState zInit zPol h ω =
      aggPolicyState zInit zPol h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) := rfl

@[simp, grind =] lemma parentState_append (zInit : Z 0) (zPol : AggPolicy Ξ Z)
    (h : Fin H) (ωPrev : ScenarioNode Ξ h.val (Nat.le_of_lt h.isLt)) (ξ : Ξ h) :
    parentState zInit zPol h (scenarioAppend (hk := h.isLt) ωPrev ξ) =
      aggPolicyState zInit zPol h.val (Nat.le_of_lt h.isLt) ωPrev := by
  rw [parentState_def, scenarioParent_append]

/-- Non-adaptivity predicate for an aggregate policy: at each stage `h`, the aggregate decision
does not depend on the scenario node `ω`. -/
def IsNonAdaptivePolicy (zPol : AggPolicy Ξ Z) : Prop :=
  ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt), zPol h ω₁ = zPol h ω₂

lemma isNonAdaptivePolicy_def (zPol : AggPolicy Ξ Z) :
    IsNonAdaptivePolicy zPol =
      (∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt), zPol h ω₁ = zPol h ω₂) := rfl

@[simp, grind =] lemma isNonAdaptivePolicy_iff {zPol : AggPolicy Ξ Z} :
    IsNonAdaptivePolicy zPol ↔
      ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt), zPol h ω₁ = zPol h ω₂ := Iff.rfl

/-- Detailed recourse value function at stage `h` and node `ω` given stage-0 decision `x₀`,
previous aggregate state `zPrev`, and current aggregate state `zCurr`. -/
noncomputable def BlockSeparableDP.detRecourse (P : BlockSeparableDP H Ξ X₀ Z Y)
    (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀)
    (zPrev : Z h.castSucc) (zCurr : Z h.succ) : ℝ :=
  sInf (P.detCost h ω '' P.detFeas h ω x₀ zPrev zCurr)

lemma BlockSeparableDP.detRecourse_def (P : BlockSeparableDP H Ξ X₀ Z Y)
    (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀)
    (zPrev : Z h.castSucc) (zCurr : Z h.succ) :
    P.detRecourse h ω x₀ zPrev zCurr =
      sInf (P.detCost h ω '' P.detFeas h ω x₀ zPrev zCurr) := rfl

@[simp, grind =] lemma BlockSeparableDP.detRecourse_apply (P : BlockSeparableDP H Ξ X₀ Z Y)
    (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀)
    (zPrev : Z h.castSucc) (zCurr : Z h.succ) :
    P.detRecourse h ω x₀ zPrev zCurr =
      sInf (P.detCost h ω '' P.detFeas h ω x₀ zPrev zCurr) := rfl

/-- Backward multi-stage dynamic programming value function from depth `k ≤ H` to the horizon `H`,
given node `ω`, stage-0 decision `x₀`, and current aggregate state `zPrev`. -/
noncomputable def BlockSeparableDP.dpValueFrom [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → X₀ → Z ⟨k, Nat.lt_succ_of_le hk⟩ → ℝ
  | k, _hk, ω, x₀, zPrev =>
    if hlt : k < H then
      let h : Fin H := ⟨k, hlt⟩
      ∑ ξ : Ξ h, P.pBar h ξ *
        sInf { v : ℝ |
          ∃ z ∈ P.aggFeas h (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev,
          ∃ y ∈ P.detFeas h (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev z,
            v = P.aggCost h (scenarioAppend (hk := hlt) ω ξ) z +
              P.detCost h (scenarioAppend (hk := hlt) ω ξ) y +
              P.dpValueFrom (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ) x₀ z }
    else
      0
termination_by k => H - k

/-- Stage-`h` dynamic programming minimization at node `ω`, optimizing jointly over aggregate state
`z` and detailed recourse `y`. -/
noncomputable def BlockSeparableDP.dpStageStep [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (h : Fin H)
    (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀) (zPrev : Z h.castSucc) : ℝ :=
  sInf { v : ℝ |
    ∃ z ∈ P.aggFeas h ω x₀ zPrev,
    ∃ y ∈ P.detFeas h ω x₀ zPrev z,
      v = P.aggCost h ω z + P.detCost h ω y + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z }

lemma BlockSeparableDP.dpStageStep_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (h : Fin H)
    (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀) (zPrev : Z h.castSucc) :
    P.dpStageStep h ω x₀ zPrev =
      sInf { v : ℝ |
        ∃ z ∈ P.aggFeas h ω x₀ zPrev,
        ∃ y ∈ P.detFeas h ω x₀ zPrev z,
          v = P.aggCost h ω z + P.detCost h ω y + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z } := rfl

@[simp, grind =] lemma BlockSeparableDP.dpStageStep_apply [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (h : Fin H)
    (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀) (zPrev : Z h.castSucc) :
    P.dpStageStep h ω x₀ zPrev =
      sInf { v : ℝ |
        ∃ z ∈ P.aggFeas h ω x₀ zPrev,
        ∃ y ∈ P.detFeas h ω x₀ zPrev z,
          v = P.aggCost h ω z + P.detCost h ω y + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z } := rfl

/-- Terminal boundary condition: `dpValueFrom` vanishes at depth `H`. -/
@[simp, grind =] theorem BlockSeparableDP.dpValueFrom_top [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (ω : ScenarioNode Ξ H (le_refl H))
    (x₀ : X₀) (zPrev : Z ⟨H, Nat.lt_succ_self H⟩) :
    P.dpValueFrom H (le_refl H) ω x₀ zPrev = 0 := by
  rw [BlockSeparableDP.dpValueFrom]
  simp

/-- Bellman recursion for `dpValueFrom` at any stage `k < H`. -/
theorem BlockSeparableDP.dpValueFrom_lt [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) {k : ℕ} (hlt : k < H)
    (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩) :
    P.dpValueFrom k (Nat.le_of_lt hlt) ω x₀ zPrev =
      ∑ ξ : Ξ ⟨k, hlt⟩, P.pBar ⟨k, hlt⟩ ξ *
        P.dpStageStep ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev := by
  rw [BlockSeparableDP.dpValueFrom]
  simp [hlt, BlockSeparableDP.dpStageStep_apply]

/-- Optimal value of the multi-stage dynamic program. -/
noncomputable def BlockSeparableDP.multiStageOptVal [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) : ℝ :=
  sInf ((fun x₀ ↦ P.c₀ x₀ + P.dpValueFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀)) ''
    P.S₀)

lemma BlockSeparableDP.multiStageOptVal_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.multiStageOptVal =
      sInf ((fun x₀ ↦ P.c₀ x₀ + P.dpValueFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀)) ''
        P.S₀) := rfl

@[simp, grind =] lemma BlockSeparableDP.multiStageOptVal_apply [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.multiStageOptVal =
      sInf ((fun x₀ ↦ P.c₀ x₀ + P.dpValueFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀)) ''
        P.S₀) := rfl

/-- Reachability of an aggregate state `z` at depth `k` and scenario node `ω` from stage-0 decision
`x₀` along aggregate transitions. -/
def BlockSeparableDP.IsReachableState (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → Z ⟨k, Nat.lt_succ_of_le hk⟩ → Prop
  | 0, _, _, z => z = P.z₀ x₀
  | k + 1, hk, ω, z =>
      ∃ zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
        P.IsReachableState x₀ k (Nat.le_of_succ_le hk) (scenarioParent ω) zPrev ∧
        z ∈ P.aggFeas ⟨k, hk⟩ ω x₀ zPrev

@[simp, grind =] lemma BlockSeparableDP.isReachableState_zero_iff (P : BlockSeparableDP H Ξ X₀ Z Y)
    (x₀ : X₀) (hk : 0 ≤ H) (ω : ScenarioNode Ξ 0 hk) (z : Z 0) :
    P.IsReachableState x₀ 0 hk ω z ↔ z = P.z₀ x₀ := Iff.rfl

@[simp, grind =] lemma BlockSeparableDP.isReachableState_succ_iff (P : BlockSeparableDP H Ξ X₀ Z Y)
    (x₀ : X₀) (k : ℕ) (hk : k + 1 ≤ H) (ω : ScenarioNode Ξ (k + 1) hk)
    (z : Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) :
    P.IsReachableState x₀ (k + 1) hk ω z ↔
      ∃ zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩,
        P.IsReachableState x₀ k (Nat.le_of_succ_le hk) (scenarioParent ω) zPrev ∧
        z ∈ P.aggFeas ⟨k, hk⟩ ω x₀ zPrev := Iff.rfl

/-- Feasibility of a stage-0 decision `x₀` paired with an extensive-form aggregate policy `zPol`. -/
def BlockSeparableDP.IsFeasibleAggPolicy (P : BlockSeparableDP H Ξ X₀ Z Y)
    (x₀ : X₀) (zPol : AggPolicy Ξ Z) : Prop :=
  x₀ ∈ P.S₀ ∧
    ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
      zPol h ω ∈ P.aggFeas h ω x₀ (parentState (P.z₀ x₀) zPol h ω)

lemma BlockSeparableDP.isFeasibleAggPolicy_def (P : BlockSeparableDP H Ξ X₀ Z Y)
    (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicy x₀ zPol =
      (x₀ ∈ P.S₀ ∧
        ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
          zPol h ω ∈ P.aggFeas h ω x₀ (parentState (P.z₀ x₀) zPol h ω)) := rfl

@[simp, grind =] lemma BlockSeparableDP.isFeasibleAggPolicy_iff (P : BlockSeparableDP H Ξ X₀ Z Y)
    {x₀ : X₀} {zPol : AggPolicy Ξ Z} :
    P.IsFeasibleAggPolicy x₀ zPol ↔
      x₀ ∈ P.S₀ ∧
        ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
          zPol h ω ∈ P.aggFeas h ω x₀ (parentState (P.z₀ x₀) zPol h ω) := Iff.rfl

/-- Every state visited by a feasible aggregate policy is reachable from `x₀`. -/
theorem BlockSeparableDP.isReachableState_of_isFeasibleAggPolicy (P : BlockSeparableDP H Ξ X₀ Z Y)
    {x₀ : X₀} {zPol : AggPolicy Ξ Z} (hFeas : P.IsFeasibleAggPolicy x₀ zPol) :
    ∀ (k : ℕ) (hk : k ≤ H) (ω : ScenarioNode Ξ k hk),
      P.IsReachableState x₀ k hk ω (aggPolicyState (P.z₀ x₀) zPol k hk ω) := by
  intro k
  induction k with
  | zero =>
    intro hk ω
    simp
  | succ k ih =>
    intro hk ω
    rw [BlockSeparableDP.isReachableState_succ_iff, aggPolicyState_succ]
    refine ⟨aggPolicyState (P.z₀ x₀) zPol k (Nat.le_of_succ_le hk) (scenarioParent ω),
      ih (Nat.le_of_succ_le hk) (scenarioParent ω), ?_⟩
    simpa [parentState_def] using hFeas.2 ⟨k, hk⟩ ω

/-- Two-stage extensive-form reformulation objective evaluated at `(x₀, zPol)`. -/
noncomputable def BlockSeparableDP.twoStageReformObj [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) : ℝ :=
  P.c₀ x₀ + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
    scenarioProb P.pBar ω *
      (P.aggCost h ω (zPol h ω) +
        P.detRecourse h ω x₀ (parentState (P.z₀ x₀) zPol h ω) (zPol h ω))

lemma BlockSeparableDP.twoStageReformObj_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.twoStageReformObj x₀ zPol =
      P.c₀ x₀ + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
        scenarioProb P.pBar ω *
          (P.aggCost h ω (zPol h ω) +
            P.detRecourse h ω x₀ (parentState (P.z₀ x₀) zPol h ω) (zPol h ω)) := rfl

@[simp, grind =] lemma BlockSeparableDP.twoStageReformObj_apply [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.twoStageReformObj x₀ zPol =
      P.c₀ x₀ + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
        scenarioProb P.pBar ω *
          (P.aggCost h ω (zPol h ω) +
            P.detRecourse h ω x₀ (parentState (P.z₀ x₀) zPol h ω) (zPol h ω)) := rfl

/-- Optimal value of the two-stage extensive-form reformulation over feasible aggregate policies. -/
noncomputable def BlockSeparableDP.twoStageReformOptVal [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) : ℝ :=
  sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ v = P.twoStageReformObj x₀ zPol }

lemma BlockSeparableDP.twoStageReformOptVal_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.twoStageReformOptVal =
      sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
        v = P.twoStageReformObj x₀ zPol } := rfl

@[simp, grind =] lemma BlockSeparableDP.twoStageReformOptVal_apply [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.twoStageReformOptVal =
      sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
        v = P.twoStageReformObj x₀ zPol } := rfl

/-- Optimal value obtained by restricting aggregate policies to be non-adaptive across scenario
nodes at every stage. -/
noncomputable def BlockSeparableDP.nonAdaptiveOptVal [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) : ℝ :=
  sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ IsNonAdaptivePolicy zPol ∧
    v = P.twoStageReformObj x₀ zPol }

lemma BlockSeparableDP.nonAdaptiveOptVal_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.nonAdaptiveOptVal =
      sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ IsNonAdaptivePolicy zPol ∧
        v = P.twoStageReformObj x₀ zPol } := rfl

@[simp, grind =] lemma BlockSeparableDP.nonAdaptiveOptVal_apply [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    P.nonAdaptiveOptVal =
      sInf { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ IsNonAdaptivePolicy zPol ∧
        v = P.twoStageReformObj x₀ zPol } := rfl

end BlockSeparableDPDefs

/-! ### 2. Stage splitting and reformulation bounding theorems -/

section BlockSeparableDPTheorems

variable {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
variable {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}

private lemma sInf_nested_add {α β : Type*} {A : Set α} {D : α → Set β} {f : α → ℝ}
    {g : β → ℝ} (hDne : ∀ a ∈ A, (D a).Nonempty) (hDbdd : ∀ a ∈ A, BddBelow (g '' D a))
    (hOuterBdd : BddBelow ((fun a ↦ f a + sInf (g '' D a)) '' A)) :
    sInf { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g b } =
      sInf ((fun a ↦ f a + sInf (g '' D a)) '' A) := by
  by_cases hAne : A.Nonempty
  · have hSbdd : BddBelow { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g b } := by
      obtain ⟨m, hm⟩ := hOuterBdd
      refine ⟨m, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have h1 : m ≤ f a + sInf (g '' D a) := hm ⟨a, ha, rfl⟩
      have h2 : sInf (g '' D a) ≤ g b := csInf_le (hDbdd a ha) ⟨b, hb, rfl⟩
      linarith
    have hSne : { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g b }.Nonempty := by
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hDne a ha
      exact ⟨f a + g b, a, ha, b, hb, rfl⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf (hAne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [← sub_le_iff_le_add']
      refine le_csInf ((hDne a ha).image g) ?_
      rintro _ ⟨b, hb, rfl⟩
      have hle : sInf { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g b } ≤ f a + g b :=
        csInf_le hSbdd ⟨a, ha, b, hb, rfl⟩
      linarith
    · refine le_csInf hSne ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have h1 : sInf ((fun a ↦ f a + sInf (g '' D a)) '' A) ≤ f a + sInf (g '' D a) :=
        csInf_le hOuterBdd ⟨a, ha, rfl⟩
      have h2 : sInf (g '' D a) ≤ g b := csInf_le (hDbdd a ha) ⟨b, hb, rfl⟩
      linarith
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    subst hAempty
    simp

private lemma sInf_image_add_const {α : Type*} {A : Set α} (f : α → ℝ) (c : ℝ)
    (hAne : A.Nonempty) (hBdd : BddBelow (f '' A)) :
    sInf ((fun a ↦ f a + c) '' A) = sInf (f '' A) + c := by
  have hBddC : BddBelow ((fun a ↦ f a + c) '' A) := by
    obtain ⟨m, hm⟩ := hBdd
    exact ⟨m + c, by rintro _ ⟨a, ha, rfl⟩; linarith [hm ⟨a, ha, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hAne.image f) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [csInf_le hBddC ⟨a, ha, rfl⟩]
  · refine le_csInf (hAne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    linarith [csInf_le hBdd ⟨a, ha, rfl⟩]

/-- Inner minimization identity: under nonempty bounded-below detailed subproblems, the joint
stage-`h` DP minimization separates out the detailed recourse value function `detRecourse`. -/
theorem BlockSeparableDP.dpStageStep_eq_sInf_agg_add_detRecourse [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (h : Fin H)
    (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀) (zPrev : Z h.castSucc)
    (hDetNe : ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hDetBdd : ∀ z ∈ P.aggFeas h ω x₀ zPrev,
      BddBelow (P.detCost h ω '' P.detFeas h ω x₀ zPrev z))
    (hOuterBdd : BddBelow ((fun z ↦ P.aggCost h ω z + P.detRecourse h ω x₀ zPrev z +
      P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) '' P.aggFeas h ω x₀ zPrev)) :
    P.dpStageStep h ω x₀ zPrev =
      sInf ((fun z ↦ P.aggCost h ω z + P.detRecourse h ω x₀ zPrev z +
        P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) '' P.aggFeas h ω x₀ zPrev) := by
  have hSetEq :
      { v : ℝ |
        ∃ z ∈ P.aggFeas h ω x₀ zPrev,
        ∃ y ∈ P.detFeas h ω x₀ zPrev z,
          v = P.aggCost h ω z + P.detCost h ω y + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z } =
      { v : ℝ |
        ∃ z ∈ P.aggFeas h ω x₀ zPrev,
        ∃ y ∈ P.detFeas h ω x₀ zPrev z,
          v = (P.aggCost h ω z + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) + P.detCost h ω y } := by
    ext v
    constructor <;> (rintro ⟨z, hz, y, hy, rfl⟩; exact ⟨z, hz, y, hy, by ring⟩)
  have hImgEq :
      (fun z ↦ (P.aggCost h ω z + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) +
        sInf (P.detCost h ω '' P.detFeas h ω x₀ zPrev z)) '' P.aggFeas h ω x₀ zPrev =
      (fun z ↦ P.aggCost h ω z + P.detRecourse h ω x₀ zPrev z +
        P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) '' P.aggFeas h ω x₀ zPrev := by
    ext v
    simp only [Set.mem_image, BlockSeparableDP.detRecourse_apply]
    constructor <;> (rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by ring⟩)
  rw [BlockSeparableDP.dpStageStep_apply, hSetEq, ← hImgEq]
  exact sInf_nested_add hDetNe hDetBdd (hImgEq.symm ▸ hOuterBdd)

/-- Additive stage splitting under strict pre-realization (block-diagonal) recourse: when
`detFeas h ω x₀ zPrev z` does not depend on `z`, the stage-`h` DP minimization splits additively
into the aggregate minimization plus `detRecourse`. -/
theorem BlockSeparableDP.dpStageStep_split_of_preRealization [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (h : Fin H)
    (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀) (zPrev : Z h.castSucc) (zRef : Z h.succ)
    (hAggNe : (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hIndep : ∀ z ∈ P.aggFeas h ω x₀ zPrev,
      P.detFeas h ω x₀ zPrev z = P.detFeas h ω x₀ zPrev zRef)
    (hDetNe : (P.detFeas h ω x₀ zPrev zRef).Nonempty)
    (hDetBdd : BddBelow (P.detCost h ω '' P.detFeas h ω x₀ zPrev zRef))
    (hAggBdd : BddBelow ((fun z ↦ P.aggCost h ω z + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) ''
      P.aggFeas h ω x₀ zPrev)) :
    P.dpStageStep h ω x₀ zPrev =
      sInf ((fun z ↦ P.aggCost h ω z + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) ''
        P.aggFeas h ω x₀ zPrev) + P.detRecourse h ω x₀ zPrev zRef := by
  have hRecEq : ∀ z ∈ P.aggFeas h ω x₀ zPrev,
      P.detRecourse h ω x₀ zPrev z = P.detRecourse h ω x₀ zPrev zRef := by
    intro z hz
    rw [BlockSeparableDP.detRecourse_apply, BlockSeparableDP.detRecourse_apply, hIndep z hz]
  have hImgEq :
      (fun z ↦ P.aggCost h ω z + P.detRecourse h ω x₀ zPrev z +
        P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) '' P.aggFeas h ω x₀ zPrev =
      (fun z ↦ (P.aggCost h ω z + P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) +
        P.detRecourse h ω x₀ zPrev zRef) '' P.aggFeas h ω x₀ zPrev := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [hRecEq z hz]; ring⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [hRecEq z hz]; ring⟩
  have hOuterBdd : BddBelow ((fun z ↦ P.aggCost h ω z + P.detRecourse h ω x₀ zPrev z +
      P.dpValueFrom (h.val + 1) h.isLt ω x₀ z) '' P.aggFeas h ω x₀ zPrev) := by
    rw [hImgEq]
    obtain ⟨m, hm⟩ := hAggBdd
    refine ⟨m + P.detRecourse h ω x₀ zPrev zRef, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    linarith [hm ⟨z, hz, rfl⟩]
  rw [P.dpStageStep_eq_sInf_agg_add_detRecourse h ω x₀ zPrev
      (fun z hz ↦ (hIndep z hz).symm ▸ hDetNe)
      (fun z hz ↦ (hIndep z hz).symm ▸ hDetBdd) hOuterBdd, hImgEq]
  exact sInf_image_add_const _ _ hAggNe hAggBdd

/-- Rewrites the two-stage reformulation objective by decomposing each stage sum over parent nodes
and child realizations. -/
theorem BlockSeparableDP.twoStageReformObj_eq_children_sum [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.twoStageReformObj x₀ zPol =
      P.c₀ x₀ + ∑ h : Fin H,
        ∑ ωPrev : ScenarioNode Ξ h.val (Nat.le_of_lt h.isLt),
          ∑ ξ : Ξ h,
            scenarioProb P.pBar (scenarioAppend (hk := h.isLt) ωPrev ξ) *
              (P.aggCost h (scenarioAppend (hk := h.isLt) ωPrev ξ)
                  (zPol h (scenarioAppend (hk := h.isLt) ωPrev ξ)) +
                P.detRecourse h (scenarioAppend (hk := h.isLt) ωPrev ξ) x₀
                  (aggPolicyState (P.z₀ x₀) zPol h.val (Nat.le_of_lt h.isLt) ωPrev)
                  (zPol h (scenarioAppend (hk := h.isLt) ωPrev ξ))) := by
  rw [BlockSeparableDP.twoStageReformObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sum_scenarioNode_succ]
  refine Finset.sum_congr rfl fun ωPrev _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [parentState_append]

/-- Lower boundedness of the two-stage reformulation objective over all feasible aggregate policies
from uniform stagewise lower bounds on reachable states. -/
theorem BlockSeparableDP.bddBelow_twoStageReformObj [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
        ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hC₀Bdd : BddBelow (P.c₀ '' P.S₀))
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
      ∃ m : ℝ, ∀ x₀ ∈ P.S₀, ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
        ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
      ∃ m : ℝ, ∀ x₀ ∈ P.S₀, ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
        ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y) :
    BddBelow { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
      v = P.twoStageReformObj x₀ zPol } := by
  classical
  obtain ⟨m₀, hm₀⟩ := hC₀Bdd
  let mAgg : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → ℝ :=
    fun h ω ↦ Classical.choose (hAggBdd h ω)
  let mDet : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → ℝ :=
    fun h ω ↦ Classical.choose (hDetBdd h ω)
  refine ⟨m₀ + ∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
    scenarioProb P.pBar ω * (mAgg h ω + mDet h ω), ?_⟩
  rintro _ ⟨x₀, zPol, hFeas, rfl⟩
  rw [BlockSeparableDP.twoStageReformObj_apply]
  refine add_le_add (hm₀ ⟨x₀, hFeas.1, rfl⟩) ?_
  refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun ω _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (scenarioProb_nonneg (fun j ↦ (hp j).nonneg) ω)
  have hReach : P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω)
      (parentState (P.z₀ x₀) zPol h ω) :=
    P.isReachableState_of_isFeasibleAggPolicy hFeas h.val (Nat.le_of_lt h.isLt) (scenarioParent ω)
  have hzMem : zPol h ω ∈ P.aggFeas h ω x₀ (parentState (P.z₀ x₀) zPol h ω) := hFeas.2 h ω
  have h1 : mAgg h ω ≤ P.aggCost h ω (zPol h ω) :=
    Classical.choose_spec (hAggBdd h ω) x₀ hFeas.1 _ hReach _ hzMem
  have h2 : mDet h ω ≤ P.detRecourse h ω x₀ (parentState (P.z₀ x₀) zPol h ω) (zPol h ω) := by
    rw [BlockSeparableDP.detRecourse_apply]
    refine le_csInf ((hDetNe h ω x₀ hFeas.1 _ hReach _ hzMem).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Classical.choose_spec (hDetBdd h ω) x₀ hFeas.1 _ hReach _ hzMem y hy
  linarith

/-- Any single feasible aggregate policy provides an upper bound on `twoStageReformOptVal`. -/
theorem BlockSeparableDP.twoStageReformOptVal_le_eval [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) {x₀ : X₀} {zPol : AggPolicy Ξ Z}
    (hBdd : BddBelow { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
      v = P.twoStageReformObj x₀ zPol })
    (hFeas : P.IsFeasibleAggPolicy x₀ zPol) :
    P.twoStageReformOptVal ≤ P.twoStageReformObj x₀ zPol :=
  csInf_le hBdd ⟨x₀, zPol, hFeas, rfl⟩

/-- Restricting to non-adaptive aggregate policies yields an upper bound on `twoStageReformOptVal`.
-/
theorem BlockSeparableDP.twoStageReformOptVal_le_nonAdaptive [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hNe : ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ IsNonAdaptivePolicy zPol)
    (hBdd : BddBelow { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
      v = P.twoStageReformObj x₀ zPol }) :
    P.twoStageReformOptVal ≤ P.nonAdaptiveOptVal := by
  obtain ⟨x₀, zPol, hFeas, hNA⟩ := hNe
  refine csInf_le_csInf hBdd ⟨P.twoStageReformObj x₀ zPol, x₀, zPol, hFeas, hNA, rfl⟩ ?_
  rintro v ⟨x₀', zPol', hFeas', _, rfl⟩
  exact ⟨x₀', zPol', hFeas', rfl⟩

end BlockSeparableDPTheorems

end Optimization

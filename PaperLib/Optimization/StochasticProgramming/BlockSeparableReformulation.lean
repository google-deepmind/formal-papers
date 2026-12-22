module

public import PaperLib.Optimization.StochasticProgramming.BlockSeparableDP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of Multi-Stage Block-Separable DP and Two-Stage Reformulation

Reusable, universe-polymorphic theory establishing the exact equivalence between backward
multi-stage dynamic programming (`Optimization.BlockSeparableDP.multiStageOptVal`) and the
extensive-form two-stage block-separable reformulation
(`Optimization.BlockSeparableDP.twoStageReformOptVal`) over finite independent scenario trees,
extending `PaperLib.Optimization.StochasticProgramming.BlockSeparableDP` in
`namespace Optimization`.

1. **Suffix feasibility & expected cost**: `Optimization.BlockSeparableDP.IsFeasibleAggPolicyFrom`,
   `Optimization.BlockSeparableDP.isFeasibleAggPolicyFrom_zero_iff`,
   `Optimization.BlockSeparableDP.subPolicyCost`, and
   `Optimization.BlockSeparableDP.subPolicyCost_zero`.
2. **Infimum interchange & DP equivalence**: `Optimization.sum_mul_sInf_eq_sInf_sum`,
   `Optimization.BlockSeparableDP.dpValueFrom_eq_sInf_subPolicyCost`, and
   `Optimization.BlockSeparableDP.multiStageOptVal_eq_twoStageReformOptVal`.
3. **Non-adaptive bounds & pre-realization splitting**:
   `Optimization.BlockSeparableDP.multiStageOptVal_le_nonAdaptive`,
   `Optimization.BlockSeparableDP.dpValueFrom_split_of_preRealization`,
   `Optimization.BlockSeparableDP.twoStageReformOptVal_eq_nonAdaptive_of_preRealization`, and
   `Optimization.BlockSeparableDP.multiStageOptVal_eq_nonAdaptive_of_preRealization`.
4. **Concrete witness**: `Optimization.exists_twoStage_blockSeparableDP_witness` (2-stage,
   2-realization instance with non-uniform positive weights and strict adaptivity gap).

## Source correspondence

Corresponds to `BlockSeparableReformulation.tex`. Standard Lean axioms only.

## References

* Si Zhang, Paul Mingzheng Tang, Hoong Chuin Lau, *A Nurse Staffing and Scheduling Problem with
  Bounded Flexibility and Demand Uncertainty*, arXiv:2505.22124 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

universe u v₀ v w

/-! ### 1. Suffix feasibility and conditional expected policy cost -/

section SuffixPolicy

variable {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
variable {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}

/-- Suffix feasibility of an extensive-form aggregate policy `zPol` from depth `k ≤ H` and
scenario node `ω` starting at aggregate state `zPrev`. -/
def BlockSeparableDP.IsFeasibleAggPolicyFrom (P : BlockSeparableDP H Ξ X₀ Z Y) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → X₀ →
      Z ⟨k, Nat.lt_succ_of_le hk⟩ → AggPolicy Ξ Z → Prop
  | k, _hk, ω, x₀, zPrev, zPol =>
    if hlt : k < H then
      let h : Fin H := ⟨k, hlt⟩
      ∀ ξ : Ξ h,
        let ω' := scenarioAppend (hk := hlt) ω ξ
        zPol h ω' ∈ P.aggFeas h ω' x₀ zPrev ∧
          P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ (zPol h ω') zPol
    else True
termination_by k => H - k

/-- Unfolding identity for `BlockSeparableDP.IsFeasibleAggPolicyFrom`. -/
lemma BlockSeparableDP.isFeasibleAggPolicyFrom_def (P : BlockSeparableDP H Ξ X₀ Z Y)
    (k : ℕ) (hk : k ≤ H) (ω : ScenarioNode Ξ k hk) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicyFrom k hk ω x₀ zPrev zPol =
      (if hlt : k < H then
        let h : Fin H := ⟨k, hlt⟩
        ∀ ξ : Ξ h,
          let ω' := scenarioAppend (hk := hlt) ω ξ
          zPol h ω' ∈ P.aggFeas h ω' x₀ zPrev ∧
            P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ (zPol h ω') zPol
      else True) := by
  rw [BlockSeparableDP.IsFeasibleAggPolicyFrom]

/-- At the horizon `k = H`, suffix feasibility holds vacuously. -/
@[simp] theorem BlockSeparableDP.isFeasibleAggPolicyFrom_top
    (P : BlockSeparableDP H Ξ X₀ Z Y) (ω : ScenarioNode Ξ H (le_refl H))
    (x₀ : X₀) (zPrev : Z ⟨H, Nat.lt_succ_self H⟩) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicyFrom H (le_refl H) ω x₀ zPrev zPol := by
  rw [BlockSeparableDP.IsFeasibleAggPolicyFrom]; simp

/-- Equivalence form of the terminal boundary condition for `IsFeasibleAggPolicyFrom`. -/
theorem BlockSeparableDP.isFeasibleAggPolicyFrom_top_iff
    (P : BlockSeparableDP H Ξ X₀ Z Y) (ω : ScenarioNode Ξ H (le_refl H))
    (x₀ : X₀) (zPrev : Z ⟨H, Nat.lt_succ_self H⟩) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicyFrom H (le_refl H) ω x₀ zPrev zPol ↔ True :=
  iff_true_intro (P.isFeasibleAggPolicyFrom_top ω x₀ zPrev zPol)

/-- One-step recursive characterization of `IsFeasibleAggPolicyFrom` for `k < H`. -/
theorem BlockSeparableDP.isFeasibleAggPolicyFrom_lt
    (P : BlockSeparableDP H Ξ X₀ Z Y) {k : ℕ} (hlt : k < H)
    (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicyFrom k (Nat.le_of_lt hlt) ω x₀ zPrev zPol ↔
      ∀ ξ : Ξ ⟨k, hlt⟩,
        zPol ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) ∈
          P.aggFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev ∧
        P.IsFeasibleAggPolicyFrom (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ) x₀
          (zPol ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ)) zPol := by
  rw [BlockSeparableDP.IsFeasibleAggPolicyFrom]; simp [hlt]

/-- Conditional expected future aggregate and detailed recourse cost of `zPol` from depth `k ≤ H`
and scenario node `ω` starting at aggregate state `zPrev`. -/
noncomputable def BlockSeparableDP.subPolicyCost [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → X₀ →
      Z ⟨k, Nat.lt_succ_of_le hk⟩ → AggPolicy Ξ Z → ℝ
  | k, _hk, ω, x₀, zPrev, zPol =>
    if hlt : k < H then
      let h : Fin H := ⟨k, hlt⟩
      ∑ ξ : Ξ h, let ω' := scenarioAppend (hk := hlt) ω ξ
        P.pBar h ξ * (P.aggCost h ω' (zPol h ω') + P.detRecourse h ω' x₀ zPrev (zPol h ω') +
          P.subPolicyCost (k + 1) hlt ω' x₀ (zPol h ω') zPol)
    else 0
termination_by k => H - k

/-- Unfolding identity for `BlockSeparableDP.subPolicyCost`. -/
lemma BlockSeparableDP.subPolicyCost_def [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (k : ℕ) (hk : k ≤ H)
    (ω : ScenarioNode Ξ k hk) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩) (zPol : AggPolicy Ξ Z) :
    P.subPolicyCost k hk ω x₀ zPrev zPol =
      (if hlt : k < H then
        let h : Fin H := ⟨k, hlt⟩
        ∑ ξ : Ξ h, let ω' := scenarioAppend (hk := hlt) ω ξ
          P.pBar h ξ * (P.aggCost h ω' (zPol h ω') + P.detRecourse h ω' x₀ zPrev (zPol h ω') +
            P.subPolicyCost (k + 1) hlt ω' x₀ (zPol h ω') zPol)
      else 0) := by
  rw [BlockSeparableDP.subPolicyCost]

/-- Terminal boundary condition: `subPolicyCost` vanishes at depth `H`. -/
@[simp, grind =] theorem BlockSeparableDP.subPolicyCost_top [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (ω : ScenarioNode Ξ H (le_refl H))
    (x₀ : X₀) (zPrev : Z ⟨H, Nat.lt_succ_self H⟩) (zPol : AggPolicy Ξ Z) :
    P.subPolicyCost H (le_refl H) ω x₀ zPrev zPol = 0 := by
  rw [BlockSeparableDP.subPolicyCost]; simp

/-- One-step Bellman expectation recursion for `subPolicyCost` at any stage `k < H`. -/
theorem BlockSeparableDP.subPolicyCost_lt [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) {k : ℕ} (hlt : k < H)
    (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩) (zPol : AggPolicy Ξ Z) :
    P.subPolicyCost k (Nat.le_of_lt hlt) ω x₀ zPrev zPol =
      ∑ ξ : Ξ ⟨k, hlt⟩, let ω' := scenarioAppend (hk := hlt) ω ξ
        P.pBar ⟨k, hlt⟩ ξ * (P.aggCost ⟨k, hlt⟩ ω' (zPol ⟨k, hlt⟩ ω') +
          P.detRecourse ⟨k, hlt⟩ ω' x₀ zPrev (zPol ⟨k, hlt⟩ ω') +
          P.subPolicyCost (k + 1) hlt ω' x₀ (zPol ⟨k, hlt⟩ ω') zPol) := by
  rw [BlockSeparableDP.subPolicyCost]; simp [hlt]

private def NodeExtends {H : ℕ} {Ξ : Fin H → Type u} {k m : ℕ} (hkm : k ≤ m)
    (hk : k ≤ H) (hm : m ≤ H) (ω : ScenarioNode Ξ k hk) (η : ScenarioNode Ξ m hm) : Prop :=
  ∀ i : Fin k, η ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩ = ω i

private lemma nodeExtends_refl {H : ℕ} {Ξ : Fin H → Type u} {k : ℕ} (hk : k ≤ H)
    (ω : ScenarioNode Ξ k hk) : NodeExtends (le_refl k) hk hk ω ω := fun _ ↦ rfl

private lemma nodeExtends_append_right {H : ℕ} {Ξ : Fin H → Type u} {k m : ℕ} {hkm : k ≤ m}
    (hk : k ≤ H) (hlt : m < H) {ω : ScenarioNode Ξ k hk} {η : ScenarioNode Ξ m (Nat.le_of_lt hlt)}
    (hExt : NodeExtends hkm hk (Nat.le_of_lt hlt) ω η) (ζ : Ξ ⟨m, hlt⟩) :
    NodeExtends (Nat.le_succ_of_le hkm) hk hlt ω (scenarioAppend (hk := hlt) η ζ) :=
  fun i ↦ (scenarioAppend_castSucc η ζ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkm⟩).trans (hExt i)

private lemma isFeasibleAggPolicyFrom_policyState_aux {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}
    (P : BlockSeparableDP H Ξ X₀ Z Y) (zInit : Z 0) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    ∀ (m k : ℕ) (hk : k ≤ H), H - k = m → ∀ (ω : ScenarioNode Ξ k hk),
      P.IsFeasibleAggPolicyFrom k hk ω x₀ (aggPolicyState zInit zPol k hk ω) zPol ↔
        ∀ (h : Fin H) (hle : k ≤ h.val) (ω' : ScenarioNode Ξ (h.val + 1) h.isLt),
          NodeExtends (Nat.le_trans hle (Nat.le_succ h.val)) hk h.isLt ω ω' →
          zPol h ω' ∈ P.aggFeas h ω' x₀ (parentState zInit zPol h ω')
  | 0, k, hk, hm, ω => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    simp only [BlockSeparableDP.isFeasibleAggPolicyFrom_top, true_iff]
    intro h hle; omega
  | m + 1, k, hk, hm, ω => by
    have hlt : k < H := by omega
    have hm' : H - (k + 1) = m := by omega
    let h₀ : Fin H := ⟨k, hlt⟩
    rw [BlockSeparableDP.isFeasibleAggPolicyFrom_lt (hlt := hlt)]
    constructor
    · intro hStep h hle ω' hExt
      rcases eq_or_lt_of_le hle with hkEq | hkLt
      · have hh : h = h₀ := Fin.ext hkEq.symm
        subst hh
        have hPar : scenarioParent ω' = ω :=
          funext fun i ↦ (scenarioParent_apply ω' i).trans (hExt i)
        have hEqω : scenarioAppend (hk := hlt) ω (scenarioLast ω') = ω' := by
          rw [← hPar, scenarioAppend_parent_last]
        have h1 := (hStep (scenarioLast ω')).1
        rw [hEqω] at h1
        rwa [parentState_def, hPar]
      · have hle' : k + 1 ≤ h.val := hkLt
        have hkLtH : k < h.val + 1 := Nat.lt_succ_of_le (Nat.le_of_succ_le hle')
        let ωξ := scenarioAppend (hk := hlt) ω (ω' ⟨k, hkLtH⟩)
        have hRec := (hStep (ω' ⟨k, hkLtH⟩)).2
        rw [← aggPolicyState_succ zInit zPol k hlt ωξ] at hRec
        refine (isFeasibleAggPolicyFrom_policyState_aux P zInit x₀ zPol m (k + 1) hlt hm'
          ωξ).mp hRec h hle' ω' fun i ↦ ?_
        induction i using Fin.lastCases with
        | last => dsimp only [ωξ]; rw [scenarioAppend_last]; rfl
        | cast j => dsimp only [ωξ]; rw [scenarioAppend_castSucc]; exact hExt j
    · intro hAll ξ
      let ωξ := scenarioAppend (hk := hlt) ω ξ
      refine ⟨?_, ?_⟩
      · have h1 := hAll h₀ le_rfl ωξ (nodeExtends_append_right hk hlt (nodeExtends_refl hk ω) ξ)
        rwa [parentState_append] at h1
      · rw [← aggPolicyState_succ zInit zPol k hlt ωξ]
        refine (isFeasibleAggPolicyFrom_policyState_aux P zInit x₀ zPol m (k + 1) hlt hm'
          ωξ).mpr fun h hle' ω' hExt' ↦ ?_
        exact hAll h (Nat.le_of_succ_le hle') ω' fun i ↦
          (scenarioAppend_castSucc ω ξ i) ▸ hExt' i.castSucc

/-- Equivalence between full aggregate policy feasibility (`IsFeasibleAggPolicy`) and stage-0
feasibility paired with suffix feasibility from the root (`IsFeasibleAggPolicyFrom 0`). -/
theorem BlockSeparableDP.isFeasibleAggPolicy_iff_isFeasibleAggPolicyFrom_zero
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.IsFeasibleAggPolicy x₀ zPol ↔
      x₀ ∈ P.S₀ ∧ P.IsFeasibleAggPolicyFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀
        (P.z₀ x₀) zPol := by
  rw [BlockSeparableDP.isFeasibleAggPolicy_iff]
  refine and_congr_right fun _ ↦ ?_
  have hAux := isFeasibleAggPolicyFrom_policyState_aux P (P.z₀ x₀) x₀ zPol H 0
    (Nat.zero_le H) (Nat.sub_zero H) (scenarioRoot Ξ)
  rw [aggPolicyState_zero] at hAux
  rw [hAux]
  exact ⟨fun hAll h _ ω' _ ↦ hAll h ω',
    fun hAll h ω' ↦ hAll h (Nat.zero_le h.val) ω' (fun i ↦ Fin.elim0 i)⟩

/-- At `k = 0`, `x₀ ∈ P.S₀` conjoined with suffix feasibility from `scenarioRoot Ξ` and
`P.z₀ x₀` is equivalent to `P.IsFeasibleAggPolicy x₀ zPol`. -/
theorem BlockSeparableDP.isFeasibleAggPolicyFrom_zero_iff
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    (x₀ ∈ P.S₀ ∧
      P.IsFeasibleAggPolicyFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) zPol) ↔
      P.IsFeasibleAggPolicy x₀ zPol :=
  (P.isFeasibleAggPolicy_iff_isFeasibleAggPolicyFrom_zero x₀ zPol).symm

private lemma sum_tail_split {H k : ℕ} (hlt : k < H) (f : Fin H → ℝ) :
    f ⟨k, hlt⟩ + ∑ h : Fin H, (if k + 1 ≤ h.val then f h else 0) =
      ∑ h : Fin H, (if k ≤ h.val then f h else 0) := by
  let h₀ : Fin H := ⟨k, hlt⟩
  symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)]
  simp only [h₀, le_refl, ↓reduceIte]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun h ↦ if k + 1 ≤ h.val then f h else 0)
    (Finset.mem_univ h₀)]
  simp only [h₀, Nat.not_succ_le_self, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun h hh ↦ by
    have hNe : h.val ≠ k := fun e ↦ Finset.ne_of_mem_erase hh (Fin.ext e)
    simp only [show k ≤ h.val ↔ k + 1 ≤ h.val by omega]

private lemma weighted_tree_cost_sum {H : ℕ} {Ξ : Fin H → Type u} [∀ h, Fintype (Ξ h)]
    (pBar : (h : Fin H) → Ξ h → ℝ) (g : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → ℝ)
    (S : (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → ℝ)
    (hTop : ∀ ω, S H (le_refl H) ω = 0)
    (hStep : ∀ {k : ℕ} (hlt : k < H) (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)),
      S k (Nat.le_of_lt hlt) ω = ∑ ξ : Ξ ⟨k, hlt⟩, pBar ⟨k, hlt⟩ ξ *
        (g ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) +
          S (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ))) :
    ∀ (m k : ℕ) (hk : k ≤ H), H - k = m →
      (∑ ω : ScenarioNode Ξ k hk, scenarioProb pBar ω * S k hk ω) =
      ∑ h : Fin H, if k ≤ h.val then
        ∑ ω' : ScenarioNode Ξ (h.val + 1) h.isLt, scenarioProb pBar ω' * g h ω'
      else 0
  | 0, k, hk, hm => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    simp only [hTop, mul_zero, Finset.sum_const_zero]
    symm; exact Finset.sum_eq_zero fun h _ ↦ by split_ifs <;> [omega; rfl]
  | m + 1, k, hk, hm => by
    have hlt : k < H := by omega
    have hm' : H - (k + 1) = m := by omega
    let h₀ : Fin H := ⟨k, hlt⟩
    have h1 :
        (∑ ω : ScenarioNode Ξ k hk, scenarioProb pBar ω * S k hk ω) =
        ∑ ω' : ScenarioNode Ξ (k + 1) hlt, scenarioProb pBar ω' *
          (g h₀ ω' + S (k + 1) hlt ω') := by
      rw [sum_scenarioNode_succ (hk := hlt)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [hStep hlt ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ ↦ by rw [scenarioProb_append]; ring
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    rw [h1, weighted_tree_cost_sum pBar g S hTop hStep m (k + 1) hlt hm']
    exact sum_tail_split hlt
      (fun h : Fin H ↦ ∑ ω' : ScenarioNode Ξ (h.val + 1) h.isLt, scenarioProb pBar ω' * g h ω')

/-- Stage-0 identity: adding `P.c₀ x₀` to the expected suffix policy cost from the root
recovers the extensive-form two-stage reformulation objective `P.twoStageReformObj x₀ zPol`. -/
theorem BlockSeparableDP.subPolicyCost_zero [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) (zPol : AggPolicy Ξ Z) :
    P.c₀ x₀ + P.subPolicyCost 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) zPol =
      P.twoStageReformObj x₀ zPol := by
  rw [BlockSeparableDP.twoStageReformObj_apply]
  congr 1
  let g : (h : Fin H) → ScenarioNode Ξ (h.val + 1) h.isLt → ℝ := fun h ω' ↦
    P.aggCost h ω' (zPol h ω') + P.detRecourse h ω' x₀ (parentState (P.z₀ x₀) zPol h ω') (zPol h ω')
  let S : (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → ℝ := fun k hk ω ↦
    P.subPolicyCost k hk ω x₀ (aggPolicyState (P.z₀ x₀) zPol k hk ω) zPol
  have hAux := weighted_tree_cost_sum P.pBar g S (fun ω ↦ P.subPolicyCost_top ω x₀ _ zPol)
    (fun {k} hlt ω ↦ by
      dsimp only [S, g]; rw [BlockSeparableDP.subPolicyCost_lt (hlt := hlt)]
      exact Finset.sum_congr rfl fun ξ _ ↦ by rw [parentState_append, aggPolicyState_succ])
    H 0 (Nat.zero_le H) (Nat.sub_zero H)
  rw [Fintype.sum_eq_single (scenarioRoot Ξ) fun ω hne ↦ absurd (scenarioRoot_eq_of_zero ω) hne,
    scenarioProb_zero, one_mul] at hAux
  dsimp only [S, g] at hAux
  rw [aggPolicyState_zero] at hAux
  rw [hAux]
  exact Finset.sum_congr rfl fun h _ ↦ by simp [Nat.zero_le h.val]

end SuffixPolicy

/-! ### 2. Finite-sum infimum interchange and DP-to-reformulation equivalence -/

section Equivalence

variable {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
variable {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}

/-- Interchange of a nonnegative finite weighted sum with infima over dependent choice families:
`∑ i, p i * sInf (g i '' S i) = sInf { v | ∃ f, (∀ i, f i ∈ S i) ∧ v = ∑ i, p i * g i (f i) }`.
-/
theorem sum_mul_sInf_eq_sInf_sum {ι : Type*} [Fintype ι] {β : ι → Type*}
    (p : ι → ℝ) (S : (i : ι) → Set (β i)) (g : (i : ι) → β i → ℝ)
    (hp : ∀ i : ι, 0 ≤ p i) (hSne : ∀ i : ι, (S i).Nonempty)
    (hBdd : ∀ i : ι, BddBelow (g i '' S i)) :
    ∑ i : ι, p i * sInf (g i '' S i) =
      sInf { v : ℝ | ∃ f : (i : ι) → β i, (∀ i : ι, f i ∈ S i) ∧
        v = ∑ i : ι, p i * g i (f i) } := by
  classical
  let T : Set ℝ :=
    { v : ℝ | ∃ f : (i : ι) → β i, (∀ i : ι, f i ∈ S i) ∧ v = ∑ i : ι, p i * g i (f i) }
  have hTne : T.Nonempty :=
    ⟨∑ i : ι, p i * g i (hSne i).some, fun i ↦ (hSne i).some, fun i ↦ (hSne i).some_mem, rfl⟩
  have hLower : ∀ v ∈ T, ∑ i : ι, p i * sInf (g i '' S i) ≤ v := by
    rintro v ⟨f, hf, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (csInf_le (hBdd i) ⟨f i, hf i, rfl⟩) (hp i)
  have hTbdd : BddBelow T := ⟨∑ i : ι, p i * sInf (g i '' S i), hLower⟩
  refine le_antisymm (le_csInf hTne hLower) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hNpos : 0 < N := by positivity
  let δ : ℝ := ε / N
  have hδpos : 0 < δ := div_pos hε hNpos
  have hChoice : ∀ i : ι, ∃ y ∈ S i, p i * g i y ≤ p i * sInf (g i '' S i) + δ := fun i ↦ by
    rcases lt_or_eq_of_le (hp i) with hpi | hpi
    · obtain ⟨_, ⟨y, hy, rfl⟩, hyLt⟩ := (csInf_lt_iff (hBdd i) ((hSne i).image (g i))).mp
        (by linarith [div_pos hδpos hpi] : sInf (g i '' S i) < sInf (g i '' S i) + δ / p i)
      have hMul := mul_lt_mul_of_pos_left hyLt hpi
      have hEq : p i * (sInf (g i '' S i) + δ / p i) = p i * sInf (g i '' S i) + δ := by
        field_simp [ne_of_gt hpi]
      exact ⟨y, hy, by linarith⟩
    · obtain ⟨y, hy⟩ := hSne i
      exact ⟨y, hy, by rw [← hpi, zero_mul, zero_mul, zero_add]; exact le_of_lt hδpos⟩
  let f : (i : ι) → β i := fun i ↦ (hChoice i).choose
  have hLeSum : sInf T ≤ ∑ i : ι, p i * g i (f i) :=
    csInf_le hTbdd ⟨f, fun i ↦ (hChoice i).choose_spec.1, rfl⟩
  have hSumLe : ∑ i : ι, p i * g i (f i) ≤
      (∑ i : ι, p i * sInf (g i '' S i)) + (Fintype.card ι : ℝ) * δ :=
    (Finset.sum_le_sum fun i _ ↦ (hChoice i).choose_spec.2).trans_eq
      (by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul])
  have hCardLe : (Fintype.card ι : ℝ) * δ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_right (by dsimp [N]; linarith : (Fintype.card ι : ℝ) ≤ N)
      (le_of_lt hδpos)
    have h2 : N * δ = ε := by dsimp [δ]; field_simp [ne_of_gt hNpos]
    linarith
  linarith

private lemma const_add_sInf_set {S : Set ℝ} (c : ℝ) (hNe : S.Nonempty) (hBdd : BddBelow S) :
    c + sInf S = sInf ((fun u ↦ c + u) '' S) := by
  have hBddC : BddBelow ((fun u ↦ c + u) '' S) :=
    ⟨c + hBdd.some, by rintro _ ⟨u, hu, rfl⟩; linarith [hBdd.some_mem hu]⟩
  refine le_antisymm
    (le_csInf (hNe.image _) (by rintro _ ⟨u, hu, rfl⟩; linarith [csInf_le hBdd hu])) ?_
  have hLe : sInf ((fun u ↦ c + u) '' S) - c ≤ sInf S :=
    le_csInf hNe fun u hu ↦ by linarith [csInf_le hBddC ⟨u, hu, rfl⟩]
  linarith

private lemma sInf_nested_add_dep {α β : Type*} {A : Set α} {D : α → Set β} {f : α → ℝ}
    {g : α → β → ℝ} (hDne : ∀ a ∈ A, (D a).Nonempty)
    (hDbdd : ∀ a ∈ A, BddBelow (g a '' D a))
    (hOuterBdd : BddBelow ((fun a ↦ f a + sInf (g a '' D a)) '' A)) :
    sInf { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g a b } =
      sInf ((fun a ↦ f a + sInf (g a '' D a)) '' A) := by
  by_cases hAne : A.Nonempty
  · have hSbdd : BddBelow { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g a b } :=
      ⟨hOuterBdd.some, by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        linarith [hOuterBdd.some_mem ⟨a, ha, rfl⟩, csInf_le (hDbdd a ha) ⟨b, hb, rfl⟩]⟩
    have hSne : { v : ℝ | ∃ a ∈ A, ∃ b ∈ D a, v = f a + g a b }.Nonempty :=
      ⟨_, hAne.some, hAne.some_mem, (hDne hAne.some hAne.some_mem).some,
        (hDne hAne.some hAne.some_mem).some_mem, rfl⟩
    refine le_antisymm (le_csInf (hAne.image _) ?_) (le_csInf hSne ?_)
    · rintro _ ⟨a, ha, rfl⟩
      rw [← sub_le_iff_le_add']
      exact le_csInf ((hDne a ha).image (g a))
        (by rintro _ ⟨b, hb, rfl⟩; linarith [csInf_le hSbdd ⟨a, ha, b, hb, rfl⟩])
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      linarith [csInf_le hOuterBdd ⟨a, ha, rfl⟩, csInf_le (hDbdd a ha) ⟨b, hb, rfl⟩]
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    subst hAempty; simp

private lemma nonempty_Z_of_isReachableState {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀) :
    ∀ (k : ℕ) (hk : k ≤ H) (ω : ScenarioNode Ξ k hk) (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩),
      P.IsReachableState x₀ k hk ω zPrev → ∀ j : Fin H, j.val < k → Nonempty (Z j.succ)
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j.val)
  | k + 1, hk, ω, zPrev, hReach, j, hj => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with hjEq | hjLt
    · have hjFin : j = ⟨k, hk⟩ := Fin.ext hjEq
      subst hjFin; exact ⟨zPrev⟩
    · rw [BlockSeparableDP.isReachableState_succ_iff] at hReach
      obtain ⟨zPrev', hReach', _⟩ := hReach
      exact nonempty_Z_of_isReachableState P x₀ k (Nat.le_of_succ_le hk)
        (scenarioParent ω) zPrev' hReach' j hjLt

private def stitchSuffixPolicy {H : ℕ} {Ξ : Fin H → Type u} {Z : Fin (H + 1) → Type v}
    {k : ℕ} (hlt : k < H) (zChoice : Ξ ⟨k, hlt⟩ → Z (Fin.succ ⟨k, hlt⟩))
    (polChoice : Ξ ⟨k, hlt⟩ → AggPolicy Ξ Z)
    (hDefault : ∀ j : Fin H, j.val < k → Z j.succ) : AggPolicy Ξ Z :=
  fun j ω'' ↦
    if hltj : k < j.val then polChoice (ω'' ⟨k, Nat.lt_succ_of_lt hltj⟩) j ω''
    else if heq : j.val = k then
      have hj : j = ⟨k, hlt⟩ := Fin.ext heq
      hj ▸ zChoice (ω'' ⟨k, heq ▸ Nat.lt_succ_self k⟩)
    else hDefault j (by omega)

private lemma stitchSuffixPolicy_head {H : ℕ} {Ξ : Fin H → Type u} {Z : Fin (H + 1) → Type v}
    {k : ℕ} (hlt : k < H) (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt))
    (zChoice : Ξ ⟨k, hlt⟩ → Z (Fin.succ ⟨k, hlt⟩)) (polChoice : Ξ ⟨k, hlt⟩ → AggPolicy Ξ Z)
    (hDefault : ∀ j : Fin H, j.val < k → Z j.succ) (ξ : Ξ ⟨k, hlt⟩) :
    stitchSuffixPolicy hlt zChoice polChoice hDefault ⟨k, hlt⟩
      (scenarioAppend (hk := hlt) ω ξ) = zChoice ξ := by
  dsimp [stitchSuffixPolicy]
  split_ifs with h1 h2
  · exact absurd h1 (Nat.lt_irrefl k)
  · exact congrArg zChoice (scenarioAppend_last ω ξ)
  · exact absurd rfl h2

private lemma stitchSuffixPolicy_tail {H : ℕ} {Ξ : Fin H → Type u} {Z : Fin (H + 1) → Type v}
    {k : ℕ} (hlt : k < H) (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt))
    (zChoice : Ξ ⟨k, hlt⟩ → Z (Fin.succ ⟨k, hlt⟩)) (polChoice : Ξ ⟨k, hlt⟩ → AggPolicy Ξ Z)
    (hDefault : ∀ j : Fin H, j.val < k → Z j.succ) (ξ : Ξ ⟨k, hlt⟩)
    (j : Fin H) (hkj : k + 1 ≤ j.val) (ω'' : ScenarioNode Ξ (j.val + 1) j.isLt)
    (hExt : NodeExtends (Nat.le_trans hkj (Nat.le_succ j.val)) hlt j.isLt
      (scenarioAppend (hk := hlt) ω ξ) ω'') :
    stitchSuffixPolicy hlt zChoice polChoice hDefault j ω'' = polChoice ξ j ω'' := by
  dsimp [stitchSuffixPolicy]
  split_ifs with h1
  · congr 1; have hLast := hExt (Fin.last k); rw [scenarioAppend_last] at hLast; exact hLast
  all_goals omega

private lemma suffix_congr_aux {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}
    (P : BlockSeparableDP H Ξ X₀ Z Y) (x₀ : X₀)
    {k : ℕ} (hk : k ≤ H) (ω : ScenarioNode Ξ k hk) (zPol₁ zPol₂ : AggPolicy Ξ Z)
    (hAgree : ∀ (j : Fin H) (hkj : k ≤ j.val) (ω'' : ScenarioNode Ξ (j.val + 1) j.isLt),
      NodeExtends (Nat.le_trans hkj (Nat.le_succ j.val)) hk j.isLt ω ω'' →
      zPol₁ j ω'' = zPol₂ j ω'') :
    ∀ (r m : ℕ) (hm : m ≤ H), H - m = r → ∀ (hkm : k ≤ m) (η : ScenarioNode Ξ m hm),
      NodeExtends hkm hk hm ω η → ∀ (zState : Z ⟨m, Nat.lt_succ_of_le hm⟩),
        (P.IsFeasibleAggPolicyFrom m hm η x₀ zState zPol₁ ↔
          P.IsFeasibleAggPolicyFrom m hm η x₀ zState zPol₂) ∧
        (∀ [∀ h, Fintype (Ξ h)],
          P.subPolicyCost m hm η x₀ zState zPol₁ = P.subPolicyCost m hm η x₀ zState zPol₂)
  | 0, m, hm, hr, _, η, _, zState => by
    have hmEq : H = m := by omega
    rcases hmEq with rfl
    refine ⟨by simp, fun [∀ h, Fintype (Ξ h)] ↦ by simp⟩
  | r + 1, m, hm, hr, hkm, η, hExt, zState => by
    have hltm : m < H := by omega
    have hr' : H - (m + 1) = r := by omega
    have hZEq : ∀ ζ : Ξ ⟨m, hltm⟩, zPol₁ ⟨m, hltm⟩ (scenarioAppend (hk := hltm) η ζ) =
        zPol₂ ⟨m, hltm⟩ (scenarioAppend (hk := hltm) η ζ) :=
      fun ζ ↦ hAgree ⟨m, hltm⟩ hkm _ (nodeExtends_append_right hk hltm hExt ζ)
    have hRec := fun ζ : Ξ ⟨m, hltm⟩ ↦
      suffix_congr_aux P x₀ hk ω zPol₁ zPol₂ hAgree r (m + 1) hltm hr'
        (Nat.le_succ_of_le hkm) (scenarioAppend (hk := hltm) η ζ)
        (nodeExtends_append_right hk hltm hExt ζ)
        (zPol₂ ⟨m, hltm⟩ (scenarioAppend (hk := hltm) η ζ))
    refine ⟨?_, fun [∀ h', Fintype (Ξ h')] ↦ ?_⟩
    · simp only [BlockSeparableDP.isFeasibleAggPolicyFrom_lt (hlt := hltm)]
      exact forall_congr' fun ζ ↦ by rw [hZEq ζ, (hRec ζ).1]
    · simp only [BlockSeparableDP.subPolicyCost_lt (hlt := hltm)]
      exact Finset.sum_congr rfl fun ζ _ ↦ by rw [hZEq ζ, (hRec ζ).2]

private lemma exists_isFeasibleAggPolicyFrom_aux {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w} (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (x₀ : X₀) (hx₀ : x₀ ∈ P.S₀) :
    ∀ (m k : ℕ) (hk : k ≤ H), H - k = m → ∀ (ω : ScenarioNode Ξ k hk)
      (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩), P.IsReachableState x₀ k hk ω zPrev →
      ∃ zPol : AggPolicy Ξ Z, P.IsFeasibleAggPolicyFrom k hk ω x₀ zPrev zPol
  | 0, k, hk, hm, ω, zPrev, hReach => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    have hNonempty : ∀ j : Fin H, Nonempty (Z j.succ) :=
      fun j ↦ nonempty_Z_of_isReachableState P x₀ H (le_refl H) ω zPrev hReach j j.isLt
    exact ⟨fun j _ ↦ (hNonempty j).some, P.isFeasibleAggPolicyFrom_top ω x₀ zPrev _⟩
  | m + 1, k, hk, hm, ω, zPrev, hReach => by
    classical
    have hlt : k < H := by omega
    have hm' : H - (k + 1) = m := by omega
    let h : Fin H := ⟨k, hlt⟩
    have hNodeNe : ∀ ξ : Ξ h, (P.aggFeas h (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev).Nonempty :=
      fun ξ ↦ hAggNe h _ x₀ hx₀ zPrev (by rwa [scenarioParent_append])
    let zChoice : Ξ h → Z h.succ := fun ξ ↦ (hNodeNe ξ).some
    have hzMem : ∀ ξ : Ξ h, zChoice ξ ∈ P.aggFeas h (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev :=
      fun ξ ↦ (hNodeNe ξ).some_mem
    have hSub : ∀ ξ : Ξ h, ∃ zPol' : AggPolicy Ξ Z,
        P.IsFeasibleAggPolicyFrom (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ) x₀
          (zChoice ξ) zPol' := fun ξ ↦
      exists_isFeasibleAggPolicyFrom_aux P hAggNe x₀ hx₀ m (k + 1) hlt hm'
        (scenarioAppend (hk := hlt) ω ξ) (zChoice ξ)
        ((BlockSeparableDP.isReachableState_succ_iff P x₀ k hlt _ _).mpr
          ⟨zPrev, by rwa [scenarioParent_append], hzMem ξ⟩)
    let polChoice : Ξ h → AggPolicy Ξ Z := fun ξ ↦ (hSub ξ).choose
    let hDefault : ∀ j : Fin H, j.val < k → Z j.succ :=
      fun j hj ↦ (nonempty_Z_of_isReachableState P x₀ k hk ω zPrev hReach j hj).some
    let zPol : AggPolicy Ξ Z := stitchSuffixPolicy hlt zChoice polChoice hDefault
    refine ⟨zPol, (P.isFeasibleAggPolicyFrom_lt hlt ω x₀ zPrev zPol).mpr fun ξ ↦ ?_⟩
    dsimp only [zPol]; rw [stitchSuffixPolicy_head]
    exact ⟨hzMem ξ, (suffix_congr_aux P x₀ hlt (scenarioAppend (hk := hlt) ω ξ)
      (stitchSuffixPolicy hlt zChoice polChoice hDefault) (polChoice ξ)
      (fun j hkj ω'' hExt ↦
        stitchSuffixPolicy_tail hlt ω zChoice polChoice hDefault ξ j hkj ω'' hExt)
      m (k + 1) hlt hm' (le_refl (k + 1)) (scenarioAppend (hk := hlt) ω ξ)
      (nodeExtends_refl hlt _) (zChoice ξ)).1.mpr (hSub ξ).choose_spec⟩

private lemma bddBelow_subPolicyCost_aux {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w} [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    (x₀ : X₀) (hx₀ : x₀ ∈ P.S₀) :
    ∀ (r k : ℕ) (hk : k ≤ H), H - k = r → ∀ (ω : ScenarioNode Ξ k hk),
      ∃ M : ℝ, ∀ (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩), P.IsReachableState x₀ k hk ω zPrev →
        ∀ zPol : AggPolicy Ξ Z, P.IsFeasibleAggPolicyFrom k hk ω x₀ zPrev zPol →
          M ≤ P.subPolicyCost k hk ω x₀ zPrev zPol
  | 0, k, hk, hr, ω => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    exact ⟨0, fun _ _ _ _ ↦ by simp⟩
  | r + 1, k, hk, hr, ω => by
    classical
    have hlt : k < H := by omega
    have hr' : H - (k + 1) = r := by omega
    let h : Fin H := ⟨k, hlt⟩
    let ω' : Ξ h → ScenarioNode Ξ (k + 1) hlt := fun ξ ↦ scenarioAppend (hk := hlt) ω ξ
    have hSub := fun ξ : Ξ h ↦ bddBelow_subPolicyCost_aux P hp hDetNe hAggBdd hDetBdd x₀ hx₀ r
      (k + 1) hlt hr' (ω' ξ)
    refine ⟨∑ ξ : Ξ h, P.pBar h ξ *
      ((hAggBdd h (ω' ξ)).choose + (hDetBdd h (ω' ξ)).choose + (hSub ξ).choose), ?_⟩
    intro zPrev hReach zPol hFeas
    rw [BlockSeparableDP.subPolicyCost_lt (hlt := hlt)]
    rw [BlockSeparableDP.isFeasibleAggPolicyFrom_lt (hlt := hlt)] at hFeas
    refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left ?_ ((hp h).nonneg ξ)
    have hzMem : zPol h (ω' ξ) ∈ P.aggFeas h (ω' ξ) x₀ zPrev := (hFeas ξ).1
    have hReachPar : P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt)
      (scenarioParent (ω' ξ)) zPrev := by
      simpa [ω', scenarioParent_append] using hReach
    have h1 := (hAggBdd h (ω' ξ)).choose_spec x₀ hx₀ zPrev hReachPar (zPol h (ω' ξ)) hzMem
    have h2 : (hDetBdd h (ω' ξ)).choose ≤ P.detRecourse h (ω' ξ) x₀ zPrev (zPol h (ω' ξ)) := by
      rw [BlockSeparableDP.detRecourse_apply]
      exact le_csInf ((hDetNe h (ω' ξ) x₀ hx₀ zPrev hReachPar (zPol h (ω' ξ)) hzMem).image _)
        (by rintro _ ⟨y, hy, rfl⟩
            exact (hDetBdd h (ω' ξ)).choose_spec x₀ hx₀ zPrev hReachPar (zPol h (ω' ξ)) hzMem y hy)
    have hReach' : P.IsReachableState x₀ (k + 1) hlt (ω' ξ) (zPol h (ω' ξ)) :=
      (BlockSeparableDP.isReachableState_succ_iff P x₀ k hlt (ω' ξ) (zPol h (ω' ξ))).mpr
        ⟨zPrev, hReachPar, hzMem⟩
    have h3 := (hSub ξ).choose_spec (zPol h (ω' ξ)) hReach' zPol (hFeas ξ).2
    linarith

private lemma dpStageStep_eq_sInf_subPolicyCost_aux [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    {k : ℕ} (hlt : k < H) (ω' : ScenarioNode Ξ (k + 1) hlt) (x₀ : X₀) (hx₀ : x₀ ∈ P.S₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩)
    (hReachPar : P.IsReachableState x₀ k (Nat.le_of_lt hlt) (scenarioParent ω') zPrev)
    (mSub : ℝ) (hmSub : ∀ z : Z ⟨k + 1, Nat.lt_succ_of_le hlt⟩,
      P.IsReachableState x₀ (k + 1) hlt ω' z → ∀ zPol' : AggPolicy Ξ Z,
      P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ z zPol' →
      mSub ≤ P.subPolicyCost (k + 1) hlt ω' x₀ z zPol')
    (hIH : ∀ z : Z ⟨k + 1, Nat.lt_succ_of_le hlt⟩, P.IsReachableState x₀ (k + 1) hlt ω' z →
      P.dpValueFrom (k + 1) hlt ω' x₀ z = sInf { u : ℝ | ∃ zPol' : AggPolicy Ξ Z,
        P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ z zPol' ∧
        u = P.subPolicyCost (k + 1) hlt ω' x₀ z zPol' }) :
    P.dpStageStep ⟨k, hlt⟩ ω' x₀ zPrev =
      sInf { v : ℝ | ∃ z ∈ P.aggFeas ⟨k, hlt⟩ ω' x₀ zPrev, ∃ zPol' : AggPolicy Ξ Z,
        P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ z zPol' ∧
        v = P.aggCost ⟨k, hlt⟩ ω' z + P.detRecourse ⟨k, hlt⟩ ω' x₀ zPrev z +
          P.subPolicyCost (k + 1) hlt ω' x₀ z zPol' } := by
  let h : Fin H := ⟨k, hlt⟩
  obtain ⟨mAgg, hmAgg⟩ := hAggBdd h ω'
  obtain ⟨mDet, hmDet⟩ := hDetBdd h ω'
  have hReachChild : ∀ z ∈ P.aggFeas h ω' x₀ zPrev, P.IsReachableState x₀ (k + 1) hlt ω' z :=
    fun z hz ↦ (BlockSeparableDP.isReachableState_succ_iff P x₀ k hlt ω' z).mpr
      ⟨zPrev, hReachPar, hz⟩
  let D : Z h.succ → Set (AggPolicy Ξ Z) := fun z ↦
    { zPol' : AggPolicy Ξ Z | P.IsFeasibleAggPolicyFrom (k + 1) hlt ω' x₀ z zPol' }
  have hDne : ∀ z ∈ P.aggFeas h ω' x₀ zPrev, (D z).Nonempty := fun z hz ↦
    exists_isFeasibleAggPolicyFrom_aux P hAggNe x₀ hx₀ (H - (k + 1)) (k + 1) hlt rfl
      ω' z (hReachChild z hz)
  have hDbdd : ∀ z ∈ P.aggFeas h ω' x₀ zPrev,
      BddBelow ((fun zPol' ↦ P.subPolicyCost (k + 1) hlt ω' x₀ z zPol') '' D z) := by
    intro z hz; refine ⟨mSub, ?_⟩
    rintro _ ⟨zPol', hzPol', rfl⟩; exact hmSub z (hReachChild z hz) zPol' hzPol'
  have hDPeq : ∀ z ∈ P.aggFeas h ω' x₀ zPrev, P.dpValueFrom (k + 1) hlt ω' x₀ z =
      sInf ((fun zPol' ↦ P.subPolicyCost (k + 1) hlt ω' x₀ z zPol') '' D z) := by
    intro z hz; rw [hIH z (hReachChild z hz)]; refine congrArg sInf (Set.ext fun u ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_image, D]
    exact exists_congr fun zPol' ↦ and_congr_right fun _ ↦ eq_comm
  have hOuterBdd : BddBelow ((fun z ↦ P.aggCost h ω' z + P.detRecourse h ω' x₀ zPrev z +
      P.dpValueFrom (k + 1) hlt ω' x₀ z) '' P.aggFeas h ω' x₀ zPrev) := by
    refine ⟨mAgg + mDet + mSub, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    have h1 := hmAgg x₀ hx₀ zPrev hReachPar z hz
    have h2 : mDet ≤ P.detRecourse h ω' x₀ zPrev z := by
      rw [BlockSeparableDP.detRecourse_apply]
      exact le_csInf ((hDetNe h ω' x₀ hx₀ zPrev hReachPar z hz).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact hmDet x₀ hx₀ zPrev hReachPar z hz y hy)
    have h3 : mSub ≤ P.dpValueFrom (k + 1) hlt ω' x₀ z := by
      rw [hDPeq z hz]
      exact le_csInf ((hDne z hz).image _)
        (by rintro _ ⟨zPol', hzPol', rfl⟩; exact hmSub z (hReachChild z hz) zPol' hzPol')
    linarith
  have hDetBdd' : ∀ z ∈ P.aggFeas h ω' x₀ zPrev,
      BddBelow (P.detCost h ω' '' P.detFeas h ω' x₀ zPrev z) :=
    fun z hz ↦ ⟨mDet, by rintro _ ⟨y, hy, rfl⟩; exact hmDet x₀ hx₀ zPrev hReachPar z hz y hy⟩
  rw [P.dpStageStep_eq_sInf_agg_add_detRecourse h ω' x₀ zPrev
    (hDetNe h ω' x₀ hx₀ zPrev hReachPar) hDetBdd' hOuterBdd]
  have hImgEq :
      ((fun z ↦ P.aggCost h ω' z + P.detRecourse h ω' x₀ zPrev z +
        P.dpValueFrom (k + 1) hlt ω' x₀ z) '' P.aggFeas h ω' x₀ zPrev) =
      ((fun z ↦ (P.aggCost h ω' z + P.detRecourse h ω' x₀ zPrev z) +
        sInf ((fun zPol' ↦ P.subPolicyCost (k + 1) hlt ω' x₀ z zPol') '' D z)) ''
        P.aggFeas h ω' x₀ zPrev) := by
    ext v; simp only [Set.mem_image]
    constructor <;> (rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by rw [hDPeq z hz]⟩)
  rw [hImgEq, ← sInf_nested_add_dep hDne hDbdd (hImgEq ▸ hOuterBdd)]
  refine congrArg sInf (Set.ext fun v ↦ ?_)
  simp only [Set.mem_ofPred_eq, D]; rfl

private lemma dpValueFrom_eq_sInf_subPolicyCost_aux {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w} [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    (x₀ : X₀) (hx₀ : x₀ ∈ P.S₀) :
    ∀ (r k : ℕ) (hk : k ≤ H), H - k = r → ∀ (ω : ScenarioNode Ξ k hk)
      (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩), P.IsReachableState x₀ k hk ω zPrev →
      P.dpValueFrom k hk ω x₀ zPrev =
        sInf { v : ℝ | ∃ zPol : AggPolicy Ξ Z,
          P.IsFeasibleAggPolicyFrom k hk ω x₀ zPrev zPol ∧
          v = P.subPolicyCost k hk ω x₀ zPrev zPol }
  | 0, k, hk, hr, ω, zPrev, hReach => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    rw [BlockSeparableDP.dpValueFrom_top]
    let zPol₀ : AggPolicy Ξ Z := fun j _ ↦
      (nonempty_Z_of_isReachableState P x₀ H (le_refl H) ω zPrev hReach j j.isLt).some
    have hSet : { v : ℝ | ∃ zPol : AggPolicy Ξ Z,
        P.IsFeasibleAggPolicyFrom H (le_refl H) ω x₀ zPrev zPol ∧
        v = P.subPolicyCost H (le_refl H) ω x₀ zPrev zPol } = {0} := by
      ext v
      simp only [BlockSeparableDP.isFeasibleAggPolicyFrom_top,
        BlockSeparableDP.subPolicyCost_top, true_and, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨zPol₀, hv⟩⟩
    rw [hSet, csInf_singleton]
  | r + 1, k, hk, hr, ω, zPrev, hReach => by
    classical
    have hlt : k < H := by omega
    have hr' : H - (k + 1) = r := by omega
    let h : Fin H := ⟨k, hlt⟩
    let ω' : Ξ h → ScenarioNode Ξ (k + 1) hlt := fun ξ ↦ scenarioAppend (hk := hlt) ω ξ
    have hReachPar : ∀ ξ : Ξ h,
        P.IsReachableState x₀ k (Nat.le_of_lt hlt) (scenarioParent (ω' ξ)) zPrev :=
      fun ξ ↦ by simpa [ω', scenarioParent_append] using hReach
    rw [BlockSeparableDP.dpValueFrom_lt (hlt := hlt)]
    let S : Ξ h → Set (Z h.succ × AggPolicy Ξ Z) := fun ξ ↦
      { p : Z h.succ × AggPolicy Ξ Z |
        p.1 ∈ P.aggFeas h (ω' ξ) x₀ zPrev ∧
        P.IsFeasibleAggPolicyFrom (k + 1) hlt (ω' ξ) x₀ p.1 p.2 }
    let obj : (ξ : Ξ h) → Z h.succ × AggPolicy Ξ Z → ℝ := fun ξ p ↦
      P.aggCost h (ω' ξ) p.1 + P.detRecourse h (ω' ξ) x₀ zPrev p.1 +
        P.subPolicyCost (k + 1) hlt (ω' ξ) x₀ p.1 p.2
    have hSubAll := fun ξ : Ξ h ↦ bddBelow_subPolicyCost_aux P hp hDetNe hAggBdd hDetBdd x₀ hx₀
      r (k + 1) hlt hr' (ω' ξ)
    have hStage : ∀ ξ : Ξ h, P.dpStageStep h (ω' ξ) x₀ zPrev = sInf (obj ξ '' S ξ) := by
      intro ξ
      rw [dpStageStep_eq_sInf_subPolicyCost_aux P hAggNe hDetNe hAggBdd hDetBdd hlt (ω' ξ) x₀ hx₀
        zPrev (hReachPar ξ) (hSubAll ξ).choose (hSubAll ξ).choose_spec
        (fun z hz ↦ dpValueFrom_eq_sInf_subPolicyCost_aux P hp hAggNe hDetNe hAggBdd hDetBdd
          x₀ hx₀ r (k + 1) hlt hr' (ω' ξ) z hz)]
      refine congrArg sInf (Set.ext fun v ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, S, obj]
      exact ⟨fun ⟨z, hz, zPol', hzPol', hv⟩ ↦ ⟨z, zPol', ⟨hz, hzPol'⟩, hv.symm⟩,
        fun ⟨z, zPol', ⟨hz, hzPol'⟩, hv⟩ ↦ ⟨z, hz, zPol', hzPol', hv.symm⟩⟩
    have hSne : ∀ ξ : Ξ h, (S ξ).Nonempty := fun ξ ↦ by
      obtain ⟨z, hz⟩ := hAggNe h (ω' ξ) x₀ hx₀ zPrev (hReachPar ξ)
      obtain ⟨zPol', hzPol'⟩ := exists_isFeasibleAggPolicyFrom_aux P hAggNe x₀ hx₀ r
        (k + 1) hlt hr' (ω' ξ) z
        ((BlockSeparableDP.isReachableState_succ_iff P x₀ k hlt (ω' ξ) z).mpr
          ⟨zPrev, hReachPar ξ, hz⟩)
      exact ⟨(z, zPol'), hz, hzPol'⟩
    have hBdd : ∀ ξ : Ξ h, BddBelow (obj ξ '' S ξ) := fun ξ ↦ by
      obtain ⟨mAgg, hmAgg⟩ := hAggBdd h (ω' ξ)
      obtain ⟨mDet, hmDet⟩ := hDetBdd h (ω' ξ)
      refine ⟨mAgg + mDet + (hSubAll ξ).choose, ?_⟩
      rintro _ ⟨⟨z, zPol'⟩, ⟨hz, hzPol'⟩, rfl⟩
      have hReachChild : P.IsReachableState x₀ (k + 1) hlt (ω' ξ) z :=
        (BlockSeparableDP.isReachableState_succ_iff P x₀ k hlt (ω' ξ) z).mpr
          ⟨zPrev, hReachPar ξ, hz⟩
      have h1 := hmAgg x₀ hx₀ zPrev (hReachPar ξ) z hz
      have h2 : mDet ≤ P.detRecourse h (ω' ξ) x₀ zPrev z := by
        rw [BlockSeparableDP.detRecourse_apply]
        exact le_csInf ((hDetNe h (ω' ξ) x₀ hx₀ zPrev (hReachPar ξ) z hz).image _)
          (by rintro _ ⟨y, hy, rfl⟩; exact hmDet x₀ hx₀ zPrev (hReachPar ξ) z hz y hy)
      have h3 := (hSubAll ξ).choose_spec z hReachChild zPol' hzPol'
      exact add_le_add (add_le_add h1 h2) h3
    have hSumEq : (∑ ξ : Ξ h, P.pBar h ξ * P.dpStageStep h (ω' ξ) x₀ zPrev) =
        ∑ ξ : Ξ h, P.pBar h ξ * sInf (obj ξ '' S ξ) :=
      Finset.sum_congr rfl fun ξ _ ↦ by rw [hStage ξ]
    rw [hSumEq, sum_mul_sInf_eq_sInf_sum (P.pBar h) S obj (fun ξ ↦ (hp h).nonneg ξ) hSne hBdd]
    refine congrArg sInf (Set.ext fun v ↦ ?_)
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨fn, hfn, rfl⟩
      let hDefault : ∀ j : Fin H, j.val < k → Z j.succ :=
        fun j hj ↦ (nonempty_Z_of_isReachableState P x₀ k hk ω zPrev hReach j hj).some
      let zPol : AggPolicy Ξ Z :=
        stitchSuffixPolicy hlt (fun ξ ↦ (fn ξ).1) (fun ξ ↦ (fn ξ).2) hDefault
      have hCongr : ∀ ξ : Ξ h,
          (P.IsFeasibleAggPolicyFrom (k + 1) hlt (ω' ξ) x₀ (fn ξ).1 zPol ↔
            P.IsFeasibleAggPolicyFrom (k + 1) hlt (ω' ξ) x₀ (fn ξ).1 (fn ξ).2) ∧
          P.subPolicyCost (k + 1) hlt (ω' ξ) x₀ (fn ξ).1 zPol =
            P.subPolicyCost (k + 1) hlt (ω' ξ) x₀ (fn ξ).1 (fn ξ).2 := fun ξ ↦
        let c := suffix_congr_aux P x₀ hlt (ω' ξ) zPol (fn ξ).2
          (fun j hkj ω'' hExt ↦ stitchSuffixPolicy_tail hlt ω (fun ξ ↦ (fn ξ).1)
            (fun ξ ↦ (fn ξ).2) hDefault ξ j hkj ω'' hExt)
          r (k + 1) hlt hr' (le_refl (k + 1)) (ω' ξ) (nodeExtends_refl hlt _) (fn ξ).1
        ⟨c.1, c.2⟩
      refine ⟨zPol, ?_, ?_⟩
      · rw [BlockSeparableDP.isFeasibleAggPolicyFrom_lt (hlt := hlt)]
        intro ξ; dsimp only [zPol]; rw [stitchSuffixPolicy_head]
        exact ⟨(hfn ξ).1, (hCongr ξ).1.mpr (hfn ξ).2⟩
      · rw [BlockSeparableDP.subPolicyCost_lt (hlt := hlt)]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        dsimp only [zPol]; rw [stitchSuffixPolicy_head, (hCongr ξ).2]
    · rintro ⟨zPol, hFeas, rfl⟩
      rw [BlockSeparableDP.isFeasibleAggPolicyFrom_lt (hlt := hlt)] at hFeas
      refine ⟨fun ξ ↦ (zPol h (ω' ξ), zPol), fun ξ ↦ hFeas ξ, ?_⟩
      rw [BlockSeparableDP.subPolicyCost_lt (hlt := hlt)]

/-- Bellman value equivalence: at any reachable state `(k, ω, zPrev)` from `x₀ ∈ P.S₀`, the
backward DP value `P.dpValueFrom k hk ω x₀ zPrev` equals the infimum of `P.subPolicyCost` over all
suffix-feasible aggregate policies. -/
theorem BlockSeparableDP.dpValueFrom_eq_sInf_subPolicyCost [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    (k : ℕ) (hk : k ≤ H) (ω : ScenarioNode Ξ k hk) (x₀ : X₀) (hx₀ : x₀ ∈ P.S₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le hk⟩) (hReach : P.IsReachableState x₀ k hk ω zPrev) :
    P.dpValueFrom k hk ω x₀ zPrev =
      sInf { v : ℝ | ∃ zPol : AggPolicy Ξ Z,
        P.IsFeasibleAggPolicyFrom k hk ω x₀ zPrev zPol ∧
        v = P.subPolicyCost k hk ω x₀ zPrev zPol } :=
  dpValueFrom_eq_sInf_subPolicyCost_aux P hp hAggNe hDetNe hAggBdd hDetBdd
    x₀ hx₀ (H - k) k hk rfl ω zPrev hReach

private lemma sInf_nested_family {α : Type*} (S₀ : Set α) (V : α → Set ℝ)
    (hVne : ∀ x ∈ S₀, (V x).Nonempty) (hVbdd : ∀ x ∈ S₀, BddBelow (V x)) :
    sInf { w : ℝ | ∃ x ∈ S₀, w = sInf (V x) } = sInf { v : ℝ | ∃ x ∈ S₀, v ∈ V x } := by
  let W : Set ℝ := { w : ℝ | ∃ x ∈ S₀, w = sInf (V x) }
  let U : Set ℝ := { v : ℝ | ∃ x ∈ S₀, v ∈ V x }
  by_cases hS₀ : S₀.Nonempty
  · by_cases hUbdd : BddBelow U
    · have hWne : W.Nonempty := ⟨sInf (V hS₀.some), hS₀.some, hS₀.some_mem, rfl⟩
      have hUne : U.Nonempty := ⟨_, hS₀.some, hS₀.some_mem, (hVne hS₀.some hS₀.some_mem).some_mem⟩
      have hWbdd : BddBelow W := ⟨hUbdd.some, by
        rintro _ ⟨x, hx, rfl⟩; exact le_csInf (hVne x hx) fun v hv ↦ hUbdd.some_mem ⟨x, hx, hv⟩⟩
      refine le_antisymm ?_ ?_
      · refine le_csInf hUne fun v ⟨x, hx, hv⟩ ↦ ?_
        exact (csInf_le hWbdd ⟨x, hx, rfl⟩).trans (csInf_le (hVbdd x hx) hv)
      · refine le_csInf hWne ?_
        rintro _ ⟨x, hx, rfl⟩
        exact le_csInf (hVne x hx) fun v hv ↦ csInf_le hUbdd ⟨x, hx, hv⟩
    · have hNotWbdd : ¬BddBelow W := by
        rintro ⟨m, hm⟩
        exact hUbdd ⟨m, fun v ⟨x, hx, hv⟩ ↦ (hm ⟨x, hx, rfl⟩).trans (csInf_le (hVbdd x hx) hv)⟩
      rw [Real.sInf_of_not_bddBelow hNotWbdd, Real.sInf_of_not_bddBelow hUbdd]
  · have hEmpty : S₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hS₀
    subst hEmpty; simp

/-- Main Equivalence Theorem: under stage probability weights, nonempty reachable aggregate and
detailed recourse feasible sets, and uniform stagewise cost lower bounds on reachable states, the
backward multi-stage dynamic programming value `P.multiStageOptVal` equals the extensive-form
two-stage reformulation optimal value `P.twoStageReformOptVal`. -/
theorem BlockSeparableDP.multiStageOptVal_eq_twoStageReformOptVal [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y) :
    P.multiStageOptVal = P.twoStageReformOptVal := by
  let U : X₀ → Set ℝ := fun x₀ ↦
    { u : ℝ | ∃ zPol : AggPolicy Ξ Z,
      P.IsFeasibleAggPolicyFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) zPol ∧
      u = P.subPolicyCost 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) zPol }
  let V : X₀ → Set ℝ := fun x₀ ↦
    { v : ℝ | ∃ zPol : AggPolicy Ξ Z,
      P.IsFeasibleAggPolicyFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) zPol ∧
      v = P.twoStageReformObj x₀ zPol }
  have hUne : ∀ x₀ ∈ P.S₀, (U x₀).Nonempty := fun x₀ hx₀ ↦ by
    obtain ⟨zPol, hzPol⟩ := exists_isFeasibleAggPolicyFrom_aux P hAggNe x₀ hx₀ H 0
      (Nat.zero_le H) (Nat.sub_zero H) (scenarioRoot Ξ) (P.z₀ x₀) (by simp)
    exact ⟨_, zPol, hzPol, rfl⟩
  have hUbdd : ∀ x₀ ∈ P.S₀, BddBelow (U x₀) := fun x₀ hx₀ ↦ by
    obtain ⟨M, hM⟩ := bddBelow_subPolicyCost_aux P hp hDetNe hAggBdd hDetBdd x₀ hx₀ H 0
      (Nat.zero_le H) (Nat.sub_zero H) (scenarioRoot Ξ)
    exact ⟨M, by rintro _ ⟨zPol, hzPol, rfl⟩; exact hM (P.z₀ x₀) (by simp) zPol hzPol⟩
  have hVeq : ∀ x₀ : X₀, V x₀ = (fun u ↦ P.c₀ x₀ + u) '' U x₀ := fun x₀ ↦ by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, U, V]
    exact ⟨fun ⟨zPol, hzPol, hv⟩ ↦
        ⟨_, ⟨zPol, hzPol, rfl⟩, (P.subPolicyCost_zero x₀ zPol).trans hv.symm⟩,
      fun ⟨u, ⟨zPol, hzPol, hu⟩, hv⟩ ↦
        ⟨zPol, hzPol, hv.symm.trans (by rw [hu, P.subPolicyCost_zero])⟩⟩
  have hVne : ∀ x₀ ∈ P.S₀, (V x₀).Nonempty := fun x₀ hx₀ ↦
    (hVeq x₀).symm ▸ (hUne x₀ hx₀).image _
  have hVbdd : ∀ x₀ ∈ P.S₀, BddBelow (V x₀) := fun x₀ hx₀ ↦ by
    rw [hVeq x₀]
    exact ⟨P.c₀ x₀ + (hUbdd x₀ hx₀).some,
      by rintro _ ⟨u, hu, rfl⟩; linarith [(hUbdd x₀ hx₀).some_mem hu]⟩
  have hStage0 : ∀ x₀ ∈ P.S₀,
      P.c₀ x₀ + P.dpValueFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀) = sInf (V x₀) :=
    fun x₀ hx₀ ↦ by
      rw [P.dpValueFrom_eq_sInf_subPolicyCost hp hAggNe hDetNe hAggBdd hDetBdd 0
        (Nat.zero_le H) (scenarioRoot Ξ) x₀ hx₀ (P.z₀ x₀) (by simp)]
      change P.c₀ x₀ + sInf (U x₀) = sInf (V x₀)
      rw [const_add_sInf_set (P.c₀ x₀) (hUne x₀ hx₀) (hUbdd x₀ hx₀), hVeq x₀]
  rw [BlockSeparableDP.multiStageOptVal_apply, BlockSeparableDP.twoStageReformOptVal_apply,
    show ((fun x₀ ↦ P.c₀ x₀ + P.dpValueFrom 0 (Nat.zero_le H) (scenarioRoot Ξ) x₀ (P.z₀ x₀)) ''
        P.S₀) = { w : ℝ | ∃ x₀ ∈ P.S₀, w = sInf (V x₀) } from by
      refine Set.ext fun w ↦ ?_; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x₀, hx₀, hw⟩ ↦ ⟨x₀, hx₀, hw.symm.trans (hStage0 x₀ hx₀)⟩,
        fun ⟨x₀, hx₀, hw⟩ ↦ ⟨x₀, hx₀, (hStage0 x₀ hx₀).trans hw.symm⟩⟩,
    sInf_nested_family P.S₀ V hVne hVbdd]
  refine congrArg sInf (Set.ext fun v ↦ ?_)
  simp only [Set.mem_ofPred_eq, V]
  exact ⟨fun ⟨x₀, hx₀, zPol, hzPol, hv⟩ ↦
      ⟨x₀, zPol, (P.isFeasibleAggPolicy_iff_isFeasibleAggPolicyFrom_zero x₀ zPol).mpr
        ⟨hx₀, hzPol⟩, hv⟩,
    fun ⟨x₀, zPol, hFeas, hv⟩ ↦
      let h := (P.isFeasibleAggPolicy_iff_isFeasibleAggPolicyFrom_zero x₀ zPol).mp hFeas
      ⟨x₀, h.1, zPol, h.2, hv⟩⟩

end Equivalence

/-! ### 3. Non-adaptive bounds and pre-realization splitting corollaries -/

section Corollaries

variable {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
variable {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w}

/-- Restricting to non-adaptive aggregate policies yields an upper bound on
`P.multiStageOptVal`. -/
theorem BlockSeparableDP.multiStageOptVal_le_nonAdaptive [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hC₀Bdd : BddBelow (P.c₀ '' P.S₀))
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    (hNe : ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧ IsNonAdaptivePolicy zPol) :
    P.multiStageOptVal ≤ P.nonAdaptiveOptVal := by
  rw [P.multiStageOptVal_eq_twoStageReformOptVal hp hAggNe hDetNe hAggBdd hDetBdd]
  exact P.twoStageReformOptVal_le_nonAdaptive hNe
    (P.bddBelow_twoStageReformObj hp hDetNe hC₀Bdd hAggBdd hDetBdd)

/-- Stagewise additive splitting of `dpValueFrom` under pre-realization detailed recourse: when
`P.detFeas` on every child node `scenarioAppend ω ξ` does not depend on the stage-`k` aggregate
decision `z`, `P.dpValueFrom` splits additively into expected aggregate-plus-continuation value
and expected detailed recourse. -/
theorem BlockSeparableDP.dpValueFrom_split_of_preRealization [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) {k : ℕ} (hlt : k < H)
    (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)) (x₀ : X₀)
    (zPrev : Z ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩)
    (zRef : Ξ ⟨k, hlt⟩ → Z (Fin.succ ⟨k, hlt⟩))
    (hAggNe : ∀ ξ : Ξ ⟨k, hlt⟩,
      (P.aggFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev).Nonempty)
    (hIndep : ∀ (ξ : Ξ ⟨k, hlt⟩) (z : Z (Fin.succ ⟨k, hlt⟩)),
      z ∈ P.aggFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev →
      P.detFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev z =
        P.detFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev (zRef ξ))
    (hDetNe : ∀ ξ : Ξ ⟨k, hlt⟩,
      (P.detFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev (zRef ξ)).Nonempty)
    (hDetBdd : ∀ ξ : Ξ ⟨k, hlt⟩, BddBelow (P.detCost ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) ''
      P.detFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev (zRef ξ)))
    (hAggBdd : ∀ ξ : Ξ ⟨k, hlt⟩,
      BddBelow ((fun z ↦ P.aggCost ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) z +
        P.dpValueFrom (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ) x₀ z) ''
        P.aggFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev)) :
    P.dpValueFrom k (Nat.le_of_lt hlt) ω x₀ zPrev =
      (∑ ξ : Ξ ⟨k, hlt⟩, P.pBar ⟨k, hlt⟩ ξ *
        sInf ((fun z ↦ P.aggCost ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) z +
          P.dpValueFrom (k + 1) hlt (scenarioAppend (hk := hlt) ω ξ) x₀ z) ''
          P.aggFeas ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev)) +
      ∑ ξ : Ξ ⟨k, hlt⟩, P.pBar ⟨k, hlt⟩ ξ *
        P.detRecourse ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev (zRef ξ) := by
  rw [P.dpValueFrom_lt (hlt := hlt), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [P.dpStageStep_split_of_preRealization ⟨k, hlt⟩ (scenarioAppend (hk := hlt) ω ξ) x₀ zPrev
    (zRef ξ) (hAggNe ξ) (hIndep ξ) (hDetNe ξ) (hDetBdd ξ) (hAggBdd ξ)]
  ring

private noncomputable def subAggCost [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (zPol : AggPolicy Ξ Z) :
    (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk → ℝ
  | k, _hk, ω =>
    if hlt : k < H then
      let h : Fin H := ⟨k, hlt⟩
      ∑ ξ : Ξ h, let ω' := scenarioAppend (hk := hlt) ω ξ
        P.pBar h ξ * (P.aggCost h ω' (zPol h ω') + subAggCost P zPol (k + 1) hlt ω')
    else 0
termination_by k => H - k

@[simp] private lemma subAggCost_top [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (zPol : AggPolicy Ξ Z) (ω : ScenarioNode Ξ H (le_refl H)) :
    subAggCost P zPol H (le_refl H) ω = 0 := by rw [subAggCost]; simp

private lemma subAggCost_lt [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (zPol : AggPolicy Ξ Z)
    {k : ℕ} (hlt : k < H) (ω : ScenarioNode Ξ k (Nat.le_of_lt hlt)) :
    subAggCost P zPol k (Nat.le_of_lt hlt) ω =
      ∑ ξ : Ξ ⟨k, hlt⟩, let ω' := scenarioAppend (hk := hlt) ω ξ
        P.pBar ⟨k, hlt⟩ ξ * (P.aggCost ⟨k, hlt⟩ ω' (zPol ⟨k, hlt⟩ ω') +
          subAggCost P zPol (k + 1) hlt ω') := by
  rw [subAggCost]; simp [hlt]

private noncomputable def minCostChoice [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (zPol : AggPolicy Ξ Z) (k : ℕ) (hk : k + 1 ≤ H)
    (ωPrev : ScenarioNode Ξ k (Nat.le_of_succ_le hk)) : Ξ ⟨k, hk⟩ :=
  have : Nonempty (Ξ ⟨k, hk⟩) := (hp ⟨k, hk⟩).nonempty
  (Finset.exists_min_image Finset.univ (fun ξ : Ξ ⟨k, hk⟩ ↦
      let ω' := scenarioAppend (hk := hk) ωPrev ξ
      P.aggCost ⟨k, hk⟩ ω' (zPol ⟨k, hk⟩ ω') + subAggCost P zPol (k + 1) hk ω')
    Finset.univ_nonempty).choose

private noncomputable def minCostPath [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (zPol : AggPolicy Ξ Z) : (k : ℕ) → (hk : k ≤ H) → ScenarioNode Ξ k hk
  | 0, _ => scenarioRoot Ξ
  | k + 1, hk =>
    let ωPrev := minCostPath P hp zPol k (Nat.le_of_succ_le hk)
    scenarioAppend (hk := hk) ωPrev (minCostChoice P hp zPol k hk ωPrev)

private lemma minCostPath_step_le [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (zPol : AggPolicy Ξ Z) (k : ℕ) (hk : k + 1 ≤ H) :
    P.aggCost ⟨k, hk⟩ (minCostPath P hp zPol (k + 1) hk)
        (zPol ⟨k, hk⟩ (minCostPath P hp zPol (k + 1) hk)) +
      subAggCost P zPol (k + 1) hk (minCostPath P hp zPol (k + 1) hk) ≤
      subAggCost P zPol k (Nat.le_of_succ_le hk)
        (minCostPath P hp zPol k (Nat.le_of_succ_le hk)) := by
  let ωPrev := minCostPath P hp zPol k (Nat.le_of_succ_le hk)
  let h : Fin H := ⟨k, hk⟩
  have : Nonempty (Ξ h) := (hp h).nonempty
  let f : Ξ h → ℝ := fun ξ ↦ let ω' := scenarioAppend (hk := hk) ωPrev ξ
    P.aggCost h ω' (zPol h ω') + subAggCost P zPol (k + 1) hk ω'
  have hMin := (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose_spec
  change f (minCostChoice P hp zPol k hk ωPrev) ≤ subAggCost P zPol k (Nat.le_of_succ_le hk) ωPrev
  rw [subAggCost_lt P zPol hk]
  calc f (minCostChoice P hp zPol k hk ωPrev)
      = (∑ _ξ : Ξ h, P.pBar h _ξ) * f (minCostChoice P hp zPol k hk ωPrev) := by
          rw [(hp h).sum_eq_one, one_mul]
    _ = ∑ ξ : Ξ h, P.pBar h ξ * f (minCostChoice P hp zPol k hk ωPrev) := Finset.sum_mul _ _ _
    _ ≤ ∑ ξ : Ξ h, P.pBar h ξ * f ξ := Finset.sum_le_sum fun ξ _ ↦
        mul_le_mul_of_nonneg_left (hMin.2 ξ (Finset.mem_univ ξ)) ((hp h).nonneg ξ)

private lemma minCostPath_telescope {H : ℕ} {Ξ : Fin H → Type u} {X₀ : Type v₀}
    {Z : Fin (H + 1) → Type v} {Y : Fin H → Type w} [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (zPol : AggPolicy Ξ Z) :
    ∀ (m k : ℕ) (hk : k ≤ H), H - k = m →
      (∑ h : Fin H, if k ≤ h.val then P.aggCost h (minCostPath P hp zPol (h.val + 1) h.isLt)
          (zPol h (minCostPath P hp zPol (h.val + 1) h.isLt)) else 0) ≤
      subAggCost P zPol k hk (minCostPath P hp zPol k hk)
  | 0, k, hk, hm => by
    have hkEq : H = k := by omega
    rcases hkEq with rfl
    rw [subAggCost_top]
    exact le_of_eq (Finset.sum_eq_zero fun h _ ↦ by split_ifs <;> [omega; rfl])
  | m + 1, k, hk, hm => by
    have hlt : k < H := by omega
    have hm' : H - (k + 1) = m := by omega
    rw [← sum_tail_split hlt]
    linarith [minCostPath_step_le P hp zPol k hlt,
      minCostPath_telescope P hp zPol m (k + 1) hlt hm']

private lemma minCostPath_aggCost_le [∀ h, Fintype (Ξ h)]
    (P : BlockSeparableDP H Ξ X₀ Z Y) (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (zPol : AggPolicy Ξ Z) :
    (∑ h : Fin H, P.aggCost h (minCostPath P hp zPol (h.val + 1) h.isLt)
        (zPol h (minCostPath P hp zPol (h.val + 1) h.isLt))) ≤
      ∑ h : Fin H, ∑ ω' : ScenarioNode Ξ (h.val + 1) h.isLt,
        scenarioProb P.pBar ω' * P.aggCost h ω' (zPol h ω') := by
  have hTele := minCostPath_telescope P hp zPol H 0 (Nat.zero_le H) (Nat.sub_zero H)
  have hSum := weighted_tree_cost_sum P.pBar (fun h ω' ↦ P.aggCost h ω' (zPol h ω'))
    (subAggCost P zPol) (subAggCost_top P zPol) (fun {k} hlt ω ↦ subAggCost_lt P zPol hlt ω)
    H 0 (Nat.zero_le H) (Nat.sub_zero H)
  rw [Fintype.sum_eq_single (scenarioRoot Ξ) fun ω hne ↦ absurd (scenarioRoot_eq_of_zero ω) hne,
    scenarioProb_zero, one_mul] at hSum
  simp only [Nat.zero_le, ↓reduceIte] at hTele hSum
  exact hTele.trans_eq hSum

/-- Exact collapse to non-adaptive optimality under pre-realization aggregate structure: when
aggregate feasibility `aggFeas` and aggregate cost `aggCost` are independent of scenario
realizations and `detRecourse` is independent of `(zPrev, zCurr)`, `P.twoStageReformOptVal` equals
`P.nonAdaptiveOptVal`. -/
theorem BlockSeparableDP.twoStageReformOptVal_eq_nonAdaptive_of_preRealization
    [∀ h, Fintype (Ξ h)] (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hp : ∀ h : Fin H, IsProbWeights (P.pBar h))
    (hNe : ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol)
    (hBdd : BddBelow { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
      v = P.twoStageReformObj x₀ zPol })
    (hAggFeasIndep : ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt)
      (x₀ : X₀) (zPrev : Z h.castSucc), P.aggFeas h ω₁ x₀ zPrev = P.aggFeas h ω₂ x₀ zPrev)
    (hAggCostIndep : ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt) (z : Z h.succ),
      P.aggCost h ω₁ z = P.aggCost h ω₂ z)
    (hDetRecIndep : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀)
      (zPrev₁ zPrev₂ : Z h.castSucc) (z₁ z₂ : Z h.succ),
      P.detRecourse h ω x₀ zPrev₁ z₁ = P.detRecourse h ω x₀ zPrev₂ z₂) :
    P.twoStageReformOptVal = P.nonAdaptiveOptVal := by
  have hImprove : ∀ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol →
      ∃ zPolNA : AggPolicy Ξ Z, P.IsFeasibleAggPolicy x₀ zPolNA ∧ IsNonAdaptivePolicy zPolNA ∧
        P.twoStageReformObj x₀ zPolNA ≤ P.twoStageReformObj x₀ zPol := by
    intro x₀ zPol hFeas
    let ωStar : ∀ h : Fin H, ScenarioNode Ξ (h.val + 1) h.isLt :=
      fun h ↦ minCostPath P hp zPol (h.val + 1) h.isLt
    let zPolNA : AggPolicy Ξ Z := fun h _ ↦ zPol h (ωStar h)
    have hState : ∀ (k : ℕ) (hk : k ≤ H) (ω : ScenarioNode Ξ k hk),
        aggPolicyState (P.z₀ x₀) zPolNA k hk ω =
          aggPolicyState (P.z₀ x₀) zPol k hk (minCostPath P hp zPol k hk) := fun k hk ω ↦ by
      cases k with | zero => simp | succ k => simp [zPolNA, ωStar]
    have hPar : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt),
        parentState (P.z₀ x₀) zPolNA h ω = parentState (P.z₀ x₀) zPol h (ωStar h) := fun h ω ↦ by
      rw [parentState_def, parentState_def, hState h.val (Nat.le_of_lt h.isLt) (scenarioParent ω)]
      congr 1; dsimp [ωStar, minCostPath]; rw [scenarioParent_append]
    have hFeasNA : P.IsFeasibleAggPolicy x₀ zPolNA := by
      rw [BlockSeparableDP.isFeasibleAggPolicy_iff] at hFeas ⊢
      refine ⟨hFeas.1, fun h ω ↦ ?_⟩
      rw [hPar h ω, hAggFeasIndep h ω (ωStar h) x₀]
      exact hFeas.2 h (ωStar h)
    refine ⟨zPolNA, hFeasNA, fun _ _ _ ↦ rfl, ?_⟩
    rw [BlockSeparableDP.twoStageReformObj_apply, BlockSeparableDP.twoStageReformObj_apply]
    refine add_le_add_right ?_ _
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun ω _ ↦ by
        rw [hDetRecIndep h ω x₀ _ _ (zPolNA h ω) (zPol h ω)]))
    calc (∑ h : Fin H, ∑ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
          scenarioProb P.pBar ω * P.aggCost h ω (zPolNA h ω))
        = ∑ h : Fin H, P.aggCost h (ωStar h) (zPol h (ωStar h)) :=
          Finset.sum_congr rfl fun h _ ↦ by
            have hConst : ∀ ω : ScenarioNode Ξ (h.val + 1) h.isLt,
                P.aggCost h ω (zPolNA h ω) = P.aggCost h (ωStar h) (zPol h (ωStar h)) :=
              fun ω ↦ hAggCostIndep h ω (ωStar h) _
            simp_rw [hConst, ← Finset.sum_mul, sum_scenarioProb_eq_one hp (h.val +
                1) h.isLt, one_mul]
      _ ≤ _ := minCostPath_aggCost_le P hp zPol
  obtain ⟨x₀, zPol, hFeas⟩ := hNe
  obtain ⟨zPolNA, hFeasNA, hNA, _⟩ := hImprove x₀ zPol hFeas
  refine le_antisymm (P.twoStageReformOptVal_le_nonAdaptive ⟨x₀, zPolNA, hFeasNA, hNA⟩ hBdd) ?_
  rw [BlockSeparableDP.twoStageReformOptVal_apply, BlockSeparableDP.nonAdaptiveOptVal_apply]
  refine le_csInf ⟨P.twoStageReformObj x₀ zPol, x₀, zPol, hFeas, rfl⟩ ?_
  rintro _ ⟨x₀', zPol', hFeas', rfl⟩
  obtain ⟨zPolNA', hFeasNA', hNA', hLe⟩ := hImprove x₀' zPol' hFeas'
  have hNABdd : BddBelow { v : ℝ | ∃ x₀ zPol, P.IsFeasibleAggPolicy x₀ zPol ∧
      IsNonAdaptivePolicy zPol ∧ v = P.twoStageReformObj x₀ zPol } :=
    ⟨hBdd.some, by rintro v ⟨x₁, z₁, hF₁, _, rfl⟩; exact hBdd.some_mem ⟨x₁, z₁, hF₁, rfl⟩⟩
  exact (csInf_le hNABdd ⟨x₀', zPolNA', hFeasNA', hNA', rfl⟩).trans hLe

/-- Multi-stage DP collapse to non-adaptive optimality under pre-realization aggregate
structure. -/
theorem BlockSeparableDP.multiStageOptVal_eq_nonAdaptive_of_preRealization
    [∀ h, Fintype (Ξ h)] (P : BlockSeparableDP H Ξ X₀ Z Y)
    (hp : ∀ h : Fin H, IsProbWeights (P.pBar h)) (hS₀Ne : P.S₀.Nonempty)
    (hAggNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      (P.aggFeas h ω x₀ zPrev).Nonempty)
    (hDetNe : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀), x₀ ∈ P.S₀ →
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty)
    (hC₀Bdd : BddBelow (P.c₀ '' P.S₀))
    (hAggBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z)
    (hDetBdd : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt), ∃ m : ℝ, ∀ x₀ ∈ P.S₀,
      ∀ zPrev : Z h.castSucc,
        P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y)
    (hAggFeasIndep : ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt)
      (x₀ : X₀) (zPrev : Z h.castSucc), P.aggFeas h ω₁ x₀ zPrev = P.aggFeas h ω₂ x₀ zPrev)
    (hAggCostIndep : ∀ (h : Fin H) (ω₁ ω₂ : ScenarioNode Ξ (h.val + 1) h.isLt) (z : Z h.succ),
      P.aggCost h ω₁ z = P.aggCost h ω₂ z)
    (hDetRecIndep : ∀ (h : Fin H) (ω : ScenarioNode Ξ (h.val + 1) h.isLt) (x₀ : X₀)
      (zPrev₁ zPrev₂ : Z h.castSucc) (z₁ z₂ : Z h.succ),
      P.detRecourse h ω x₀ zPrev₁ z₁ = P.detRecourse h ω x₀ zPrev₂ z₂) :
    P.multiStageOptVal = P.nonAdaptiveOptVal := by
  obtain ⟨x₀, hx₀⟩ := hS₀Ne
  obtain ⟨zPol, hzPol⟩ := exists_isFeasibleAggPolicyFrom_aux P hAggNe x₀ hx₀ H 0
    (Nat.zero_le H) (Nat.sub_zero H) (scenarioRoot Ξ) (P.z₀ x₀) (by simp)
  have hFeas : P.IsFeasibleAggPolicy x₀ zPol :=
    (P.isFeasibleAggPolicy_iff_isFeasibleAggPolicyFrom_zero x₀ zPol).mpr ⟨hx₀, hzPol⟩
  rw [P.multiStageOptVal_eq_twoStageReformOptVal hp hAggNe hDetNe hAggBdd hDetBdd]
  exact P.twoStageReformOptVal_eq_nonAdaptive_of_preRealization hp ⟨x₀, zPol, hFeas⟩
    (P.bddBelow_twoStageReformObj hp hDetNe hC₀Bdd hAggBdd hDetBdd)
    hAggFeasIndep hAggCostIndep hDetRecIndep

end Corollaries

/-! ### 4. Concrete two-stage witness -/

section Witness

private abbrev witnessΞ : Fin 2 → Type := fun _ ↦ Fin 2

private abbrev witnessZ : Fin 3 → Type := fun _ ↦ ℝ

private abbrev witnessY : Fin 2 → Type := fun _ ↦ ℝ

private abbrev wNode0 (ξ : Fin 2) : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two) :=
  scenarioAppend (hk := Nat.zero_lt_two) (scenarioRoot witnessΞ) ξ

private abbrev wNode1 (ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two))
    (ξ : Fin 2) : ScenarioNode witnessΞ 2 (le_refl 2) :=
  scenarioAppend (hk := Nat.one_lt_two) ωPrev ξ

private noncomputable def witnessTwoStageDP :
    BlockSeparableDP 2 witnessΞ ℝ witnessZ witnessY where
  pBar h ξ := if h.val = 0 then (if ξ = 0 then 1 / 3 else 2 / 3) else (if ξ =
      0 then 1 / 4 else 3 / 4)
  S₀ := Set.Icc (0 : ℝ) 2
  c₀ x₀ := -x₀ / 4
  z₀ x₀ := x₀
  aggFeas h ω _x₀ zPrev := Set.Icc (0 : ℝ) (zPrev + (ω (Fin.last h.val) : ℝ) + 1)
  detFeas _h _ω _x₀ _zPrev zCurr := Set.Icc (0 : ℝ) (zCurr + 1)
  aggCost h ω zCurr :=
    (if h.val = 0 then (if ω (Fin.last h.val) = 0 then (-1 : ℝ) else 2)
    else (if ω (Fin.last h.val) = 0 then 1 else 3)) * zCurr
  detCost h ω y := (if h.val = 0 then (2 : ℝ) else 5) * y + (ω (Fin.last h.val) : ℝ) + 1

private lemma witness_reachable_bounds (x₀ : ℝ) (hx₀ : x₀ ∈ witnessTwoStageDP.S₀) :
    ∀ (k : ℕ) (hk : k ≤ 2) (ω : ScenarioNode witnessΞ k hk) (z : ℝ),
      witnessTwoStageDP.IsReachableState x₀ k hk ω z → 0 ≤ z ∧ z ≤ 2 + 2 * (k : ℝ)
  | 0, _, _, z, hReach => by
    rw [BlockSeparableDP.isReachableState_zero_iff] at hReach; rw [hReach]
    simp only [witnessTwoStageDP, Set.mem_Icc] at hx₀; norm_num; exact hx₀
  | k + 1, hk, ω, z, hReach => by
    rw [BlockSeparableDP.isReachableState_succ_iff] at hReach
    obtain ⟨zPrev, hReach', hz⟩ := hReach
    obtain ⟨_, hHi⟩ := witness_reachable_bounds x₀ hx₀ k (Nat.le_of_succ_le hk)
      (scenarioParent ω) zPrev hReach'
    simp only [witnessTwoStageDP, Set.mem_Icc] at hz
    have hFin : (ω (Fin.last k) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Fin.isLt (ω (Fin.last k))))
    push_cast; exact ⟨hz.1, by linarith⟩

private lemma witness_hp : ∀ h, IsProbWeights (witnessTwoStageDP.pBar h) := fun h ↦ by
  fin_cases h <;> refine ⟨fun ξ ↦ by fin_cases ξ <;> norm_num [witnessTwoStageDP],
    by simp [witnessTwoStageDP]; norm_num⟩

private lemma witness_aggNe (h : Fin 2) (ω : ScenarioNode witnessΞ (h.val + 1) h.isLt) (x₀ : ℝ)
    (hx₀ : x₀ ∈ witnessTwoStageDP.S₀) (zPrev : ℝ)
    (hReach : witnessTwoStageDP.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt)
        (scenarioParent ω) zPrev)
      :
    (witnessTwoStageDP.aggFeas h ω x₀ zPrev).Nonempty := by
  obtain ⟨_, _⟩ := witness_reachable_bounds x₀ hx₀ h.val (Nat.le_of_lt h.isLt)
    (scenarioParent ω) zPrev hReach
  have hNonneg : (0 : ℝ) ≤ (ω (Fin.last h.val) : ℝ) := Nat.cast_nonneg _
  exact ⟨0, by simp [witnessTwoStageDP]; linarith⟩

private lemma witness_detNe (h : Fin 2) (ω : ScenarioNode witnessΞ (h.val + 1) h.isLt) (x₀ : ℝ)
    (_ : x₀ ∈ witnessTwoStageDP.S₀) (zPrev : ℝ)
    (_ : witnessTwoStageDP.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev)
    (z : ℝ) (hz : z ∈ witnessTwoStageDP.aggFeas h ω x₀ zPrev) :
    (witnessTwoStageDP.detFeas h ω x₀ zPrev z).Nonempty := by
  simp only [witnessTwoStageDP, Set.mem_Icc] at hz
  exact ⟨0, by simp [witnessTwoStageDP]; linarith⟩

private lemma witness_c0Bdd : BddBelow (witnessTwoStageDP.c₀ '' witnessTwoStageDP.S₀) :=
  ⟨-1 / 2, by
    rintro _ ⟨x₀, hx₀, rfl⟩; simp only [witnessTwoStageDP, Set.mem_Icc] at hx₀ ⊢; linarith⟩

private lemma witness_aggBdd (h : Fin 2) (ω : ScenarioNode witnessΞ (h.val + 1) h.isLt) :
    ∃ m : ℝ, ∀ x₀ ∈ witnessTwoStageDP.S₀, ∀ zPrev : ℝ,
      witnessTwoStageDP.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ witnessTwoStageDP.aggFeas h ω x₀ zPrev, m ≤ witnessTwoStageDP.aggCost h ω z := by
  refine ⟨-6, fun x₀ hx₀ zPrev hReach z hz ↦ ?_⟩
  obtain ⟨_, hHi⟩ := witness_reachable_bounds x₀ hx₀ h.val (Nat.le_of_lt h.isLt)
    (scenarioParent ω) zPrev hReach
  simp only [witnessTwoStageDP, Set.mem_Icc] at hz ⊢
  have hFin : (ω (Fin.last h.val) : ℝ) ≤ 1 := by
    exact_mod_cast (Nat.lt_succ_iff.mp (Fin.isLt (ω (Fin.last h.val))))
  have hStage : (h.val : ℝ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp h.isLt)
  have hzLe : z ≤ 6 := by linarith
  split_ifs <;> nlinarith

private lemma witness_detBdd (h : Fin 2) (ω : ScenarioNode witnessΞ (h.val + 1) h.isLt) :
    ∃ m : ℝ, ∀ x₀ ∈ witnessTwoStageDP.S₀, ∀ zPrev : ℝ,
      witnessTwoStageDP.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
      ∀ z ∈ witnessTwoStageDP.aggFeas h ω x₀ zPrev,
      ∀ y ∈ witnessTwoStageDP.detFeas h ω x₀ zPrev z, m ≤ witnessTwoStageDP.detCost h ω y := by
  refine ⟨0, fun x₀ _ zPrev _ z _ y hy ↦ ?_⟩
  simp only [witnessTwoStageDP, Set.mem_Icc] at hy ⊢
  have hCoef : (0 : ℝ) ≤ if h.val = 0 then 2 else 5 := by split_ifs <;> norm_num
  have hNonneg : (0 : ℝ) ≤ (ω (Fin.last h.val) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma witness_detRecourse_eq (h : Fin 2) (ω : ScenarioNode witnessΞ (h.val + 1) h.isLt)
    (x₀ zPrev zCurr : ℝ) (hz : 0 ≤ zCurr) :
    witnessTwoStageDP.detRecourse h ω x₀ zPrev zCurr = (ω (Fin.last h.val) : ℝ) + 1 := by
  rw [BlockSeparableDP.detRecourse_apply]
  have hLower : ∀ v ∈ witnessTwoStageDP.detCost h ω ''
      witnessTwoStageDP.detFeas h ω x₀ zPrev zCurr, (ω (Fin.last h.val) : ℝ) + 1 ≤ v := by
    rintro _ ⟨y, hy, rfl⟩; simp only [witnessTwoStageDP, Set.mem_Icc] at hy ⊢
    have hCoef : (0 : ℝ) ≤ if h.val = 0 then 2 else 5 := by split_ifs <;> norm_num
    nlinarith
  exact le_antisymm
    (csInf_le ⟨_, hLower⟩ ⟨0, ⟨le_rfl, by linarith⟩, by simp [witnessTwoStageDP]⟩)
    (le_csInf ⟨_, ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩⟩ hLower)

private lemma witness_pBar1 (ξ : Fin 2) :
    witnessTwoStageDP.pBar ⟨1, Nat.one_lt_two⟩ ξ = if ξ = 0 then 1 / 4 else 3 / 4 := by
  fin_cases ξ <;> norm_num [witnessTwoStageDP]

private lemma witness_stage1_term (ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two))
    (ξ : Fin 2) (z : ℝ) (hz : 0 ≤ z) (x₀ zPrev : ℝ) :
    witnessTwoStageDP.aggCost 1 (wNode1 ωPrev ξ) z +
      witnessTwoStageDP.detRecourse 1 (wNode1 ωPrev ξ) x₀ zPrev z =
      (if ξ = 0 then 1 else 3) * z + (ξ : ℝ) + 1 := by
  rw [witness_detRecourse_eq 1 _ _ _ _ hz]
  have hLast : (wNode1 ωPrev ξ) (Fin.last (1 : Fin 2).val) = ξ := scenarioAppend_last ωPrev ξ
  dsimp only [witnessTwoStageDP]; rw [hLast]
  fin_cases ξ <;> simp [add_assoc]

private def witnessAdapPolicy : AggPolicy witnessΞ witnessZ
  | ⟨0, _⟩, ω => if ω (Fin.last 0) = 0 then 3 else 0
  | ⟨1, _⟩, _ => 0

private lemma witness_adap_feasible :
    witnessTwoStageDP.IsFeasibleAggPolicy 2 witnessAdapPolicy := by
  rw [BlockSeparableDP.isFeasibleAggPolicy_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun h ω ↦ ?_⟩
  fin_cases h
  · dsimp only [witnessAdapPolicy, witnessTwoStageDP]; rw [parentState_def]
    change (if ω (Fin.last 0) = 0 then (3 : ℝ) else 0) ∈
      Set.Icc 0 (aggPolicyState (witnessTwoStageDP.z₀ 2) witnessAdapPolicy 0 _
        (scenarioParent ω) + (ω (Fin.last 0) : ℝ) + 1)
    rw [aggPolicyState_zero]
    have hNonneg : (0 : ℝ) ≤ (ω (Fin.last 0) : ℝ) := Nat.cast_nonneg _
    split_ifs <;> refine ⟨by norm_num, by norm_num [witnessTwoStageDP]; linarith⟩
  · have hParNonneg : 0 ≤ parentState (witnessTwoStageDP.z₀ 2) witnessAdapPolicy 1 ω := by
      rw [parentState_def]
      change 0 ≤ aggPolicyState (witnessTwoStageDP.z₀ 2) witnessAdapPolicy (0 + 1) _
        (scenarioParent ω)
      rw [aggPolicyState_succ]; dsimp only [witnessAdapPolicy]; split_ifs <;> norm_num
    change (0 : ℝ) ∈ Set.Icc 0 (parentState (witnessTwoStageDP.z₀ 2) witnessAdapPolicy 1 ω +
      (ω (Fin.last 1) : ℝ) + 1)
    have hNonneg : (0 : ℝ) ≤ (ω (Fin.last 1) : ℝ) := Nat.cast_nonneg _
    exact ⟨le_rfl, by linarith⟩

private lemma witness_obj_ge_of_nonneg (x₀ : ℝ) (zPol : AggPolicy witnessΞ witnessZ)
    (hz0 : ∀ ξ : Fin 2, 0 ≤ zPol 0 (wNode0 ξ))
    (hz1 : ∀ (ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two)) (ξ : Fin 2),
      0 ≤ zPol 1 (wNode1 ωPrev ξ)) :
    witnessTwoStageDP.twoStageReformObj x₀ zPol = -x₀ / 4 +
      ((1 / 3 : ℝ) * (-zPol 0 (wNode0 0) + 1) + (2 / 3 : ℝ) * (2 * zPol 0 (wNode0 1) + 2)) +
      ∑ ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two),
        scenarioProb witnessTwoStageDP.pBar ωPrev *
          ((1 / 4 : ℝ) * (1 * zPol 1 (wNode1 ωPrev 0) + 1) +
           (3 / 4 : ℝ) * (3 * zPol 1 (wNode1 ωPrev 1) + 2)) := by
  rw [witnessTwoStageDP.twoStageReformObj_eq_children_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]; rw [← add_assoc]
  congr 1
  · congr 1
    rw [Fintype.sum_eq_single (scenarioRoot witnessΞ)
        fun ω hne ↦ absurd (scenarioRoot_eq_of_zero ω) hne,
      Fin.sum_univ_two, witness_detRecourse_eq 0 _ _ _ _ (hz0 0),
      witness_detRecourse_eq 0 _ _ _ _ (hz0 1)]
    simp only [scenarioProb_append, scenarioProb_zero, one_mul, witnessTwoStageDP,
      scenarioAppend_last, Fin.val_zero, Fin.val_one]
    norm_num
  · refine Finset.sum_congr rfl fun ωPrev _ ↦ ?_
    rw [Fin.sum_univ_two, witness_stage1_term ωPrev 0 _ (hz1 ωPrev 0),
      witness_stage1_term ωPrev 1 _ (hz1 ωPrev 1)]
    simp only [scenarioProb_append, Fin.val_one, witness_pBar1]; norm_num; ring

private lemma witness_adap_val :
    witnessTwoStageDP.twoStageReformObj 2 witnessAdapPolicy = 23 / 12 := by
  have hz0 : ∀ ξ : Fin 2, 0 ≤ witnessAdapPolicy 0 (wNode0 ξ) := fun ξ ↦ by
    change 0 ≤ if (wNode0 ξ) (Fin.last 0) = 0 then (3 : ℝ) else 0
    simp only [wNode0, scenarioAppend_last]; split_ifs <;> norm_num
  rw [witness_obj_ge_of_nonneg 2 witnessAdapPolicy hz0 (fun _ _ ↦ le_rfl)]
  have h1 : ∀ η, witnessAdapPolicy 1 η = 0 := fun _ ↦ rfl
  simp only [h1, mul_zero, zero_add]
  rw [← Finset.sum_mul, sum_scenarioProb_eq_one witness_hp 1 (Nat.le_of_lt Nat.one_lt_two)]
  have h0 (ξ : Fin 2) : witnessAdapPolicy 0 (wNode0 ξ) = if ξ = 0 then (3 : ℝ) else 0 := by
    change (if (wNode0 ξ) (Fin.last 0) = 0 then (3 : ℝ) else 0) = _
    simp only [wNode0, scenarioAppend_last]
  rw [h0 0, h0 1]; norm_num

private lemma witness_nonAdaptive_lower : 35 / 12 ≤ witnessTwoStageDP.nonAdaptiveOptVal := by
  rw [BlockSeparableDP.nonAdaptiveOptVal_apply]
  let zZero : AggPolicy witnessΞ witnessZ := fun _ _ ↦ 0
  have hNAFeas : witnessTwoStageDP.IsFeasibleAggPolicy 0 zZero ∧ IsNonAdaptivePolicy zZero := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, fun h ω ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
    have hNonneg : (0 : ℝ) ≤ (ω (Fin.last h.val) : ℝ) := Nat.cast_nonneg _
    have hPar0 : parentState (witnessTwoStageDP.z₀ 0) zZero h ω = 0 := by
      rw [parentState_def]; fin_cases h
      · change aggPolicyState (witnessTwoStageDP.z₀ 0) zZero 0 _ (scenarioParent ω) = 0
        rw [aggPolicyState_zero]; rfl
      · change aggPolicyState (witnessTwoStageDP.z₀ 0) zZero (0 + 1) _ (scenarioParent ω) = 0
        rw [aggPolicyState_succ]
    rw [hPar0]; simp [witnessTwoStageDP, zZero]; linarith
  refine le_csInf ⟨_, 0, zZero, hNAFeas.1, hNAFeas.2, rfl⟩ ?_
  rintro _ ⟨x₀, zPolNA, hFeas, hNA, rfl⟩
  have hz0 : ∀ ξ : Fin 2, 0 ≤ zPolNA 0 (wNode0 ξ) := fun ξ ↦
    (by simpa [witnessTwoStageDP] using (hFeas.2 0 (wNode0 ξ)).1)
  have hz1 : ∀ (ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two)) (ξ : Fin 2),
      0 ≤ zPolNA 1 (wNode1 ωPrev ξ) := fun ωPrev ξ ↦
    (by simpa [witnessTwoStageDP] using (hFeas.2 1 (wNode1 ωPrev ξ)).1)
  rw [witness_obj_ge_of_nonneg x₀ zPolNA hz0 hz1]
  have hx0 : -1 / 2 ≤ -x₀ / 4 := by
    have hx := hFeas.1; simp only [witnessTwoStageDP, Set.mem_Icc] at hx; linarith
  have hEqZ := hNA 0 (wNode0 1) (wNode0 0)
  have hS0 : (5 / 3 : ℝ) ≤
      (1 / 3 : ℝ) * (-zPolNA 0 (wNode0 0) + 1) + (2 / 3 : ℝ) * (2 * zPolNA 0 (wNode0 1) + 2) := by
    rw [hEqZ]; linarith [hz0 0]
  have hS1 : (7 / 4 : ℝ) ≤
      ∑ ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two),
        scenarioProb witnessTwoStageDP.pBar ωPrev *
          ((1 / 4 : ℝ) * (1 * zPolNA 1 (wNode1 ωPrev 0) + 1) +
           (3 / 4 : ℝ) * (3 * zPolNA 1 (wNode1 ωPrev 1) + 2)) := by
    calc (7 / 4 : ℝ)
        = ∑ ωPrev : ScenarioNode witnessΞ 1 (Nat.le_of_lt Nat.one_lt_two),
            scenarioProb witnessTwoStageDP.pBar ωPrev * (7 / 4) := by
          rw [← Finset.sum_mul,
            sum_scenarioProb_eq_one witness_hp 1 (Nat.le_of_lt Nat.one_lt_two), one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ωPrev _ ↦
          mul_le_mul_of_nonneg_left (by linarith [hz1 ωPrev 0, hz1 ωPrev 1])
            (scenarioProb_nonneg (fun h ↦ (witness_hp h).nonneg) ωPrev)
  linarith

/-- Non-degenerate 2-stage (`H = 2`), 2-realization (`Fin 2`) concrete witness verifying all
hypotheses of `BlockSeparableDP.multiStageOptVal_eq_twoStageReformOptVal`, with strictly positive
non-uniform stage probabilities and a strict adaptivity gap
`P.multiStageOptVal < P.nonAdaptiveOptVal`. -/
theorem exists_twoStage_blockSeparableDP_witness :
    ∃ P : BlockSeparableDP 2 (fun _ : Fin 2 ↦ Fin 2) ℝ (fun _ : Fin 3 ↦ ℝ) (fun _ : Fin 2 ↦ ℝ),
      (∀ h ξ, 0 < P.pBar h ξ) ∧
      (∀ h, IsProbWeights (P.pBar h)) ∧
      (∀ (h : Fin 2) (ω : ScenarioNode (fun _ : Fin 2 ↦ Fin 2) (h.val + 1) h.isLt) (x₀ : ℝ),
        x₀ ∈ P.S₀ → ∀ zPrev : ℝ,
          P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
          (P.aggFeas h ω x₀ zPrev).Nonempty) ∧
      (∀ (h : Fin 2) (ω : ScenarioNode (fun _ : Fin 2 ↦ Fin 2) (h.val + 1) h.isLt) (x₀ : ℝ),
        x₀ ∈ P.S₀ → ∀ zPrev : ℝ,
          P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
          ∀ z ∈ P.aggFeas h ω x₀ zPrev, (P.detFeas h ω x₀ zPrev z).Nonempty) ∧
      BddBelow (P.c₀ '' P.S₀) ∧
      (∀ (h : Fin 2) (ω : ScenarioNode (fun _ : Fin 2 ↦ Fin 2) (h.val + 1) h.isLt),
        ∃ m : ℝ, ∀ x₀ ∈ P.S₀, ∀ zPrev : ℝ,
          P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
          ∀ z ∈ P.aggFeas h ω x₀ zPrev, m ≤ P.aggCost h ω z) ∧
      (∀ (h : Fin 2) (ω : ScenarioNode (fun _ : Fin 2 ↦ Fin 2) (h.val + 1) h.isLt),
        ∃ m : ℝ, ∀ x₀ ∈ P.S₀, ∀ zPrev : ℝ,
          P.IsReachableState x₀ h.val (Nat.le_of_lt h.isLt) (scenarioParent ω) zPrev →
          ∀ z ∈ P.aggFeas h ω x₀ zPrev, ∀ y ∈ P.detFeas h ω x₀ zPrev z, m ≤ P.detCost h ω y) ∧
      P.multiStageOptVal = P.twoStageReformOptVal ∧
      P.multiStageOptVal < P.nonAdaptiveOptVal := by
  have hEq := witnessTwoStageDP.multiStageOptVal_eq_twoStageReformOptVal
    witness_hp witness_aggNe witness_detNe witness_aggBdd witness_detBdd
  have hBdd := witnessTwoStageDP.bddBelow_twoStageReformObj
    witness_hp witness_detNe witness_c0Bdd witness_aggBdd witness_detBdd
  have hUpper : witnessTwoStageDP.multiStageOptVal ≤ 23 / 12 := by
    rw [hEq, ← witness_adap_val]
    exact witnessTwoStageDP.twoStageReformOptVal_le_eval hBdd witness_adap_feasible
  refine ⟨witnessTwoStageDP, ?_, witness_hp, witness_aggNe, witness_detNe, witness_c0Bdd,
    witness_aggBdd, witness_detBdd, hEq, ?_⟩
  · intro h ξ; fin_cases h <;> fin_cases ξ <;> norm_num [witnessTwoStageDP]
  · linarith [witness_nonAdaptive_lower]

end Witness

end Optimization

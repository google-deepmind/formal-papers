module

public import PaperLib.Optimization.DecisionDiagram.Layered

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Staged Dynamic Programming and Top-Down Decision Diagram Compilation

Theory of finite-horizon staged dynamic programming (DP) models and their canonical
top-down state-merging compilation into exact uniformly layered decision diagrams, following
Bergman, Cire, van Hoeve, and Hooker (2016) and Cire and van Hoeve (2013).

## Main declarations

- **Staged dynamic programming**: `Optimization.DecisionDiagram.StagedDP`,
  `Optimization.DecisionDiagram.StagedDP.dpStateFrom`,
  `Optimization.DecisionDiagram.StagedDP.dpStateAt`,
  `Optimization.DecisionDiagram.StagedDP.IsDPPrefixFrom`,
  `Optimization.DecisionDiagram.StagedDP.IsDPPrefix`,
  `Optimization.DecisionDiagram.StagedDP.IsDPFeasibleFrom`,
  `Optimization.DecisionDiagram.StagedDP.IsDPFeasibleSeq`,
  `Optimization.DecisionDiagram.StagedDP.length_eq_of_isDPFeasibleSeq`,
  `Optimization.DecisionDiagram.StagedDP.seqCostFrom`,
  `Optimization.DecisionDiagram.StagedDP.seqCost`,
  `Optimization.DecisionDiagram.StagedDP.seqCost_eq_sum_fin`.
- **Reachable states & top-down compilation**:
  `Optimization.DecisionDiagram.StagedDP.reachableStates`,
  `Optimization.DecisionDiagram.StagedDP.mem_reachableStates_iff`,
  `Optimization.DecisionDiagram.TopDownNode`,
  `Optimization.DecisionDiagram.TopDownNode.nodeState?`,
  `Optimization.DecisionDiagram.TopDownNode.ofReachable`,
  `Optimization.DecisionDiagram.topDownNodeEquiv`,
  `Optimization.DecisionDiagram.instFintypeTopDownNode`,
  `Optimization.DecisionDiagram.StagedDP.card_topDownNode`,
  `Optimization.DecisionDiagram.TopDownArc`, `Optimization.DecisionDiagram.topDownArcEquiv`,
  `Optimization.DecisionDiagram.instFintypeTopDownArc`,
  `Optimization.DecisionDiagram.StagedDP.card_topDownArc`,
  `Optimization.DecisionDiagram.StagedDP.topDownDD`.
- **Exactness, state uniqueness & bijections**:
  `Optimization.DecisionDiagram.instIsUniformLayeredDDTopDownDD`,
  `Optimization.DecisionDiagram.StagedDP.eq_of_layer_eq_of_nodeState?_eq`,
  `Optimization.DecisionDiagram.StagedDP.eq_of_mem_layerNodes_of_nodeState?_eq`,
  `Optimization.DecisionDiagram.StagedDP.layerNodesCastSuccEquiv`,
  `Optimization.DecisionDiagram.StagedDP.card_layerNodes_zero`,
  `Optimization.DecisionDiagram.StagedDP.card_layerNodes_last`,
  `Optimization.DecisionDiagram.StagedDP.card_layerNodes_castSucc`,
  `Optimization.DecisionDiagram.StagedDP.isDPFeasibleSeq_pathVals_of_isRootTerminalPath`,
  `Optimization.DecisionDiagram.StagedDP.pathCost_eq_seqCost_of_isRootTerminalPath`,
  `Optimization.DecisionDiagram.StagedDP.dpFeasibleSeqToPath`,
  `Optimization.DecisionDiagram.StagedDP.existsUnique_isRootTerminalPath_of_isDPFeasibleSeq`,
  `Optimization.DecisionDiagram.StagedDP.topDownPathEquiv`,
  `Optimization.DecisionDiagram.StagedDP.topDownArcCost`,
  `Optimization.DecisionDiagram.StagedDP.isExactDDFor_topDownDD`.
- **State coarsening & width reduction**: `Optimization.DecisionDiagram.IsDPCoarsening`,
  `Optimization.DecisionDiagram.IsDPCoarsening.isDPFeasibleSeq_iff`,
  `Optimization.DecisionDiagram.IsDPCoarsening.isDPPrefix_iff`,
  `Optimization.DecisionDiagram.IsDPCoarsening.mem_reachableStates_iff_exists`,
  `Optimization.DecisionDiagram.IsDPCoarsening.reachableStates_eq_image`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_reachableStates_le`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_reachableStates_lt_of_merge`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_layerNodes_le`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_layerNodes_lt_of_merge`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_topDownNode_le`,
  `Optimization.DecisionDiagram.IsDPCoarsening.card_topDownNode_lt_of_merge`.
- **3-stage strict-reduction witness**: `Optimization.DecisionDiagram.knapsackTreeDP`,
  `Optimization.DecisionDiagram.knapsackWeightDP`,
  `Optimization.DecisionDiagram.isDPCoarsening_knapsack`,
  `Optimization.DecisionDiagram.knapsack_coarsening_strict_reduction`.

## References

* Nicolás Casassus, Margarita Castro, Gustavo Angulo, *A Decision Diagram Approach for the
  Parallel Machine Scheduling Problem with Chance Constraints*, arXiv:2504.20889 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization.DecisionDiagram

/-! ### 1. Staged dynamic programming specification -/

/-- Finite-horizon `k`-stage dynamic programming specification with state space `S`, control
alphabet `V`, initial state `init`, stage-indexed finite admissible control sets `dom`, and
stage-indexed transition maps `tran`. -/
@[ext]
structure StagedDP (S V : Type*) (k : ℕ) where
  /-- Initial state at stage `0`. -/
  init : S
  /-- Finite set of admissible controls at stage `l : Fin k` in state `s : S`. -/
  dom : Fin k → S → Finset V
  /-- Next state reached from state `s : S` under control `v : V` at stage `l : Fin k`. -/
  tran : Fin k → S → V → S

namespace StagedDP

section Trajectories
variable {S V : Type*} {k : ℕ}

/-- State reached by applying control list `vs` starting from state `s` at stage `l`, halting once
stage `k` is reached. -/
def dpStateFrom (M : StagedDP S V k) : ℕ → S → List V → S
  | _, s, [] => s
  | l, s, v :: vs =>
    if hl : l < k then M.dpStateFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs else s

lemma dpStateFrom_def (M : StagedDP S V k) (l : ℕ) (s : S) (vs : List V) :
    M.dpStateFrom l s vs =
      match vs with
      | [] => s
      | v :: ws => if hl : l < k then M.dpStateFrom (l + 1) (M.tran ⟨l, hl⟩ s v) ws else s := by
  cases vs <;> rfl

@[simp]
theorem dpStateFrom_nil (M : StagedDP S V k) (l : ℕ) (s : S) : M.dpStateFrom l s [] = s := rfl

/-- One-step transition of `dpStateFrom` when `l < k`. -/
theorem dpStateFrom_cons_of_lt (M : StagedDP S V k) {l : ℕ} (hl : l < k) (s : S) (v : V)
    (vs : List V) :
    M.dpStateFrom l s (v :: vs) = M.dpStateFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs := by
  simp [dpStateFrom, hl]

/-- Beyond the horizon `k ≤ l`, `dpStateFrom` halts at `s`. -/
theorem dpStateFrom_cons_of_ge (M : StagedDP S V k) {l : ℕ} (hl : k ≤ l) (s : S) (v : V)
    (vs : List V) : M.dpStateFrom l s (v :: vs) = s := by
  simp [dpStateFrom, Nat.not_lt.mpr hl]

/-- Single-step evaluation of `dpStateFrom` at stage `l < k`. -/
theorem dpStateFrom_singleton_of_lt (M : StagedDP S V k) {l : ℕ} (hl : l < k) (s : S) (v : V) :
    M.dpStateFrom l s [v] = M.tran ⟨l, hl⟩ s v := by
  rw [M.dpStateFrom_cons_of_lt hl, dpStateFrom_nil]

@[simp]
theorem dpStateFrom_append (M : StagedDP S V k) (l : ℕ) (s : S) (u w : List V) :
    M.dpStateFrom l s (u ++ w) = M.dpStateFrom (l + u.length) (M.dpStateFrom l s u) w := by
  induction u generalizing l s with
  | nil => simp
  | cons v u ih =>
    by_cases hl : l < k
    · simp only [List.cons_append, List.length_cons, M.dpStateFrom_cons_of_lt hl, ih]
      rw [show l + 1 + u.length = l + (u.length + 1) by omega]
    · have hge : k ≤ l := Nat.le_of_not_lt hl
      simp only [List.cons_append, List.length_cons, M.dpStateFrom_cons_of_ge hge]
      cases w with
      | nil => rfl
      | cons x w' => exact (M.dpStateFrom_cons_of_ge (by omega) s x w').symm

/-- Induced DP state `s^{(i)}(vs)` at stage `i : ℕ` along control sequence `vs : List V` starting
from `(0, M.init)`. -/
def dpStateAt (M : StagedDP S V k) (vs : List V) (i : ℕ) : S :=
  M.dpStateFrom 0 M.init (vs.take i)

lemma dpStateAt_def (M : StagedDP S V k) (vs : List V) (i : ℕ) :
    M.dpStateAt vs i = M.dpStateFrom 0 M.init (vs.take i) := rfl

@[simp]
theorem dpStateAt_zero (M : StagedDP S V k) (vs : List V) : M.dpStateAt vs 0 = M.init := rfl

/-- Stage-by-stage state transition recurrence along any control sequence `vs`. -/
theorem dpStateAt_succ (M : StagedDP S V k) {vs : List V} {i : ℕ} (hi : i < vs.length)
    (hik : i < k) :
    M.dpStateAt vs (i + 1) = M.tran ⟨i, hik⟩ (M.dpStateAt vs i) vs[i] := by
  rw [dpStateAt_def, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    dpStateFrom_append, List.length_take_of_le hi.le, Nat.zero_add, ← dpStateAt_def,
    M.dpStateFrom_singleton_of_lt hik]

@[simp]
theorem dpStateAt_length (M : StagedDP S V k) (vs : List V) :
    M.dpStateAt vs vs.length = M.dpStateFrom 0 M.init vs := by
  simp [dpStateAt_def]

/-- Prefix invariance of `dpStateAt`: truncating `vs` at `r ≥ i` leaves stage-`i` state unchanged.
-/
theorem dpStateAt_take (M : StagedDP S V k) (vs : List V) {i r : ℕ} (hir : i ≤ r) :
    M.dpStateAt (vs.take r) i = M.dpStateAt vs i := by
  simp [dpStateAt_def, List.take_take, Nat.min_eq_left hir]

/-! #### Prefix and full-horizon DP feasibility -/

/-- `M.IsDPPrefixFrom l s vs` holds when `vs` is an admissible control prefix starting from state
`s` at stage `l` (`l + vs.length ≤ k` and each control belongs to `M.dom` at the current state). -/
def IsDPPrefixFrom (M : StagedDP S V k) : ℕ → S → List V → Prop
  | l, _, [] => l ≤ k
  | l, s, v :: vs =>
    ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPPrefixFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs

lemma isDPPrefixFrom_def (M : StagedDP S V k) (l : ℕ) (s : S) (vs : List V) :
    M.IsDPPrefixFrom l s vs =
      match vs with
      | [] => l ≤ k
      | v :: ws =>
        ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPPrefixFrom (l + 1) (M.tran ⟨l, hl⟩ s v) ws := by
  cases vs <;> rfl

@[simp, grind =]
theorem isDPPrefixFrom_nil_iff (M : StagedDP S V k) {l : ℕ} {s : S} :
    M.IsDPPrefixFrom l s [] ↔ l ≤ k := Iff.rfl

@[simp, grind =]
theorem isDPPrefixFrom_cons_iff (M : StagedDP S V k) {l : ℕ} {s : S} {v : V} {vs : List V} :
    M.IsDPPrefixFrom l s (v :: vs) ↔
      ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPPrefixFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs :=
  Iff.rfl

/-- Every admissible prefix from stage `l` satisfies `l + vs.length ≤ k`. -/
theorem add_length_le_of_isDPPrefixFrom {M : StagedDP S V k} {l : ℕ} {s : S} {vs : List V}
    (h : M.IsDPPrefixFrom l s vs) : l + vs.length ≤ k := by
  induction vs generalizing l s with
  | nil => simpa using h
  | cons v vs ih =>
    obtain ⟨hl, _, hrest⟩ := h
    have hle := ih hrest
    simp only [List.length_cons]
    omega

@[simp]
theorem isDPPrefixFrom_append_iff (M : StagedDP S V k) {l : ℕ} {s : S} {u w : List V} :
    M.IsDPPrefixFrom l s (u ++ w) ↔
      M.IsDPPrefixFrom l s u ∧ M.IsDPPrefixFrom (l + u.length) (M.dpStateFrom l s u) w := by
  induction u generalizing l s with
  | nil =>
    simp only [List.nil_append, isDPPrefixFrom_nil_iff, List.length_nil, Nat.add_zero,
      dpStateFrom_nil]
    exact ⟨fun hw ↦ ⟨by have hle := M.add_length_le_of_isDPPrefixFrom hw; omega, hw⟩,
      fun ⟨_, hw⟩ ↦ hw⟩
  | cons v u ih =>
    simp only [List.cons_append, isDPPrefixFrom_cons_iff, List.length_cons, ih]
    refine ⟨fun ⟨hl, hv, hu, hw⟩ ↦ ⟨⟨hl, hv, hu⟩, ?_⟩, fun ⟨⟨hl, hv, hu⟩, hw⟩ ↦ ⟨hl, hv, hu, ?_⟩⟩
    · rwa [M.dpStateFrom_cons_of_lt hl, show l + (u.length + 1) = l + 1 + u.length by omega]
    · rwa [M.dpStateFrom_cons_of_lt hl, show l + (u.length + 1) = l + 1 + u.length by omega] at hw

/-- `M.IsDPPrefix vs` holds when `vs` is a DP-feasible prefix starting from `(0, M.init)`. -/
def IsDPPrefix (M : StagedDP S V k) (vs : List V) : Prop :=
  M.IsDPPrefixFrom 0 M.init vs

lemma isDPPrefix_def (M : StagedDP S V k) (vs : List V) :
    M.IsDPPrefix vs = M.IsDPPrefixFrom 0 M.init vs := rfl

@[simp, grind =]
theorem isDPPrefix_iff (M : StagedDP S V k) {vs : List V} :
    M.IsDPPrefix vs ↔ M.IsDPPrefixFrom 0 M.init vs := Iff.rfl

/-- The empty control list is a DP-feasible prefix. -/
theorem isDPPrefix_nil (M : StagedDP S V k) : M.IsDPPrefix [] := Nat.zero_le k

/-- Every DP-feasible prefix has length at most `k`. -/
theorem length_le_of_isDPPrefix {M : StagedDP S V k} {vs : List V} (h : M.IsDPPrefix vs) :
    vs.length ≤ k := by simpa using M.add_length_le_of_isDPPrefixFrom h

/-- Snoc decomposition of a DP-feasible prefix `u ++ [v]`. -/
theorem isDPPrefix_concat_iff (M : StagedDP S V k) {u : List V} {v : V} :
    M.IsDPPrefix (u ++ [v]) ↔
      M.IsDPPrefix u ∧
        ∃ hl : u.length < k, v ∈ M.dom ⟨u.length, hl⟩ (M.dpStateFrom 0 M.init u) := by
  rw [isDPPrefix_iff, isDPPrefixFrom_append_iff, Nat.zero_add, ← isDPPrefix_iff]
  simp only [isDPPrefixFrom_cons_iff, isDPPrefixFrom_nil_iff]
  exact ⟨fun ⟨hu, hl, hv, _⟩ ↦ ⟨hu, hl, hv⟩, fun ⟨hu, hl, hv⟩ ↦ ⟨hu, hl, hv, hl⟩⟩

/-- Trajectory characterization of DP-feasible prefixes: `M.IsDPPrefix vs` holds if and only if
`vs.length ≤ k` and `vs[i] ∈ M.dom i (M.dpStateAt vs i)` for every `0 ≤ i < vs.length`. -/
theorem isDPPrefix_iff_forall_getElem (M : StagedDP S V k) {vs : List V} :
    M.IsDPPrefix vs ↔
      ∃ hlen : vs.length ≤ k,
        ∀ (i : ℕ) (hi : i < vs.length),
          vs[i] ∈ M.dom ⟨i, Nat.lt_of_lt_of_le hi hlen⟩ (M.dpStateAt vs i) := by
  induction vs using List.reverseRecOn with
  | nil => simp
  | append_singleton u v ih =>
    rw [isDPPrefix_concat_iff, ih]
    refine ⟨fun ⟨⟨_, hall⟩, hlu, hv⟩ ↦ ⟨by simp; omega, fun i hi ↦ ?_⟩, fun ⟨hlen, hall⟩ ↦ ?_⟩
    · by_cases hiu : i < u.length
      · have hget : (u ++ [v])[i]'hi = u[i] := List.getElem_append_left hiu
        have hst : M.dpStateAt (u ++ [v]) i = M.dpStateAt u i := by
          simp [dpStateAt_def, List.take_append_of_le_length hiu.le]
        rw [hget, hst]
        exact hall i hiu
      · have hieq : i = u.length := by simp at hi; omega
        subst hieq
        have hget : (u ++ [v])[u.length]'hi = v := by simp
        have hst : M.dpStateAt (u ++ [v]) u.length = M.dpStateFrom 0 M.init u := by
          simp [dpStateAt_def]
        rw [hget, hst]
        exact hv
    · have hlu : u.length < k := by simp at hlen; omega
      refine ⟨⟨hlu.le, fun i hiu ↦ ?_⟩, hlu, ?_⟩
      · have hi : i < (u ++ [v]).length := by simp; omega
        have h := hall i hi
        have hget : (u ++ [v])[i]'hi = u[i] := List.getElem_append_left hiu
        have hst : M.dpStateAt (u ++ [v]) i = M.dpStateAt u i := by
          simp [dpStateAt_def, List.take_append_of_le_length hiu.le]
        rwa [hget, hst] at h
      · have hi : u.length < (u ++ [v]).length := by simp
        have h := hall u.length hi
        have hget : (u ++ [v])[u.length]'hi = v := by simp
        have hst : M.dpStateAt (u ++ [v]) u.length = M.dpStateFrom 0 M.init u := by
          simp [dpStateAt_def]
        rwa [hget, hst] at h

/-- `M.IsDPFeasibleFrom l s vs` holds when `vs` is a complete admissible control suffix driving `M`
from state `s` at stage `l` to the terminal horizon `k`. -/
def IsDPFeasibleFrom (M : StagedDP S V k) : ℕ → S → List V → Prop
  | l, _, [] => l = k
  | l, s, v :: vs =>
    ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPFeasibleFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs

lemma isDPFeasibleFrom_def (M : StagedDP S V k) (l : ℕ) (s : S) (vs : List V) :
    M.IsDPFeasibleFrom l s vs =
      match vs with
      | [] => l = k
      | v :: ws =>
        ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPFeasibleFrom (l + 1) (M.tran ⟨l, hl⟩ s v) ws := by
  cases vs <;> rfl

@[simp, grind =]
theorem isDPFeasibleFrom_nil_iff (M : StagedDP S V k) {l : ℕ} {s : S} :
    M.IsDPFeasibleFrom l s [] ↔ l = k := Iff.rfl

@[simp, grind =]
theorem isDPFeasibleFrom_cons_iff (M : StagedDP S V k) {l : ℕ} {s : S} {v : V} {vs : List V} :
    M.IsDPFeasibleFrom l s (v :: vs) ↔
      ∃ hl : l < k, v ∈ M.dom ⟨l, hl⟩ s ∧ M.IsDPFeasibleFrom (l + 1) (M.tran ⟨l, hl⟩ s v) vs :=
  Iff.rfl

/-- Suffix feasibility equals prefix admissibility together with `l + vs.length = k`. -/
theorem isDPFeasibleFrom_iff_isDPPrefixFrom (M : StagedDP S V k) {l : ℕ} {s : S} {vs : List V} :
    M.IsDPFeasibleFrom l s vs ↔ M.IsDPPrefixFrom l s vs ∧ l + vs.length = k := by
  induction vs generalizing l s with
  | nil =>
    simp only [isDPFeasibleFrom_nil_iff, isDPPrefixFrom_nil_iff, List.length_nil, Nat.add_zero]
    omega
  | cons v vs ih =>
    simp only [isDPFeasibleFrom_cons_iff, isDPPrefixFrom_cons_iff, List.length_cons, ih]
    exact ⟨fun ⟨hl, hv, hp, hlen⟩ ↦ ⟨⟨hl, hv, hp⟩, by omega⟩,
      fun ⟨⟨hl, hv, hp⟩, hlen⟩ ↦ ⟨hl, hv, hp, by omega⟩⟩

/-- Every complete admissible suffix from stage `l` satisfies `l + vs.length = k`. -/
theorem add_length_eq_of_isDPFeasibleFrom {M : StagedDP S V k} {l : ℕ} {s : S} {vs : List V}
    (h : M.IsDPFeasibleFrom l s vs) : l + vs.length = k :=
  (M.isDPFeasibleFrom_iff_isDPPrefixFrom.mp h).2

/-- A control sequence `vs : List V` is DP-feasible for `M` (`vs ∈ X(M)`) if it is feasible from
`M.init` at stage `0` through the terminal horizon `k`. -/
def IsDPFeasibleSeq (M : StagedDP S V k) (vs : List V) : Prop :=
  M.IsDPFeasibleFrom 0 M.init vs

lemma isDPFeasibleSeq_def (M : StagedDP S V k) (vs : List V) :
    M.IsDPFeasibleSeq vs = M.IsDPFeasibleFrom 0 M.init vs := rfl

@[simp, grind =]
theorem isDPFeasibleSeq_iff (M : StagedDP S V k) {vs : List V} :
    M.IsDPFeasibleSeq vs ↔ M.IsDPFeasibleFrom 0 M.init vs := Iff.rfl

/-- Full-horizon DP feasibility equals `IsDPPrefix` plus `vs.length = k`. -/
theorem isDPFeasibleSeq_iff_isDPPrefix (M : StagedDP S V k) {vs : List V} :
    M.IsDPFeasibleSeq vs ↔ M.IsDPPrefix vs ∧ vs.length = k := by
  simpa [isDPFeasibleSeq_iff, isDPPrefix_iff] using
    M.isDPFeasibleFrom_iff_isDPPrefixFrom (l := 0) (s := M.init) (vs := vs)

/-- Every DP-feasible sequence for `M : StagedDP S V k` has length `k`. -/
theorem length_eq_of_isDPFeasibleSeq {M : StagedDP S V k} {vs : List V}
    (h : M.IsDPFeasibleSeq vs) : vs.length = k :=
  (M.isDPFeasibleSeq_iff_isDPPrefix.mp h).2

/-- Stage-indexed characterization of full-horizon DP feasibility: `vs` is DP-feasible if and only
if `vs.length = k` and `vs[l] ∈ M.dom l (M.dpStateAt vs l)` for every `l : Fin k`. -/
theorem isDPFeasibleSeq_iff_forall_fin (M : StagedDP S V k) {vs : List V} :
    M.IsDPFeasibleSeq vs ↔
      ∃ hlen : vs.length = k,
        ∀ l : Fin k, vs[l.val]'(by omega) ∈ M.dom l (M.dpStateAt vs l.val) := by
  rw [isDPFeasibleSeq_iff_isDPPrefix, isDPPrefix_iff_forall_getElem]
  exact ⟨fun ⟨⟨_, hall⟩, hlen⟩ ↦ ⟨hlen, fun l ↦ hall l.val (by omega)⟩,
    fun ⟨hlen, hall⟩ ↦ ⟨⟨hlen.le, fun i hi ↦ hall ⟨i, by omega⟩⟩, hlen⟩⟩

/-! #### Stage-additive DP objective -/

/-- Stage-additive cost accumulated from stage `l` and state `s` along control list `vs`. -/
def seqCostFrom (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) : ℕ → S → List V → ℝ
  | _, _, [] => 0
  | l, s, v :: vs =>
    if hl : l < k then
      stageCost ⟨l, hl⟩ s v + M.seqCostFrom stageCost (l + 1) (M.tran ⟨l, hl⟩ s v) vs
    else 0

lemma seqCostFrom_def (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (l : ℕ) (s : S)
    (vs : List V) :
    M.seqCostFrom stageCost l s vs =
      match vs with
      | [] => 0
      | v :: ws =>
        if hl : l < k then
          stageCost ⟨l, hl⟩ s v + M.seqCostFrom stageCost (l + 1) (M.tran ⟨l, hl⟩ s v) ws
        else 0 := by
  cases vs <;> rfl

@[simp]
theorem seqCostFrom_nil (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (l : ℕ) (s : S) :
    M.seqCostFrom stageCost l s [] = 0 := rfl

/-- One-step Bellman cost decomposition along `v :: vs` when `l < k`. -/
theorem seqCostFrom_cons_of_lt (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) {l : ℕ}
    (hl : l < k) (s : S) (v : V) (vs : List V) :
    M.seqCostFrom stageCost l s (v :: vs) =
      stageCost ⟨l, hl⟩ s v + M.seqCostFrom stageCost (l + 1) (M.tran ⟨l, hl⟩ s v) vs := by
  simp [seqCostFrom, hl]

/-- Concatenation additivity of `seqCostFrom` within the horizon `l + u.length ≤ k`. -/
theorem seqCostFrom_append_of_le (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) {l : ℕ}
    (s : S) {u : List V} (hu : l + u.length ≤ k) (w : List V) :
    M.seqCostFrom stageCost l s (u ++ w) =
      M.seqCostFrom stageCost l s u +
        M.seqCostFrom stageCost (l + u.length) (M.dpStateFrom l s u) w := by
  induction u generalizing l s with
  | nil => simp
  | cons v u ih =>
    simp only [List.length_cons] at hu
    have hl : l < k := by omega
    have hstep := ih (l := l + 1) (M.tran ⟨l, hl⟩ s v) (by omega)
    rw [show l + 1 + u.length = l + (u.length + 1) by omega] at hstep
    rw [List.cons_append, List.length_cons, M.seqCostFrom_cons_of_lt stageCost hl,
      M.seqCostFrom_cons_of_lt stageCost hl, M.dpStateFrom_cons_of_lt hl, hstep, add_assoc]

/-- Stage-additive DP objective `f_M(vs) = ∑_{l=0}^{k-1} stageCost l (M.dpStateAt vs l) vs[l]`
evaluated from `(0, M.init)`. -/
def seqCost (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (vs : List V) : ℝ :=
  M.seqCostFrom stageCost 0 M.init vs

lemma seqCost_def (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (vs : List V) :
    M.seqCost stageCost vs = M.seqCostFrom stageCost 0 M.init vs := rfl

@[simp]
theorem seqCost_nil (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) :
    M.seqCost stageCost [] = 0 := rfl

private lemma seqCostFrom_take_eq_sum_fin (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ)
    (vs : List V) :
    ∀ (r : ℕ) (hr : r ≤ vs.length) (hrk : r ≤ k),
      M.seqCostFrom stageCost 0 M.init (vs.take r) =
        ∑ i : Fin r,
          stageCost ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrk⟩ (M.dpStateAt vs i.val)
            (vs[i.val]'(Nat.lt_of_lt_of_le i.isLt hr)) := by
  intro r
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    intro hr hrk
    have hlt_len : r < vs.length := Nat.lt_of_succ_le hr
    have hlt_k : r < k := Nat.lt_of_succ_le hrk
    rw [List.take_add_one, List.getElem?_eq_getElem hlt_len, Option.toList_some,
      M.seqCostFrom_append_of_le stageCost M.init
        (by rw [List.length_take_of_le hlt_len.le]; omega),
      List.length_take_of_le hlt_len.le, Nat.zero_add, ← dpStateAt_def,
      M.seqCostFrom_cons_of_lt stageCost hlt_k, seqCostFrom_nil, add_zero,
      ih hlt_len.le hlt_k.le, Fin.sum_univ_castSucc]
    rfl

/-- Explicit `Fin k` summation formula for `M.seqCost stageCost vs` on any length-`k` control
sequence `vs`. -/
theorem seqCost_eq_sum_fin (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) {vs : List V}
    (hlen : vs.length = k) :
    M.seqCost stageCost vs =
      ∑ l : Fin k, stageCost l (M.dpStateAt vs l.val) (vs[l.val]'(by omega)) := by
  have htake : vs.take k = vs := List.take_of_length_le hlen.le
  conv_lhs => rw [seqCost_def, ← htake]
  exact M.seqCostFrom_take_eq_sum_fin stageCost vs k hlen.symm.le le_rfl

end Trajectories

/-! ### 2. Reachable state sets and top-down state-merging compilation -/

section ReachableStates
variable {S V : Type*} {k : ℕ}

/-- Finite set `R_l(M)` of DP states reachable from `M.init` in `l` admissible transitions
(`0 ≤ l ≤ k`). -/
noncomputable def reachableStates (M : StagedDP S V k) : ∀ l : ℕ, l ≤ k → Finset S
  | 0, _ => {M.init}
  | l + 1, hl =>
    @Finset.biUnion S S (Classical.decEq S) (M.reachableStates l (Nat.le_of_succ_le hl)) fun s ↦
      @Finset.image V S (Classical.decEq S) (M.tran ⟨l, hl⟩ s) (M.dom ⟨l, hl⟩ s)

@[simp]
theorem reachableStates_zero (M : StagedDP S V k) (hl : 0 ≤ k) :
    M.reachableStates 0 hl = {M.init} := rfl

/-- Recursive step equation for `Optimization.DecisionDiagram.StagedDP.reachableStates`. -/
theorem reachableStates_succ (M : StagedDP S V k) (l : ℕ) (hl : l + 1 ≤ k) :
    M.reachableStates (l + 1) hl =
      @Finset.biUnion S S (Classical.decEq S) (M.reachableStates l (Nat.le_of_succ_le hl)) fun s ↦
        @Finset.image V S (Classical.decEq S) (M.tran ⟨l, hl⟩ s) (M.dom ⟨l, hl⟩ s) := rfl

/-- Membership characterization for layer `0` reachable states: `s ∈ R_0(M) ↔ s = M.init`. -/
@[grind =]
theorem mem_reachableStates_zero_iff (M : StagedDP S V k) (hl : 0 ≤ k) {s : S} :
    s ∈ M.reachableStates 0 hl ↔ s = M.init := Finset.mem_singleton

/-- Membership characterization for `M.reachableStates (l + 1) hl`. -/
theorem mem_reachableStates_succ_iff (M : StagedDP S V k) {l : ℕ} (hl : l + 1 ≤ k) {t : S} :
    t ∈ M.reachableStates (l + 1) hl ↔
      ∃ s ∈ M.reachableStates l (Nat.le_of_succ_le hl),
        ∃ v ∈ M.dom ⟨l, hl⟩ s, M.tran ⟨l, hl⟩ s v = t := by
  classical
  rw [reachableStates_succ]
  simp

/-- The initial state belongs to layer `0` reachable states `R_0(M)`. -/
theorem init_mem_reachableStates_zero (M : StagedDP S V k) (hl : 0 ≤ k := Nat.zero_le k) :
    M.init ∈ M.reachableStates 0 hl := Finset.mem_singleton_self M.init

/-- Applying an admissible control `v ∈ M.dom ⟨l, hlt⟩ s` to `s ∈ R_l(M)` lands in `R_{l+1}(M)`. -/
theorem tran_mem_reachableStates_succ {M : StagedDP S V k} {l : ℕ} (hl : l + 1 ≤ k) {s : S}
    (hs : s ∈ M.reachableStates l (Nat.le_of_succ_le hl)) {v : V} (hv : v ∈ M.dom ⟨l, hl⟩ s) :
    M.tran ⟨l, hl⟩ s v ∈ M.reachableStates (l + 1) hl :=
  (M.mem_reachableStates_succ_iff hl).mpr ⟨s, hs, v, hv, rfl⟩

/-- Exact trajectory characterization of `R_l(M)`: `s ∈ M.reachableStates l hl` if and only if
some admissible `l`-step prefix `vs` drives `(0, M.init)` to `s`. -/
theorem mem_reachableStates_iff (M : StagedDP S V k) {l : ℕ} (hl : l ≤ k) {s : S} :
    s ∈ M.reachableStates l hl ↔
      ∃ vs : List V, vs.length = l ∧ M.IsDPPrefix vs ∧ M.dpStateFrom 0 M.init vs = s := by
  induction l generalizing s with
  | zero =>
    rw [mem_reachableStates_zero_iff]
    refine ⟨fun hs ↦ ⟨[], rfl, M.isDPPrefix_nil, hs.symm⟩, fun ⟨vs, hlen, _, hst⟩ ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp hlen, dpStateFrom_nil] at hst
    exact hst.symm
  | succ l ih =>
    rw [M.mem_reachableStates_succ_iff hl]
    refine ⟨fun ⟨t, ht, v, hv, htran⟩ ↦ ?_, fun ⟨vs, hlen, hpref, hst⟩ ↦ ?_⟩
    · obtain ⟨u, hulen, hupref, hust⟩ := (ih (Nat.le_of_succ_le hl)).mp ht
      refine ⟨u ++ [v], by simp [hulen], ?_, ?_⟩
      · rw [isDPPrefix_concat_iff]
        exact ⟨hupref, hulen ▸ hl, by simpa [hulen, hust] using hv⟩
      · rw [dpStateFrom_append, Nat.zero_add, hust, hulen, M.dpStateFrom_singleton_of_lt hl, htran]
    · induction vs using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton u v _ =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        rw [isDPPrefix_concat_iff] at hpref
        obtain ⟨hupref, _, hv⟩ := hpref
        have hv' : v ∈ M.dom ⟨l, hl⟩ (M.dpStateFrom 0 M.init u) := by simpa [hlen] using hv
        refine ⟨M.dpStateFrom 0 M.init u,
          (ih (Nat.le_of_succ_le hl)).mpr ⟨u, hlen, hupref, rfl⟩, v, hv', ?_⟩
        rw [dpStateFrom_append, Nat.zero_add, hlen, M.dpStateFrom_singleton_of_lt hl] at hst
        exact hst

/-- The terminal state of any DP-feasible prefix `vs` lies in `M.reachableStates vs.length _`. -/
theorem dpStateFrom_mem_reachableStates_of_isDPPrefix {M : StagedDP S V k} {vs : List V}
    (hvs : M.IsDPPrefix vs) :
    M.dpStateFrom 0 M.init vs ∈ M.reachableStates vs.length (M.length_le_of_isDPPrefix hvs) :=
  (M.mem_reachableStates_iff _).mpr ⟨vs, rfl, hvs, rfl⟩

/-- Every intermediate trajectory state along a DP-feasible prefix belongs to `R_l(M)`. -/
theorem dpStateAt_mem_reachableStates_of_isDPPrefix {M : StagedDP S V k} {vs : List V}
    (hvs : M.IsDPPrefix vs) {l : ℕ} (hl : l ≤ vs.length) :
    M.dpStateAt vs l ∈ M.reachableStates l (hl.trans (M.length_le_of_isDPPrefix hvs)) := by
  have hsplit : vs = vs.take l ++ vs.drop l := (List.take_append_drop l vs).symm
  have hvs' : M.IsDPPrefixFrom 0 M.init (vs.take l ++ vs.drop l) := hsplit ▸ hvs
  have htake : M.IsDPPrefix (vs.take l) := (M.isDPPrefixFrom_append_iff.mp hvs').1
  exact (M.mem_reachableStates_iff _).mpr ⟨vs.take l, List.length_take_of_le hl, htake, rfl⟩

/-- Every stage state along a full DP-feasible sequence belongs to `R_l(M)`. -/
theorem dpStateAt_mem_reachableStates_of_isDPFeasibleSeq {M : StagedDP S V k} {vs : List V}
    (hvs : M.IsDPFeasibleSeq vs) {l : ℕ} (hl : l ≤ k) :
    M.dpStateAt vs l ∈ M.reachableStates l hl := by
  obtain ⟨hpref, hlen⟩ := M.isDPFeasibleSeq_iff_isDPPrefix.mp hvs
  exact M.dpStateAt_mem_reachableStates_of_isDPPrefix hpref (hlen.symm ▸ hl)

end ReachableStates

end StagedDP

/-! #### Top-down nodes, arcs, finiteness, and compiled decision diagram -/

/-- Nodes of the canonical top-down state-merging decision diagram `D(M)` of `M : StagedDP S V k`:
a unique `root` node at layer `0`, one intermediate node `mid l hl s` per intermediate layer
`l : Fin k` (`0 < l.val`) and reachable state `s ∈ R_l(M)`, and a unique `terminal` node at layer
`k`. -/
inductive TopDownNode {S V : Type*} {k : ℕ} (M : StagedDP S V k)
  /-- Distinguished root node `(0, M.init)` at layer `0`. -/
  | root : TopDownNode M
  /-- Intermediate node `(l, s)` at layer `1 ≤ l ≤ k - 1` carrying reachable state `s ∈ R_l(M)`. -/
  | mid (l : Fin k) (hl : 0 < l.val) (s : M.reachableStates l.val l.isLt.le) : TopDownNode M
  /-- Distinguished terminal node `(k, ⋆)` at layer `k`. -/
  | terminal : TopDownNode M

namespace TopDownNode
variable {S V : Type*} {k : ℕ} {M : StagedDP S V k}

/-- DP state carried by a node of `TopDownNode M` (`some M.init` at `root`, `some s.1` at an
intermediate node `mid l hl s`, and `none` at `terminal`). -/
def nodeState? : TopDownNode M → Option S
  | .root => some M.init
  | .mid _ _ s => some s.val
  | .terminal => none

lemma nodeState?_def (n : TopDownNode M) :
    n.nodeState? =
      match n with
      | .root => some M.init
      | .mid _ _ s => some s.val
      | .terminal => none := by
  cases n <;> rfl

@[simp, grind =]
theorem nodeState?_root : (TopDownNode.root : TopDownNode M).nodeState? = some M.init := rfl

@[simp, grind =]
theorem nodeState?_mid (l : Fin k) (hl : 0 < l.val) (s : M.reachableStates l.val l.isLt.le) :
    (TopDownNode.mid l hl s).nodeState? = some s.val := rfl

@[simp, grind =]
theorem nodeState?_terminal : (TopDownNode.terminal : TopDownNode M).nodeState? = none := rfl

/-- Canonical node `(l, s)` at decision stage `l : Fin k` (`0 ≤ l < k`) associated with reachable
state `s ∈ R_l(M)`: maps stage `0` to `root` and stages `0 < l.val` to `mid l hl s`. -/
def ofReachable (l : Fin k) (s : M.reachableStates l.val l.isLt.le) : TopDownNode M :=
  if hl : 0 < l.val then .mid l hl s else .root

lemma ofReachable_def (l : Fin k) (s : M.reachableStates l.val l.isLt.le) :
    ofReachable l s = if hl : 0 < l.val then .mid l hl s else .root := rfl

@[simp]
theorem ofReachable_of_pos {l : Fin k} (hl : 0 < l.val)
    (s : M.reachableStates l.val l.isLt.le) : ofReachable l s = .mid l hl s := by
  simp [ofReachable, hl]

@[simp]
theorem ofReachable_of_val_eq_zero {l : Fin k} (hl : l.val = 0)
    (s : M.reachableStates l.val l.isLt.le) : ofReachable l s = .root := by
  simp [ofReachable, hl]

@[simp]
theorem nodeState?_ofReachable (l : Fin k) (s : M.reachableStates l.val l.isLt.le) :
    (ofReachable l s).nodeState? = some s.val := by
  by_cases hl : 0 < l.val
  · simp [ofReachable_of_pos hl]
  · have hl0 : l.val = 0 := by omega
    have hs : s.val = M.init := by simpa [hl0] using s.property
    simp [hl0, hs]

@[simp]
theorem ofReachable_ne_terminal (l : Fin k) (s : M.reachableStates l.val l.isLt.le) :
    ofReachable l s ≠ .terminal := by
  by_cases hl : 0 < l.val <;> simp [ofReachable_def, hl]

end TopDownNode

/-- Structural equivalence decomposing `TopDownNode M` into `root`, intermediate reachable-state
pairs `(l, s)` with `0 < l.val`, and `terminal`. -/
def topDownNodeEquiv {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    TopDownNode M ≃
      Unit ⊕ ((l : {l : Fin k // 0 < l.val}) × M.reachableStates l.val.val l.val.isLt.le) ⊕
        Unit where
  toFun
    | .root => Sum.inl ()
    | .mid l hl s => Sum.inr (Sum.inl ⟨⟨l, hl⟩, s⟩)
    | .terminal => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl ⟨⟨l, hl⟩, s⟩) => .mid l hl s
    | Sum.inr (Sum.inr ()) => .terminal
  left_inv := by rintro (_ | ⟨l, hl, s⟩ | _) <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟨l, hl⟩, s⟩ | ⟨⟩) <;> rfl

/-- Finite-type instance on `TopDownNode M`, requiring no finiteness assumption on `S` or `V`. -/
noncomputable instance instFintypeTopDownNode {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    Fintype (TopDownNode M) := by
  classical
  exact Fintype.ofEquiv _ (topDownNodeEquiv M).symm

/-- Exact node-count formula for `TopDownNode M`: `2` (root and terminal) plus the sum of reachable
state set cardinalities across intermediate layers `1 ≤ l ≤ k - 1`. -/
theorem StagedDP.card_topDownNode {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    Fintype.card (TopDownNode M) =
      2 + ∑ l : {l : Fin k // 0 < l.val}, (M.reachableStates l.val.val l.val.isLt.le).card := by
  classical
  rw [Fintype.card_congr (topDownNodeEquiv M), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  omega

/-- Transition arcs `{(l, s, v) : l ∈ Fin k, s ∈ R_l(M), v ∈ dom_l(s)}` of the canonical top-down
state-merging decision diagram `D(M)`. -/
structure TopDownArc {S V : Type*} {k : ℕ} (M : StagedDP S V k) where
  /-- Decision stage `l : Fin k` of the transition. -/
  stage : Fin k
  /-- Reachable source state `s ∈ R_l(M)` at stage `stage`. -/
  srcState : M.reachableStates stage.val stage.isLt.le
  /-- Admissible control decision `v ∈ M.dom stage s` taken on this arc. -/
  control : M.dom stage srcState.val

/-- Extensionality for `Optimization.DecisionDiagram.TopDownArc` via underlying stage, state, and
control values. -/
theorem TopDownArc.ext {S V : Type*} {k : ℕ} {M : StagedDP S V k} {a b : TopDownArc M}
    (hstage : a.stage = b.stage) (hstate : a.srcState.val = b.srcState.val)
    (hctrl : a.control.val = b.control.val) : a = b := by
  rcases a with ⟨stage₁, src₁, ctrl₁⟩
  rcases b with ⟨stage₂, src₂, ctrl₂⟩
  simp only at hstage hstate hctrl
  subst hstage
  cases Subtype.ext hstate; cases Subtype.ext hctrl; rfl

/-- Structural equivalence identifying `TopDownArc M` with the dependent sigma type of valid
`(stage, srcState, control)` triples. -/
def topDownArcEquiv {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    TopDownArc M ≃ (l : Fin k) × (s : M.reachableStates l.val l.isLt.le) × M.dom l s.val where
  toFun a := ⟨a.stage, a.srcState, a.control⟩
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Finite-type instance on `TopDownArc M`, requiring no finiteness assumption on `S` or `V`. -/
noncomputable instance instFintypeTopDownArc {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    Fintype (TopDownArc M) := by
  classical
  exact Fintype.ofEquiv _ (topDownArcEquiv M).symm

/-- Exact arc-count formula for `TopDownArc M`. -/
theorem StagedDP.card_topDownArc {S V : Type*} {k : ℕ} (M : StagedDP S V k) :
    Fintype.card (TopDownArc M) =
      ∑ l : Fin k, ∑ s : M.reachableStates l.val l.isLt.le, (M.dom l s.val).card := by
  classical
  rw [Fintype.card_congr (topDownArcEquiv M), Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_coe]

namespace StagedDP

section TopDownDD
variable {S V : Type*} {k : ℕ}

/-- Canonical top-down state-merging decision diagram `D(M)` compiled from `M : StagedDP S V k`
(`0 < k`). -/
noncomputable def topDownDD (M : StagedDP S V k) (_hk : 0 < k) :
    ArcLayeredDD (TopDownNode M) (TopDownArc M) V k where
  layer
    | .root => 0
    | .mid l _ _ => l.castSucc
    | .terminal => Fin.last k
  root := .root
  terminal := .terminal
  arcOut a := TopDownNode.ofReachable a.stage a.srcState
  arcIn a :=
    if hnext : a.stage.val + 1 < k then
      TopDownNode.ofReachable ⟨a.stage.val + 1, hnext⟩
        ⟨M.tran a.stage a.srcState.val a.control.val,
          M.tran_mem_reachableStates_succ hnext.le a.srcState.property a.control.property⟩
    else
      .terminal
  arcVal a := a.control.val

@[simp]
theorem topDownDD_root (M : StagedDP S V k) (hk : 0 < k) : (M.topDownDD hk).root = .root := rfl

@[simp]
theorem topDownDD_terminal (M : StagedDP S V k) (hk : 0 < k) :
    (M.topDownDD hk).terminal = .terminal := rfl

@[simp]
theorem topDownDD_layer_root (M : StagedDP S V k) (hk : 0 < k) :
    (M.topDownDD hk).layer .root = 0 := rfl

@[simp]
theorem topDownDD_layer_mid (M : StagedDP S V k) (hk : 0 < k) (l : Fin k) (hl : 0 < l.val)
    (s : M.reachableStates l.val l.isLt.le) :
    (M.topDownDD hk).layer (.mid l hl s) = l.castSucc := rfl

@[simp]
theorem topDownDD_layer_terminal (M : StagedDP S V k) (hk : 0 < k) :
    (M.topDownDD hk).layer .terminal = Fin.last k := rfl

@[simp]
theorem topDownDD_layer_ofReachable (M : StagedDP S V k) (hk : 0 < k) (l : Fin k)
    (s : M.reachableStates l.val l.isLt.le) :
    (M.topDownDD hk).layer (TopDownNode.ofReachable l s) = l.castSucc := by
  by_cases hl : 0 < l.val
  · simp [TopDownNode.ofReachable_of_pos hl]
  · have hl0 : l.val = 0 := by omega
    ext; simp [hl0]

@[simp]
theorem topDownDD_arcOut (M : StagedDP S V k) (hk : 0 < k) (a : TopDownArc M) :
    (M.topDownDD hk).arcOut a = TopDownNode.ofReachable a.stage a.srcState := rfl

/-- Incoming node of arc `a` in `M.topDownDD hk`: either the successor reachable-state node at
stage `a.stage + 1` or `.terminal` at the final stage. -/
theorem topDownDD_arcIn (M : StagedDP S V k) (hk : 0 < k) (a : TopDownArc M) :
    (M.topDownDD hk).arcIn a =
      if hnext : a.stage.val + 1 < k then
        TopDownNode.ofReachable ⟨a.stage.val + 1, hnext⟩
          ⟨M.tran a.stage a.srcState.val a.control.val,
            M.tran_mem_reachableStates_succ hnext.le a.srcState.property a.control.property⟩
      else
        .terminal := rfl

@[simp]
theorem topDownDD_arcVal (M : StagedDP S V k) (hk : 0 < k) (a : TopDownArc M) :
    (M.topDownDD hk).arcVal a = a.control.val := rfl

/-- `TopDownNode.ofReachable` is globally injective across all stages `l : Fin k` and reachable
states `s ∈ R_l(M)`. -/
theorem ofReachable_inj {M : StagedDP S V k} {l₁ l₂ : Fin k}
    {s₁ : M.reachableStates l₁.val l₁.isLt.le} {s₂ : M.reachableStates l₂.val l₂.isLt.le}
    (h : TopDownNode.ofReachable l₁ s₁ = TopDownNode.ofReachable l₂ s₂) :
    l₁ = l₂ ∧ s₁.val = s₂.val := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) l₁.isLt
  have hlayer := congrArg (M.topDownDD hk).layer h
  rw [M.topDownDD_layer_ofReachable hk, M.topDownDD_layer_ofReachable hk] at hlayer
  have hst := congrArg TopDownNode.nodeState? h
  rw [TopDownNode.nodeState?_ofReachable, TopDownNode.nodeState?_ofReachable,
    Option.some.injEq] at hst
  exact ⟨Fin.castSucc_inj.mp hlayer, hst⟩

end TopDownDD

end StagedDP

/-! ### 3. Top-down diagram exactness, state uniqueness, and path bijections -/

/-- The canonical top-down state-merging decision diagram `M.topDownDD hk` is a uniformly layered
decision diagram. -/
instance instIsUniformLayeredDDTopDownDD {S V : Type*} {k : ℕ} (M : StagedDP S V k)
    (hk : 0 < k) : IsUniformLayeredDD (M.topDownDD hk) where
  pos_layers := hk
  layer_root := rfl
  layer_terminal := rfl
  eq_root_of_layer_zero := by
    rintro (_ | ⟨l, hl, _⟩ | _) h
    · rfl
    · have hv := congrArg Fin.val h
      simp only [StagedDP.topDownDD_layer_mid, Fin.val_castSucc, Fin.val_zero] at hv
      omega
    · have hv := congrArg Fin.val h
      simp only [StagedDP.topDownDD_layer_terminal, Fin.val_last, Fin.val_zero] at hv
      omega
  eq_terminal_of_layer_last := by
    rintro (_ | ⟨l, _, _⟩ | _) h
    · have hv := congrArg Fin.val h
      simp only [StagedDP.topDownDD_layer_root, Fin.val_zero, Fin.val_last] at hv
      omega
    · have hv := congrArg Fin.val h
      simp only [StagedDP.topDownDD_layer_mid, Fin.val_castSucc, Fin.val_last] at hv
      exact absurd hv (Nat.ne_of_lt l.isLt)
    · rfl
  layer_arcOut_lt_arcIn a := by
    rw [Fin.lt_def, StagedDP.topDownDD_arcOut, M.topDownDD_layer_ofReachable hk, Fin.val_castSucc,
      M.topDownDD_arcIn hk]
    split_ifs with hnext <;> simp [a.stage.isLt]
  arc_ext_val {a b} hout hval := by
    rw [StagedDP.topDownDD_arcOut, StagedDP.topDownDD_arcOut] at hout
    obtain ⟨hstage, hstate⟩ := StagedDP.ofReachable_inj hout
    exact TopDownArc.ext hstage hstate hval
  layer_arcIn_eq_succ a := by
    rw [StagedDP.topDownDD_arcOut, M.topDownDD_layer_ofReachable hk, Fin.val_castSucc,
      M.topDownDD_arcIn hk]
    split_ifs with hnext
    · simp
    · simp only [StagedDP.topDownDD_layer_terminal, Fin.val_last]
      have hlt := a.stage.isLt
      omega

namespace StagedDP

section ExactnessAndUniqueness
variable {S V : Type*} {k : ℕ}

/-- **Intra-layer state uniqueness**: two nodes in `M.topDownDD hk` on the same layer carrying the
same `nodeState?` are identical. -/
theorem eq_of_layer_eq_of_nodeState?_eq (M : StagedDP S V k) (hk : 0 < k) {n₁ n₂ : TopDownNode M}
    (hlayer : (M.topDownDD hk).layer n₁ = (M.topDownDD hk).layer n₂)
    (hstate : n₁.nodeState? = n₂.nodeState?) : n₁ = n₂ := by
  rcases n₁ with _ | ⟨l₁, hl₁, s₁⟩ | _ <;> rcases n₂ with _ | ⟨l₂, hl₂, s₂⟩ | _
  · rfl
  · have hv := congrArg Fin.val hlayer; simp at hv; omega
  · simp at hstate
  · have hv := congrArg Fin.val hlayer; simp at hv; omega
  · simp only [topDownDD_layer_mid, Fin.castSucc_inj] at hlayer; subst hlayer
    simp only [TopDownNode.nodeState?_mid, Option.some.injEq] at hstate
    exact congrArg (TopDownNode.mid l₁ hl₁) (Subtype.ext hstate)
  · simp at hstate
  · simp at hstate
  · simp at hstate
  · rfl

/-- **Intra-layer state uniqueness on `layerNodes`**: any two nodes in
`(M.topDownDD hk).layerNodes j` with equal `nodeState?` are equal. -/
theorem eq_of_mem_layerNodes_of_nodeState?_eq (M : StagedDP S V k) (hk : 0 < k) {j : Fin (k + 1)}
    {n₁ n₂ : TopDownNode M} (hn₁ : n₁ ∈ (M.topDownDD hk).layerNodes j)
    (hn₂ : n₂ ∈ (M.topDownDD hk).layerNodes j) (hstate : n₁.nodeState? = n₂.nodeState?) :
    n₁ = n₂ := by
  rw [ArcLayeredDD.mem_layerNodes_iff] at hn₁ hn₂
  exact M.eq_of_layer_eq_of_nodeState?_eq hk (hn₁.trans hn₂.symm) hstate

/-- Explicit bijection between `(M.topDownDD hk).layerNodes l.castSucc` and the reachable state set
`M.reachableStates l.val l.isLt.le` for any decision stage `l : Fin k`. -/
noncomputable def layerNodesCastSuccEquiv (M : StagedDP S V k) (hk : 0 < k) (l : Fin k) :
    ↥((M.topDownDD hk).layerNodes l.castSucc) ≃ ↥(M.reachableStates l.val l.isLt.le) where
  toFun n :=
    ⟨match n.val with
      | .root => M.init
      | .mid _ _ s' => s'.val
      | .terminal => M.init,
     by
      have h := (ArcLayeredDD.mem_layerNodes_iff (M.topDownDD hk)).mp n.property
      rcases n with ⟨_ | ⟨l', _, s'⟩ | _, _⟩
      · have hl0 : l = ⟨0, hk⟩ := Fin.ext (by simpa using (congrArg Fin.val h).symm)
        exact hl0 ▸ M.init_mem_reachableStates_zero _
      · exact Fin.castSucc_inj.mp h ▸ s'.property
      · exact absurd (by simpa using (congrArg Fin.val h).symm : l.val = k) (Nat.ne_of_lt l.isLt)⟩
  invFun s :=
    ⟨TopDownNode.ofReachable l s,
      (ArcLayeredDD.mem_layerNodes_iff (M.topDownDD hk)).mpr
        (M.topDownDD_layer_ofReachable hk l s)⟩
  left_inv := by
    rintro ⟨n, hn⟩
    apply Subtype.ext
    have hlayer : (M.topDownDD hk).layer n = l.castSucc :=
      (ArcLayeredDD.mem_layerNodes_iff (M.topDownDD hk)).mp hn
    refine M.eq_of_layer_eq_of_nodeState?_eq hk
      ((M.topDownDD_layer_ofReachable hk l _).trans hlayer.symm) ?_
    rw [TopDownNode.nodeState?_ofReachable]
    rcases n with _ | ⟨l', hl', s'⟩ | _
    · rfl
    · rfl
    · exact absurd (by simpa using (congrArg Fin.val hlayer).symm : l.val = k) (Nat.ne_of_lt l.isLt)
  right_inv s := by
    apply Subtype.ext
    by_cases hl : 0 < l.val
    · simp [TopDownNode.ofReachable_of_pos hl]
    · have hl0 : l.val = 0 := by omega
      have hmem := s.property
      simp only [hl0, mem_reachableStates_zero_iff] at hmem
      simp [TopDownNode.ofReachable_of_val_eq_zero hl0, hmem]

@[simp]
theorem nodeState?_layerNodesCastSuccEquiv (M : StagedDP S V k) (hk : 0 < k) (l : Fin k)
    (n : ↥((M.topDownDD hk).layerNodes l.castSucc)) :
    some (M.layerNodesCastSuccEquiv hk l n).val = n.val.nodeState? := by
  rcases n with ⟨_ | ⟨l', hl', s'⟩ | _, hn⟩
  · rfl
  · rfl
  · have h := (ArcLayeredDD.mem_layerNodes_iff (M.topDownDD hk)).mp hn
    exact absurd (by simpa using (congrArg Fin.val h).symm : l.val = k) (Nat.ne_of_lt l.isLt)

/-- Layer `0` of `M.topDownDD hk` contains exactly `1` node (`root`). -/
theorem card_layerNodes_zero (M : StagedDP S V k) (hk : 0 < k) :
    ((M.topDownDD hk).layerNodes 0).card = 1 := by
  rw [(M.topDownDD hk).layerNodes_zero, Finset.card_singleton]

/-- The final layer `Fin.last k` of `M.topDownDD hk` contains exactly `1` node (`terminal`). -/
theorem card_layerNodes_last (M : StagedDP S V k) (hk : 0 < k) :
    ((M.topDownDD hk).layerNodes (Fin.last k)).card = 1 := by
  rw [(M.topDownDD hk).layerNodes_last, Finset.card_singleton]

/-- Every non-terminal layer `l.castSucc` (`l : Fin k`) of `M.topDownDD hk` has cardinality equal
to `(M.reachableStates l.val l.isLt.le).card`. -/
@[simp]
theorem card_layerNodes_castSucc (M : StagedDP S V k) (hk : 0 < k) (l : Fin k) :
    ((M.topDownDD hk).layerNodes l.castSucc).card = (M.reachableStates l.val l.isLt.le).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (M.layerNodesCastSuccEquiv hk l)

/-! #### Path-to-sequence bijection and exact representation -/

/-- Canonical stage-induced arc cost `c_M(l, s, v) := stageCost l s v` on `TopDownArc M`. -/
def topDownArcCost (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (a : TopDownArc M) : ℝ :=
  stageCost a.stage a.srcState.val a.control.val

lemma topDownArcCost_def (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ) (a : TopDownArc M) :
    M.topDownArcCost stageCost a = stageCost a.stage a.srcState.val a.control.val := rfl

@[simp, grind =]
theorem topDownArcCost_apply (M : StagedDP S V k) (stageCost : Fin k → S → V → ℝ)
    (a : TopDownArc M) :
    M.topDownArcCost stageCost a = stageCost a.stage a.srcState.val a.control.val := rfl

private theorem isArcPath_to_terminal_sound (M : StagedDP S V k) (hk : 0 < k) :
    ∀ (p : List (TopDownArc M)) (l : Fin k) (s : M.reachableStates l.val l.isLt.le),
      (M.topDownDD hk).IsArcPath (TopDownNode.ofReachable l s) .terminal p →
        M.IsDPFeasibleFrom l.val s.val ((M.topDownDD hk).pathVals p) ∧
          ∀ stageCost : Fin k → S → V → ℝ,
            pathCost (M.topDownArcCost stageCost) p =
              M.seqCostFrom stageCost l.val s.val ((M.topDownDD hk).pathVals p) := by
  intro p
  induction p with
  | nil =>
    intro l s hp
    rw [ArcLayeredDD.isArcPath_nil_iff] at hp
    exact absurd hp (TopDownNode.ofReachable_ne_terminal l s)
  | cons a q ih =>
    intro l s hp
    rw [ArcLayeredDD.isArcPath_cons_iff] at hp
    obtain ⟨hout, hq⟩ := hp
    rw [topDownDD_arcOut] at hout
    obtain ⟨hstage, hstate⟩ := ofReachable_inj hout
    have ha_ctrl : a.control.val ∈ M.dom l s.val := by
      simpa [hstage, hstate] using a.control.property
    have hcost_a : ∀ stageCost : Fin k → S → V → ℝ,
        M.topDownArcCost stageCost a = stageCost l s.val a.control.val := fun stageCost ↦ by
      simp [topDownArcCost_apply, hstage, hstate]
    rw [M.topDownDD_arcIn hk] at hq
    split_ifs at hq with hnext
    · have hnext_l : l.val + 1 < k := hstage ▸ hnext
      let sNext : M.reachableStates (l.val + 1) hnext_l.le :=
        ⟨M.tran l s.val a.control.val,
          M.tran_mem_reachableStates_succ hnext_l.le s.property ha_ctrl⟩
      have hnode_eq :
          TopDownNode.ofReachable ⟨a.stage.val + 1, hnext⟩
            ⟨M.tran a.stage a.srcState.val a.control.val,
              M.tran_mem_reachableStates_succ hnext.le a.srcState.property a.control.property⟩ =
            TopDownNode.ofReachable ⟨l.val + 1, hnext_l⟩ sNext := by
        rcases a with ⟨stage, srcState, control⟩
        simp only at hstage hstate ⊢; subst hstage
        cases Subtype.ext hstate; rfl
      rw [hnode_eq] at hq
      obtain ⟨hq_feas, hq_cost⟩ := ih ⟨l.val + 1, hnext_l⟩ sNext hq
      refine ⟨?_, fun stageCost ↦ ?_⟩
      · rw [ArcLayeredDD.pathVals_cons, topDownDD_arcVal, isDPFeasibleFrom_cons_iff]
        exact ⟨l.isLt, ha_ctrl, hq_feas⟩
      · rw [pathCost_cons, ArcLayeredDD.pathVals_cons, topDownDD_arcVal,
          M.seqCostFrom_cons_of_lt stageCost l.isLt, hcost_a stageCost, hq_cost stageCost]
    · have hlast : l.val + 1 = k := by have hlt := l.isLt; omega
      have hq_nil : q = [] := ((M.topDownDD hk).isArcPath_self_iff_nil).mp hq
      subst hq_nil
      refine ⟨?_, fun stageCost ↦ ?_⟩
      · rw [ArcLayeredDD.pathVals_cons, ArcLayeredDD.pathVals_nil, topDownDD_arcVal,
          isDPFeasibleFrom_cons_iff]
        exact ⟨l.isLt, ha_ctrl, hlast⟩
      · rw [pathCost_cons, pathCost_nil, ArcLayeredDD.pathVals_cons,
          ArcLayeredDD.pathVals_nil, topDownDD_arcVal,
          M.seqCostFrom_cons_of_lt stageCost l.isLt, seqCostFrom_nil, hcost_a stageCost]

/-- **Path soundness**: every root-to-terminal path `p` in `M.topDownDD hk` carries a DP-feasible
control sequence `(M.topDownDD hk).pathVals p`. -/
theorem isDPFeasibleSeq_pathVals_of_isRootTerminalPath (M : StagedDP S V k) (hk : 0 < k)
    {p : List (TopDownArc M)} (hp : (M.topDownDD hk).IsRootTerminalPath p) :
    M.IsDPFeasibleSeq ((M.topDownDD hk).pathVals p) := by
  let s0 : M.reachableStates 0 (Nat.zero_le k) := ⟨M.init, M.init_mem_reachableStates_zero _⟩
  have hroot : TopDownNode.ofReachable ⟨0, hk⟩ s0 = (M.topDownDD hk).root := by simp
  rw [ArcLayeredDD.isRootTerminalPath_iff, ← hroot, topDownDD_terminal] at hp
  exact (M.isArcPath_to_terminal_sound hk p ⟨0, hk⟩ s0 hp).1

/-- **Objective preservation**: along any root-to-terminal path `p` in `M.topDownDD hk`, the
additive arc cost under `M.topDownArcCost stageCost` equals `M.seqCost stageCost` on `pathVals p`.
-/
theorem pathCost_eq_seqCost_of_isRootTerminalPath (M : StagedDP S V k) (hk : 0 < k)
    (stageCost : Fin k → S → V → ℝ) {p : List (TopDownArc M)}
    (hp : (M.topDownDD hk).IsRootTerminalPath p) :
    pathCost (M.topDownArcCost stageCost) p =
      M.seqCost stageCost ((M.topDownDD hk).pathVals p) := by
  let s0 : M.reachableStates 0 (Nat.zero_le k) := ⟨M.init, M.init_mem_reachableStates_zero _⟩
  have hroot : TopDownNode.ofReachable ⟨0, hk⟩ s0 = (M.topDownDD hk).root := by simp
  rw [ArcLayeredDD.isRootTerminalPath_iff, ← hroot, topDownDD_terminal] at hp
  exact (M.isArcPath_to_terminal_sound hk p ⟨0, hk⟩ s0 hp).2 stageCost

/-- Canonical suffix arc list in `TopDownArc M` realizing an admissible suffix `vs` from stage `l`
and reachable state `s`. -/
def dpFeasibleFromToPath (M : StagedDP S V k) :
    ∀ (l : ℕ) (hl : l ≤ k) (s : M.reachableStates l hl) (vs : List V),
      M.IsDPFeasibleFrom l s.val vs → List (TopDownArc M)
  | _, _, _, [], _ => []
  | l, _, s, v :: vs, hfeas =>
    have hlt : l < k := let ⟨h, _⟩ := hfeas; h
    have hv : v ∈ M.dom ⟨l, hlt⟩ s.val := let ⟨_, hv, _⟩ := hfeas; hv
    have hrest : M.IsDPFeasibleFrom (l + 1) (M.tran ⟨l, hlt⟩ s.val v) vs :=
      let ⟨_, _, hr⟩ := hfeas; hr
    ⟨⟨l, hlt⟩, ⟨s.val, s.property⟩, ⟨v, hv⟩⟩ ::
      M.dpFeasibleFromToPath (l + 1) (Nat.succ_le_of_lt hlt)
        ⟨M.tran ⟨l, hlt⟩ s.val v,
          M.tran_mem_reachableStates_succ (Nat.succ_le_of_lt hlt) s.property hv⟩
        vs hrest

private theorem pathVals_dpFeasibleFromToPath (M : StagedDP S V k) (hk : 0 < k) :
    ∀ (l : ℕ) (hl : l ≤ k) (s : M.reachableStates l hl) (vs : List V)
      (hfeas : M.IsDPFeasibleFrom l s.val vs),
      (M.topDownDD hk).pathVals (M.dpFeasibleFromToPath l hl s vs hfeas) = vs := by
  intro l hl s vs
  induction vs generalizing l s with
  | nil => intro _; simp [dpFeasibleFromToPath]
  | cons v vs ih =>
    intro hfeas
    simp only [dpFeasibleFromToPath, ArcLayeredDD.pathVals_cons, topDownDD_arcVal,
      List.cons.injEq, true_and]
    exact ih _ _ _ _

private theorem isArcPath_dpFeasibleFromToPath (M : StagedDP S V k) (hk : 0 < k) :
    ∀ (l : ℕ) (hlt : l < k) (s : M.reachableStates l hlt.le) (vs : List V)
      (hfeas : M.IsDPFeasibleFrom l s.val vs),
      (M.topDownDD hk).IsArcPath (TopDownNode.ofReachable ⟨l, hlt⟩ s) .terminal
        (M.dpFeasibleFromToPath l hlt.le s vs hfeas) := by
  intro l hlt s vs
  induction vs generalizing l s with
  | nil =>
    intro hfeas
    rw [isDPFeasibleFrom_nil_iff] at hfeas
    omega
  | cons v vs ih =>
    intro hfeas
    have hv : v ∈ M.dom ⟨l, hlt⟩ s.val := let ⟨_, hv, _⟩ := hfeas; hv
    have hrest : M.IsDPFeasibleFrom (l + 1) (M.tran ⟨l, hlt⟩ s.val v) vs :=
      let ⟨_, _, hr⟩ := hfeas; hr
    simp only [dpFeasibleFromToPath, ArcLayeredDD.isArcPath_cons_iff, topDownDD_arcOut,
      true_and]
    rw [M.topDownDD_arcIn hk]
    split_ifs with hnext
    · exact ih (l + 1) hnext
        ⟨M.tran ⟨l, hlt⟩ s.val v,
          M.tran_mem_reachableStates_succ (Nat.succ_le_of_lt hlt) s.property hv⟩
        hrest
    · have hnext' : ¬ l + 1 < k := hnext
      have hlen := M.add_length_eq_of_isDPFeasibleFrom hrest
      have hvs_nil : vs = [] := List.length_eq_zero_iff.mp (by omega)
      subst hvs_nil
      simp [dpFeasibleFromToPath]

/-- Canonical root-to-terminal path `((0, s^(0)(vs), vs_0), ..., (k - 1, s^(k-1)(vs), vs_{k-1}))`
realizing a DP-feasible control sequence `vs`. -/
def dpFeasibleSeqToPath (M : StagedDP S V k) {vs : List V} (hvs : M.IsDPFeasibleSeq vs) :
    List (TopDownArc M) :=
  M.dpFeasibleFromToPath 0 (Nat.zero_le k) ⟨M.init, M.init_mem_reachableStates_zero _⟩ vs hvs

/-- `M.dpFeasibleSeqToPath hvs` is a valid root-to-terminal path in `M.topDownDD hk`. -/
theorem isRootTerminalPath_dpFeasibleSeqToPath (M : StagedDP S V k) (hk : 0 < k) {vs : List V}
    (hvs : M.IsDPFeasibleSeq vs) :
    (M.topDownDD hk).IsRootTerminalPath (M.dpFeasibleSeqToPath hvs) := by
  rw [ArcLayeredDD.isRootTerminalPath_iff, topDownDD_root, topDownDD_terminal]
  have h := M.isArcPath_dpFeasibleFromToPath hk 0 hk
    ⟨M.init, M.init_mem_reachableStates_zero _⟩ vs hvs
  rwa [TopDownNode.ofReachable_of_val_eq_zero rfl] at h

@[simp]
theorem pathVals_dpFeasibleSeqToPath (M : StagedDP S V k) (hk : 0 < k) {vs : List V}
    (hvs : M.IsDPFeasibleSeq vs) :
    (M.topDownDD hk).pathVals (M.dpFeasibleSeqToPath hvs) = vs :=
  M.pathVals_dpFeasibleFromToPath hk 0 (Nat.zero_le k)
    ⟨M.init, M.init_mem_reachableStates_zero _⟩ vs hvs

/-- **Existence and uniqueness**: every DP-feasible control sequence `vs` is realized by a unique
root-to-terminal path in `M.topDownDD hk`. -/
theorem existsUnique_isRootTerminalPath_of_isDPFeasibleSeq (M : StagedDP S V k) (hk : 0 < k)
    {vs : List V} (hvs : M.IsDPFeasibleSeq vs) :
    ∃! p : List (TopDownArc M),
      (M.topDownDD hk).IsRootTerminalPath p ∧ (M.topDownDD hk).pathVals p = vs := by
  refine ⟨M.dpFeasibleSeqToPath hvs,
    ⟨M.isRootTerminalPath_dpFeasibleSeqToPath hk hvs, M.pathVals_dpFeasibleSeqToPath hk hvs⟩,
    fun q hq ↦ ?_⟩
  exact (M.topDownDD hk).eq_of_isRootTerminalPath_of_pathVals_eq hq.1
    (M.isRootTerminalPath_dpFeasibleSeqToPath hk hvs)
    (hq.2.trans (M.pathVals_dpFeasibleSeqToPath hk hvs).symm)

/-- **Path-to-control bijection**: `pathVals` establishes a canonical bijection between
root-to-terminal paths in `M.topDownDD hk` and DP-feasible sequences `{vs | M.IsDPFeasibleSeq vs}`
with inverse `dpFeasibleSeqToPath`. -/
noncomputable def topDownPathEquiv (M : StagedDP S V k) (hk : 0 < k) :
    {p : List (TopDownArc M) // (M.topDownDD hk).IsRootTerminalPath p} ≃
      {vs : List V // M.IsDPFeasibleSeq vs} where
  toFun p :=
    ⟨(M.topDownDD hk).pathVals p.val,
      M.isDPFeasibleSeq_pathVals_of_isRootTerminalPath hk p.property⟩
  invFun vs :=
    ⟨M.dpFeasibleSeqToPath vs.property,
      M.isRootTerminalPath_dpFeasibleSeqToPath hk vs.property⟩
  left_inv p := Subtype.ext <|
    (M.topDownDD hk).eq_of_isRootTerminalPath_of_pathVals_eq
      (M.isRootTerminalPath_dpFeasibleSeqToPath hk _) p.property
      (M.pathVals_dpFeasibleSeqToPath hk _)
  right_inv vs := Subtype.ext (M.pathVals_dpFeasibleSeqToPath hk vs.property)

@[simp]
theorem topDownPathEquiv_apply_coe (M : StagedDP S V k) (hk : 0 < k)
    (p : {p : List (TopDownArc M) // (M.topDownDD hk).IsRootTerminalPath p}) :
    (M.topDownPathEquiv hk p).val = (M.topDownDD hk).pathVals p.val := rfl

@[simp]
theorem topDownPathEquiv_symm_apply_coe (M : StagedDP S V k) (hk : 0 < k)
    (vs : {vs : List V // M.IsDPFeasibleSeq vs}) :
    ((M.topDownPathEquiv hk).symm vs).val = M.dpFeasibleSeqToPath vs.property := rfl

/-- **Top-Down Exactness Theorem**: for any stage-additive cost `stageCost : Fin k → S → V → ℝ`,
`M.topDownDD hk` with arc costs `M.topDownArcCost stageCost` is an exact decision diagram
representation (`Optimization.DecisionDiagram.IsExactDDFor`) of minimizing `M.seqCost stageCost`
over `{vs | M.IsDPFeasibleSeq vs}`. -/
theorem isExactDDFor_topDownDD (M : StagedDP S V k) (hk : 0 < k) (stageCost : Fin k → S → V → ℝ) :
    IsExactDDFor (M.topDownDD hk) (M.topDownArcCost stageCost) {vs : List V | M.IsDPFeasibleSeq vs}
      id (M.seqCost stageCost) :=
  ⟨fun p hp ↦
    ⟨M.isDPFeasibleSeq_pathVals_of_isRootTerminalPath hk (p := p) hp,
      M.pathCost_eq_seqCost_of_isRootTerminalPath hk stageCost (p := p) hp⟩,
   fun vs hvs ↦
    ⟨M.dpFeasibleSeqToPath (vs := vs) hvs, M.isRootTerminalPath_dpFeasibleSeqToPath hk hvs,
      M.pathVals_dpFeasibleSeqToPath hk hvs⟩⟩

end ExactnessAndUniqueness

end StagedDP

/-! ### 4. State-coarsening homomorphism and diagram size reduction -/

section Coarsening
variable {S₁ S₂ V : Type*} {k : ℕ}

/-- State-coarsening homomorphism `π : S₁ → S₂` from a fine `k`-stage DP model `M₁` to a coarsened
`k`-stage DP model `M₂`: preserves the initial state, preserves admissible control domains on all
reachable states, and intertwines transitions on all reachable states and admissible controls. -/
structure IsDPCoarsening (M₁ : StagedDP S₁ V k) (M₂ : StagedDP S₂ V k) (π : S₁ → S₂) : Prop where
  /-- `π` maps `M₁.init` to `M₂.init`. -/
  map_init : π M₁.init = M₂.init
  /-- On every reachable state `s ∈ R_l(M₁)`, `M₂.dom l (π s) = M₁.dom l s`. -/
  dom_eq : ∀ (l : Fin k) (s : S₁), s ∈ M₁.reachableStates l.val l.isLt.le →
    M₂.dom l (π s) = M₁.dom l s
  /-- On every reachable state `s ∈ R_l(M₁)` and admissible control `v ∈ M₁.dom l s`, `π` commutes
  with `tran`. -/
  map_tran : ∀ (l : Fin k) (s : S₁), s ∈ M₁.reachableStates l.val l.isLt.le →
    ∀ v ∈ M₁.dom l s, π (M₁.tran l s v) = M₂.tran l (π s) v

@[simp, grind =]
theorem isDPCoarsening_iff {M₁ : StagedDP S₁ V k} {M₂ : StagedDP S₂ V k} {π : S₁ → S₂} :
    IsDPCoarsening M₁ M₂ π ↔
      π M₁.init = M₂.init ∧
        (∀ (l : Fin k) (s : S₁), s ∈ M₁.reachableStates l.val l.isLt.le →
          M₂.dom l (π s) = M₁.dom l s) ∧
        (∀ (l : Fin k) (s : S₁), s ∈ M₁.reachableStates l.val l.isLt.le →
          ∀ v ∈ M₁.dom l s, π (M₁.tran l s v) = M₂.tran l (π s) v) :=
  ⟨fun h ↦ ⟨h.map_init, h.dom_eq, h.map_tran⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Convenience constructor building `IsDPCoarsening` from global domain and transition
compatibility across all `s : S₁`. -/
theorem IsDPCoarsening.of_forall {M₁ : StagedDP S₁ V k} {M₂ : StagedDP S₂ V k} {π : S₁ → S₂}
    (hinit : π M₁.init = M₂.init)
    (hdom : ∀ (l : Fin k) (s : S₁), M₂.dom l (π s) = M₁.dom l s)
    (htran : ∀ (l : Fin k) (s : S₁), ∀ v ∈ M₁.dom l s, π (M₁.tran l s v) = M₂.tran l (π s) v) :
    IsDPCoarsening M₁ M₂ π :=
  ⟨hinit, fun l s _ ↦ hdom l s, fun l s _ ↦ htran l s⟩

namespace IsDPCoarsening
variable {M₁ : StagedDP S₁ V k} {M₂ : StagedDP S₂ V k} {π : S₁ → S₂}

/-- Under a DP coarsening `π`, `R_l(M₂)` consists precisely of the `π`-images of states in
`R_l(M₁)`. -/
theorem mem_reachableStates_iff_exists (hπ : IsDPCoarsening M₁ M₂ π) {l : ℕ} (hl : l ≤ k)
    {s₂ : S₂} :
    s₂ ∈ M₂.reachableStates l hl ↔ ∃ s₁ ∈ M₁.reachableStates l hl, π s₁ = s₂ := by
  induction l generalizing s₂ with
  | zero =>
    simp only [StagedDP.mem_reachableStates_zero_iff, ← hπ.map_init]
    exact ⟨fun h ↦ ⟨M₁.init, rfl, h.symm⟩, fun ⟨_, rfl, h⟩ ↦ h.symm⟩
  | succ l ih =>
    rw [M₂.mem_reachableStates_succ_iff hl]
    refine ⟨fun ⟨t₂, ht₂, v, hv, htran⟩ ↦ ?_, fun ⟨s₁, hs₁, hs_eq⟩ ↦ ?_⟩
    · obtain ⟨t₁, ht₁, rfl⟩ := (ih (Nat.le_of_succ_le hl)).mp ht₂
      rw [hπ.dom_eq ⟨l, hl⟩ t₁ ht₁] at hv
      refine ⟨M₁.tran ⟨l, hl⟩ t₁ v, M₁.tran_mem_reachableStates_succ hl ht₁ hv, ?_⟩
      rw [hπ.map_tran ⟨l, hl⟩ t₁ ht₁ v hv, htran]
    · obtain ⟨t₁, ht₁, v, hv, rfl⟩ := (M₁.mem_reachableStates_succ_iff hl).mp hs₁
      refine ⟨π t₁, (ih (Nat.le_of_succ_le hl)).mpr ⟨t₁, ht₁, rfl⟩, v, ?_, ?_⟩
      · rwa [hπ.dom_eq ⟨l, hl⟩ t₁ ht₁]
      · rw [← hπ.map_tran ⟨l, hl⟩ t₁ ht₁ v hv, hs_eq]

/-- Finset-image identity `R_l(M₂) = π(R_l(M₁))` under a DP coarsening `π`. -/
theorem reachableStates_eq_image [DecidableEq S₂] (hπ : IsDPCoarsening M₁ M₂ π) (l : ℕ)
    (hl : l ≤ k) :
    M₂.reachableStates l hl = Finset.image π (M₁.reachableStates l hl) := by
  ext s₂; simp [hπ.mem_reachableStates_iff_exists hl]

/-- Suffix feasibility from `π s₁` in `M₂` matches suffix feasibility from `s₁` in `M₁` for every
reachable state `s₁ ∈ R_l(M₁)`. -/
theorem isDPFeasibleFrom_map_iff (hπ : IsDPCoarsening M₁ M₂ π) {l : ℕ} (hl : l ≤ k) {s₁ : S₁}
    (hs₁ : s₁ ∈ M₁.reachableStates l hl) {vs : List V} :
    M₂.IsDPFeasibleFrom l (π s₁) vs ↔ M₁.IsDPFeasibleFrom l s₁ vs := by
  induction vs generalizing l s₁ with
  | nil => rfl
  | cons v vs ih =>
    simp only [StagedDP.isDPFeasibleFrom_cons_iff]
    refine exists_congr fun hlt ↦ ?_
    rw [hπ.dom_eq ⟨l, hlt⟩ s₁ hs₁]
    refine and_congr_right fun hv ↦ ?_
    rw [← hπ.map_tran ⟨l, hlt⟩ s₁ hs₁ v hv]
    exact ih (l := l + 1) (Nat.succ_le_of_lt hlt)
      (M₁.tran_mem_reachableStates_succ (Nat.succ_le_of_lt hlt) hs₁ hv)

/-- Prefix admissibility from `π s₁` in `M₂` matches prefix admissibility from `s₁` in `M₁` for
every reachable state `s₁ ∈ R_l(M₁)`. -/
theorem isDPPrefixFrom_map_iff (hπ : IsDPCoarsening M₁ M₂ π) {l : ℕ} (hl : l ≤ k) {s₁ : S₁}
    (hs₁ : s₁ ∈ M₁.reachableStates l hl) {vs : List V} :
    M₂.IsDPPrefixFrom l (π s₁) vs ↔ M₁.IsDPPrefixFrom l s₁ vs := by
  induction vs generalizing l s₁ with
  | nil => rfl
  | cons v vs ih =>
    simp only [StagedDP.isDPPrefixFrom_cons_iff]
    refine exists_congr fun hlt ↦ ?_
    rw [hπ.dom_eq ⟨l, hlt⟩ s₁ hs₁]
    refine and_congr_right fun hv ↦ ?_
    rw [← hπ.map_tran ⟨l, hlt⟩ s₁ hs₁ v hv]
    exact ih (l := l + 1) (Nat.succ_le_of_lt hlt)
      (M₁.tran_mem_reachableStates_succ (Nat.succ_le_of_lt hlt) hs₁ hv)

/-- **Feasible-set invariance**: a DP coarsening preserves the full-horizon DP-feasible set
`X(M₂) = X(M₁)`. -/
theorem isDPFeasibleSeq_iff (hπ : IsDPCoarsening M₁ M₂ π) {vs : List V} :
    M₂.IsDPFeasibleSeq vs ↔ M₁.IsDPFeasibleSeq vs := by
  rw [StagedDP.isDPFeasibleSeq_iff, ← hπ.map_init]
  exact hπ.isDPFeasibleFrom_map_iff (Nat.zero_le k) (M₁.init_mem_reachableStates_zero _)

/-- A DP coarsening preserves all DP-feasible prefixes. -/
theorem isDPPrefix_iff (hπ : IsDPCoarsening M₁ M₂ π) {vs : List V} :
    M₂.IsDPPrefix vs ↔ M₁.IsDPPrefix vs := by
  rw [StagedDP.isDPPrefix_iff, ← hπ.map_init]
  exact hπ.isDPPrefixFrom_map_iff (Nat.zero_le k) (M₁.init_mem_reachableStates_zero _)

/-- Reachable-set width bound: `|R_l(M₂)| ≤ |R_l(M₁)|` at every stage `0 ≤ l ≤ k`. -/
theorem card_reachableStates_le (hπ : IsDPCoarsening M₁ M₂ π) (l : ℕ) (hl : l ≤ k) :
    (M₂.reachableStates l hl).card ≤ (M₁.reachableStates l hl).card := by
  classical
  rw [hπ.reachableStates_eq_image l hl]
  exact Finset.card_image_le

/-- Strict reachable-set width reduction when `π` merges two distinct reachable states `s₁ ≠ s₂`
in `R_l(M₁)`. -/
theorem card_reachableStates_lt_of_merge (hπ : IsDPCoarsening M₁ M₂ π) {l : ℕ} (hl : l ≤ k)
    {s₁ s₂ : S₁} (hs₁ : s₁ ∈ M₁.reachableStates l hl) (hs₂ : s₂ ∈ M₁.reachableStates l hl)
    (hne : s₁ ≠ s₂) (hmerge : π s₁ = π s₂) :
    (M₂.reachableStates l hl).card < (M₁.reachableStates l hl).card := by
  classical
  have himg : M₂.reachableStates l hl = Finset.image π ((M₁.reachableStates l hl).erase s₂) := by
    ext y
    rw [hπ.mem_reachableStates_iff_exists hl, Finset.mem_image]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨x, Finset.mem_of_mem_erase hx, hxy⟩⟩
    by_cases hx2 : x = s₂
    · subst hx2
      exact ⟨s₁, Finset.mem_erase.mpr ⟨hne, hs₁⟩, hmerge.trans hxy⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hx2, hx⟩, hxy⟩
  calc
    (M₂.reachableStates l hl).card
        = (Finset.image π ((M₁.reachableStates l hl).erase s₂)).card := congrArg Finset.card himg
    _ ≤ ((M₁.reachableStates l hl).erase s₂).card := Finset.card_image_le
    _ < (M₁.reachableStates l hl).card := Finset.card_erase_lt_of_mem hs₂

/-- Layer-by-layer width bound `|L_j(D(M₂))| ≤ |L_j(D(M₁))|` across all layers `j : Fin (k + 1)`.
-/
theorem card_layerNodes_le (hπ : IsDPCoarsening M₁ M₂ π) (hk : 0 < k) (j : Fin (k + 1)) :
    ((M₂.topDownDD hk).layerNodes j).card ≤ ((M₁.topDownDD hk).layerNodes j).card := by
  induction j using Fin.lastCases with
  | last => simp
  | cast l =>
    rw [M₂.card_layerNodes_castSucc hk l, M₁.card_layerNodes_castSucc hk l]
    exact hπ.card_reachableStates_le l.val l.isLt.le

/-- Strict layer-width reduction `|L_l(D(M₂))| < |L_l(D(M₁))|` when `π` merges two distinct
reachable states at stage `l : Fin k`. -/
theorem card_layerNodes_lt_of_merge (hπ : IsDPCoarsening M₁ M₂ π) (hk : 0 < k) {l : Fin k}
    {s₁ s₂ : S₁} (hs₁ : s₁ ∈ M₁.reachableStates l.val l.isLt.le)
    (hs₂ : s₂ ∈ M₁.reachableStates l.val l.isLt.le) (hne : s₁ ≠ s₂) (hmerge : π s₁ = π s₂) :
    ((M₂.topDownDD hk).layerNodes l.castSucc).card <
      ((M₁.topDownDD hk).layerNodes l.castSucc).card := by
  rw [M₂.card_layerNodes_castSucc hk l, M₁.card_layerNodes_castSucc hk l]
  exact hπ.card_reachableStates_lt_of_merge l.isLt.le hs₁ hs₂ hne hmerge

/-- **Total node-count bound**: `|N(D(M₂))| ≤ |N(D(M₁))|` under any DP coarsening `π`. -/
theorem card_topDownNode_le (hπ : IsDPCoarsening M₁ M₂ π) :
    Fintype.card (TopDownNode M₂) ≤ Fintype.card (TopDownNode M₁) := by
  rw [M₂.card_topDownNode, M₁.card_topDownNode]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum fun m _ ↦ hπ.card_reachableStates_le m.val.val m.val.isLt.le) 2

/-- **Strict node-count reduction**: whenever `π` merges two distinct reachable states `s₁ ≠ s₂`
at an intermediate stage `l : Fin k` (`0 < l.val`), the coarsened top-down diagram has strictly
fewer nodes: `Fintype.card (TopDownNode M₂) < Fintype.card (TopDownNode M₁)`. -/
theorem card_topDownNode_lt_of_merge (hπ : IsDPCoarsening M₁ M₂ π) {l : Fin k} (hl : 0 < l.val)
    {s₁ s₂ : S₁} (hs₁ : s₁ ∈ M₁.reachableStates l.val l.isLt.le)
    (hs₂ : s₂ ∈ M₁.reachableStates l.val l.isLt.le) (hne : s₁ ≠ s₂) (hmerge : π s₁ = π s₂) :
    Fintype.card (TopDownNode M₂) < Fintype.card (TopDownNode M₁) := by
  rw [M₂.card_topDownNode, M₁.card_topDownNode]
  refine Nat.add_lt_add_left (Finset.sum_lt_sum ?_ ?_) 2
  · intro m _
    exact hπ.card_reachableStates_le m.val.val m.val.isLt.le
  · exact ⟨⟨l, hl⟩, Finset.mem_univ _,
      hπ.card_reachableStates_lt_of_merge l.isLt.le hs₁ hs₂ hne hmerge⟩

end IsDPCoarsening

end Coarsening

/-! ### 5. Non-vacuity and strict-reduction benchmark: 3-stage 0-1 knapsack compilation -/

section KnapsackBenchmark

/-- Unmerged 3-stage history-recording DP model for the capacity-`2` unit-weight 0-1 knapsack
`{vs ∈ Bool³ | vs.count true ≤ 2}` over the infinite state space `List Bool`. -/
def knapsackTreeDP : StagedDP (List Bool) Bool 3 where
  init := []
  dom l s := if l.val = 2 ∧ s.count true = 2 then {false} else {false, true}
  tran _ s v := s ++ [v]

/-- Weight-coarsened 3-stage DP model for the capacity-`2` unit-weight 0-1 knapsack over the
infinite state space `ℕ`, recording only cumulative weight `s.count true`. -/
def knapsackWeightDP : StagedDP ℕ Bool 3 where
  init := 0
  dom l w := if l.val = 2 ∧ w = 2 then {false} else {false, true}
  tran _ w v := if v then w + 1 else w

/-- Cumulative weight `fun s : List Bool ↦ s.count true` is a valid DP coarsening from
`Optimization.DecisionDiagram.knapsackTreeDP` onto
`Optimization.DecisionDiagram.knapsackWeightDP`. -/
theorem isDPCoarsening_knapsack :
    IsDPCoarsening knapsackTreeDP knapsackWeightDP (fun s ↦ s.count true) := by
  refine IsDPCoarsening.of_forall rfl (fun _ _ ↦ rfl) fun _ s v _ ↦ ?_
  cases v <;> simp [knapsackTreeDP, knapsackWeightDP]

private lemma false_true_mem_knapsackTreeDP_layer2 :
    [false, true] ∈ knapsackTreeDP.reachableStates 2 (by decide) :=
  knapsackTreeDP.tran_mem_reachableStates_succ (l := 1) (by decide)
    (knapsackTreeDP.tran_mem_reachableStates_succ (l := 0) (by decide)
      (knapsackTreeDP.init_mem_reachableStates_zero _) (by simp [knapsackTreeDP]))
    (by simp [knapsackTreeDP])

private lemma true_false_mem_knapsackTreeDP_layer2 :
    [true, false] ∈ knapsackTreeDP.reachableStates 2 (by decide) :=
  knapsackTreeDP.tran_mem_reachableStates_succ (l := 1) (by decide)
    (knapsackTreeDP.tran_mem_reachableStates_succ (l := 0) (by decide)
      (knapsackTreeDP.init_mem_reachableStates_zero _) (by simp [knapsackTreeDP]))
    (by simp [knapsackTreeDP])

/-- Concrete 3-stage strict-reduction witness: `fun s ↦ s.count true` merges the distinct layer-`2`
reachable states `[false, true]` and `[true, false]` of `knapsackTreeDP` into weight `1`, strictly
reducing both the layer-`2` width and the total top-down node count while preserving the exact
DP-feasible set. -/
theorem knapsack_coarsening_strict_reduction :
    [false, true] ∈ knapsackTreeDP.reachableStates 2 (by decide) ∧
      [true, false] ∈ knapsackTreeDP.reachableStates 2 (by decide) ∧
      ([false, true] : List Bool) ≠ [true, false] ∧
      ([false, true] : List Bool).count true = ([true, false] : List Bool).count true ∧
      (∀ vs, knapsackWeightDP.IsDPFeasibleSeq vs ↔ knapsackTreeDP.IsDPFeasibleSeq vs) ∧
      ((knapsackWeightDP.topDownDD (by decide)).layerNodes (⟨2, by decide⟩ : Fin 3).castSucc).card <
        ((knapsackTreeDP.topDownDD (by decide)).layerNodes
          (⟨2, by decide⟩ : Fin 3).castSucc).card ∧
      Fintype.card (TopDownNode knapsackWeightDP) <
        Fintype.card (TopDownNode knapsackTreeDP) :=
  ⟨false_true_mem_knapsackTreeDP_layer2,
    true_false_mem_knapsackTreeDP_layer2,
    by decide,
    rfl,
    fun _ ↦ isDPCoarsening_knapsack.isDPFeasibleSeq_iff,
    isDPCoarsening_knapsack.card_layerNodes_lt_of_merge (by decide) (l := ⟨2, by decide⟩)
      false_true_mem_knapsackTreeDP_layer2 true_false_mem_knapsackTreeDP_layer2 (by decide) rfl,
    isDPCoarsening_knapsack.card_topDownNode_lt_of_merge (l := ⟨2, by decide⟩) (by decide)
      false_true_mem_knapsackTreeDP_layer2 true_false_mem_knapsackTreeDP_layer2 (by decide) rfl⟩

end KnapsackBenchmark

end Optimization.DecisionDiagram

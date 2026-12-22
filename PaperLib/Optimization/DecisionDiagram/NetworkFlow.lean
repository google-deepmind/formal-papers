module

public import PaperLib.Optimization.DecisionDiagram.BinaryDiagram
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Decision Diagram Network Flow Polytopes and Convex-Hull Projection

Polyhedral and network-flow theory for layered binary decision diagrams over `{0, 1}^n ⊆ ℝ^n`:
node-arc incidence matrices, unit root-to-terminal supply-demand vectors, unit path flows, network
flow polytopes `NF(D)` and their coordinate projections `Proj_y(NF(D))`, node and scaled layer flow
conservation, positive-support path extraction, bottleneck path-peeling flow decomposition, the
fundamental polyhedral identity `Proj_y(NF(D)) = conv(Sol(D))`, invariance under bottom-up node
reduction, compactness and extreme-point binarity, inner/outer sandwich bounds, multi-diagram
intersection relaxations, and strict polyhedral incomparability with continuous linear relaxations.

## Main declarations

- **Node-arc incidence formulation and network flow polytope**:
  `Optimization.DecisionDiagram.incidenceMatrix`, `Optimization.DecisionDiagram.flowRhs`,
  `Optimization.DecisionDiagram.incidenceMatrix_arcSrc`,
  `Optimization.DecisionDiagram.incidenceMatrix_arcDst`,
  `Optimization.DecisionDiagram.incidenceMatrix_of_ne`,
  `Optimization.DecisionDiagram.incidenceMatrix_mem_entries`,
  `Optimization.DecisionDiagram.flowRhs_rootNode`,
  `Optimization.DecisionDiagram.flowRhs_terminalNode`,
  `Optimization.DecisionDiagram.flowRhs_of_ne`, `Optimization.DecisionDiagram.flowRhs_zero`,
  `Optimization.DecisionDiagram.Path.unitFlow`, `Optimization.DecisionDiagram.networkFlowSet`,
  `Optimization.DecisionDiagram.flowProjection`.
- **Node balance, layer flow conservation, and positive-support path extraction**:
  `Optimization.DecisionDiagram.inflow`, `Optimization.DecisionDiagram.outflow`,
  `Optimization.DecisionDiagram.incidenceMatrix_mulVec_apply`,
  `Optimization.DecisionDiagram.inflow_mk_zero`, `Optimization.DecisionDiagram.inflow_mk_succ`,
  `Optimization.DecisionDiagram.outflow_mk_last`,
  `Optimization.DecisionDiagram.outflow_mk_castSucc`,
  `Optimization.DecisionDiagram.sum_arcAt_eq_of_mulVec_eq_smul`,
  `Optimization.DecisionDiagram.nonneg_of_nonneg_of_mulVec_eq_smul`,
  `Optimization.DecisionDiagram.eq_zero_of_nonneg_of_mulVec_eq_zero`,
  `Optimization.DecisionDiagram.incidenceMatrix_mulVec_unitFlow`,
  `Optimization.DecisionDiagram.toBinaryVec_unitFlow_mem_networkFlowSet`,
  `Optimization.DecisionDiagram.exists_pos_path_of_mulVec_eq_smul`.
- **Bottleneck path decomposition and fundamental polyhedral projection**:
  `Optimization.DecisionDiagram.exists_path_weights_of_mulVec_eq_smul`,
  `Optimization.DecisionDiagram.exists_path_weights_of_mem_networkFlowSet`,
  `Optimization.DecisionDiagram.convex_networkFlowSet`,
  `Optimization.DecisionDiagram.convex_flowProjection`,
  `Optimization.DecisionDiagram.flowProjection_eq_convexHull_solutionSet`,
  `Optimization.DecisionDiagram.flowProjection_reduceLayer`,
  `Optimization.DecisionDiagram.flowProjection_reduce`,
  `Optimization.DecisionDiagram.isCompact_flowProjection`,
  `Optimization.DecisionDiagram.extremePoints_flowProjection_subset_solutionSet`,
  `Optimization.DecisionDiagram.isBinaryVec_of_mem_extremePoints_flowProjection`.
- **Approximate sandwich bounds, multi-diagram intersections, and LP incomparability**:
  `Optimization.DecisionDiagram.flowProjection_subset_convexHull_of_isRestrictedFor`,
  `Optimization.DecisionDiagram.convexHull_subset_flowProjection_of_isRelaxedFor`,
  `Optimization.DecisionDiagram.flowProjection_eq_convexHull_of_isExactFor`,
  `Optimization.DecisionDiagram.convexHull_subset_inter_iInter_flowProjection`,
  `Optimization.DecisionDiagram.incompMatrix`, `Optimization.DecisionDiagram.incompRhs`,
  `Optimization.DecisionDiagram.incompBinarySet`, `Optimization.DecisionDiagram.incompLPRelaxSet`,
  `Optimization.DecisionDiagram.incompRelaxedBDD`,
  `Optimization.DecisionDiagram.isRelaxedFor_incompRelaxedBDD`,
  `Optimization.DecisionDiagram.not_incompLPRelaxSet_subset_flowProjection`,
  `Optimization.DecisionDiagram.not_flowProjection_subset_incompLPRelaxSet`,
  `Optimization.DecisionDiagram.exists_relaxed_flowProjection_incomparable_lpRelax`.

## References

* Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, *Network Flow Models for Robust Binary
  Optimization with Selective Adaptability*, arXiv:2403.19471 (2024) (source licensed under CC
  BY 4.0).
-/

universe u

public section

namespace Optimization
namespace DecisionDiagram

open scoped Matrix

/-! ### Node-arc incidence matrix, supply-demand vector, unit path flows, and `NF(D)` -/

section NetworkFlowFormulation
variable {n : ℕ}

/-- Node-arc incidence matrix `M_D ∈ {-1, 0, 1}^{V × A}` of a decision diagram `D`, with entry
`+1` when `v = D.arcDst a`, `-1` when `v = D.arcSrc a`, and `0` otherwise. -/
@[expose] def incidenceMatrix (D : DecisionDiagram n) : Matrix D.Node D.Arc ℝ :=
  Matrix.of fun v a ↦
    (if D.arcDst a = v then (1 : ℝ) else 0) - (if D.arcSrc a = v then (1 : ℝ) else 0)

lemma incidenceMatrix_def (D : DecisionDiagram n) :
    D.incidenceMatrix =
      Matrix.of fun v a ↦
        (if D.arcDst a = v then (1 : ℝ) else 0) - (if D.arcSrc a = v then (1 : ℝ) else 0) := rfl

@[simp, grind =] lemma incidenceMatrix_apply (D : DecisionDiagram n) (v : D.Node) (a : D.Arc) :
    D.incidenceMatrix v a =
      (if D.arcDst a = v then (1 : ℝ) else 0) - (if D.arcSrc a = v then (1 : ℝ) else 0) := rfl

/-- At the source node `D.arcSrc a` of an arc `a`, the incidence entry is `-1`. -/
@[simp high] theorem incidenceMatrix_arcSrc (D : DecisionDiagram n) (a : D.Arc) :
    D.incidenceMatrix (D.arcSrc a) a = -1 := by
  rw [incidenceMatrix_apply, ite_eq_right (D.arcSrc_ne_arcDst a).symm, ite_eq_left rfl, zero_sub]

/-- At the destination node `D.arcDst a` of an arc `a`, the incidence entry is `1`. -/
@[simp high] theorem incidenceMatrix_arcDst (D : DecisionDiagram n) (a : D.Arc) :
    D.incidenceMatrix (D.arcDst a) a = 1 := by
  rw [incidenceMatrix_apply, ite_eq_left rfl, ite_eq_right (D.arcSrc_ne_arcDst a), sub_zero]

/-- At any node `v` distinct from both `D.arcSrc a` and `D.arcDst a`, the incidence entry is `0`. -/
theorem incidenceMatrix_of_ne (D : DecisionDiagram n) {v : D.Node} {a : D.Arc}
    (hSrc : v ≠ D.arcSrc a) (hDst : v ≠ D.arcDst a) :
    D.incidenceMatrix v a = 0 := by
  rw [incidenceMatrix_apply, ite_eq_right hDst.symm, ite_eq_right hSrc.symm, sub_zero]

/-- Every entry of `D.incidenceMatrix` belongs to `{-1, 0, 1}`. -/
theorem incidenceMatrix_mem_entries (D : DecisionDiagram n) (v : D.Node) (a : D.Arc) :
    D.incidenceMatrix v a ∈ ({-1, 0, 1} : Set ℝ) := by
  by_cases hSrc : v = D.arcSrc a
  · subst hSrc; simp
  · by_cases hDst : v = D.arcDst a
    · subst hDst; simp
    · rw [D.incidenceMatrix_of_ne hSrc hDst]; simp

/-- Unit supply-demand vector `b_D = e_{t*} - e_{r*} ∈ ℝ^V` of a decision diagram `D`. -/
@[expose] def flowRhs (D : DecisionDiagram n) : D.Node → ℝ :=
  Pi.single D.terminalNode 1 - Pi.single D.rootNode 1

lemma flowRhs_def (D : DecisionDiagram n) :
    D.flowRhs = Pi.single D.terminalNode 1 - Pi.single D.rootNode 1 := rfl

@[grind =] lemma flowRhs_apply (D : DecisionDiagram n) (v : D.Node) :
    D.flowRhs v =
      (if v = D.terminalNode then (1 : ℝ) else 0) -
        (if v = D.rootNode then (1 : ℝ) else 0) := by
  simp [flowRhs_def, Pi.single_apply]

/-- Whenever `0 < n`, the supply-demand right-hand side at `D.rootNode` equals `-1`. -/
theorem flowRhs_rootNode (D : DecisionDiagram n) (hn : 0 < n) :
    D.flowRhs D.rootNode = -1 := by
  rw [flowRhs_apply, ite_eq_right (D.rootNode_ne_terminalNode hn), ite_eq_left rfl, zero_sub]

/-- Whenever `0 < n`, the supply-demand right-hand side at `D.terminalNode` equals `1`. -/
theorem flowRhs_terminalNode (D : DecisionDiagram n) (hn : 0 < n) :
    D.flowRhs D.terminalNode = 1 := by
  rw [flowRhs_apply, ite_eq_left rfl, ite_eq_right (D.rootNode_ne_terminalNode hn).symm, sub_zero]

/-- At any node `v` distinct from `D.rootNode` and `D.terminalNode`, `D.flowRhs v = 0`. -/
theorem flowRhs_of_ne (D : DecisionDiagram n) {v : D.Node}
    (hr : v ≠ D.rootNode) (ht : v ≠ D.terminalNode) :
    D.flowRhs v = 0 := by
  rw [flowRhs_apply, ite_eq_right ht, ite_eq_right hr, sub_zero]

/-- At depth `0`, `D.rootNode = D.terminalNode` and `D.flowRhs = 0`. -/
@[simp, grind =] theorem flowRhs_zero (D : DecisionDiagram 0) : D.flowRhs = 0 := by
  funext v
  rw [flowRhs_apply, D.rootNode_eq_terminalNode_zero, sub_self, Pi.zero_apply]

namespace Path

/-- Unit arc-flow vector `z^{(p)} ∈ ℝ^A` of a root-to-terminal path `p : D.Path`, equal to `1` on
the stagewise arcs `(i, p.arc i)` traversed by `p` and `0` elsewhere. -/
@[expose] def unitFlow {D : DecisionDiagram n} (p : D.Path) : D.Arc → ℝ :=
  fun a ↦ if p.arc a.1 = a.2 then 1 else 0

lemma unitFlow_def {D : DecisionDiagram n} (p : D.Path) :
    p.unitFlow = fun a ↦ if p.arc a.1 = a.2 then 1 else 0 := rfl

@[simp, grind =] lemma unitFlow_apply {D : DecisionDiagram n} (p : D.Path) (a : D.Arc) :
    p.unitFlow a = if p.arc a.1 = a.2 then 1 else 0 := rfl

@[simp, grind =] lemma unitFlow_mk {D : DecisionDiagram n} (p : D.Path) (i : Fin n)
    (e : D.ArcAt i) :
    p.unitFlow ⟨i, e⟩ = if p.arc i = e then 1 else 0 := rfl

/-- Every unit path flow `p.unitFlow` is coordinatewise nonnegative. -/
theorem unitFlow_nonneg {D : DecisionDiagram n} (p : D.Path) : 0 ≤ p.unitFlow := fun a ↦ by
  rw [unitFlow_apply]
  split_ifs <;> norm_num

/-- Every unit path flow `p.unitFlow` is a binary vector in `{0, 1}^A`. -/
theorem isBinaryVec_unitFlow {D : DecisionDiagram n} (p : D.Path) : IsBinaryVec p.unitFlow :=
  fun a ↦ isBinary_ite (p.arc a.1 = a.2)

end Path

/-- Network flow polytope `NF(D) ⊆ ℝ^n × ℝ^A` of a decision diagram `D`, consisting of pairs
`(y, z)` where `z ≥ 0` is a unit root-to-terminal flow (`M_D z = b_D`) and `y_i` sums the flow on
one-labeled arcs at each stage `i`. -/
@[expose] def networkFlowSet (D : DecisionDiagram n) : Set ((Fin n → ℝ) × (D.Arc → ℝ)) :=
  {q | 0 ≤ q.2 ∧ D.incidenceMatrix *ᵥ q.2 = D.flowRhs ∧
    ∀ i : Fin n, q.1 i = ∑ e ∈ D.oneArcs i, q.2 ⟨i, e⟩}

lemma networkFlowSet_def (D : DecisionDiagram n) :
    D.networkFlowSet =
      {q | 0 ≤ q.2 ∧ D.incidenceMatrix *ᵥ q.2 = D.flowRhs ∧
        ∀ i : Fin n, q.1 i = ∑ e ∈ D.oneArcs i, q.2 ⟨i, e⟩} := rfl

lemma mem_networkFlowSet_iff {D : DecisionDiagram n}
    {q : (Fin n → ℝ) × (D.Arc → ℝ)} :
    q ∈ D.networkFlowSet ↔
      0 ≤ q.2 ∧ D.incidenceMatrix *ᵥ q.2 = D.flowRhs ∧
        ∀ i : Fin n, q.1 i = ∑ e ∈ D.oneArcs i, q.2 ⟨i, e⟩ := Iff.rfl

/-- Coordinate projection `Proj_y(NF(D)) ⊆ ℝ^n` of the network flow polytope `D.networkFlowSet`
onto the binary decision space `ℝ^n`. -/
@[expose] def flowProjection (D : DecisionDiagram n) : Set (Fin n → ℝ) :=
  Prod.fst '' D.networkFlowSet

lemma flowProjection_def (D : DecisionDiagram n) :
    D.flowProjection = Prod.fst '' D.networkFlowSet := rfl

lemma mem_flowProjection_iff {D : DecisionDiagram n} {y : Fin n → ℝ} :
    y ∈ D.flowProjection ↔
      ∃ z : D.Arc → ℝ, 0 ≤ z ∧ D.incidenceMatrix *ᵥ z = D.flowRhs ∧
        ∀ i : Fin n, y i = ∑ e ∈ D.oneArcs i, z ⟨i, e⟩ := by
  simp [flowProjection_def, Prod.exists, mem_networkFlowSet_iff]

end NetworkFlowFormulation

/-! ### Node flow balance, layer flow conservation, and positive-support path extraction -/

section FlowConservationAndPathExtraction
variable {n : ℕ}

/-- Total incoming flow `∑_{a : dst(a) = v} z_a` into node `v : D.Node`. -/
@[expose] def inflow (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcDst a = v), z a

lemma inflow_def (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) :
    D.inflow z v = ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcDst a = v), z a := rfl

@[simp, grind =] lemma inflow_apply (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) :
    D.inflow z v = ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcDst a = v), z a := rfl

/-- Total outgoing flow `∑_{a : src(a) = v} z_a` out of node `v : D.Node`. -/
@[expose] def outflow (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcSrc a = v), z a

lemma outflow_def (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) :
    D.outflow z v = ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcSrc a = v), z a := rfl

@[simp, grind =] lemma outflow_apply (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) :
    D.outflow z v = ∑ a ∈ Finset.univ.filter (fun a : D.Arc ↦ D.arcSrc a = v), z a := rfl

private lemma sum_arc (D : DecisionDiagram n) (f : D.Arc → ℝ) :
    (∑ a : D.Arc, f a) = ∑ i : Fin n, ∑ e : D.ArcAt i, f ⟨i, e⟩ :=
  Fintype.sum_sigma f

/-- Explicit node flow balance: at every node `v : D.Node` (in particular any `⟨k, u⟩`),
`(D.incidenceMatrix *ᵥ z) v` equals `D.inflow z v - D.outflow z v`. -/
theorem incidenceMatrix_mulVec_apply (D : DecisionDiagram n) (z : D.Arc → ℝ) (v : D.Node) :
    (D.incidenceMatrix *ᵥ z) v = D.inflow z v - D.outflow z v := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, inflow_apply, outflow_apply, Finset.sum_filter]

/-- Layer `0` has no incoming arcs, so `D.inflow z ⟨0, u⟩ = 0` for every `u : D.Layer 0`. -/
@[simp, grind =] theorem inflow_mk_zero (D : DecisionDiagram n) (z : D.Arc → ℝ) (u : D.Layer 0) :
    D.inflow z ⟨0, u⟩ = 0 := by
  let v₀ : D.Node := ⟨0, u⟩
  change D.inflow z v₀ = 0
  rw [inflow_apply, Finset.sum_eq_zero]
  intro a ha
  rw [Finset.mem_filter] at ha
  exact absurd (congrArg Sigma.fst ha.2) (by rw [arcDst_def]; exact Fin.succ_ne_zero a.1)

/-- At layer `i.succ`, incoming flow into `⟨i.succ, u⟩` sums `z ⟨i, e⟩` over all stage-`i` arcs
`e : D.ArcAt i` with `D.dst e = u`. -/
theorem inflow_mk_succ (D : DecisionDiagram n) (z : D.Arc → ℝ) (i : Fin n) (u : D.Layer i.succ) :
    D.inflow z ⟨i.succ, u⟩ =
      ∑ e ∈ Finset.univ.filter (fun e : D.ArcAt i ↦ D.dst e = u), z ⟨i, e⟩ := by
  let v : D.Node := ⟨i.succ, u⟩
  change D.inflow z v = _
  rw [inflow_apply, Finset.sum_filter, D.sum_arc, Finset.sum_filter]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : D.dst e = u
    · rw [ite_eq_left (by rw [arcDst_mk, h] : D.arcDst ⟨i, e⟩ = v), ite_eq_left h]
    · rw [ite_eq_right h]
      refine ite_eq_right fun hEq ↦ h ?_
      rw [arcDst_mk] at hEq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  · intro j _ hj
    refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ hj ?_
    exact Fin.succ_inj.mp (congrArg Sigma.fst h)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Terminal layer `Fin.last n` has no outgoing arcs, so `D.outflow z ⟨Fin.last n, u⟩ = 0`. -/
@[simp, grind =] theorem outflow_mk_last (D : DecisionDiagram n) (z : D.Arc → ℝ)
    (u : D.Layer (Fin.last n)) :
    D.outflow z ⟨Fin.last n, u⟩ = 0 := by
  let vt : D.Node := ⟨Fin.last n, u⟩
  change D.outflow z vt = 0
  rw [outflow_apply, Finset.sum_eq_zero]
  intro a ha
  rw [Finset.mem_filter] at ha
  have hFst := congrArg Sigma.fst ha.2
  rw [arcSrc_def] at hFst
  exact absurd (congrArg Fin.val hFst) a.1.isLt.ne

/-- At layer `i.castSucc`, outgoing flow from `⟨i.castSucc, u⟩` sums `z ⟨i, e⟩` over all stage-`i`
arcs `e : D.ArcAt i` with `D.src e = u`. -/
theorem outflow_mk_castSucc (D : DecisionDiagram n) (z : D.Arc → ℝ) (i : Fin n)
    (u : D.Layer i.castSucc) :
    D.outflow z ⟨i.castSucc, u⟩ =
      ∑ e ∈ Finset.univ.filter (fun e : D.ArcAt i ↦ D.src e = u), z ⟨i, e⟩ := by
  let v : D.Node := ⟨i.castSucc, u⟩
  change D.outflow z v = _
  rw [outflow_apply, Finset.sum_filter, D.sum_arc, Finset.sum_filter]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : D.src e = u
    · rw [ite_eq_left (by rw [arcSrc_mk, h] : D.arcSrc ⟨i, e⟩ = v), ite_eq_left h]
    · rw [ite_eq_right h]
      refine ite_eq_right fun hEq ↦ h ?_
      rw [arcSrc_mk] at hEq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  · intro j _ hj
    refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ hj ?_
    exact Fin.castSucc_inj.mp (congrArg Sigma.fst h)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_cut_incidenceMatrix_mulVec (D : DecisionDiagram n) (z : D.Arc → ℝ) (i : Fin n) :
    (∑ v ∈ Finset.univ.filter (fun v : D.Node ↦ v.1 ≤ i.castSucc),
        (D.incidenceMatrix *ᵥ z) v) =
      - ∑ e : D.ArcAt i, z ⟨i, e⟩ := by
  let S : Finset D.Node := Finset.univ.filter (fun v : D.Node ↦ v.1 ≤ i.castSucc)
  have hSwap :
      (∑ v ∈ S, (D.incidenceMatrix *ᵥ z) v) =
        ∑ a : D.Arc, (∑ v ∈ S, D.incidenceMatrix v a) * z a := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hSwap, D.sum_arc, ← Finset.sum_neg_distrib]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    let a : D.Arc := ⟨i, e⟩
    have hSrcMem : D.arcSrc a ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hDstNotMem : D.arcDst a ∉ S := fun h ↦
      absurd (Finset.mem_filter.mp h).2 (not_le_of_gt i.castSucc_lt_succ)
    have hSum : (∑ v ∈ S, D.incidenceMatrix v a) = -1 := by
      simp only [incidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      rw [ite_eq_right hDstNotMem, ite_eq_left hSrcMem, zero_sub]
    change (∑ v ∈ S, D.incidenceMatrix v a) * z a = - z a
    rw [hSum, neg_one_mul]
  · intro j _ hj
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    let a : D.Arc := ⟨j, e⟩
    change (∑ v ∈ S, D.incidenceMatrix v a) * z a = 0
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hSrcMem : D.arcSrc a ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_le_castSucc_iff.mpr hlt.le⟩
      have hDstMem : D.arcDst a ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hSum : (∑ v ∈ S, D.incidenceMatrix v a) = 0 := by
        simp only [incidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        rw [ite_eq_left hDstMem, ite_eq_left hSrcMem, sub_self]
      rw [hSum, zero_mul]
    · have hSrcNotMem : D.arcSrc a ∉ S := fun h ↦
        absurd (Finset.mem_filter.mp h).2 (not_le_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt))
      have hDstNotMem : D.arcDst a ∉ S := fun h ↦
        absurd (Finset.mem_filter.mp h).2
          (not_le_of_gt ((Fin.castSucc_lt_castSucc_iff.mpr hgt).trans j.castSucc_lt_succ))
      have hSum : (∑ v ∈ S, D.incidenceMatrix v a) = 0 := by
        simp only [incidenceMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        rw [ite_eq_right hDstNotMem, ite_eq_right hSrcNotMem, sub_self]
      rw [hSum, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Scaled layer flow conservation: if `D.incidenceMatrix *ᵥ z = w • D.flowRhs`, then at every
stage `i : Fin n` the total flow across `D.ArcAt i` equals `w`. -/
theorem sum_arcAt_eq_of_mulVec_eq_smul {D : DecisionDiagram n} {z : D.Arc → ℝ} {w : ℝ}
    (hFlow : D.incidenceMatrix *ᵥ z = w • D.flowRhs) (i : Fin n) :
    ∑ e : D.ArcAt i, z ⟨i, e⟩ = w := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let S : Finset D.Node := Finset.univ.filter (fun v : D.Node ↦ v.1 ≤ i.castSucc)
  have hCut := D.sum_cut_incidenceMatrix_mulVec z i
  rw [hFlow] at hCut
  have hRhs : (∑ v ∈ S, (w • D.flowRhs) v) = -w := by
    have hRootMem : D.rootNode ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, fst_rootNode, Fin.zero_le, and_self]
    rw [Finset.sum_eq_single D.rootNode]
    · rw [Pi.smul_apply, smul_eq_mul, D.flowRhs_rootNode hn, mul_neg_one]
    · intro v hv hNe
      have hNotTerm : v ≠ D.terminalNode := fun hEq ↦ by
        subst hEq
        simp only [S, Finset.mem_filter, Finset.mem_univ, fst_terminalNode, Fin.le_def,
          Fin.val_last, Fin.val_castSucc, true_and] at hv
        exact absurd hv (not_le_of_gt i.isLt)
      rw [Pi.smul_apply, smul_eq_mul, D.flowRhs_of_ne hNe hNotTerm, mul_zero]
    · intro hAbs
      exact absurd hRootMem hAbs
  linarith

/-- Whenever `0 < n`, any nonnegative flow `z ≥ 0` satisfying `M_D z = w • b_D` has `0 ≤ w`. -/
theorem nonneg_of_nonneg_of_mulVec_eq_smul {D : DecisionDiagram n} {z : D.Arc → ℝ} {w : ℝ}
    (hn : 0 < n) (hz : 0 ≤ z) (hFlow : D.incidenceMatrix *ᵥ z = w • D.flowRhs) :
    0 ≤ w := by
  rw [← D.sum_arcAt_eq_of_mulVec_eq_smul hFlow ⟨0, hn⟩]
  exact Finset.sum_nonneg fun e _ ↦ hz ⟨⟨0, hn⟩, e⟩

/-- Every nonnegative circulation `z ≥ 0` satisfying `M_D z = 0` vanishes identically (`z = 0`). -/
theorem eq_zero_of_nonneg_of_mulVec_eq_zero {D : DecisionDiagram n} {z : D.Arc → ℝ}
    (hz : 0 ≤ z) (hFlow : D.incidenceMatrix *ᵥ z = 0) :
    z = 0 := by
  have hFlow0 : D.incidenceMatrix *ᵥ z = (0 : ℝ) • D.flowRhs := by
    rw [zero_smul]; exact hFlow
  funext ⟨i, e⟩
  have hSum := D.sum_arcAt_eq_of_mulVec_eq_smul hFlow0 i
  exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hz ⟨i, e'⟩).mp hSum e (Finset.mem_univ e)

private def pathNode {D : DecisionDiagram n} (p : D.Path) (k : Fin (n + 1)) : D.Node :=
  ⟨k, p.node k⟩

/-- Every root-to-terminal path `p : D.Path` induces a unit root-to-terminal flow satisfying
`M_D z^{(p)} = b_D`. -/
theorem incidenceMatrix_mulVec_unitFlow {D : DecisionDiagram n} (p : D.Path) :
    D.incidenceMatrix *ᵥ p.unitFlow = D.flowRhs := by
  funext v
  simp only [Matrix.mulVec, dotProduct]
  rw [D.sum_arc]
  have hStage :
      (∑ i : Fin n, ∑ e : D.ArcAt i, D.incidenceMatrix v ⟨i, e⟩ * p.unitFlow ⟨i, e⟩) =
        ∑ i : Fin n, D.incidenceMatrix v ⟨i, p.arc i⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Path.unitFlow_mk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hStage]
  let g : Fin (n + 1) → ℝ := fun k ↦ if pathNode p k = v then 1 else 0
  have hTerm : ∀ i : Fin n, D.incidenceMatrix v ⟨i, p.arc i⟩ = g i.succ - g i.castSucc := by
    intro i
    let a : D.Arc := ⟨i, p.arc i⟩
    have hDst : D.arcDst a = pathNode p i.succ := by
      rw [arcDst_def, p.dst_arc i]; rfl
    have hSrc : D.arcSrc a = pathNode p i.castSucc := by
      rw [arcSrc_def, p.src_arc i]; rfl
    change D.incidenceMatrix v a = g i.succ - g i.castSucc
    rw [incidenceMatrix_apply, hDst, hSrc]
  simp only [hTerm, Finset.sum_sub_distrib]
  have hTel : (∑ i : Fin n, g i.succ) - (∑ i : Fin n, g i.castSucc) = g (Fin.last n) - g 0 := by
    linarith [Fin.sum_univ_castSucc g, Fin.sum_univ_succ g]
  rw [hTel]
  have hLast : pathNode p (Fin.last n) = D.terminalNode := by
    rw [terminalNode_def]; exact congrArg (Sigma.mk _) p.node_last
  have hZero : pathNode p 0 = D.rootNode := by
    rw [rootNode_def]; exact congrArg (Sigma.mk 0) p.node_zero
  simp only [g, hLast, hZero, flowRhs_apply, eq_comm]

/-- For every root-to-terminal path `p : D.Path`, the pair `(p.toBinaryVec, p.unitFlow)` belongs
to `D.networkFlowSet`. -/
theorem toBinaryVec_unitFlow_mem_networkFlowSet {D : DecisionDiagram n} (p : D.Path) :
    (p.toBinaryVec, p.unitFlow) ∈ D.networkFlowSet := by
  rw [mem_networkFlowSet_iff]
  refine ⟨p.unitFlow_nonneg, incidenceMatrix_mulVec_unitFlow p, fun i ↦ ?_⟩
  simp only [Path.toBinaryVec_apply, Path.unitFlow_mk, Finset.sum_ite_eq, mem_oneArcs_iff]

/-- Every encoded path vector `p.toBinaryVec` belongs to `D.flowProjection`. -/
theorem toBinaryVec_mem_flowProjection {D : DecisionDiagram n} (p : D.Path) :
    p.toBinaryVec ∈ D.flowProjection :=
  ⟨(p.toBinaryVec, p.unitFlow), toBinaryVec_unitFlow_mem_networkFlowSet p, rfl⟩

/-- The encoded binary solution set `D.solutionSet` is contained in `D.flowProjection`. -/
theorem solutionSet_subset_flowProjection (D : DecisionDiagram n) :
    D.solutionSet ⊆ D.flowProjection := by
  intro y hy
  rcases mem_solutionSet_iff.mp hy with ⟨p, rfl⟩
  exact toBinaryVec_mem_flowProjection p

private lemma exists_pos_prefix_of_mulVec_eq_smul {D : DecisionDiagram n} {z : D.Arc → ℝ} {w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hz : 0 ≤ z) (hFlow : D.incidenceMatrix *ᵥ z = w • D.flowRhs) :
    ∀ (m : ℕ), m ≤ n →
      ∃ (nodes : ∀ (k : Fin (n + 1)), (k : ℕ) ≤ m → D.Layer k)
        (arcs : ∀ (i : Fin n), (i : ℕ) < m → D.ArcAt i),
        ∀ (i : Fin n) (hi : (i : ℕ) < m),
          D.src (arcs i hi) = nodes i.castSucc (Nat.le_of_lt hi) ∧
            D.dst (arcs i hi) = nodes i.succ hi ∧
            0 < z ⟨i, arcs i hi⟩
  | 0, _ =>
    ⟨fun k _ ↦ D.layerWitness k, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi),
      fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
  | m + 1, hm1 => by
    rcases exists_pos_prefix_of_mulVec_eq_smul hn hw hz hFlow m (Nat.le_of_succ_le hm1) with
      ⟨nodes, arcs, hCompat⟩
    let i_m : Fin n := ⟨m, hm1⟩
    let u_m : D.Layer i_m.castSucc := nodes i_m.castSucc le_rfl
    have hOutPos : 0 < D.outflow z ⟨i_m.castSucc, u_m⟩ := by
      rcases m with _ | m'
      · have hRootEq : (⟨i_m.castSucc, u_m⟩ : D.Node) = D.rootNode := by
          rw [rootNode_def]
          exact congrArg (Sigma.mk 0) (D.eq_root u_m)
        have hBal := D.incidenceMatrix_mulVec_apply z D.rootNode
        rw [hFlow, Pi.smul_apply, smul_eq_mul, D.flowRhs_rootNode hn, rootNode_def,
          D.inflow_mk_zero, ← rootNode_def, ← hRootEq] at hBal
        linarith
      · let i_prev : Fin n := ⟨m', Nat.lt_of_succ_lt hm1⟩
        have hi_prev : (i_prev : ℕ) < m' + 1 := Nat.lt_succ_self m'
        rcases hCompat i_prev hi_prev with ⟨_, hDstPrev, hPosPrev⟩
        have hMemFilter :
            arcs i_prev hi_prev ∈
              Finset.univ.filter (fun e : D.ArcAt i_prev ↦ D.dst e = u_m) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hDstPrev
        have hInPos : 0 < D.inflow z ⟨i_m.castSucc, u_m⟩ := by
          have hEqNode : (⟨i_m.castSucc, u_m⟩ : D.Node) = ⟨i_prev.succ, u_m⟩ := rfl
          rw [hEqNode, D.inflow_mk_succ]
          exact lt_of_lt_of_le hPosPrev
            (Finset.single_le_sum (fun e _ ↦ hz ⟨i_prev, e⟩) hMemFilter)
        let v_m : D.Node := ⟨i_m.castSucc, u_m⟩
        have hNotRoot : v_m ≠ D.rootNode := fun hEq ↦ by
          have hv := congrArg Fin.val (congrArg Sigma.fst hEq)
          simp only [v_m, fst_rootNode, Fin.val_zero, Fin.val_castSucc, i_m] at hv
          omega
        have hNotTerm : v_m ≠ D.terminalNode := fun hEq ↦ by
          have hv := congrArg Fin.val (congrArg Sigma.fst hEq)
          simp only [v_m, fst_terminalNode, Fin.val_last, Fin.val_castSucc, i_m] at hv
          omega
        have hBal := D.incidenceMatrix_mulVec_apply z v_m
        rw [hFlow, Pi.smul_apply, smul_eq_mul, D.flowRhs_of_ne hNotRoot hNotTerm, mul_zero] at hBal
        linarith
    rw [D.outflow_mk_castSucc] at hOutPos
    have hExistsArc : ∃ e : D.ArcAt i_m, D.src e = u_m ∧ 0 < z ⟨i_m, e⟩ := by
      by_contra hNo
      push Not at hNo
      have hSumNonpos :
          (∑ e ∈ Finset.univ.filter (fun e : D.ArcAt i_m ↦ D.src e = u_m), z ⟨i_m, e⟩) ≤ 0 :=
        Finset.sum_nonpos fun e he ↦ hNo e (Finset.mem_filter.mp he).2
      linarith
    rcases hExistsArc with ⟨e_m, heSrc, hePos⟩
    let nodes' : ∀ (k : Fin (n + 1)), (k : ℕ) ≤ m + 1 → D.Layer k :=
      fun k hk ↦
        if hkEq : k = i_m.succ then hkEq ▸ D.dst e_m
        else nodes k (by
          have hNe : (k : ℕ) ≠ m + 1 := fun hv ↦ hkEq (Fin.ext hv)
          omega)
    let arcs' : ∀ (i : Fin n), (i : ℕ) < m + 1 → D.ArcAt i :=
      fun i hi ↦
        if hiEq : i = i_m then hiEq ▸ e_m
        else arcs i (by
          have hNe : (i : ℕ) ≠ m := fun hv ↦ hiEq (Fin.ext hv)
          omega)
    refine ⟨nodes', arcs', fun i hi ↦ ?_⟩
    by_cases hiEq : i = i_m
    · subst hiEq
      have hCastNe : i_m.castSucc ≠ i_m.succ := i_m.castSucc_lt_succ.ne
      dsimp only [arcs', nodes']
      rw [dite_eq_left rfl, dite_eq_right hCastNe, dite_eq_left rfl]
      exact ⟨heSrc, rfl, hePos⟩
    · have hiLt : (i : ℕ) < m := by
        have hNe : (i : ℕ) ≠ m := fun hv ↦ hiEq (Fin.ext hv)
        omega
      have hCastNe : i.castSucc ≠ i_m.succ := fun hEq ↦ by
        have hv := congrArg Fin.val hEq
        simp only [Fin.val_castSucc, Fin.val_succ, i_m] at hv
        omega
      have hSuccNe : i.succ ≠ i_m.succ := Fin.succ_inj.not.mpr hiEq
      dsimp only [arcs', nodes']
      rw [dite_eq_right hiEq, dite_eq_right hCastNe, dite_eq_right hSuccNe]
      exact hCompat i hiLt

/-- Positive-support path extraction: whenever `0 < n`, `0 < w`, `0 ≤ z`, and
`D.incidenceMatrix *ᵥ z = w • D.flowRhs`, there exists a root-to-terminal path `p : D.Path` whose
every traversed arc carries strictly positive flow `0 < z ⟨i, p.arc i⟩`. -/
theorem exists_pos_path_of_mulVec_eq_smul {D : DecisionDiagram n} {z : D.Arc → ℝ} {w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hz : 0 ≤ z) (hFlow : D.incidenceMatrix *ᵥ z = w • D.flowRhs) :
    ∃ p : D.Path, ∀ i : Fin n, 0 < z ⟨i, p.arc i⟩ := by
  rcases exists_pos_prefix_of_mulVec_eq_smul hn hw hz hFlow n le_rfl with ⟨nodes, arcs, hCompat⟩
  refine ⟨{
    node := fun k ↦ nodes k (Nat.le_of_lt_succ k.isLt)
    arc := fun i ↦ arcs i i.isLt
    src_arc := fun i ↦ (hCompat i i.isLt).1
    dst_arc := fun i ↦ (hCompat i i.isLt).2.1
  }, fun i ↦ (hCompat i i.isLt).2.2⟩

end FlowConservationAndPathExtraction

/-! ### Bottleneck path decomposition and the fundamental polyhedral projection theorem -/

section PolyhedralProjection
variable {n : ℕ}

/-- Scaled bottleneck path decomposition: when `0 < n`, every nonnegative flow `z ≥ 0` satisfying
`M_D z = w • b_D` with `w ≥ 0` decomposes as a nonnegative linear combination of unit path flows
whose weights sum to `w`. -/
theorem exists_path_weights_of_mulVec_eq_smul {D : DecisionDiagram n} {z : D.Arc → ℝ} {w : ℝ}
    (hn : 0 < n) (hw : 0 ≤ w) (hz : 0 ≤ z) (hFlow : D.incidenceMatrix *ᵥ z = w • D.flowRhs) :
    ∃ α : D.Path → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p : D.Path, α p = w) ∧
      z = ∑ p : D.Path, α p • p.unitFlow := by
  classical
  set m := (Finset.univ.filter fun a : D.Arc ↦ 0 < z a).card with hm_def
  clear_value m
  symm at hm_def
  induction m using Nat.strong_induction_on generalizing z w with
  | ind m ih =>
    rcases eq_or_lt_of_le hw with rfl | hwPos
    · rw [zero_smul] at hFlow
      have hz0 := D.eq_zero_of_nonneg_of_mulVec_eq_zero hz hFlow
      refine ⟨0, fun _ ↦ le_rfl, Finset.sum_const_zero, ?_⟩
      simp [hz0]
    · rcases D.exists_pos_path_of_mulVec_eq_smul hn hwPos hz hFlow with ⟨p₀, hp₀⟩
      have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let δ : ℝ := Finset.univ.inf' hUnivNe (fun i : Fin n ↦ z ⟨i, p₀.arc i⟩)
      have hδPos : 0 < δ := (Finset.lt_inf'_iff hUnivNe).mpr fun i _ ↦ hp₀ i
      have hδLe : ∀ i : Fin n, δ ≤ z ⟨i, p₀.arc i⟩ :=
        fun i ↦ Finset.inf'_le (fun j : Fin n ↦ z ⟨j, p₀.arc j⟩) (Finset.mem_univ i)
      rcases Finset.exists_mem_eq_inf' hUnivNe (fun i : Fin n ↦ z ⟨i, p₀.arc i⟩) with
        ⟨i₀, _, hi₀Eq⟩
      let z' : D.Arc → ℝ := z - δ • p₀.unitFlow
      have hz'Nonneg : 0 ≤ z' := by
        intro a
        simp only [z', Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Path.unitFlow_apply,
          smul_eq_mul]
        by_cases hEq : p₀.arc a.1 = a.2
        · rw [ite_eq_left hEq, mul_one]
          have haEq : a = ⟨a.1, p₀.arc a.1⟩ := Sigma.ext rfl (heq_of_eq hEq.symm)
          rw [haEq]
          linarith [hδLe a.1]
        · rw [ite_eq_right hEq, mul_zero, sub_zero]; exact hz a
      have hz'Le : z' ≤ z := by
        intro a
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hMulNonneg : 0 ≤ δ * p₀.unitFlow a := mul_nonneg hδPos.le (p₀.unitFlow_nonneg a)
        linarith
      have hFlow' : D.incidenceMatrix *ᵥ z' = (w - δ) • D.flowRhs := by
        simp only [z', Matrix.mulVec_sub, Matrix.mulVec_smul,
          incidenceMatrix_mulVec_unitFlow, hFlow, sub_smul]
      have hw'Nonneg : 0 ≤ w - δ :=
        D.nonneg_of_nonneg_of_mulVec_eq_smul hn hz'Nonneg hFlow'
      have hCardLt : (Finset.univ.filter fun a : D.Arc ↦ 0 < z' a).card < m := by
        rw [← hm_def]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact lt_of_lt_of_le ha (hz'Le a)
        · let a₀ : D.Arc := ⟨i₀, p₀.arc i₀⟩
          refine ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp₀ i₀⟩, fun hMem ↦ ?_⟩
          have hPos := (Finset.mem_filter.mp hMem).2
          have ha₀Eq : p₀.arc a₀.1 = a₀.2 := rfl
          simp only [z', Pi.sub_apply, Pi.smul_apply, Path.unitFlow_apply, smul_eq_mul,
            ite_eq_left ha₀Eq, mul_one] at hPos
          change 0 < z ⟨i₀, p₀.arc i₀⟩ - δ at hPos
          linarith [hi₀Eq]
      rcases ih _ hCardLt hw'Nonneg hz'Nonneg hFlow' rfl with ⟨α', hα'Nonneg, hα'Sum, hz'Eq⟩
      let α : D.Path → ℝ := fun p ↦ α' p + if p = p₀ then δ else 0
      refine ⟨α, ?_, ?_, ?_⟩
      · intro p
        dsimp only [α]
        split_ifs
        · linarith [hα'Nonneg p, hδPos]
        · linarith [hα'Nonneg p]
      · simp only [α, Finset.sum_add_distrib, hα'Sum, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
      · have hSumEq :
            (∑ p : D.Path, α p • p.unitFlow) =
              (∑ p : D.Path, α' p • p.unitFlow) + δ • p₀.unitFlow := by
          simp only [α, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        rw [hSumEq, ← hz'Eq]
        simp only [z', sub_add_cancel]

/-- Every pair `(y, z) ∈ D.networkFlowSet` decomposes into nonnegative path weights
`α : D.Path → ℝ` summing to `1` such that `z = ∑ p, α p • p.unitFlow` and
`y = ∑ p, α p • p.toBinaryVec`. -/
theorem exists_path_weights_of_mem_networkFlowSet {D : DecisionDiagram n}
    {y : Fin n → ℝ} {z : D.Arc → ℝ} (hMem : (y, z) ∈ D.networkFlowSet) :
    ∃ α : D.Path → ℝ, (∀ p, 0 ≤ α p) ∧ (∑ p : D.Path, α p = 1) ∧
      z = (∑ p : D.Path, α p • p.unitFlow) ∧
      y = ∑ p : D.Path, α p • p.toBinaryVec := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p₀ : D.Path :=
      { node := fun k ↦ D.layerWitness k
        arc := fun i ↦ i.elim0
        src_arc := fun i ↦ i.elim0
        dst_arc := fun i ↦ i.elim0 }
    have hSub : Subsingleton D.Path :=
      ⟨fun p q ↦ Path.ext_arc fun i ↦ i.elim0⟩
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
    · rw [Finset.sum_eq_single p₀]
      · intro p _ hp; exact absurd (hSub.elim p p₀) hp
      · intro hp₀; exact absurd (Finset.mem_univ p₀) hp₀
    · funext ⟨i, _⟩; exact i.elim0
    · funext i; exact i.elim0
  · rcases mem_networkFlowSet_iff.mp hMem with ⟨hz, hFlow, hy⟩
    dsimp only at hz hFlow hy
    have hFlow1 : D.incidenceMatrix *ᵥ z = (1 : ℝ) • D.flowRhs := by
      rw [one_smul]; exact hFlow
    rcases D.exists_path_weights_of_mulVec_eq_smul hn zero_le_one hz hFlow1 with
      ⟨α, hαNonneg, hαSum, hzEq⟩
    refine ⟨α, hαNonneg, hαSum, hzEq, ?_⟩
    funext i
    rw [hy i]
    have hEval : ∀ e : D.ArcAt i, z ⟨i, e⟩ = ∑ p : D.Path, α p * p.unitFlow ⟨i, e⟩ := by
      intro e
      let a : D.Arc := ⟨i, e⟩
      change z a = _
      rw [hzEq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    simp only [hEval, Path.unitFlow_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Path.toBinaryVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, mem_oneArcs_iff]

/-- The network flow polytope `D.networkFlowSet` is convex in `ℝ^n × ℝ^A`. -/
theorem convex_networkFlowSet (D : DecisionDiagram n) : Convex ℝ D.networkFlowSet := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases mem_networkFlowSet_iff.mp hq₁ with ⟨hz₁, hFlow₁, hy₁⟩
  rcases mem_networkFlowSet_iff.mp hq₂ with ⟨hz₂, hFlow₂, hy₂⟩
  rw [mem_networkFlowSet_iff]
  refine ⟨add_nonneg (smul_nonneg ha hz₁) (smul_nonneg hb hz₂), ?_, fun i ↦ ?_⟩
  · change D.incidenceMatrix *ᵥ (a • q₁.2 + b • q₂.2) = D.flowRhs
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hFlow₁, hFlow₂, ← add_smul,
      hab, one_smul]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hy₁ i, hy₂ i, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl

/-- The projected network flow set `D.flowProjection` is convex in `ℝ^n`. -/
theorem convex_flowProjection (D : DecisionDiagram n) : Convex ℝ D.flowProjection :=
  D.convex_networkFlowSet.linear_image (LinearMap.fst ℝ (Fin n → ℝ) (D.Arc → ℝ))

/-- Fundamental polyhedral projection theorem: for every layered binary decision diagram `D`, the
coordinate projection of `D.networkFlowSet` equals `convexHull ℝ D.solutionSet`. -/
theorem flowProjection_eq_convexHull_solutionSet (D : DecisionDiagram n) :
    D.flowProjection = convexHull ℝ D.solutionSet := by
  refine Set.Subset.antisymm ?_ (convexHull_min D.solutionSet_subset_flowProjection
    D.convex_flowProjection)
  intro y hy
  rcases mem_flowProjection_iff.mp hy with ⟨z, hz, hFlow, hyEq⟩
  rcases D.exists_path_weights_of_mem_networkFlowSet (mem_networkFlowSet_iff.mpr ⟨hz, hFlow, hyEq⟩)
    with ⟨α, hαNonneg, hαSum, _, hyDecomp⟩
  have hcm : (Finset.univ : Finset D.Path).centerMass α Path.toBinaryVec = y := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hαSum, hyDecomp]
  exact hcm ▸ (Finset.univ : Finset D.Path).centerMass_mem_convexHull
    (fun p _ ↦ hαNonneg p) (by linarith [hαSum]) (fun p _ ↦ D.toBinaryVec_mem_solutionSet p)

/-- Single-layer bottom-up reduction preserves the projected network flow polytope. -/
@[simp, grind =] theorem flowProjection_reduceLayer (D : DecisionDiagram n) (i : Fin n) :
    (D.reduceLayer i).flowProjection = D.flowProjection := by
  rw [(D.reduceLayer i).flowProjection_eq_convexHull_solutionSet,
    D.flowProjection_eq_convexHull_solutionSet, D.solutionSet_reduceLayer]

/-- Iterated bottom-up node reduction preserves the projected network flow polytope. -/
@[simp, grind =] theorem flowProjection_reduce (D : DecisionDiagram n) :
    D.reduce.flowProjection = D.flowProjection := by
  rw [D.reduce.flowProjection_eq_convexHull_solutionSet,
    D.flowProjection_eq_convexHull_solutionSet, D.solutionSet_reduce]

/-- The projected network flow polytope `D.flowProjection` is compact in `ℝ^n`. -/
theorem isCompact_flowProjection (D : DecisionDiagram n) : IsCompact D.flowProjection := by
  rw [D.flowProjection_eq_convexHull_solutionSet]
  exact D.finite_solutionSet.isCompact_convexHull ℝ

/-- Every extreme point of `D.flowProjection` belongs to the encoded binary solution set
`D.solutionSet`. -/
theorem extremePoints_flowProjection_subset_solutionSet (D : DecisionDiagram n) :
    D.flowProjection.extremePoints ℝ ⊆ D.solutionSet := by
  rw [D.flowProjection_eq_convexHull_solutionSet]
  exact extremePoints_convexHull_subset

/-- Every extreme point of `D.flowProjection` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_of_mem_extremePoints_flowProjection {D : DecisionDiagram n} {y : Fin n → ℝ}
    (hy : y ∈ D.flowProjection.extremePoints ℝ) : IsBinaryVec y :=
  D.isBinaryVec_of_mem_solutionSet (D.extremePoints_flowProjection_subset_solutionSet hy)

end PolyhedralProjection

/-! ### Sandwich bounds, multi-diagram intersections, and LP relaxation incomparability -/

section SandwichBoundsAndIncomparability
variable {n : ℕ}

/-- Inner polyhedral bound: if `D` is a restricted decision diagram for `Y`, then
`D.flowProjection ⊆ convexHull ℝ Y`. -/
theorem flowProjection_subset_convexHull_of_isRestrictedFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsRestrictedFor Y) :
    D.flowProjection ⊆ convexHull ℝ Y := by
  rw [D.flowProjection_eq_convexHull_solutionSet]
  exact D.convexHull_solutionSet_subset_of_isRestrictedFor h

/-- Outer polyhedral bound: if `D` is a relaxed decision diagram for `Y`, then
`convexHull ℝ Y ⊆ D.flowProjection`. -/
theorem convexHull_subset_flowProjection_of_isRelaxedFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsRelaxedFor Y) :
    convexHull ℝ Y ⊆ D.flowProjection := by
  rw [D.flowProjection_eq_convexHull_solutionSet]
  exact D.convexHull_subset_convexHull_solutionSet_of_isRelaxedFor h

/-- Exact polyhedral identity: if `D` is an exact decision diagram for `Y`, then
`D.flowProjection = convexHull ℝ Y`. -/
theorem flowProjection_eq_convexHull_of_isExactFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsExactFor Y) :
    D.flowProjection = convexHull ℝ Y := by
  rw [D.flowProjection_eq_convexHull_solutionSet]
  exact D.convexHull_solutionSet_eq_of_isExactFor h

/-- Combined inner and outer polyhedral sandwich inclusions for a restricted diagram `Din` and a
relaxed diagram `Dout` of `Y`. -/
theorem flowProjection_sandwich_of_isRestrictedFor_of_isRelaxedFor
    {Din Dout : DecisionDiagram n} {Y : Set (Fin n → ℝ)}
    (hIn : Din.IsRestrictedFor Y) (hOut : Dout.IsRelaxedFor Y) :
    Din.flowProjection ⊆ convexHull ℝ Y ∧ convexHull ℝ Y ⊆ Dout.flowProjection :=
  ⟨flowProjection_subset_convexHull_of_isRestrictedFor hIn,
    convexHull_subset_flowProjection_of_isRelaxedFor hOut⟩

/-- Multi-diagram intersection relaxation: if `R ⊆ ℝ^n` is convex with `Y ⊆ R` and `(D α)` is a
family of decision diagrams each relaxed for some superset `Y' α ⊇ Y`, then
`convexHull ℝ Y ⊆ R ∩ ⋂ α, (D α).flowProjection`. -/
theorem convexHull_subset_inter_iInter_flowProjection {ι : Sort*}
    {Y R : Set (Fin n → ℝ)} {Y' : ι → Set (Fin n → ℝ)} {D : ι → DecisionDiagram n}
    (hR : Convex ℝ R) (hYR : Y ⊆ R)
    (hYY' : ∀ α : ι, Y ⊆ Y' α) (hRelax : ∀ α : ι, (D α).IsRelaxedFor (Y' α)) :
    convexHull ℝ Y ⊆ R ∩ ⋂ α : ι, (D α).flowProjection := by
  refine Set.subset_inter (convexHull_min hYR hR) (Set.subset_iInter fun α ↦ ?_)
  have hRelaxY : (D α).IsRelaxedFor Y :=
    isRelaxedFor_iff.mpr ((hYY' α).trans (isRelaxedFor_iff.mp (hRelax α)))
  exact convexHull_subset_flowProjection_of_isRelaxedFor hRelaxY

/-- Constraint matrix `G ∈ ℝ^{3 × 2}` encoding `-2 y_0 - 2 y_1 ≥ -1`, `y_0 - y_1 ≥ 0`, and
`-y_0 + y_1 ≥ 0` for the two-variable LP-incomparability witness. -/
@[expose] def incompMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun (r : Fin 3) (c : Fin 2) ↦
    match (r : ℕ), (c : ℕ) with
    | 0, _ => -2
    | 1, 0 => 1
    | 1, _ => -1
    | _, 0 => -1
    | _, _ => 1

lemma incompMatrix_def :
    incompMatrix =
      Matrix.of fun (r : Fin 3) (c : Fin 2) ↦
        match (r : ℕ), (c : ℕ) with
        | 0, _ => -2
        | 1, 0 => 1
        | 1, _ => -1
        | _, 0 => -1
        | _, _ => 1 := rfl

@[simp, grind =] lemma incompMatrix_apply (r : Fin 3) (c : Fin 2) :
    incompMatrix r c =
      match (r : ℕ), (c : ℕ) with
      | 0, _ => -2
      | 1, 0 => 1
      | 1, _ => -1
      | _, 0 => -1
      | _, _ => 1 := rfl

/-- Right-hand side vector `h = (-1, 0, 0) ∈ ℝ^3` for the two-variable LP-incomparability
witness. -/
@[expose] def incompRhs : Fin 3 → ℝ :=
  fun r ↦ if (r : ℕ) = 0 then -1 else 0

lemma incompRhs_def : incompRhs = fun r : Fin 3 ↦ if (r : ℕ) = 0 then -1 else 0 := rfl

@[simp, grind =] lemma incompRhs_apply (r : Fin 3) :
    incompRhs r = if (r : ℕ) = 0 then -1 else 0 := rfl

/-- Binary feasible set `Y = {y ∈ {0, 1}^2 : incompMatrix *ᵥ y ≥ incompRhs}` of the
LP-incomparability witness. -/
@[expose] def incompBinarySet : Set (Fin 2 → ℝ) :=
  {y : Fin 2 → ℝ | IsBinaryVec y ∧ incompRhs ≤ incompMatrix *ᵥ y}

lemma incompBinarySet_def :
    incompBinarySet = {y : Fin 2 → ℝ | IsBinaryVec y ∧ incompRhs ≤ incompMatrix *ᵥ y} := rfl

@[simp, grind =] lemma mem_incompBinarySet_iff {y : Fin 2 → ℝ} :
    y ∈ incompBinarySet ↔ IsBinaryVec y ∧ incompRhs ≤ incompMatrix *ᵥ y := Iff.rfl

/-- Continuous linear relaxation `Relax(Y) = {y ∈ [0, 1]^2 : incompMatrix *ᵥ y ≥ incompRhs}` of
`incompBinarySet`. -/
@[expose] def incompLPRelaxSet : Set (Fin 2 → ℝ) :=
  {y : Fin 2 → ℝ | IsUnitIntervalVec y ∧ incompRhs ≤ incompMatrix *ᵥ y}

lemma incompLPRelaxSet_def :
    incompLPRelaxSet =
      {y : Fin 2 → ℝ | IsUnitIntervalVec y ∧ incompRhs ≤ incompMatrix *ᵥ y} := rfl

@[simp, grind =] lemma mem_incompLPRelaxSet_iff {y : Fin 2 → ℝ} :
    y ∈ incompLPRelaxSet ↔ IsUnitIntervalVec y ∧ incompRhs ≤ incompMatrix *ᵥ y := Iff.rfl

/-- Width-`1` depth-`2` relaxed decision diagram encoding `{(0, 0), (1, 0)} ⊆ {0, 1}^2`: stage `0`
admits both labels `0` and `1`, whereas stage `1` forces label `0`. -/
@[expose] def incompRelaxedBDD : DecisionDiagram.{u} 2 where
  Layer _ := PUnit.{u + 1}
  fintypeLayer _ := inferInstance
  decidableEqLayer _ := inferInstance
  layerWitness _ := PUnit.unit
  uniqueRoot := inferInstance
  uniqueTerminal := inferInstance
  ArcAt _ := ULift.{u} Bool
  fintypeArcAt _ := inferInstance
  decidableEqArcAt _ := inferInstance
  src _ := PUnit.unit
  dst _ := PUnit.unit
  arcLabel {i} b := if (i : ℕ) = 0 then b.down else false

private lemma eq_zero_of_mem_incompBinarySet {y : Fin 2 → ℝ} (hy : y ∈ incompBinarySet) :
    y = 0 := by
  rcases mem_incompBinarySet_iff.mp hy with ⟨hyBin, hIneq⟩
  have h0 := hIneq 0
  have h1 := hIneq 1
  have h2 := hIneq 2
  simp only [incompRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Fin.val_two, incompMatrix_apply] at h0 h1 h2
  have hb0 := isBinary_iff _ |>.mp (isBinaryVec_iff.mp hyBin 0)
  have hb1 := isBinary_iff _ |>.mp (isBinaryVec_iff.mp hyBin 1)
  rcases hb0 with hy0 | hy0 <;> rcases hb1 with hy1 | hy1
  · funext i; fin_cases i <;> [exact hy0; exact hy1]
  · norm_num [hy0, hy1] at h1
  · norm_num [hy0, hy1] at h2
  · norm_num [hy0, hy1] at h0

/-- `incompRelaxedBDD` is a relaxed decision diagram for `incompBinarySet`. -/
theorem isRelaxedFor_incompRelaxedBDD :
    (incompRelaxedBDD.{u}).IsRelaxedFor incompBinarySet := by
  rw [isRelaxedFor_iff]
  intro y hy
  rw [eq_zero_of_mem_incompBinarySet hy, mem_solutionSet_iff]
  refine ⟨{
    node := fun _ ↦ PUnit.unit
    arc := fun _ ↦ ULift.up false
    src_arc := fun _ ↦ rfl
    dst_arc := fun _ ↦ rfl
  }, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- The continuous linear relaxation `incompLPRelaxSet` is not contained in
`incompRelaxedBDD.flowProjection` (witnessed by `(1/4, 1/4)`). -/
theorem not_incompLPRelaxSet_subset_flowProjection :
    ¬ (incompLPRelaxSet ⊆ (incompRelaxedBDD.{u}).flowProjection) := by
  intro hSub
  let yLP : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hyLP : yLP ∈ incompLPRelaxSet := by
    rw [mem_incompLPRelaxSet_iff]
    refine ⟨isUnitIntervalVec_iff.mpr fun _ ↦ by norm_num [yLP], fun r ↦ ?_⟩
    fin_cases r <;>
      norm_num [yLP, incompRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        incompMatrix_apply]
  rcases mem_flowProjection_iff.mp (hSub hyLP) with ⟨z, _, _, hyEq⟩
  have h1 := hyEq 1
  have hEmpty : (incompRelaxedBDD.{u}).oneArcs 1 = ∅ := by
    ext e
    rw [mem_oneArcs_iff]
    exact iff_of_false Bool.false_ne_true (Finset.notMem_empty e)
  rw [hEmpty, Finset.sum_empty] at h1
  norm_num [yLP] at h1

/-- The projected network flow polytope `incompRelaxedBDD.flowProjection` is not contained in the
continuous linear relaxation `incompLPRelaxSet` (witnessed by `(1, 0)`). -/
theorem not_flowProjection_subset_incompLPRelaxSet :
    ¬ ((incompRelaxedBDD.{u}).flowProjection ⊆ incompLPRelaxSet) := by
  intro hSub
  let p₁ : (incompRelaxedBDD.{u}).Path :=
    { node := fun _ ↦ PUnit.unit
      arc := fun _ ↦ ULift.up true
      src_arc := fun _ ↦ rfl
      dst_arc := fun _ ↦ rfl }
  have hp₁Mem : p₁.toBinaryVec ∈ incompLPRelaxSet := hSub (toBinaryVec_mem_flowProjection p₁)
  rcases mem_incompLPRelaxSet_iff.mp hp₁Mem with ⟨_, hIneq⟩
  have h2 := hIneq 2
  have hp₁0 : p₁.toBinaryVec 0 = 1 := rfl
  have hp₁1 : p₁.toBinaryVec 1 = 0 := rfl
  simp only [incompRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Fin.val_two, incompMatrix_apply, hp₁0, hp₁1] at h2
  norm_num at h2

/-- Strict polyhedral incomparability between continuous linear relaxations and relaxed decision
diagram flow projections on `ℝ^2`: there exist a linear inequality system `G y ≥ h` and a relaxed
decision diagram `D` for `Y = {y ∈ {0, 1}^2 : G y ≥ h}` whose flow projection neither contains nor
is contained in `Relax(Y) = {y ∈ [0, 1]^2 : G y ≥ h}`. -/
theorem exists_relaxed_flowProjection_incomparable_lpRelax :
    ∃ (m : ℕ) (G : Matrix (Fin m) (Fin 2) ℝ) (h : Fin m → ℝ) (D : DecisionDiagram.{u} 2),
      D.IsRelaxedFor {y : Fin 2 → ℝ | IsBinaryVec y ∧ h ≤ G *ᵥ y} ∧
        ¬ ({y : Fin 2 → ℝ | IsUnitIntervalVec y ∧ h ≤ G *ᵥ y} ⊆ D.flowProjection) ∧
        ¬ (D.flowProjection ⊆ {y : Fin 2 → ℝ | IsUnitIntervalVec y ∧ h ≤ G *ᵥ y}) :=
  ⟨3, incompMatrix, incompRhs, incompRelaxedBDD.{u}, isRelaxedFor_incompRelaxedBDD,
    not_incompLPRelaxSet_subset_flowProjection, not_flowProjection_subset_incompLPRelaxSet⟩

end SandwichBoundsAndIncomparability

end DecisionDiagram
end Optimization

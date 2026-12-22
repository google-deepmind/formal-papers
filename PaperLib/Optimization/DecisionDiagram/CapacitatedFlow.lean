module

public import PaperLib.Optimization.DecisionDiagram.Layered
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacitated Decision Diagrams, Unit Network Flows, and Benders Cut Hierarchy

Foundational theory of capacitated layered decision diagrams in two-stage discrete optimization
following Lozano and Smith (2018): incoming-layer path-slice uniqueness
(`ArcLayeredDD.pairwise_layer_arcIn_lt_of_isArcPath`,
`ArcLayeredDD.eq_of_mem_isArcPath_of_layer_arcOut_eq`,
`ArcLayeredDD.eq_of_mem_isArcPath_of_layer_arcIn_eq`), single-class capacitated decision diagram
carriers (`CapacitatedDD`), compatible root-to-terminal paths
(`CapacitatedDD.IsCapCompatiblePath`), primal unit network flows and path-to-flow equivalence
(`IsUnitDDNetworkFlow`, `ddFlowCost`, `pathUnitFlow`), the LP dual network flow problem and weak
duality (`IsDualDDNetworkFlow`, `dualDDNetworkFlowObj`, `dualDDNetworkFlowObj_le_ddFlowCost`),
the Lozano–Smith two-stage epigraph Benders optimality cut hierarchy (`basicEpigraphCutLHS`,
`strategy1EpigraphCutLHS`, `strategy2EpigraphCutLHS`) over path-disjoint arc partitions
(`IsPathDisjointArcPartition`), cut dominance, global epigraph validity
(`basic ≤ strat1 ≤ strat2 ≤ pathCost c p`), and a 4-node diamond strict-dominance benchmark.

## Main declarations

- **Incoming-layer monotonicity & slice uniqueness**:
  `ArcLayeredDD.pairwise_layer_arcIn_lt_of_isArcPath`,
  `ArcLayeredDD.eq_of_mem_isArcPath_of_layer_arcOut_eq`,
  `ArcLayeredDD.eq_of_mem_isArcPath_of_layer_arcIn_eq`.
- **Capacitated diagrams & primal flows**: `CapacitatedDD`, `CapacitatedDD.IsCapCompatiblePath`,
  `CapacitatedDD.IsCapCompatiblePath.nodup`, `IsUnitDDNetworkFlow`, `ddFlowCost`, `pathUnitFlow`,
  `isBinaryVec_pathUnitFlow`, `ddFlowCost_pathUnitFlow_of_nodup`,
  `ddFlowCost_pathUnitFlow_of_isRootTerminalPath`,
  `isUnitDDNetworkFlow_pathUnitFlow_of_nonneg`,
  `isUnitDDNetworkFlow_pathUnitFlow_of_isUnitIntervalVec`, `isUnitDDNetworkFlow_pathUnitFlow`.
- **Dual network flow LP & weak duality**: `IsDualDDNetworkFlow`, `dualDDNetworkFlowObj`,
  `dualDDNetworkFlowObj_le_ddFlowCost`, `dualDDNetworkFlowObj_le_pathCost_of_nonneg`,
  `dualDDNetworkFlowObj_le_pathCost_of_isUnitIntervalVec`, `dualDDNetworkFlowObj_le_pathCost`.
- **Epigraph Benders cut hierarchy, dominance & validity**: `IsPathDisjointArcPartition`,
  `CapacitatedDD.outLayerCapArcs`, `card_filter_le_one_of_arcIn_eq_terminal`,
  `isPathDisjointArcPartition_outLayerCapArcs`, `basicEpigraphCutLHS`,
  `basicEpigraphCutLHS_eq_dualDDNetworkFlowObj`, `minArcDualCoeff`, `minArcDualCoeff_empty`,
  `minArcDualCoeff_nonpos`, `minArcDualCoeff_le_of_mem`, `sum_filter_le_minArcDualCoeff`,
  `minArcDualCoeff_mono_coeff`, `strategy1EpigraphCutLHS`, `liftedArcDualCoeff`,
  `le_liftedArcDualCoeff`, `liftedArcDualCoeff_nonpos`, `liftedArcDualCoeff_le_sub_of_lt`,
  `strategy2EpigraphCutLHS`, `basicEpigraphCutLHS_le_strategy1EpigraphCutLHS`,
  `strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS`, `epigraphCut_dominance`,
  `strategy2EpigraphCutLHS_le_pi_sub_pi`, `strategy2EpigraphCutLHS_le_pathCost_of_nonneg`,
  `strategy2EpigraphCutLHS_le_pathCost`, `strategy1EpigraphCutLHS_le_pathCost_of_nonneg`,
  `strategy1EpigraphCutLHS_le_pathCost`, `basicEpigraphCutLHS_le_pathCost_of_nonneg`,
  `basicEpigraphCutLHS_le_pathCost`, `epigraphCut_dominance_and_validity_of_nonneg`,
  `epigraphCut_dominance_and_validity`.
- **Strict dominance benchmark**: `strictDominanceDD`,
  `instIsUniformLayeredDDStrictDominanceDD`, `strictDominanceCapDD`,
  `instIsUniformLayeredDDStrictDominanceCapDD`, `strictDominanceCost`, `strictDominancePi`,
  `strictDominancePsi`, `strictDominanceLB`, `strictDominance_basic_eval`,
  `strictDominance_strat1_eval`, `strictDominance_strat2_eval`,
  `strictDominance_cut_hierarchy_witness`.
-/

public section

namespace Optimization.DecisionDiagram

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred _) s x

private lemma cfilter_subset {α : Type*} (p : α → Prop) (s : Finset α) :
    @Finset.filter α p (Classical.decPred _) s ⊆ s :=
  @Finset.filter_subset α p (Classical.decPred _) s

/-! ### 1. Incoming-layer monotonicity and slice uniqueness along directed paths -/

namespace ArcLayeredDD

section PathSlice
variable {N A V : Type*} {k : ℕ} (D : ArcLayeredDD N A V k) [IsLayeredDD D]

/-- Along any directed arc path in a layered decision diagram, `D.layer (D.arcIn a)` is strictly
increasing. -/
theorem pairwise_layer_arcIn_lt_of_isArcPath {u v : N} {p : List A} (hp : D.IsArcPath u v p) :
    p.Pairwise (fun a b ↦ D.layer (D.arcIn a) < D.layer (D.arcIn b)) := by
  induction p generalizing u with
  | nil => exact List.Pairwise.nil
  | cons a q ih =>
    rw [D.isArcPath_cons_iff] at hp
    exact List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_le_of_lt
      (D.layer_le_layer_arcOut_of_mem_isArcPath hp.2 hb)
      (IsLayeredDD.layer_arcOut_lt_arcIn (D := D) b), ih hp.2⟩

/-- Two arcs on a common directed path in a layered decision diagram with equal outgoing-node
layers must be equal. -/
theorem eq_of_mem_isArcPath_of_layer_arcOut_eq {u v : N} {p : List A} (hp : D.IsArcPath u v p)
    {a b : A} (ha : a ∈ p) (hb : b ∈ p) (hl : D.layer (D.arcOut a) = D.layer (D.arcOut b)) :
    a = b := by
  induction p generalizing u with
  | nil => simp at ha
  | cons c q ih =>
    have hpair := List.pairwise_cons.mp (D.pairwise_layer_arcOut_lt_of_isArcPath hp)
    rcases List.mem_cons.mp ha with rfl | haq <;> rcases List.mem_cons.mp hb with rfl | hbq
    · rfl
    · exact absurd hl (ne_of_lt (hpair.1 _ hbq))
    · exact absurd hl.symm (ne_of_lt (hpair.1 _ haq))
    · exact ih (D.isArcPath_cons_iff.mp hp).2 haq hbq

/-- Two arcs on a common directed path in a layered decision diagram with equal incoming-node
layers must be equal. -/
theorem eq_of_mem_isArcPath_of_layer_arcIn_eq {u v : N} {p : List A} (hp : D.IsArcPath u v p)
    {a b : A} (ha : a ∈ p) (hb : b ∈ p) (hl : D.layer (D.arcIn a) = D.layer (D.arcIn b)) :
    a = b := by
  induction p generalizing u with
  | nil => simp at ha
  | cons c q ih =>
    have hpair := List.pairwise_cons.mp (D.pairwise_layer_arcIn_lt_of_isArcPath hp)
    rcases List.mem_cons.mp ha with rfl | haq <;> rcases List.mem_cons.mp hb with rfl | hbq
    · rfl
    · exact absurd hl (ne_of_lt (hpair.1 _ hbq))
    · exact absurd hl.symm (ne_of_lt (hpair.1 _ haq))
    · exact ih (D.isArcPath_cons_iff.mp hp).2 haq hbq

end PathSlice

end ArcLayeredDD

/-! ### 2. Capacitated decision diagrams and primal unit network flows -/

/-- Pure-data carrier of a `k`-layer Lozano–Smith capacitated decision diagram with node type `N`,
arc type `A`, arc-label value type `V`, and first-stage decision index type `K`. -/
@[ext]
structure CapacitatedDD (N A V K : Type*) (k : ℕ) extends ArcLayeredDD N A V k where
  /-- Finite subset of capacitated arcs (`\mathcal{A}_{\mathrm{cap}}`). -/
  capArcs : Finset A
  /-- Finite subset of first-stage decision indices (`\mathcal{U}_a`) controlling arc `a`. -/
  reqSet : A → Finset K

namespace CapacitatedDD
section Compatibility
variable {N A V K : Type*} {k : ℕ}

/-- Compatibility of an arc path `p` in `C` with a first-stage vector `y : K → ℝ`: `p` is a
root-to-terminal path whose capacitated arcs `a ∈ C.capArcs` satisfy `y q = 1` for every
`q ∈ C.reqSet a`. -/
def IsCapCompatiblePath (C : CapacitatedDD N A V K k) (y : K → ℝ) (p : List A) : Prop :=
  C.toArcLayeredDD.IsRootTerminalPath p ∧
    ∀ a ∈ p, a ∈ C.capArcs → ∀ q ∈ C.reqSet a, y q = 1

/-- Definitional formula for
`Optimization.DecisionDiagram.CapacitatedDD.IsCapCompatiblePath`. -/
lemma isCapCompatiblePath_def (C : CapacitatedDD N A V K k) (y : K → ℝ) (p : List A) :
    C.IsCapCompatiblePath y p = (C.toArcLayeredDD.IsRootTerminalPath p ∧
      ∀ a ∈ p, a ∈ C.capArcs → ∀ q ∈ C.reqSet a, y q = 1) := by
  rfl

/-- Characterization of `Optimization.DecisionDiagram.CapacitatedDD.IsCapCompatiblePath`. -/
theorem isCapCompatiblePath_iff (C : CapacitatedDD N A V K k) {y : K → ℝ} {p : List A} :
    C.IsCapCompatiblePath y p ↔ C.toArcLayeredDD.IsRootTerminalPath p ∧
      ∀ a ∈ p, a ∈ C.capArcs → ∀ q ∈ C.reqSet a, y q = 1 :=
  Iff.rfl

/-- Every `y`-compatible path is a root-to-terminal path in `C.toArcLayeredDD`. -/
theorem IsCapCompatiblePath.isRootTerminalPath {C : CapacitatedDD N A V K k} {y : K → ℝ}
    {p : List A} (hp : C.IsCapCompatiblePath y p) : C.toArcLayeredDD.IsRootTerminalPath p :=
  hp.1

/-- Capacitated-arc first-stage requirement equation along a `y`-compatible path. -/
theorem IsCapCompatiblePath.eq_one_of_mem_capArcs {C : CapacitatedDD N A V K k} {y : K → ℝ}
    {p : List A} (hp : C.IsCapCompatiblePath y p) {a : A} (hap : a ∈ p) (ha : a ∈ C.capArcs)
    {q : K} (hq : q ∈ C.reqSet a) : y q = 1 :=
  hp.2 a hap ha q hq

/-- Every `y`-compatible path in a layered capacitated decision diagram is duplicate-free. -/
theorem IsCapCompatiblePath.nodup {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD]
    {y : K → ℝ} {p : List A} (hp : C.IsCapCompatiblePath y p) : p.Nodup :=
  C.toArcLayeredDD.nodup_of_isRootTerminalPath hp.isRootTerminalPath

end Compatibility
end CapacitatedDD

export CapacitatedDD (IsCapCompatiblePath)

section PrimalUnitFlow
variable {N A V K : Type*} {k : ℕ}

/-- Primal unit `root`-to-`terminal` network flow feasibility on `C` at first-stage vector
`y : K → ℝ`. -/
structure IsUnitDDNetworkFlow [Fintype A] (C : CapacitatedDD N A V K k) (y : K → ℝ)
    (v : A → ℝ) : Prop where
  /-- Arc flow values are nonnegative. -/
  nonneg : ∀ a, 0 ≤ v a
  /-- Net outflow at `C.root` equals `1`. -/
  root_balance : (∑ a ∈ C.toArcLayeredDD.outArcs C.root, v a) -
    (∑ a ∈ C.toArcLayeredDD.inArcs C.root, v a) = 1
  /-- Net outflow at `C.terminal` equals `-1`. -/
  terminal_balance : (∑ a ∈ C.toArcLayeredDD.outArcs C.terminal, v a) -
    (∑ a ∈ C.toArcLayeredDD.inArcs C.terminal, v a) = -1
  /-- Flow conservation (`0` net outflow) holds at every intermediate node. -/
  mid_balance : ∀ n, n ≠ C.root → n ≠ C.terminal →
    (∑ a ∈ C.toArcLayeredDD.outArcs n, v a) - (∑ a ∈ C.toArcLayeredDD.inArcs n, v a) = 0
  /-- Capacitated arcs satisfy `v a ≤ y q` for every `q ∈ C.reqSet a`. -/
  arc_cap : ∀ a ∈ C.capArcs, ∀ q ∈ C.reqSet a, v a ≤ y q

/-- Characterization of `Optimization.DecisionDiagram.IsUnitDDNetworkFlow`. -/
theorem isUnitDDNetworkFlow_iff [Fintype A] {C : CapacitatedDD N A V K k}
    {y : K → ℝ} {v : A → ℝ} : IsUnitDDNetworkFlow C y v ↔ (∀ a, 0 ≤ v a) ∧
      ((∑ a ∈ C.toArcLayeredDD.outArcs C.root, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs C.root, v a) = 1) ∧
      ((∑ a ∈ C.toArcLayeredDD.outArcs C.terminal, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs C.terminal, v a) = -1) ∧
      (∀ n, n ≠ C.root → n ≠ C.terminal → (∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs n, v a) = 0) ∧
      (∀ a ∈ C.capArcs, ∀ q ∈ C.reqSet a, v a ≤ y q) :=
  ⟨fun h ↦ ⟨h.nonneg, h.root_balance, h.terminal_balance, h.mid_balance, h.arc_cap⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Linear objective cost `∑ a, c a * v a` of an arc flow `v : A → ℝ` under arc costs `c : A → ℝ`.
-/
def ddFlowCost [Fintype A] (c : A → ℝ) (v : A → ℝ) : ℝ := ∑ a, c a * v a

/-- Definitional formula for `Optimization.DecisionDiagram.ddFlowCost`. -/
lemma ddFlowCost_def [Fintype A] (c : A → ℝ) (v : A → ℝ) : ddFlowCost c v = ∑ a, c a * v a := by
  rfl

/-- The flow cost of the zero flow vector is `0`. -/
@[simp]
theorem ddFlowCost_zero [Fintype A] (c : A → ℝ) : ddFlowCost c 0 = 0 := by simp [ddFlowCost_def]

/-- Binary unit flow vector induced by `p : List A`, assigning `1` to arcs in `p` and `0`
otherwise. -/
noncomputable def pathUnitFlow (p : List A) (a : A) : ℝ :=
  @ite ℝ (a ∈ p) (Classical.propDecidable _) 1 0

/-- Definitional formula for `Optimization.DecisionDiagram.pathUnitFlow`. -/
lemma pathUnitFlow_def (p : List A) (a : A) :
    pathUnitFlow p a = @ite ℝ (a ∈ p) (Classical.propDecidable _) 1 0 := by rfl

/-- The unit flow vector of the empty path vanishes identically. -/
@[simp] theorem pathUnitFlow_nil (a : A) : pathUnitFlow ([] : List A) a = 0 := by
  simp [pathUnitFlow_def]

/-- `pathUnitFlow p a = 1` whenever `a ∈ p`. -/
theorem pathUnitFlow_eq_one {p : List A} {a : A} (ha : a ∈ p) : pathUnitFlow p a = 1 := by
  simp [pathUnitFlow_def, ha]

/-- `pathUnitFlow p a = 0` whenever `a ∉ p`. -/
theorem pathUnitFlow_eq_zero {p : List A} {a : A} (ha : a ∉ p) : pathUnitFlow p a = 0 := by
  simp [pathUnitFlow_def, ha]

/-- `pathUnitFlow p` is nonnegative at every arc. -/
theorem pathUnitFlow_nonneg (p : List A) (a : A) : 0 ≤ pathUnitFlow p a := by
  classical
  rw [pathUnitFlow_def]; split_ifs <;> norm_num

/-- `pathUnitFlow p` is at most `1` at every arc. -/
theorem pathUnitFlow_le_one (p : List A) (a : A) : pathUnitFlow p a ≤ 1 := by
  classical
  rw [pathUnitFlow_def]; split_ifs <;> norm_num

/-- Every coordinate of `pathUnitFlow p` is binary. -/
theorem isBinary_pathUnitFlow (p : List A) (a : A) : IsBinary (pathUnitFlow p a) := by
  classical
  rw [pathUnitFlow_def, isBinary_iff]; split_ifs <;> simp

/-- `pathUnitFlow p` is a binary vector in `{0, 1}^A`. -/
theorem isBinaryVec_pathUnitFlow (p : List A) : IsBinaryVec (pathUnitFlow p) :=
  isBinaryVec_iff.mpr (isBinary_pathUnitFlow p)

private lemma pathUnitFlow_cons_of_notMem {a : A} {p : List A} (ha : a ∉ p) (b : A) :
    pathUnitFlow (a :: p) b =
      @ite ℝ (b = a) (Classical.propDecidable _) 1 0 + pathUnitFlow p b := by
  classical
  by_cases hba : b = a
  · subst hba; rw [pathUnitFlow_eq_one List.mem_cons_self, pathUnitFlow_eq_zero ha]; simp
  · have hmem : (b ∈ a :: p) ↔ b ∈ p := by simp [hba]
    simp [pathUnitFlow_def, hba, hmem]

/-- For any duplicate-free arc list `p`, `ddFlowCost c (pathUnitFlow p) = pathCost c p`. -/
@[simp]
theorem ddFlowCost_pathUnitFlow_of_nodup [Fintype A] (c : A → ℝ) {p : List A}
    (hp : p.Nodup) : ddFlowCost c (pathUnitFlow p) = pathCost c p := by
  classical
  induction p with
  | nil => simp [ddFlowCost_def]
  | cons a q ih =>
    obtain ⟨ha_notMem, hq_nodup⟩ := List.nodup_cons.mp hp
    have hstep : ∀ b : A, c b * pathUnitFlow (a :: q) b =
        (if b = a then c a else 0) + c b * pathUnitFlow q b := fun b ↦ by
      rw [pathUnitFlow_cons_of_notMem ha_notMem b, mul_add]
      congr 1; by_cases hba : b = a <;> [subst hba; skip] <;> simp [*]
    rw [ddFlowCost_def]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← ddFlowCost_def, ih hq_nodup, pathCost_cons]

/-- Along any root-to-terminal path `p`, `ddFlowCost c (pathUnitFlow p) = pathCost c p`. -/
theorem ddFlowCost_pathUnitFlow_of_isRootTerminalPath [Fintype A]
    (D : ArcLayeredDD N A V k) [IsLayeredDD D] (c : A → ℝ) {p : List A}
    (hp : D.IsRootTerminalPath p) : ddFlowCost c (pathUnitFlow p) = pathCost c p :=
  ddFlowCost_pathUnitFlow_of_nodup c (D.nodup_of_isRootTerminalPath hp)

/-- Along any `y`-compatible path `p`, `ddFlowCost c (pathUnitFlow p) = pathCost c p`. -/
theorem CapacitatedDD.IsCapCompatiblePath.ddFlowCost_pathUnitFlow [Fintype A]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ} {p : List A}
    (hp : C.IsCapCompatiblePath y p) (c : A → ℝ) :
    ddFlowCost c (pathUnitFlow p) = pathCost c p :=
  ddFlowCost_pathUnitFlow_of_nodup c hp.nodup

private lemma netOutflow_pathUnitFlow_of_isArcPath [Fintype A] (D : ArcLayeredDD N A V k)
    {u w : N} {p : List A} (hp : D.IsArcPath u w p) (hnodup : p.Nodup) (n : N) :
    (∑ b ∈ D.outArcs n, pathUnitFlow p b) - (∑ b ∈ D.inArcs n, pathUnitFlow p b) =
      @ite ℝ (u = n) (Classical.propDecidable _) 1 0 -
        @ite ℝ (w = n) (Classical.propDecidable _) 1 0 := by
  classical
  induction p generalizing u with
  | nil =>
    have huw := D.isArcPath_nil_iff.mp hp
    subst huw; simp
  | cons a q ih =>
    obtain ⟨hout, hq_path⟩ := D.isArcPath_cons_iff.mp hp
    obtain ⟨ha_notMem, hq_nodup⟩ := List.nodup_cons.mp hnodup
    have h_out : ∑ b ∈ D.outArcs n, pathUnitFlow (a :: q) b =
        @ite ℝ (u = n) (Classical.propDecidable _) 1 0 + ∑ b ∈ D.outArcs n, pathUnitFlow q b := by
      simp_rw [pathUnitFlow_cons_of_notMem ha_notMem]; rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_ite_eq' (D.outArcs n) a (fun _ ↦ (1 : ℝ))]
      simp only [D.mem_outArcs_iff, hout]
    have h_in : ∑ b ∈ D.inArcs n, pathUnitFlow (a :: q) b =
        @ite ℝ (D.arcIn a = n) (Classical.propDecidable _) 1 0 +
          ∑ b ∈ D.inArcs n, pathUnitFlow q b := by
      simp_rw [pathUnitFlow_cons_of_notMem ha_notMem]; rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_ite_eq' (D.inArcs n) a (fun _ ↦ (1 : ℝ))]; simp only [D.mem_inArcs_iff]
    linarith [ih hq_path hq_nodup, h_out, h_in]

/-- **Path-to-Flow Equivalence** (`y ≥ 0`): whenever `∀ q, 0 ≤ y q`, every `y`-compatible path
`p` induces a feasible primal unit network flow `pathUnitFlow p` for `y`. -/
theorem isUnitDDNetworkFlow_pathUnitFlow_of_nonneg [Fintype A]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ}
    (hy : ∀ q, 0 ≤ y q) {p : List A} (hp : C.IsCapCompatiblePath y p) :
    IsUnitDDNetworkFlow C y (pathUnitFlow p) where
  nonneg := pathUnitFlow_nonneg p
  root_balance := by
    classical
    simpa [C.toArcLayeredDD.root_ne_terminal.symm] using
      netOutflow_pathUnitFlow_of_isArcPath C.toArcLayeredDD
        (C.toArcLayeredDD.isRootTerminalPath_iff.mp hp.isRootTerminalPath) hp.nodup C.root
  terminal_balance := by
    classical
    simpa [C.toArcLayeredDD.root_ne_terminal] using
      netOutflow_pathUnitFlow_of_isArcPath C.toArcLayeredDD
        (C.toArcLayeredDD.isRootTerminalPath_iff.mp hp.isRootTerminalPath) hp.nodup C.terminal
  mid_balance n hnr hnt := by
    classical
    simpa [hnr.symm, hnt.symm] using
      netOutflow_pathUnitFlow_of_isArcPath C.toArcLayeredDD
        (C.toArcLayeredDD.isRootTerminalPath_iff.mp hp.isRootTerminalPath) hp.nodup n
  arc_cap a ha q hq := by
    by_cases hap : a ∈ p
    · rw [pathUnitFlow_eq_one hap, hp.eq_one_of_mem_capArcs hap ha hq]
    · rw [pathUnitFlow_eq_zero hap]; exact hy q

/-- **Path-to-Flow Equivalence** (`y ∈ [0, 1]^K`): every `y`-compatible path `p` induces a
feasible primal unit network flow `pathUnitFlow p` for `y`. -/
theorem isUnitDDNetworkFlow_pathUnitFlow_of_isUnitIntervalVec [Fintype A]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ}
    (hy : IsUnitIntervalVec y) {p : List A} (hp : C.IsCapCompatiblePath y p) :
    IsUnitDDNetworkFlow C y (pathUnitFlow p) :=
  isUnitDDNetworkFlow_pathUnitFlow_of_nonneg (fun q ↦ (isUnitIntervalVec_iff.mp hy q).1) hp

/-- **Path-to-Flow Equivalence** (`y ∈ {0, 1}^K`): for binary `y`, every `y`-compatible path `p`
induces a feasible binary unit network flow `pathUnitFlow p`. -/
theorem isUnitDDNetworkFlow_pathUnitFlow [Fintype A] {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ} (hy : IsBinaryVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) : IsUnitDDNetworkFlow C y (pathUnitFlow p) :=
  isUnitDDNetworkFlow_pathUnitFlow_of_isUnitIntervalVec hy.isUnitIntervalVec hp

end PrimalUnitFlow

/-! ### 3. Dual network flow LP and weak duality -/

section DualNetworkFlow
variable {N A V K : Type*} {k : ℕ}

/-- Dual feasibility of node potentials `π : N → ℝ` and nonpositive capacity multipliers
`ψ : A → K → ℝ` for the primal unit network flow LP on `C` with arc costs `c : A → ℝ`. -/
structure IsDualDDNetworkFlow (C : CapacitatedDD N A V K k) (c : A → ℝ) (π : N → ℝ)
    (ψ : A → K → ℝ) : Prop where
  /-- Capacity dual multipliers are nonpositive. -/
  psi_nonpos : ∀ a q, ψ a q ≤ 0
  /-- Reduced-cost inequality on capacitated arcs `a ∈ C.capArcs`. -/
  cap_dual : ∀ a ∈ C.capArcs,
    π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, ψ a q) ≤ c a
  /-- Reduced-cost inequality on uncapacitated arcs outside `C.capArcs`. -/
  uncap_dual : ∀ a, a ∉ C.capArcs → π (C.arcOut a) - π (C.arcIn a) ≤ c a

/-- Characterization of `Optimization.DecisionDiagram.IsDualDDNetworkFlow`. -/
@[simp, grind =]
theorem isDualDDNetworkFlow_iff {C : CapacitatedDD N A V K k} {c : A → ℝ} {π : N → ℝ}
    {ψ : A → K → ℝ} : IsDualDDNetworkFlow C c π ψ ↔
      (∀ a q, ψ a q ≤ 0) ∧
      (∀ a ∈ C.capArcs, π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, ψ a q) ≤ c a) ∧
      (∀ a, a ∉ C.capArcs → π (C.arcOut a) - π (C.arcIn a) ≤ c a) :=
  ⟨fun h ↦ ⟨h.psi_nonpos, h.cap_dual, h.uncap_dual⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Dual network flow LP objective at first-stage vector `y : K → ℝ`. -/
def dualDDNetworkFlowObj (C : CapacitatedDD N A V K k) (y : K → ℝ) (π : N → ℝ)
    (ψ : A → K → ℝ) : ℝ :=
  π C.root - π C.terminal + ∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, y q * ψ a q

/-- Definitional formula for `Optimization.DecisionDiagram.dualDDNetworkFlowObj`. -/
lemma dualDDNetworkFlowObj_def (C : CapacitatedDD N A V K k) (y : K → ℝ) (π : N → ℝ)
    (ψ : A → K → ℝ) : dualDDNetworkFlowObj C y π ψ =
      π C.root - π C.terminal + ∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, y q * ψ a q := by
  rfl

/-- Shifting node potentials uniformly by a scalar `μ` preserves dual feasibility. -/
theorem IsDualDDNetworkFlow.sub_const {C : CapacitatedDD N A V K k} {c : A → ℝ} {π : N → ℝ}
    {ψ : A → K → ℝ} (hdual : IsDualDDNetworkFlow C c π ψ) (μ : ℝ) :
    IsDualDDNetworkFlow C c (fun n ↦ π n - μ) ψ where
  psi_nonpos := hdual.psi_nonpos
  cap_dual a ha := by simpa [sub_sub_sub_cancel_right] using hdual.cap_dual a ha
  uncap_dual a ha := by simpa [sub_sub_sub_cancel_right] using hdual.uncap_dual a ha

/-- Uniform scalar shifts of node potentials leave `dualDDNetworkFlowObj` invariant. -/
@[simp]
theorem dualDDNetworkFlowObj_sub_const (C : CapacitatedDD N A V K k) (y : K → ℝ)
    (π : N → ℝ) (ψ : A → K → ℝ) (μ : ℝ) :
    dualDDNetworkFlowObj C y (fun n ↦ π n - μ) ψ = dualDDNetworkFlowObj C y π ψ := by
  simp [dualDDNetworkFlowObj_def]

private lemma arcDualBound_le_cost {C : CapacitatedDD N A V K k} {c : A → ℝ} {π : N → ℝ}
    {ψ : A → K → ℝ} (hdual : IsDualDDNetworkFlow C c π ψ) (a : A) :
    π (C.arcOut a) - π (C.arcIn a) +
      (@ite ℝ (a ∈ C.capArcs) (Classical.propDecidable _) (∑ q ∈ C.reqSet a, ψ a q) 0) ≤ c a := by
  classical
  by_cases ha : a ∈ C.capArcs
  · simpa [ha] using hdual.cap_dual a ha
  · simpa [ha] using hdual.uncap_dual a ha

private lemma sum_subset_univ_ite_mul [Fintype A] (S : Finset A) (g v : A → ℝ) :
    ∑ a ∈ S, g a * v a =
      ∑ a : A, (@ite ℝ (a ∈ S) (Classical.propDecidable _) (g a) 0) * v a := by
  classical
  have h1 : ∑ a ∈ S, g a * v a = ∑ a : A, if a ∈ S then g a * v a else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp
  rw [h1]; refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases ha : a ∈ S <;> simp [ha]

private lemma sum_pi_inc_eq [Fintype A] (SN : Finset N) (inc : A → N) (incSet : N → Finset A)
    (hmem_inc : ∀ n a, a ∈ incSet n ↔ inc a = n) (hSN : ∀ a, inc a ∈ SN) (π : N → ℝ) (v : A → ℝ) :
    ∑ n ∈ SN, π n * (∑ a ∈ incSet n, v a) = ∑ a : A, π (inc a) * v a := by
  classical
  have hexp : ∀ n : N, π n * (∑ a ∈ incSet n, v a) =
      ∑ a : A, if inc a = n then π n * v a else 0 := fun n ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp [hmem_inc]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_ite_eq SN (inc a) (fun n ↦ π n * v a)]; simp [hSN a]

/-- **Weak Duality for Capacitated Decision Diagram Flows**: for any `y : K → ℝ`, any feasible
primal unit flow `v` for `y`, and any dual feasible `(π, ψ)`,
`dualDDNetworkFlowObj C y π ψ ≤ ddFlowCost c v`. -/
theorem dualDDNetworkFlowObj_le_ddFlowCost [Fintype A] {C : CapacitatedDD N A V K k}
    {y : K → ℝ} {v c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ}
    (hv : IsUnitDDNetworkFlow C y v) (hdual : IsDualDDNetworkFlow C c π ψ) :
    dualDDNetworkFlowObj C y π ψ ≤ ddFlowCost c v := by
  classical
  have hrt : C.root ≠ C.terminal := fun h ↦ by
    have h1 := hv.root_balance; have h2 := hv.terminal_balance; rw [h] at h1; linarith
  let SN : Finset N :=
    insert C.root (insert C.terminal (Finset.univ.image C.arcOut ∪ Finset.univ.image C.arcIn))
  have hout_mem : ∀ a : A, C.arcOut a ∈ SN := fun a ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a))))
  have hin_mem : ∀ a : A, C.arcIn a ∈ SN := fun a ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a))))
  have hbal_node : ∀ n : N, π n * ((∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
      (∑ a ∈ C.toArcLayeredDD.inArcs n, v a)) =
      (if n = C.root then π C.root else 0) - (if n = C.terminal then π C.terminal else 0) := by
    intro n; by_cases hnr : n = C.root
    · subst hnr; rw [hv.root_balance]; simp [hrt]
    · by_cases hnt : n = C.terminal
      · subst hnt; rw [hv.terminal_balance]; simp [hnr]
      · rw [hv.mid_balance n hnr hnt]; simp [hnr, hnt]
  have htele : π C.root - π C.terminal = ∑ a : A, (π (C.arcOut a) - π (C.arcIn a)) * v a := by
    have hsum_bal : ∑ n ∈ SN, π n * ((∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
        (∑ a ∈ C.toArcLayeredDD.inArcs n, v a)) = π C.root - π C.terminal := by
      simp_rw [hbal_node]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' SN C.root (fun _ ↦ π C.root),
        Finset.sum_ite_eq' SN C.terminal (fun _ ↦ π C.terminal)]
      simp [SN]
    rw [← hsum_bal]
    simp_rw [mul_sub, Finset.sum_sub_distrib,
      sum_pi_inc_eq SN C.arcOut C.toArcLayeredDD.outArcs
        (fun _ _ ↦ ArcLayeredDD.mem_outArcs_iff _) hout_mem π v,
      sum_pi_inc_eq SN C.arcIn C.toArcLayeredDD.inArcs
        (fun _ _ ↦ ArcLayeredDD.mem_inArcs_iff _) hin_mem π v,
      ← Finset.sum_sub_distrib, sub_mul]
  have hcap_le : ∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, y q * ψ a q ≤ ∑ a : A,
      (@ite ℝ (a ∈ C.capArcs) (Classical.propDecidable _) (∑ q ∈ C.reqSet a, ψ a q) 0) * v a := by
    rw [← sum_subset_univ_ite_mul C.capArcs (fun a ↦ ∑ q ∈ C.reqSet a, ψ a q) v]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq ↦ by nlinarith [hv.arc_cap a ha q hq, hdual.psi_nonpos a q]
  have hcomb : dualDDNetworkFlowObj C y π ψ ≤ ∑ a : A,
      (π (C.arcOut a) - π (C.arcIn a) +
        (@ite ℝ (a ∈ C.capArcs) (Classical.propDecidable _) (∑ q ∈ C.reqSet a, ψ a q) 0)) *
        v a := by
    rw [dualDDNetworkFlowObj_def, htele]
    simp_rw [add_mul, Finset.sum_add_distrib]
    linarith [hcap_le]
  rw [ddFlowCost_def]
  exact hcomb.trans (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_right (arcDualBound_le_cost hdual a) (hv.nonneg a))

private lemma sum_map_pot_diff_of_isArcPath (D : ArcLayeredDD N A V k) (π : N → ℝ)
    {u w : N} {p : List A} (hp : D.IsArcPath u w p) :
    (p.map (fun a ↦ π (D.arcOut a) - π (D.arcIn a))).sum = π u - π w := by
  induction p generalizing u with
  | nil => have huw := D.isArcPath_nil_iff.mp hp; subst huw; simp
  | cons a q ih =>
    obtain ⟨hout, hq⟩ := D.isArcPath_cons_iff.mp hp
    simp only [List.map_cons, List.sum_cons, hout, ih hq]; ring

private lemma sum_filter_mem_eq_list_sum_ite (S : Finset A) (g : A → ℝ) {p : List A}
    (hnodup : p.Nodup) :
    ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S, g a =
      (p.map (fun a ↦ @ite ℝ (a ∈ S) (Classical.propDecidable _) (g a) 0)).sum := by
  classical
  induction p with
  | nil =>
    have hemp : @Finset.filter A (fun a ↦ a ∈ ([] : List A)) (Classical.decPred _) S = ∅ := by
      ext a; simp
    rw [hemp]; simp
  | cons b q ih =>
    obtain ⟨hb_notMem, hq_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hbS : b ∈ S
    · have hfilt : @Finset.filter A (fun a ↦ a ∈ b :: q) (Classical.decPred _) S =
          insert b (@Finset.filter A (fun a ↦ a ∈ q) (Classical.decPred _) S) := by
        ext a; simp only [Finset.mem_filter, List.mem_cons, Finset.mem_insert]
        exact ⟨fun ⟨haS, hab⟩ ↦ hab.imp id fun h ↦ ⟨haS, h⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hbS, Or.inl h1⟩) fun ⟨haS, haq⟩ ↦ ⟨haS, Or.inr haq⟩⟩
      have hb_not : b ∉ @Finset.filter A (fun a ↦ a ∈ q) (Classical.decPred _) S := by
        simp [hb_notMem]
      rw [hfilt, Finset.sum_insert hb_not, ih hq_nodup]; simp [hbS]
    · have hfilt : @Finset.filter A (fun a ↦ a ∈ b :: q) (Classical.decPred _) S =
          @Finset.filter A (fun a ↦ a ∈ q) (Classical.decPred _) S := by
        ext a; simp only [Finset.mem_filter, List.mem_cons]
        exact ⟨fun ⟨haS, hab⟩ ↦ ⟨haS, hab.resolve_left fun h ↦ hbS (h ▸ haS)⟩,
          fun ⟨haS, haq⟩ ↦ ⟨haS, Or.inr haq⟩⟩
      rw [hfilt, ih hq_nodup]; simp [hbS]

private lemma dual_path_sum_le_pathCost {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD]
    {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} (hdual : IsDualDDNetworkFlow C c π ψ)
    {p : List A} (hp : C.toArcLayeredDD.IsRootTerminalPath p) :
    π C.root - π C.terminal +
      ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) C.capArcs,
        ∑ q ∈ C.reqSet a, ψ a q ≤ pathCost c p := by
  have hnodup := C.toArcLayeredDD.nodup_of_isRootTerminalPath hp
  rw [← sum_map_pot_diff_of_isArcPath C.toArcLayeredDD π
      (C.toArcLayeredDD.isRootTerminalPath_iff.mp hp),
    sum_filter_mem_eq_list_sum_ite C.capArcs _ hnodup, pathCost_def]
  have hle : ∀ q : List A,
      (q.map (fun a ↦ π (C.arcOut a) - π (C.arcIn a))).sum +
        (q.map (fun a ↦ @ite ℝ (a ∈ C.capArcs) (Classical.propDecidable _)
          (∑ i ∈ C.reqSet a, ψ a i) 0)).sum ≤ (q.map c).sum := by
    intro q; induction q with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]; linarith [arcDualBound_le_cost hdual a, ih]
  exact hle p

private lemma sum_cap_le_filter_on_path (S : Finset A) (req : A → Finset K) (coeff : A → K → ℝ)
    (y : K → ℝ) (p : List A) (hnonpos : ∀ a q, coeff a q ≤ 0) (hy_nonneg : ∀ q, 0 ≤ y q)
    (hy_one : ∀ a ∈ p, a ∈ S → ∀ q ∈ req a, y q = 1) :
    (∑ a ∈ S, ∑ q ∈ req a, y q * coeff a q) ≤
      ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S, ∑ q ∈ req a, coeff a q := by
  classical
  have hsplit : ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S,
      (∑ q ∈ req a, coeff a q) = ∑ a ∈ S, if a ∈ p then ∑ q ∈ req a, coeff a q else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp
  rw [hsplit]; refine Finset.sum_le_sum fun a ha ↦ ?_
  by_cases hap : a ∈ p
  · simp only [hap, ↓reduceIte]; refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [hy_one a hap ha q hq, one_mul]
  · simp only [hap, ↓reduceIte]
    exact Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy_nonneg q) (hnonpos a q)

/-- **Compatible-Path Weak Duality** (`y ≥ 0`): whenever `∀ q, 0 ≤ y q`, for any `y`-compatible
path `p` and any dual feasible `(π, ψ)`, `dualDDNetworkFlowObj C y π ψ ≤ pathCost c p`. -/
theorem dualDDNetworkFlowObj_le_pathCost_of_nonneg {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) {p : List A}
    (hp : C.IsCapCompatiblePath y p) {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ}
    (hdual : IsDualDDNetworkFlow C c π ψ) : dualDDNetworkFlowObj C y π ψ ≤ pathCost c p := by
  have h1 := sum_cap_le_filter_on_path C.capArcs C.reqSet ψ y p hdual.psi_nonpos hy
    (fun _ hap ha _ hq ↦ hp.eq_one_of_mem_capArcs hap ha hq)
  rw [dualDDNetworkFlowObj_def]
  linarith [dual_path_sum_le_pathCost hdual hp.isRootTerminalPath, h1]

/-- **Compatible-Path Weak Duality** (`y ∈ [0, 1]^K`): for any `y ∈ [0, 1]^K`, any `y`-compatible
path `p`, and any dual feasible `(π, ψ)`, `dualDDNetworkFlowObj C y π ψ ≤ pathCost c p`. -/
theorem dualDDNetworkFlowObj_le_pathCost_of_isUnitIntervalVec {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ} (hy : IsUnitIntervalVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ}
    (hdual : IsDualDDNetworkFlow C c π ψ) : dualDDNetworkFlowObj C y π ψ ≤ pathCost c p :=
  dualDDNetworkFlowObj_le_pathCost_of_nonneg (fun q ↦ (isUnitIntervalVec_iff.mp hy q).1) hp hdual

/-- **Compatible-Path Weak Duality** (`y ∈ {0, 1}^K`): for binary `y`, any `y`-compatible path `p`,
and any dual feasible `(π, ψ)`, `dualDDNetworkFlowObj C y π ψ ≤ pathCost c p`. -/
theorem dualDDNetworkFlowObj_le_pathCost {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {y : K → ℝ} (hy : IsBinaryVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ}
    (hdual : IsDualDDNetworkFlow C c π ψ) : dualDDNetworkFlowObj C y π ψ ≤ pathCost c p :=
  dualDDNetworkFlowObj_le_pathCost_of_isUnitIntervalVec hy.isUnitIntervalVec hp hdual

end DualNetworkFlow

/-! ### 4. Lozano–Smith epigraph Benders cut hierarchy, dominance, and validity -/

section BendersCutHierarchy
variable {N A V K D_idx : Type*} {k : ℕ}

/-- Disjoint path-at-most-one partition `Γ : D_idx → Finset A` of `C.capArcs`. -/
structure IsPathDisjointArcPartition (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) :
    Prop where
  /-- Every block `Γ d` is a subset of `C.capArcs`. -/
  subset_cap : ∀ d, Γ d ⊆ C.capArcs
  /-- Distinct blocks `Γ d₁` and `Γ d₂` are disjoint. -/
  pairwise_disjoint : ∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (Γ d₁) (Γ d₂)
  /-- Every arc in `C.capArcs` belongs to some block `Γ d`. -/
  cover_cap : ∀ a ∈ C.capArcs, ∃ d, a ∈ Γ d
  /-- Every root-to-terminal path traverses at most one arc from each block `Γ d`. -/
  path_at_most_one : ∀ p, C.toArcLayeredDD.IsRootTerminalPath p → ∀ d,
    (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d)).card ≤ 1

/-- Characterization of `Optimization.DecisionDiagram.IsPathDisjointArcPartition`. -/
@[simp, grind =]
theorem isPathDisjointArcPartition_iff {C : CapacitatedDD N A V K k} {Γ : D_idx → Finset A} :
    IsPathDisjointArcPartition C Γ ↔
      (∀ d, Γ d ⊆ C.capArcs) ∧ (∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (Γ d₁) (Γ d₂)) ∧
      (∀ a ∈ C.capArcs, ∃ d, a ∈ Γ d) ∧ (∀ p, C.toArcLayeredDD.IsRootTerminalPath p → ∀ d,
        (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d)).card ≤ 1) :=
  ⟨fun h ↦ ⟨h.subset_cap, h.pairwise_disjoint, h.cover_cap, h.path_at_most_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Canonical outgoing-layer slice `d : Fin k` of `C.capArcs`. -/
noncomputable def CapacitatedDD.outLayerCapArcs (C : CapacitatedDD N A V K k) (d : Fin k) :
    Finset A :=
  @Finset.filter A (fun a ↦ C.layer (C.arcOut a) = d.castSucc) (Classical.decPred _) C.capArcs

/-- Definitional formula for `Optimization.DecisionDiagram.CapacitatedDD.outLayerCapArcs`. -/
lemma CapacitatedDD.outLayerCapArcs_def (C : CapacitatedDD N A V K k) (d : Fin k) :
    C.outLayerCapArcs d = @Finset.filter A (fun a ↦ C.layer (C.arcOut a) = d.castSucc)
      (Classical.decPred _) C.capArcs := by rfl

/-- Membership characterization for `CapacitatedDD.outLayerCapArcs`. -/
@[simp, grind =]
theorem CapacitatedDD.mem_outLayerCapArcs_iff (C : CapacitatedDD N A V K k) {d : Fin k} {a : A} :
    a ∈ C.outLayerCapArcs d ↔ a ∈ C.capArcs ∧ C.layer (C.arcOut a) = d.castSucc := by
  rw [CapacitatedDD.outLayerCapArcs_def, mem_cfilter]

export CapacitatedDD (outLayerCapArcs)

/-- Any arc subset `S : Finset A` whose arcs all enter `D.terminal` intersects every
root-to-terminal path in at most one arc. -/
theorem card_filter_le_one_of_arcIn_eq_terminal (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    {S : Finset A} (hS : ∀ a ∈ S, D.arcIn a = D.terminal) {p : List A}
    (hp : D.IsRootTerminalPath p) :
    (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
  obtain ⟨ha₁_S, ha₁_p⟩ := mem_cfilter.mp ha₁; obtain ⟨ha₂_S, ha₂_p⟩ := mem_cfilter.mp ha₂
  refine D.eq_of_mem_isArcPath_of_layer_arcIn_eq (D.isRootTerminalPath_iff.mp hp) ha₁_p ha₂_p ?_
  rw [hS a₁ ha₁_S, hS a₂ ha₂_S]

/-- Outgoing-layer partitioning of `C.capArcs` over `Fin k` unconditionally forms a valid
`IsPathDisjointArcPartition` in every layered capacitated decision diagram. -/
theorem isPathDisjointArcPartition_outLayerCapArcs (C : CapacitatedDD N A V K k)
    [IsLayeredDD C.toArcLayeredDD] :
    IsPathDisjointArcPartition C C.outLayerCapArcs where
  subset_cap _ := cfilter_subset _ _
  pairwise_disjoint d₁ d₂ hne := Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦ hne
    (Fin.castSucc_injective k (((C.mem_outLayerCapArcs_iff.mp ha₁).2).symm.trans
      (C.mem_outLayerCapArcs_iff.mp ha₂).2))
  cover_cap a ha := by
    have hlt_arc := IsLayeredDD.layer_arcOut_lt_arcIn (D := C.toArcLayeredDD) a
    have hislt := (C.layer (C.arcIn a)).isLt
    exact ⟨⟨(C.layer (C.arcOut a)).val, by omega⟩,
      C.mem_outLayerCapArcs_iff.mpr ⟨ha, by ext; simp⟩⟩
  path_at_most_one p hp d := Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
    obtain ⟨ha₁_d, ha₁_p⟩ := mem_cfilter.mp ha₁; obtain ⟨ha₂_d, ha₂_p⟩ := mem_cfilter.mp ha₂
    exact C.toArcLayeredDD.eq_of_mem_isArcPath_of_layer_arcOut_eq
      (C.toArcLayeredDD.isRootTerminalPath_iff.mp hp) ha₁_p ha₂_p
      ((C.mem_outLayerCapArcs_iff.mp ha₁_d).2.trans (C.mem_outLayerCapArcs_iff.mp ha₂_d).2.symm)

/-- Basic epigraph Benders optimality cut left-hand side at first-stage vector `y : K → ℝ`. -/
def basicEpigraphCutLHS (C : CapacitatedDD N A V K k) (π : N → ℝ) (ψ : A → K → ℝ)
    (y : K → ℝ) : ℝ :=
  (π C.root - π C.terminal) + ∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, ψ a q * y q

/-- Definitional formula for `Optimization.DecisionDiagram.basicEpigraphCutLHS`. -/
lemma basicEpigraphCutLHS_def (C : CapacitatedDD N A V K k) (π : N → ℝ) (ψ : A → K → ℝ)
    (y : K → ℝ) :
    basicEpigraphCutLHS C π ψ y =
      (π C.root - π C.terminal) + ∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, ψ a q * y q := by rfl

/-- `basicEpigraphCutLHS` coincides with `dualDDNetworkFlowObj`. -/
theorem basicEpigraphCutLHS_eq_dualDDNetworkFlowObj (C : CapacitatedDD N A V K k) (π : N → ℝ)
    (ψ : A → K → ℝ) (y : K → ℝ) :
    basicEpigraphCutLHS C π ψ y = dualDDNetworkFlowObj C y π ψ := by
  rw [basicEpigraphCutLHS_def, dualDDNetworkFlowObj_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Minimum dual multiplier across arcs `a ∈ S` requiring `q ∈ req a` (`0` if empty). -/
noncomputable def minArcDualCoeff (S : Finset A) (req : A → Finset K) (coeff : A → K → ℝ)
    (q : K) : ℝ :=
  let Sq := @Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) S
  if h : Sq.Nonempty then Sq.inf' h (fun a ↦ coeff a q) else 0

/-- Definitional formula for `Optimization.DecisionDiagram.minArcDualCoeff`. -/
lemma minArcDualCoeff_def (S : Finset A) (req : A → Finset K) (coeff : A → K → ℝ) (q : K) :
    minArcDualCoeff S req coeff q =
      let Sq := @Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) S
      if h : Sq.Nonempty then Sq.inf' h (fun a ↦ coeff a q) else 0 := by rfl

/-- On an empty arc set, `minArcDualCoeff` evaluates to `0`. -/
@[simp]
theorem minArcDualCoeff_empty (req : A → Finset K) (coeff : A → K → ℝ) (q : K) :
    minArcDualCoeff (∅ : Finset A) req coeff q = 0 := by
  have hemp : @Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) ∅ = ∅ := by ext a; simp
  simp [minArcDualCoeff_def, hemp]

/-- If `coeff a q ≤ 0` for all `a ∈ S`, then `minArcDualCoeff S req coeff q ≤ 0`. -/
theorem minArcDualCoeff_nonpos {S : Finset A} {req : A → Finset K} {coeff : A → K → ℝ} {q : K}
    (h : ∀ a ∈ S, coeff a q ≤ 0) : minArcDualCoeff S req coeff q ≤ 0 := by
  rw [minArcDualCoeff_def]; dsimp only
  split_ifs with hne
  · obtain ⟨a, ha⟩ := hne; exact (Finset.inf'_le _ ha).trans (h a (mem_cfilter.mp ha).1)
  · exact le_rfl

/-- Pointwise lower bound: `minArcDualCoeff S req coeff q ≤ coeff a q` for `a ∈ S`, `q ∈ req a`.
-/
theorem minArcDualCoeff_le_of_mem {S : Finset A} {req : A → Finset K} {coeff : A → K → ℝ}
    {q : K} {a : A} (ha : a ∈ S) (hq : q ∈ req a) :
    minArcDualCoeff S req coeff q ≤ coeff a q := by
  have hmem : a ∈ @Finset.filter A (fun b ↦ q ∈ req b) (Classical.decPred _) S :=
    mem_cfilter.mpr ⟨ha, hq⟩
  rw [minArcDualCoeff_def]; dsimp only
  split_ifs with hne
  · exact Finset.inf'_le _ hmem
  · exact absurd ⟨a, hmem⟩ hne

/-- Aggregation tightening bound: when `coeff a q ≤ 0` on `S`, summing `coeff a q` over all
`a ∈ S` with `q ∈ req a` is at most `minArcDualCoeff S req coeff q`. -/
theorem sum_filter_le_minArcDualCoeff {S : Finset A} {req : A → Finset K} {coeff : A → K → ℝ}
    {q : K} (h : ∀ a ∈ S, coeff a q ≤ 0) :
    (∑ a ∈ @Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) S, coeff a q) ≤
      minArcDualCoeff S req coeff q := by
  classical
  rw [minArcDualCoeff_def]; dsimp only
  split_ifs with hne
  · obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun a ↦ coeff a q)
    rw [ha₀_eq, ← Finset.add_sum_erase _ (fun a ↦ coeff a q) ha₀_mem]
    have herase : ∑ a ∈ (@Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) S).erase a₀,
        coeff a q ≤ 0 :=
      Finset.sum_nonpos fun a ha ↦ h a (mem_cfilter.mp (Finset.mem_of_mem_erase ha)).1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

/-- Monotonicity of `minArcDualCoeff` with respect to the arc multiplier family `coeff`. -/
theorem minArcDualCoeff_mono_coeff {S : Finset A} {req : A → Finset K}
    {coeff₁ coeff₂ : A → K → ℝ} {q : K} (h : ∀ a ∈ S, q ∈ req a → coeff₁ a q ≤ coeff₂ a q) :
    minArcDualCoeff S req coeff₁ q ≤ minArcDualCoeff S req coeff₂ q := by
  rw [minArcDualCoeff_def, minArcDualCoeff_def]; dsimp only
  split_ifs with hne
  · exact Finset.le_inf' hne _ fun a ha ↦
      (Finset.inf'_le _ ha).trans (h a (mem_cfilter.mp ha).1 (mem_cfilter.mp ha).2)
  · exact le_rfl

/-- Lozano–Smith Strategy 1 (path-disjoint block aggregation) epigraph Benders optimality cut
left-hand side. -/
noncomputable def strategy1EpigraphCutLHS [Fintype K] [Fintype D_idx]
    (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (y : K → ℝ) : ℝ :=
  (π C.root - π C.terminal) + ∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ q * y q

/-- Definitional formula for `Optimization.DecisionDiagram.strategy1EpigraphCutLHS`. -/
lemma strategy1EpigraphCutLHS_def [Fintype K] [Fintype D_idx]
    (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (y : K → ℝ) :
    strategy1EpigraphCutLHS C Γ π ψ y = (π C.root - π C.terminal) +
      ∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ q * y q := by rfl

/-- Lifted dual multiplier `max (coeff a q) (min (l a - πRootTerm) 0)` using forced-arc lower
bounds `l`. -/
def liftedArcDualCoeff (πRootTerm : ℝ) (l : A → ℝ) (coeff : A → K → ℝ) (a : A) (q : K) : ℝ :=
  max (coeff a q) (min (l a - πRootTerm) 0)

/-- Definitional formula for `Optimization.DecisionDiagram.liftedArcDualCoeff`. -/
lemma liftedArcDualCoeff_def (πRootTerm : ℝ) (l : A → ℝ) (coeff : A → K → ℝ) (a : A) (q : K) :
    liftedArcDualCoeff πRootTerm l coeff a q = max (coeff a q) (min (l a - πRootTerm) 0) := by rfl

/-- Every lifted dual multiplier dominates the original multiplier. -/
theorem le_liftedArcDualCoeff (πRootTerm : ℝ) (l : A → ℝ) (coeff : A → K → ℝ) (a : A) (q : K) :
    coeff a q ≤ liftedArcDualCoeff πRootTerm l coeff a q := le_max_left _ _

/-- Every lifted dual multiplier remains nonpositive whenever `coeff a q ≤ 0`. -/
theorem liftedArcDualCoeff_nonpos {πRootTerm : ℝ} {l : A → ℝ} {coeff : A → K → ℝ} {a : A}
    {q : K} (h : coeff a q ≤ 0) : liftedArcDualCoeff πRootTerm l coeff a q ≤ 0 :=
  max_le h (min_le_right _ _)

/-- Whenever lifting strictly increases `coeff a q`, the lifted value is at most
`l a - πRootTerm`. -/
theorem liftedArcDualCoeff_le_sub_of_lt {πRootTerm : ℝ} {l : A → ℝ} {coeff : A → K → ℝ}
    {a : A} {q : K} (h : coeff a q < liftedArcDualCoeff πRootTerm l coeff a q) :
    liftedArcDualCoeff πRootTerm l coeff a q ≤ l a - πRootTerm := by
  rw [liftedArcDualCoeff_def] at h ⊢
  rcases max_choice (coeff a q) (min (l a - πRootTerm) 0) with heq | heq
  · rw [heq] at h; exact absurd h (lt_irrefl _)
  · rw [heq]; exact min_le_left _ _

/-- Lozano–Smith Strategy 2 (forced-arc lower-bound lifted) epigraph Benders optimality cut
left-hand side. -/
noncomputable def strategy2EpigraphCutLHS [Fintype K] [Fintype D_idx]
    (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (l : A → ℝ) (y : K → ℝ) : ℝ :=
  strategy1EpigraphCutLHS C Γ π (liftedArcDualCoeff (π C.root - π C.terminal) l ψ) y

/-- Definitional formula for `Optimization.DecisionDiagram.strategy2EpigraphCutLHS`. -/
lemma strategy2EpigraphCutLHS_def [Fintype K] [Fintype D_idx]
    (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (l : A → ℝ) (y : K → ℝ) :
    strategy2EpigraphCutLHS C Γ π ψ l y =
      strategy1EpigraphCutLHS C Γ π (liftedArcDualCoeff (π C.root - π C.terminal) l ψ) y := by
  rfl

/-- Expanded sum formula for `Optimization.DecisionDiagram.strategy2EpigraphCutLHS`. -/
lemma strategy2EpigraphCutLHS_eq [Fintype K] [Fintype D_idx]
    (C : CapacitatedDD N A V K k) (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (l : A → ℝ) (y : K → ℝ) :
    strategy2EpigraphCutLHS C Γ π ψ l y =
      (π C.root - π C.terminal) + ∑ q : K, ∑ d : D_idx,
        minArcDualCoeff (Γ d) C.reqSet (liftedArcDualCoeff (π C.root - π C.terminal) l ψ) q *
          y q := by
  rw [strategy2EpigraphCutLHS_def, strategy1EpigraphCutLHS_def]

private lemma sum_arc_req_le_sum_minArcDualCoeff [Fintype K] (S : Finset A) (req : A → Finset K)
    (coeff : A → K → ℝ) (y : K → ℝ) (hcoeff : ∀ a ∈ S, ∀ q, coeff a q ≤ 0) (hy : ∀ q, 0 ≤ y q) :
    (∑ a ∈ S, ∑ q ∈ req a, coeff a q * y q) ≤ ∑ q : K, minArcDualCoeff S req coeff q * y q := by
  classical
  have h1 : ∀ a ∈ S, ∑ q ∈ req a, coeff a q * y q =
      ∑ q : K, if q ∈ req a then coeff a q * y q else 0 := fun a _ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext q; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_le_sum fun q _ ↦ ?_
  have h2 : (∑ a ∈ S, if q ∈ req a then coeff a q * y q else 0) =
      (∑ a ∈ @Finset.filter A (fun a ↦ q ∈ req a) (Classical.decPred _) S, coeff a q) * y q := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right (sum_filter_le_minArcDualCoeff fun a ha ↦ hcoeff a ha q) (hy q)

private lemma biUnion_eq_capArcs_of_partition [DecidableEq A] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} {Γ : D_idx → Finset A}
    (hpart : IsPathDisjointArcPartition C Γ) : Finset.univ.biUnion Γ = C.capArcs := by
  ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨d, hd⟩ ↦ hpart.subset_cap d hd, hpart.cover_cap a⟩

/-- **Cut Dominance (Basic ≤ Strategy 1)** on `ℝ_+^K`: for every nonnegative `y : K → ℝ`,
Strategy 1 dominates the basic epigraph Benders cut. -/
theorem basicEpigraphCutLHS_le_strategy1EpigraphCutLHS [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} {Γ : D_idx → Finset A} {c : A → ℝ} {π : N → ℝ}
    {ψ : A → K → ℝ} {y : K → ℝ} (hy : ∀ q, 0 ≤ y q)
    (hpart : IsPathDisjointArcPartition C Γ) (hdual : IsDualDDNetworkFlow C c π ψ) :
    basicEpigraphCutLHS C π ψ y ≤ strategy1EpigraphCutLHS C Γ π ψ y := by
  classical
  have hpart_sum : (∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, ψ a q * y q) =
      ∑ d : D_idx, ∑ a ∈ Γ d, ∑ q ∈ C.reqSet a, ψ a q * y q := by
    rw [← biUnion_eq_capArcs_of_partition hpart, Finset.sum_biUnion]
    exact fun d₁ _ d₂ _ hne ↦ hpart.pairwise_disjoint d₁ d₂ hne
  have hagg : (∑ a ∈ C.capArcs, ∑ q ∈ C.reqSet a, ψ a q * y q) ≤
      ∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ q * y q := by
    rw [hpart_sum, Finset.sum_comm (s := (Finset.univ : Finset K))]
    exact Finset.sum_le_sum fun d _ ↦
      sum_arc_req_le_sum_minArcDualCoeff (Γ d) C.reqSet ψ y (fun a _ q ↦ hdual.psi_nonpos a q) hy
  rw [basicEpigraphCutLHS_def, strategy1EpigraphCutLHS_def]; linarith

/-- **Cut Dominance (Basic ≤ Strategy 1)** on `[0, 1]^K`. -/
theorem basicEpigraphCutLHS_le_strategy1EpigraphCutLHS_of_isUnitIntervalVec [Fintype K]
    [Fintype D_idx] {C : CapacitatedDD N A V K k} {Γ : D_idx → Finset A} {c : A → ℝ}
    {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : IsUnitIntervalVec y)
    (hpart : IsPathDisjointArcPartition C Γ) (hdual : IsDualDDNetworkFlow C c π ψ) :
    basicEpigraphCutLHS C π ψ y ≤ strategy1EpigraphCutLHS C Γ π ψ y :=
  basicEpigraphCutLHS_le_strategy1EpigraphCutLHS (fun q ↦ (isUnitIntervalVec_iff.mp hy q).1)
    hpart hdual

/-- **Cut Dominance (Strategy 1 ≤ Strategy 2)** on `ℝ_+^K`: for every nonnegative `y : K → ℝ` and
forced-arc lower-bound family `l : A → ℝ`, Strategy 2 dominates Strategy 1. -/
theorem strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} (Γ : D_idx → Finset A) (π : N → ℝ) (ψ : A → K → ℝ)
    (l : A → ℝ) {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) :
    strategy1EpigraphCutLHS C Γ π ψ y ≤ strategy2EpigraphCutLHS C Γ π ψ l y := by
  have hsum : (∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ q * y q) ≤
      ∑ q : K, ∑ d : D_idx,
        minArcDualCoeff (Γ d) C.reqSet (liftedArcDualCoeff (π C.root - π C.terminal) l ψ) q *
          y q :=
    Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right
      (minArcDualCoeff_mono_coeff fun a _ _ ↦ le_liftedArcDualCoeff _ l ψ a q) (hy q)
  rw [strategy1EpigraphCutLHS_def, strategy2EpigraphCutLHS_eq]; linarith

/-- **Cut Dominance (Strategy 1 ≤ Strategy 2)** on `[0, 1]^K`. -/
theorem strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS_of_isUnitIntervalVec [Fintype K]
    [Fintype D_idx] {C : CapacitatedDD N A V K k} (Γ : D_idx → Finset A) (π : N → ℝ)
    (ψ : A → K → ℝ) (l : A → ℝ) {y : K → ℝ} (hy : IsUnitIntervalVec y) :
    strategy1EpigraphCutLHS C Γ π ψ y ≤ strategy2EpigraphCutLHS C Γ π ψ l y :=
  strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS Γ π ψ l
    (fun q ↦ (isUnitIntervalVec_iff.mp hy q).1)

/-- **Three-Level Cut Dominance Hierarchy** on `ℝ_+^K`:
`basicEpigraphCutLHS ≤ strategy1EpigraphCutLHS ≤ strategy2EpigraphCutLHS`. -/
theorem epigraphCut_dominance [Fintype K] [Fintype D_idx] {C : CapacitatedDD N A V K k}
    {Γ : D_idx → Finset A} {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} (l : A → ℝ) {y : K → ℝ}
    (hy : ∀ q, 0 ≤ y q) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ) :
    basicEpigraphCutLHS C π ψ y ≤ strategy1EpigraphCutLHS C Γ π ψ y ∧
      strategy1EpigraphCutLHS C Γ π ψ y ≤ strategy2EpigraphCutLHS C Γ π ψ l y :=
  ⟨basicEpigraphCutLHS_le_strategy1EpigraphCutLHS hy hpart hdual,
    strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS Γ π ψ l hy⟩

/-- For any nonpositive multiplier family `ψ` and nonnegative `y : K → ℝ`,
`strategy2EpigraphCutLHS C Γ π ψ l y ≤ π C.root - π C.terminal`. -/
theorem strategy2EpigraphCutLHS_le_pi_sub_pi [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} (Γ : D_idx → Finset A) (π : N → ℝ) {ψ : A → K → ℝ}
    (l : A → ℝ) {y : K → ℝ} (hψ : ∀ a q, ψ a q ≤ 0) (hy : ∀ q, 0 ≤ y q) :
    strategy2EpigraphCutLHS C Γ π ψ l y ≤ π C.root - π C.terminal := by
  have hsum : (∑ q : K, ∑ d : D_idx,
      minArcDualCoeff (Γ d) C.reqSet (liftedArcDualCoeff (π C.root - π C.terminal) l ψ) q *
        y q) ≤ 0 :=
    Finset.sum_nonpos fun q _ ↦ Finset.sum_nonpos fun d _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (minArcDualCoeff_nonpos fun a _ ↦ liftedArcDualCoeff_nonpos (hψ a q)) (hy q)
  rw [strategy2EpigraphCutLHS_eq]; linarith

private lemma fintype_sum_le_single_of_nonpos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 0) (i₀ : ι) : (∑ i, f i) ≤ f i₀ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
  linarith [show ∑ i ∈ Finset.univ.erase i₀, f i ≤ 0 from Finset.sum_nonpos fun i _ ↦ hf i]

private lemma single_block_minArcDualCoeff_sum_le [Fintype K] (S : Finset A) (req : A → Finset K)
    (coeff baseCoeff : A → K → ℝ) (y : K → ℝ) (p : List A)
    (hcard : (@Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S).card ≤ 1)
    (hnonpos : ∀ a ∈ S, ∀ q, coeff a q ≤ 0) (hy_nonneg : ∀ q, 0 ≤ y q)
    (hy_one : ∀ a ∈ S, a ∈ p → ∀ q ∈ req a, y q = 1)
    (heq_on_p : ∀ a ∈ S, a ∈ p → ∀ q ∈ req a, coeff a q = baseCoeff a q) :
    (∑ q : K, minArcDualCoeff S req coeff q * y q) ≤
      ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S,
        ∑ q ∈ req a, baseCoeff a q := by
  classical
  let Sp := @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) S
  change _ ≤ ∑ a ∈ Sp, ∑ q ∈ req a, baseCoeff a q
  have hterm_nonpos : ∀ q : K, minArcDualCoeff S req coeff q * y q ≤ 0 := fun q ↦
    mul_nonpos_of_nonpos_of_nonneg (minArcDualCoeff_nonpos fun a ha ↦ hnonpos a ha q) (hy_nonneg q)
  by_cases hne : Sp.Nonempty
  · obtain ⟨a₀, ha₀_mem⟩ := hne
    have hSp_eq : Sp = {a₀} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha₀_mem, fun b hb ↦ Finset.card_le_one.mp hcard b hb a₀ ha₀_mem⟩
    obtain ⟨ha₀S, ha₀p⟩ := mem_cfilter.mp ha₀_mem
    rw [hSp_eq, Finset.sum_singleton]
    have hsplit : ∑ q ∈ req a₀, baseCoeff a₀ q =
        ∑ q : K, if q ∈ req a₀ then baseCoeff a₀ q else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext q; simp
    rw [hsplit]; refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hq : q ∈ req a₀
    · simp only [hq, ↓reduceIte, hy_one a₀ ha₀S ha₀p q hq, mul_one, ← heq_on_p a₀ ha₀S ha₀p q hq]
      exact minArcDualCoeff_le_of_mem ha₀S hq
    · simp only [hq, ↓reduceIte]; exact hterm_nonpos q
  · rw [show Sp = ∅ from Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonpos fun q _ ↦ hterm_nonpos q

private lemma strategy1_cut_sum_le_pathCost_of_eq_on_path [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    (hpart : IsPathDisjointArcPartition C Γ) {c : A → ℝ} {π : N → ℝ} {ψ ψ' : A → K → ℝ}
    (hdual : IsDualDDNetworkFlow C c π ψ) (hψ'_nonpos : ∀ a q, ψ' a q ≤ 0)
    {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) {p : List A} (hp : C.IsCapCompatiblePath y p)
    (hψ'_eq : ∀ a ∈ p, a ∈ C.capArcs → ∀ q ∈ C.reqSet a, ψ' a q = ψ a q) :
    (π C.root - π C.terminal) +
      ∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ' q * y q ≤ pathCost c p := by
  classical
  have hblocks : (∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ' q * y q) ≤
      ∑ d : D_idx, ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d),
        ∑ q ∈ C.reqSet a, ψ a q := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun d _ ↦ ?_
    exact single_block_minArcDualCoeff_sum_le (Γ d) C.reqSet ψ' ψ y p
      (hpart.path_at_most_one p hp.isRootTerminalPath d) (fun a _ q ↦ hψ'_nonpos a q) hy
      (fun a ha hap q hq ↦ hp.eq_one_of_mem_capArcs hap (hpart.subset_cap d ha) hq)
      (fun a ha hap q hq ↦ hψ'_eq a hap (hpart.subset_cap d ha) q hq)
  have hpart_filt : (∑ d : D_idx,
      ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) (Γ d),
        ∑ q ∈ C.reqSet a, ψ a q) =
      ∑ a ∈ @Finset.filter A (fun a ↦ a ∈ p) (Classical.decPred _) C.capArcs,
        ∑ q ∈ C.reqSet a, ψ a q := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cfilter]
      exact ⟨fun ⟨d, haΓ, hap⟩ ↦ ⟨hpart.subset_cap d haΓ, hap⟩,
        fun ⟨haA, hap⟩ ↦ let ⟨d, hd⟩ := hpart.cover_cap a haA; ⟨d, hd, hap⟩⟩
    · exact fun d₁ _ d₂ _ hne ↦ Disjoint.mono (cfilter_subset _ _) (cfilter_subset _ _)
        (hpart.pairwise_disjoint d₁ d₂ hne)
  linarith [dual_path_sum_le_pathCost hdual hp.isRootTerminalPath, hblocks, hpart_filt]

/-- **Epigraph Validity of Strategy 2** (`y ≥ 0`): for any nonnegative `y : K → ℝ` and any
`y`-compatible path `p`, Strategy 2 lower-bounds `pathCost c p` whenever `l` provides valid
forced-arc lower bounds on capacitated arcs along `p`. -/
theorem strategy2EpigraphCutLHS_le_pathCost_of_nonneg [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c l : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ)
    (hl : ∀ a ∈ p, a ∈ C.capArcs → (C.reqSet a).Nonempty → l a ≤ pathCost c p) :
    strategy2EpigraphCutLHS C Γ π ψ l y ≤ pathCost c p := by
  let πRT := π C.root - π C.terminal
  let ψ' := liftedArcDualCoeff πRT l ψ
  have hψ'_nonpos : ∀ a q, ψ' a q ≤ 0 := fun a q ↦ liftedArcDualCoeff_nonpos (hdual.psi_nonpos a q)
  have hterm_nonpos : ∀ q d, minArcDualCoeff (Γ d) C.reqSet ψ' q * y q ≤ 0 := fun q d ↦
    mul_nonpos_of_nonpos_of_nonneg (minArcDualCoeff_nonpos fun a _ ↦ hψ'_nonpos a q) (hy q)
  rw [strategy2EpigraphCutLHS_eq]
  change πRT + ∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ' q * y q ≤ pathCost c p
  by_cases hact : ∃ a ∈ p, a ∈ C.capArcs ∧ ∃ q ∈ C.reqSet a, ψ a q < ψ' a q
  · obtain ⟨a₀, ha₀_p, ha₀_cap, q₀, hq₀, hlt⟩ := hact
    obtain ⟨d₀, hd₀⟩ := hpart.cover_cap a₀ ha₀_cap
    have hsingle : (∑ q : K, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet ψ' q * y q) ≤
        minArcDualCoeff (Γ d₀) C.reqSet ψ' q₀ * y q₀ :=
      (fintype_sum_le_single_of_nonpos (fun q ↦ Finset.sum_nonpos fun d _ ↦ hterm_nonpos q d)
          q₀).trans (fintype_sum_le_single_of_nonpos (fun d ↦ hterm_nonpos q₀ d) d₀)
    have hmin_le : minArcDualCoeff (Γ d₀) C.reqSet ψ' q₀ * y q₀ ≤ l a₀ - πRT := by
      rw [hp.eq_one_of_mem_capArcs ha₀_p ha₀_cap hq₀, mul_one]
      exact (minArcDualCoeff_le_of_mem hd₀ hq₀).trans (liftedArcDualCoeff_le_sub_of_lt hlt)
    linarith [hsingle, hmin_le, hl a₀ ha₀_p ha₀_cap ⟨q₀, hq₀⟩]
  · have hψ'_eq : ∀ a ∈ p, a ∈ C.capArcs → ∀ q ∈ C.reqSet a, ψ' a q = ψ a q :=
      fun a hap ha q hq ↦ le_antisymm
        (not_lt.mp fun hlt ↦ hact ⟨a, hap, ha, q, hq, hlt⟩)
        (le_liftedArcDualCoeff πRT l ψ a q)
    exact strategy1_cut_sum_le_pathCost_of_eq_on_path hpart hdual hψ'_nonpos hy hp hψ'_eq

/-- **Epigraph Validity of Strategy 2** (`y ∈ {0, 1}^K`). -/
theorem strategy2EpigraphCutLHS_le_pathCost [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c l : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : IsBinaryVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ)
    (hl : ∀ a ∈ p, a ∈ C.capArcs → (C.reqSet a).Nonempty → l a ≤ pathCost c p) :
    strategy2EpigraphCutLHS C Γ π ψ l y ≤ pathCost c p :=
  strategy2EpigraphCutLHS_le_pathCost_of_nonneg (fun q ↦ (isBinaryVec_iff.mp hy q).nonneg)
    hp hpart hdual hl

/-- **Epigraph Validity of Strategy 1** (`y ≥ 0`). -/
theorem strategy1EpigraphCutLHS_le_pathCost_of_nonneg [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ) :
    strategy1EpigraphCutLHS C Γ π ψ y ≤ pathCost c p :=
  strategy1_cut_sum_le_pathCost_of_eq_on_path hpart hdual hdual.psi_nonpos hy hp
    (fun _ _ _ _ _ ↦ rfl)

/-- **Epigraph Validity of Strategy 1** (`y ∈ {0, 1}^K`). -/
theorem strategy1EpigraphCutLHS_le_pathCost [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : IsBinaryVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ) :
    strategy1EpigraphCutLHS C Γ π ψ y ≤ pathCost c p :=
  strategy1EpigraphCutLHS_le_pathCost_of_nonneg (fun q ↦ (isBinaryVec_iff.mp hy q).nonneg)
    hp hpart hdual

/-- **Epigraph Validity of the Basic Benders Cut** (`y ≥ 0`). -/
theorem basicEpigraphCutLHS_le_pathCost_of_nonneg {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ}
    (hy : ∀ q, 0 ≤ y q) {p : List A} (hp : C.IsCapCompatiblePath y p)
    (hdual : IsDualDDNetworkFlow C c π ψ) :
    basicEpigraphCutLHS C π ψ y ≤ pathCost c p := by
  rw [basicEpigraphCutLHS_eq_dualDDNetworkFlowObj]
  exact dualDDNetworkFlowObj_le_pathCost_of_nonneg hy hp hdual

/-- **Epigraph Validity of the Basic Benders Cut** (`y ∈ {0, 1}^K`). -/
theorem basicEpigraphCutLHS_le_pathCost {C : CapacitatedDD N A V K k}
    [IsLayeredDD C.toArcLayeredDD] {c : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ}
    (hy : IsBinaryVec y) {p : List A} (hp : C.IsCapCompatiblePath y p)
    (hdual : IsDualDDNetworkFlow C c π ψ) :
    basicEpigraphCutLHS C π ψ y ≤ pathCost c p :=
  basicEpigraphCutLHS_le_pathCost_of_nonneg (fun q ↦ (isBinaryVec_iff.mp hy q).nonneg) hp hdual

/-- **Unified Three-Level Dominance and Epigraph Validity Chain** (`y ≥ 0`):
`basicEpigraphCutLHS ≤ strategy1EpigraphCutLHS ≤ strategy2EpigraphCutLHS ≤ pathCost c p`. -/
theorem epigraphCut_dominance_and_validity_of_nonneg [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c l : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : ∀ q, 0 ≤ y q) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ)
    (hl : ∀ a ∈ p, a ∈ C.capArcs → (C.reqSet a).Nonempty → l a ≤ pathCost c p) :
    basicEpigraphCutLHS C π ψ y ≤ strategy1EpigraphCutLHS C Γ π ψ y ∧
      strategy1EpigraphCutLHS C Γ π ψ y ≤ strategy2EpigraphCutLHS C Γ π ψ l y ∧
      strategy2EpigraphCutLHS C Γ π ψ l y ≤ pathCost c p :=
  ⟨basicEpigraphCutLHS_le_strategy1EpigraphCutLHS hy hpart hdual,
    strategy1EpigraphCutLHS_le_strategy2EpigraphCutLHS Γ π ψ l hy,
    strategy2EpigraphCutLHS_le_pathCost_of_nonneg hy hp hpart hdual hl⟩

/-- **Unified Three-Level Dominance and Epigraph Validity Chain** (`y ∈ {0, 1}^K`):
`basicEpigraphCutLHS ≤ strategy1EpigraphCutLHS ≤ strategy2EpigraphCutLHS ≤ pathCost c p`. -/
theorem epigraphCut_dominance_and_validity [Fintype K] [Fintype D_idx]
    {C : CapacitatedDD N A V K k} [IsLayeredDD C.toArcLayeredDD] {Γ : D_idx → Finset A}
    {c l : A → ℝ} {π : N → ℝ} {ψ : A → K → ℝ} {y : K → ℝ} (hy : IsBinaryVec y) {p : List A}
    (hp : C.IsCapCompatiblePath y p) (hpart : IsPathDisjointArcPartition C Γ)
    (hdual : IsDualDDNetworkFlow C c π ψ)
    (hl : ∀ a ∈ p, a ∈ C.capArcs → (C.reqSet a).Nonempty → l a ≤ pathCost c p) :
    basicEpigraphCutLHS C π ψ y ≤ strategy1EpigraphCutLHS C Γ π ψ y ∧
      strategy1EpigraphCutLHS C Γ π ψ y ≤ strategy2EpigraphCutLHS C Γ π ψ l y ∧
      strategy2EpigraphCutLHS C Γ π ψ l y ≤ pathCost c p :=
  epigraphCut_dominance_and_validity_of_nonneg (fun q ↦ (isBinaryVec_iff.mp hy q).nonneg)
    hp hpart hdual hl

end BendersCutHierarchy

/-! ### 5. Non-vacuity and strict cut-dominance benchmark -/

section StrictDominanceBenchmark

/-- Underlying 2-layer 4-node diamond decision diagram for the strict-dominance benchmark:
`0 → 1` (`false`), `0 → 2` (`true`), `1 → 3` (`false`), and `2 → 3` (`false`). -/
def strictDominanceDD : ArcLayeredDD (Fin 4) (Fin 4) Bool 2 where
  layer n := if n = 0 then 0 else if n = 3 then 2 else 1
  root := 0
  terminal := 3
  arcOut a := if a = 0 ∨ a = 1 then 0 else if a = 2 then 1 else 2
  arcIn a := if a = 0 then 1 else if a = 1 then 2 else 3
  arcVal a := a == 1

/-- Definitional formula for `Optimization.DecisionDiagram.strictDominanceDD`. -/
lemma strictDominanceDD_def :
    strictDominanceDD =
      ⟨fun n : Fin 4 ↦ if n = 0 then 0 else if n = 3 then 2 else 1, 0, 3,
       fun a : Fin 4 ↦ if a = 0 ∨ a = 1 then 0 else if a = 2 then 1 else 2,
       fun a : Fin 4 ↦ if a = 0 then 1 else if a = 1 then 2 else 3,
       fun a : Fin 4 ↦ a == 1⟩ := by rfl

/-- `Optimization.DecisionDiagram.strictDominanceDD` is a uniformly layered 2-layer decision
diagram. -/
instance instIsUniformLayeredDDStrictDominanceDD : IsUniformLayeredDD strictDominanceDD where
  pos_layers := by decide
  layer_root := by decide
  layer_terminal := by decide
  eq_root_of_layer_zero := by decide
  eq_terminal_of_layer_last := by decide
  layer_arcOut_lt_arcIn := by decide
  arc_ext_val := by decide
  layer_arcIn_eq_succ := by decide

/-- Concrete 2-layer 4-node capacitated diamond decision diagram over first-stage index set
`Fin 1` exhibiting strict epigraph Benders cut dominance (`Basic < Strategy 1 < Strategy 2 = 6`).
-/
def strictDominanceCapDD : CapacitatedDD (Fin 4) (Fin 4) Bool (Fin 1) 2 where
  toArcLayeredDD := strictDominanceDD
  capArcs := {0, 1}
  reqSet a := if a = 0 ∨ a = 1 then {0} else ∅

/-- Definitional formula for `Optimization.DecisionDiagram.strictDominanceCapDD`. -/
lemma strictDominanceCapDD_def :
    strictDominanceCapDD =
      ⟨strictDominanceDD, {0, 1}, fun a : Fin 4 ↦ if a = 0 ∨ a = 1 then {0} else ∅⟩ := by rfl

/-- The underlying `ArcLayeredDD` of `strictDominanceCapDD` is `strictDominanceDD`. -/
@[simp] theorem strictDominanceCapDD_toArcLayeredDD :
    strictDominanceCapDD.toArcLayeredDD = strictDominanceDD := by rfl

/-- `strictDominanceCapDD.toArcLayeredDD` is a uniformly layered 2-layer decision diagram. -/
instance instIsUniformLayeredDDStrictDominanceCapDD :
    IsUniformLayeredDD strictDominanceCapDD.toArcLayeredDD :=
  instIsUniformLayeredDDStrictDominanceDD

/-- Arc costs on `strictDominanceCapDD`: `[0, 2]` has cost `10` and `[1, 3]` has cost `6`. -/
def strictDominanceCost (a : Fin 4) : ℝ := if a = 1 then 1 else 5

/-- Pointwise evaluation of `Optimization.DecisionDiagram.strictDominanceCost`. -/
@[simp, grind =] theorem strictDominanceCost_apply (a : Fin 4) :
    strictDominanceCost a = if a = 1 then 1 else 5 := by rfl

/-- Dual node potentials `(10, 5, 5, 0)` on `strictDominanceCapDD`. -/
def strictDominancePi (n : Fin 4) : ℝ := if n = 0 then 10 else if n = 3 then 0 else 5

/-- Pointwise evaluation of `Optimization.DecisionDiagram.strictDominancePi`. -/
@[simp, grind =] theorem strictDominancePi_apply (n : Fin 4) :
    strictDominancePi n = if n = 0 then 10 else if n = 3 then 0 else 5 := by rfl

/-- Capacitated-arc dual multipliers `ψ_{0,0} = -2`, `ψ_{1,0} = -7` on `strictDominanceCapDD`. -/
def strictDominancePsi : Fin 4 → Fin 1 → ℝ :=
  fun a _ ↦ if a = 0 then -2 else if a = 1 then -7 else 0

/-- Pointwise evaluation of `Optimization.DecisionDiagram.strictDominancePsi`. -/
@[simp, grind =] theorem strictDominancePsi_apply (a : Fin 4) (q : Fin 1) :
    strictDominancePsi a q = if a = 0 then -2 else if a = 1 then -7 else 0 := by rfl

/-- Forced-arc path cost lower bounds (`10` for arc `0` and `6` otherwise). -/
def strictDominanceLB (a : Fin 4) : ℝ := if a = 0 then 10 else 6

/-- Pointwise evaluation of `Optimization.DecisionDiagram.strictDominanceLB`. -/
@[simp, grind =] theorem strictDominanceLB_apply (a : Fin 4) :
    strictDominanceLB a = if a = 0 then 10 else 6 := by rfl

private lemma strictDominance_isDual :
    IsDualDDNetworkFlow strictDominanceCapDD strictDominanceCost strictDominancePi
      strictDominancePsi where
  psi_nonpos a _ := by fin_cases a <;> simp
  cap_dual a ha := by
    change a ∈ ({0, 1} : Finset (Fin 4)) at ha
    fin_cases a
    · simp [strictDominanceCapDD_def, strictDominanceDD_def]; norm_num
    · simp [strictDominanceCapDD_def, strictDominanceDD_def]; norm_num
    · simp at ha
    · simp at ha
  uncap_dual a ha := by
    change a ∉ ({0, 1} : Finset (Fin 4)) at ha
    fin_cases a
    · simp at ha
    · simp at ha
    · simp [strictDominanceCapDD_def, strictDominanceDD_def]
    · simp [strictDominanceCapDD_def, strictDominanceDD_def]

private lemma strictDominance_paths_eq {p : List (Fin 4)}
    (hp : strictDominanceCapDD.toArcLayeredDD.IsRootTerminalPath p) :
    p = [0, 2] ∨ p = [1, 3] := by
  change strictDominanceDD.IsRootTerminalPath p at hp
  have hlen : p.length = 2 := strictDominanceDD.length_eq_of_isRootTerminalPath hp
  rcases p with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      ArcLayeredDD.isArcPath_singleton_iff] at hp
    rcases hp with ⟨hout1, hout2, _⟩
    fin_cases a₁ <;> fin_cases a₂
    all_goals
      try exact absurd hout1 (by decide)
      try exact absurd hout2 (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp at hlen

private lemma strictDominance_outLayer0 :
    strictDominanceCapDD.outLayerCapArcs 0 = ({0, 1} : Finset (Fin 4)) := by
  ext a; rw [strictDominanceCapDD.mem_outLayerCapArcs_iff]; fin_cases a <;> decide

private lemma strictDominance_outLayer1 :
    strictDominanceCapDD.outLayerCapArcs 1 = (∅ : Finset (Fin 4)) := by
  ext a; rw [strictDominanceCapDD.mem_outLayerCapArcs_iff]; fin_cases a <;> decide

private lemma strictDominance_filt_01 :
    @Finset.filter (Fin 4) (fun a ↦ (0 : Fin 1) ∈ strictDominanceCapDD.reqSet a)
      (Classical.decPred _) ({0, 1} : Finset (Fin 4)) = {0, 1} := by
  ext a; simp only [mem_cfilter, Finset.mem_insert, Finset.mem_singleton]; fin_cases a <;> decide

/-- Closed-form affine formula `10 - 9 * y 0` for the basic epigraph Benders cut LHS on
`strictDominanceCapDD`. -/
theorem strictDominance_basic_eval (y : Fin 1 → ℝ) :
    basicEpigraphCutLHS strictDominanceCapDD strictDominancePi strictDominancePsi y =
      10 - 9 * y 0 := by
  rw [basicEpigraphCutLHS_def]
  change (strictDominancePi 0 - strictDominancePi 3) +
    (∑ a ∈ ({0, 1} : Finset (Fin 4)),
      ∑ q ∈ (if a = 0 ∨ a = 1 then ({0} : Finset (Fin 1)) else ∅),
        strictDominancePsi a q * y q) = _
  rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp only [Fin.isValue, true_or, or_true, ↓reduceIte, Finset.sum_singleton,
    strictDominancePi_apply, strictDominancePsi_apply, h10, h30]
  ring

/-- Closed-form affine formula `10 - 7 * y 0` for the Strategy 1 epigraph Benders cut LHS on
`strictDominanceCapDD`. -/
theorem strictDominance_strat1_eval (y : Fin 1 → ℝ) :
    strategy1EpigraphCutLHS strictDominanceCapDD strictDominanceCapDD.outLayerCapArcs
      strictDominancePi strictDominancePsi y = 10 - 7 * y 0 := by
  have hmin0 : minArcDualCoeff ({0, 1} : Finset (Fin 4)) strictDominanceCapDD.reqSet
      strictDominancePsi 0 = -7 := by
    rw [minArcDualCoeff_def]; dsimp only; simp_rw [strictDominance_filt_01]
    have hne : ({0, 1} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), Finset.inf'_insert (Finset.singleton_nonempty 1),
      Finset.inf'_singleton]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [Fin.isValue, strictDominancePsi_apply, ↓reduceIte, h10]; norm_num
  rw [strategy1EpigraphCutLHS_def, Fin.sum_univ_one, Fin.sum_univ_two, strictDominance_outLayer0,
    strictDominance_outLayer1, hmin0, minArcDualCoeff_empty]
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  change (strictDominancePi 0 - strictDominancePi 3) + ((-7) * y 0 + 0 * y 0) = _
  simp only [Fin.isValue, strictDominancePi_apply, ↓reduceIte, h30]; ring

/-- Closed-form affine formula `10 - 4 * y 0` for the Strategy 2 epigraph Benders cut LHS on
`strictDominanceCapDD`. -/
theorem strictDominance_strat2_eval (y : Fin 1 → ℝ) :
    strategy2EpigraphCutLHS strictDominanceCapDD strictDominanceCapDD.outLayerCapArcs
      strictDominancePi strictDominancePsi strictDominanceLB y = 10 - 4 * y 0 := by
  have hπ : strictDominancePi strictDominanceCapDD.root -
      strictDominancePi strictDominanceCapDD.terminal = 10 := by
    change strictDominancePi 0 - strictDominancePi 3 = 10
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [Fin.isValue, strictDominancePi_apply, ↓reduceIte, h30]; norm_num
  have hmin0 : minArcDualCoeff ({0, 1} : Finset (Fin 4)) strictDominanceCapDD.reqSet
      (liftedArcDualCoeff 10 strictDominanceLB strictDominancePsi) 0 = -4 := by
    rw [minArcDualCoeff_def]; dsimp only; simp_rw [strictDominance_filt_01]
    have hne : ({0, 1} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
    rw [dite_eq_left_of_eq_true (eq_true hne), Finset.inf'_insert (Finset.singleton_nonempty 1),
      Finset.inf'_singleton]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [liftedArcDualCoeff_def, Fin.isValue, strictDominancePsi_apply,
      strictDominanceLB_apply, ↓reduceIte, h10]; norm_num
  rw [strategy2EpigraphCutLHS_eq, hπ, Fin.sum_univ_one, Fin.sum_univ_two,
    strictDominance_outLayer0, strictDominance_outLayer1, hmin0, minArcDualCoeff_empty]
  ring

/-- **Strict Cut-Dominance and Epigraph Validity Witness** on `strictDominanceCapDD`: dual
feasibility and layer-partition hypotheses hold, both `[0, 2]` (cost `10`) and `[1, 3]` (cost `6`)
are compatible at `y = fun _ ↦ 1`, strict dominance `basic < strategy1 < strategy2` holds across
every `y 0 > 0`, evaluation at `y = fun _ ↦ 1` yields `1 < 3 < 6 = min_p pathCost`, and Strategy 2
is globally valid against `pathCost strictDominanceCost p` for all binary `y` and `y`-compatible
paths `p`. -/
theorem strictDominance_cut_hierarchy_witness :
    let C := strictDominanceCapDD
    let Γ := C.outLayerCapArcs
    IsDualDDNetworkFlow C strictDominanceCost strictDominancePi strictDominancePsi ∧
      IsPathDisjointArcPartition C Γ ∧
      C.IsCapCompatiblePath (fun _ ↦ 1) [0, 2] ∧
      C.IsCapCompatiblePath (fun _ ↦ 1) [1, 3] ∧
      pathCost strictDominanceCost [0, 2] = 10 ∧
      pathCost strictDominanceCost [1, 3] = 6 ∧
      (∀ (y : Fin 1 → ℝ), 0 < y 0 →
        basicEpigraphCutLHS C strictDominancePi strictDominancePsi y <
          strategy1EpigraphCutLHS C Γ strictDominancePi strictDominancePsi y ∧
        strategy1EpigraphCutLHS C Γ strictDominancePi strictDominancePsi y <
          strategy2EpigraphCutLHS C Γ strictDominancePi strictDominancePsi
            strictDominanceLB y) ∧
      basicEpigraphCutLHS C strictDominancePi strictDominancePsi (fun _ ↦ 1) = 1 ∧
      strategy1EpigraphCutLHS C Γ strictDominancePi strictDominancePsi (fun _ ↦ 1) = 3 ∧
      strategy2EpigraphCutLHS C Γ strictDominancePi strictDominancePsi strictDominanceLB
          (fun _ ↦ 1) = 6 ∧
      (∀ (y : Fin 1 → ℝ) (p : List (Fin 4)), IsBinaryVec y → C.IsCapCompatiblePath y p →
        strategy2EpigraphCutLHS C Γ strictDominancePi strictDominancePsi strictDominanceLB y ≤
          pathCost strictDominanceCost p) := by
  dsimp only
  have hpart : IsPathDisjointArcPartition strictDominanceCapDD
      strictDominanceCapDD.outLayerCapArcs :=
    isPathDisjointArcPartition_outLayerCapArcs strictDominanceCapDD
  have hp02 : strictDominanceCapDD.IsCapCompatiblePath (fun _ ↦ 1) [0, 2] := by
    rw [CapacitatedDD.isCapCompatiblePath_iff]
    refine ⟨?_, fun _ _ _ _ _ ↦ rfl⟩
    simp [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      strictDominanceCapDD_def, strictDominanceDD_def]
  have hp13 : strictDominanceCapDD.IsCapCompatiblePath (fun _ ↦ 1) [1, 3] := by
    rw [CapacitatedDD.isCapCompatiblePath_iff]
    refine ⟨?_, fun _ _ _ _ _ ↦ rfl⟩
    simp [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      strictDominanceCapDD_def, strictDominanceDD_def]
  refine ⟨strictDominance_isDual, hpart, hp02, hp13, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [strictDominanceCost_apply]; norm_num
  · simp [strictDominanceCost_apply]; norm_num
  · intro y hy0
    rw [strictDominance_basic_eval, strictDominance_strat1_eval, strictDominance_strat2_eval]
    constructor <;> linarith
  · rw [strictDominance_basic_eval]; norm_num
  · rw [strictDominance_strat1_eval]; norm_num
  · rw [strictDominance_strat2_eval]; norm_num
  · intro y p hy hp
    refine strategy2EpigraphCutLHS_le_pathCost hy hp hpart strictDominance_isDual ?_
    intro a hap _ _
    rcases strictDominance_paths_eq hp.isRootTerminalPath with rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
        rcases hap with rfl | rfl <;>
          simp [strictDominanceLB_apply, strictDominanceCost_apply] <;> norm_num

end StrictDominanceBenchmark

end Optimization.DecisionDiagram

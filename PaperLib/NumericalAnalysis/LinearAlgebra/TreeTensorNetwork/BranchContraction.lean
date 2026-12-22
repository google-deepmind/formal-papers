module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.NodeCore

/-!
# Tree Tensor Network Branch Partitions, Recursive Contractions, and Rank Separation Witnesses

Bridge from `SimpleGraph.edgeSide` / `Basic.sideEdges` / `Basic.sideExt` to `TreeGluing.splitSide`,
directed child-branch partition equivalences (`sideEdgesSideEquiv`, `sideExtSideEquiv`),
post-order branch recursion and vertex-centered factorizations for `TreeTensor.subtreeEval`,
rank-1 edge-cut `2 × 2` minor identities, and concrete rank-separation and positivity witnesses on
`pathGraph 2`, `clawGraph 3`, and `quartetTree` for the canonical `TreeTensorNetwork.TreeTensor`
carrier.

## Main declarations

- **Branch combinatorics & child partitions (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.coe_edgeSide_eq_splitSide`,
  `TreeTensorNetwork.mem_edgeSide_iff_mem_splitSide`,
  `TreeTensorNetwork.notMem_edgeSide_of_adj`,
  `TreeTensorNetwork.mem_edgeSide_of_adj_ne`,
  `TreeTensorNetwork.edgeSide_subset_of_adj`,
  `TreeTensorNetwork.existsUnique_child_edgeSide_of_ne`,
  `TreeTensorNetwork.mem_sideEdges_of_inc_ne`,
  `TreeTensorNetwork.sideEdges_subset_of_adj`,
  `TreeTensorNetwork.existsUnique_child_sideEdges`,
  `TreeTensorNetwork.eq_bridge_of_notMem_sideEdges`,
  `TreeTensorNetwork.sideEdgesSideEquiv`, `TreeTensorNetwork.sideExtSideEquiv`.
- **Subtree branch contractions & factorizations (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.restrictSideNodePhys`,
  `TreeTensorNetwork.restrictSideNodePhys_restrictSide`,
  `TreeTensorNetwork.leafIncidenceBond`, `TreeTensorNetwork.glueIncidenceBond`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_eq_of_core_eqOn`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_eq_sum_prod`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_of_degree_eq_one`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_node_prod_subtreeEval_neighbor`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_node_prod_subtreeEval`,
  `TreeTensorNetwork.TreeTensor.eval_mul_eval_eq_of_rank_eq_one`.
- **Concrete non-vacuity & rank-separation witnesses (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.pathTwoIdTTN`, `TreeTensorNetwork.eval_pathTwoIdTTN`,
  `TreeTensorNetwork.not_exists_rank_one_pathGraph_two_identity`,
  `TreeTensorNetwork.clawThreeExt`, `TreeTensorNetwork.clawThreeExt_eq_leaves`,
  `TreeTensorNetwork.clawThreeWitness`, `TreeTensorNetwork.eval_clawThreeWitness_pos`,
  `TreeTensorNetwork.quartetExt`, `TreeTensorNetwork.quartetExt_eq_leaves`,
  `TreeTensorNetwork.quartetWitness`, `TreeTensorNetwork.eval_quartetWitness_pos`,
  `TreeTensorNetwork.eval_quartetWitness`,
  `TreeTensorNetwork.not_exists_rank_one_quartetWitness`.

## References

* Xun Tang, Haoxuan Chen, Lexing Ying, *Variational inference and density estimation with
  non-negative tensor of hierarchical tucker format*, arXiv:2606.23949 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TreeTensorNetwork

/-! ### 1. Branch Bridges and Child Partition Combinatorics -/

section TreeCombinatorics
variable {V : Type*} {T : SimpleGraph V}

/-- Coercing `T.edgeSide u v` to `Set V` equals `hT.splitSide u v` for any adjacent pair
`hadj : T.Adj u v` in a finite tree `T`. -/
theorem coe_edgeSide_eq_splitSide [Fintype V] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.edgeSide u v : Set V) = hT.splitSide u v := by
  rw [SimpleGraph.coe_edgeSide_eq_bridgeReachSet, hT.bridgeReachSet_eq_sector hadj.symm,
    hT.splitSide_def]

/-- Membership equivalence between `T.edgeSide u v` and `hT.splitSide u v`. -/
@[grind =] theorem mem_edgeSide_iff_mem_splitSide [Fintype V] (hT : T.IsTree)
    {u v w : V} (hadj : T.Adj u v) : w ∈ T.edgeSide u v ↔ w ∈ hT.splitSide u v := by
  rw [← Finset.mem_coe, coe_edgeSide_eq_splitSide hT hadj]

/-- In a finite tree `T`, the outside endpoint `v` does not belong to `T.edgeSide u v`. -/
theorem notMem_edgeSide_of_adj [Fintype V] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    v ∉ T.edgeSide u v :=
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj).notMem_edgeSide

/-- Every neighbor `w ≠ u` of `v` belongs to `T.edgeSide v u`. -/
theorem mem_edgeSide_of_adj_ne [Fintype V] {u v w : V} (hvw : T.Adj v w) (hwu : w ≠ u) :
    w ∈ T.edgeSide v u :=
  (hvw.mem_edgeSide_iff fun h ↦ hwu (Sym2.congr_right.mp h)).mp (T.self_mem_edgeSide v u)

/-- Any child neighbor branch `T.edgeSide u v` (`hqv : T.Adj q v`, `hvu : T.Adj v u`, `huq : u ≠ q`)
is a subset of `T.edgeSide v q`. -/
theorem edgeSide_subset_of_adj [Fintype V] (hT : T.IsTree) {q v u : V} (hqv : T.Adj q v)
    (hvu : T.Adj v u) (huq : u ≠ q) : T.edgeSide u v ⊆ T.edgeSide v q := by
  rw [← Finset.coe_subset, coe_edgeSide_eq_splitSide hT hvu.symm,
    coe_edgeSide_eq_splitSide hT hqv.symm, hT.splitSide_def, hT.splitSide_def,
    ← hT.bridgeReachSet_eq_sector hqv, ← hT.bridgeReachSet_eq_sector hvu,
    hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hqv.symm]
  exact fun _ hw ↦ Set.mem_insert_of_mem v (Set.mem_biUnion ⟨hvu, huq⟩ hw)

/-- Every `w ≠ v` inside `T.edgeSide v q` lies in `T.edgeSide u.1 v` for a unique child
`u ∈ T.neighborSet v \ {q}`. -/
theorem existsUnique_child_edgeSide_of_ne [Fintype V] (hT : T.IsTree) {q v : V} (hqv : T.Adj q v)
    {w : V} (hw : w ∈ T.edgeSide v q) (hwv : w ≠ v) :
    ∃! u : {u : V // u ∈ T.neighborSet v \ {q}}, w ∈ T.edgeSide u.val v := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_neighbor_mem_edgeSide hT hwv
  have huq : u.val ≠ q := fun heq ↦ by
    have hq_mem : w ∈ T.edgeSide q v := heq ▸ hu
    exact Finset.disjoint_left.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hqv).disjoint_edgeSide
      hq_mem hw
  exact ⟨⟨u.val, u.property, huq⟩, hu, fun u' hu' ↦ Subtype.ext (congrArg
      (Subtype.val : T.neighborSet v → V)
    (huniq ⟨u'.val, u'.property.1⟩ hu'))⟩

/-- Incident edges at `v` other than `s(q, v)` belong to `sideEdges T v q`. -/
theorem mem_sideEdges_of_inc_ne [Fintype V] {q v : V} {e : T.incidenceSet v}
    (hne : e.val ≠ s(q, v)) : (⟨e.val, e.property.1⟩ : T.edgeSet) ∈ sideEdges T v q := by
  classical
  have he_eq : e.val = s(v, (otherVertex v e).val) := (incidentEdge_otherVertex v e).symm
  have hne' : s(v, (otherVertex v e).val) ≠ s(v, q) := by
    rw [← he_eq, Sym2.eq_swap]; exact hne
  have hm := mem_sideEdges_of_adj_ne (T.self_mem_edgeSide v q) (otherVertex v e).property hne'
  intro x hx; rw [he_eq] at hx; exact hm x hx

/-- Child branch edge inclusion `sideEdges T u v ⊆ sideEdges T v q`. -/
theorem sideEdges_subset_of_adj [Fintype V] (hT : T.IsTree) {q v u : V} (hqv : T.Adj q v)
    (hvu : T.Adj v u) (huq : u ≠ q) : sideEdges T u v ⊆ sideEdges T v q :=
  fun _ he z hz ↦ edgeSide_subset_of_adj hT hqv hvu huq (he z hz)

/-- Every edge of `sideEdges T v q` not incident to `v` lies in `sideEdges T u.1 v` for a unique
child `u ∈ T.neighborSet v \ {q}`. -/
theorem existsUnique_child_sideEdges [Fintype V] (hT : T.IsTree) {q v : V} (hqv : T.Adj q v)
    {e : T.edgeSet} (he_mem : e ∈ sideEdges T v q) (hv : v ∉ e.val) :
    ∃! u : {u : V // u ∈ T.neighborSet v \ {q}}, e ∈ sideEdges T u.val v := by
  obtain ⟨u, hu, huniq⟩ := (mem_sideEdges_iff_existsUnique hT v e).mp hv
  have huq : u.val ≠ q := fun heq ↦ by
    have hq_mem : e ∈ sideEdges T q v := heq ▸ hu
    exact Set.disjoint_left.mp (disjoint_sideEdges hT hqv) hq_mem he_mem
  exact ⟨⟨u.val, u.property, huq⟩, hu, fun u' hu' ↦ Subtype.ext (congrArg
      (Subtype.val : T.neighborSet v → V)
    (huniq ⟨u'.val, u'.property.1⟩ hu'))⟩

/-- Any incident edge of a vertex in `T.edgeSide v q` outside `sideEdges T v q` must be `s(v, q)`.
-/
theorem eq_bridge_of_notMem_sideEdges [Fintype V] {v q w : V}
    (hw : w ∈ T.edgeSide v q) (e : T.incidenceSet w)
    (he : (⟨e.val, e.property.1⟩ : T.edgeSet) ∉ sideEdges T v q) : e.val = s(v, q) := by
  classical
  by_contra hne
  have hne' : s(w, (otherVertex w e).val) ≠ s(v, q) := by
    change (incidentEdge w (otherVertex w e)).val ≠ s(v, q)
    rw [incidentEdge_otherVertex]; exact hne
  have hm := mem_sideEdges_of_adj_ne hw (otherVertex w e).property hne'
  apply he; intro x hx; rw [← incidentEdge_otherVertex w e] at hx; exact hm x hx

private lemma sigma_subtype_eq {α β : Type*} (P : α → β → Prop) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b : β} {h₁ : P a₁ b} {h₂ : P a₂ b} :
    (⟨a₁, ⟨b, h₁⟩⟩ : Σ a : α, {x : β // P a x}) = ⟨a₂, ⟨b, h₂⟩⟩ := by subst ha; rfl

/-- Partition `sideEdges T v q` around `v` into non-`q` incident edges of `v` and child-branch
interior edges `sideEdges T u.1 v`. -/
noncomputable def sideEdgesSideEquiv [Fintype V] [DecidableEq V] (hT : T.IsTree) {q v : V}
    (hqv : T.Adj q v) :
    sideEdges T v q ≃ {e : T.incidenceSet v // e.val ≠ s(q, v)} ⊕
      (Σ u : {u : V // u ∈ T.neighborSet v \ {q}}, sideEdges T u.val v) := by
  classical
  exact
    { toFun := fun e ↦ if hv : v ∈ e.val.val then
          .inl ⟨⟨e.val.val, e.val.property, hv⟩, fun h ↦ notMem_edgeSide_of_adj hT hqv.symm
            (e.property q (h ▸ Sym2.mem_mk_left q v))⟩
        else let h := existsUnique_child_sideEdges hT hqv e.property hv
          .inr ⟨Classical.choose h, ⟨e.val, (Classical.choose_spec h).1⟩⟩
      invFun := fun
        | .inl e => ⟨⟨e.val.val, e.val.property.1⟩, mem_sideEdges_of_inc_ne e.property⟩
        | .inr ⟨u, e⟩ => ⟨e.val, sideEdges_subset_of_adj hT hqv u.property.1 u.property.2
            e.property⟩
      left_inv := fun e ↦ by by_cases hv : v ∈ e.val.val <;> simp [hv]
      right_inv := fun
        | .inl e => by simp [e.val.property.2]
        | .inr ⟨u, ⟨e, he⟩⟩ => by
          have hv : v ∉ e.val := fun hm ↦ notMem_edgeSide_of_adj hT u.property.1.symm (he v hm)
          have he_v : e ∈ sideEdges T v q :=
              sideEdges_subset_of_adj hT hqv u.property.1 u.property.2 he
          have hu : Classical.choose (existsUnique_child_sideEdges hT hqv he_v hv) = u :=
            ((Classical.choose_spec (existsUnique_child_sideEdges hT hqv he_v hv)).2 u he).symm
          dsimp only; rw [dite_eq_right fun hm ↦ (hv hm).elim]
          exact congrArg Sum.inr (sigma_subtype_eq (fun u e ↦ e ∈ sideEdges T u.val v) hu) }

@[simp] theorem sideEdgesSideEquiv_symm_inl [Fintype V] [DecidableEq V] (hT : T.IsTree)
    {q v : V} (hqv : T.Adj q v) (e : {e : T.incidenceSet v // e.val ≠ s(q, v)}) :
    ((sideEdgesSideEquiv hT hqv).symm (.inl e)).val = ⟨e.val.val, e.val.property.1⟩ := rfl

@[simp] theorem sideEdgesSideEquiv_symm_inr [Fintype V] [DecidableEq V] (hT : T.IsTree)
    {q v : V} (hqv : T.Adj q v) (u : {u : V // u ∈ T.neighborSet v \ {q}})
    (e : sideEdges T u.val v) : ((sideEdgesSideEquiv hT hqv).symm (.inr ⟨u, e⟩)).val = e.val := rfl

/-- Partition `sideExt T ext v q` around `v` into `{w : ext // w.1 = v}` and child-branch
external vertices `sideExt T ext u.1 v` for `u ∈ T.neighborSet v \ {q}`. -/
noncomputable def sideExtSideEquiv [Fintype V] [DecidableEq V] (hT : T.IsTree) (ext : Finset V)
    {q v : V} (hqv : T.Adj q v) :
    sideExt T ext v q ≃ {w : ext // w.val = v} ⊕
      (Σ u : {u : V // u ∈ T.neighborSet v \ {q}}, sideExt T ext u.val v) := by
  classical
  exact
    { toFun := fun w ↦ if hw : w.val.val = v then .inl ⟨w.val, hw⟩
        else let h := existsUnique_child_edgeSide_of_ne hT hqv w.property hw
          .inr ⟨Classical.choose h, ⟨w.val, (Classical.choose_spec h).1⟩⟩
      invFun := fun
        | .inl w => ⟨w.val, by change w.val.val ∈ T.edgeSide v q; rw [w.property]; exact
            T.self_mem_edgeSide v q⟩
        | .inr ⟨u, w⟩ => ⟨w.val, edgeSide_subset_of_adj hT hqv u.property.1 u.property.2 w.property⟩
      left_inv := fun w ↦ by by_cases hw : w.val.val = v <;> simp [hw]
      right_inv := fun
        | .inl w => by simp [w.property]
        | .inr ⟨u, ⟨⟨w, hwe⟩, hw⟩⟩ => by
          have hne : w ≠ v := fun h ↦ notMem_edgeSide_of_adj hT u.property.1.symm (h ▸ hw)
          have hwv : w ∈ T.edgeSide v q :=
              edgeSide_subset_of_adj hT hqv u.property.1 u.property.2 hw
          have hu : Classical.choose (existsUnique_child_edgeSide_of_ne hT hqv hwv hne) = u :=
            ((Classical.choose_spec (existsUnique_child_edgeSide_of_ne hT hqv hwv hne)).2 u
              hw).symm
          dsimp only; rw [dite_eq_right fun hm ↦ (hne hm).elim]
          exact congrArg Sum.inr (sigma_subtype_eq (fun u
              (w : ext) ↦ w.val ∈ T.edgeSide u.val v) hu) }

@[simp] theorem sideExtSideEquiv_symm_inl [Fintype V] [DecidableEq V] (hT : T.IsTree)
    (ext : Finset V) {q v : V} (hqv : T.Adj q v) (w : {w : ext // w.val = v}) :
    ((sideExtSideEquiv hT ext hqv).symm (.inl w)).val = w.val := rfl

@[simp] theorem sideExtSideEquiv_symm_inr [Fintype V] [DecidableEq V] (hT : T.IsTree)
    (ext : Finset V) {q v : V} (hqv : T.Adj q v) (u : {u : V // u ∈ T.neighborSet v \ {q}})
    (w : sideExt T ext u.val v) :
    ((sideExtSideEquiv hT ext hqv).symm (.inr ⟨u, w⟩)).val = w.val := rfl

end TreeCombinatorics

/-! ### 2. Subtree Branch Contraction (`TreeTensor.subtreeEval`) and Factorizations -/

section SubtreeContractionAndFactorizations
variable {V : Type*} {T : SimpleGraph V} [Fintype V] [DecidableEq V]
  {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*}

/-- Node physical index at `w ∈ T.edgeSide v q` extracted from a branch multi-index
`iSub : (u : sideExt T ext v q) → Fin (n u.1)`. -/
def restrictSideNodePhys (ext : Finset V) (n : ext → ℕ) {v q : V} (w : V)
    (hw : w ∈ T.edgeSide v q) (iSub : (u : sideExt T ext v q) → Fin (n u.val)) :
    NodePhys ext n w :=
  if hwe : w ∈ ext then (nodePhysEquivOfMem hwe).symm (iSub ⟨⟨w, hwe⟩, hw⟩)
  else (nodePhysEquivOfNotMem hwe).symm PUnit.unit

@[simp, grind =] theorem restrictSideNodePhys_of_mem (ext : Finset V) (n : ext → ℕ) {v q w : V}
    (hw : w ∈ T.edgeSide v q) (hwe : w ∈ ext) (iSub : (u : sideExt T ext v q) → Fin (n u.val)) :
    restrictSideNodePhys ext n w hw iSub =
      (nodePhysEquivOfMem hwe).symm (iSub ⟨⟨w, hwe⟩, hw⟩) := dite_eq_left hwe

@[simp, grind =] theorem restrictSideNodePhys_of_notMem (ext : Finset V) (n : ext → ℕ) {v q w : V}
    (hw : w ∈ T.edgeSide v q) (hwe : w ∉ ext) (iSub : (u : sideExt T ext v q) → Fin (n u.val)) :
    restrictSideNodePhys ext n w hw iSub = (nodePhysEquivOfNotMem hwe).symm PUnit.unit :=
  dite_eq_right fun h ↦ (hwe h).elim

@[simp, grind =] theorem restrictSideNodePhys_restrictSide (ext : Finset V) (n : ext → ℕ)
    {v q w : V} (hw : w ∈ T.edgeSide v q) (i : (u : ext) → Fin (n u)) :
    restrictSideNodePhys ext n w hw (restrictSide (T := T) (Vext := ext) v q i) =
      restrictNodePhys ext n w i := by
  by_cases hwe : w ∈ ext <;> simp [hwe]

/-- Glue boundary bond `γ` on `s(v, q)` and child branch bonds `δ` on
`u ∈ T.neighborSet v \ {q}` into an incident bond assignment at `v`. -/
def glueIncidenceBond {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩))
    (e : T.incidenceSet v) : Fin (rank ⟨e.val, e.property.1⟩) :=
  let w := otherVertex v e
  if hwq : w.val = q then Fin.cast (congrArg rank (Subtype.ext
    (hwq ▸ incidentEdge_otherVertex v e))) γ
  else Fin.cast (congrArg rank (Subtype.ext
    (Sym2.eq_swap.trans (incidentEdge_otherVertex v e)))) (δ ⟨w.val, w.property, hwq⟩)

omit [Fintype V] in
/-- Evaluating `glueIncidenceBond` on the parent bridge `s(v, q)` recovers `γ`. -/
theorem glueIncidenceBond_bridge {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩))
    {e : T.incidenceSet v} (he : e.val = s(v, q)) : (glueIncidenceBond hvq γ δ e).val = γ.val := by
  have hwq : (otherVertex v e).val = q :=
    Sym2.congr_right.mp ((incidentEdge_otherVertex v e).trans he)
  simp [glueIncidenceBond, hwq]

omit [Fintype V] in
/-- Evaluating `glueIncidenceBond` on any non-parent edge recovers the corresponding `δ` entry. -/
theorem glueIncidenceBond_child_val {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩))
    {e : T.incidenceSet v} (hwq : (otherVertex v e).val ≠ q) :
    (glueIncidenceBond hvq γ δ e).val =
        (δ ⟨(otherVertex v e).val, (otherVertex v e).property, hwq⟩).val := by
  dsimp only [glueIncidenceBond]; rw [dite_eq_right fun h ↦ (hwq h).elim]; rfl

omit [Fintype V] in
/-- Evaluating `glueIncidenceBond` on child edge `s(v, u.1)` recovers `δ u`. -/
theorem glueIncidenceBond_child {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩))
    {e : T.incidenceSet v} {u : {u : V // u ∈ T.neighborSet v \ {q}}} (he : e.val = s(v, u.val)) :
    (glueIncidenceBond hvq γ δ e).val = (δ u).val := by
  have hval : (otherVertex v e).val = u.val := Sym2.congr_right.mp
    ((incidentEdge_otherVertex v e).trans he)
  rw [glueIncidenceBond_child_val hvq γ δ (hval ▸ u.property.2)]
  exact congrArg (fun x : {x : V // x ∈ T.neighborSet v \ {q}} ↦ (δ x).val) (Subtype.ext hval)

omit [Fintype V] in
/-- Updating `glueIncidenceBond hvq γ δ` on the parent edge replaces `γ` by `γ'`. -/
theorem glueIncidenceBond_update_bridge {v q : V} (hvq : T.Adj v q)
    (γ γ' : Fin (rank ⟨s(v, q), hvq⟩))
    (δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩)) :
    let e_par : T.incidenceSet v := ⟨s(v, q), hvq, Sym2.mem_mk_left v q⟩
    Function.update (glueIncidenceBond hvq γ δ) e_par γ' = glueIncidenceBond hvq γ' δ := by
  intro e_par; funext e
  by_cases he : e = e_par
  · subst he; apply Fin.ext; rw [Function.update_self]
    exact (glueIncidenceBond_bridge hvq γ' δ rfl).symm
  · rw [Function.update_of_ne he]
    have hne : e.val ≠ s(v, q) := fun h ↦ he (Subtype.ext h)
    have hwq : (otherVertex v e).val ≠ q :=
      fun h ↦ hne ((incidentEdge_otherVertex v e).symm.trans (h ▸ rfl))
    exact Fin.ext ((glueIncidenceBond_child_val hvq γ δ hwq).trans
      (glueIncidenceBond_child_val hvq γ' δ hwq).symm)

private lemma core_restrictSubtreeBond_ext {v q : V} (hvq : T.Adj v q)
    (N : TreeTensor T ext n rank R) (α_e : Fin (rank ⟨s(v, q), hvq⟩))
    (α_sub : (e : sideEdges T v q) → Fin (rank e.val)) (i_sub : (u : sideExt T ext v q) →
        Fin (n u.val))
    (u : sideExt T ext v q) :
    N.core u.val.val (restrictSideNodePhys ext n u.val.val u.property i_sub)
      (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex u.val.val e)))
        (restrictSubtreeBond hvq α_e α_sub u.property (otherVertex u.val.val e))) =
    N.extCore u.val (i_sub u) (restrictSubtreeBond hvq α_e α_sub u.property) := by
  rw [TreeTensor.core_def, dite_eq_left u.val.property, restrictSideNodePhys_of_mem ext n
      u.property u.val.property,
    Equiv.apply_symm_apply]
  congr 1; funext w
  have hw : otherVertex u.val.val ((incidenceEquivNeighbor u.val.val).symm w) = w :=
    (incidenceEquivNeighbor u.val.val).apply_symm_apply w
  exact Fin.ext (congrArg (fun x ↦ (restrictSubtreeBond hvq α_e α_sub u.property x).val) hw)

private lemma core_restrictSubtreeBond_int {v q : V} (hvq : T.Adj v q)
    (N : TreeTensor T ext n rank R) (α_e : Fin (rank ⟨s(v, q), hvq⟩))
    (α_sub : (e : sideEdges T v q) → Fin (rank e.val)) (i_sub : (u : sideExt T ext v q) →
        Fin (n u.val))
    (u : sideInt T ext v q) :
    N.core u.val.val (restrictSideNodePhys ext n u.val.val u.property i_sub)
      (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex u.val.val e)))
        (restrictSubtreeBond hvq α_e α_sub u.property (otherVertex u.val.val e))) =
    N.intCore u.val (restrictSubtreeBond hvq α_e α_sub u.property) := by
  rw [TreeTensor.core_def, dite_eq_right u.val.property]
  congr 1; funext w
  have hw : otherVertex u.val.val ((incidenceEquivNeighbor u.val.val).symm w) = w :=
    (incidenceEquivNeighbor u.val.val).apply_symm_apply w
  exact Fin.ext (congrArg (fun x ↦ (restrictSubtreeBond hvq α_e α_sub u.property x).val) hw)

/-- Unified vertex-core expansion of `TreeTensor.subtreeEval`. -/
theorem TreeTensor.subtreeEval_eq_sum_prod_core [CommSemiring R] (N : TreeTensor T ext n rank R)
    {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (i_sub : (u : sideExt T ext v q) → Fin (n u.val)) :
    N.subtreeEval v q hvq γ i_sub =
      ∑ α_sub : (e : sideEdges T v q) → Fin (rank e.val), ∏ w : T.edgeSide v q,
        N.core w.val (restrictSideNodePhys ext n w.val w.property i_sub) (fun e ↦
          Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w.val e)))
            (restrictSubtreeBond hvq γ α_sub w.property (otherVertex w.val e))) := by
  rw [TreeTensor.subtreeEval_def]; refine Finset.sum_congr rfl fun α_sub _ ↦ ?_
  let eSide : T.edgeSide v q ≃ sideExt T ext v q ⊕ sideInt T ext v q :=
    { toFun := fun w ↦ if hw : w.val ∈ ext then .inl ⟨⟨w.val, hw⟩, w.property⟩ else .inr ⟨⟨w.val,
        hw⟩, w.property⟩
      invFun := fun | .inl u => ⟨u.val.val, u.property⟩ | .inr u => ⟨u.val.val, u.property⟩
      left_inv := fun w ↦ by by_cases hw : w.val ∈ ext <;> simp [hw]
      right_inv := fun | .inl u => by simp [u.val.property] | .inr u => by simp [u.val.property] }
  symm
  rw [← eSide.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun u _ ↦ core_restrictSubtreeBond_ext hvq N γ α_sub i_sub u
  · exact Finset.prod_congr rfl fun u _ ↦ core_restrictSubtreeBond_int hvq N γ α_sub i_sub u

/-- `TreeTensor.subtreeEval` depends only on the cores of `N` on `T.edgeSide v q`. -/
theorem TreeTensor.subtreeEval_eq_of_core_eqOn [CommSemiring R] {N₁ N₂ : TreeTensor T ext n rank R}
    {v q : V} (hvq : T.Adj v q) (hcore : ∀ w ∈ T.edgeSide v q, N₁.core w = N₂.core w)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (i_sub : (u : sideExt T ext v q) → Fin (n u.val)) :
    N₁.subtreeEval v q hvq γ i_sub = N₂.subtreeEval v q hvq γ i_sub := by
  rw [N₁.subtreeEval_eq_sum_prod_core hvq γ i_sub, N₂.subtreeEval_eq_sum_prod_core hvq γ i_sub]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun w _ ↦ by rw [hcore w.val
      w.property]

private noncomputable def piSplitSumEquiv {A B₁ B₂ : Type*} {r : A → ℕ} (E : A ≃ B₁ ⊕ B₂) :
    ((a : A) → Fin (r a)) ≃
      ((b : B₁) → Fin (r (E.symm (.inl b)))) × ((b : B₂) → Fin (r (E.symm (.inr b)))) where
  toFun α := (fun b ↦ α (E.symm (.inl b)), fun b ↦ α (E.symm (.inr b)))
  invFun p a := match h : E a with
    | .inl b => Fin.cast (congrArg r (E.symm_apply_eq.mpr h.symm)) (p.1 b)
    | .inr b => Fin.cast (congrArg r (E.symm_apply_eq.mpr h.symm)) (p.2 b)
  left_inv α := funext fun a ↦ by
    apply Fin.ext; dsimp only; split <;> rename_i h <;>
      exact congrArg (fun x : A ↦ (α x).val) (E.symm_apply_eq.mpr h.symm)
  right_inv p := Prod.ext
    (funext fun b ↦ by
      apply Fin.ext; dsimp only; split <;> rename_i h
      · cases (E.apply_symm_apply (.inl b)).symm.trans h; rfl
      · exact (Sum.inl_ne_inr ((E.apply_symm_apply (.inl b)).symm.trans h)).elim)
    (funext fun b ↦ by
      apply Fin.ext; dsimp only; split <;> rename_i h
      · exact (Sum.inr_ne_inl ((E.apply_symm_apply (.inr b)).symm.trans h)).elim
      · cases (E.apply_symm_apply (.inr b)).symm.trans h; rfl)

private def piSigmaEquiv {I : Type*} {C : I → Type*} {r : (Σ i, C i) → ℕ} :
    ((p : Σ i, C i) → Fin (r p)) ≃ ((i : I) → (c : C i) → Fin (r ⟨i, c⟩)) where
  toFun f i c := f ⟨i, c⟩; invFun g p := g p.1 p.2; left_inv _ := rfl; right_inv _ := rfl

private lemma edgeSide_eq_insert_biUnion [DecidableRel T.Adj] (hT : T.IsTree) {q v : V}
    (hqv : T.Adj q v) :
    T.edgeSide v q = insert v (((T.neighborFinset v).erase q).biUnion fun u ↦ T.edgeSide u v) := by
  classical
  ext w; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  constructor
  · intro hw; by_cases hwv : w = v
    · exact Or.inl hwv
    · obtain ⟨u, hu, -⟩ := existsUnique_child_edgeSide_of_ne hT hqv hw hwv
      exact Or.inr ⟨u.val, ⟨u.property.2, u.property.1⟩, hu⟩
  · rintro (hwv | ⟨u, ⟨huq, hvu⟩, hwu⟩)
    · rw [hwv]; exact T.self_mem_edgeSide v q
    · exact edgeSide_subset_of_adj hT hqv hvu huq hwu

omit [DecidableEq V] in
private lemma pairwiseDisjoint_edgeSide (hT : T.IsTree) (v : V) (s : Finset V)
    (hs : ∀ u ∈ s, T.Adj v u) :
    Set.PairwiseDisjoint (s : Set V) fun u ↦ T.edgeSide u v := fun u₁ hu₁ u₂ hu₂ hne ↦
  disjoint_edgeSide_neighbor_of_ne hT (v₁ := ⟨u₁, hs u₁ hu₁⟩) (v₂ := ⟨u₂, hs u₂ hu₂⟩)
    fun h ↦ hne (congrArg Subtype.val h)

private lemma restrictSubtreeBond_cast_bridge {v q w : V} (hvq : T.Adj v q)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (α : (e : sideEdges T v q) → Fin (rank e.val))
    (hw : w ∈ T.edgeSide v q) {e : T.incidenceSet w} (he : e.val = s(v, q)) :
    (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w e) :
        (⟨s(w, (otherVertex w e).val), (otherVertex w e).property⟩ : T.edgeSet) =
            ⟨e.val, e.property.1⟩))
      (restrictSubtreeBond hvq γ α hw (otherVertex w e))).val = γ.val := by
  rw [Fin.val_cast, restrictSubtreeBond_of_eq hvq γ α hw _
    ((incidentEdge_otherVertex w e).trans he), Fin.val_cast]

private lemma restrictSubtreeBond_cast_mem {v q w : V} (hvq : T.Adj v q)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (α : (e : sideEdges T v q) → Fin (rank e.val))
    (hw : w ∈ T.edgeSide v q) {e : T.incidenceSet w}
    (hm : (⟨e.val, e.property.1⟩ : T.edgeSet) ∈ sideEdges T v q)
    (hne : s(w, (otherVertex w e).val) ≠ s(v, q)) :
    (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w e) :
        (⟨s(w, (otherVertex w e).val), (otherVertex w e).property⟩ : T.edgeSet) =
            ⟨e.val, e.property.1⟩))
      (restrictSubtreeBond hvq γ α hw (otherVertex w e))).val =
    (α ⟨⟨e.val, e.property.1⟩, hm⟩).val := by
  rw [Fin.val_cast, restrictSubtreeBond_of_ne hvq γ α hw _ hne]
  exact congrArg (fun x : sideEdges T v q ↦ (α x).val)
    (Subtype.ext (Subtype.ext (incidentEdge_otherVertex w e)))

variable [DecidableRel T.Adj]

/-- Canonical transport of boundary bond `γ` at a degree-1 leaf `v` (adjacent to `q`) to any
incident edge `e : T.incidenceSet v`. -/
def leafIncidenceBond {v q : V} (hvq : T.Adj v q) (hdeg : T.degree v = 1)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (e : T.incidenceSet v) : Fin (rank ⟨e.val, e.property.1⟩) :=
  have he : e.val = s(v, q) := (incidentEdge_otherVertex v e).symm.trans
    (((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).unique
      (otherVertex v e).property hvq) ▸ rfl)
  Fin.cast (congrArg rank (Subtype.ext he.symm)) γ

@[simp, grind =] theorem leafIncidenceBond_val {v q : V} (hvq : T.Adj v q) (hdeg : T.degree v = 1)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (e : T.incidenceSet v) :
    (leafIncidenceBond hvq hdeg γ e).val = γ.val := rfl

/-- **Recursive Subtree Branch Contraction**: `N.subtreeEval v q hvq γ i_sub` decomposes at `v`
into summing `N.core v` (with `glueIncidenceBond`) times the product of child `subtreeEval`s over
`u ∈ T.neighborSet v \ {q}`. -/
theorem TreeTensor.subtreeEval_eq_sum_prod [CommSemiring R] (N : TreeTensor T ext n rank R)
    (hT : T.IsTree) {v q : V} (hvq : T.Adj v q) (γ : Fin (rank ⟨s(v, q), hvq⟩))
    (i_sub : (u : sideExt T ext v q) → Fin (n u.val)) :
    N.subtreeEval v q hvq γ i_sub =
      ∑ δ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
          Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩),
        N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
          (glueIncidenceBond hvq γ δ) *
          ∏ u : {u : V // u ∈ T.neighborSet v \ {q}},
            N.subtreeEval u.val v ((T.mem_neighborSet v u.val).mp u.property.1).symm (δ u)
              (fun w ↦ i_sub ⟨w.val, edgeSide_subset_of_adj hT hvq.symm u.property.1 u.property.2
                  w.property⟩) := by
  classical
  let Child := {u : V // u ∈ T.neighborSet v \ {q}}
  let eInc : Child ≃ {e : T.incidenceSet v // e.val ≠ s(q, v)} :=
    ⟨fun u ↦ ⟨(incidenceEquivNeighbor v).symm ⟨u.val, u.property.1⟩,
        fun h ↦ u.property.2 (Sym2.congr_right.mp (h.trans Sym2.eq_swap))⟩,
     fun e ↦ ⟨(otherVertex v e.val).val, (otherVertex v e.val).property, fun h ↦ e.property
        ((incidentEdge_otherVertex v e.val).symm.trans (by
          rw [incidentEdge_val, Set.mem_singleton_iff.mp h]; exact Sym2.eq_swap))⟩,
     fun u ↦ Subtype.ext (congrArg (Subtype.val : T.neighborSet v → V)
       (otherVertex_incidentEdge v ⟨u.val, u.property.1⟩)),
     fun e ↦ Subtype.ext ((incidenceEquivNeighbor v).symm_apply_apply e.val)⟩
  let E := (sideEdgesSideEquiv hT hvq.symm).trans (Equiv.sumCongr eInc.symm (Equiv.refl _))
  let rChild : Child → ℕ :=
      fun u ↦ rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩
  let eδ : ((u : Child) → Fin (rank (E.symm (.inl u)).val)) ≃ ((u : Child) → Fin (rChild u)) :=
    Equiv.piCongrRight fun u ↦ finCongr (congrArg rank (Subtype.ext (by
      change (⟨s(v, u.val), u.property.1⟩ : T.edgeSet).val = s(u.val, v); exact Sym2.eq_swap)))
  let eqv := (piSplitSumEquiv (r := fun e : sideEdges T v q ↦ rank e.val) E).trans
    (Equiv.prodCongr eδ piSigmaEquiv)
  rw [N.subtreeEval_eq_sum_prod_core hvq γ i_sub, ← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hv_not : v ∉ ((T.neighborFinset v).erase q).biUnion fun u ↦ T.edgeSide u v := by
    simp only [Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    rintro ⟨u, ⟨_, hvu⟩, hv_mem⟩; exact notMem_edgeSide_of_adj hT hvu.symm hv_mem
  have hdisj := pairwiseDisjoint_edgeSide hT v ((T.neighborFinset v).erase q)
    fun u hu ↦ (SimpleGraph.mem_neighborFinset T v u).mp (Finset.mem_erase.mp hu).2
  have hprod_sum :
      (∑ αSub : (u : Child) → (e : sideEdges T u.val v) → Fin (rank e.val),
        ∏ u : Child, ∏ w : T.edgeSide u.val v,
          N.core w.val
            (restrictSideNodePhys ext n w.val w.property
              (fun x ↦ i_sub ⟨x.val, edgeSide_subset_of_adj hT hvq.symm u.property.1 u.property.2
                  x.property⟩))
            (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w.val e)))
              (restrictSubtreeBond u.property.1.symm (δ u) (αSub u) w.property
                  (otherVertex w.val e)))) =
      ∏ u : Child, N.subtreeEval u.val v ((T.mem_neighborSet v u.val).mp u.property.1).symm (δ u)
        (fun x ↦ i_sub ⟨x.val, edgeSide_subset_of_adj hT hvq.symm u.property.1 u.property.2
            x.property⟩) := by
    symm; simp_rw [TreeTensor.subtreeEval_eq_sum_prod_core]
    exact Fintype.prod_sum fun (u : Child) α_u ↦ ∏ w : T.edgeSide u.val v,
      N.core w.val
        (restrictSideNodePhys ext n w.val w.property
          (fun x ↦ i_sub ⟨x.val, edgeSide_subset_of_adj hT hvq.symm u.property.1 u.property.2
              x.property⟩))
        (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w.val e)))
          (restrictSubtreeBond u.property.1.symm (δ u) α_u w.property (otherVertex w.val e)))
  rw [← hprod_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun αSub _ ↦ ?_
  let α := eqv.symm (δ, αSub)
  have hspec := eqv.apply_symm_apply (δ, αSub)
  have hα_inl : ∀ u : Child, (α (E.symm (.inl u))).val = (δ u).val := fun u ↦
    congrArg Fin.val (congrFun (congrArg Prod.fst hspec) u)
  have hα_inr : ∀ u (e : sideEdges T u.val v), α (E.symm (.inr ⟨u, e⟩)) = αSub u e := fun u e ↦
    congrFun (congrFun (congrArg Prod.snd hspec) u) e
  let fNode (w : V) : R := if hw : w ∈ T.edgeSide v q then
      N.core w (restrictSideNodePhys ext n w hw i_sub)
        (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w e)))
          (restrictSubtreeBond hvq γ α hw (otherVertex w e)))
    else 1
  have hα_node :
      (∏ w : T.edgeSide v q, N.core w.val (restrictSideNodePhys ext n w.val w.property i_sub)
        (fun e ↦ Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex w.val e)))
          (restrictSubtreeBond hvq γ α w.property (otherVertex w.val e)))) =
      ∏ w ∈ T.edgeSide v q, fNode w := by
    rw [← Finset.prod_attach (T.edgeSide v q)]
    exact Finset.prod_congr rfl fun w _ ↦ by dsimp only [fNode]; rw [dite_eq_left w.property]
  rw [hα_node, edgeSide_eq_insert_biUnion hT hvq.symm, Finset.prod_insert hv_not,
    Finset.prod_biUnion hdisj]; congr 1
  · have hv_mem := T.self_mem_edgeSide v q
    dsimp only [fNode]; rw [dite_eq_left hv_mem]; congr 1; funext e
    by_cases heq : e.val = s(v, q)
    · exact Fin.ext ((restrictSubtreeBond_cast_bridge hvq γ α hv_mem heq).trans
        (glueIncidenceBond_bridge hvq γ δ heq).symm)
    · have hneq : e.val ≠ s(q, v) := by rwa [Sym2.eq_swap]
      have hm := mem_sideEdges_of_inc_ne hneq; let w := otherVertex v e
      have hwq : w.val ≠ q := fun h ↦ heq ((incidentEdge_otherVertex v e).symm.trans (h ▸ rfl))
      let u : Child := ⟨w.val, w.property, hwq⟩
      have heu : e.val = s(v, u.val) := (incidentEdge_otherVertex v e).symm
      have he_eq : (⟨⟨e.val, e.property.1⟩, hm⟩ : sideEdges T v q) = E.symm (.inl u) :=
        Subtype.ext (Subtype.ext heu)
      have hne_sv : s(v, (otherVertex v e).val) ≠ s(v, q) := by
        change (incidentEdge v (otherVertex v e)).val ≠ s(v, q)
        rw [incidentEdge_otherVertex]; exact heq
      have hαv : (α ⟨⟨e.val, e.property.1⟩, hm⟩).val = (δ u).val := by rw [he_eq, hα_inl u]
      exact Fin.ext ((restrictSubtreeBond_cast_mem hvq γ α hv_mem hm hne_sv ▸ hαv).trans
        (glueIncidenceBond_child hvq γ δ heu).symm)
  · let eSet : Child ≃ ((T.neighborFinset v).erase q) :=
      ⟨fun u ↦ ⟨u.val, Finset.mem_erase.mpr
          ⟨u.property.2, (SimpleGraph.mem_neighborFinset T v u.val).mpr u.property.1⟩⟩,
       fun u ↦ ⟨u.val, (SimpleGraph.mem_neighborFinset T v u.val).mp
           (Finset.mem_erase.mp u.property).2,
         (Finset.mem_erase.mp u.property).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Finset.prod_attach ((T.neighborFinset v).erase q)]
    refine (Finset.prod_equiv eSet (fun _ ↦ by simp) fun u _ ↦ ?_).symm
    have heSet : (eSet u).val = u.val := rfl
    rw [heSet, ← Finset.prod_attach (T.edgeSide u.val v)]; refine Finset.prod_congr rfl ?_
    intro w _; have hwu := w.property; have hwv :=
        edgeSide_subset_of_adj hT hvq.symm u.property.1 u.property.2 hwu
    dsimp only [fNode]; rw [dite_eq_left hwv]; congr 1
    · funext e
      have hne_vq : s(w.val, (otherVertex w.val e).val) ≠ s(v, q) := fun h ↦ by
        have hm : w.val ∈ s(v, q) := h ▸ Sym2.mem_mk_left w.val (otherVertex w.val e).val
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · exact notMem_edgeSide_of_adj hT u.property.1.symm ((congrArg
            (· ∈ T.edgeSide u.val v) h1).mp hwu)
        · exact notMem_edgeSide_of_adj hT hvq ((congrArg (· ∈ T.edgeSide v q) h2).mp hwv)
      by_cases hm_u : (⟨e.val, e.property.1⟩ : T.edgeSet) ∈ sideEdges T u.val v
      · have hm_v : (⟨e.val, e.property.1⟩ : T.edgeSet) ∈ sideEdges T v q :=
          sideEdges_subset_of_adj hT hvq.symm u.property.1 u.property.2 hm_u
        have hne_uv : s(w.val, (otherVertex w.val e).val) ≠ s(u.val, v) := fun h ↦ by
          have hm := h ▸ Sym2.mem_mk_right u.val v
          have hve : v ∈ e.val := (incidentEdge_otherVertex w.val e).symm ▸ hm
          exact notMem_edgeSide_of_adj hT u.property.1.symm (hm_u v hve)
        have he_eq : (⟨⟨e.val, e.property.1⟩, hm_v⟩ : sideEdges T v q) =
            E.symm (.inr ⟨u, ⟨⟨e.val, e.property.1⟩, hm_u⟩⟩) := Subtype.ext rfl
        exact Fin.ext ((restrictSubtreeBond_cast_mem u.property.1.symm (δ u) (αSub u)
            hwu hm_u hne_uv).trans
          ((congrArg Fin.val (hα_inr u ⟨⟨e.val, e.property.1⟩, hm_u⟩)).symm.trans
            ((congrArg (fun x : sideEdges T v q ↦ (α x).val) he_eq.symm).trans
              (restrictSubtreeBond_cast_mem hvq γ α hwv hm_v hne_vq).symm)))
      · have hbr := eq_bridge_of_notMem_sideEdges hwu e hm_u
        have hm_v : (⟨e.val, e.property.1⟩ : T.edgeSet) ∈ sideEdges T v q := fun z hz ↦ by
          rw [hbr] at hz; rcases Sym2.mem_iff.mp hz with hzu | hzv
          · exact hzu ▸ mem_edgeSide_of_adj_ne u.property.1 u.property.2
          · exact hzv ▸ T.self_mem_edgeSide v q
        have he_eq : (⟨⟨e.val, e.property.1⟩, hm_v⟩ : sideEdges T v q) = E.symm (.inl u) :=
          Subtype.ext (Subtype.ext (hbr.trans Sym2.eq_swap))
        exact Fin.ext ((restrictSubtreeBond_cast_bridge u.property.1.symm (δ u)
            (αSub u) hwu hbr).trans
          ((hα_inl u).symm.trans ((congrArg (fun x : sideEdges T v q ↦ (α x).val) he_eq.symm).trans
            (restrictSubtreeBond_cast_mem hvq γ α hwv hm_v hne_vq).symm)))

/-- Leaf base case of `TreeTensor.subtreeEval`: when `T.degree v = 1` and `hvq : T.Adj v q`,
`N.subtreeEval v q hvq γ i_sub` evaluates `N.core v` on `leafIncidenceBond`. -/
theorem TreeTensor.subtreeEval_of_degree_eq_one [CommSemiring R] (N : TreeTensor T ext n rank R)
    (hT : T.IsTree) {v q : V} (hvq : T.Adj v q) (hdeg : T.degree v = 1)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (i_sub : (u : sideExt T ext v q) → Fin (n u.val)) :
    N.subtreeEval v q hvq γ i_sub =
      N.core v (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) i_sub)
        (leafIncidenceBond hvq hdeg γ) := by
  rw [N.subtreeEval_eq_sum_prod hT hvq]
  have hempty : IsEmpty {u : V // u ∈ T.neighborSet v \ {q}} := ⟨fun ⟨u, hvu, huq⟩ ↦
    huq ((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).unique hvu hvq)⟩
  let δ₀ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      Fin (rank ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩) :=
    fun u ↦ (hempty.false u).elim
  rw [Finset.sum_eq_single δ₀ (fun δ _ hne ↦ (hne (funext fun u ↦ (hempty.false u).elim)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.prod_eq_one (fun u _ ↦ (hempty.false u).elim), mul_one]
  congr 1; funext e
  have he : e.val = s(v, q) := (incidentEdge_otherVertex v e).symm.trans
    (((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).unique
      (otherVertex v e).property hvq) ▸ rfl)
  exact Fin.ext ((glueIncidenceBond_bridge hvq γ δ₀ he).trans
    (by simp [leafIncidenceBond]))

private def neighborBondEquivIncidence' (q : V) (rank : T.edgeSet → ℕ) :
    ((v : T.neighborSet q) → Fin (rank ⟨s(q, v.val), v.property⟩)) ≃
      ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) where
  toFun δ e := Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e)))
    (δ (otherVertex q e))
  invFun θ v := θ ((incidenceEquivNeighbor q).symm v)
  left_inv δ := funext fun v ↦ Fin.ext
    (congrArg (fun x ↦ (δ x).val) ((incidenceEquivNeighbor q).apply_symm_apply v))
  right_inv θ := funext fun e ↦ Fin.ext
    (congrArg (fun x ↦ (θ x).val) ((incidenceEquivNeighbor q).symm_apply_apply e))

/-- Fundamental node contraction factorization around `q : V` indexed by `v : T.neighborSet q`. -/
theorem TreeTensor.eval_eq_sum_node_prod_subtreeEval_neighbor [CommSemiring R]
    (N : TreeTensor T ext n rank R) (hT : T.IsTree) (q : V) (i : (w : ext) → Fin (n w)) :
    N.eval i =
      ∑ β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩), N.nodeCoreEval q i β *
        ∏ v : T.neighborSet q,
          N.subtreeEval v.val q ((T.mem_neighborSet q v.val).mp v.property).symm
            (Fin.cast (congrArg rank (Subtype.ext Sym2.eq_swap))
              (β ((incidenceEquivNeighbor q).symm v)))
            (restrictSide (T := T) (Vext := ext) v.val q i) := by
  let eβ := neighborBondEquivIncidence' (T := T) q rank
  by_cases hq : q ∈ ext
  · rw [N.eval_eq_sum_extCore_prod_subtreeEval hT ⟨q, hq⟩ i, ← eβ.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcore : N.nodeCoreEval q i (eβ α) = N.extCore ⟨q, hq⟩ (i ⟨q, hq⟩) α := by
      simp only [TreeTensor.nodeCoreEval_apply, restrictNodePhys_of_mem hq,
        TreeTensor.core_def, hq, ↓reduceDIte, Equiv.apply_symm_apply]
      exact congrArg (N.extCore ⟨q, hq⟩ (i ⟨q, hq⟩)) (eβ.left_inv α)
    rw [hcore]; congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : eβ α ((incidenceEquivNeighbor q).symm v) = α v := congr_fun (eβ.left_inv α) v
    rw [hv]; rfl
  · rw [N.eval_eq_sum_intCore_prod_subtreeEval hT ⟨q, hq⟩ i, ← eβ.sum_comp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcore : N.nodeCoreEval q i (eβ α) = N.intCore ⟨q, hq⟩ α := by
      simp only [TreeTensor.nodeCoreEval_apply, restrictNodePhys_of_notMem hq,
        TreeTensor.core_def, hq, ↓reduceDIte]
      exact congrArg (N.intCore ⟨q, hq⟩) (eβ.left_inv α)
    rw [hcore]; congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : eβ α ((incidenceEquivNeighbor q).symm v) = α v := congr_fun (eβ.left_inv α) v
    rw [hv]; rfl

/-- Fundamental node contraction factorization around `q : V` indexed by `e : T.incidenceSet q`. -/
theorem TreeTensor.eval_eq_sum_node_prod_subtreeEval [CommSemiring R]
    (N : TreeTensor T ext n rank R) (hT : T.IsTree) (q : V) (i : (w : ext) → Fin (n w)) :
    N.eval i =
      ∑ β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩), N.nodeCoreEval q i β *
        ∏ e : T.incidenceSet q,
          N.subtreeEval (otherVertex q e).val q
            ((T.mem_neighborSet q (otherVertex q e).val).mp (otherVertex q e).property).symm
            (Fin.cast (congrArg rank (Subtype.ext
              (Sym2.eq_swap.trans (incidentEdge_otherVertex q e))).symm) (β e))
            (restrictSide (T := T) (Vext := ext) (otherVertex q e).val q i) := by
  rw [N.eval_eq_sum_node_prod_subtreeEval_neighbor hT q i]
  refine Finset.sum_congr rfl fun β _ ↦ congrArg (N.nodeCoreEval q i β * ·) ?_
  rw [← (incidenceEquivNeighbor q).prod_comp]; refine Finset.prod_congr rfl fun e _ ↦ ?_
  have he : (incidenceEquivNeighbor q).symm (otherVertex q e) = e :=
    (incidenceEquivNeighbor q).symm_apply_apply e
  congr 1; apply Fin.ext; rw [Fin.val_cast, Fin.val_cast]
  exact congrArg (fun x : T.incidenceSet q ↦ (β x).val) he

/-- **Rank-1 Cut Minor Identity**: if edge `⟨s(u, v), hadj⟩` has bond rank `1`, then every `2 × 2`
submatrix of the edge-cut unfolding `(T.edgeSide u v, T.edgeSide v u)` has zero determinant. -/
theorem TreeTensor.eval_mul_eval_eq_of_rank_eq_one [CommSemiring R]
    (N : TreeTensor T ext n rank R) (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (hr1 : rank ⟨s(u, v), hadj⟩ = 1) {i₀₀ i₀₁ i₁₀ i₁₁ : (w : ext) → Fin (n w)}
    (hu₀ : ∀ w : ext, w.val ∈ T.edgeSide u v → i₀₀ w = i₀₁ w)
    (hu₁ : ∀ w : ext, w.val ∈ T.edgeSide u v → i₁₀ w = i₁₁ w)
    (hv₀ : ∀ w : ext, w.val ∈ T.edgeSide v u → i₀₀ w = i₁₀ w)
    (hv₁ : ∀ w : ext, w.val ∈ T.edgeSide v u → i₀₁ w = i₁₁ w) :
    N.eval i₀₀ * N.eval i₁₁ = N.eval i₀₁ * N.eval i₁₀ := by
  have hsub : Subsingleton (Fin (rank ⟨s(u, v), hadj⟩)) := by rw [hr1]; infer_instance
  let γ₀ : Fin (rank ⟨s(u, v), hadj⟩) := ⟨0, hr1 ▸ Nat.zero_lt_one⟩
  have hsingle : ∀ i, N.eval i =
      N.subtreeEval u v hadj γ₀ (restrictSide (T := T) (Vext := ext) u v i) *
        N.subtreeEval v u hadj.symm (adjEdgeCast rank hadj γ₀)
          (restrictSide (T := T) (Vext := ext) v u i) :=
    fun i ↦ by rw [N.eval_eq_sum_subtreeEval hT hadj i, Fintype.sum_subsingleton _ γ₀]
  have hru₀ : restrictSide (T := T) (Vext := ext) u v i₀₀ =
      restrictSide (T := T) (Vext := ext) u v i₀₁ := funext fun w ↦ hu₀ w.val w.property
  have hru₁ : restrictSide (T := T) (Vext := ext) u v i₁₀ =
      restrictSide (T := T) (Vext := ext) u v i₁₁ := funext fun w ↦ hu₁ w.val w.property
  have hrv₀ : restrictSide (T := T) (Vext := ext) v u i₀₀ =
      restrictSide (T := T) (Vext := ext) v u i₁₀ := funext fun w ↦ hv₀ w.val w.property
  have hrv₁ : restrictSide (T := T) (Vext := ext) v u i₀₁ =
      restrictSide (T := T) (Vext := ext) v u i₁₁ := funext fun w ↦ hv₁ w.val w.property
  rw [hsingle i₀₀, hsingle i₁₁, hsingle i₀₁, hsingle i₁₀, hru₀, hru₁, hrv₀, hrv₁]; ring

end SubtreeContractionAndFactorizations

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma finTwo_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma pathTwo_edge_eq (e : (SimpleGraph.pathGraph 2).edgeSet) : e.val = s(0, 1) := by
  rcases e with ⟨e0, he0⟩; induction e0 using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he0
  fin_cases a <;> fin_cases b <;> first | exact Sym2.eq_swap | rfl | omega

/-- Membership of any `q : Fin 2` in edge `s(0, 1)`. -/
theorem pathTwo_mem_edge (q : Fin 2) : q ∈ (s(0, 1) : Sym2 (Fin 2)) := by fin_cases q <;> decide

/-- Explicit rank-2 `TreeTensor` on `SimpleGraph.pathGraph 2` representing the `2 × 2` identity
matrix. -/
noncomputable def pathTwoIdTTN :
    TreeTensor (SimpleGraph.pathGraph 2) Finset.univ (fun _ ↦ 2) (fun _ ↦ 2) ℝ :=
  TreeTensor.ofExtInt
    (fun q p β ↦
      if p = β ⟨s(0, 1), by simp [SimpleGraph.pathGraph_adj], pathTwo_mem_edge q.val⟩ then 1 else 0)
    (fun q ↦ (q.property (Finset.mem_univ q.val)).elim)

/-- Evaluation of `pathTwoIdTTN` equals the `2 × 2` identity Kronecker delta. -/
theorem eval_pathTwoIdTTN (i : (q : (Finset.univ : Finset (Fin 2))) → Fin 2) :
    pathTwoIdTTN.eval i =
      if i ⟨0, Finset.mem_univ _⟩ = i ⟨1, Finset.mem_univ _⟩ then 1 else 0 := by
  let e₀ : (SimpleGraph.pathGraph 2).edgeSet := ⟨s(0, 1), by simp [SimpleGraph.pathGraph_adj]⟩
  let eqv : ((e : (SimpleGraph.pathGraph 2).edgeSet) → Fin 2) ≃ Fin 2 :=
    ⟨fun α ↦ α e₀, fun γ _ ↦ γ,
      fun α ↦ funext fun e ↦ congrArg α (Subtype.ext (pathTwo_edge_eq e).symm), fun _ ↦ rfl⟩
  rw [pathTwoIdTTN.eval_eq_sum_prod_nodeFactor, ← eqv.symm.sum_comp]
  have hterm : ∀ γ : Fin 2, (∏ q : Fin 2, pathTwoIdTTN.nodeFactor q i (eqv.symm γ)) =
      (if i ⟨0, Finset.mem_univ _⟩ = γ then (1 : ℝ) else 0) *
        (if i ⟨1, Finset.mem_univ _⟩ = γ then 1 else 0) := fun γ ↦ by
    rw [Fin.prod_univ_two]; simp [pathTwoIdTTN, eqv]
  simp_rw [hterm, Fin.sum_univ_two]
  rcases finTwo_eq_zero_or_one (i ⟨0, Finset.mem_univ _⟩) with h0 | h0 <;>
    rcases finTwo_eq_zero_or_one (i ⟨1, Finset.mem_univ _⟩) with h1 | h1 <;> simp [h0, h1]

/-- Rank-1 negative separation witness on `SimpleGraph.pathGraph 2`. -/
theorem not_exists_rank_one_pathGraph_two_identity :
    ¬ ∃ M : TreeTensor (SimpleGraph.pathGraph 2) Finset.univ (fun _ ↦ 2) (fun _ ↦ 1) ℝ,
      M.eval = pathTwoIdTTN.eval := by
  rintro ⟨M, hM⟩
  have htree : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  let i₀₀ : (q : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 0
  let i₁₁ : (q : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun _ ↦ 1
  let i₀₁ : (q : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun q ↦ if q.val = 0 then 0 else 1
  let i₁₀ : (q : (Finset.univ : Finset (Fin 2))) → Fin 2 := fun q ↦ if q.val = 0 then 1 else 0
  have hu : ∀ (f g : (q : (Finset.univ : Finset (Fin 2))) → Fin 2),
      f ⟨0, Finset.mem_univ _⟩ = g ⟨0, Finset.mem_univ _⟩ →
      ∀ w, w.val ∈ (SimpleGraph.pathGraph 2).edgeSide 0 1 → f w = g w := fun f g hfg w hw ↦ by
    have hw0 : w.val = 0 := (finTwo_eq_zero_or_one w.val).resolve_right
      (fun h ↦ notMem_edgeSide_of_adj htree hadj (h ▸ hw))
    exact (congrArg f (Subtype.ext hw0)).trans (hfg.trans (congrArg g (Subtype.ext hw0)).symm)
  have hv : ∀ (f g : (q : (Finset.univ : Finset (Fin 2))) → Fin 2),
      f ⟨1, Finset.mem_univ _⟩ = g ⟨1, Finset.mem_univ _⟩ →
      ∀ w, w.val ∈ (SimpleGraph.pathGraph 2).edgeSide 1 0 → f w = g w := fun f g hfg w hw ↦ by
    have hw1 : w.val = 1 := (finTwo_eq_zero_or_one w.val).resolve_left
      (fun h ↦ notMem_edgeSide_of_adj htree hadj.symm (h ▸ hw))
    exact (congrArg f (Subtype.ext hw1)).trans (hfg.trans (congrArg g (Subtype.ext hw1)).symm)
  have hminor := M.eval_mul_eval_eq_of_rank_eq_one htree hadj rfl
    (hu i₀₀ i₀₁ rfl) (hu i₁₀ i₁₁ rfl) (hv i₀₀ i₁₀ rfl) (hv i₀₁ i₁₁ rfl)
  rw [hM, eval_pathTwoIdTTN, eval_pathTwoIdTTN, eval_pathTwoIdTTN, eval_pathTwoIdTTN] at hminor
  simp [i₀₀, i₁₁, i₀₁, i₁₀] at hminor

/-- Explicit external leaf set `{some 0, some 1, some 2}` of `SimpleGraph.clawGraph 3`. -/
def clawThreeExt : Finset (Option (Fin 3)) := {some 0, some 1, some 2}

theorem clawThreeExt_eq_leaves : clawThreeExt = (SimpleGraph.clawGraph 3).leaves := by decide

/-- External core for `clawThreeWitness`. -/
noncomputable def clawThreeExtCore (q : clawThreeExt) (p : Fin 2)
    (β : (e : (SimpleGraph.clawGraph 3).incidenceSet q.val) → Fin 2) : ℝ :=
  match hq : q.val with
  | none => False.elim (by have h := q.property; simp [clawThreeExt, hq] at h)
  | some k => if p = β ⟨s(none, some k), SimpleGraph.clawGraph_adj.mpr
      ⟨(Option.some_ne_none k).symm, Or.inl rfl⟩, hq ▸ Sym2.mem_mk_right none (some k)⟩
    then 2 else 1

/-- Internal core for `clawThreeWitness`. -/
noncomputable def clawThreeIntCore (q : {v : Option (Fin 3) // v ∉ clawThreeExt})
    (β : (e : (SimpleGraph.clawGraph 3).incidenceSet q.val) → Fin 2) : ℝ :=
  match hq : q.val with
  | some k => False.elim (q.property (by fin_cases k <;> simp [clawThreeExt, hq]))
  | none =>
    let mk (k : Fin 3) : (SimpleGraph.clawGraph 3).incidenceSet q.val :=
      ⟨s(none, some k), SimpleGraph.clawGraph_adj.mpr
        ⟨(Option.some_ne_none k).symm, Or.inl rfl⟩, hq ▸ Sym2.mem_mk_left none (some k)⟩
    if β (mk 0) = β (mk 1) ∧ β (mk 1) = β (mk 2) then 2 else 1

/-- Strictly positive rank-2 `TreeTensor` witness on `SimpleGraph.clawGraph 3` with external leaves
`clawThreeExt` (`= (SimpleGraph.clawGraph 3).leaves`) and internal hub `none`. -/
noncomputable def clawThreeWitness :
    TreeTensor (SimpleGraph.clawGraph 3) clawThreeExt (fun _ ↦ 2) (fun _ ↦ 2) ℝ :=
  TreeTensor.ofExtInt clawThreeExtCore clawThreeIntCore

/-- Strict positivity of `clawThreeWitness.eval`. -/
theorem eval_clawThreeWitness_pos (i : (q : clawThreeExt) → Fin 2) :
    0 < clawThreeWitness.eval i := by
  refine clawThreeWitness.eval_pos (fun q p β ↦ ?_) (fun _ ↦ by decide) i
  by_cases hq : q ∈ clawThreeExt
  · rw [clawThreeWitness, TreeTensor.core_ofExtInt_of_mem _ _ hq]
    dsimp only [clawThreeExtCore]; split
    · exfalso; simp [clawThreeExt] at hq
    · split_ifs <;> norm_num
  · rw [clawThreeWitness, TreeTensor.core_ofExtInt_of_notMem _ _ hq]
    dsimp only [clawThreeIntCore]; split
    · rename_i k; exfalso; apply hq; fin_cases k <;> simp [clawThreeExt]
    · split_ifs <;> norm_num

/-- Adjacency witnesses on `SimpleGraph.quartetTree`. -/
theorem quartetTree_adj_01 : SimpleGraph.quartetTree.Adj 0 1 := by decide

theorem quartetTree_adj_02 : SimpleGraph.quartetTree.Adj 0 2 := by decide

theorem quartetTree_adj_03 : SimpleGraph.quartetTree.Adj 0 3 := by decide

theorem quartetTree_adj_14 : SimpleGraph.quartetTree.Adj 1 4 := by decide

theorem quartetTree_adj_15 : SimpleGraph.quartetTree.Adj 1 5 := by decide

/-- Explicit external leaf set `{2, 3, 4, 5}` of `SimpleGraph.quartetTree`. -/
def quartetExt : Finset (Fin 6) := {2, 3, 4, 5}

theorem quartetExt_eq_leaves : quartetExt = SimpleGraph.quartetTree.leaves := by decide

/-- External core for `quartetWitness`. -/
noncomputable def quartetExtCore (q : quartetExt) (p : Fin 2)
    (β : (e : SimpleGraph.quartetTree.incidenceSet q.val) → Fin 2) : ℝ :=
  if h2 : q.val = 2 then
    if p = β (h2 ▸ ⟨s(0, 2), quartetTree_adj_02, Sym2.mem_mk_right 0 2⟩) then 2 else 1
  else if h4 : q.val = 4 then
    if p = β (h4 ▸ ⟨s(1, 4), quartetTree_adj_14, Sym2.mem_mk_right 1 4⟩) then 2 else 1
  else 1

/-- Internal core for `quartetWitness`. -/
noncomputable def quartetIntCore (q : {v : Fin 6 // v ∉ quartetExt})
    (β : (e : SimpleGraph.quartetTree.incidenceSet q.val) → Fin 2) : ℝ :=
  if h0 : q.val = 0 then
    if β (h0 ▸ ⟨s(0, 1), quartetTree_adj_01, Sym2.mem_mk_left 0 1⟩) =
        β (h0 ▸ ⟨s(0, 2), quartetTree_adj_02, Sym2.mem_mk_left 0 2⟩) then 2 else 1
  else if h1 : q.val = 1 then
    if β (h1 ▸ ⟨s(0, 1), quartetTree_adj_01, Sym2.mem_mk_right 0 1⟩) =
        β (h1 ▸ ⟨s(1, 4), quartetTree_adj_14, Sym2.mem_mk_left 1 4⟩) then 2 else 1
  else 1

/-- Explicit strictly positive rank-2 `TreeTensor` on `SimpleGraph.quartetTree` with external leaves
`quartetExt` (`= quartetTree.leaves`) and internal edge `s(0, 1)` of bond rank `2`. -/
noncomputable def quartetWitness :
    TreeTensor SimpleGraph.quartetTree quartetExt (fun _ ↦ 2) (fun _ ↦ 2) ℝ :=
  TreeTensor.ofExtInt quartetExtCore quartetIntCore

/-- Every entry of `quartetWitness.eval` is strictly positive (`> 0`). -/
theorem eval_quartetWitness_pos (i : (q : quartetExt) → Fin 2) : 0 < quartetWitness.eval i := by
  refine quartetWitness.eval_pos (fun q p β ↦ ?_) (fun _ ↦ by decide) i
  by_cases hq : q ∈ quartetExt
  · rw [quartetWitness, TreeTensor.core_ofExtInt_of_mem _ _ hq]
    dsimp only [quartetExtCore]; split_ifs <;> norm_num
  · rw [quartetWitness, TreeTensor.core_ofExtInt_of_notMem _ _ hq]
    dsimp only [quartetIntCore]; split_ifs <;> norm_num

private lemma quartetTree_edgeSide_01_mem (w : Fin 6) :
    w ∈ SimpleGraph.quartetTree.edgeSide 0 1 ↔ w = 0 ∨ w = 2 ∨ w = 3 := by
  have ht := SimpleGraph.isTree_quartetTree; have h01 := quartetTree_adj_01
  rw [mem_edgeSide_iff_mem_splitSide ht h01]; fin_cases w
  · simp [ht.self_mem_splitSide 0 1]
  · simp [ht.notMem_splitSide_of_adj h01]
  · simp [ht.mem_splitSide_of_adj_ne h01 quartetTree_adj_02 (by decide)]
  · simp [ht.mem_splitSide_of_adj_ne h01 quartetTree_adj_03 (by decide)]
  · simp [Set.disjoint_left.mp (ht.disjoint_splitSide h01).symm
      (ht.mem_splitSide_of_adj_ne h01.symm quartetTree_adj_14 (by decide))]
  · simp [Set.disjoint_left.mp (ht.disjoint_splitSide h01).symm
      (ht.mem_splitSide_of_adj_ne h01.symm quartetTree_adj_15 (by decide))]

private lemma quartetTree_edgeSide_10_mem (w : Fin 6) :
    w ∈ SimpleGraph.quartetTree.edgeSide 1 0 ↔ w = 1 ∨ w = 4 ∨ w = 5 := by
  rw [mem_edgeSide_swap_iff_notMem SimpleGraph.isTree_quartetTree quartetTree_adj_01,
    quartetTree_edgeSide_01_mem]
  fin_cases w <;> decide

private lemma quartetWitness_subtreeEval_hub (i : (q : quartetExt) → Fin 2)
    {v q l₁ l₂ : Fin 6} (hvq : SimpleGraph.quartetTree.Adj v q)
    (hl₁ : SimpleGraph.quartetTree.Adj v l₁) (hl₂ : SimpleGraph.quartetTree.Adj v l₂)
    (hl₁_leaf : l₁ ∈ quartetExt) (hl₂_leaf : l₂ ∈ quartetExt) (hne : l₁ ≠ l₂) (hl₁q : l₁ ≠ q)
    (hl₂q : l₂ ≠ q) (hv_not : v ∉ quartetExt) (hl₁_deg : SimpleGraph.quartetTree.degree l₁ = 1)
    (hl₂_deg : SimpleGraph.quartetTree.degree l₂ = 1) (hl₂_ne : l₂ ≠ 2 ∧ l₂ ≠ 4)
    (hnb : ∀ u, SimpleGraph.quartetTree.Adj v u → u ≠ q → u = l₁ ∨ u = l₂)
    (hv_01 : (v = 0 ∧ q = 1 ∧ l₁ = 2) ∨ (v = 1 ∧ q = 0 ∧ l₁ = 4)) (γ : Fin 2) :
    quartetWitness.subtreeEval v q hvq γ (restrictSide (Vext := quartetExt) v q i) =
      if i ⟨l₁, hl₁_leaf⟩ = γ then 10 else 8 := by
  have htree := SimpleGraph.isTree_quartetTree; rw [quartetWitness.subtreeEval_eq_sum_prod htree]
  let u₁ : {u : Fin 6 // u ∈ SimpleGraph.quartetTree.neighborSet v \ {q}} := ⟨l₁, hl₁, hl₁q⟩
  let u₂ : {u : Fin 6 // u ∈ SimpleGraph.quartetTree.neighborSet v \ {q}} := ⟨l₂, hl₂, hl₂q⟩
  have hne12 : u₁ ≠ u₂ := fun h ↦ hne (congrArg Subtype.val h)
  let eqv : ((u : {u : Fin 6 // u ∈ SimpleGraph.quartetTree.neighborSet v \ {q}}) → Fin 2) ≃
      Fin 2 × Fin 2 :=
    ⟨fun δ ↦ (δ u₁, δ u₂), fun p u ↦ if u.val = l₁ then p.1 else p.2,
     fun δ ↦ funext fun ⟨u, hu⟩ ↦ by rcases hnb u hu.1 hu.2 with rfl | rfl <;>
       simp [u₁, u₂, hne.symm], fun ⟨a, b⟩ ↦ by simp [u₁, u₂, hne.symm]⟩
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  have hc₁ : ∀ a : Fin 2, quartetWitness.subtreeEval l₁ v hl₁.symm a
        (fun w ↦ i w.val) = if i ⟨l₁, hl₁_leaf⟩ = a then 2 else 1 := fun a ↦ by
    rw [quartetWitness.subtreeEval_of_degree_eq_one htree hl₁.symm hl₁_deg a,
      restrictSideNodePhys_of_mem _ _ (SimpleGraph.self_mem_edgeSide _ l₁ v) hl₁_leaf,
      quartetWitness, TreeTensor.core_ofExtInt_of_mem _ _ hl₁_leaf, Equiv.apply_symm_apply]
    rcases hv_01 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [quartetExtCore, Fin.ext_iff]
  have hc₂ : ∀ b : Fin 2, quartetWitness.subtreeEval l₂ v hl₂.symm b
        (fun w ↦ i w.val) = 1 := fun b ↦ by
    rw [quartetWitness.subtreeEval_of_degree_eq_one htree hl₂.symm hl₂_deg b,
      restrictSideNodePhys_of_mem _ _ (SimpleGraph.self_mem_edgeSide _ l₂ v) hl₂_leaf,
      quartetWitness, TreeTensor.core_ofExtInt_of_mem _ _ hl₂_leaf]
    simp [quartetExtCore, hl₂_ne.1, hl₂_ne.2]
  have hprod_eq : ∀ a b : Fin 2,
      (∏ u : {u : Fin 6 // u ∈ SimpleGraph.quartetTree.neighborSet v \ {q}},
        quartetWitness.subtreeEval u.val v u.property.1.symm (eqv.symm (a, b) u)
          (fun w ↦ restrictSide (Vext := quartetExt) v q i
            ⟨w.val, edgeSide_subset_of_adj htree hvq.symm u.property.1 u.property.2 w.property⟩)) =
      if i ⟨l₁, hl₁_leaf⟩ = a then (2 : ℝ) else 1 := fun a b ↦ by
    have huniv :
        (Finset.univ : Finset {u : Fin 6 // u ∈ SimpleGraph.quartetTree.neighborSet v \ {q}}) =
          {u₁, u₂} := by
      ext ⟨u, hu⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hnb u hu.1 hu.2 with rfl | rfl <;> simp [u₁, u₂]
    rw [huniv, Finset.prod_pair hne12]
    have h1 : eqv.symm (a, b) u₁ = a := by simp [eqv, u₁]
    have h2 : eqv.symm (a, b) u₂ = b := by simp [eqv, u₂, hne.symm]
    change quartetWitness.subtreeEval l₁ v hl₁.symm (eqv.symm (a, b) u₁) (fun w ↦ i w.val) *
        quartetWitness.subtreeEval l₂ v hl₂.symm (eqv.symm (a, b) u₂) (fun w ↦ i w.val) = _
    rw [h1, h2, hc₁ a, hc₂ b, mul_one]
  have hnode : ∀ a b : Fin 2, quartetWitness.core v
        (restrictSideNodePhys (T := SimpleGraph.quartetTree) quartetExt (fun _ ↦ 2) v
          (SimpleGraph.self_mem_edgeSide _ v q)
          (restrictSide (T := SimpleGraph.quartetTree) (Vext := quartetExt) v q i))
        (glueIncidenceBond (rank := fun _ ↦ 2) hvq γ (eqv.symm (a, b))) =
      if γ = a then (2 : ℝ) else 1 := fun a b ↦ by
    rw [restrictSideNodePhys_of_notMem (T := SimpleGraph.quartetTree) _ _ _ hv_not,
      quartetWitness, TreeTensor.core_ofExtInt_of_notMem _ _ hv_not]
    rcases hv_01 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hbr := glueIncidenceBond_bridge (rank := fun _ ↦ 2) hvq γ (eqv.symm (a, b))
        (e := ⟨s(0, 1), quartetTree_adj_01, Sym2.mem_mk_left 0 1⟩) rfl
      have hch := glueIncidenceBond_child (rank := fun _ ↦ 2) hvq γ (eqv.symm (a, b))
        (u := u₁) (e := ⟨s(0, 2), hl₁, Sym2.mem_mk_left 0 2⟩) rfl
      have h2v : eqv.symm (a, b) u₁ = a := by simp [eqv, u₁]
      rw [h2v] at hch; dsimp only [quartetIntCore]; simp [Fin.ext_iff, hbr, hch]
    · have hbr := glueIncidenceBond_bridge (rank := fun _ ↦ 2) hvq γ (eqv.symm (a, b))
        (e := ⟨s(0, 1), quartetTree_adj_01, Sym2.mem_mk_right 0 1⟩) Sym2.eq_swap
      have hch := glueIncidenceBond_child (rank := fun _ ↦ 2) hvq γ (eqv.symm (a, b))
        (u := u₁) (e := ⟨s(1, 4), hl₁, Sym2.mem_mk_left 1 4⟩) rfl
      have h4v : eqv.symm (a, b) u₁ = a := by simp [eqv, u₁]
      rw [h4v] at hch; dsimp only [quartetIntCore]; simp [Fin.ext_iff, hbr, hch]
  simp_rw [hprod_eq, hnode, Fin.sum_univ_two]
  rcases finTwo_eq_zero_or_one γ with rfl | rfl <;>
    rcases finTwo_eq_zero_or_one (i ⟨l₁, hl₁_leaf⟩) with hlv | hlv <;> simp [hlv] <;> norm_num

/-- Exact evaluation of `quartetWitness` in terms of leaves `2` and `4`. -/
theorem eval_quartetWitness (i : (q : quartetExt) → Fin 2) :
    quartetWitness.eval i = if i ⟨2, by decide⟩ = i ⟨4, by decide⟩ then 164 else 160 := by
  have h2_leaf : (2 : Fin 6) ∈ quartetExt := by decide
  have h3_leaf : (3 : Fin 6) ∈ quartetExt := by decide
  have h4_leaf : (4 : Fin 6) ∈ quartetExt := by decide
  have h5_leaf : (5 : Fin 6) ∈ quartetExt := by decide
  have hleft : ∀ γ : Fin 2,
      quartetWitness.subtreeEval 0 1 quartetTree_adj_01 γ (restrictSide 0 1 i) =
      if i ⟨2, h2_leaf⟩ = γ then 10 else 8 :=
    quartetWitness_subtreeEval_hub i quartetTree_adj_01 quartetTree_adj_02 quartetTree_adj_03
      h2_leaf h3_leaf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun u hu hne ↦ by fin_cases u <;> simp_all [SimpleGraph.quartetTree_def])
      (Or.inl ⟨rfl, rfl, rfl⟩)
  have hright : ∀ γ : Fin 2,
      quartetWitness.subtreeEval 1 0 quartetTree_adj_01.symm γ (restrictSide 1 0 i) =
      if i ⟨4, h4_leaf⟩ = γ then 10 else 8 :=
    quartetWitness_subtreeEval_hub i quartetTree_adj_01.symm quartetTree_adj_14 quartetTree_adj_15
      h4_leaf h5_leaf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun u hu hne ↦ by fin_cases u <;> simp_all [SimpleGraph.quartetTree_def])
      (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [quartetWitness.eval_eq_sum_subtreeEval SimpleGraph.isTree_quartetTree quartetTree_adj_01 i]
  have hcast : ∀ γ : Fin 2, adjEdgeCast (T := SimpleGraph.quartetTree) (fun _ ↦ 2)
      quartetTree_adj_01 γ = γ := fun _ ↦ rfl
  simp_rw [hcast, hleft, hright, Fin.sum_univ_two]
  rcases finTwo_eq_zero_or_one (i ⟨2, h2_leaf⟩) with h2v | h2v <;>
    rcases finTwo_eq_zero_or_one (i ⟨4, h4_leaf⟩) with h4v | h4v <;> simp [h2v, h4v] <;> norm_num

/-- **Quartet-Tree Rank Separation Witness**: no `TreeTensor` on `SimpleGraph.quartetTree` with
internal edge `s(0, 1)` of bond rank `1` can evaluate to `quartetWitness.eval`. -/
theorem not_exists_rank_one_quartetWitness :
    ¬ ∃ (rankM : SimpleGraph.quartetTree.edgeSet → ℕ)
        (M : TreeTensor SimpleGraph.quartetTree quartetExt (fun _ ↦ 2) rankM ℝ),
      rankM ⟨s(0, 1), quartetTree_adj_01⟩ = 1 ∧ M.eval = quartetWitness.eval := by
  rintro ⟨rankM, M, hr1, hM⟩; have htree := SimpleGraph.isTree_quartetTree
  let i₀₀ : (w : quartetExt) → Fin 2 := fun _ ↦ 0
  let i₁₁ : (w : quartetExt) → Fin 2 := fun w ↦ if w.val = 2 ∨ w.val = 4 then 1 else 0
  let i₀₁ : (w : quartetExt) → Fin 2 := fun w ↦ if w.val = 4 then 1 else 0
  let i₁₀ : (w : quartetExt) → Fin 2 := fun w ↦ if w.val = 2 then 1 else 0
  have hu₀ : ∀ w : quartetExt, w.val ∈ SimpleGraph.quartetTree.edgeSide 0 1 → i₀₀ w = i₀₁ w :=
    fun w hw ↦ by rw [quartetTree_edgeSide_01_mem] at hw; rcases hw with h | h | h <;>
      simp [i₀₀, i₀₁, h]
  have hu₁ : ∀ w : quartetExt, w.val ∈ SimpleGraph.quartetTree.edgeSide 0 1 → i₁₀ w = i₁₁ w :=
    fun w hw ↦ by rw [quartetTree_edgeSide_01_mem] at hw; rcases hw with h | h | h <;>
      simp [i₁₀, i₁₁, h]
  have hv₀ : ∀ w : quartetExt, w.val ∈ SimpleGraph.quartetTree.edgeSide 1 0 → i₀₀ w = i₁₀ w :=
    fun w hw ↦ by rw [quartetTree_edgeSide_10_mem] at hw; rcases hw with h | h | h <;>
      simp [i₀₀, i₁₀, h]
  have hv₁ : ∀ w : quartetExt, w.val ∈ SimpleGraph.quartetTree.edgeSide 1 0 → i₀₁ w = i₁₁ w :=
    fun w hw ↦ by rw [quartetTree_edgeSide_10_mem] at hw; rcases hw with h | h | h <;>
      simp [i₀₁, i₁₁, h]
  have hminor := M.eval_mul_eval_eq_of_rank_eq_one htree quartetTree_adj_01 hr1 hu₀ hu₁ hv₀ hv₁
  rw [hM, eval_quartetWitness, eval_quartetWitness, eval_quartetWitness, eval_quartetWitness]
    at hminor; simp [i₀₀, i₁₁, i₀₁, i₁₀] at hminor; norm_num at hminor

end Witnesses

end TreeTensorNetwork

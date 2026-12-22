module

public import PaperLib.Combinatorics.SimpleGraph.WeightedStruction

/-!
# Simplicial Collapse and Simplicial Weight Transfer

Specializations of extended weighted struction to simplicial vertices in finite simple graphs:
simplicial vertex collapse when `v` dominates its neighborhood in weight, general and
subtraction-form simplicial weight transfer reductions for maximum-weight independent sets (MWIS),
and concrete witnesses on the $4$-vertex paw graph, proved under standard Lean axioms.

## Main declarations

- **Simplicial collapse & weight transfer**:
  `SimpleGraph.isIndepSet_neighborSet_eq_empty_or_singleton_of_isSimplicial`,
  `SimpleGraph.isEmpty_structionNode_of_isSimplicial`,
  `SimpleGraph.extendedStructionGraphSimplicialLeIso`,
  `SimpleGraph.maxIndepWeight_eq_deleteClosedNeighborhood_add_of_isSimplicial`,
  `SimpleGraph.extendedStructionGraphSimplicialIso`, `SimpleGraph.simplicialTransferWeight`,
  `SimpleGraph.simplicialSubWeight`,
  `SimpleGraph.extendedStructionWeight_comp_symm_extendedStructionGraphSimplicialIso`,
  `SimpleGraph.simplicialTransferReconstruct`, `SimpleGraph.simplicialSubReconstruct`,
  `SimpleGraph.maxIndepWeight_eq_deleteVertex_simplicialTransfer_add`,
  `SimpleGraph.isMaxWeightIndepSet_simplicialTransferReconstruct`,
  `SimpleGraph.maxIndepWeight_eq_deleteVertex_simplicialSub_add`,
  `SimpleGraph.isMaxWeightIndepSet_simplicialSubReconstruct`.
- **Witnesses**: `SimpleGraph.pawSimplicialGraph`, `SimpleGraph.pawWeight`,
  `SimpleGraph.isSimplicial_pawSimplicialGraph_zero`,
  `SimpleGraph.maxIndepWeight_deleteVertex_pawSimplicialGraph`,
  `SimpleGraph.maxIndepWeight_pawSimplicialGraph`,
  `SimpleGraph.not_isMaxWeightIndepSet_pawSimplicialGraph_with_zero`.

## References

* Ernestine Großmann, Kenneth Langedal, Christian Schulz, *Accelerating Reductions Using Graph
  Neural Networks and a New Concurrent Local Search for the Maximum Weight Independent Set
  Problem*, arXiv:2412.14198 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Simplicial Collapse and Simplicial Weight Transfer -/

section SimplicialCollapse

variable {V : Type*}

/-- Every independent finset contained in the neighborhood of a simplicial vertex `v` is either
empty or a singleton `{u}` for some neighbor `u` of `v`. -/
theorem isIndepSet_neighborSet_eq_empty_or_singleton_of_isSimplicial {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) {c : Finset V} (hsub : (c : Set V) ⊆ G.neighborSet v)
    (hind : G.IsIndepSet (c : Set V)) :
    c = ∅ ∨ ∃ u : V, G.Adj v u ∧ c = {u} := by
  by_cases hne : c.Nonempty
  · obtain ⟨u, hu⟩ := hne
    refine Or.inr ⟨u, hsub hu, ?_⟩
    ext w
    rw [Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hwu ↦ hwu ▸ hu⟩
    by_contra hne_wu
    have hadj := (isSimplicial_iff.mp hv) (hsub hu) (hsub hw) (Ne.symm hne_wu)
    exact hind hu hw (Ne.symm hne_wu) hadj
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- When `v` is simplicial with `0 ≤ ω v` and `ω u ≤ ω v` for every neighbor `u`, no struction
node exists at `v`. -/
theorem isEmpty_structionNode_of_isSimplicial {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hle : ∀ u, G.Adj v u → ω u ≤ ω v) :
    IsEmpty {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c} := by
  refine ⟨fun ⟨c, hsub, hind, hlt⟩ ↦ ?_⟩
  rcases isIndepSet_neighborSet_eq_empty_or_singleton_of_isSimplicial hv hsub hind with
      rfl | ⟨u, hadj, rfl⟩
  · rw [vertexSetWeight_empty] at hlt
    linarith
  · rw [vertexSetWeight_singleton] at hlt
    linarith [hle u hadj]

/-- When `v` is simplicial with `0 ≤ ω v` and `ω u ≤ ω v` for every neighbor `u`,
`G.extendedStructionGraph ω v` is isomorphic to `G.deleteClosedNeighborhood v`. -/
@[simps!]
def extendedStructionGraphSimplicialLeIso {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hle : ∀ u, G.Adj v u → ω u ≤ ω v) :
    G.extendedStructionGraph ω v ≃g G.deleteClosedNeighborhood v where
  toEquiv :=
    { toFun
        | .residual x => x
        | .node c => (isEmpty_structionNode_of_isSimplicial hv hωv hle).elim c
      invFun x := .residual x
      left_inv
        | .residual _ => rfl
        | .node c => (isEmpty_structionNode_of_isSimplicial hv hωv hle).elim c
      right_inv _ := rfl }
  map_rel_iff' {a b} := by
    rcases a with x | c
    · rcases b with y | c
      · simp
      · exact (isEmpty_structionNode_of_isSimplicial hv hωv hle).elim c
    · exact (isEmpty_structionNode_of_isSimplicial hv hωv hle).elim c

/-- **Simplicial vertex removal** via extended weighted struction: if `v` is simplicial with
`0 ≤ ω v` and `ω u ≤ ω v` for all `u ∈ N(v)`, then `α_ω(G) = α_ω(G - N[v]) + ω(v)`. -/
theorem maxIndepWeight_eq_deleteClosedNeighborhood_add_of_isSimplicial [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [Fintype {x : V // x ∉ G.closedNeighborSet v}]
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hle : ∀ u, G.Adj v u → ω u ≤ ω v) :
    G.maxIndepWeight ω = (G.deleteClosedNeighborhood v).maxIndepWeight (ω ∘ Subtype.val) + ω v := by
  have heq := (extendedStructionGraphSimplicialLeIso hv hωv hle).symm.maxIndepWeight_eq
    (extendedStructionWeight ω v)
  have hwt : extendedStructionWeight ω v ∘
      (extendedStructionGraphSimplicialLeIso hv hωv hle).symm = ω ∘ Subtype.val := by
    ext x
    simp
  rw [maxIndepWeight_eq_extendedStructionGraph_add G ω v, heq, hwt]

lemma structionNode_singleton_of_isSimplicial {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) :
    ∃ u : V, G.Adj v u ∧ c.val = {u} := by
  rcases isIndepSet_neighborSet_eq_empty_or_singleton_of_isSimplicial hv c.property.1
      c.property.2.1 with hemp | hex
  · have hlt := c.property.2.2
    rw [hemp, vertexSetWeight_empty] at hlt
    linarith
  · exact hex

/-- When `v` is simplicial with `0 ≤ ω v` and `ω v < ω u` for every neighbor `u`,
`G.extendedStructionGraph ω v` is isomorphic to `G.deleteVertex v`. -/
noncomputable def extendedStructionGraphSimplicialIso {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hlt : ∀ u, G.Adj v u → ω v < ω u) :
    G.extendedStructionGraph ω v ≃g G.deleteVertex v := by
  classical
  let pick (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) : {u : V // u ≠ v} :=
    let h := structionNode_singleton_of_isSimplicial hv hωv c
    ⟨h.choose, (G.ne_of_adj h.choose_spec.1).symm⟩
  have hpick_spec (c) : G.Adj v (pick c).val ∧ c.val = {(pick c).val} :=
    (structionNode_singleton_of_isSimplicial hv hωv c).choose_spec
  let mkNode (y : {y : V // y ≠ v}) (hy : G.Adj v y.val) :
      {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
        ω v < vertexSetWeight ω c} :=
    ⟨{y.val}, fun u hu ↦ by
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu
        rw [hu]
        exact hy,
      by simp [IsIndepSet], by simpa using hlt y.val hy⟩
  refine
    { toEquiv :=
        { toFun := fun
            | .residual x =>
              ⟨x.val, fun h ↦ x.property ((G.mem_closedNeighborSet v x.val).mpr (Or.inl h))⟩
            | .node c => pick c
          invFun := fun y ↦
            if hy : G.Adj v y.val then .node (mkNode y hy)
            else .residual ⟨y.val, fun h ↦
              ((G.mem_closedNeighborSet v y.val).mp h).elim y.property hy⟩
          left_inv := fun a ↦ by
            cases a with
            | residual x =>
              have hnot : ¬ G.Adj v x.val := fun hadj ↦
                x.property ((G.mem_closedNeighborSet v x.val).mpr (Or.inr hadj))
              simp [hnot]
            | node c =>
              have hadj : G.Adj v (pick c).val := (hpick_spec c).1
              have hceq : mkNode (pick c) hadj = c := Subtype.ext (hpick_spec c).2.symm
              simp [hadj, hceq]
          right_inv := fun y ↦ by
            by_cases hy : G.Adj v y.val
            · simp only [hy, ↓reduceDIte]
              apply Subtype.ext
              have hc : (mkNode y hy).val = {(pick (mkNode y hy)).val} :=
                (hpick_spec (mkNode y hy)).2
              rw [Finset.singleton_inj] at hc
              exact hc.symm
            · simp [hy] }
      map_rel_iff' := fun {a b} ↦ by
        rcases a with x | c₁ <;> rcases b with y | c₂
        · simp
        · obtain ⟨hadj, hc₂⟩ := hpick_spec c₂
          simp [hc₂, adj_comm]
        · obtain ⟨hadj, hc₁⟩ := hpick_spec c₁
          simp [hc₁, adj_comm]
        · obtain ⟨hadj₁, hc₁⟩ := hpick_spec c₁
          obtain ⟨hadj₂, hc₂⟩ := hpick_spec c₂
          simp only [Equiv.coe_fn_mk, extendedStructionGraph_adj_node_node, deleteVertex_adj]
          constructor
          · intro hadj heq
            subst heq
            exact G.loopless.irrefl _ hadj
          · intro hne
            have hu_ne : (pick c₁).val ≠ (pick c₂).val := fun heq ↦
              hne (Subtype.ext (by rw [hc₁, hc₂, heq]))
            exact (isSimplicial_iff.mp hv) hadj₁ hadj₂ hu_ne }

end SimplicialCollapse

section SimplicialWeightTransfer

variable {V : Type*}

/-- Transferred vertex weight on `G.deleteVertex v` for Simplicial Weight Transfer: neighbors `u`
of `v` receive `max 0 (ω u - ω v)`, while non-neighbors retain `ω u`. -/
noncomputable def simplicialTransferWeight (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x : {y : V // y ≠ v}) : ℝ := by
  classical
  exact if G.Adj v x.val then max 0 (ω x.val - ω v) else ω x.val

lemma simplicialTransferWeight_def (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x : {y : V // y ≠ v}) :
    G.simplicialTransferWeight ω v x =
      @ite ℝ (G.Adj v x.val) (Classical.propDecidable _) (max 0 (ω x.val - ω v)) (ω x.val) :=
  rfl

@[simp]
lemma simplicialTransferWeight_of_adj (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    {x : {y : V // y ≠ v}} (hx : G.Adj v x.val) :
    G.simplicialTransferWeight ω v x = max 0 (ω x.val - ω v) := by
  classical
  simp [simplicialTransferWeight, hx]

@[simp]
lemma simplicialTransferWeight_of_not_adj (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    {x : {y : V // y ≠ v}} (hx : ¬ G.Adj v x.val) :
    G.simplicialTransferWeight ω v x = ω x.val := by
  classical
  simp [simplicialTransferWeight, hx]

/-- Simplified transferred vertex weight `ω u - ω v` on `G.deleteVertex v` for neighbors `u` of `v`
(used when `ω v ≤ ω u` for all `u ∈ N(v)`). -/
noncomputable def simplicialSubWeight (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x : {y : V // y ≠ v}) : ℝ := by
  classical
  exact if G.Adj v x.val then ω x.val - ω v else ω x.val

lemma simplicialSubWeight_def (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x : {y : V // y ≠ v}) :
    G.simplicialSubWeight ω v x =
      @ite ℝ (G.Adj v x.val) (Classical.propDecidable _) (ω x.val - ω v) (ω x.val) :=
  rfl

@[simp]
lemma simplicialSubWeight_of_adj (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    {x : {y : V // y ≠ v}} (hx : G.Adj v x.val) :
    G.simplicialSubWeight ω v x = ω x.val - ω v := by
  classical
  simp [simplicialSubWeight, hx]

@[simp]
lemma simplicialSubWeight_of_not_adj (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    {x : {y : V // y ≠ v}} (hx : ¬ G.Adj v x.val) :
    G.simplicialSubWeight ω v x = ω x.val := by
  classical
  simp [simplicialSubWeight, hx]

lemma simplicialTransferWeight_eq_simplicialSubWeight {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hle : ∀ u, G.Adj v u → ω v ≤ ω u) :
    G.simplicialTransferWeight ω v = G.simplicialSubWeight ω v := by
  ext x
  by_cases hx : G.Adj v x.val
  · simp [hx, max_eq_right (sub_nonneg.mpr (hle x.val hx))]
  · simp [hx]

/-- Pulling back `extendedStructionWeight ω v` along `extendedStructionGraphSimplicialIso` yields
`G.simplicialSubWeight ω v`. -/
theorem extendedStructionWeight_comp_symm_extendedStructionGraphSimplicialIso
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hlt : ∀ u, G.Adj v u → ω v < ω u) :
    extendedStructionWeight ω v ∘ (G.extendedStructionGraphSimplicialIso hv hωv hlt).symm =
      G.simplicialSubWeight ω v := by
  classical
  ext x
  dsimp only [Function.comp_apply]
  by_cases hx : G.Adj v x.val
  · let c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
        ω v < vertexSetWeight ω c} :=
      ⟨{x.val}, fun u hu ↦ by
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu
          rw [hu]
          exact hx,
        by simp [IsIndepSet], by simpa using hlt x.val hx⟩
    have hsymm : (G.extendedStructionGraphSimplicialIso hv hωv hlt).symm x = .node c := by
      rw [RelIso.symm_apply_eq]
      dsimp only [extendedStructionGraphSimplicialIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      obtain ⟨_, hc⟩ := (structionNode_singleton_of_isSimplicial hv hωv c).choose_spec
      apply Subtype.ext
      dsimp only [c] at hc
      rw [Finset.singleton_inj] at hc
      exact hc
    rw [hsymm, extendedStructionWeight_node, vertexSetWeight_singleton,
      G.simplicialSubWeight_of_adj ω v hx]
  · let x₀ : {y : V // y ∉ G.closedNeighborSet v} :=
      ⟨x.val, fun h ↦ ((G.mem_closedNeighborSet v x.val).mp h).elim x.property hx⟩
    have hsymm : (G.extendedStructionGraphSimplicialIso hv hωv hlt).symm x = .residual x₀ := by
      rw [RelIso.symm_apply_eq]
      rfl
    rw [hsymm, extendedStructionWeight_residual, G.simplicialSubWeight_of_not_adj ω v hx]

/-- Reconstructs an independent set of `G` from an independent set `I'` of `G.deleteVertex v`
under general Simplicial Weight Transfer (`simplicialTransferWeight`). -/
noncomputable def simplicialTransferReconstruct (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (I' : Finset {y : V // y ≠ v}) : Finset V := by
  classical
  exact if ∃ x ∈ I', G.Adj v x.val ∧ ω v < ω x.val then
    I'.map ⟨Subtype.val, Subtype.val_injective⟩
  else
    insert v ((I'.filter fun x ↦ ¬ G.Adj v x.val).map ⟨Subtype.val, Subtype.val_injective⟩)

lemma simplicialTransferReconstruct_of_exists (G : SimpleGraph V) (ω : V → ℝ)
    (v : V) {I' : Finset {y : V // y ≠ v}} (h : ∃ x ∈ I', G.Adj v x.val ∧ ω v < ω x.val) :
    G.simplicialTransferReconstruct ω v I' = I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext u
  simp [simplicialTransferReconstruct, h]

lemma mem_simplicialTransferReconstruct_of_not_exists (G : SimpleGraph V) (ω : V → ℝ)
    (v : V) {I' : Finset {y : V // y ≠ v}} (h : ¬ ∃ x ∈ I', G.Adj v x.val ∧ ω v < ω x.val)
    (u : V) :
    u ∈ G.simplicialTransferReconstruct ω v I' ↔
      u = v ∨ ∃ x ∈ I', ¬ G.Adj v x.val ∧ x.val = u := by
  classical
  simp [simplicialTransferReconstruct, h]

private lemma isIndepSet_deleteVertex_unique_neighbor {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v}))
    {x y : {y : V // y ≠ v}} (hx : x ∈ I') (hy : y ∈ I')
    (hx_adj : G.Adj v x.val) (hy_adj : G.Adj v y.val) : x = y := by
  by_contra hne
  have hxy : x.val ≠ y.val := fun heq ↦ hne (Subtype.ext heq)
  exact hI' hx hy hne ((G.deleteVertex_adj v x y).mpr ((isSimplicial_iff.mp hv) hx_adj hy_adj hxy))

private lemma isIndepSet_map_deleteVertex {G : SimpleGraph V} {v : V}
    {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v})) :
    G.IsIndepSet ((I'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  rw [Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
  exact hI' ha hb (fun heq ↦ hab (congrArg Subtype.val heq)) ((G.deleteVertex_adj v a b).mpr hadj)

private lemma vertexWeight_deleteVertex_erase_eq {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    [DecidableEq {y : V // y ≠ v}] (hv : G.IsSimplicial v) {ω' : {y : V // y ≠ v} → ℝ}
    (hω' : ∀ y, ¬ G.Adj v y.val → ω' y = ω y.val) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v}))
    {x : {y : V // y ≠ v}} (hx : x ∈ I') (hx_adj : G.Adj v x.val) :
    vertexSetWeight ω' (I'.erase x) = vertexSetWeight (ω ∘ Subtype.val) (I'.erase x) := by
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hynot : ¬ G.Adj v y.val := fun hy_adj ↦
    Finset.ne_of_mem_erase hy
      (isIndepSet_deleteVertex_unique_neighbor hv hI' (Finset.mem_of_mem_erase hy) hx
        hy_adj hx_adj)
  exact hω' y hynot

private lemma simplicialTransferReconstruct_isIndepSet {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v})) :
    G.IsIndepSet (G.simplicialTransferReconstruct ω v I' : Set V) := by
  classical
  by_cases h : ∃ x ∈ I', G.Adj v x.val ∧ ω v < ω x.val
  · rw [simplicialTransferReconstruct_of_exists G ω v h]
    exact isIndepSet_map_deleteVertex hI'
  · intro a ha b hb hab hadj
    rw [Finset.mem_coe, mem_simplicialTransferReconstruct_of_not_exists G ω v h] at ha hb
    rcases ha with rfl | ⟨x, hxI, hxnot, rfl⟩ <;> rcases hb with rfl | ⟨y, hyI, hynot, rfl⟩
    · exact hab rfl
    · exact hynot hadj
    · exact hxnot hadj.symm
    · exact hI' hxI hyI (fun heq ↦ hab (congrArg Subtype.val heq))
        ((G.deleteVertex_adj v x y).mpr hadj)

private lemma vertexWeight_simplicialTransferReconstruct {G : SimpleGraph V} (ω : V → ℝ) {v : V}
    (hv : G.IsSimplicial v) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v})) :
    vertexSetWeight ω (G.simplicialTransferReconstruct ω v I') =
      vertexSetWeight (G.simplicialTransferWeight ω v) I' + ω v := by
  classical
  by_cases h : ∃ x ∈ I', G.Adj v x.val ∧ ω v < ω x.val
  · obtain ⟨x, hxI, hx_adj, hx_lt⟩ := h
    rw [simplicialTransferReconstruct_of_exists G ω v ⟨x, hxI, hx_adj, hx_lt⟩, vertexSetWeight_map,
      show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {y : V // y ≠ v} ↪ V)) =
        ω ∘ Subtype.val from rfl,
      ← add_vertexSetWeight_erase (ω ∘ Subtype.val) hxI,
      ← add_vertexSetWeight_erase (G.simplicialTransferWeight ω v) hxI]
    have hrest := vertexWeight_deleteVertex_erase_eq hv
      (fun y hy ↦ G.simplicialTransferWeight_of_not_adj ω v hy) hI' hxI hx_adj
    have hx_wt : G.simplicialTransferWeight ω v x = ω x.val - ω v := by
      simp [hx_adj, max_eq_right (sub_pos.mpr hx_lt).le]
    dsimp [Function.comp]
    rw [hrest, hx_wt]
    ring
  · have hnot : ∀ x ∈ I', G.Adj v x.val → ω x.val ≤ ω v := by
      intro x hx hx_adj
      by_contra! hlt
      exact h ⟨x, hx, hx_adj, hlt⟩
    let I'₀ : Finset {y : V // y ≠ v} := I'.filter fun x ↦ ¬ G.Adj v x.val
    have hrec : G.simplicialTransferReconstruct ω v I' =
        insert v (I'₀.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext u
      rw [mem_simplicialTransferReconstruct_of_not_exists G ω v h]
      simp [I'₀]
    have hvnot : v ∉ I'₀.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hxval
      exact x.property hxval
    rw [hrec, vertexSetWeight_insert _ hvnot, vertexSetWeight_map,
      show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {y : V // y ≠ v} ↪ V)) =
        ω ∘ Subtype.val from rfl]
    have hsum0 : vertexSetWeight (G.simplicialTransferWeight ω v) I' =
        vertexSetWeight (ω ∘ Subtype.val) I'₀ := by
      have hsplit := Finset.sum_filter_add_sum_filter_not I' (fun x ↦ ¬ G.Adj v x.val)
        (G.simplicialTransferWeight ω v)
      have hpart1 : ∑ x ∈ I'₀, G.simplicialTransferWeight ω v x =
          vertexSetWeight (ω ∘ Subtype.val) I'₀ := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp [(Finset.mem_filter.mp hx).2]
      have hpart2 :
          ∑ x ∈ I'.filter (fun x ↦ ¬ ¬ G.Adj v x.val), G.simplicialTransferWeight ω v x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter, not_not] at hx
        simp [hx.2, max_eq_left (sub_nonpos.mpr (hnot x hx.1 hx.2))]
      rw [vertexSetWeight_def, ← hsplit, hpart1, hpart2, add_zero]
    rw [hsum0, add_comm]

/-- **Simplicial Weight Transfer** (general version): for any simplicial vertex `v` with
`0 ≤ ω v`, transferring weights via `simplicialTransferWeight` (`max 0 (ω u - ω v)` on neighbors
of `v`) gives `α_ω(G) = α_{ω'}(G - v) + ω(v)`. -/
theorem maxIndepWeight_eq_deleteVertex_simplicialTransfer_add [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) :
    G.maxIndepWeight ω =
      (G.deleteVertex v).maxIndepWeight (G.simplicialTransferWeight ω v) + ω v := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax⟩ := G.exists_isMaxWeightIndepSet ω
    rw [← hImax]
    by_cases hvI : v ∈ I
    · let S : Finset {y : V // y ≠ v} := Finset.univ.filter fun y ↦ y.val ∈ I
      have hSind : (G.deleteVertex v).IsIndepSet (S : Set {y : V // y ≠ v}) := by
        intro a ha b hb hab hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at ha hb
        exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
      have hmap : I.erase v = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext u
        simp only [Finset.mem_erase, ne_eq, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨huv, huI⟩ ↦ ⟨⟨u, huv⟩, huI, rfl⟩, fun ⟨y, hyI, hyu⟩ ↦
          ⟨hyu ▸ y.property, hyu ▸ hyI⟩⟩
      have hSwt : vertexSetWeight (G.simplicialTransferWeight ω v) S =
        vertexSetWeight ω (I.erase v) := by
        rw [hmap, vertexSetWeight_map]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
        have hnot : ¬ G.Adj v y.val := fun hadj ↦ hI.isIndepSet hvI hy (Ne.symm y.property) hadj
        simp [hnot]
      have hle := vertexSetWeight_le_maxIndepWeight hSind (ω := G.simplicialTransferWeight ω v)
      have hsum : vertexSetWeight ω (I.erase v) + ω v = vertexSetWeight ω I := by
        rw [add_comm]; exact add_vertexSetWeight_erase ω hvI
      linarith
    · let S : Finset {y : V // y ≠ v} := Finset.univ.filter fun y ↦ y.val ∈ I
      have hSind : (G.deleteVertex v).IsIndepSet (S : Set {y : V // y ≠ v}) := by
        intro a ha b hb hab hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at ha hb
        exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
      have hmap : I = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext u
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        exact ⟨fun huI ↦ ⟨⟨u, fun huv ↦ hvI (huv ▸ huI)⟩, huI, rfl⟩,
          fun ⟨y, hyI, hyu⟩ ↦ hyu ▸ hyI⟩
      have hle_sum : vertexSetWeight ω I ≤
        vertexSetWeight (G.simplicialTransferWeight ω v) S + ω v := by
        rw [hmap, vertexSetWeight_map,
          show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {y : V // y ≠ v} ↪ V)) =
            ω ∘ Subtype.val from rfl]
        by_cases hex : ∃ x ∈ S, G.Adj v x.val
        · obtain ⟨x, hxS, hx_adj⟩ := hex
          rw [← add_vertexSetWeight_erase (ω ∘ Subtype.val) hxS,
            ← add_vertexSetWeight_erase (G.simplicialTransferWeight ω v) hxS]
          have hrest := (vertexWeight_deleteVertex_erase_eq hv
            (fun y hy ↦ G.simplicialTransferWeight_of_not_adj ω v hy) hSind hxS hx_adj).symm
          have hx_le : ω x.val ≤ G.simplicialTransferWeight ω v x + ω v := by
            rw [G.simplicialTransferWeight_of_adj ω v hx_adj]
            linarith [le_max_right (0 : ℝ) (ω x.val - ω v)]
          dsimp [Function.comp] at hrest ⊢
          linarith
        · push Not at hex
          have heq : vertexSetWeight (ω ∘ Subtype.val) S =
              vertexSetWeight (G.simplicialTransferWeight ω v) S := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            simp [hex y hy]
          linarith
      have hle := vertexSetWeight_le_maxIndepWeight hSind (ω := G.simplicialTransferWeight ω v)
      linarith
  · obtain ⟨I', hI', hI'max⟩ :=
      (G.deleteVertex v).exists_isMaxWeightIndepSet (G.simplicialTransferWeight ω v)
    rw [← hI'max, ← vertexWeight_simplicialTransferReconstruct ω hv hI'.isIndepSet]
    exact vertexSetWeight_le_maxIndepWeight
      (simplicialTransferReconstruct_isIndepSet hI'.isIndepSet)

/-- Exact MWIS reconstruction for general Simplicial Weight Transfer
(`simplicialTransferWeight`). -/
theorem isMaxWeightIndepSet_simplicialTransferReconstruct [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v)
    {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (G.simplicialTransferWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (G.simplicialTransferReconstruct ω v I') ∧
      vertexSetWeight ω (G.simplicialTransferReconstruct ω v I') =
        vertexSetWeight (G.simplicialTransferWeight ω v) I' + ω v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hwt := vertexWeight_simplicialTransferReconstruct ω hv hI'.isIndepSet
  refine ⟨(G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq ω _).mpr
    ⟨simplicialTransferReconstruct_isIndepSet hI'.isIndepSet, ?_⟩, hwt⟩
  rw [hwt, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteVertex_simplicialTransfer_add hv hωv]

/-- Reconstructs an independent set of `G` from an independent set `I'` of `G.deleteVertex v`
when `ω v ≤ ω u` for all neighbors `u` of `v`. -/
noncomputable def simplicialSubReconstruct (G : SimpleGraph V) (v : V)
    (I' : Finset {y : V // y ≠ v}) : Finset V := by
  classical
  exact if ∃ x ∈ I', G.Adj v x.val then
    I'.map ⟨Subtype.val, Subtype.val_injective⟩
  else
    insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩)

lemma simplicialSubReconstruct_of_exists (G : SimpleGraph V) (v : V)
    {I' : Finset {y : V // y ≠ v}} (h : ∃ x ∈ I', G.Adj v x.val) :
    G.simplicialSubReconstruct v I' = I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext u
  simp [simplicialSubReconstruct, h]

lemma simplicialSubReconstruct_of_not_exists [DecidableEq V] (G : SimpleGraph V) (v : V)
    {I' : Finset {y : V // y ≠ v}} (h : ¬ ∃ x ∈ I', G.Adj v x.val) :
    G.simplicialSubReconstruct v I' =
      insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  ext u
  simp [simplicialSubReconstruct, h]

private lemma simplicialSubReconstruct_isIndepSet {G : SimpleGraph V} {v : V}
    {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v})) :
    G.IsIndepSet (G.simplicialSubReconstruct v I' : Set V) := by
  classical
  by_cases h : ∃ x ∈ I', G.Adj v x.val
  · rw [simplicialSubReconstruct_of_exists G v h]
    exact isIndepSet_map_deleteVertex hI'
  · rw [simplicialSubReconstruct_of_not_exists G v h, Finset.coe_insert, Finset.coe_map]
    intro a ha b hb hab hadj
    simp only [Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at ha hb
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    · exact hab rfl
    · exact h ⟨y, hy, hadj⟩
    · exact h ⟨x, hx, hadj.symm⟩
    · exact hI' hx hy (fun heq ↦ hab (congrArg Subtype.val heq))
        ((G.deleteVertex_adj v x y).mpr hadj)

private lemma vertexWeight_simplicialSubReconstruct {G : SimpleGraph V} (ω : V → ℝ) {v : V}
    (hv : G.IsSimplicial v) {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {y : V // y ≠ v})) :
    vertexSetWeight ω (G.simplicialSubReconstruct v I') =
      vertexSetWeight (G.simplicialSubWeight ω v) I' + ω v := by
  classical
  by_cases h : ∃ x ∈ I', G.Adj v x.val
  · obtain ⟨x, hxI, hx_adj⟩ := h
    rw [simplicialSubReconstruct_of_exists G v ⟨x, hxI, hx_adj⟩, vertexSetWeight_map,
      show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {y : V // y ≠ v} ↪ V)) =
        ω ∘ Subtype.val from rfl,
      ← add_vertexSetWeight_erase (ω ∘ Subtype.val) hxI,
      ← add_vertexSetWeight_erase (G.simplicialSubWeight ω v) hxI]
    have hrest := vertexWeight_deleteVertex_erase_eq hv
      (fun y hy ↦ G.simplicialSubWeight_of_not_adj ω v hy) hI' hxI hx_adj
    have hx_wt : G.simplicialSubWeight ω v x = ω x.val - ω v :=
      G.simplicialSubWeight_of_adj ω v hx_adj
    dsimp [Function.comp]
    rw [hrest, hx_wt]
    ring
  · have hvnot : v ∉ I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hxval
      exact x.property hxval
    rw [simplicialSubReconstruct_of_not_exists G v h, vertexSetWeight_insert _ hvnot,
      vertexSetWeight_map,
      show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {y : V // y ≠ v} ↪ V)) =
        ω ∘ Subtype.val from rfl]
    have heq : vertexSetWeight (ω ∘ Subtype.val) I' =
        vertexSetWeight (G.simplicialSubWeight ω v) I' := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hynot : ¬ G.Adj v y.val := fun hy_adj ↦ h ⟨y, hy, hy_adj⟩
      simp [hynot]
    rw [heq, add_comm]

/-- **Simplicial Weight Transfer**: if `v` is simplicial with `0 ≤ ω v` and `ω v ≤ ω u` for
every neighbor `u` of `v`, then `α_ω(G) = α_{ω'}(G - v) + ω(v)` where `ω'` subtracts `ω(v)` from
each neighbor of `v`. -/
theorem maxIndepWeight_eq_deleteVertex_simplicialSub_add [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hle : ∀ u, G.Adj v u → ω v ≤ ω u) :
    G.maxIndepWeight ω =
      (G.deleteVertex v).maxIndepWeight (G.simplicialSubWeight ω v) + ω v := by
  rw [← simplicialTransferWeight_eq_simplicialSubWeight hle]
  exact maxIndepWeight_eq_deleteVertex_simplicialTransfer_add hv hωv

/-- **Exact MWIS reconstruction** for Simplicial Weight Transfer when `ω v ≤ ω u` for all
neighbors `u` of `v`. -/
theorem isMaxWeightIndepSet_simplicialSubReconstruct [Finite V] {G : SimpleGraph V} {ω : V → ℝ}
    {v : V} (hv : G.IsSimplicial v) (hωv : 0 ≤ ω v) (hle : ∀ u, G.Adj v u → ω v ≤ ω u)
    {I' : Finset {y : V // y ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (G.simplicialSubWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (G.simplicialSubReconstruct v I') ∧
      vertexSetWeight ω (G.simplicialSubReconstruct v I') =
        vertexSetWeight (G.simplicialSubWeight ω v) I' + ω v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hwt := vertexWeight_simplicialSubReconstruct ω hv hI'.isIndepSet
  refine ⟨(G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq ω _).mpr
    ⟨simplicialSubReconstruct_isIndepSet hI'.isIndepSet, ?_⟩, hwt⟩
  rw [hwt, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteVertex_simplicialSub_add hv hωv hle]

end SimplicialWeightTransfer

/-! ### 2. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma isIndepSet_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hnadj : ¬ G.Adj a b) : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hxy rfl
  · exact hnadj hadj
  · exact hnadj hadj.symm
  · exact hxy rfl

/-- The $4$-vertex paw graph on `Fin 4` with triangle `{0, 1, 2}` and pendant edge `{1, 3}`,
making `0` a simplicial vertex of degree `2`. -/
def pawSimplicialGraph : SimpleGraph (Fin 4) where
  Adj x y := s(x, y) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4)))
  symm.symm x y h := by simpa [Sym2.eq_swap] using h
  loopless.irrefl x h := by fin_cases x <;> simp at h

@[simp]
lemma pawSimplicialGraph_adj (x y : Fin 4) :
    pawSimplicialGraph.Adj x y ↔
      s(x, y) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) :=
  Iff.rfl

/-- Decidability of adjacency in `pawSimplicialGraph`. -/
instance instDecidableRelPawSimplicialGraphAdj : DecidableRel pawSimplicialGraph.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (s(x, y) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4)))))

/-- Weight function `![2, 5, 3, 4]` on `pawSimplicialGraph`. -/
def pawWeight : Fin 4 → ℝ := ![2, 5, 3, 4]

/-- Vertex `0` is simplicial in `pawSimplicialGraph`. -/
theorem isSimplicial_pawSimplicialGraph_zero : pawSimplicialGraph.IsSimplicial 0 := by
  rw [isSimplicial_iff]
  intro x hx y hy hxy
  fin_cases x <;> fin_cases y <;> simp_all [mem_neighborSet]

/-- Exact evaluation of the Simplicial Weight Transfer instance on
`pawSimplicialGraph.deleteVertex 0` (`maxIndepWeight = 5`) for `pawWeight = ![2, 5, 3, 4]`. -/
theorem maxIndepWeight_deleteVertex_pawSimplicialGraph :
    (pawSimplicialGraph.deleteVertex 0).maxIndepWeight
      (pawSimplicialGraph.simplicialSubWeight pawWeight 0) = 5 := by
  classical
  let v1 : {y : Fin 4 // y ≠ 0} := ⟨1, by decide⟩
  let v2 : {y : Fin 4 // y ≠ 0} := ⟨2, by decide⟩
  let v3 : {y : Fin 4 // y ≠ 0} := ⟨3, by decide⟩
  have h1 : pawSimplicialGraph.simplicialSubWeight pawWeight 0 v1 = 3 := by
    rw [pawSimplicialGraph.simplicialSubWeight_of_adj pawWeight 0
      (show pawSimplicialGraph.Adj 0 1 by decide)]
    norm_num [v1, pawWeight]
  have h2 : pawSimplicialGraph.simplicialSubWeight pawWeight 0 v2 = 1 := by
    rw [pawSimplicialGraph.simplicialSubWeight_of_adj pawWeight 0
      (show pawSimplicialGraph.Adj 0 2 by decide)]
    norm_num [v2, pawWeight]
  have h3 : pawSimplicialGraph.simplicialSubWeight pawWeight 0 v3 = 4 := by
    rw [pawSimplicialGraph.simplicialSubWeight_of_not_adj pawWeight 0
      (show ¬ pawSimplicialGraph.Adj 0 3 by decide)]
    norm_num [v3, pawWeight]
  have hnonneg : ∀ y : {y : Fin 4 // y ≠ 0},
      0 ≤ pawSimplicialGraph.simplicialSubWeight pawWeight 0 y := by
    rintro ⟨y, hy⟩
    fin_cases y
    · exact absurd rfl hy
    · change 0 ≤ pawSimplicialGraph.simplicialSubWeight pawWeight 0 v1; linarith
    · change 0 ≤ pawSimplicialGraph.simplicialSubWeight pawWeight 0 v2; linarith
    · change 0 ≤ pawSimplicialGraph.simplicialSubWeight pawWeight 0 v3; linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨I', hI', hI'max⟩ :=
      (pawSimplicialGraph.deleteVertex 0).exists_isMaxWeightIndepSet
        (pawSimplicialGraph.simplicialSubWeight pawWeight 0)
    rw [← hI'max]
    by_cases hv1 : v1 ∈ I'
    · have hsub : I' ⊆ {v1} := fun y hy ↦ by
        rw [Finset.mem_singleton]
        by_contra hne
        rcases y with ⟨val, hval⟩
        fin_cases val
        · exact hval rfl
        · exact hne rfl
        · exact hI'.isIndepSet hv1 hy (Ne.symm hne) (show pawSimplicialGraph.Adj 1 2 by decide)
        · exact hI'.isIndepSet hv1 hy (Ne.symm hne) (show pawSimplicialGraph.Adj 1 3 by decide)
      have hle := vertexSetWeight_mono hnonneg hsub
      rw [vertexSetWeight_singleton, h1] at hle
      linarith
    · have hsub : I' ⊆ {v2, v3} := fun y hy ↦ by
        rcases y with ⟨val, hval⟩
        fin_cases val
        · exact absurd rfl hval
        · exact absurd hy hv1
        · simp [v2]
        · simp [v3]
      have hle := vertexSetWeight_mono hnonneg hsub
      have hdisj : v2 ≠ v3 := by decide
      rw [vertexSetWeight_insert _ (Finset.notMem_singleton.mpr hdisj), vertexSetWeight_singleton,
        h2, h3] at hle
      linarith
  · have hind := isIndepSet_pair (G := pawSimplicialGraph.deleteVertex 0)
      (a := v2) (b := v3) (by decide) (by decide)
    have hle := vertexSetWeight_le_maxIndepWeight hind
      (ω := pawSimplicialGraph.simplicialSubWeight pawWeight 0)
    have hdisj : v2 ≠ v3 := by decide
    rw [vertexSetWeight_insert _ (Finset.notMem_singleton.mpr hdisj), vertexSetWeight_singleton,
      h2, h3] at hle
    linarith

/-- Exact MWIS evaluation `α_ω(pawSimplicialGraph) = 7` via Simplicial Weight Transfer
(`maxIndepWeight_eq_deleteVertex_simplicialSub_add`). -/
theorem maxIndepWeight_pawSimplicialGraph : pawSimplicialGraph.maxIndepWeight pawWeight = 7 := by
  have hω0 : 0 ≤ pawWeight 0 := by norm_num [pawWeight]
  have hle : ∀ u, pawSimplicialGraph.Adj 0 u → pawWeight 0 ≤ pawWeight u := by
    intro u hu
    fin_cases u <;> simp_all [pawWeight] <;> norm_num
  rw [maxIndepWeight_eq_deleteVertex_simplicialSub_add isSimplicial_pawSimplicialGraph_zero hω0 hle,
    maxIndepWeight_deleteVertex_pawSimplicialGraph]
  norm_num [pawWeight]

/-- Negative witness for Simplicial Weight Transfer on `pawSimplicialGraph`: because
`pawWeight 0 = 2 < 3 = pawWeight 2` and `pawWeight 0 < 5 = pawWeight 1`, greedily including the
simplicial vertex `0` yields `{0, 3}` of weight `6 < 7`, which is not an MWIS. -/
theorem not_isMaxWeightIndepSet_pawSimplicialGraph_with_zero :
    ¬ pawSimplicialGraph.IsMaxWeightIndepSet pawWeight ({0, 3} : Finset (Fin 4)) := by
  intro h
  have hind := isIndepSet_pair (G := pawSimplicialGraph) (a := (2 : Fin 4)) (b := 3)
    (by decide) (by decide)
  have hle := h.maximum {2, 3} hind
  rw [vertexSetWeight_insert _ (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    vertexSetWeight_singleton,
    vertexSetWeight_insert _ (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    vertexSetWeight_singleton] at hle
  norm_num [pawWeight] at hle

end Witnesses

end SimpleGraph

module

public import PaperLib.Combinatorics.SimpleGraph.WeightedIndepSet

/-!
# Extended Weighted Struction

General combinatorics for the extended weighted struction transformation of a pivot vertex `v` and
its neighborhood independent sets strictly heavier than `v` for maximum-weight independent sets
(MWIS), proved under standard Lean axioms.

## Main declarations

- **Extended weighted struction**: `SimpleGraph.StructionVertex`, `SimpleGraph.structionNodes`,
  `SimpleGraph.structionVertexEquivSum`, `SimpleGraph.nonempty_of_mem_structionNodes`,
  `SimpleGraph.extendedStructionGraph`, `SimpleGraph.extendedStructionWeight`,
  `SimpleGraph.extendedStructionWeight_pos`, `SimpleGraph.structionResiduals`,
  `SimpleGraph.structionReconstruct`, `SimpleGraph.maxIndepWeight_eq_extendedStructionGraph_add`,
  `SimpleGraph.isMaxWeightIndepSet_structionReconstruct`.
- **Witnesses**: `SimpleGraph.clawThreeGraph`, `SimpleGraph.clawThreeWeight`,
  `SimpleGraph.c4StructionWeight`, `SimpleGraph.mem_structionNodes_clawThreeGraph`,
  `SimpleGraph.not_mem_structionNodes_clawThreeGraph_singleton`,
  `SimpleGraph.maxIndepWeight_extendedStructionGraph_clawThreeGraph`,
  `SimpleGraph.maxIndepWeight_clawThreeGraph`,
  `SimpleGraph.maxIndepWeight_extendedStructionGraph_cycleGraph_four`.

## References

* Ernestine Großmann, Kenneth Langedal, Christian Schulz, *Accelerating Reductions Using Graph
  Neural Networks and a New Concurrent Local Search for the Maximum Weight Independent Set
  Problem*, arXiv:2412.14198 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Extended Weighted Struction -/

section StructionDefinitions

variable {V : Type*}

/-- Vertices of the extended weighted struction graph `G.extendedStructionGraph ω v` at pivot `v`:
either a residual vertex `x ∉ G.closedNeighborSet v` or a candidate independent finset `c` inside
`G.neighborSet v` with `ω v < vertexSetWeight ω c`. -/
inductive StructionVertex (G : SimpleGraph V) (ω : V → ℝ) (v : V) : Type _
  | residual (x : {x : V // x ∉ G.closedNeighborSet v})
  | node (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c})

/-- Equivalence between `StructionVertex G ω v` and the explicit sum of residual vertices and
heavy neighborhood independent sets. -/
@[simps]
def structionVertexEquivSum (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    StructionVertex G ω v ≃
      {x : V // x ∉ G.closedNeighborSet v} ⊕
        {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
          ω v < vertexSetWeight ω c} where
  toFun
    | .residual x => Sum.inl x
    | .node c => Sum.inr c
  invFun
    | Sum.inl x => .residual x
    | Sum.inr c => .node c
  left_inv
    | .residual _ => rfl
    | .node _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- Decidable equality on `StructionVertex G ω v`. -/
instance instDecidableEqStructionVertex [DecidableEq V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    DecidableEq (StructionVertex G ω v)
  | .residual x, .residual y =>
    if h : x = y then isTrue (congrArg _ h) else isFalse fun heq ↦ h (by cases heq; rfl)
  | .residual _, .node _ => isFalse fun h ↦ by cases h
  | .node _, .residual _ => isFalse fun h ↦ by cases h
  | .node c₁, .node c₂ =>
    if h : c₁ = c₂ then isTrue (congrArg _ h) else isFalse fun heq ↦ h (by cases heq; rfl)

/-- Fintype instance on `StructionVertex G ω v` when `V` is finite. -/
noncomputable instance instFintypeStructionVertex [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (v : V) : Fintype (StructionVertex G ω v) := by
  classical
  exact Fintype.ofEquiv _ (structionVertexEquivSum G ω v).symm

/-- The finset of candidate independent sets `c` in `G.neighborSet v` strictly heavier than `v`. -/
noncomputable def structionNodes [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    Finset (Finset V) :=
  @Finset.filter (Finset V)
    (fun c ↦ (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c)
    (Classical.decPred _) Finset.univ

lemma structionNodes_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    G.structionNodes ω v =
      @Finset.filter (Finset V)
        (fun c ↦ (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
          ω v < vertexSetWeight ω c)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
lemma mem_structionNodes [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) (c : Finset V) :
    c ∈ G.structionNodes ω v ↔
      (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧ ω v < vertexSetWeight ω c := by
  simp [structionNodes_def]

/-- When `0 ≤ ω v`, every struction node `c ∈ G.structionNodes ω v` is nonempty. -/
theorem nonempty_of_mem_structionNodes [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hωv : 0 ≤ ω v) {c : Finset V} (hc : c ∈ G.structionNodes ω v) : c.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  rintro rfl
  have hlt := ((G.mem_structionNodes ω v ∅).mp hc).2.2
  rw [vertexSetWeight_empty] at hlt
  linarith

/-- The **extended weighted struction graph** of `G` at pivot `v` with vertex weights `ω`:
deletes `G.closedNeighborSet v`, adjoins a clique of vertices `.node c` for all independent sets
`c ⊆ G.neighborSet v` with `ω v < vertexSetWeight ω c`, and joins `.residual x` to `.node c` iff
`x` is adjacent to some vertex of `c`. -/
def extendedStructionGraph (G : SimpleGraph V) (ω : V → ℝ) (v : V) :
    SimpleGraph (StructionVertex G ω v) where
  Adj
    | .residual x, .residual y => G.Adj x.val y.val
    | .residual x, .node c => ∃ u ∈ c.val, G.Adj x.val u
    | .node c, .residual x => ∃ u ∈ c.val, G.Adj x.val u
    | .node c₁, .node c₂ => c₁ ≠ c₂
  symm.symm
    | .residual _, .residual _, h => h.symm
    | .residual _, .node _, h => h
    | .node _, .residual _, h => h
    | .node _, .node _, h => h.symm
  loopless.irrefl
    | .residual x, h => G.loopless.irrefl x.val h
    | .node _, h => h rfl

@[simp]
lemma extendedStructionGraph_adj_residual_residual (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x y : {x : V // x ∉ G.closedNeighborSet v}) :
    (G.extendedStructionGraph ω v).Adj (.residual x) (.residual y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp]
lemma extendedStructionGraph_adj_residual_node (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (x : {x : V // x ∉ G.closedNeighborSet v})
    (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) :
    (G.extendedStructionGraph ω v).Adj (.residual x) (.node c) ↔ ∃ u ∈ c.val, G.Adj x.val u :=
  Iff.rfl

@[simp]
lemma extendedStructionGraph_adj_node_residual (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c})
    (x : {x : V // x ∉ G.closedNeighborSet v}) :
    (G.extendedStructionGraph ω v).Adj (.node c) (.residual x) ↔ ∃ u ∈ c.val, G.Adj x.val u :=
  Iff.rfl

@[simp]
lemma extendedStructionGraph_adj_node_node (G : SimpleGraph V) (ω : V → ℝ) (v : V)
    (c₁ c₂ : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) :
    (G.extendedStructionGraph ω v).Adj (.node c₁) (.node c₂) ↔ c₁ ≠ c₂ := Iff.rfl

/-- Decidability of adjacency in `G.extendedStructionGraph ω v`. -/
instance instDecidableRelExtendedStructionGraphAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : V → ℝ) (v : V) :
    DecidableRel (G.extendedStructionGraph ω v).Adj
  | .residual x, .residual y => ‹DecidableRel G.Adj› x.val y.val
  | .residual _, .node _ => Finset.decidableExistsAndFinset
  | .node _, .residual _ => Finset.decidableExistsAndFinset
  | .node c₁, .node c₂ => inferInstanceAs (Decidable (c₁ ≠ c₂))

/-- Vertex weights on `G.extendedStructionGraph ω v`: residual vertices keep `ω x.1`, and each
struction node `.node c` carries reduced weight `vertexSetWeight ω c.1 - ω v`. -/
def extendedStructionWeight {G : SimpleGraph V} (ω : V → ℝ) (v : V) :
    StructionVertex G ω v → ℝ
  | .residual x => ω x.val
  | .node c => vertexSetWeight ω c.val - ω v

@[simp]
lemma extendedStructionWeight_residual {G : SimpleGraph V} (ω : V → ℝ) (v : V)
    (x : {x : V // x ∉ G.closedNeighborSet v}) :
    extendedStructionWeight ω v (.residual x) = ω x.val := rfl

@[simp]
lemma extendedStructionWeight_node {G : SimpleGraph V} (ω : V → ℝ) (v : V)
    (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) :
    extendedStructionWeight ω v (.node c) = vertexSetWeight ω c.val - ω v := rfl

/-- Under strictly positive vertex weights on `G`, every vertex of `G.extendedStructionGraph ω v`
has strictly positive weight. -/
theorem extendedStructionWeight_pos {G : SimpleGraph V} {ω : V → ℝ} (hω : ∀ x, 0 < ω x) (v : V)
    (u : StructionVertex G ω v) : 0 < extendedStructionWeight ω v u := by
  cases u with
  | residual x => exact hω x.val
  | node c => exact sub_pos.mpr c.property.2.2

end StructionDefinitions

section StructionTheorems

variable {V : Type*}

/-- The finset of original residual vertices `x ∉ G.closedNeighborSet v` extracted from a finset
`I'` of `StructionVertex G ω v`. -/
noncomputable def structionResiduals {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (I' : Finset (StructionVertex G ω v)) : Finset V := by
  classical
  exact I'.biUnion fun
    | .residual x => {x.val}
    | .node _ => ∅

@[simp, grind =]
lemma mem_structionResiduals {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)} {u : V} :
    u ∈ structionResiduals I' ↔
      ∃ x : {x : V // x ∉ G.closedNeighborSet v}, StructionVertex.residual x ∈ I' ∧ x.val = u := by
  classical
  simp only [structionResiduals, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hu⟩
    rcases a with x | c
    · rw [Finset.mem_singleton] at hu
      exact ⟨x, ha, hu.symm⟩
    · simp at hu
  · rintro ⟨x, hx, rfl⟩
    exact ⟨.residual x, hx, Finset.mem_singleton_self _⟩

private lemma structionResiduals_notMem_closedNeighborSet {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (I' : Finset (StructionVertex G ω v)) {u : V} (hu : u ∈ structionResiduals I') :
    u ∉ G.closedNeighborSet v := by
  obtain ⟨x, _, rfl⟩ := mem_structionResiduals.mp hu
  exact x.property

private lemma structionResiduals_isIndepSet {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsIndepSet (I' : Set (StructionVertex G ω v))) :
    G.IsIndepSet (structionResiduals I' : Set V) := by
  intro a ha b hb hab hadj
  obtain ⟨x, hx, rfl⟩ := mem_structionResiduals.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_structionResiduals.mp hb
  have hne : (StructionVertex.residual x : StructionVertex G ω v) ≠ .residual y :=
    fun heq ↦ hab (by cases heq; rfl)
  exact hI' hx hy hne ((G.extendedStructionGraph_adj_residual_residual ω v x y).mpr hadj)

private lemma vertexWeight_eq_structionResiduals_of_forall_node_notMem
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hno : ∀ c, StructionVertex.node c ∉ I') :
    vertexSetWeight (extendedStructionWeight ω v) I' =
      vertexSetWeight ω (structionResiduals I') := by
  classical
  let f : {x : V // x ∉ G.closedNeighborSet v} → StructionVertex G ω v := .residual
  have hf : Function.Injective f := fun x y h ↦ by cases h; rfl
  let S : Finset {x : V // x ∉ G.closedNeighborSet v} :=
    I'.preimage f hf.injOn
  have hI'eq : I' = S.map ⟨f, hf⟩ := by
    ext a
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage, S, f]
    rcases a with x | c
    · exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
    · exact ⟨fun hc ↦ absurd hc (hno c), fun ⟨y, _, hyc⟩ ↦ by cases hyc⟩
  have hResEq : structionResiduals I' = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext u
    rw [mem_structionResiduals]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage, S, f]
  nth_rw 1 [hI'eq]
  rw [hResEq, vertexSetWeight_map, vertexSetWeight_map]
  rfl

private lemma vertexWeight_eq_structionResiduals_add_of_node_mem
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsIndepSet (I' : Set (StructionVertex G ω v)))
    {c} (hc : StructionVertex.node c ∈ I') :
    vertexSetWeight (extendedStructionWeight ω v) I' =
      vertexSetWeight ω (structionResiduals I') + (vertexSetWeight ω c.val - ω v) := by
  classical
  have hno : ∀ c', StructionVertex.node c' ∉ I'.erase (.node c) := by
    intro c' hc'
    have hmem := Finset.mem_of_mem_erase hc'
    have hne := Finset.ne_of_mem_erase hc'
    have hne' : c' ≠ c := fun h ↦ hne (congrArg _ h)
    exact hI' hmem hc hne ((G.extendedStructionGraph_adj_node_node ω v c' c).mpr hne')
  have hres : structionResiduals (I'.erase (.node c)) = structionResiduals I' := by
    ext u
    simp only [mem_structionResiduals, Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and]
  rw [← add_vertexSetWeight_erase (extendedStructionWeight ω v) hc,
    vertexWeight_eq_structionResiduals_of_forall_node_notMem hno, hres,
    extendedStructionWeight_node, add_comm]

/-- Reconstructs an independent set in `G` from an independent set `I'` of
`G.extendedStructionGraph ω v`: combines all residual vertices in `I'` with `c` if `.node c ∈ I'`,
or inserts the pivot `v` otherwise. -/
noncomputable def structionReconstruct {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (I' : Finset (StructionVertex G ω v)) : Finset V := by
  classical
  exact if h : ∃ c, StructionVertex.node c ∈ I' then
    structionResiduals I' ∪ h.choose.val
  else
    insert v (structionResiduals I')

lemma structionReconstruct_of_node_mem [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsIndepSet (I' : Set (StructionVertex G ω v)))
    {c} (hc : StructionVertex.node c ∈ I') :
    structionReconstruct I' = structionResiduals I' ∪ c.val := by
  classical
  have hex : ∃ c', StructionVertex.node c' ∈ I' := ⟨c, hc⟩
  have hch : hex.choose = c := by
    by_contra hne
    exact hI' hex.choose_spec hc (fun heq ↦ hne (by cases heq; rfl))
      ((G.extendedStructionGraph_adj_node_node ω v hex.choose c).mpr hne)
  ext u
  rw [structionReconstruct, dite_eq_left_of_eq_true (eq_true hex), hch]
  simp

lemma structionReconstruct_of_forall_node_notMem [DecidableEq V] {G : SimpleGraph V} {ω : V → ℝ}
    {v : V} {I' : Finset (StructionVertex G ω v)}
    (hno : ∀ c, StructionVertex.node c ∉ I') :
    structionReconstruct I' = insert v (structionResiduals I') := by
  classical
  have hnex : ¬ ∃ c, StructionVertex.node c ∈ I' := fun ⟨c, hc⟩ ↦ hno c hc
  ext u
  rw [structionReconstruct, dite_eq_right_of_eq_false (eq_false hnex)]
  simp

private lemma structionReconstruct_isIndepSet {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsIndepSet (I' : Set (StructionVertex G ω v))) :
    G.IsIndepSet (structionReconstruct I' : Set V) := by
  classical
  by_cases hex : ∃ c, StructionVertex.node c ∈ I'
  · obtain ⟨c, hc⟩ := hex
    rw [structionReconstruct_of_node_mem hI' hc, Finset.coe_union]
    intro a ha b hb hab hadj
    simp only [Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact structionResiduals_isIndepSet hI' ha hb hab hadj
    · obtain ⟨x, hx, rfl⟩ := mem_structionResiduals.mp ha
      exact hI' hx hc (by simp)
        ((G.extendedStructionGraph_adj_residual_node ω v x c).mpr ⟨b, hb, hadj⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_structionResiduals.mp hb
      exact hI' hc hy (by simp)
        ((G.extendedStructionGraph_adj_node_residual ω v c y).mpr ⟨a, ha, hadj.symm⟩)
    · exact c.property.2.1 ha hb hab hadj
  · push Not at hex
    rw [structionReconstruct_of_forall_node_notMem hex, Finset.coe_insert]
    intro a ha b hb hab hadj
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact structionResiduals_notMem_closedNeighborSet I' hb
        ((G.mem_closedNeighborSet a b).mpr (Or.inr hadj))
    · exact structionResiduals_notMem_closedNeighborSet I' ha
        ((G.mem_closedNeighborSet b a).mpr (Or.inr hadj.symm))
    · exact structionResiduals_isIndepSet hI' ha hb hab hadj

private lemma vertexWeight_structionReconstruct {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsIndepSet (I' : Set (StructionVertex G ω v))) :
    vertexSetWeight ω (structionReconstruct I') =
      vertexSetWeight (extendedStructionWeight ω v) I' + ω v := by
  classical
  by_cases hex : ∃ c, StructionVertex.node c ∈ I'
  · obtain ⟨c, hc⟩ := hex
    have hdisj : Disjoint (structionResiduals I') c.val := by
      rw [Finset.disjoint_left]
      intro u hu huc
      exact structionResiduals_notMem_closedNeighborSet I' hu
        ((G.mem_closedNeighborSet v u).mpr (Or.inr (c.property.1 huc)))
    rw [structionReconstruct_of_node_mem hI' hc, vertexSetWeight_union_disjoint _ hdisj,
      vertexWeight_eq_structionResiduals_add_of_node_mem hI' hc]
    ring
  · push Not at hex
    have hvnot : v ∉ structionResiduals I' := fun hv ↦
      structionResiduals_notMem_closedNeighborSet I' hv (G.self_mem_closedNeighborSet v)
    rw [structionReconstruct_of_forall_node_notMem hex, vertexSetWeight_insert _ hvnot,
      vertexWeight_eq_structionResiduals_of_forall_node_notMem hex]
    ring

/-- **Extended weighted struction theorem**: removing `G.closedNeighborSet v` and replacing each
heavy independent neighborhood subset `c` with a clique vertex of weight `ω(c) - ω(v)` satisfies
`α_ω(G) = α_{ω'}(G') + ω(v)`. -/
theorem maxIndepWeight_eq_extendedStructionGraph_add [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (v : V) :
    G.maxIndepWeight ω =
      (G.extendedStructionGraph ω v).maxIndepWeight (extendedStructionWeight ω v) + ω v := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax⟩ := G.exists_isMaxWeightIndepSet ω
    rw [← hImax]
    by_cases hv : v ∈ I
    · let f : {x : V // x ∉ G.closedNeighborSet v} ↪ StructionVertex G ω v :=
        ⟨.residual, fun x y h ↦ by cases h; rfl⟩
      let S : Finset {x : V // x ∉ G.closedNeighborSet v} :=
        Finset.univ.filter fun x ↦ x.val ∈ I
      let I' : Finset (StructionVertex G ω v) := S.map f
      have hI'ind : (G.extendedStructionGraph ω v).IsIndepSet
          (I' : Set (StructionVertex G ω v)) := by
        intro a ha b hb hab hadj
        rw [Finset.mem_coe, Finset.mem_map] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx hy
        exact hI.isIndepSet hx hy (fun h ↦ hab (congrArg f (Subtype.ext h))) hadj
      have hI'wt : vertexSetWeight (extendedStructionWeight ω v) I' =
        vertexSetWeight ω (I.erase v) := by
        have hmap : I.erase v = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext u
          simp only [Finset.mem_erase, ne_eq, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_filter, Finset.mem_univ, true_and, S]
          refine ⟨fun ⟨huv, huI⟩ ↦ ⟨⟨u, fun hc ↦ ?_⟩, huI, rfl⟩, ?_⟩
          · rw [G.mem_closedNeighborSet] at hc
            rcases hc with rfl | hadj
            · exact huv rfl
            · exact hI.isIndepSet hv huI (Ne.symm huv) hadj
          · rintro ⟨x, hx, rfl⟩
            exact ⟨fun heq ↦ x.property ((G.mem_closedNeighborSet v x.val).mpr (Or.inl heq)), hx⟩
        rw [hmap, vertexSetWeight_map, vertexSetWeight_map]
        rfl
      have hle := vertexSetWeight_le_maxIndepWeight hI'ind (ω := extendedStructionWeight ω v)
      have hsum : vertexSetWeight ω (I.erase v) + ω v = vertexSetWeight ω I := by
        rw [add_comm]; exact add_vertexSetWeight_erase ω hv
      linarith
    · let c : Finset V := I.filter fun u ↦ G.Adj v u
      let IR : Finset V := I \ c
      have hcsub : (c : Set V) ⊆ G.neighborSet v := fun u hu ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hcind : G.IsIndepSet (c : Set V) :=
        hI.isIndepSet.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      have hcI : c ⊆ I := Finset.filter_subset _ _
      have hIR_notClosed : ∀ u ∈ IR, u ∉ G.closedNeighborSet v := by
        intro u hu hcmem
        rw [Finset.mem_sdiff, Finset.mem_filter] at hu
        rw [G.mem_closedNeighborSet] at hcmem
        rcases hcmem with rfl | hadj
        · exact hv hu.1
        · exact hu.2 ⟨hu.1, hadj⟩
      let S : Finset {x : V // x ∉ G.closedNeighborSet v} :=
        Finset.univ.filter fun x ↦ x.val ∈ IR
      let f : {x : V // x ∉ G.closedNeighborSet v} ↪ StructionVertex G ω v :=
        ⟨.residual, fun x y h ↦ by cases h; rfl⟩
      let I'R : Finset (StructionVertex G ω v) := S.map f
      have hIR_map : IR = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext u
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        exact ⟨fun hu ↦ ⟨⟨u, hIR_notClosed u hu⟩, hu, rfl⟩, fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx⟩
      have hwtR : vertexSetWeight (extendedStructionWeight ω v) I'R = vertexSetWeight ω IR := by
        rw [hIR_map, vertexSetWeight_map, vertexSetWeight_map]; rfl
      have hI'R_ind : (G.extendedStructionGraph ω v).IsIndepSet
          (I'R : Set (StructionVertex G ω v)) := by
        intro a ha b hb hab hadj
        rw [Finset.mem_coe, Finset.mem_map] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx hy
        exact hI.isIndepSet (Finset.sdiff_subset hx) (Finset.sdiff_subset hy)
          (fun h ↦ hab (congrArg f (Subtype.ext h))) hadj
      have hIwt : vertexSetWeight ω I = vertexSetWeight ω IR + vertexSetWeight ω c := by
        rw [vertexSetWeight_sdiff ω hcI]; ring
      by_cases hlt : ω v < vertexSetWeight ω c
      · let c₀ : {d : Finset V // (d : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (d : Set V) ∧
            ω v < vertexSetWeight ω d} := ⟨c, hcsub, hcind, hlt⟩
        let I' : Finset (StructionVertex G ω v) := insert (.node c₀) I'R
        have hnotMem : StructionVertex.node c₀ ∉ I'R := by
          simp only [Finset.mem_map, not_exists, not_and, I'R, f]
          intro x _ h
          cases h
        have hI'ind : (G.extendedStructionGraph ω v).IsIndepSet
            (I' : Set (StructionVertex G ω v)) := by
          intro a ha b hb hab hadj
          dsimp only [I'] at ha hb
          rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
            obtain ⟨u, huc, hadjxu⟩ :=
              (G.extendedStructionGraph_adj_node_residual ω v c₀ x).mp hadj
            have hne : u ≠ x.val := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ huc)
            exact hI.isIndepSet (hcI huc) (Finset.sdiff_subset hx) hne hadjxu.symm
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
            obtain ⟨u, huc, hadjxu⟩ :=
              (G.extendedStructionGraph_adj_residual_node ω v x c₀).mp hadj
            have hne : x.val ≠ u := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ huc)
            exact hI.isIndepSet (Finset.sdiff_subset hx) (hcI huc) hne hadjxu
          · exact hI'R_ind ha hb hab hadj
        have hI'wt : vertexSetWeight (extendedStructionWeight ω v) I' =
            (vertexSetWeight ω c - ω v) + vertexSetWeight ω IR := by
          rw [vertexSetWeight_insert _ hnotMem, extendedStructionWeight_node, hwtR]
        have hle := vertexSetWeight_le_maxIndepWeight hI'ind (ω := extendedStructionWeight ω v)
        linarith
      · push Not at hlt
        have hle := vertexSetWeight_le_maxIndepWeight hI'R_ind (ω := extendedStructionWeight ω v)
        linarith
  · obtain ⟨I', hI', hI'max⟩ :=
      (G.extendedStructionGraph ω v).exists_isMaxWeightIndepSet (extendedStructionWeight ω v)
    rw [← hI'max, ← vertexWeight_structionReconstruct hI'.isIndepSet]
    exact vertexSetWeight_le_maxIndepWeight (structionReconstruct_isIndepSet hI'.isIndepSet)

/-- **Exact MWIS reconstruction** from `G.extendedStructionGraph ω v`: for any MWIS `I'` of the
struction graph, `structionReconstruct I'` is an MWIS of `G` with weight equal to
`vertexSetWeight (extendedStructionWeight ω v) I' + ω v`. -/
theorem isMaxWeightIndepSet_structionReconstruct [Finite V] {G : SimpleGraph V} {ω : V → ℝ}
    {v : V} {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsMaxWeightIndepSet (extendedStructionWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (structionReconstruct I') ∧
      vertexSetWeight ω (structionReconstruct I') =
        vertexSetWeight (extendedStructionWeight ω v) I' + ω v := by
  have : Fintype V := Fintype.ofFinite V
  have hwt := vertexWeight_structionReconstruct hI'.isIndepSet
  refine ⟨(G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq ω _).mpr
    ⟨structionReconstruct_isIndepSet hI'.isIndepSet, ?_⟩, hwt⟩
  rw [hwt, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← G.maxIndepWeight_eq_extendedStructionGraph_add ω v]

end StructionTheorems

/-! ### 2. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- The $4$-vertex claw graph $K_{1,3}$ on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def clawThreeGraph : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl

@[simp]
lemma clawThreeGraph_adj (x y : Fin 4) :
    clawThreeGraph.Adj x y ↔ (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0) :=
  Iff.rfl

/-- Decidability of adjacency in `clawThreeGraph`. -/
instance instDecidableRelClawThreeGraphAdj : DecidableRel clawThreeGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)))

/-- Weight function `![3, 2, 2, 2]` on `clawThreeGraph`. -/
def clawThreeWeight : Fin 4 → ℝ := ![3, 2, 2, 2]

/-- Positive struction-node witness on `clawThreeGraph` with weights `![3, 2, 2, 2]`: the leaf
independent set `{1, 2, 3}` has total weight `6 > 3 = clawThreeWeight 0` and enters
`clawThreeGraph.structionNodes clawThreeWeight 0`. -/
theorem mem_structionNodes_clawThreeGraph :
    ({1, 2, 3} : Finset (Fin 4)) ∈ clawThreeGraph.structionNodes clawThreeWeight 0 := by
  rw [clawThreeGraph.mem_structionNodes]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    fin_cases x <;> simp_all [mem_neighborSet]
  · intro x hx y hy hxy hadj
    fin_cases x <;> fin_cases y <;> simp_all
  · simp only [vertexSetWeight_def]
    norm_num [clawThreeWeight]

/-- Negative struction-node witness on `clawThreeGraph`: a single leaf `{1}` has weight `2 ≤ 3`
and is excluded from `clawThreeGraph.structionNodes clawThreeWeight 0`. -/
theorem not_mem_structionNodes_clawThreeGraph_singleton :
    ({1} : Finset (Fin 4)) ∉ clawThreeGraph.structionNodes clawThreeWeight 0 := by
  rw [clawThreeGraph.mem_structionNodes]
  rintro ⟨_, _, hlt⟩
  simp only [vertexSetWeight_singleton] at hlt
  norm_num [clawThreeWeight] at hlt

/-- Exact MWIS evaluation of the extended struction graph of `clawThreeGraph` at pivot `0` with
weights `![3, 2, 2, 2]`: all four struction nodes `{1, 2}`, `{1, 3}`, `{2, 3}`, `{1, 2, 3}` form
a clique with no residual vertices, and `{1, 2, 3}` achieves the maximum reduced weight `6 - 3 = 3`.
-/
theorem maxIndepWeight_extendedStructionGraph_clawThreeGraph :
    (clawThreeGraph.extendedStructionGraph clawThreeWeight 0).maxIndepWeight
      (extendedStructionWeight clawThreeWeight 0) = 3 := by
  classical
  have hmem := mem_structionNodes_clawThreeGraph
  rw [clawThreeGraph.mem_structionNodes] at hmem
  let c₀ : {c : Finset (Fin 4) // (c : Set (Fin 4)) ⊆ clawThreeGraph.neighborSet 0 ∧
      clawThreeGraph.IsIndepSet (c : Set (Fin 4)) ∧
        clawThreeWeight 0 < vertexSetWeight clawThreeWeight c} :=
    ⟨{1, 2, 3}, hmem⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨I', hI', hI'max⟩ :=
      (clawThreeGraph.extendedStructionGraph clawThreeWeight 0).exists_isMaxWeightIndepSet
        (extendedStructionWeight clawThreeWeight 0)
    rw [← hI'max]
    have hnores : ∀ x : {x : Fin 4 // x ∉ clawThreeGraph.closedNeighborSet 0}, False := by
      rintro ⟨x, hx⟩
      fin_cases x <;> exact hx (by simp [mem_closedNeighborSet])
    by_cases hne : I'.Nonempty
    · obtain ⟨a, ha⟩ := hne
      rcases a with x | c
      · exact (hnores x).elim
      · have hsub : I' ⊆ {.node c} := fun b hb ↦ by
          rcases b with y | d
          · exact (hnores y).elim
          · rw [Finset.mem_singleton]
            by_contra hne_dc
            exact hI'.isIndepSet hb ha hne_dc
              ((clawThreeGraph.extendedStructionGraph_adj_node_node clawThreeWeight 0 d c).mpr
                (fun h ↦ hne_dc (congrArg _ h)))
        have hI'eq : I' = {.node c} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ha)
        have hcsub : c.val ⊆ {1, 2, 3} := fun u hu ↦ by
          have hadj : clawThreeGraph.Adj 0 u := c.property.1 hu
          fin_cases u <;> simp_all
        have hnonneg : ∀ u : Fin 4, 0 ≤ clawThreeWeight u := fun u ↦ by
          fin_cases u <;> norm_num [clawThreeWeight]
        have hle := vertexSetWeight_mono hnonneg hcsub
        rw [hI'eq, vertexSetWeight_singleton, extendedStructionWeight_node]
        have hsum : vertexSetWeight clawThreeWeight ({1, 2, 3} : Finset (Fin 4)) = 6 := by
          simp only [vertexSetWeight_def]; norm_num [clawThreeWeight]
        have hw0 : clawThreeWeight 0 = 3 := by norm_num [clawThreeWeight]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, vertexSetWeight_empty]
      norm_num
  · have hle := vertexSetWeight_le_maxIndepWeight (G :=
    clawThreeGraph.extendedStructionGraph clawThreeWeight 0)
      (ω := extendedStructionWeight clawThreeWeight 0) (J := {.node c₀}) (by simp [IsIndepSet])
    rw [vertexSetWeight_singleton, extendedStructionWeight_node] at hle
    have hval : vertexSetWeight clawThreeWeight c₀.val - clawThreeWeight 0 = 3 := by
      simp only [c₀, vertexSetWeight_def]; norm_num [clawThreeWeight]
    linarith

/-- Exact MWIS evaluation `α_ω(K_{1,3}) = 6` for weights `![3, 2, 2, 2]`, obtained via
`maxIndepWeight_eq_extendedStructionGraph_add`. -/
theorem maxIndepWeight_clawThreeGraph : clawThreeGraph.maxIndepWeight clawThreeWeight = 6 := by
  rw [clawThreeGraph.maxIndepWeight_eq_extendedStructionGraph_add clawThreeWeight 0,
    maxIndepWeight_extendedStructionGraph_clawThreeGraph]
  norm_num [clawThreeWeight]

/-- Weight function `![3, 2, 4, 2]` on `cycleGraph 4`. -/
def c4StructionWeight : Fin 4 → ℝ := ![3, 2, 4, 2]

/-- Extended weighted struction evaluation on `cycleGraph 4` at pivot `0` with weights
`![3, 2, 4, 2]`: the unique residual vertex `2` has weight `4` and is adjacent to every struction
node (since any nonempty independent subset of `{1, 3}` hits a neighbor of `2`), giving
`α_{ω'}(G') = 4` and `α_ω(C_4) = 7`. -/
theorem maxIndepWeight_extendedStructionGraph_cycleGraph_four :
    ((cycleGraph 4).extendedStructionGraph c4StructionWeight 0).maxIndepWeight
        (extendedStructionWeight c4StructionWeight 0) = 4 ∧
      (cycleGraph 4).maxIndepWeight c4StructionWeight = 7 := by
  classical
  have hx2_not : (2 : Fin 4) ∉ (cycleGraph 4).closedNeighborSet 0 := by
    rw [mem_closedNeighborSet]
    decide
  let x2 : {x : Fin 4 // x ∉ (cycleGraph 4).closedNeighborSet 0} := ⟨2, hx2_not⟩
  have hres_eq : ∀ x : {x : Fin 4 // x ∉ (cycleGraph 4).closedNeighborSet 0}, x.val = 2 := by
    rintro ⟨xval, hxval⟩
    fin_cases xval
    · exact absurd (by simp : (0 : Fin 4) ∈ (cycleGraph 4).closedNeighborSet 0) hxval
    · exact absurd (by rw [mem_closedNeighborSet]; decide) hxval
    · rfl
    · exact absurd (by rw [mem_closedNeighborSet]; decide) hxval
  have hc0 : ((cycleGraph 4).extendedStructionGraph c4StructionWeight 0).maxIndepWeight
      (extendedStructionWeight c4StructionWeight 0) = 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨I', hI', hI'max⟩ :=
        ((cycleGraph 4).extendedStructionGraph c4StructionWeight 0).exists_isMaxWeightIndepSet
          (extendedStructionWeight c4StructionWeight 0)
      rw [← hI'max]
      by_cases hnode : ∃ c, StructionVertex.node c ∈ I'
      · obtain ⟨c, hc⟩ := hnode
        have hcne : c.val.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hemp
          have hlt := c.property.2.2
          rw [hemp, vertexSetWeight_empty] at hlt
          norm_num [c4StructionWeight] at hlt
        have hsub : I' ⊆ {.node c} := fun a ha ↦ by
          rw [Finset.mem_singleton]
          rcases a with x | d
          · have hx2 := hres_eq x
            obtain ⟨u, huc⟩ := hcne
            have hadj0 : (cycleGraph 4).Adj 0 u := c.property.1 huc
            have hadj_xu : (cycleGraph 4).Adj x.val u := by
              rw [hx2]
              fin_cases u
              · exact absurd hadj0 (by decide)
              · decide
              · exact absurd hadj0 (by decide)
              · decide
            exact absurd
              (((cycleGraph 4).extendedStructionGraph_adj_residual_node c4StructionWeight 0 x c).mpr
                ⟨u, huc, hadj_xu⟩)
              (hI'.isIndepSet ha hc (by simp))
          · by_contra hne_dc
            exact hI'.isIndepSet ha hc hne_dc
              (((cycleGraph 4).extendedStructionGraph_adj_node_node c4StructionWeight 0 d c).mpr
                (fun h ↦ hne_dc (congrArg _ h)))
        have hI'eq : I' = {.node c} :=
          Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hc)
        have hcsub : c.val ⊆ {1, 3} := fun u hu ↦ by
          have hadj0 : (cycleGraph 4).Adj 0 u := c.property.1 hu
          fin_cases u
          · exact absurd hadj0 (by decide)
          · simp
          · exact absurd hadj0 (by decide)
          · simp
        have hnonneg : ∀ u : Fin 4, 0 ≤ c4StructionWeight u := fun u ↦ by
          fin_cases u <;> norm_num [c4StructionWeight]
        have hle := vertexSetWeight_mono hnonneg hcsub
        rw [hI'eq, vertexSetWeight_singleton, extendedStructionWeight_node]
        have hsum : vertexSetWeight c4StructionWeight ({1, 3} : Finset (Fin 4)) = 4 := by
          simp only [vertexSetWeight_def]; norm_num [c4StructionWeight]
        have hw0 : c4StructionWeight 0 = 3 := by norm_num [c4StructionWeight]
        linarith
      · push Not at hnode
        have hsub : I' ⊆ {.residual x2} := fun a ha ↦ by
          rw [Finset.mem_singleton]
          rcases a with x | c
          · exact congrArg StructionVertex.residual (Subtype.ext (hres_eq x))
          · exact absurd ha (hnode c)
        have hnonneg : ∀ a : StructionVertex (cycleGraph 4) c4StructionWeight 0,
            0 ≤ extendedStructionWeight c4StructionWeight 0 a := fun a ↦
          (extendedStructionWeight_pos
            (fun u : Fin 4 ↦ by fin_cases u <;> norm_num [c4StructionWeight]) 0 a).le
        have hle := vertexSetWeight_mono hnonneg hsub
        rw [vertexSetWeight_singleton, extendedStructionWeight_residual] at hle
        have hx2val : c4StructionWeight x2.val = 4 := by norm_num [x2, c4StructionWeight]
        linarith
    · have hle := vertexSetWeight_le_maxIndepWeight
        (G := (cycleGraph 4).extendedStructionGraph c4StructionWeight 0)
        (ω := extendedStructionWeight c4StructionWeight 0) (J := {.residual x2})
        (by simp [IsIndepSet])
      rw [vertexSetWeight_singleton, extendedStructionWeight_residual] at hle
      have hx2val : c4StructionWeight x2.val = 4 := by norm_num [x2, c4StructionWeight]
      linarith
  refine ⟨hc0, ?_⟩
  rw [(cycleGraph 4).maxIndepWeight_eq_extendedStructionGraph_add c4StructionWeight 0, hc0]
  norm_num [c4StructionWeight]

end Witnesses

end SimpleGraph

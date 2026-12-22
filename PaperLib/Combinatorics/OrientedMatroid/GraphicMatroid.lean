module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.OrientedMatroid.VectorMatroid
public import TauCeti.Combinatorics.Graph.Orientation.Walk

/-!
# Graphic Signed-Circuit Oriented Matroids

This module develops the signed-circuit oriented matroid theory of oriented multigraphs
`o : G.Orientation` on arbitrary multigraphs `G : Graph α β`. For each orientation `o`, we define
the rational vertex–edge incidence vectors `Graph.Orientation.incidenceVec o e : α →₀ ℚ`
(`Finsupp.single (o.head ⟨e, he⟩).1 1 - Finsupp.single (o.tail ⟨e, he⟩).1 1` for `he : e ∈ E(G)`,
else `0`), prove without any finiteness assumptions that the rational vector matroid
`Matroid.vectorMatroid ℚ o.incidenceVec E(G)` equals the cycle matroid `G.cycleMatroid`, and when
`E(G)` is finite construct the graphic signed-circuit oriented matroid
`Graph.Orientation.graphicSignedMatroid o hE : OrientedMatroid.SignedMatroid β`.

We introduce forward and backward edge-traversal lists `Graph.Walk.forwardEdges` and
`Graph.Walk.backwardEdges` (assigning self-loops exclusively to forward edges), prove telescoping
incidence-sum identities along walks, define the signed cycle set
`Graph.Orientation.cycleSignedSet`, establish the exact signed-circuit classification
`graphicSignedMatroid_isCircuit_iff` (handling self-loops cleanly), prove the directed-path
characterization `graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff` of
`((o.graphicSignedMatroid hE).anchoredFundCircuit e B).neg = {e}` uniformly for loops and
non-loops, and exhibit concrete positive, negative, 3-cycle, and self-loop witnesses.

## Main declarations

* `Graph.Orientation.incidenceVec`, `Graph.Orientation.incidenceVec_def`,
  `Graph.Orientation.incidenceVec_of_mem`, `Graph.Orientation.incidenceVec_of_notMem`,
  `Graph.Orientation.incidenceVec_reverse`, `Graph.Orientation.incidenceVec_of_isLoopAt`,
  `Graph.Orientation.sum_incidenceVec_of_mem`,
  `Graph.Orientation.linearCombination_incidenceVec_of_mem`:
  rational vertex–edge incidence vectors of an oriented multigraph and their pairing API.
* `Graph.Walk.forwardEdges`, `Graph.Walk.backwardEdges`,
  `Graph.Walk.sum_incidenceVec_forwardEdges_sub_backwardEdges`,
  `Graph.Walk.IsTrail.finsum_signed_incidenceVec`:
  forward/backward edge partitions along walks and telescoping incidence-vector sums.
* `Graph.Orientation.vectorMatroid_incidenceVec_eq_cycleMatroid`:
  rational vector matroid representation
  `Matroid.vectorMatroid ℚ o.incidenceVec E(G) = G.cycleMatroid`
  for arbitrary (possibly infinite) multigraphs.
* `Graph.Orientation.graphicSignedMatroid`, `Graph.Orientation.graphicSignedMatroid_def`,
  `Graph.Orientation.graphicSignedMatroid_ground`,
  `Graph.Orientation.graphicSignedMatroid_toMatroid_eq`,
  `Graph.Orientation.graphicSignedMatroid_indep_iff`,
  `Graph.Orientation.graphicSignedMatroid_isBase_iff`,
  `Graph.Orientation.cycleSignedSet`, `Graph.Orientation.graphicSignedMatroid_isCircuit_iff`:
  graphic signed-circuit oriented matroid, underlying matroid/independence/bases, and exact
  signed-cycle circuit classification (including self-loops).
* `Graph.Orientation.graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff`,
  `Graph.Orientation.graphicSignedMatroid_anchoredFundCircuit_neg_of_isLoopAt`:
  directed-path characterization of `anchoredFundCircuit.neg = {e}` holding uniformly for loops
  and non-loops.
* `Graph.triangleWitnessGraph`, `Graph.Orientation.triangleWitnessOrientation`,
  `Graph.Orientation.triangleWitnessDirectedBasis_anchoredFundCircuit_neg`,
  `Graph.Orientation.triangleWitnessOpposedBasis_isBase_and_mem_sdiff`,
  `Graph.Orientation.triangleWitnessOpposedBasis_anchoredFundCircuit_neg_ne`,
  `Graph.Orientation.triangleWitnessCycle_cycleSignedSet`,
  `Graph.Orientation.bouquetLoopOrientation_cycleSignedSet_pos`,
  `Graph.Orientation.bouquetLoopOrientation_neg_cycleSignedSet_neg`,
  `Graph.Orientation.bouquetLoopOrientation_anchoredFundCircuit_neg`:
  concrete positive, negative, 3-cycle, and self-loop witnesses.

## References

* Kristóf Bérczi, Benedek Nádor, *A note on embracing exchange sequences in oriented matroids*,
  arXiv:2511.14526 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Matroid
open scoped Graph Matroid

universe u v

namespace Graph

/-! ### 1. Oriented Vertex--Edge Incidence Vectors -/

namespace Orientation

section IncidenceVec

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The rational vertex–edge incidence vector of an edge `e : β` under an orientation
`o : G.Orientation`: `Finsupp.single (o.head ⟨e, he⟩).1 1 - Finsupp.single (o.tail ⟨e, he⟩).1 1`
for `he : e ∈ E(G)`, and `0` otherwise. -/
noncomputable def incidenceVec (o : G.Orientation) (e : β) : α →₀ ℚ :=
  @dite _ (e ∈ E(G)) (Classical.propDecidable _)
    (fun he ↦ Finsupp.single (o.head ⟨e, he⟩).val 1 - Finsupp.single (o.tail ⟨e, he⟩).val 1)
    (fun _ ↦ 0)

/-- Unfolded definition of `Graph.Orientation.incidenceVec`. -/
theorem incidenceVec_def (o : G.Orientation) (e : β) :
    o.incidenceVec e = @dite _ (e ∈ E(G)) (Classical.propDecidable _)
      (fun he ↦ Finsupp.single (o.head ⟨e, he⟩).val 1 - Finsupp.single (o.tail ⟨e, he⟩).val 1)
      (fun _ ↦ 0) := rfl

/-- Explicit expansion of `o.incidenceVec e` when `e ∈ E(G)`. -/
theorem incidenceVec_of_mem (o : G.Orientation) {e : β} (he : e ∈ E(G)) :
    o.incidenceVec e =
      Finsupp.single (o.head ⟨e, he⟩).val 1 - Finsupp.single (o.tail ⟨e, he⟩).val 1 :=
  dite_eq_left he

/-- Outside the edge set `E(G)`, `o.incidenceVec e` vanishes. -/
@[simp, grind =]
theorem incidenceVec_of_notMem (o : G.Orientation) {e : β} (he : e ∉ E(G)) :
    o.incidenceVec e = 0 :=
  dite_eq_right he

/-- Reversing an orientation negates every incidence vector. -/
@[simp, grind =]
theorem incidenceVec_reverse (o : G.Orientation) (e : β) :
    o.reverse.incidenceVec e = -o.incidenceVec e := by
  by_cases he : e ∈ E(G)
  · rw [o.reverse.incidenceVec_of_mem he, o.incidenceVec_of_mem he, reverse_head, reverse_tail,
      neg_sub]
  · simp [he]

/-- If an actual edge has equal tail and head, its incidence vector vanishes. -/
@[simp, grind =]
theorem incidenceVec_eq_zero_of_tail_eq_head (o : G.Orientation) {e : β} (he : e ∈ E(G))
    (h : o.tail ⟨e, he⟩ = o.head ⟨e, he⟩) : o.incidenceVec e = 0 := by
  rw [o.incidenceVec_of_mem he, h, sub_self]

/-- The incidence vector of any loop edge vanishes identically. -/
theorem incidenceVec_of_isLoopAt (o : G.Orientation) {e : β} {x : α} (hl : G.IsLoopAt e x) :
    o.incidenceVec e = 0 := by
  have he : e ∈ E(G) := hl.edge_mem
  have hl' : G.IsLink e x x := isLink_self_iff.mpr hl
  have hx : x = (o.tail ⟨e, he⟩).val := by
    rcases hl'.eq_and_eq_or_eq_and_eq (o.isLink ⟨e, he⟩) with ⟨h, _⟩ | ⟨_, h⟩ <;> exact h
  exact o.incidenceVec_eq_zero_of_tail_eq_head he
    ((o.tail_eq_head_iff_isLoopAt ⟨e, he⟩).mpr (hx ▸ hl))

/-- Coordinate evaluation of `o.incidenceVec e` at a vertex `v` when `e ∈ E(G)`. -/
theorem incidenceVec_apply_of_mem [DecidableEq α] (o : G.Orientation) {e : β} (he : e ∈ E(G))
    (v : α) :
    o.incidenceVec e v =
      (if (o.head ⟨e, he⟩).val = v then (1 : ℚ) else 0) -
        (if (o.tail ⟨e, he⟩).val = v then (1 : ℚ) else 0) := by
  simp only [o.incidenceVec_of_mem he, sub_apply, Finsupp.single_apply, eq_comm (a := v)]

/-- For a nonloop edge (`o.tail ⟨e, he⟩ ≠ o.head ⟨e, he⟩`), the coordinate of `o.incidenceVec e`
at its tail is `-1`. -/
@[simp, grind =]
theorem incidenceVec_apply_tail_of_ne (o : G.Orientation) {e : β} (he : e ∈ E(G))
    (hne : o.tail ⟨e, he⟩ ≠ o.head ⟨e, he⟩) :
    o.incidenceVec e (o.tail ⟨e, he⟩).val = -1 := by
  classical
  have hne' : (o.head ⟨e, he⟩).val ≠ (o.tail ⟨e, he⟩).val :=
    fun h ↦ hne (Subtype.ext h.symm)
  rw [o.incidenceVec_apply_of_mem he, ite_eq_right hne', ite_eq_left rfl, zero_sub]

/-- For a nonloop edge (`o.tail ⟨e, he⟩ ≠ o.head ⟨e, he⟩`), the coordinate of `o.incidenceVec e`
at its head is `1`. -/
@[simp, grind =]
theorem incidenceVec_apply_head_of_ne (o : G.Orientation) {e : β} (he : e ∈ E(G))
    (hne : o.tail ⟨e, he⟩ ≠ o.head ⟨e, he⟩) :
    o.incidenceVec e (o.head ⟨e, he⟩).val = 1 := by
  classical
  have hne' : (o.tail ⟨e, he⟩).val ≠ (o.head ⟨e, he⟩).val :=
    fun h ↦ hne (Subtype.ext h)
  rw [o.incidenceVec_apply_of_mem he, ite_eq_left rfl, ite_eq_right hne', sub_zero]

/-- Outside the endpoints of an edge `e ∈ E(G)`, `o.incidenceVec e` vanishes. -/
@[simp, grind =]
theorem incidenceVec_apply_of_ne (o : G.Orientation) {e : β} (he : e ∈ E(G)) {v : α}
    (ht : (o.tail ⟨e, he⟩).val ≠ v) (hh : (o.head ⟨e, he⟩).val ≠ v) :
    o.incidenceVec e v = 0 := by
  classical
  rw [o.incidenceVec_apply_of_mem he, ite_eq_right hh, ite_eq_right ht, sub_zero]

/-- If `e` is not incident with `v`, then `o.incidenceVec e v = 0`. -/
@[simp, grind =]
theorem incidenceVec_apply_of_not_inc (o : G.Orientation) {e : β} {v : α} (h : ¬ G.Inc e v) :
    o.incidenceVec e v = 0 := by
  by_cases he : e ∈ E(G)
  · exact o.incidenceVec_apply_of_ne he
      (fun ht ↦ h (ht ▸ o.tail_inc ⟨e, he⟩))
      (fun hh ↦ h (hh ▸ o.head_inc ⟨e, he⟩))
  · simp [he]

/-- Pairing `o.incidenceVec e` with any vertex function `f : α → ℚ` evaluates the coboundary
`f (o.head ⟨e, he⟩).1 - f (o.tail ⟨e, he⟩).1`. -/
@[simp]
theorem sum_incidenceVec_of_mem (o : G.Orientation) {e : β} (he : e ∈ E(G)) (f : α → ℚ) :
    (o.incidenceVec e).sum (fun v c ↦ c * f v) =
      f (o.head ⟨e, he⟩).val - f (o.tail ⟨e, he⟩).val := by
  rw [o.incidenceVec_of_mem he, Finsupp.sum_sub_index (fun _ _ _ ↦ by ring)]
  simp only [Finsupp.sum_single_index, zero_mul, one_mul]

/-- The entries of `o.incidenceVec e` always sum to `0`. -/
@[simp]
theorem sum_incidenceVec_eq_zero (o : G.Orientation) (e : β) :
    (o.incidenceVec e).sum (fun _ c ↦ c) = 0 := by
  by_cases he : e ∈ E(G)
  · have h := o.sum_incidenceVec_of_mem he (fun _ ↦ (1 : ℚ))
    simpa only [mul_one, sub_self] using h
  · simp [he]

/-- Linear-combination pairing of `o.incidenceVec e` against any vertex function `f : α → ℚ`. -/
@[simp, grind =]
theorem linearCombination_incidenceVec_of_mem (o : G.Orientation) {e : β} (he : e ∈ E(G))
    (f : α → ℚ) :
    Finsupp.linearCombination ℚ f (o.incidenceVec e) =
      f (o.head ⟨e, he⟩).val - f (o.tail ⟨e, he⟩).val := by
  rw [Finsupp.linearCombination_apply]
  simpa only [Finsupp.sum, smul_eq_mul] using o.sum_incidenceVec_of_mem he f

/-- `finsum` pairing of `o.incidenceVec e` against any vertex function `f : α → ℚ`. -/
theorem finsum_incidenceVec_mul_of_mem (o : G.Orientation) {e : β} (he : e ∈ E(G)) (f : α → ℚ) :
    ∑ᶠ v, o.incidenceVec e v * f v = f (o.head ⟨e, he⟩).val - f (o.tail ⟨e, he⟩).val := by
  have hsupp : Function.support (fun v ↦ o.incidenceVec e v * f v) ⊆
      ((o.incidenceVec e).support : Set α) := by
    intro v hv
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
    exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hv.1)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact o.sum_incidenceVec_of_mem he f

end IncidenceVec

end Orientation

/-! ### 2. Forward and Backward Edge Traversals and Walk Telescoping -/

namespace Walk

section ForwardBackward

variable {α : Type u} {β : Type v} {G : Graph α β} {o : G.Orientation} {x y z : α}

/-- List of edges traversed in the forward orientation along a walk `p : G.Walk x y`. Self-loops
satisfy `(o.tail _).1 = x ∧ (o.head _).1 = x` and are therefore assigned exclusively to
`forwardEdges`. -/
noncomputable def forwardEdges {x y : α} (p : G.Walk x y) (o : G.Orientation) : List β :=
  match p with
  | .nil => []
  | .cons' x y _ e h q =>
    @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
      (Classical.propDecidable _) (e :: q.forwardEdges o) (q.forwardEdges o)

/-- List of edges traversed strictly opposite to the orientation along a walk `p : G.Walk x y`.
Self-loops are never placed in `backwardEdges`. -/
noncomputable def backwardEdges {x y : α} (p : G.Walk x y) (o : G.Orientation) : List β :=
  match p with
  | .nil => []
  | .cons' x y _ e h q =>
    @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
      (Classical.propDecidable _) (q.backwardEdges o) (e :: q.backwardEdges o)

/-- Unfolded definition of `Graph.Walk.forwardEdges`. -/
theorem forwardEdges_def (p : G.Walk x y) (o : G.Orientation) :
    p.forwardEdges o =
      match p with
      | .nil => []
      | .cons' x y _ e h q =>
        @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
          (Classical.propDecidable _) (e :: q.forwardEdges o) (q.forwardEdges o) := by
  cases p <;> rfl

/-- Unfolded definition of `Graph.Walk.backwardEdges`. -/
theorem backwardEdges_def (p : G.Walk x y) (o : G.Orientation) :
    p.backwardEdges o =
      match p with
      | .nil => []
      | .cons' x y _ e h q =>
        @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
          (Classical.propDecidable _) (q.backwardEdges o) (e :: q.backwardEdges o) := by
  cases p <;> rfl

@[simp, grind =]
theorem forwardEdges_nil (x : α) (o : G.Orientation) :
    (nil : G.Walk x x).forwardEdges o = [] := rfl

@[simp, grind =]
theorem backwardEdges_nil (x : α) (o : G.Orientation) :
    (nil : G.Walk x x).backwardEdges o = [] := rfl

/-- Cons step expansion of `Graph.Walk.forwardEdges`. -/
theorem forwardEdges_cons {e : β} (h : G.IsLink e x y) (q : G.Walk y z) (o : G.Orientation) :
    (cons e h q).forwardEdges o =
      @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
        (Classical.propDecidable _) (e :: q.forwardEdges o) (q.forwardEdges o) := rfl

/-- Cons step expansion of `Graph.Walk.backwardEdges`. -/
theorem backwardEdges_cons {e : β} (h : G.IsLink e x y) (q : G.Walk y z) (o : G.Orientation) :
    (cons e h q).backwardEdges o =
      @ite _ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)
        (Classical.propDecidable _) (q.backwardEdges o) (e :: q.backwardEdges o) := rfl

@[simp]
theorem forwardEdges_cons_of_eq {e : β} (h : G.IsLink e x y) (q : G.Walk y z)
    (hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y) :
    (cons e h q).forwardEdges o = e :: q.forwardEdges o :=
  ite_eq_left hfwd

@[simp]
theorem forwardEdges_cons_of_ne {e : β} (h : G.IsLink e x y) (q : G.Walk y z)
    (hbwd : ¬ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)) :
    (cons e h q).forwardEdges o = q.forwardEdges o :=
  ite_eq_right hbwd

@[simp]
theorem backwardEdges_cons_of_eq {e : β} (h : G.IsLink e x y) (q : G.Walk y z)
    (hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y) :
    (cons e h q).backwardEdges o = q.backwardEdges o :=
  ite_eq_left hfwd

@[simp]
theorem backwardEdges_cons_of_ne {e : β} (h : G.IsLink e x y) (q : G.Walk y z)
    (hbwd : ¬ ((o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = y)) :
    (cons e h q).backwardEdges o = e :: q.backwardEdges o :=
  ite_eq_right hbwd

@[simp, grind =]
theorem forwardEdges_append (p : G.Walk x y) (q : G.Walk y z) (o : G.Orientation) :
    (p.append q).forwardEdges o = p.forwardEdges o ++ q.forwardEdges o := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp [cons_append, hfwd, ih]
    · simp [cons_append, hfwd, ih]

@[simp, grind =]
theorem backwardEdges_append (p : G.Walk x y) (q : G.Walk y z) (o : G.Orientation) :
    (p.append q).backwardEdges o = p.backwardEdges o ++ q.backwardEdges o := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp [cons_append, hfwd, ih]
    · simp [cons_append, hfwd, ih]

/-- `p.forwardEdges o` is a sublist of `p.edges`. -/
theorem forwardEdges_sublist_edges (p : G.Walk x y) (o : G.Orientation) :
    List.Sublist (p.forwardEdges o) p.edges := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp only [forwardEdges_cons_of_eq h p hfwd, edges_cons]
      exact ih.cons_cons e
    · simp only [forwardEdges_cons_of_ne h p hfwd, edges_cons]
      exact ih.cons e

/-- `p.backwardEdges o` is a sublist of `p.edges`. -/
theorem backwardEdges_sublist_edges (p : G.Walk x y) (o : G.Orientation) :
    List.Sublist (p.backwardEdges o) p.edges := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp only [backwardEdges_cons_of_eq h p hfwd, edges_cons]
      exact ih.cons e
    · simp only [backwardEdges_cons_of_ne h p hfwd, edges_cons]
      exact ih.cons_cons e

/-- Every edge of `p.forwardEdges o` belongs to `p.edges`. -/
theorem forwardEdges_subset_edges (p : G.Walk x y) (o : G.Orientation) :
    p.forwardEdges o ⊆ p.edges :=
  (p.forwardEdges_sublist_edges o).subset

/-- Every edge of `p.backwardEdges o` belongs to `p.edges`. -/
theorem backwardEdges_subset_edges (p : G.Walk x y) (o : G.Orientation) :
    p.backwardEdges o ⊆ p.edges :=
  (p.backwardEdges_sublist_edges o).subset

/-- Every edge traversed by `p` lies in `p.forwardEdges o` or `p.backwardEdges o`. -/
theorem mem_edges_iff_mem_forwardEdges_or_backwardEdges (p : G.Walk x y) (o : G.Orientation)
    {e : β} : e ∈ p.edges ↔ e ∈ p.forwardEdges o ∨ e ∈ p.backwardEdges o := by
  induction p with
  | nil => simp
  | @cons x w y f hf p ih =>
    simp only [edges_cons, List.mem_cons]
    by_cases hfwd : (o.tail ⟨f, hf.edge_mem⟩).val = x ∧ (o.head ⟨f, hf.edge_mem⟩).val = w
    · simp only [forwardEdges_cons_of_eq hf p hfwd, backwardEdges_cons_of_eq hf p hfwd,
        List.mem_cons, ih]
      tauto
    · simp only [forwardEdges_cons_of_ne hf p hfwd, backwardEdges_cons_of_ne hf p hfwd,
        List.mem_cons, ih]
      tauto

/-- In any trail `p`, the sets of forward and backward edges are disjoint. -/
theorem IsTrail.disjoint_forwardEdges_backwardEdges {p : G.Walk x y} (hp : p.IsTrail)
    (o : G.Orientation) :
    Disjoint {e | e ∈ p.forwardEdges o} {e | e ∈ p.backwardEdges o} := by
  induction p with
  | nil => simp
  | @cons x w y f hf p ih =>
    rw [isTrail_cons] at hp
    have hdisj := ih hp.1
    rw [Set.disjoint_left] at hdisj ⊢
    intro e he_fwd he_bwd
    simp only [Set.mem_ofPred_eq] at he_fwd he_bwd
    by_cases hfwd : (o.tail ⟨f, hf.edge_mem⟩).val = x ∧ (o.head ⟨f, hf.edge_mem⟩).val = w
    · rw [forwardEdges_cons_of_eq hf p hfwd, List.mem_cons] at he_fwd
      rw [backwardEdges_cons_of_eq hf p hfwd] at he_bwd
      rcases he_fwd with rfl | hef
      · exact hp.2 (p.backwardEdges_subset_edges o he_bwd)
      · exact hdisj hef he_bwd
    · rw [forwardEdges_cons_of_ne hf p hfwd] at he_fwd
      rw [backwardEdges_cons_of_ne hf p hfwd, List.mem_cons] at he_bwd
      rcases he_bwd with rfl | heb
      · exact hp.2 (p.forwardEdges_subset_edges o he_fwd)
      · exact hdisj he_fwd heb

/-- A walk follows orientation `o` if and only if it has no backward edges. -/
theorem followsOrientation_iff_backwardEdges_eq_nil (p : G.Walk x y) (o : G.Orientation) :
    p.FollowsOrientation o ↔ p.backwardEdges o = [] := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    rw [followsOrientation_cons, ih]
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp [hfwd]
    · rw [backwardEdges_cons_of_ne h p hfwd]
      exact ⟨fun ⟨ht, hh, _⟩ ↦ (hfwd ⟨ht, hh⟩).elim, fun hnil ↦ by simp at hnil⟩

/-- A walk follows orientation `o` if and only if all of its edges are forward edges. -/
theorem followsOrientation_iff_forwardEdges_eq_edges (p : G.Walk x y) (o : G.Orientation) :
    p.FollowsOrientation o ↔ p.forwardEdges o = p.edges := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    rw [followsOrientation_cons, ih, edges_cons]
    by_cases hfwd : (o.tail ⟨e, h.edge_mem⟩).val = x ∧ (o.head ⟨e, h.edge_mem⟩).val = w
    · simp [hfwd]
    · rw [forwardEdges_cons_of_ne h p hfwd]
      have hlen : (p.forwardEdges o).length ≤ p.edges.length :=
        (p.forwardEdges_sublist_edges o).length_le
      have hne : p.forwardEdges o ≠ e :: p.edges := fun heq ↦ by
        have hc := congrArg List.length heq
        simp only [List.length_cons] at hc
        omega
      exact ⟨fun ⟨ht, hh, _⟩ ↦ (hfwd ⟨ht, hh⟩).elim, fun hcon ↦ (hne hcon).elim⟩

/-- If a walk has no forward edges, its reversal follows the orientation `o`. -/
theorem reverse_followsOrientation_of_forwardEdges_eq_nil {p : G.Walk x y}
    (h : p.forwardEdges o = []) : p.reverse.FollowsOrientation o := by
  induction p with
  | nil => simp
  | @cons x w y e he p ih =>
    by_cases hfwd : (o.tail ⟨e, he.edge_mem⟩).val = x ∧ (o.head ⟨e, he.edge_mem⟩).val = w
    · simp [hfwd] at h
    · rw [forwardEdges_cons_of_ne he p hfwd] at h
      have hswap : (o.tail ⟨e, he.edge_mem⟩).val = w ∧ (o.head ⟨e, he.edge_mem⟩).val = x := by
        rcases (o.isLink ⟨e, he.edge_mem⟩).eq_and_eq_or_eq_and_eq he with h1 | h2
        · exact (hfwd h1).elim
        · exact h2
      rw [reverse_cons, followsOrientation_append, IsLink.followsOrientation_toWalk_iff]
      exact ⟨ih h, hswap⟩

private lemma followsOrientation_copy {x' y' : α} {p : G.Walk x y} (hx : x = x') (hy : y = y') :
    (p.copy hx hy).FollowsOrientation o ↔ p.FollowsOrientation o := by
  subst x' y'
  simp

private lemma followsOrientation_copy_nil {u v : α} (h : u = v) :
    ((Walk.nil : G.Walk u u).copy rfl h).FollowsOrientation o := by
  subst h
  simp

/-- **Telescoping incidence-vector sum along a walk**: for any walk `p : G.Walk x y` and
orientation `o : G.Orientation`, the sum of `o.incidenceVec` over forward edges minus the sum over
backward edges equals `Finsupp.single y 1 - Finsupp.single x 1`. -/
theorem sum_incidenceVec_forwardEdges_sub_backwardEdges (p : G.Walk x y) (o : G.Orientation) :
    ((p.forwardEdges o).map o.incidenceVec).sum -
        ((p.backwardEdges o).map o.incidenceVec).sum =
      Finsupp.single y 1 - Finsupp.single x 1 := by
  induction p with
  | nil => simp
  | @cons x w y e h p ih =>
    have heE : e ∈ E(G) := h.edge_mem
    by_cases hfwd : (o.tail ⟨e, heE⟩).val = x ∧ (o.head ⟨e, heE⟩).val = w
    · have hvec : o.incidenceVec e = Finsupp.single w 1 - Finsupp.single x 1 := by
        rw [o.incidenceVec_of_mem heE, hfwd.1, hfwd.2]
      simp only [forwardEdges_cons_of_eq h p hfwd, backwardEdges_cons_of_eq h p hfwd,
        List.map_cons, List.sum_cons]
      rw [add_sub_assoc, ih, hvec]
      abel
    · have hswap : (o.tail ⟨e, heE⟩).val = w ∧ (o.head ⟨e, heE⟩).val = x := by
        rcases (o.isLink ⟨e, heE⟩).eq_and_eq_or_eq_and_eq h with h1 | h2
        · exact (hfwd h1).elim
        · exact h2
      have hvec : o.incidenceVec e = Finsupp.single x 1 - Finsupp.single w 1 := by
        rw [o.incidenceVec_of_mem heE, hswap.1, hswap.2]
      simp only [forwardEdges_cons_of_ne h p hfwd, backwardEdges_cons_of_ne h p hfwd,
        List.map_cons, List.sum_cons]
      rw [sub_add_eq_sub_sub, sub_right_comm, ih, hvec]
      abel

private lemma list_map_sum_eq_sum_toFinset [DecidableEq β] {L : List β} (hL : L.Nodup)
    (f : β → α →₀ ℚ) :
    (L.map f).sum = ∑ e ∈ L.toFinset, f e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hL.1), ih hL.2]

/-- **Telescoping finsum along a trail**: for any trail `p : G.Walk x y` and coefficient map
`c : β → ℚ` taking value `1` on forward edges, `-1` on backward edges, and `0` off `p.edges`,
`∑ᶠ e, c e • o.incidenceVec e = Finsupp.single y 1 - Finsupp.single x 1`. -/
theorem IsTrail.finsum_signed_incidenceVec {p : G.Walk x y} (hp : p.IsTrail)
    (o : G.Orientation) {c : β → ℚ}
    (hfwd : ∀ e ∈ p.forwardEdges o, c e = 1)
    (hbwd : ∀ e ∈ p.backwardEdges o, c e = -1)
    (hout : ∀ e ∉ p.edges, c e = 0) :
    ∑ᶠ e, c e • o.incidenceVec e = Finsupp.single y 1 - Finsupp.single x 1 := by
  classical
  have hsupp : Function.support (fun e ↦ c e • o.incidenceVec e) ⊆
      (p.edges.toFinset : Set β) := by
    intro e he
    simp only [Function.mem_support, ne_eq, smul_eq_zero, not_or] at he
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
      (by_contra fun hnot ↦ he.1 (hout e hnot)))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hnodup_edges : p.edges.Nodup := (isTrail_def p).mp hp
  have hnodup_fwd : (p.forwardEdges o).Nodup :=
    (p.forwardEdges_sublist_edges o).nodup hnodup_edges
  have hnodup_bwd : (p.backwardEdges o).Nodup :=
    (p.backwardEdges_sublist_edges o).nodup hnodup_edges
  have hdisj_fin : Disjoint (p.forwardEdges o).toFinset (p.backwardEdges o).toFinset := by
    rw [Finset.disjoint_left]
    intro e hf hb
    exact Set.disjoint_left.mp (hp.disjoint_forwardEdges_backwardEdges o)
      (List.mem_toFinset.mp hf) (List.mem_toFinset.mp hb)
  have hunion : p.edges.toFinset =
      (p.forwardEdges o).toFinset ∪ (p.backwardEdges o).toFinset := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_union]
    exact p.mem_edges_iff_mem_forwardEdges_or_backwardEdges o
  rw [hunion, Finset.sum_union hdisj_fin]
  have hsum_fwd : ∑ e ∈ (p.forwardEdges o).toFinset, c e • o.incidenceVec e =
      ((p.forwardEdges o).map o.incidenceVec).sum := by
    rw [list_map_sum_eq_sum_toFinset hnodup_fwd]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hfwd e (List.mem_toFinset.mp he), one_smul]
  have hsum_bwd : ∑ e ∈ (p.backwardEdges o).toFinset, c e • o.incidenceVec e =
      -((p.backwardEdges o).map o.incidenceVec).sum := by
    rw [list_map_sum_eq_sum_toFinset hnodup_bwd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e he ↦ by
      rw [hbwd e (List.mem_toFinset.mp he), neg_one_smul]
  rw [hsum_fwd, hsum_bwd, ← sub_eq_add_neg]
  exact p.sum_incidenceVec_forwardEdges_sub_backwardEdges o

end ForwardBackward

end Walk

/-! ### 3. Vector Matroid Representation of the Cycle Matroid -/

namespace Orientation

section VectorMatroidBridge

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- For every subset `I ⊆ E(G)` (without finiteness hypotheses), `o.incidenceVec` is
`ℚ`-linearly independent on `I` if and only if `G.restrict I` is a forest. -/
theorem linearIndepOn_incidenceVec_iff (o : G.Orientation) {I : Set β} (hIE : I ⊆ E(G)) :
    LinearIndepOn ℚ o.incidenceVec I ↔ (G.restrict I).IsForest := by
  classical
  constructor
  · intro hli
    rw [isForest_def]
    intro u p hp
    let q : G.Walk u u := p.mapLe restrict_le
    have hq : q.IsCycle := (Walk.isCycle_mapLe restrict_le p).mpr hp
    have hq_edges_I : ∀ e ∈ q.edges, e ∈ I := fun e he ↦ by
      rw [Walk.edges_mapLe_eq_edges] at he
      exact (p.edges_subset_edgeSet he).2
    let c : β → ℚ := fun e ↦
      if e ∈ q.forwardEdges o then 1 else if e ∈ q.backwardEdges o then -1 else 0
    have hsum_finsum : ∑ᶠ e, c e • o.incidenceVec e = 0 := by
      have htel := hq.isTrail.finsum_signed_incidenceVec o (c := c)
        (fun e he ↦ ite_eq_left he)
        (fun e he ↦ by
          have hn : e ∉ q.forwardEdges o :=
            fun hf ↦ Set.disjoint_left.mp (hq.isTrail.disjoint_forwardEdges_backwardEdges o) hf he
          dsimp [c]; rw [ite_eq_right hn, ite_eq_left he])
        (fun e he ↦ by
          have h1 : e ∉ q.forwardEdges o := fun hf ↦ he (q.forwardEdges_subset_edges o hf)
          have h2 : e ∉ q.backwardEdges o := fun hb ↦ he (q.backwardEdges_subset_edges o hb)
          dsimp [c]; rw [ite_eq_right h1, ite_eq_right h2])
      simpa only [sub_self] using htel
    have hq_ne : q.edges ≠ [] := fun he ↦
      hq.ne_nil (Walk.eq_nil_iff_nil.mpr (Walk.edges_eq_nil.mp he))
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil q.edges hq_ne
    have hsupp_I : Function.support (fun e ↦ c e • o.incidenceVec e) ⊆ (q.edges.toFinset : Set β) :=
      fun e he ↦ by
        simp only [Function.mem_support, ne_eq, smul_eq_zero, not_or] at he
        refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (by_contra fun hnot ↦ he.1 ?_))
        have h1 : e ∉ q.forwardEdges o := fun hf ↦ hnot (q.forwardEdges_subset_edges o hf)
        have h2 : e ∉ q.backwardEdges o := fun hb ↦ hnot (q.backwardEdges_subset_edges o hb)
        dsimp [c]; rw [ite_eq_right h1, ite_eq_right h2]
    rw [finsum_eq_sum_of_support_subset _ hsupp_I] at hsum_finsum
    have htI : (q.edges.toFinset : Set β) ⊆ I := fun e he ↦ hq_edges_I e (List.mem_toFinset.mp he)
    have hc_zero := linearIndepOn_iff'.mp hli q.edges.toFinset c htI hsum_finsum e₀
      (List.mem_toFinset.mpr he₀)
    rcases (q.mem_edges_iff_mem_forwardEdges_or_backwardEdges o).mp he₀ with hf | hb
    · simp [c, hf] at hc_zero
    · have hnf : e₀ ∉ q.forwardEdges o :=
        fun hf ↦ Set.disjoint_left.mp (hq.isTrail.disjoint_forwardEdges_backwardEdges o) hf hb
      simp [c, hnf, hb] at hc_zero
  · intro hF
    rw [linearIndepOn_iff']
    intro t g htI hsum e₀ he₀t
    have he₀I : e₀ ∈ I := htI he₀t
    have he₀E : e₀ ∈ E(G) := hIE he₀I
    let u : α := (o.tail ⟨e₀, he₀E⟩).val
    let v : α := (o.head ⟨e₀, he₀E⟩).val
    let H : Graph α β := (G.restrict I).deleteEdges {e₀}
    let f : α → ℚ := fun z ↦ if H.Reachable v z then 1 else 0
    have hl : (G.restrict I).IsLink e₀ u v := ⟨he₀I, o.isLink ⟨e₀, he₀E⟩⟩
    have hbr : (G.restrict I).IsBridge e₀ :=
      isForest_iff_forall_isBridge.mp hF ⟨he₀E, he₀I⟩
    have hnr : ¬ H.Reachable u v := hl.isBridge_iff_not_reachable_deleteEdges.mp hbr
    have hvu : ¬ H.Reachable v u := fun h ↦ hnr h.symm
    have hvv : H.Reachable v v := Reachable.refl (by simpa [H] using hl.right_mem)
    have hlin := congrArg (Finsupp.linearCombination ℚ f) hsum
    rw [map_sum, map_zero] at hlin
    have hzero_other :
        ∀ e ∈ t, e ≠ e₀ → Finsupp.linearCombination ℚ f (g e • o.incidenceVec e) = 0 := by
      intro e het hee₀
      have heI : e ∈ I := htI het
      have heE : e ∈ E(G) := hIE heI
      have hlinkH : H.IsLink e (o.tail ⟨e, heE⟩).val (o.head ⟨e, heE⟩).val := by
        rw [deleteEdges_isLink, restrict_isLink]
        exact ⟨⟨heI, o.isLink ⟨e, heE⟩⟩, hee₀⟩
      have hreach_iff : H.Reachable v (o.head ⟨e, heE⟩).val ↔
          H.Reachable v (o.tail ⟨e, heE⟩).val :=
        ⟨fun h ↦ h.trans hlinkH.reachable.symm, fun h ↦ h.trans hlinkH.reachable⟩
      have hf_eq : f (o.head ⟨e, heE⟩).val = f (o.tail ⟨e, heE⟩).val := by
        simp only [f, hreach_iff]
      rw [map_smul, o.linearCombination_incidenceVec_of_mem heE f, hf_eq, sub_self, smul_zero]
    have hsum_single : ∑ e ∈ t, Finsupp.linearCombination ℚ f (g e • o.incidenceVec e) =
        Finsupp.linearCombination ℚ f (g e₀ • o.incidenceVec e₀) :=
      Finset.sum_eq_single e₀ (fun e het hee₀ ↦ hzero_other e het hee₀)
        (fun hnot ↦ (hnot he₀t).elim)
    rw [hsum_single, map_smul, o.linearCombination_incidenceVec_of_mem he₀E f] at hlin
    have hfv : f v = 1 := ite_eq_left hvv
    have hfu : f u = 0 := ite_eq_right hvu
    change g e₀ * (f v - f u) = 0 at hlin
    rw [hfv, hfu, sub_zero, mul_one] at hlin
    exact hlin

/-- **Rational Vector Representation of the Cycle Matroid**: for every multigraph `G` (without
finiteness assumptions) and every orientation `o : G.Orientation`, the rational vector matroid
`Matroid.vectorMatroid ℚ o.incidenceVec E(G)` coincides with `G.cycleMatroid`. -/
@[simp, grind =]
theorem vectorMatroid_incidenceVec_eq_cycleMatroid (o : G.Orientation) :
    Matroid.vectorMatroid ℚ o.incidenceVec E(G) = G.cycleMatroid := by
  refine Matroid.ext_indep (by simp) fun I hIE ↦ ?_
  rw [Matroid.vectorMatroid_ground] at hIE
  rw [Matroid.vectorMatroid_indep_iff_linearIndepOn, G.cycleMatroid_indep_iff,
    and_congr_right fun _ ↦ o.linearIndepOn_incidenceVec_iff hIE]

end VectorMatroidBridge

/-! ### 4. Graphic Signed-Circuit Oriented Matroids and Cycle Circuits -/

section GraphicSignedMatroid

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The **graphic signed-circuit oriented matroid** associated with an orientation
`o : G.Orientation` on a multigraph `G` with finite edge set `hE : E(G).Finite`, defined as the
rational vector oriented matroid `OrientedMatroid.vectorSignedMatroid ℚ o.incidenceVec E(G) hE`. -/
noncomputable def graphicSignedMatroid (o : G.Orientation) (hE : E(G).Finite) :
    OrientedMatroid.SignedMatroid β :=
  OrientedMatroid.vectorSignedMatroid ℚ o.incidenceVec E(G) hE

/-- Unfolded definition of `Graph.Orientation.graphicSignedMatroid`. -/
theorem graphicSignedMatroid_def (o : G.Orientation) (hE : E(G).Finite) :
    o.graphicSignedMatroid hE =
      OrientedMatroid.vectorSignedMatroid ℚ o.incidenceVec E(G) hE := rfl

/-- The ground set of `o.graphicSignedMatroid hE` is `E(G)`. -/
@[simp, grind =]
theorem graphicSignedMatroid_ground (o : G.Orientation) (hE : E(G).Finite) :
    (o.graphicSignedMatroid hE).E = E(G) := rfl

/-- The underlying unoriented matroid `(o.graphicSignedMatroid hE).toMatroid` coincides with
`G.cycleMatroid`. -/
@[simp, grind =]
theorem graphicSignedMatroid_toMatroid_eq (o : G.Orientation) (hE : E(G).Finite) :
    (o.graphicSignedMatroid hE).toMatroid = G.cycleMatroid := by
  rw [graphicSignedMatroid_def, OrientedMatroid.vectorSignedMatroid_toMatroid_eq,
    o.vectorMatroid_incidenceVec_eq_cycleMatroid]

/-- A subset `I` is independent in `o.graphicSignedMatroid hE` iff `I ⊆ E(G)` and `G.restrict I`
is a forest. -/
@[simp, grind =]
theorem graphicSignedMatroid_indep_iff (o : G.Orientation) (hE : E(G).Finite) {I : Set β} :
    (o.graphicSignedMatroid hE).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  rw [← OrientedMatroid.SignedMatroid.toMatroid_indep_iff,
    o.graphicSignedMatroid_toMatroid_eq hE, G.cycleMatroid_indep_iff]

/-- A subset `B` is a basis of `(o.graphicSignedMatroid hE).toMatroid` iff `B ⊆ E(G)` and
`G.restrict B` is a spanning forest of `G`. -/
theorem graphicSignedMatroid_isBase_iff (o : G.Orientation) (hE : E(G).Finite) {B : Set β} :
    (o.graphicSignedMatroid hE).toMatroid.IsBase B ↔
      B ⊆ E(G) ∧ (G.restrict B).IsSpanningForest G := by
  rw [o.graphicSignedMatroid_toMatroid_eq hE, G.cycleMatroid_isBase_iff]

end GraphicSignedMatroid

end Orientation

namespace Connected

/-- On a connected multigraph `G`, a subset `B` is a basis of
`(o.graphicSignedMatroid hE).toMatroid` iff `B ⊆ E(G)` and `G.restrict B` is a spanning tree
of `G`. -/
theorem graphicSignedMatroid_isBase_iff {α : Type u} {β : Type v} {G : Graph α β}
    (hG : G.Connected) (o : Orientation G) (hE : E(G).Finite) {B : Set β} :
    (o.graphicSignedMatroid hE).toMatroid.IsBase B ↔
      B ⊆ E(G) ∧ (G.restrict B).IsSpanningTree G := by
  rw [o.graphicSignedMatroid_toMatroid_eq hE, hG.cycleMatroid_isBase_iff]

end Connected

namespace Orientation

section GraphicSignedMatroid

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The **signed cycle set** associated with a cycle `p : G.Walk u u` (`hp : p.IsCycle`) under
orientation `o`: its positive part consists of the forward edges `p.forwardEdges o` and its
negative part consists of the backward edges `p.backwardEdges o`. In particular, a self-loop `e`
produces `pos = {e}, neg = ∅`, and its negation produces `pos = ∅, neg = {e}`. -/
noncomputable def cycleSignedSet (o : G.Orientation) {u : α} (p : G.Walk u u)
    (hp : p.IsCycle) : OrientedMatroid.SignedSet β where
  pos := {e | e ∈ p.forwardEdges o}
  neg := {e | e ∈ p.backwardEdges o}
  disjoint := hp.isTrail.disjoint_forwardEdges_backwardEdges o

/-- Unfolded definition of `Graph.Orientation.cycleSignedSet`. -/
theorem cycleSignedSet_def (o : G.Orientation) {u : α} (p : G.Walk u u) (hp : p.IsCycle) :
    o.cycleSignedSet p hp =
      ⟨{e | e ∈ p.forwardEdges o}, {e | e ∈ p.backwardEdges o},
        hp.isTrail.disjoint_forwardEdges_backwardEdges o⟩ := rfl

@[simp, grind =]
theorem cycleSignedSet_pos (o : G.Orientation) {u : α} (p : G.Walk u u) (hp : p.IsCycle) :
    (o.cycleSignedSet p hp).pos = {e | e ∈ p.forwardEdges o} := rfl

@[simp, grind =]
theorem cycleSignedSet_neg (o : G.Orientation) {u : α} (p : G.Walk u u) (hp : p.IsCycle) :
    (o.cycleSignedSet p hp).neg = {e | e ∈ p.backwardEdges o} := rfl

@[simp, grind =]
theorem cycleSignedSet_support (o : G.Orientation) {u : α} (p : G.Walk u u) (hp : p.IsCycle) :
    (o.cycleSignedSet p hp).support = {e | e ∈ p.edges} := by
  ext e
  simp only [OrientedMatroid.SignedSet.mem_support_iff, cycleSignedSet_pos, cycleSignedSet_neg,
    Set.mem_ofPred_eq]
  exact (p.mem_edges_iff_mem_forwardEdges_or_backwardEdges o).symm

/-- For a self-loop `hl : G.IsLoopAt e u`, the signed cycle set of `hl'.toWalk` has positive part
`{e}` and empty negative part. -/
theorem cycleSignedSet_toWalk_isLoopAt (o : G.Orientation) {e : β} {u : α}
    (hl : G.IsLoopAt e u) :
    (o.cycleSignedSet (isLink_self_iff.mpr hl).toWalk
        (isLink_self_iff.mpr hl).isCycle_toWalk).pos = {e} ∧
      (o.cycleSignedSet (isLink_self_iff.mpr hl).toWalk
        (isLink_self_iff.mpr hl).isCycle_toWalk).neg = ∅ := by
  let hl' : G.IsLink e u u := isLink_self_iff.mpr hl
  have he : e ∈ E(G) := hl.edge_mem
  have hxy : (o.tail ⟨e, he⟩).val = u ∧ (o.head ⟨e, he⟩).val = u := by
    rcases (o.isLink ⟨e, he⟩).eq_and_eq_or_eq_and_eq hl' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  rw [cycleSignedSet_pos, cycleSignedSet_neg, hl'.toWalk_eq_cons,
    Walk.forwardEdges_cons_of_eq hl' .nil hxy,
    Walk.backwardEdges_cons_of_eq hl' .nil hxy,
    Walk.forwardEdges_nil, Walk.backwardEdges_nil]
  constructor <;> ext f <;> simp

/-- Every signed cycle set `o.cycleSignedSet p hp` of a cycle based at `u ∈ V(G)` is a signed
circuit of `o.graphicSignedMatroid hE`. -/
theorem cycleSignedSet_isCircuit (o : G.Orientation) (hE : E(G).Finite) {u : α}
    (hu : u ∈ V(G)) (p : G.Walk u u) (hp : p.IsCycle) :
    (o.graphicSignedMatroid hE).IsCircuit (o.cycleSignedSet p hp) := by
  classical
  rw [graphicSignedMatroid_def, OrientedMatroid.vectorSignedMatroid_isCircuit_iff,
    OrientedMatroid.isVectorSignedCircuit_iff, cycleSignedSet_support,
    o.vectorMatroid_incidenceVec_eq_cycleMatroid]
  refine ⟨fun _ he ↦ p.edges_subset_edgeSet he,
    G.cycleMatroid_isCircuit_iff.mpr ⟨u, hu, p, hp, rfl⟩, ?_⟩
  let c : β → ℚ := fun e ↦
    if e ∈ p.forwardEdges o then 1 else if e ∈ p.backwardEdges o then -1 else 0
  refine ⟨c, fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rw [cycleSignedSet_pos, Set.mem_ofPred_eq] at he
    simp [c, he]
  · rw [cycleSignedSet_neg, Set.mem_ofPred_eq] at he
    have hnf : e ∉ p.forwardEdges o :=
      fun hf ↦ Set.disjoint_left.mp (hp.isTrail.disjoint_forwardEdges_backwardEdges o) hf he
    simp [c, hnf, he]
  · rw [Set.mem_ofPred_eq] at he
    have h1 : e ∉ p.forwardEdges o := fun hf ↦ he (p.forwardEdges_subset_edges o hf)
    have h2 : e ∉ p.backwardEdges o := fun hb ↦ he (p.backwardEdges_subset_edges o hb)
    simp [c, h1, h2]
  · have htel := hp.isTrail.finsum_signed_incidenceVec o (c := c)
      (fun e he ↦ ite_eq_left he)
      (fun e he ↦ by
        have hnf : e ∉ p.forwardEdges o :=
          fun hf ↦ Set.disjoint_left.mp (hp.isTrail.disjoint_forwardEdges_backwardEdges o) hf he
        dsimp [c]; rw [ite_eq_right hnf, ite_eq_left he])
      (fun e he ↦ by
        have h1 : e ∉ p.forwardEdges o := fun hf ↦ he (p.forwardEdges_subset_edges o hf)
        have h2 : e ∉ p.backwardEdges o := fun hb ↦ he (p.backwardEdges_subset_edges o hb)
        dsimp [c]; rw [ite_eq_right h1, ite_eq_right h2])
    simpa only [sub_self] using htel

/-- **Exact Signed-Circuit Classification for Graphic Oriented Matroids**: a signed set `C` is a
signed circuit of `o.graphicSignedMatroid hE` if and only if `C = o.cycleSignedSet p hp` or
`C = -o.cycleSignedSet p hp` for some cycle `p : G.Walk u u` based at an actual vertex
`u ∈ V(G)`. -/
theorem graphicSignedMatroid_isCircuit_iff (o : G.Orientation) (hE : E(G).Finite)
    {C : OrientedMatroid.SignedSet β} :
    (o.graphicSignedMatroid hE).IsCircuit C ↔
      ∃ u ∈ V(G), ∃ (p : G.Walk u u) (hp : p.IsCycle),
        C = o.cycleSignedSet p hp ∨ C = -o.cycleSignedSet p hp := by
  constructor
  · intro hC
    have hsupp_circ : G.cycleMatroid.IsCircuit C.support := by
      rw [← o.graphicSignedMatroid_toMatroid_eq hE]
      exact hC.toMatroid_isCircuit
    obtain ⟨u, hu, p, hp, hpeq⟩ := G.cycleMatroid_isCircuit_iff.mp hsupp_circ
    have hC₀ : (o.graphicSignedMatroid hE).IsCircuit (o.cycleSignedSet p hp) :=
      o.cycleSignedSet_isCircuit hE hu p hp
    have hsupp_eq : C.support = (o.cycleSignedSet p hp).support := by
      rw [cycleSignedSet_support, hpeq]
    exact ⟨u, hu, p, hp, OrientedMatroid.SignedMatroid.eq_or_eq_neg_of_support_eq hC hC₀ hsupp_eq⟩
  · rintro ⟨u, hu, p, hp, rfl | rfl⟩
    · exact o.cycleSignedSet_isCircuit hE hu p hp
    · exact (OrientedMatroid.SignedMatroid.isCircuit_neg_iff).mpr
        (o.cycleSignedSet_isCircuit hE hu p hp)

end GraphicSignedMatroid

/-! ### 5. Directed-Path Characterization of Anchored Fundamental Circuits -/

section GraphicDirectedPath

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma isPath_append_of_isCycle_split {w x y : α} {e : β}
    {h : G.IsLink e x y} {q₁ : G.Walk w x} {q₂ : G.Walk y w}
    (hq : (q₁.append (.cons e h q₂)).IsCycle) :
    (q₂.append q₁).IsPath ∧ e ∉ (q₂.append q₁).edges := by
  have hnodup_edges : (q₁.edges ++ e :: q₂.edges).Nodup := by
    simpa only [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] using hq.isTrail
  have he_not_q₁ : e ∉ q₁.edges :=
    fun h1 ↦ List.disjoint_of_nodup_append hnodup_edges h1 List.mem_cons_self
  have he_not_q₂ : e ∉ q₂.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
  have hp_drop : (q₁.append (.cons e h q₂)).support.dropLast.Nodup :=
    ((q₁.append (.cons e h q₂)).tail_support_perm_dropLast_support.nodup_iff).mp
      hq.support_tail_nodup
  have hdrop_eq : (q₁.append (.cons e h q₂)).support.dropLast =
      q₁.support ++ q₂.support.dropLast := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons,
      List.dropLast_append_of_ne_nil q₂.support_ne_nil]
  rw [hdrop_eq] at hp_drop
  have hr_path : (q₂.append q₁).IsPath := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
    exact (List.perm_append_comm.nodup_iff).mp hp_drop
  refine ⟨hr_path, ?_⟩
  rw [Walk.edges_append, List.mem_append, not_or]
  exact ⟨he_not_q₂, he_not_q₁⟩

private lemma list_eq_nil_of_forall_eq_of_notMem {L : List β} {e : β}
    (hsub : ∀ g ∈ L, g = e) (hne : e ∉ L) : L = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun g hg ↦ hne (hsub g hg ▸ hg)

private lemma directed_path_of_neg_eq_singleton_nonloop (o : G.Orientation) (hE : E(G).Finite)
    {e : β} {B : Set β} (hB_mat : (o.graphicSignedMatroid hE).toMatroid.IsBase B)
    (he : e ∈ E(G) \ B)
    (hC_neg : ((o.graphicSignedMatroid hE).anchoredFundCircuit e B).neg = {e})
    (huv : (o.tail ⟨e, he.1⟩).val ≠ (o.head ⟨e, he.1⟩).val) :
    ∃ p : G.Walk (o.tail ⟨e, he.1⟩).val (o.head ⟨e, he.1⟩).val,
      p.IsPath ∧ (∀ g ∈ p.edges, g ∈ B) ∧ p.FollowsOrientation o := by
  let u : α := (o.tail ⟨e, he.1⟩).val
  let v : α := (o.head ⟨e, he.1⟩).val
  let C := (o.graphicSignedMatroid hE).anchoredFundCircuit e B
  have hC_circ : (o.graphicSignedMatroid hE).IsCircuit C :=
    (o.graphicSignedMatroid hE).anchoredFundCircuit_isCircuit hB_mat he
  have hC_sub : C.support ⊆ insert e B :=
    (o.graphicSignedMatroid hE).anchoredFundCircuit_spec hB_mat he |>.2.1
  obtain ⟨_, _, q, hq, hC_eq⟩ := (o.graphicSignedMatroid_isCircuit_iff hE).mp hC_circ
  have he_mem_q : e ∈ q.edges := by
    have he_supp : e ∈ C.support := by
      rw [OrientedMatroid.SignedSet.mem_support_iff, hC_neg]
      exact Or.inr rfl
    rcases hC_eq with hpos_eq | hneg_eq
    · rw [hpos_eq, cycleSignedSet_support] at he_supp; exact he_supp
    · rw [hneg_eq, OrientedMatroid.SignedSet.support_neg, cycleSignedSet_support] at he_supp
      exact he_supp
  obtain ⟨x, y, hxy, q₁, q₂, rfl⟩ := Walk.mem_edges_iff_exists_append.mp he_mem_q
  obtain ⟨hr_path, he_not_r⟩ := isPath_append_of_isCycle_split hq
  have hr_sub_B : ∀ g ∈ (q₂.append q₁).edges, g ∈ B := by
    intro g hg
    have hg_ne : g ≠ e := fun hge ↦ he_not_r (hge ▸ hg)
    have hg_q : g ∈ (q₁.append (.cons e hxy q₂)).edges := by
      rw [Walk.edges_append, List.mem_append] at hg
      rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
      exact hg.elim (fun h2 ↦ Or.inr (Or.inr h2)) Or.inl
    have hg_supp : g ∈ C.support := by
      rcases hC_eq with hpos_eq | hneg_eq
      · rw [hpos_eq, cycleSignedSet_support]; exact hg_q
      · rw [hneg_eq, OrientedMatroid.SignedSet.support_neg, cycleSignedSet_support]; exact hg_q
    exact (Set.mem_insert_iff.mp (hC_sub hg_supp)).resolve_left hg_ne
  rcases hxy.eq_and_eq_or_eq_and_eq (o.isLink ⟨e, he.1⟩) with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
  · have hfwd_step : (o.tail ⟨e, he.1⟩).val = x ∧ (o.head ⟨e, he.1⟩).val = y :=
      ⟨hxu.symm, hyv.symm⟩
    have he_fwd : e ∈ (q₁.append (.cons e hxy q₂)).forwardEdges o := by
      rw [Walk.forwardEdges_append, Walk.forwardEdges_cons_of_eq hxy q₂ hfwd_step]
      simp
    rcases hC_eq with hpos_eq | hneg_eq
    · exfalso
      have he_bwd : e ∈ (q₁.append (.cons e hxy q₂)).backwardEdges o := by
        have he_Cneg : e ∈ C.neg := hC_neg ▸ rfl
        rwa [hpos_eq, cycleSignedSet_neg] at he_Cneg
      exact Set.disjoint_left.mp (hq.isTrail.disjoint_forwardEdges_backwardEdges o) he_fwd he_bwd
    · have hfwd_eq : (q₁.append (.cons e hxy q₂)).forwardEdges o =
          q₁.forwardEdges o ++ e :: q₂.forwardEdges o := by
        rw [Walk.forwardEdges_append, Walk.forwardEdges_cons_of_eq hxy q₂ hfwd_step]
      have hfwd_only_e : ∀ g ∈ (q₁.append (.cons e hxy q₂)).forwardEdges o, g = e := fun g hg ↦ by
        have hg_Cneg : g ∈ C.neg := by
          rw [hneg_eq, OrientedMatroid.SignedSet.neg_neg_eq_pos, cycleSignedSet_pos]; exact hg
        rwa [hC_neg, Set.mem_singleton_iff] at hg_Cneg
      have hq₁_nil : q₁.forwardEdges o = [] := list_eq_nil_of_forall_eq_of_notMem
        (fun g hg ↦ hfwd_only_e g (hfwd_eq ▸ List.mem_append_left _ hg))
        fun he1 ↦ he_not_r (by
          rw [Walk.edges_append]
          exact List.mem_append_right _ (q₁.forwardEdges_subset_edges o he1))
      have hq₂_nil : q₂.forwardEdges o = [] := list_eq_nil_of_forall_eq_of_notMem
        (fun g hg ↦ hfwd_only_e g (hfwd_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
        fun he2 ↦ he_not_r (by
          rw [Walk.edges_append]
          exact List.mem_append_left _ (q₂.forwardEdges_subset_edges o he2))
      have hr_fwd_nil : (q₂.append q₁).forwardEdges o = [] := by
        rw [Walk.forwardEdges_append, hq₂_nil, hq₁_nil, List.append_nil]
      refine ⟨(q₂.append q₁).reverse.copy hxu hyv,
        (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_reverse _).mpr hr_path),
        fun g hg ↦ ?_,
        (Walk.followsOrientation_copy hxu hyv).mpr
          (Walk.reverse_followsOrientation_of_forwardEdges_eq_nil hr_fwd_nil)⟩
      rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at hg
      exact hr_sub_B g hg
  · have hnot_fwd : ¬ ((o.tail ⟨e, he.1⟩).val = x ∧ (o.head ⟨e, he.1⟩).val = y) :=
      fun ⟨ht, _⟩ ↦ huv (ht.trans hxv)
    have he_bwd : e ∈ (q₁.append (.cons e hxy q₂)).backwardEdges o := by
      rw [Walk.backwardEdges_append, Walk.backwardEdges_cons_of_ne hxy q₂ hnot_fwd]; simp
    rcases hC_eq with hpos_eq | hneg_eq
    · have hbwd_eq : (q₁.append (.cons e hxy q₂)).backwardEdges o =
          q₁.backwardEdges o ++ e :: q₂.backwardEdges o := by
        rw [Walk.backwardEdges_append, Walk.backwardEdges_cons_of_ne hxy q₂ hnot_fwd]
      have hbwd_only_e : ∀ g ∈ (q₁.append (.cons e hxy q₂)).backwardEdges o, g = e := fun g hg ↦ by
        have hg_Cneg : g ∈ C.neg := by rw [hpos_eq, cycleSignedSet_neg]; exact hg
        rwa [hC_neg, Set.mem_singleton_iff] at hg_Cneg
      have hq₁_nil : q₁.backwardEdges o = [] := list_eq_nil_of_forall_eq_of_notMem
        (fun g hg ↦ hbwd_only_e g (hbwd_eq ▸ List.mem_append_left _ hg))
        fun he1 ↦ he_not_r (by
          rw [Walk.edges_append]
          exact List.mem_append_right _ (q₁.backwardEdges_subset_edges o he1))
      have hq₂_nil : q₂.backwardEdges o = [] := list_eq_nil_of_forall_eq_of_notMem
        (fun g hg ↦ hbwd_only_e g (hbwd_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
        fun he2 ↦ he_not_r (by
          rw [Walk.edges_append]
          exact List.mem_append_left _ (q₂.backwardEdges_subset_edges o he2))
      have hr_bwd_nil : (q₂.append q₁).backwardEdges o = [] := by
        rw [Walk.backwardEdges_append, hq₂_nil, hq₁_nil, List.append_nil]
      refine ⟨(q₂.append q₁).copy hyu hxv,
        (Walk.isPath_copy _ _ _).mpr hr_path,
        fun g hg ↦ ?_,
        (Walk.followsOrientation_copy hyu hxv).mpr
          ((Walk.followsOrientation_iff_backwardEdges_eq_nil _ o).mpr hr_bwd_nil)⟩
      rw [Walk.edges_copy] at hg
      exact hr_sub_B g hg
    · exfalso
      have he_fwd : e ∈ (q₁.append (.cons e hxy q₂)).forwardEdges o := by
        have he_Cneg : e ∈ C.neg := hC_neg ▸ rfl
        rwa [hneg_eq, OrientedMatroid.SignedSet.neg_neg_eq_pos, cycleSignedSet_pos] at he_Cneg
      exact Set.disjoint_left.mp (hq.isTrail.disjoint_forwardEdges_backwardEdges o) he_fwd he_bwd

/-- **Directed-Path Characterization of Positive-Support Anchored Fundamental Circuits**: for any
multigraph `G` with finite edge set `hE : E(G).Finite`, orientation `o : G.Orientation`, edge
`e : β`, and subset `B : Set β`, `((o.graphicSignedMatroid hE).anchoredFundCircuit e B).neg = {e}`
holds if and only if `B` is a basis of `G.cycleMatroid`, `e ∈ E(G) \ B`, and `G` admits a path `p`
from `(o.tail ⟨e, he.1⟩).1` to `(o.head ⟨e, he.1⟩).1` whose edges lie in `B` and which follows `o`.
Holds uniformly for both self-loops and non-loop edges. -/
theorem graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {B : Set β} :
    ((o.graphicSignedMatroid hE).anchoredFundCircuit e B).neg = {e} ↔
      G.cycleMatroid.IsBase B ∧
        ∃ (he : e ∈ E(G) \ B),
          ∃ p : G.Walk (o.tail ⟨e, he.1⟩).val (o.head ⟨e, he.1⟩).val,
            p.IsPath ∧ (∀ g ∈ p.edges, g ∈ B) ∧ p.FollowsOrientation o := by
  constructor
  · intro hneg
    have hdom := OrientedMatroid.SignedMatroid.anchoredFundCircuit_neg_eq_singleton_iff.mp hneg
    have hB : G.cycleMatroid.IsBase B := by
      simpa only [graphicSignedMatroid_toMatroid_eq] using hdom.1
    have he : e ∈ E(G) \ B := hdom.2.1
    refine ⟨hB, he, ?_⟩
    by_cases huv : (o.tail ⟨e, he.1⟩).val = (o.head ⟨e, he.1⟩).val
    · exact ⟨Walk.nil.copy rfl huv, by simp, fun _ hg ↦ by simp at hg,
        Walk.followsOrientation_copy_nil huv⟩
    · exact directed_path_of_neg_eq_singleton_nonloop o hE hdom.1 he hneg huv
  · rintro ⟨hB, he, p, hp_path, hp_edges, hp_fol⟩
    have hB_mat : (o.graphicSignedMatroid hE).toMatroid.IsBase B := by
      simpa only [graphicSignedMatroid_toMatroid_eq] using hB
    have he_ground : e ∈ (o.graphicSignedMatroid hE).E \ B := he
    have hl : G.IsLink e (o.tail ⟨e, he.1⟩).val (o.head ⟨e, he.1⟩).val := o.isLink ⟨e, he.1⟩
    let q : G.Walk (o.head ⟨e, he.1⟩).val (o.head ⟨e, he.1⟩).val := Walk.cons e hl.symm p
    have he_not_p : e ∉ p.edges := fun hep ↦ he.2 (hp_edges e hep)
    have hq : q.IsCycle := (Walk.cons_isCycle_iff e hl.symm p).mpr ⟨hp_path, he_not_p⟩
    have hq_hu : (o.head ⟨e, he.1⟩).val ∈ V(G) := hl.right_mem
    by_cases huv : (o.tail ⟨e, he.1⟩).val = (o.head ⟨e, he.1⟩).val
    · have hp_len : p.length = 0 := by
        rw [← Walk.length_copy p rfl huv.symm, Walk.length_eq_zero_iff]
        exact Walk.isPath_iff_nil.mp ((Walk.isPath_copy p rfl huv.symm).mpr hp_path)
      have hp_nil : p.Nil := Walk.length_eq_zero_iff.mp hp_len
      have hC_loop : (o.graphicSignedMatroid hE).IsCircuit (-o.cycleSignedSet q hq) :=
        (OrientedMatroid.SignedMatroid.isCircuit_neg_iff).mpr
          (o.cycleSignedSet_isCircuit hE hq_hu q hq)
      have hstep : (o.tail ⟨e, he.1⟩).val = (o.head ⟨e, he.1⟩).val ∧
          (o.head ⟨e, he.1⟩).val = (o.tail ⟨e, he.1⟩).val := ⟨huv, huv.symm⟩
      have hq_pos : (o.cycleSignedSet q hq).pos = {e} := by
        rw [cycleSignedSet_pos]
        change {g | g ∈ (Walk.cons e hl.symm p).forwardEdges o} = {e}
        rw [Walk.forwardEdges_cons_of_eq hl.symm p hstep,
          (Walk.followsOrientation_iff_forwardEdges_eq_edges p o).mp hp_fol,
          Walk.edges_eq_nil.mpr hp_nil]
        ext g; simp
      have hq_neg : (o.cycleSignedSet q hq).neg = ∅ := by
        rw [cycleSignedSet_neg]
        change {g | g ∈ (Walk.cons e hl.symm p).backwardEdges o} = ∅
        rw [Walk.backwardEdges_cons_of_eq hl.symm p hstep,
          (Walk.followsOrientation_iff_backwardEdges_eq_nil p o).mp hp_fol]
        ext g; simp
      have hC_supp : (-o.cycleSignedSet q hq).support ⊆ insert e B := by
        rw [OrientedMatroid.SignedSet.support_neg, OrientedMatroid.SignedSet.support_def,
          hq_pos, hq_neg, Set.union_empty, Set.singleton_subset_iff]
        exact Set.mem_insert e B
      have hC_neg_mem : e ∈ (-o.cycleSignedSet q hq).neg := by
        rw [OrientedMatroid.SignedSet.neg_neg_eq_pos, hq_pos]
        exact Set.mem_singleton e
      have hanc := (o.graphicSignedMatroid hE).anchoredFundCircuit_eq hB_mat he_ground
        hC_loop hC_supp hC_neg_mem
      rw [hanc, OrientedMatroid.SignedSet.neg_neg_eq_pos, hq_pos]
    · have hnot_fwd : ¬ ((o.tail ⟨e, he.1⟩).val = (o.head ⟨e, he.1⟩).val ∧
          (o.head ⟨e, he.1⟩).val = (o.tail ⟨e, he.1⟩).val) := fun h ↦ huv h.1
      have hq_neg : (o.cycleSignedSet q hq).neg = {e} := by
        rw [cycleSignedSet_neg]
        change {g | g ∈ (Walk.cons e hl.symm p).backwardEdges o} = {e}
        rw [Walk.backwardEdges_cons_of_ne hl.symm p hnot_fwd,
          (Walk.followsOrientation_iff_backwardEdges_eq_nil p o).mp hp_fol]
        ext g; simp
      have hC_supp : (o.cycleSignedSet q hq).support ⊆ insert e B := by
        rw [cycleSignedSet_support]
        intro g hg
        change g ∈ (Walk.cons e hl.symm p).edges at hg
        rw [Walk.edges_cons, List.mem_cons] at hg
        exact hg.elim (fun hge ↦ hge ▸ Set.mem_insert e B)
          (fun hgp ↦ Set.mem_insert_of_mem e (hp_edges g hgp))
      have hanc := (o.graphicSignedMatroid hE).anchoredFundCircuit_eq hB_mat he_ground
        (o.cycleSignedSet_isCircuit hE hq_hu q hq) hC_supp (hq_neg ▸ Set.mem_singleton e)
      rw [hanc, hq_neg]

/-- For every basis `B` of `G.cycleMatroid` and every self-loop `e` of `G`, the anchored
fundamental circuit of `e` with respect to `B` in `o.graphicSignedMatroid hE` has negative part
`{e}`. -/
theorem graphicSignedMatroid_anchoredFundCircuit_neg_of_isLoopAt
    (o : G.Orientation) (hE : E(G).Finite)
    {e : β} {u : α} (hl : G.IsLoopAt e u) {B : Set β} (hB : G.cycleMatroid.IsBase B) :
    ((o.graphicSignedMatroid hE).anchoredFundCircuit e B).neg = {e} := by
  have heB : e ∉ B := fun heB ↦ by
    have hF : (G.restrict B).IsForest := (G.cycleMatroid_indep_iff.mp hB.indep).2
    exact hF.loopless.not_isLoopAt e u ⟨heB, hl⟩
  have he : e ∈ E(G) \ B := ⟨hl.edge_mem, heB⟩
  have htu : (o.tail ⟨e, he.1⟩).val = u := by
    rcases (o.isLink ⟨e, he.1⟩).eq_and_eq_or_eq_and_eq (isLink_self_iff.mpr hl) with
      ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact h1
  have hhu : (o.head ⟨e, he.1⟩).val = u := by
    have heq := (o.tail_eq_head_iff_isLoopAt ⟨e, he.1⟩).mpr (htu ▸ hl)
    exact (congrArg Subtype.val heq).symm.trans htu
  have huv : (o.tail ⟨e, he.1⟩).val = (o.head ⟨e, he.1⟩).val := htu.trans hhu.symm
  exact (o.graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff hE).mpr
    ⟨hB, he, Walk.nil.copy rfl huv, by simp, fun _ hg ↦ by simp at hg,
      Walk.followsOrientation_copy_nil huv⟩

end GraphicDirectedPath

end Orientation

/-! ### 6. Concrete Positive, Negative, 3-Cycle, and Self-Loop Witnesses -/

section Witnesses

/-- Tail vertex assignment for the 3-vertex, 4-edge directed witness multigraph
(`0 = 0→1`, `1 = 1→2`, `2 = 2→1`, `3 = 0→2`). -/
abbrev triangleWitnessTail : Fin 4 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0

/-- Head vertex assignment for the 3-vertex, 4-edge directed witness multigraph
(`0 = 0→1`, `1 = 1→2`, `2 = 2→1`, `3 = 0→2`). -/
abbrev triangleWitnessHead : Fin 4 → Fin 3
  | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 2

/-- Concrete 3-vertex, 4-edge multigraph consisting of a triangle `0, 1, 3` together with an
oppositely oriented parallel edge `2` between `1` and `2`. -/
def triangleWitnessGraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = triangleWitnessTail e ∧ y = triangleWitnessHead e) ∨
    (x = triangleWitnessHead e ∧ y = triangleWitnessTail e)
  isLink_symm _ _ := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨triangleWitnessTail e, triangleWitnessHead e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolded definition of `Graph.triangleWitnessGraph`. -/
theorem triangleWitnessGraph_def :
    triangleWitnessGraph =
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦ (x = triangleWitnessTail e ∧ y = triangleWitnessHead e) ∨
          (x = triangleWitnessHead e ∧ y = triangleWitnessTail e)
        isLink_symm := fun _ _ ↦ ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        eq_or_eq_of_isLink_of_isLink := by
          rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ ⟨triangleWitnessTail e, triangleWitnessHead e, Or.inl ⟨rfl, rfl⟩⟩,
            fun _ ↦ trivial⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ trivial } := rfl

@[simp]
theorem vertexSet_triangleWitnessGraph : V(triangleWitnessGraph) = Set.univ := rfl

@[simp]
theorem edgeSet_triangleWitnessGraph : E(triangleWitnessGraph) = Set.univ := rfl

@[simp]
theorem triangleWitnessGraph_isLink (e : Fin 4) (x y : Fin 3) :
    triangleWitnessGraph.IsLink e x y ↔
      (x = triangleWitnessTail e ∧ y = triangleWitnessHead e) ∨
        (x = triangleWitnessHead e ∧ y = triangleWitnessTail e) := Iff.rfl

/-- Finiteness of `E(triangleWitnessGraph)`. -/
theorem triangleWitnessGraph_finite_edgeSet : E(triangleWitnessGraph).Finite :=
  Set.finite_univ

namespace Orientation

/-- Canonical orientation of `triangleWitnessGraph`: `0: 0→1`, `1: 1→2`, `2: 2→1`, `3: 0→2`. -/
def triangleWitnessOrientation : triangleWitnessGraph.Orientation where
  tail e := ⟨triangleWitnessTail e, trivial⟩
  head e := ⟨triangleWitnessHead e, trivial⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩

@[simp]
theorem triangleWitnessOrientation_tail (e : Fin 4) (he : e ∈ E(triangleWitnessGraph)) :
    (triangleWitnessOrientation.tail ⟨e, he⟩).val = triangleWitnessTail e := rfl

@[simp]
theorem triangleWitnessOrientation_head (e : Fin 4) (he : e ∈ E(triangleWitnessGraph)) :
    (triangleWitnessOrientation.head ⟨e, he⟩).val = triangleWitnessHead e := rfl

/-- Directed witness spanning-tree basis `B₁ = {0, 1}` (`0 → 1 → 2`) in `triangleWitnessGraph`. -/
def triangleWitnessDirectedBasis : Set (Fin 4) := {0, 1}

/-- Unfolded definition of `Graph.Orientation.triangleWitnessDirectedBasis`. -/
theorem triangleWitnessDirectedBasis_def :
    triangleWitnessDirectedBasis = ({0, 1} : Set (Fin 4)) := rfl

/-- Oppositely oriented witness spanning-tree basis `B₂ = {0, 2}` (`0 → 1 ← 2`) avoiding edge `3`
in `triangleWitnessGraph`. -/
def triangleWitnessOpposedBasis : Set (Fin 4) := {0, 2}

/-- Unfolded definition of `Graph.Orientation.triangleWitnessOpposedBasis`. -/
theorem triangleWitnessOpposedBasis_def :
    triangleWitnessOpposedBasis = ({0, 2} : Set (Fin 4)) := rfl

private lemma triangleWitnessGraph_connected : triangleWitnessGraph.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : triangleWitnessGraph.Reachable 0 1 :=
    IsLink.reachable (e := (0 : Fin 4)) (by simp)
  have h02 : triangleWitnessGraph.Reachable 0 2 :=
    IsLink.reachable (e := (3 : Fin 4)) (by simp)
  have h0x : ∀ z : Fin 3, triangleWitnessGraph.Reachable 0 z := fun z ↦ by
    fin_cases z
    · exact Reachable.refl trivial
    · exact h01
    · exact h02
  exact (h0x x).symm.trans (h0x y)

private lemma triangleWitness_isBase_of_pair {e₁ e₂ : Fin 4} (hne : e₁ ≠ e₂)
    (hc : (triangleWitnessGraph.restrict {e₁, e₂}).Connected) :
    triangleWitnessGraph.cycleMatroid.IsBase {e₁, e₂} := by
  rw [triangleWitnessGraph_connected.cycleMatroid_isBase_iff]
  refine ⟨Set.subset_univ _, ?_⟩
  rw [isSpanningTree_def]
  refine ⟨triangleWitnessGraph.restrict_isSpanningSubgraph _, ?_⟩
  rw [isTree_iff_connected_and_ncard_vertexSet_eq]
  refine ⟨hc, ?_⟩
  rw [vertexSet_restrict, edgeSet_restrict, edgeSet_triangleWitnessGraph, Set.univ_inter,
    vertexSet_triangleWitnessGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
    Set.ncard_pair hne]

private lemma triangleWitnessDirectedBasis_isBase :
    triangleWitnessGraph.cycleMatroid.IsBase triangleWitnessDirectedBasis := by
  rw [triangleWitnessDirectedBasis_def]
  refine triangleWitness_isBase_of_pair (by decide) ?_
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : (triangleWitnessGraph.restrict ({0, 1} : Set (Fin 4))).Reachable 0 1 :=
    IsLink.reachable (e := (0 : Fin 4)) (by simp)
  have h12 : (triangleWitnessGraph.restrict ({0, 1} : Set (Fin 4))).Reachable 1 2 :=
    IsLink.reachable (e := (1 : Fin 4)) (by simp)
  have h0x : ∀ z : Fin 3, (triangleWitnessGraph.restrict ({0, 1} : Set (Fin 4))).Reachable 0 z :=
    fun z ↦ by
      fin_cases z
      · exact Reachable.refl trivial
      · exact h01
      · exact h01.trans h12
  exact (h0x x).symm.trans (h0x y)

/-- **Positive directed-path witness**: for `triangleWitnessDirectedBasis = {0, 1}`, the anchored
fundamental circuit of `3` in `triangleWitnessOrientation.graphicSignedMatroid` has negative part
`{3}`. -/
theorem triangleWitnessDirectedBasis_anchoredFundCircuit_neg :
    ((triangleWitnessOrientation.graphicSignedMatroid
      triangleWitnessGraph_finite_edgeSet).anchoredFundCircuit 3
        triangleWitnessDirectedBasis).neg = {3} := by
  rw [graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff]
  have he : (3 : Fin 4) ∈ E(triangleWitnessGraph) \ triangleWitnessDirectedBasis := by
    refine ⟨trivial, ?_⟩
    simp [triangleWitnessDirectedBasis_def]
  refine ⟨triangleWitnessDirectedBasis_isBase, he, ?_⟩
  rw [triangleWitnessOrientation_tail, triangleWitnessOrientation_head]
  dsimp only [triangleWitnessTail, triangleWitnessHead]
  have h01 : triangleWitnessGraph.IsLink 0 0 1 := by simp
  have h12 : triangleWitnessGraph.IsLink 1 1 2 := by simp
  refine ⟨Walk.cons 0 h01 (Walk.cons 1 h12 Walk.nil), ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
    simp
  · intro g hg
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [triangleWitnessDirectedBasis_def]
  · rw [Walk.followsOrientation_cons, Walk.followsOrientation_cons]
    exact ⟨rfl, rfl, rfl, rfl, Walk.followsOrientation_nil _⟩

/-- `triangleWitnessOpposedBasis = {0, 2}` is a basis of the graphic oriented matroid
`triangleWitnessOrientation.graphicSignedMatroid triangleWitnessGraph_finite_edgeSet` avoiding
`3`. -/
theorem triangleWitnessOpposedBasis_isBase_and_mem_sdiff :
    (triangleWitnessOrientation.graphicSignedMatroid
      triangleWitnessGraph_finite_edgeSet).toMatroid.IsBase triangleWitnessOpposedBasis ∧
      (3 : Fin 4) ∈ E(triangleWitnessGraph) \ triangleWitnessOpposedBasis := by
  rw [graphicSignedMatroid_toMatroid_eq]
  refine ⟨?_, ⟨trivial, by simp [triangleWitnessOpposedBasis_def]⟩⟩
  rw [triangleWitnessOpposedBasis_def]
  refine triangleWitness_isBase_of_pair (by decide) ?_
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : (triangleWitnessGraph.restrict ({0, 2} : Set (Fin 4))).Reachable 0 1 :=
    IsLink.reachable (e := (0 : Fin 4)) (by simp)
  have h21 : (triangleWitnessGraph.restrict ({0, 2} : Set (Fin 4))).Reachable 2 1 :=
    IsLink.reachable (e := (2 : Fin 4)) (by simp)
  have h0x : ∀ z : Fin 3, (triangleWitnessGraph.restrict ({0, 2} : Set (Fin 4))).Reachable 0 z :=
    fun z ↦ by
      fin_cases z
      · exact Reachable.refl trivial
      · exact h01
      · exact h01.trans h21.symm
  exact (h0x x).symm.trans (h0x y)

private lemma no_directed_walk_in_opposedBasis :
    ∀ {x y : Fin 3}, x ≠ y → y = 2 → ∀ p : triangleWitnessGraph.Walk x y,
      (∀ g ∈ p.edges, g ∈ triangleWitnessOpposedBasis) →
      p.FollowsOrientation triangleWitnessOrientation → False := by
  intro x y hxy hy p hp_edges hp_fol
  induction p with
  | nil => exact hxy rfl
  | @cons x w y g hg p ih =>
    rw [Walk.followsOrientation_cons] at hp_fol
    have hgB : g ∈ triangleWitnessOpposedBasis := hp_edges g (by simp)
    have hw1 : w = 1 := by
      rw [← hp_fol.2.1, triangleWitnessOrientation_head]
      rcases hgB with rfl | rfl <;> rfl
    exact ih (hw1 ▸ hy ▸ by decide) hy
      (fun g' hg' ↦ hp_edges g' (by simp [hg'])) hp_fol.2.2

/-- **Negative witness**: for `triangleWitnessOpposedBasis = {0, 2}`, the anchored fundamental
circuit of `3` in `triangleWitnessOrientation.graphicSignedMatroid` has negative part distinct from
`{3}`. -/
theorem triangleWitnessOpposedBasis_anchoredFundCircuit_neg_ne :
    ((triangleWitnessOrientation.graphicSignedMatroid
      triangleWitnessGraph_finite_edgeSet).anchoredFundCircuit 3
        triangleWitnessOpposedBasis).neg ≠ {3} := by
  rw [Ne, graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff]
  rintro ⟨_, he, p, _, hp_edges, hp_fol⟩
  have h0 : (triangleWitnessOrientation.tail ⟨3, he.1⟩).val = 0 := rfl
  have h2 : (triangleWitnessOrientation.head ⟨3, he.1⟩).val = 2 := rfl
  exact no_directed_walk_in_opposedBasis (by decide) rfl (p.copy h0 h2)
    (fun g hg ↦ hp_edges g (Walk.edges_copy p h0 h2 ▸ hg))
    ((Walk.followsOrientation_copy h0 h2).mpr hp_fol)

/-- Explicit 3-cycle signed circuit witness on `triangleWitnessGraph`: the cycle `0 → 1 → 2 ← 0`
has signed cycle set `pos = {0, 1}` and `neg = {3}`, which is a signed circuit of
`triangleWitnessOrientation.graphicSignedMatroid triangleWitnessGraph_finite_edgeSet`. -/
theorem triangleWitnessCycle_cycleSignedSet :
    let h01 : triangleWitnessGraph.IsLink 0 0 1 := by simp
    let h12 : triangleWitnessGraph.IsLink 1 1 2 := by simp
    let h20 : triangleWitnessGraph.IsLink 3 2 0 := by simp
    let c : triangleWitnessGraph.Walk 0 0 :=
      Walk.cons 0 h01 (Walk.cons 1 h12 (Walk.cons 3 h20 .nil))
    ∃ (hc : c.IsCycle),
      (triangleWitnessOrientation.cycleSignedSet c hc).pos = {0, 1} ∧
      (triangleWitnessOrientation.cycleSignedSet c hc).neg = {3} ∧
      (triangleWitnessOrientation.graphicSignedMatroid
        triangleWitnessGraph_finite_edgeSet).IsCircuit
          (triangleWitnessOrientation.cycleSignedSet c hc) := by
  let h01 : triangleWitnessGraph.IsLink 0 0 1 := by simp
  let h12 : triangleWitnessGraph.IsLink 1 1 2 := by simp
  let h20 : triangleWitnessGraph.IsLink 3 2 0 := by simp
  let c : triangleWitnessGraph.Walk 0 0 :=
    Walk.cons 0 h01 (Walk.cons 1 h12 (Walk.cons 3 h20 .nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by simp⟩
  have hf0 : (triangleWitnessOrientation.tail ⟨0, trivial⟩).val = 0 ∧
      (triangleWitnessOrientation.head ⟨0, trivial⟩).val = 1 := ⟨rfl, rfl⟩
  have hf1 : (triangleWitnessOrientation.tail ⟨1, trivial⟩).val = 1 ∧
      (triangleWitnessOrientation.head ⟨1, trivial⟩).val = 2 := ⟨rfl, rfl⟩
  have hb3 : ¬ ((triangleWitnessOrientation.tail ⟨3, trivial⟩).val = 2 ∧
      (triangleWitnessOrientation.head ⟨3, trivial⟩).val = 0) := by
    intro h; exact absurd h.1 (by decide)
  refine ⟨hc, ?_, ?_, triangleWitnessOrientation.cycleSignedSet_isCircuit
    triangleWitnessGraph_finite_edgeSet trivial c hc⟩
  · rw [cycleSignedSet_pos]
    change {g | g ∈ (Walk.cons 0 h01 (Walk.cons 1 h12 (Walk.cons 3 h20 .nil))).forwardEdges
      triangleWitnessOrientation} = {0, 1}
    rw [Walk.forwardEdges_cons_of_eq h01 _ hf0, Walk.forwardEdges_cons_of_eq h12 _ hf1,
      Walk.forwardEdges_cons_of_ne h20 _ hb3, Walk.forwardEdges_nil]
    ext g; simp
  · rw [cycleSignedSet_neg]
    change {g | g ∈ (Walk.cons 0 h01 (Walk.cons 1 h12 (Walk.cons 3 h20 .nil))).backwardEdges
      triangleWitnessOrientation} = {3}
    rw [Walk.backwardEdges_cons_of_eq h01 _ hf0, Walk.backwardEdges_cons_of_eq h12 _ hf1,
      Walk.backwardEdges_cons_of_ne h20 _ hb3, Walk.backwardEdges_nil]
    ext g; simp

private lemma bouquet_loop_cycle_witness :
    let G : Graph Unit Unit := Graph.bouquet () {()}
    let hl : G.IsLoopAt () () := by simp [G]
    let hl' : G.IsLink () () () := isLink_self_iff.mpr hl
    ∀ (o : G.Orientation),
      (o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).pos = {()} ∧
      (o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).neg = ∅ := by
  intro G hl hl' o
  exact o.cycleSignedSet_toWalk_isLoopAt hl

/-- **Self-loop positive signed-circuit witness**: on the single-loop bouquet
`Graph.bouquet () {()}`, the loop walk `hl'.toWalk` has `cycleSignedSet` with `pos = {()}` and
`neg = ∅`. -/
theorem bouquetLoopOrientation_cycleSignedSet_pos
    (o : (Graph.bouquet () ({()} : Set Unit)).Orientation) :
    let hl : (Graph.bouquet () ({()} : Set Unit)).IsLoopAt () () := by simp
    let hl' : (Graph.bouquet () ({()} : Set Unit)).IsLink () () () := isLink_self_iff.mpr hl
    (o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).pos = {()} ∧
      (o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).neg = ∅ :=
  bouquet_loop_cycle_witness o

/-- **Self-loop negated signed-circuit witness**: on `Graph.bouquet () {()}`, `-cycleSignedSet` has
`pos = ∅` and `neg = {()}` and is a signed circuit of `o.graphicSignedMatroid`. -/
theorem bouquetLoopOrientation_neg_cycleSignedSet_neg
    (o : (Graph.bouquet () ({()} : Set Unit)).Orientation)
    (hE : E(Graph.bouquet () ({()} : Set Unit)).Finite) :
    let hl : (Graph.bouquet () ({()} : Set Unit)).IsLoopAt () () := by simp
    let hl' : (Graph.bouquet () ({()} : Set Unit)).IsLink () () () := isLink_self_iff.mpr hl
    (-o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).pos = ∅ ∧
      (-o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk).neg = {()} ∧
      (o.graphicSignedMatroid hE).IsCircuit (-o.cycleSignedSet hl'.toWalk hl'.isCycle_toWalk) := by
  intro hl hl'
  obtain ⟨hpos, hneg⟩ := o.cycleSignedSet_toWalk_isLoopAt hl
  refine ⟨?_, ?_, ?_⟩
  · rw [OrientedMatroid.SignedSet.neg_pos]; exact hneg
  · rw [OrientedMatroid.SignedSet.neg_neg_eq_pos]; exact hpos
  · exact (OrientedMatroid.SignedMatroid.isCircuit_neg_iff).mpr
      (o.cycleSignedSet_isCircuit hE (by simp) hl'.toWalk hl'.isCycle_toWalk)

/-- **Self-loop fundamental-circuit witness**: on `Graph.bouquet () {()}`, the empty spanning
forest `∅` is a basis of `cycleMatroid` and the anchored fundamental circuit of `()` in
`o.graphicSignedMatroid hE` has negative part `{()}`. -/
theorem bouquetLoopOrientation_anchoredFundCircuit_neg
    (o : (Graph.bouquet () ({()} : Set Unit)).Orientation)
    (hE : E(Graph.bouquet () ({()} : Set Unit)).Finite) :
    ((o.graphicSignedMatroid hE).anchoredFundCircuit () ∅).neg = {()} := by
  have hB : (Graph.bouquet () ({()} : Set Unit)).cycleMatroid.IsBase ∅ := by
    rw [cycleMatroid_isBase_iff]
    refine ⟨Set.empty_subset _, ?_⟩
    rw [isSpanningForest_def]
    refine ⟨restrict_isSpanningSubgraph _ _, ?_, fun x y ↦ ?_⟩
    · have heq : (Graph.bouquet () ({()} : Set Unit)).restrict (∅ : Set Unit) =
          Graph.noEdge V(Graph.bouquet () ({()} : Set Unit)) Unit := by ext <;> simp
      exact heq ▸ isForest_noEdge _
    · exact ⟨Reachable.mono restrict_le,
        fun _ ↦ by cases x; cases y; exact Reachable.refl (by simp)⟩
  exact o.graphicSignedMatroid_anchoredFundCircuit_neg_of_isLoopAt hE
    (by simp : (Graph.bouquet () ({()} : Set Unit)).IsLoopAt () ()) hB
end Orientation
end Witnesses
end Graph

module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Vertex Deletion and Greedy Out-Star Packings in Digraphs

This module develops multi-vertex deletion on digraphs, finite degree and arc-loss inequalities
under vertex removal, bundled directed $k$-out-stars (`Digraph.OutStar`), pigeonhole existence of
out-stars from arc counts, and greedy extraction of pairwise vertex-disjoint $k$-out-stars.

1. **Multi-vertex deletion (`Digraph.deleteVertices`)**: retains arcs `(u, v)` with `u ∉ S` and
   `v ∉ S` on arbitrary vertex types, with Boolean/converse calculus, closure of `IsLoopless`,
   `IsSymmetric`, and `IsOriented`, isomorphism transport (`Iso.deleteVertices`), and a bridge to
   `D.induce Sᶜ` (`induce_compl_deleteVertices`, `induceComplEmbedding`,
   `arcCount_deleteVertices_eq_arcCount_induce`).
2. **Finite degree bounds and arc-loss laws**: `outDegree_le_card`, `inDegree_le_card`, strict
   loopless bounds `outDegree_lt_card`, `inDegree_lt_card`, exact counts `arcCount_loopless_top`
   and `arcCount_diagDigraph`, and the exact inclusion-exclusion identity
   `arcCount_add_arcCount_induce_eq`, yielding `arcCount_le_arcCount_deleteVertices_add_sum`,
   `arcCount_le_arcCount_deleteVertices_add`, and
   `arcCount_le_arcCount_deleteVertices_add_loopless`.
3. **Bundled directed $k$-out-stars (`Digraph.OutStar`)**: center `center : V` and leaf set
   `leaves : Finset V` of cardinality `k` with `center ∉ leaves` and `D.Adj center v` for all
   `v ∈ leaves`. Vertex set `s.vertices` uses `classical` (avoiding `[DecidableEq V]` on callers),
   with subdigraph lifting (`OutStar.ofLe`), isomorphism transport (`OutStar.mapIso`), and deletion
   disjointness (`OutStar.disjoint_vertices_of_deleteVertices`, sharp for `0 < k`).
4. **Pigeonhole existence and greedy packing**: `exists_outStar_center_eq_iff`,
   `exists_outStar_succ_of_mul_card_lt`, `exists_outStar_succ_disjoint_of_mul_sub_lt`,
   `exists_outStar_succ_disjoint_of_mul_card_lt`, greedy packings
   `exists_pairwise_disjoint_outStar_loopless`, `exists_pairwise_disjoint_outStar`,
   `exists_pairwise_disjoint_outStar_succ`, and real-ceiling forms
   `exists_pairwise_disjoint_outStar_natCeil`, `_sub`, `_of_lt`, and `_of_le`.
5. **Non-vacuity, active-hypothesis, and sharpness witnesses** on `Fin 3`, `Fin 4`, and `Fin 6`.

## Main declarations

- `Digraph.deleteVertices`, `Digraph.induceComplEmbedding`, `Digraph.Iso.deleteVertices`,
  `Digraph.arcCount_deleteVertices_eq_arcCount_induce`
- `Digraph.outDegree_le_card`, `Digraph.inDegree_le_card`, `Digraph.outDegree_lt_card`,
  `Digraph.inDegree_lt_card`, `Digraph.arcCount_loopless_top`, `Digraph.arcCount_diagDigraph`,
  `Digraph.arcCount_add_arcCount_induce_eq`, `Digraph.arcCount_le_arcCount_deleteVertices_add_sum`,
  `Digraph.arcCount_le_arcCount_deleteVertices_add`,
  `Digraph.arcCount_le_arcCount_deleteVertices_add_loopless`
- `Digraph.OutStar`, `Digraph.OutStar.vertices`, `Digraph.OutStar.ofLe`,
  `Digraph.OutStar.mapIso`, `Digraph.OutStar.disjoint_vertices_of_deleteVertices`
- `Digraph.exists_outStar_of_outDegree_ge`, `Digraph.exists_outStar_center_eq_iff`,
  `Digraph.exists_outStar_succ_of_mul_card_lt`,
  `Digraph.exists_outStar_succ_disjoint_of_mul_card_lt`,
  `Digraph.exists_pairwise_disjoint_outStar`, `Digraph.exists_pairwise_disjoint_outStar_natCeil`,
  `Digraph.exists_pairwise_disjoint_outStar_natCeil_sub`,
  `Digraph.exists_pairwise_disjoint_outStar_natCeil_of_lt`,
  `Digraph.exists_pairwise_disjoint_outStar_natCeil_of_le`
-/

@[expose] public section

open Finset Function

namespace Digraph

section DeleteVertices
variable {V : Type*}

/-- The spanning subdigraph of `D` retaining all arcs `(u, v)` with both endpoints outside `S`. -/
def deleteVertices (D : Digraph V) (S : Set V) : Digraph V where
  Adj u v := u ∉ S ∧ v ∉ S ∧ D.Adj u v

/-- Definitional unfolding of `Digraph.deleteVertices`. -/
lemma deleteVertices_def (D : Digraph V) (S : Set V) :
    D.deleteVertices S = ⟨fun u v ↦ u ∉ S ∧ v ∉ S ∧ D.Adj u v⟩ := rfl

@[simp, grind =] theorem deleteVertices_adj (D : Digraph V) (S : Set V) (u v : V) :
    (D.deleteVertices S).Adj u v ↔ u ∉ S ∧ v ∉ S ∧ D.Adj u v := .rfl

/-- Deleting the empty set of vertices leaves `D` unchanged. -/
@[simp] theorem deleteVertices_empty (D : Digraph V) : D.deleteVertices ∅ = D := by ext; simp

/-- Deleting all vertices yields the empty digraph `⊥`. -/
@[simp] theorem deleteVertices_univ (D : Digraph V) : D.deleteVertices Set.univ = ⊥ := by ext; simp

@[simp] theorem bot_deleteVertices (S : Set V) : (⊥ : Digraph V).deleteVertices S = ⊥ := by
  ext; simp

/-- Vertex deletion yields a spanning subdigraph of `D`. -/
theorem deleteVertices_le (D : Digraph V) (S : Set V) : D.deleteVertices S ≤ D := fun _ _ h ↦ h.2.2

/-- Vertex deletion is monotone in the ambient digraph `D`. -/
@[gcongr, mono] theorem deleteVertices_mono_left {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (S : Set V) :
    D₁.deleteVertices S ≤ D₂.deleteVertices S := fun _ _ h' ↦ ⟨h'.1, h'.2.1, h h'.2.2⟩

/-- Vertex deletion is antitone in the deleted vertex set `S`. -/
theorem deleteVertices_anti (D : Digraph V) : Antitone D.deleteVertices :=
  fun _ _ hsub _ _ h ↦ ⟨fun hu ↦ h.1 (hsub hu), fun hv ↦ h.2.1 (hsub hv), h.2.2⟩

/-- Successive vertex deletions combine into deletion of the union. -/
@[simp] theorem deleteVertices_deleteVertices (D : Digraph V) (S T : Set V) :
    (D.deleteVertices S).deleteVertices T = D.deleteVertices (S ∪ T) := by
  ext; simp only [deleteVertices_adj, Set.mem_union, not_or]; tauto

/-- Deleting a union of vertex sets is equivalent to deleting them sequentially. -/
theorem deleteVertices_union (D : Digraph V) (S T : Set V) :
    D.deleteVertices (S ∪ T) = (D.deleteVertices S).deleteVertices T :=
  (deleteVertices_deleteVertices D S T).symm

/-- Deleting a union of vertex sets equals the infimum of the individual deletions. -/
theorem deleteVertices_union_eq_inf (D : Digraph V) (S T : Set V) :
    D.deleteVertices (S ∪ T) = D.deleteVertices S ⊓ D.deleteVertices T := by
  ext; simp only [deleteVertices_adj, inf_adj, Set.mem_union, not_or]; tauto

/-- Vertex deletion commutes with arc reversal. -/
@[simp] theorem deleteVertices_reverse (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).reverse = D.reverse.deleteVertices S := by
  ext; simp only [reverse_adj, deleteVertices_adj]; tauto

@[simp] theorem deleteVertices_sup (D₁ D₂ : Digraph V) (S : Set V) :
    (D₁ ⊔ D₂).deleteVertices S = D₁.deleteVertices S ⊔ D₂.deleteVertices S := by
  ext; simp only [deleteVertices_adj, sup_adj]; tauto

@[simp] theorem deleteVertices_inf (D₁ D₂ : Digraph V) (S : Set V) :
    (D₁ ⊓ D₂).deleteVertices S = D₁.deleteVertices S ⊓ D₂.deleteVertices S := by
  ext; simp only [deleteVertices_adj, inf_adj]; tauto

/-- Vertex deletion commutes with loopless truncation. -/
theorem deleteVertices_loopless (D : Digraph V) (S : Set V) :
    D.loopless.deleteVertices S = (D.deleteVertices S).loopless := by
  ext; simp only [deleteVertices_adj, loopless_adj]; tauto

/-- Deleting vertices from a loopless digraph preserves looplessness. -/
theorem IsLoopless.deleteVertices {D : Digraph V} (h : D.IsLoopless) (S : Set V) :
    (D.deleteVertices S).IsLoopless := h.anti (D.deleteVertices_le S)

/-- Deleting vertices from a symmetric digraph preserves symmetry. -/
theorem IsSymmetric.deleteVertices {D : Digraph V} (h : D.IsSymmetric) (S : Set V) :
    (D.deleteVertices S).IsSymmetric := fun _ _ hadj ↦ ⟨hadj.2.1, hadj.1, h hadj.2.2⟩

/-- Deleting vertices from an oriented digraph preserves asymmetry (`IsOriented`). -/
theorem IsOriented.deleteVertices {D : Digraph V} (h : D.IsOriented) (S : Set V) :
    (D.deleteVertices S).IsOriented := h.anti (D.deleteVertices_le S)

/-- Every deleted vertex has empty out-neighborhood in `D.deleteVertices S`. -/
theorem outNeighborSet_deleteVertices_of_mem {D : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    (D.deleteVertices S).outNeighborSet v = ∅ := by ext; simp [hv]

/-- For `v ∉ S`, the out-neighborhood of `v` in `D.deleteVertices S` is `D.outNeighborSet v \ S`.
-/
theorem outNeighborSet_deleteVertices_of_notMem {D : Digraph V} {S : Set V} {v : V} (hv : v ∉ S) :
    (D.deleteVertices S).outNeighborSet v = D.outNeighborSet v \ S := by ext; simp [hv, and_comm]

/-- Every deleted vertex has empty in-neighborhood in `D.deleteVertices S`. -/
theorem inNeighborSet_deleteVertices_of_mem {D : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    (D.deleteVertices S).inNeighborSet v = ∅ := by ext; simp [hv]

/-- For `v ∉ S`, the in-neighborhood of `v` in `D.deleteVertices S` is `D.inNeighborSet v \ S`. -/
theorem inNeighborSet_deleteVertices_of_notMem {D : Digraph V} {S : Set V} {v : V} (hv : v ∉ S) :
    (D.deleteVertices S).inNeighborSet v = D.inNeighborSet v \ S := by ext; simp [hv, and_comm]

/-- The arc set of `D.deleteVertices S` is `D.arcSet ∩ (Sᶜ ×ˢ Sᶜ)`. -/
theorem arcSet_deleteVertices (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).arcSet = D.arcSet ∩ (Sᶜ ×ˢ Sᶜ) := by
  ext ⟨u, v⟩
  simp only [mem_arcSet_iff, deleteVertices_adj, Set.mem_inter_iff, Set.mem_prod, Set.mem_compl_iff]
  tauto

/-- Inducing `D.deleteVertices S` on the complement `Sᶜ` recovers `D.induce Sᶜ`. -/
@[simp] theorem induce_compl_deleteVertices (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).induce Sᶜ = D.induce Sᶜ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, deleteVertices_adj]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩

/-- Canonical digraph embedding of `D.induce Sᶜ` into `D.deleteVertices S`. -/
def induceComplEmbedding (D : Digraph V) (S : Set V) :
    (D.induce Sᶜ).Embedding (D.deleteVertices S) where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' {u v} := by
    simp only [induce_adj, deleteVertices_adj]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.property,
        v.property, h⟩⟩

/-- Definitional unfolding of `Digraph.induceComplEmbedding`. -/
lemma induceComplEmbedding_def (D : Digraph V) (S : Set V) :
    (D.induceComplEmbedding S : (Sᶜ : Set V) → V) = Subtype.val := rfl

@[simp, grind =] theorem induceComplEmbedding_apply (D : Digraph V) (S : Set V)
    (u : (Sᶜ : Set V)) : D.induceComplEmbedding S u = u.val := rfl

/-- The arc set of `D.deleteVertices S` is the image of `(D.induce Sᶜ).arcSet` under
`Prod.map Subtype.val Subtype.val`. -/
theorem arcSet_deleteVertices_eq_image_induce (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).arcSet = Prod.map Subtype.val Subtype.val '' (D.induce Sᶜ).arcSet := by
  ext ⟨u, v⟩
  simp only [mem_arcSet_iff, deleteVertices_adj, Set.mem_image, Prod.map, Prod.mk.injEq]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨(⟨u, hu⟩, ⟨v, hv⟩), induce_adj.mpr h, rfl, rfl⟩,
    fun ⟨⟨⟨_, hu⟩, ⟨_, hv⟩⟩, h, rfl, rfl⟩ ↦ ⟨hu, hv, induce_adj.mp h⟩⟩

/-- A digraph isomorphism `φ : D.Iso E` induces an isomorphism from `D.deleteVertices S` onto
`E.deleteVertices (φ '' S)`. -/
def Iso.deleteVertices {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    (D.deleteVertices S).Iso (E.deleteVertices (φ '' S)) where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (φ u ∉ φ '' S ∧ φ v ∉ φ '' S ∧ E.Adj (φ u) (φ v)) ↔ (u ∉ S ∧ v ∉ S ∧ D.Adj u v)
    simp only [φ.injective.mem_set_image, φ.map_rel_iff]

/-- Definitional unfolding of `Digraph.Iso.deleteVertices`. -/
lemma Iso.deleteVertices_def {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) : (φ.deleteVertices S).toEquiv = φ.toEquiv := rfl

@[simp, grind =] theorem Iso.deleteVertices_apply {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) (v : V) : φ.deleteVertices S v = φ v := rfl

@[simp] theorem Iso.deleteVertices_symm_apply {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) (w : W) : (φ.deleteVertices S).symm w = φ.symm w := rfl

end DeleteVertices

section DegreeBoundsAndArcLoss
variable {V : Type*} [Fintype V]

/-- Deleting vertices cannot increase the outdegree of any vertex. -/
theorem outDegree_deleteVertices_le (D : Digraph V) (S : Set V) (v : V) :
    (D.deleteVertices S).outDegree v ≤ D.outDegree v := outDegree_mono (D.deleteVertices_le S) v

/-- Deleting vertices cannot increase the indegree of any vertex. -/
theorem inDegree_deleteVertices_le (D : Digraph V) (S : Set V) (v : V) :
    (D.deleteVertices S).inDegree v ≤ D.inDegree v := inDegree_mono (D.deleteVertices_le S) v

/-- Every deleted vertex has outdegree `0` in `D.deleteVertices S`. -/
theorem outDegree_deleteVertices_of_mem {D : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    (D.deleteVertices S).outDegree v = 0 := by
  rw [outDegree_def, outNeighborSet_deleteVertices_of_mem hv, Set.ncard_empty]

/-- Every deleted vertex has indegree `0` in `D.deleteVertices S`. -/
theorem inDegree_deleteVertices_of_mem {D : Digraph V} {S : Set V} {v : V} (hv : v ∈ S) :
    (D.deleteVertices S).inDegree v = 0 := by
  rw [inDegree_def, inNeighborSet_deleteVertices_of_mem hv, Set.ncard_empty]

/-- Deleting vertices cannot increase the total arc count. -/
theorem arcCount_deleteVertices_le (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).arcCount ≤ D.arcCount := arcCount_mono (D.deleteVertices_le S)

/-- On a finite vertex type, `D.deleteVertices S` and `D.induce Sᶜ` have the same arc count. -/
theorem arcCount_deleteVertices_eq_arcCount_induce (D : Digraph V) (S : Set V)
    [Fintype (Sᶜ : Set V)] : (D.deleteVertices S).arcCount = (D.induce Sᶜ).arcCount := by
  rw [arcCount_def, arcCount_def, arcSet_deleteVertices_eq_image_induce]
  exact Set.ncard_image_of_injective _ (Subtype.val_injective.prodMap Subtype.val_injective)

/-- Every vertex has outdegree at most `Fintype.card V`. -/
theorem outDegree_le_card (D : Digraph V) (v : V) : D.outDegree v ≤ Fintype.card V :=
  (outDegree_mono (le_top : D ≤ ⊤) v).trans_eq (outDegree_top v)

/-- Every vertex has indegree at most `Fintype.card V`. -/
theorem inDegree_le_card (D : Digraph V) (v : V) : D.inDegree v ≤ Fintype.card V :=
  (inDegree_mono (le_top : D ≤ ⊤) v).trans_eq (inDegree_top v)

/-- In a loopless finite digraph, every vertex has outdegree strictly less than `Fintype.card V`.
-/
theorem outDegree_lt_card {D : Digraph V} (h : D.IsLoopless) (v : V) :
    D.outDegree v < Fintype.card V := by
  classical
  rw [outDegree_eq_card_filter]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  have hv : v ∈ Finset.univ.filter fun w ↦ D.Adj v w := by rw [heq]; exact Finset.mem_univ v
  exact h v (Finset.mem_filter.mp hv).2

/-- In a loopless finite digraph, every vertex has indegree strictly less than `Fintype.card V`. -/
theorem inDegree_lt_card {D : Digraph V} (h : D.IsLoopless) (v : V) :
    D.inDegree v < Fintype.card V := by
  simpa [outDegree_reverse] using outDegree_lt_card (isLoopless_reverse_iff.mpr h) v

/-- Every vertex in `(⊤ : Digraph V).loopless` has outdegree `Fintype.card V - 1`. -/
theorem outDegree_loopless_top (v : V) :
    ((⊤ : Digraph V).loopless).outDegree v = Fintype.card V - 1 := by
  classical
  rw [outDegree_eq_card_filter]
  have hset : (Finset.univ.filter fun w : V ↦ (⊤ : Digraph V).loopless.Adj v w) =
      Finset.univ.erase v := by ext w; simp [ne_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- The loopless complete digraph on `V` has `Fintype.card V * (Fintype.card V - 1)` arcs. -/
@[simp] theorem arcCount_loopless_top :
    ((⊤ : Digraph V).loopless).arcCount = Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_outDegree_eq_arcCount]; simp [outDegree_loopless_top]

/-- Every vertex in `diagDigraph V` has outdegree `1`. -/
theorem outDegree_diagDigraph (v : V) : (diagDigraph V).outDegree v = 1 := by
  rw [outDegree_def]
  have hset : (diagDigraph V).outNeighborSet v = {v} := by ext w; simp [eq_comm]
  rw [hset, Set.ncard_singleton]

/-- The diagonal digraph `diagDigraph V` has `Fintype.card V` arcs (one self-loop per vertex). -/
@[simp] theorem arcCount_diagDigraph : (diagDigraph V).arcCount = Fintype.card V := by
  rw [← sum_outDegree_eq_arcCount]; simp [outDegree_diagDigraph]

/-- The total arc count of any finite digraph is at most `Fintype.card V * Fintype.card V`. -/
theorem arcCount_le_card_mul_card (D : Digraph V) :
    D.arcCount ≤ Fintype.card V * Fintype.card V :=
  (arcCount_mono (le_top : D ≤ ⊤)).trans_eq arcCount_top

/-- The total arc count of a loopless finite digraph is at most
`Fintype.card V * (Fintype.card V - 1)`. -/
theorem arcCount_le_card_mul_pred {D : Digraph V} (h : D.IsLoopless) :
    D.arcCount ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_outDegree_eq_arcCount]
  calc ∑ v : V, D.outDegree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (outDegree_lt_card h v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

private theorem card_filter_prod_left (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    #{p ∈ S ×ˢ (Finset.univ : Finset V) | D.Adj p.1 p.2} = ∑ v ∈ S, D.outDegree v := by
  classical
  simp_rw [outDegree_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Σ _ : V, V))
    (fun p hp ↦ by simp only [mem_filter, mem_product, mem_univ, and_true] at hp; simpa using hp)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    (fun q hq ↦ by
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
      exact ⟨(q.1, q.2), by simp [hq.1, hq.2], rfl⟩)

private theorem card_filter_prod_right (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    #{p ∈ (Finset.univ : Finset V) ×ˢ S | D.Adj p.1 p.2} = ∑ v ∈ S, D.inDegree v := by
  classical
  have hrev : #{p ∈ S ×ˢ (Finset.univ : Finset V) | D.reverse.Adj p.1 p.2} =
      ∑ v ∈ S, D.inDegree v := by
    simpa [outDegree_reverse] using card_filter_prod_left D.reverse S
  rw [← hrev]
  refine Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simp only [mem_filter, mem_product, mem_univ, true_and] at hp; simp [hp.1, hp.2])
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ by
      simp only [mem_filter, mem_product, mem_univ, and_true, reverse_adj] at hp
      exact ⟨p.swap, by simp [hp.1, hp.2], Prod.swap_swap p⟩)

/-- **Exact arc-loss identity under vertex deletion**: deleting a finite vertex subset `S` reduces
`D.arcCount` by `∑ v ∈ S, (D.outDegree v + D.inDegree v)` up to double-counting internal arcs of
`D.induce (S : Set V)`. -/
theorem arcCount_add_arcCount_induce_eq (D : Digraph V) (S : Finset V) :
    D.arcCount + (D.induce (S : Set V)).arcCount =
      (D.deleteVertices (S : Set V)).arcCount + ∑ v ∈ S, (D.outDegree v + D.inDegree v) := by
  classical
  let A : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2
  let A₀ : Finset (V × V) := Finset.univ.filter fun p ↦ (D.deleteVertices (S : Set V)).Adj p.1 p.2
  let Aout : Finset (V × V) := (S ×ˢ (Finset.univ : Finset V)).filter fun p ↦ D.Adj p.1 p.2
  let Ain : Finset (V × V) := ((Finset.univ : Finset V) ×ˢ S).filter fun p ↦ D.Adj p.1 p.2
  have hdisj : Disjoint A₀ (Aout ∪ Ain) := by
    rw [Finset.disjoint_left]; intro p hp₀ hpui
    have hp₀' : p.1 ∉ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2 := by simpa [A₀, deleteVertices_adj] using hp₀
    rcases Finset.mem_union.mp hpui with hout | hin
    · exact hp₀'.1 (Finset.mem_product.mp (Finset.mem_filter.mp hout).1).1
    · exact hp₀'.2.1 (Finset.mem_product.mp (Finset.mem_filter.mp hin).1).2
  have hunion : A = A₀ ∪ (Aout ∪ Ain) := by
    ext ⟨u, v⟩
    simp only [A, A₀, Aout, Ain, mem_union, mem_filter, mem_univ, mem_product, true_and, and_true,
      deleteVertices_adj, mem_coe]; tauto
  have hcard_union : A.card = A₀.card + (Aout ∪ Ain).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_ie := Finset.card_union_add_card_inter Aout Ain
  have hcard_inter : (Aout ∩ Ain).card = (D.induce (S : Set V)).arcCount := by
    rw [arcCount_eq_card_filter]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (mem_product.mp (mem_filter.mp (mem_inter.mp hp).1).1).1⟩,
        ⟨p.2, (mem_product.mp (mem_filter.mp (mem_inter.mp hp).2).1).2⟩))
      (fun p hp ↦ by simp only [mem_inter, mem_filter, Aout] at hp; simpa [induce_adj] using hp.1.2)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun q ↦ q.1.val) h) (congrArg (fun q ↦ q.2.val) h))
      (fun q hq ↦ by
        have hq' : D.Adj q.1.val q.2.val := induce_adj.mp (mem_filter.mp hq).2
        exact ⟨(q.1.val, q.2.val), by simp [Aout, Ain, hq'], rfl⟩)
  rw [Finset.sum_add_distrib, arcCount_eq_card_filter D,
    arcCount_eq_card_filter (D.deleteVertices (S : Set V)),
    ← card_filter_prod_left D S, ← card_filter_prod_right D S, ← hcard_inter]
  change A.card + (Aout ∩ Ain).card = A₀.card + (Aout.card + Ain.card); omega

/-- Deleting `S` removes at most `∑ v ∈ S, (D.outDegree v + D.inDegree v)` arcs. -/
theorem arcCount_le_arcCount_deleteVertices_add_sum (D : Digraph V) (S : Finset V) :
    D.arcCount ≤ (D.deleteVertices (S : Set V)).arcCount +
      ∑ v ∈ S, (D.outDegree v + D.inDegree v) := by
  have h := arcCount_add_arcCount_induce_eq D S; omega

/-- Deleting `S` removes at most `S.card * (2 * Fintype.card V)` arcs. -/
theorem arcCount_le_arcCount_deleteVertices_add (D : Digraph V) (S : Finset V) :
    D.arcCount ≤ (D.deleteVertices (S : Set V)).arcCount + S.card * (2 * Fintype.card V) := by
  refine (arcCount_le_arcCount_deleteVertices_add_sum D S).trans ?_; gcongr
  calc ∑ v ∈ S, (D.outDegree v + D.inDegree v)
      ≤ ∑ _v ∈ S, (2 * Fintype.card V) := Finset.sum_le_sum fun v _ ↦ by
        have := outDegree_le_card D v; have := inDegree_le_card D v; omega
    _ = S.card * (2 * Fintype.card V) := by simp

/-- In a loopless finite digraph, deleting `S` removes at most
`S.card * (2 * (Fintype.card V - 1))` arcs. -/
theorem arcCount_le_arcCount_deleteVertices_add_loopless {D : Digraph V} (h : D.IsLoopless)
    (S : Finset V) :
    D.arcCount ≤
      (D.deleteVertices (S : Set V)).arcCount + S.card * (2 * (Fintype.card V - 1)) := by
  refine (arcCount_le_arcCount_deleteVertices_add_sum D S).trans ?_; gcongr
  calc ∑ v ∈ S, (D.outDegree v + D.inDegree v)
      ≤ ∑ _v ∈ S, (2 * (Fintype.card V - 1)) := Finset.sum_le_sum fun v _ ↦ by
        have := outDegree_lt_card h v; have := inDegree_lt_card h v; omega
    _ = S.card * (2 * (Fintype.card V - 1)) := by simp

end DegreeBoundsAndArcLoss

section OutStarDef
variable {V : Type*}

/-- A bundled directed `k`-out-star in a digraph `D`, consisting of a center vertex `center` and a
finite set `leaves` of `k` distinct vertices (not containing `center`) each receiving an arc from
`center`. -/
@[ext]
structure OutStar (D : Digraph V) (k : ℕ) where
  /-- The center vertex of the directed `k`-out-star. -/
  center : V
  /-- The finite set of `k` leaf vertices receiving arcs from `center`. -/
  leaves : Finset V
  /-- The center vertex is not a member of its own leaf set. -/
  notMem_leaves : center ∉ leaves
  /-- The leaf set has cardinality exactly `k`. -/
  card_leaves : leaves.card = k
  /-- Every leaf receives a directed arc from `center` in `D`. -/
  adj_leaves : ∀ v ∈ leaves, D.Adj center v

namespace OutStar

/-- The `0`-out-star centered at `v` with empty leaf set. -/
def zero (D : Digraph V) (v : V) : D.OutStar 0 where
  center := v; leaves := ∅; notMem_leaves := by simp
  card_leaves := rfl; adj_leaves := fun _ hv ↦ (Finset.notMem_empty _ hv).elim

/-- Definitional unfolding of `Digraph.OutStar.zero`. -/
lemma zero_def (D : Digraph V) (v : V) : (zero D v).center = v ∧ (zero D v).leaves = ∅ := ⟨rfl, rfl⟩

@[simp, grind =] theorem zero_center (D : Digraph V) (v : V) : (zero D v).center = v := rfl

@[simp, grind =] theorem zero_leaves (D : Digraph V) (v : V) : (zero D v).leaves = ∅ := rfl

/-- The finite vertex set `{s.center} ∪ s.leaves` of `s`, defined classically so callers need not
supply `[DecidableEq V]`. -/
noncomputable def vertices {D : Digraph V} {k : ℕ} (s : D.OutStar k) : Finset V := by
  classical exact insert s.center s.leaves

/-- Set-level definitional characterization of `OutStar.vertices`. -/
lemma vertices_def {D : Digraph V} {k : ℕ} (s : D.OutStar k) :
    (s.vertices : Set V) = insert s.center (s.leaves : Set V) := by
  classical
  change ((insert s.center s.leaves : Finset V) : Set V) = _
  exact Finset.coe_insert s.center s.leaves

/-- On a vertex type with `[DecidableEq V]`, `s.vertices` equals `insert s.center s.leaves`. -/
theorem vertices_eq_insert [DecidableEq V] {D : Digraph V} {k : ℕ} (s : D.OutStar k) :
    s.vertices = insert s.center s.leaves := by ext v; simp only [vertices, Finset.mem_insert]

/-- Membership characterization for `OutStar.vertices`. -/
@[simp, grind =] theorem mem_vertices_iff {D : Digraph V} {k : ℕ} (s : D.OutStar k) {v : V} :
    v ∈ s.vertices ↔ v = s.center ∨ v ∈ s.leaves := by
  classical rw [vertices_eq_insert, Finset.mem_insert]

/-- The center vertex belongs to `s.vertices`. -/
theorem center_mem_vertices {D : Digraph V} {k : ℕ} (s : D.OutStar k) : s.center ∈ s.vertices :=
  s.mem_vertices_iff.mpr (.inl rfl)

/-- The leaf set is a subset of `s.vertices`. -/
theorem leaves_subset_vertices {D : Digraph V} {k : ℕ} (s : D.OutStar k) :
    s.leaves ⊆ s.vertices := fun _ hv ↦ s.mem_vertices_iff.mpr (.inr hv)

/-- Every leaf vertex is distinct from the center vertex. -/
theorem ne_center_of_mem_leaves {D : Digraph V} {k : ℕ} (s : D.OutStar k) {v : V}
    (hv : v ∈ s.leaves) : v ≠ s.center := fun h ↦ s.notMem_leaves (h ▸ hv)

/-- A `k`-out-star spans exactly `k + 1` vertices. -/
@[simp] theorem card_vertices {D : Digraph V} {k : ℕ} (s : D.OutStar k) :
    s.vertices.card = k + 1 := by
  classical rw [vertices_eq_insert, Finset.card_insert_of_notMem s.notMem_leaves, s.card_leaves]

/-- The vertex set of any out-star is nonempty. -/
theorem vertices_nonempty {D : Digraph V} {k : ℕ} (s : D.OutStar k) : s.vertices.Nonempty :=
  ⟨s.center, s.center_mem_vertices⟩

/-- Disjointness of `s.vertices` from `T` splits into `s.center ∉ T` and disjointness of
`s.leaves` from `T`. -/
theorem disjoint_vertices_left {D : Digraph V} {k : ℕ} (s : D.OutStar k) {T : Finset V} :
    Disjoint s.vertices T ↔ s.center ∉ T ∧ Disjoint s.leaves T := by
  simp only [Finset.disjoint_left, mem_vertices_iff]
  exact ⟨fun h ↦ ⟨fun hc ↦ h (.inl rfl) hc, fun v hv ↦ h (.inr hv)⟩,
    fun ⟨hc, hL⟩ v hv hvT ↦ hv.elim (fun h ↦ hc (h ▸ hvT)) (fun hv ↦ hL hv hvT)⟩

/-- Lift a `k`-out-star along a spanning subdigraph inclusion `D₁ ≤ D₂`. -/
def ofLe {D₁ D₂ : Digraph V} {k : ℕ} (s : D₁.OutStar k) (h : D₁ ≤ D₂) : D₂.OutStar k where
  center := s.center; leaves := s.leaves; notMem_leaves := s.notMem_leaves
  card_leaves := s.card_leaves; adj_leaves := fun v hv ↦ h (s.adj_leaves v hv)

/-- Definitional unfolding of `Digraph.OutStar.ofLe`. -/
lemma ofLe_def {D₁ D₂ : Digraph V} {k : ℕ} (s : D₁.OutStar k) (h : D₁ ≤ D₂) :
    (s.ofLe h).center = s.center ∧ (s.ofLe h).leaves = s.leaves := ⟨rfl, rfl⟩

@[simp, grind =] theorem ofLe_center {D₁ D₂ : Digraph V} {k : ℕ} (s : D₁.OutStar k)
    (h : D₁ ≤ D₂) : (s.ofLe h).center = s.center := rfl

@[simp, grind =] theorem ofLe_leaves {D₁ D₂ : Digraph V} {k : ℕ} (s : D₁.OutStar k)
    (h : D₁ ≤ D₂) : (s.ofLe h).leaves = s.leaves := rfl

@[simp] theorem ofLe_vertices {D₁ D₂ : Digraph V} {k : ℕ} (s : D₁.OutStar k) (h : D₁ ≤ D₂) :
    (s.ofLe h).vertices = s.vertices := rfl

@[simp] theorem ofLe_refl {D : Digraph V} {k : ℕ} (s : D.OutStar k) : s.ofLe le_rfl = s := rfl

@[simp] theorem ofLe_trans {D₁ D₂ D₃ : Digraph V} {k : ℕ} (s : D₁.OutStar k) (h₁ : D₁ ≤ D₂)
    (h₂ : D₂ ≤ D₃) : (s.ofLe h₁).ofLe h₂ = s.ofLe (h₁.trans h₂) := rfl

/-- Transport a `k`-out-star along a digraph isomorphism `φ : D.Iso E`. -/
def mapIso {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ} (s : D.OutStar k) (φ : D.Iso E) :
    E.OutStar k where
  center := φ s.center
  leaves := s.leaves.map φ.toEquiv.toEmbedding
  notMem_leaves := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, not_exists, not_and]
    exact fun v hv hEq ↦ s.notMem_leaves (φ.injective hEq ▸ hv)
  card_leaves := by simp [s.card_leaves]
  adj_leaves := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw; exact φ.map_rel_iff.mpr (s.adj_leaves v hv)

/-- Definitional unfolding of `Digraph.OutStar.mapIso`. -/
lemma mapIso_def {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ} (s : D.OutStar k)
    (φ : D.Iso E) :
    (s.mapIso φ).center = φ s.center ∧
      (s.mapIso φ).leaves = s.leaves.map φ.toEquiv.toEmbedding := ⟨rfl, rfl⟩

@[simp, grind =] theorem mapIso_center {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ}
    (s : D.OutStar k) (φ : D.Iso E) : (s.mapIso φ).center = φ s.center := rfl

@[simp, grind =] theorem mapIso_leaves {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ}
    (s : D.OutStar k) (φ : D.Iso E) :
    (s.mapIso φ).leaves = s.leaves.map φ.toEquiv.toEmbedding := rfl

/-- Transporting an out-star along a digraph isomorphism maps its vertex set by `φ`. -/
@[simp] theorem mapIso_vertices {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ}
    (s : D.OutStar k) (φ : D.Iso E) :
    (s.mapIso φ).vertices = s.vertices.map φ.toEquiv.toEmbedding := by
  ext w
  simp only [mem_vertices_iff, mapIso_center, mapIso_leaves, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨s.center, .inl rfl, h.symm⟩)
      (fun ⟨v, hv, hw⟩ ↦ ⟨v, .inr hv, hw⟩),
    fun ⟨v, hv, hw⟩ ↦ hv.elim (fun h ↦ .inl (h ▸ hw.symm)) (fun hv ↦ .inr ⟨v, hv, hw⟩)⟩

@[simp] theorem mapIso_symm_mapIso {W : Type*} {D : Digraph V} {E : Digraph W} {k : ℕ}
    (s : D.OutStar k) (φ : D.Iso E) : (s.mapIso φ).mapIso φ.symm = s := by
  refine OutStar.ext (φ.symm_apply_apply s.center) ?_
  ext v; simp only [mapIso_leaves, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hvw⟩ ↦ by rwa [← hvw, ← hwu, φ.symm_apply_apply],
    fun hv ↦ ⟨φ v, ⟨v, hv, rfl⟩, φ.symm_apply_apply v⟩⟩

/-- Digraph isomorphisms preserve and reflect vertex disjointness of out-stars. -/
theorem disjoint_mapIso_vertices_iff {W : Type*} {D : Digraph V} {E : Digraph W} {k₁ k₂ : ℕ}
    (φ : D.Iso E) (s₁ : D.OutStar k₁) (s₂ : D.OutStar k₂) :
    Disjoint (s₁.mapIso φ).vertices (s₂.mapIso φ).vertices ↔ Disjoint s₁.vertices s₂.vertices := by
  simp [Finset.disjoint_map]

/-- Any `k`-out-star with `0 < k` in `D.deleteVertices (S : Set V)` is vertex-disjoint from `S`. -/
theorem disjoint_vertices_of_deleteVertices {D : Digraph V} {k : ℕ} {S : Finset V} (hk : 0 < k)
    (s : (D.deleteVertices (S : Set V)).OutStar k) : Disjoint s.vertices S := by
  rw [disjoint_vertices_left]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (s.card_leaves.symm ▸ hk)
  refine ⟨((deleteVertices_adj D (S : Set V) s.center u).mp (s.adj_leaves u hu)).1,
    Finset.disjoint_left.mpr fun v hv ↦ ?_⟩
  exact ((deleteVertices_adj D (S : Set V) s.center v).mp (s.adj_leaves v hv)).2.1

/-- On a finite vertex type, a `k`-out-star `s` implies `k ≤ D.outDegree s.center` (even if `D` has
self-loops). -/
theorem le_outDegree_center [Fintype V] {D : Digraph V} {k : ℕ} (s : D.OutStar k) :
    k ≤ D.outDegree s.center := by
  classical
  calc k = s.leaves.card := s.card_leaves.symm
    _ ≤ (Finset.univ.filter fun w ↦ D.Adj s.center w).card :=
      Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, s.adj_leaves v hv⟩
    _ = D.outDegree s.center := (outDegree_eq_card_filter D s.center).symm

end OutStar
end OutStarDef

section PigeonholeAndPacking
variable {V : Type*} [Fintype V]

/-- In a loopless finite digraph `D`, every vertex `v` with `k ≤ D.outDegree v` is the center of a
directed `k`-out-star. -/
theorem exists_outStar_of_outDegree_ge {D : Digraph V} (hD : D.IsLoopless) {v : V} {k : ℕ}
    (hk : k ≤ D.outDegree v) : ∃ s : D.OutStar k, s.center = v := by
  classical
  let N : Finset V := Finset.univ.filter fun w ↦ D.Adj v w
  have hN : N.card = D.outDegree v := (outDegree_eq_card_filter D v).symm
  obtain ⟨L, hLN, hLcard⟩ := Finset.exists_subset_card_eq (hN ▸ hk)
  exact ⟨⟨v, L, fun hv ↦ hD v (Finset.mem_filter.mp (hLN hv)).2, hLcard,
    fun w hw ↦ (Finset.mem_filter.mp (hLN hw)).2⟩, rfl⟩

/-- On a loopless finite digraph `D`, a vertex `v` centers a `k`-out-star iff
`k ≤ D.outDegree v`. -/
theorem exists_outStar_center_eq_iff {D : Digraph V} (hD : D.IsLoopless) (v : V) (k : ℕ) :
    (∃ s : D.OutStar k, s.center = v) ↔ k ≤ D.outDegree v :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.le_outDegree_center, exists_outStar_of_outDegree_ge hD⟩

/-- **Pigeonhole principle for outdegrees**: `k * Fintype.card V < D.arcCount` yields a vertex with
outdegree strictly greater than `k`. -/
theorem exists_outDegree_gt_of_mul_card_lt {D : Digraph V} {k : ℕ}
    (h : k * Fintype.card V < D.arcCount) : ∃ v : V, k < D.outDegree v := by
  by_contra hle; push Not at hle
  have hsum : D.arcCount ≤ k * Fintype.card V := by
    rw [← sum_outDegree_eq_arcCount]
    calc ∑ v : V, D.outDegree v ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ hle v
      _ = k * Fintype.card V := by simp [mul_comm]
  exact h.not_ge hsum

/-- **Pigeonhole principle for indegrees**: `k * Fintype.card V < D.arcCount` yields a vertex with
indegree strictly greater than `k`. -/
theorem exists_inDegree_gt_of_mul_card_lt {D : Digraph V} {k : ℕ}
    (h : k * Fintype.card V < D.arcCount) : ∃ v : V, k < D.inDegree v := by
  simpa [outDegree_reverse] using
    exists_outDegree_gt_of_mul_card_lt (D := D.reverse) (by simpa [arcCount_reverse] using h)

/-- If `D` is loopless and `k * Fintype.card V < D.arcCount`, then `D` contains a directed
`(k + 1)`-out-star. -/
theorem exists_outStar_succ_of_mul_card_lt {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (h : k * Fintype.card V < D.arcCount) : Nonempty (D.OutStar (k + 1)) := by
  obtain ⟨v, hv⟩ := exists_outDegree_gt_of_mul_card_lt h
  obtain ⟨s, _⟩ := exists_outStar_of_outDegree_ge hD (Nat.succ_le_of_lt hv)
  exact ⟨s⟩

/-- Complement-cardinality refinement: if `D` is loopless and
`k * (Fintype.card V - S.card) < (D.deleteVertices (S : Set V)).arcCount`, then `D` contains a
`(k + 1)`-out-star vertex-disjoint from `S`. -/
theorem exists_outStar_succ_disjoint_of_mul_sub_lt {D : Digraph V} (hD : D.IsLoopless)
    (S : Finset V) {k : ℕ}
    (h : k * (Fintype.card V - S.card) < (D.deleteVertices (S : Set V)).arcCount) :
    ∃ s : D.OutStar (k + 1), Disjoint s.vertices S := by
  classical
  have hsum_eq : (D.deleteVertices (S : Set V)).arcCount =
      ∑ v ∈ Finset.univ \ S, (D.deleteVertices (S : Set V)).outDegree v := by
    rw [← sum_outDegree_eq_arcCount, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hzero : ∑ v ∈ S, (D.deleteVertices (S : Set V)).outDegree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ outDegree_deleteVertices_of_mem (Finset.mem_coe.mpr hv)
    rw [hzero, add_zero]
  have hcard_sdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hex : ∃ v ∈ Finset.univ \ S, k < (D.deleteVertices (S : Set V)).outDegree v := by
    by_contra hle; push Not at hle
    have hbound : (D.deleteVertices (S : Set V)).arcCount ≤ k * (Fintype.card V - S.card) := by
      rw [hsum_eq, ← hcard_sdiff]
      calc ∑ v ∈ Finset.univ \ S, (D.deleteVertices (S : Set V)).outDegree v
          ≤ ∑ _v ∈ Finset.univ \ S, k := Finset.sum_le_sum hle
        _ = k * (Finset.univ \ S).card := by simp [mul_comm]
    exact h.not_ge hbound
  obtain ⟨v, _, hv⟩ := hex
  obtain ⟨s, _⟩ := exists_outStar_of_outDegree_ge (hD.deleteVertices (S : Set V))
    (Nat.succ_le_of_lt hv)
  exact ⟨s.ofLe (D.deleteVertices_le (S : Set V)),
    s.disjoint_vertices_of_deleteVertices (Nat.succ_pos k)⟩

/-- If `D` is loopless and `k * Fintype.card V < (D.deleteVertices (S : Set V)).arcCount`, then `D`
contains a `(k + 1)`-out-star vertex-disjoint from `S`. -/
theorem exists_outStar_succ_disjoint_of_mul_card_lt {D : Digraph V} (hD : D.IsLoopless)
    (S : Finset V) {k : ℕ}
    (h : k * Fintype.card V < (D.deleteVertices (S : Set V)).arcCount) :
    ∃ s : D.OutStar (k + 1), Disjoint s.vertices S :=
  exists_outStar_succ_disjoint_of_mul_sub_lt hD S <|
    lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.sub_le _ _)) h

/-- **Greedy out-star packing (sharp loopless bound)**: if `D` is loopless, `0 < k`, and for every
`t < m` we have
`t * (k + 1) * (2 * (Fintype.card V - 1)) + (k - 1) * (Fintype.card V - t * (k + 1)) < D.arcCount`,
then `D` contains `m` pairwise vertex-disjoint directed `k`-out-stars. -/
theorem exists_pairwise_disjoint_outStar_loopless {D : Digraph V} (hD : D.IsLoopless)
    {k m : ℕ} (hk : 0 < k)
    (h : ∀ t < m, t * (k + 1) * (2 * (Fintype.card V - 1)) +
      (k - 1) * (Fintype.card V - t * (k + 1)) < D.arcCount) :
    ∃ stars : Fin m → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨stars, hdisj⟩ := ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    let S : Finset V := Finset.univ.biUnion fun i : Fin m ↦ (stars i).vertices
    have hS_card : S.card = m * (k + 1) := by
      have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          fun i ↦ (stars i).vertices := fun i _ j _ hij ↦ hdisj hij
      rw [Finset.card_biUnion hpw]; simp [OutStar.card_vertices]
    have hloss := arcCount_le_arcCount_deleteVertices_add_loopless hD S
    rw [hS_card] at hloss
    have hstep := h m (Nat.lt_succ_self m)
    have hrem : (k - 1) * (Fintype.card V - S.card) < (D.deleteVertices (S : Set V)).arcCount := by
      rw [hS_card]; omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨s, hs_disj⟩ := exists_outStar_succ_disjoint_of_mul_sub_lt hD S (by simpa using hrem)
    refine ⟨Fin.snoc stars s, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · exact (hij rfl).elim
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hs_disj.mono_right (Finset.subset_biUnion_of_mem (fun r : Fin m ↦ (stars r).vertices)
        (Finset.mem_univ j'))
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hs_disj.mono_right (Finset.subset_biUnion_of_mem (fun r : Fin m ↦ (stars r).vertices)
        (Finset.mem_univ i'))).symm
    · simp only [Fin.snoc_castSucc]
      exact hdisj (fun heq ↦ hij (congrArg Fin.castSucc heq))

/-- **Greedy out-star packing**: if `D` is loopless, `0 < k`, and for every `t < m` we have
`t * (k + 1) * (2 * Fintype.card V) + (k - 1) * Fintype.card V < D.arcCount`, then `D` contains
`m` pairwise vertex-disjoint directed `k`-out-stars. -/
theorem exists_pairwise_disjoint_outStar {D : Digraph V} (hD : D.IsLoopless) {k m : ℕ}
    (hk : 0 < k)
    (h : ∀ t < m, t * (k + 1) * (2 * Fintype.card V) + (k - 1) * Fintype.card V < D.arcCount) :
    ∃ stars : Fin m → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar_loopless hD hk fun t ht ↦ lt_of_le_of_lt
    (add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    (h t ht)

/-- Single-inequality form of greedy out-star packing for `m + 1` stars. -/
theorem exists_pairwise_disjoint_outStar_succ {D : Digraph V} (hD : D.IsLoopless) {k m : ℕ}
    (hk : 0 < k)
    (h : m * (k + 1) * (2 * Fintype.card V) + (k - 1) * Fintype.card V < D.arcCount) :
    ∃ stars : Fin (m + 1) → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar hD hk fun t ht ↦ by
    have htm : t ≤ m := Nat.lt_succ_iff.mp ht; exact lt_of_le_of_lt (by gcongr) h

/-- **Real-ceiling greedy out-star packing**: if `D` is loopless, `0 < k`, and `r : ℝ` satisfies
`((t * (k + 1) * (2 * Fintype.card V) + (k - 1) * Fintype.card V : ℕ) : ℝ) < (D.arcCount : ℝ)`
for all `t : ℕ` with `(t : ℝ) < r`, then `D` contains `⌈r⌉₊` pairwise vertex-disjoint directed
`k`-out-stars. -/
theorem exists_pairwise_disjoint_outStar_natCeil {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hk : 0 < k) (r : ℝ)
    (h : ∀ t : ℕ, (t : ℝ) < r →
      ((t * (k + 1) * (2 * Fintype.card V) + (k - 1) * Fintype.card V : ℕ) : ℝ) <
        (D.arcCount : ℝ)) :
    ∃ stars : Fin ⌈r⌉₊ → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar hD hk fun t ht ↦ Nat.cast_lt.mp (h t (Nat.lt_ceil.mp ht))

/-- Real-subtraction convenience form of `exists_pairwise_disjoint_outStar_natCeil`. -/
theorem exists_pairwise_disjoint_outStar_natCeil_sub {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hk : 0 < k) (r : ℝ)
    (h : ∀ t : ℕ, (t : ℝ) < r →
      ((k : ℝ) - 1) * (Fintype.card V : ℝ) <
        (D.arcCount : ℝ) - (t : ℝ) * ((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ))) :
    ∃ stars : Fin ⌈r⌉₊ → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar_natCeil hD hk r fun t ht ↦ by
    have hsub := h t ht
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    push_cast; rw [hkcast]; linarith

/-- Non-quantified strict real bound yielding `⌈r⌉₊` pairwise vertex-disjoint `k`-out-stars
(valid for arbitrary `r : ℝ`, including `r ≤ 0`). -/
theorem exists_pairwise_disjoint_outStar_natCeil_of_lt {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hk : 0 < k) {r : ℝ}
    (h : r * ((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ)) +
      ((k : ℝ) - 1) * (Fintype.card V : ℝ) < (D.arcCount : ℝ)) :
    ∃ stars : Fin ⌈r⌉₊ → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar_natCeil_sub hD hk r fun t ht ↦ by
    have hmul : (t : ℝ) * (((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ))) ≤
        r * (((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ))) :=
      mul_le_mul_of_nonneg_right ht.le (by positivity)
    linarith

/-- Non-quantified weak real bound yielding `⌈r⌉₊` pairwise vertex-disjoint `k`-out-stars on a
nonempty finite vertex type `V`. -/
theorem exists_pairwise_disjoint_outStar_natCeil_of_le [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 0 < k) {r : ℝ}
    (h : r * ((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ)) +
      ((k : ℝ) - 1) * (Fintype.card V : ℝ) ≤ (D.arcCount : ℝ)) :
    ∃ stars : Fin ⌈r⌉₊ → D.OutStar k,
      Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices :=
  exists_pairwise_disjoint_outStar_natCeil_sub hD hk r fun t ht ↦ by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hmul : (t : ℝ) * (((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ))) <
        r * (((k : ℝ) + 1) * (2 * (Fintype.card V : ℝ))) :=
      mul_lt_mul_of_pos_right ht (by positivity)
    linarith

end PigeonholeAndPacking

section Witnesses

private def looplessTopPairStar {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ((⊤ : Digraph V).loopless).OutStar 2 where
  center := a; leaves := {b, c}
  notMem_leaves := by simp [hab, hac]
  card_leaves := Finset.card_pair hbc
  adj_leaves := fun v hv ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨trivial, hab⟩
    · exact ⟨trivial, hac⟩

/-- The empty digraph `⊥` on any vertex type admits no `k`-out-star for `0 < k`. -/
theorem isEmpty_outStar_bot {V : Type*} {k : ℕ} (hk : 0 < k) :
    IsEmpty ((⊥ : Digraph V).OutStar k) := by
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (s.card_leaves.symm ▸ hk)
  exact s.adj_leaves v hv

/-- On `Fin 3`, the loopless complete digraph admits an explicit directed `2`-out-star, while the
empty digraph admits no `1`-out-star. -/
theorem exists_fin_three_outStar_two :
    (∃ D : Digraph (Fin 3), D.IsLoopless ∧ Nonempty (D.OutStar 2)) ∧
      IsEmpty ((⊥ : Digraph (Fin 3)).OutStar 1) :=
  ⟨⟨(⊤ : Digraph (Fin 3)).loopless, isLoopless_loopless ⊤,
    ⟨looplessTopPairStar (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
      (by decide)⟩⟩,
    isEmpty_outStar_bot Nat.one_pos⟩

/-- On `Fin 6`, the loopless complete digraph contains two pairwise vertex-disjoint directed
`2`-out-stars. -/
theorem exists_fin_six_disjoint_outStar_two :
    ∃ D : Digraph (Fin 6), D.IsLoopless ∧
      ∃ stars : Fin 2 → D.OutStar 2,
        Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices := by
  let s₀ := looplessTopPairStar (a := (0 : Fin 6)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  let s₁ := looplessTopPairStar (a := (3 : Fin 6)) (b := 4) (c := 5)
    (by decide) (by decide) (by decide)
  refine ⟨(⊤ : Digraph (Fin 6)).loopless, isLoopless_loopless ⊤, ![s₀, s₁], ?_⟩
  have h01 : Disjoint s₀.vertices s₁.vertices := by
    rw [s₀.vertices_eq_insert, s₁.vertices_eq_insert]; decide
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa using h01
  · simpa using h01.symm
  · exact (hij rfl).elim

/-- Active non-vacuity witness for `exists_pairwise_disjoint_outStar` on `Fin 6`: the loopless
complete digraph has `30` arcs, strictly exceeding `t * 2 * 12` for `t < 2`, satisfying the
packing theorem hypotheses for `k = 1, m = 2`. -/
theorem exists_fin_six_active_packing_witness :
    ∃ D : Digraph (Fin 6), D.IsLoopless ∧
      (∀ t < 2, t * (1 + 1) * (2 * Fintype.card (Fin 6)) + (1 - 1) * Fintype.card (Fin 6) <
        D.arcCount) ∧
      ∃ stars : Fin 2 → D.OutStar 1,
        Pairwise fun i j ↦ Disjoint (stars i).vertices (stars j).vertices := by
  let D : Digraph (Fin 6) := (⊤ : Digraph (Fin 6)).loopless
  have hD : D.IsLoopless := isLoopless_loopless ⊤
  have hhyp : ∀ t < 2, t * (1 + 1) * (2 * Fintype.card (Fin 6)) +
      (1 - 1) * Fintype.card (Fin 6) < D.arcCount := fun t ht ↦ by
    simp only [D, arcCount_loopless_top, Fintype.card_fin]; omega
  exact ⟨D, hD, hhyp, exists_pairwise_disjoint_outStar hD Nat.one_pos hhyp⟩

/-- Sharpness of `0 < k` in `OutStar.disjoint_vertices_of_deleteVertices`: for `k = 0` on `Fin 3`,
a `0`-out-star in `D.deleteVertices ({0} : Set (Fin 3))` need not be disjoint from `{0}`. -/
theorem exists_fin_three_zero_outStar_not_disjoint :
    ∃ s : ((⊥ : Digraph (Fin 3)).deleteVertices (({0} : Finset (Fin 3)) : Set (Fin 3))).OutStar 0,
      ¬ Disjoint s.vertices ({0} : Finset (Fin 3)) :=
  ⟨OutStar.zero _ 0, fun hdisj ↦
    Finset.disjoint_left.mp hdisj (OutStar.center_mem_vertices _) (Finset.mem_singleton_self 0)⟩

/-- Sharpness of `IsLoopless` at `k = 0`: on `Fin 3`, `diagDigraph (Fin 3)` has `3` self-loops
(`0 * 3 < 3`), yet is not loopless and contains no `1`-out-star. -/
theorem exists_fin_three_looped_counterexample :
    ∃ D : Digraph (Fin 3), ¬ D.IsLoopless ∧
      0 * Fintype.card (Fin 3) < D.arcCount ∧ IsEmpty (D.OutStar 1) := by
  refine ⟨diagDigraph (Fin 3), fun h ↦ h 0 rfl, by simp [arcCount_diagDigraph], ⟨fun s ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [s.card_leaves]; exact Nat.one_pos)
  exact s.notMem_leaves ((s.adj_leaves v hv) ▸ hv)

/-- Sharpness of `IsLoopless` at positive `k`: on `Fin 3`, the complete looped digraph `⊤` has
`2 * 3 = 6 < 9 = (⊤ : Digraph (Fin 3)).arcCount`, yet admits no `3`-out-star. -/
theorem exists_fin_three_top_looped_counterexample :
    ∃ D : Digraph (Fin 3), ¬ D.IsLoopless ∧
      2 * Fintype.card (Fin 3) < D.arcCount ∧ IsEmpty (D.OutStar 3) := by
  refine ⟨⊤, fun h ↦ h 0 trivial, by rw [arcCount_top, Fintype.card_fin]; omega, ⟨fun s ↦ ?_⟩⟩
  have hle : s.vertices.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ s.vertices
  rw [s.card_vertices, Fintype.card_fin] at hle; omega

/-- Sharpness of the strict threshold `k * |V| < D.arcCount` on `Fin 3` (`k = 1`): the directed
3-cycle is loopless with `1 * 3 = 3 = D.arcCount`, yet admits no `2`-out-star. -/
theorem exists_fin_three_regular_threshold_sharpness :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧
      D.arcCount = 1 * Fintype.card (Fin 3) ∧ IsEmpty (D.OutStar 2) := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hD : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have hdeg : ∀ v : Fin 3, D.outDegree v = 1 := fun v ↦ by
    rw [outDegree_eq_card_filter]; fin_cases v <;> decide
  have harc : D.arcCount = 1 * Fintype.card (Fin 3) := by
    rw [← sum_outDegree_eq_arcCount]; simp [hdeg]
  refine ⟨D, hD, harc, ⟨fun s ↦ ?_⟩⟩
  have hle := s.le_outDegree_center; rw [hdeg s.center] at hle; omega

/-- Sharpness of the strict threshold `k * |V| < D.arcCount` on `Fin 4` (`k = 2`): the `2`-regular
circulant digraph `v = u + 1 ∨ v = u + 2` is loopless with `2 * 4 = 8 = D.arcCount`, yet admits no
`3`-out-star (even though `3 + 1 = 4` vertices fit inside `Fin 4`). -/
theorem exists_fin_four_regular_threshold_sharpness :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧
      D.arcCount = 2 * Fintype.card (Fin 4) ∧ IsEmpty (D.OutStar 3) := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1 ∨ v = u + 2⟩
  have hD : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have hdeg : ∀ v : Fin 4, D.outDegree v = 2 := fun v ↦ by
    rw [outDegree_eq_card_filter]; fin_cases v <;> decide
  have harc : D.arcCount = 2 * Fintype.card (Fin 4) := by
    rw [← sum_outDegree_eq_arcCount]; simp [hdeg]
  refine ⟨D, hD, harc, ⟨fun s ↦ ?_⟩⟩
  have hle := s.le_outDegree_center; rw [hdeg s.center] at hle; omega

end Witnesses

end Digraph

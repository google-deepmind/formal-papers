module

public import PaperLib.Combinatorics.StructuralDecomposition.CutRank
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card

/-!
# Subcubic Rank Layouts, Caterpillar Bounds, and Fundamental Rank-Width Laws

Building on `PaperLib.Combinatorics.StructuralDecomposition.CutRank`, this module develops Oum
and Seymour's subcubic rank layouts and rank-width foundations on canonical `SimpleGraph` carriers:

1. **Subcubic trees, tree-edge components, rank layouts, and bounded rank-width
   (`def:sd_cutrank_rankwidth`)**:
   - `SimpleGraph.IsSubcubicTree`, `SimpleGraph.treeEdgeSide`, `SimpleGraph.IsRankLayout`, and
     `SimpleGraph.HasRankwidthLe`, together with tree-edge bipartition complementation
     (`IsTree.compl_treeEdgeSide`), neighbor-side decomposition
     (`IsTree.treeEdgeSide_eq_singleton_union_biUnion`), isomorphism invariance, and monotonicity.
2. **Caterpillar rank layouts and `SimpleGraph.rankwidth` (`def:sd_cutrank_rankwidth`)**:
   - Explicit caterpillar subcubic rank layouts witnessing `G.HasRankwidthLe (Nat.card V)`, and the
     canonical rank-width invariant `SimpleGraph.rankwidth` with `@[simp]` threshold equivalence
     `rankwidth_le_iff`.
3. **Edgeless, complete, complement, and induced-subgraph laws
   (`thm:sd_cutrank_submodular_and_rankwidth`)**:
   - Exact characterizations `rankwidth_eq_zero_iff`, `rankwidth_bot`, `rankwidth_top`, and
     `rankwidth_completeGraph_of_two_le`, complementation stability `rankwidth_compl_le_add_one`,
     and hereditary monotonicity under induced graph embeddings (`Embedding.hasRankwidthLe`,
     `Embedding.rankwidth_le`, `HasRankwidthLe.induce`, `rankwidth_induce_le`).

## Main declarations

* `SimpleGraph.IsSubcubicTree`, `SimpleGraph.treeEdgeSide`, `SimpleGraph.IsRankLayout`,
  `SimpleGraph.HasRankwidthLe`, `SimpleGraph.rankwidth`
* `SimpleGraph.IsTree.compl_treeEdgeSide`,
  `SimpleGraph.IsTree.treeEdgeSide_eq_singleton_union_biUnion`
* `SimpleGraph.hasRankwidthLe_natCard`, `SimpleGraph.hasRankwidthLe_rankwidth`,
  `SimpleGraph.rankwidth_le_iff`, `SimpleGraph.rankwidth_le_natCard`, `SimpleGraph.Iso.rankwidth_eq`
* `SimpleGraph.rankwidth_eq_zero_iff`, `SimpleGraph.rankwidth_bot`, `SimpleGraph.rankwidth_top`,
  `SimpleGraph.rankwidth_completeGraph_of_two_le`, `SimpleGraph.rankwidth_compl_le_add_one`
* `SimpleGraph.Embedding.hasRankwidthLe`, `SimpleGraph.Embedding.rankwidth_le`,
  `SimpleGraph.HasRankwidthLe.induce`, `SimpleGraph.rankwidth_induce_le`

## Source correspondence

* — `IsSubcubicTree`, `isSubcubicTree_def`, `isSubcubicTree_iff`,
  `isSubcubicTree_iff_degree_le_three`, `treeEdgeSide`, `treeEdgeSide_def`, `mem_treeEdgeSide_iff`,
  `self_mem_treeEdgeSide`, `IsTree.disjoint_treeEdgeSide`, `IsTree.compl_treeEdgeSide`,
  `IsTree.treeEdgeSide_eq_singleton_union_biUnion`, `IsRankLayout`, `isRankLayout_def`,
  `isRankLayout_iff`, `exists_nontrivial_isSubcubicTree_and_isRankLayout_witness`,
  `HasRankwidthLe`, `hasRankwidthLe_def`, `hasRankwidthLe_iff`,
  `HasRankwidthLe.of_finite`, `HasRankwidthLe.mono`, `Iso.hasRankwidthLe_iff`,
  `HasRankwidthLe.of_forall_cutRank_le`, `hasRankwidthLe_natCard`, `rankwidth`,
  `rankwidth_def`, `hasRankwidthLe_rankwidth`,
  `rankwidth_le_iff`, `rankwidth_le_natCard`, `Iso.rankwidth_eq`.
* — `rankwidth_eq_zero_iff`, `rankwidth_bot`,
  `rankwidth_top`, `rankwidth_completeGraph_of_two_le`, `rankwidth_compl_le_add_one`,
  `Embedding.hasRankwidthLe`, `Embedding.rankwidth_le`, `HasRankwidthLe.induce`,
  `rankwidth_induce_le`.

## References

* Fedor Kuyanov, Aleks Kissinger, *Efficient Classical Simulation of Low-Rank-Width Quantum
  Circuits Using ZX-Calculus*, arXiv:2603.06764 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Walk

/-! ### Subcubic trees, tree-edge components, rank layouts, and rank-width -/
section RankLayoutsAndDefs

variable {V W I J : Type*}

/-- A simple graph `T : SimpleGraph I` is a *subcubic tree* if `I` is finite, `T` is a tree, and
every vertex `x : I` has `(T.neighborSet x).ncard ≤ 3`. -/
def IsSubcubicTree (T : SimpleGraph I) : Prop :=
  Finite I ∧ T.IsTree ∧ ∀ x : I, (T.neighborSet x).ncard ≤ 3

/-- Definitional unfolding of `SimpleGraph.IsSubcubicTree`. -/
lemma isSubcubicTree_def (T : SimpleGraph I) :
    T.IsSubcubicTree = (Finite I ∧ T.IsTree ∧ ∀ x : I, (T.neighborSet x).ncard ≤ 3) := rfl

/-- Equivalence unfolding `SimpleGraph.IsSubcubicTree`. -/
@[grind =] theorem isSubcubicTree_iff {T : SimpleGraph I} :
    T.IsSubcubicTree ↔ Finite I ∧ T.IsTree ∧ ∀ x : I, (T.neighborSet x).ncard ≤ 3 := Iff.rfl

/-- On a `Fintype` with decidable adjacency, `T.IsSubcubicTree` is equivalent to `T.IsTree` and
`∀ x, T.degree x ≤ 3`. -/
theorem isSubcubicTree_iff_degree_le_three [Fintype I] {T : SimpleGraph I} [DecidableRel T.Adj] :
    T.IsSubcubicTree ↔ T.IsTree ∧ ∀ x : I, T.degree x ≤ 3 := by
  simp only [isSubcubicTree_iff, Finite.of_fintype, true_and, ← card_neighborSet_eq_degree,
    Set.fintypeCard_eq_ncard]

/-- The vertex component `T.treeEdgeSide s t` of `s` in `T.deleteEdges {s(s, t)}`. -/
def treeEdgeSide (T : SimpleGraph I) (s t : I) : Set I :=
  {x : I | (T.deleteEdges {s(s, t)}).Reachable s x}

/-- Definitional unfolding of `SimpleGraph.treeEdgeSide`. -/
lemma treeEdgeSide_def (T : SimpleGraph I) (s t : I) :
    T.treeEdgeSide s t = {x : I | (T.deleteEdges {s(s, t)}).Reachable s x} := rfl

/-- Membership characterization for `SimpleGraph.treeEdgeSide`. -/
@[simp, grind =] theorem mem_treeEdgeSide_iff {T : SimpleGraph I} {s t x : I} :
    x ∈ T.treeEdgeSide s t ↔ (T.deleteEdges {s(s, t)}).Reachable s x := Iff.rfl

/-- The base vertex `s` always belongs to `T.treeEdgeSide s t`. -/
theorem self_mem_treeEdgeSide (T : SimpleGraph I) (s t : I) : s ∈ T.treeEdgeSide s t :=
  Reachable.refl s

/-- For any edge `{s, t}` of a tree `T`, the two sides `T.treeEdgeSide s t` and
`T.treeEdgeSide t s` are disjoint. -/
theorem IsTree.disjoint_treeEdgeSide {T : SimpleGraph I} (hT : T.IsTree) {s t : I}
    (hadj : T.Adj s t) : Disjoint (T.treeEdgeSide s t) (T.treeEdgeSide t s) := by
  rw [Set.disjoint_left]; intro x hxs hxt
  rw [mem_treeEdgeSide_iff] at hxs hxt; rw [Sym2.eq_swap] at hxt
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)
    (hxs.trans hxt.symm)

/-- For any edge `{s, t}` of a tree `T`, the opposite endpoint `t` does not belong to
`T.treeEdgeSide s t`. -/
theorem IsTree.notMem_treeEdgeSide {T : SimpleGraph I} (hT : T.IsTree) {s t : I}
    (hadj : T.Adj s t) : t ∉ T.treeEdgeSide s t :=
  Set.disjoint_right.mp (hT.disjoint_treeEdgeSide hadj) (self_mem_treeEdgeSide T t s)

/-- For any edge `{s, t}` of a tree `T`, every vertex belongs to either `T.treeEdgeSide s t` or
`T.treeEdgeSide t s`. -/
theorem IsTree.mem_treeEdgeSide_or {T : SimpleGraph I} (hT : T.IsTree) {s t : I}
    (hadj : T.Adj s t) (x : I) :
    x ∈ T.treeEdgeSide s t ∨ x ∈ T.treeEdgeSide t s := by
  by_cases hxs : (T.deleteEdges {s(s, t)}).Reachable s x
  · exact Or.inl hxs
  · right
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath s x
    have hmem : s(s, t) ∈ p.edges := p.mem_edges_of_not_reachable_deleteEdges hxs
    cases p with
    | nil => exact (hxs (Reachable.refl s)).elim
    | @cons _ w _ hadj_sw q =>
      have hs_not : s ∉ q.support := (cons_isPath_iff hadj_sw q).mp hp |>.2
      have htw : w = t := by
        rcases List.mem_cons.mp hmem with heq | hq_mem
        · exact (Sym2.eq_iff.mp heq.symm).elim And.right fun h ↦ (hadj.ne h.1).elim
        · exact (hs_not (q.fst_mem_support_of_mem_edges hq_mem)).elim
      subst htw
      rw [mem_treeEdgeSide_iff, Sym2.eq_swap]
      exact reachable_deleteEdges_iff_exists_walk.mpr
        ⟨q, fun hq_mem ↦ hs_not (q.fst_mem_support_of_mem_edges hq_mem)⟩

/-- Removing an edge `{s, t}` of a tree `T` partitions `I` into `T.treeEdgeSide s t` and
`T.treeEdgeSide t s`. -/
theorem IsTree.compl_treeEdgeSide {T : SimpleGraph I} (hT : T.IsTree) {s t : I}
    (hadj : T.Adj s t) : (T.treeEdgeSide s t)ᶜ = T.treeEdgeSide t s := by
  ext x
  exact ⟨fun hx ↦ (hT.mem_treeEdgeSide_or hadj x).resolve_left hx,
    fun hx hxs ↦ Set.disjoint_left.mp (hT.disjoint_treeEdgeSide hadj) hxs hx⟩

/-- Stepping into a neighbor `u ≠ t` of `s` in a tree `T` yields a subset
`T.treeEdgeSide u s ⊆ T.treeEdgeSide s t`. -/
theorem IsTree.treeEdgeSide_subset_of_adj {T : SimpleGraph I} (hT : T.IsTree)
    {u s t : I} (hadj_us : T.Adj u s) (hut : u ≠ t) :
    T.treeEdgeSide u s ⊆ T.treeEdgeSide s t := by
  have hne : s(s, u) ≠ s(s, t) := fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ hut h.2) (fun h ↦ hadj_us.ne h.2)
  have hadj_del : (T.deleteEdges {s(s, t)}).Adj s u := deleteEdges_adj.mpr ⟨hadj_us.symm, hne⟩
  intro x hux
  obtain ⟨p, _⟩ := hux.exists_isPath
  let pT : T.Walk u x := p.map (.ofLE (deleteEdges_le _))
  refine hadj_del.reachable.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨pT, fun he ↦ ?_⟩)
  have hs_T : s ∈ pT.support := pT.fst_mem_support_of_mem_edges he
  rw [Walk.support_map] at hs_T
  rcases List.mem_map.mp hs_T with ⟨z, hz, hzs⟩
  have hzs' : z = s := hzs
  exact hT.notMem_treeEdgeSide hadj_us
    (Walk.reachable_of_mem_support p.start_mem_support (hzs' ▸ hz))

/-- Decomposing `T.treeEdgeSide s t` across the remaining neighbors `T.neighborSet s \ {t}`. -/
theorem IsTree.treeEdgeSide_eq_singleton_union_biUnion {T : SimpleGraph I} (hT : T.IsTree)
    {s t : I} (hadj : T.Adj s t) :
    T.treeEdgeSide s t = {s} ∪ ⋃ u ∈ T.neighborSet s \ {t}, T.treeEdgeSide u s := by
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet]
  refine ⟨fun hxs ↦ ?_, ?_⟩
  · rcases eq_or_ne x s with rfl | hxs_ne
    · exact Or.inl rfl
    · right
      obtain ⟨p, hp⟩ := hxs.exists_isPath
      cases p with
      | nil => exact (hxs_ne rfl).elim
      | @cons _ u _ hadj_su q =>
        obtain ⟨hadj_T, hne_edge⟩ := deleteEdges_adj.mp hadj_su
        refine ⟨u, ⟨hadj_T, fun hut ↦ hne_edge (hut ▸ rfl)⟩, ?_⟩
        have hs_not : s ∉ q.support := (cons_isPath_iff hadj_su q).mp hp |>.2
        let qT : T.Walk u x := q.map (.ofLE (deleteEdges_le _))
        refine reachable_deleteEdges_iff_exists_walk.mpr ⟨qT, fun he ↦ hs_not ?_⟩
        have hs_T : s ∈ qT.support := qT.snd_mem_support_of_mem_edges he
        rw [Walk.support_map] at hs_T
        rcases List.mem_map.mp hs_T with ⟨z, hz, hzs⟩
        have hzs' : z = s := hzs
        exact hzs' ▸ hz
  · rintro (hxs | ⟨u, ⟨hadj_su, hut⟩, hux⟩)
    · exact hxs ▸ self_mem_treeEdgeSide T s t
    · exact hT.treeEdgeSide_subset_of_adj hadj_su.symm hut hux

/-- Stepping into a neighbor `u ≠ t` of `s` in a tree `T` yields a strict subset
`T.treeEdgeSide u s ⊂ T.treeEdgeSide s t`. -/
theorem IsTree.treeEdgeSide_ssubset_of_adj {T : SimpleGraph I} (hT : T.IsTree)
    {u s t : I} (hadj_us : T.Adj u s) (hut : u ≠ t) :
    T.treeEdgeSide u s ⊂ T.treeEdgeSide s t :=
  (hT.treeEdgeSide_subset_of_adj hadj_us hut).ssubset_of_ne fun heq ↦
    hT.notMem_treeEdgeSide hadj_us (heq.symm ▸ self_mem_treeEdgeSide T s t)

/-- Graph isomorphisms transport `SimpleGraph.treeEdgeSide` by direct image. -/
theorem Iso.treeEdgeSide_eq {T₁ : SimpleGraph I} {T₂ : SimpleGraph J} (e : T₁ ≃g T₂) (s t : I) :
    T₂.treeEdgeSide (e s) (e t) = e '' T₁.treeEdgeSide s t := by
  let edel : T₁.deleteEdges {s(s, t)} ≃g T₂.deleteEdges {s(e s, e t)} :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, RelIso.coe_fn_toEquiv,
          e.map_adj_iff, e.injective.eq_iff, implies_true] }
  ext y
  refine ⟨fun hy ↦ ⟨e.symm y, edel.reachable_iff.mp ?_, e.apply_symm_apply y⟩, ?_⟩
  · simpa [edel, e.apply_symm_apply] using hy
  · rintro ⟨_, hx, rfl⟩; exact edel.reachable_iff.mpr hx

/-- A *rank layout* `(T, lam)` consists of a finite subcubic tree `T : SimpleGraph I` and an
injective leaf map `lam : V → I` with `(T.neighborSet (lam v)).ncard ≤ 1` for every `v : V`. -/
def IsRankLayout (T : SimpleGraph I) (lam : V → I) : Prop :=
  T.IsSubcubicTree ∧ Function.Injective lam ∧ ∀ v : V, (T.neighborSet (lam v)).ncard ≤ 1

/-- Definitional unfolding of `SimpleGraph.IsRankLayout`. -/
lemma isRankLayout_def (T : SimpleGraph I) (lam : V → I) :
    IsRankLayout T lam =
      (T.IsSubcubicTree ∧ Function.Injective lam ∧ ∀ v : V, (T.neighborSet (lam v)).ncard ≤ 1) :=
  rfl

/-- Equivalence unfolding `SimpleGraph.IsRankLayout`. -/
@[grind =] theorem isRankLayout_iff {T : SimpleGraph I} {lam : V → I} :
    IsRankLayout T lam ↔
      T.IsSubcubicTree ∧ Function.Injective lam ∧ ∀ v : V, (T.neighborSet (lam v)).ncard ≤ 1 :=
  Iff.rfl

/-- Transporting a rank layout `(T₁, lam)` along a tree isomorphism `e : T₁ ≃g T₂` produces a rank
layout `(T₂, e ∘ lam)`. -/
theorem Iso.isRankLayout_comp {T₁ : SimpleGraph I} {T₂ : SimpleGraph J}
    (e : T₁ ≃g T₂) {lam : V → I} (hL : IsRankLayout T₁ lam) :
    IsRankLayout T₂ (e ∘ lam) := by
  have hnbhd : ∀ x : I, T₂.neighborSet (e x) = e '' T₁.neighborSet x := fun x ↦ by
    ext y
    refine ⟨fun h ↦ ⟨e.symm y, e.map_adj_iff.mp (by simpa [e.apply_symm_apply] using h),
      e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨_, hz, rfl⟩; exact e.map_adj_iff.mpr hz
  have : Finite I := hL.1.1
  refine ⟨⟨Finite.of_equiv I e.toEquiv, e.isTree_iff.mp hL.1.2.1, fun y ↦ ?_⟩,
    e.injective.comp hL.2.1, fun v ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [hnbhd x, Set.ncard_image_of_injective _ e.injective]; exact hL.1.2.2 x
  · dsimp only [Function.comp_apply]
    rw [hnbhd (lam v), Set.ncard_image_of_injective _ e.injective]; exact hL.2.2 v

/-- `[Nontrivial]` positive and negative witnesses for `SimpleGraph.IsSubcubicTree` and
`SimpleGraph.IsRankLayout`: `pathGraph 2` is a subcubic tree and `(pathGraph 2, id)` is a rank
layout, whereas the `4`-leaf star `completeBipartiteGraph (Fin 1) (Fin 4)` is not a subcubic tree
and `(pathGraph 3, id)` fails the leaf-degree condition at the middle vertex `1`. -/
theorem exists_nontrivial_isSubcubicTree_and_isRankLayout_witness :
    (pathGraph 2).IsSubcubicTree ∧ ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsSubcubicTree ∧
      IsRankLayout (pathGraph 2) id ∧ ¬ IsRankLayout (pathGraph 3) id := by
  have hp2 : (pathGraph 2).IsSubcubicTree := by
    refine ⟨inferInstance, isTree_pathGraph_add_one 1, fun x ↦ ?_⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  have hstar : ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsSubcubicTree := by
    intro h
    have h4 : 4 ≤ ((completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (.inl 0)).ncard := by
      have hsub : Set.range (Sum.inr : Fin 4 → Fin 1 ⊕ Fin 4) ⊆
          (completeBipartiteGraph (Fin 1) (Fin 4)).neighborSet (.inl 0) := by
        rintro _ ⟨i, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      simpa [Set.ncard_range_of_injective Sum.inr_injective] using Set.ncard_le_ncard hsub
    have h3 := h.2.2 (.inl 0)
    omega
  have hl2 : IsRankLayout (pathGraph 2) id := by
    refine ⟨hp2, Function.injective_id, fun v ↦ ?_⟩
    fin_cases v
    · have heq : (pathGraph 2).neighborSet 0 = {1} := by ext j; fin_cases j <;> decide
      change ((pathGraph 2).neighborSet 0).ncard ≤ 1
      rw [heq, Set.ncard_singleton]
    · have heq : (pathGraph 2).neighborSet 1 = {0} := by ext j; fin_cases j <;> decide
      change ((pathGraph 2).neighborSet 1).ncard ≤ 1
      rw [heq, Set.ncard_singleton]
  have hnl3 : ¬ IsRankLayout (pathGraph 3) id := by
    intro h
    have h2 : 2 ≤ ((pathGraph 3).neighborSet 1).ncard := by
      have hsub : ({(0 : Fin 3), 2} : Set (Fin 3)) ⊆ (pathGraph 3).neighborSet 1 := by
        rintro x (rfl | rfl) <;> decide
      have hcard := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)] at hcard
    have h1 : ((pathGraph 3).neighborSet 1).ncard ≤ 1 := h.2.2 1
    omega
  exact ⟨hp2, hstar, hl2, hnl3⟩

/-- `G : SimpleGraph V` *has rank-width at most `k`* if `Subsingleton V` (i.e., `|V| ≤ 1`) or `G`
admits a rank layout `(T, lam)` on `Fin m` whose edge cuts have binary cut-rank at most `k`. -/
def HasRankwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  Subsingleton V ∨
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (lam : V → Fin m),
      IsRankLayout T lam ∧ ∀ ⦃s t : Fin m⦄, T.Adj s t → G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k

/-- Definitional unfolding of `SimpleGraph.HasRankwidthLe`. -/
lemma hasRankwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasRankwidthLe k = (Subsingleton V ∨
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (lam : V → Fin m),
        IsRankLayout T lam ∧
          ∀ ⦃s t : Fin m⦄, T.Adj s t → G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k) := rfl

/-- Equivalence unfolding `SimpleGraph.HasRankwidthLe`. -/
@[simp, grind =] theorem hasRankwidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasRankwidthLe k ↔ Subsingleton V ∨
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (lam : V → Fin m),
        IsRankLayout T lam ∧
          ∀ ⦃s t : Fin m⦄, T.Adj s t → G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k := Iff.rfl

/-- Any rank layout on an arbitrary index type `I` (which is finite by `IsSubcubicTree`) witnesses
`G.HasRankwidthLe k`. -/
theorem HasRankwidthLe.of_finite {G : SimpleGraph V} {k : ℕ}
    {T : SimpleGraph I} {lam : V → I} (hL : IsRankLayout T lam)
    (hcut : ∀ ⦃s t : I⦄, T.Adj s t → G.cutRank (lam ⁻¹' T.treeEdgeSide s t) ≤ k) :
    G.HasRankwidthLe k := by
  have : Finite I := hL.1.1
  let _ : Fintype I := Fintype.ofFinite I
  let iso := Iso.map (Fintype.equivFin I) T
  refine Or.inr ⟨Fintype.card I, _, iso ∘ lam, iso.isRankLayout_comp hL, fun s t hadj ↦ ?_⟩
  obtain ⟨s₀, rfl⟩ := iso.surjective s; obtain ⟨t₀, rfl⟩ := iso.surjective t
  rw [iso.treeEdgeSide_eq, Set.preimage_comp, Set.preimage_image_eq _ iso.injective]
  exact hcut (iso.map_adj_iff.mp hadj)

/-- Width monotonicity of `SimpleGraph.HasRankwidthLe`. -/
theorem HasRankwidthLe.mono {G : SimpleGraph V} {k l : ℕ}
    (h : G.HasRankwidthLe k) (hkl : k ≤ l) : G.HasRankwidthLe l :=
  h.elim Or.inl fun ⟨m, T, lam, hL, hcut⟩ ↦
    Or.inr ⟨m, T, lam, hL, fun _ _ hadj ↦ (hcut hadj).trans hkl⟩

private lemma Iso.hasRankwidthLe_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : G.HasRankwidthLe k) : H.HasRankwidthLe k := by
  rcases h with hsub | ⟨m, T, lam, hL, hcut⟩
  · exact Or.inl (e.toEquiv.subsingleton_congr.mp hsub)
  · refine Or.inr ⟨m, T, lam ∘ e.symm,
      ⟨hL.1, hL.2.1.comp e.symm.injective, fun w ↦ hL.2.2 (e.symm w)⟩, fun s t hadj ↦ ?_⟩
    have himg : e '' (lam ⁻¹' T.treeEdgeSide s t) = (lam ∘ e.symm) ⁻¹' T.treeEdgeSide s t := by
      ext w; simp only [Set.mem_image, Set.mem_preimage, Function.comp_apply]
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (e.symm_apply_apply v).symm ▸ hv,
        fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
    rw [← himg, cutRank_def, e.cutRankOver_image, ← cutRank_def]; exact hcut hadj

/-- Graph isomorphism invariance of `SimpleGraph.HasRankwidthLe`. -/
theorem Iso.hasRankwidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : G.HasRankwidthLe k ↔ H.HasRankwidthLe k :=
  ⟨e.hasRankwidthLe_imp, e.symm.hasRankwidthLe_imp⟩
end RankLayoutsAndDefs

/-! ### Caterpillar rank layouts and definition of `SimpleGraph.rankwidth` -/
section CaterpillarAndRankwidth

variable {V W : Type*}
private def caterpillarGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | .inl i, .inl j => (pathGraph n).Adj i j | .inl i, .inr j | .inr j, .inl i => i = j
      | .inr _, .inr _ => False
  symm.symm x y := by rcases x with i | i <;> rcases y with j | j <;> simp [adj_comm, eq_comm]
  loopless.irrefl x := by rcases x with i | i <;> simp

private lemma isRankLayout_caterpillarGraph {n : ℕ} (hn : 1 ≤ n) :
    IsRankLayout (caterpillarGraph n) (Sum.inr : Fin n → Fin n ⊕ Fin n) := by
  have hleaf_nbhd : ∀ i : Fin n, (caterpillarGraph n).neighborSet (.inr i) = {.inl i} := by
    intro i; ext y; rcases y with j | j <;> simp [caterpillarGraph, eq_comm]
  have hspine_nbhd : ∀ i : Fin n, (caterpillarGraph n).neighborSet (.inl i) =
      insert (.inr i) (Sum.inl '' (pathGraph n).neighborSet i) := by
    intro i; ext y; rcases y with j | j <;> simp [caterpillarGraph, eq_comm]
  have hpath_deg : ∀ i : Fin n, ((pathGraph n).neighborSet i).ncard ≤ 2 := fun i ↦ by
    have hsub : (pathGraph n).neighborSet i ⊆
        {j : Fin n | j.val = i.val - 1} ∪ {j : Fin n | j.val = i.val + 1} := fun j hj ↦
      (pathGraph_adj.mp hj).elim (fun _ ↦ Or.inr (by dsimp; omega))
        (fun _ ↦ Or.inl (by dsimp; omega))
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb ↦ Fin.ext (Eq.trans ha (Eq.symm hb)))
      (Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb ↦ Fin.ext (Eq.trans ha (Eq.symm hb)))))
  have hconn : (caterpillarGraph n).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    let ι : pathGraph (k + 1) →g caterpillarGraph (k + 1) := ⟨Sum.inl, fun h ↦ h⟩
    have hsp : ∀ i : Fin (k + 1), (caterpillarGraph (k + 1)).Reachable (.inl 0) (.inl i) :=
      fun i ↦ ((connected_pathGraph_add_one k) 0 i).map ι
    have hall : ∀ x : Fin (k + 1) ⊕ Fin (k + 1), (caterpillarGraph (k + 1)).Reachable (.inl 0) x
      | .inl i => hsp i
      | .inr i => (hsp i).trans (Adj.reachable (G := caterpillarGraph (k + 1)) (rfl : i = i))
    exact (connected_iff _).mpr ⟨fun x y ↦ (hall x).symm.trans (hall y), ⟨.inl 0⟩⟩
  have hacyc : (caterpillarGraph n).IsAcyclic := by
    intro x c hc
    have hsub : ∀ v ∈ c.support, v ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
      intro v hv; rcases v with i | i
      · exact ⟨i, rfl⟩
      · have hsub1 : ((caterpillarGraph n).neighborSet (.inr i)).Subsingleton :=
          hleaf_nbhd i ▸ Set.subsingleton_singleton
        rcases eq_or_ne (Sum.inr i) x with rfl | hne
        · exact (hc.snd_ne_penultimate
            (hsub1 (c.adj_snd hc.not_nil) (c.adj_penultimate hc.not_nil).symm)).elim
        · exact (hc.isTrail.notMem_support_of_subsingleton_neighborSet hne hne hsub1 hv).elim
    let c_ind := c.induce (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) hsub
    let proj : (caterpillarGraph n).induce (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) →g
        pathGraph n :=
      { toFun := fun z ↦ Sum.elim id id z.val
        map_rel' := fun {a b} hab ↦ by
          rcases a with ⟨i | _, ⟨_, h⟩⟩
          · rcases b with ⟨j | _, ⟨_, h⟩⟩
            · exact hab
            · cases h
          · cases h }
    have hproj_inj : Function.Injective proj := by
      rintro ⟨i | _, ⟨_, h⟩⟩ ⟨j | _, ⟨_, h'⟩⟩ hij
      · exact Subtype.ext (congrArg Sum.inl hij)
      · cases h'
      · cases h
      · cases h
    have hsupp : c_ind.support.map Subtype.val = c.support := by
      simp [c_ind, Walk.support_induce, List.attach_map_subtype_val]
    have hedges : c_ind.edges.map (Sym2.map Subtype.val) = c.edges := by
      have aux : ∀ {a b : Fin n ⊕ Fin n} (w : (caterpillarGraph n).Walk a b)
          (hw : ∀ v ∈ w.support, v ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)),
          (w.induce _ hw).edges.map (Sym2.map Subtype.val) = w.edges := by
        intro a b w hw; induction w with
        | nil => rfl
        | @cons _ _ _ _ w ih =>
          simpa [Walk.induce] using ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv))
      exact aux c hsub
    have hc_ind : c_ind.IsCycle := by
      rw [isCycle_def] at hc ⊢
      refine ⟨(isTrail_def _).mpr
        (List.Nodup.of_map _ (hedges.symm ▸ hc.1.edges_nodup)), fun hnil ↦ ?_, ?_⟩
      · have hlen : c.edges.length = 0 := by rw [← hedges, hnil]; rfl
        exact hc.2.1 (Walk.length_eq_zero_iff.mp (by simpa using hlen)).eq_nil
      · have htl := hc.2.2; rw [← hsupp, ← List.map_tail] at htl
        exact List.Nodup.of_map _ htl
    exact isAcyclic_pathGraph n (c_ind.map proj) (hc_ind.map hproj_inj)
  refine ⟨⟨inferInstance, ⟨hconn, hacyc⟩, ?_⟩, Sum.inr_injective, fun i ↦ ?_⟩
  · rintro (i | i)
    · rw [hspine_nbhd i]
      refine (Set.ncard_insert_le _ _).trans ?_
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]; have hi := hpath_deg i; omega
    · rw [hleaf_nbhd i, Set.ncard_singleton]; omega
  · rw [hleaf_nbhd i, Set.ncard_singleton]

/-- Every uniform cut-rank upper bound `∀ S, G.cutRank S ≤ k` implies `G.HasRankwidthLe k` via the
caterpillar rank layout. -/
theorem HasRankwidthLe.of_forall_cutRank_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hall : ∀ S : Set V, G.cutRank S ≤ k) : G.HasRankwidthLe k := by
  rcases le_or_gt (Nat.card V) 1 with hle1 | hgt1
  · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp hle1)
  · let _ : Fintype V := Fintype.ofFinite V
    have hcard : 1 ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    exact HasRankwidthLe.of_finite
      (T := caterpillarGraph (Fintype.card V)) (lam := Sum.inr ∘ e)
      ⟨(isRankLayout_caterpillarGraph hcard).1, Sum.inr_injective.comp e.injective,
        fun v ↦ (isRankLayout_caterpillarGraph hcard).2.2 (e v)⟩
      fun _ _ _ ↦ hall _

/-- Every finite simple graph `G : SimpleGraph V` has rank-width at most `Nat.card V`. -/
theorem hasRankwidthLe_natCard [Finite V] (G : SimpleGraph V) : G.HasRankwidthLe (Nat.card V) :=
  HasRankwidthLe.of_forall_cutRank_le fun S ↦ (G.cutRank_le_ncard S).trans (Set.ncard_le_card S)

/-- The *rank-width* `G.rankwidth` of a finite simple graph `G`, i.e.,
`sInf {k : ℕ | G.HasRankwidthLe k}`. -/
@[nolint unusedArguments]
noncomputable def rankwidth [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasRankwidthLe k}

/-- Definitional unfolding of `SimpleGraph.rankwidth`. -/
@[nolint unusedArguments]
lemma rankwidth_def [Finite V] (G : SimpleGraph V) :
    G.rankwidth = sInf {k : ℕ | G.HasRankwidthLe k} := rfl

/-- Every finite simple graph `G` achieves `G.HasRankwidthLe G.rankwidth`. -/
theorem hasRankwidthLe_rankwidth [Finite V] (G : SimpleGraph V) : G.HasRankwidthLe G.rankwidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasRankwidthLe k}) ⟨Nat.card V, G.hasRankwidthLe_natCard⟩

/-- On a finite vertex type, `G.rankwidth ≤ k` if and only if `G.HasRankwidthLe k`. -/
@[simp, grind =] theorem rankwidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.rankwidth ≤ k ↔ G.HasRankwidthLe k :=
  ⟨G.hasRankwidthLe_rankwidth.mono, fun hk ↦ Nat.sInf_le hk⟩

/-- On a finite vertex type `V`, `G.rankwidth ≤ Nat.card V`. -/
theorem rankwidth_le_natCard [Finite V] (G : SimpleGraph V) : G.rankwidth ≤ Nat.card V :=
  rankwidth_le_iff.mpr G.hasRankwidthLe_natCard

/-- Graph isomorphism invariance of `SimpleGraph.rankwidth`. -/
theorem Iso.rankwidth_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.rankwidth = H.rankwidth :=
  le_antisymm (rankwidth_le_iff.mpr (e.hasRankwidthLe_iff.mpr H.hasRankwidthLe_rankwidth))
    (rankwidth_le_iff.mpr (e.hasRankwidthLe_iff.mp G.hasRankwidthLe_rankwidth))
end CaterpillarAndRankwidth

/-! ### Exact formulas, complement stability, induced subgraphs, and disjoint sums -/
section RankwidthProperties

variable {V W : Type*}

/-- On a finite vertex type `V`, `G.rankwidth = 0` if and only if `G = ⊥`. -/
theorem rankwidth_eq_zero_iff [Finite V] {G : SimpleGraph V} : G.rankwidth = 0 ↔ G = ⊥ := by
  refine ⟨fun hrw ↦ ?_, fun hbot ↦ ?_⟩
  · rcases rankwidth_le_iff.mp hrw.le with hsub | ⟨m, T, lam, hL, hcut⟩
    · ext u v; exact iff_of_false (fun hadj ↦ hadj.ne (Subsingleton.elim u v)) (by simp)
    · ext u v; simp only [bot_adj, iff_false]; intro hadj
      have : Nontrivial (Fin m) := ⟨lam u, lam v, hL.2.1.ne hadj.ne⟩
      obtain ⟨p, hp_adj⟩ := hL.1.2.1.connected.preconnected.exists_adj_of_nontrivial (lam u)
      have hsub1 : (T.neighborSet (lam u)).Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp
          ((Set.coe_ncard_eq_encard _).symm.le.trans (WithTop.coe_le_coe.mpr (hL.2.2 u)))
      have hemp : T.neighborSet (lam u) \ {p} = ∅ := by
        ext z; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; exact fun hz hzp ↦ hzp (hsub1 hz hp_adj)
      have hpre : lam ⁻¹' T.treeEdgeSide (lam u) p = {u} := by
        rw [hL.1.2.1.treeEdgeSide_eq_singleton_union_biUnion hp_adj, hemp]
        ext w; simp [hL.2.1.eq_iff]
      exact cutRank_eq_zero_iff.mp (Nat.le_zero.mp (hpre ▸ hcut hp_adj)) u rfl v hadj.ne.symm hadj
  · subst hbot; rw [← Nat.le_zero, rankwidth_le_iff]
    exact HasRankwidthLe.of_forall_cutRank_le fun _ ↦
      (cutRank_eq_zero_iff.mpr fun _ _ _ _ h ↦ h).le

/-- The edgeless graph `⊥` on any finite vertex type has rank-width `0`. -/
@[simp] theorem rankwidth_bot [Finite V] : (⊥ : SimpleGraph V).rankwidth = 0 :=
  rankwidth_eq_zero_iff.mpr rfl

/-- On any finite `[Nontrivial V]`, the complete graph `(⊤ : SimpleGraph V)` has rank-width `1`. -/
@[simp] theorem rankwidth_top [Finite V] [Nontrivial V] : (⊤ : SimpleGraph V).rankwidth = 1 := by
  refine le_antisymm
    (rankwidth_le_iff.mpr (HasRankwidthLe.of_forall_cutRank_le fun S ↦
      (isModule_top S).cutRank_le_one)) ?_
  by_contra! hlt
  have hbot := rankwidth_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  rwa [hbot] at hadj

/-- For every `2 ≤ n`, `(completeGraph (Fin n)).rankwidth = 1`. -/
theorem rankwidth_completeGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).rankwidth = 1 := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  exact rankwidth_top

/-- Graph complementation increases rank-width by at most `1`: `Gᶜ.rankwidth ≤ G.rankwidth + 1`. -/
theorem rankwidth_compl_le_add_one [Finite V] (G : SimpleGraph V) :
    Gᶜ.rankwidth ≤ G.rankwidth + 1 := by
  rw [rankwidth_le_iff]
  exact G.hasRankwidthLe_rankwidth.elim Or.inl fun ⟨m, T, lam, hL, hcut⟩ ↦
    Or.inr ⟨m, T, lam, hL, fun _ _ hadj ↦
      (G.cutRank_compl_le_add_one _).trans (Nat.add_le_add_right (hcut hadj) 1)⟩

/-- Induced graph embeddings preserve `HasRankwidthLe`. -/
theorem Embedding.hasRankwidthLe [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) {k : ℕ} (hG : G.HasRankwidthLe k) : H.HasRankwidthLe k :=
  hG.elim (fun hsub ↦ Or.inl ⟨fun a b ↦ f.injective (hsub.elim (f a) (f b))⟩)
    fun ⟨m, T, lam, hL, hcut⟩ ↦ Or.inr ⟨m, T, lam ∘ f,
      ⟨hL.1, hL.2.1.comp f.injective, fun w ↦ hL.2.2 (f w)⟩,
      fun s t hadj ↦ (f.cutRank_preimage_le (lam ⁻¹' T.treeEdgeSide s t)).trans (hcut hadj)⟩

/-- Induced graph embeddings do not increase rank-width. -/
theorem Embedding.rankwidth_le [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) : H.rankwidth ≤ G.rankwidth :=
  rankwidth_le_iff.mpr (f.hasRankwidthLe G.hasRankwidthLe_rankwidth)

/-- Hereditary closure of `HasRankwidthLe` under induced subgraphs. -/
theorem HasRankwidthLe.induce [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasRankwidthLe k) (U : Set V) : (G.induce U).HasRankwidthLe k :=
  (Embedding.induce U).hasRankwidthLe hG

/-- Induced-subgraph monotonicity of `SimpleGraph.rankwidth`:
`(G.induce U).rankwidth ≤ G.rankwidth`. -/
theorem rankwidth_induce_le [Finite V] (G : SimpleGraph V) (U : Set V) :
    (G.induce U).rankwidth ≤ G.rankwidth :=
  (Embedding.induce U).rankwidth_le
end RankwidthProperties

end SimpleGraph

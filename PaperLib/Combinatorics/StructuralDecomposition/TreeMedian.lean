module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

/-!
# Universe Smallness, Nonempty Bag Pruning, Path Interception, and Tree Medians

This module develops foundational structural operations on tree decompositions over arbitrary,
possibly infinite simple graphs `G : SimpleGraph V` (`V : Type u`) alongside the unique tree median
of any triple of vertices in a tree `T`:

1. **Pullbacks, universe smallness, and nonempty bag pruning for tree decompositions**:
   - `SimpleGraph.IsTreeDecomposition.comap_embedding`: pulling a tree decomposition back along an
     induced graph embedding `f : H ↪g G` via preimages `fun t ↦ f ⁻¹' X t`.
   - `SimpleGraph.IsTreeDecomposition.exists_small_subtree_of_map`: given a tree decomposition
     `(T, X)` over a possibly higher-universe index type `I` and a selection `τ : V → I` with
     `v ∈ X (τ v)`, the subtree hull of `Set.range τ` together with witnessing edge bags admits an
     explicit `Small.{u}` tree reindexing via `SimpleGraph.Walk.getVert`.
   - `SimpleGraph.IsTreeDecomposition.exists_small_index`: every tree decomposition over any
     universe `I : Type v` can be reindexed to an index tree `T' : SimpleGraph J` in `Type u` whose
     bags form a subset of those of `(T, X)`.
   - `SimpleGraph.IsTreeDecomposition.exists_nonempty_bags`: when `G` is connected, restricting a
     tree decomposition `(T, X)` to `{t : I | (X t).Nonempty}` yields a tree decomposition with
     every bag nonempty.
2. **Path interception and unique tree medians**:
   - `SimpleGraph.IsTreeDecomposition.exists_mem_bag_of_walk_of_mem_path`: every walk in `G` from
     `X r` to `X t` meets `X s` for every vertex `s` on the unique `T`-path between `r` and `t`.
   - `SimpleGraph.IsTree.existsUnique_mem_uniquePath_triple` and `SimpleGraph.IsTree.median`: the
     unique median vertex `hT.median t₁ t₂ t₃` lying on all three pairwise unique paths in `T`, with
     symmetry, majority laws, geodesic characterization, distance additivity, and concrete witnesses
     on `pathGraph 3`.

## Main declarations

* `SimpleGraph.IsTreeDecomposition.comap_embedding`,
  `SimpleGraph.IsTreeDecomposition.mem_bag_of_mem_uniquePath`,
  `SimpleGraph.IsTreeDecomposition.restrict_subtree`,
  `SimpleGraph.IsTreeDecomposition.exists_small_subtree_of_map`,
  `SimpleGraph.IsTreeDecomposition.exists_small_index`,
  `SimpleGraph.IsTreeDecomposition.exists_nonempty_bags`
* `SimpleGraph.IsTreeDecomposition.exists_mem_bag_of_walk_of_mem_path`
* `SimpleGraph.IsTree.existsUnique_mem_uniquePath_triple`, `SimpleGraph.IsTree.median`,
  `SimpleGraph.IsTree.median_def`, `SimpleGraph.IsTree.median_mem_uniquePath_left`,
  `SimpleGraph.IsTree.median_mem_uniquePath_mid`,
  `SimpleGraph.IsTree.median_mem_uniquePath_right`, `SimpleGraph.IsTree.median_eq_iff`,
  `SimpleGraph.IsTree.median_comm_left`, `SimpleGraph.IsTree.median_comm_right`,
  `SimpleGraph.IsTree.median_self_left`, `SimpleGraph.IsTree.median_self_right`,
  `SimpleGraph.IsTree.median_eq_of_mem_uniquePath`, `SimpleGraph.IsTree.dist_add_dist_median`
* `SimpleGraph.IsTree.median_pathGraph_three`

## References

* Eli Berger, Paul Seymour, *Bounded diameter tree-decompositions*, arXiv:2306.13282 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-! ### 1. Pullbacks, Universe Smallness, and Nonempty Bag Pruning for Tree Decompositions -/

section SmallIndexAndPruning

variable {V : Type u} {I : Type v}

/-- Pulling back a tree decomposition `(T, X)` of `G` along an induced graph embedding
`f : H ↪g G` yields a tree decomposition `(T, fun t ↦ f ⁻¹' X t)` of `H`. -/
theorem IsTreeDecomposition.comap_embedding {G : SimpleGraph V} {W : Type*} {H : SimpleGraph W}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (f : H ↪g G) :
    H.IsTreeDecomposition T (fun t ↦ f ⁻¹' X t) := by
  refine ⟨hTD.isTree, ?_, ?_, ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hTD.exists_mem_of_vertex (f w)
  · intro u v hadj; exact hTD.exists_bag_of_adj (f.map_rel_iff.mpr hadj)
  · intro w; exact hTD.preconnected_fiber (f w)

/-- Every vertex fiber `{t : I | v ∈ X t}` of a tree decomposition is closed under the unique path
in `T`. -/
theorem IsTreeDecomposition.mem_bag_of_mem_uniquePath {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {v : V} {r t s : I}
    (hr : v ∈ X r) (ht : v ∈ X t) (hs : s ∈ (hTD.isTree.uniquePath r t).support) :
    v ∈ X s :=
  (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
    hr ht (hTD.isTree.uniquePath_isPath r t) hs

/-- Restricting a tree decomposition `(T, X)` to a subtree `H : T.Subgraph` whose vertex set
contains at least one bag for every vertex and at least one common bag for every edge of `G` yields
a tree decomposition `(H.coe, fun t ↦ X t.1)` of `G`. -/
theorem IsTreeDecomposition.restrict_subtree {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {H : T.Subgraph} (hH : H.IsSubtree)
    (hvert : ∀ v : V, ∃ t ∈ H.verts, v ∈ X t)
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → ∃ t ∈ H.verts, u ∈ X t ∧ v ∈ X t) :
    G.IsTreeDecomposition H.coe (fun t : H.verts ↦ X t.val) := by
  refine ⟨hH.isTree, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
    obtain ⟨t, htH, hvt⟩ := hvert v; exact ⟨t, htH, hvt⟩
  · intro u v hadj; obtain ⟨t, htH, hu, hv⟩ := hedge hadj; exact ⟨⟨t, htH⟩, hu, hv⟩
  · intro v; rw [hH.isTree.preconnected_induce_iff_forall_isPath_subset]
    intro r t hr ht p hp s hs
    rw [hH.isTree.uniquePath_eq_of_isPath hp] at hs
    have himg := hTD.isTree.image_val_verts_pathSubgraph_coe hH r t
    have hs_val : s.val ∈ (hTD.isTree.pathSubgraph r.val t.val).verts :=
      himg ▸ ⟨s, (hH.isTree.mem_verts_pathSubgraph_iff).mpr hs, rfl⟩
    exact hTD.mem_bag_of_mem_uniquePath hr ht ((hTD.isTree.mem_verts_pathSubgraph_iff).mp hs_val)

/-- Given a tree decomposition `(T, X)` of `G : SimpleGraph V` (with `V : Type u` and
`I : Type v`) and a map `τ : V → I` with `v ∈ X (τ v)` for all `v`, there exist a `Type u`-indexed
tree `T' : SimpleGraph J`, an induced embedding `f : T' ↪g T`, and a lift `τ' : V → J` such that
`f ∘ τ' = τ` and `(T', X ∘ f)` is a tree decomposition of `G`. -/
theorem IsTreeDecomposition.exists_small_subtree_of_map {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) (τ : V → I) (hτ : ∀ v : V, v ∈ X (τ v)) :
    ∃ (J : Type u) (T' : SimpleGraph J) (f : T' ↪g T) (τ' : V → J),
      (∀ v : V, f (τ' v) = τ v) ∧ G.IsTreeDecomposition T' (X ∘ f) := by
  classical
  by_cases hV : Nonempty V
  · let idxType : Type u := V ⊕ {p : V × V // G.Adj p.1 p.2}
    let idxMap : idxType → I :=
        Sum.elim τ (fun e ↦ Classical.choose (hTD.exists_bag_of_adj e.property))
    let A : Set I := Set.range idxMap
    obtain ⟨v₀⟩ := hV; let a₀ : I := τ v₀; have ha₀A : a₀ ∈ A := ⟨Sum.inl v₀, rfl⟩
    let H : T.Subgraph := T.subtreeHull A
    have hH : H.IsSubtree := hTD.isTree.isSubtree_subtreeHull ⟨a₀, ha₀A⟩
    have hA_sub : A ⊆ H.verts := T.subset_verts_subtreeHull A
    have hTD_H : G.IsTreeDecomposition H.coe (fun t : H.verts ↦ X t.val) := by
      refine hTD.restrict_subtree hH (fun v ↦ ⟨τ v, hA_sub ⟨Sum.inl v, rfl⟩, hτ v⟩)
        (fun u v hadj ↦ ?_)
      have ht := Classical.choose_spec (hTD.exists_bag_of_adj hadj)
      exact ⟨_, hA_sub ⟨Sum.inr ⟨(u, v), hadj⟩, rfl⟩, ht.1, ht.2⟩
    have ha₀H : a₀ ∈ H.verts := hA_sub ha₀A
    let coverFun : idxType × ℕ → H.verts := fun sn ↦
      let w := (hTD.isTree.uniquePath a₀ (idxMap sn.1)).getVert sn.2
      if hw : w ∈ H.verts then ⟨w, hw⟩ else ⟨a₀, ha₀H⟩
    have hsurj : Function.Surjective coverFun := by
      rintro ⟨x, hx⟩
      by_cases hA_nt : A.Nontrivial
      · have hx' : x ∈ (T.subtreeHull A).verts := hx
        rw [hTD.isTree.verts_subtreeHull_eq_biUnion_diff hA_nt ha₀A] at hx'
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hx'
        obtain ⟨b, ⟨⟨s, rfl⟩, _⟩, hxb⟩ := hx'
        rw [hTD.isTree.mem_verts_pathSubgraph_iff, Walk.mem_support_iff_exists_getVert] at hxb
        obtain ⟨n, hgeq, _⟩ := hxb; exact ⟨(s, n), by simp [coverFun, hgeq, hx]⟩
      · have hA_eq : A = {a₀} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨ha₀A, fun _ hy ↦ (Set.not_nontrivial_iff.mp hA_nt) hy ha₀A⟩
        have hx_eq : x = a₀ := by
          have hx' : x ∈ (T.subtreeHull A).verts := hx
          rwa [hA_eq, verts_subtreeHull_singleton, Set.mem_singleton_iff] at hx'
        subst hx_eq
        have hw0 : (hTD.isTree.uniquePath a₀ (idxMap (Sum.inl v₀))).getVert 0 = a₀ := by simp
        exact ⟨(Sum.inl v₀, 0), by simp [coverFun, hw0, hx]⟩
    have : Small.{u} H.verts := small_of_surjective hsurj
    let J : Type u := Shrink.{u} H.verts
    let eJ : J ≃ H.verts := (equivShrink H.verts).symm
    let T' : SimpleGraph J := H.coe.comap eJ
    let iso : T' ≃g H.coe := { toEquiv := eJ, map_rel_iff' := Iff.rfl }
    have hH_induce : ∀ x y : H.verts, H.coe.Adj x y ↔ T.Adj x.val y.val := fun x y ↦ by
      refine ⟨fun hadj ↦ H.adj_sub hadj, fun hadj ↦ ?_⟩
      let q : H.coe.Walk x y := hH.isTree.uniquePath x y
      have hpeq : q.map H.hom = hadj.toWalk :=
        (hTD.isTree.uniquePath_eq_of_isPath ((hH.isTree.uniquePath_isPath x y).map
          H.hom_injective)).trans
          (hTD.isTree.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)).symm
      have hlen : q.length = 1 := by
        have h1 : (q.map H.hom).length = 1 := by rw [hpeq]; rfl
        rwa [Walk.length_map] at h1
      exact q.adj_of_length_eq_one hlen
    let f : T' ↪g T :=
      { toFun := fun j ↦ (eJ j).val, inj' := Subtype.coe_injective.comp eJ.injective
        map_rel_iff' := fun {j₁ j₂} ↦ (hH_induce (eJ j₁) (eJ j₂)).symm }
    let τ' : V → J := fun v ↦ eJ.symm ⟨τ v, hA_sub ⟨Sum.inl v, rfl⟩⟩
    refine ⟨J, T', f, τ', fun v ↦ ?_, hTD_H.comap_treeIso iso⟩
    change (eJ (eJ.symm ⟨τ v, _⟩)).val = τ v; rw [eJ.apply_symm_apply]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    obtain ⟨t₀⟩ := hTD.isTree.connected.nonempty
    let f : (⊥ : SimpleGraph PUnit.{u + 1}) ↪g T :=
      { toFun := fun _ ↦ t₀, inj' := fun a b _ ↦ Subsingleton.elim a b
        map_rel_iff' := fun {a b} ↦ by rcases a with ⟨⟩; rcases b with ⟨⟩; simp }
    refine ⟨PUnit.{u + 1}, ⊥, f, isEmptyElim, fun v ↦ isEmptyElim v,
      ⟨IsTree.of_subsingleton, ?_, fun u ↦ isEmptyElim u, fun v ↦ isEmptyElim v⟩⟩
    ext v; exact isEmptyElim v

/-- Every tree decomposition `(T, X)` of `G : SimpleGraph V` (`V : Type u`) over an arbitrary
index universe `I : Type v` can be reindexed along an induced tree embedding `f : T' ↪g T` with
`T' : SimpleGraph J` in `Type u`. -/
theorem IsTreeDecomposition.exists_small_index {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    ∃ (J : Type u) (T' : SimpleGraph J) (f : T' ↪g T), G.IsTreeDecomposition T' (X ∘ f) := by
  let τ : V → I := fun v ↦ Classical.choose (hTD.exists_mem_of_vertex v)
  have hτ : ∀ v : V, v ∈ X (τ v) := fun v ↦ Classical.choose_spec (hTD.exists_mem_of_vertex v)
  obtain ⟨J, T', f, _, _, hTD'⟩ := hTD.exists_small_subtree_of_map τ hτ
  exact ⟨J, T', f, hTD'⟩

/-- When `G` is connected, the set `{t : I | (X t).Nonempty}` of nonempty bags of a tree
decomposition `(T, X)` induces a connected subgraph (hence a subtree) of `T`, yielding an induced
tree decomposition `(T.induce {t | (X t).Nonempty}, fun t ↦ X t.1)` in which every bag is
nonempty. -/
theorem IsTreeDecomposition.exists_nonempty_bags {G : SimpleGraph V} (hconn : G.Connected)
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) :
    (T.induce {t : I | (X t).Nonempty}).IsTree ∧
      G.IsTreeDecomposition (T.induce {t : I | (X t).Nonempty})
        (fun t : {t : I | (X t).Nonempty} ↦ X t.val) ∧
      ∀ t : {t : I | (X t).Nonempty}, (X t.val).Nonempty := by
  have heq : {t : I | (X t).Nonempty} = bagFiber X Set.univ := by ext t; simp [mem_bagFiber_iff]
  let isoUniv : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  have hconn_univ : (G.induce (Set.univ : Set V)).Connected :=
    (Iso.connected_iff isoUniv).mpr hconn
  have htree_ind : (T.induce {t : I | (X t).Nonempty}).IsTree := by
    rw [heq]; exact ⟨hTD.connected_bagFiber hconn_univ, hTD.isTree.isAcyclic.induce _⟩
  refine ⟨htree_ind, ⟨htree_ind, ?_, ?_, ?_⟩, fun t ↦ t.property⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v; exact ⟨t, ⟨v, ht⟩, ht⟩
  · intro u v hadj; obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj hadj; exact ⟨⟨t, ⟨u, hu⟩⟩, hu, hv⟩
  · intro v; rw [htree_ind.preconnected_induce_iff_forall_isPath_subset]
    intro r t hr ht p hp s hs
    let ι : T.induce {t : I | (X t).Nonempty} →g T := { toFun := Subtype.val, map_rel' := id }
    have hpeq : p.map ι = hTD.isTree.uniquePath r.val t.val :=
      hTD.isTree.uniquePath_eq_of_isPath (hp.map Subtype.coe_injective)
    have hsT : s.val ∈ (hTD.isTree.uniquePath r.val t.val).support := by
      rw [← hpeq, Walk.support_map]; exact List.mem_map_of_mem hs
    exact hTD.mem_bag_of_mem_uniquePath hr ht hsT

end SmallIndexAndPruning

/-! ### 2. Path Interception and Unique Tree Medians -/

section InterceptAndMedian

variable {V I : Type*}

/-- **Path Interception Lemma**: in any tree decomposition `(T, X)` of `G`, if `s` lies on the
unique path in `T` between `r` and `t`, then every walk in `G` from a vertex `u ∈ X r` to a vertex
`v ∈ X t` contains a vertex in `X s`. -/
theorem IsTreeDecomposition.exists_mem_bag_of_walk_of_mem_path {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    {r s t : I} (hs : s ∈ (hTD.isTree.uniquePath r t).support)
    {u v : V} (hu : u ∈ X r) (hv : v ∈ X t) (p : G.Walk u v) :
    ∃ w ∈ p.support, w ∈ X s := by
  induction p generalizing r with
  | @nil a => exact ⟨a, Walk.start_mem_support _, hTD.mem_bag_of_mem_uniquePath hu hv hs⟩
  | @cons a b c hadj p' ih =>
    obtain ⟨q, hqa, hqb⟩ := hTD.exists_bag_of_adj hadj
    have hsub := hTD.isTree.verts_pathSubgraph_subset_union r q t
    rcases hsub ((hTD.isTree.mem_verts_pathSubgraph_iff).mpr hs) with hsq | hsq
    · exact ⟨a, Walk.start_mem_support _,
        hTD.mem_bag_of_mem_uniquePath hu hqa ((hTD.isTree.mem_verts_pathSubgraph_iff).mp hsq)⟩
    · obtain ⟨w, hwp', hws⟩ := ih ((hTD.isTree.mem_verts_pathSubgraph_iff).mp hsq) hqb hv
      exact ⟨w, List.mem_cons_of_mem _ hwp', hws⟩

/-- In any tree `T`, for every triple of vertices `t₁, t₂, t₃ : I`, there exists a unique vertex
`m : I` lying simultaneously on the unique paths `t₁ ↝ t₂`, `t₂ ↝ t₃`, and `t₁ ↝ t₃`. -/
theorem IsTree.existsUnique_mem_uniquePath_triple {T : SimpleGraph I} (hT : T.IsTree)
    (t₁ t₂ t₃ : I) :
    ∃! m : I, m ∈ (hT.uniquePath t₁ t₂).support ∧ m ∈ (hT.uniquePath t₂ t₃).support ∧
      m ∈ (hT.uniquePath t₁ t₃).support := by
  let F : Fin 3 → Set I := fun
    | 0 => (hT.pathSubgraph t₁ t₂).verts
    | 1 => (hT.pathSubgraph t₂ t₃).verts
    | 2 => (hT.pathSubgraph t₁ t₃).verts
  have hpre : ∀ i : Fin 3, (T.induce (F i)).Preconnected := fun i ↦ by
    rw [hT.preconnected_induce_iff_forall_isPath_subset]
    intro a b ha hb p hp w hw
    have hw_sub : w ∈ (hT.pathSubgraph a b).verts := by
      rw [hT.mem_verts_pathSubgraph_iff, ← hT.uniquePath_eq_of_isPath hp]; exact hw
    fin_cases i
    · exact (hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph t₁ t₂) ha hb).1 hw_sub
    · exact (hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph t₂ t₃) ha hb).1 hw_sub
    · exact (hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph t₁ t₃) ha hb).1 hw_sub
  have hinter : ∀ a b : Fin 3, (F a ∩ F b).Nonempty := fun a b ↦ by
    fin_cases a <;> fin_cases b
    exacts [⟨t₁, hT.left_mem_verts_pathSubgraph t₁ t₂, hT.left_mem_verts_pathSubgraph t₁ t₂⟩,
      ⟨t₂, hT.right_mem_verts_pathSubgraph t₁ t₂, hT.left_mem_verts_pathSubgraph t₂ t₃⟩,
      ⟨t₁, hT.left_mem_verts_pathSubgraph t₁ t₂, hT.left_mem_verts_pathSubgraph t₁ t₃⟩,
      ⟨t₂, hT.left_mem_verts_pathSubgraph t₂ t₃, hT.right_mem_verts_pathSubgraph t₁ t₂⟩,
      ⟨t₂, hT.left_mem_verts_pathSubgraph t₂ t₃, hT.left_mem_verts_pathSubgraph t₂ t₃⟩,
      ⟨t₃, hT.right_mem_verts_pathSubgraph t₂ t₃, hT.right_mem_verts_pathSubgraph t₁ t₃⟩,
      ⟨t₁, hT.left_mem_verts_pathSubgraph t₁ t₃, hT.left_mem_verts_pathSubgraph t₁ t₂⟩,
      ⟨t₃, hT.right_mem_verts_pathSubgraph t₁ t₃, hT.right_mem_verts_pathSubgraph t₂ t₃⟩,
      ⟨t₁, hT.left_mem_verts_pathSubgraph t₁ t₃, hT.left_mem_verts_pathSubgraph t₁ t₃⟩]
  obtain ⟨m, hm⟩ := hT.iInter_nonempty_of_preconnected hpre hinter
  have hm0 : m ∈ (hT.uniquePath t₁ t₂).support :=
    (hT.mem_verts_pathSubgraph_iff).mp (Set.mem_iInter.mp hm 0)
  have hm1 : m ∈ (hT.uniquePath t₂ t₃).support :=
    (hT.mem_verts_pathSubgraph_iff).mp (Set.mem_iInter.mp hm 1)
  have hm2 : m ∈ (hT.uniquePath t₁ t₃).support :=
    (hT.mem_verts_pathSubgraph_iff).mp (Set.mem_iInter.mp hm 2)
  refine ⟨m, ⟨hm0, hm1, hm2⟩, fun m' ⟨hm'0, hm'1, hm'2⟩ ↦ ?_⟩
  have hd12 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm0
  have hd23 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm1
  have hd13 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm2
  have hd12' := hT.dist_add_dist_eq_of_mem_uniquePath_support hm'0
  have hd23' := hT.dist_add_dist_eq_of_mem_uniquePath_support hm'1
  have hd13' := hT.dist_add_dist_eq_of_mem_uniquePath_support hm'2
  have hdist_eq : T.dist t₁ m' = T.dist t₁ m := by
    have : T.dist m t₂ = T.dist t₂ m := dist_comm
    have : T.dist m' t₂ = T.dist t₂ m' := dist_comm
    omega
  have getVert_dist : ∀ {k : ℕ}, k ≤ (hT.uniquePath t₁ t₂).length →
      T.dist t₁ ((hT.uniquePath t₁ t₂).getVert k) = k := fun {k} hk ↦ by
    classical
    have htake : (hT.uniquePath t₁ t₂).take k =
        (hT.uniquePath t₁ ((hT.uniquePath t₁ t₂).getVert k)).copy rfl rfl :=
      hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath t₁ t₂).take k)
    have h1 := congrArg Walk.length htake
    rw [Walk.take_length, min_eq_left hk, Walk.length_copy, hT.uniquePath_length_eq_dist] at h1
    exact h1.symm
  obtain ⟨i, hgi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm0
  obtain ⟨j, hgj, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hm'0
  have hi_eq := getVert_dist hi; have hj_eq := getVert_dist hj
  rw [← hgi, ← hgj] at hdist_eq ⊢; rw [show j = i by omega]

/-- The unique *median* vertex `hT.median t₁ t₂ t₃` of three vertices `t₁, t₂, t₃` in a tree `T`,
lying simultaneously on all three pairwise unique paths `t₁ ↝ t₂`, `t₂ ↝ t₃`, and `t₁ ↝ t₃`. -/
noncomputable def IsTree.median {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) : I :=
  Classical.choose (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃)

/-- Definitional unfolding of `SimpleGraph.IsTree.median`. -/
theorem IsTree.median_def {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₁ t₂ t₃ = Classical.choose (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃) := rfl

/-- `hT.median t₁ t₂ t₃` lies on `hT.uniquePath t₁ t₂`. -/
theorem IsTree.median_mem_uniquePath_left {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₁ t₂ t₃ ∈ (hT.uniquePath t₁ t₂).support :=
  (Classical.choose_spec (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃)).1.1

/-- `hT.median t₁ t₂ t₃` lies on `hT.uniquePath t₂ t₃`. -/
theorem IsTree.median_mem_uniquePath_mid {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₁ t₂ t₃ ∈ (hT.uniquePath t₂ t₃).support :=
  (Classical.choose_spec (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃)).1.2.1

/-- `hT.median t₁ t₂ t₃` lies on `hT.uniquePath t₁ t₃`. -/
theorem IsTree.median_mem_uniquePath_right {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₁ t₂ t₃ ∈ (hT.uniquePath t₁ t₃).support :=
  (Classical.choose_spec (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃)).1.2.2

/-- Characterization of the tree median by simultaneous membership in the three pairwise unique
paths. -/
theorem IsTree.median_eq_iff {T : SimpleGraph I} (hT : T.IsTree) {t₁ t₂ t₃ m : I} :
    hT.median t₁ t₂ t₃ = m ↔
      m ∈ (hT.uniquePath t₁ t₂).support ∧ m ∈ (hT.uniquePath t₂ t₃).support ∧
        m ∈ (hT.uniquePath t₁ t₃).support :=
  ⟨fun h ↦ h ▸ ⟨hT.median_mem_uniquePath_left t₁ t₂ t₃, hT.median_mem_uniquePath_mid t₁ t₂ t₃,
      hT.median_mem_uniquePath_right t₁ t₂ t₃⟩,
    fun hm ↦ ((Classical.choose_spec (hT.existsUnique_mem_uniquePath_triple t₁ t₂ t₃)).2 m hm).symm⟩

/-- Symmetry of `IsTree.median` in its first two arguments. -/
theorem IsTree.median_comm_left {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₂ t₁ t₃ = hT.median t₁ t₂ t₃ := by
  symm; rw [hT.median_eq_iff]
  refine ⟨?_, hT.median_mem_uniquePath_right t₂ t₁ t₃, hT.median_mem_uniquePath_mid t₂ t₁ t₃⟩
  rw [← hT.uniquePath_reverse t₂ t₁, Walk.support_reverse, List.mem_reverse]
  exact hT.median_mem_uniquePath_left t₂ t₁ t₃

/-- Symmetry of `IsTree.median` in its last two arguments. -/
theorem IsTree.median_comm_right {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    hT.median t₁ t₃ t₂ = hT.median t₁ t₂ t₃ := by
  symm; rw [hT.median_eq_iff]
  refine ⟨hT.median_mem_uniquePath_right t₁ t₃ t₂, ?_, hT.median_mem_uniquePath_left t₁ t₃ t₂⟩
  rw [← hT.uniquePath_reverse t₃ t₂, Walk.support_reverse, List.mem_reverse]
  exact hT.median_mem_uniquePath_mid t₁ t₃ t₂

/-- Majority law `hT.median t t s = t`. -/
@[simp]
theorem IsTree.median_self_left {T : SimpleGraph I} (hT : T.IsTree) (t s : I) :
    hT.median t t s = t :=
  hT.median_eq_iff.mpr ⟨by simp, Walk.start_mem_support _, Walk.start_mem_support _⟩

/-- Majority law `hT.median s t t = t`. -/
@[simp]
theorem IsTree.median_self_right {T : SimpleGraph I} (hT : T.IsTree) (s t : I) :
    hT.median s t t = t :=
  hT.median_eq_iff.mpr ⟨Walk.end_mem_support _, by simp, Walk.end_mem_support _⟩

/-- If `t₂` lies on the unique path between `t₁` and `t₃`, then `hT.median t₁ t₂ t₃ = t₂`. -/
theorem IsTree.median_eq_of_mem_uniquePath {T : SimpleGraph I} (hT : T.IsTree) {t₁ t₂ t₃ : I}
    (h : t₂ ∈ (hT.uniquePath t₁ t₃).support) :
    hT.median t₁ t₂ t₃ = t₂ :=
  hT.median_eq_iff.mpr ⟨Walk.end_mem_support _, Walk.start_mem_support _, h⟩

/-- Distance additivity through `hT.median t₁ t₂ t₃`: the distance between `t₁` and `t₂` splits as
`T.dist t₁ (hT.median t₁ t₂ t₃) + T.dist (hT.median t₁ t₂ t₃) t₂`. -/
theorem IsTree.dist_add_dist_median {T : SimpleGraph I} (hT : T.IsTree) (t₁ t₂ t₃ : I) :
    T.dist t₁ (hT.median t₁ t₂ t₃) + T.dist (hT.median t₁ t₂ t₃) t₂ = T.dist t₁ t₂ :=
  hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.median_mem_uniquePath_left t₁ t₂ t₃)

/-- `[Nontrivial]` witness for `IsTree.median`: on `pathGraph 3`, the median of `(0, 1, 2)` is
the midpoint `1`. -/
theorem IsTree.median_pathGraph_three :
    (isTree_pathGraph.mpr (by omega : (3 : ℕ) ≠ 0)).median (0 : Fin 3) 1 2 = 1 := by
  have hT := isTree_pathGraph.mpr (by omega : (3 : ℕ) ≠ 0)
  let h01 : (pathGraph 3).Adj (0 : Fin 3) 1 := by simp [pathGraph_adj]
  let h12 : (pathGraph 3).Adj (1 : Fin 3) 2 := by simp [pathGraph_adj]
  let p : (pathGraph 3).Walk (0 : Fin 3) 2 :=
    Walk.cons h01 (Walk.cons h12 .nil)
  have hp : p.IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.of_adj h12, by simp⟩
  apply hT.median_eq_of_mem_uniquePath
  rw [← hT.uniquePath_eq_of_isPath hp]
  simp [p]

end InterceptAndMedian

end SimpleGraph

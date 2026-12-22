/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S6Part1Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM04.Decomposition.Rotund
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM04.Patchwork.Stars
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S5
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM04.Patchwork.Menger
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Thomas.RootedTree

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S6Part1`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S6Part1Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM18
open SimpleGraph Hypergraph
universe u v w
variable {α : Type u} {β : Type v} {Ω : Type w}

/-- **Graph Minors XVIII, (6.4)** (page 102):
"Let $P = (G, \mu, \Delta, \phi)$ be a rootless, robust $\Omega$-patchwork, and let $(S,
\sigma)$ be a rotund tree-decomposition of $G^-$. Let $T$ be an arborescence with $T^- = S$.
Then there is a rooted decomposition $(T, \tau)$ of $P$ such that $\tau(t)^- = \sigma(t)$
for each $t \in V(T)$." -/
theorem theorem_6_4_proof
     [Preorder Ω] {ι : Type*} [Fintype ι]
    {P : GM04.Patchwork Ω α β} (hrootless : IsRootless P) (hrob : P.IsRobust)
    {S : SimpleGraph ι} {σ : ι → Hypergraph α β}
    (htd : GM10.IsTreeDecomposition P.G.toHypergraph S σ)
    (hrot : IsRotund P.G.toHypergraph S σ)
    (T : GM04.RootedTree ι) (hT_verts : T.verts = Finset.univ)
    (hT_S : arborescenceUnderlying T = S) :
    ∃ τ : ι → RootedHypergraph α β,
      IsRootedDecomposition P T τ ∧ ∀ t, (τ t).toHypergraph = σ t := by
  classical
  have hG_roots_nil : P.G.roots = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    have hv_set : v ∈ P.G.rootSet := hv
    rw [hrootless] at hv_set
    exact hv_set
  -- Construct `σ⁺ : ι → RootedHypergraph α β` as in the proof of (6.4) (page 102).
  let σ_plus : ι → RootedHypergraph α β := fun t ↦
    { toHypergraph := σ t
      roots :=
        if t = T.root then []
        else
          (((σ t).vertexSet_finite.subset Set.inter_subset_left :
            ((σ t).vertexSet ∩ (σ (T.parent t)).vertexSet).Finite)).toFinset.toList
      roots_nodup := by
        split_ifs
        · exact List.nodup_nil
        · exact Finset.nodup_toList _
      roots_subset := by
        intro v hv
        split_ifs at hv
        · exact (List.not_mem_nil hv).elim
        · rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hv
          exact hv.1 }
  have hσ_plus_toH : ∀ t, (σ_plus t).toHypergraph = σ t := fun _ ↦ rfl
  -- `(T, σ⁺)` is a `GM04.IsTreeDecomposition` of `P.G`.
  have htd_plus : GM04.IsTreeDecomposition P.G T σ_plus :=
    { le := fun t _ ↦ htd.le t
      biUnion_eq := by
        rw [hT_verts]
        exact htd.biUnion_eq
      edgeSet_inter_eq := fun _ _ _ _ hne ↦ htd.edgeSet_inter_eq hne
      inter_le := fun t₁ ht₁ t₂ ht₂ t₃ ht₃ hon ↦ by
        refine htd.inter_le fun w hw_path ↦ ?_
        let iso : Thomas.toSimpleGraph T ≃g S :=
          { toFun := fun u ↦ u.val
            invFun := fun x ↦ ⟨x, hT_verts ▸ Finset.mem_univ x⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := by
              intro u v
              rw [← hT_S]
              simp only [Thomas.toSimpleGraph, arborescenceUnderlying, Equiv.coe_fn_mk,
                T.mem_edges_iff, u.property, v.property, true_and] }
        let u₁ : T.verts := ⟨t₁, ht₁⟩
        let u₂ : T.verts := ⟨t₂, ht₂⟩
        let u₃ : T.verts := ⟨t₃, ht₃⟩
        have hon_T : Thomas.OnTreePath (Thomas.toSimpleGraph T) u₁ u₃ u₂ :=
          (Thomas.onTreePath_toSimpleGraph_iff T u₁ u₃ u₂).2 hon
        let w_T : (Thomas.toSimpleGraph T).Walk u₁ u₃ := w.map iso.symm.toHom
        have hw_T_path : w_T.IsPath := hw_path.map iso.symm.injective
        have hu₂_in : u₂ ∈ (w.map iso.symm.toHom).support := hon_T w_T hw_T_path
        rw [Walk.support_map, List.mem_map] at hu₂_in
        obtain ⟨x, hx, hx_eq⟩ := hu₂_in
        have hx_val : x = t₂ := congrArg Subtype.val hx_eq
        exact hx_val ▸ hx
      roots_root := by
        change (if T.root = T.root then [] else _) = P.G.roots
        rw [ite_eq_left rfl, hG_roots_nil]
      rootSet_edge := fun f hf ↦ by
        have hf_ne : f ≠ T.root := T.ne_root_of_mem_edges hf
        change {v | v ∈ (if f = T.root then [] else _)} = _
        rw [ite_eq_right hf_ne]
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_toList, Set.Finite.mem_toFinset,
          inter_vertexSet]
        rfl }
  have hcross_verts : GM04.cross σ_plus T.verts T.root = P.G :=
    htd_plus.cross_verts_eq
  -- Relate `cross σ⁺ (T.subtreeAt g) g` and `cross σ⁺ (T.rootSide g) T.root` to
  -- `GM10.treeDecompSide S σ`.
  have hsubtree_eq_side : ∀ {g : ι} (hg : g ∈ T.edges),
      (GM04.cross σ_plus (T.subtreeAt g) g).toHypergraph =
        GM10.treeDecompSide S σ s(g, T.parent g) g := by
    intro g hg
    have hg_sub : g ∈ T.subtreeAt g := T.self_mem_subtreeAt (hT_verts ▸ Finset.mem_univ g)
    have hins : insert g (T.subtreeAt g) = T.subtreeAt g := Finset.insert_eq_of_mem hg_sub
    have hreach_eq : ∀ t : ι,
        (S.deleteEdges {s(g, T.parent g)}).Reachable g t ↔ t ∈ T.subtreeAt g := by
      intro t
      rw [← hT_S]
      exact reachable_deleteEdges_arborescenceUnderlying_iff T hT_verts hg t
    refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (biUnion_le fun t _ ↦ htd.le t)
      (biUnion_le fun t _ ↦ htd.le t) ?_ ?_
    · change (⋃ t ∈ insert g (T.subtreeAt g), (σ t).vertexSet) = _
      rw [hins]
      ext v
      simp only [GM10.treeDecompSide, biUnion, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, hreach_eq]
    · change (⋃ t ∈ insert g (T.subtreeAt g), (σ t).edgeSet) = _
      rw [hins]
      ext e
      simp only [GM10.treeDecompSide, biUnion, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, hreach_eq]
  have hrootSide_eq_side : ∀ {g : ι} (hg : g ∈ T.edges),
      (GM04.cross σ_plus (T.rootSide g) T.root).toHypergraph =
        GM10.treeDecompSide S σ s(g, T.parent g) (T.parent g) := by
    intro g hg
    have hroot_mem : T.root ∈ T.rootSide g := T.root_mem_rootSide hg
    have hins : insert T.root (T.rootSide g) = T.rootSide g := Finset.insert_eq_of_mem hroot_mem
    have hreach_eq : ∀ t : ι,
        (S.deleteEdges {s(g, T.parent g)}).Reachable (T.parent g) t ↔ t ∈ T.rootSide g := by
      intro t
      rw [← hT_S]
      exact reachable_parent_deleteEdges_arborescenceUnderlying_iff T hT_verts hg t
    refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (biUnion_le fun t _ ↦ htd.le t)
      (biUnion_le fun t _ ↦ htd.le t) ?_ ?_
    · change (⋃ t ∈ insert T.root (T.rootSide g), (σ t).vertexSet) = _
      rw [hins]
      ext v
      simp only [GM10.treeDecompSide, biUnion, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, hreach_eq]
    · change (⋃ t ∈ insert T.root (T.rootSide g), (σ t).edgeSet) = _
      rw [hins]
      ext e
      simp only [GM10.treeDecompSide, biUnion, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, hreach_eq]
  have hmakes_edge : ∀ {g : ι} (hg : g ∈ T.edges),
      GM10.MakesSeparation S σ s(g, T.parent g)
        (GM04.cross σ_plus (T.subtreeAt g) g).toHypergraph
        (GM04.cross σ_plus (T.rootSide g) T.root).toHypergraph := by
    intro g hg
    have hadj : S.Adj g (T.parent g) := by
      rw [← hT_S]
      exact Or.inl ⟨hg, rfl⟩
    exact ⟨g, T.parent g, hadj, rfl, hsubtree_eq_side hg, hrootSide_eq_side hg⟩
  -- Deduce `GM04.IsRotund T σ⁺ (T.edges : Set ι)` from `hrot : IsRotund P.G.toHypergraph S σ`.
  have hrot_plus : GM04.IsRotund T σ_plus (T.edges : Set ι) := by
    intro f₁ hf₁ f₂ hf₂ hreach hord hmin ⟨H₁, H₂, hsepH, hle₁, hle₂, hord_lt⟩
    rw [hcross_verts] at hsepH
    let iso : Thomas.toSimpleGraph T ≃g S :=
      { toFun := fun u ↦ u.val
        invFun := fun x ↦ ⟨x, hT_verts ▸ Finset.mem_univ x⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro u v
          rw [← hT_S]
          simp only [Thomas.toSimpleGraph, arborescenceUnderlying, Equiv.coe_fn_mk,
            T.mem_edges_iff, u.property, v.property, true_and] }
    let u₁ : T.verts := ⟨f₁, T.edges_subset_verts hf₁⟩
    let u₂ : T.verts := ⟨T.parent f₂, T.parent_mem f₂ (T.edges_subset_verts hf₂)⟩
    let p_T := Thomas.treePath (Thomas.toSimpleGraph_isTree T) u₁ u₂
    have hp_T_path : p_T.IsPath := Thomas.treePath_isPath (Thomas.toSimpleGraph_isTree T) u₁ u₂
    let p : S.Walk f₁ (T.parent f₂) := p_T.map iso.toHom
    have hp_path : p.IsPath := hp_T_path.map iso.injective
    -- Every vertex `w` on `p_T` satisfies `T.Reaches w.1 f₁` and `T.Reaches (T.parent f₂) w.1`.
    have hp_T_support : ∀ w : T.verts, w ∈ p_T.support ↔
        T.Reaches w.val f₁ ∧ T.Reaches (T.parent f₂) w.val := by
      intro w
      rw [← Thomas.onTreePath_iff_mem_treePath (Thomas.toSimpleGraph_isTree T),
        Thomas.onTreePath_toSimpleGraph_iff T u₁ u₂ w]
      constructor
      · intro hon
        have hf₂_par : T.Reaches (T.parent f₂) f₂ := ⟨T.edges_subset_verts hf₂, 1, rfl⟩
        have hpar_f₁ : T.Reaches (T.parent f₂) f₁ := T.reaches_trans hf₂_par hreach
        rcases hon.1 with hwf₁ | hwf₂
        · exact ⟨hwf₁, hon.2 (T.parent f₂) hpar_f₁ (T.reaches_refl u₂.property)⟩
        · have h_eq : w.val = T.parent f₂ :=
            T.reaches_antisymm hwf₂ (hon.2 (T.parent f₂) hpar_f₁ (T.reaches_refl u₂.property))
          rw [h_eq]
          exact ⟨hpar_f₁, T.reaches_refl u₂.property⟩
      · rintro ⟨hwf₁, hpar_w⟩
        refine ⟨Or.inl hwf₁, fun x hx₁ hx₂ ↦ ?_⟩
        exact T.reaches_trans hx₂ hpar_w
    have hK_tree := Thomas.toSimpleGraph_isTree T
    have hf₁_in_p : s(f₁, T.parent f₁) ∈ p.edges := by
      let u₁_par : T.verts := ⟨T.parent f₁, T.parent_mem f₁ u₁.property⟩
      have hadj₁ : (Thomas.toSimpleGraph T).Adj u₁_par u₁ :=
        Or.inr ⟨T.ne_root_of_mem_edges hf₁, rfl⟩
      have hpar₁_mem : u₁_par ∈ p_T.support := by
        rw [hp_T_support]
        refine ⟨⟨u₁.property, 1, rfl⟩, ?_⟩
        obtain ⟨_, n, hn⟩ := hreach
        exact ⟨T.parent_mem f₁ u₁.property, n, by rw [← Function.iterate_succ_apply,
            Function.iterate_succ_apply', hn]⟩
      have hpar₁_on : Thomas.OnTreePath (Thomas.toSimpleGraph T) u₂ u₁ u₁_par :=
        Thomas.onTreePath_symm ((Thomas.onTreePath_iff_mem_treePath hK_tree).2 hpar₁_mem)
      have he_self : Thomas.OnTreePathEdge (Thomas.toSimpleGraph T) u₁_par u₁ u₁_par u₁ := by
        rw [Thomas.onTreePathEdge_iff_mem_treePath hK_tree]
        refine ⟨hadj₁, ?_⟩
        rw [← Thomas.eq_treePath hK_tree hadj₁.toWalk hadj₁.isPath_toWalk]
        simp
      have he_T : Thomas.OnTreePathEdge (Thomas.toSimpleGraph T) u₁ u₂ u₁ u₁_par :=
        Thomas.onTreePathEdge_swap
          (Thomas.onTreePathEdge_symm_endpoints
            (Thomas.onTreePathEdge_of_onTreePath_right hK_tree hpar₁_on he_self))
      have he_mem := ((Thomas.onTreePathEdge_iff_mem_treePath hK_tree).1 he_T).2
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(u₁, u₁_par), he_mem, rfl⟩
    have hf₂_in_p : s(f₂, T.parent f₂) ∈ p.edges := by
      let v₂ : T.verts := ⟨f₂, T.edges_subset_verts hf₂⟩
      have hadj₂ : (Thomas.toSimpleGraph T).Adj v₂ u₂ :=
        Or.inl ⟨T.ne_root_of_mem_edges hf₂, rfl⟩
      have hf₂_mem : v₂ ∈ p_T.support := by
        rw [hp_T_support]
        exact ⟨hreach, ⟨T.edges_subset_verts hf₂, 1, rfl⟩⟩
      have hf₂_on : Thomas.OnTreePath (Thomas.toSimpleGraph T) u₁ u₂ v₂ :=
        (Thomas.onTreePath_iff_mem_treePath hK_tree).2 hf₂_mem
      have he_self : Thomas.OnTreePathEdge (Thomas.toSimpleGraph T) v₂ u₂ v₂ u₂ := by
        rw [Thomas.onTreePathEdge_iff_mem_treePath hK_tree]
        refine ⟨hadj₂, ?_⟩
        rw [← Thomas.eq_treePath hK_tree hadj₂.toWalk hadj₂.isPath_toWalk]
        simp
      have he_T : Thomas.OnTreePathEdge (Thomas.toSimpleGraph T) u₁ u₂ v₂ u₂ :=
        Thomas.onTreePathEdge_of_onTreePath_right hK_tree hf₂_on he_self
      have he_mem := ((Thomas.onTreePathEdge_iff_mem_treePath hK_tree).1 he_T).2
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(v₂, u₂), he_mem, rfl⟩
    have hmakes₁_symm : GM10.MakesSeparation S σ s(f₁, T.parent f₁)
        (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph
        (GM04.cross σ_plus (T.subtreeAt f₁) f₁).toHypergraph := by
      have hadj₁ : S.Adj f₁ (T.parent f₁) := by
        rw [← hT_S]; exact Or.inl ⟨hf₁, rfl⟩
      exact ⟨T.parent f₁, f₁, hadj₁.symm, Sym2.eq_swap,
        by rw [Sym2.eq_swap]; exact hrootSide_eq_side hf₁,
        by rw [Sym2.eq_swap]; exact hsubtree_eq_side hf₁⟩
    have hmakes₂ : GM10.MakesSeparation S σ s(f₂, T.parent f₂)
        (GM04.cross σ_plus (T.subtreeAt f₂) f₂).toHypergraph
        (GM04.cross σ_plus (T.rootSide f₂) T.root).toHypergraph :=
      hmakes_edge hf₂
    have hsub₁₂ : (GM04.cross σ_plus (T.subtreeAt f₁) f₁).toHypergraph ≤
        (GM04.cross σ_plus (T.subtreeAt f₂) f₂).toHypergraph :=
      htd_plus.cross_le_cross (T.subtreeAt_mono hreach) (T.subtreeAt_subset_verts f₂)
        (T.self_mem_subtreeAt u₁.property) (T.self_mem_subtreeAt (T.edges_subset_verts hf₂))
    have hroot₂₁ : (GM04.cross σ_plus (T.rootSide f₂) T.root).toHypergraph ≤
        (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph := by
      have hsub_root : T.rootSide f₂ ⊆ T.rootSide f₁ := by
        intro x hx
        rw [T.mem_rootSide] at hx ⊢
        exact ⟨hx.1, fun h₁ ↦ hx.2 (T.reaches_trans hreach h₁)⟩
      exact htd_plus.cross_le_cross hsub_root (T.rootSide_subset_verts f₁)
        (T.root_mem_rootSide hf₂) (T.root_mem_rootSide hf₁)
    have hord₁₂ : separationOrder
        (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph
        (GM04.cross σ_plus (T.subtreeAt f₁) f₁).toHypergraph =
      separationOrder
        (GM04.cross σ_plus (T.subtreeAt f₂) f₂).toHypergraph
        (GM04.cross σ_plus (T.rootSide f₂) T.root).toHypergraph := by
      rw [separationOrder_comm]
      exact hord
    have hord_H_lt : separationOrder H₁ H₂ <
        separationOrder (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph
          (GM04.cross σ_plus (T.subtreeAt f₁) f₁).toHypergraph := by
      rw [separationOrder_comm (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph]
      exact hord_lt
    obtain ⟨e, he_p, C, D, hmakes_e, hord_e_lt⟩ :=
      hrot p hp_path (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hf₁_in_p hf₂_in_p
        hmakes₁_symm hmakes₂ hroot₂₁ hsub₁₂ hord₁₂
        ⟨H₁, H₂, hsepH, hle₁, hle₂, hord_H_lt⟩
    rw [Walk.edges_map, List.mem_map] at he_p
    obtain ⟨e_T, he_T_mem, rfl⟩ := he_p
    induction e_T using Sym2.ind with
    | _ s s' =>
      have he_T : Thomas.OnTreePathEdge (Thomas.toSimpleGraph T) u₁ u₂ s s' :=
        (Thomas.onTreePathEdge_iff_mem_treePath hK_tree).2
          ⟨p_T.adj_of_mem_edges he_T_mem, he_T_mem⟩
      obtain ⟨g, hg_edges, _, h_orient⟩ := Thomas.exists_onPathEdge_of_onTreePathEdge T he_T
      have hs_in : s ∈ p_T.support := Walk.fst_mem_support_of_mem_edges p_T he_T_mem
      have hs'_in : s' ∈ p_T.support := Walk.snd_mem_support_of_mem_edges p_T he_T_mem
      rw [hp_T_support] at hs_in hs'_in
      have hg_reaches : T.Reaches g.val f₁ ∧ T.Reaches (T.parent f₂) (T.parent g.val) := by
        rcases h_orient with ⟨hs_eq, hs'_par⟩ | ⟨hs'_eq, hs_par⟩
        · have hs'_val : s'.val = T.parent g.val := congrArg Subtype.val hs'_par
          rw [hs_eq] at hs_in
          rw [hs'_val] at hs'_in
          exact ⟨hs_in.1, hs'_in.2⟩
        · have hs_val : s.val = T.parent g.val := congrArg Subtype.val hs_par
          rw [hs'_eq] at hs'_in
          rw [hs_val] at hs_in
          exact ⟨hs'_in.1, hs_in.2⟩
      have hf₂_g : T.Reaches f₂ g.val := by
        rcases T.reaches_total_of_reaches hreach hg_reaches.1 with h1 | h2
        · exact h1
        · by_cases hgf₂ : g.val = f₂
          · subst hgf₂; exact T.reaches_refl g.property
          · exfalso
            have h3 := T.reaches_parent_of_reaches_of_ne h2 hgf₂
            exact T.not_reaches_parent hg_edges (T.reaches_trans h3 hg_reaches.2)
      have hg_pathEdges : g.val ∈ T.pathEdges f₂ f₁ ∩ (T.edges : Set ι) :=
        ⟨⟨hf₂_g, hg_reaches.1⟩, hg_edges⟩
      have h_e_eq : (Sym2.map iso.toHom s(s, s')) = s(g.val, T.parent g.val) := by
        rcases h_orient with ⟨hs_eq, hs'_par⟩ | ⟨hs'_eq, hs_par⟩
        · change s(s.val, s'.val) = s(g.val, T.parent g.val)
          rw [congrArg Subtype.val hs_eq, congrArg Subtype.val hs'_par]
          rfl
        · change s(s.val, s'.val) = s(g.val, T.parent g.val)
          rw [congrArg Subtype.val hs'_eq, congrArg Subtype.val hs_par, Sym2.eq_swap]
          rfl
      rw [h_e_eq] at hmakes_e
      have hord_g_eq : separationOrder C D = GM04.edgeOrder T σ_plus g.val := by
        obtain ⟨u, v, _, he_uv, rfl, rfl⟩ := hmakes_e
        rcases Sym2.eq_iff.1 he_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hsubtree_eq_side hg_edges, ← hrootSide_eq_side hg_edges]
          rfl
        · rw [Sym2.eq_swap, separationOrder_comm, ← hsubtree_eq_side hg_edges,
            ← hrootSide_eq_side hg_edges]
          rfl
      have hord_f₁_eq : separationOrder
          (GM04.cross σ_plus (T.rootSide f₁) T.root).toHypergraph
          (GM04.cross σ_plus (T.subtreeAt f₁) f₁).toHypergraph =
        GM04.edgeOrder T σ_plus f₁ := by
        rw [separationOrder_comm]
        rfl
      rw [hord_g_eq, hord_f₁_eq] at hord_e_lt
      exact not_lt.2 (hmin g.val hg_pathEdges) hord_e_lt
  -- Apply GM04 (4.1) to `(T, σ⁺)`.
  let R : Set (RootedHypergraph α β) := {H | H.toHypergraph ≤ P.G.toHypergraph}
  let sim : RootedHypergraph α β → RootedHypergraph α β → Prop :=
    fun H₁ H₂ ↦ GM04.Simulated (P.restrict H₁) (P.restrict H₂)
  have hA1 : GM04.Axiom1 R := fun G hG H hH ↦ hH.trans hG
  have hA2 : GM04.Axiom2 R sim :=
    ⟨fun G _ ↦ GM04.Simulated.refl _, fun _ _ _ _ _ _ h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩
  have hA3 : GM04.Axiom3 R sim := axiom3_of_isRobust hrob
  have htd_cross : GM04.IsTreeDecomposition (GM04.cross σ_plus T.verts T.root) T σ_plus := by
    rwa [hcross_verts]
  have hR_cross : GM04.cross σ_plus T.verts T.root ∈ R := by
    change (GM04.cross σ_plus T.verts T.root).toHypergraph ≤ P.G.toHypergraph
    rw [hcross_verts]
  obtain ⟨τ, htd_τ, hτ_toH, hlinked_τ⟩ :=
    GM04.theorem_4_1_proof hA1 hA2 hA3 T σ_plus htd_cross hR_cross (T.edges : Set ι) subset_rfl
        hrot_plus
  rw [hcross_verts] at htd_τ
  refine ⟨τ, ⟨htd_τ, hlinked_τ⟩, fun t ↦ ?_⟩
  exact hτ_toH t (hT_verts ▸ Finset.mem_univ t)

/-! ## Theorem (6.5): Subtrees, root sides, and child locations in rooted decompositions -/

/-- Every left side `A` of a rooted separation `(A, B)` of `G` (`G.IsSeparation A B`) is
complemented in `G`. -/
theorem isComplemented_of_isSeparation {G A B : RootedHypergraph α β}
    (hsep : G.IsSeparation A B) : IsComplemented G A where
  le := hsep.isSeparation.left_le
  roots_mem v hvA hvG := by
    rw [hsep.rootSet_left]
    have hvB_root : v ∈ B.rootSet := by
      change v ∈ B.roots
      rw [hsep.roots_right]
      exact hvG
    exact ⟨hvA, B.roots_subset v hvB_root⟩
  inc_diff_mem v e hvA he hinc := by
    rw [hsep.rootSet_left]
    have he_union : e ∈ A.edgeSet ∪ B.edgeSet := by
      rw [← union_edgeSet, hsep.isSeparation.union_eq]
      exact he.1
    have heB : e ∈ B.edgeSet := he_union.resolve_left he.2
    have hincB : B.Inc e v := (inc_iff_of_le hsep.isSeparation.right_le heB v).1 hinc
    exact ⟨hvA, B.vertex_mem_of_inc hincB⟩

/-- If `G.IsSeparation A B`, then `complement G A` equals `B`. -/
theorem complement_eq_of_isSeparation {G A B : RootedHypergraph α β}
    (hsep : G.IsSeparation A B) :
    complement G A (isComplemented_of_isSeparation hsep) = B := by
  have hcomp := isComplemented_of_isSeparation hsep
  refine RootedHypergraph.ext ?_ hsep.roots_right.symm
  refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
    hcomp.isSeparation.isSeparation.right_le hsep.isSeparation.right_le ?_ ?_
  · change (G.vertexSet \ A.vertexSet) ∪ A.rootSet = B.vertexSet
    rw [hsep.rootSet_left]
    ext v
    simp only [Set.mem_union, Set.mem_sdiff, inter_vertexSet, Set.mem_inter_iff]
    constructor
    · rintro (⟨hvG, hvA⟩ | ⟨_, hvB⟩)
      · rw [← hsep.isSeparation.union_eq, union_vertexSet] at hvG
        exact hvG.resolve_left hvA
      · exact hvB
    · intro hvB
      by_cases hvA : v ∈ A.vertexSet
      · exact Or.inr ⟨hvA, hvB⟩
      · exact Or.inl ⟨hsep.isSeparation.right_le.vertexSet_subset hvB, hvA⟩
  · change G.edgeSet \ A.edgeSet = B.edgeSet
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨heG, heA⟩
      rw [← hsep.isSeparation.union_eq, union_edgeSet] at heG
      exact heG.resolve_left heA
    · intro heB
      refine ⟨hsep.isSeparation.right_le.edgeSet_subset heB, fun heA ↦ ?_⟩
      have he_inter : e ∈ (A.toHypergraph ∩ B.toHypergraph).edgeSet := ⟨heA, heB⟩
      rw [hsep.isSeparation.edgeSet_inter_eq] at he_inter
      exact he_inter

/-- **Graph Minors XVIII, (6.5.1)** (page 103):
"Let $(T, \tau)$ be a rooted decomposition of a rootless $\Omega$-patchwork $P = (G, \mu,
\Delta, \phi)$.* 1. *If $f \in E(T)$, then $\tau \times T^f$ is complemented in $G$, and $G
\setminus \tau \times T^f = \tau \times T_f$." -/
theorem theorem_6_5_1 [Preorder Ω] {ι : Type*} {P : GM04.Patchwork Ω α β}
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (hdec : IsRootedDecomposition P T τ) {f : ι} (hf : f ∈ T.edges) :
    ∃ hcomp : IsComplemented P.G (GM04.cross τ (T.subtreeAt f) f),
      complement P.G (GM04.cross τ (T.subtreeAt f) f) hcomp =
        GM04.cross τ (T.rootSide f) T.root := by
  have hsep := hdec.isTreeDecomposition.isSeparation_edge hf
  exact ⟨isComplemented_of_isSeparation hsep, complement_eq_of_isSeparation hsep⟩

/-- **Graph Minors XVIII, (6.5.2)** (page 103):
"2. *If $f \in E(T)$ then $\tau \times (T, f)$ is complemented in $G$ and
$G \setminus \tau \times (T, f)$ is the rooted hypergraph $H$ with $H^- = (\tau \times T^f)^-$ and
$\bar{\pi}(H) = \emptyset$.*" -/
theorem theorem_6_5_2 [Preorder Ω] {ι : Type*} {P : GM04.Patchwork Ω α β}
    (hrootless : IsRootless P)
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (hdec : IsRootedDecomposition P T τ) {f : ι} (hf : f ∈ T.edges) :
    ∃ hcomp : IsComplemented P.G (rootedDecompRootSide hdec.isTreeDecomposition hf),
      (complement P.G (rootedDecompRootSide hdec.isTreeDecomposition hf) hcomp).toHypergraph =
        (GM04.cross τ (T.subtreeAt f) f).toHypergraph ∧
      (complement P.G (rootedDecompRootSide hdec.isTreeDecomposition hf) hcomp).rootSet = ∅ := by
  have hsep_edge := hdec.isTreeDecomposition.isSeparation_edge hf
  let G₀ := rootedDecompRootSide hdec.isTreeDecomposition hf
  let H : RootedHypergraph α β :=
    { toHypergraph := (GM04.cross τ (T.subtreeAt f) f).toHypergraph
      roots := P.G.roots
      roots_nodup := P.G.roots_nodup
      roots_subset := fun v hv ↦ by
        have hv_set : v ∈ P.G.rootSet := hv
        rw [hrootless] at hv_set
        exact hv_set.elim }
  have hsep_G₀ : P.G.IsSeparation G₀ H :=
    { isSeparation := hsep_edge.isSeparation.symm
      roots_right := rfl
      rootSet_left := by
        change (GM04.cross τ (T.subtreeAt f) f).rootSet =
          ((GM04.cross τ (T.rootSide f) T.root).toHypergraph ∩
            (GM04.cross τ (T.subtreeAt f) f).toHypergraph).vertexSet
        rw [hsep_edge.rootSet_left]
        exact Set.inter_comm _ _ }
  refine ⟨isComplemented_of_isSeparation hsep_G₀, ?_, ?_⟩
  · rw [complement_eq_of_isSeparation hsep_G₀]
  · rw [complement_eq_of_isSeparation hsep_G₀]
    exact hrootless

/-- **Graph Minors XVIII, (6.5), Claim (1)** (page 103):
"If $f \in E(T)$ has tail $t$ then $\tau \times T^f$ is complemented in $\tau \times T^t$,
and* $$ (\tau \times T^t \setminus \tau \times T^f)^- = (\tau \times T_f)^- \cap (\tau
\times T^t)^-." -/
theorem lemma_6_5_claim_1 {ι : Type*} {G : RootedHypergraph α β}
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (htd : GM04.IsTreeDecomposition G T τ) {f t : ι} (hf : f ∈ T.edges) (ht : t ∈ T.verts)
    (hpar : T.parent f = t) :
    ∃ hcomp : IsComplemented (GM04.cross τ (T.subtreeAt t) t) (GM04.cross τ (T.subtreeAt f) f),
      (complement (GM04.cross τ (T.subtreeAt t) t) (GM04.cross τ (T.subtreeAt f) f)
          hcomp).toHypergraph =
        (GM04.cross τ (T.rootSide f) T.root).toHypergraph ∩
          (GM04.cross τ (T.subtreeAt t) t).toHypergraph := by
  have hsep_edge := htd.isSeparation_edge hf
  have hfv : f ∈ T.verts := T.edges_subset_verts hf
  have htf : T.Reaches t f := hpar ▸ T.reaches_parent hfv
  have hsub_ft : T.subtreeAt f ⊆ T.subtreeAt t := T.subtreeAt_mono htf
  have hle_ft : (GM04.cross τ (T.subtreeAt f) f).toHypergraph ≤
      (GM04.cross τ (T.subtreeAt t) t).toHypergraph :=
    htd.cross_le_cross hsub_ft (T.subtreeAt_subset_verts t)
      (T.self_mem_subtreeAt hfv) (T.self_mem_subtreeAt ht)
  have ht_rootSide : t ∈ T.rootSide f := hpar ▸ T.parent_mem_rootSide hf
  have hle_t_rootSide : (τ t).toHypergraph ≤
      (GM04.cross τ (T.rootSide f) T.root).toHypergraph :=
    htd.le_cross (T.rootSide_subset_verts f) (T.root_mem_rootSide hf) ht_rootSide
  let B_H := (GM04.cross τ (T.rootSide f) T.root).toHypergraph ∩
    (GM04.cross τ (T.subtreeAt t) t).toHypergraph
  have hB_le_t : B_H ≤ (GM04.cross τ (T.subtreeAt t) t).toHypergraph :=
    inter_le_right hsep_edge.isSeparation.right_le
      (htd.cross_le (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht))
  have hroots_in_B : ∀ v ∈ (GM04.cross τ (T.subtreeAt t) t).roots, v ∈ B_H.vertexSet := by
    intro v hv
    have hv_t : v ∈ (τ t).vertexSet := (τ t).roots_subset v hv
    refine ⟨hle_t_rootSide.vertexSet_subset hv_t, ?_⟩
    exact (htd.le_cross (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht)
      (T.self_mem_subtreeAt ht)).vertexSet_subset hv_t
  let B : RootedHypergraph α β :=
    { toHypergraph := B_H
      roots := (GM04.cross τ (T.subtreeAt t) t).roots
      roots_nodup := (GM04.cross τ (T.subtreeAt t) t).roots_nodup
      roots_subset := hroots_in_B }
  have hsep_t : (GM04.cross τ (T.subtreeAt t) t).IsSeparation
      (GM04.cross τ (T.subtreeAt f) f) B := by
    refine ⟨⟨hle_ft, hB_le_t, ?_, ?_⟩, rfl, ?_⟩
    · refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (union_le hle_ft hB_le_t) le_rfl ?_ ?_
      · ext v
        simp only [B, B_H, union_vertexSet, inter_vertexSet, Set.mem_union,
          Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim (fun hv ↦ hle_ft.vertexSet_subset hv) And.right, fun hvt ↦ ?_⟩
        by_cases hvf : v ∈ (GM04.cross τ (T.subtreeAt f) f).vertexSet
        · exact Or.inl hvf
        · have hvG : v ∈ G.vertexSet :=
            (htd.cross_le (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht)).vertexSet_subset
                hvt
          rw [← hsep_edge.isSeparation.union_eq, union_vertexSet] at hvG
          exact Or.inr ⟨hvG.resolve_left hvf, hvt⟩
      · ext e
        simp only [B, B_H, union_edgeSet, inter_edgeSet, Set.mem_union,
          Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim (fun he ↦ hle_ft.edgeSet_subset he) And.right, fun het ↦ ?_⟩
        by_cases hef : e ∈ (GM04.cross τ (T.subtreeAt f) f).edgeSet
        · exact Or.inl hef
        · have heG : e ∈ G.edgeSet :=
            (htd.cross_le (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht)).edgeSet_subset het
          rw [← hsep_edge.isSeparation.union_eq, union_edgeSet] at heG
          exact Or.inr ⟨heG.resolve_left hef, het⟩
    · ext e
      simp only [B, B_H, inter_edgeSet, Set.mem_inter_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hef her _
      have he_inter : e ∈ ((GM04.cross τ (T.subtreeAt f) f).toHypergraph ∩
          (GM04.cross τ (T.rootSide f) T.root).toHypergraph).edgeSet := ⟨hef, her⟩
      rw [hsep_edge.isSeparation.edgeSet_inter_eq] at he_inter
      exact he_inter
    · rw [hsep_edge.rootSet_left]
      ext v
      simp only [B, B_H, inter_vertexSet, Set.mem_inter_iff]
      exact ⟨fun ⟨hvf, hvr⟩ ↦ ⟨hvf, hvr, hle_ft.vertexSet_subset hvf⟩,
        fun ⟨hvf, hvr, _⟩ ↦ ⟨hvf, hvr⟩⟩
  refine ⟨isComplemented_of_isSeparation hsep_t, ?_⟩
  rw [complement_eq_of_isSeparation hsep_t]

/-- **Graph Minors XVIII, (6.5), Claim (2)** (pages 103–104):
"If distinct $f_1, f_2 \in E(T)$ have a common tail $t$, then $\tau \times T^{f_1} \subseteq
\tau \times T^t \setminus \tau \times T^{f_2}$." -/
theorem lemma_6_5_claim_2 {ι : Type*} {G : RootedHypergraph α β}
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (htd : GM04.IsTreeDecomposition G T τ) {f₁ f₂ t : ι}
    (hf₁ : f₁ ∈ T.edges) (hf₂ : f₂ ∈ T.edges) (ht : t ∈ T.verts)
    (hpar₁ : T.parent f₁ = t) (hpar₂ : T.parent f₂ = t) (hne : f₁ ≠ f₂) :
    (GM04.cross τ (T.subtreeAt f₁) f₁).toHypergraph ≤
      (complement (GM04.cross τ (T.subtreeAt t) t) (GM04.cross τ (T.subtreeAt f₂) f₂)
        (lemma_6_5_claim_1 htd hf₂ ht hpar₂).choose).toHypergraph := by
  rw [(lemma_6_5_claim_1 htd hf₂ ht hpar₂).choose_spec]
  have hf₁c : f₁ ∈ T.children t := T.mem_children_iff.2 ⟨hf₁, hpar₁⟩
  have hf₂c : f₂ ∈ T.children t := T.mem_children_iff.2 ⟨hf₂, hpar₂⟩
  have hdisj := T.disjoint_subtreeAt_of_mem_children hf₁c hf₂c hne
  have hsub_root₂ : T.subtreeAt f₁ ⊆ T.rootSide f₂ := by
    intro x hx
    rw [T.mem_rootSide]
    exact ⟨T.subtreeAt_subset_verts f₁ hx,
      fun h₂ ↦ Finset.disjoint_left.1 hdisj hx (T.mem_subtreeAt.2 h₂)⟩
  have hsub_t : T.subtreeAt f₁ ⊆ T.subtreeAt t :=
    T.subtreeAt_mono (hpar₁ ▸ T.reaches_parent (T.edges_subset_verts hf₁))
  have hle_root₂ : (GM04.cross τ (T.subtreeAt f₁) f₁).toHypergraph ≤
      (GM04.cross τ (T.rootSide f₂) T.root).toHypergraph :=
    htd.cross_le_cross hsub_root₂ (T.rootSide_subset_verts f₂)
      (T.self_mem_subtreeAt (T.edges_subset_verts hf₁)) (T.root_mem_rootSide hf₂)
  have hle_t : (GM04.cross τ (T.subtreeAt f₁) f₁).toHypergraph ≤
      (GM04.cross τ (T.subtreeAt t) t).toHypergraph :=
    htd.cross_le_cross hsub_t (T.subtreeAt_subset_verts t)
      (T.self_mem_subtreeAt (T.edges_subset_verts hf₁)) (T.self_mem_subtreeAt ht)
  exact le_inter hle_root₂ hle_t

/-- **Graph Minors XVIII, (6.5), Claim (3)** (page 104):
"(3) *If $f_0, f_1 \in E(T)$ and the head of $f_0$ equals the tail of $f_1$, let
$G_0 = \tau \times (T, f)$; then $\tau \times T^{f_1} \subseteq G \setminus G_0$ and
$G_0 \subseteq G \setminus \tau \times T^{f_1}$.*"
(Note: the paper writes $\tau \times (T, f)$ as a typo for $\tau \times (T, f_0)$.) -/
theorem lemma_6_5_claim_3 [Preorder Ω] {ι : Type*} {P : GM04.Patchwork Ω α β}
    (hrootless : IsRootless P)
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (hdec : IsRootedDecomposition P T τ) {f₀ f₁ : ι}
    (hf₀ : f₀ ∈ T.edges) (hf₁ : f₁ ∈ T.edges) (hpar : T.parent f₁ = f₀) :
    (GM04.cross τ (T.subtreeAt f₁) f₁).toHypergraph ≤
      (complement P.G (rootedDecompRootSide hdec.isTreeDecomposition hf₀)
        (theorem_6_5_2 hrootless hdec hf₀).choose).toHypergraph ∧
    (rootedDecompRootSide hdec.isTreeDecomposition hf₀).toHypergraph ≤
      (complement P.G (GM04.cross τ (T.subtreeAt f₁) f₁)
        (theorem_6_5_1 hdec hf₁).choose).toHypergraph := by
  have htd := hdec.isTreeDecomposition
  have hf₀_f₁ : T.Reaches f₀ f₁ := hpar ▸ T.reaches_parent (T.edges_subset_verts hf₁)
  refine ⟨?_, ?_⟩
  · rw [(theorem_6_5_2 hrootless hdec hf₀).choose_spec.1]
    exact htd.cross_le_cross (T.subtreeAt_mono hf₀_f₁) (T.subtreeAt_subset_verts f₀)
      (T.self_mem_subtreeAt (T.edges_subset_verts hf₁))
      (T.self_mem_subtreeAt (T.edges_subset_verts hf₀))
  · rw [(theorem_6_5_1 hdec hf₁).choose_spec]
    change (GM04.cross τ (T.rootSide f₀) T.root).toHypergraph ≤
      (GM04.cross τ (T.rootSide f₁) T.root).toHypergraph
    have hsub_root : T.rootSide f₀ ⊆ T.rootSide f₁ := by
      intro x hx
      rw [T.mem_rootSide] at hx ⊢
      exact ⟨hx.1, fun h₁ ↦ hx.2 (T.reaches_trans hf₀_f₁ h₁)⟩
    exact htd.cross_le_cross hsub_root (T.rootSide_subset_verts f₁)
      (T.root_mem_rootSide hf₀) (T.root_mem_rootSide hf₁)

/-- The core `M(G, ℒ)` of a rooted location `ℒ` in `G` is a subhypergraph of `G⁻`. -/
theorem rootedLocationCore_le {G : RootedHypergraph α β} {ℒ : Set (RootedHypergraph α β)}
    (hℒ : IsRootedLocation G ℒ) :
    rootedLocationCore G ℒ ≤ G.toHypergraph :=
  locationCore_le hℒ.isLocation

/-- For any vertex `t ∈ V(T)` in a rooted decomposition `(T, τ)`, the set of child subtrees
`ℒ = {τ × T^f : f ∈ T.children t}` is a rooted location in `τ × T^t`, with
`M(τ × T^t, ℒ) = τ(t)⁻`. -/
theorem isRootedLocation_children {ι : Type*} {G : RootedHypergraph α β}
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (htd : GM04.IsTreeDecomposition G T τ) {t : ι} (ht : t ∈ T.verts) :
    let ℒ : Set (RootedHypergraph α β) :=
      {A | ∃ f ∈ T.children t, A = GM04.cross τ (T.subtreeAt f) f}
    IsRootedLocation (GM04.cross τ (T.subtreeAt t) t) ℒ ∧
      rootedLocationCore (GM04.cross τ (T.subtreeAt t) t) ℒ = (τ t).toHypergraph := by
  classical
  intro ℒ
  have hℒ_loc : IsRootedLocation (GM04.cross τ (T.subtreeAt t) t) ℒ :=
    { isComplemented := by
        rintro _ ⟨f, hfc, rfl⟩
        obtain ⟨hfe, hpar⟩ := T.mem_children_iff.1 hfc
        exact (lemma_6_5_claim_1 htd hfe ht hpar).choose
      le_complement := by
        rintro _ ⟨f₁, hf₁c, rfl⟩ _ ⟨f₂, hf₂c, rfl⟩ hne_A
        have hne_f : f₁ ≠ f₂ := fun hEq ↦ hne_A (by subst hEq; rfl)
        obtain ⟨hf₁e, hpar₁⟩ := T.mem_children_iff.1 hf₁c
        obtain ⟨hf₂e, hpar₂⟩ := T.mem_children_iff.1 hf₂c
        exact lemma_6_5_claim_2 htd hf₁e hf₂e ht hpar₁ hpar₂ hne_f }
  refine ⟨hℒ_loc, ?_⟩
  have hle_t : (τ t).toHypergraph ≤ (GM04.cross τ (T.subtreeAt t) t).toHypergraph :=
    htd.le_cross (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht) (T.self_mem_subtreeAt ht)
  refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
    ((rootedLocationCore_le hℒ_loc).trans
      (htd.cross_le (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt ht)))
    (htd.le t ht) ?_ ?_
  · ext v
    rw [mem_rootedLocationCore_vertexSet_iff hℒ_loc]
    constructor
    · rintro ⟨hvt, hv_all⟩
      rw [GM04.cross_toHypergraph_of_mem τ (T.self_mem_subtreeAt ht),
        biUnion_vertexSet, Set.mem_iUnion₂] at hvt
      obtain ⟨u, hu, hvu⟩ := hvt
      rcases (T.mem_subtreeAt_iff_eq_or_exists_children ht).1 hu with rfl | ⟨f, hfc, huf⟩
      · exact hvu
      · obtain ⟨hfe, hpar⟩ := T.mem_children_iff.1 hfc
        have hvf : v ∈ (GM04.cross τ (T.subtreeAt f) f).vertexSet :=
          (htd.le_cross (T.subtreeAt_subset_verts f)
            (T.self_mem_subtreeAt (T.edges_subset_verts hfe)) huf).vertexSet_subset hvu
        have hv_root := hv_all (GM04.cross τ (T.subtreeAt f) f) ⟨f, hfc, rfl⟩ hvf
        rw [(htd.isSeparation_edge hfe).rootSet_left, htd.subtreeAt_inter_rootSide_eq hfe, hpar]
            at hv_root
        exact hv_root.2
    · intro hvt
      refine ⟨hle_t.vertexSet_subset hvt, ?_⟩
      rintro _ ⟨f, hfc, rfl⟩ hvf
      obtain ⟨hfe, hpar⟩ := T.mem_children_iff.1 hfc
      rw [(htd.isSeparation_edge hfe).rootSet_left, htd.subtreeAt_inter_rootSide_eq hfe, hpar]
      have ht_root : t ∈ T.rootSide f := hpar ▸ T.parent_mem_rootSide hfe
      have hv_inter : v ∈ ((GM04.cross τ (T.subtreeAt f) f).toHypergraph ∩
          (GM04.cross τ (T.rootSide f) T.root).toHypergraph).vertexSet :=
        ⟨hvf, (htd.le_cross (T.rootSide_subset_verts f) (T.root_mem_rootSide hfe)
            ht_root).vertexSet_subset hvt⟩
      rwa [htd.subtreeAt_inter_rootSide_eq hfe, hpar] at hv_inter
  · ext e
    rw [mem_rootedLocationCore_edgeSet_iff]
    constructor
    · rintro ⟨het, he_all⟩
      rw [GM04.cross_toHypergraph_of_mem τ (T.self_mem_subtreeAt ht),
        biUnion_edgeSet, Set.mem_iUnion₂] at het
      obtain ⟨u, hu, heu⟩ := het
      rcases (T.mem_subtreeAt_iff_eq_or_exists_children ht).1 hu with rfl | ⟨f, hfc, huf⟩
      · exact heu
      · obtain ⟨hfe, _⟩ := T.mem_children_iff.1 hfc
        have hef : e ∈ (GM04.cross τ (T.subtreeAt f) f).edgeSet :=
          (htd.le_cross (T.subtreeAt_subset_verts f)
            (T.self_mem_subtreeAt (T.edges_subset_verts hfe)) huf).edgeSet_subset heu
        exact (he_all (GM04.cross τ (T.subtreeAt f) f) ⟨f, hfc, rfl⟩ hef).elim
    · intro het
      refine ⟨hle_t.edgeSet_subset het, ?_⟩
      rintro _ ⟨f, hfc, rfl⟩ hef
      obtain ⟨hfe, hpar⟩ := T.mem_children_iff.1 hfc
      have ht_root : t ∈ T.rootSide f := hpar ▸ T.parent_mem_rootSide hfe
      have her : e ∈ (GM04.cross τ (T.rootSide f) T.root).edgeSet :=
        (htd.le_cross (T.rootSide_subset_verts f) (T.root_mem_rootSide hfe) ht_root).edgeSet_subset
            het
      have he_inter : e ∈ ((GM04.cross τ (T.subtreeAt f) f).toHypergraph ∩
          (GM04.cross τ (T.rootSide f) T.root).toHypergraph).edgeSet := ⟨hef, her⟩
      rw [(htd.isSeparation_edge hfe).isSeparation.edgeSet_inter_eq] at he_inter
      exact he_inter

/-- **Graph Minors XVIII, (6.5.3)** (page 103):
"If $f_0 \in E(T)$ has head $t$ and $f_1, \dots, f_n$ are the edges of $T$ with tail $t$,
then* $$ \mathcal{L} = \{\tau \times T^{f_1}, \dots, \tau \times T^{f_n}\} $$ *is a rooted
location in $\tau \times T^t$ and $\mathcal{L}^* = \mathcal{L} \cup \{\tau \times (T,
f_0)\}$ is a rooted location in $G$ and $M(\tau \times T^t, \mathcal{L}) = M(G,
\mathcal{L}^*)$."
(In `GM04.RootedTree`, an edge `f₀ ∈ T.edges` has head `f₀`.) -/
theorem theorem_6_5_3 [Preorder Ω] {ι : Type*} {P : GM04.Patchwork Ω α β}
    (hrootless : IsRootless P)
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (hdec : IsRootedDecomposition P T τ) {f₀ : ι} (hf₀ : f₀ ∈ T.edges) :
    let ℒ : Set (RootedHypergraph α β) :=
      {A | ∃ f ∈ T.children f₀, A = GM04.cross τ (T.subtreeAt f) f}
    let ℒ_star : Set (RootedHypergraph α β) :=
      insert (rootedDecompRootSide hdec.isTreeDecomposition hf₀) ℒ
    IsRootedLocation (GM04.cross τ (T.subtreeAt f₀) f₀) ℒ ∧
      IsRootedLocation P.G ℒ_star ∧
      rootedLocationCore (GM04.cross τ (T.subtreeAt f₀) f₀) ℒ =
        rootedLocationCore P.G ℒ_star := by
  classical
  intro ℒ ℒ_star
  have htd := hdec.isTreeDecomposition
  have hf₀v : f₀ ∈ T.verts := T.edges_subset_verts hf₀
  obtain ⟨hℒ_loc, _⟩ := isRootedLocation_children htd hf₀v
  have hℒ_star_loc : IsRootedLocation P.G ℒ_star :=
    { isComplemented := by
        rintro A (rfl | ⟨f, hfc, rfl⟩)
        · exact (theorem_6_5_2 hrootless hdec hf₀).choose
        · exact (theorem_6_5_1 hdec (T.children_subset_edges f₀ hfc)).choose
      le_complement := by
        rintro A₁ (rfl | ⟨f₁, hf₁c, rfl⟩) A₂ (rfl | ⟨f₂, hf₂c, rfl⟩) hne
        · exact (hne rfl).elim
        · obtain ⟨hf₂e, hpar₂⟩ := T.mem_children_iff.1 hf₂c
          exact (lemma_6_5_claim_3 hrootless hdec hf₀ hf₂e hpar₂).2
        · obtain ⟨hf₁e, hpar₁⟩ := T.mem_children_iff.1 hf₁c
          exact (lemma_6_5_claim_3 hrootless hdec hf₀ hf₁e hpar₁).1
        · obtain ⟨hf₁e, _⟩ := T.mem_children_iff.1 hf₁c
          obtain ⟨hf₂e, _⟩ := T.mem_children_iff.1 hf₂c
          have hne_f : f₁ ≠ f₂ := fun hEq ↦ hne (by subst hEq; rfl)
          rw [(theorem_6_5_1 hdec hf₂e).choose_spec]
          have hdisj := T.disjoint_subtreeAt_of_mem_children hf₁c hf₂c hne_f
          have hsub_root₂ : T.subtreeAt f₁ ⊆ T.rootSide f₂ := by
            intro x hx
            rw [T.mem_rootSide]
            exact ⟨T.subtreeAt_subset_verts f₁ hx,
              fun h₂ ↦ Finset.disjoint_left.1 hdisj hx (T.mem_subtreeAt.2 h₂)⟩
          exact htd.cross_le_cross hsub_root₂ (T.rootSide_subset_verts f₂)
            (T.self_mem_subtreeAt (T.edges_subset_verts hf₁e)) (T.root_mem_rootSide hf₂e) }
  refine ⟨hℒ_loc, hℒ_star_loc, ?_⟩
  have hsep₀ := htd.isSeparation_edge hf₀
  refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
    ((rootedLocationCore_le hℒ_loc).trans
      (htd.cross_le (T.subtreeAt_subset_verts f₀) (T.self_mem_subtreeAt hf₀v)))
    (rootedLocationCore_le hℒ_star_loc) ?_ ?_
  · ext v
    rw [mem_rootedLocationCore_vertexSet_iff hℒ_loc,
      mem_rootedLocationCore_vertexSet_iff hℒ_star_loc]
    constructor
    · rintro ⟨hvf₀, hv_all⟩
      refine ⟨hsep₀.isSeparation.left_le.vertexSet_subset hvf₀, ?_⟩
      rintro A (rfl | hA) hvA
      · change v ∈ (GM04.cross τ (T.subtreeAt f₀) f₀).rootSet
        rw [hsep₀.rootSet_left]
        exact ⟨hvf₀, hvA⟩
      · exact hv_all A hA hvA
    · rintro ⟨hvG, hv_all⟩
      refine ⟨?_, fun A hA hvA ↦ hv_all A (Or.inr hA) hvA⟩
      rw [← hsep₀.isSeparation.union_eq, union_vertexSet] at hvG
      rcases hvG with hvf₀ | hv_root
      · exact hvf₀
      · have h := hv_all (rootedDecompRootSide htd hf₀) (Or.inl rfl) hv_root
        exact (GM04.cross τ (T.subtreeAt f₀) f₀).roots_subset v h
  · ext e
    rw [mem_rootedLocationCore_edgeSet_iff, mem_rootedLocationCore_edgeSet_iff]
    constructor
    · rintro ⟨hef₀, he_all⟩
      refine ⟨hsep₀.isSeparation.left_le.edgeSet_subset hef₀, ?_⟩
      rintro A (rfl | hA) heA
      · have he_inter : e ∈ ((GM04.cross τ (T.subtreeAt f₀) f₀).toHypergraph ∩
            (GM04.cross τ (T.rootSide f₀) T.root).toHypergraph).edgeSet := ⟨hef₀, heA⟩
        rw [hsep₀.isSeparation.edgeSet_inter_eq] at he_inter
        exact he_inter
      · exact he_all A hA heA
    · rintro ⟨heG, he_all⟩
      refine ⟨?_, fun A hA ↦ he_all A (Or.inr hA)⟩
      rw [← hsep₀.isSeparation.union_eq, union_edgeSet] at heG
      exact heG.resolve_right (he_all (rootedDecompRootSide htd hf₀) (Or.inl rfl))

/-- **Graph Minors XVIII, (6.5)** (combined statement, page 103). -/
theorem theorem_6_5_proof [Preorder Ω] {ι : Type*} {P : GM04.Patchwork Ω α β}
    (hrootless : IsRootless P)
    {T : GM04.RootedTree ι} {τ : ι → RootedHypergraph α β}
    (hdec : IsRootedDecomposition P T τ) {f : ι} (hf : f ∈ T.edges) :
    (∃ hcomp : IsComplemented P.G (GM04.cross τ (T.subtreeAt f) f),
      complement P.G (GM04.cross τ (T.subtreeAt f) f) hcomp =
        GM04.cross τ (T.rootSide f) T.root) ∧
    (∃ hcomp : IsComplemented P.G (rootedDecompRootSide hdec.isTreeDecomposition hf),
      (complement P.G (rootedDecompRootSide hdec.isTreeDecomposition hf) hcomp).toHypergraph =
        (GM04.cross τ (T.subtreeAt f) f).toHypergraph ∧
      (complement P.G (rootedDecompRootSide hdec.isTreeDecomposition hf) hcomp).rootSet = ∅) ∧
    (let ℒ : Set (RootedHypergraph α β) :=
       {A | ∃ g ∈ T.children f, A = GM04.cross τ (T.subtreeAt g) g}
     let ℒ_star : Set (RootedHypergraph α β) :=
       insert (rootedDecompRootSide hdec.isTreeDecomposition hf) ℒ
     IsRootedLocation (GM04.cross τ (T.subtreeAt f) f) ℒ ∧
       IsRootedLocation P.G ℒ_star ∧
       rootedLocationCore (GM04.cross τ (T.subtreeAt f) f) ℒ =
         rootedLocationCore P.G ℒ_star) :=
  ⟨theorem_6_5_1 hdec hf, theorem_6_5_2 hrootless hdec hf, theorem_6_5_3 hrootless hdec hf⟩

end PaperLib.GraphMinor.GM18
end

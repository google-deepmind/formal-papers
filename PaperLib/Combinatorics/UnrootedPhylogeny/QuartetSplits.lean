module

public import PaperLib.Combinatorics.UnrootedPhylogeny.SempleSteel

/-!
# Quartet Definability, Semidyadic Inference, and Edge-Split Characterization

This module develops foundational quartet inference and edge-split APIs for finite unrooted
phylogenetic `X`-trees on top of `PaperLib.Combinatorics.UnrootedPhylogeny.SempleSteel`:

1. **Universe-polymorphic definability transfers and `DefinesByQuartets`**:
   elimination lemmas `SimpleGraph.DefinesByCharacters.nonempty_xTreeIso` and
   `SimpleGraph.DefinesByBinaryCharacters.nonempty_xTreeIso`, together with quartet definability
   `SimpleGraph.DefinesByQuartets` and its `XTreeIso` invariance.
2. **Path subgraphs, fixed-anchor transitivity, and semidyadic inference**:
   path-subgraph disjointness characterization
   (`SimpleGraph.displaysQuartet_ofFour_iff_disjoint_pathSubgraph`), fixed-anchor quartet
   transitivity (`SimpleGraph.DisplaysQuartet.trans_ofFour`), and the five-taxon semidyadic
   inference rule (`SimpleGraph.DisplaysQuartet.semidyadic_ofFour`).
3. **Edge-split characterization of `DistinguishesEdge`**:
   single-edge deletion reachability
   (`SimpleGraph.IsTree.reachable_deleteEdges_singleton_iff_mem_splitSide`),
   split-side characterization of `DistinguishesEdge`
   (`SimpleGraph.IsTree.distinguishesEdge_ofFour_iff_mem_splitSide`), degree-3 branch partitioning
   (`SimpleGraph.IsTree.splitSide_three_partition`), and existence of an internal edge distinguished
   by any displayed quartet (`SimpleGraph.exists_distinguishesEdge_of_displaysQuartet`).

## Main declarations

* `SimpleGraph.DefinesByCharacters.nonempty_xTreeIso`,
  `SimpleGraph.DefinesByBinaryCharacters.nonempty_xTreeIso`
* `SimpleGraph.DefinesByQuartets`, `SimpleGraph.definesByQuartets_def`,
  `SimpleGraph.XTreeIso.definesByQuartets_iff`, `SimpleGraph.DefinesByQuartets.nonempty_xTreeIso`
* `SimpleGraph.displaysQuartet_ofFour_iff_disjoint_pathSubgraph`,
  `SimpleGraph.DisplaysQuartet.trans_ofFour`, `SimpleGraph.DisplaysQuartet.semidyadic_ofFour`
* `SimpleGraph.IsTree.reachable_deleteEdges_singleton_iff_mem_splitSide`,
  `SimpleGraph.IsTree.distinguishesEdge_ofFour_of_mem_splitSide`,
  `SimpleGraph.IsTree.distinguishesEdge_ofFour_iff_mem_splitSide`,
  `SimpleGraph.IsTree.splitSide_three_partition`,
  `SimpleGraph.exists_distinguishesEdge_of_displaysQuartet`

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Universe-Polymorphic Definability Transfers and `DefinesByQuartets` -/

section Transfers

private theorem exists_xTreeIso_fin_target {V X : Type*} {T : SimpleGraph V} {leaf : X ↪ V}
    [Finite V] :
    ∃ (T'' : SimpleGraph (Fin (Nat.card V))) (leaf'' : X ↪ Fin (Nat.card V)),
      Nonempty (XTreeIso T leaf T'' leaf'') := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let σ : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨T.comap σ.symm, leaf.trans σ.toEmbedding, ⟨⟨⟨σ, by simp⟩, fun _ ↦ rfl⟩⟩⟩

/-- Universe-polymorphic elimination for `DefinesByCharacters`. -/
theorem DefinesByCharacters.nonempty_xTreeIso {V V' X : Type*} [Finite V'] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V}
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByCharacters leaf C) {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hT' : T'.IsPhylogeneticXTree leaf') (hC' : ∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) :
    Nonempty (XTreeIso T leaf T' leaf') := by
  obtain ⟨T'', leaf'', ⟨iso⟩⟩ := exists_xTreeIso_fin_target (T := T') (leaf := leaf')
  obtain ⟨f⟩ := hdef.2 ((iso.isPhylogeneticXTree_iff).mp hT')
    fun χ hχ ↦ (iso.isConvexCharacter_iff).mp (hC' χ hχ)
  exact ⟨f.trans iso.symm⟩

/-- Universe-polymorphic elimination for `DefinesByBinaryCharacters`. -/
theorem DefinesByBinaryCharacters.nonempty_xTreeIso {V V' X : Type*} [Finite V'] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V}
    {C : Finset (Finpartition (Finset.univ : Finset X))}
    (hdef : T.DefinesByBinaryCharacters leaf C) {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hT' : T'.IsBinaryPhylogeneticXTree leaf') (hC' : ∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) :
    Nonempty (XTreeIso T leaf T' leaf') := by
  obtain ⟨T'', leaf'', ⟨iso⟩⟩ := exists_xTreeIso_fin_target (T := T') (leaf := leaf')
  obtain ⟨f⟩ := hdef.2 ((iso.isBinaryPhylogeneticXTree_iff).mp hT')
    fun χ hχ ↦ (iso.isConvexCharacter_iff).mp (hC' χ hχ)
  exact ⟨f.trans iso.symm⟩

/-- A quartet set `Q` *defines* `(T, leaf)` if `(T, leaf)` displays every quartet in `Q` and every
finite phylogenetic `X`-tree displaying all quartets in `Q` is `X`-tree isomorphic to `(T, leaf)`.
-/
def DefinesByQuartets {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V)
    (Q : Set (Quartet X)) : Prop :=
  (∀ q ∈ Q, T.DisplaysQuartet leaf q) ∧
    ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
      T'.IsPhylogeneticXTree leaf' → (∀ q ∈ Q, T'.DisplaysQuartet leaf' q) →
        Nonempty (XTreeIso T leaf T' leaf')

theorem definesByQuartets_def {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V)
    (Q : Set (Quartet X)) :
    T.DefinesByQuartets leaf Q ↔
      (∀ q ∈ Q, T.DisplaysQuartet leaf q) ∧
        ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
          T'.IsPhylogeneticXTree leaf' → (∀ q ∈ Q, T'.DisplaysQuartet leaf' q) →
            Nonempty (XTreeIso T leaf T' leaf') :=
  Iff.rfl

/-- `XTreeIso` preserves `DefinesByQuartets`. -/
theorem XTreeIso.definesByQuartets_iff {V₁ V₂ X : Type*}
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {Q : Set (Quartet X)} :
    T₁.DefinesByQuartets leaf₁ Q ↔ T₂.DefinesByQuartets leaf₂ Q := by
  constructor
  · rintro ⟨hQ, huniq⟩
    refine ⟨fun q hq ↦ (e.displaysQuartet_iff).mp (hQ q hq),
      fun {V'} _ {T'} {leaf'} hT' hQ' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hQ'
    exact ⟨e.symm.trans f⟩
  · rintro ⟨hQ, huniq⟩
    refine ⟨fun q hq ↦ (e.displaysQuartet_iff).mpr (hQ q hq),
      fun {V'} _ {T'} {leaf'} hT' hQ' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hQ'
    exact ⟨e.trans f⟩

/-- Universe-polymorphic elimination for `DefinesByQuartets`. -/
theorem DefinesByQuartets.nonempty_xTreeIso {V V' X : Type*} [Finite V']
    {T : SimpleGraph V} {leaf : X ↪ V} {Q : Set (Quartet X)}
    (hdef : T.DefinesByQuartets leaf Q) {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hT' : T'.IsPhylogeneticXTree leaf') (hQ' : ∀ q ∈ Q, T'.DisplaysQuartet leaf' q) :
    Nonempty (XTreeIso T leaf T' leaf') := by
  obtain ⟨T'', leaf'', ⟨iso⟩⟩ := exists_xTreeIso_fin_target (T := T') (leaf := leaf')
  obtain ⟨f⟩ := hdef.2 ((iso.isPhylogeneticXTree_iff).mp hT')
    fun q hq ↦ (iso.displaysQuartet_iff).mp (hQ' q hq)
  exact ⟨f.trans iso.symm⟩

end Transfers

/-! ### 2. Path Subgraphs, Quartet Transitivity, and Semidyadic Inference -/

section SemidyadicAndSplits

variable {V X : Type*}

private theorem IsTree.verts_subtreeHull_pair_image' {T : SimpleGraph V} (hT : T.IsTree)
    {leaf : X ↪ V} {a b : X} (hab : a ≠ b) :
    (T.subtreeHull (leaf '' (s(a, b) : Set X))).verts =
      (hT.pathSubgraph (leaf a) (leaf b)).verts := by
  have himg : leaf '' (s(a, b) : Set X) = {leaf a, leaf b} := by
    ext v; simp [Sym2.coe_mk]
  have hnt : ({leaf a, leaf b} : Set V).Nontrivial :=
    ⟨leaf a, Set.mem_insert _ _, leaf b, by simp, fun h ↦ hab (leaf.injective h)⟩
  have hdiff : ({leaf a, leaf b} : Set V) \ {leaf a} = {leaf b} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hza⟩ ↦ hz.elim (fun h ↦ (hza h).elim) id,
      fun hz ↦ ⟨Or.inr hz, hz ▸ fun h ↦ hab (leaf.injective h.symm)⟩⟩
  rw [himg, hT.verts_subtreeHull_eq_biUnion_diff hnt (Set.mem_insert _ _), hdiff,
    Set.biUnion_singleton]

/-- Quartet display for `Quartet.ofFour a b c d` in a tree `T` is equivalent to vertex-disjointness
of the two leaf-to-leaf path subgraphs. -/
theorem displaysQuartet_ofFour_iff_disjoint_pathSubgraph {T : SimpleGraph V}
    (hT : T.IsTree) {leaf : X ↪ V} {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    T.DisplaysQuartet leaf (Quartet.ofFour a b c d hab hcd hac had hbc hbd) ↔
      Disjoint (hT.pathSubgraph (leaf a) (leaf b)).verts
        (hT.pathSubgraph (leaf c) (leaf d)).verts := by
  rw [displaysQuartet_iff_of_eq (Quartet.toSym2_ofFour a b c d hab hcd hac had hbc hbd),
    hT.verts_subtreeHull_pair_image' hab, hT.verts_subtreeHull_pair_image' hcd]

/-- Transitivity of quartet display on one fixed side in any tree `T`: if `T` displays `ab | cd`
and `bx | cd`, with `a ≠ x`, then `T` displays `ax | cd`. -/
theorem DisplaysQuartet.trans_ofFour {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {a b x c d : X} (hab : a ≠ b) (hbx : b ≠ x) (hax : a ≠ x) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hxc : x ≠ c) (hxd : x ≠ d)
    (h1 : T.DisplaysQuartet leaf (Quartet.ofFour a b c d hab hcd hac had hbc hbd))
    (h2 : T.DisplaysQuartet leaf (Quartet.ofFour b x c d hbx hcd hbc hbd hxc hxd)) :
    T.DisplaysQuartet leaf (Quartet.ofFour a x c d hax hcd hac had hxc hxd) := by
  rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT] at h1 h2 ⊢
  exact Set.disjoint_of_subset_left
    (hT.verts_pathSubgraph_subset_union (leaf a) (leaf b) (leaf x))
    (Set.disjoint_union_left.mpr ⟨h1, h2⟩)

private theorem walk_exists_adj_not_pred_pred {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (hu : ¬P u) (hv : P v) :
    ∃ a b : V, a ∈ p.support ∧ b ∈ p.support ∧ G.Adj a b ∧ ¬P a ∧ P b := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons x y z hxy q ih =>
    by_cases hy : P y
    · exact ⟨x, y, List.mem_cons_self, List.mem_cons_of_mem x q.start_mem_support, hxy, hu, hy⟩
    · obtain ⟨a, b, ha, hb, hab, hPa, hPb⟩ := ih hy hv
      exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hab, hPa, hPb⟩

private theorem reachable_deleteEdges_in_pathSubgraph {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y a b : V} (hx : x ∈ (hT.pathSubgraph u v).verts)
    (hy : y ∈ (hT.pathSubgraph u v).verts) (hb_not : b ∉ (hT.pathSubgraph u v).verts) :
    (T.deleteEdges {s(a, b)}).Reachable x y := by
  obtain ⟨w⟩ := (hT.isSubtree_pathSubgraph u v).connected ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨w.map ⟨Subtype.val, fun {p q} hpq ↦ ?_⟩⟩
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨(hT.pathSubgraph u v).adj_sub hpq, fun h ↦ ?_⟩
  have hmem : b ∈ s(p.val, q.val) := h.symm ▸ Sym2.mem_mk_right a b
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · exact hb_not p.property
  · exact hb_not q.property

private theorem disjoint_pathSubgraph_semidyadic {T : SimpleGraph V} (hT : T.IsTree)
    {u v x w z : V}
    (h1 : Disjoint (hT.pathSubgraph u v).verts (hT.pathSubgraph x w).verts)
    (h2 : Disjoint (hT.pathSubgraph u x).verts (hT.pathSubgraph w z).verts) :
    Disjoint (hT.pathSubgraph u v).verts (hT.pathSubgraph w z).verts := by
  rw [Set.disjoint_left]
  intro p hpu hpw
  have huw_sub1 : (hT.pathSubgraph u w).verts ⊆
      (hT.pathSubgraph u v).verts ∪ (hT.pathSubgraph w z).verts := by
    refine (hT.verts_pathSubgraph_subset_union u p w).trans (Set.union_subset_union ?_ ?_)
    · exact (hT.pathSubgraph_le_left_of_mem_verts hpu).1
    · rw [hT.pathSubgraph_symm w z] at hpw ⊢
      exact (hT.pathSubgraph_le_right_of_mem_verts hpw).1
  have huw_sub2 : (hT.pathSubgraph u w).verts ⊆
      (hT.pathSubgraph u x).verts ∪ (hT.pathSubgraph x w).verts :=
    hT.verts_pathSubgraph_subset_union u x w
  have hu_not : u ∉ (hT.pathSubgraph w z).verts :=
    Set.disjoint_left.mp h2 (hT.left_mem_verts_pathSubgraph u x)
  have hw_in : w ∈ (hT.pathSubgraph w z).verts := hT.left_mem_verts_pathSubgraph w z
  obtain ⟨a, b, ha_sup, hb_sup, hab, ha_not_wz, hb_wz⟩ :=
    walk_exists_adj_not_pred_pred (hT.uniquePath u w)
      (· ∈ (hT.pathSubgraph w z).verts) hu_not hw_in
  have ha_uw : a ∈ (hT.pathSubgraph u w).verts := (hT.mem_verts_pathSubgraph_iff).mpr ha_sup
  have hb_uw : b ∈ (hT.pathSubgraph u w).verts := (hT.mem_verts_pathSubgraph_iff).mpr hb_sup
  have ha_uv : a ∈ (hT.pathSubgraph u v).verts :=
    (huw_sub1 ha_uw).resolve_right ha_not_wz
  have hb_xw : b ∈ (hT.pathSubgraph x w).verts :=
    (huw_sub2 hb_uw).resolve_left (fun h ↦ Set.disjoint_left.mp h2 h hb_wz)
  have hb_not_uv : b ∉ (hT.pathSubgraph u v).verts :=
    fun h ↦ Set.disjoint_left.mp h1 h hb_xw
  have hr1 : (T.deleteEdges {s(a, b)}).Reachable a p :=
    reachable_deleteEdges_in_pathSubgraph hT ha_uv hpu hb_not_uv
  have hr2 : (T.deleteEdges {s(a, b)}).Reachable p b := by
    simpa [Sym2.eq_swap] using reachable_deleteEdges_in_pathSubgraph hT hpw hb_wz ha_not_wz
  have hbr : T.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab
  exact isBridge_iff.mp hbr (hr1.trans hr2)

/-- **Semidyadic inference rule** in any tree `T`: if `T` displays `ab | xc` and `ax | cd`
(on five labels `a, b, x, c, d`), then `T` displays `ab | cd`, `ab | xd`, and `bx | cd`. -/
theorem DisplaysQuartet.semidyadic_ofFour {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {a b x c d : X}
    (hab : a ≠ b) (hxc : x ≠ c) (hax : a ≠ x) (hac : a ≠ c) (hbx : b ≠ x) (hbc : b ≠ c)
    (hcd : c ≠ d) (had : a ≠ d) (hxd : x ≠ d) (hbd : b ≠ d)
    (h1 : T.DisplaysQuartet leaf (Quartet.ofFour a b x c hab hxc hax hac hbx hbc))
    (h2 : T.DisplaysQuartet leaf (Quartet.ofFour a x c d hax hcd hac had hxc hxd)) :
    T.DisplaysQuartet leaf (Quartet.ofFour a b c d hab hcd hac had hbc hbd) ∧
      T.DisplaysQuartet leaf (Quartet.ofFour a b x d hab hxd hax had hbx hbd) ∧
      T.DisplaysQuartet leaf (Quartet.ofFour b x c d hbx hcd hbc hbd hxc hxd) := by
  rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT] at h1 h2
  have h_abcd : Disjoint (hT.pathSubgraph (leaf a) (leaf b)).verts
      (hT.pathSubgraph (leaf c) (leaf d)).verts :=
    disjoint_pathSubgraph_semidyadic hT h1 h2
  have h_abxd : Disjoint (hT.pathSubgraph (leaf a) (leaf b)).verts
      (hT.pathSubgraph (leaf x) (leaf d)).verts :=
    (Set.disjoint_of_subset_right
      (hT.verts_pathSubgraph_subset_union (leaf x) (leaf c) (leaf d))
      (Set.disjoint_union_right.mpr ⟨h1, h_abcd⟩))
  have h_bxcd : Disjoint (hT.pathSubgraph (leaf b) (leaf x)).verts
      (hT.pathSubgraph (leaf c) (leaf d)).verts := by
    have h_bacd : Disjoint (hT.pathSubgraph (leaf b) (leaf a)).verts
        (hT.pathSubgraph (leaf c) (leaf d)).verts := by
      rwa [hT.pathSubgraph_symm (leaf b) (leaf a)]
    exact Set.disjoint_of_subset_left
      (hT.verts_pathSubgraph_subset_union (leaf b) (leaf a) (leaf x))
      (Set.disjoint_union_left.mpr ⟨h_bacd, h2⟩)
  refine ⟨?_, ?_, ?_⟩ <;>
    rwa [displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT]

/-! ### 3. Edge-Split Characterization of `DistinguishesEdge` -/

/-- Reachability after deleting a single edge `s(u, v)` of a tree `T` characterizes the two
split sides `splitSide u v` and `splitSide v u`. -/
theorem IsTree.reachable_deleteEdges_singleton_iff_mem_splitSide {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (w : V) :
    ((T.deleteEdges {s(u, v)}).Reachable u w ↔ w ∈ hT.splitSide u v) ∧
      ((T.deleteEdges {s(u, v)}).Reachable v w ↔ w ∈ hT.splitSide v u) := by
  have hnot : ¬(T.deleteEdges {s(u, v)}).Reachable u v := by
    rw [← isBridge_iff]
    exact isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hreach_side : ∀ {p q z : V}, T.Adj p q → z ∈ hT.splitSide p q →
      (T.deleteEdges {s(p, q)}).Reachable p z := fun {p q z} hpq hz ↦ by
    refine ⟨(hT.uniquePath p z).toDeleteEdges {s(p, q)} fun e he heq ↦ ?_⟩
    rw [Set.mem_singleton_iff] at heq
    have hmem : ∀ y ∈ (hT.uniquePath p z).support, y ∈ hT.splitSide p q := fun y hy ↦ by
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (show y ∈ (hT.uniquePath q z).support by
          rw [← hT.uniquePath_append_of_mem_support hz]
          exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hy))
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hy
      have h3 : T.dist z p < T.dist z q := (hT.mem_splitSide_iff_dist_lt hpq).mp hz
      rw [T.dist_comm (u := z), T.dist_comm (u := z)] at h3
      rw [hT.mem_splitSide_iff_dist_lt hpq, T.dist_comm (u := y), T.dist_comm (u := y)]
      omega
    have hq_e : q ∈ e := by rw [heq]; simp
    have hq_sup : q ∈ (hT.uniquePath p z).support :=
      Walk.fst_mem_support_of_mem_edges (hT.uniquePath p z) ((Sym2.other_spec hq_e).symm ▸ he)
    exact hT.notMem_splitSide_of_adj hpq (hmem q hq_sup)
  constructor
  · constructor
    · intro h
      by_contra hw
      rw [← Set.mem_compl_iff, hT.compl_splitSide huv] at hw
      exact hnot (h.trans (by simpa [Sym2.eq_swap] using (hreach_side huv.symm hw).symm))
    · exact hreach_side huv
  · constructor
    · intro h
      by_contra hw
      rw [← Set.mem_compl_iff, hT.compl_splitSide huv.symm] at hw
      exact hnot ((hreach_side huv hw).trans (by simpa [Sym2.eq_swap] using h.symm))
    · intro hw
      simpa [Sym2.eq_swap] using hreach_side huv.symm hw

/-- A quartet `ab | cd` distinguishes an edge `s(u, v)` of a tree `T` if `a, b` lie on the `u`-side
and `c, d` lie on the `v`-side of `s(u, v)`. -/
theorem IsTree.distinguishesEdge_ofFour_of_mem_splitSide {T : SimpleGraph V}
    (hT : T.IsTree) {leaf : X ↪ V} {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {u v : V} (huv : T.Adj u v)
    (ha : leaf a ∈ hT.splitSide u v) (hb : leaf b ∈ hT.splitSide u v)
    (hc : leaf c ∈ hT.splitSide v u) (hd : leaf d ∈ hT.splitSide v u) :
    T.DistinguishesEdge leaf (Quartet.ofFour a b c d hab hcd hac had hbc hbd) s(u, v) := by
  have hreach := hT.reachable_deleteEdges_singleton_iff_mem_splitSide huv
  have hr_left : ∀ x ∈ s(a, b), ∀ y ∈ s(a, b),
      (T.deleteEdges {s(u, v)}).Reachable (leaf x) (leaf y) := fun x hx y hy ↦ by
    have hmem : ∀ z ∈ s(a, b), (T.deleteEdges {s(u, v)}).Reachable u (leaf z) := fun z hz ↦
      (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ (hreach _).1.mpr ha)
        (fun h ↦ h ▸ (hreach _).1.mpr hb)
    exact (hmem x hx).symm.trans (hmem y hy)
  have hr_right : ∀ x ∈ s(c, d), ∀ y ∈ s(c, d),
      (T.deleteEdges {s(u, v)}).Reachable (leaf x) (leaf y) := fun x hx y hy ↦ by
    have hmem : ∀ z ∈ s(c, d), (T.deleteEdges {s(u, v)}).Reachable v (leaf z) := fun z hz ↦
      (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ (hreach _).2.mpr hc)
        (fun h ↦ h ▸ (hreach _).2.mpr hd)
    exact (hmem x hx).symm.trans (hmem y hy)
  have hsep : ∀ x ∈ s(a, b), ∀ y ∈ s(c, d),
      ¬(T.deleteEdges {s(u, v)}).Reachable (leaf x) (leaf y) := fun x hx y hy hxy ↦ by
    have hx_side : (T.deleteEdges {s(u, v)}).Reachable u (leaf x) :=
      (Sym2.mem_iff.mp hx).elim (fun h ↦ h ▸ (hreach _).1.mpr ha)
        (fun h ↦ h ▸ (hreach _).1.mpr hb)
    have hy_mem : leaf y ∈ hT.splitSide u v := (hreach _).1.mp (hx_side.trans hxy)
    have hy_side : leaf y ∈ hT.splitSide v u :=
      (Sym2.mem_iff.mp hy).elim (fun h ↦ h ▸ hc) (fun h ↦ h ▸ hd)
    exact Set.disjoint_left.mp (hT.disjoint_splitSide huv) hy_mem hy_side
  refine ⟨huv, fun p₁ p₂ hq ↦ ?_⟩
  rw [Quartet.toSym2_ofFour] at hq
  rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hr_left, hr_right, hsep⟩
  · exact ⟨hr_right, hr_left, fun x hx y hy hr ↦ hsep y hy x hx hr.symm⟩

/-- Split-side characterization of `DistinguishesEdge` for `Quartet.ofFour`. -/
theorem IsTree.distinguishesEdge_ofFour_iff_mem_splitSide {T : SimpleGraph V}
    (hT : T.IsTree) {leaf : X ↪ V} {a b c d : X}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {u v : V} (huv : T.Adj u v) :
    T.DistinguishesEdge leaf (Quartet.ofFour a b c d hab hcd hac had hbc hbd) s(u, v) ↔
      (leaf a ∈ hT.splitSide u v ∧ leaf b ∈ hT.splitSide u v ∧
          leaf c ∈ hT.splitSide v u ∧ leaf d ∈ hT.splitSide v u) ∨
        (leaf a ∈ hT.splitSide v u ∧ leaf b ∈ hT.splitSide v u ∧
          leaf c ∈ hT.splitSide u v ∧ leaf d ∈ hT.splitSide u v) := by
  constructor
  · intro hdist
    obtain ⟨h₁, h₂, h₁₂⟩ := hdist.2 s(a, b) s(c, d) (Quartet.toSym2_ofFour _ _ _ _ _ _ _ _ _ _)
    have hreach := hT.reachable_deleteEdges_singleton_iff_mem_splitSide huv
    have hab_r : (T.deleteEdges {s(u, v)}).Reachable (leaf a) (leaf b) :=
      h₁ a (Sym2.mem_mk_left _ _) b (Sym2.mem_mk_right _ _)
    have hcd_r : (T.deleteEdges {s(u, v)}).Reachable (leaf c) (leaf d) :=
      h₂ c (Sym2.mem_mk_left _ _) d (Sym2.mem_mk_right _ _)
    have hac_nr : ¬(T.deleteEdges {s(u, v)}).Reachable (leaf a) (leaf c) :=
      h₁₂ a (Sym2.mem_mk_left _ _) c (Sym2.mem_mk_left _ _)
    by_cases ha : leaf a ∈ hT.splitSide u v
    · have hb : leaf b ∈ hT.splitSide u v := (hreach _).1.mp (((hreach _).1.mpr ha).trans hab_r)
      have hc : leaf c ∈ hT.splitSide v u := by
        rw [← hT.compl_splitSide huv, Set.mem_compl_iff]
        exact fun hc' ↦ hac_nr (((hreach _).1.mpr ha).symm.trans ((hreach _).1.mpr hc'))
      have hd : leaf d ∈ hT.splitSide v u := (hreach _).2.mp (((hreach _).2.mpr hc).trans hcd_r)
      exact Or.inl ⟨ha, hb, hc, hd⟩
    · have ha' : leaf a ∈ hT.splitSide v u := by
        rwa [← hT.compl_splitSide huv, Set.mem_compl_iff]
      have hb' : leaf b ∈ hT.splitSide v u :=
        (hreach _).2.mp (((hreach _).2.mpr ha').trans hab_r)
      have hc' : leaf c ∈ hT.splitSide u v := by
        rw [← hT.compl_splitSide huv.symm, Set.mem_compl_iff]
        exact fun hc'' ↦ hac_nr (((hreach _).2.mpr ha').symm.trans ((hreach _).2.mpr hc''))
      have hd' : leaf d ∈ hT.splitSide u v :=
        (hreach _).1.mp (((hreach _).1.mpr hc').trans hcd_r)
      exact Or.inr ⟨ha', hb', hc', hd'⟩
  · rintro (⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩)
    · exact hT.distinguishesEdge_ofFour_of_mem_splitSide hab hcd hac had hbc hbd huv ha hb hc hd
    · rw [Sym2.eq_swap]
      exact hT.distinguishesEdge_ofFour_of_mem_splitSide hab hcd hac had hbc hbd huv.symm
        ha hb hc hd

/-- At a vertex `v` of degree `3` with neighbors `{u, h, w}` in a tree `T`, the three branches
`splitSide u v`, `splitSide h v`, `splitSide w v` are pairwise disjoint and partition `V \ {v}`. -/
theorem IsTree.splitSide_three_partition {T : SimpleGraph V} (hT : T.IsTree)
    {v u h w : V} (hvu : T.Adj v u) (hvh : T.Adj v h) (hvw : T.Adj v w)
    (huh : u ≠ h) (huw : u ≠ w) (hhw : h ≠ w)
    (hN : T.neighborSet v = {u, h, w}) :
    Disjoint (hT.splitSide u v) (hT.splitSide h v) ∧
      Disjoint (hT.splitSide u v) (hT.splitSide w v) ∧
      Disjoint (hT.splitSide h v) (hT.splitSide w v) ∧
      hT.splitSide v u = insert v (hT.splitSide h v ∪ hT.splitSide w v) ∧
      hT.splitSide v w = insert v (hT.splitSide u v ∪ hT.splitSide h v) := by
  have hcu : hT.IsChild v v u := ⟨hvu, hT.isAncestor_root v u⟩
  have hch : hT.IsChild v v h := ⟨hvh, hT.isAncestor_root v h⟩
  have hcw : hT.IsChild v v w := ⟨hvw, hT.isAncestor_root v w⟩
  have hdu_h : Disjoint (hT.splitSide u v) (hT.splitSide h v) :=
    hT.disjoint_sector_of_isChild_ne hcu hch huh
  have hdu_w : Disjoint (hT.splitSide u v) (hT.splitSide w v) :=
    hT.disjoint_sector_of_isChild_ne hcu hcw huw
  have hdh_w : Disjoint (hT.splitSide h v) (hT.splitSide w v) :=
    hT.disjoint_sector_of_isChild_ne hch hcw hhw
  have hchildren : hT.children v v = {u, h, w} := by
    ext z
    rw [hT.mem_children_iff, IsTree.isChild_def]
    refine ⟨fun hz ↦ by rw [← hN]; exact hz.1, fun hz ↦ ?_⟩
    have hadj : T.Adj v z := by rw [← hN] at hz; exact hz
    exact ⟨hadj, hT.isAncestor_root v z⟩
  have huniv : Set.univ =
      insert v (hT.splitSide u v ∪ (hT.splitSide h v ∪ hT.splitSide w v)) := by
    have hsec := hT.sector_eq_insert_biUnion_children v v
    rw [hT.sector_root v, hchildren] at hsec
    simpa [IsTree.splitSide_def, Set.biUnion_insert, Set.biUnion_singleton, Set.union_assoc]
      using hsec
  have hv_not_u : v ∉ hT.splitSide u v := hT.notMem_splitSide_of_adj hvu.symm
  have hv_not_w : v ∉ hT.splitSide w v := hT.notMem_splitSide_of_adj hvw.symm
  refine ⟨hdu_h, hdu_w, hdh_w, ?_, ?_⟩
  · ext z
    rw [← hT.compl_splitSide hvu.symm, Set.mem_compl_iff]
    have hz_all : z ∈ (Set.univ : Set V) := trivial
    rw [huniv] at hz_all
    simp only [Set.mem_insert_iff, Set.mem_union] at hz_all ⊢
    constructor
    · intro hzu
      rcases hz_all with rfl | h1 | h2 | h3
      · exact Or.inl rfl
      · exact (hzu h1).elim
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (rfl | h2 | h3)
      · exact hv_not_u
      · exact fun h1 ↦ Set.disjoint_left.mp hdu_h h1 h2
      · exact fun h1 ↦ Set.disjoint_left.mp hdu_w h1 h3
  · ext z
    rw [← hT.compl_splitSide hvw.symm, Set.mem_compl_iff]
    have hz_all : z ∈ (Set.univ : Set V) := trivial
    rw [huniv] at hz_all
    simp only [Set.mem_insert_iff, Set.mem_union] at hz_all ⊢
    constructor
    · intro hzw
      rcases hz_all with rfl | h1 | h2 | h3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact (hzw h3).elim
    · rintro (rfl | h1 | h2)
      · exact hv_not_w
      · exact fun h3 ↦ Set.disjoint_left.mp hdu_w h1 h3
      · exact fun h3 ↦ Set.disjoint_left.mp hdh_w h2 h3

/-- Every quartet `q` displayed by a tree `(T, leaf)` distinguishes at least one internal edge of
`T`. -/
theorem exists_distinguishesEdge_of_displaysQuartet {T : SimpleGraph V}
    (hT : T.IsTree) {leaf : X ↪ V} {q : Quartet X} (hq : T.DisplaysQuartet leaf q) :
    ∃ e ∈ T.internalEdgeSet, T.DistinguishesEdge leaf q e := by
  classical
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl⟩ := q.exists_ofFour
  have hdisj := (displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT
    hab hcd hac had hbc hbd).mp hq
  let H₁ := hT.pathSubgraph (leaf a) (leaf b)
  let H₂ := hT.pathSubgraph (leaf c) (leaf d)
  let p := hT.uniquePath (leaf a) (leaf c)
  let q_walk := p.reverse
  have ha_H₁ : leaf a ∈ H₁.verts := hT.left_mem_verts_pathSubgraph _ _
  have hc_H₁ : leaf c ∉ H₁.verts :=
    Set.disjoint_left.mp hdisj.symm (hT.left_mem_verts_pathSubgraph _ _)
  obtain ⟨v, u, hv_q, hu_q, hvu, hv_nH₁, hu_H₁⟩ :=
    walk_exists_adj_not_pred_pred q_walk (· ∈ H₁.verts) hc_H₁ ha_H₁
  have huv : T.Adj u v := hvu.symm
  have hH₁_sub : H₁.verts ⊆ hT.splitSide u v := by
    intro w hw
    by_contra hw_not
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv] at hw_not
    obtain ⟨w_walk⟩ := (hT.isSubtree_pathSubgraph (leaf a) (leaf b)).connected
      ⟨u, hu_H₁⟩ ⟨w, hw⟩
    obtain ⟨x, y, -, -, hxy, hx, hy⟩ :=
      walk_exists_adj_not_pred_pred w_walk (fun z : H₁.verts ↦ z.val ∈ hT.splitSide v u)
        (hT.notMem_splitSide_of_adj huv.symm) hw_not
    have hxy' : T.Adj x.val y.val := H₁.adj_sub hxy
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv.symm] at hx
    obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv hxy' hx hy
    exact hv_nH₁ y.property
  have hv_mem_p : v ∈ p.support := by
    simpa [q_walk] using hv_q
  have hreach_uv := hT.reachable_deleteEdges_singleton_iff_mem_splitSide huv
  have ha_side : leaf a ∈ hT.splitSide u v := hH₁_sub ha_H₁
  have hb_side : leaf b ∈ hT.splitSide u v := hH₁_sub (hT.right_mem_verts_pathSubgraph _ _)
  have hc_side : leaf c ∈ hT.splitSide v u := by
    rw [← hT.compl_splitSide huv, Set.mem_compl_iff]
    intro hc_uv
    obtain ⟨w⟩ := ((hreach_uv _).1.mpr ha_side).symm.trans ((hreach_uv _).1.mpr hc_uv)
    let w' := w.toPath
    have hp_eq : w'.val.map (Hom.ofLE (deleteEdges_le {s(u, v)})) = p :=
      hT.uniquePath_eq_of_isPath (w'.property.map Function.injective_id)
    have hv_w' : v ∈ w'.val.support := by
      simpa [← hp_eq] using hv_mem_p
    have hv_reach : (T.deleteEdges {s(u, v)}).Reachable (leaf a) v :=
      ⟨w'.val.takeUntil v hv_w'⟩
    exact hT.notMem_splitSide_of_adj huv
      ((hreach_uv _).1.mp (((hreach_uv _).1.mpr ha_side).trans hv_reach))
  have hu_nH₂ : u ∉ H₂.verts := fun hu₂ ↦ Set.disjoint_left.mp hdisj hu_H₁ hu₂
  have hH₂_sub : H₂.verts ⊆ hT.splitSide v u := by
    intro w hw
    by_contra hw_not
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv.symm] at hw_not
    obtain ⟨w_walk⟩ := (hT.isSubtree_pathSubgraph (leaf c) (leaf d)).connected
      ⟨leaf c, hT.left_mem_verts_pathSubgraph _ _⟩ ⟨w, hw⟩
    obtain ⟨x, y, -, -, hxy, hx, hy⟩ :=
      walk_exists_adj_not_pred_pred w_walk (fun z : H₂.verts ↦ z.val ∈ hT.splitSide u v)
        (fun hc_in ↦ Set.disjoint_left.mp (hT.disjoint_splitSide huv) hc_in hc_side) hw_not
    have hxy' : T.Adj x.val y.val := H₂.adj_sub hxy
    rw [← Set.mem_compl_iff, hT.compl_splitSide huv] at hx
    obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv.symm hxy' hx hy
    exact hu_nH₂ y.property
  have hd_side : leaf d ∈ hT.splitSide v u := hH₂_sub (hT.right_mem_verts_pathSubgraph _ _)
  have hdist : T.DistinguishesEdge leaf
      (Quartet.ofFour a b c d hab hcd hac had hbc hbd) s(u, v) :=
    hT.distinguishesEdge_ofFour_of_mem_splitSide hab hcd hac had hbc hbd huv
      ha_side hb_side hc_side hd_side
  exact ⟨s(u, v), hdist.mem_internalEdgeSet hT, hdist⟩

end SemidyadicAndSplits

end SimpleGraph

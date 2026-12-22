module

public import PaperLib.Combinatorics.UnrootedPhylogeny.QuartetDefinitiveness

/-!
# Linked Edge-Quartet Certificates and the Huber–Moulton–Steel Theorem

This module formalizes linked edge-quartet certificates and the Huber–Moulton–Steel
definitiveness theorem for finite binary unrooted phylogenetic `X`-trees over `SimpleGraph`:

1. **Adjacent edges (`SimpleGraph.AreAdjacentEdges`)**: distinct edges sharing a common vertex.
2. **Linked edge-quartet certificates (`SimpleGraph.IsLinkedQuartetCertificate`)**:
   collections `{q_e : e ∈ E⁰(T)}` where each `q_e` distinguishes `e` and adjacent internal edges
   `e, f` share `3` labels and exclusively distinguish `e` and `f` respectively (`q_e` does not
   distinguish `f`, and `q_f` does not distinguish `e`).
3. **Linked-system definitiveness (`SimpleGraph.IsLinkedQuartetCertificate.definesByQuartets`)**:
   every finite binary phylogenetic `X`-tree is defined among *all* finite phylogenetic `X`-trees
   by the range of any linked edge-quartet certificate (`thm:linked-definitive` repaired with the
   exclusivity condition), proved by induction on subtree size via semidyadic inference and
   `SimpleGraph.IsBinaryPhylogeneticXTree.nonempty_xTreeIso_of_forall_displaysQuartet`.
4. **Concrete 5-leaf witnesses**: a finite binary phylogenetic `Fin 5`-tree
   (`SimpleGraph.fiveLeafTree`) equipped with both a positive linked edge-quartet certificate
   witness and a negative non-exclusive witness showing why exclusivity
   (`not_distinguishes_adj`) is essential.

## Main declarations

* `SimpleGraph.AreAdjacentEdges`, `SimpleGraph.areAdjacentEdges_def`,
  `SimpleGraph.areAdjacentEdges_iff`, `SimpleGraph.AreAdjacentEdges.symm`
* `SimpleGraph.IsLinkedQuartetCertificate`, `SimpleGraph.isLinkedQuartetCertificate_def`,
  `SimpleGraph.IsLinkedQuartetCertificate.displaysQuartet_of_displaysQuartet`,
  `SimpleGraph.IsLinkedQuartetCertificate.definesByQuartets`,
  `SimpleGraph.IsLinkedQuartetCertificate.nonempty_xTreeIso`
* `SimpleGraph.fiveLeafTree`, `SimpleGraph.fiveLeafEmb`,
  `SimpleGraph.isBinaryPhylogeneticXTree_fiveLeafTree`,
  `SimpleGraph.fiveLeafGoodCert`, `SimpleGraph.isLinkedQuartetCertificate_fiveLeafGoodCert`,
  `SimpleGraph.fiveLeafBadCert`, `SimpleGraph.not_isLinkedQuartetCertificate_fiveLeafBadCert`,
  `SimpleGraph.not_definesByQuartets_range_fiveLeafBadCert`

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Adjacent Edges and Linked Edge-Quartet Certificates -/

section LinkedCertificate

variable {V X : Type*}

/-- Two edges of `T` are *adjacent* if they are distinct and share a common endpoint. -/
def AreAdjacentEdges (e f : Sym2 V) : Prop :=
  e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f

theorem areAdjacentEdges_def (e f : Sym2 V) :
    AreAdjacentEdges e f ↔ e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f := Iff.rfl

@[simp, grind =]
theorem areAdjacentEdges_iff {e f : Sym2 V} :
    AreAdjacentEdges e f ↔ e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f := Iff.rfl

theorem AreAdjacentEdges.symm {e f : Sym2 V} (h : AreAdjacentEdges e f) :
    AreAdjacentEdges f e :=
  ⟨h.1.symm, let ⟨v, hve, hvf⟩ := h.2; ⟨v, hvf, hve⟩⟩

/-- A *linked edge-quartet certificate* on `(T, leaf)` assigns a quartet `q e` to every internal
edge `e ∈ T.internalEdgeSet` such that:
1. `q e` distinguishes `e` in `(T, leaf)`;
2. whenever `e` and `f` are adjacent internal edges, `q e` and `q f` share `3` labels and
   exclusively distinguish `e` and `f` respectively (`q e` does not distinguish `f`, and `q f`
   does not distinguish `e`). -/
structure IsLinkedQuartetCertificate [DecidableEq X] (T : SimpleGraph V) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) : Prop where
  /-- Each assigned quartet distinguishes its corresponding internal edge. -/
  distinguishes (e : T.internalEdgeSet) : T.DistinguishesEdge leaf (q e) e.val
  /-- Adjacent internal edges share exactly `3` labels. -/
  card_inter_labels {e f : T.internalEdgeSet} (hadj : AreAdjacentEdges e.val f.val) :
    ((q e).labels ∩ (q f).labels).card = 3
  /-- Quartet `q e` does not distinguish an adjacent internal edge `f`. -/
  not_distinguishes_adj {e f : T.internalEdgeSet} (hadj : AreAdjacentEdges e.val f.val) :
    ¬T.DistinguishesEdge leaf (q e) f.val

theorem isLinkedQuartetCertificate_def [DecidableEq X] (T : SimpleGraph V) (leaf : X ↪ V)
    (q : T.internalEdgeSet → Quartet X) :
    T.IsLinkedQuartetCertificate leaf q ↔
      (∀ e : T.internalEdgeSet, T.DistinguishesEdge leaf (q e) e.val) ∧
        (∀ {e f : T.internalEdgeSet}, AreAdjacentEdges e.val f.val →
          ((q e).labels ∩ (q f).labels).card = 3) ∧
        (∀ {e f : T.internalEdgeSet}, AreAdjacentEdges e.val f.val →
          ¬T.DistinguishesEdge leaf (q e) f.val) :=
  ⟨fun h ↦ ⟨h.distinguishes, @h.card_inter_labels, @h.not_distinguishes_adj⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private theorem IsTree.exists_ordered_ofFour_of_distinguishesEdge {T : SimpleGraph V}
    (hT : T.IsTree) {leaf : X ↪ V} {q : Quartet X} {u v : V} (huv : T.Adj u v)
    (hdist : T.DistinguishesEdge leaf q s(u, v)) :
    ∃ (a₁ a₂ b₁ b₂ : X) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
      (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂),
      q = Quartet.ofFour a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 ∧
      leaf a₁ ∈ hT.splitSide u v ∧ leaf a₂ ∈ hT.splitSide u v ∧
      leaf b₁ ∈ hT.splitSide v u ∧ leaf b₂ ∈ hT.splitSide v u := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl⟩ := q.exists_ofFour
  rcases (hT.distinguishesEdge_ofFour_iff_mem_splitSide
      hab hcd hac had hbc hbd huv).mp hdist with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · exact ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl, ha, hb, hc, hd⟩
  · exact ⟨c, d, a, b, hcd, hab, hac.symm, hbc.symm, had.symm, hbd.symm,
      Quartet.ofFour_symm _ _ _ _ _ _ _ _ _ _, hc, hd, ha, hb⟩

private theorem IsLinkedQuartetCertificate.adjacent_witness_structure [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q)
    {u v w h : V} (huv : T.Adj u v) (hvw : T.Adj v w) (hvh : T.Adj v h)
    (huw : u ≠ w) (huh : u ≠ h) (hhw : h ≠ w)
    (hNv : T.neighborSet v = {u, h, w})
    (he : s(u, v) ∈ T.internalEdgeSet) (hf : s(v, w) ∈ T.internalEdgeSet) :
    ∃ (a₁ a₂ x c₁ c₂ : X)
      (ha : a₁ ≠ a₂) (hxc₁ : x ≠ c₁) (hax₁ : a₁ ≠ x) (hac₁₁ : a₁ ≠ c₁)
      (hax₂ : a₂ ≠ x) (hac₂₁ : a₂ ≠ c₁)
      (hc : c₁ ≠ c₂) (hac₁₂ : a₁ ≠ c₂) (hxc₂ : x ≠ c₂) (_hac₂₂ : a₂ ≠ c₂),
      leaf a₁ ∈ hT.isTree.splitSide u v ∧ leaf a₂ ∈ hT.isTree.splitSide u v ∧
      leaf x ∈ hT.isTree.splitSide h v ∧
      leaf c₁ ∈ hT.isTree.splitSide w v ∧ leaf c₂ ∈ hT.isTree.splitSide w v ∧
      q ⟨s(u, v), he⟩ = Quartet.ofFour a₁ a₂ x c₁ ha hxc₁ hax₁ hac₁₁ hax₂ hac₂₁ ∧
      q ⟨s(v, w), hf⟩ = Quartet.ofFour a₁ x c₁ c₂ hax₁ hc hac₁₁ hac₁₂ hxc₁ hxc₂ := by
  classical
  have htree := hT.isTree
  have he_ne_f : s(u, v) ≠ s(v, w) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv.ne h1
    · exact huw h1
  let e_sub : T.internalEdgeSet := ⟨s(u, v), he⟩
  let f_sub : T.internalEdgeSet := ⟨s(v, w), hf⟩
  have hadj_ef : AreAdjacentEdges e_sub.val f_sub.val :=
    ⟨he_ne_f, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v w⟩
  obtain ⟨hdu_h, hdu_w, hdh_w, hsplit_vu, hsplit_vw⟩ :=
    htree.splitSide_three_partition huv.symm hvh hvw huh huw hhw hNv
  have hv_not_leaf : ∀ z : X, leaf z ≠ v := fun z hz ↦
    he.2 v (Sym2.mem_mk_right u v) (hz ▸ hT.isTerminalVertex_leaf z)
  obtain ⟨p₁, p₂, r₁, r₂, hp, hr, hpr11, hpr12, hpr21, hpr22, hqe_eq,
      hp₁_u, hp₂_u, hr₁_vu, hr₂_vu⟩ :=
    htree.exists_ordered_ofFour_of_distinguishesEdge huv (hq.distinguishes e_sub)
  obtain ⟨s₁, s₂, c₁', c₂', hs, hc', hsc11, hsc12, hsc21, hsc22, hqf_eq,
      hs₁_vw, hs₂_vw, hc₁'_w, hc₂'_w⟩ :=
    htree.exists_ordered_ofFour_of_distinguishesEdge hvw (hq.distinguishes f_sub)
  have hmem_vu : ∀ {z : X}, leaf z ∈ htree.splitSide v u →
      leaf z ∈ htree.splitSide h v ∨ leaf z ∈ htree.splitSide w v := fun {z} hz ↦ by
    rw [hsplit_vu, Set.mem_insert_iff] at hz
    exact hz.resolve_left (hv_not_leaf z)
  have hmem_vw : ∀ {z : X}, leaf z ∈ htree.splitSide v w →
      leaf z ∈ htree.splitSide u v ∨ leaf z ∈ htree.splitSide h v := fun {z} hz ↦ by
    rw [hsplit_vw, Set.mem_insert_iff] at hz
    exact hz.resolve_left (hv_not_leaf z)
  have hr_not_both_w : ¬(leaf r₁ ∈ htree.splitSide w v ∧ leaf r₂ ∈ htree.splitSide w v) := by
    rintro ⟨hr₁w, hr₂w⟩
    have hp_sub : htree.splitSide u v ⊆ htree.splitSide v w := fun z hz ↦ by
      rw [hsplit_vw]; exact Set.mem_insert_of_mem v (Or.inl hz)
    have hdist_f : T.DistinguishesEdge leaf (q e_sub) f_sub.val := by
      rw [hqe_eq]
      exact htree.distinguishesEdge_ofFour_of_mem_splitSide hp hr hpr11 hpr12 hpr21 hpr22 hvw
        (hp_sub hp₁_u) (hp_sub hp₂_u) hr₁w hr₂w
    exact hq.not_distinguishes_adj hadj_ef hdist_f
  have hs_not_both_u : ¬(leaf s₁ ∈ htree.splitSide u v ∧ leaf s₂ ∈ htree.splitSide u v) := by
    rintro ⟨hs₁u, hs₂u⟩
    have hc_sub : htree.splitSide w v ⊆ htree.splitSide v u := fun z hz ↦ by
      rw [hsplit_vu]; exact Set.mem_insert_of_mem v (Or.inr hz)
    have hdist_e : T.DistinguishesEdge leaf (q f_sub) e_sub.val := by
      rw [hqf_eq]
      exact htree.distinguishesEdge_ofFour_of_mem_splitSide hs hc' hsc11 hsc12 hsc21 hsc22 huv
        hs₁u hs₂u (hc_sub hc₁'_w) (hc_sub hc₂'_w)
    exact hq.not_distinguishes_adj hadj_ef.symm hdist_e
  have hcard_inter : ((q e_sub).labels ∩ (q f_sub).labels).card = 3 :=
    hq.card_inter_labels hadj_ef
  let Le := (q e_sub).labels
  let Lf := (q f_sub).labels
  have hLe : Le = {p₁, p₂, r₁, r₂} := by dsimp [Le]; rw [hqe_eq, Quartet.labels_ofFour]
  have hLf : Lf = {s₁, s₂, c₁', c₂'} := by dsimp [Lf]; rw [hqf_eq, Quartet.labels_ofFour]
  have hLe_u : Le.filter (fun z ↦ leaf z ∈ htree.splitSide u v) = {p₁, p₂} := by
    ext z; rw [Finset.mem_filter, hLe]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide huv) hz hr₁_vu).elim
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide huv) hz hr₂_vu).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hp₁_u⟩
      · exact ⟨Or.inr (Or.inl rfl), hp₂_u⟩
  have hLf_w : Lf.filter (fun z ↦ leaf z ∈ htree.splitSide w v) = {c₁', c₂'} := by
    ext z; rw [Finset.mem_filter, hLf]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hz⟩
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide hvw) hs₁_vw hz).elim
      · exact (Set.disjoint_left.mp (htree.disjoint_splitSide hvw) hs₂_vw hz).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hc₁'_w⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hc₂'_w⟩
  have hex_r_h : (r₁ ∈ Le ∧ leaf r₁ ∈ htree.splitSide h v) ∨
      (r₂ ∈ Le ∧ leaf r₂ ∈ htree.splitSide h v) := by
    rcases hmem_vu hr₁_vu with h1 | h1
    · exact Or.inl ⟨by rw [hLe]; simp, h1⟩
    · rcases hmem_vu hr₂_vu with h2 | h2
      · exact Or.inr ⟨by rw [hLe]; simp, h2⟩
      · exact (hr_not_both_w ⟨h1, h2⟩).elim
  have hex_s_h : (s₁ ∈ Lf ∧ leaf s₁ ∈ htree.splitSide h v) ∨
      (s₂ ∈ Lf ∧ leaf s₂ ∈ htree.splitSide h v) := by
    rcases hmem_vw hs₁_vw with h1 | h1
    · rcases hmem_vw hs₂_vw with h2 | h2
      · exact (hs_not_both_u ⟨h1, h2⟩).elim
      · exact Or.inr ⟨by rw [hLf]; simp, h2⟩
    · exact Or.inl ⟨by rw [hLf]; simp, h1⟩
  have hLf_u_le : (Lf.filter (fun z ↦ leaf z ∈ htree.splitSide u v)).card ≤ 1 := by
    have hsub : Lf.filter (fun z ↦ leaf z ∈ htree.splitSide u v) ⊆ {s₁, s₂} := fun z hz ↦ by
      rw [Finset.mem_filter, hLf] at hz
      rcases hz with ⟨ hzL, hzu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzL ⊢
      rcases hzL with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp hdu_w hzu hc₁'_w).elim
      · exact (Set.disjoint_left.mp hdu_w hzu hc₂'_w).elim
    by_contra hgt
    have h2 : 2 ≤ (Lf.filter (fun z ↦ leaf z ∈ htree.splitSide u v)).card := by omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hs]; exact h2)
    have hs₁_in : s₁ ∈ Lf.filter (fun z ↦ leaf z ∈ htree.splitSide u v) := by rw [heq]; simp
    have hs₂_in : s₂ ∈ Lf.filter (fun z ↦ leaf z ∈ htree.splitSide u v) := by rw [heq]; simp
    exact hs_not_both_u ⟨(Finset.mem_filter.mp hs₁_in).2, (Finset.mem_filter.mp hs₂_in).2⟩
  have hLe_w_le : (Le.filter (fun z ↦ leaf z ∈ htree.splitSide w v)).card ≤ 1 := by
    have hsub : Le.filter (fun z ↦ leaf z ∈ htree.splitSide w v) ⊆ {r₁, r₂} := fun z hz ↦ by
      rw [Finset.mem_filter, hLe] at hz
      rcases hz with ⟨hzL, hzw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzL ⊢
      rcases hzL with rfl | rfl | rfl | rfl
      · exact (Set.disjoint_left.mp hdu_w hp₁_u hzw).elim
      · exact (Set.disjoint_left.mp hdu_w hp₂_u hzw).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_contra hgt
    have h2 : 2 ≤ (Le.filter (fun z ↦ leaf z ∈ htree.splitSide w v)).card := by omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hr]; exact h2)
    have hr₁_in : r₁ ∈ Le.filter (fun z ↦ leaf z ∈ htree.splitSide w v) := by rw [heq]; simp
    have hr₂_in : r₂ ∈ Le.filter (fun z ↦ leaf z ∈ htree.splitSide w v) := by rw [heq]; simp
    exact hr_not_both_w ⟨(Finset.mem_filter.mp hr₁_in).2, (Finset.mem_filter.mp hr₂_in).2⟩
  let I := Le ∩ Lf
  have hI_part : ∀ z ∈ I, leaf z ∈ htree.splitSide u v ∨ leaf z ∈ htree.splitSide h v ∨
      leaf z ∈ htree.splitSide w v := fun z hz ↦ by
    have hzLe : z ∈ Le := (Finset.mem_inter.mp hz).1
    rw [hLe] at hzLe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzLe
    rcases hzLe with rfl | rfl | rfl | rfl
    · exact Or.inl hp₁_u
    · exact Or.inl hp₂_u
    · exact Or.inr (hmem_vu hr₁_vu)
    · exact Or.inr (hmem_vu hr₂_vu)
  let Iu := I.filter (fun z ↦ leaf z ∈ htree.splitSide u v)
  let Ih := I.filter (fun z ↦ leaf z ∈ htree.splitSide h v)
  let Iw := I.filter (fun z ↦ leaf z ∈ htree.splitSide w v)
  have hI_union : I = Iu ∪ (Ih ∪ Iw) := by
    ext z
    simp only [Iu, Ih, Iw, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hz ↦ (hI_part z hz).elim (fun h ↦ Or.inl ⟨hz, h⟩)
      (fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl ⟨hz, h'⟩)) (fun h' ↦ Or.inr (Or.inr ⟨hz, h'⟩))),
      by rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz⟩
  have hIu_le : Iu.card ≤ 1 :=
    (Finset.card_le_card (fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)).trans hLf_u_le
  have hIw_le : Iw.card ≤ 1 :=
    (Finset.card_le_card (fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨(Finset.mem_inter.mp hz.1).1, hz.2⟩)).trans hLe_w_le
  have hIh_le : Ih.card ≤ 1 := by
    have hLe_h_sub : Le.filter (fun z ↦ leaf z ∈ htree.splitSide h v) ⊆ {r₁, r₂} := fun z hz ↦ by
      rw [Finset.mem_filter, hLe] at hz
      rcases hz with ⟨hzL, hzh⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzL ⊢
      rcases hzL with rfl | rfl | rfl | rfl
      · exact (Set.disjoint_left.mp hdu_h hp₁_u hzh).elim
      · exact (Set.disjoint_left.mp hdu_h hp₂_u hzh).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hLf_h_sub : Lf.filter (fun z ↦ leaf z ∈ htree.splitSide h v) ⊆ {s₁, s₂} := fun z hz ↦ by
      rw [Finset.mem_filter, hLf] at hz
      rcases hz with ⟨hzL, hzh⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzL ⊢
      rcases hzL with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp hdh_w hzh hc₁'_w).elim
      · exact (Set.disjoint_left.mp hdh_w hzh hc₂'_w).elim
    by_contra hgt
    have h2 : 2 ≤ Ih.card := by omega
    have hsub_e : Ih ⊆ Le.filter (fun z ↦ leaf z ∈ htree.splitSide h v) := fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢; exact ⟨(Finset.mem_inter.mp hz.1).1, hz.2⟩
    have hsub_f : Ih ⊆ Lf.filter (fun z ↦ leaf z ∈ htree.splitSide h v) := fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢; exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩
    have heq_r : Ih = {r₁, r₂} := Finset.eq_of_subset_of_card_le (hsub_e.trans hLe_h_sub)
      (by rw [Finset.card_pair hr]; exact h2)
    have heq_s : Ih = {s₁, s₂} := Finset.eq_of_subset_of_card_le (hsub_f.trans hLf_h_sub)
      (by rw [Finset.card_pair hs]; exact h2)
    have hIu0 : Iu = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hzu := (Finset.mem_filter.mp hz).2
      have hzLf := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).2
      rw [hLf] at hzLf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzLf
      rcases hzLf with hzs | hzs | hzs | hzs
      · have hs₁h : s₁ ∈ Ih := by rw [heq_s]; simp
        exact Set.disjoint_left.mp hdu_h (hzs ▸ hzu) (Finset.mem_filter.mp hs₁h).2
      · have hs₂h : s₂ ∈ Ih := by rw [heq_s]; simp
        exact Set.disjoint_left.mp hdu_h (hzs ▸ hzu) (Finset.mem_filter.mp hs₂h).2
      · exact Set.disjoint_left.mp hdu_w (hzs ▸ hzu) hc₁'_w
      · exact Set.disjoint_left.mp hdu_w (hzs ▸ hzu) hc₂'_w
    have hIw0 : Iw = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hzw := (Finset.mem_filter.mp hz).2
      have hzLe := (Finset.mem_inter.mp (Finset.mem_filter.mp hz).1).1
      rw [hLe] at hzLe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzLe
      rcases hzLe with hzr | hzr | hzr | hzr
      · exact Set.disjoint_left.mp hdu_w hp₁_u (hzr ▸ hzw)
      · exact Set.disjoint_left.mp hdu_w hp₂_u (hzr ▸ hzw)
      · have hr₁h : r₁ ∈ Ih := by rw [heq_r]; simp
        exact Set.disjoint_left.mp hdh_w (Finset.mem_filter.mp hr₁h).2 (hzr ▸ hzw)
      · have hr₂h : r₂ ∈ Ih := by rw [heq_r]; simp
        exact Set.disjoint_left.mp hdh_w (Finset.mem_filter.mp hr₂h).2 (hzr ▸ hzw)
    have hI2 : I.card = 2 := by
      rw [hI_union, hIu0, hIw0, Finset.empty_union, Finset.union_empty, heq_r,
        Finset.card_pair hr]
    have hI3 : I.card = 3 := hcard_inter
    omega
  have hI3 : I.card = 3 := hcard_inter
  have hsum_le : I.card ≤ Iu.card + Ih.card + Iw.card := by
    have h1 := Finset.card_union_le Iu (Ih ∪ Iw)
    have h2 := Finset.card_union_le Ih Iw
    rw [← hI_union] at h1
    omega
  have hIu1 : Iu.card = 1 := by omega
  have hIh1 : Ih.card = 1 := by omega
  have hIw1 : Iw.card = 1 := by omega
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hIu1
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hIh1
  obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hIw1
  have ha₁_mem : a₁ ∈ Iu := by rw [ha₁_eq]; simp
  have hx_mem : x ∈ Ih := by rw [hx_eq]; simp
  have hc₁_mem : c₁ ∈ Iw := by rw [hc₁_eq]; simp
  have ha₁_u : leaf a₁ ∈ htree.splitSide u v := (Finset.mem_filter.mp ha₁_mem).2
  have hx_h : leaf x ∈ htree.splitSide h v := (Finset.mem_filter.mp hx_mem).2
  have hc₁_w : leaf c₁ ∈ htree.splitSide w v := (Finset.mem_filter.mp hc₁_mem).2
  have ha₁_I : a₁ ∈ I := (Finset.mem_filter.mp ha₁_mem).1
  have hx_I : x ∈ I := (Finset.mem_filter.mp hx_mem).1
  have hc₁_I : c₁ ∈ I := (Finset.mem_filter.mp hc₁_mem).1
  have ha₁_p : a₁ ∈ ({p₁, p₂} : Finset X) := by
    rw [← hLe_u, Finset.mem_filter]; exact ⟨(Finset.mem_inter.mp ha₁_I).1, ha₁_u⟩
  have hc₁_c : c₁ ∈ ({c₁', c₂'} : Finset X) := by
    rw [← hLf_w, Finset.mem_filter]; exact ⟨(Finset.mem_inter.mp hc₁_I).2, hc₁_w⟩
  have hx_r : x ∈ ({r₁, r₂} : Finset X) := by
    have hxLe := (Finset.mem_inter.mp hx_I).1
    rw [hLe] at hxLe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxLe ⊢
    rcases hxLe with rfl | rfl | rfl | rfl
    · exact (Set.disjoint_left.mp hdu_h hp₁_u hx_h).elim
    · exact (Set.disjoint_left.mp hdu_h hp₂_u hx_h).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hc₁_r : c₁ ∈ ({r₁, r₂} : Finset X) := by
    have hc₁Le := (Finset.mem_inter.mp hc₁_I).1
    rw [hLe] at hc₁Le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁Le ⊢
    rcases hc₁Le with rfl | rfl | rfl | rfl
    · exact (Set.disjoint_left.mp hdu_w hp₁_u hc₁_w).elim
    · exact (Set.disjoint_left.mp hdu_w hp₂_u hc₁_w).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha₁_s : a₁ ∈ ({s₁, s₂} : Finset X) := by
    have ha₁Lf := (Finset.mem_inter.mp ha₁_I).2
    rw [hLf] at ha₁Lf
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁Lf ⊢
    rcases ha₁Lf with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (Set.disjoint_left.mp hdu_w ha₁_u hc₁'_w).elim
    · exact (Set.disjoint_left.mp hdu_w ha₁_u hc₂'_w).elim
  have hx_s : x ∈ ({s₁, s₂} : Finset X) := by
    have hxLf := (Finset.mem_inter.mp hx_I).2
    rw [hLf] at hxLf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxLf ⊢
    rcases hxLf with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (Set.disjoint_left.mp hdh_w hx_h hc₁'_w).elim
    · exact (Set.disjoint_left.mp hdh_w hx_h hc₂'_w).elim
  have hax₁ : a₁ ≠ x := fun h ↦ Set.disjoint_left.mp hdu_h ha₁_u (h ▸ hx_h)
  have hxc₁ : x ≠ c₁ := fun h ↦ Set.disjoint_left.mp hdh_w hx_h (h ▸ hc₁_w)
  have hac₁₁ : a₁ ≠ c₁ := fun h ↦ Set.disjoint_left.mp hdu_w ha₁_u (h ▸ hc₁_w)
  obtain ⟨a₂, ha₂_p, ha : a₁ ≠ a₂, hp_pair⟩ :
      ∃ a₂ ∈ ({p₁, p₂} : Finset X), a₁ ≠ a₂ ∧ ({p₁, p₂} : Finset X) = {a₁, a₂} := by
    rcases Finset.mem_insert.mp ha₁_p with rfl | h1
    · exact ⟨p₂, by simp, hp, rfl⟩
    · rw [Finset.mem_singleton] at h1; subst h1
      exact ⟨p₁, by simp, hp.symm, Finset.pair_comm _ _⟩
  obtain ⟨c₂, hc₂_c, hc : c₁ ≠ c₂, hc_pair⟩ :
      ∃ c₂ ∈ ({c₁', c₂'} : Finset X), c₁ ≠ c₂ ∧ ({c₁', c₂'} : Finset X) = {c₁, c₂} := by
    rcases Finset.mem_insert.mp hc₁_c with rfl | h1
    · exact ⟨c₂', by simp, hc', rfl⟩
    · rw [Finset.mem_singleton] at h1; subst h1
      exact ⟨c₁', by simp, hc'.symm, Finset.pair_comm _ _⟩
  have hr_pair : ({r₁, r₂} : Finset X) = {x, c₁} :=
    (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | h1
        · exact hx_r
        · rw [Finset.mem_singleton] at h1; exact h1 ▸ hc₁_r)
      (by rw [Finset.card_pair hr, Finset.card_pair hxc₁])).symm
  have hs_pair : ({s₁, s₂} : Finset X) = {a₁, x} :=
    (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | h1
        · exact ha₁_s
        · rw [Finset.mem_singleton] at h1; exact h1 ▸ hx_s)
      (by rw [Finset.card_pair hs, Finset.card_pair hax₁])).symm
  have ha₂_u : leaf a₂ ∈ htree.splitSide u v := by
    rcases Finset.mem_insert.mp ha₂_p with rfl | h1
    · exact hp₁_u
    · rw [Finset.mem_singleton] at h1; exact h1 ▸ hp₂_u
  have hc₂_w : leaf c₂ ∈ htree.splitSide w v := by
    rcases Finset.mem_insert.mp hc₂_c with rfl | h1
    · exact hc₁'_w
    · rw [Finset.mem_singleton] at h1; exact h1 ▸ hc₂'_w
  have hax₂ : a₂ ≠ x := fun h ↦ Set.disjoint_left.mp hdu_h ha₂_u (h ▸ hx_h)
  have hac₂₁ : a₂ ≠ c₁ := fun h ↦ Set.disjoint_left.mp hdu_w ha₂_u (h ▸ hc₁_w)
  have hac₁₂ : a₁ ≠ c₂ := fun h ↦ Set.disjoint_left.mp hdu_w ha₁_u (h ▸ hc₂_w)
  have hxc₂ : x ≠ c₂ := fun h ↦ Set.disjoint_left.mp hdh_w hx_h (h ▸ hc₂_w)
  have hac₂₂ : a₂ ≠ c₂ := fun h ↦ Set.disjoint_left.mp hdu_w ha₂_u (h ▸ hc₂_w)
  have hsym2_eq : ∀ {x₁ x₂ y₁ y₂ : X}, ({x₁, x₂} : Finset X) = {y₁, y₂} →
      s(x₁, x₂) = s(y₁, y₂) := fun {x₁ x₂ y₁ y₂} hfin ↦ by
    have hm1 : x₁ ∈ ({y₁, y₂} : Finset X) := by rw [← hfin]; simp
    have hm2 : x₂ ∈ ({y₁, y₂} : Finset X) := by rw [← hfin]; simp
    have hn1 : y₁ ∈ ({x₁, x₂} : Finset X) := by rw [hfin]; simp
    have hn2 : y₂ ∈ ({x₁, x₂} : Finset X) := by rw [hfin]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;> simp_all [Sym2.eq_swap]
  refine ⟨a₁, a₂, x, c₁, c₂, ha, hxc₁, hax₁, hac₁₁, hax₂, hac₂₁, hc, hac₁₂, hxc₂, hac₂₂,
    ha₁_u, ha₂_u, hx_h, hc₁_w, hc₂_w, ?_, ?_⟩
  · ext1
    rw [hqe_eq, Quartet.toSym2_ofFour, Quartet.toSym2_ofFour, hsym2_eq hp_pair, hsym2_eq hr_pair]
  · ext1
    rw [hqf_eq, Quartet.toSym2_ofFour, Quartet.toSym2_ofFour, hsym2_eq hs_pair, hsym2_eq hc_pair]

private theorem IsBinaryPhylogeneticXTree.mem_internalEdgeSet_of_two_leaves_in_splitSide
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {u w : V} (hu_nt : ¬T.IsTerminalVertex u) (huw : T.Adj u w)
    {x₁ x₂ : X} (hx : x₁ ≠ x₂)
    (hx₁ : leaf x₁ ∈ hT.isTree.splitSide w u) (hx₂ : leaf x₂ ∈ hT.isTree.splitSide w u) :
    s(u, w) ∈ T.internalEdgeSet := by
  refine (mem_internalEdgeSet_iff).mpr ⟨huw, fun t ht ↦ ?_⟩
  rcases Sym2.mem_iff.mp ht with rfl | rfl
  · exact hu_nt
  · intro hterm
    obtain ⟨x₀, rfl⟩ := (hT.isTerminalVertex_iff_mem_range t).mp hterm
    have hsub_single : hT.isTree.splitSide (leaf x₀) u = {leaf x₀} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hT.isTree.self_mem_splitSide _ _⟩
      by_contra hne_zx
      obtain ⟨c, ⟨hc_ch, _⟩, -⟩ :=
        (hT.isTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hz, hne_zx⟩
      obtain ⟨_, -, huniq⟩ := hterm
      exact hc_ch.ne_root ((huniq c hc_ch.adj).trans (huniq u huw.symm).symm)
    have h1 : leaf x₁ = leaf x₀ := by simpa [hsub_single] using hx₁
    have h2 : leaf x₂ = leaf x₀ := by simpa [hsub_single] using hx₂
    exact hx (leaf.injective (h1.trans h2.symm))

private theorem IsLinkedQuartetCertificate.displaysQuartet_left_side [Finite V] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q)
    {V' : Type*} {T' : SimpleGraph V'} {leaf' : X ↪ V'} (hT' : T'.IsTree)
    (hQ' : ∀ e : T.internalEdgeSet, T'.DisplaysQuartet leaf' (q e)) :
    ∀ n : ℕ, ∀ {u v : V}, T.Adj u v → ∀ (he : s(u, v) ∈ T.internalEdgeSet),
      (hT.isTree.splitSide u v).ncard = n →
      ∀ {a₁ a₂ b₁ b₂ : X} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
        (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂),
        q ⟨s(u, v), he⟩ = Quartet.ofFour a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 →
        leaf a₁ ∈ hT.isTree.splitSide u v → leaf a₂ ∈ hT.isTree.splitSide u v →
        leaf b₁ ∈ hT.isTree.splitSide v u → leaf b₂ ∈ hT.isTree.splitSide v u →
        ∀ {y₁ y₂ : X} (hy : y₁ ≠ y₂), leaf y₁ ∈ hT.isTree.splitSide u v →
          leaf y₂ ∈ hT.isTree.splitSide u v →
          ∀ (hy11 : y₁ ≠ b₁) (hy12 : y₁ ≠ b₂) (hy21 : y₂ ≠ b₁) (hy22 : y₂ ≠ b₂),
          T'.DisplaysQuartet leaf' (Quartet.ofFour y₁ y₂ b₁ b₂ hy hb hy11 hy12 hy21 hy22) := by
  classical
  have htree := hT.isTree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv he hncard a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22 hqe ha₁_u ha₂_u hb₁_v hb₂_v
    have hu_nt : ¬T.IsTerminalVertex u := he.2 u (Sym2.mem_mk_left u v)
    have hdu : (T.neighborSet u).ncard = 3 := hT.ncard_neighborSet_eq_three_of_not_terminal u hu_nt
    have hfinu : (T.neighborSet u).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hdiffu : (T.neighborSet u \ {v}).ncard = 2 := by
      have := Set.ncard_sdiff_singleton_add_one (a := v) (s := T.neighborSet u) huv hfinu
      omega
    obtain ⟨w₁, w₂, hw₁₂, hsetu⟩ := Set.ncard_eq_two.mp hdiffu
    have hw₁_m : w₁ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
    have hw₂_m : w₂ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
    have huw₁ : T.Adj u w₁ := hw₁_m.1
    have huw₂ : T.Adj u w₂ := hw₂_m.1
    have hw₁v : w₁ ≠ v := hw₁_m.2
    have hw₂v : w₂ ≠ v := hw₂_m.2
    have hNu : T.neighborSet u = {v, w₁, w₂} := by
      rw [← Set.insert_sdiff_self_of_mem (a := v) (s := T.neighborSet u) huv, hsetu]
    have hNu_swap : T.neighborSet u = {v, w₂, w₁} := by
      rw [hNu]; ext t; simp [or_comm]
    obtain ⟨_, _, _, hsplit_uv, _⟩ :=
      htree.splitSide_three_partition huv huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂ hNu
    have hu_not_leaf : ∀ z : X, leaf z ≠ u := fun z hz ↦
      hu_nt (hz ▸ hT.isTerminalVertex_leaf z)
    have hmem_uv : ∀ {z : X}, leaf z ∈ htree.splitSide u v →
        leaf z ∈ htree.splitSide w₁ u ∨ leaf z ∈ htree.splitSide w₂ u := fun {z} hz ↦ by
      rw [hsplit_uv, Set.mem_insert_iff] at hz
      exact hz.resolve_left (hu_not_leaf z)
    have hnot_both_a : ∀ {w : V} (huw : T.Adj u w) (hwv : w ≠ v),
        ¬(leaf a₁ ∈ htree.splitSide w u ∧ leaf a₂ ∈ htree.splitSide w u) := by
      intro w huw hwv ⟨ha₁w, ha₂w⟩
      have hfuw := hT.mem_internalEdgeSet_of_two_leaves_in_splitSide hu_nt huw ha ha₁w ha₂w
      have hadj_ef : AreAdjacentEdges (⟨s(u, v), he⟩ : T.internalEdgeSet).val
          (⟨s(u, w), hfuw⟩ : T.internalEdgeSet).val := by
        refine ⟨fun heq ↦ ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2.symm
        · exact huw.ne h1
      have hb_sub : htree.splitSide v u ⊆ htree.splitSide u w := fun t ht ↦ by
        have hmem_w : w ∈ ({v, w₁, w₂} : Set V) := hNu ▸ huw
        rcases hmem_w with rfl | rfl | rfl
        · exact (hwv rfl).elim
        · have hp := (htree.splitSide_three_partition huv huw₂ huw₁ hw₂v.symm hw₁v.symm
            hw₁₂.symm hNu_swap).2.2.2.2
          rw [hp]; exact Set.mem_insert_of_mem u (Or.inl ht)
        · have hp := (htree.splitSide_three_partition huv huw₁ huw₂ hw₁v.symm hw₂v.symm
            hw₁₂ hNu).2.2.2.2
          rw [hp]; exact Set.mem_insert_of_mem u (Or.inl ht)
      have hdist_w : T.DistinguishesEdge leaf (q ⟨s(u, v), he⟩) s(u, w) := by
        rw [hqe, Sym2.eq_swap]
        exact htree.distinguishesEdge_ofFour_of_mem_splitSide ha hb h11 h12 h21 h22
          huw.symm ha₁w ha₂w (hb_sub hb₁_v) (hb_sub hb₂_v)
      exact hq.not_distinguishes_adj hadj_ef hdist_w
    have hbranch_disp : ∀ {w h : V} (huw : T.Adj u w) (huh : T.Adj u h)
        (hvw : v ≠ w) (hvh : v ≠ h) (hhw : h ≠ w) (hNu' : T.neighborSet u = {v, h, w})
        {y₁ y₂ : X} (hy : y₁ ≠ y₂)
        (hy₁ : leaf y₁ ∈ htree.splitSide w u) (hy₂ : leaf y₂ ∈ htree.splitSide w u)
        (hy11 : y₁ ≠ b₁) (hy12 : y₁ ≠ b₂) (hy21 : y₂ ≠ b₁) (hy22 : y₂ ≠ b₂),
        T'.DisplaysQuartet leaf' (Quartet.ofFour y₁ y₂ b₁ b₂ hy hb hy11 hy12 hy21 hy22) := by
      intro w h huw huh hvw hvh hhw hNu' y₁ y₂ hy hy₁ hy₂ hy11 hy12 hy21 hy22
      have hfw := hT.mem_internalEdgeSet_of_two_leaves_in_splitSide hu_nt huw hy hy₁ hy₂
      have hf_swap : s(w, u) ∈ T.internalEdgeSet := by rwa [Sym2.eq_swap]
      have hlt_ncard : (htree.splitSide w u).ncard < n := by
        rw [← hncard]
        refine Set.ncard_lt_ncard ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩ (Set.toFinite _)
        · rw [hsplit_uv]
          have hmem : w ∈ ({v, w₁, w₂} : Set V) := hNu ▸ huw
          rcases hmem with rfl | rfl | rfl
          · exact (hvw rfl).elim
          · exact Set.mem_insert_of_mem u (Or.inl hz)
          · exact Set.mem_insert_of_mem u (Or.inr hz)
        · exact htree.notMem_splitSide_of_adj huw.symm (hsub (htree.self_mem_splitSide u v))
      obtain ⟨b₁', b₂', x, c₁, c₂, hb', hxc₁, hbx₁, hbc₁₁, hbx₂, hbc₂₁,
          hc, hbc₁₂, hxc₂, _, hb₁'_v, hb₂'_v, hx_h, hc₁_w, hc₂_w, hqe_adj, hqf_adj⟩ :=
        hq.adjacent_witness_structure hT huv.symm huw huh hvw hvh hhw hNu'
          (by simpa [Sym2.eq_swap] using he) hfw
      have hqe_sub : q ⟨s(v, u), by simpa [Sym2.eq_swap] using he⟩ = q ⟨s(u, v), he⟩ := by
        congr 1; exact Subtype.ext Sym2.eq_swap
      rw [hqe_sub] at hqe_adj
      have hqf_swap : q ⟨s(w, u), hf_swap⟩ =
          Quartet.ofFour c₁ c₂ b₁' x hc hbx₁ hbc₁₁.symm hxc₁.symm hbc₁₂.symm hxc₂.symm := by
        have heq_sub : (⟨s(w, u), hf_swap⟩ : T.internalEdgeSet) = ⟨s(u, w), hfw⟩ :=
          Subtype.ext Sym2.eq_swap
        rw [heq_sub, hqf_adj]
        exact Quartet.ofFour_symm _ _ _ _ _ _ _ _ _ _
      have hu_sub_vw : insert u (htree.splitSide v u ∪ htree.splitSide h u) =
          htree.splitSide u w :=
        (htree.splitSide_three_partition huv huh huw hvh hvw hhw hNu').2.2.2.2.symm
      have hb₁'_uw : leaf b₁' ∈ htree.splitSide u w := by
        rw [← hu_sub_vw]; exact Set.mem_insert_of_mem u (Or.inl hb₁'_v)
      have hb₂'_uw : leaf b₂' ∈ htree.splitSide u w := by
        rw [← hu_sub_vw]; exact Set.mem_insert_of_mem u (Or.inl hb₂'_v)
      have hx_uw : leaf x ∈ htree.splitSide u w := by
        rw [← hu_sub_vw]; exact Set.mem_insert_of_mem u (Or.inr hx_h)
      have hdisj_wu := htree.disjoint_splitSide huw.symm
      have hy₁_nb₁' : y₁ ≠ b₁' := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₁ (heq ▸ hb₁'_uw)
      have hy₁_nb₂' : y₁ ≠ b₂' := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₁ (heq ▸ hb₂'_uw)
      have hy₁_nx : y₁ ≠ x := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₁ (heq ▸ hx_uw)
      have hy₂_nb₁' : y₂ ≠ b₁' := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₂ (heq ▸ hb₁'_uw)
      have hy₂_nb₂' : y₂ ≠ b₂' := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₂ (heq ▸ hb₂'_uw)
      have hy₂_nx : y₂ ≠ x := fun heq ↦ Set.disjoint_left.mp hdisj_wu hy₂ (heq ▸ hx_uw)
      have hdisp_yy_xb : T'.DisplaysQuartet leaf'
          (Quartet.ofFour y₁ y₂ x b₁' hy hbx₁.symm hy₁_nx hy₁_nb₁' hy₂_nx hy₂_nb₁') := by
        rw [Quartet.ofFour_swap_right]
        exact ih _ hlt_ncard huw.symm hf_swap rfl hc hbx₁ hbc₁₁.symm hxc₁.symm hbc₁₂.symm hxc₂.symm
          hqf_swap hc₁_w hc₂_w hb₁'_uw hx_uw hy hy₁ hy₂ hy₁_nb₁' hy₁_nx hy₂_nb₁' hy₂_nx
      have hdisp_qe' : T'.DisplaysQuartet leaf'
          (Quartet.ofFour b₁' b₂' x c₁ hb' hxc₁ hbx₁ hbc₁₁ hbx₂ hbc₂₁) := by
        rw [← hqe_adj]; exact hQ' _
      have hqe_cx_bb : T'.DisplaysQuartet leaf'
          (Quartet.ofFour c₁ x b₁' b₂' hxc₁.symm hb'
            hbc₁₁.symm hbc₂₁.symm hbx₁.symm hbx₂.symm) := by
        rw [Quartet.ofFour_swap_left, ← Quartet.ofFour_symm]; exact hdisp_qe'
      have hy₁x_bb : T'.DisplaysQuartet leaf'
          (Quartet.ofFour y₁ x b₁' b₂' hy₁_nx hb' hy₁_nb₁' hy₁_nb₂' hbx₁.symm hbx₂.symm) := by
        by_cases hy₁c₁ : y₁ = c₁
        · subst hy₁c₁; exact hqe_cx_bb
        · have hy₁c₁_xb : T'.DisplaysQuartet leaf'
              (Quartet.ofFour y₁ c₁ x b₁' hy₁c₁ hbx₁.symm
                hy₁_nx hy₁_nb₁' hxc₁.symm hbc₁₁.symm) := by
            rw [Quartet.ofFour_swap_right]
            exact ih _ hlt_ncard huw.symm hf_swap rfl hc hbx₁ hbc₁₁.symm hxc₁.symm
              hbc₁₂.symm hxc₂.symm hqf_swap hc₁_w hc₂_w hb₁'_uw hx_uw hy₁c₁ hy₁ hc₁_w
              hy₁_nb₁' hy₁_nx hbc₁₁.symm hxc₁.symm
          have hc₁y₁_xb : T'.DisplaysQuartet leaf'
              (Quartet.ofFour c₁ y₁ x b₁' (Ne.symm hy₁c₁) hbx₁.symm
                hxc₁.symm hbc₁₁.symm hy₁_nx hy₁_nb₁') := by
            rw [Quartet.ofFour_swap_left]; exact hy₁c₁_xb
          exact (DisplaysQuartet.semidyadic_ofFour hT' (Ne.symm hy₁c₁) hbx₁.symm
            hxc₁.symm hbc₁₁.symm hy₁_nx hy₁_nb₁' hb' hbc₂₁.symm hbx₂.symm hy₁_nb₂'
            hc₁y₁_xb hqe_cx_bb).2.2
      have hsemi := (DisplaysQuartet.semidyadic_ofFour hT' hy hbx₁.symm hy₁_nx hy₁_nb₁'
        hy₂_nx hy₂_nb₁' hb' hy₁_nb₂' hbx₂.symm hy₂_nb₂' hdisp_yy_xb hy₁x_bb).1
      have hb_pair : s(b₁', b₂') = s(b₁, b₂) := by
        have hsym2 := congrArg Quartet.toSym2 (hqe_adj.symm.trans hqe)
        rw [Quartet.toSym2_ofFour, Quartet.toSym2_ofFour] at hsym2
        rcases Sym2.eq_iff.mp hsym2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exfalso
          have hb₁'_in : b₁' ∈ s(a₁, a₂) := by rw [← h1]; exact Sym2.mem_mk_left b₁' b₂'
          have hb₁'_u : leaf b₁' ∈ htree.splitSide u v :=
            (Sym2.mem_iff.mp hb₁'_in).elim (fun h ↦ h ▸ ha₁_u) (fun h ↦ h ▸ ha₂_u)
          exact Set.disjoint_left.mp (htree.disjoint_splitSide huv) hb₁'_u hb₁'_v
        · exact h1
      have heq_q : Quartet.ofFour y₁ y₂ b₁ b₂ hy hb hy11 hy12 hy21 hy22 =
          Quartet.ofFour y₁ y₂ b₁' b₂' hy hb' hy₁_nb₁' hy₁_nb₂' hy₂_nb₁' hy₂_nb₂' := by
        ext1; simp [hb_pair.symm]
      rwa [heq_q]
    intro y₁ y₂ hy hy₁ hy₂ hy11 hy12 hy21 hy22
    have hdisp_a₁a₂ : T'.DisplaysQuartet leaf'
        (Quartet.ofFour a₁ a₂ b₁ b₂ ha hb h11 h12 h21 h22) := by
      rw [← hqe]; exact hQ' _
    have hconn_a₁ : ∀ {z : X} (hz : leaf z ∈ htree.splitSide u v) (hza₁ : z ≠ a₁)
        (hzb₁ : z ≠ b₁) (hzb₂ : z ≠ b₂),
        T'.DisplaysQuartet leaf' (Quartet.ofFour a₁ z b₁ b₂ hza₁.symm hb h11 h12 hzb₁ hzb₂) := by
      intro z hz hza₁ hzb₁ hzb₂
      rcases hmem_uv hz with hzw₁ | hzw₂
      · by_cases ha₁w₁ : leaf a₁ ∈ htree.splitSide w₁ u
        · exact hbranch_disp huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂.symm hNu_swap
            hza₁.symm ha₁w₁ hzw₁ h11 h12 hzb₁ hzb₂
        · have ha₁w₂ : leaf a₁ ∈ htree.splitSide w₂ u := (hmem_uv ha₁_u).resolve_left ha₁w₁
          have ha₂w₁ : leaf a₂ ∈ htree.splitSide w₁ u :=
            (hmem_uv ha₂_u).resolve_right fun ha₂w₂ ↦ hnot_both_a huw₂ hw₂v ⟨ha₁w₂, ha₂w₂⟩
          by_cases hza₂ : z = a₂
          · subst hza₂; exact hdisp_a₁a₂
          · have ha₂z := hbranch_disp huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂.symm hNu_swap
              (Ne.symm hza₂) ha₂w₁ hzw₁ h21 h22 hzb₁ hzb₂
            exact DisplaysQuartet.trans_ofFour hT' ha (Ne.symm hza₂) hza₁.symm hb
              h11 h12 h21 h22 hzb₁ hzb₂ hdisp_a₁a₂ ha₂z
      · by_cases ha₁w₂ : leaf a₁ ∈ htree.splitSide w₂ u
        · exact hbranch_disp huw₂ huw₁ hw₂v.symm hw₁v.symm hw₁₂ hNu
            hza₁.symm ha₁w₂ hzw₂ h11 h12 hzb₁ hzb₂
        · have ha₁w₁ : leaf a₁ ∈ htree.splitSide w₁ u := (hmem_uv ha₁_u).resolve_right ha₁w₂
          have ha₂w₂ : leaf a₂ ∈ htree.splitSide w₂ u :=
            (hmem_uv ha₂_u).resolve_left fun ha₂w₁ ↦ hnot_both_a huw₁ hw₁v ⟨ha₁w₁, ha₂w₁⟩
          by_cases hza₂ : z = a₂
          · subst hza₂; exact hdisp_a₁a₂
          · have ha₂z := hbranch_disp huw₂ huw₁ hw₂v.symm hw₁v.symm hw₁₂ hNu
              (Ne.symm hza₂) ha₂w₂ hzw₂ h21 h22 hzb₁ hzb₂
            exact DisplaysQuartet.trans_ofFour hT' ha (Ne.symm hza₂) hza₁.symm hb
              h11 h12 h21 h22 hzb₁ hzb₂ hdisp_a₁a₂ ha₂z
    by_cases hy₁a₁ : y₁ = a₁
    · subst hy₁a₁; exact hconn_a₁ hy₂ hy.symm hy21 hy22
    · by_cases hy₂a₁ : y₂ = a₁
      · subst hy₂a₁
        rw [Quartet.ofFour_swap_left]
        exact hconn_a₁ hy₁ hy hy11 hy12
      · have h1 := hconn_a₁ hy₁ hy₁a₁ hy11 hy12
        have h2 := hconn_a₁ hy₂ hy₂a₁ hy21 hy22
        rw [Quartet.ofFour_swap_left] at h1
        exact DisplaysQuartet.trans_ofFour hT' hy₁a₁ (Ne.symm hy₂a₁) hy hb
          hy11 hy12 h11 h12 hy21 hy22 h1 h2

private theorem IsLinkedQuartetCertificate.displaysQuartet_both_sides [Finite V] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q)
    {V' : Type*} {T' : SimpleGraph V'} {leaf' : X ↪ V'} (hT' : T'.IsTree)
    (hQ' : ∀ e : T.internalEdgeSet, T'.DisplaysQuartet leaf' (q e)) :
    ∀ n : ℕ, ∀ {u v : V}, T.Adj u v → s(u, v) ∈ T.internalEdgeSet →
      (hT.isTree.splitSide u v).ncard = n →
      ∀ {y₁ y₂ z₁ z₂ : X} (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂)
        (hyz11 : y₁ ≠ z₁) (hyz12 : y₁ ≠ z₂) (hyz21 : y₂ ≠ z₁) (hyz22 : y₂ ≠ z₂),
        leaf y₁ ∈ hT.isTree.splitSide u v → leaf y₂ ∈ hT.isTree.splitSide u v →
        leaf z₁ ∈ hT.isTree.splitSide v u → leaf z₂ ∈ hT.isTree.splitSide v u →
        T'.DisplaysQuartet leaf' (Quartet.ofFour y₁ y₂ z₁ z₂ hy hz hyz11 hyz12 hyz21 hyz22) := by
  classical
  have htree := hT.isTree
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv he hncard y₁ y₂ z₁ z₂ hy hz hyz11 hyz12 hyz21 hyz22 hy₁_u hy₂_u hz₁_v hz₂_v
    have hu_nt : ¬T.IsTerminalVertex u := he.2 u (Sym2.mem_mk_left u v)
    have hdu : (T.neighborSet u).ncard = 3 := hT.ncard_neighborSet_eq_three_of_not_terminal u hu_nt
    have hfinu : (T.neighborSet u).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hdiffu : (T.neighborSet u \ {v}).ncard = 2 := by
      have := Set.ncard_sdiff_singleton_add_one (a := v) (s := T.neighborSet u) huv hfinu
      omega
    obtain ⟨w₁, w₂, hw₁₂, hsetu⟩ := Set.ncard_eq_two.mp hdiffu
    have hw₁_m : w₁ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
    have hw₂_m : w₂ ∈ T.neighborSet u \ {v} := by rw [hsetu]; simp
    have huw₁ : T.Adj u w₁ := hw₁_m.1
    have huw₂ : T.Adj u w₂ := hw₂_m.1
    have hw₁v : w₁ ≠ v := hw₁_m.2
    have hw₂v : w₂ ≠ v := hw₂_m.2
    have hNu : T.neighborSet u = {v, w₁, w₂} := by
      rw [← Set.insert_sdiff_self_of_mem (a := v) (s := T.neighborSet u) huv, hsetu]
    have hNu_swap : T.neighborSet u = {v, w₂, w₁} := by
      rw [hNu]; ext t; simp [or_comm]
    obtain ⟨_, _, _, hsplit_uv, _⟩ :=
      htree.splitSide_three_partition huv huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂ hNu
    have hu_not_leaf : ∀ t : X, leaf t ≠ u := fun t ht ↦
      hu_nt (ht ▸ hT.isTerminalVertex_leaf t)
    have hmem_uv : ∀ {t : X}, leaf t ∈ htree.splitSide u v →
        leaf t ∈ htree.splitSide w₁ u ∨ leaf t ∈ htree.splitSide w₂ u := fun {t} ht ↦ by
      rw [hsplit_uv, Set.mem_insert_iff] at ht
      exact ht.resolve_left (hu_not_leaf t)
    have hsub_branch : ∀ {w h : V} (huw : T.Adj u w) (huh : T.Adj u h)
        (hvw : v ≠ w) (hvh : v ≠ h) (hhw : h ≠ w) (hNu' : T.neighborSet u = {v, h, w})
        {x₁ x₂ : X} (hx : x₁ ≠ x₂)
        (hx₁ : leaf x₁ ∈ htree.splitSide w u) (hx₂ : leaf x₂ ∈ htree.splitSide w u)
        (hx11 : x₁ ≠ z₁) (hx12 : x₁ ≠ z₂) (hx21 : x₂ ≠ z₁) (hx22 : x₂ ≠ z₂),
        T'.DisplaysQuartet leaf' (Quartet.ofFour x₁ x₂ z₁ z₂ hx hz hx11 hx12 hx21 hx22) := by
      intro w h huw huh hvw hvh hhw hNu' x₁ x₂ hx hx₁ hx₂ hx11 hx12 hx21 hx22
      have hfw := hT.mem_internalEdgeSet_of_two_leaves_in_splitSide hu_nt huw hx hx₁ hx₂
      have hf_wu : s(w, u) ∈ T.internalEdgeSet := by rwa [Sym2.eq_swap]
      have hlt_ncard : (htree.splitSide w u).ncard < n := by
        rw [← hncard]
        refine Set.ncard_lt_ncard ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩ (Set.toFinite _)
        · rw [hsplit_uv]
          have hmem : w ∈ ({v, w₁, w₂} : Set V) := hNu ▸ huw
          rcases hmem with rfl | rfl | rfl
          · exact (hvw rfl).elim
          · exact Set.mem_insert_of_mem u (Or.inl ht)
          · exact Set.mem_insert_of_mem u (Or.inr ht)
        · exact htree.notMem_splitSide_of_adj huw.symm (hsub (htree.self_mem_splitSide u v))
      have hu_sub_vw : insert u (htree.splitSide v u ∪ htree.splitSide h u) =
          htree.splitSide u w :=
        (htree.splitSide_three_partition huv huh huw hvh hvw hhw hNu').2.2.2.2.symm
      have hz₁_uw : leaf z₁ ∈ htree.splitSide u w := by
        rw [← hu_sub_vw]; exact Set.mem_insert_of_mem u (Or.inl hz₁_v)
      have hz₂_uw : leaf z₂ ∈ htree.splitSide u w := by
        rw [← hu_sub_vw]; exact Set.mem_insert_of_mem u (Or.inl hz₂_v)
      exact ih _ hlt_ncard huw.symm hf_wu rfl hx hz hx11 hx12 hx21 hx22 hx₁ hx₂ hz₁_uw hz₂_uw
    obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h11, h12, h21, h22, hqe, ha₁_u, ha₂_u, hb₁_v, hb₂_v⟩ :=
      htree.exists_ordered_ofFour_of_distinguishesEdge huv (hq.distinguishes ⟨s(u, v), he⟩)
    have he_vu : s(v, u) ∈ T.internalEdgeSet := by rwa [Sym2.eq_swap]
    have hqe_vu : q ⟨s(v, u), he_vu⟩ =
        Quartet.ofFour b₁ b₂ a₁ a₂ hb ha h11.symm h21.symm h12.symm h22.symm := by
      have hsub : (⟨s(v, u), he_vu⟩ : T.internalEdgeSet) = ⟨s(u, v), he⟩ := Subtype.ext Sym2.eq_swap
      rw [hsub, hqe]
      exact Quartet.ofFour_symm _ _ _ _ _ _ _ _ _ _
    have hdisj_uv := htree.disjoint_splitSide huv
    have hz1a1 : z₁ ≠ a₁ := fun h ↦ Set.disjoint_left.mp hdisj_uv.symm hz₁_v (h ▸ ha₁_u)
    have hz1a2 : z₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj_uv.symm hz₁_v (h ▸ ha₂_u)
    have hz2a1 : z₂ ≠ a₁ := fun h ↦ Set.disjoint_left.mp hdisj_uv.symm hz₂_v (h ▸ ha₁_u)
    have hz2a2 : z₂ ≠ a₂ := fun h ↦ Set.disjoint_left.mp hdisj_uv.symm hz₂_v (h ▸ ha₂_u)
    have haa_zz : T'.DisplaysQuartet leaf'
        (Quartet.ofFour a₁ a₂ z₁ z₂ ha hz hz1a1.symm hz2a1.symm hz1a2.symm hz2a2.symm) := by
      rw [Quartet.ofFour_symm]
      exact hq.displaysQuartet_left_side hT hT' hQ' _ huv.symm he_vu rfl
        hb ha h11.symm h21.symm h12.symm h22.symm hqe_vu hb₁_v hb₂_v ha₁_u ha₂_u
        hz hz₁_v hz₂_v hz1a1 hz1a2 hz2a1 hz2a2
    have hnot_both_a : ∀ {w : V} (huw : T.Adj u w) (hwv : w ≠ v),
        ¬(leaf a₁ ∈ htree.splitSide w u ∧ leaf a₂ ∈ htree.splitSide w u) := by
      intro w huw hwv ⟨ha₁w, ha₂w⟩
      have hfuw := hT.mem_internalEdgeSet_of_two_leaves_in_splitSide hu_nt huw ha ha₁w ha₂w
      have hadj_ef : AreAdjacentEdges (⟨s(u, v), he⟩ : T.internalEdgeSet).val
          (⟨s(u, w), hfuw⟩ : T.internalEdgeSet).val := by
        refine ⟨fun heq ↦ ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2.symm
        · exact huw.ne h1
      have hb_sub : htree.splitSide v u ⊆ htree.splitSide u w := fun t ht ↦ by
        have hmem_w : w ∈ ({v, w₁, w₂} : Set V) := hNu ▸ huw
        rcases hmem_w with rfl | rfl | rfl
        · exact (hwv rfl).elim
        · have hp := (htree.splitSide_three_partition huv huw₂ huw₁ hw₂v.symm hw₁v.symm
            hw₁₂.symm hNu_swap).2.2.2.2
          rw [hp]; exact Set.mem_insert_of_mem u (Or.inl ht)
        · have hp := (htree.splitSide_three_partition huv huw₁ huw₂ hw₁v.symm hw₂v.symm
            hw₁₂ hNu).2.2.2.2
          rw [hp]; exact Set.mem_insert_of_mem u (Or.inl ht)
      have hdist_w : T.DistinguishesEdge leaf (q ⟨s(u, v), he⟩) s(u, w) := by
        rw [hqe, Sym2.eq_swap]
        exact htree.distinguishesEdge_ofFour_of_mem_splitSide ha hb h11 h12 h21 h22
          huw.symm ha₁w ha₂w (hb_sub hb₁_v) (hb_sub hb₂_v)
      exact hq.not_distinguishes_adj hadj_ef hdist_w
    have hconn_a₁ : ∀ {t : X} (ht : leaf t ∈ htree.splitSide u v) (hta₁ : t ≠ a₁)
        (htz₁ : t ≠ z₁) (htz₂ : t ≠ z₂),
        T'.DisplaysQuartet leaf'
          (Quartet.ofFour a₁ t z₁ z₂ hta₁.symm hz hz1a1.symm hz2a1.symm htz₁ htz₂) := by
      intro t ht hta₁ htz₁ htz₂
      rcases hmem_uv ht with htw₁ | htw₂
      · by_cases ha₁w₁ : leaf a₁ ∈ htree.splitSide w₁ u
        · exact hsub_branch huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂.symm hNu_swap
            hta₁.symm ha₁w₁ htw₁ hz1a1.symm hz2a1.symm htz₁ htz₂
        · have ha₁w₂ : leaf a₁ ∈ htree.splitSide w₂ u := (hmem_uv ha₁_u).resolve_left ha₁w₁
          have ha₂w₁ : leaf a₂ ∈ htree.splitSide w₁ u :=
            (hmem_uv ha₂_u).resolve_right fun ha₂w₂ ↦ hnot_both_a huw₂ hw₂v ⟨ha₁w₂, ha₂w₂⟩
          by_cases hta₂ : t = a₂
          · subst hta₂; exact haa_zz
          · have ha₂t := hsub_branch huw₁ huw₂ hw₁v.symm hw₂v.symm hw₁₂.symm hNu_swap
              (Ne.symm hta₂) ha₂w₁ htw₁ hz1a2.symm hz2a2.symm htz₁ htz₂
            exact DisplaysQuartet.trans_ofFour hT' ha (Ne.symm hta₂) hta₁.symm hz
              hz1a1.symm hz2a1.symm hz1a2.symm hz2a2.symm htz₁ htz₂ haa_zz ha₂t
      · by_cases ha₁w₂ : leaf a₁ ∈ htree.splitSide w₂ u
        · exact hsub_branch huw₂ huw₁ hw₂v.symm hw₁v.symm hw₁₂ hNu
            hta₁.symm ha₁w₂ htw₂ hz1a1.symm hz2a1.symm htz₁ htz₂
        · have ha₁w₁ : leaf a₁ ∈ htree.splitSide w₁ u := (hmem_uv ha₁_u).resolve_right ha₁w₂
          have ha₂w₂ : leaf a₂ ∈ htree.splitSide w₂ u :=
            (hmem_uv ha₂_u).resolve_left fun ha₂w₁ ↦ hnot_both_a huw₁ hw₁v ⟨ha₁w₁, ha₂w₁⟩
          by_cases hta₂ : t = a₂
          · subst hta₂; exact haa_zz
          · have ha₂t := hsub_branch huw₂ huw₁ hw₂v.symm hw₁v.symm hw₁₂ hNu
              (Ne.symm hta₂) ha₂w₂ htw₂ hz1a2.symm hz2a2.symm htz₁ htz₂
            exact DisplaysQuartet.trans_ofFour hT' ha (Ne.symm hta₂) hta₁.symm hz
              hz1a1.symm hz2a1.symm hz1a2.symm hz2a2.symm htz₁ htz₂ haa_zz ha₂t
    by_cases hy₁a₁ : y₁ = a₁
    · subst hy₁a₁; exact hconn_a₁ hy₂_u hy.symm hyz21 hyz22
    · by_cases hy₂a₁ : y₂ = a₁
      · subst hy₂a₁
        rw [Quartet.ofFour_swap_left]
        exact hconn_a₁ hy₁_u hy hyz11 hyz12
      · have h1 := hconn_a₁ hy₁_u hy₁a₁ hyz11 hyz12
        have h2 := hconn_a₁ hy₂_u hy₂a₁ hyz21 hyz22
        rw [Quartet.ofFour_swap_left] at h1
        exact DisplaysQuartet.trans_ofFour hT' hy₁a₁ (Ne.symm hy₂a₁) hy hz
          hyz11 hyz12 hz1a1.symm hz2a1.symm hyz21 hyz22 h1 h2

/-- **Completeness of linked quartet certificates**: if `(T, leaf)` is a finite binary phylogenetic
`X`-tree, `q` is a linked edge-quartet certificate on `(T, leaf)`, and a tree `(T', leaf')`
displays every quartet `q e`, then `(T', leaf')` displays *every* quartet displayed by `(T, leaf)`.
-/
theorem IsLinkedQuartetCertificate.displaysQuartet_of_displaysQuartet [Finite V] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q)
    {V' : Type*} {T' : SimpleGraph V'} {leaf' : X ↪ V'} (hT' : T'.IsTree)
    (hQ' : ∀ e : T.internalEdgeSet, T'.DisplaysQuartet leaf' (q e))
    {r : Quartet X} (hr : T.DisplaysQuartet leaf r) :
    T'.DisplaysQuartet leaf' r := by
  obtain ⟨e, he, hdist⟩ := exists_distinguishesEdge_of_displaysQuartet hT.isTree hr
  have he_eq : e = s(e.out.1, e.out.2) := e.out_eq.symm
  rw [he_eq] at he hdist
  have huv : T.Adj e.out.1 e.out.2 := T.mem_edgeSet.mp he.1
  obtain ⟨y₁, y₂, z₁, z₂, hy, hz, hyz11, hyz12, hyz21, hyz22, rfl,
      hy₁_u, hy₂_u, hz₁_v, hz₂_v⟩ :=
    hT.isTree.exists_ordered_ofFour_of_distinguishesEdge huv hdist
  exact hq.displaysQuartet_both_sides hT hT' hQ' _ huv he rfl
    hy hz hyz11 hyz12 hyz21 hyz22 hy₁_u hy₂_u hz₁_v hz₂_v

/-- **Huber–Moulton–Steel linked-system theorem**: if `(T, leaf)` is a finite binary
phylogenetic `X`-tree and `q` is a linked edge-quartet certificate on `(T, leaf)`, then
`Set.range q` defines `(T, leaf)` among all finite phylogenetic `X`-trees. -/
theorem IsLinkedQuartetCertificate.definesByQuartets [Finite V] [Finite X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q) :
    T.DefinesByQuartets leaf (Set.range q) := by
  rw [definesByQuartets_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact (hq.distinguishes e).displaysQuartet hT.isTree
  · intro V' _ T' leaf' hT' hQ'
    refine hT.nonempty_xTreeIso_of_forall_displaysQuartet hT' fun r hr ↦ ?_
    exact hq.displaysQuartet_of_displaysQuartet hT hT'.isTree
      (fun e ↦ hQ' (q e) ⟨e, rfl⟩) hr

/-- Elimination form of `IsLinkedQuartetCertificate.definesByQuartets` into an arbitrary universe.
-/
theorem IsLinkedQuartetCertificate.nonempty_xTreeIso [Finite V] [Finite X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {q : T.internalEdgeSet → Quartet X} (hq : T.IsLinkedQuartetCertificate leaf q)
    {V' : Type*} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hT' : T'.IsPhylogeneticXTree leaf')
    (hQ' : ∀ e : T.internalEdgeSet, T'.DisplaysQuartet leaf' (q e)) :
    Nonempty (XTreeIso T leaf T' leaf') :=
  (hq.definesByQuartets hT).nonempty_xTreeIso hT' fun _ ⟨e, he⟩ ↦ he ▸ hQ' e

end LinkedCertificate

/-! ### 2. Five-Leaf Binary Caterpillar Witnesses -/

section FiveLeafWitnesses

/-- The 8-vertex 5-leaf binary caterpillar tree on `Fin 8`:
internal chain `0 — 1 — 2`, with leaves `3, 4` at `0`, leaf `5` at `1`, and leaves `6, 7` at `2`.
-/
def fiveLeafTree : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
    (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7))
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

theorem fiveLeafTree_def (u v : Fin 8) :
    fiveLeafTree.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)) :=
  Iff.rfl

/-- Decidability of adjacency in `fiveLeafTree`. -/
instance instDecidableRelFiveLeafTreeAdj : DecidableRel fiveLeafTree.Adj := fun u v ↦ by
  rw [fiveLeafTree_def]
  infer_instance

/-- Leaf embedding `Fin 5 ↪ Fin 8` into `fiveLeafTree` sending `0, 1, 2, 3, 4` to
`3, 4, 5, 6, 7`. -/
def fiveLeafEmb : Fin 5 ↪ Fin 8 where
  toFun i := ⟨i.val + 3, by omega⟩
  inj' i j h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

@[simp]
theorem fiveLeafEmb_apply (i : Fin 5) : fiveLeafEmb i = ⟨i.val + 3, by omega⟩ := by
  change (⟨i.val + 3, by omega⟩ : Fin 8) = ⟨i.val + 3, by omega⟩
  rfl

private lemma fiveLeafTree_adj_iff (u v : Fin 8) :
    fiveLeafTree.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4)) ∨
      (u = 1 ∧ (v = 2 ∨ v = 5)) ∨ (v = 1 ∧ (u = 2 ∨ u = 5)) ∨
      (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)) :=
  fiveLeafTree_def u v

private def glueQuartetClawIsoFiveLeaf :
    glueTrees quartetTree (clawGraph 3) (quartetLeaf 3) (some 0) ≃g fiveLeafTree where
  toEquiv :=
    { toFun := fun
        | .inl ⟨⟨0, _⟩, _⟩ => 0 | .inl ⟨⟨1, _⟩, _⟩ => 1
        | .inl ⟨⟨2, _⟩, _⟩ => 3 | .inl ⟨⟨3, _⟩, _⟩ => 4
        | .inl ⟨⟨4, _⟩, _⟩ => 5 | .inl ⟨⟨5, _⟩, h⟩ => (h rfl).elim
        | .inr ⟨none, _⟩ => 2 | .inr ⟨some ⟨0, _⟩, h⟩ => (h rfl).elim
        | .inr ⟨some ⟨1, _⟩, _⟩ => 6 | .inr ⟨some ⟨2, _⟩, _⟩ => 7
      invFun := fun
        | ⟨0, _⟩ => .inl ⟨0, by decide⟩ | ⟨1, _⟩ => .inl ⟨1, by decide⟩
        | ⟨2, _⟩ => .inr ⟨none, by decide⟩ | ⟨3, _⟩ => .inl ⟨2, by decide⟩
        | ⟨4, _⟩ => .inl ⟨3, by decide⟩ | ⟨5, _⟩ => .inl ⟨4, by decide⟩
        | ⟨6, _⟩ => .inr ⟨some 1, by decide⟩ | ⟨7, _⟩ => .inr ⟨some 2, by decide⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨_ | x, hx⟩)
        · fin_cases x <;> first | rfl | exact (hx rfl).elim
        · rfl
        · fin_cases x <;> first | exact (hx rfl).elim | rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  map_rel_iff' := by
    rintro (⟨x, hx⟩ | ⟨_ | x, hx⟩) (⟨y, hy⟩ | ⟨_ | y, hy⟩)
    · fin_cases x <;> fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inl_inl,
          quartetTree_def] <;>
        first | exact (hx rfl).elim | exact (hy rfl).elim | decide
    · fin_cases x <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inl_inr,
          quartetTree_def, clawGraph_adj] <;>
        first | exact (hx rfl).elim | decide
    · fin_cases x <;> fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inl_inr,
          quartetTree_def, clawGraph_adj] <;>
        first | exact (hx rfl).elim | exact (hy rfl).elim | decide
    · fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inl,
          quartetTree_def, clawGraph_adj] <;>
        first | exact (hy rfl).elim | decide
    · simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inr, clawGraph_adj]
      decide
    · fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inr,
          clawGraph_adj] <;>
        first | exact (hy rfl).elim | decide
    · fin_cases x <;> fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inl,
          quartetTree_def, clawGraph_adj] <;>
        first | exact (hx rfl).elim | exact (hy rfl).elim | decide
    · fin_cases x <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inr,
          clawGraph_adj] <;>
        first | exact (hx rfl).elim | decide
    · fin_cases x <;> fin_cases y <;>
        simp only [Equiv.coe_fn_mk, fiveLeafTree_adj_iff, glueTrees_adj_inr_inr,
          clawGraph_adj] <;>
        first | exact (hx rfl).elim | exact (hy rfl).elim | decide

/-- `fiveLeafTree` is a tree. -/
theorem isTree_fiveLeafTree : fiveLeafTree.IsTree :=
  glueQuartetClawIsoFiveLeaf.isTree_iff.mp
    (isTree_glueTrees isTree_quartetTree (isTree_clawGraph 3)
      (isBinaryPhylogeneticXTree_quartetTree.isTerminalVertex_leaf 3)
      (isTerminalVertex_clawGraph_some 3 0))

private theorem fiveLeafTree_isTerminalVertex_iff (v : Fin 8) :
    fiveLeafTree.IsTerminalVertex v ↔ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
  have hadj01 : fiveLeafTree.Adj 0 1 := (fiveLeafTree_def 0 1).mpr (by decide)
  have hadj03 : fiveLeafTree.Adj 0 3 := (fiveLeafTree_def 0 3).mpr (by decide)
  have hadj10 : fiveLeafTree.Adj 1 0 := (fiveLeafTree_def 1 0).mpr (by decide)
  have hadj12 : fiveLeafTree.Adj 1 2 := (fiveLeafTree_def 1 2).mpr (by decide)
  have hadj21 : fiveLeafTree.Adj 2 1 := (fiveLeafTree_def 2 1).mpr (by decide)
  have hadj26 : fiveLeafTree.Adj 2 6 := (fiveLeafTree_def 2 6).mpr (by decide)
  have huniq : ∀ v u : Fin 8,
      (∀ z : Fin 8, fiveLeafTree.Adj v z ↔ z = u) → fiveLeafTree.IsTerminalVertex v :=
    fun v u h ↦ ⟨u, (h u).mpr rfl, fun z hz ↦ (h z).mp hz⟩
  fin_cases v
  · exact ⟨fun ⟨_, _, hu⟩ ↦ absurd ((hu 1 hadj01).trans (hu 3 hadj03).symm) (by decide), by simp⟩
  · exact ⟨fun ⟨_, _, hu⟩ ↦ absurd ((hu 0 hadj10).trans (hu 2 hadj12).symm) (by decide), by simp⟩
  · exact ⟨fun ⟨_, _, hu⟩ ↦ absurd ((hu 1 hadj21).trans (hu 6 hadj26).symm) (by decide), by simp⟩
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ huniq 3 0 (fun z ↦ by
      rw [fiveLeafTree_adj_iff]; fin_cases z <;> decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ huniq 4 0 (fun z ↦ by
      rw [fiveLeafTree_adj_iff]; fin_cases z <;> decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ huniq 5 1 (fun z ↦ by
      rw [fiveLeafTree_adj_iff]; fin_cases z <;> decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun _ ↦ huniq 6 2 (fun z ↦ by
      rw [fiveLeafTree_adj_iff]; fin_cases z <;> decide)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun _ ↦ huniq 7 2 (fun z ↦ by
      rw [fiveLeafTree_adj_iff]; fin_cases z <;> decide)⟩

private theorem ncard_neighborSet_fiveLeafTree (v : Fin 8) :
    (fiveLeafTree.neighborSet v).ncard =
      (Finset.univ.filter fun z : Fin 8 ↦ fiveLeafTree.Adj v z).card := by
  have hset : fiveLeafTree.neighborSet v =
      ↑(Finset.univ.filter fun z : Fin 8 ↦ fiveLeafTree.Adj v z) := by
    ext z; simp [mem_neighborSet]
  rw [hset, Set.ncard_coe_finset]

private theorem ncard_neighborSet_fiveLeafTree_zero :
    (fiveLeafTree.neighborSet 0).ncard = 3 := by
  rw [ncard_neighborSet_fiveLeafTree]
  have h : (Finset.univ.filter fun z : Fin 8 ↦ fiveLeafTree.Adj 0 z) = {1, 3, 4} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiveLeafTree_adj_iff]
    fin_cases z <;> decide
  rw [h]; decide

private theorem ncard_neighborSet_fiveLeafTree_one :
    (fiveLeafTree.neighborSet 1).ncard = 3 := by
  rw [ncard_neighborSet_fiveLeafTree]
  have h : (Finset.univ.filter fun z : Fin 8 ↦ fiveLeafTree.Adj 1 z) = {0, 2, 5} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiveLeafTree_adj_iff]
    fin_cases z <;> decide
  rw [h]; decide

private theorem ncard_neighborSet_fiveLeafTree_two :
    (fiveLeafTree.neighborSet 2).ncard = 3 := by
  rw [ncard_neighborSet_fiveLeafTree]
  have h : (Finset.univ.filter fun z : Fin 8 ↦ fiveLeafTree.Adj 2 z) = {1, 6, 7} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiveLeafTree_adj_iff]
    fin_cases z <;> decide
  rw [h]; decide

/-- `fiveLeafTree` is a binary phylogenetic `Fin 5`-tree. -/
theorem isBinaryPhylogeneticXTree_fiveLeafTree :
    fiveLeafTree.IsBinaryPhylogeneticXTree fiveLeafEmb := by
  refine ⟨⟨isTree_fiveLeafTree, fun v ↦ ?_, fun v hv ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rw [fiveLeafTree_isTerminalVertex_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨i, rfl⟩
      simp only [fiveLeafEmb_apply]
      fin_cases i <;> decide
  · rw [fiveLeafTree_isTerminalVertex_iff] at hv
    fin_cases v
    · exact le_of_eq ncard_neighborSet_fiveLeafTree_zero.symm
    · exact le_of_eq ncard_neighborSet_fiveLeafTree_one.symm
    · exact le_of_eq ncard_neighborSet_fiveLeafTree_two.symm
    all_goals exact (hv (by decide)).elim
  · rw [fiveLeafTree_isTerminalVertex_iff] at hv
    fin_cases v
    · exact ncard_neighborSet_fiveLeafTree_zero
    · exact ncard_neighborSet_fiveLeafTree_one
    · exact ncard_neighborSet_fiveLeafTree_two
    all_goals exact (hv (by decide)).elim

private theorem fiveLeaf_mem_internalEdgeSet_iff (e : Sym2 (Fin 8)) :
    e ∈ fiveLeafTree.internalEdgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) := by
  rw [mem_internalEdgeSet_iff]
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeSet, fiveLeafTree_adj_iff, fiveLeafTree_isTerminalVertex_iff, Sym2.mem_iff]
  fin_cases u <;> fin_cases v <;> decide

private theorem fiveLeaf_distinguishesEdge_of_side {a b c d : Fin 5}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {u v : Fin 8} (huv : fiveLeafTree.Adj u v) (side : Fin 8 → Bool)
    (hstep : ∀ {x y : Fin 8}, (fiveLeafTree.deleteEdges {s(u, v)}).Adj x y →
      side x = side y)
    (hr_ab : (fiveLeafTree.deleteEdges {s(u, v)}).Reachable (fiveLeafEmb a) (fiveLeafEmb b))
    (hr_cd : (fiveLeafTree.deleteEdges {s(u, v)}).Reachable (fiveLeafEmb c) (fiveLeafEmb d))
    (hside_a : side (fiveLeafEmb a) = true) (hside_b : side (fiveLeafEmb b) = true)
    (hside_c : side (fiveLeafEmb c) = false) (hside_d : side (fiveLeafEmb d) = false) :
    fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour a b c d hab hcd hac had hbc hbd) s(u, v) := by
  refine ⟨huv, fun p₁ p₂ hq ↦ ?_⟩
  have hwalk : ∀ {x y : Fin 8}, (fiveLeafTree.deleteEdges {s(u, v)}).Reachable x y →
      side x = side y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons p q _ hpq _ ih => exact (hstep hpq).trans ih
  have hL : ∀ x ∈ s(a, b), ∀ y ∈ s(a, b),
      (fiveLeafTree.deleteEdges {s(u, v)}).Reachable (fiveLeafEmb x) (fiveLeafEmb y) := by
    intro x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact Reachable.rfl
    · exact hr_ab
    · exact hr_ab.symm
    · exact Reachable.rfl
  have hR : ∀ x ∈ s(c, d), ∀ y ∈ s(c, d),
      (fiveLeafTree.deleteEdges {s(u, v)}).Reachable (fiveLeafEmb x) (fiveLeafEmb y) := by
    intro x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact Reachable.rfl
    · exact hr_cd
    · exact hr_cd.symm
    · exact Reachable.rfl
  have hS : ∀ x ∈ s(a, b), ∀ y ∈ s(c, d),
      ¬(fiveLeafTree.deleteEdges {s(u, v)}).Reachable (fiveLeafEmb x) (fiveLeafEmb y) := by
    intro x hx y hy hr
    have hs := hwalk hr
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
      simp_all
  rw [Quartet.toSym2_ofFour] at hq
  rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hL, hR, hS⟩
  · exact ⟨hR, hL, fun x hx y hy hr ↦ hS y hy x hx hr.symm⟩

private lemma fiveLeaf_delete_adj {u v x y : Fin 8}
    (hadj : fiveLeafTree.Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    (fiveLeafTree.deleteEdges {s(u, v)}).Adj x y :=
  deleteEdges_adj.mpr ⟨hadj, fun h ↦ hne (Set.mem_singleton_iff.mp h)⟩

private lemma fiveLeaf_side_01_step {x y : Fin 8}
    (hadj : (fiveLeafTree.deleteEdges {s(0, 1)}).Adj x y) :
    (fun v ↦ v == 0 || v == 3 || v == 4) x = (fun v ↦ v == 0 || v == 3 || v == 4) y := by
  rw [deleteEdges_adj, Set.mem_singleton_iff, fiveLeafTree_adj_iff] at hadj
  fin_cases x <;> fin_cases y <;> revert hadj <;> decide

private lemma fiveLeaf_side_12_step {x y : Fin 8}
    (hadj : (fiveLeafTree.deleteEdges {s(1, 2)}).Adj x y) :
    (fun v ↦ v == 0 || v == 1 || v == 3 || v == 4 || v == 5) x =
      (fun v ↦ v == 0 || v == 1 || v == 3 || v == 4 || v == 5) y := by
  rw [deleteEdges_adj, Set.mem_singleton_iff, fiveLeafTree_adj_iff] at hadj
  fin_cases x <;> fin_cases y <;> revert hadj <;> decide

private lemma fiveLeaf_adj_01 : fiveLeafTree.Adj 0 1 := (fiveLeafTree_def 0 1).mpr (by decide)

private lemma fiveLeaf_adj_10 : fiveLeafTree.Adj 1 0 := fiveLeaf_adj_01.symm

private lemma fiveLeaf_adj_12 : fiveLeafTree.Adj 1 2 := (fiveLeafTree_def 1 2).mpr (by decide)

private lemma fiveLeaf_adj_21 : fiveLeafTree.Adj 2 1 := fiveLeaf_adj_12.symm

private lemma fiveLeaf_adj_03 : fiveLeafTree.Adj 0 3 := (fiveLeafTree_def 0 3).mpr (by decide)

private lemma fiveLeaf_adj_30 : fiveLeafTree.Adj 3 0 := fiveLeaf_adj_03.symm

private lemma fiveLeaf_adj_04 : fiveLeafTree.Adj 0 4 := (fiveLeafTree_def 0 4).mpr (by decide)

private lemma fiveLeaf_adj_51 : fiveLeafTree.Adj 5 1 :=
  ((fiveLeafTree_def 1 5).mpr (by decide)).symm

private lemma fiveLeaf_adj_15 : fiveLeafTree.Adj 1 5 := (fiveLeafTree_def 1 5).mpr (by decide)

private lemma fiveLeaf_adj_26 : fiveLeafTree.Adj 2 6 := (fiveLeafTree_def 2 6).mpr (by decide)

private lemma fiveLeaf_adj_62 : fiveLeafTree.Adj 6 2 := fiveLeaf_adj_26.symm

private lemma fiveLeaf_adj_27 : fiveLeafTree.Adj 2 7 := (fiveLeafTree_def 2 7).mpr (by decide)

private theorem fiveLeaf_distinguishesEdge_01 :
    fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) :=
  fiveLeaf_distinguishesEdge_of_side _ _ _ _ _ _ fiveLeaf_adj_01
    (fun v ↦ v == 0 || v == 3 || v == 4) fiveLeaf_side_01_step
    ((fiveLeaf_delete_adj fiveLeaf_adj_30 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_04 (by decide)).reachable)
    ((fiveLeaf_delete_adj fiveLeaf_adj_51 (by decide)).reachable.trans
      ((fiveLeaf_delete_adj fiveLeaf_adj_12 (by decide)).reachable.trans
        (fiveLeaf_delete_adj fiveLeaf_adj_26 (by decide)).reachable))
    (by decide) (by decide) (by decide) (by decide)

private theorem fiveLeaf_distinguishesEdge_12_good :
    fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(1, 2) :=
  fiveLeaf_distinguishesEdge_of_side _ _ _ _ _ _ fiveLeaf_adj_12
    (fun v ↦ v == 0 || v == 1 || v == 3 || v == 4 || v == 5) fiveLeaf_side_12_step
    ((fiveLeaf_delete_adj fiveLeaf_adj_30 (by decide)).reachable.trans
      ((fiveLeaf_delete_adj fiveLeaf_adj_01 (by decide)).reachable.trans
        (fiveLeaf_delete_adj fiveLeaf_adj_15 (by decide)).reachable))
    ((fiveLeaf_delete_adj fiveLeaf_adj_62 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_27 (by decide)).reachable)
    (by decide) (by decide) (by decide) (by decide)

private theorem fiveLeaf_distinguishesEdge_12_bad :
    fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(1, 2) :=
  fiveLeaf_distinguishesEdge_of_side _ _ _ _ _ _ fiveLeaf_adj_12
    (fun v ↦ v == 0 || v == 1 || v == 3 || v == 4 || v == 5) fiveLeaf_side_12_step
    ((fiveLeaf_delete_adj fiveLeaf_adj_30 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_04 (by decide)).reachable)
    ((fiveLeaf_delete_adj fiveLeaf_adj_62 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_27 (by decide)).reachable)
    (by decide) (by decide) (by decide) (by decide)

private theorem fiveLeaf_distinguishesEdge_01_bad :
    fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) :=
  fiveLeaf_distinguishesEdge_of_side _ _ _ _ _ _ fiveLeaf_adj_01
    (fun v ↦ v == 0 || v == 3 || v == 4) fiveLeaf_side_01_step
    ((fiveLeaf_delete_adj fiveLeaf_adj_30 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_04 (by decide)).reachable)
    ((fiveLeaf_delete_adj fiveLeaf_adj_62 (by decide)).reachable.trans
      (fiveLeaf_delete_adj fiveLeaf_adj_27 (by decide)).reachable)
    (by decide) (by decide) (by decide) (by decide)

/-- Positive certificate on `fiveLeafTree`: `s(0, 1) ↦ 01 | 23` and `s(1, 2) ↦ 02 | 34`. -/
noncomputable def fiveLeafGoodCert : fiveLeafTree.internalEdgeSet → Quartet (Fin 5) := fun e ↦
  let _ : Decidable (e.val = s(0, 1)) := Classical.propDecidable _
  if e.val = s(0, 1) then
    Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  else
    Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Negative (non-exclusive) certificate on `fiveLeafTree`:
`s(0, 1) ↦ 01 | 23` and `s(1, 2) ↦ 01 | 34` (violating exclusivity since `01 | 34` also
distinguishes `s(0, 1)`). -/
noncomputable def fiveLeafBadCert : fiveLeafTree.internalEdgeSet → Quartet (Fin 5) := fun e ↦
  let _ : Decidable (e.val = s(0, 1)) := Classical.propDecidable _
  if e.val = s(0, 1) then
    Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  else
    Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Positive witness: `fiveLeafGoodCert` is a linked edge-quartet certificate on
`(fiveLeafTree, fiveLeafEmb)` (and thus defines `fiveLeafTree`). -/
theorem isLinkedQuartetCertificate_fiveLeafGoodCert :
    fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafGoodCert := by
  classical
  have hnot_01_12 : ¬fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(1, 2) := fun hdist ↦ by
    have hr := (hdist.2 s(0, 1) s(2, 3) (Quartet.toSym2_ofFour _ _ _ _ _ _ _ _ _ _)).2.2
      0 (Sym2.mem_mk_left _ _) 2 (Sym2.mem_mk_left _ _)
    apply hr
    exact (fiveLeaf_delete_adj fiveLeaf_adj_30 (by decide)).reachable.trans
      ((fiveLeaf_delete_adj fiveLeaf_adj_01 (by decide)).reachable.trans
        (fiveLeaf_delete_adj fiveLeaf_adj_15 (by decide)).reachable)
  have hnot_12_01 : ¬fiveLeafTree.DistinguishesEdge fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) s(0, 1) := fun hdist ↦ by
    have hdisj01 := isTree_fiveLeafTree.disjoint_splitSide fiveLeaf_adj_01
    exact ((isTree_fiveLeafTree.distinguishesEdge_ofFour_iff_mem_splitSide
        (a := (0 : Fin 5)) (b := 2) (c := 3) (d := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        fiveLeaf_adj_01).mp hdist).elim
      (fun ⟨_, h2, _, _⟩ ↦ Set.disjoint_left.mp hdisj01 h2
        (isTree_fiveLeafTree.mem_splitSide_of_adj_ne fiveLeaf_adj_10 fiveLeaf_adj_15
          (by decide)))
      (fun ⟨h0, _, _, _⟩ ↦ Set.disjoint_left.mp hdisj01
        (isTree_fiveLeafTree.mem_splitSide_of_adj_ne fiveLeaf_adj_01 fiveLeaf_adj_03
          (by decide)) h0)
  rw [isLinkedQuartetCertificate_def]
  refine ⟨fun e ↦ ?_, fun {e f} hadj ↦ ?_, fun {e f} hadj ↦ ?_⟩
  · rcases (fiveLeaf_mem_internalEdgeSet_iff e.val).mp e.property with he | he
    · simp only [fiveLeafGoodCert, he, ↓reduceIte]; exact fiveLeaf_distinguishesEdge_01
    · simp only [fiveLeafGoodCert, he]; exact fiveLeaf_distinguishesEdge_12_good
  · rcases (fiveLeaf_mem_internalEdgeSet_iff e.val).mp e.property with he | he <;>
      rcases (fiveLeaf_mem_internalEdgeSet_iff f.val).mp f.property with hf | hf
    · exact (hadj.1 (he.trans hf.symm)).elim
    · have hne : f.val ≠ s(0, 1) := by rw [hf]; decide
      simp only [fiveLeafGoodCert, he, hne, ↓reduceIte]
      decide
    · have hne : e.val ≠ s(0, 1) := by rw [he]; decide
      simp only [fiveLeafGoodCert, hf, hne, ↓reduceIte]
      decide
    · exact (hadj.1 (he.trans hf.symm)).elim
  · rcases (fiveLeaf_mem_internalEdgeSet_iff e.val).mp e.property with he | he <;>
      rcases (fiveLeaf_mem_internalEdgeSet_iff f.val).mp f.property with hf | hf
    · exact (hadj.1 (he.trans hf.symm)).elim
    · simp only [fiveLeafGoodCert, he, hf, ↓reduceIte]; exact hnot_01_12
    · have hne : e.val ≠ s(0, 1) := by rw [he]; decide
      simp only [fiveLeafGoodCert, hne, ↓reduceIte, hf]; exact hnot_12_01
    · exact (hadj.1 (he.trans hf.symm)).elim

/-- Negative witness: `fiveLeafBadCert` is NOT a linked edge-quartet certificate on
`(fiveLeafTree, fiveLeafEmb)`. -/
theorem not_isLinkedQuartetCertificate_fiveLeafBadCert :
    ¬fiveLeafTree.IsLinkedQuartetCertificate fiveLeafEmb fiveLeafBadCert := by
  intro hcert
  let e₀ : fiveLeafTree.internalEdgeSet :=
    ⟨s(0, 1), (fiveLeaf_mem_internalEdgeSet_iff _).mpr (Or.inl rfl)⟩
  let e₁ : fiveLeafTree.internalEdgeSet :=
    ⟨s(1, 2), (fiveLeaf_mem_internalEdgeSet_iff _).mpr (Or.inr rfl)⟩
  have hadj : AreAdjacentEdges e₁.val e₀.val :=
    ⟨by decide, 1, Sym2.mem_mk_left 1 2, Sym2.mem_mk_right 0 1⟩
  have hnot := hcert.not_distinguishes_adj hadj
  have hne : e₁.val ≠ s(0, 1) := by decide
  simp only [fiveLeafBadCert, hne, ↓reduceIte] at hnot
  exact hnot fiveLeaf_distinguishesEdge_01_bad

private lemma fiveLeaf_hull_subset (S : Set (Fin 8)) (sub : fiveLeafTree.Subgraph)
    (hsub : sub.IsSubtree) (hverts : sub.verts = S) (L : Set (Fin 8)) (hLS : L ⊆ S) :
    (fiveLeafTree.subtreeHull L).verts ⊆ S := by
  have hle : fiveLeafTree.subtreeHull L ≤ sub :=
    subtreeHull_le_of_isSubtree hsub (hverts.symm ▸ hLS)
  exact hverts ▸ hle.1

private lemma fiveLeaf_induce_reachable {S : Set (Fin 8)} {u v : Fin 8}
    {hu : u ∈ ((⊤ : fiveLeafTree.Subgraph).induce S).verts}
    {hv : v ∈ ((⊤ : fiveLeafTree.Subgraph).induce S).verts}
    (huv : fiveLeafTree.Adj u v) :
    ((⊤ : fiveLeafTree.Subgraph).induce S).coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Adj.reachable ⟨(by simpa [Subgraph.induce_verts] using hu : u ∈ S),
    (by simpa [Subgraph.induce_verts] using hv : v ∈ S), huv⟩

private lemma fiveLeaf_hull_34_subset :
    (fiveLeafTree.subtreeHull ({3, 4} : Set (Fin 8))).verts ⊆ {0, 3, 4} := by
  let sub1 : fiveLeafTree.Subgraph :=
    (⊤ : fiveLeafTree.Subgraph).induce ({0, 3, 4} : Set (Fin 8))
  have hsub1 : sub1.IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic isTree_fiveLeafTree.isAcyclic]
    refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨0, Set.mem_insert _ _⟩⟩⟩⟩
    have hreach : ∀ c : sub1.verts, sub1.coe.Reachable ⟨0, Set.mem_insert _ _⟩ c :=
      fun ⟨c, hc⟩ ↦ by
        rcases hc with rfl | rfl | rfl
        · exact Reachable.rfl
        · exact fiveLeaf_induce_reachable fiveLeaf_adj_03
        · exact fiveLeaf_induce_reachable fiveLeaf_adj_04
    exact (hreach a).symm.trans (hreach b)
  exact fiveLeaf_hull_subset {0, 3, 4} sub1 hsub1 rfl {3, 4}
    (fun _ hx ↦ Set.mem_insert_of_mem _ hx)

/-- Negative definiteness witness: the range of `fiveLeafBadCert` does NOT define
`(fiveLeafTree, fiveLeafEmb)` (relabeling leaves `2` and `4` on `fiveLeafTree` displays both
`01 | 23` and `01 | 34` while failing to display `02 | 34`). -/
theorem not_definesByQuartets_range_fiveLeafBadCert :
    ¬fiveLeafTree.DefinesByQuartets fiveLeafEmb (Set.range fiveLeafBadCert) := by
  let leafR : Fin 5 ↪ Fin 8 := (Equiv.swap (2 : Fin 5) 4).toEmbedding.trans fiveLeafEmb
  have hrange : Set.range leafR = Set.range fiveLeafEmb := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; exact ⟨Equiv.swap 2 4 x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨Equiv.swap 2 4 x, by dsimp [leafR]; simp⟩
  have hbin : fiveLeafTree.IsBinaryPhylogeneticXTree leafR := by
    refine ⟨⟨isTree_fiveLeafTree, fun v ↦ ?_,
      isBinaryPhylogeneticXTree_fiveLeafTree.three_le_ncard_neighborSet_of_not_terminal⟩,
      isBinaryPhylogeneticXTree_fiveLeafTree.ncard_neighborSet_eq_three_of_not_terminal⟩
    rw [isBinaryPhylogeneticXTree_fiveLeafTree.isTerminalVertex_iff_mem_range v, hrange]
  have hl0 : leafR 0 = 3 := rfl
  have hl1 : leafR 1 = 4 := rfl
  have hl2 : leafR 2 = 7 := rfl
  have hl3 : leafR 3 = 6 := rfl
  have hl4 : leafR 4 = 5 := rfl
  have himg_pair : ∀ x y : Fin 5, leafR '' (s(x, y) : Set (Fin 5)) = {leafR x, leafR y} := by
    intro x y; ext v
    simp [Sym2.coe_mk]
  have hdisp_0123 : fiveLeafTree.DisplaysQuartet leafR
      (Quartet.ofFour (0 : Fin 5) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    rw [displaysQuartet_iff_of_eq (Quartet.toSym2_ofFour _ _ _ _ _ _ _ _ _ _),
      himg_pair, himg_pair, hl0, hl1, hl2, hl3, Set.pair_comm (7 : Fin 8) 6]
    let sub2 : fiveLeafTree.Subgraph :=
      (⊤ : fiveLeafTree.Subgraph).induce ({2, 6, 7} : Set (Fin 8))
    have hsub2 : sub2.IsSubtree := by
      rw [Subgraph.isSubtree_iff_connected_of_isAcyclic isTree_fiveLeafTree.isAcyclic]
      refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨2, Set.mem_insert _ _⟩⟩⟩⟩
      have hreach : ∀ c : sub2.verts, sub2.coe.Reachable ⟨2, Set.mem_insert _ _⟩ c :=
        fun ⟨c, hc⟩ ↦ by
          rcases hc with rfl | rfl | rfl
          · exact Reachable.rfl
          · exact fiveLeaf_induce_reachable fiveLeaf_adj_26
          · exact fiveLeaf_induce_reachable fiveLeaf_adj_27
      exact (hreach a).symm.trans (hreach b)
    have hle2 : (fiveLeafTree.subtreeHull {6, 7}).verts ⊆ {2, 6, 7} :=
      fiveLeaf_hull_subset {2, 6, 7} sub2 hsub2 rfl {6, 7}
        (fun _ hx ↦ Set.mem_insert_of_mem _ hx)
    refine Set.disjoint_of_subset fiveLeaf_hull_34_subset hle2
      (Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
    fin_cases z <;> simp at hz1 hz2
  have hdisp_0134 : fiveLeafTree.DisplaysQuartet leafR
      (Quartet.ofFour (0 : Fin 5) 1 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    rw [displaysQuartet_iff_of_eq (Quartet.toSym2_ofFour _ _ _ _ _ _ _ _ _ _),
      himg_pair, himg_pair, hl0, hl1, hl3, hl4, Set.pair_comm (6 : Fin 8) 5]
    let sub2 : fiveLeafTree.Subgraph :=
      (⊤ : fiveLeafTree.Subgraph).induce ({1, 2, 5, 6} : Set (Fin 8))
    have hsub2 : sub2.IsSubtree := by
      rw [Subgraph.isSubtree_iff_connected_of_isAcyclic isTree_fiveLeafTree.isAcyclic]
      refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨1, Set.mem_insert _ _⟩⟩⟩⟩
      have hreach : ∀ c : sub2.verts, sub2.coe.Reachable ⟨1, Set.mem_insert _ _⟩ c :=
        fun ⟨c, hc⟩ ↦ by
          have h2 : (2 : Fin 8) ∈ sub2.verts :=
            Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          rcases hc with rfl | rfl | rfl | rfl
          · exact Reachable.rfl
          · exact fiveLeaf_induce_reachable fiveLeaf_adj_12
          · exact fiveLeaf_induce_reachable fiveLeaf_adj_15
          · exact (fiveLeaf_induce_reachable (hv := h2) fiveLeaf_adj_12).trans
              (fiveLeaf_induce_reachable (hu := h2) fiveLeaf_adj_26)
      exact (hreach a).symm.trans (hreach b)
    have hle2 : (fiveLeafTree.subtreeHull {5, 6}).verts ⊆ {1, 2, 5, 6} :=
      fiveLeaf_hull_subset {1, 2, 5, 6} sub2 hsub2 rfl {5, 6}
        (fun _ hx ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx))
    refine Set.disjoint_of_subset fiveLeaf_hull_34_subset hle2
      (Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
    fin_cases z <;> simp at hz1 hz2
  intro hdef
  obtain ⟨iso⟩ := hdef.nonempty_xTreeIso hbin.toIsPhylogeneticXTree (by
    rintro q ⟨e, rfl⟩
    by_cases he : e.val = s(0, 1)
    · simp only [fiveLeafBadCert, he, ↓reduceIte]; exact hdisp_0123
    · simp only [fiveLeafBadCert, he, ↓reduceIte]; exact hdisp_0134)
  have hdisp_12 : fiveLeafTree.DisplaysQuartet fiveLeafEmb
      (Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) :=
    fiveLeaf_distinguishesEdge_12_good.displaysQuartet isTree_fiveLeafTree
  have hdisp_R : fiveLeafTree.DisplaysQuartet leafR
      (Quartet.ofFour (0 : Fin 5) 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) :=
    (iso.displaysQuartet_iff).mp hdisp_12
  rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph isTree_fiveLeafTree] at hdisp_R
  have h1_in1 : (1 : Fin 8) ∈
      (isTree_fiveLeafTree.pathSubgraph (leafR 0) (leafR 2)).verts := by
    rw [IsTree.mem_verts_pathSubgraph_iff]
    let w : fiveLeafTree.Walk (3 : Fin 8) 7 :=
      Walk.cons fiveLeaf_adj_30 (Walk.cons fiveLeaf_adj_01
        (Walk.cons fiveLeaf_adj_12 (Walk.cons fiveLeaf_adj_27 Walk.nil)))
    have hw : w.IsPath := by rw [Walk.isPath_def]; decide
    have hl0 : leafR 0 = 3 := rfl
    have hl2 : leafR 2 = 7 := rfl
    rw [hl0, hl2, ← isTree_fiveLeafTree.uniquePath_eq_of_isPath hw]
    simp [w]
  have h1_in2 : (1 : Fin 8) ∈
      (isTree_fiveLeafTree.pathSubgraph (leafR 3) (leafR 4)).verts := by
    rw [IsTree.mem_verts_pathSubgraph_iff]
    let w : fiveLeafTree.Walk (6 : Fin 8) 5 :=
      Walk.cons fiveLeaf_adj_62 (Walk.cons fiveLeaf_adj_21 (Walk.cons fiveLeaf_adj_15 Walk.nil))
    have hw : w.IsPath := by rw [Walk.isPath_def]; decide
    have hl3 : leafR 3 = 6 := rfl
    have hl4 : leafR 4 = 5 := rfl
    rw [hl3, hl4, ← isTree_fiveLeafTree.uniquePath_eq_of_isPath hw]
    simp [w]
  exact Set.disjoint_left.mp hdisp_R h1_in1 h1_in2

end FiveLeafWitnesses

end SimpleGraph

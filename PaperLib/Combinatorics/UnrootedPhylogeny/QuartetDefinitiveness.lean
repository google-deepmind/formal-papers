module

public import PaperLib.Combinatorics.UnrootedPhylogeny.QuartetSplits

/-!
# Quartet Definitiveness for Binary Phylogenetic X-Trees

This module proves quartet definitiveness for finite binary unrooted phylogenetic `X`-trees on
top of `PaperLib.Combinatorics.UnrootedPhylogeny.QuartetSplits`:

1. **Small-leaf and cherry-pruning structure**:
   uniqueness for `|X| ≤ 3`, existence of a binary cherry for `|X| ≥ 4`, transfer of cherries to
   any phylogenetic `X`-tree displaying the same quartets, and induced cherry pruning on
   `S = V \ {leaf a, leaf b}`.
2. **Quartet definitiveness**:
   every finite binary phylogenetic `X`-tree `(T, leaf)` is uniquely determined up to `XTreeIso`
   among *all* finite phylogenetic `X`-trees by the set of quartets it displays
   (`SimpleGraph.IsBinaryPhylogeneticXTree.nonempty_xTreeIso_of_forall_displaysQuartet` and
   `SimpleGraph.IsBinaryPhylogeneticXTree.definesByAllQuartets`).
3. **Concrete quartet witnesses**:
   `{01 | 23}` defines `quartetTree` (`SimpleGraph.definesByQuartets_quartetTree`), whereas `∅`
   does not (`SimpleGraph.not_definesByQuartets_empty_quartetTree`).

## Main declarations

* `SimpleGraph.IsBinaryPhylogeneticXTree.nonempty_xTreeIso_of_forall_displaysQuartet`
* `SimpleGraph.IsBinaryPhylogeneticXTree.definesByAllQuartets`
* `SimpleGraph.definesByQuartets_quartetTree`,
  `SimpleGraph.not_definesByQuartets_empty_quartetTree`

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section QuartetDefinitiveness

private theorem walk_exists_adj_not_pred_pred' {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (hu : ¬P u) (hv : P v) :
    ∃ a b : V, a ∈ p.support ∧ b ∈ p.support ∧ G.Adj a b ∧ ¬P a ∧ P b := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons x y z hxy q ih =>
    by_cases hy : P y
    · exact ⟨x, y, List.mem_cons_self, List.mem_cons_of_mem x q.start_mem_support, hxy, hu, hy⟩
    · obtain ⟨a, b, ha, hb, hab, hPa, hPb⟩ := ih hy hv
      exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hab, hPa, hPb⟩

private theorem exists_xTreeIso_fin_target' {V X : Type*} {T : SimpleGraph V} {leaf : X ↪ V}
    [Finite V] :
    ∃ (T'' : SimpleGraph (Fin (Nat.card V))) (leaf'' : X ↪ Fin (Nat.card V)),
      Nonempty (XTreeIso T leaf T'' leaf'') := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let σ : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨T.comap σ.symm, leaf.trans σ.toEmbedding, ⟨⟨⟨σ, by simp⟩, fun _ ↦ rfl⟩⟩⟩

private def quartetMap {X₁ X₂ : Type*} (f : X₁ ↪ X₂) (q : Quartet X₁) : Quartet X₂ where
  toSym2 := q.toSym2.map (Sym2.map f)
  not_isDiag_mem p hp := by
    obtain ⟨p₀, hp₀, rfl⟩ := Sym2.mem_map.mp hp
    induction p₀ using Sym2.ind with
    | _ u v =>
      intro hdiag
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
      exact q.not_isDiag_mem _ hp₀ (Sym2.mk_isDiag_iff.mpr (f.injective hdiag))
  disjoint_sides p₁ p₂ hq x hx₁ hx₂ := by
    let q₁ := q.toSym2.out.1
    let q₂ := q.toSym2.out.2
    have hq₀ : q.toSym2 = s(q₁, q₂) := q.toSym2.out_eq.symm
    have hq' : s(q₁.map f, q₂.map f) = s(p₁, p₂) := by
      simpa [hq₀] using hq
    rcases Sym2.eq_iff.mp hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x₁, hx₁', hx₁_eq⟩ := Sym2.mem_map.mp hx₁
      obtain ⟨x₂, hx₂', hx₂_eq⟩ := Sym2.mem_map.mp hx₂
      have hx_eq : x₁ = x₂ := f.injective (hx₁_eq.trans hx₂_eq.symm)
      exact q.disjoint_sides q₁ q₂ hq₀ x₁ hx₁' (hx_eq ▸ hx₂')
    · obtain ⟨x₁, hx₁', hx₁_eq⟩ := Sym2.mem_map.mp hx₁
      obtain ⟨x₂, hx₂', hx₂_eq⟩ := Sym2.mem_map.mp hx₂
      have hx_eq : x₁ = x₂ := f.injective (hx₁_eq.trans hx₂_eq.symm)
      exact q.disjoint_sides q₁ q₂ hq₀ x₁ (hx_eq ▸ hx₂') hx₁'

private theorem quartetMap_ofFour {X₁ X₂ : Type*} (f : X₁ ↪ X₂) (a b c d : X₁)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    quartetMap f (Quartet.ofFour a b c d hab hcd hac had hbc hbd) =
      Quartet.ofFour (f a) (f b) (f c) (f d) (f.injective.ne hab) (f.injective.ne hcd)
        (f.injective.ne hac) (f.injective.ne had) (f.injective.ne hbc) (f.injective.ne hbd) := by
  ext1
  simp [quartetMap, Quartet.toSym2_ofFour]

private theorem IsPhylogeneticXTree.ncard_internalVertices_add_two_le
    {V X : Type*} [Finite V] [Fintype X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf) :
    T.internalVertices.ncard + 2 ≤ Fintype.card X := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hleaves_eq : T.leaves = Finset.univ.map leaf := by
    rw [Finset.ext_iff]
    intro v
    rw [mem_leaves_iff_isTerminalVertex, hT.isTerminalVertex_iff_mem_range]
    simp
  have hleaves_card : T.leaves.card = Fintype.card X := by
    rw [hleaves_eq, Finset.card_map, Finset.card_univ]
  have hint_eq : (T.internalNodes : Set V) = T.internalVertices := by
    ext v
    simp [mem_internalNodes_iff, ← mem_leaves_iff, mem_leaves_iff_isTerminalVertex,
      mem_internalVertices_iff]
  have hint_card : T.internalNodes.card = T.internalVertices.ncard := by
    rw [← Set.ncard_coe_finset, hint_eq]
  have hV_card : Fintype.card X + T.internalVertices.ncard = Fintype.card V := by
    rw [← hleaves_card, ← hint_card]
    exact card_leaves_add_card_internalNodes
  have hdeg_leaf : ∀ v ∈ T.leaves, T.degree v = 1 := fun v hv ↦ mem_leaves_iff.mp hv
  have hdeg_int : ∀ v ∈ T.internalNodes, 3 ≤ T.degree v := fun v hv ↦ by
    have hv_nt : ¬T.IsTerminalVertex v := by
      simpa [← mem_leaves_iff_isTerminalVertex, mem_leaves_iff, mem_internalNodes_iff] using hv
    have h3 := hT.three_le_ncard_neighborSet_of_not_terminal v hv_nt
    rwa [← T.coe_neighborFinset v, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at h3
  have hpart : T.leaves ∪ T.internalNodes = Finset.univ := by ext v; simp [em]
  have hdisj : Disjoint T.leaves T.internalNodes := Finset.disjoint_left.mpr fun v h1 h2 ↦
    (mem_internalNodes_iff.mp h2) (mem_leaves_iff.mp h1)
  have hsum_ge : Fintype.card X + 3 * T.internalVertices.ncard ≤ ∑ v : V, T.degree v := by
    rw [← hpart, Finset.sum_union hdisj, Finset.sum_congr rfl hdeg_leaf, Finset.sum_const,
      smul_eq_mul, mul_one, hleaves_card]
    have hge : 3 * T.internalNodes.card ≤ ∑ v ∈ T.internalNodes, T.degree v := by
      calc 3 * T.internalNodes.card = ∑ _ ∈ T.internalNodes, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ T.internalNodes, T.degree v := Finset.sum_le_sum hdeg_int
    rw [hint_card] at hge
    omega
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.isTree.card_edgeFinset
  omega

private theorem IsBinaryPhylogeneticXTree.nonempty_xTreeIso_of_card_le_three
    {V₁ V₂ X : Type*} [Finite V₁] [Finite V₂] [Fintype X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} (hT₁ : T₁.IsBinaryPhylogeneticXTree leaf₁)
    {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂} (hT₂ : T₂.IsPhylogeneticXTree leaf₂)
    (hcard : Fintype.card X ≤ 3) :
    Nonempty (XTreeIso T₁ leaf₁ T₂ leaf₂) := by
  classical
  have hfin₁ : Fintype V₁ := Fintype.ofFinite V₁
  have hfin₂ : Fintype V₂ := Fintype.ofFinite V₂
  have h1 := hT₁.ncard_internalVertices_add_two
  have h2 := hT₂.ncard_internalVertices_add_two_le
  by_cases hX2 : Fintype.card X = 2
  · have hi1 : T₁.internalVertices = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hi2 : T₂.internalVertices = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have hsurj₁ : Function.Surjective leaf₁ := fun v ↦ by
      rw [← Set.mem_range, ← hT₁.isTerminalVertex_iff_mem_range]
      by_contra hv
      have : v ∈ T₁.internalVertices := hv
      rw [hi1] at this; exact this
    have hsurj₂ : Function.Surjective leaf₂ := fun v ↦ by
      rw [← Set.mem_range, ← hT₂.isTerminalVertex_iff_mem_range]
      by_contra hv
      have : v ∈ T₂.internalVertices := hv
      rw [hi2] at this; exact this
    let e₁ : X ≃ V₁ := Equiv.ofBijective leaf₁ ⟨leaf₁.injective, hsurj₁⟩
    let e₂ : X ≃ V₂ := Equiv.ofBijective leaf₂ ⟨leaf₂.injective, hsurj₂⟩
    let e : V₁ ≃ V₂ := e₁.symm.trans e₂
    have he_leaf : ∀ x, e (leaf₁ x) = leaf₂ x := fun x ↦ by
      change e₂ (e₁.symm (e₁ x)) = e₂ x; simp
    have hadj₁ : ∀ x y : X, T₁.Adj (leaf₁ x) (leaf₁ y) ↔ x ≠ y := fun x y ↦ by
      refine ⟨fun h hxy ↦ h.ne (by rw [hxy]), fun hxy ↦ ?_⟩
      obtain ⟨z, hz, -⟩ := hT₁.isTerminalVertex_leaf x
      obtain ⟨z', rfl⟩ := hsurj₁ z
      have hxz' : z' ≠ x := fun h ↦ hz.ne (by rw [h])
      have hpair : ({x, y} : Finset X) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, hX2])
      have hz'_mem : z' ∈ ({x, y} : Finset X) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp hz'_mem with h | h
      · exact (hxz' h).elim
      · rw [Finset.mem_singleton] at h; exact h ▸ hz
    have hadj₂ : ∀ x y : X, T₂.Adj (leaf₂ x) (leaf₂ y) ↔ x ≠ y := fun x y ↦ by
      refine ⟨fun h hxy ↦ h.ne (by rw [hxy]), fun hxy ↦ ?_⟩
      obtain ⟨z, hz, -⟩ := hT₂.isTerminalVertex_leaf x
      obtain ⟨z', rfl⟩ := hsurj₂ z
      have hxz' : z' ≠ x := fun h ↦ hz.ne (by rw [h])
      have hpair : ({x, y} : Finset X) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, hX2])
      have hz'_mem : z' ∈ ({x, y} : Finset X) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp hz'_mem with h | h
      · exact (hxz' h).elim
      · rw [Finset.mem_singleton] at h; exact h ▸ hz
    refine ⟨⟨⟨e, fun {u v} ↦ ?_⟩, he_leaf⟩⟩
    obtain ⟨x, rfl⟩ := hsurj₁ u
    obtain ⟨y, rfl⟩ := hsurj₁ v
    rw [he_leaf, he_leaf, hadj₁, hadj₂]
  · have hX3 : Fintype.card X = 3 := by omega
    have hne₂ : Nonempty T₂.internalVertices := hT₂.nonempty_internalVertices (by omega)
    have hpos₂ : 1 ≤ T₂.internalVertices.ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_coe_sort.mp hne₂))
    obtain ⟨u₁, hu₁_eq⟩ := Set.ncard_eq_one.mp (show T₁.internalVertices.ncard = 1 by omega)
    obtain ⟨u₂, hu₂_eq⟩ := Set.ncard_eq_one.mp (show T₂.internalVertices.ncard = 1 by omega)
    have hu₁_nt : ¬T₁.IsTerminalVertex u₁ := by
      have : u₁ ∈ T₁.internalVertices := by rw [hu₁_eq]; simp
      exact this
    have hu₂_nt : ¬T₂.IsTerminalVertex u₂ := by
      have : u₂ ∈ T₂.internalVertices := by rw [hu₂_eq]; simp
      exact this
    have hu₁_adj : ∀ x : X, T₁.Adj u₁ (leaf₁ x) := fun x ↦ by
      obtain ⟨z, hz, -⟩ := hT₁.isTerminalVertex_leaf x
      have hz_nt : ¬T₁.IsTerminalVertex z := fun hterm ↦ by
        obtain ⟨y, rfl⟩ := (hT₁.isTerminalVertex_iff_mem_range z).mp hterm
        exact hT₁.toIsPhylogeneticXTree.leaf_not_adj_leaf (by omega) x y hz
      have hz_mem : z ∈ T₁.internalVertices := hz_nt
      rw [hu₁_eq, Set.mem_singleton_iff] at hz_mem
      exact hz_mem ▸ hz.symm
    have hu₂_adj : ∀ x : X, T₂.Adj u₂ (leaf₂ x) := fun x ↦ by
      obtain ⟨z, hz, -⟩ := hT₂.isTerminalVertex_leaf x
      have hz_nt : ¬T₂.IsTerminalVertex z := fun hterm ↦ by
        obtain ⟨y, rfl⟩ := (hT₂.isTerminalVertex_iff_mem_range z).mp hterm
        exact hT₂.leaf_not_adj_leaf (by omega) x y hz
      have hz_mem : z ∈ T₂.internalVertices := hz_nt
      rw [hu₂_eq, Set.mem_singleton_iff] at hz_mem
      exact hz_mem ▸ hz.symm
    have hV₁ : ∀ v : V₁, v = u₁ ∨ v ∈ Set.range leaf₁ := fun v ↦ by
      by_cases hv : T₁.IsTerminalVertex v
      · exact Or.inr ((hT₁.isTerminalVertex_iff_mem_range v).mp hv)
      · have : v ∈ T₁.internalVertices := hv
        rw [hu₁_eq, Set.mem_singleton_iff] at this
        exact Or.inl this
    have hV₂ : ∀ v : V₂, v = u₂ ∨ v ∈ Set.range leaf₂ := fun v ↦ by
      by_cases hv : T₂.IsTerminalVertex v
      · exact Or.inr ((hT₂.isTerminalVertex_iff_mem_range v).mp hv)
      · have : v ∈ T₂.internalVertices := hv
        rw [hu₂_eq, Set.mem_singleton_iff] at this
        exact Or.inl this
    let f : V₁ → V₂ := fun v ↦
      if hv : v ∈ Set.range leaf₁ then leaf₂ hv.choose else u₂
    let g : V₂ → V₁ := fun v ↦
      if hv : v ∈ Set.range leaf₂ then leaf₁ hv.choose else u₁
    have hf_leaf : ∀ x, f (leaf₁ x) = leaf₂ x := fun x ↦ by
      dsimp [f]
      rw [dite_eq_left ⟨x, rfl⟩]
      congr 1
      exact leaf₁.injective (Exists.choose_spec (⟨x, rfl⟩ : leaf₁ x ∈ Set.range leaf₁))
    have hg_leaf : ∀ x, g (leaf₂ x) = leaf₁ x := fun x ↦ by
      dsimp [g]
      rw [dite_eq_left ⟨x, rfl⟩]
      congr 1
      exact leaf₂.injective (Exists.choose_spec (⟨x, rfl⟩ : leaf₂ x ∈ Set.range leaf₂))
    have hf_u₁ : f u₁ = u₂ := by
      dsimp [f]
      exact dite_eq_right fun h ↦ hu₁_nt ((hT₁.isTerminalVertex_iff_mem_range u₁).mpr h)
    have hg_u₂ : g u₂ = u₁ := by
      dsimp [g]
      exact dite_eq_right fun h ↦ hu₂_nt ((hT₂.isTerminalVertex_iff_mem_range u₂).mpr h)
    let e : V₁ ≃ V₂ :=
      { toFun := f
        invFun := g
        left_inv := fun v ↦ by
          rcases hV₁ v with rfl | ⟨x, rfl⟩
          · rw [hf_u₁, hg_u₂]
          · rw [hf_leaf, hg_leaf]
        right_inv := fun v ↦ by
          rcases hV₂ v with rfl | ⟨x, rfl⟩
          · rw [hg_u₂, hf_u₁]
          · rw [hg_leaf, hf_leaf] }
    refine ⟨⟨⟨e, fun {v w} ↦ ?_⟩, hf_leaf⟩⟩
    rcases hV₁ v with rfl | ⟨x, rfl⟩ <;> rcases hV₁ w with rfl | ⟨y, rfl⟩
    · simp [e, hf_u₁]
    · simp [e, hf_u₁, hf_leaf, hu₁_adj, hu₂_adj]
    · simp [e, hf_u₁, hf_leaf, (hu₁_adj x).symm, (hu₂_adj x).symm]
    · simp [e, hf_leaf, hT₁.toIsPhylogeneticXTree.leaf_not_adj_leaf (by omega),
        hT₂.leaf_not_adj_leaf (by omega)]

private theorem IsBinaryPhylogeneticXTree.exists_cherry_of_four_le
    {V X : Type*} [Finite V] [Fintype X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hcard : 4 ≤ Fintype.card X) :
    ∃ (u w : V) (a b : X), a ≠ b ∧ T.Adj u w ∧ T.Adj u (leaf a) ∧ T.Adj u (leaf b) ∧
      ¬T.IsTerminalVertex u ∧ ¬T.IsTerminalVertex w ∧
      T.neighborSet u = {w, leaf a, leaf b} := by
  classical
  have hTreeH : T.internalTree.IsTree := hT.toIsPhylogeneticXTree.isTree_internalTree (by omega)
  have hcardH : 2 ≤ Nat.card T.internalVertices := by
    have := hT.ncard_internalVertices_add_two
    change 2 ≤ T.internalVertices.ncard
    omega
  have hfinH : Fintype T.internalVertices := Fintype.ofFinite _
  have hntH : Nontrivial T.internalVertices := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    rw [Nat.card_eq_fintype_card] at hcardH
    omega
  obtain ⟨u, _, -, hdu, -⟩ := hTreeH.exists_ne_and_degree_eq_one
  have hdu_ncard : (T.internalTree.neighborSet u).ncard = 1 := by
    rw [← T.internalTree.coe_neighborFinset u, Set.ncard_coe_finset,
      card_neighborFinset_eq_degree, hdu]
  obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdu_ncard
  have huw_H : T.internalTree.Adj u w := by
    have : w ∈ T.internalTree.neighborSet u := by rw [hw_eq]; simp
    exact this
  have hleaves_ncard : ({x : X | T.Adj u.val (leaf x)}).ncard = 2 := by
    have := hT.ncard_internalTree_neighborSet_add u
    omega
  obtain ⟨a, b, hab, hset_ab⟩ := Set.ncard_eq_two.mp hleaves_ncard
  have hua : T.Adj u.val (leaf a) := by
    have : a ∈ ({x : X | T.Adj u.val (leaf x)} : Set X) := by rw [hset_ab]; simp
    exact this
  have hub : T.Adj u.val (leaf b) := by
    have : b ∈ ({x : X | T.Adj u.val (leaf x)} : Set X) := by rw [hset_ab]; simp
    exact this
  refine ⟨u.val, w.val, a, b, hab, huw_H, hua, hub, u.property, w.property, ?_⟩
  ext z
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro huz
    by_cases hz : T.IsTerminalVertex z
    · obtain ⟨x, rfl⟩ := (hT.isTerminalVertex_iff_mem_range z).mp hz
      have hx : x ∈ ({a, b} : Set X) := by rw [← hset_ab]; exact huz
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · have hz_H : ⟨z, hz⟩ ∈ T.internalTree.neighborSet u := huz
      rw [hw_eq, Set.mem_singleton_iff] at hz_H
      exact Or.inl (congrArg Subtype.val hz_H)
  · rintro (rfl | rfl | rfl)
    · exact huw_H
    · exact hua
    · exact hub

private theorem IsTree.splitSide_subset_of_mem_splitSide {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v x y : V} (huv : T.Adj u v) (hxy : T.Adj x y)
    (hx : x ∈ hT.splitSide v u) (_hy : y ∈ hT.splitSide v u) (hdist : T.dist u y < T.dist u x) :
    hT.splitSide x y ⊆ hT.splitSide v u := by
  classical
  intro z hz
  have h1 : (T.deleteEdges {s(u, v)}).Reachable v x :=
    (hT.reachable_deleteEdges_singleton_iff_mem_splitSide huv x).2.mpr hx
  have h2 : (T.deleteEdges {s(u, v)}).Reachable x z := by
    have hxz : (T.deleteEdges {s(x, y)}).Reachable x z :=
      (hT.reachable_deleteEdges_singleton_iff_mem_splitSide hxy z).1.mpr hz
    obtain ⟨w⟩ := hxz
    let wT : T.Walk x z := w.map (Hom.ofLE (deleteEdges_le {s(x, y)}))
    refine ⟨wT.toDeleteEdges {s(u, v)} fun e he he_uv ↦ ?_⟩
    rw [Set.mem_singleton_iff] at he_uv
    have hu_in : u ∈ wT.support := by
      have hu_e : u ∈ e := by rw [he_uv]; simp
      exact Walk.fst_mem_support_of_mem_edges _ ((Sym2.other_spec hu_e).symm ▸ he)
    have hu_w : u ∈ w.support := by simpa [wT] using hu_in
    have hxu_reach : (T.deleteEdges {s(x, y)}).Reachable x u := ⟨w.takeUntil u hu_w⟩
    have hu_side : u ∈ hT.splitSide x y :=
      (hT.reachable_deleteEdges_singleton_iff_mem_splitSide hxy u).1.mp hxu_reach
    have hlt := (hT.mem_splitSide_iff_dist_lt hxy).mp hu_side
    omega
  exact (hT.reachable_deleteEdges_singleton_iff_mem_splitSide huv z).2.mp (h1.trans h2)

private theorem IsPhylogeneticXTree.cherry_in_target
    {V' X : Type*} [Finite V'] [Fintype X]
    {T' : SimpleGraph V'} {leaf' : X ↪ V'} (hT' : T'.IsPhylogeneticXTree leaf')
    {a b : X} (hab : a ≠ b) (hcard : 4 ≤ Fintype.card X)
    (hdisp : ∀ {c d : X} (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d),
      T'.DisplaysQuartet leaf' (Quartet.ofFour a b c d hab hcd hac had hbc hbd)) :
    ∃ (u' w' : V'), T'.Adj u' w' ∧ T'.Adj u' (leaf' a) ∧ T'.Adj u' (leaf' b) ∧
      ¬T'.IsTerminalVertex u' ∧ T'.neighborSet u' = {w', leaf' a, leaf' b} := by
  classical
  have htree' := hT'.isTree
  obtain ⟨u', hua', huniq_a⟩ := hT'.isTerminalVertex_leaf a
  obtain ⟨v', hvb', huniq_b⟩ := hT'.isTerminalVertex_leaf b
  have hu'_nt : ¬T'.IsTerminalVertex u' := fun hterm ↦ by
    obtain ⟨x, rfl⟩ := (hT'.isTerminalVertex_iff_mem_range u').mp hterm
    exact hT'.leaf_not_adj_leaf (by omega) a x hua'
  have hv'_nt : ¬T'.IsTerminalVertex v' := fun hterm ↦ by
    obtain ⟨x, rfl⟩ := (hT'.isTerminalVertex_iff_mem_range v').mp hterm
    exact hT'.leaf_not_adj_leaf (by omega) b x hvb'
  have hu'_eq_v' : u' = v' := by
    by_contra huv'
    let p := htree'.uniquePath u' v'
    have hp_ne : ¬p.Nil := Walk.not_nil_of_ne huv'
    let z₁ := p.snd
    have huz₁ : T'.Adj u' z₁ := p.adj_snd hp_ne
    have hz₁_ne_a : z₁ ≠ leaf' a := fun h ↦ by
      have hp_tail_ne : ¬p.tail.Nil := Walk.not_nil_of_ne fun hzv ↦
        hv'_nt (hzv ▸ (show T'.IsTerminalVertex z₁ from h ▸ hT'.isTerminalVertex_leaf a))
      have ht_snd : p.tail.snd = u' := by
        have hadj_a : T'.Adj (leaf' a) p.tail.snd := h ▸ p.tail.adj_snd hp_tail_ne
        exact (huniq_a p.tail.snd hadj_a).trans (huniq_a u' hua').symm
      have hnodup : p.support.Nodup := (htree'.uniquePath_isPath u' v').support_nodup
      rw [← Walk.cons_tail_eq p hp_ne, Walk.support_cons, List.nodup_cons] at hnodup
      have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
      rw [ht_snd] at hmem
      exact hnodup.1 hmem
    let q := htree'.uniquePath v' u'
    have hq_ne : ¬q.Nil := Walk.not_nil_of_ne (Ne.symm huv')
    let z₂ := q.snd
    have hvz₂ : T'.Adj v' z₂ := q.adj_snd hq_ne
    have hz₂_ne_b : z₂ ≠ leaf' b := fun h ↦ by
      have hq_tail_ne : ¬q.tail.Nil := Walk.not_nil_of_ne fun hzu ↦
        hu'_nt (hzu ▸ (show T'.IsTerminalVertex z₂ from h ▸ hT'.isTerminalVertex_leaf b))
      have ht_snd : q.tail.snd = v' := by
        have hadj_b : T'.Adj (leaf' b) q.tail.snd := h ▸ q.tail.adj_snd hq_tail_ne
        exact (huniq_b q.tail.snd hadj_b).trans (huniq_b v' hvb').symm
      have hnodup : q.support.Nodup := (htree'.uniquePath_isPath v' u').support_nodup
      rw [← Walk.cons_tail_eq q hq_ne, Walk.support_cons, List.nodup_cons] at hnodup
      have hmem : q.tail.snd ∈ q.tail.support := q.tail.getVert_mem_support 1
      rw [ht_snd] at hmem
      exact hnodup.1 hmem
    have hdu' : 3 ≤ (T'.neighborSet u').ncard :=
      hT'.three_le_ncard_neighborSet_of_not_terminal u' hu'_nt
    have hdv' : 3 ≤ (T'.neighborSet v').ncard :=
      hT'.three_le_ncard_neighborSet_of_not_terminal v' hv'_nt
    have hsub_u' : ({leaf' a, z₁} : Set V') ⊂ T'.neighborSet u' := by
      refine ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · rcases hy with rfl | rfl
        · exact hua'.symm
        · exact huz₁
      · have hle : ({leaf' a, z₁} : Set V').ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
        rw [heq] at hle; omega
    obtain ⟨t₁, ht₁_N, ht₁_not⟩ := Set.exists_of_ssubset hsub_u'
    have ht₁_a : t₁ ≠ leaf' a := fun h ↦ ht₁_not (Or.inl h)
    have ht₁_z₁ : t₁ ≠ z₁ := fun h ↦ ht₁_not (Or.inr h)
    have hsub_v' : ({leaf' b, z₂} : Set V') ⊂ T'.neighborSet v' := by
      refine ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
      · rcases hy with rfl | rfl
        · exact hvb'.symm
        · exact hvz₂
      · have hle : ({leaf' b, z₂} : Set V').ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
        rw [heq] at hle; omega
    obtain ⟨t₂, ht₂_N, ht₂_not⟩ := Set.exists_of_ssubset hsub_v'
    have ht₂_b : t₂ ≠ leaf' b := fun h ↦ ht₂_not (Or.inl h)
    have ht₂_z₂ : t₂ ≠ z₂ := fun h ↦ ht₂_not (Or.inr h)
    obtain ⟨c, hc_side⟩ := hT'.exists_leaf_mem_splitSide ht₁_N.symm
    obtain ⟨d, hd_side⟩ := hT'.exists_leaf_mem_splitSide ht₂_N.symm
    have ha_side : leaf' a ∈ htree'.splitSide u' z₁ :=
      htree'.mem_splitSide_of_adj_ne huz₁ hua'.symm hz₁_ne_a.symm
    have hc_u'z₁ : leaf' c ∈ htree'.splitSide u' z₁ := by
      have hdisj := htree'.disjoint_sector_of_isChild_ne
        (o := u') (u := u') (v₁ := t₁) (v₂ := z₁)
        ⟨ht₁_N, htree'.isAncestor_root u' t₁⟩ ⟨huz₁, htree'.isAncestor_root u' z₁⟩ ht₁_z₁
      rw [← htree'.compl_splitSide huz₁.symm, Set.mem_compl_iff]
      exact Set.disjoint_left.mp hdisj hc_side
    have ha_ne_c : a ≠ c := fun h ↦ by
      have hdisj := htree'.disjoint_sector_of_isChild_ne
        (o := u') (u := u') (v₁ := leaf' a) (v₂ := t₁)
        ⟨hua'.symm, htree'.isAncestor_root u' (leaf' a)⟩
        ⟨ht₁_N, htree'.isAncestor_root u' t₁⟩ ht₁_a.symm
      exact Set.disjoint_left.mp hdisj (htree'.self_mem_splitSide (leaf' a) u') (h ▸ hc_side)
    have hv'_z₁ : v' ∈ htree'.splitSide z₁ u' := by
      have hlen : p.length = T'.dist u' v' :=
        htree'.uniquePath_length_eq_dist u' v'
      have hp_cons : (Walk.cons huz₁ p.tail).IsPath :=
        (Walk.cons_tail_eq p hp_ne).symm ▸ htree'.uniquePath_isPath u' v'
      have htail_path : p.tail.IsPath := hp_cons.of_cons
      have hdist_z₁ : T'.dist z₁ v' = p.tail.length := by
        rw [← htree'.uniquePath_length_eq_dist z₁ v', ← htree'.uniquePath_eq_of_isPath htail_path]
      have hlt : T'.dist z₁ v' < T'.dist u' v' := by
        have hcons : p.length = p.tail.length + 1 := by
          conv_lhs => rw [← Walk.cons_tail_eq p hp_ne]
          rfl
        omega
      rw [htree'.mem_splitSide_iff_dist_lt huz₁.symm, T'.dist_comm (u := v'),
        T'.dist_comm (u := v')]
      exact hlt
    have hv'_sub : htree'.splitSide v' z₂ ⊆ htree'.splitSide z₁ u' := by
      by_cases hzv : z₂ = u'
      · have hu'v' : T'.Adj u' v' := hzv ▸ hvz₂.symm
        have hz₁_eq : z₁ = v' := by
          have h1 : (Walk.cons hu'v' Walk.nil : T'.Walk u' v').IsPath := by
            rw [Walk.isPath_def]; simp [hu'v'.ne]
          have hp_eq : p = Walk.cons hu'v' Walk.nil := (htree'.uniquePath_eq_of_isPath h1).symm
          simp [z₁, hp_eq]
        rw [hz₁_eq, hzv]
      · have hz₂_mem : z₂ ∈ htree'.splitSide z₁ u' := by
          have hz₂_sup : z₂ ∈ p.support := by
            have hz₂_q : z₂ ∈ q.support := q.getVert_mem_support 1
            have hrev : q.reverse = p := htree'.uniquePath_reverse v' u'
            rw [← hrev, Walk.support_reverse, List.mem_reverse]
            exact hz₂_q
          have hz₂_tail : z₂ ∈ p.tail.support := by
            change z₂ ∈ p.support at hz₂_sup
            rw [← Walk.cons_tail_eq p hp_ne, Walk.support_cons, List.mem_cons] at hz₂_sup
            exact hz₂_sup.resolve_left hzv
          have hp_cons : (Walk.cons huz₁ p.tail).IsPath :=
            (Walk.cons_tail_eq p hp_ne).symm ▸ htree'.uniquePath_isPath u' v'
          have hp_tail_path : p.tail.IsPath := hp_cons.of_cons
          have hdist_add := htree'.dist_add_dist_eq_of_mem_uniquePath_support
            (show z₂ ∈ (htree'.uniquePath z₁ v').support by
              rwa [← htree'.uniquePath_eq_of_isPath hp_tail_path])
          have hdist_uv := htree'.dist_add_dist_eq_of_mem_uniquePath_support hz₂_sup
          have hdist_z₁ : T'.dist u' z₁ = 1 := T'.dist_eq_one_iff_adj.mpr huz₁
          have hdist_uv' : T'.dist u' z₁ + T'.dist z₁ v' = T'.dist u' v' :=
            htree'.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support 1)
          rw [htree'.mem_splitSide_iff_dist_lt huz₁.symm, T'.dist_comm (u := z₂),
            T'.dist_comm (u := z₂)]
          omega
        have hdist_z₂ : T'.dist u' z₂ < T'.dist u' v' := by
          have hq_cons : (Walk.cons hvz₂ q.tail).IsPath :=
            (Walk.cons_tail_eq q hq_ne).symm ▸ htree'.uniquePath_isPath v' u'
          have hq_tail : q.tail.IsPath := hq_cons.of_cons
          have hlen_q : q.length = q.tail.length + 1 := by
            conv_lhs => rw [← Walk.cons_tail_eq q hq_ne]
            rfl
          have hd1 : T'.dist z₂ u' = q.tail.length := by
            rw [← htree'.uniquePath_length_eq_dist z₂ u', ← htree'.uniquePath_eq_of_isPath hq_tail]
          have hd2 : T'.dist v' u' = q.length := (htree'.uniquePath_length_eq_dist v' u').symm
          rw [T'.dist_comm (u := u') (v := z₂), T'.dist_comm (u := u') (v := v')]
          omega
        exact htree'.splitSide_subset_of_mem_splitSide huz₁ hvz₂ hv'_z₁ hz₂_mem hdist_z₂
    have hb_side : leaf' b ∈ htree'.splitSide z₁ u' :=
      hv'_sub (htree'.mem_splitSide_of_adj_ne hvz₂ hvb'.symm hz₂_ne_b.symm)
    have hd_v'z₂ : leaf' d ∈ htree'.splitSide v' z₂ := by
      have hdisj := htree'.disjoint_sector_of_isChild_ne
        (o := v') (u := v') (v₁ := t₂) (v₂ := z₂)
        ⟨ht₂_N, htree'.isAncestor_root v' t₂⟩ ⟨hvz₂, htree'.isAncestor_root v' z₂⟩ ht₂_z₂
      rw [← htree'.compl_splitSide hvz₂.symm, Set.mem_compl_iff]
      exact Set.disjoint_left.mp hdisj hd_side
    have hd_side' : leaf' d ∈ htree'.splitSide z₁ u' := hv'_sub hd_v'z₂
    have hb_ne_d : b ≠ d := fun h ↦ by
      have hdisj := htree'.disjoint_sector_of_isChild_ne
        (o := v') (u := v') (v₁ := leaf' b) (v₂ := t₂)
        ⟨hvb'.symm, htree'.isAncestor_root v' (leaf' b)⟩
        ⟨ht₂_N, htree'.isAncestor_root v' t₂⟩ ht₂_b.symm
      exact Set.disjoint_left.mp hdisj (htree'.self_mem_splitSide (leaf' b) v') (h ▸ hd_side)
    have hdisj_sides := htree'.disjoint_splitSide huz₁
    have hcd : c ≠ d := fun h ↦ Set.disjoint_left.mp hdisj_sides hc_u'z₁ (h ▸ hd_side')
    have had : a ≠ d := fun h ↦ Set.disjoint_left.mp hdisj_sides ha_side (h ▸ hd_side')
    have hbc : b ≠ c := fun h ↦ Set.disjoint_left.mp hdisj_sides hc_u'z₁ (h ▸ hb_side)
    have hdisp_ab := (displaysQuartet_ofFour_iff_disjoint_pathSubgraph htree'
      hab hcd ha_ne_c had hbc hb_ne_d).mp (hdisp hcd ha_ne_c had hbc hb_ne_d)
    have hu'_on_ab : u' ∈ (htree'.pathSubgraph (leaf' a) (leaf' b)).verts := by
      rw [htree'.mem_verts_pathSubgraph_iff]
      have hb_le : leaf' b ∉ htree'.splitSide u' z₁ :=
        fun h ↦ Set.disjoint_left.mp hdisj_sides h hb_side
      obtain ⟨x, y, hx, hy, hxy, hx_not, hy_in⟩ :=
        walk_exists_adj_not_pred_pred' (htree'.uniquePath (leaf' b) (leaf' a))
          (· ∈ htree'.splitSide u' z₁) hb_le ha_side
      rw [← Set.mem_compl_iff, htree'.compl_splitSide huz₁] at hx_not
      obtain ⟨rfl, rfl⟩ := htree'.eq_endpoints_of_adj_of_mem_splitSide huz₁ hxy.symm hy_in hx_not
      have hrev : (htree'.uniquePath (leaf' b) (leaf' a)).reverse =
          htree'.uniquePath (leaf' a) (leaf' b) := htree'.uniquePath_reverse _ _
      rw [← hrev, Walk.support_reverse, List.mem_reverse]
      exact hy
    have hu'_on_cd : u' ∈ (htree'.pathSubgraph (leaf' c) (leaf' d)).verts := by
      rw [htree'.mem_verts_pathSubgraph_iff]
      have hd_le : leaf' d ∉ htree'.splitSide u' z₁ :=
        fun h ↦ Set.disjoint_left.mp hdisj_sides h hd_side'
      obtain ⟨x, y, hx, hy, hxy, hx_not, hy_in⟩ :=
        walk_exists_adj_not_pred_pred' (htree'.uniquePath (leaf' d) (leaf' c))
          (· ∈ htree'.splitSide u' z₁) hd_le hc_u'z₁
      rw [← Set.mem_compl_iff, htree'.compl_splitSide huz₁] at hx_not
      obtain ⟨rfl, rfl⟩ := htree'.eq_endpoints_of_adj_of_mem_splitSide huz₁ hxy.symm hy_in hx_not
      have hrev : (htree'.uniquePath (leaf' d) (leaf' c)).reverse =
          htree'.uniquePath (leaf' c) (leaf' d) := htree'.uniquePath_reverse _ _
      rw [← hrev, Walk.support_reverse, List.mem_reverse]
      exact hy
    exact Set.disjoint_left.mp hdisp_ab hu'_on_ab hu'_on_cd
  subst hu'_eq_v'
  have hdu' : 3 ≤ (T'.neighborSet u').ncard :=
    hT'.three_le_ncard_neighborSet_of_not_terminal u' hu'_nt
  have hdiff_ne : (T'.neighborSet u' \ {leaf' a, leaf' b}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : (T'.neighborSet u').ncard ≤ 2 :=
      (Set.ncard_le_ncard hemp (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    omega
  obtain ⟨w', hw'_in⟩ := hdiff_ne
  have hsubsingle : (T'.neighborSet u' \ {leaf' a, leaf' b}).Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    by_contra ht₁₂
    obtain ⟨c, hc_side⟩ := hT'.exists_leaf_mem_splitSide ht₁.1.symm
    obtain ⟨d, hd_side⟩ := hT'.exists_leaf_mem_splitSide ht₂.1.symm
    have hdisj_child : ∀ {x y : V'}, T'.Adj u' x → T'.Adj u' y → x ≠ y →
        Disjoint (htree'.splitSide x u') (htree'.splitSide y u') := fun {x y} hx hy hxy ↦
      htree'.disjoint_sector_of_isChild_ne ⟨hx, htree'.isAncestor_root u' x⟩
        ⟨hy, htree'.isAncestor_root u' y⟩ hxy
    have ht₁_a : t₁ ≠ leaf' a := fun h ↦ ht₁.2 (Or.inl h)
    have ht₁_b : t₁ ≠ leaf' b := fun h ↦ ht₁.2 (Or.inr h)
    have ht₂_a : t₂ ≠ leaf' a := fun h ↦ ht₂.2 (Or.inl h)
    have ht₂_b : t₂ ≠ leaf' b := fun h ↦ ht₂.2 (Or.inr h)
    have hcd : c ≠ d := fun h ↦
      Set.disjoint_left.mp (hdisj_child ht₁.1 ht₂.1 ht₁₂) hc_side (h ▸ hd_side)
    have hac : a ≠ c := fun h ↦
      Set.disjoint_left.mp (hdisj_child hua'.symm ht₁.1 ht₁_a.symm)
        (htree'.self_mem_splitSide _ _) (h ▸ hc_side)
    have had : a ≠ d := fun h ↦
      Set.disjoint_left.mp (hdisj_child hua'.symm ht₂.1 ht₂_a.symm)
        (htree'.self_mem_splitSide _ _) (h ▸ hd_side)
    have hbc : b ≠ c := fun h ↦
      Set.disjoint_left.mp (hdisj_child hvb'.symm ht₁.1 ht₁_b.symm)
        (htree'.self_mem_splitSide _ _) (h ▸ hc_side)
    have hbd : b ≠ d := fun h ↦
      Set.disjoint_left.mp (hdisj_child hvb'.symm ht₂.1 ht₂_b.symm)
        (htree'.self_mem_splitSide _ _) (h ▸ hd_side)
    have hdisp_ab := (displaysQuartet_ofFour_iff_disjoint_pathSubgraph htree'
      hab hcd hac had hbc hbd).mp (hdisp hcd hac had hbc hbd)
    have hu'_ab : u' ∈ (htree'.pathSubgraph (leaf' a) (leaf' b)).verts := by
      rw [htree'.mem_verts_pathSubgraph_iff]
      let w_ab : T'.Walk (leaf' a) (leaf' b) := Walk.cons hua' (Walk.cons hvb'.symm Walk.nil)
      have hw_ab : w_ab.IsPath := by
        rw [Walk.isPath_def]
        simp [w_ab, hua'.ne, hvb'.ne.symm, leaf'.injective.ne hab]
      rw [← htree'.uniquePath_eq_of_isPath hw_ab]
      simp [w_ab]
    have hu'_cd : u' ∈ (htree'.pathSubgraph (leaf' c) (leaf' d)).verts := by
      rw [htree'.mem_verts_pathSubgraph_iff]
      have hd_not : leaf' d ∉ htree'.splitSide t₁ u' :=
        Set.disjoint_left.mp (hdisj_child ht₁.1 ht₂.1 ht₁₂).symm hd_side
      obtain ⟨x, y, hx, hy, hxy, hx_not, hy_in⟩ :=
        walk_exists_adj_not_pred_pred' (htree'.uniquePath (leaf' d) (leaf' c))
          (· ∈ htree'.splitSide t₁ u') hd_not hc_side
      rw [← Set.mem_compl_iff, htree'.compl_splitSide ht₁.1.symm] at hx_not
      obtain ⟨rfl, rfl⟩ :=
        htree'.eq_endpoints_of_adj_of_mem_splitSide ht₁.1.symm hxy.symm hy_in hx_not
      have hrev : (htree'.uniquePath (leaf' d) (leaf' c)).reverse =
          htree'.uniquePath (leaf' c) (leaf' d) := htree'.uniquePath_reverse _ _
      rw [← hrev, Walk.support_reverse, List.mem_reverse]
      exact hx
    exact Set.disjoint_left.mp hdisp_ab hu'_ab hu'_cd
  refine ⟨u', w', hw'_in.1, hua'.symm, hvb'.symm, hu'_nt, ?_⟩
  ext z
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hza : z = leaf' a
    · exact Or.inr (Or.inl hza)
    · by_cases hzb : z = leaf' b
      · exact Or.inr (Or.inr hzb)
      · exact Or.inl (hsubsingle ⟨hz, by simp [hza, hzb]⟩ hw'_in)
  · rintro (rfl | rfl | rfl)
    · exact hw'_in.1
    · exact hua'.symm
    · exact hvb'.symm

private theorem pruneCherry_properties {V X : Type*} [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf)
    {u w : V} {a b : X} (hab : a ≠ b) (huw : T.Adj u w)
    (hua : T.Adj u (leaf a)) (hub : T.Adj u (leaf b))
    (hu_nt : ¬T.IsTerminalVertex u) (hNu : T.neighborSet u = {w, leaf a, leaf b}) :
    let S : Set V := {v : V | v ≠ leaf a ∧ v ≠ leaf b}
    let X₀ := {x : X // x ≠ b}
    have huS : u ∈ S := ⟨hua.ne, hub.ne⟩
    let leaf₀ : X₀ ↪ S :=
      ⟨fun x ↦ if hx : x.val = a then ⟨u, huS⟩ else ⟨leaf x.val, fun h ↦ hx (leaf.injective h),
          fun h ↦ x.property (leaf.injective h)⟩,
        fun x y hxy ↦ by
          dsimp only at hxy
          split_ifs at hxy with hx hy hy
          · exact Subtype.ext (hx.trans hy.symm)
          · exfalso
            have : u = leaf y.val := congrArg Subtype.val hxy
            exact hu_nt (this ▸ hT.isTerminalVertex_leaf y.val)
          · exfalso
            have : leaf x.val = u := congrArg Subtype.val hxy
            exact hu_nt (this ▸ hT.isTerminalVertex_leaf x.val)
          · exact Subtype.ext (leaf.injective (congrArg Subtype.val hxy))⟩
    (T.induce S).IsPhylogeneticXTree leaf₀ ∧
      (∀ v : S, v.val ≠ u → ((T.induce S).neighborSet v).ncard = (T.neighborSet v.val).ncard) ∧
      (∀ q₀ : Quartet X₀,
        (T.induce S).DisplaysQuartet leaf₀ q₀ ↔
          T.DisplaysQuartet leaf (quartetMap ⟨Subtype.val, Subtype.val_injective⟩ q₀)) := by
  intro S X₀ huS leaf₀
  have htree := hT.isTree
  have hwa : w ≠ leaf a := fun h ↦ by
    have hle : (T.neighborSet u).ncard ≤ 2 := by
      rw [hNu, h]
      refine (Set.ncard_le_ncard (t := {leaf a, leaf b}) ?_
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      rintro z (rfl | rfl | rfl) <;> simp
    have := hT.three_le_ncard_neighborSet_of_not_terminal u hu_nt
    omega
  have hwb : w ≠ leaf b := fun h ↦ by
    have hle : (T.neighborSet u).ncard ≤ 2 := by
      rw [hNu, h]
      refine (Set.ncard_le_ncard (t := {leaf a, leaf b}) ?_
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      rintro z (rfl | rfl | rfl) <;> simp
    have := hT.three_le_ncard_neighborSet_of_not_terminal u hu_nt
    omega
  have hwS : w ∈ S := ⟨hwa, hwb⟩
  have hT₀_tree : (T.induce S).IsTree := by
    have hne : Nonempty S := ⟨⟨u, huS⟩⟩
    refine ⟨⟨?_⟩, htree.isAcyclic.induce S⟩
    exact htree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ by
      have hv_ab : v = leaf a ∨ v = leaf b := by
        by_contra h
        push Not at h
        exact hv h
      rcases hv_ab with rfl | rfl
      · exact (hT.isTerminalVertex_leaf a).subsingleton_neighborSet
      · exact (hT.isTerminalVertex_leaf b).subsingleton_neighborSet
  have hN_eq : ∀ v : S, v.val ≠ u →
      Subtype.val '' (T.induce S).neighborSet v = T.neighborSet v.val := fun v hvu ↦ by
    ext z
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨⟨?_, ?_⟩, hadj⟩⟩
    · intro hza
      obtain ⟨_, -, huniq⟩ := hT.isTerminalVertex_leaf a
      exact hvu ((huniq v.val (hza ▸ hadj.symm)).trans (huniq u hua.symm).symm)
    · intro hzb
      obtain ⟨_, -, huniq⟩ := hT.isTerminalVertex_leaf b
      exact hvu ((huniq v.val (hzb ▸ hadj.symm)).trans (huniq u hub.symm).symm)
  have hN_ncard : ∀ v : S, v.val ≠ u →
      ((T.induce S).neighborSet v).ncard = (T.neighborSet v.val).ncard := fun v hvu ↦ by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hN_eq v hvu]
  have hu_term : (T.induce S).IsTerminalVertex ⟨u, huS⟩ := by
    refine ⟨⟨w, hwS⟩, huw, fun z hz ↦ ?_⟩
    have hz_N : z.val ∈ T.neighborSet u := hz
    rw [hNu] at hz_N
    rcases hz_N with hzw | hza | hzb
    · exact Subtype.ext hzw
    · exact (z.property.1 hza).elim
    · exact (z.property.2 hzb).elim
  have hT₀_phylo : (T.induce S).IsPhylogeneticXTree leaf₀ := by
    refine ⟨hT₀_tree, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hvu : v.val = u
      · obtain rfl : v = ⟨u, huS⟩ := Subtype.ext hvu
        refine ⟨fun _ ↦ ⟨⟨a, hab⟩, by simp [leaf₀]⟩, fun _ ↦ hu_term⟩
      · have hterm_iff : (T.induce S).IsTerminalVertex v ↔ T.IsTerminalVertex v.val := by
          constructor
          · rintro ⟨z, hz, huniq⟩
            refine ⟨z.val, hz, fun y hy ↦ ?_⟩
            have hyS : y ∈ S := by
              have : y ∈ Subtype.val '' (T.induce S).neighborSet v := by rw [hN_eq v hvu]; exact hy
              obtain ⟨y', _, rfl⟩ := this; exact y'.property
            exact congrArg Subtype.val (huniq ⟨y, hyS⟩ hy)
          · rintro ⟨z, hz, huniq⟩
            have hzS : z ∈ S := by
              have : z ∈ Subtype.val '' (T.induce S).neighborSet v := by rw [hN_eq v hvu]; exact hz
              obtain ⟨z', _, rfl⟩ := this; exact z'.property
            exact ⟨⟨z, hzS⟩, hz, fun y hy ↦ Subtype.ext (huniq y.val hy)⟩
        rw [hterm_iff, hT.isTerminalVertex_iff_mem_range]
        constructor
        · rintro ⟨x, hx⟩
          have hxb : x ≠ b := fun h ↦ v.property.2 (hx.symm.trans (by rw [h]))
          have hxa : x ≠ a := fun h ↦ v.property.1 (hx.symm.trans (by rw [h]))
          exact ⟨⟨x, hxb⟩, Subtype.ext (by simp [leaf₀, hxa, hx])⟩
        · rintro ⟨x, hx⟩
          by_cases hxa : x.val = a
          · exfalso
            have : u = v.val := by simpa [leaf₀, hxa] using congrArg Subtype.val hx
            exact hvu this.symm
          · exact ⟨x.val, by simpa [leaf₀, hxa] using congrArg Subtype.val hx⟩
    · have hvu : v.val ≠ u := fun h ↦ by
        have hveq : v = ⟨u, huS⟩ := Subtype.ext h
        exact hv (hveq ▸ hu_term)
      rw [hN_ncard v hvu]
      refine hT.three_le_ncard_neighborSet_of_not_terminal v.val fun hterm ↦ hv ?_
      obtain ⟨z, hz, huniq⟩ := hterm
      have hzS : z ∈ S := by
        have : z ∈ Subtype.val '' (T.induce S).neighborSet v := by rw [hN_eq v hvu]; exact hz
        obtain ⟨z', _, rfl⟩ := this; exact z'.property
      exact ⟨⟨z, hzS⟩, hz, fun y hy ↦ Subtype.ext (huniq y.val hy)⟩
  refine ⟨hT₀_phylo, hN_ncard, fun q₀ ↦ ?_⟩
  obtain ⟨x₁, x₂, x₃, x₄, h12, h34, h13, h14, h23, h24, rfl⟩ := q₀.exists_ofFour
  rw [quartetMap_ofFour, displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT₀_tree,
    displaysQuartet_ofFour_iff_disjoint_pathSubgraph htree]
  have hpath_img : ∀ y z : X₀, y ≠ z →
      (htree.pathSubgraph (leaf y.val) (leaf z.val)).verts =
        if y.val = a ∨ z.val = a then
          insert (leaf a) (Subtype.val '' (hT₀_tree.pathSubgraph (leaf₀ y) (leaf₀ z)).verts)
        else Subtype.val '' (hT₀_tree.pathSubgraph (leaf₀ y) (leaf₀ z)).verts := by
    intro y z hyz
    let p₀ := hT₀_tree.uniquePath (leaf₀ y) (leaf₀ z)
    let p_emb : T.Walk (leaf₀ y).val (leaf₀ z).val := p₀.map (Embedding.induce S).toHom
    have hp_emb_path : p_emb.IsPath := (hT₀_tree.uniquePath_isPath _ _).map Subtype.val_injective
    have hsup_emb : {v : V | v ∈ p_emb.support} =
        Subtype.val '' (hT₀_tree.pathSubgraph (leaf₀ y) (leaf₀ z)).verts := by
      have hm : p_emb.support = p₀.support.map Subtype.val :=
        Walk.support_map (Embedding.induce S).toHom p₀
      ext v
      rw [Set.mem_ofPred_eq, hm, List.mem_map, Set.mem_image]
      simp only [hT₀_tree.mem_verts_pathSubgraph_iff]
      rfl
    have ha_not_sup : leaf a ∉ p_emb.support := fun h ↦ by
      have : leaf a ∈ Subtype.val '' (hT₀_tree.pathSubgraph (leaf₀ y) (leaf₀ z)).verts := by
        rw [← hsup_emb]; exact h
      obtain ⟨w₀, _, hw₀⟩ := this
      exact w₀.property.1 hw₀
    by_cases hy : y.val = a
    · have hz : z.val ≠ a := fun h ↦ hyz (Subtype.ext (hy.trans h.symm))
      have hly : (leaf₀ y).val = u := by simp [leaf₀, hy]
      have hlz : (leaf₀ z).val = leaf z.val := by simp [leaf₀, hz]
      have hcond : y.val = a ∨ z.val = a := Or.inl hy
      simp only [hcond, ↓reduceIte]
      let p_full : T.Walk (leaf y.val) (leaf z.val) :=
        Walk.cons (hy.symm ▸ hly.symm ▸ hua.symm) (p_emb.copy rfl hlz)
      have hp_full : p_full.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨by simpa [hy] using ha_not_sup, by simpa using hp_emb_path.support_nodup⟩
      have heq_full : p_full = htree.uniquePath (leaf y.val) (leaf z.val) :=
        htree.uniquePath_eq_of_isPath hp_full
      ext v
      rw [htree.mem_verts_pathSubgraph_iff, ← heq_full, ← hsup_emb]
      simp [p_full, hy]
    · by_cases hz : z.val = a
      · have hly : (leaf₀ y).val = leaf y.val := by simp [leaf₀, hy]
        have hlz : (leaf₀ z).val = u := by simp [leaf₀, hz]
        have hcond : y.val = a ∨ z.val = a := Or.inr hz
        simp only [hcond, ↓reduceIte]
        let p_rev : T.Walk (leaf z.val) (leaf y.val) :=
          Walk.cons (hz.symm ▸ hlz.symm ▸ hua.symm) (p_emb.reverse.copy rfl hly)
        have hp_rev : p_rev.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          refine ⟨by simpa [hz] using ha_not_sup,
            by simpa using hp_emb_path.reverse.support_nodup⟩
        have heq_rev : p_rev = htree.uniquePath (leaf z.val) (leaf y.val) :=
          htree.uniquePath_eq_of_isPath hp_rev
        have hrev_eq : htree.uniquePath (leaf y.val) (leaf z.val) = p_rev.reverse := by
          rw [← htree.uniquePath_reverse (leaf z.val) (leaf y.val), heq_rev]
        ext v
        rw [htree.mem_verts_pathSubgraph_iff, hrev_eq, Walk.support_reverse, List.mem_reverse,
          ← hsup_emb]
        simp [p_rev, hz]
      · have hly : (leaf₀ y).val = leaf y.val := by simp [leaf₀, hy]
        have hlz : (leaf₀ z).val = leaf z.val := by simp [leaf₀, hz]
        simp only [hy, hz, or_self, ↓reduceIte]
        have hp_eq : p_emb.copy hly hlz = htree.uniquePath (leaf y.val) (leaf z.val) :=
          htree.uniquePath_eq_of_isPath (by simpa using hp_emb_path)
        ext v
        rw [htree.mem_verts_pathSubgraph_iff, ← hp_eq, ← hsup_emb]
        simp
  change Disjoint (hT₀_tree.pathSubgraph (leaf₀ x₁) (leaf₀ x₂)).verts
      (hT₀_tree.pathSubgraph (leaf₀ x₃) (leaf₀ x₄)).verts ↔
    Disjoint (htree.pathSubgraph (leaf x₁.val) (leaf x₂.val)).verts
      (htree.pathSubgraph (leaf x₃.val) (leaf x₄.val)).verts
  rw [hpath_img x₁ x₂ h12, hpath_img x₃ x₄ h34]
  have hnot_la : ∀ s : Set S, leaf a ∉ Subtype.val '' s := fun s ⟨w₀, _, hw₀⟩ ↦ w₀.property.1 hw₀
  split_ifs with hL hR hR
  · exfalso
    rcases hL with h1 | h2 <;> rcases hR with h3 | h4
    · exact h13 (Subtype.ext (h1.trans h3.symm))
    · exact h14 (Subtype.ext (h1.trans h4.symm))
    · exact h23 (Subtype.ext (h2.trans h3.symm))
    · exact h24 (Subtype.ext (h2.trans h4.symm))
  · rw [Set.disjoint_insert_left, Set.disjoint_image_iff Subtype.val_injective]
    exact ⟨fun h ↦ ⟨hnot_la _, h⟩, fun h ↦ h.2⟩
  · rw [Set.disjoint_insert_right, Set.disjoint_image_iff Subtype.val_injective]
    exact ⟨fun h ↦ ⟨hnot_la _, h⟩, fun h ↦ h.2⟩
  · exact (Set.disjoint_image_iff Subtype.val_injective).symm

/-- **Quartet definitiveness (elimination form)**: if `(T, leaf)` is a finite binary phylogenetic
`X`-tree and `(T', leaf')` is any finite phylogenetic `X`-tree displaying every quartet displayed by
`(T, leaf)`, then `(T, leaf)` and `(T', leaf')` are `X`-tree isomorphic. -/
theorem IsBinaryPhylogeneticXTree.nonempty_xTreeIso_of_forall_displaysQuartet
    {V V' X : Type*} [Finite V] [Finite V'] [Finite X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    {T' : SimpleGraph V'} {leaf' : X ↪ V'} (hT' : T'.IsPhylogeneticXTree leaf')
    (hQ : ∀ q : Quartet X, T.DisplaysQuartet leaf q → T'.DisplaysQuartet leaf' q) :
    Nonempty (XTreeIso T leaf T' leaf') := by
  classical
  have : Fintype X := Fintype.ofFinite X
  suffices h : ∀ n : ℕ, ∀ {V₁ V₂ X₁ : Type} [Finite V₁] [Finite V₂] [Fintype X₁],
      Fintype.card X₁ = n →
      ∀ {T₁ : SimpleGraph V₁} {leaf₁ : X₁ ↪ V₁}, T₁.IsBinaryPhylogeneticXTree leaf₁ →
      ∀ {T₂ : SimpleGraph V₂} {leaf₂ : X₁ ↪ V₂}, T₂.IsPhylogeneticXTree leaf₂ →
      (∀ q : Quartet X₁, T₁.DisplaysQuartet leaf₁ q → T₂.DisplaysQuartet leaf₂ q) →
      Nonempty (XTreeIso T₁ leaf₁ T₂ leaf₂) by
    obtain ⟨T₁, leaf₁, ⟨iso₁⟩⟩ := exists_xTreeIso_fin_target' (T := T) (leaf := leaf)
    obtain ⟨T₂, leaf₂, ⟨iso₂⟩⟩ := exists_xTreeIso_fin_target' (T := T') (leaf := leaf')
    let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let leaf₁' : Fin (Fintype.card X) ↪ Fin (Nat.card V) := eX.symm.toEmbedding.trans leaf₁
    let leaf₂' : Fin (Fintype.card X) ↪ Fin (Nat.card V') := eX.symm.toEmbedding.trans leaf₂
    have hT₁ : T₁.IsBinaryPhylogeneticXTree leaf₁' := by
      have h1 := (iso₁.isBinaryPhylogeneticXTree_iff).mp hT
      refine ⟨⟨h1.isTree, fun v ↦ ?_, h1.three_le_ncard_neighborSet_of_not_terminal⟩,
        h1.ncard_neighborSet_eq_three_of_not_terminal⟩
      rw [h1.isTerminalVertex_iff_mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨eX x, by simpa [leaf₁'] using hx⟩,
        fun ⟨i, hi⟩ ↦ ⟨eX.symm i, hi⟩⟩
    have hT₂ : T₂.IsPhylogeneticXTree leaf₂' := by
      have h2 := (iso₂.isPhylogeneticXTree_iff).mp hT'
      refine ⟨h2.isTree, fun v ↦ ?_, h2.three_le_ncard_neighborSet_of_not_terminal⟩
      rw [h2.isTerminalVertex_iff_mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨eX x, by simpa [leaf₂'] using hx⟩,
        fun ⟨i, hi⟩ ↦ ⟨eX.symm i, hi⟩⟩
    have hQ' : ∀ q : Quartet (Fin (Fintype.card X)),
        T₁.DisplaysQuartet leaf₁' q → T₂.DisplaysQuartet leaf₂' q := fun q hq ↦ by
      obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl⟩ := q.exists_ofFour
      let qX : Quartet X := Quartet.ofFour (eX.symm a) (eX.symm b) (eX.symm c) (eX.symm d)
        (eX.symm.injective.ne hab) (eX.symm.injective.ne hcd) (eX.symm.injective.ne hac)
        (eX.symm.injective.ne had) (eX.symm.injective.ne hbc) (eX.symm.injective.ne hbd)
      have hq1 : T.DisplaysQuartet leaf qX := by
        rw [iso₁.displaysQuartet_iff,
          displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT₁.isTree]
        rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT₁.isTree] at hq
        exact hq
      have hq2 := (iso₂.displaysQuartet_iff).mp (hQ qX hq1)
      rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph hT₂.isTree] at hq2 ⊢
      exact hq2
    obtain ⟨f⟩ := h (Fintype.card X) (Fintype.card_fin _) hT₁ hT₂ hQ'
    have hfX : XTreeIso T₁ leaf₁ T₂ leaf₂ :=
      ⟨f.toRelIso, fun x ↦ by simpa [leaf₁', leaf₂'] using f.map_leaf (eX x)⟩
    exact ⟨(iso₁.trans hfX).trans iso₂.symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₁ V₂ X₁ _ _ _ hcard T₁ leaf₁ hT₁ T₂ leaf₂ hT₂ hQ₁₂
    by_cases hle3 : n ≤ 3
    · exact hT₁.nonempty_xTreeIso_of_card_le_three hT₂ (hcard ▸ hle3)
    · have hge4 : 4 ≤ Fintype.card X₁ := by omega
      obtain ⟨u, w, a, b, hab, huw, hua, hub, hu_nt, _, hNu⟩ :=
        hT₁.exists_cherry_of_four_le hge4
      have htree₁ := hT₁.isTree
      have hwa : w ≠ leaf₁ a := fun h ↦ by
        have hle : (T₁.neighborSet u).ncard ≤ 2 := by
          rw [hNu, h]
          refine (Set.ncard_le_ncard (t := {leaf₁ a, leaf₁ b}) ?_
            (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
          rintro z (rfl | rfl | rfl) <;> simp
        have := hT₁.ncard_neighborSet_eq_three_of_not_terminal u hu_nt; omega
      have hwb : w ≠ leaf₁ b := fun h ↦ by
        have hle : (T₁.neighborSet u).ncard ≤ 2 := by
          rw [hNu, h]
          refine (Set.ncard_le_ncard (t := {leaf₁ a, leaf₁ b}) ?_
            (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
          rintro z (rfl | rfl | rfl) <;> simp
        have := hT₁.ncard_neighborSet_eq_three_of_not_terminal u hu_nt; omega
      have hdisp_ab : ∀ {c d : X₁} (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
          (hbc : b ≠ c) (hbd : b ≠ d),
          T₂.DisplaysQuartet leaf₂ (Quartet.ofFour a b c d hab hcd hac had hbc hbd) := by
        intro c d hcd hac had hbc hbd
        refine hQ₁₂ _ ?_
        obtain ⟨_, _, _, hsplit_uw, _⟩ := htree₁.splitSide_three_partition huw hua hub
          hwa hwb (fun h ↦ hab (leaf₁.injective h)) hNu
        have hside_a : leaf₁ a ∈ htree₁.splitSide u w :=
          htree₁.mem_splitSide_of_adj_ne huw hua hwa.symm
        have hside_b : leaf₁ b ∈ htree₁.splitSide u w :=
          htree₁.mem_splitSide_of_adj_ne huw hub hwb.symm
        have hside_other : ∀ {x : X₁}, a ≠ x → b ≠ x → leaf₁ x ∈ htree₁.splitSide w u :=
          fun {x} hax hbx ↦ by
            rw [← htree₁.compl_splitSide huw, Set.mem_compl_iff, hsplit_uw]
            simp only [Set.mem_insert_iff, Set.mem_union, not_or]
            refine ⟨fun h ↦ hu_nt (h ▸ hT₁.isTerminalVertex_leaf x), ?_, ?_⟩
            · intro hxa
              have hsingle : htree₁.splitSide (leaf₁ a) u = {leaf₁ a} := by
                ext z
                refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ htree₁.self_mem_splitSide _ _⟩
                by_contra hne
                obtain ⟨c₀, ⟨hc₀, _⟩, -⟩ :=
                  (htree₁.mem_sector_ne_iff_existsUnique_child).mp ⟨hz, hne⟩
                obtain ⟨_, -, huniq⟩ := hT₁.isTerminalVertex_leaf a
                exact hc₀.ne_root ((huniq c₀ hc₀.adj).trans (huniq u hua.symm).symm)
              rw [hsingle, Set.mem_singleton_iff] at hxa
              exact hax (leaf₁.injective hxa.symm)
            · intro hxb
              have hsingle : htree₁.splitSide (leaf₁ b) u = {leaf₁ b} := by
                ext z
                refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ htree₁.self_mem_splitSide _ _⟩
                by_contra hne
                obtain ⟨c₀, ⟨hc₀, _⟩, -⟩ :=
                  (htree₁.mem_sector_ne_iff_existsUnique_child).mp ⟨hz, hne⟩
                obtain ⟨_, -, huniq⟩ := hT₁.isTerminalVertex_leaf b
                exact hc₀.ne_root ((huniq c₀ hc₀.adj).trans (huniq u hub.symm).symm)
              rw [hsingle, Set.mem_singleton_iff] at hxb
              exact hbx (leaf₁.injective hxb.symm)
        exact (htree₁.distinguishesEdge_ofFour_of_mem_splitSide hab hcd hac had hbc hbd huw
          hside_a hside_b (hside_other hac hbc) (hside_other had hbd)).displaysQuartet htree₁
      obtain ⟨u', w', hu'w', hu'a, hu'b, hu'_nt, hNu'⟩ :=
        hT₂.cherry_in_target hab hge4 hdisp_ab
      let S₁ : Set V₁ := {v : V₁ | v ≠ leaf₁ a ∧ v ≠ leaf₁ b}
      let S₂ : Set V₂ := {v : V₂ | v ≠ leaf₂ a ∧ v ≠ leaf₂ b}
      let X₀ := {x : X₁ // x ≠ b}
      have hu₁S : u ∈ S₁ := ⟨hua.ne, hub.ne⟩
      have hu₂S : u' ∈ S₂ := ⟨hu'a.ne, hu'b.ne⟩
      let leaf₁₀ : X₀ ↪ S₁ :=
        ⟨fun x ↦ if hx : x.val = a then ⟨u, hu₁S⟩ else ⟨leaf₁ x.val, fun h ↦ hx (leaf₁.injective h),
            fun h ↦ x.property (leaf₁.injective h)⟩,
          fun x y hxy ↦ by
            dsimp only at hxy
            split_ifs at hxy with hx hy hy
            · exact Subtype.ext (hx.trans hy.symm)
            · exfalso
              have hval : u = leaf₁ y.val := congrArg Subtype.val hxy
              exact hu_nt (hval ▸ hT₁.isTerminalVertex_leaf y.val)
            · exfalso
              have hval : leaf₁ x.val = u := congrArg Subtype.val hxy
              exact hu_nt (hval ▸ hT₁.isTerminalVertex_leaf x.val)
            · exact Subtype.ext (leaf₁.injective (congrArg Subtype.val hxy))⟩
      let leaf₂₀ : X₀ ↪ S₂ :=
        ⟨fun x ↦ if hx : x.val = a then ⟨u', hu₂S⟩
            else ⟨leaf₂ x.val, fun h ↦ hx (leaf₂.injective h),
              fun h ↦ x.property (leaf₂.injective h)⟩,
          fun x y hxy ↦ by
            dsimp only at hxy
            split_ifs at hxy with hx hy hy
            · exact Subtype.ext (hx.trans hy.symm)
            · exfalso
              have hval : u' = leaf₂ y.val := congrArg Subtype.val hxy
              exact hu'_nt (hval ▸ hT₂.isTerminalVertex_leaf y.val)
            · exfalso
              have hval : leaf₂ x.val = u' := congrArg Subtype.val hxy
              exact hu'_nt (hval ▸ hT₂.isTerminalVertex_leaf x.val)
            · exact Subtype.ext (leaf₂.injective (congrArg Subtype.val hxy))⟩
      obtain ⟨hT₁₀_phylo, hN₁_eq, hq₁_iff⟩ :=
        pruneCherry_properties hT₁.toIsPhylogeneticXTree hab huw hua hub hu_nt hNu
      obtain ⟨hT₂₀_phylo, _, hq₂_iff⟩ :=
        pruneCherry_properties hT₂ hab hu'w' hu'a hu'b hu'_nt hNu'
      have hT₁₀_bin : (T₁.induce S₁).IsBinaryPhylogeneticXTree leaf₁₀ := by
        refine ⟨hT₁₀_phylo, fun v hv ↦ ?_⟩
        have hvu : v.val ≠ u := fun h ↦ by
          have : v = leaf₁₀ ⟨a, hab⟩ := Subtype.ext (by simp [leaf₁₀, h])
          exact hv (this ▸ hT₁₀_phylo.isTerminalVertex_leaf ⟨a, hab⟩)
        rw [hN₁_eq v hvu]
        refine hT₁.ncard_neighborSet_eq_three_of_not_terminal v.val fun hterm ↦ hv ?_
        obtain ⟨x, hx⟩ := (hT₁.isTerminalVertex_iff_mem_range v.val).mp hterm
        have hxb : x ≠ b := fun h ↦ v.property.2 (hx.symm.trans (by rw [h]))
        have hxa : x ≠ a := fun h ↦ v.property.1 (hx.symm.trans (by rw [h]))
        have : v = leaf₁₀ ⟨x, hxb⟩ := Subtype.ext (by simp [leaf₁₀, hxa, hx])
        exact this ▸ hT₁₀_phylo.isTerminalVertex_leaf ⟨x, hxb⟩
      have hcard₀ : Fintype.card X₀ < n := by
        have h : Fintype.card X₀ = Fintype.card X₁ - 1 := by
          have h0 := Fintype.card_subtype_compl (fun x : X₁ ↦ x = b)
          rw [Fintype.card_subtype_eq b] at h0
          convert h0
        omega
      obtain ⟨iso₀⟩ := ih (Fintype.card X₀) hcard₀ rfl hT₁₀_bin hT₂₀_phylo fun q₀ hq₀ ↦
        (hq₂_iff q₀).mpr (hQ₁₂ _ ((hq₁_iff q₀).mp hq₀))
      have hiso₀_u : (iso₀ ⟨u, hu₁S⟩).val = u' := by
        have h1 : (⟨u, hu₁S⟩ : S₁) = leaf₁₀ ⟨a, hab⟩ := Subtype.ext (by simp [leaf₁₀])
        rw [h1, iso₀.apply_leaf]
        simp
      let f : V₁ → V₂ := fun v ↦
        if hva : v = leaf₁ a then leaf₂ a
        else if hvb : v = leaf₁ b then leaf₂ b
        else (iso₀ ⟨v, ⟨hva, hvb⟩⟩).val
      let g : V₂ → V₁ := fun v ↦
        if hva : v = leaf₂ a then leaf₁ a
        else if hvb : v = leaf₂ b then leaf₁ b
        else (iso₀.symm ⟨v, ⟨hva, hvb⟩⟩).val
      have hlab₁ : leaf₁ a ≠ leaf₁ b := fun h ↦ hab (leaf₁.injective h)
      have hlab₂ : leaf₂ a ≠ leaf₂ b := fun h ↦ hab (leaf₂.injective h)
      have hf_a : f (leaf₁ a) = leaf₂ a := by simp [f]
      have hf_b : f (leaf₁ b) = leaf₂ b := by simp [f, hlab₁.symm]
      have hf_S : ∀ v : S₁, f v.val = (iso₀ v).val := fun v ↦ by
        simp [f, v.property.1, v.property.2]
      have hg_a : g (leaf₂ a) = leaf₁ a := by simp [g]
      have hg_b : g (leaf₂ b) = leaf₁ b := by simp [g, hlab₂.symm]
      have hg_S : ∀ v : S₂, g v.val = (iso₀.symm v).val := fun v ↦ by
        simp [g, v.property.1, v.property.2]
      let e : V₁ ≃ V₂ :=
        { toFun := f
          invFun := g
          left_inv := fun v ↦ by
            by_cases hva : v = leaf₁ a
            · subst hva; rw [hf_a, hg_a]
            · by_cases hvb : v = leaf₁ b
              · subst hvb; rw [hf_b, hg_b]
              · have hvS : v ∈ S₁ := ⟨hva, hvb⟩
                rw [hf_S ⟨v, hvS⟩, hg_S (iso₀ ⟨v, hvS⟩)]
                simp
          right_inv := fun v ↦ by
            by_cases hva : v = leaf₂ a
            · subst hva; rw [hg_a, hf_a]
            · by_cases hvb : v = leaf₂ b
              · subst hvb; rw [hg_b, hf_b]
              · have hvS : v ∈ S₂ := ⟨hva, hvb⟩
                rw [hg_S ⟨v, hvS⟩, hf_S (iso₀.symm ⟨v, hvS⟩)]
                simp }
      have he_leaf : ∀ x : X₁, e (leaf₁ x) = leaf₂ x := fun x ↦ by
        by_cases hxa : x = a
        · subst hxa; exact hf_a
        · by_cases hxb : x = b
          · subst hxb; exact hf_b
          · have hxS : leaf₁ x ∈ S₁ := ⟨fun h ↦ hxa (leaf₁.injective h),
              fun h ↦ hxb (leaf₁.injective h)⟩
            have h1 : (⟨leaf₁ x, hxS⟩ : S₁) = leaf₁₀ ⟨x, hxb⟩ :=
              Subtype.ext (by simp [leaf₁₀, hxa])
            change f (leaf₁ x) = leaf₂ x
            rw [hf_S ⟨leaf₁ x, hxS⟩, h1, iso₀.apply_leaf]
            simp [hxa]
      have huniq₁_a : ∀ z : V₁, T₁.Adj (leaf₁ a) z ↔ z = u := fun z ↦
        ⟨fun hz ↦ by
          obtain ⟨_, -, hq⟩ := hT₁.isTerminalVertex_leaf a
          exact (hq z hz).trans (hq u hua.symm).symm,
         fun h ↦ h ▸ hua.symm⟩
      have huniq₁_b : ∀ z : V₁, T₁.Adj (leaf₁ b) z ↔ z = u := fun z ↦
        ⟨fun hz ↦ by
          obtain ⟨_, -, hq⟩ := hT₁.isTerminalVertex_leaf b
          exact (hq z hz).trans (hq u hub.symm).symm,
         fun h ↦ h ▸ hub.symm⟩
      have huniq₂_a : ∀ z : V₂, T₂.Adj (leaf₂ a) z ↔ z = u' := fun z ↦
        ⟨fun hz ↦ by
          obtain ⟨_, -, hq⟩ := hT₂.isTerminalVertex_leaf a
          exact (hq z hz).trans (hq u' hu'a.symm).symm,
         fun h ↦ h ▸ hu'a.symm⟩
      have huniq₂_b : ∀ z : V₂, T₂.Adj (leaf₂ b) z ↔ z = u' := fun z ↦
        ⟨fun hz ↦ by
          obtain ⟨_, -, hq⟩ := hT₂.isTerminalVertex_leaf b
          exact (hq z hz).trans (hq u' hu'b.symm).symm,
         fun h ↦ h ▸ hu'b.symm⟩
      have he_u_iff : ∀ v : V₁, e v = u' ↔ v = u := fun v ↦ by
        have heu : e u = u' := (hf_S ⟨u, hu₁S⟩).trans hiso₀_u
        exact ⟨fun h ↦ e.injective (h.trans heu.symm), fun h ↦ h ▸ heu⟩
      refine ⟨⟨⟨e, fun {x y} ↦ ?_⟩, he_leaf⟩⟩
      by_cases hxa : x = leaf₁ a
      · subst hxa
        change T₂.Adj (f (leaf₁ a)) (e y) ↔ T₁.Adj (leaf₁ a) y
        rw [hf_a, huniq₂_a, huniq₁_a, he_u_iff]
      · by_cases hxb : x = leaf₁ b
        · subst hxb
          change T₂.Adj (f (leaf₁ b)) (e y) ↔ T₁.Adj (leaf₁ b) y
          rw [hf_b, huniq₂_b, huniq₁_b, he_u_iff]
        · by_cases hya : y = leaf₁ a
          · subst hya
            change T₂.Adj (e x) (f (leaf₁ a)) ↔ T₁.Adj x (leaf₁ a)
            rw [hf_a, T₂.adj_comm, T₁.adj_comm, huniq₂_a, huniq₁_a, he_u_iff]
          · by_cases hyb : y = leaf₁ b
            · subst hyb
              change T₂.Adj (e x) (f (leaf₁ b)) ↔ T₁.Adj x (leaf₁ b)
              rw [hf_b, T₂.adj_comm, T₁.adj_comm, huniq₂_b, huniq₁_b, he_u_iff]
            · change T₂.Adj (f x) (f y) ↔ T₁.Adj x y
              rw [hf_S ⟨x, hxa, hxb⟩, hf_S ⟨y, hya, hyb⟩]
              exact iso₀.map_adj_iff

/-- **Quartet definitiveness**: every finite binary phylogenetic `X`-tree is defined among all
finite phylogenetic `X`-trees by the set of quartets it displays. -/
theorem IsBinaryPhylogeneticXTree.definesByAllQuartets {V X : Type*} [Finite V] [Finite X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf) :
    T.DefinesByQuartets leaf {q : Quartet X | T.DisplaysQuartet leaf q} :=
  (definesByQuartets_def _ _ _).mpr
    ⟨fun _ hq ↦ hq, fun hT' hQ' ↦ hT.nonempty_xTreeIso_of_forall_displaysQuartet hT' hQ'⟩

end QuartetDefinitiveness

/-! ### 2. Concrete Quartet-Definability Witnesses -/

section Witnesses

private theorem quartet_fin4_cases (q : Quartet (Fin 4)) :
    q = Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) ∨
      q = Quartet.ofFour (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) ∨
      q = Quartet.ofFour (0 : Fin 4) 3 1 2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) := by
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd, rfl⟩ := q.exists_ofFour
  have hsym : s(s(a, b), s(c, d)) = s(s((0 : Fin 4), 1), s(2, 3)) ∨
      s(s(a, b), s(c, d)) = s(s((0 : Fin 4), 2), s(1, 3)) ∨
      s(s(a, b), s(c, d)) = s(s((0 : Fin 4), 3), s(1, 2)) := by
    revert a b c d hab hcd hac had hbc hbd
    decide
  rcases hsym with h | h | h
  · left; exact Quartet.ext h
  · right; left; exact Quartet.ext h
  · right; right; exact Quartet.ext h

/-- Positive witness: `{01 | 23}` defines `(quartetTree, quartetLeaf)` among all phylogenetic
`Fin 4`-trees. -/
theorem definesByQuartets_quartetTree :
    quartetTree.DefinesByQuartets quartetLeaf
      {Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)} := by
  let q₀ : Quartet (Fin 4) :=
    Quartet.ofFour (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  change quartetTree.DefinesByQuartets quartetLeaf {q₀}
  rw [definesByQuartets_def]
  refine ⟨fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact displaysQuartet_quartetTree,
    fun {V'} _ {T'} {leaf'} hT' hQ' ↦ ?_⟩
  have hdisp : T'.DisplaysQuartet leaf' q₀ := hQ' _ rfl
  refine isBinaryPhylogeneticXTree_quartetTree.nonempty_xTreeIso_of_forall_displaysQuartet hT'
    fun q hq ↦ ?_
  have hnot_03 : ¬quartetTree.DisplaysQuartet quartetLeaf
      (Quartet.ofFour (0 : Fin 4) 3 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)) := by
    intro h03
    rw [displaysQuartet_ofFour_iff_disjoint_pathSubgraph isTree_quartetTree] at h03
    have h0 : (0 : Fin 6) ∈ (isTree_quartetTree.pathSubgraph (quartetLeaf 0)
        (quartetLeaf 3)).verts := by
      rw [IsTree.mem_verts_pathSubgraph_iff]
      let w : quartetTree.Walk (2 : Fin 6) 5 :=
        Walk.cons (v := (0 : Fin 6)) (by decide)
          (Walk.cons (v := (1 : Fin 6)) (by decide) (Walk.cons (by decide) Walk.nil))
      have hw : w.IsPath := by rw [Walk.isPath_def]; decide
      have heq := isTree_quartetTree.uniquePath_eq_of_isPath hw
      change (0 : Fin 6) ∈ (isTree_quartetTree.uniquePath (2 : Fin 6) 5).support
      rw [← heq]; decide
    have h0' : (0 : Fin 6) ∈ (isTree_quartetTree.pathSubgraph (quartetLeaf 1)
        (quartetLeaf 2)).verts := by
      rw [IsTree.mem_verts_pathSubgraph_iff]
      let w : quartetTree.Walk (3 : Fin 6) 4 :=
        Walk.cons (v := (0 : Fin 6)) (by decide)
          (Walk.cons (v := (1 : Fin 6)) (by decide) (Walk.cons (by decide) Walk.nil))
      have hw : w.IsPath := by rw [Walk.isPath_def]; decide
      have heq := isTree_quartetTree.uniquePath_eq_of_isPath hw
      change (0 : Fin 6) ∈ (isTree_quartetTree.uniquePath (3 : Fin 6) 4).support
      rw [← heq]; decide
    exact Set.disjoint_left.mp h03 h0 h0'
  rcases quartet_fin4_cases q with rfl | rfl | rfl
  · exact hdisp
  · exact (not_displaysQuartet_quartetTree hq).elim
  · exact (hnot_03 hq).elim

/-- Negative witness: `∅` does not define `(quartetTree, quartetLeaf)`. -/
theorem not_definesByQuartets_empty_quartetTree :
    ¬quartetTree.DefinesByQuartets quartetLeaf ∅ := by
  intro hdef
  obtain ⟨iso⟩ := hdef.nonempty_xTreeIso isPhylogeneticXTree_clawGraph_four
    (fun _ h ↦ (Set.notMem_empty _ h).elim)
  exact not_isBinaryPhylogeneticXTree_clawGraph_four
    ((iso.isBinaryPhylogeneticXTree_iff).mp isBinaryPhylogeneticXTree_quartetTree)

end Witnesses

end SimpleGraph

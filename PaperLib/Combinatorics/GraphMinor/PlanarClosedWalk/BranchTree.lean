module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TreeLifting

/-!
# Partition Trees and Subtree Branch Contractions

This module develops the structural theory of canonical partition trees `(T, R)` of locally
finite, quasi-transitive graphs `H`:

1. **Partition trees and branch sides**: `branchSide`, `cutEdges`, `IsPartitionTree`,
   `IsCanonicalPartitionTree`, and finiteness of `Aut(H)`-orbits on directed tree edges
   (`finite_directedEdge_orbits`) and tree vertices (`finite_tree_orbits`).
2. **Subtree branch contractions**: `SubtreeVertex`, `subtreeBranch`, `subtreeContract`,
   `branchContract`, exact contraction minor status (`isMinor_subtreeContract`,
   `isMinor_branchContract`), local finiteness (`locallyFiniteSubtreeContract`), quasi-transitivity
   at single nodes (`isQuasiTransitive_branchContract`), isomorphism along `Aut(H)`
   (`branchContractIso`), and uniform cut-boundary diameter bounds (`exists_cut_diam_bound`).
-/

@[expose] public section

namespace SimpleGraph

section PartitionTree

variable {V I : Type*}

/-- The vertex union `B(a, c) = ⋃_{t ∈ treeSide T a c} R t` on the `a`-side of tree edge
`(a, c)`. -/
def branchSide (T : SimpleGraph I) (R : I → Set V) (a c : I) : Set V :=
  ⋃ t ∈ treeSide T a c, R t

/-- The directed edge-cut `∂_H B(a, c)` of `H`-edges crossing from `branchSide T R a c` to
`branchSide T R c a`. -/
def cutEdges (H : SimpleGraph V) (T : SimpleGraph I) (R : I → Set V) (a c : I) : Set (V × V) :=
  {p | H.Adj p.1 p.2 ∧ p.1 ∈ branchSide T R a c ∧ p.2 ∈ branchSide T R c a}

/-- A *partition tree* `(T, R)` of `H` partitions `V` into pairwise disjoint sets `{R t}_{t ∈ I}`
indexed by a tree `T` so that every directed tree edge `T.Adj a c` induces a connected branch side
`branchSide T R a c` with a finite, nonempty edge-cut `cutEdges H T R a c`. -/
structure IsPartitionTree (H : SimpleGraph V) (T : SimpleGraph I) (R : I → Set V) : Prop where
  isTree : T.IsTree
  iUnion_eq_univ : ⋃ t : I, R t = Set.univ
  pairwise_disjoint : Pairwise (fun t₁ t₂ ↦ Disjoint (R t₁) (R t₂))
  connected_branch : ∀ ⦃a c : I⦄, T.Adj a c → (H.induce (branchSide T R a c)).Connected
  finite_cut : ∀ ⦃a c : I⦄, T.Adj a c → (cutEdges H T R a c).Finite
  nonempty_cut : ∀ ⦃a c : I⦄, T.Adj a c → (cutEdges H T R a c).Nonempty

/-- An `Aut(H)`-canonical partition tree `(T, R)`. -/
def IsCanonicalPartitionTree (H : SimpleGraph V) (T : SimpleGraph I) (R : I → Set V) : Prop :=
  H.IsPartitionTree T R ∧
  ∃ (_ : MulAction (H ≃g H) I), T.IsIsometricAction (H ≃g H) ∧
    ∀ (g : H ≃g H) (t : I), R (g • t) = (g : V → V) '' R t

@[simp] lemma mem_branchSide_iff {T : SimpleGraph I} {R : I → Set V} {a c : I} {v : V} :
    v ∈ branchSide T R a c ↔ ∃ t ∈ treeSide T a c, v ∈ R t := by
  simp only [branchSide, Set.mem_iUnion, exists_prop]

@[simp] lemma mem_cutEdges_iff {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    {a c : I} {p : V × V} :
    p ∈ cutEdges H T R a c ↔
      H.Adj p.1 p.2 ∧ p.1 ∈ branchSide T R a c ∧ p.2 ∈ branchSide T R c a :=
  Iff.rfl

theorem IsPartitionTree.exists_unique_part {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    (hPT : H.IsPartitionTree T R) (v : V) : ∃! t : I, v ∈ R t := by
  have hv : v ∈ ⋃ t : I, R t := hPT.iUnion_eq_univ ▸ Set.mem_univ v
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hv
  exact ⟨t, ht, fun s hs ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hPT.pairwise_disjoint hne) hs ht⟩

theorem IsPartitionTree.disjoint_branchSide {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    (hPT : H.IsPartitionTree T R) {a c : I} (hac : T.Adj a c) :
    Disjoint (branchSide T R a c) (branchSide T R c a) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  obtain ⟨t₁, ht₁, hv₁⟩ := mem_branchSide_iff.mp h1
  obtain ⟨t₂, ht₂, hv₂⟩ := mem_branchSide_iff.mp h2
  have heq : t₁ = t₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (hPT.pairwise_disjoint hne) hv₁ hv₂
  exact Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hac) ht₁ (heq ▸ ht₂)

theorem IsPartitionTree.branchSide_union_eq_univ {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) {a c : I} (hac : T.Adj a c) :
    branchSide T R a c ∪ branchSide T R c a = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨t, ht, _⟩ := hPT.exists_unique_part v
  have hmem : t ∈ treeSide T a c ∪ treeSide T c a :=
    hPT.isTree.treeSide_union_eq_univ hac ▸ Set.mem_univ t
  exact hmem.elim (fun h ↦ .inl (mem_branchSide_iff.mpr ⟨t, h, ht⟩))
    (fun h ↦ .inr (mem_branchSide_iff.mpr ⟨t, h, ht⟩))

lemma IsTree.treeSide_subset_of_adj {T : SimpleGraph I} (hT : T.IsTree)
    {a b c d : I} (hab : T.Adj a b) (hcd : T.Adj c d)
    (_hc : c ∈ treeSide T a b) (hd : d ∈ treeSide T a b) (hba : b ∈ treeSide T c d) :
    treeSide T d c ⊆ treeSide T a b := by
  classical
  intro z hz
  rw [mem_treeSide_iff] at hz hd hba ⊢
  obtain ⟨w⟩ := hz
  have hnot_ab : s(a, b) ∉ (w.map (Hom.ofLE (deleteEdges_le _))).edges := by
    intro hm
    have hb_supp := Walk.snd_mem_support_of_mem_edges _ hm
    rw [Walk.support_map] at hb_supp
    obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp hb_supp
    have hu_eq' : u = b := hu_eq
    have hb_w : b ∈ w.support := by subst hu_eq'; exact hu
    have hb_side : b ∈ treeSide T d c := ⟨w.takeUntil b hb_w⟩
    exact Set.disjoint_left.mp (hT.disjoint_treeSide hcd) hba hb_side
  exact hd.trans (reachable_deleteEdges_iff_exists_walk.mpr
    ⟨w.map (Hom.ofLE (deleteEdges_le _)), hnot_ab⟩)

/-- For any `u, v ∈ V`, only finitely many directed tree edges `(a, c)` separate `u` from `v`. -/
theorem IsPartitionTree.finite_separating_edges {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) (u v : V) :
    {e : I × I | T.Adj e.1 e.2 ∧ u ∈ branchSide T R e.1 e.2 ∧
      v ∈ branchSide T R e.2 e.1}.Finite := by
  classical
  obtain ⟨t₁, ht₁, huniq₁⟩ := hPT.exists_unique_part u
  obtain ⟨t₂, ht₂, huniq₂⟩ := hPT.exists_unique_part v
  obtain ⟨p, -, -⟩ := hPT.isTree.existsUnique_path t₁ t₂
  refine ((List.finite_toSet p.support).prod (List.finite_toSet p.support)).subset
    fun ⟨a, c⟩ ⟨hac, hu, hv⟩ ↦ ?_
  obtain ⟨s₁, hs₁, hus₁⟩ := mem_branchSide_iff.mp hu
  obtain ⟨s₂, hs₂, hvs₂⟩ := mem_branchSide_iff.mp hv
  have heq₁ : s₁ = t₁ := huniq₁ s₁ hus₁
  have heq₂ : s₂ = t₂ := huniq₂ s₂ hvs₂
  subst heq₁; subst heq₂
  have hedge : s(a, c) ∈ p.edges := by
    by_contra hnot
    have hreach : (T.deleteEdges {s(a, c)}).Reachable s₁ s₂ :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hnot⟩
    have hs₂_in : s₂ ∈ treeSide T a c := (mem_treeSide_iff.mp hs₁).trans hreach
    exact Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hac) hs₂_in hs₂
  exact ⟨Walk.fst_mem_support_of_mem_edges p hedge, Walk.snd_mem_support_of_mem_edges p hedge⟩

lemma IsCanonicalPartitionTree.branchSide_smul {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (t : I), R (g • t) = (g : V → V) '' R t)
    (g : H ≃g H) (a c : I) :
    branchSide T R (g • a) (g • c) = (g : V → V) '' branchSide T R a c := by
  ext v
  simp only [mem_branchSide_iff, Set.mem_image]
  constructor
  · rintro ⟨t, ht, hvt⟩
    have ht' : g⁻¹ • t ∈ treeSide T a c := by
      rw [mem_treeSide_iff] at ht ⊢
      obtain ⟨w⟩ := ht
      let e := T.mulActionIso g⁻¹
      have hr : (T.deleteEdges {s(a, c)}).Reachable (e (g • a)) (e t) := by
        refine reachable_deleteEdges_iff_exists_walk.mpr
          ⟨(w.map (Hom.ofLE (deleteEdges_le _))).map e.toHom, fun hm ↦ ?_⟩
        rw [Walk.edges_map, Walk.edges_map, List.mem_map] at hm
        obtain ⟨ed, hed, hed_eq⟩ := hm
        rw [List.mem_map] at hed
        obtain ⟨ed₀, hed₀, rfl⟩ := hed
        have hbad : ed₀ ≠ s(g • a, g • c) := fun h0 ↦ by
          have hm0 := Walk.edges_subset_edgeSet w hed₀
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hm0
          exact hm0.2 h0
        apply hbad
        rcases ed₀ with ⟨x, y⟩
        change s(g⁻¹ • x, g⁻¹ • y) = s(a, c) at hed_eq
        rw [Sym2.eq_iff] at hed_eq ⊢
        rcases hed_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by rw [← h1, smul_inv_smul], by rw [← h2, smul_inv_smul]⟩
        · exact .inr ⟨by rw [← h1, smul_inv_smul], by rw [← h2, smul_inv_smul]⟩
      simpa [e] using hr
    have hv1 : v ∈ (g : V → V) '' R (g⁻¹ • t) := by
      rw [← hequiv g (g⁻¹ • t), smul_inv_smul]; exact hvt
    rcases hv1 with ⟨u, hu, rfl⟩
    exact ⟨u, ⟨g⁻¹ • t, ht', hu⟩, rfl⟩
  · rintro ⟨u, ⟨t, ht, hut⟩, rfl⟩
    refine ⟨g • t, ?_, (hequiv g t).symm ▸ ⟨u, hut, rfl⟩⟩
    rw [mem_treeSide_iff] at ht ⊢
    obtain ⟨w⟩ := ht
    let e := T.mulActionIso g
    have hr : (T.deleteEdges {s(g • a, g • c)}).Reachable (e a) (e t) := by
      refine reachable_deleteEdges_iff_exists_walk.mpr
        ⟨(w.map (Hom.ofLE (deleteEdges_le _))).map e.toHom, fun hm ↦ ?_⟩
      rw [Walk.edges_map, Walk.edges_map, List.mem_map] at hm
      obtain ⟨ed, hed, hed_eq⟩ := hm
      rw [List.mem_map] at hed
      obtain ⟨ed₀, hed₀, rfl⟩ := hed
      have hbad : ed₀ ≠ s(a, c) := fun h0 ↦ by
        have hm0 := Walk.edges_subset_edgeSet w hed₀
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hm0
        exact hm0.2 h0
      apply hbad
      rcases ed₀ with ⟨x, y⟩
      change s(g • x, g • y) = s(g • a, g • c) at hed_eq
      rw [Sym2.eq_iff] at hed_eq ⊢
      rcases hed_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨smul_left_cancel g h1, smul_left_cancel g h2⟩
      · exact .inr ⟨smul_left_cancel g h1, smul_left_cancel g h2⟩
    simpa [e] using hr

/-- Directed tree edges `{(a, c) | T.Adj a c}` have finitely many `Aut(H)`-orbits. -/
theorem IsCanonicalPartitionTree.finite_directedEdge_orbits {H : SimpleGraph V} [H.LocallyFinite]
    {T : SimpleGraph I} {R : I → Set V} (hqt : H.IsQuasiTransitive)
    (hPT : H.IsPartitionTree T R) [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (t : I), R (g • t) = (g : V → V) '' R t) :
    ∃ E₀ : Set (I × I), E₀.Finite ∧ (∀ e ∈ E₀, T.Adj e.1 e.2) ∧
      ∀ a c : I, T.Adj a c → ∃ g : H ≃g H, (g • a, g • c) ∈ E₀ := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (H ≃g H) V) := hqt
  let repsV : Set V := Set.range (fun q : MulAction.orbitRel.Quotient (H ≃g H) V ↦ Quotient.out q)
  let edgeReps : Set (V × V) := ⋃ r ∈ repsV, (fun w ↦ (r, w)) '' H.neighborSet r
  have hedgeRepsFin : edgeReps.Finite :=
    (Set.finite_range _).biUnion fun r _ ↦ by
      have hGfin : (H.neighborSet r).Finite := by
        rw [← H.coe_neighborFinset r]; exact (H.neighborFinset r).finite_toSet
      exact hGfin.image _
  let E₀ : Set (I × I) := ⋃ p ∈ edgeReps,
    {e : I × I | T.Adj e.1 e.2 ∧ p.1 ∈ branchSide T R e.1 e.2 ∧ p.2 ∈ branchSide T R e.2 e.1}
  have hE₀fin : E₀.Finite := hedgeRepsFin.biUnion fun p _ ↦ hPT.finite_separating_edges p.1 p.2
  refine ⟨E₀, hE₀fin, fun e he ↦ ?_, fun a c hac ↦ ?_⟩
  · rcases Set.mem_iUnion₂.mp he with ⟨_, _, h⟩; exact h.1
  · obtain ⟨⟨u, v⟩, huv, hu, hv⟩ := hPT.nonempty_cut hac
    let q : MulAction.orbitRel.Quotient (H ≃g H) V := ⟦u⟧
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hgu : g u = Quotient.out q := hg
    have hgv_mem : g v ∈ H.neighborSet (Quotient.out q) := by
      rw [← hgu]; exact g.map_adj_iff.mpr huv
    have hmem_e : (g u, g v) ∈ edgeReps :=
      Set.mem_biUnion ⟨q, rfl⟩ ⟨g v, hgv_mem, Prod.ext hgu.symm rfl⟩
    refine ⟨g, Set.mem_biUnion hmem_e ⟨(T.adj_smul g a c).mpr hac, ?_, ?_⟩⟩
    · rw [IsCanonicalPartitionTree.branchSide_smul hequiv g a c]; exact ⟨u, hu, rfl⟩
    · rw [IsCanonicalPartitionTree.branchSide_smul hequiv g c a]; exact ⟨v, hv, rfl⟩

/-- Tree vertices `I` have finitely many `Aut(H)`-orbits. -/
theorem IsCanonicalPartitionTree.finite_tree_orbits {H : SimpleGraph V} [H.LocallyFinite]
    {T : SimpleGraph I} {R : I → Set V} (hqt : H.IsQuasiTransitive)
    (hPT : H.IsPartitionTree T R) [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (t : I), R (g • t) = (g : V → V) '' R t) :
    Finite (MulAction.orbitRel.Quotient (H ≃g H) I) := by
  classical
  by_cases hsub : Subsingleton I
  · have : Finite I := Finite.of_subsingleton
    exact Quotient.finite _
  · obtain ⟨E₀, hE₀fin, _, hE₀orb⟩ :=
      IsCanonicalPartitionTree.finite_directedEdge_orbits hqt hPT hequiv
    let S : Set I := Prod.fst '' E₀
    have : Finite S := (hE₀fin.image _).to_subtype
    refine Finite.of_surjective (fun x : S ↦ (⟦x.val⟧ : MulAction.orbitRel.Quotient (H ≃g H) I))
      fun q ↦ ?_
    rcases Quotient.exists_rep q with ⟨t, rfl⟩
    have : Nontrivial I := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨t', hne⟩ := exists_ne t
    obtain ⟨p, -, -⟩ := hPT.isTree.existsUnique_path t t'
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ s _ hts _ =>
      obtain ⟨g, hgE₀⟩ := hE₀orb t s hts
      exact ⟨⟨g • t, ⟨(g • t, g • s), hgE₀, rfl⟩⟩, Quotient.sound ⟨g, rfl⟩⟩

end PartitionTree

section SubtreeContraction

variable {V I : Type*}

/-- Vertices of the subtree branch-contraction `H_F^+`: either an explicit vertex
`v ∈ ⋃_{t ∈ F} R t`, or an external branch `(t, s)` with `t ∈ F, s ∉ F, T.Adj t s`. -/
abbrev SubtreeVertex (T : SimpleGraph I) (R : I → Set V) (F : Set I) :=
  {v : V // ∃ t ∈ F, v ∈ R t} ⊕ {e : I × I // e.1 ∈ F ∧ e.2 ∉ F ∧ T.Adj e.1 e.2}

/-- Branch set in `V` represented by each vertex of `SubtreeVertex T R F`. -/
def subtreeBranch (T : SimpleGraph I) (R : I → Set V) (F : Set I) :
    SubtreeVertex T R F → Set V
  | .inl v => {v.val}
  | .inr e => branchSide T R e.val.2 e.val.1

@[simp] lemma subtreeBranch_inl {T : SimpleGraph I} {R : I → Set V} {F : Set I}
    (v : {v : V // ∃ t ∈ F, v ∈ R t}) :
    subtreeBranch T R F (.inl v) = {v.val} := rfl

@[simp] lemma subtreeBranch_inr {T : SimpleGraph I} {R : I → Set V} {F : Set I}
    (e : {e : I × I // e.1 ∈ F ∧ e.2 ∉ F ∧ T.Adj e.1 e.2}) :
    subtreeBranch T R F (.inr e) = branchSide T R e.val.2 e.val.1 := rfl

/-- The exact contraction minor `H_F^+` of `H` obtained by contracting each external branch
`branchSide T R s t` (`t ∈ F, s ∉ F, T.Adj t s`) to a single vertex. -/
def subtreeContract (H : SimpleGraph V) (T : SimpleGraph I) (R : I → Set V) (F : Set I) :
    SimpleGraph (SubtreeVertex T R F) where
  Adj a b := a ≠ b ∧ ∃ u ∈ subtreeBranch T R F a, ∃ v ∈ subtreeBranch T R F b, H.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Single-node branch contraction `H_t^+ := subtreeContract H T R {t}`. -/
abbrev branchContract (H : SimpleGraph V) (T : SimpleGraph I) (R : I → Set V) (t : I) :
    SimpleGraph (SubtreeVertex T R {t}) :=
  subtreeContract H T R {t}

@[simp] lemma subtreeContract_adj {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    {F : Set I} {a b : SubtreeVertex T R F} :
    (subtreeContract H T R F).Adj a b ↔
      a ≠ b ∧ ∃ u ∈ subtreeBranch T R F a, ∃ v ∈ subtreeBranch T R F b, H.Adj u v :=
  Iff.rfl

private lemma subtree_ext_disjoint {T : SimpleGraph I} (hT : T.IsTree) {F : Set I}
    (hTF : (T.induce F).IsTree) {e₁ e₂ : I × I}
    (h1 : e₁.1 ∈ F ∧ e₁.2 ∉ F ∧ T.Adj e₁.1 e₁.2)
    (h2 : e₂.1 ∈ F ∧ e₂.2 ∉ F ∧ T.Adj e₂.1 e₂.2) (hne : e₁ ≠ e₂) :
    Disjoint (treeSide T e₁.2 e₁.1) (treeSide T e₂.2 e₂.1) := by
  classical
  have hnot_in : ∀ {a c : I}, a ∈ F → c ∉ F → T.Adj a c → ∀ t ∈ F, t ∈ treeSide T a c := by
    intro a c ha hc _ t ht
    rw [mem_treeSide_iff]
    obtain ⟨w⟩ := hTF.connected.preconnected ⟨a, ha⟩ ⟨t, ht⟩
    let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := id }
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
    have hc_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
    rw [Walk.support_map] at hc_supp
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hc_supp
    exact hc (hz ▸ z.property)
  have he2_side : e₂.2 ∈ treeSide T e₁.1 e₁.2 := by
    have he21 : e₂.1 ∈ treeSide T e₁.1 e₁.2 := hnot_in h1.1 h1.2.1 h1.2.2 e₂.1 h2.1
    rw [mem_treeSide_iff] at he21 ⊢
    refine he21.trans (reachable_deleteEdges_iff_exists_walk.mpr ⟨h2.2.2.toWalk, fun hm ↦ ?_⟩)
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hne (Prod.ext ha hb)
    · exact h1.2.1 (hb ▸ h2.1)
  have he12_side : e₁.1 ∈ treeSide T e₂.1 e₂.2 := hnot_in h2.1 h2.2.1 h2.2.2 e₁.1 h1.1
  have hsub : treeSide T e₂.2 e₂.1 ⊆ treeSide T e₁.1 e₁.2 := by
    intro z hz
    rw [mem_treeSide_iff] at hz he2_side ⊢
    obtain ⟨w⟩ := hz
    have hnot : s(e₁.1, e₁.2) ∉ (w.map (Hom.ofLE (deleteEdges_le _))).edges := by
      intro hm
      have ha_supp := Walk.fst_mem_support_of_mem_edges _ hm
      rw [Walk.support_map] at ha_supp
      obtain ⟨u, hu, hu_eq⟩ := List.mem_map.mp ha_supp
      have hu_eq' : u = e₁.1 := hu_eq
      have ha_w : e₁.1 ∈ w.support := by subst hu_eq'; exact hu
      exact Set.disjoint_left.mp (hT.disjoint_treeSide h2.2.2) he12_side ⟨w.takeUntil e₁.1 ha_w⟩
    exact he2_side.trans (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨w.map (Hom.ofLE (deleteEdges_le _)), hnot⟩)
  exact (hT.disjoint_treeSide h1.2.2).symm.mono_right hsub

/-- The branch sets `subtreeBranch T R F` partition `Set.univ` pairwise disjointly into nonempty
connected subgraphs of `H`. -/
theorem IsPartitionTree.subtreeBranch_partition {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) {F : Set I} (hTF : (T.induce F).IsTree) :
    (∀ a : SubtreeVertex T R F, (subtreeBranch T R F a).Nonempty) ∧
    (∀ a : SubtreeVertex T R F, (H.induce (subtreeBranch T R F a)).Connected) ∧
    Pairwise (fun a b : SubtreeVertex T R F ↦
      Disjoint (subtreeBranch T R F a) (subtreeBranch T R F b)) ∧
    (⋃ a : SubtreeVertex T R F, subtreeBranch T R F a) = Set.univ := by
  classical
  have hnot_in : ∀ {a c : I}, a ∈ F → c ∉ F → T.Adj a c → ∀ t ∈ F, t ∉ treeSide T c a := by
    intro a c ha hc hac t ht hmem
    obtain ⟨w⟩ := hTF.connected.preconnected ⟨a, ha⟩ ⟨t, ht⟩
    let ι : T.induce F →g T := { toFun := Subtype.val, map_rel' := id }
    have ht_in : t ∈ treeSide T a c := by
      rw [mem_treeSide_iff]
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨w.map ι, fun hm ↦ ?_⟩
      have hc_supp := Walk.snd_mem_support_of_mem_edges (w.map ι) hm
      rw [Walk.support_map] at hc_supp
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hc_supp
      exact hc (hz ▸ z.property)
    exact Set.disjoint_left.mp (hPT.isTree.disjoint_treeSide hac) ht_in hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (v | e)
    · exact ⟨v.val, rfl⟩
    · exact let ⟨x⟩ := (hPT.connected_branch e.property.2.2.symm).nonempty; ⟨x.val, x.property⟩
  · rintro (v | e)
    · refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨v.val, rfl⟩⟩⟩
      have hxy : x = y := Subtype.ext (x.property.trans y.property.symm)
      rw [hxy]
    · exact hPT.connected_branch e.property.2.2.symm
  · intro a b hne
    rw [Set.disjoint_left]
    intro v hva hvb
    rcases a with ⟨va, ta, htaF, hvta⟩ | ⟨ea, hea⟩ <;>
    rcases b with ⟨vb, tb, htbF, hvtb⟩ | ⟨eb, heb⟩
    · have : va = vb := hva.symm.trans hvb
      exact hne (congrArg Sum.inl (Subtype.ext this))
    · have hveq : v = va := hva
      subst hveq
      obtain ⟨s, hs, hvs⟩ := mem_branchSide_iff.mp hvb
      have hst : s = ta := (hPT.exists_unique_part v).unique hvs hvta
      exact hnot_in heb.1 heb.2.1 heb.2.2 ta htaF (hst ▸ hs)
    · have hveq : v = vb := hvb
      subst hveq
      obtain ⟨s, hs, hvs⟩ := mem_branchSide_iff.mp hva
      have hst : s = tb := (hPT.exists_unique_part v).unique hvs hvtb
      exact hnot_in hea.1 hea.2.1 hea.2.2 tb htbF (hst ▸ hs)
    · obtain ⟨s₁, hs₁, hv₁⟩ := mem_branchSide_iff.mp hva
      obtain ⟨s₂, hs₂, hv₂⟩ := mem_branchSide_iff.mp hvb
      have heq : s₁ = s₂ := (hPT.exists_unique_part v).unique hv₁ hv₂
      have hene : ea ≠ eb := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      exact Set.disjoint_left.mp (subtree_ext_disjoint hPT.isTree hTF hea heb hene) hs₁ (heq ▸ hs₂)
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, hvt, _⟩ := hPT.exists_unique_part v
    by_cases htF : t ∈ F
    · exact ⟨.inl ⟨v, t, htF, hvt⟩, rfl⟩
    · obtain ⟨⟨r, hrF⟩⟩ := hTF.connected.nonempty
      obtain ⟨p, hp, -⟩ := hPT.isTree.existsUnique_path r t
      have hex_exit : ∀ {a b : I} (w : T.Walk a b), w.IsPath → a ∈ F → b ∉ F →
          ∃ x y : I, x ∈ F ∧ y ∉ F ∧ T.Adj x y ∧ b ∈ treeSide T y x := by
        intro a b w hw ha hb
        induction w with
        | nil => exact (hb ha).elim
        | @cons x y z hxy q ih =>
          by_cases hyF : y ∈ F
          · exact ih hw.of_cons hyF hb
          · refine ⟨x, y, ha, hyF, hxy, ?_⟩
            rw [mem_treeSide_iff]
            exact reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hm ↦
              (List.nodup_cons.mp hw.support_nodup).1 (Walk.snd_mem_support_of_mem_edges q hm)⟩
      obtain ⟨x, y, hxF, hyF, hxy, hty⟩ := hex_exit p hp hrF htF
      exact ⟨.inr ⟨(x, y), hxF, hyF, hxy⟩, mem_branchSide_iff.mpr ⟨t, hty, hvt⟩⟩

/-- Every subtree branch contraction `subtreeContract H T R F` is an exact contraction minor of
`H`. -/
theorem IsPartitionTree.isMinor_subtreeContract {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) {F : Set I} (hTF : (T.induce F).IsTree) :
    IsMinor (subtreeContract H T R F) H := by
  obtain ⟨hne, hconn, hdisj, -⟩ := hPT.subtreeBranch_partition hTF
  exact (isMinor_iff _ _).mpr ⟨subtreeBranch T R F, hne, hconn, hdisj, fun _ _ h ↦ h.2⟩

/-- In particular, every single-node branch contraction `branchContract H T R t` is a minor of
`H`. -/
theorem IsPartitionTree.isMinor_branchContract {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} (hPT : H.IsPartitionTree T R) (t : I) :
    IsMinor (branchContract H T R t) H := by
  have hTsing : (T.induce ({t} : Set I)).IsTree :=
    ⟨(connected_iff _).mpr ⟨fun a b ↦ by
      have : a = b := Subtype.ext (a.property.trans b.property.symm); rw [this], ⟨⟨t, rfl⟩⟩⟩,
      hPT.isTree.isAcyclic.induce _⟩
  exact hPT.isMinor_subtreeContract hTsing

/-- Every subtree branch contraction `subtreeContract H T R F` of a locally finite graph is
locally finite. -/
@[instance_reducible]
noncomputable def IsPartitionTree.locallyFiniteSubtreeContract {H : SimpleGraph V}
    [H.LocallyFinite] {T : SimpleGraph I} {R : I → Set V} (hPT : H.IsPartitionTree T R)
    {F : Set I} (hTF : (T.induce F).IsTree) :
    (subtreeContract H T R F).LocallyFinite := fun a ↦ by
  classical
  obtain ⟨_, _, hdisj, huniv⟩ := hPT.subtreeBranch_partition hTF
  let partOf (w : V) : SubtreeVertex T R F :=
    (Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w)).choose
  have hmem_part : ∀ w : V, w ∈ subtreeBranch T R F (partOf w) := fun w ↦
    (Set.mem_iUnion.mp (huniv ▸ Set.mem_univ w)).choose_spec
  have hpart_eq : ∀ {w : V} {b : SubtreeVertex T R F},
      w ∈ subtreeBranch T R F b → partOf w = b := fun hw ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hmem_part _) hw
  let Nset : Set V := match a with
    | .inl v => H.neighborSet v.val
    | .inr e => Prod.snd '' cutEdges H T R e.val.2 e.val.1
  have hNfin : Nset.Finite := by
    cases a with
    | inl v =>
      change (H.neighborSet v.val).Finite
      rw [← H.coe_neighborFinset v.val]; exact (H.neighborFinset v.val).finite_toSet
    | inr e => exact (hPT.finite_cut e.property.2.2.symm).image _
  have hsub : ∀ b : (subtreeContract H T R F).neighborSet a,
      ∃ w ∈ Nset, partOf w = b.val := by
    rintro ⟨b, hne, u, hu, w, hw, huw⟩
    refine ⟨w, ?_, hpart_eq hw⟩
    cases a with
    | inl v =>
      change w ∈ H.neighborSet v.val
      have huv : u = v.val := hu
      exact huv ▸ huw
    | inr e =>
      refine ⟨(u, w), ⟨huw, hu, ?_⟩, rfl⟩
      have hw_not : w ∉ branchSide T R e.val.2 e.val.1 :=
        fun h0 ↦ Set.disjoint_left.mp (hdisj hne) h0 hw
      have hw_all : w ∈ branchSide T R e.val.2 e.val.1 ∪ branchSide T R e.val.1 e.val.2 :=
        hPT.branchSide_union_eq_univ e.property.2.2.symm ▸ Set.mem_univ w
      exact hw_all.elim (fun h ↦ (hw_not h).elim) id
  have : Finite Nset := hNfin.to_subtype
  let φ : Nset → SubtreeVertex T R F := fun w ↦ partOf w.val
  have : Finite (Set.range φ) := inferInstance
  have : Finite ((subtreeContract H T R F).neighborSet a) :=
    Finite.of_injective
      (fun b : (subtreeContract H T R F).neighborSet a ↦
        (⟨b.val, ⟨⟨(hsub b).choose, (hsub b).choose_spec.1⟩,
            (hsub b).choose_spec.2⟩⟩ : Set.range φ))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Set.range φ → _) h))
  exact Fintype.ofFinite _

/-- Action of `Stab(t)` on `SubtreeVertex T R {t}`. -/
@[instance_reducible]
def branchStabilizerAction {H : SimpleGraph V} {T : SimpleGraph I} {R : I → Set V}
    [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (s : I), R (g • s) = (g : V → V) '' R s) (t : I) :
    MulAction (MulAction.stabilizer (H ≃g H) t) (SubtreeVertex T R {t}) where
  smul g
    | .inl v => .inl ⟨g.val v.val, t, rfl, by
        obtain ⟨s, hs, hvs⟩ := v.property
        have hst : s = t := hs
        subst hst
        have h1 : g.val v.val ∈ R (g.val • s) := (hequiv g.val s).symm ▸ ⟨v.val, hvs, rfl⟩
        rwa [g.property] at h1⟩
    | .inr e => .inr ⟨(t, g.val • e.val.2), rfl,
        fun h ↦ e.property.2.1 (by
          have h1 : g.val • e.val.2 = g.val • t := h.trans g.property.symm
          exact smul_left_cancel g.val h1),
        by
          have h1 : e.val.1 = t := e.property.1
          have hadj := (T.adj_smul g.val e.val.1 e.val.2).mpr e.property.2.2
          rwa [h1, g.property] at hadj⟩
  one_smul x := by
    cases x with
    | inl v => exact congrArg Sum.inl (Subtype.ext rfl)
    | inr e => exact congrArg Sum.inr (Subtype.ext (Prod.ext e.property.1.symm (one_smul _ _)))
  mul_smul g₁ g₂ x := by
    cases x with
    | inl v => exact congrArg Sum.inl (Subtype.ext rfl)
    | inr e => exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (mul_smul _ _ _)))

/-- Every single-node branch contraction `branchContract H T R t` of a locally finite,
quasi-transitive graph is quasi-transitive. -/
theorem IsCanonicalPartitionTree.isQuasiTransitive_branchContract {H : SimpleGraph V}
    [H.LocallyFinite] {T : SimpleGraph I} {R : I → Set V} (hqt : H.IsQuasiTransitive)
    (hPT : H.IsPartitionTree T R) [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (s : I), R (g • s) = (g : V → V) '' R s) (t : I) :
    (branchContract H T R t).IsQuasiTransitive := by
  classical
  let _ := branchStabilizerAction (T := T) hequiv t
  let Γ := MulAction.stabilizer (H ≃g H) t
  have hbranch_smul : ∀ (g : Γ) (a : SubtreeVertex T R {t}),
      subtreeBranch T R {t} (g • a) = (g.val : V → V) '' subtreeBranch T R {t} a := by
    intro g a
    cases a with
    | inl v =>
      change {g.val v.val} = (g.val : V → V) '' {v.val}
      simp
    | inr e =>
      change branchSide T R (g.val • e.val.2) t = (g.val : V → V) '' branchSide T R e.val.2 e.val.1
      have hg1 : g.val • e.val.1 = t := by
        have he1 : e.val.1 = t := e.property.1
        rw [he1]; exact g.property
      calc branchSide T R (g.val • e.val.2) t
          = branchSide T R (g.val • e.val.2) (g.val • e.val.1) :=
              congrArg (branchSide T R (g.val • e.val.2)) hg1.symm
        _ = (g.val : V → V) '' branchSide T R e.val.2 e.val.1 :=
              IsCanonicalPartitionTree.branchSide_smul hequiv g.val e.val.2 e.val.1
  have hiso : (branchContract H T R t).IsIsometricAction Γ := by
    refine ⟨fun g a b ↦ ?_⟩
    simp only [subtreeContract_adj, ne_eq, smul_left_cancel_iff, hbranch_smul]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩
      exact ⟨u, hu, v, hv, g.val.map_adj_iff.mp huv⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨g.val u, ⟨u, hu, rfl⟩, g.val v, ⟨v, hv, rfl⟩, g.val.map_adj_iff.mpr huv⟩
  have : Finite (MulAction.orbitRel.Quotient (H ≃g H) V) := hqt
  obtain ⟨E₀, hE₀fin, _, hE₀orb⟩ :=
    IsCanonicalPartitionTree.finite_directedEdge_orbits hqt hPT hequiv
  have : Finite E₀ := hE₀fin.to_subtype
  let Q := MulAction.orbitRel.Quotient (H ≃g H) V
  let tag : SubtreeVertex T R {t} → Q ⊕ E₀
    | .inl v => .inl ⟦v.val⟧
    | .inr e => .inr ⟨_, (hE₀orb e.val.1 e.val.2 e.property.2.2).choose_spec⟩
  have hsame : ∀ a b : SubtreeVertex T R {t}, tag a = tag b → ∃ g : Γ, g • b = a := by
    intro a b hab
    rcases a with ⟨va, sa, hsa, hvsa⟩ | ⟨ea, hea⟩ <;>
    rcases b with ⟨vb, sb, hsb, hvsb⟩ | ⟨eb, heb⟩
    · have hq : (⟦va⟧ : Q) = ⟦vb⟧ := Sum.inl.inj hab
      obtain ⟨g, hg⟩ := Quotient.exact hq
      have hva_t : va ∈ R t := (Set.mem_singleton_iff.mp hsa) ▸ hvsa
      have hvb_t : vb ∈ R t := (Set.mem_singleton_iff.mp hsb) ▸ hvsb
      have hgt : g • t = t :=
        (hPT.exists_unique_part va).unique ((hequiv g t).symm ▸ ⟨vb, hvb_t, hg⟩) hva_t
      exact ⟨⟨g, hgt⟩, congrArg Sum.inl (Subtype.ext hg)⟩
    · exact absurd hab Sum.inl_ne_inr
    · exact absurd hab Sum.inr_ne_inl
    · have hpair :
          ((hE₀orb ea.1 ea.2 hea.2.2).choose • ea.1,
           (hE₀orb ea.1 ea.2 hea.2.2).choose • ea.2) =
          ((hE₀orb eb.1 eb.2 heb.2.2).choose • eb.1,
           (hE₀orb eb.1 eb.2 heb.2.2).choose • eb.2) :=
        congrArg Subtype.val (Sum.inr.inj hab)
      let ga := (hE₀orb ea.1 ea.2 hea.2.2).choose
      let gb := (hE₀orb eb.1 eb.2 heb.2.2).choose
      have h1 : ga • ea.1 = gb • eb.1 := congrArg Prod.fst hpair
      have h2 : ga • ea.2 = gb • eb.2 := congrArg Prod.snd hpair
      have hea1 : ea.1 = t := hea.1
      have heb1 : eb.1 = t := heb.1
      have hgt : (ga⁻¹ * gb) • t = t :=
        calc (ga⁻¹ * gb) • t = ga⁻¹ • (gb • eb.1) := by rw [mul_smul, heb1]
          _ = ga⁻¹ • (ga • ea.1) := by rw [h1]
          _ = ea.1 := inv_smul_smul ga ea.1
          _ = t := hea1
      refine ⟨⟨ga⁻¹ * gb, hgt⟩, congrArg Sum.inr (Subtype.ext (Prod.ext hea1.symm ?_))⟩
      change (ga⁻¹ * gb) • eb.2 = ea.2
      rw [mul_smul, ← h2, inv_smul_smul]
  have : Finite (Set.range tag) := inferInstance
  have hfin_orb : Finite (MulAction.orbitRel.Quotient Γ (SubtreeVertex T R {t})) :=
    Finite.of_surjective
      (fun p : Set.range tag ↦ (⟦p.property.choose⟧ :
        MulAction.orbitRel.Quotient Γ (SubtreeVertex T R {t})))
      fun q ↦ by
        rcases Quotient.exists_rep q with ⟨x, rfl⟩
        refine ⟨⟨tag x, ⟨x, rfl⟩⟩, Quotient.sound ?_⟩
        obtain ⟨g, hg⟩ := hsame (⟨tag x, ⟨x, rfl⟩⟩ : Set.range tag).property.choose x
          (⟨tag x, ⟨x, rfl⟩⟩ : Set.range tag).property.choose_spec
        exact ⟨g, hg⟩
  exact IsQuasiTransitiveAction.isQuasiTransitive (G := branchContract H T R t) (Γ := Γ)
    ⟨hfin_orb, hiso⟩

/-- Every `g : H ≃g H` induces a graph isomorphism `branchContract H T R t ≃g
branchContract H T R (g • t)`. -/
def IsCanonicalPartitionTree.branchContractIso {H : SimpleGraph V} {T : SimpleGraph I}
    {R : I → Set V} [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (s : I), R (g • s) = (g : V → V) '' R s)
    (g : H ≃g H) (t : I) :
    branchContract H T R t ≃g branchContract H T R (g • t) where
  toFun
    | .inl v => .inl ⟨g v.val, g • t, rfl, by
        obtain ⟨s, hs, hvs⟩ := v.property
        have hst : s = t := hs
        exact (hequiv g t).symm ▸ ⟨v.val, hst ▸ hvs, rfl⟩⟩
    | .inr e => .inr ⟨(g • e.val.1, g • e.val.2),
        by have h : e.val.1 = t := e.property.1; exact congrArg (g • ·) h,
        fun h ↦ e.property.2.1 (smul_left_cancel g (Set.mem_singleton_iff.mp h)),
        (T.adj_smul g e.val.1 e.val.2).mpr e.property.2.2⟩
  invFun
    | .inl v => .inl ⟨g⁻¹ v.val, t, rfl, by
        obtain ⟨s, hs, hvs⟩ := v.property
        have hst : s = g • t := hs
        have h1 : g⁻¹ v.val ∈ R (g⁻¹ • (g • t)) :=
            (hequiv g⁻¹ (g • t)).symm ▸ ⟨v.val, hst ▸ hvs, rfl⟩
        rwa [inv_smul_smul] at h1⟩
    | .inr e => .inr ⟨(g⁻¹ • e.val.1, g⁻¹ • e.val.2),
        by have h : e.val.1 = g • t :=
            e.property.1; exact (congrArg (g⁻¹ • ·) h).trans (inv_smul_smul g t),
        fun h ↦ e.property.2.1 (by
          have h1 : g⁻¹ • e.val.2 = g⁻¹ • (g • t) :=
            (Set.mem_singleton_iff.mp h).trans (inv_smul_smul g t).symm
          exact smul_left_cancel g⁻¹ h1),
        (T.adj_smul g⁻¹ e.val.1 e.val.2).mpr e.property.2.2⟩
  left_inv x := by
    cases x with
    | inl v => exact congrArg Sum.inl (Subtype.ext (g.symm_apply_apply v.val))
    | inr e => exact congrArg Sum.inr (Subtype.ext (Prod.ext (inv_smul_smul g e.val.1)
        (inv_smul_smul g e.val.2)))
  right_inv x := by
    cases x with
    | inl v => exact congrArg Sum.inl (Subtype.ext (g.apply_symm_apply v.val))
    | inr e => exact congrArg Sum.inr (Subtype.ext (Prod.ext (smul_inv_smul g e.val.1)
        (smul_inv_smul g e.val.2)))
  map_rel_iff' {a b} := by
    let f : SubtreeVertex T R {t} → SubtreeVertex T R {g • t}
      | .inl v => .inl ⟨g v.val, g • t, rfl, by
          obtain ⟨s, hs, hvs⟩ := v.property
          have hst : s = t := hs
          exact (hequiv g t).symm ▸ ⟨v.val, hst ▸ hvs, rfl⟩⟩
      | .inr e => .inr ⟨(g • e.val.1, g • e.val.2),
          by have h : e.val.1 = t := e.property.1; exact congrArg (g • ·) h,
          fun h ↦ e.property.2.1 (smul_left_cancel g (Set.mem_singleton_iff.mp h)),
          (T.adj_smul g e.val.1 e.val.2).mpr e.property.2.2⟩
    have hbr : ∀ x : SubtreeVertex T R {t},
        subtreeBranch T R {g • t} (f x) = (g : V → V) '' subtreeBranch T R {t} x := by
      intro x
      cases x with
      | inl v => simp [f, subtreeBranch]
      | inr e => exact IsCanonicalPartitionTree.branchSide_smul hequiv g e.val.2 e.val.1
    have hinj : Function.Injective f := by
      rintro (va | ea) (vb | eb) h
      · exact congrArg Sum.inl (Subtype.ext (g.injective (congrArg Subtype.val (Sum.inl.inj h))))
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · have hp := congrArg Subtype.val (Sum.inr.inj h)
        exact congrArg Sum.inr (Subtype.ext (Prod.ext
          (smul_left_cancel g (congrArg Prod.fst hp))
          (smul_left_cancel g (congrArg Prod.snd hp))))
    change (branchContract H T R (g • t)).Adj (f a) (f b) ↔ (branchContract H T R t).Adj a b
    simp only [subtreeContract_adj, ne_eq, hinj.eq_iff, hbr]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩
      exact ⟨u, hu, v, hv, g.map_adj_iff.mp huv⟩
    · rintro ⟨u, hu, v, hv, huv⟩
      exact ⟨g u, ⟨u, hu, rfl⟩, g v, ⟨v, hv, rfl⟩, g.map_adj_iff.mpr huv⟩

lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} {f : α → β}
    (hf : ∀ {x y}, R x y → S (f x) (f y)) {L : List α} (h : L.IsChain R) :
    (L.map f).IsChain S := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨hf hab, ih hrest⟩

lemma isChain_walkStep_of_induce_walk {H : SimpleGraph V} {S : Set V}
    {x y : S} (w : (H.induce S).Walk x y) :
    (x.val :: w.support.map Subtype.val ++ [y.val]).IsChain H.WalkStep ∧
    ∀ z ∈ w.support.map Subtype.val, z ∈ S := by
  have hch_supp : (w.support.map Subtype.val).IsChain H.WalkStep := by
    induction w with
    | nil => simp
    | @cons a b c hab q ih =>
      cases q with
      | nil => exact List.isChain_cons_cons.mpr ⟨.inr hab, List.isChain_singleton _⟩
      | @cons _ d _ hbd q' =>
        exact List.isChain_cons_cons.mpr ⟨.inr hab, ih⟩
  have hmem : ∀ z ∈ w.support.map Subtype.val, z ∈ S := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact u.property
  have hne : w.support.map Subtype.val ≠ [] := List.map_eq_nil_iff.not.mpr (Walk.support_ne_nil w)
  have hhead : (w.support.map Subtype.val).head hne = x.val := by
    rw [List.head_map, Walk.head_support]
  have hlast : (w.support.map Subtype.val).getLast hne = y.val := by
    rw [List.getLast_map, Walk.getLast_support]
  refine ⟨?_, hmem⟩
  cases hs : w.support.map Subtype.val with
  | nil => exact (hne hs).elim
  | cons a rest =>
    have hax : a = x.val := by simpa [hs] using hhead
    have hch1 : (x.val :: a :: rest).IsChain H.WalkStep :=
      List.isChain_cons_cons.mpr ⟨.inl hax.symm, hs ▸ hch_supp⟩
    rw [List.cons_append]
    refine List.isChain_append.mpr ⟨hch1, List.isChain_singleton y.val, fun u hu v hv ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons (by simp),
      Option.mem_def, Option.some.injEq] at hu
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    have huy : u = y.val := hu.symm.trans (by simpa [hs] using hlast)
    rw [huy, hv]; exact .inl rfl

/-- Uniform diameter bound on the cut-boundary vertices inside every branch side `B(a, c)` of a
canonical partition tree of a locally finite quasi-transitive graph. -/
theorem IsCanonicalPartitionTree.exists_cut_diam_bound {H : SimpleGraph V} [H.LocallyFinite]
    {T : SimpleGraph I} {R : I → Set V} (hqt : H.IsQuasiTransitive)
    (hPT : H.IsPartitionTree T R) [MulAction (H ≃g H) I] [T.IsIsometricAction (H ≃g H)]
    (hequiv : ∀ (g : H ≃g H) (s : I), R (g • s) = (g : V → V) '' R s) :
    ∃ D : ℕ, ∀ {a c : I}, T.Adj a c →
      ∀ {u₁ u₂ : V}, u₁ ∈ Prod.fst '' cutEdges H T R a c →
        u₂ ∈ Prod.fst '' cutEdges H T R a c →
        ∃ L : List V, (u₁ :: L ++ [u₂]).IsChain H.WalkStep ∧
          (∀ z ∈ L, z ∈ branchSide T R a c) ∧ L.length ≤ D := by
  classical
  obtain ⟨E₀, hE₀fin, hE₀adj, hE₀orb⟩ :=
    IsCanonicalPartitionTree.finite_directedEdge_orbits hqt hPT hequiv
  let P : Set ((I × I) × (V × V)) :=
    ⋃ e ∈ E₀, (fun p : V × V ↦ (e, p)) ''
      ((Prod.fst '' cutEdges H T R e.1 e.2) ×ˢ (Prod.fst '' cutEdges H T R e.1 e.2))
  have hPfin : P.Finite :=
    hE₀fin.biUnion fun e he ↦
      (((hPT.finite_cut (hE₀adj e he)).image _).prod
        ((hPT.finite_cut (hE₀adj e he)).image _)).image _
  have hPex : ∀ q ∈ P, ∃ L : List V,
      (q.2.1 :: L ++ [q.2.2]).IsChain H.WalkStep ∧
      (∀ z ∈ L, z ∈ branchSide T R q.1.1 q.1.2) := by
    intro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨e, he, ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩⟩
    obtain ⟨p₁, hp₁, rfl⟩ := hu₁
    obtain ⟨p₂, hp₂, rfl⟩ := hu₂
    obtain ⟨w⟩ := (hPT.connected_branch (hE₀adj e he)).preconnected ⟨p₁.1, hp₁.2.1⟩ ⟨p₂.1, hp₂.2.1⟩
    exact ⟨w.support.map Subtype.val, isChain_walkStep_of_induce_walk w⟩
  let lenOf (q : (I × I) × (V × V)) : ℕ :=
    if hq : q ∈ P then (hPex q hq).choose.length else 0
  let D : ℕ := hPfin.toFinset.sup lenOf
  refine ⟨D, fun {a c} hac {u₁ u₂} hu₁ hu₂ ↦ ?_⟩
  obtain ⟨g, hgE₀⟩ := hE₀orb a c hac
  have hmem_bdry : ∀ {u : V}, u ∈ Prod.fst '' cutEdges H T R a c →
      g u ∈ Prod.fst '' cutEdges H T R (g • a) (g • c) := by
    rintro u ⟨⟨u', v'⟩, ⟨huv, hu', hv'⟩, rfl⟩
    refine ⟨(g u', g v'), ⟨g.map_adj_iff.mpr huv, ?_, ?_⟩, rfl⟩
    · rw [IsCanonicalPartitionTree.branchSide_smul hequiv g a c]; exact ⟨u', hu', rfl⟩
    · rw [IsCanonicalPartitionTree.branchSide_smul hequiv g c a]; exact ⟨v', hv', rfl⟩
  have hqP : ((g • a, g • c), (g u₁, g u₂)) ∈ P :=
    Set.mem_biUnion hgE₀ ⟨(g u₁, g u₂), ⟨hmem_bdry hu₁, hmem_bdry hu₂⟩, rfl⟩
  let L₀ : List V := (hPex _ hqP).choose
  have hL₀ : (g u₁ :: L₀ ++ [g u₂]).IsChain H.WalkStep ∧
      ∀ z ∈ L₀, z ∈ branchSide T R (g • a) (g • c) := (hPex _ hqP).choose_spec
  have hlen : L₀.length ≤ D := by
    have hsup := Finset.le_sup (f := lenOf) (hPfin.mem_toFinset.mpr hqP)
    simpa only [lenOf, hqP, ↓reduceDIte] using hsup
  refine ⟨L₀.map g.symm, ?_, ?_, by simpa using hlen⟩
  · have hmap := isChain_map (S := H.WalkStep) (f := (g.symm : V → V))
      (fun {x y} hxy ↦ hxy.elim (fun h ↦ Or.inl (congrArg g.symm h))
        (fun h ↦ Or.inr (g.symm.map_adj_iff.mpr h))) hL₀.1
    simpa [List.map_append] using hmap
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hw_im := hL₀.2 w hw
    rw [IsCanonicalPartitionTree.branchSide_smul hequiv g a c] at hw_im
    obtain ⟨x, hx, rfl⟩ := hw_im
    simpa using hx

end SubtreeContraction

end SimpleGraph

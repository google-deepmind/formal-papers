module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import Mathlib.Data.Set.Card

/-!
# Induced Matchings and Complement Induced `C₄` on Unions of Two Independent Sets

Reusable Layer-3 simple-graph theory for induced matchings (`2K₂`-type edge sets with no
cross-edges between distinct matching edges), their equivalence with induced `2K₂` embeddings,
and the duality between induced `C₄` subgraphs in the complement of the union of two disjoint
independent sets and `2`-edge induced matchings in the original graph.

## Main declarations

- **Induced matchings**: `SimpleGraph.IsInducedMatching`, `SimpleGraph.isInducedMatching_def`,
  `SimpleGraph.isInducedMatching_iff`, `SimpleGraph.isInducedMatching_empty`,
  `SimpleGraph.isInducedMatching_singleton_iff`, `SimpleGraph.IsInducedMatching.subset_edgeSet`,
  `SimpleGraph.IsInducedMatching.not_mem_of_ne`, `SimpleGraph.IsInducedMatching.not_adj`,
  `SimpleGraph.IsInducedMatching.mono_subset`, `SimpleGraph.IsInducedMatching.of_embedding`,
  `SimpleGraph.IsInducedMatching.of_iso`, `SimpleGraph.Iso.isInducedMatching_iff`.
- **`2`-edge induced matchings and `2K₂`**:
  `SimpleGraph.exists_isInducedMatching_card_two_iff`,
  `SimpleGraph.exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding`,
  `SimpleGraph.exists_finset_isInducedMatching_card_two_iff`,
  `SimpleGraph.exists_set_isInducedMatching_ncard_two_iff`.
- **Complement induced `C₄` on the union of two independent sets**:
  `SimpleGraph.nonempty_cycleGraph_four_embedding_compl_induce_union_iff`,
  `SimpleGraph.nonempty_cycleGraph_four_embedding_compl_induce_union_iff_exists_isInducedMatching`,
  `SimpleGraph.nonempty_cycleGraph_four_embedding_compl_induce_union_iff_ncard`.
- **Nontrivial witnesses**:
  `SimpleGraph.isInducedMatching_singleton_pathGraph_four`,
  `SimpleGraph.not_exists_isInducedMatching_card_two_pathGraph_four`,
  `SimpleGraph.isInducedMatching_pair_pathGraph_five`,
  `SimpleGraph.exists_isInducedMatching_card_two_pathGraph_five`,
  `SimpleGraph.exists_nontrivial_isInducedMatching`,
  `SimpleGraph.exists_nontrivial_not_isInducedMatching`.

## References

* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced Matchings -/

section InducedMatching

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set of edges `M : Set (Sym2 V)` is an **induced matching** of `G` if every element of `M` is
an edge of `G`, distinct edges in `M` are vertex-disjoint, and no edge of `G` joins endpoints of
two distinct edges in `M`. -/
def IsInducedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v

/-- Definitional expansion of `SimpleGraph.IsInducedMatching`. -/
lemma isInducedMatching_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsInducedMatching M =
      ((∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v) :=
  rfl

-- `@[simp]` omitted so `isInducedMatching_empty` and `isInducedMatching_singleton_iff` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsInducedMatching`. -/
@[grind =]
theorem isInducedMatching_iff {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v :=
  Iff.rfl

/-- The empty edge set is always an induced matching. -/
@[simp]
theorem isInducedMatching_empty : G.IsInducedMatching ∅ :=
  ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- A singleton edge set `{e}` is an induced matching of `G` if and only if `e ∈ G.edgeSet`. -/
@[simp]
theorem isInducedMatching_singleton_iff {e : Sym2 V} :
    G.IsInducedMatching {e} ↔ e ∈ G.edgeSet := by
  rw [isInducedMatching_iff]
  constructor
  · intro h
    exact h.1 e (Set.mem_singleton e)
  · intro he
    refine ⟨fun e' he' ↦ (Set.mem_singleton_iff.mp he') ▸ he, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm) hne

/-- Every induced matching of `G` is contained in `G.edgeSet`. -/
theorem IsInducedMatching.subset_edgeSet {M : Set (Sym2 V)} (h : G.IsInducedMatching M) :
    M ⊆ G.edgeSet :=
  h.1

/-- Distinct edges in an induced matching share no vertices. -/
theorem IsInducedMatching.not_mem_of_ne {M : Set (Sym2 V)} (h : G.IsInducedMatching M)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) {u : V} (hu : u ∈ e₁) :
    u ∉ e₂ :=
  fun hu₂ ↦ (h.2 he₁ he₂ hne hu hu₂).1 rfl

/-- Distinct edges in an induced matching have no cross-edges in `G` between their endpoints. -/
theorem IsInducedMatching.not_adj {M : Set (Sym2 V)} (h : G.IsInducedMatching M)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) : ¬ G.Adj u v :=
  (h.2 he₁ he₂ hne hu hv).2

/-- Any subset of an induced matching is an induced matching. -/
theorem IsInducedMatching.mono_subset {M₁ M₂ : Set (Sym2 V)} (h : G.IsInducedMatching M₂)
    (hsub : M₁ ⊆ M₂) : G.IsInducedMatching M₁ :=
  ⟨fun e he ↦ h.1 e (hsub he), fun _ he₁ _ he₂ hne _ hu _ hv ↦ h.2 (hsub he₁) (hsub he₂) hne hu hv⟩

/-- Induced embeddings map induced matchings to induced matchings. -/
theorem IsInducedMatching.of_embedding {M : Set (Sym2 V)} (h : G.IsInducedMatching M)
    (f : G ↪g H) : H.IsInducedMatching (Sym2.map f '' M) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := h.1 s(u, v) he
      exact f.map_adj_iff.mpr huv
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne x hx y hy
    have hne' : e₁ ≠ e₂ := fun heq ↦ hne (congrArg (Sym2.map f) heq)
    rw [Sym2.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨huv, hnadj⟩ := h.2 he₁ he₂ hne' hu hv
    exact ⟨f.injective.ne huv, fun hadj ↦ hnadj (f.map_adj_iff.mp hadj)⟩

/-- Graph isomorphisms map induced matchings to induced matchings. -/
theorem IsInducedMatching.of_iso {M : Set (Sym2 V)} (h : G.IsInducedMatching M)
    (e : G ≃g H) : H.IsInducedMatching (Sym2.map e '' M) :=
  h.of_embedding e.toEmbedding

/-- Graph isomorphisms preserve the induced-matching property. -/
theorem Iso.isInducedMatching_iff (e : G ≃g H) {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔ H.IsInducedMatching (Sym2.map e '' M) := by
  refine ⟨fun h ↦ h.of_iso e, fun h ↦ ?_⟩
  have hback := h.of_iso e.symm
  have hEq : Sym2.map e.symm '' (Sym2.map e '' M) = M := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [Sym2.map_map]
      have hid : (⇑e.symm ∘ ⇑e) = id := funext fun v ↦ e.symm_apply_apply v
      simpa [hid] using hy
    · intro hx
      refine ⟨Sym2.map e x, ⟨x, hx, rfl⟩, ?_⟩
      simp [Sym2.map_map]
  rwa [hEq] at hback

end InducedMatching

/-! ### 2. Two-Edge Induced Matchings and `2K₂` -/

section TwoEdgeMatching

variable {V : Type*} {G : SimpleGraph V}

/-- A graph `G` has a `2`-edge induced matching `{e₁, e₂}` with `e₁ ≠ e₂` if and only if there
exist pairwise distinct vertices `a, b, c, d : V` with `G.Adj a b`, `G.Adj c d`, and no cross-edges
between `{a, b}` and `{c, d}`. -/
theorem exists_isInducedMatching_card_two_iff :
    (∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ G.IsInducedMatching {e₁, e₂}) ↔
      ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d := by
  constructor
  · rintro ⟨e₁, e₂, hne, hM⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : G.Adj a b := hM.1 s(a, b) (Set.mem_insert _ _)
        have hcd : G.Adj c d := hM.1 s(c, d) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h1 : s(a, b) ∈ ({s(a, b), s(c, d)} : Set (Sym2 V)) := Set.mem_insert _ _
        have h2 : s(c, d) ∈ ({s(a, b), s(c, d)} : Set (Sym2 V)) :=
          Set.mem_insert_of_mem _ (Set.mem_singleton _)
        have hac := hM.2 h1 h2 hne (Sym2.mem_mk_left a b) (Sym2.mem_mk_left c d)
        have had := hM.2 h1 h2 hne (Sym2.mem_mk_left a b) (Sym2.mem_mk_right c d)
        have hbc := hM.2 h1 h2 hne (Sym2.mem_mk_right a b) (Sym2.mem_mk_left c d)
        have hbd := hM.2 h1 h2 hne (Sym2.mem_mk_right a b) (Sym2.mem_mk_right c d)
        exact ⟨a, b, c, d, hab.ne, hac.1, had.1, hbc.1, hbd.1, hcd.ne,
          hab, hcd, hac.2, had.2, hbc.2, hbd.2⟩
  · rintro ⟨a, b, c, d, _, hac_ne, had_ne, hbc_ne, hbd_ne, _, hab, hcd, hac, had, hbc, hbd⟩
    refine ⟨s(a, b), s(c, d), ?_, ?_, ?_⟩
    · intro heq
      have hmem : a ∈ s(c, d) := heq ▸ Sym2.mem_mk_left a b
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hac_ne rfl
      · exact had_ne rfl
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact hab
      · rw [Set.mem_singleton_iff.mp he]
        exact hcd
    · intro e₁ he₁ e₂ he₂ hne u hu v hv
      rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
        rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
      · exact absurd rfl hne
      · rw [Set.mem_singleton_iff.mp he₂] at hv
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨hac_ne, hac⟩
        · exact ⟨had_ne, had⟩
        · exact ⟨hbc_ne, hbc⟩
        · exact ⟨hbd_ne, hbd⟩
      · rw [Set.mem_singleton_iff.mp he₁] at hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨hac_ne.symm, fun h ↦ hac h.symm⟩
        · exact ⟨hbc_ne.symm, fun h ↦ hbc h.symm⟩
        · exact ⟨had_ne.symm, fun h ↦ had h.symm⟩
        · exact ⟨hbd_ne.symm, fun h ↦ hbd h.symm⟩
      · exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm) hne

/-- A graph `G` has a `2`-edge induced matching if and only if `twoK2Graph` embeds into `G` as an
induced subgraph. -/
theorem exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding :
    (∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ G.IsInducedMatching {e₁, e₂}) ↔
      Nonempty (twoK2Graph ↪g G) := by
  rw [exists_isInducedMatching_card_two_iff]
  constructor
  · rintro ⟨a, b, c, d, _, _, _, _, _, _, hab, hcd, hac, had, hbc, hbd⟩
    exact ⟨twoK2GraphEmbedding hab hcd hac had hbc hbd⟩
  · rintro ⟨f⟩
    have hab : G.Adj (f (.inl 0)) (f (.inl 1)) := f.map_adj_iff.mpr (by decide)
    have hcd : G.Adj (f (.inr 0)) (f (.inr 1)) := f.map_adj_iff.mpr (by decide)
    have hac : ¬ G.Adj (f (.inl 0)) (f (.inr 0)) := fun h ↦ by
      have h' : twoK2Graph.Adj (.inl 0) (.inr 0) := f.map_adj_iff.mp h
      exact absurd h' (by decide)
    have had : ¬ G.Adj (f (.inl 0)) (f (.inr 1)) := fun h ↦ by
      have h' : twoK2Graph.Adj (.inl 0) (.inr 1) := f.map_adj_iff.mp h
      exact absurd h' (by decide)
    have hbc : ¬ G.Adj (f (.inl 1)) (f (.inr 0)) := fun h ↦ by
      have h' : twoK2Graph.Adj (.inl 1) (.inr 0) := f.map_adj_iff.mp h
      exact absurd h' (by decide)
    have hbd : ¬ G.Adj (f (.inl 1)) (f (.inr 1)) := fun h ↦ by
      have h' : twoK2Graph.Adj (.inl 1) (.inr 1) := f.map_adj_iff.mp h
      exact absurd h' (by decide)
    exact ⟨f (.inl 0), f (.inl 1), f (.inr 0), f (.inr 1),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      hab, hcd, hac, had, hbc, hbd⟩

/-- `Finset`-cardinality form of a `2`-edge induced matching. -/
theorem exists_finset_isInducedMatching_card_two_iff :
    (∃ M : Finset (Sym2 V), M.card = 2 ∧ G.IsInducedMatching (M : Set (Sym2 V))) ↔
      ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ G.IsInducedMatching {e₁, e₂} := by
  constructor
  · rintro ⟨M, hcard, hM⟩
    classical
    obtain ⟨e₁, e₂, hne, hMeq⟩ := Finset.card_eq_two.mp hcard
    rw [hMeq] at hM
    refine ⟨e₁, e₂, hne, ?_⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using hM
  · rintro ⟨e₁, e₂, hne, hM⟩
    classical
    refine ⟨{e₁, e₂}, Finset.card_pair hne, ?_⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using hM

/-- `Set.ncard` form of a `2`-edge induced matching. -/
theorem exists_set_isInducedMatching_ncard_two_iff :
    (∃ M : Set (Sym2 V), M.ncard = 2 ∧ G.IsInducedMatching M) ↔
      ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ G.IsInducedMatching {e₁, e₂} := by
  constructor
  · rintro ⟨M, hcard, hM⟩
    obtain ⟨e₁, e₂, hne, rfl⟩ := Set.ncard_eq_two.mp hcard
    exact ⟨e₁, e₂, hne, hM⟩
  · rintro ⟨e₁, e₂, hne, hM⟩
    exact ⟨{e₁, e₂}, Set.ncard_pair hne, hM⟩

end TwoEdgeMatching

/-! ### 3. Complement Induced `C₄` on the Union of Two Independent Sets -/

section ComplementCycleFour

variable {V : Type*}

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

/-- For two disjoint independent sets `D₂` and `D₃` of `H`, the complement subgraph
`Hᶜ.induce (D₂ ∪ D₃)` contains an induced `4`-cycle if and only if there exist distinct
`a₁, a₂ ∈ D₂` and distinct `b₁, b₂ ∈ D₃` forming a `2`-edge induced matching in `H`
(`H.Adj a₁ b₁`, `H.Adj a₂ b₂`, `¬ H.Adj a₁ b₂`, `¬ H.Adj a₂ b₁`). -/
theorem nonempty_cycleGraph_four_embedding_compl_induce_union_iff
    {H : SimpleGraph V} {D₂ D₃ : Set V}
    (hD₂ : H.IsIndepSet D₂) (hD₃ : H.IsIndepSet D₃) (hdisj : Disjoint D₂ D₃) :
    Nonempty (cycleGraph 4 ↪g Hᶜ.induce (D₂ ∪ D₃)) ↔
      ∃ a₁ a₂ b₁ b₂ : V,
        a₁ ∈ D₂ ∧ a₂ ∈ D₂ ∧ a₁ ≠ a₂ ∧ b₁ ∈ D₃ ∧ b₂ ∈ D₃ ∧ b₁ ≠ b₂ ∧
        H.Adj a₁ b₁ ∧ H.Adj a₂ b₂ ∧ ¬ H.Adj a₁ b₂ ∧ ¬ H.Adj a₂ b₁ := by
  constructor
  · rintro ⟨f⟩
    have hne : ∀ {i j : Fin 4}, i ≠ j → (f i).val ≠ (f j).val := fun hij heq ↦
      hij (f.injective (Subtype.ext heq))
    have hadj_H : ∀ {i j : Fin 4}, i ≠ j → ¬ (cycleGraph 4).Adj i j →
        H.Adj (f i).val (f j).val := fun {i j} hij hnadj ↦ by
      have hnc : ¬ (Hᶜ.induce (D₂ ∪ D₃)).Adj (f i) (f j) := fun h ↦
        hnadj (f.map_adj_iff.mp h)
      simp only [induce_adj, compl_adj, not_and, not_not] at hnc
      exact hnc (hne hij)
    have hnadj_H : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → ¬ H.Adj (f i).val (f j).val :=
      fun {i j} hadj ↦ ((f.map_adj_iff.mpr hadj : (Hᶜ.induce (D₂ ∪ D₃)).Adj (f i) (f j)).2)
    have h02 : H.Adj (f 0).val (f 2).val := hadj_H (by decide) (by decide)
    have h13 : H.Adj (f 1).val (f 3).val := hadj_H (by decide) (by decide)
    have h01 : ¬ H.Adj (f 0).val (f 1).val := hnadj_H (by decide)
    have h12 : ¬ H.Adj (f 1).val (f 2).val := hnadj_H (by decide)
    have h23 : ¬ H.Adj (f 2).val (f 3).val := hnadj_H (by decide)
    have h30 : ¬ H.Adj (f 3).val (f 0).val := hnadj_H (by decide)
    rcases (f 0).property with h0D₂ | h0D₃ <;> rcases (f 1).property with h1D₂ | h1D₃
    · have h2D₃ : (f 2).val ∈ D₃ := (f 2).property.resolve_left fun h2D₂ ↦
        hD₂ h0D₂ h2D₂ h02.ne h02
      have h3D₃ : (f 3).val ∈ D₃ := (f 3).property.resolve_left fun h3D₂ ↦
        hD₂ h1D₂ h3D₂ h13.ne h13
      exact ⟨(f 0).val, (f 1).val, (f 2).val, (f 3).val, h0D₂, h1D₂, hne (by decide),
        h2D₃, h3D₃, hne (by decide), h02, h13, fun h ↦ h30 h.symm, h12⟩
    · have h2D₃ : (f 2).val ∈ D₃ := (f 2).property.resolve_left fun h2D₂ ↦
        hD₂ h0D₂ h2D₂ h02.ne h02
      have h3D₂ : (f 3).val ∈ D₂ := (f 3).property.resolve_right fun h3D₃ ↦
        hD₃ h1D₃ h3D₃ h13.ne h13
      exact ⟨(f 0).val, (f 3).val, (f 2).val, (f 1).val, h0D₂, h3D₂, hne (by decide),
        h2D₃, h1D₃, hne (by decide), h02, h13.symm, h01, fun h ↦ h23 h.symm⟩
    · have h2D₂ : (f 2).val ∈ D₂ := (f 2).property.resolve_right fun h2D₃ ↦
        hD₃ h0D₃ h2D₃ h02.ne h02
      have h3D₃ : (f 3).val ∈ D₃ := (f 3).property.resolve_left fun h3D₂ ↦
        hD₂ h1D₂ h3D₂ h13.ne h13
      exact ⟨(f 2).val, (f 1).val, (f 0).val, (f 3).val, h2D₂, h1D₂, hne (by decide),
        h0D₃, h3D₃, hne (by decide), h02.symm, h13, h23, fun h ↦ h01 h.symm⟩
    · have h2D₂ : (f 2).val ∈ D₂ := (f 2).property.resolve_right fun h2D₃ ↦
        hD₃ h0D₃ h2D₃ h02.ne h02
      have h3D₂ : (f 3).val ∈ D₂ := (f 3).property.resolve_right fun h3D₃ ↦
        hD₃ h1D₃ h3D₃ h13.ne h13
      exact ⟨(f 2).val, (f 3).val, (f 0).val, (f 1).val, h2D₂, h3D₂, hne (by decide),
        h0D₃, h1D₃, hne (by decide), h02.symm, h13.symm, fun h ↦ h12 h.symm, h30⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, ha_ne, hb₁, hb₂, hb_ne, hab₁, hab₂, hn₁₂, hn₂₁⟩
    have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₁)
    have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₂)
    have ha₂b₁ : a₂ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₁)
    have ha₂b₂ : a₂ ≠ b₂ := fun h ↦ Set.disjoint_left.mp hdisj ha₂ (h ▸ hb₂)
    have ha₁a₂_nadj : ¬ H.Adj a₁ a₂ := hD₂ ha₁ ha₂ ha_ne
    have hb₁b₂_nadj : ¬ H.Adj b₁ b₂ := hD₃ hb₁ hb₂ hb_ne
    let g : Fin 4 → (D₂ ∪ D₃ : Set V)
      | 0 => ⟨a₁, Or.inl ha₁⟩
      | 1 => ⟨a₂, Or.inl ha₂⟩
      | 2 => ⟨b₁, Or.inr hb₁⟩
      | 3 => ⟨b₂, Or.inr hb₂⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hval : (g i).val = (g j).val := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> dsimp only [g] at hval <;>
        first
        | rfl
        | exact absurd hval ha_ne
        | exact absurd hval ha_ne.symm
        | exact absurd hval hb_ne
        | exact absurd hval hb_ne.symm
        | exact absurd hval ha₁b₁
        | exact absurd hval ha₁b₁.symm
        | exact absurd hval ha₁b₂
        | exact absurd hval ha₁b₂.symm
        | exact absurd hval ha₂b₁
        | exact absurd hval ha₂b₁.symm
        | exact absurd hval ha₂b₂
        | exact absurd hval ha₂b₂.symm
    have hnb₂a₁ : ¬ H.Adj b₂ a₁ := fun h ↦ hn₁₂ h.symm
    have hnb₁a₂ : ¬ H.Adj b₁ a₂ := fun h ↦ hn₂₁ h.symm
    have hna₂a₁ : ¬ H.Adj a₂ a₁ := fun h ↦ ha₁a₂_nadj h.symm
    have hnb₂b₁ : ¬ H.Adj b₂ b₁ := fun h ↦ hb₁b₂_nadj h.symm
    refine ⟨{ toFun := g, inj' := hginj, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    change (Hᶜ.induce (D₂ ∪ D₃)).Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
    rw [induce_compl, compl_adj, hginj.ne_iff, induce_adj, cycleGraph_four_adj_iff]
    fin_cases i <;> fin_cases j <;>
      simp [g, hab₁, hab₁.symm, hab₂, hab₂.symm, hn₁₂, hnb₂a₁, hn₂₁, hnb₁a₂,
        ha₁a₂_nadj, hna₂a₁, hb₁b₂_nadj, hnb₂b₁]

/-- For two disjoint independent sets `D₂` and `D₃` of `H`, the complement subgraph
`Hᶜ.induce (D₂ ∪ D₃)` contains an induced `4`-cycle if and only if `H.induce (D₂ ∪ D₃)` admits a
`2`-edge induced matching (finite-set form). -/
theorem nonempty_cycleGraph_four_embedding_compl_induce_union_iff_exists_isInducedMatching
    {H : SimpleGraph V} {D₂ D₃ : Set V}
    (hD₂ : H.IsIndepSet D₂) (hD₃ : H.IsIndepSet D₃) (hdisj : Disjoint D₂ D₃) :
    Nonempty (cycleGraph 4 ↪g Hᶜ.induce (D₂ ∪ D₃)) ↔
      ∃ M : Finset (Sym2 (D₂ ∪ D₃ : Set V)),
        M.card = 2 ∧ (H.induce (D₂ ∪ D₃)).IsInducedMatching (M : Set _) := by
  rw [nonempty_cycleGraph_four_embedding_compl_induce_union_iff hD₂ hD₃ hdisj,
    exists_finset_isInducedMatching_card_two_iff, exists_isInducedMatching_card_two_iff]
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, ha_ne, hb₁, hb₂, hb_ne, hab₁, hab₂, hn₁₂, hn₂₁⟩
    refine ⟨⟨a₁, Or.inl ha₁⟩, ⟨b₁, Or.inr hb₁⟩, ⟨a₂, Or.inl ha₂⟩, ⟨b₂, Or.inr hb₂⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, hab₁, hab₂, ?_, ?_, ?_, ?_⟩
    · intro h
      have hval : a₁ = b₁ := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj ha₁ (hval ▸ hb₁)
    · exact fun h ↦ ha_ne (congrArg Subtype.val h)
    · intro h
      have hval : a₁ = b₂ := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj ha₁ (hval ▸ hb₂)
    · intro h
      have hval : b₁ = a₂ := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj ha₂ (hval.symm ▸ hb₁)
    · exact fun h ↦ hb_ne (congrArg Subtype.val h)
    · intro h
      have hval : a₂ = b₂ := congrArg Subtype.val h
      exact Set.disjoint_left.mp hdisj ha₂ (hval ▸ hb₂)
    · exact hD₂ ha₁ ha₂ ha_ne
    · exact hn₁₂
    · exact fun h ↦ hn₂₁ h.symm
    · exact hD₃ hb₁ hb₂ hb_ne
  · rintro ⟨u₁, v₁, u₂, v₂, _, hu₁u₂, hu₁v₂, hv₁u₂, hv₁v₂, _, huv₁, huv₂, hnu₁u₂, hnu₁v₂,
      hnv₁u₂, hnv₁v₂⟩
    have hv_ne : ∀ {x y : (D₂ ∪ D₃ : Set V)}, x ≠ y → x.val ≠ y.val := fun h heq ↦
      h (Subtype.ext heq)
    have huv₁_ne : u₁.val ≠ v₁.val := hv_ne huv₁.ne
    have huv₂_ne : u₂.val ≠ v₂.val := hv_ne huv₂.ne
    rcases u₁.property with hu₁D₂ | hu₁D₃ <;> rcases u₂.property with hu₂D₂ | hu₂D₃
    · have hv₁D₃ : v₁.val ∈ D₃ := v₁.property.resolve_left fun hv₁D₂ ↦
        hD₂ hu₁D₂ hv₁D₂ huv₁_ne huv₁
      have hv₂D₃ : v₂.val ∈ D₃ := v₂.property.resolve_left fun hv₂D₂ ↦
        hD₂ hu₂D₂ hv₂D₂ huv₂_ne huv₂
      exact ⟨u₁.val, u₂.val, v₁.val, v₂.val, hu₁D₂, hu₂D₂, hv_ne hu₁u₂, hv₁D₃, hv₂D₃, hv_ne hv₁v₂,
        huv₁, huv₂, hnu₁v₂, fun h ↦ hnv₁u₂ h.symm⟩
    · have hv₁D₃ : v₁.val ∈ D₃ := v₁.property.resolve_left fun hv₁D₂ ↦
        hD₂ hu₁D₂ hv₁D₂ huv₁_ne huv₁
      have hv₂D₂ : v₂.val ∈ D₂ := v₂.property.resolve_right fun hv₂D₃ ↦
        hD₃ hu₂D₃ hv₂D₃ huv₂_ne huv₂
      exact ⟨u₁.val, v₂.val, v₁.val, u₂.val, hu₁D₂, hv₂D₂, hv_ne hu₁v₂, hv₁D₃, hu₂D₃, hv_ne hv₁u₂,
        huv₁, huv₂.symm, hnu₁u₂, fun h ↦ hnv₁v₂ h.symm⟩
    · have hv₁D₂ : v₁.val ∈ D₂ := v₁.property.resolve_right fun hv₁D₃ ↦
        hD₃ hu₁D₃ hv₁D₃ huv₁_ne huv₁
      have hv₂D₃ : v₂.val ∈ D₃ := v₂.property.resolve_left fun hv₂D₂ ↦
        hD₂ hu₂D₂ hv₂D₂ huv₂_ne huv₂
      exact ⟨v₁.val, u₂.val, u₁.val, v₂.val, hv₁D₂, hu₂D₂, hv_ne hv₁u₂, hu₁D₃, hv₂D₃, hv_ne hu₁v₂,
        huv₁.symm, huv₂, hnv₁v₂, fun h ↦ hnu₁u₂ h.symm⟩
    · have hv₁D₂ : v₁.val ∈ D₂ := v₁.property.resolve_right fun hv₁D₃ ↦
        hD₃ hu₁D₃ hv₁D₃ huv₁_ne huv₁
      have hv₂D₂ : v₂.val ∈ D₂ := v₂.property.resolve_right fun hv₂D₃ ↦
        hD₃ hu₂D₃ hv₂D₃ huv₂_ne huv₂
      exact ⟨v₁.val, v₂.val, u₁.val, u₂.val, hv₁D₂, hv₂D₂, hv_ne hv₁v₂, hu₁D₃, hu₂D₃, hv_ne hu₁u₂,
        huv₁.symm, huv₂.symm, hnv₁u₂, fun h ↦ hnu₁v₂ h.symm⟩

/-- `Set.ncard` form of
`SimpleGraph.nonempty_cycleGraph_four_embedding_compl_induce_union_iff_exists_isInducedMatching`. -/
theorem nonempty_cycleGraph_four_embedding_compl_induce_union_iff_ncard
    {H : SimpleGraph V} {D₂ D₃ : Set V}
    (hD₂ : H.IsIndepSet D₂) (hD₃ : H.IsIndepSet D₃) (hdisj : Disjoint D₂ D₃) :
    Nonempty (cycleGraph 4 ↪g Hᶜ.induce (D₂ ∪ D₃)) ↔
      ∃ M : Set (Sym2 (D₂ ∪ D₃ : Set V)),
        M.ncard = 2 ∧ (H.induce (D₂ ∪ D₃)).IsInducedMatching M := by
  rw [nonempty_cycleGraph_four_embedding_compl_induce_union_iff_exists_isInducedMatching
      hD₂ hD₃ hdisj,
    exists_finset_isInducedMatching_card_two_iff, ← exists_set_isInducedMatching_ncard_two_iff]

end ComplementCycleFour

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 4`: `{s(0, 1)}` is a `1`-edge induced matching. -/
theorem isInducedMatching_singleton_pathGraph_four :
    (pathGraph 4).IsInducedMatching {s((0 : Fin 4), (1 : Fin 4))} :=
  isInducedMatching_singleton_iff.mpr (by decide)

/-- Negative witness on `pathGraph 4`: `P₄` has no `2`-edge induced matching. -/
theorem not_exists_isInducedMatching_card_two_pathGraph_four :
    ¬ ∃ e₁ e₂ : Sym2 (Fin 4), e₁ ≠ e₂ ∧ (pathGraph 4).IsInducedMatching {e₁, e₂} := by
  rw [exists_isInducedMatching_card_two_iff]
  rintro ⟨a, b, c, d, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
    hab, hcd, hac, had, hbc, hbd⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp_all [pathGraph_adj]

/-- Positive witness on `pathGraph 5`: `{s(0, 1), s(3, 4)}` is a `2`-edge induced matching. -/
theorem isInducedMatching_pair_pathGraph_five :
    (pathGraph 5).IsInducedMatching {s((0 : Fin 5), (1 : Fin 5)), s((3 : Fin 5), (4 : Fin 5))} := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact (by decide : (pathGraph 5).Adj 0 1)
    · rw [Set.mem_singleton_iff.mp he]
      exact (by decide : (pathGraph 5).Adj 3 4)
  · intro e₁ he₁ e₂ he₂ hne u hu v hv
    rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
      rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
    · exact absurd rfl hne
    · rw [Set.mem_singleton_iff.mp he₂] at hv
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        decide
    · rw [Set.mem_singleton_iff.mp he₁] at hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        decide
    · exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm) hne

/-- `pathGraph 5` admits a `2`-edge induced matching. -/
theorem exists_isInducedMatching_card_two_pathGraph_five :
    ∃ e₁ e₂ : Sym2 (Fin 5), e₁ ≠ e₂ ∧ (pathGraph 5).IsInducedMatching {e₁, e₂} :=
  ⟨s(0, 1), s(3, 4), by decide, isInducedMatching_pair_pathGraph_five⟩

/-- Non-vacuity witness for `SimpleGraph.IsInducedMatching` on a nontrivial vertex type. -/
theorem exists_nontrivial_isInducedMatching :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (M : Set (Sym2 V)),
      G.IsInducedMatching M :=
  ⟨Fin 5, inferInstance, pathGraph 5, {s(0, 1), s(3, 4)}, isInducedMatching_pair_pathGraph_five⟩

/-- Non-tautology witness for `SimpleGraph.IsInducedMatching` on a nontrivial vertex type. -/
theorem exists_nontrivial_not_isInducedMatching :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V) (M : Set (Sym2 V)),
      ¬ G.IsInducedMatching M := by
  refine ⟨Fin 4, inferInstance, pathGraph 4, {s(0, 1), s(2, 3)}, fun h ↦ ?_⟩
  exact not_exists_isInducedMatching_card_two_pathGraph_four ⟨s(0, 1), s(2, 3), by decide, h⟩

end Witnesses

end SimpleGraph

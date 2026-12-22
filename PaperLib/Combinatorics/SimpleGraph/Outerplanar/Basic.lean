module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Outerplanar Simple Graphs, Forbidden Subdivisions, and Universal-Apex Joins

Foundational theory of outerplanar simple graphs, establishing their minor and topological
minor characterizations, minor/subgraph/isomorphism/component invariance, and the Chartrand–Harary
universal-apex equivalence with Wagner planarity.

## Main declarations

- **Forbidden-minor outerplanarity (`SimpleGraph.IsOuterplanar`)**:
  `SimpleGraph.isOuterplanar_def`, `SimpleGraph.isOuterplanar_iff`,
  `SimpleGraph.IsOuterplanar.not_isMinor_completeGraph_fin4`,
  `SimpleGraph.IsOuterplanar.not_isMinor_completeBipartiteGraph_fin2_fin3`,
  `SimpleGraph.IsOuterplanar.of_isMinor`, `SimpleGraph.IsOuterplanar.mono`,
  `SimpleGraph.Copy.isOuterplanar`, `SimpleGraph.Embedding.isOuterplanar`,
  `SimpleGraph.IsOuterplanar.induce`, `SimpleGraph.Iso.isOuterplanar_iff`,
  `SimpleGraph.isOuterplanar_sum_iff`, `SimpleGraph.isOuterplanar_iff_forall_connectedComponent`,
  `SimpleGraph.isOuterplanar_bot`, `SimpleGraph.isOuterplanar_of_subsingleton`,
  `SimpleGraph.isOuterplanar_of_card_le_three`,
  `SimpleGraph.not_isOuterplanar_completeGraph_fin4`,
  `SimpleGraph.not_isOuterplanar_completeBipartiteGraph_fin2_fin3`.
- **Topological minor & Chartrand–Harary apex-join criteria**:
  `SimpleGraph.isMinor_completeBipartiteGraph_fin2_fin3_iff_isTopologicalMinor`,
  `SimpleGraph.isOuterplanar_iff_not_isTopologicalMinor`,
  `SimpleGraph.isOuterplanar_iff_isWagnerPlanar_join_bot`,
  `SimpleGraph.IsOuterplanar.isWagnerPlanar`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Forbidden-Minor Definition, Heredity, and Component Invariance -/

section OuterplanarBasic

variable {U W V : Type*}

/-- A simple graph $G$ is *outerplanar* (`SimpleGraph.IsOuterplanar`) if neither the complete graph
$K_4$ (`SimpleGraph.completeGraph (Fin 4)`) nor the complete bipartite graph $K_{2,3}$
(`SimpleGraph.completeBipartiteGraph (Fin 2) (Fin 3)`) is a graph minor of $G$. -/
def IsOuterplanar (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (completeGraph (Fin 4)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G

/-- Definitional expansion of `SimpleGraph.IsOuterplanar`. -/
lemma isOuterplanar_def (G : SimpleGraph V) :
    G.IsOuterplanar =
      (¬ IsMinor (completeGraph (Fin 4)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) := rfl

/-- Unfolding characterization of `SimpleGraph.IsOuterplanar`. -/
@[simp, grind =]
lemma isOuterplanar_iff (G : SimpleGraph V) :
    G.IsOuterplanar ↔
      ¬ IsMinor (completeGraph (Fin 4)) G ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := Iff.rfl

/-- Every outerplanar graph excludes $K_4$ as a minor. -/
theorem IsOuterplanar.not_isMinor_completeGraph_fin4 {G : SimpleGraph V}
    (h : G.IsOuterplanar) : ¬ IsMinor (completeGraph (Fin 4)) G := h.1

/-- Every outerplanar graph excludes $K_{2,3}$ as a minor. -/
theorem IsOuterplanar.not_isMinor_completeBipartiteGraph_fin2_fin3 {G : SimpleGraph V}
    (h : G.IsOuterplanar) : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := h.2

/-- Minor heredity of outerplanarity: every minor of an outerplanar graph is outerplanar. -/
theorem IsOuterplanar.of_isMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : G.IsOuterplanar) (hHG : IsMinor H G) : H.IsOuterplanar :=
  ⟨fun h4 ↦ hG.1 (h4.trans hHG), fun h23 ↦ hG.2 (h23.trans hHG)⟩

/-- Spanning-subgraph monotonicity of outerplanarity. -/
theorem IsOuterplanar.mono {G₁ G₂ : SimpleGraph V} (h₂ : G₂.IsOuterplanar) (hle : G₁ ≤ G₂) :
    G₁.IsOuterplanar :=
  h₂.of_isMinor (IsMinor.of_le hle)

/-- Subgraph copies into an outerplanar graph have outerplanar source. -/
theorem Copy.isOuterplanar {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (h : Function.Injective f) (hG : G.IsOuterplanar) : H.IsOuterplanar :=
  hG.of_isMinor (Copy.mk f h).isMinor

/-- Graph embeddings into an outerplanar graph have outerplanar source. -/
theorem Embedding.isOuterplanar {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    (hG : G.IsOuterplanar) : H.IsOuterplanar :=
  hG.of_isMinor f.isMinor

/-- Every induced subgraph of an outerplanar graph is outerplanar. -/
theorem IsOuterplanar.induce {G : SimpleGraph V} (hG : G.IsOuterplanar) (s : Set V) :
    (G.induce s).IsOuterplanar :=
  hG.of_isMinor (isMinor_induce G s)

/-- Graph isomorphisms preserve and reflect outerplanarity. -/
theorem Iso.isOuterplanar_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.IsOuterplanar ↔ G₂.IsOuterplanar :=
  ⟨fun h ↦ h.of_isMinor e.symm.toEmbedding.isMinor, fun h ↦ h.of_isMinor e.toEmbedding.isMinor⟩

/-- Every edgeless graph is outerplanar. -/
theorem isOuterplanar_bot : (⊥ : SimpleGraph V).IsOuterplanar := by
  refine ⟨fun ⟨B, hB⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, _, hadj⟩ := hB.exists_adj (show (completeGraph (Fin 4)).Adj 0 1 by decide)
    exact hadj
  · obtain ⟨_, _, _, _, hadj⟩ := hB.exists_adj
      (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))
    exact hadj

/-- Every simple graph on a subsingleton vertex type is outerplanar. -/
theorem isOuterplanar_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.IsOuterplanar := by
  have hbot : G = ⊥ := by ext u v; exact ⟨fun h ↦ absurd (Subsingleton.elim u v) h.ne, False.elim⟩
  exact hbot ▸ isOuterplanar_bot

/-- Every finite simple graph on at most $3$ vertices is outerplanar. -/
theorem isOuterplanar_of_card_le_three [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : G.IsOuterplanar := by
  refine ⟨fun h4 ↦ ?_, fun h23 ↦ ?_⟩
  · have hle := h4.card_le; simp only [Fintype.card_fin] at hle; omega
  · have hle := h23.card_le; simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega

/-- Negative witness: the complete graph $K_4$ on `Fin 4` is not outerplanar. -/
theorem not_isOuterplanar_completeGraph_fin4 : ¬ (completeGraph (Fin 4)).IsOuterplanar :=
  fun h ↦ h.1 (IsMinor.refl _)

/-- Negative witness: the complete bipartite graph $K_{2,3}$ on `Fin 2 ⊕ Fin 3` is not
outerplanar. -/
theorem not_isOuterplanar_completeBipartiteGraph_fin2_fin3 :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsOuterplanar :=
  fun h ↦ h.2 (IsMinor.refl _)

/-- Connectedness of `completeGraph (Fin n)` for `n > 0`. -/
theorem connected_completeGraph_fin (n : ℕ) [NeZero n] :
    (completeGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  refine ⟨fun i j ↦ ?_⟩
  by_cases h : i = j
  · exact h ▸ Reachable.refl i
  · exact Adj.reachable h

/-- Connectedness of `completeBipartiteGraph (Fin m) (Fin n)` for `m, n > 0`. -/
theorem connected_completeBipartiteGraph_fin (m n : ℕ) [NeZero m] [NeZero n] :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  refine ⟨fun x y ↦ ?_⟩
  have hadj_lr : ∀ (i : Fin m) (j : Fin n),
      (completeBipartiteGraph (Fin m) (Fin n)).Adj (Sum.inl i) (Sum.inr j) :=
    fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  rcases x with i | j <;> rcases y with i' | j'
  · exact (hadj_lr i 0).reachable.trans (hadj_lr i' 0).symm.reachable
  · exact (hadj_lr i j').reachable
  · exact (hadj_lr i' j).symm.reachable
  · exact (hadj_lr 0 j).symm.reachable.trans (hadj_lr 0 j').reachable

private lemma isMinor_connectedComponent_of_connected {P : SimpleGraph W} {G : SimpleGraph V}
    (hP : P.Connected) (hmin : IsMinor P G) :
    ∃ K : G.ConnectedComponent, IsMinor P K.toSimpleGraph := by
  obtain ⟨B, hB⟩ := hmin
  obtain ⟨w₀⟩ := hP.nonempty
  obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
  have hreach : ∀ {u w : W} (q : P.Walk u w) {y x : V},
      y ∈ B u → x ∈ B w → G.Reachable y x := by
    intro u w q
    induction q with
    | nil =>
      intro y x hy hx
      obtain ⟨p⟩ := (hB.connected _).preconnected ⟨y, hy⟩ ⟨x, hx⟩
      exact ⟨p.map (Embedding.induce _).toHom⟩
    | @cons a b c hab _ ih =>
      intro y x hy hx
      obtain ⟨y₁, hy₁, y₂, hy₂, hadj⟩ := hB.exists_adj hab
      obtain ⟨p₁⟩ := (hB.connected a).preconnected ⟨y, hy⟩ ⟨y₁, hy₁⟩
      exact (Reachable.map (Embedding.induce _).toHom ⟨p₁⟩).trans
        (hadj.reachable.trans (ih hy₂ hx))
  let K := G.connectedComponentMk x₀
  have hsub : ∀ w : W, ∀ x ∈ B w, x ∈ K.supp := fun w x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, eq_comm]
    exact ConnectedComponent.sound (hreach (hP.preconnected w₀ w).some hx₀ hx)
  refine ⟨K, fun w ↦ Subtype.val ⁻¹' B w, ?_, ?_, ?_, ?_⟩
  · intro w; obtain ⟨x, hx⟩ := hB.nonempty w; exact ⟨⟨x, hsub w x hx⟩, hx⟩
  · intro w
    let iso : G.induce (B w) ≃g K.toSimpleGraph.induce (Subtype.val ⁻¹' B w) :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨⟨z.val, hsub w z.val z.property⟩, z.property⟩
            invFun := fun z ↦ ⟨z.val.val, z.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mp (hB.connected w)
  · intro u v huv
    exact Set.disjoint_left.mpr fun z hzu hzv ↦ Set.disjoint_left.mp (hB.disjoint huv) hzu hzv
  · intro u v huv
    obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj huv
    exact ⟨⟨x, hsub u x hx⟩, hx, ⟨y, hsub v y hy⟩, hy, hadj⟩

/-- A simple graph is outerplanar if and only if all of its connected components are
outerplanar. -/
theorem isOuterplanar_iff_forall_connectedComponent {G : SimpleGraph V} :
    G.IsOuterplanar ↔ ∀ K : G.ConnectedComponent, K.toSimpleGraph.IsOuterplanar := by
  refine ⟨fun hG K ↦ hG.induce K.supp, fun hK ↦ ⟨fun h4 ↦ ?_, fun h23 ↦ ?_⟩⟩
  · obtain ⟨K, hK4⟩ := isMinor_connectedComponent_of_connected (connected_completeGraph_fin 4) h4
    exact (hK K).1 hK4
  · obtain ⟨K, hK23⟩ :=
      isMinor_connectedComponent_of_connected (connected_completeBipartiteGraph_fin 2 3) h23
    exact (hK K).2 hK23

/-- Disjoint union (`SimpleGraph.sum`) characterization of outerplanarity. -/
theorem isOuterplanar_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (G.sum H).IsOuterplanar ↔ G.IsOuterplanar ∧ H.IsOuterplanar := by
  have inlEmb : G ↪g G.sum H :=
    { toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩, map_rel_iff' := by simp [SimpleGraph.sum] }
  have inrEmb : H ↪g G.sum H :=
    { toEmbedding := ⟨Sum.inr, Sum.inr_injective⟩, map_rel_iff' := by simp [SimpleGraph.sum] }
  have walk_inl : ∀ {z y : V ⊕ W}, (G.sum H).Walk z y → z ∈ Set.range Sum.inl →
      y ∈ Set.range Sum.inl := by
    intro z y p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro ⟨va, rfl⟩
      rcases b with vb | wb
      · exact ih ⟨vb, rfl⟩
      · simp [SimpleGraph.sum] at hab
  have walk_inr : ∀ {z y : V ⊕ W}, (G.sum H).Walk z y → z ∈ Set.range Sum.inr →
      y ∈ Set.range Sum.inr := by
    intro z y p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro ⟨wa, rfl⟩
      rcases b with vb | wb
      · simp [SimpleGraph.sum] at hab
      · exact ih ⟨wb, rfl⟩
  refine ⟨fun h ↦ ⟨inlEmb.isOuterplanar h, inrEmb.isOuterplanar h⟩, fun ⟨hG, hH⟩ ↦ ?_⟩
  rw [isOuterplanar_iff_forall_connectedComponent]
  intro K
  obtain ⟨z, hz⟩ := K.nonempty_supp
  rcases z with v | w
  · have hsub : K.supp ⊆ Set.range Sum.inl := fun y hy ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hz hy
      obtain ⟨p⟩ := ConnectedComponent.exact (hz.trans hy.symm)
      exact walk_inl p ⟨v, rfl⟩
    let emb : K.toSimpleGraph ↪g G :=
      { toEmbedding :=
          { toFun := fun x ↦ (hsub x.property).choose
            inj' := fun x₁ x₂ heq ↦ Subtype.ext <| by
              have h₁ := (hsub x₁.property).choose_spec
              have h₂ := (hsub x₂.property).choose_spec
              exact h₁.symm.trans ((congrArg Sum.inl heq).trans h₂) }
        map_rel_iff' := @fun x₁ x₂ ↦ by
          have h₁ := (hsub x₁.property).choose_spec
          have h₂ := (hsub x₂.property).choose_spec
          change G.Adj _ _ ↔ (G.sum H).Adj x₁.val x₂.val
          rw [← h₁, ← h₂]; simp [SimpleGraph.sum] }
    exact emb.isOuterplanar hG
  · have hsub : K.supp ⊆ Set.range Sum.inr := fun y hy ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hz hy
      obtain ⟨p⟩ := ConnectedComponent.exact (hz.trans hy.symm)
      exact walk_inr p ⟨w, rfl⟩
    let emb : K.toSimpleGraph ↪g H :=
      { toEmbedding :=
          { toFun := fun x ↦ (hsub x.property).choose
            inj' := fun x₁ x₂ heq ↦ Subtype.ext <| by
              have h₁ := (hsub x₁.property).choose_spec
              have h₂ := (hsub x₂.property).choose_spec
              exact h₁.symm.trans ((congrArg Sum.inr heq).trans h₂) }
        map_rel_iff' := @fun x₁ x₂ ↦ by
          have h₁ := (hsub x₁.property).choose_spec
          have h₂ := (hsub x₂.property).choose_spec
          change H.Adj _ _ ↔ (G.sum H).Adj x₁.val x₂.val
          rw [← h₁, ← h₂]; simp [SimpleGraph.sum] }
    exact emb.isOuterplanar hH

end OuterplanarBasic

/-! ### 2. Topological Minor Equivalence and Chartrand–Harary Apex Criterion -/

section TopologicalAndApex

variable {V : Type*}

/-- Subcubic equivalence for $K_{2,3}$: `completeBipartiteGraph (Fin 2) (Fin 3)` is a minor of $G$
if and only if it is a topological minor of $G$. -/
theorem isMinor_completeBipartiteGraph_fin2_fin3_iff_isTopologicalMinor (G : SimpleGraph V) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G ↔
      IsTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  classical
  apply isMinor_iff_isTopologicalMinor_of_forall_degree_le_three
  intro w
  rcases w with i | j
  · calc (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inl i)
        ≤ (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 2 ⊕ Fin 3)).card := by
          apply Finset.card_le_card
          intro x hx; rw [mem_neighborFinset] at hx
          rcases x with i' | j'
          · simp [completeBipartiteGraph] at hx
          · simp
      _ = 3 := by simp
  · calc (completeBipartiteGraph (Fin 2) (Fin 3)).degree (Sum.inr j)
        ≤ (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin 2 ⊕ Fin 3)).card := by
          apply Finset.card_le_card
          intro x hx; rw [mem_neighborFinset] at hx
          rcases x with i' | j'
          · simp
          · simp [completeBipartiteGraph] at hx
      _ ≤ 3 := by simp

/-- Forbidden-subdivision characterization of outerplanarity: $G$ is outerplanar if and only if $G$
contains neither $K_4$ nor $K_{2,3}$ as a topological minor. -/
theorem isOuterplanar_iff_not_isTopologicalMinor (G : SimpleGraph V) :
    G.IsOuterplanar ↔
      ¬ IsTopologicalMinor (completeGraph (Fin 4)) G ∧
        ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  rw [isOuterplanar_iff, isMinor_completeGraph_fin4_iff_isTopologicalMinor,
    isMinor_completeBipartiteGraph_fin2_fin3_iff_isTopologicalMinor]

private noncomputable def joinInlInduceIso (G : SimpleGraph V) (S : Set V) :
    G.induce S ≃g (G.join (⊥ : SimpleGraph Unit)).induce (Sum.inl '' S) :=
  { toEquiv := Equiv.Set.image Sum.inl S Sum.inl_injective
    map_rel_iff' := @fun _ _ ↦ by simp }

private lemma isMinor_completeGraph_fin5_join_of_fin4 {G : SimpleGraph V}
    (h4 : IsMinor (completeGraph (Fin 4)) G) :
    IsMinor (completeGraph (Fin 5)) (G.join (⊥ : SimpleGraph Unit)) := by
  obtain ⟨B, hB⟩ := h4
  let B' : Fin 5 → Set (V ⊕ Unit) := fun i ↦
    if h : i.val < 4 then Sum.inl '' B ⟨i.val, h⟩ else {Sum.inr ()}
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [B']; split_ifs with h
    · exact (hB.nonempty ⟨i.val, h⟩).image Sum.inl
    · exact Set.singleton_nonempty _
  · intro i; dsimp only [B']
    by_cases h : i.val < 4
    · rw [dite_eq_left h]
      exact (joinInlInduceIso G (B ⟨i.val, h⟩)).connected_iff.mp (hB.connected ⟨i.val, h⟩)
    · rw [dite_eq_right h]
      have : Subsingleton ↥({Sum.inr ()} : Set (V ⊕ Unit)) := Set.subsingleton_singleton.coe_sort
      exact Connected.of_subsingleton
  · intro i j hij
    dsimp only [B']
    split_ifs with hi hj hj
    · have hij' : (⟨i.val, hi⟩ : Fin 4) ≠ ⟨j.val, hj⟩ := fun heq ↦
        hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq))
      exact Set.disjoint_image_of_injective Sum.inl_injective (hB.disjoint hij')
    · exact Set.disjoint_left.mpr <| by rintro _ ⟨_, _, rfl⟩ hzr; cases hzr
    · exact Set.disjoint_left.mpr <| by rintro _ hzl ⟨_, _, rfl⟩; cases hzl
    · exact absurd (Fin.ext (by omega : i.val = j.val)) hij
  · intro i j hij
    dsimp only [B']
    split_ifs with hi hj hj
    · have hij' : (completeGraph (Fin 4)).Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ := fun heq ↦
        hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq))
      obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hij'
      exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, Sum.inl y, ⟨y, hy, rfl⟩,
        Embedding.joinInl.map_adj_iff.mpr hadj⟩
    · obtain ⟨x, hx⟩ := hB.nonempty ⟨i.val, hi⟩
      exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, Sum.inr (), rfl, join_adj_inl_inr x ()⟩
    · obtain ⟨y, hy⟩ := hB.nonempty ⟨j.val, hj⟩
      exact ⟨Sum.inr (), rfl, Sum.inl y, ⟨y, hy, rfl⟩, join_adj_inr_inl () y⟩
    · exact absurd (Fin.ext (by omega : i.val = j.val)) hij.ne

private lemma isMinor_completeBipartite_fin3_join_of_fin2_fin3 {G : SimpleGraph V}
    (h23 : IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.join (⊥ : SimpleGraph Unit)) := by
  obtain ⟨B, hB⟩ := h23
  let B' : Fin 3 ⊕ Fin 3 → Set (V ⊕ Unit) := fun w ↦ match w with
    | Sum.inl i => if h : i.val < 2 then Sum.inl '' B (Sum.inl ⟨i.val, h⟩) else {Sum.inr ()}
    | Sum.inr j => Sum.inl '' B (Sum.inr j)
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · intro w; rcases w with i | j
    · dsimp only [B']; split_ifs with h
      · exact (hB.nonempty _).image Sum.inl
      · exact Set.singleton_nonempty _
    · exact (hB.nonempty _).image Sum.inl
  · intro w; rcases w with i | j
    · dsimp only [B']
      by_cases h : i.val < 2
      · rw [dite_eq_left h]
        exact (joinInlInduceIso G _).connected_iff.mp (hB.connected _)
      · rw [dite_eq_right h]
        have : Subsingleton ↥({Sum.inr ()} : Set (V ⊕ Unit)) := Set.subsingleton_singleton.coe_sort
        exact Connected.of_subsingleton
    · dsimp only [B']
      exact (joinInlInduceIso G _).connected_iff.mp (hB.connected _)
  · intro u v huv
    rcases u with i | j <;> rcases v with i' | j' <;> dsimp only [B']
    · split_ifs with hi hi' hi'
      · exact Set.disjoint_image_of_injective Sum.inl_injective (hB.disjoint fun heq ↦
          huv (congrArg Sum.inl (Fin.ext
            (congrArg (Fin.val : Fin 2 → ℕ) (Sum.inl.inj heq)))))
      · exact Set.disjoint_left.mpr <| by rintro _ ⟨_, _, rfl⟩ hzr; cases hzr
      · exact Set.disjoint_left.mpr <| by rintro _ hzl ⟨_, _, rfl⟩; cases hzl
      · exact absurd (congrArg Sum.inl (Fin.ext (by omega : i.val = i'.val))) huv
    · split_ifs with hi
      · exact Set.disjoint_image_of_injective Sum.inl_injective (hB.disjoint (by simp))
      · exact Set.disjoint_left.mpr <| by rintro _ hzl ⟨_, _, rfl⟩; cases hzl
    · split_ifs with hi'
      · exact Set.disjoint_image_of_injective Sum.inl_injective (hB.disjoint (by simp))
      · exact Set.disjoint_left.mpr <| by rintro _ ⟨_, _, rfl⟩ hzr; cases hzr
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hB.disjoint fun heq ↦ huv (congrArg Sum.inr (Sum.inr.inj heq)))
  · intro u v huv
    have extract_lr : ∀ (i : Fin 3) (j : Fin 3),
        ∃ x ∈ B' (Sum.inl i), ∃ y ∈ B' (Sum.inr j),
          (G.join (⊥ : SimpleGraph Unit)).Adj x y := fun i j ↦ by
      dsimp only [B']; split_ifs with hi
      · obtain ⟨x, hx, y, hy, hadj⟩ :=
          hB.exists_adj (Or.inl ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl ⟨i.val, hi⟩) (Sum.inr j))
        exact ⟨Sum.inl x, ⟨x, hx, rfl⟩, Sum.inl y, ⟨y, hy, rfl⟩,
          Embedding.joinInl.map_adj_iff.mpr hadj⟩
      · obtain ⟨y, hy⟩ := hB.nonempty (Sum.inr j)
        exact ⟨Sum.inr (), rfl, Sum.inl y, ⟨y, hy, rfl⟩, join_adj_inr_inl () y⟩
    rcases u with i | j <;> rcases v with i' | j'
    · simp [completeBipartiteGraph] at huv
    · exact extract_lr i j'
    · obtain ⟨x, hx, y, hy, hadj⟩ := extract_lr i' j
      exact ⟨y, hy, x, hx, hadj.symm⟩
    · simp [completeBipartiteGraph] at huv

private lemma restrict_minorModel_avoiding_apex {W : Type*} {P : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set (V ⊕ Unit)}
    (hB : IsMinorModel P (G.join (⊥ : SimpleGraph Unit)) B)
    (hno : ∀ w : W, Sum.inr () ∉ B w) : IsMinor P G := by
  have hsub : ∀ w : W, B w ⊆ Set.range Sum.inl := fun w z hz ↦ by
    rcases z with x | ⟨⟩
    · exact ⟨x, rfl⟩
    · exact False.elim (hno w hz)
  refine ⟨fun w ↦ Sum.inl ⁻¹' B w, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨z, hz⟩ := hB.nonempty w
    obtain ⟨x, rfl⟩ := hsub w hz
    exact ⟨x, hz⟩
  · intro w
    let iso : G.induce (Sum.inl ⁻¹' B w) ≃g
        (G.join (⊥ : SimpleGraph Unit)).induce (B w) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨Sum.inl x.val, x.property⟩
            invFun := fun z ↦ ⟨(hsub w z.property).choose, by
              rw [Set.mem_preimage, (hsub w z.property).choose_spec]
              exact z.property⟩
            left_inv := fun x ↦ Subtype.ext (Sum.inl_injective (hsub w x.property).choose_spec)
            right_inv := fun z ↦ Subtype.ext (hsub w z.property).choose_spec }
        map_rel_iff' := @fun _ _ ↦ by simp }
    exact iso.symm.connected_iff.mp (hB.connected w)
  · intro u v huv
    exact Set.disjoint_left.mpr fun x hxu hxv ↦
      Set.disjoint_left.mp (hB.disjoint huv) hxu hxv
  · intro u v huv
    obtain ⟨z₁, hz₁, z₂, hz₂, hadj⟩ := hB.exists_adj huv
    obtain ⟨x₁, rfl⟩ := hsub u hz₁
    obtain ⟨x₂, rfl⟩ := hsub v hz₂
    exact ⟨x₁, hz₁, x₂, hz₂, Embedding.joinInl.map_adj_iff.mp hadj⟩

/-- **Chartrand–Harary universal-apex characterization**: a simple graph $G$ is outerplanar if and
only if its complete join `G.join (⊥ : SimpleGraph Unit)` with a single universal apex vertex is
Wagner-planar. -/
theorem isOuterplanar_iff_isWagnerPlanar_join_bot (G : SimpleGraph V) :
    G.IsOuterplanar ↔ (G.join (⊥ : SimpleGraph Unit)).IsWagnerPlanar := by
  refine ⟨fun hG ↦ ?_, fun hW ↦ ⟨fun h4 ↦ hW.1 (isMinor_completeGraph_fin5_join_of_fin4 h4),
      fun h23 ↦ hW.2 (isMinor_completeBipartite_fin3_join_of_fin2_fin3 h23)⟩⟩
  refine ⟨fun ⟨B, hB⟩ ↦ hG.1 ?_, fun ⟨B, hB⟩ ↦ hG.2 ?_⟩
  · by_cases hex : ∃ i₀ : Fin 5, Sum.inr () ∈ B i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      refine restrict_minorModel_avoiding_apex (B := fun a : Fin 4 ↦ B (i₀.succAbove a))
        ⟨fun a ↦ hB.nonempty _, fun a ↦ hB.connected _,
          fun a b hab ↦ hB.disjoint (Fin.succAbove_right_injective.ne hab),
          fun a b hab ↦ hB.exists_adj (Fin.succAbove_right_injective.ne hab)⟩ fun a hmem ↦ ?_
      exact Fin.succAbove_ne i₀ a
        (by_contra fun hne ↦ Set.disjoint_left.mp (hB.disjoint hne) hmem hi₀)
    · push Not at hex
      exact restrict_minorModel_avoiding_apex
        ⟨fun a : Fin 4 ↦ hB.nonempty a.castSucc, fun a ↦ hB.connected a.castSucc,
          fun a b hab ↦ hB.disjoint (Fin.castSucc_injective 4 |>.ne hab),
          fun a b hab ↦ hB.exists_adj (Fin.castSucc_injective 4 |>.ne hab)⟩
        fun a ↦ hex a.castSucc
  · let symIso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
        completeBipartiteGraph (Fin 3) (Fin 3) :=
      { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
        map_rel_iff' := @fun u v ↦ by
          rcases u with i | j <;> rcases v with i' | j' <;>
            simp [completeBipartiteGraph, and_comm, or_comm] }
    have extract_from_left : ∀ B₀ : Fin 3 ⊕ Fin 3 → Set (V ⊕ Unit),
        IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) (G.join (⊥ : SimpleGraph Unit)) B₀ →
        (∀ j : Fin 3, Sum.inr () ∉ B₀ (Sum.inr j)) →
        IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
      intro B₀ hB₀ hno_r
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, ∀ a : Fin 2, Sum.inr () ∉ B₀ (Sum.inl (i₀.succAbove a)) := by
        by_cases hex : ∃ i₀ : Fin 3, Sum.inr () ∈ B₀ (Sum.inl i₀)
        · obtain ⟨i₀, hi₀⟩ := hex
          refine ⟨i₀, fun a hmem ↦ Fin.succAbove_ne i₀ a (by_contra fun hne ↦ ?_)⟩
          have hne_inl : (Sum.inl (i₀.succAbove a) : Fin 3 ⊕ Fin 3) ≠ Sum.inl i₀ :=
            fun h ↦ hne (Sum.inl.inj h)
          exact Set.disjoint_left.mp (hB₀.disjoint hne_inl) hmem hi₀
        · push Not at hex; exact ⟨0, fun a ↦ hex _⟩
      let f : Fin 2 ⊕ Fin 3 ↪ Fin 3 ⊕ Fin 3 :=
        ⟨fun w ↦ match w with | Sum.inl a => Sum.inl (i₀.succAbove a) | Sum.inr j => Sum.inr j,
          fun u v huv ↦ by
            rcases u with a | j <;> rcases v with a' | j'
            · exact congrArg Sum.inl (Fin.succAbove_right_injective (Sum.inl.inj huv))
            · cases huv
            · cases huv
            · exact congrArg Sum.inr (Sum.inr.inj huv)⟩
      exact restrict_minorModel_avoiding_apex (B := fun w ↦ B₀ (f w))
        ⟨fun w ↦ hB₀.nonempty (f w), fun w ↦ hB₀.connected (f w),
          fun u v huv ↦ hB₀.disjoint (f.injective.ne huv),
          fun u v huv ↦ hB₀.exists_adj <| by
            rcases u with a | j <;> rcases v with a' | j'
            · simp [completeBipartiteGraph] at huv
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · simp [completeBipartiteGraph] at huv⟩
        fun w ↦ by rcases w with a | j; exacts [hi₀ a, hno_r j]
    by_cases hno_r : ∀ j : Fin 3, Sum.inr () ∉ B (Sum.inr j)
    · exact extract_from_left B hB hno_r
    · push Not at hno_r
      obtain ⟨j₀, hj₀⟩ := hno_r
      refine extract_from_left (B ∘ symIso)
        ⟨fun w ↦ hB.nonempty _, fun w ↦ hB.connected _,
          fun u v huv ↦ hB.disjoint (symIso.injective.ne huv),
          fun u v huv ↦ hB.exists_adj (symIso.map_adj_iff.mpr huv)⟩ fun i hmem ↦ ?_
      change Sum.inr () ∈ B (Sum.inl i) at hmem
      exact Set.disjoint_left.mp (hB.disjoint (by simp : Sum.inl i ≠ Sum.inr j₀)) hmem hj₀

/-- Every outerplanar graph is Wagner-planar (excludes $K_5$ and $K_{3,3}$ as minors). -/
theorem IsOuterplanar.isWagnerPlanar {G : SimpleGraph V} (h : G.IsOuterplanar) :
    G.IsWagnerPlanar :=
  ((isOuterplanar_iff_isWagnerPlanar_join_bot G).mp h).of_isMinor
    (Embedding.joinInl (G := G) (H := (⊥ : SimpleGraph Unit))).isMinor

end TopologicalAndApex

end SimpleGraph

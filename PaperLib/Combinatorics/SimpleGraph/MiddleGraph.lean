module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Middle Graphs of Simple Graphs

This module develops the *middle graph* `SimpleGraph.middleGraph` of a simple graph `G` on
`V ⊕ G.edgeSet` (Hamada–Yoshimura, 1976): vertices `Sum.inl u` and `Sum.inl v` are never adjacent;
a vertex `Sum.inl v` and edge `Sum.inr e` are adjacent iff `v ∈ (e : Sym2 V)`; and two edge vertices
`Sum.inr e₁` and `Sum.inr e₂` are adjacent iff they are distinct and share an endpoint
(`G.lineGraph.Adj`).

We establish the adjacency characterization, canonical induced embedding of `G.lineGraph`,
monotonicity embeddings under `H ≤ G`, isomorphism lifting `Iso.middleGraph`, exact vertex and
edge degree formulas (`degree_middleGraph_inl`, `degree_middleGraph_inr`), invariance of the minimum
degree `G.middleGraph.minDegree = G.minDegree` on nonempty finite graphs, and explicit evaluations
on edgeless graphs, paths `P_n`, and cycles `C_n`.

## Main declarations

- `SimpleGraph.middleGraph`, `middleGraph_adj_def`, `middleGraph_adj_inl_inl`,
  `middleGraph_adj_inl_inr`, `middleGraph_adj_inr_inl`, `middleGraph_adj_inr_inr`,
  `middleGraph_adj_inr_inr_iff_lineGraph`, `middleGraph_bot`.
- `SimpleGraph.middleGraphInrEmb`, `middleGraphInrEmb_apply`, `SimpleGraph.middleGraphEmbOfLE`,
  `middleGraphEmbOfLE_apply_inl`, `middleGraphEmbOfLE_apply_inr`, `SimpleGraph.Iso.middleGraph`,
  `Iso.middleGraph_apply_inl`, `Iso.middleGraph_apply_inr`, `Iso.middleGraph_symm_apply_inl`,
  `Iso.middleGraph_symm_apply_inr`.
- `SimpleGraph.instDecidableRelMiddleGraphAdj`, `SimpleGraph.isIndepSet_range_inl_middleGraph`,
  `SimpleGraph.degree_middleGraph_inl`, `SimpleGraph.degree_middleGraph_inr`,
  `SimpleGraph.minDegree_middleGraph_eq`, `SimpleGraph.minDegree_middleGraph_pathGraph`,
  `SimpleGraph.minDegree_middleGraph_cycleGraph`.
- Nontrivial witnesses: `SimpleGraph.middleGraph_pathGraph_two_adj_witness`,
  `SimpleGraph.middleGraph_cycleGraph_four_minDegree_witness`.

## References

* Kijung Kim, *On $k$-rainbow domination in middle graphs*, arXiv:2011.08635 (2020) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definition and Adjacency Laws -/

section Basic

variable {V W : Type*}

/-- The *middle graph* `G.middleGraph` of a simple graph `G` on `V ⊕ G.edgeSet`: original vertices
`Sum.inl u` and `Sum.inl v` are never adjacent; a vertex `Sum.inl v` and edge `Sum.inr e` are
adjacent iff `v ∈ (e : Sym2 V)`; and two edge vertices `Sum.inr e₁` and `Sum.inr e₂` are adjacent
iff they are distinct and share an endpoint (`G.lineGraph.Adj`). -/
@[expose] def middleGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
    | Sum.inr e₁, Sum.inr e₂ =>
        e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)
  symm := ⟨by
    rintro (u | e₁) (v | e₂) h
    · exact h.elim
    · exact h
    · exact h
    · exact ⟨h.1.symm, let ⟨v, hv₁, hv₂⟩ := h.2; ⟨v, hv₂, hv₁⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl v => exact h
    | inr e => exact h.1 rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.middleGraph`. -/
lemma middleGraph_adj_def (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) :
    G.middleGraph.Adj x y ↔
      match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
      | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
      | Sum.inr e₁, Sum.inr e₂ =>
          e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem middleGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    G.middleGraph.Adj (Sum.inl u) (Sum.inl v) ↔ False := Iff.rfl

@[simp, grind =]
theorem middleGraph_adj_inl_inr (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    G.middleGraph.Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem middleGraph_adj_inr_inl (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    G.middleGraph.Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

@[simp, grind =]
theorem middleGraph_adj_inr_inr (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    G.middleGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔
      e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) := Iff.rfl

/-- Two edge vertices in `G.middleGraph` are adjacent iff they are adjacent in `G.lineGraph`. -/
theorem middleGraph_adj_inr_inr_iff_lineGraph (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    G.middleGraph.Adj (Sum.inr e₁) (Sum.inr e₂) ↔ G.lineGraph.Adj e₁ e₂ :=
  lineGraph_adj_iff_exists.symm

/-- Decidable adjacency instance for `G.middleGraph` when vertex equality is decidable. -/
instance instDecidableRelMiddleGraphAdj [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel G.middleGraph.Adj
  | Sum.inl _, Sum.inl _ => isFalse (by simp)
  | Sum.inl v, Sum.inr e =>
      decidable_of_iff (v ∈ (e : Sym2 V)) (middleGraph_adj_inl_inr G v e).symm
  | Sum.inr e, Sum.inl v =>
      decidable_of_iff (v ∈ (e : Sym2 V)) (middleGraph_adj_inr_inl G e v).symm
  | Sum.inr e₁, Sum.inr e₂ =>
      decidable_of_iff
        (e₁ ≠ e₂ ∧
          ((e₁ : Sym2 V).lift ⟨fun a b ↦ decide (a ∈ (e₂ : Sym2 V)) || decide (b ∈ (e₂ : Sym2 V)),
            fun _ _ ↦ Bool.or_comm _ _⟩ = true))
        (by
          rcases e₁ with ⟨s₁, hs₁⟩
          induction s₁ using Sym2.ind with | _ a b =>
          simp only [Sym2.lift_mk, Bool.or_eq_true, decide_eq_true_eq, middleGraph_adj_inr_inr,
            Sym2.mem_iff]
          constructor
          · rintro ⟨hne, ha | hb⟩
            · exact ⟨hne, a, Or.inl rfl, ha⟩
            · exact ⟨hne, b, Or.inr rfl, hb⟩
          · rintro ⟨hne, v, rfl | rfl, hve⟩
            · exact ⟨hne, Or.inl hve⟩
            · exact ⟨hne, Or.inr hve⟩)

/-- The middle graph of the edgeless graph `⊥` is edgeless. -/
@[simp]
theorem middleGraph_bot : (⊥ : SimpleGraph V).middleGraph = ⊥ := by
  ext (u | e₁) (v | e₂)
  · simp
  · exact (by simpa using e₂.property : False).elim
  · exact (by simpa using e₁.property : False).elim
  · exact (by simpa using e₁.property : False).elim

/-- The canonical induced embedding of `G.lineGraph` into `G.middleGraph` via `Sum.inr`. -/
@[expose] def middleGraphInrEmb (G : SimpleGraph V) : G.lineGraph ↪g G.middleGraph where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by
    intro e₁ e₂
    exact middleGraph_adj_inr_inr_iff_lineGraph G e₁ e₂

@[simp, grind =]
theorem middleGraphInrEmb_apply (G : SimpleGraph V) (e : G.edgeSet) :
    G.middleGraphInrEmb e = Sum.inr e := rfl

/-- The original vertices `Sum.inl '' Set.univ` form an independent set in `G.middleGraph`. -/
theorem isIndepSet_range_inl_middleGraph (G : SimpleGraph V) :
    G.middleGraph.IsIndepSet (Set.range (Sum.inl : V → V ⊕ G.edgeSet)) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ hadj
  exact (middleGraph_adj_inl_inl G u v).mp hadj

/-- Induced embedding `H.middleGraph ↪g G.middleGraph` induced by a spanning subgraph `H ≤ G`. -/
@[expose] def middleGraphEmbOfLE {G H : SimpleGraph V} (h : H ≤ G) :
    H.middleGraph ↪g G.middleGraph where
  toFun
    | Sum.inl v => Sum.inl v
    | Sum.inr e => Sum.inr ⟨e.val, edgeSet_mono h e.property⟩
  inj' := by
    rintro (u | ⟨e₁, he₁⟩) (v | ⟨e₂, he₂⟩) heq
    · cases heq; rfl
    · cases heq
    · cases heq
    · simp only [Sum.inr.injEq, Subtype.mk.injEq] at heq
      subst heq; rfl
  map_rel_iff' := by
    rintro (u | ⟨e₁, he₁⟩) (v | ⟨e₂, he₂⟩) <;> simp [Subtype.ext_iff]

@[simp, grind =]
theorem middleGraphEmbOfLE_apply_inl {G H : SimpleGraph V} (h : H ≤ G) (v : V) :
    middleGraphEmbOfLE h (Sum.inl v) = Sum.inl v := rfl

@[simp, grind =]
theorem middleGraphEmbOfLE_apply_inr {G H : SimpleGraph V} (h : H ≤ G) (e : H.edgeSet) :
    middleGraphEmbOfLE h (Sum.inr e) = Sum.inr ⟨e.val, edgeSet_mono h e.property⟩ := rfl

/-- Lift a graph isomorphism `G ≃g G'` to an isomorphism between middle graphs. -/
@[expose] def Iso.middleGraph {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    G.middleGraph ≃g G'.middleGraph where
  toEquiv := Equiv.sumCongr f.toEquiv f.lineGraph.toEquiv
  map_rel_iff' := by
    rintro (u | e₁) (v | e₂)
    · simp
    · change f u ∈ (e₂.val.map f : Sym2 W) ↔ u ∈ (e₂ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · change f v ∈ (e₁.val.map f : Sym2 W) ↔ v ∈ (e₁ : Sym2 V)
      simp [Sym2.mem_map, f.injective.eq_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, middleGraph_adj_inr_inr_iff_lineGraph]
      exact f.lineGraph.map_rel_iff

@[simp, grind =]
theorem Iso.middleGraph_apply_inl {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') (v : V) :
    f.middleGraph (Sum.inl v) = Sum.inl (f v) := rfl

@[simp, grind =]
theorem Iso.middleGraph_apply_inr {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : G.edgeSet) : f.middleGraph (Sum.inr e) = Sum.inr (f.lineGraph e) := rfl

@[simp, grind =]
theorem Iso.middleGraph_symm_apply_inl {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (w : W) : f.middleGraph.symm (Sum.inl w) = Sum.inl (f.symm w) := rfl

@[simp, grind =]
theorem Iso.middleGraph_symm_apply_inr {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G')
    (e : G'.edgeSet) : f.middleGraph.symm (Sum.inr e) = Sum.inr (f.lineGraph.symm e) := rfl

end Basic

/-! ### 2. Degrees and Minimum Degree of Middle Graphs -/

section Degrees

variable {V : Type*}

private def middleInlNeighborEquiv (G : SimpleGraph V) (v : V) :
    G.middleGraph.neighborSet (Sum.inl v) ≃ G.incidenceSet v where
  toFun x := match x with
    | ⟨Sum.inl u, h⟩ => False.elim ((middleGraph_adj_inl_inl G v u).mp h)
    | ⟨Sum.inr e, h⟩ => ⟨e.val, e.property, (middleGraph_adj_inl_inr G v e).mp h⟩
  invFun e := ⟨Sum.inr ⟨e.val, G.incidenceSet_subset v e.property⟩,
    (middleGraph_adj_inl_inr G v _).mpr e.property.2⟩
  left_inv := by
    rintro ⟨u | e, h⟩
    · exact False.elim ((middleGraph_adj_inl_inl G v u).mp h)
    · rfl
  right_inv := by rintro ⟨e, he⟩; rfl

/-- Every original vertex `Sum.inl v` has the same degree in `G.middleGraph` as `v` has in `G`. -/
theorem degree_middleGraph_inl (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)]
    [Fintype (G.middleGraph.neighborSet (Sum.inl v))] :
    G.middleGraph.degree (Sum.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_incidenceSet_eq_degree]
  exact Fintype.card_congr (middleInlNeighborEquiv G v)

private lemma adj_other_of_mem {G : SimpleGraph V} {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    G.Adj v (Sym2.Mem.other hv) := by
  have hmem : s(v, Sym2.Mem.other hv) ∈ G.edgeSet := by
    rw [Sym2.other_spec hv]
    exact e.property
  exact G.mem_edgeSet.mp hmem

private lemma other_mk_left {a b : V} (ha : a ∈ s(a, b)) : Sym2.Mem.other ha = b := by
  have hspec := Sym2.other_spec ha
  rw [Sym2.eq_iff] at hspec
  rcases hspec with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

private noncomputable def middleInrNeighborEquiv (G : SimpleGraph V) {u w : V} (h : G.Adj u w) :
    G.middleGraph.neighborSet (Sum.inr ⟨s(u, w), h⟩) ≃
      (G.neighborSet u : Set V) ⊕ (G.neighborSet w : Set V) := by
  classical
  refine
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl z, _⟩ =>
            if z = u then Sum.inl ⟨w, h⟩ else Sum.inr ⟨u, h.symm⟩
        | ⟨Sum.inr e, he⟩ =>
            if hu : u ∈ (e : Sym2 V) then
              Sum.inl ⟨Sym2.Mem.other hu, adj_other_of_mem hu⟩
            else
              have hw : w ∈ (e : Sym2 V) := by
                rcases ((middleGraph_adj_inr_inr G ⟨s(u, w), h⟩ e).mp he).2 with ⟨v, hvuw, hve⟩
                rw [Sym2.mem_iff] at hvuw
                rcases hvuw with rfl | rfl
                · exact absurd hve hu
                · exact hve
              Sum.inr ⟨Sym2.Mem.other hw, adj_other_of_mem hw⟩
      invFun := fun
        | Sum.inl ⟨z, hz⟩ =>
            if hzw : z = w then ⟨Sum.inl u, by simp⟩
            else ⟨Sum.inr ⟨s(u, z), hz⟩,
              (middleGraph_adj_inr_inr G ⟨s(u, w), h⟩ ⟨s(u, z), hz⟩).mpr
                ⟨fun heq ↦ by
                  have heq' : s(u, w) = s(u, z) := congrArg Subtype.val heq
                  rw [Sym2.eq_iff] at heq'
                  rcases heq' with ⟨_, hwz⟩ | ⟨_, hwu⟩
                  · exact hzw hwz.symm
                  · exact G.ne_of_adj h hwu.symm,
                 u, by simp, by simp⟩⟩
        | Sum.inr ⟨z, hz⟩ =>
            if hzu : z = u then ⟨Sum.inl w, by simp⟩
            else ⟨Sum.inr ⟨s(w, z), hz⟩,
              (middleGraph_adj_inr_inr G ⟨s(u, w), h⟩ ⟨s(w, z), hz⟩).mpr
                ⟨fun heq ↦ by
                  have heq' : s(u, w) = s(w, z) := congrArg Subtype.val heq
                  rw [Sym2.eq_iff] at heq'
                  rcases heq' with ⟨huw, _⟩ | ⟨huz, _⟩
                  · exact G.ne_of_adj h huw
                  · exact hzu huz.symm,
                 w, by simp, by simp⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨z | e, hz⟩
    · have hmem : z ∈ s(u, w) := (middleGraph_adj_inr_inl G ⟨s(u, w), h⟩ z).mp hz
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · simp
      · simp [h.ne.symm]
    · by_cases hu : u ∈ (e : Sym2 V)
      · have hne : Sym2.Mem.other hu ≠ w := fun heq ↦ by
          have hspec : s(u, w) = e.val := heq ▸ Sym2.other_spec hu
          exact ((middleGraph_adj_inr_inr G ⟨s(u, w), h⟩ e).mp hz).1 (Subtype.ext hspec)
        dsimp only
        simp only [hu, ↓reduceDIte, hne]
        exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Sym2.other_spec hu)))
      · have hw : w ∈ (e : Sym2 V) := by
          rcases ((middleGraph_adj_inr_inr G ⟨s(u, w), h⟩ e).mp hz).2 with ⟨v, hvuw, hve⟩
          rw [Sym2.mem_iff] at hvuw
          rcases hvuw with rfl | rfl
          · exact absurd hve hu
          · exact hve
        have hne : Sym2.Mem.other hw ≠ u := fun heq ↦ by
          have hmem : u ∈ s(w, Sym2.Mem.other hw) := heq ▸ Sym2.mem_mk_right w _
          rw [Sym2.other_spec hw] at hmem
          exact hu hmem
        dsimp only
        simp only [hu, ↓reduceDIte, hne]
        exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Sym2.other_spec hw)))
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · by_cases hzw : z = w
      · subst hzw; simp
      · have hmem : u ∈ s(u, z) := by simp
        dsimp only
        simp only [hzw, ↓reduceDIte, hmem]
        exact congrArg Sum.inl (Subtype.ext (other_mk_left hmem))
    · by_cases hzu : z = u
      · subst hzu; simp [h.ne.symm]
      · have hnot : u ∉ s(w, z) := by
          rw [Sym2.mem_iff]; rintro (rfl | rfl) <;> [exact h.ne rfl; exact hzu rfl]
        have hmem : w ∈ s(w, z) := by simp
        dsimp only
        simp only [hzu, ↓reduceDIte, hnot]
        exact congrArg Sum.inr (Subtype.ext (other_mk_left hmem))

/-- Every edge vertex `Sum.inr ⟨s(u, w), h⟩` has degree `G.degree u + G.degree w` in
`G.middleGraph`. -/
theorem degree_middleGraph_inr (G : SimpleGraph V) {u w : V} (h : G.Adj u w)
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet w)]
    [Fintype (G.middleGraph.neighborSet (Sum.inr ⟨s(u, w), h⟩))] :
    G.middleGraph.degree (Sum.inr ⟨s(u, w), h⟩) = G.degree u + G.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    ← Fintype.card_sum]
  exact Fintype.card_congr (middleInrNeighborEquiv G h)

/-- Every edge vertex `Sum.inr e` in `G.middleGraph` has degree at least `G.minDegree` on a
finite graph `G`. -/
theorem minDegree_le_degree_middleGraph_inr [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) [Fintype (G.middleGraph.neighborSet (Sum.inr e))] :
    G.minDegree ≤ G.middleGraph.degree (Sum.inr e) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u w =>
  have huv : G.Adj u w := G.mem_edgeSet.mp he
  have hdeg := G.degree_middleGraph_inr huv
  calc
    G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    _ ≤ G.degree u + G.degree w := Nat.le_add_right _ _
    _ = G.middleGraph.degree (Sum.inr ⟨s(u, w), huv⟩) := hdeg.symm

/-- On every nonempty finite simple graph `G`, the middle graph has the same minimum degree as `G`:
`G.middleGraph.minDegree = G.minDegree`. -/
theorem minDegree_middleGraph_eq [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G.middleGraph.Adj] [Fintype G.edgeSet] :
    G.middleGraph.minDegree = G.minDegree := by
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  apply le_antisymm
  · calc
      G.middleGraph.minDegree ≤ G.middleGraph.degree (Sum.inl v₀) :=
        G.middleGraph.minDegree_le_degree (Sum.inl v₀)
      _ = G.degree v₀ := G.degree_middleGraph_inl v₀
      _ = G.minDegree := hv₀.symm
  · obtain ⟨x, hx⟩ := G.middleGraph.exists_minimal_degree_vertex
    rw [hx]
    cases x with
    | inl v =>
      rw [G.degree_middleGraph_inl v]
      exact G.minDegree_le_degree v
    | inr e =>
      exact G.minDegree_le_degree_middleGraph_inr e

/-- For `n ≥ 2`, the middle graph of `pathGraph n` has minimum degree `1`. -/
theorem minDegree_middleGraph_pathGraph {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (pathGraph n).middleGraph.Adj] [Fintype (pathGraph n).edgeSet] :
    (pathGraph n).middleGraph.minDegree = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_middleGraph_eq]
  apply le_antisymm
  · have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
      refine ⟨⟨1, by omega⟩, Finset.ext fun j ↦ ?_⟩
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    calc
      (pathGraph n).minDegree ≤ (pathGraph n).degree ⟨0, by omega⟩ :=
        (pathGraph n).minDegree_le_degree ⟨0, by omega⟩
      _ = 1 := hdeg0
  · obtain ⟨v, hv⟩ := (pathGraph n).exists_minimal_degree_vertex
    rw [hv, ← card_neighborFinset_eq_degree, Nat.succ_le_iff, Finset.card_pos]
    by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, (mem_neighborFinset _ _ _).mpr (by simp [pathGraph_adj, hv0])⟩
    · exact ⟨⟨v.val - 1, by omega⟩, (mem_neighborFinset _ _ _).mpr
        (by simp [pathGraph_adj]; omega)⟩

/-- For `n ≥ 3`, the middle graph of `cycleGraph n` has minimum degree `2`. -/
theorem minDegree_middleGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (cycleGraph n).middleGraph.Adj] [Fintype (cycleGraph n).edgeSet] :
    (cycleGraph n).middleGraph.minDegree = 2 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [minDegree_middleGraph_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply le_antisymm
  · calc
      (cycleGraph (m + 3)).minDegree ≤ (cycleGraph (m + 3)).degree 0 :=
        (cycleGraph (m + 3)).minDegree_le_degree 0
      _ = 2 := cycleGraph_degree_three_le
  · obtain ⟨v, hv⟩ := (cycleGraph (m + 3)).exists_minimal_degree_vertex
    rw [hv, cycleGraph_degree_three_le]

end Degrees

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- In `(pathGraph 2).middleGraph`, the original vertices `Sum.inl 0` and `Sum.inl 1` are
nonadjacent while the midpoint edge `Sum.inr ⟨s(0, 1), ...⟩` is adjacent to both. -/
theorem middleGraph_pathGraph_two_adj_witness :
    let e : (pathGraph 2).edgeSet := ⟨s(0, 1), by simp [pathGraph_adj]⟩
    ¬ (pathGraph 2).middleGraph.Adj (Sum.inl 0) (Sum.inl 1) ∧
      (pathGraph 2).middleGraph.Adj (Sum.inl 0) (Sum.inr e) ∧
      (pathGraph 2).middleGraph.Adj (Sum.inl 1) (Sum.inr e) := by
  dsimp only
  refine ⟨by simp, ?_, ?_⟩ <;> simp

/-- In `(cycleGraph 4).middleGraph`, the minimum degree is `2` while every edge vertex has degree
`4`. -/
theorem middleGraph_cycleGraph_four_minDegree_witness :
    let e : (cycleGraph 4).edgeSet := ⟨s(0, 1), by simp [cycleGraph_adj]⟩
    (cycleGraph 4).middleGraph.minDegree = 2 ∧
      (cycleGraph 4).middleGraph.degree (Sum.inr e) = 4 := by
  refine ⟨minDegree_middleGraph_cycleGraph (by decide), ?_⟩
  rw [degree_middleGraph_inr (cycleGraph 4) (by simp [cycleGraph_adj] : (cycleGraph 4).Adj 0 1)]
  rw [cycleGraph_degree_three_le (n := 1) (v := 0), cycleGraph_degree_three_le (n := 1) (v := 1)]

end Witnesses

end SimpleGraph

end


module

public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Optimization.Combinatorial.SteinerTree

/-!
# Rainbow Subgraphs, Rainbow Trees, and Rainbow Steiner Trees

This module develops the Chartrand--Okamoto--Zhang theory of rainbow subgraphs, rainbow trees, and
rainbow Steiner ($S$-)trees on `SimpleGraph V`, building directly on `SimpleGraph.IsSteinerTree`
(`PaperLib.Optimization.Combinatorial.SteinerTree`) and `SimpleGraph.Walk.IsRainbow`
(`PaperLib.Combinatorics.EdgeColoring.RainbowConnection` and
`PaperLib.Combinatorics.EdgeColoring.RainbowBounds`):

1. **Rainbow subgraphs (`SimpleGraph.Subgraph.IsRainbow`)**: a subgraph `T : G.Subgraph` is rainbow
   under `c : G.EdgeLabeling α` if distinct edges of `T` receive distinct colors, with
   `Set.InjOn` equivalence, anti-monotonicity under subgraph inclusion, base cases (`⊥`,
   `singletonSubgraph`, `subgraphOfAdj`), suprema and `Subgraph.ofEdgeSet` builders, injective
   color-map invariance, homomorphism/embedding/isomorphism transport, and cardinality bounds via
   `encard`, `ncard`, and `Subgraph.edgeFinset'`.
2. **Rainbow trees and rainbow Steiner trees (`SimpleGraph.IsRainbowTree`,
   `SimpleGraph.IsRainbowSteinerTree`)**: a rainbow tree is a tree subgraph whose edges carry
   distinct colors, and a rainbow $S$-Steiner tree is a rainbow tree spanning `S : Set V`. Includes
   terminal monotonicity, transport lemmas, vertex-cardinality upper bounds `|V(T)| ≤ |α| + 1`
   assuming only `[Finite α]`, extraction of a rainbow $S$-Steiner tree inside any connected rainbow
   subgraph (`SimpleGraph.exists_isRainbowSteinerTree_le_of_connected`), and the bidirectional
   bridge between rainbow paths and rainbow `{u, v}`-Steiner trees.

## Main declarations

- `SimpleGraph.Subgraph.IsRainbow`, `SimpleGraph.Subgraph.isRainbow_def`,
  `SimpleGraph.Subgraph.isRainbow_iff`, `SimpleGraph.Subgraph.isRainbow_iff_injOn`,
  `SimpleGraph.Subgraph.IsRainbow.anti`, `SimpleGraph.Subgraph.isRainbow_sup_iff`,
  `SimpleGraph.Subgraph.ofEdgeSet`, `SimpleGraph.Subgraph.Connected.sup`,
  `SimpleGraph.Subgraph.IsRainbow.encard_edgeSet_le_card`,
  `SimpleGraph.Subgraph.IsRainbow.ncard_edgeSet_le_card`,
  `SimpleGraph.Subgraph.IsRainbow.card_edgeFinset'_le_card`.
- `SimpleGraph.IsRainbowTree`, `SimpleGraph.isRainbowTree_def`, `SimpleGraph.isRainbowTree_iff`,
  `SimpleGraph.IsRainbowTree.finite_verts`, `SimpleGraph.IsRainbowTree.ncard_verts_le_card_add_one`.
- `SimpleGraph.IsRainbowSteinerTree`, `SimpleGraph.isRainbowSteinerTree_def`,
  `SimpleGraph.isRainbowSteinerTree_iff`, `SimpleGraph.IsRainbowSteinerTree.mono_terminals`,
  `SimpleGraph.isRainbowSteinerTree_map_iff_of_injective`,
  `SimpleGraph.exists_isRainbowSteinerTree_le_of_connected`,
  `SimpleGraph.Walk.IsPath.isRainbowSteinerTree_toSubgraph`,
  `SimpleGraph.IsRainbowSteinerTree.exists_isPath_isRainbow`.

## Implementation notes

Declarations extend the `SimpleGraph` namespace for dot-notation ergonomics alongside
`SimpleGraph.IsSteinerTree` and `SimpleGraph.Walk.IsRainbow`.

## References

* Tingting Liu, Yumei Hu, *A note on the 3-rainbow index of $K_{2,t}$*, arXiv:1310.2353 (2013)
  (source licensed under CC BY 3.0).
-/

namespace SimpleGraph

/-! ### Auxiliary List and Subgraph Coercion Helpers -/

section Helpers

private lemma nodup_map_injOn {γ δ : Type*} {L : List γ} {f : γ → δ}
    (hL : (L.map f).Nodup) : Set.InjOn f {x | x ∈ L} := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (hL.1 (hxy ▸ List.mem_map_of_mem hy))
    · exact False.elim (hL.1 (hxy.symm ▸ List.mem_map_of_mem hx))
    · exact ih hL.2 hx hy hxy

private noncomputable def subgraphCoeIsoMap {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (T : G.Subgraph) :
    T.coe ≃g (T.map f).coe where
  toFun v := ⟨f v.val, ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨Classical.choose w.property, (Classical.choose_spec w.property).1⟩
  left_inv v := Subtype.ext (hf (Classical.choose_spec (⟨v.val, v.property, rfl⟩ :
    f v.val ∈ (T.map f).verts)).2)
  right_inv w := Subtype.ext (Classical.choose_spec w.property).2
  map_rel_iff' := by
    intro u v
    simp only [Subgraph.coe_adj, Subgraph.map_adj, Relation.Map]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [← hf ha, ← hf hb]
      exact hab
    · intro huv
      exact ⟨u.val, v.val, huv, rfl, rfl⟩

end Helpers

end SimpleGraph

public section

namespace SimpleGraph

/-! ### Rainbow Subgraphs -/

section RainbowSubgraph

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A subgraph `T : G.Subgraph` is *rainbow* under `c : G.EdgeLabeling α` if no two distinct edges
of `T` receive the same color under `c`. -/
@[expose]
def Subgraph.IsRainbow (T : G.Subgraph) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ : Sym2 V⦄ (he₁ : e₁ ∈ T.edgeSet) ⦃e₂ : Sym2 V⦄ (he₂ : e₂ ∈ T.edgeSet),
    c ⟨e₁, T.edgeSet_subset he₁⟩ = c ⟨e₂, T.edgeSet_subset he₂⟩ → e₁ = e₂

/-- Definitional expansion of `SimpleGraph.Subgraph.IsRainbow`. -/
lemma Subgraph.isRainbow_def (T : G.Subgraph) (c : G.EdgeLabeling α) :
    T.IsRainbow c =
      (∀ ⦃e₁ : Sym2 V⦄ (he₁ : e₁ ∈ T.edgeSet) ⦃e₂ : Sym2 V⦄ (he₂ : e₂ ∈ T.edgeSet),
        c ⟨e₁, T.edgeSet_subset he₁⟩ = c ⟨e₂, T.edgeSet_subset he₂⟩ → e₁ = e₂) :=
  rfl

/-- Characterization of `SimpleGraph.Subgraph.IsRainbow`. -/
theorem Subgraph.isRainbow_iff {T : G.Subgraph} {c : G.EdgeLabeling α} :
    T.IsRainbow c ↔
      ∀ ⦃e₁ : Sym2 V⦄ (he₁ : e₁ ∈ T.edgeSet) ⦃e₂ : Sym2 V⦄ (he₂ : e₂ ∈ T.edgeSet),
        c ⟨e₁, T.edgeSet_subset he₁⟩ = c ⟨e₂, T.edgeSet_subset he₂⟩ → e₁ = e₂ :=
  Iff.rfl

/-- Equivalent `Set.InjOn` formulation of `SimpleGraph.Subgraph.IsRainbow`. -/
theorem Subgraph.isRainbow_iff_injOn {T : G.Subgraph} {c : G.EdgeLabeling α} :
    T.IsRainbow c ↔ Set.InjOn (c ·) {e : G.edgeSet | (e : Sym2 V) ∈ T.edgeSet} := by
  refine ⟨fun h ⟨e₁, _⟩ ht₁ ⟨e₂, _⟩ ht₂ hc ↦ Subtype.ext (h ht₁ ht₂ hc), ?_⟩
  intro h e₁ he₁ e₂ he₂ hc
  exact congrArg Subtype.val (h (x₁ := ⟨e₁, T.edgeSet_subset he₁⟩)
    (x₂ := ⟨e₂, T.edgeSet_subset he₂⟩) he₁ he₂ hc)

/-- Two edges in a rainbow subgraph receiving equal colors under `c` are equal. -/
theorem Subgraph.IsRainbow.eq_of_mem {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : T.IsRainbow c) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ T.edgeSet) (he₂ : e₂ ∈ T.edgeSet)
    (hc : c ⟨e₁, T.edgeSet_subset he₁⟩ = c ⟨e₂, T.edgeSet_subset he₂⟩) : e₁ = e₂ :=
  hT he₁ he₂ hc

/-- Two adjacencies in a rainbow subgraph receiving equal colors under `c` define the same
unordered edge. -/
theorem Subgraph.IsRainbow.eq_of_adj {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : T.IsRainbow c) {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂)
    (hc : c ⟨s(u₁, v₁), T.adj_sub h₁⟩ = c ⟨s(u₂, v₂), T.adj_sub h₂⟩) :
    s(u₁, v₁) = s(u₂, v₂) :=
  hT (T.mem_edgeSet.mpr h₁) (T.mem_edgeSet.mpr h₂) hc

/-- Sub-subgraphs of a rainbow subgraph are rainbow. -/
theorem Subgraph.IsRainbow.anti {T₁ T₂ : G.Subgraph} (hle : T₁ ≤ T₂) {c : G.EdgeLabeling α}
    (hT₂ : T₂.IsRainbow c) : T₁.IsRainbow c := fun _ he₁ _ he₂ hc ↦
  hT₂ (Subgraph.edgeSet_mono hle he₁) (Subgraph.edgeSet_mono hle he₂) hc

/-- The empty subgraph `⊥` is rainbow under every edge labeling. -/
theorem Subgraph.isRainbow_bot (c : G.EdgeLabeling α) : (⊥ : G.Subgraph).IsRainbow c :=
  fun _ he₁ ↦ False.elim (by simp at he₁)

/-- Every single-vertex subgraph `G.singletonSubgraph v` is rainbow under every edge labeling. -/
theorem Subgraph.isRainbow_singletonSubgraph (v : V) (c : G.EdgeLabeling α) :
    (G.singletonSubgraph v).IsRainbow c := fun _ he₁ ↦
  False.elim (by simp at he₁)

/-- Every single-edge subgraph `G.subgraphOfAdj h` is rainbow under every edge labeling. -/
theorem Subgraph.isRainbow_subgraphOfAdj {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    (G.subgraphOfAdj h).IsRainbow c := by
  intro e₁ he₁ e₂ he₂ _
  rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he₁ he₂
  exact he₁.trans he₂.symm

/-- Supremum characterization: `H₁ ⊔ H₂` is rainbow iff `H₁` and `H₂` are rainbow and no distinct
pair of edges from `H₁` and `H₂` shares a color. -/
theorem Subgraph.isRainbow_sup_iff {H₁ H₂ : G.Subgraph} {c : G.EdgeLabeling α} :
    (H₁ ⊔ H₂).IsRainbow c ↔
      H₁.IsRainbow c ∧ H₂.IsRainbow c ∧
        ∀ ⦃e₁ : Sym2 V⦄ (h₁ : e₁ ∈ H₁.edgeSet) ⦃e₂ : Sym2 V⦄ (h₂ : e₂ ∈ H₂.edgeSet),
          c ⟨e₁, H₁.edgeSet_subset h₁⟩ = c ⟨e₂, H₂.edgeSet_subset h₂⟩ → e₁ = e₂ := by
  refine ⟨fun h ↦ ⟨h.anti le_sup_left, h.anti le_sup_right, fun e₁ h₁ e₂ h₂ hc ↦ ?_⟩, ?_⟩
  · exact h (Subgraph.edgeSet_sup.symm ▸ Or.inl h₁)
      (Subgraph.edgeSet_sup.symm ▸ Or.inr h₂) hc
  · rintro ⟨hH₁, hH₂, hcross⟩ e₁ he₁ e₂ he₂ hc
    rw [Subgraph.edgeSet_sup, Set.mem_union] at he₁ he₂
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hH₁ he₁ he₂ hc
    · exact hcross he₁ he₂ hc
    · exact (hcross he₂ he₁ hc.symm).symm
    · exact hH₂ he₁ he₂ hc

/-- Introduction rule for a rainbow supremum `H₁ ⊔ H₂` of two rainbow subgraphs. -/
theorem Subgraph.IsRainbow.sup {H₁ H₂ : G.Subgraph} {c : G.EdgeLabeling α}
    (h₁ : H₁.IsRainbow c) (h₂ : H₂.IsRainbow c)
    (hcross : ∀ ⦃e₁ : Sym2 V⦄ (he₁ : e₁ ∈ H₁.edgeSet) ⦃e₂ : Sym2 V⦄ (he₂ : e₂ ∈ H₂.edgeSet),
      c ⟨e₁, H₁.edgeSet_subset he₁⟩ = c ⟨e₂, H₂.edgeSet_subset he₂⟩ → e₁ = e₂) :
    (H₁ ⊔ H₂).IsRainbow c :=
  Subgraph.isRainbow_sup_iff.mpr ⟨h₁, h₂, hcross⟩

/-- Adjoining a single edge `G.subgraphOfAdj h` to `T` yields a rainbow subgraph iff `T` is rainbow
and no distinct edge of `T` carries the color of `{u, v}`. -/
theorem Subgraph.isRainbow_subgraphOfAdj_sup_iff {u v : V} (h : G.Adj u v)
    (T : G.Subgraph) (c : G.EdgeLabeling α) :
    (G.subgraphOfAdj h ⊔ T).IsRainbow c ↔
      T.IsRainbow c ∧ ∀ ⦃e : Sym2 V⦄ (he : e ∈ T.edgeSet),
        c ⟨s(u, v), h⟩ = c ⟨e, T.edgeSet_subset he⟩ → s(u, v) = e := by
  rw [Subgraph.isRainbow_sup_iff]
  refine ⟨fun ⟨_, hT, hc⟩ ↦ ⟨hT, fun e he ↦ hc (by simp) he⟩,
    fun ⟨hT, hc⟩ ↦ ⟨Subgraph.isRainbow_subgraphOfAdj h c, hT, fun e₁ he₁ e₂ he₂ hcol ↦ ?_⟩⟩
  rw [edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he₁
  subst he₁
  exact hc he₂ hcol

/-- The join `H₁ ⊔ H₂` of two connected subgraphs sharing a vertex is connected. -/
theorem Subgraph.Connected.sup {H₁ H₂ : G.Subgraph} (h₁ : H₁.Connected) (h₂ : H₂.Connected)
    (hshare : ∃ v : V, v ∈ H₁.verts ∧ v ∈ H₂.verts) : (H₁ ⊔ H₂).Connected :=
  Subgraph.connected_sup h₁.preconnected h₂.preconnected hshare

/-- Every subgraph is rainbow under an edge-injective coloring `c`. -/
theorem Subgraph.isRainbow_of_injective (T : G.Subgraph) {c : G.EdgeLabeling α}
    (hc : Function.Injective c) : T.IsRainbow c :=
  fun _ _ _ _ h ↦ congrArg Subtype.val (hc h)

/-- Post-composing an edge labeling with an injective map preserves and reflects rainbow subgraphs.
-/
theorem Subgraph.isRainbow_compRight_iff_of_injective (T : G.Subgraph) (c : G.EdgeLabeling α)
    {f : α → β} (hf : Function.Injective f) :
    T.IsRainbow (c.compRight f) ↔ T.IsRainbow c :=
  ⟨fun h _ he₁ _ he₂ hc ↦ h he₁ he₂ (congrArg f hc),
    fun h _ he₁ _ he₂ hc ↦ h he₁ he₂ (hf hc)⟩

/-- Post-composing an edge labeling with an injective map preserves rainbow subgraphs. -/
theorem Subgraph.IsRainbow.compRight_of_injective {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : T.IsRainbow c) {f : α → β} (hf : Function.Injective f) :
    T.IsRainbow (c.compRight f) :=
  (Subgraph.isRainbow_compRight_iff_of_injective T c hf).mpr hT

/-- Pushing forward a subgraph rainbow under `c'.pullback f` along a homomorphism `f : G →g G'`
produces a rainbow subgraph of `G'`. -/
theorem Subgraph.IsRainbow.map (f : G →g G') {T : G.Subgraph} {c' : G'.EdgeLabeling α}
    (hT : T.IsRainbow (c'.pullback f)) : (T.map f).IsRainbow c' := by
  intro y₁ hy₁ y₂ hy₂ hc
  rw [Subgraph.edgeSet_map, Set.mem_image] at hy₁ hy₂
  obtain ⟨e₁, he₁, rfl⟩ := hy₁
  obtain ⟨e₂, he₂, rfl⟩ := hy₂
  have hm₁ : f.mapEdgeSet ⟨e₁, T.edgeSet_subset he₁⟩ =
      ⟨Sym2.map f e₁, (T.map f).edgeSet_subset (Subgraph.edgeSet_map f T ▸ ⟨e₁, he₁, rfl⟩)⟩ :=
    Subtype.ext rfl
  have hm₂ : f.mapEdgeSet ⟨e₂, T.edgeSet_subset he₂⟩ =
      ⟨Sym2.map f e₂, (T.map f).edgeSet_subset (Subgraph.edgeSet_map f T ▸ ⟨e₂, he₂, rfl⟩)⟩ :=
    Subtype.ext rfl
  have hpb : (c'.pullback f) ⟨e₁, T.edgeSet_subset he₁⟩ =
      (c'.pullback f) ⟨e₂, T.edgeSet_subset he₂⟩ := by
    simpa [EdgeLabeling.pullback_apply, hm₁, hm₂] using hc
  exact congrArg (Sym2.map f) (hT he₁ he₂ hpb)

/-- A vertex-injective graph homomorphism preserves and reflects rainbow subgraphs. -/
theorem Subgraph.isRainbow_map_iff_of_injective {f : G →g G'} (hf : Function.Injective f)
    (T : G.Subgraph) (c' : G'.EdgeLabeling α) :
    (T.map f).IsRainbow c' ↔ T.IsRainbow (c'.pullback f) := by
  refine ⟨fun h e₁ he₁ e₂ he₂ hc ↦ ?_, Subgraph.IsRainbow.map f⟩
  have hy₁ : Sym2.map f e₁ ∈ (T.map f).edgeSet := Subgraph.edgeSet_map f T ▸ ⟨e₁, he₁, rfl⟩
  have hy₂ : Sym2.map f e₂ ∈ (T.map f).edgeSet := Subgraph.edgeSet_map f T ▸ ⟨e₂, he₂, rfl⟩
  exact Sym2.map.injective hf (h hy₁ hy₂ hc)

/-- A graph embedding preserves and reflects rainbow subgraphs. -/
theorem Subgraph.isRainbow_map_embedding_iff (f : G ↪g G') (T : G.Subgraph)
    (c' : G'.EdgeLabeling α) :
    (T.map f.toHom).IsRainbow c' ↔ T.IsRainbow (c'.pullback f.toHom) :=
  Subgraph.isRainbow_map_iff_of_injective f.injective T c'

/-- A graph isomorphism preserves and reflects rainbow subgraphs. -/
theorem Subgraph.isRainbow_map_iso_iff (e : G ≃g G') (T : G.Subgraph)
    (c' : G'.EdgeLabeling α) :
    (T.map e.toHom).IsRainbow c' ↔ T.IsRainbow (c'.pullback e.toHom) :=
  Subgraph.isRainbow_map_iff_of_injective e.injective T c'

/-- Pushing a subgraph forward along `G ≤ H` preserves and reflects rainbow-ness under pullback. -/
theorem Subgraph.isRainbow_mapLe_iff (h : G ≤ H) (T : G.Subgraph) (c : H.EdgeLabeling α) :
    (T.map (Hom.ofLE h)).IsRainbow c ↔ T.IsRainbow (c.pullback (.ofLE h)) :=
  Subgraph.isRainbow_map_iff_of_injective Function.injective_id T c

/-- Pulling back a rainbow subgraph along an injective homomorphism yields a rainbow subgraph. -/
theorem Subgraph.IsRainbow.comap_of_injective {f : G →g G'} (hf : Function.Injective f)
    {T' : G'.Subgraph} {c' : G'.EdgeLabeling α} (hT' : T'.IsRainbow c') :
    (T'.comap f).IsRainbow (c'.pullback f) := by
  intro e₁ he₁ e₂ he₂ hc
  have hy₁ : Sym2.map f e₁ ∈ T'.edgeSet := by
    induction e₁ using Sym2.ind with | _ u v =>
    exact ((Subgraph.mem_edgeSet (G' := T'.comap f)).mp he₁).2
  have hy₂ : Sym2.map f e₂ ∈ T'.edgeSet := by
    induction e₂ using Sym2.ind with | _ u v =>
    exact ((Subgraph.mem_edgeSet (G' := T'.comap f)).mp he₂).2
  exact Sym2.map.injective hf (hT' hy₁ hy₂ hc)

/-- Extended-cardinality bound: a rainbow subgraph has at most `ENat.card α` edges. -/
theorem Subgraph.IsRainbow.encard_edgeSet_le_card {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : T.IsRainbow c) : T.edgeSet.encard ≤ ENat.card α := by
  let f : T.edgeSet → α := fun e ↦ c ⟨e.val, T.edgeSet_subset e.property⟩
  have hf : Function.Injective f := fun ⟨_, he₁⟩ ⟨_, he₂⟩ hc ↦ Subtype.ext (hT he₁ he₂ hc)
  rw [← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hf

/-- Under a finite color palette, every rainbow subgraph has finitely many edges. -/
theorem Subgraph.IsRainbow.finite_edgeSet [Finite α] {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : T.IsRainbow c) : T.edgeSet.Finite := by
  let f : T.edgeSet → α := fun e ↦ c ⟨e.val, T.edgeSet_subset e.property⟩
  have hf : Function.Injective f := fun ⟨_, he₁⟩ ⟨_, he₂⟩ hc ↦ Subtype.ext (hT he₁ he₂ hc)
  exact Finite.of_injective f hf

/-- Under a finite color palette, a rainbow subgraph has at most `Nat.card α` edges. -/
theorem Subgraph.IsRainbow.ncard_edgeSet_le_card [Finite α] {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : T.IsRainbow c) : T.edgeSet.ncard ≤ Nat.card α := by
  have hle := hT.encard_edgeSet_le_card
  rwa [← hT.finite_edgeSet.cast_ncard_eq, ENat.card_eq_coe_natCard, Nat.cast_le] at hle

/-- `Fintype` edge-count bound for a rainbow subgraph: `T.edgeSet.ncard ≤ Fintype.card α`. -/
theorem Subgraph.IsRainbow.ncard_edgeSet_le_fintypeCard [Fintype α] {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : T.IsRainbow c) : T.edgeSet.ncard ≤ Fintype.card α := by
  simpa [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_le_card

/-- `Finset` edge-count bound for a rainbow subgraph on a `Fintype` vertex type. -/
theorem Subgraph.IsRainbow.card_edgeFinset'_le_card [Fintype V] [Fintype α] {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : T.IsRainbow c) : T.edgeFinset'.card ≤ Fintype.card α := by
  have hle := hT.ncard_edgeSet_le_fintypeCard
  rwa [← T.coe_edgeFinset', Set.ncard_coe_finset] at hle

/-- The subgraph of `G` spanned by the edges in `F ∩ G.edgeSet` (with no isolated vertices). -/
@[expose]
def Subgraph.ofEdgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) : G.Subgraph where
  verts := {v | ∃ e ∈ F ∩ G.edgeSet, v ∈ e}
  Adj u v := G.Adj u v ∧ s(u, v) ∈ F
  adj_sub h := h.1
  edge_vert h := ⟨s(_, _), ⟨h.2, h.1⟩, Sym2.mem_mk_left _ _⟩
  symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩

@[simp]
theorem Subgraph.ofEdgeSet_verts (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (Subgraph.ofEdgeSet G F).verts = {v | ∃ e ∈ F ∩ G.edgeSet, v ∈ e} := rfl

@[simp]
theorem Subgraph.ofEdgeSet_adj (G : SimpleGraph V) (F : Set (Sym2 V)) (u v : V) :
    (Subgraph.ofEdgeSet G F).Adj u v ↔ G.Adj u v ∧ s(u, v) ∈ F := Iff.rfl

@[simp]
theorem Subgraph.edgeSet_ofEdgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (Subgraph.ofEdgeSet G F).edgeSet = F ∩ G.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [Subgraph.mem_edgeSet, and_comm]

/-- `Subgraph.ofEdgeSet G F` is rainbow under `c` iff `c` is injective on the `G`-edges in `F`. -/
theorem Subgraph.isRainbow_ofEdgeSet_iff (G : SimpleGraph V) (F : Set (Sym2 V))
    (c : G.EdgeLabeling α) :
    (Subgraph.ofEdgeSet G F).IsRainbow c ↔
      Set.InjOn (c ·) {e : G.edgeSet | (e : Sym2 V) ∈ F} := by
  rw [Subgraph.isRainbow_iff_injOn]
  simp

end RainbowSubgraph

/-! ### Rainbow Trees and Rainbow Steiner Trees -/

section RainbowSteinerTree

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A subgraph `T : G.Subgraph` is a *rainbow tree* under `c : G.EdgeLabeling α` if `T.coe` is a
tree and `T` is rainbow under `c`. -/
@[expose]
def IsRainbowTree (G : SimpleGraph V) (c : G.EdgeLabeling α) (T : G.Subgraph) : Prop :=
  T.coe.IsTree ∧ T.IsRainbow c

/-- Definitional expansion of `SimpleGraph.IsRainbowTree`. -/
lemma isRainbowTree_def (G : SimpleGraph V) (c : G.EdgeLabeling α) (T : G.Subgraph) :
    G.IsRainbowTree c T = (T.coe.IsTree ∧ T.IsRainbow c) := rfl

/-- Characterization of `SimpleGraph.IsRainbowTree`. -/
@[simp, grind =]
theorem isRainbowTree_iff {c : G.EdgeLabeling α} {T : G.Subgraph} :
    G.IsRainbowTree c T ↔ T.coe.IsTree ∧ T.IsRainbow c := Iff.rfl

/-- Underlying tree structure of a rainbow tree. -/
theorem IsRainbowTree.isTree {c : G.EdgeLabeling α} {T : G.Subgraph}
    (hT : G.IsRainbowTree c T) : T.coe.IsTree := hT.1

/-- Every rainbow tree is a connected subgraph. -/
theorem IsRainbowTree.connected {c : G.EdgeLabeling α} {T : G.Subgraph}
    (hT : G.IsRainbowTree c T) : T.Connected := ⟨hT.1.connected⟩

/-- Every rainbow tree is acyclic. -/
theorem IsRainbowTree.isAcyclic {c : G.EdgeLabeling α} {T : G.Subgraph}
    (hT : G.IsRainbowTree c T) : T.coe.IsAcyclic := hT.1.isAcyclic

/-- Underlying rainbow-subgraph property of a rainbow tree. -/
theorem IsRainbowTree.isRainbow {c : G.EdgeLabeling α} {T : G.Subgraph}
    (hT : G.IsRainbowTree c T) : T.IsRainbow c := hT.2

/-- Every single-vertex subgraph is a rainbow tree. -/
theorem isRainbowTree_singletonSubgraph (v : V) (c : G.EdgeLabeling α) :
    G.IsRainbowTree c (G.singletonSubgraph v) :=
  ⟨IsTree.coe_singletonSubgraph G v, Subgraph.isRainbow_singletonSubgraph v c⟩

/-- Every single-edge subgraph is a rainbow tree. -/
theorem isRainbowTree_subgraphOfAdj {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    G.IsRainbowTree c (G.subgraphOfAdj h) :=
  ⟨IsTree.coe_subgraphOfAdj h, Subgraph.isRainbow_subgraphOfAdj h c⟩

/-- Post-composing an edge labeling with an injective map preserves and reflects rainbow trees. -/
theorem isRainbowTree_compRight_iff_of_injective {T : G.Subgraph} (c : G.EdgeLabeling α)
    {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowTree (c.compRight f) T ↔ G.IsRainbowTree c T := by
  rw [isRainbowTree_iff, isRainbowTree_iff, Subgraph.isRainbow_compRight_iff_of_injective T c hf]

/-- Post-composing an edge labeling with an injective map preserves rainbow trees. -/
theorem IsRainbowTree.compRight_of_injective {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : G.IsRainbowTree c T) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowTree (c.compRight f) T :=
  (isRainbowTree_compRight_iff_of_injective c hf).mpr hT

/-- A vertex-injective graph homomorphism preserves and reflects rainbow trees. -/
theorem isRainbowTree_map_iff_of_injective {f : G →g G'} (hf : Function.Injective f)
    (T : G.Subgraph) (c' : G'.EdgeLabeling α) :
    G'.IsRainbowTree c' (T.map f) ↔ G.IsRainbowTree (c'.pullback f) T := by
  rw [isRainbowTree_iff, isRainbowTree_iff, Subgraph.isRainbow_map_iff_of_injective hf,
    (subgraphCoeIsoMap f hf T).isTree_iff]

/-- Pushing forward a rainbow tree along an injective graph homomorphism yields a rainbow tree. -/
theorem IsRainbowTree.map_of_injective {f : G →g G'} (hf : Function.Injective f)
    {T : G.Subgraph} {c' : G'.EdgeLabeling α} (hT : G.IsRainbowTree (c'.pullback f) T) :
    G'.IsRainbowTree c' (T.map f) :=
  (isRainbowTree_map_iff_of_injective hf T c').mpr hT

/-- Pushing forward a rainbow tree along `G ≤ H` yields a rainbow tree in `H`. -/
theorem IsRainbowTree.mapLe (h : G ≤ H) {T : G.Subgraph} {c : H.EdgeLabeling α}
    (hT : G.IsRainbowTree (c.pullback (.ofLE h)) T) : H.IsRainbowTree c (T.map (.ofLE h)) :=
  hT.map_of_injective Function.injective_id

/-- Under a finite color palette, every rainbow tree has finitely many vertices. -/
theorem IsRainbowTree.finite_verts [Finite α] {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : G.IsRainbowTree c T) : T.verts.Finite := by
  obtain ⟨r, hr⟩ := hT.isTree.connected.nonempty
  have hst : G.IsSteinerTree T.verts T := ⟨hT.isTree, Set.Subset.rfl⟩
  rw [hst.verts_eq_of_mem hr]
  refine Set.Finite.insert r ?_
  have hEq : {v | ∃ e ∈ T.edgeSet, v ∈ e} = ⋃ e ∈ T.edgeSet, {v : V | v ∈ e} := by
    ext v
    simp
  rw [hEq]
  refine hT.isRainbow.finite_edgeSet.biUnion fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hpair : {v : V | v ∈ s(a, b)} = {a, b} := by
    ext v
    simp [Sym2.mem_iff]
  rw [hpair]
  exact Set.toFinite _

/-- Under a finite color palette, a rainbow tree satisfies `|E(T)| + 1 = |V(T)|`. -/
theorem IsRainbowTree.ncard_edgeSet_add_one [Finite α] {T : G.Subgraph} {c : G.EdgeLabeling α}
    (hT : G.IsRainbowTree c T) : T.edgeSet.ncard + 1 = T.verts.ncard := by
  have : Finite T.verts := hT.finite_verts.to_subtype
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.verts → V)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simpa [Sym2.eq, Subtype.ext_iff] using h
  have hnc : T.coe.edgeSet.ncard = T.edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj, T.image_coe_edgeSet_coe]
  rw [← hnc, hT.isTree.ncard_edgeSet_add_one, Nat.card_coe_set_eq]

/-- Under a finite color palette, every rainbow tree has at most `Nat.card α + 1` vertices. -/
theorem IsRainbowTree.ncard_verts_le_card_add_one [Finite α] {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : G.IsRainbowTree c T) : T.verts.ncard ≤ Nat.card α + 1 := by
  rw [← hT.ncard_edgeSet_add_one]
  exact Nat.add_le_add_right hT.isRainbow.ncard_edgeSet_le_card 1

/-- `Fintype` vertex-count bound for a rainbow tree: `T.verts.ncard ≤ Fintype.card α + 1`. -/
theorem IsRainbowTree.ncard_verts_le_fintypeCard_add_one [Fintype α] {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : G.IsRainbowTree c T) : T.verts.ncard ≤ Fintype.card α + 1 := by
  simpa [Nat.card_eq_fintype_card] using hT.ncard_verts_le_card_add_one

/-- A subgraph `T : G.Subgraph` is a *rainbow `S`-Steiner tree* under `c : G.EdgeLabeling α` if
`G.IsSteinerTree S T` and `T` is rainbow under `c`. -/
@[expose]
def IsRainbowSteinerTree (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (S : Set V) (T : G.Subgraph) : Prop :=
  G.IsSteinerTree S T ∧ T.IsRainbow c

/-- Definitional expansion of `SimpleGraph.IsRainbowSteinerTree`. -/
lemma isRainbowSteinerTree_def (G : SimpleGraph V) (c : G.EdgeLabeling α)
    (S : Set V) (T : G.Subgraph) :
    G.IsRainbowSteinerTree c S T = (G.IsSteinerTree S T ∧ T.IsRainbow c) := rfl

/-- Characterization of `SimpleGraph.IsRainbowSteinerTree`. -/
@[simp, grind =]
theorem isRainbowSteinerTree_iff {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph} :
    G.IsRainbowSteinerTree c S T ↔ G.IsSteinerTree S T ∧ T.IsRainbow c := Iff.rfl

/-- Characterization of `SimpleGraph.IsRainbowSteinerTree` via `SimpleGraph.IsRainbowTree`. -/
theorem isRainbowSteinerTree_iff_isRainbowTree_and_subset {c : G.EdgeLabeling α}
    {S : Set V} {T : G.Subgraph} :
    G.IsRainbowSteinerTree c S T ↔ G.IsRainbowTree c T ∧ S ⊆ T.verts := by
  simp only [isRainbowSteinerTree_iff, isSteinerTree_iff, isRainbowTree_iff]
  tauto

/-- Underlying Steiner-tree property of a rainbow Steiner tree. -/
theorem IsRainbowSteinerTree.isSteinerTree {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : G.IsSteinerTree S T := hT.1

/-- Underlying rainbow-tree property of a rainbow Steiner tree. -/
theorem IsRainbowSteinerTree.isRainbowTree {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : G.IsRainbowTree c T := ⟨hT.1.isTree, hT.2⟩

/-- Every rainbow Steiner tree is a tree subgraph. -/
theorem IsRainbowSteinerTree.isTree {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : T.coe.IsTree := hT.1.isTree

/-- Every rainbow Steiner tree is connected. -/
theorem IsRainbowSteinerTree.connected {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : T.Connected := hT.1.connected

/-- Every rainbow Steiner tree is acyclic. -/
theorem IsRainbowSteinerTree.isAcyclic {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : T.coe.IsAcyclic := hT.1.isAcyclic

/-- Underlying rainbow-subgraph property of a rainbow Steiner tree. -/
theorem IsRainbowSteinerTree.isRainbow {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : T.IsRainbow c := hT.2

/-- Every rainbow `S`-Steiner tree contains `S` in its vertex set. -/
theorem IsRainbowSteinerTree.subset_verts {c : G.EdgeLabeling α} {S : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S T) : S ⊆ T.verts := hT.1.subset_verts

/-- Shrinking the terminal set preserves rainbow Steiner trees. -/
theorem IsRainbowSteinerTree.mono_terminals {c : G.EdgeLabeling α} {S₁ S₂ : Set V} {T : G.Subgraph}
    (hT : G.IsRainbowSteinerTree c S₂ T) (hS : S₁ ⊆ S₂) : G.IsRainbowSteinerTree c S₁ T :=
  ⟨hT.isSteinerTree.mono_terminals hS, hT.isRainbow⟩

/-- Post-composing an edge labeling with an injective map preserves and reflects rainbow Steiner
trees. -/
theorem isRainbowSteinerTree_compRight_iff_of_injective {S : Set V} {T : G.Subgraph}
    (c : G.EdgeLabeling α) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowSteinerTree (c.compRight f) S T ↔ G.IsRainbowSteinerTree c S T := by
  rw [isRainbowSteinerTree_iff, isRainbowSteinerTree_iff,
    Subgraph.isRainbow_compRight_iff_of_injective T c hf]

/-- Post-composing an edge labeling with an injective map preserves rainbow Steiner trees. -/
theorem IsRainbowSteinerTree.compRight_of_injective {S : Set V} {T : G.Subgraph}
    {c : G.EdgeLabeling α} (hT : G.IsRainbowSteinerTree c S T) {f : α → β}
    (hf : Function.Injective f) : G.IsRainbowSteinerTree (c.compRight f) S T :=
  (isRainbowSteinerTree_compRight_iff_of_injective c hf).mpr hT

/-- Pushing forward a rainbow `S`-Steiner tree along an injective graph homomorphism produces a
rainbow `(f '' S)`-Steiner tree. -/
theorem IsRainbowSteinerTree.map_of_injective {f : G →g G'} (hf : Function.Injective f)
    {S : Set V} {T : G.Subgraph} {c' : G'.EdgeLabeling α}
    (hT : G.IsRainbowSteinerTree (c'.pullback f) S T) :
    G'.IsRainbowSteinerTree c' (f '' S) (T.map f) := by
  rw [isRainbowSteinerTree_iff_isRainbowTree_and_subset] at hT ⊢
  exact ⟨hT.1.map_of_injective hf, Set.image_mono hT.2⟩

/-- Pushing forward a rainbow `S`-Steiner tree along `G ≤ H` produces a rainbow `S`-Steiner tree in
`H`. -/
theorem IsRainbowSteinerTree.mapLe (h : G ≤ H) {S : Set V} {T : G.Subgraph}
    {c : H.EdgeLabeling α} (hT : G.IsRainbowSteinerTree (c.pullback (.ofLE h)) S T) :
    H.IsRainbowSteinerTree c S (T.map (.ofLE h)) := by
  simpa using hT.map_of_injective Function.injective_id

/-- A vertex-injective graph homomorphism preserves and reflects rainbow Steiner trees. -/
theorem isRainbowSteinerTree_map_iff_of_injective {f : G →g G'} (hf : Function.Injective f)
    (S : Set V) (T : G.Subgraph) (c' : G'.EdgeLabeling α) :
    G'.IsRainbowSteinerTree c' (f '' S) (T.map f) ↔
      G.IsRainbowSteinerTree (c'.pullback f) S T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_injective hf⟩
  rw [isRainbowSteinerTree_iff_isRainbowTree_and_subset,
    ← isRainbowTree_map_iff_of_injective hf]
  refine ⟨h.isRainbowTree, ?_⟩
  intro v hv
  obtain ⟨w, hw, hvw⟩ := h.subset_verts ⟨v, hv, rfl⟩
  rwa [← hf hvw]

/-- A graph isomorphism preserves and reflects rainbow Steiner trees. -/
theorem Iso.isRainbowSteinerTree_map_iff (e : G ≃g G') (S : Set V) (T : G.Subgraph)
    (c' : G'.EdgeLabeling α) :
    G'.IsRainbowSteinerTree c' (e '' S) (T.map e.toHom) ↔
      G.IsRainbowSteinerTree (c'.pullback e.toHom) S T :=
  isRainbowSteinerTree_map_iff_of_injective e.injective S T c'

/-- Every connected rainbow subgraph `H` spanning `S` contains a rainbow `S`-Steiner tree `T ≤ H`.
-/
theorem exists_isRainbowSteinerTree_le_of_connected {c : G.EdgeLabeling α} {S : Set V}
    {H : G.Subgraph} (hH : H.Connected) (hS : S ⊆ H.verts) (hr : H.IsRainbow c) :
    ∃ T ≤ H, G.IsRainbowSteinerTree c S T := by
  obtain ⟨T, hle, hT⟩ := exists_isSteinerTree_le_of_connected hH hS
  exact ⟨T, hle, hT, hr.anti hle⟩

/-- A rainbow Steiner tree for a nontrivial terminal set forces the color palette to be nonempty.
-/
theorem IsRainbowSteinerTree.nonempty_palette_of_nontrivial {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) (hS : S.Nontrivial) : Nonempty α := by
  obtain ⟨u, hu, v, hv, huv⟩ := hS
  obtain ⟨p⟩ := hT.connected ⟨u, hT.subset_verts hu⟩ ⟨v, hT.subset_verts hv⟩
  cases p with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨c ⟨s(u, _), T.adj_sub hadj⟩⟩

/-- Under a finite color palette, any rainbow `S`-Steiner tree satisfies `S.ncard - 1 ≤ Nat.card α`.
-/
theorem IsRainbowSteinerTree.sub_one_le_card [Finite α] {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) : S.ncard - 1 ≤ Nat.card α := by
  have hle : S.ncard ≤ T.verts.ncard :=
    Set.ncard_le_ncard hT.subset_verts hT.isRainbowTree.finite_verts
  have hverts := hT.isRainbowTree.ncard_verts_le_card_add_one
  omega

/-- `Fintype` terminal bound for a rainbow `S`-Steiner tree: `S.ncard - 1 ≤ Fintype.card α`. -/
theorem IsRainbowSteinerTree.sub_one_le_fintypeCard [Fintype α] {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) : S.ncard - 1 ≤ Fintype.card α := by
  simpa [Nat.card_eq_fintype_card] using hT.sub_one_le_card

/-! #### Bridge between Rainbow Paths and Rainbow `{u, v}`-Steiner Trees -/

/-- The subgraph `p.toSubgraph` of any rainbow walk `p` is rainbow. -/
theorem Walk.IsRainbow.isRainbow_toSubgraph {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (hp : p.IsRainbow c) : p.toSubgraph.IsRainbow c := by
  intro e₁ he₁ e₂ he₂ hc
  rw [p.mem_edges_toSubgraph, ← Walk.edgeList_map_val] at he₁ he₂
  obtain ⟨d₁, hd₁, hval₁⟩ := List.mem_map.mp he₁
  obtain ⟨d₂, hd₂, hval₂⟩ := List.mem_map.mp he₂
  have hc' : c d₁ = c d₂ := by
    have h₁ : d₁ = ⟨e₁, hval₁ ▸ d₁.property⟩ := Subtype.ext hval₁
    have h₂ : d₂ = ⟨e₂, hval₂ ▸ d₂.property⟩ := Subtype.ext hval₂
    rwa [h₁, h₂]
  have hd := nodup_map_injOn (Walk.isRainbow_iff.mp hp) hd₁ hd₂ hc'
  exact hval₁.symm.trans ((congrArg Subtype.val hd).trans hval₂)

/-- The subgraph `p.toSubgraph` of a simple path `p` is a tree. -/
theorem Walk.IsPath.coe_isTree_toSubgraph {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.coe.IsTree := by
  classical
  exact (hp.pathGraphIsoToSubgraph.isTree_iff).mp (isTree_pathGraph_add_one p.length)

/-- Every rainbow path `p : G.Walk u v` induces a rainbow `{u, v}`-Steiner tree `p.toSubgraph`.
-/
theorem Walk.IsPath.isRainbowSteinerTree_toSubgraph {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {c : G.EdgeLabeling α} (hr : p.IsRainbow c) :
    G.IsRainbowSteinerTree c {u, v} p.toSubgraph := by
  refine ⟨⟨hp.coe_isTree_toSubgraph, ?_⟩, hr.isRainbow_toSubgraph⟩
  intro w hw
  rcases hw with rfl | rfl
  · exact p.start_mem_verts_toSubgraph
  · exact p.end_mem_verts_toSubgraph

/-- Any rainbow `S`-Steiner tree contains a rainbow simple path in `G` between any two vertices of
`S`, whose subgraph lies inside `T`. -/
theorem IsRainbowSteinerTree.exists_isPath_isRainbow {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c ∧ p.toSubgraph ≤ T := by
  obtain ⟨q, hq⟩ := hT.connected.coe.exists_isPath ⟨u, hT.subset_verts hu⟩ ⟨v, hT.subset_verts hv⟩
  have hq_rain : (q.map T.hom).IsRainbow c := by
    rw [Walk.isRainbow_map_iff]
    refine hq.isTrail.isRainbow_of_injective ?_
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hc
    have ht₁ : Sym2.map T.hom e₁ ∈ T.edgeSet := by
      induction e₁ using Sym2.ind with | _ x y => exact T.mem_edgeSet.mpr he₁
    have ht₂ : Sym2.map T.hom e₂ ∈ T.edgeSet := by
      induction e₂ using Sym2.ind with | _ x y => exact T.mem_edgeSet.mpr he₂
    exact Subtype.ext (Sym2.map.injective T.hom_injective (hT.isRainbow ht₁ ht₂ hc))
  have hq_sub : (q.map T.hom).toSubgraph ≤ T := by
    rw [Walk.toSubgraph_map]
    exact (Subgraph.map_mono le_top).trans (Subgraph.map_hom_top T).le
  exact ⟨q.map T.hom, hq.map T.hom_injective, hq_rain, hq_sub⟩

/-- Any rainbow `{u, v}`-Steiner tree contains a rainbow simple path from `u` to `v`. -/
theorem IsRainbowSteinerTree.exists_isPath_isRainbow_pair {c : G.EdgeLabeling α} {u v : V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c {u, v} T) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsRainbow c := by
  obtain ⟨p, hp, hr, -⟩ := hT.exists_isPath_isRainbow (u := u) (v := v) (by simp) (by simp)
  exact ⟨p, hp, hr⟩

end RainbowSteinerTree

end SimpleGraph

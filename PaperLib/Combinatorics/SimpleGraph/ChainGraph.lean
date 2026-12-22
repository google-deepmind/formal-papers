module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Chain Graphs and Double Nested Graphs

Reusable Layer-3 simple-graph theory for chain graphs (`SimpleGraph.IsChainGraph`, the
`{2K₂, C₃, C₅}`-free simple graphs), nested bipartitions (`SimpleGraph.IsNestedBipartition`),
component structure and isolated-vertex deletion (`SimpleGraph.not_isIsolated_induce_support`,
`SimpleGraph.isoSupportSumBot`), double nested graphs (`SimpleGraph.doubleNestedGraph`), finite
structural classification and parameter uniqueness up to part swap, and explicit isomorphism
bridges to complete bipartite graphs and double stars.

## Main declarations

* `SimpleGraph.IsChainGraph`, `SimpleGraph.IsNestedBipartition`
* `SimpleGraph.tfae_isChainGraph`,
  `SimpleGraph.isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph`,
  `SimpleGraph.isChainGraph_iff_exists_isNestedBipartition`,
  `SimpleGraph.isChainGraph_iff_isBipartite_and_isEmpty_cycleGraph_four_compl`
* `SimpleGraph.IsChainGraph.reachable_of_adj_of_adj`,
  `SimpleGraph.IsChainGraph.connected_induce_support`
* `SimpleGraph.doubleNestedGraph`, `SimpleGraph.doubleNestedGraphCommIso`,
  `SimpleGraph.degree_doubleNestedGraph_inl`, `SimpleGraph.degree_doubleNestedGraph_inr`,
  `SimpleGraph.card_edgeFinset_doubleNestedGraph`, `SimpleGraph.isChainGraph_doubleNestedGraph`,
  `SimpleGraph.connected_doubleNestedGraph`, `SimpleGraph.connected_compl_doubleNestedGraph`
* `SimpleGraph.IsChainGraph.exists_iso_doubleNestedGraph`,
  `SimpleGraph.IsChainGraph.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot`,
  `SimpleGraph.nonempty_iso_doubleNestedGraph_iff`,
  `SimpleGraph.nonempty_iso_doubleNestedGraph_two_iff`
* `SimpleGraph.doubleNestedGraphOneIsoCompleteBipartite`,
  `SimpleGraph.doubleStarIsoDoubleNestedGraph`,
  `SimpleGraph.nonempty_iso_doubleStar_doubleNestedGraph_two_iff`
-/

@[expose] public section

namespace SimpleGraph

section Basic
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a **chain graph** if it is `{2K₂, C₃, C₅}`-free. -/
def IsChainGraph (G : SimpleGraph V) : Prop := IsEmpty (twoK2Graph ↪g G) ∧ G.IsC3C5Free

lemma isChainGraph_def (G : SimpleGraph V) :
    G.IsChainGraph = (IsEmpty (twoK2Graph ↪g G) ∧ G.IsC3C5Free) := rfl

-- `@[simp]` omitted on `isChainGraph_iff` so `isChainGraph_bot` and `isChainGraph_sum_bot_iff`
-- stay in `simpNF`.
@[grind =] theorem isChainGraph_iff : G.IsChainGraph ↔ IsEmpty (twoK2Graph ↪g G) ∧ G.IsC3C5Free :=
  Iff.rfl

/-- Every chain graph is `2K₂`-free. -/
theorem IsChainGraph.isEmpty_twoK2Graph_embedding (h : G.IsChainGraph) :
    IsEmpty (twoK2Graph ↪g G) := h.1

/-- Every chain graph is `{C₃, C₅}`-free. -/
theorem IsChainGraph.isC3C5Free (h : G.IsChainGraph) : G.IsC3C5Free := h.2

/-- An ordered pair `(U, W)` is a **nested bipartition** of `G` if `G.IsBipartiteWith U W`,
`U ∪ W = Set.univ`, and open neighborhoods within `U` and within `W` are pairwise comparable. -/
def IsNestedBipartition (G : SimpleGraph V) (U W : Set V) : Prop :=
  G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
    (∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
      G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) ∧
    (∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃w₂⦄, w₂ ∈ W →
      G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁)

lemma isNestedBipartition_def (G : SimpleGraph V) (U W : Set V) :
    G.IsNestedBipartition U W = (G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
      (∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
        G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) ∧
      (∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃w₂⦄, w₂ ∈ W →
        G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁)) := rfl

@[simp, grind =] theorem isNestedBipartition_iff {U W : Set V} :
    G.IsNestedBipartition U W ↔ G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
      (∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
        G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) ∧
      (∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃w₂⦄, w₂ ∈ W →
        G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁) := Iff.rfl

/-- A nested bipartition `(U, W)` is a bipartition of `G`. -/
theorem IsNestedBipartition.isBipartiteWith {U W : Set V} (h : G.IsNestedBipartition U W) :
    G.IsBipartiteWith U W := h.1

/-- The parts `U` and `W` of a nested bipartition are disjoint. -/
theorem IsNestedBipartition.disjoint {U W : Set V} (h : G.IsNestedBipartition U W) :
    Disjoint U W := h.1.disjoint

/-- The parts `U` and `W` of a nested bipartition cover `Set.univ`. -/
theorem IsNestedBipartition.union_eq_univ {U W : Set V} (h : G.IsNestedBipartition U W) :
    U ∪ W = Set.univ := h.2.1

/-- Swapping `(U, W) ↦ (W, U)` preserves `SimpleGraph.IsNestedBipartition`. -/
theorem IsNestedBipartition.symm {U W : Set V} (h : G.IsNestedBipartition U W) :
    G.IsNestedBipartition W U := ⟨h.1.symm, Set.union_comm U W ▸ h.2.1, h.2.2.2, h.2.2.1⟩

theorem isNestedBipartition_comm {U W : Set V} :
    G.IsNestedBipartition U W ↔ G.IsNestedBipartition W U := ⟨.symm, .symm⟩

/-- On a bipartition `(U, W)` of `G`, neighborhood comparability on `U` implies it on `W`. -/
theorem isNestedBipartition_of_left {U W : Set V} (hbip : G.IsBipartiteWith U W)
    (huniv : U ∪ W = Set.univ) (hU : ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
      G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) :
    G.IsNestedBipartition U W := by
  refine ⟨hbip, huniv, hU, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩; by_contra! hncmp
  obtain ⟨u₁, hu₁w₁, hu₁nw₂⟩ := Set.not_subset.mp hncmp.1
  obtain ⟨u₂, hu₂w₂, hu₂nw₁⟩ := Set.not_subset.mp hncmp.2
  rcases hU (hbip.mem_of_mem_adj' hw₁ hu₁w₁.symm) (hbip.mem_of_mem_adj' hw₂ hu₂w₂.symm) with h | h
  exacts [hu₂nw₁ (h hu₁w₁.symm).symm, hu₁nw₂ (h hu₂w₂.symm).symm]

/-- Pulling back along an induced graph embedding `f : G ↪g H` preserves `IsChainGraph`. -/
theorem IsChainGraph.of_embedding (h : H.IsChainGraph) (f : G ↪g H) : G.IsChainGraph :=
  ⟨⟨fun e ↦ h.1.false (f.comp e)⟩, h.2.of_embedding f⟩

/-- Graph isomorphisms preserve and reflect `IsChainGraph`. -/
theorem Iso.isChainGraph_iff (e : G ≃g H) : G.IsChainGraph ↔ H.IsChainGraph :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Every induced subgraph `G.induce S` of a chain graph `G` is a chain graph. -/
theorem IsChainGraph.induce (h : G.IsChainGraph) (S : Set V) : (G.induce S).IsChainGraph :=
  h.of_embedding (Embedding.induce S)

private noncomputable def liftEmbeddingSumBot {I : Type*} {α : Type} {P : SimpleGraph α}
    (hnoIso : ∀ a : α, ∃ b : α, P.Adj a b) (f : P ↪g G ⊕g (⊥ : SimpleGraph I)) : P ↪g G :=
  have hleft (a : α) : ∃ v : V, f a = .inl v := by
    obtain ⟨b, hab⟩ := hnoIso a; have hadj := f.map_adj_iff.mpr hab
    rcases hx : f a with v | i <;> rcases hy : f b with w | _
    exacts [⟨v, rfl⟩, ⟨v, rfl⟩, absurd (hx ▸ hy ▸ hadj).symm (not_adj_sum_inl_inr w i),
      False.elim (sum_adj_inr.mp (hx ▸ hy ▸ hadj))]
  let g (a : α) : V := (hleft a).choose
  have hg (a : α) : f a = .inl (g a) := (hleft a).choose_spec
  { toFun := g, inj' := fun a b hab ↦ f.injective (by rw [hg a, hg b, hab]),
    map_rel_iff' := fun {a b} ↦ by
      change G.Adj (g a) (g b) ↔ P.Adj a b; rw [← f.map_adj_iff, hg a, hg b, sum_adj_inl] }

/-- Adding or removing a disjoint edgeless graph `⊥` preserves `IsChainGraph`. -/
@[simp] theorem isChainGraph_sum_bot_iff (I : Type*) :
    (G ⊕g (⊥ : SimpleGraph I)).IsChainGraph ↔ G.IsChainGraph :=
  ⟨fun h ↦ h.of_embedding Embedding.sumInl, fun h ↦
    ⟨⟨fun f ↦ h.1.false (liftEmbeddingSumBot (by decide) f)⟩,
      fun ⟨f⟩ ↦ h.2.1 ⟨liftEmbeddingSumBot (by decide) f⟩,
      fun ⟨f⟩ ↦ h.2.2 ⟨liftEmbeddingSumBot (by decide) f⟩⟩⟩

@[simp] theorem isChainGraph_bot_sum_iff (I : Type*) :
    ((⊥ : SimpleGraph I) ⊕g G).IsChainGraph ↔ G.IsChainGraph :=
  Iso.sumComm.isChainGraph_iff.trans (isChainGraph_sum_bot_iff I)

/-- The edgeless graph `⊥` on any vertex type is a chain graph. -/
@[simp] theorem isChainGraph_bot : (⊥ : SimpleGraph V).IsChainGraph :=
  ⟨⟨fun f ↦ f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))⟩, isC3C5Free_bot⟩

/-- Every complete bipartite graph `completeBipartiteGraph V W` is a chain graph. -/
theorem isChainGraph_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).IsChainGraph := by
  refine ⟨⟨fun f ↦ ?_⟩, (IsBipartite.completeBipartiteGraph V W).isC3C5Free⟩
  have h01 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
  have h23 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
  have hn02 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0))
  have hn03 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 1))
  rcases hx0 : f (.inl 0) with _ | _ <;> rcases hx1 : f (.inl 1) with _ | _ <;>
    rcases hx2 : f (.inr 0) with _ | _ <;> rcases hx3 : f (.inr 1) with _ | _ <;>
    simp_all [completeBipartiteGraph_adj]
end Basic

section Characterization
variable {V : Type*} {G : SimpleGraph V}

private def twoK2GraphEmbeddingCycleGraphOfTwoLe {m : ℕ} (hm : 2 ≤ m) :
    twoK2Graph ↪g cycleGraph (2 * m + 3) :=
  have edge {a b : ℕ} (hb : b < 2 * m + 3) (h1 : b = a + 1) :
      (cycleGraph (2 * m + 3)).Adj ⟨a, by omega⟩ ⟨b, hb⟩ := by
    rw [cycleGraph_adj']; right
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp; omega))]; simp [h1]
  have nonedge {a b : ℕ} (ha : a < b) (hb : b < 2 * m + 3) (h1 : b ≠ a + 1)
      (hc : ¬ (a = 0 ∧ b + 1 = 2 * m + 3)) :
      ¬ (cycleGraph (2 * m + 3)).Adj ⟨a, ha.trans hb⟩ ⟨b, hb⟩ := by
    rw [cycleGraph_adj']; rintro (h | h)
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr ha)] at h; simp at h; omega
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr ha.le)] at h; simp at h; omega
  twoK2GraphEmbedding (v₀ := ⟨0, by omega⟩) (v₁ := ⟨1, by omega⟩)
    (v₂ := ⟨3, by omega⟩) (v₃ := ⟨4, by omega⟩) (edge (by omega) rfl) (edge (by omega) rfl)
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))
    (nonedge (by decide) (by omega) (by decide) (by omega))

private def cycleGraphEmbeddingOfMinimalOddWalk {u : V} (p : G.Walk u u) (hodd : Odd p.length)
    (hmin : ∀ ⦃w : V⦄ (q : G.Walk w w), Odd q.length → p.length ≤ q.length) :
    cycleGraph p.length ↪g G := by
  have h3 : 3 ≤ p.length := by
    rcases p with _ | ⟨h₁, _ | ⟨_, _⟩⟩
    · simp at hodd
    · exact absurd rfl h₁.ne
    · obtain ⟨k, hk⟩ := hodd; simp only [Walk.length_cons] at hk ⊢; omega
  have subwalk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      ∃ s : G.Walk (p.getVert i) (p.getVert j), s.length = j - i :=
    ⟨((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij]),
      by rw [Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)]⟩
  have complWalk (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
      ∃ r : G.Walk (p.getVert j) (p.getVert i), r.length = p.length - (j - i) :=
    ⟨(p.drop j).append (p.take i), by
      rw [Walk.length_append, Walk.drop_length, Walk.take_length, Nat.min_eq_left (hij.trans hj)]
      omega⟩
  have odd_split {a b : V} (w₁ : G.Walk a a) (w₂ : G.Walk b b) (ho : Odd (w₁.length + w₂.length)) :
      p.length ≤ w₁.length ∨ p.length ≤ w₂.length :=
    (Nat.even_or_odd w₁.length).elim
      (fun he₁ ↦ (Nat.even_or_odd w₂.length).elim
        (fun he₂ ↦ absurd (he₁.add he₂) (Nat.not_even_iff_odd.mpr ho))
        (fun ho₂ ↦ .inr (hmin w₂ ho₂))) (fun ho₁ ↦ .inl (hmin w₁ ho₁))
  have hinj : Function.Injective (fun i : Fin p.length ↦ p.getVert i.val) := by
    intro i j hij; by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    obtain ⟨s, hs⟩ := subwalk i.val j.val hlt.le j.isLt.le
    obtain ⟨r, hr⟩ := complWalk i.val j.val hlt.le j.isLt.le
    let s' := s.copy rfl hij.symm; let r' := r.copy hij.symm rfl
    have hsum : s'.length + r'.length = p.length := by
      rw [Walk.length_copy, Walk.length_copy, hs, hr]; omega
    rcases odd_split s' r' (hsum.symm ▸ hodd) with hle | hle <;>
      [rw [Walk.length_copy, hs] at hle; rw [Walk.length_copy, hr] at hle] <;> omega
  have hno_chord (i j : ℕ) (hij : i + 1 < j) (hj : j < p.length)
      (hclose : ¬ (i = 0 ∧ j + 1 = p.length)) (hadj : G.Adj (p.getVert i) (p.getVert j)) :
      False := by
    obtain ⟨s, hs⟩ := subwalk i j (by omega) hj.le; obtain ⟨r, hr⟩ := complWalk i j (by omega) hj.le
    let c₁ := s.concat hadj.symm; let c₂ := r.concat hadj
    have ho : Odd (c₁.length + c₂.length) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by rw [Walk.length_concat, Walk.length_concat, hs, hr]; omega⟩
    rcases odd_split c₁ c₂ ho with hle | hle <;>
      [rw [Walk.length_concat, hs] at hle; rw [Walk.length_concat, hr] at hle] <;> omega
  have key {a b : Fin p.length} (hab : (b - a).val = 1) :
      G.Adj (p.getVert a.val) (p.getVert b.val) := by
    rcases Nat.lt_or_ge b.val a.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
      rw [show a.val = p.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
      exact p.adj_penultimate (Walk.not_nil_iff_lt_length.mpr (by omega))
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
      exact (show b.val = a.val + 1 by omega) ▸ p.adj_getVert_succ a.isLt
  refine ⟨⟨fun i ↦ p.getVert i.val, hinj⟩, fun {i j} ↦
    ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩⟩
  have hne : i ≠ j := fun h ↦ hadj.ne (congrArg (fun k : Fin p.length ↦ p.getVert k.val) h)
  rw [cycleGraph_adj']
  wlog hlt : i.val < j.val generalizing i j
  · exact (this hadj.symm hne.symm
      (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))).symm
  by_cases h1 : j.val = i.val + 1
  · exact .inr (by rw [Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)]; omega)
  · exact if hclose : i.val = 0 ∧ j.val + 1 = p.length then
      .inl (by rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]; omega)
    else False.elim (hno_chord i.val j.val (by omega) j.isLt hclose hadj)

/-- Every chain graph (`{2K₂, C₃, C₅}`-free) is bipartite (`2`-colorable). -/
theorem IsChainGraph.isBipartite (hG : G.IsChainGraph) : G.IsBipartite := by
  by_contra hnbip; rw [isBipartite_iff_forall_walk_even_length] at hnbip; push Not at hnbip
  obtain ⟨u₀, p₀, m₀, hm₀⟩ := hnbip; classical
  let P (m : ℕ) : Prop := ∃ (u : V) (p : G.Walk u u), p.length = 2 * m + 1
  have hex : ∃ m, P m := ⟨m₀, u₀, p₀, hm₀⟩
  let m := Nat.find hex; obtain ⟨u, p, hlen⟩ : P m := Nat.find_spec hex
  let emb : cycleGraph p.length ↪g G := cycleGraphEmbeddingOfMinimalOddWalk p ⟨m, hlen⟩
    fun {w} q ⟨k, hk⟩ ↦ by have := Nat.find_min' hex ⟨w, q, hk⟩; omega
  have hm_ge : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega] at hlen
    rcases p with _ | ⟨hadj, _ | _⟩
    · simp at hlen
    · exact absurd rfl hadj.ne
    · simp only [Walk.length_cons] at hlen; omega
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with hm1 | hm2 | hm3
  · exact hG.2.1 ⟨(show p.length = 3 by omega) ▸ emb⟩
  · exact hG.2.2 ⟨(show p.length = 5 by omega) ▸ emb⟩
  · exact hG.1.false (((show 2 * (m - 1) + 3 = p.length by omega) ▸ emb).comp
      (twoK2GraphEmbeddingCycleGraphOfTwoLe (by omega)))

/-- **Four-Way Characterization of Chain Graphs**: for `G : SimpleGraph V`, `(1)` `G.IsChainGraph`,
`(2)` `G` is bipartite and `2K₂`-free, `(3)` `G` admits a nested bipartition, and `(4)` `G` is
bipartite and `cycleGraph 4` does not embed into `Gᶜ` are equivalent. -/
theorem tfae_isChainGraph (G : SimpleGraph V) :
    List.TFAE [G.IsChainGraph, G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G),
      ∃ U W : Set V, G.IsNestedBipartition U W, G.IsBipartite ∧ IsEmpty (cycleGraph 4 ↪g Gᶜ)] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.isBipartite, h.1⟩
  tfae_have 2 → 3 := by
    rintro ⟨⟨c⟩, h2K2⟩; let U : Set V := {v | c v = 0}; let W : Set V := {v | c v = 1}
    have hdisj : Disjoint U W := Set.disjoint_left.mpr fun v hv0 hv1 ↦
      absurd ((hv0 : c v = 0).symm.trans (hv1 : c v = 1)) (by decide)
    have huniv : U ∪ W = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
      have := (c v).isLt; exact (by omega : (c v).val = 0 ∨ (c v).val = 1).imp Fin.ext Fin.ext
    have hbip : G.IsBipartiteWith U W :=
      { disjoint := hdisj, mem_of_adj := fun {x y} hxy ↦ by
          have hne := c.valid hxy
          rcases Set.eq_univ_iff_forall.mp huniv x with hxU | hxW <;>
            rcases Set.eq_univ_iff_forall.mp huniv y with hyU | hyW
          exacts [absurd (hxU.trans hyU.symm) hne, .inl ⟨hxU, hyW⟩, .inr ⟨hxW, hyU⟩,
            absurd (hxW.trans hyW.symm) hne] }
    refine ⟨U, W, isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩; by_contra! hncmp
    obtain ⟨w₁, hw₁₁, hw₁₂⟩ := Set.not_subset.mp hncmp.1
    obtain ⟨w₂, hw₂₂, hw₂₁⟩ := Set.not_subset.mp hncmp.2
    exact h2K2.false (twoK2GraphEmbedding hw₁₁ hw₂₂
      (fun h ↦ Set.disjoint_left.mp hdisj hu₂ (hbip.mem_of_mem_adj hu₁ h))
      hw₂₁ (fun h ↦ hw₁₂ h.symm) (fun h ↦ Set.disjoint_left.mp hdisj
        (hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj hu₂ hw₂₂) h) (hbip.mem_of_mem_adj hu₁ hw₁₁)))
  tfae_have 3 → 2 := by
    rintro ⟨U, W, hUW⟩; refine ⟨hUW.1.isBipartite, ⟨fun f ↦ ?_⟩⟩
    have h01 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
    have h23 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
    have hn02 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0))
    have hn03 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 1))
    have hn12 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 0))
    have hn13 := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 1))
    have refute (u₁ w₁ u₂ w₂ : V) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (he₁ : G.Adj u₁ w₁)
        (he₂ : G.Adj u₂ w₂) (hc₁ : ¬ G.Adj u₁ w₂) (hc₂ : ¬ G.Adj u₂ w₁) : False :=
      (hUW.2.2.1 hu₁ hu₂).elim (fun h ↦ hc₂ (h he₁)) (fun h ↦ hc₁ (h he₂))
    rcases hUW.1.mem_of_adj h01 with ⟨h0U, _⟩ | ⟨_, h1U⟩ <;>
      rcases hUW.1.mem_of_adj h23 with ⟨h2U, _⟩ | ⟨_, h3U⟩
    exacts [refute _ _ _ _ h0U h2U h01 h23 hn03 (hn12 ·.symm),
      refute _ _ _ _ h0U h3U h01 h23.symm hn02 (hn13 ·.symm),
      refute _ _ _ _ h1U h2U h01.symm h23 hn13 (hn02 ·.symm),
      refute _ _ _ _ h1U h3U h01.symm h23.symm hn12 (hn03 ·.symm)]
  tfae_have 2 ↔ 4 := and_congr_right' isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl
  tfae_have 2 → 1 := fun ⟨hbip, h2K2⟩ ↦ ⟨h2K2, hbip.isC3C5Free⟩
  tfae_finish

/-- A simple graph is a chain graph iff it is bipartite and `2K₂`-free. -/
theorem isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph :
    G.IsChainGraph ↔ G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G) := (tfae_isChainGraph G).out 1 2

/-- A simple graph is a chain graph iff it admits a nested bipartition `(U, W)`. -/
theorem isChainGraph_iff_exists_isNestedBipartition :
    G.IsChainGraph ↔ ∃ U W : Set V, G.IsNestedBipartition U W := (tfae_isChainGraph G).out 1 3

/-- A simple graph is a chain graph iff it is bipartite and `cycleGraph 4` avoids `Gᶜ`. -/
theorem isChainGraph_iff_isBipartite_and_isEmpty_cycleGraph_four_compl :
    G.IsChainGraph ↔ G.IsBipartite ∧ IsEmpty (cycleGraph 4 ↪g Gᶜ) := (tfae_isChainGraph G).out 1 4
end Characterization

section Components
variable {V : Type*} {G : SimpleGraph V}

/-- In a chain graph `G`, any two edges lie in the same connected component. -/
theorem IsChainGraph.reachable_of_adj_of_adj (hG : G.IsChainGraph) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) : G.Reachable u₁ u₂ := by
  by_contra hnr; exact hG.1.false (twoK2GraphEmbedding h₁ h₂ (hnr ·.reachable)
    (fun h ↦ hnr (h.reachable.trans h₂.symm.reachable))
    (fun h ↦ hnr (h₁.reachable.trans h.reachable))
    (fun h ↦ hnr (h₁.reachable.trans (h.reachable.trans h₂.symm.reachable))))

/-- In a chain graph `G`, any two non-isolated vertices are reachable from one another. -/
theorem IsChainGraph.reachable_of_not_isIsolated (hG : G.IsChainGraph) {u v : V}
    (hu : ¬ G.IsIsolated u) (hv : ¬ G.IsIsolated v) : G.Reachable u v :=
  let ⟨_, hu'⟩ := exists_adj_iff_not_isIsolated.mpr hu
  let ⟨_, hv'⟩ := exists_adj_iff_not_isIsolated.mpr hv; hG.reachable_of_adj_of_adj hu' hv'

/-- Every chain graph has at most one nontrivial connected component. -/
theorem IsChainGraph.eq_of_connectedComponent_nontrivial (hG : G.IsChainGraph)
    {c₁ c₂ : G.ConnectedComponent} (hc₁ : c₁.supp.Nontrivial) (hc₂ : c₂.supp.Nontrivial) :
    c₁ = c₂ := by
  have nonIso {c : G.ConnectedComponent} (hc : c.supp.Nontrivial) :
      ∃ u ∈ c.supp, ¬ G.IsIsolated u := by
    obtain ⟨u, hu, v, hv, huv⟩ := hc
    obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hv.symm :
      G.connectedComponentMk u = G.connectedComponentMk v)
    cases p with | nil => exact absurd rfl huv | @cons _ w _ huw _ => exact ⟨u, hu, (· w huw)⟩
  obtain ⟨u₁, hu₁c, hu₁⟩ := nonIso hc₁; obtain ⟨u₂, hu₂c, hu₂⟩ := nonIso hc₂
  exact (hu₁c : G.connectedComponentMk u₁ = c₁).symm.trans
    ((ConnectedComponent.eq.mpr (hG.reachable_of_not_isIsolated hu₁ hu₂)).trans hu₂c)

/-- Restricting any graph `G` to its support `G.support` eliminates all isolated vertices. -/
theorem not_isIsolated_induce_support (x : G.support) : ¬ (G.induce G.support).IsIsolated x :=
  let ⟨y, hxy⟩ := G.mem_support.mp x.property; fun hiso ↦ hiso ⟨y, hxy.right_mem_support⟩ hxy

/-- Deleting all isolated vertices from a chain graph `G` yields a preconnected chain graph. -/
theorem IsChainGraph.preconnected_induce_support (hG : G.IsChainGraph) :
    (G.induce G.support).Preconnected := by
  intro x y; by_cases hxy : x = y
  · exact hxy ▸ .refl x
  · have liftWalk : ∀ {a b : V} (_ : G.Walk a b) (ha : a ∈ G.support) (hb : b ∈ G.support),
        a ≠ b → (G.induce G.support).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p; induction p with
      | nil => intro _ _ hne; exact absurd rfl hne
      | @cons a c b hac _ ih =>
        intro ha hb _; have hc : c ∈ G.support := hac.right_mem_support
        have hstep : (G.induce G.support).Reachable ⟨a, ha⟩ ⟨c, hc⟩ := Adj.reachable hac
        by_cases hcb : c = b; exacts [hcb ▸ hstep, hstep.trans (ih hc hb hcb)]
    obtain ⟨p⟩ := hG.reachable_of_not_isIsolated
      (G.mem_support_iff_not_isIsolated.mp x.property)
          (G.mem_support_iff_not_isIsolated.mp y.property)
    exact liftWalk p x.property y.property (Subtype.coe_ne_coe.mpr hxy)

/-- Deleting isolated vertices from a chain graph `G ≠ ⊥` yields a connected chain graph. -/
theorem IsChainGraph.connected_induce_support (hG : G.IsChainGraph) (hne : G ≠ ⊥) :
    (G.induce G.support).Connected :=
  have : Nonempty G.support :=
    (Set.ne_empty_iff_nonempty.mp (mt G.support_eq_bot_iff.mp hne)).to_subtype
  ⟨hG.preconnected_induce_support⟩

/-- Every nonempty chain graph with no isolated vertices is connected. -/
theorem IsChainGraph.connected_of_forall_not_isIsolated [Nonempty V] (hG : G.IsChainGraph)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) : G.Connected :=
  ⟨fun u v ↦ hG.reachable_of_not_isIsolated (hiso u) (hiso v)⟩
end Components

section DoubleNestedGraph
/-- Vertex type `(Σ i : Fin h, Fin (s i)) ⊕ (Σ j : Fin h, Fin (t j))` of `doubleNestedGraph s t`. -/
abbrev DoubleNestedVert {h : ℕ} (s t : Fin h → ℕ) : Type :=
  (Σ i : Fin h, Fin (s i)) ⊕ (Σ j : Fin h, Fin (t j))

/-- The **double nested graph** `doubleNestedGraph s t` (`DNG(s₁, …, sₕ; t₁, …, tₕ)` in `0`-indexed
form): `.inl ⟨i, a⟩` is adjacent to `.inr ⟨j, b⟩` iff `i.val + j.val < h`. -/
def doubleNestedGraph {h : ℕ} (s t : Fin h → ℕ) : SimpleGraph (DoubleNestedVert s t) where
  Adj
    | .inl u, .inr w | .inr w, .inl u => u.1.val + w.1.val < h
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm | .inl _, .inr _ | .inr _, .inl _ | .inl _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl | .inl _ | .inr _ => id

lemma doubleNestedGraph_def {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraph s t).Adj = fun x y ↦ match x, y with
      | .inl u, .inr w | .inr w, .inl u => u.1.val + w.1.val < h
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

@[simp, grind =] theorem doubleNestedGraph_adj_inl_inr {h : ℕ} {s t : Fin h → ℕ}
    {u : Σ i : Fin h, Fin (s i)} {w : Σ j : Fin h, Fin (t j)} :
    (doubleNestedGraph s t).Adj (.inl u) (.inr w) ↔ u.1.val + w.1.val < h := Iff.rfl

@[simp, grind =] theorem doubleNestedGraph_adj_inr_inl {h : ℕ} {s t : Fin h → ℕ}
    {w : Σ j : Fin h, Fin (t j)} {u : Σ i : Fin h, Fin (s i)} :
    (doubleNestedGraph s t).Adj (.inr w) (.inl u) ↔ u.1.val + w.1.val < h := Iff.rfl

@[simp] theorem not_doubleNestedGraph_adj_inl_inl {h : ℕ} {s t : Fin h → ℕ}
    (u₁ u₂ : Σ i : Fin h, Fin (s i)) : ¬ (doubleNestedGraph s t).Adj (.inl u₁) (.inl u₂) := id

@[simp] theorem not_doubleNestedGraph_adj_inr_inr {h : ℕ} {s t : Fin h → ℕ}
    (w₁ w₂ : Σ j : Fin h, Fin (t j)) : ¬ (doubleNestedGraph s t).Adj (.inr w₁) (.inr w₂) := id

/-- Decidable adjacency instance for `SimpleGraph.doubleNestedGraph`. -/
instance instDecidableRelDoubleNestedGraphAdj {h : ℕ} (s t : Fin h → ℕ) :
    DecidableRel (doubleNestedGraph s t).Adj
  | .inl u, .inr w | .inr w, .inl u => inferInstanceAs (Decidable (u.1.val + w.1.val < h))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

/-- Canonical symmetry isomorphism `doubleNestedGraph s t ≃g doubleNestedGraph t s`. -/
def doubleNestedGraphCommIso {h : ℕ} (s t : Fin h → ℕ) :
    doubleNestedGraph s t ≃g doubleNestedGraph t s where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' {x y} := by rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Nat.add_comm]

@[simp] theorem doubleNestedGraphCommIso_apply_inl {h : ℕ} (s t : Fin h → ℕ)
    (u : Σ i : Fin h, Fin (s i)) : doubleNestedGraphCommIso s t (.inl u) = .inr u := rfl

@[simp] theorem doubleNestedGraphCommIso_apply_inr {h : ℕ} (s t : Fin h → ℕ)
    (w : Σ j : Fin h, Fin (t j)) : doubleNestedGraphCommIso s t (.inr w) = .inl w := rfl

@[simp] theorem doubleNestedGraphCommIso_symm {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraphCommIso s t).symm = doubleNestedGraphCommIso t s := by ext (_ | _) <;> rfl

/-- Congruence isomorphism `doubleNestedGraph s t ≃g doubleNestedGraph s' t'` along `hh : h = h'`
and pointwise parameter equalities. -/
def doubleNestedGraphCongrIso {h h' : ℕ} {s t : Fin h → ℕ} {s' t' : Fin h' → ℕ}
    (hh : h = h') (hs : ∀ i : Fin h, s i = s' (i.cast hh))
    (ht : ∀ j : Fin h, t j = t' (j.cast hh)) :
    doubleNestedGraph s t ≃g doubleNestedGraph s' t' := by
  subst hh; obtain rfl : s = s' := funext hs; obtain rfl : t = t' := funext ht; exact Iso.refl

/-- Vertex count of `doubleNestedGraph s t`: `∑ i, s i + ∑ j, t j`. -/
theorem card_doubleNestedVert {h : ℕ} (s t : Fin h → ℕ) :
    Fintype.card (DoubleNestedVert s t) = (∑ i : Fin h, s i) + ∑ j : Fin h, t j := by
  simp [DoubleNestedVert]

/-- `(Set.range Sum.inl, Set.range Sum.inr)` is a nested bipartition of `doubleNestedGraph s t`. -/
theorem isNestedBipartition_doubleNestedGraph {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraph s t).IsNestedBipartition (Set.range Sum.inl) (Set.range Sum.inr) := by
  have hbip : (doubleNestedGraph s t).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, ⟨⟩⟩)
      mem_of_adj := by
        rintro (u | w) (u' | w') hadj
        exacts [False.elim hadj, .inl ⟨⟨u, rfl⟩, ⟨w', rfl⟩⟩, .inr ⟨⟨w, rfl⟩, ⟨u', rfl⟩⟩,
          False.elim hadj] }
  refine isNestedBipartition_of_left hbip (Set.eq_univ_iff_forall.mpr fun
    | .inl u => .inl ⟨u, rfl⟩ | .inr w => .inr ⟨w, rfl⟩) ?_
  rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩; rcases le_total u₁.1.val u₂.1.val with hle | hle
  · exact .inr fun | .inl _, hw => False.elim hw | .inr _, hw => by simp at hw ⊢; omega
  · exact .inl fun | .inl _, hw => False.elim hw | .inr _, hw => by simp at hw ⊢; omega

/-- Every double nested graph `doubleNestedGraph s t` is a chain graph. -/
theorem isChainGraph_doubleNestedGraph {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraph s t).IsChainGraph :=
  isChainGraph_iff_exists_isNestedBipartition.mpr ⟨_, _, isNestedBipartition_doubleNestedGraph s t⟩

/-- Every double nested graph `doubleNestedGraph s t` is bipartite. -/
theorem isBipartite_doubleNestedGraph {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraph s t).IsBipartite :=
  (isNestedBipartition_doubleNestedGraph s t).isBipartiteWith.isBipartite

/-- Degree of a left vertex `.inl ⟨i, a⟩` in `doubleNestedGraph s t`. -/
theorem degree_doubleNestedGraph_inl {h : ℕ} (s t : Fin h → ℕ) (i : Fin h) (a : Fin (s i)) :
    (doubleNestedGraph s t).degree (.inl ⟨i, a⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val), t j := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : (doubleNestedGraph s t).neighborFinset (.inl ⟨i, a⟩) =
      ((Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val)).sigma
        fun j ↦ (Finset.univ : Finset (Fin (t j)))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (_ | ⟨j, b⟩)
    · simp
    · simp only [mem_neighborFinset, doubleNestedGraph_adj_inl_inr, Finset.mem_map,
        Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]; have := i.isLt; omega
  rw [hbij, Finset.card_map, Finset.card_sigma]; simp

/-- Degree of a right vertex `.inr ⟨j, b⟩` in `doubleNestedGraph s t`. -/
theorem degree_doubleNestedGraph_inr {h : ℕ} (s t : Fin h → ℕ) (j : Fin h) (b : Fin (t j)) :
    (doubleNestedGraph s t).degree (.inr ⟨j, b⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i.val < h - j.val), s i := by
  simpa using ((doubleNestedGraphCommIso s t).degree_eq (.inr ⟨j, b⟩)).symm.trans
    (degree_doubleNestedGraph_inl t s j b)

/-- Edge count of `doubleNestedGraph s t`: `∑_{i + j < h} s i * t j`. -/
theorem card_edgeFinset_doubleNestedGraph {h : ℕ} (s t : Fin h → ℕ) :
    (doubleNestedGraph s t).edgeFinset.card =
      ∑ p ∈ Finset.univ.filter (fun p : Fin h × Fin h ↦ p.1.val + p.2.val < h),
        s p.1 * t p.2 := by
  let U : Finset (DoubleNestedVert s t) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let W : Finset (DoubleNestedVert s t) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hU : (U : Set (DoubleNestedVert s t)) = Set.range Sum.inl := by ext x; simp [U]
  have hW : (W : Set (DoubleNestedVert s t)) = Set.range Sum.inr := by ext x; simp [W]
  have hbip : (doubleNestedGraph s t).IsBipartiteWith U W := by
    rw [hU, hW]; exact (isNestedBipartition_doubleNestedGraph s t).isBipartiteWith
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  simp only [U, Finset.sum_map, Function.Embedding.coeFn_mk, Fintype.sum_sigma]
  have hstep (i : Fin h) : (∑ a : Fin (s i), (doubleNestedGraph s t).degree (.inl ⟨i, a⟩)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ i.val + j.val < h), s i * t j := by
    have hfilt : Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val) =
        Finset.univ.filter (fun j : Fin h ↦ i.val + j.val < h) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
    simp [degree_doubleNestedGraph_inl, hfilt, Finset.mul_sum]
  simp_rw [hstep, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- When `1 ≤ h` and `s i, t j ≥ 1`, `doubleNestedGraph s t` has no isolated vertices. -/
theorem not_isIsolated_doubleNestedGraph {h : ℕ} {s t : Fin h → ℕ} (hh : 1 ≤ h)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (x : DoubleNestedVert s t) :
    ¬ (doubleNestedGraph s t).IsIsolated x := by
  rcases x with ⟨i, _⟩ | ⟨j, _⟩
  exacts [fun hiso ↦ hiso (.inr ⟨⟨0, hh⟩, ⟨0, ht _⟩⟩) (by simp [i.isLt]),
    fun hiso ↦ hiso (.inl ⟨⟨0, hh⟩, ⟨0, hs _⟩⟩) (by simp [j.isLt])]

/-- When `1 ≤ h` and `s i, t j ≥ 1`, `doubleNestedGraph s t` is connected. -/
theorem connected_doubleNestedGraph {h : ℕ} {s t : Fin h → ℕ} (hh : 1 ≤ h)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) : (doubleNestedGraph s t).Connected :=
  have : Nonempty (DoubleNestedVert s t) := ⟨.inl ⟨⟨0, hh⟩, ⟨0, hs _⟩⟩⟩
  (isChainGraph_doubleNestedGraph s t).connected_of_forall_not_isIsolated
    (not_isIsolated_doubleNestedGraph hh hs ht)

/-- When `2 ≤ h` and `s i, t j ≥ 1`, `(doubleNestedGraph s t)ᶜ` is connected. -/
theorem connected_compl_doubleNestedGraph {h : ℕ} {s t : Fin h → ℕ} (hh : 2 ≤ h)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) : (doubleNestedGraph s t)ᶜ.Connected := by
  let uLast : DoubleNestedVert s t := .inl ⟨⟨h - 1, by omega⟩, ⟨0, hs _⟩⟩
  let wLast : DoubleNestedVert s t := .inr ⟨⟨h - 1, by omega⟩, ⟨0, ht _⟩⟩
  have hbridge : (doubleNestedGraph s t)ᶜ.Adj uLast wLast := by
    rw [compl_adj]; refine ⟨by simp [uLast, wLast], ?_⟩
    simp only [uLast, wLast, doubleNestedGraph_adj_inl_inr]; omega
  have reachAll : ∀ x : DoubleNestedVert s t, (doubleNestedGraph s t)ᶜ.Reachable x uLast
    | .inl u => if heq : (Sum.inl u : DoubleNestedVert s t) = uLast then heq ▸ .refl _
        else Adj.reachable (by rw [compl_adj]; exact ⟨heq, by simp [uLast]⟩)
    | .inr w => (if heq : (Sum.inr w : DoubleNestedVert s t) = wLast then heq ▸ .refl _
        else Adj.reachable (by rw [compl_adj]; exact ⟨heq, by simp [wLast]⟩)).trans
          hbridge.symm.reachable
  have : Nonempty (DoubleNestedVert s t) := ⟨uLast⟩
  exact ⟨fun x y ↦ (reachAll x).trans (reachAll y).symm⟩
end DoubleNestedGraph

section Classification
private theorem connected_isBipartiteWith_eq_or_eq_swap {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {U₁ W₁ U₂ W₂ : Set V}
    (hb₁ : G.IsBipartiteWith U₁ W₁) (hu₁ : U₁ ∪ W₁ = Set.univ)
    (hb₂ : G.IsBipartiteWith U₂ W₂) (hu₂ : U₂ ∪ W₂ = Set.univ) :
    (U₁ = U₂ ∧ W₁ = W₂) ∨ (U₁ = W₂ ∧ W₁ = U₂) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have memB {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) (x : V) :
      x ∈ B ↔ x ∉ A := ⟨fun hxB hxA ↦ Set.disjoint_left.mp hb.disjoint hxA hxB,
    fun hxA ↦ (Set.eq_univ_iff_forall.mp hu x).resolve_left hxA⟩
  have edge_flip {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ)
      {x y : V} (hxy : G.Adj x y) : x ∈ A ↔ y ∉ A :=
    ⟨fun hx hy ↦ Set.disjoint_left.mp hb.disjoint hy (hb.mem_of_mem_adj hx hxy),
      fun hy ↦ hb.mem_of_mem_adj' ((memB hb hu y).mpr hy) hxy⟩
  have walk_inv {A B : Set V} (hb : G.IsBipartiteWith A B) (hu : A ∪ B = Set.univ) :
      ∀ {x y : V} (_ : G.Walk x y), (x ∈ U₁ ↔ x ∈ A) → (y ∈ U₁ ↔ y ∈ A) := by
    intro x y p; induction p with
    | nil => exact id
    | @cons _ _ _ hab _ ih =>
      have := edge_flip hb₁ hu₁ hab; have := edge_flip hb hu hab; exact fun h ↦ ih (by tauto)
  by_cases hs : v₀ ∈ U₁ ↔ v₀ ∈ U₂
  · have hU : U₁ = U₂ := Set.ext fun x ↦ let ⟨p⟩ := hconn.preconnected v₀ x; walk_inv hb₂ hu₂ p hs
    exact .inl ⟨hU, Set.ext fun x ↦ by rw [memB hb₁ hu₁, memB hb₂ hu₂, hU]⟩
  · have hu₂' : W₂ ∪ U₂ = Set.univ := Set.union_comm U₂ W₂ ▸ hu₂
    have hs' : v₀ ∈ U₁ ↔ v₀ ∈ W₂ := by rw [memB hb₂ hu₂]; tauto
    have hUW : U₁ = W₂ := Set.ext fun x ↦
      let ⟨p⟩ := hconn.preconnected v₀ x; walk_inv hb₂.symm hu₂' p hs'
    exact .inr ⟨hUW, Set.ext fun x ↦ by rw [memB hb₁ hu₁, memB hb₂.symm hu₂', hUW]⟩

private lemma eq_of_strictAnti_range_eq {h h' : ℕ} {f : Fin h → ℕ} {g : Fin h' → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hrange : Set.range f = Set.range g) :
    ∃ hh : h = h', ∀ i : Fin h, f i = g (i.cast hh) := by
  have himg : Finset.univ.image f = Finset.univ.image g :=
    Finset.coe_injective (by simpa [Finset.coe_image] using hrange)
  have hh : h = h' :=
    ((Finset.card_image_of_injective _ hf.injective).trans (by simp)).symm.trans
      ((congrArg Finset.card himg).trans
        ((Finset.card_image_of_injective _ hg.injective).trans (by simp)))
  subst hh; refine ⟨rfl, fun i ↦ ?_⟩
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = h := (Finset.card_image_of_injective _ hf.injective).trans (by simp)
  have heq := (Finset.orderEmbOfFin_unique hScard
    (fun k : Fin h ↦ Finset.mem_image_of_mem f (Finset.mem_univ k.rev))
    (fun _ _ hab ↦ hf (Fin.rev_lt_rev.mpr hab))).trans (Finset.orderEmbOfFin_unique hScard
      (fun k : Fin h ↦ by
        change g k.rev ∈ Finset.univ.image f; rw [himg]
        exact Finset.mem_image_of_mem g (Finset.mem_univ k.rev))
      (fun _ _ hab ↦ hg (Fin.rev_lt_rev.mpr hab))).symm
  simpa using congrFun heq i.rev

private lemma nestedBipartition_neighborFinset_cmp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U W : Set V} (hUW : G.IsNestedBipartition U W) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    (G.degree u₁ ≤ G.degree u₂ ↔ G.neighborFinset u₁ ⊆ G.neighborFinset u₂) ∧
    (G.degree u₁ = G.degree u₂ ↔ G.neighborFinset u₁ = G.neighborFinset u₂) := by
  simp only [← card_neighborFinset_eq_degree]
  have hcmp : G.neighborFinset u₁ ⊆ G.neighborFinset u₂ ∨
      G.neighborFinset u₂ ⊆ G.neighborFinset u₁ := (hUW.2.2.1 hu₁ hu₂).imp
    (fun h w hw ↦ (G.mem_neighborFinset _ _).mpr (h ((G.mem_neighborFinset _ _).mp hw)))
    (fun h w hw ↦ (G.mem_neighborFinset _ _).mpr (h ((G.mem_neighborFinset _ _).mp hw)))
  rcases hcmp with h12 | h21
  · exact ⟨⟨fun _ ↦ h12, fun _ ↦ Finset.card_le_card h12⟩,
      ⟨fun heq ↦ Finset.eq_of_subset_of_card_le h12 heq.ge, congrArg Finset.card⟩⟩
  · exact ⟨⟨fun hle ↦ (Finset.eq_of_subset_of_card_le h21 hle).symm.subset,
      Finset.card_le_card⟩, ⟨fun heq ↦ (Finset.eq_of_subset_of_card_le h21 heq.le).symm,
        congrArg Finset.card⟩⟩

private lemma right_cells_of_antitone_chain {V : Type*} [DecidableEq V] {h : ℕ} (hh : 1 ≤ h)
    {A : Fin h → Finset V} (hsub : ∀ {i₁ i₂ : Fin h}, i₁ ≤ i₂ → A i₂ ⊆ A i₁)
    (hlt_card : ∀ {i₁ i₂ : Fin h}, i₁ < i₂ → (A i₂).card < (A i₁).card)
    (hne_last : (A ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩).Nonempty) :
    let Wcell : Fin h → Finset V := fun j ↦
      if hj0 : j.val = 0 then A ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
      else A ⟨h - 1 - j.val, by have := j.isLt; omega⟩ \ A ⟨h - j.val, by have := j.isLt; omega⟩
    (∀ j : Fin h, (Wcell j).Nonempty) ∧ (∀ w ∈ A ⟨0, hh⟩, ∃! j : Fin h, w ∈ Wcell j) ∧
    (∀ (j : Fin h) {w : V}, w ∈ Wcell j → w ∈ A ⟨0, hh⟩) ∧
    (∀ (i j : Fin h) {w : V}, w ∈ Wcell j → (w ∈ A i ↔ i.val + j.val < h)) := by
  intro Wcell
  have hne (j : Fin h) : (Wcell j).Nonempty := by
    have hj_lt := j.isLt; dsimp only [Wcell]; split_ifs with hj0
    · exact hne_last
    · have hlt : (⟨h - 1 - j.val, by omega⟩ : Fin h) < ⟨h - j.val, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      exact Finset.nonempty_of_ne_empty fun hemp ↦ Nat.lt_irrefl _
        ((hlt_card hlt).trans_le (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)))
  have hsub0 (j : Fin h) {w : V} (hw : w ∈ Wcell j) : w ∈ A ⟨0, hh⟩ := by
    dsimp only [Wcell] at hw; split_ifs at hw
    exacts [hsub (Fin.le_def.mpr (Nat.zero_le _)) hw,
      hsub (Fin.le_def.mpr (Nat.zero_le _)) (Finset.mem_sdiff.mp hw).1]
  have hadj (i j : Fin h) {w : V} (hw : w ∈ Wcell j) : w ∈ A i ↔ i.val + j.val < h := by
    have hi_lt := i.isLt; have hj_lt := j.isLt; dsimp only [Wcell] at hw; split_ifs at hw with hj0
    · rw [hj0, Nat.add_zero]; exact iff_of_true (hsub (Fin.le_def.mpr (by dsimp; omega)) hw) hi_lt
    · obtain ⟨hwin, hwout⟩ := Finset.mem_sdiff.mp hw
      exact ⟨fun hwAi ↦ by
          by_contra hge; exact hwout (hsub (Fin.le_def.mpr (by dsimp; omega)) hwAi),
        fun hlt ↦ hsub (Fin.le_def.mpr (by dsimp; omega)) hwin⟩
  refine ⟨hne, fun w hw0 ↦ ?_, hsub0, hadj⟩
  let S : Finset (Fin h) := Finset.univ.filter (fun k ↦ w ∈ A k)
  have hSne : S.Nonempty := ⟨⟨0, hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
  let kMax : Fin h := S.max' hSne; have hk_lt := kMax.isLt
  have hk_in : w ∈ A kMax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hk_le (k : Fin h) (hk : w ∈ A k) : k ≤ kMax :=
    Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  refine ⟨⟨h - 1 - kMax.val, by omega⟩, ?_, fun j hj ↦ ?_⟩
  · dsimp only [Wcell]; split_ifs with hj0
    · rw [show (⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ : Fin h) = kMax from
        Fin.ext (by dsimp at hj0 ⊢; omega)]; exact hk_in
    · refine Finset.mem_sdiff.mpr ⟨by
        rw [show (⟨h - 1 - (h - 1 - kMax.val), by omega⟩ : Fin h) = kMax from
          Fin.ext (by dsimp; omega)]; exact hk_in, fun hb ↦ ?_⟩
      have hle := Fin.le_def.mp (hk_le ⟨h - (h - 1 - kMax.val), by omega⟩ hb)
      dsimp at hle hj0; omega
  · have hj_lt := j.isLt; have h1 : kMax.val + j.val < h := (hadj kMax j hj).mp hk_in
    have h2 : ¬ (kMax.val + 1 < h ∧ (kMax.val + 1) + j.val < h) := fun ⟨hlt1, hlt2⟩ ↦ by
      have hle := Fin.le_def.mp
        (hk_le ⟨kMax.val + 1, hlt1⟩ ((hadj ⟨kMax.val + 1, hlt1⟩ j hj).mpr hlt2))
      dsimp at hle; omega
    exact Fin.ext (by dsimp; omega)

/-- Every finite nonempty chain graph with no isolated vertices is isomorphic to a double nested
graph `doubleNestedGraph s t` for some `h ≥ 1` and positive cell sizes `s i, t j ≥ 1`. -/
theorem IsChainGraph.exists_iso_doubleNestedGraph {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChainGraph) (hnoIso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ (h : ℕ) (_ : 1 ≤ h) (s t : Fin h → ℕ),
      (∀ i, 1 ≤ s i) ∧ (∀ j, 1 ≤ t j) ∧ Nonempty (G ≃g doubleNestedGraph s t) := by
  cases nonempty_fintype V; classical
  let deg : V → ℕ := fun v ↦ G.degree v
  obtain ⟨U, W, hUW⟩ := isChainGraph_iff_exists_isNestedBipartition.mp hG
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀, hvw₀⟩ := exists_adj_iff_not_isIsolated.mpr (hnoIso v₀)
  have hUne : U.toFinset.Nonempty := (hUW.1.mem_of_adj hvw₀).elim
    (fun h ↦ ⟨v₀, Set.mem_toFinset.mpr h.1⟩) (fun h ↦ ⟨w₀, Set.mem_toFinset.mpr h.2⟩)
  let D : Finset ℕ := U.toFinset.image deg; let h : ℕ := D.card
  have hh : 1 ≤ h := Finset.card_pos.mpr (hUne.image deg)
  let degOrd : Fin h ↪o ℕ := D.orderEmbOfFin rfl; let d : Fin h → ℕ := fun i ↦ degOrd i.rev
  have hd_anti : StrictAnti d := fun _ _ hlt ↦ degOrd.strictMono (Fin.rev_lt_rev.mpr hlt)
  let Ucell : Fin h → Finset V := fun i ↦ U.toFinset.filter (fun u ↦ deg u = d i)
  have hUcell_ne (i : Fin h) : (Ucell i).Nonempty :=
    let ⟨u, huU, hdu⟩ := Finset.mem_image.mp (D.orderEmbOfFin_mem rfl i.rev)
    ⟨u, Finset.mem_filter.mpr ⟨huU, hdu⟩⟩
  let urep : Fin h → V := fun i ↦ (hUcell_ne i).choose
  have hurep (i : Fin h) : urep i ∈ U ∧ G.degree (urep i) = d i :=
    let ⟨huU, hdu⟩ := Finset.mem_filter.mp (hUcell_ne i).choose_spec
    ⟨Set.mem_toFinset.mp huU, hdu⟩
  let A : Fin h → Finset V := fun i ↦ G.neighborFinset (urep i)
  have hA_card (i : Fin h) : (A i).card = d i :=
    (G.card_neighborFinset_eq_degree (urep i)).trans (hurep i).2
  have hA_sub {i₁ i₂ : Fin h} (hle : i₁ ≤ i₂) : A i₂ ⊆ A i₁ :=
    (nestedBipartition_neighborFinset_cmp hUW (hurep i₂).1 (hurep i₁).1).1.mp <| by
      rw [(hurep i₁).2, (hurep i₂).2]
      exact (eq_or_lt_of_le hle).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (hd_anti hlt).le
  have hA_lt {i₁ i₂ : Fin h} (hlt : i₁ < i₂) : (A i₂).card < (A i₁).card := by
    rw [hA_card, hA_card]; exact hd_anti hlt
  have hne_last : (A ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩).Nonempty :=
    let ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr
      (hnoIso (urep ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩))
    ⟨w, (G.mem_neighborFinset _ _).mpr hw⟩
  have mem_D_idx {u : V} (huU : u ∈ U) : ∃ i : Fin h, u ∈ Ucell i := by
    have huD : deg u ∈ Finset.univ.image degOrd := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem deg (Set.mem_toFinset.mpr huU)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp huD
    exact ⟨k.rev, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr huU, by simpa [d] using hk.symm⟩⟩
  have hA_zero : A ⟨0, hh⟩ = W.toFinset := by
    refine Finset.Subset.antisymm (fun w hw ↦ Set.mem_toFinset.mpr
      (hUW.1.mem_of_mem_adj (hurep ⟨0, hh⟩).1 ((G.mem_neighborFinset _ _).mp hw))) fun w hw ↦ ?_
    obtain ⟨u, hwu⟩ := exists_adj_iff_not_isIsolated.mpr (hnoIso w)
    have huU : u ∈ U := hUW.1.mem_of_mem_adj' (Set.mem_toFinset.mp hw) hwu.symm
    obtain ⟨i, hui⟩ := mem_D_idx huU
    have hNeq := (nestedBipartition_neighborFinset_cmp hUW huU (hurep i).1).2.mp
      ((Finset.mem_filter.mp hui).2.trans (hurep i).2.symm)
    have hwAi : w ∈ A i := by
      change w ∈ G.neighborFinset (urep i)
      rw [← hNeq]; exact (G.mem_neighborFinset _ _).mpr hwu.symm
    exact hA_sub (Fin.le_def.mpr (Nat.zero_le _)) hwAi
  obtain ⟨hWcell_ne, hW_part0, hW_sub0, hW_adj0⟩ :=
    right_cells_of_antitone_chain hh hA_sub hA_lt hne_last
  let Wcell : Fin h → Finset V := fun j ↦
    if hj0 : j.val = 0 then A ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
    else A ⟨h - 1 - j.val, by have := j.isLt; omega⟩ \ A ⟨h - j.val, by have := j.isLt; omega⟩
  have hW_part (w : V) (hwW : w ∈ W) : ∃! j : Fin h, w ∈ Wcell j :=
    hW_part0 w (hA_zero.symm ▸ Set.mem_toFinset.mpr hwW)
  have hWcell_sub (j : Fin h) {w : V} (hw : w ∈ Wcell j) : w ∈ W :=
    Set.mem_toFinset.mp (hA_zero ▸ hW_sub0 j hw)
  have hWcell_adj (i j : Fin h) {u w : V} (hu : u ∈ Ucell i) (hw : w ∈ Wcell j) :
      G.Adj u w ↔ i.val + j.val < h := by
    obtain ⟨huU_f, hdu⟩ := Finset.mem_filter.mp hu
    rw [← G.mem_neighborFinset, (nestedBipartition_neighborFinset_cmp hUW
      (Set.mem_toFinset.mp huU_f) (hurep i).1).2.mp (hdu.trans (hurep i).2.symm)]
    exact hW_adj0 i j hw
  let s : Fin h → ℕ := fun i ↦ (Ucell i).card; let t : Fin h → ℕ := fun j ↦ (Wcell j).card
  let eU (i : Fin h) : Fin (s i) ≃ Ucell i :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Ucell i))).symm
  let eW (j : Fin h) : Fin (t j) ≃ Wcell j :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Wcell j))).symm
  let toV : DoubleNestedVert s t → V | .inl ⟨i, a⟩ => (eU i a).val | .inr ⟨j, b⟩ => (eW j b).val
  have hbij : Function.Bijective toV := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (⟨i₁, a₁⟩ | ⟨j₁, b₁⟩) (⟨i₂, a₂⟩ | ⟨j₂, b₂⟩) heq <;> dsimp only [toV] at heq
      · have hi : i₁ = i₂ :=
          hd_anti.injective ((Finset.mem_filter.mp (eU i₁ a₁).property).2.symm.trans
          (heq ▸ (Finset.mem_filter.mp (eU i₂ a₂).property).2))
        subst hi; congr; exact (eU i₁).injective (Subtype.ext heq)
      · exact absurd (heq ▸ hWcell_sub j₂ (eW j₂ b₂).property) (Set.disjoint_left.mp hUW.disjoint
          (Set.mem_toFinset.mp (Finset.mem_filter.mp (eU i₁ a₁).property).1))
      · exact absurd (heq ▸ Set.mem_toFinset.mp (Finset.mem_filter.mp (eU i₂ a₂).property).1)
          (Set.disjoint_right.mp hUW.disjoint (hWcell_sub j₁ (eW j₁ b₁).property))
      · obtain ⟨_, _, huniq⟩ := hW_part _ (hWcell_sub j₁ (eW j₁ b₁).property)
        have hj : j₁ = j₂ :=
            (huniq j₁ (eW j₁ b₁).property).trans (huniq j₂ (heq ▸ (eW j₂ b₂).property)).symm
        subst hj; congr; exact (eW j₁).injective (Subtype.ext heq)
    · rcases Set.eq_univ_iff_forall.mp hUW.union_eq_univ v with hvU | hvW
      · obtain ⟨i, hvi⟩ := mem_D_idx hvU; exact ⟨.inl ⟨i, (eU i).symm ⟨v, hvi⟩⟩, by simp [toV]⟩
      · obtain ⟨j, hvj, _⟩ := hW_part v hvW; exact ⟨.inr ⟨j, (eW j).symm ⟨v, hvj⟩⟩, by simp [toV]⟩
  let eqv : DoubleNestedVert s t ≃ V := Equiv.ofBijective toV hbij
  refine ⟨h, hh, s, t, fun i ↦ Finset.card_pos.mpr (hUcell_ne i),
    fun j ↦ Finset.card_pos.mpr (hWcell_ne j),
    ⟨({ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ } : doubleNestedGraph s t ≃g G).symm⟩⟩
  rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
  · simp only [eqv, Equiv.ofBijective_apply, toV, not_doubleNestedGraph_adj_inl_inl, iff_false]
    exact fun hadj ↦ Set.disjoint_left.mp hUW.disjoint
      (Set.mem_toFinset.mp (Finset.mem_filter.mp (eU i₂ a₂).property).1)
      (hUW.1.mem_of_mem_adj (Set.mem_toFinset.mp (Finset.mem_filter.mp (eU i₁ a₁).property).1) hadj)
  · exact hWcell_adj i₁ j₂ (eU i₁ a₁).property (eW j₂ b₂).property
  · exact (G.adj_comm _ _).trans (hWcell_adj i₂ j₁ (eU i₂ a₂).property (eW j₁ b₁).property)
  · simp only [eqv, Equiv.ofBijective_apply, toV, not_doubleNestedGraph_adj_inr_inr, iff_false]
    exact fun hadj ↦ Set.disjoint_right.mp hUW.disjoint (hWcell_sub j₁ (eW j₁ b₁).property)
      (hUW.1.mem_of_mem_adj' (hWcell_sub j₂ (eW j₂ b₂).property) hadj)

/-- Canonical decomposition of `G` into `G.induce G.support` and `⊥` on `{v // G.IsIsolated v}`. -/
noncomputable def isoSupportSumBot {V : Type*} (G : SimpleGraph V) :
    G ≃g (G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // G.IsIsolated v}) := by
  classical
  refine
    { toEquiv :=
        { toFun := fun v ↦ if hv : v ∈ G.support then .inl ⟨v, hv⟩
            else .inr ⟨v, G.notMem_support_iff_isIsolated.mp hv⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun v ↦ by by_cases hv : v ∈ G.support <;> simp [hv]
          right_inv := by
            rintro (⟨v, hv⟩ | ⟨v, hv⟩)
            exacts [by simp [hv], by simp [G.notMem_support_iff_isIsolated.mpr hv]] }
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]; by_cases hx : x ∈ G.support <;> by_cases hy : y ∈ G.support
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceDIte, not_adj_sum_inl_inr, false_iff]
    exact fun hxy ↦ hy hxy.right_mem_support
  · simp only [hx, hy, ↓reduceDIte]
    exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr _ _ h.symm),
      fun hxy ↦ False.elim (hx hxy.left_mem_support)⟩
  · simp only [hx, hy, ↓reduceDIte, sum_adj_inr, bot_adj, false_iff]
    exact fun hxy ↦ hx hxy.left_mem_support

/-- **General Finite Chain-Graph Decomposition**: with `k = {v | G.IsIsolated v}.ncard`, either
`G = ⊥` (`G ≃g ⊥` on `Fin k`) or `G ≃g doubleNestedGraph s t ⊕g ⊥` (`h ≥ 1`, `s i, t j ≥ 1`). -/
theorem IsChainGraph.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChainGraph) :
    let k := {v : V | G.IsIsolated v}.ncard
    (G = ⊥ ∧ Nonempty (G ≃g (⊥ : SimpleGraph (Fin k)))) ∨
      (G ≠ ⊥ ∧ ∃ (h : ℕ) (_ : 1 ≤ h) (s t : Fin h → ℕ),
        (∀ i, 1 ≤ s i) ∧ (∀ j, 1 ≤ t j) ∧
        Nonempty (G ≃g doubleNestedGraph s t ⊕g (⊥ : SimpleGraph (Fin k)))) := by
  cases nonempty_fintype V; classical
  let k := {v : V | G.IsIsolated v}.ncard
  have hk_card : Fintype.card {v : V // G.IsIsolated v} = k := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq {v : V | G.IsIsolated v}
  let eBot : (⊥ : SimpleGraph {v : V // G.IsIsolated v}) ≃g (⊥ : SimpleGraph (Fin k)) :=
    { toEquiv := Fintype.equivFinOfCardEq hk_card, map_rel_iff' := by simp }
  by_cases hbot : G = ⊥
  · left; refine ⟨hbot, ?_⟩; subst hbot
    let eqvAll : V ≃ {v : V // (⊥ : SimpleGraph V).IsIsolated v} :=
      { toFun := fun v ↦ ⟨v, fun _ ↦ id⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact ⟨({ toEquiv := eqvAll, map_rel_iff' := by simp } : (⊥ : SimpleGraph V) ≃g _).trans eBot⟩
  · right
    have : Nonempty G.support :=
      (Set.ne_empty_iff_nonempty.mp (mt G.support_eq_bot_iff.mp hbot)).to_subtype
    obtain ⟨h, hh, s, t, hs, ht, ⟨eDNG⟩⟩ :=
      (hG.induce G.support).exists_iso_doubleNestedGraph not_isIsolated_induce_support
    exact ⟨hbot, h, hh, s, t, hs, ht, ⟨(isoSupportSumBot G).trans (Iso.sumCongr eDNG eBot)⟩⟩

private lemma eq_left_params_of_iso_map_left {h h' : ℕ} {s t : Fin h → ℕ} {s' t' : Fin h' → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) (hs' : ∀ i, 1 ≤ s' i) (ht' : ∀ j, 1 ≤ t' j)
    (e : doubleNestedGraph s t ≃g doubleNestedGraph s' t')
    (hL : e '' Set.range Sum.inl = Set.range Sum.inl) :
    ∃ hh : h = h', ∀ i : Fin h, s i = s' (i.cast hh) := by
  let T : Fin h → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val), t j
  let T' : Fin h' → ℕ := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin h' ↦ j.val < h' - i.val), t' j
  have anti_tail {k : ℕ} {f : Fin k → ℕ} (hf : ∀ j, 1 ≤ f j) :
      StrictAnti (fun i : Fin k ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < k - i.val), f j) := fun i₁ i₂ hlt ↦ by
    have hsub : Finset.univ.filter (fun j : Fin k ↦ j.val < k - i₂.val) ⊆
        Finset.univ.filter (fun j : Fin k ↦ j.val < k - i₁.val) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := Fin.lt_def.mp hlt; omega
    let jstar : Fin k := ⟨k - 1 - i₁.val, by have := i₁.isLt; omega⟩
    exact Finset.sum_lt_sum_of_subset hsub
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, jstar]; have := i₁.isLt; omega)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, jstar]
          have := Fin.lt_def.mp hlt; have := i₂.isLt; omega) (hf jstar) (fun _ _ _ ↦ Nat.zero_le _)
  have hT_anti : StrictAnti T := anti_tail ht; have hT'_anti : StrictAnti T' := anti_tail ht'
  have hrange_T : Set.range T = Set.range T' := by
    ext d; constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨⟨i', a'⟩, hi'⟩ : e (.inl ⟨i, ⟨0, hs i⟩⟩) ∈ Set.range Sum.inl :=
        hL ▸ ⟨.inl ⟨i, ⟨0, hs i⟩⟩, ⟨⟨i, ⟨0, hs i⟩⟩, rfl⟩, rfl⟩
      have hdeg := e.degree_eq (.inl ⟨i, ⟨0, hs i⟩⟩)
      rw [← hi', degree_doubleNestedGraph_inl, degree_doubleNestedGraph_inl] at hdeg
      exact ⟨i', hdeg⟩
    · rintro ⟨i', rfl⟩
      obtain ⟨_, ⟨⟨i, a⟩, rfl⟩, heq⟩ :
          (Sum.inl ⟨i', ⟨0, hs' i'⟩⟩ : DoubleNestedVert s' t') ∈ e '' Set.range Sum.inl :=
        hL.symm ▸ ⟨⟨i', ⟨0, hs' i'⟩⟩, rfl⟩
      have hdeg := e.degree_eq (.inl ⟨i, a⟩)
      rw [heq, degree_doubleNestedGraph_inl, degree_doubleNestedGraph_inl] at hdeg
      exact ⟨i, hdeg.symm⟩
  obtain ⟨hh, hTeq⟩ := eq_of_strictAnti_range_eq hT_anti hT'_anti hrange_T
  subst hh; refine ⟨rfl, fun i ↦ ?_⟩; have hTeq' : T i = T' i := hTeq i
  have fib_card {s₀ t₀ : Fin h → ℕ} (hanti : StrictAnti (fun m : Fin h ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.val < h - m.val), t₀ j)) :
      (Finset.univ.filter (fun x : DoubleNestedVert s₀ t₀ ↦
        x ∈ Set.range Sum.inl ∧ (doubleNestedGraph s₀ t₀).degree x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val), t₀ j)).card = s₀ i := by
    let emb : Fin (s₀ i) ↪ DoubleNestedVert s₀ t₀ :=
      ⟨fun a ↦ .inl ⟨i, a⟩, fun _ _ ha ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj ha)).2⟩
    have heq : Finset.univ.filter (fun x : DoubleNestedVert s₀ t₀ ↦
        x ∈ Set.range Sum.inl ∧ (doubleNestedGraph s₀ t₀).degree x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin h ↦ j.val < h - i.val), t₀ j) =
        (Finset.univ : Finset (Fin (s₀ i))).map emb := by
      ext (⟨i₁, a₁⟩ | ⟨_, _⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, Sum.inl.injEq,
          exists_eq, degree_doubleNestedGraph_inl, Finset.mem_map]
        exact ⟨fun hdeg ↦ by obtain rfl : i₁ = i := hanti.injective hdeg; exact ⟨a₁, rfl⟩,
          fun ⟨_, ha⟩ ↦ by obtain rfl : i = i₁ := (Sigma.mk.inj (Sum.inl.inj ha)).1; rfl⟩
      · simp [emb]
    rw [heq, Finset.card_map, Finset.card_fin]
  change s i = s' i
  rw [← fib_card (s₀ := s) (t₀ := t) hT_anti, ← fib_card (s₀ := s') (t₀ := t') hT'_anti]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hL ▸ ⟨x, hx.1, rfl⟩, (e.degree_eq x).trans (hx.2.trans hTeq')⟩
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      (e.symm.degree_eq y).trans (hy.2.trans hTeq'.symm)⟩, e.apply_symm_apply y⟩
    obtain ⟨x, hxL, rfl⟩ := hL.symm ▸ hy.1; simpa using hxL

/-- **Uniqueness of Positive Double-Nested Parameters up to Part Swap**: for `h ≥ 1` and
`s i, t j, s' i, t' j ≥ 1`, `doubleNestedGraph s t ≃g doubleNestedGraph s' t'` iff `h = h'` and
(along `Fin.cast`) `(s, t) = (s', t')` or `(s, t) = (t', s')`. -/
theorem nonempty_iso_doubleNestedGraph_iff {h h' : ℕ} {s t : Fin h → ℕ} {s' t' : Fin h' → ℕ}
    (hh : 1 ≤ h) (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j)
    (hs' : ∀ i, 1 ≤ s' i) (ht' : ∀ j, 1 ≤ t' j) :
    Nonempty (doubleNestedGraph s t ≃g doubleNestedGraph s' t') ↔
      ∃ eh : h = h',
        ((∀ i : Fin h, s i = s' (i.cast eh)) ∧ (∀ j : Fin h, t j = t' (j.cast eh))) ∨
        ((∀ i : Fin h, s i = t' (i.cast eh)) ∧ (∀ j : Fin h, t j = s' (j.cast eh))) := by
  have both_of_map_left {h₁ h₂ : ℕ} {a b : Fin h₁ → ℕ} {a' b' : Fin h₂ → ℕ}
      (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j) (ha' : ∀ i, 1 ≤ a' i) (hb' : ∀ j, 1 ≤ b' j)
      (f : doubleNestedGraph a b ≃g doubleNestedGraph a' b')
      (hL : f '' Set.range Sum.inl = Set.range Sum.inl)
      (hR : f '' Set.range Sum.inr = Set.range Sum.inr) :
      ∃ eh : h₁ = h₂,
        (∀ i : Fin h₁, a i = a' (i.cast eh)) ∧ (∀ j : Fin h₁, b j = b' (j.cast eh)) := by
    obtain ⟨eh, ha_eq⟩ := eq_left_params_of_iso_map_left ha hb ha' hb' f hL; subst eh
    let fConj : doubleNestedGraph b a ≃g doubleNestedGraph b' a' :=
      (doubleNestedGraphCommIso b a).trans (f.trans (doubleNestedGraphCommIso a' b'))
    have hL_conj : fConj '' Set.range Sum.inl = Set.range Sum.inl := by
      ext y; simp only [fConj, RelIso.trans_apply, Set.mem_image, Set.mem_range]; constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        obtain ⟨w', hw'⟩ : f (.inr w) ∈ Set.range Sum.inr := hR ▸ ⟨.inr w, ⟨w, rfl⟩, rfl⟩
        exact ⟨w', by simp [← hw']⟩
      · rintro ⟨w', rfl⟩
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ : (Sum.inr w' : DoubleNestedVert a' b') ∈ f '' Set.range Sum.inr :=
          hR.symm ▸ ⟨w', rfl⟩
        exact ⟨.inl w, ⟨w, rfl⟩, by simp [hw]⟩
    obtain ⟨_, hb_eq⟩ := eq_left_params_of_iso_map_left hb ha hb' ha' fConj hL_conj
    exact ⟨rfl, ha_eq, hb_eq⟩
  refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
  · have hconn : (doubleNestedGraph s' t').Connected :=
      e.connected_iff.mp (connected_doubleNestedGraph hh hs ht)
    have hnb := isNestedBipartition_doubleNestedGraph s t
    have hnb' := isNestedBipartition_doubleNestedGraph s' t'
    have hbip₁ : (doubleNestedGraph s' t').IsBipartiteWith
        (e '' Set.range Sum.inl) (e '' Set.range Sum.inr) :=
      { disjoint := Set.disjoint_image_of_injective e.injective hnb.disjoint
        mem_of_adj := fun {x y} hxy ↦ (hnb.1.mem_of_adj (e.symm.map_adj_iff.mpr hxy)).imp
          (fun ⟨hxL, hyR⟩ ↦ ⟨⟨e.symm x, hxL, e.apply_symm_apply x⟩,
            ⟨e.symm y, hyR, e.apply_symm_apply y⟩⟩)
          (fun ⟨hxR, hyL⟩ ↦ ⟨⟨e.symm x, hxR, e.apply_symm_apply x⟩,
            ⟨e.symm y, hyL, e.apply_symm_apply y⟩⟩) }
    have huniv₁ : (e '' Set.range Sum.inl) ∪ (e '' Set.range Sum.inr) = Set.univ := by
      rw [← Set.image_union, hnb.union_eq_univ]; exact Set.image_univ_of_surjective e.surjective
    rcases connected_isBipartiteWith_eq_or_eq_swap hconn hbip₁ huniv₁
      hnb'.isBipartiteWith hnb'.union_eq_univ with ⟨hL, hR⟩ | ⟨hLR, hRL⟩
    · obtain ⟨eh, hseq, hteq⟩ := both_of_map_left hs ht hs' ht' e hL hR
      exact ⟨eh, .inl ⟨hseq, hteq⟩⟩
    · let eSwap : doubleNestedGraph s t ≃g doubleNestedGraph t' s' :=
        e.trans (doubleNestedGraphCommIso s' t')
      have hL' : eSwap '' Set.range Sum.inl = Set.range Sum.inl := by
        change (doubleNestedGraphCommIso s' t' ∘ e) '' Set.range Sum.inl = Set.range Sum.inl
        rw [Set.image_comp, hLR]; ext (u | w)
        exacts [⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ ⟨.inr u, ⟨u, rfl⟩, rfl⟩⟩, by simp]
      have hR' : eSwap '' Set.range Sum.inr = Set.range Sum.inr := by
        change (doubleNestedGraphCommIso s' t' ∘ e) '' Set.range Sum.inr = Set.range Sum.inr
        rw [Set.image_comp, hRL]; ext (u | w)
        exacts [by simp, ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ⟨.inl w, ⟨w, rfl⟩, rfl⟩⟩]
      obtain ⟨eh, hseq, hteq⟩ := both_of_map_left hs ht ht' hs' eSwap hL' hR'
      exact ⟨eh, .inr ⟨hseq, hteq⟩⟩
  · rintro ⟨eh, ⟨hseq, hteq⟩ | ⟨hseq, hteq⟩⟩
    exacts [⟨doubleNestedGraphCongrIso eh hseq hteq⟩,
      ⟨(doubleNestedGraphCongrIso eh hseq hteq).trans (doubleNestedGraphCommIso t' s')⟩]

/-- **Rank-`4` (`h = 2`) Parameter Uniqueness**: for positive cell sizes,
`doubleNestedGraph ![s₁, s₂] ![t₁, t₂] ≃g doubleNestedGraph ![s₁', s₂'] ![t₁', t₂']` iff
`(s₁, s₂, t₁, t₂) = (s₁', s₂', t₁', t₂')` or `(s₁, s₂, t₁, t₂) = (t₁', t₂', s₁', s₂')`. -/
theorem nonempty_iso_doubleNestedGraph_two_iff {s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hs₁' : 1 ≤ s₁') (hs₂' : 1 ≤ s₂') (ht₁' : 1 ≤ t₁') (ht₂' : 1 ≤ t₂') :
    Nonempty (doubleNestedGraph ![s₁, s₂] ![t₁, t₂] ≃g
        doubleNestedGraph ![s₁', s₂'] ![t₁', t₂']) ↔
      (s₁ = s₁' ∧ s₂ = s₂' ∧ t₁ = t₁' ∧ t₂ = t₂') ∨
      (s₁ = t₁' ∧ s₂ = t₂' ∧ t₁ = s₁' ∧ t₂ = s₂') := by
  have hs : ∀ i : Fin 2, 1 ≤ (![s₁, s₂] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> assumption
  have ht : ∀ j : Fin 2, 1 ≤ (![t₁, t₂] : Fin 2 → ℕ) j := by intro j; fin_cases j <;> assumption
  have hs' : ∀ i : Fin 2, 1 ≤ (![s₁', s₂'] : Fin 2 → ℕ) i := by intro i; fin_cases i <;> assumption
  have ht' : ∀ j : Fin 2, 1 ≤ (![t₁', t₂'] : Fin 2 → ℕ) j := by intro j; fin_cases j <;> assumption
  rw [nonempty_iso_doubleNestedGraph_iff (by decide) hs ht hs' ht']
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨heqS, heqT⟩ | ⟨heqS, heqT⟩⟩
    exacts [.inl ⟨by simpa using heqS 0, by simpa using heqS 1,
      by simpa using heqT 0, by simpa using heqT 1⟩, .inr ⟨by simpa using heqS 0,
        by simpa using heqS 1, by simpa using heqT 0, by simpa using heqT 1⟩]
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    exacts [⟨rfl, .inl ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, ⟨rfl, .inr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩]
end Classification

section BridgesAndWitnesses
/-- Explicit `h = 1` isomorphism `doubleNestedGraph ![s₀] ![t₀] ≃g completeBipartiteGraph`. -/
def doubleNestedGraphOneIsoCompleteBipartite (s₀ t₀ : ℕ) :
    doubleNestedGraph ![s₀] ![t₀] ≃g completeBipartiteGraph (Fin s₀) (Fin t₀) where
  toFun | .inl ⟨0, a⟩ => .inl a | .inr ⟨0, b⟩ => .inr b
  invFun | .inl a => .inl ⟨0, a⟩ | .inr b => .inr ⟨0, b⟩
  left_inv | .inl ⟨0, _⟩ | .inr ⟨0, _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨k₁, hk₁⟩, a⟩ | ⟨⟨k₁, hk₁⟩, b⟩ <;>
      rcases y with ⟨⟨k₂, hk₂⟩, a'⟩ | ⟨⟨k₂, hk₂⟩, b'⟩ <;>
      obtain rfl := Nat.lt_one_iff.mp hk₁ <;> obtain rfl := Nat.lt_one_iff.mp hk₂
    · change (completeBipartiteGraph (Fin s₀) (Fin t₀)).Adj (.inl a) (.inl a') ↔ _
      simp [Sum.isLeft, Sum.isRight]
    · change (completeBipartiteGraph (Fin s₀) (Fin t₀)).Adj (.inl a) (.inr b') ↔ _
      simp [Sum.isLeft, Sum.isRight]
    · change (completeBipartiteGraph (Fin s₀) (Fin t₀)).Adj (.inr b) (.inl a') ↔ _
      simp [Sum.isLeft, Sum.isRight]
    · change (completeBipartiteGraph (Fin s₀) (Fin t₀)).Adj (.inr b) (.inr b') ↔ _
      simp [Sum.isLeft, Sum.isRight]

@[simp] theorem doubleNestedGraphOneIsoCompleteBipartite_apply_inl (s₀ t₀ : ℕ) (a : Fin s₀) :
    doubleNestedGraphOneIsoCompleteBipartite s₀ t₀ (.inl ⟨0, a⟩) = .inl a := rfl

@[simp] theorem doubleNestedGraphOneIsoCompleteBipartite_apply_inr (s₀ t₀ : ℕ) (b : Fin t₀) :
    doubleNestedGraphOneIsoCompleteBipartite s₀ t₀ (.inr ⟨0, b⟩) = .inr b := rfl

@[simp] theorem doubleNestedGraphOneIsoCompleteBipartite_symm_apply_inl (s₀ t₀ : ℕ) (a : Fin s₀) :
    (doubleNestedGraphOneIsoCompleteBipartite s₀ t₀).symm (.inl a) = .inl ⟨0, a⟩ := rfl

@[simp] theorem doubleNestedGraphOneIsoCompleteBipartite_symm_apply_inr (s₀ t₀ : ℕ) (b : Fin t₀) :
    (doubleNestedGraphOneIsoCompleteBipartite s₀ t₀).symm (.inr b) = .inr ⟨0, b⟩ := rfl

/-- Explicit unconditional isomorphism `doubleStar m n ≃g doubleNestedGraph ![1, m] ![1, n]`
sending `.inl none ↦ .inr ⟨0, 0⟩`, `.inl (some i) ↦ .inl ⟨1, i⟩`, `.inr none ↦ .inl ⟨0, 0⟩`,
and `.inr (some j) ↦ .inr ⟨1, j⟩`. -/
def doubleStarIsoDoubleNestedGraph (m n : ℕ) :
    doubleStar m n ≃g doubleNestedGraph ![1, m] ![1, n] where
  toFun
    | .inl none => .inr ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    | .inl (some i) => .inl ⟨1, i⟩
    | .inr none => .inl ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    | .inr (some j) => .inr ⟨1, j⟩
  invFun
    | .inl ⟨0, _⟩ => .inr none
    | .inl ⟨1, i⟩ => .inl (some i)
    | .inr ⟨0, _⟩ => .inl none
    | .inr ⟨1, j⟩ => .inr (some j)
  left_inv | .inl none | .inl (some _) | .inr none | .inr (some _) => rfl
  right_inv | .inl ⟨0, ⟨0, _⟩⟩ | .inr ⟨0, ⟨0, _⟩⟩ | .inl ⟨1, _⟩ | .inr ⟨1, _⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;> simp

@[simp] theorem doubleStarIsoDoubleNestedGraph_apply_inl_none (m n : ℕ) :
    doubleStarIsoDoubleNestedGraph m n (.inl none) = .inr ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_apply_inl_some (m n : ℕ) (i : Fin m) :
    doubleStarIsoDoubleNestedGraph m n (.inl (some i)) = .inl ⟨1, (i : Fin (![1, m] 1))⟩ := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_apply_inr_none (m n : ℕ) :
    doubleStarIsoDoubleNestedGraph m n (.inr none) = .inl ⟨0, ⟨0, Nat.zero_lt_one⟩⟩ := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_apply_inr_some (m n : ℕ) (j : Fin n) :
    doubleStarIsoDoubleNestedGraph m n (.inr (some j)) = .inr ⟨1, (j : Fin (![1, n] 1))⟩ := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_symm_apply_inl_zero (m n : ℕ) (a : Fin (![1, m] 0)) :
    (doubleStarIsoDoubleNestedGraph m n).symm (.inl ⟨0, a⟩) = .inr none := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_symm_apply_inl_one (m n : ℕ) (i : Fin (![1, m] 1)) :
    (doubleStarIsoDoubleNestedGraph m n).symm (.inl ⟨1, i⟩) = .inl (some i) := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_symm_apply_inr_zero (m n : ℕ) (b : Fin (![1, n] 0)) :
    (doubleStarIsoDoubleNestedGraph m n).symm (.inr ⟨0, b⟩) = .inl none := rfl

@[simp] theorem doubleStarIsoDoubleNestedGraph_symm_apply_inr_one (m n : ℕ) (j : Fin (![1, n] 1)) :
    (doubleStarIsoDoubleNestedGraph m n).symm (.inr ⟨1, j⟩) = .inr (some j) := rfl

/-- Every double star `doubleStar m n` is a chain graph. -/
theorem isChainGraph_doubleStar (m n : ℕ) : (doubleStar m n).IsChainGraph :=
  (doubleStarIsoDoubleNestedGraph m n).isChainGraph_iff.mpr
    (isChainGraph_doubleNestedGraph ![1, m] ![1, n])

private theorem not_isTree_doubleNestedGraph_two_of_two_le_left {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 2 ≤ s₁) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ¬ (doubleNestedGraph ![s₁, s₂] ![t₁, t₂]).IsTree := fun htree ↦ by
  have he := htree.card_edgeFinset
  rw [card_edgeFinset_doubleNestedGraph, card_doubleNestedVert, Finset.sum_filter,
    Fintype.sum_prod_type] at he
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
    Nat.zero_lt_succ, Nat.lt_add_one, ↓reduceIte, lt_self_iff_false, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  nlinarith

/-- For `1 ≤ s₁, s₂, t₁, t₂`, `doubleNestedGraph ![s₁, s₂] ![t₁, t₂]` is a tree iff
`s₁ = 1 ∧ t₁ = 1`. -/
theorem isTree_doubleNestedGraph_two_iff {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (doubleNestedGraph ![s₁, s₂] ![t₁, t₂]).IsTree ↔ s₁ = 1 ∧ t₁ = 1 := by
  refine ⟨fun htree ↦ ⟨by_contra fun hne ↦
      not_isTree_doubleNestedGraph_two_of_two_le_left (by omega) ht₁ ht₂ htree,
    by_contra fun hne ↦ not_isTree_doubleNestedGraph_two_of_two_le_left (by omega) hs₁ hs₂
      ((doubleNestedGraphCommIso ![s₁, s₂] ![t₁, t₂]).isTree_iff.mp htree)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact (doubleStarIsoDoubleNestedGraph s₂ t₂).isTree_iff.mp (isTree_doubleStar s₂ t₂)

/-- **Characterization of Double Stars Among Rank-`4` Double Nested Graphs**: for
`1 ≤ s₁, s₂, t₁, t₂`, `doubleNestedGraph ![s₁, s₂] ![t₁, t₂] ≃g doubleStar m n` for some `m, n`
iff `s₁ = 1 ∧ t₁ = 1`. -/
theorem exists_nonempty_iso_doubleStar_doubleNestedGraph_two_iff {s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (∃ m n : ℕ, Nonempty (doubleStar m n ≃g doubleNestedGraph ![s₁, s₂] ![t₁, t₂])) ↔
      s₁ = 1 ∧ t₁ = 1 := by
  refine ⟨fun ⟨m, n, ⟨e⟩⟩ ↦ (isTree_doubleNestedGraph_two_iff hs₁ hs₂ ht₁ ht₂).mp
    (e.isTree_iff.mp (isTree_doubleStar m n)), ?_⟩
  rintro ⟨rfl, rfl⟩; exact ⟨s₂, t₂, ⟨doubleStarIsoDoubleNestedGraph s₂ t₂⟩⟩

/-- Exact isomorphism characterization between `doubleStar m n` and a positive `h = 2` double nested
graph: they are isomorphic iff `s₁ = 1`, `t₁ = 1`, and `((m, n) = (s₂, t₂) ∨ (m, n) = (t₂, s₂))`. -/
theorem nonempty_iso_doubleStar_doubleNestedGraph_two_iff {m n s₁ s₂ t₁ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Nonempty (doubleStar m n ≃g doubleNestedGraph ![s₁, s₂] ![t₁, t₂]) ↔
      s₁ = 1 ∧ t₁ = 1 ∧ ((m = s₂ ∧ n = t₂) ∨ (m = t₂ ∧ n = s₂)) := by
  have no_zero {k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
      (f : doubleStar 0 k ≃g doubleNestedGraph ![1, a] ![1, b]) : False := by
    let u0 : DoubleNestedVert ![1, a] ![1, b] := .inl ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    let w0 : DoubleNestedVert ![1, a] ![1, b] := .inr ⟨0, ⟨0, Nat.zero_lt_one⟩⟩
    have hf : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2 - (0 : Fin 2).val) = .univ := by decide
    have hu : 2 ≤ (doubleNestedGraph ![1, a] ![1, b]).degree u0 := by
      dsimp only [u0]; rw [degree_doubleNestedGraph_inl, hf, Fin.sum_univ_two]; simp; omega
    have hw : 2 ≤ (doubleNestedGraph ![1, a] ![1, b]).degree w0 := by
      dsimp only [w0]; rw [degree_doubleNestedGraph_inr, hf, Fin.sum_univ_two]; simp; omega
    have hd : ∀ x : Option (Fin 0) ⊕ Option (Fin k), (doubleStar 0 k).degree x = 1 ∨ x = .inr none
      | .inl none => .inl (degree_doubleStar_inl_none 0 k) | .inl (some i) => i.elim0
      | .inr none => .inr rfl | .inr (some j) => .inl (degree_doubleStar_inr_some 0 k j)
    exact absurd (f.symm.injective (((hd (f.symm u0)).resolve_left
      (by have := f.symm.degree_eq u0; omega)).trans ((hd (f.symm w0)).resolve_left
        (by have := f.symm.degree_eq w0; omega)).symm)) (by simp [u0, w0])
  refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ :=
      (exists_nonempty_iso_doubleStar_doubleNestedGraph_two_iff hs₁ hs₂ ht₁ ht₂).mp ⟨m, n, ⟨e⟩⟩
    rcases (nonempty_iso_doubleNestedGraph_two_iff le_rfl
      (Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact no_zero hs₂ ht₂ e) le_rfl
      (Nat.pos_of_ne_zero fun hn0 ↦ by
        subst hn0; exact no_zero hs₂ ht₂ ((doubleStarCommIso 0 m).trans e))
      le_rfl hs₂ le_rfl ht₂).mp ⟨(doubleStarIsoDoubleNestedGraph m n).symm.trans e⟩ with
      ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
    exacts [⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨doubleStarIsoDoubleNestedGraph m n⟩,
      ⟨(doubleStarCommIso m n).trans (doubleStarIsoDoubleNestedGraph n m)⟩]

/-- Positive witness: `doubleStar 1 1` (the `4`-vertex path `P₄`) is a chain graph. -/
theorem isChainGraph_doubleStar_one_one : (doubleStar 1 1).IsChainGraph :=
  isChainGraph_doubleStar 1 1

/-- Negative witness (`2K₂`): `twoK2Graph` is not a chain graph. -/
theorem not_isChainGraph_twoK2Graph : ¬ twoK2Graph.IsChainGraph := fun h ↦ h.1.false Embedding.refl

/-- Negative witness (`K₃`): the triangle `⊤ : SimpleGraph (Fin 3)` is not a chain graph. -/
theorem not_isChainGraph_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsChainGraph :=
  fun h ↦ not_isC3C5Free_completeGraph_of_three_le le_rfl h.isC3C5Free

/-- Negative witness (`C₅`): the `5`-cycle `cycleGraph 5` is not a chain graph. -/
theorem not_isChainGraph_cycleGraph_five : ¬ (cycleGraph 5).IsChainGraph :=
  fun h ↦ not_isC3C5Free_cycleGraph_five h.isC3C5Free

/-- Non-vacuity witness: there exists a nontrivial finite simple graph with at least one edge that
is a chain graph. -/
theorem exists_nontrivial_isChainGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G ≠ ⊥ ∧ G.IsChainGraph :=
  ⟨Option (Fin 1) ⊕ Option (Fin 1), inferInstance, inferInstance, doubleStar 1 1,
    fun hbot ↦ by
      have hadj : (doubleStar 1 1).Adj (.inl none) (.inr none) := by simp
      rw [hbot] at hadj; exact hadj, isChainGraph_doubleStar_one_one⟩

/-- Non-tautology witness: there exists a nontrivial finite simple graph that is not a chain
graph. -/
theorem exists_nontrivial_not_isChainGraph :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V), ¬ G.IsChainGraph :=
  ⟨Fin 2 ⊕ Fin 2, inferInstance, inferInstance, twoK2Graph, not_isChainGraph_twoK2Graph⟩
end BridgesAndWitnesses

end SimpleGraph

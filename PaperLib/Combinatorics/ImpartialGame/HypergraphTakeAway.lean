module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Mathlib.Tactic.FinCases

/-!
# Hypergraph Take-Away Impartial Combinatorial Games

This module develops the combinatorial game theory of **Hypergraph Take-Away** (normal-play
vertex-and-hyperedge removal) directly on Mathlib's `Hypergraph V` carrier and the `Digraph`
impartial-game Sprague–Grundy framework (`PaperLib.Combinatorics.ImpartialGame.Grundy`).

In a Hypergraph Take-Away position `H : Hypergraph V` with finite vertex set `V(H)`, two players
alternately perform one of two legal moves:
1. Remove a single vertex `v ∈ V(H)`, simultaneously deleting all hyperedges incident to `v`
   (reaching `H.induce (V(H) \ {v})`).
2. Remove a single hyperedge `e ∈ E(H)`, leaving the vertex set unchanged
   (reaching `H.spanningSub (E(H) \ {e})`).

## Main declarations

- `Hypergraph.takeAwayAdj`, `Hypergraph.takeAwayAdj_def`, `Hypergraph.takeAwayAdj_iff`
- `Hypergraph.takeAwayDigraph`, `Hypergraph.takeAwayDigraph_def`, `Hypergraph.takeAwayDigraph_adj`
- `Hypergraph.takeAwayMeasure`, `Hypergraph.takeAwayMeasure_lt_of_adj`,
  `Hypergraph.takeAwayDigraph_wellFounded_flip`, `Hypergraph.takeAwayDigraph_isOutLocallyFinite`
- `Hypergraph.takeAwayGrundy`, `Hypergraph.takeAwayGrundy_def`,
  `Hypergraph.takeAwayGrundy_eq_iff`, `Hypergraph.takeAwayGrundy_ne_of_adj`,
  `Hypergraph.exists_adj_takeAwayGrundy_eq`
- `Hypergraph.takeAwayGrundy_image_injOn`, `Hypergraph.takeAwayGrundy_image_equiv`
- `Hypergraph.takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty`,
  `Hypergraph.takeAwayGrundy_even_of_edgeSet_eq_empty`,
  `Hypergraph.takeAwayGrundy_odd_of_edgeSet_eq_empty`
- `Hypergraph.takeAwayGrundy_of_forall_odd_ncard`, `Hypergraph.IsUniform.takeAwayGrundy_of_odd`,
  `Hypergraph.takeAwayGrundy_odd_even_even`, `Hypergraph.takeAwayGrundy_odd_odd_even`,
  `Hypergraph.takeAwayGrundy_odd_odd_odd`, `Hypergraph.takeAwayGrundy_odd_even_odd`
- `Hypergraph.takeAwayGrundy_of_edgeSet_eq_singleton`,
  `Hypergraph.takeAwayGrundy_singleton_even_even`, `Hypergraph.takeAwayGrundy_singleton_even_odd`
- `Hypergraph.exists_takeAway_odd_uniform_parity_witness`,
  `Hypergraph.exists_takeAway_singleton_even_witness`,
  `Hypergraph.exists_takeAway_even_edges_sharpness_witness`

## References

* T. H. Molena, *Take-Away Impartial Combinatorial Games on Hypergraphs and Other Related
  Geometric and Discrete Structures*, arXiv:2203.09696 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function Set

namespace Hypergraph

section MoveDigraph

variable {V : Type*}

/-- Legal move relation of the **Hypergraph Take-Away** game on `Hypergraph V`: from a
hypergraph `H` with finite vertex set `V(H)`, a player may either delete a vertex `v ∈ V(H)`
together with all incident hyperedges (`H.induce (V(H) \ {v})`) or delete a single hyperedge
`e ∈ E(H)` (`H.spanningSub (E(H) \ {e})`). -/
def takeAwayAdj (H H' : Hypergraph V) : Prop :=
  V(H).Finite ∧
    ((∃ v ∈ V(H), H' = H.induce (V(H) \ {v})) ∨
      (∃ e ∈ E(H), H' = H.spanningSub (E(H) \ {e})))

/-- Definitional unfolding of `Hypergraph.takeAwayAdj`. -/
lemma takeAwayAdj_def (H H' : Hypergraph V) :
    H.takeAwayAdj H' =
      (V(H).Finite ∧
        ((∃ v ∈ V(H), H' = H.induce (V(H) \ {v})) ∨
          (∃ e ∈ E(H), H' = H.spanningSub (E(H) \ {e})))) := by rfl

/-- Characterization of a legal Hypergraph Take-Away move. -/
@[simp, grind =]
theorem takeAwayAdj_iff {H H' : Hypergraph V} :
    H.takeAwayAdj H' ↔
      V(H).Finite ∧
        ((∃ v ∈ V(H), H' = H.induce (V(H) \ {v})) ∨
          (∃ e ∈ E(H), H' = H.spanningSub (E(H) \ {e}))) := Iff.rfl

/-- The **Hypergraph Take-Away** game digraph on `Hypergraph V`. -/
def takeAwayDigraph (V : Type*) : Digraph (Hypergraph V) where
  Adj := takeAwayAdj

/-- Definitional unfolding of `Hypergraph.takeAwayDigraph`. -/
lemma takeAwayDigraph_def (V : Type*) :
    takeAwayDigraph V = ⟨takeAwayAdj⟩ := by rfl

/-- Adjacency in `Hypergraph.takeAwayDigraph V` coincides with `Hypergraph.takeAwayAdj`. -/
@[simp, grind =]
theorem takeAwayDigraph_adj {H H' : Hypergraph V} :
    (takeAwayDigraph V).Adj H H' ↔ H.takeAwayAdj H' := Iff.rfl

/-- Total component count `H.order + H.size` used as a strictly decreasing potential for
Hypergraph Take-Away moves. -/
noncomputable def takeAwayMeasure (H : Hypergraph V) : ℕ :=
  H.order + H.size

/-- Definitional unfolding of `Hypergraph.takeAwayMeasure`. -/
lemma takeAwayMeasure_def (H : Hypergraph V) :
    H.takeAwayMeasure = H.order + H.size := by rfl

/-- Any hypergraph `H` admitting a legal Hypergraph Take-Away move has finite vertex set. -/
theorem finite_vertexSet_of_takeAwayAdj {H H' : Hypergraph V} (h : H.takeAwayAdj H') :
    V(H).Finite := h.1

/-- Any successor `H'` reached by a legal Hypergraph Take-Away move has finite vertex set. -/
theorem finite_vertexSet_of_takeAwayAdj_right {H H' : Hypergraph V} (h : H.takeAwayAdj H') :
    V(H').Finite := by
  rcases h with ⟨hV, ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩⟩
  · simpa [induce_vertexSet] using hV.sdiff
  · simpa [spanningSub_vertexSet] using hV

/-- Deleting a vertex `v ∈ V(H)` from a vertex-finite hypergraph is a legal Take-Away move. -/
theorem takeAwayAdj_induce_sdiff_singleton {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hv : v ∈ V(H)) : H.takeAwayAdj (H.induce (V(H) \ {v})) :=
  ⟨hV, Or.inl ⟨v, hv, rfl⟩⟩

/-- Deleting a hyperedge `e ∈ E(H)` from a vertex-finite hypergraph is a legal Take-Away move. -/
theorem takeAwayAdj_spanningSub_sdiff_singleton {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) : H.takeAwayAdj (H.spanningSub (E(H) \ {e})) :=
  ⟨hV, Or.inr ⟨e, he, rfl⟩⟩

private lemma induce_sdiff_order {H : Hypergraph V} (_hV : V(H).Finite)
    {v : V} (hv : v ∈ V(H)) :
    (H.induce (V(H) \ {v})).order = H.order - 1 := by
  rw [order_def, induce_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset,
    Set.ncard_sdiff_singleton_of_mem hv, order_def]

private lemma induce_sdiff_edgeSet {H : Hypergraph V} (v : V) :
    E(H.induce (V(H) \ {v})) = E(H) \ H.incEdges v := by
  ext e
  simp only [mem_induce_edgeSet_iff, Set.mem_sdiff, mem_incEdges_iff, not_and]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨he, fun _ hv ↦ (hsub hv).2 rfl⟩
  · rintro ⟨he, hnv⟩
    exact ⟨he, fun x hx ↦ ⟨H.subset_vertexSet_of_mem_edgeSet he hx, fun hxv ↦ hnv he (hxv ▸ hx)⟩⟩

private lemma induce_sdiff_size {H : Hypergraph V} (hV : V(H).Finite) (v : V) :
    (H.induce (V(H) \ {v})).size = H.size - H.degree v := by
  rw [size_def, induce_sdiff_edgeSet,
    Set.ncard_sdiff (H.incEdges_subset_edgeSet v) (H.finite_incEdges hV v), size_def, degree_def]

private lemma spanningSub_sdiff_size {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) :
    (H.spanningSub (E(H) \ {e})).size = H.size - 1 := by
  have _ : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rw [size_def, spanningSub_edgeSet, Set.inter_eq_left.mpr Set.sdiff_subset,
    Set.ncard_sdiff_singleton_of_mem he, size_def]

/-- Every legal Hypergraph Take-Away move strictly decreases `takeAwayMeasure`. -/
theorem takeAwayMeasure_lt_of_adj {H H' : Hypergraph V} (h : H.takeAwayAdj H') :
    H'.takeAwayMeasure < H.takeAwayMeasure := by
  rcases h with ⟨hV, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
  · have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
    have hord : (H.induce (V(H) \ {v})).order = H.order - 1 := induce_sdiff_order hV hv
    have hsize : (H.induce (V(H) \ {v})).size ≤ H.size := by
      rw [size_def, size_def]
      exact Set.ncard_le_ncard (H.isSubhypergraph_induce _).2
        (H.finite_edgeSet_of_finite_vertexSet hV)
    rw [takeAwayMeasure_def, takeAwayMeasure_def]
    omega
  · have hE := H.finite_edgeSet_of_finite_vertexSet hV
    have hpos : 0 < H.size := (Set.ncard_pos hE).mpr ⟨e, he⟩
    have hsize : (H.spanningSub (E(H) \ {e})).size = H.size - 1 :=
      spanningSub_sdiff_size hV he
    rw [takeAwayMeasure_def, takeAwayMeasure_def, order_def, spanningSub_vertexSet, ← order_def]
    omega

/-- The reverse move relation of `Hypergraph.takeAwayDigraph V` is well-founded. -/
theorem takeAwayDigraph_wellFounded_flip (V : Type*) :
    WellFounded (flip (takeAwayDigraph V).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := takeAwayMeasure) fun h ↦
    takeAwayMeasure_lt_of_adj h

/-- Every position in `Hypergraph.takeAwayDigraph V` has finitely many legal moves. -/
theorem takeAwayDigraph_isOutLocallyFinite (V : Type*) :
    (takeAwayDigraph V).IsOutLocallyFinite := by
  intro H
  by_cases hV : V(H).Finite
  · have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    refine ((hV.image fun v ↦ H.induce (V(H) \ {v})).union
      (hE.image fun e ↦ H.spanningSub (E(H) \ {e}))).subset ?_
    rintro H' ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  · have hemp : (takeAwayDigraph V).outNeighborSet H = ∅ := by
      ext H'
      simp only [Digraph.mem_outNeighborSet_iff, takeAwayDigraph_adj, takeAwayAdj_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hfin
      exact (hV hfin).elim
    rw [hemp]
    exact Set.finite_empty

/-- The Sprague–Grundy value of a hypergraph `H : Hypergraph V` in the Hypergraph Take-Away game. -/
noncomputable def takeAwayGrundy (H : Hypergraph V) : ℕ :=
  (takeAwayDigraph V).grundy (takeAwayDigraph_wellFounded_flip V)
    (takeAwayDigraph_isOutLocallyFinite V) H

/-- Definitional unfolding of `Hypergraph.takeAwayGrundy`. -/
lemma takeAwayGrundy_def (H : Hypergraph V) :
    H.takeAwayGrundy =
      (takeAwayDigraph V).grundy (takeAwayDigraph_wellFounded_flip V)
        (takeAwayDigraph_isOutLocallyFinite V) H := by rfl

/-- Uniqueness characterization of `Hypergraph.takeAwayGrundy`: `H.takeAwayGrundy = m` if and only
if no legal Take-Away move leads to Grundy value `m` and every `b < m` is attained by some legal
Take-Away move. -/
theorem takeAwayGrundy_eq_iff {H : Hypergraph V} {m : ℕ} :
    H.takeAwayGrundy = m ↔
      (∀ H' : Hypergraph V, H.takeAwayAdj H' → H'.takeAwayGrundy ≠ m) ∧
        ∀ b < m, ∃ H' : Hypergraph V, H.takeAwayAdj H' ∧ H'.takeAwayGrundy = b :=
  Digraph.grundy_eq_iff

/-- No legal Take-Away move preserves `takeAwayGrundy`. -/
theorem takeAwayGrundy_ne_of_adj {H H' : Hypergraph V} (h : H.takeAwayAdj H') :
    H'.takeAwayGrundy ≠ H.takeAwayGrundy :=
  Digraph.grundy_ne_of_adj h

/-- Every natural number strictly less than `H.takeAwayGrundy` is realized by some legal Take-Away
move from `H`. -/
theorem exists_adj_takeAwayGrundy_eq {H : Hypergraph V} {b : ℕ} (hb : b < H.takeAwayGrundy) :
    ∃ H' : Hypergraph V, H.takeAwayAdj H' ∧ H'.takeAwayGrundy = b :=
  Digraph.exists_adj_grundy_eq hb

/-- Deleting any vertex `v ∈ V(H)` from a vertex-finite hypergraph changes `takeAwayGrundy`. -/
theorem takeAwayGrundy_induce_sdiff_ne {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hv : v ∈ V(H)) :
    (H.induce (V(H) \ {v})).takeAwayGrundy ≠ H.takeAwayGrundy :=
  takeAwayGrundy_ne_of_adj (takeAwayAdj_induce_sdiff_singleton hV hv)

/-- Deleting any hyperedge `e ∈ E(H)` from a vertex-finite hypergraph changes `takeAwayGrundy`. -/
theorem takeAwayGrundy_spanningSub_sdiff_ne {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) :
    (H.spanningSub (E(H) \ {e})).takeAwayGrundy ≠ H.takeAwayGrundy :=
  takeAwayGrundy_ne_of_adj (takeAwayAdj_spanningSub_sdiff_singleton hV he)

/-- Every terminal position (sink) of `takeAwayDigraph V` has Grundy value `0`. -/
theorem takeAwayGrundy_eq_zero_of_isSink {H : Hypergraph V}
    (hs : (takeAwayDigraph V).IsSink H) : H.takeAwayGrundy = 0 :=
  Digraph.grundy_eq_zero_of_isSink hs

/-- The empty hypergraph `⊥` has Take-Away Grundy value `0`. -/
@[simp, grind =]
theorem takeAwayGrundy_bot : (⊥ : Hypergraph V).takeAwayGrundy = 0 := by
  refine takeAwayGrundy_eq_zero_of_isSink fun H' h ↦ ?_
  rcases h with ⟨-, ⟨v, hv, -⟩ | ⟨e, he, -⟩⟩
  · simp at hv
  · simp at he

end MoveDigraph

section Relabeling

variable {V W : Type*}

private lemma image_induce_sdiff {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    {v : V} (hv : v ∈ V(H)) :
    (H.induce (V(H) \ {v})).image f =
      (H.image f).induce (V(H.image f) \ {f v}) := by
  ext x
  · simp only [Hypergraph.image_vertexSet, induce_vertexSet,
      Set.inter_eq_right.mpr Set.sdiff_subset,
      Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨hu, huv⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun heq ↦ huv (hf hu hv heq)⟩
    · rintro ⟨⟨u, hu, rfl⟩, huv⟩
      exact ⟨u, ⟨hu, fun heq ↦ huv (congrArg f heq)⟩, rfl⟩
  · simp only [Hypergraph.image_edgeSet, induce_edgeSet, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
      refine ⟨⟨e, he, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu
      have huv : u ≠ v := fun heq ↦ (hsub hu).2 heq
      exact ⟨⟨u, huV, rfl⟩, fun heq ↦ huv (hf huV hv heq)⟩
    · rintro ⟨⟨e, he, rfl⟩, hsub⟩
      refine ⟨e, ⟨he, fun u hu ↦ ?_⟩, rfl⟩
      have huV : u ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hu
      refine ⟨huV, fun heq ↦ ?_⟩
      exact (hsub ⟨u, hu, rfl⟩).2 (congrArg f heq)

private lemma image_spanningSub_sdiff {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    {e : Set V} (he : e ∈ E(H)) :
    (H.spanningSub (E(H) \ {e})).image f =
      (H.image f).spanningSub (E(H.image f) \ {f '' e}) := by
  ext x
  · rfl
  · simp only [Hypergraph.image_edgeSet, spanningSub_edgeSet, Set.mem_image, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e', ⟨⟨he', hne⟩, -⟩, rfl⟩
      refine ⟨⟨⟨e', he', rfl⟩, fun heq ↦ hne ?_⟩, ⟨e', he', rfl⟩⟩
      exact (hf.image_eq_image_iff (H.subset_vertexSet_of_mem_edgeSet he')
        (H.subset_vertexSet_of_mem_edgeSet he)).mp heq
    · rintro ⟨⟨⟨e', he', rfl⟩, hne⟩, -⟩
      exact ⟨e', ⟨⟨he', fun heq ↦ hne (congrArg (Set.image f) heq)⟩, he'⟩, rfl⟩

/-- An embedding (map injective on `V(H)`) preserves the Hypergraph Take-Away Grundy value. -/
theorem takeAwayGrundy_image_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    (H.image f).takeAwayGrundy = H.takeAwayGrundy := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ {H : Hypergraph V}, H.takeAwayMeasure = m → Set.InjOn f V(H) →
      (H.image f).takeAwayGrundy = H.takeAwayGrundy from
    hmain H.takeAwayMeasure rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hf
    subst hm
    by_cases hV : V(H).Finite
    · have hVf : V(H.image f).Finite := hV.image f
      refine takeAwayGrundy_eq_iff.mpr ⟨fun K hK ↦ ?_, fun b hb ↦ ?_⟩
      · rcases hK with ⟨-, ⟨w, hw, rfl⟩ | ⟨e', he', rfl⟩⟩
        · rcases hw with ⟨v, hv, rfl⟩
          rw [← image_induce_sdiff hf hv]
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
          have hsub : Set.InjOn f V(H.induce (V(H) \ {v})) :=
            hf.mono (by simp [induce_vertexSet])
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) rfl hsub]
          exact takeAwayGrundy_ne_of_adj hadj
        · rcases he' with ⟨e, he, rfl⟩
          rw [← image_spanningSub_sdiff hf he]
          have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he
          have hsub : Set.InjOn f V(H.spanningSub (E(H) \ {e})) :=
            hf.mono (by simp [spanningSub_vertexSet])
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) rfl hsub]
          exact takeAwayGrundy_ne_of_adj hadj
      · obtain ⟨H', hH', hHb⟩ := exists_adj_takeAwayGrundy_eq hb
        rcases hH' with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
        · have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
          have hsub : Set.InjOn f V(H.induce (V(H) \ {v})) :=
            hf.mono (by simp [induce_vertexSet])
          refine ⟨(H.induce (V(H) \ {v})).image f, ?_, ?_⟩
          · rw [image_induce_sdiff hf hv]
            exact takeAwayAdj_induce_sdiff_singleton hVf ⟨v, hv, rfl⟩
          · rw [ih _ (takeAwayMeasure_lt_of_adj hadj) rfl hsub, hHb]
        · have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he
          have hsub : Set.InjOn f V(H.spanningSub (E(H) \ {e})) :=
            hf.mono (by simp [spanningSub_vertexSet])
          refine ⟨(H.spanningSub (E(H) \ {e})).image f, ?_, ?_⟩
          · rw [image_spanningSub_sdiff hf he]
            exact takeAwayAdj_spanningSub_sdiff_singleton hVf ⟨e, he, rfl⟩
          · rw [ih _ (takeAwayMeasure_lt_of_adj hadj) rfl hsub, hHb]
    · have hVnf : ¬ V(H.image f).Finite := fun hVf ↦
        hV (hVf.of_finite_image hf)
      have hs1 : (takeAwayDigraph V).IsSink H := fun _ h ↦ hV h.1
      have hs2 : (takeAwayDigraph W).IsSink (H.image f) := fun _ h ↦ hVnf h.1
      rw [takeAwayGrundy_eq_zero_of_isSink hs1, takeAwayGrundy_eq_zero_of_isSink hs2]

/-- Any vertex-type equivalence `e : V ≃ W` preserves the Hypergraph Take-Away Grundy value. -/
theorem takeAwayGrundy_image_equiv (e : V ≃ W) (H : Hypergraph V) :
    (H.image e).takeAwayGrundy = H.takeAwayGrundy :=
  takeAwayGrundy_image_injOn e.injective.injOn

end Relabeling

section Edgeless

variable {V : Type*}

/-- Every finite edgeless hypergraph has Take-Away Grundy value `H.order % 2`. -/
theorem takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty {H : Hypergraph V} (hV : V(H).Finite)
    (hE : E(H) = ∅) : H.takeAwayGrundy = H.order % 2 := by
  suffices hmain : ∀ n : ℕ, ∀ {H : Hypergraph V}, V(H).Finite → E(H) = ∅ → H.order = n →
      H.takeAwayGrundy = H.order % 2 from
    hmain H.order hV hE rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hV hE hn
    subst hn
    refine takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hH' with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
      · have hE' : E(H.induce (V(H) \ {v})) = ∅ := by
          ext e'
          simp [induce_edgeSet, hE]
        have hV' : V(H.induce (V(H) \ {v})).Finite := by
          simpa [induce_vertexSet] using hV.sdiff
        have hord : (H.induce (V(H) \ {v})).order = H.order - 1 := induce_sdiff_order hV hv
        have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
        rw [ih _ (by omega) hV' hE' rfl, hord]
        omega
      · simp [hE] at he
    · have hlt : H.order % 2 = 1 := by omega
      have hb0 : b = 0 := by omega
      subst hb0
      have hpos : 0 < H.order := by omega
      obtain ⟨v, hv⟩ := (Set.ncard_pos hV).mp hpos
      have hE' : E(H.induce (V(H) \ {v})) = ∅ := by
        ext e'
        simp [induce_edgeSet, hE]
      have hV' : V(H.induce (V(H) \ {v})).Finite := by
        simpa [induce_vertexSet] using hV.sdiff
      have hord : (H.induce (V(H) \ {v})).order = H.order - 1 := induce_sdiff_order hV hv
      refine ⟨H.induce (V(H) \ {v}), takeAwayAdj_induce_sdiff_singleton hV hv, ?_⟩
      rw [ih _ (by omega) hV' hE' rfl, hord]
      omega

/-- A finite edgeless hypergraph of even order has Take-Away Grundy value `0`. -/
theorem takeAwayGrundy_even_of_edgeSet_eq_empty {H : Hypergraph V} (hV : V(H).Finite)
    (hE : E(H) = ∅) (heven : Even H.order) : H.takeAwayGrundy = 0 := by
  rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV hE]
  obtain ⟨k, hk⟩ := heven
  omega

/-- A finite edgeless hypergraph of odd order has Take-Away Grundy value `1`. -/
theorem takeAwayGrundy_odd_of_edgeSet_eq_empty {H : Hypergraph V} (hV : V(H).Finite)
    (hE : E(H) = ∅) (hodd : Odd H.order) : H.takeAwayGrundy = 1 := by
  rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV hE]
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The edgeless hypergraph on a finite set `s` has Take-Away Grundy value `s.ncard % 2`. -/
@[simp, grind =]
theorem takeAwayGrundy_trivialOn {s : Set V} (hs : s.Finite) :
    (trivialOn s).takeAwayGrundy = s.ncard % 2 :=
  takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hs rfl

end Edgeless

section OddlyUniform

variable {V : Type*}

private lemma exists_even_degree_of_even_sum_odd_card {H : Hypergraph V} (hV : V(H).Finite)
    (hsum : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 0)
    (hord : hV.toFinset.card % 2 = 1) :
    ∃ v ∈ V(H), H.degree v % 2 = 0 := by
  by_contra hall
  push Not at hall
  have hmod : ∀ v ∈ hV.toFinset, H.degree v % 2 = 1 := by
    intro v hv
    have hmem : v ∈ V(H) := (Set.Finite.mem_toFinset hV).mp hv
    have := hall v hmem
    omega
  have hsum_odd : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1 := by
    calc (∑ v ∈ hV.toFinset, H.degree v) % 2
        = (∑ v ∈ hV.toFinset, H.degree v % 2) % 2 := by
            simp [Finset.sum_nat_mod]
      _ = (∑ _v ∈ hV.toFinset, 1) % 2 := by
            congr 1
            exact Finset.sum_congr rfl fun v hv ↦ hmod v hv
      _ = hV.toFinset.card % 2 := by simp
      _ = 1 := hord
  omega

private lemma exists_odd_degree_of_odd_sum {H : Hypergraph V} (hV : V(H).Finite)
    (hsum : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1) :
    ∃ v ∈ V(H), H.degree v % 2 = 1 := by
  by_contra hall
  push Not at hall
  have hmod : ∀ v ∈ hV.toFinset, H.degree v % 2 = 0 := by
    intro v hv
    have hmem : v ∈ V(H) := (Set.Finite.mem_toFinset hV).mp hv
    have := hall v hmem
    omega
  have hsum_even : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 0 := by
    calc (∑ v ∈ hV.toFinset, H.degree v) % 2
        = (∑ v ∈ hV.toFinset, H.degree v % 2) % 2 := by
            simp [Finset.sum_nat_mod]
      _ = (∑ _v ∈ hV.toFinset, 0) % 2 := by
            congr 1
            exact Finset.sum_congr rfl fun v hv ↦ hmod v hv
      _ = 0 := by simp
  omega

private lemma exists_even_degree_of_odd_sum_even_card {H : Hypergraph V} (hV : V(H).Finite)
    (hsum : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1)
    (hord : hV.toFinset.card % 2 = 0) :
    ∃ v ∈ V(H), H.degree v % 2 = 0 := by
  by_contra hall
  push Not at hall
  have hmod : ∀ v ∈ hV.toFinset, H.degree v % 2 = 1 := by
    intro v hv
    have hmem : v ∈ V(H) := (Set.Finite.mem_toFinset hV).mp hv
    have := hall v hmem
    omega
  have hsum_even : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 0 := by
    calc (∑ v ∈ hV.toFinset, H.degree v) % 2
        = (∑ v ∈ hV.toFinset, H.degree v % 2) % 2 := by
            simp [Finset.sum_nat_mod]
      _ = (∑ _v ∈ hV.toFinset, 1) % 2 := by
            congr 1
            exact Finset.sum_congr rfl fun v hv ↦ hmod v hv
      _ = hV.toFinset.card % 2 := by simp
      _ = 0 := hord
  omega

private lemma sum_degree_mod_two_eq_size_mod_two {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) :
    (∑ v ∈ hV.toFinset, H.degree v) % 2 = H.size % 2 := by
  rw [H.sum_degree_eq_sum_ncard hV]
  have hE := H.finite_edgeSet_of_finite_vertexSet hV
  have hmod : ∀ e ∈ hE.toFinset, e.ncard % 2 = 1 := by
    intro e he
    obtain ⟨k, hk⟩ := hodd e ((Set.Finite.mem_toFinset hE).mp he)
    omega
  calc (∑ e ∈ hE.toFinset, e.ncard) % 2
      = (∑ e ∈ hE.toFinset, e.ncard % 2) % 2 := by simp [Finset.sum_nat_mod]
    _ = (∑ _e ∈ hE.toFinset, 1) % 2 := by
          congr 1
          exact Finset.sum_congr rfl fun e he ↦ hmod e he
    _ = hE.toFinset.card % 2 := by simp
    _ = H.size % 2 := by
          rw [size_def, Set.ncard_eq_toFinset_card E(H) hE]

/-- **Barnard's Hypergraph Take-Away Theorem (Odd-Sized Hyperedges).** In any finite hypergraph
`H` whose hyperedges all have odd cardinality, the Take-Away Grundy value depends solely on the
parities of `H.order` and `H.size`, namely `2 * (H.size % 2) + (H.order + H.size) % 2`:
`0` for `(even, even)`, `1` for `(odd, even)`, `2` for `(odd, odd)`, and `3` for `(even, odd)`. -/
theorem takeAwayGrundy_of_forall_odd_ncard {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) :
    H.takeAwayGrundy = 2 * (H.size % 2) + (H.order + H.size) % 2 := by
  suffices hmain : ∀ m : ℕ, ∀ {H : Hypergraph V}, V(H).Finite → (∀ e ∈ E(H), Odd e.ncard) →
      H.takeAwayMeasure = m → H.takeAwayGrundy = 2 * (H.size % 2) + (H.order + H.size) % 2 from
    hmain H.takeAwayMeasure hV hodd rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hV hodd hm
    subst hm
    have hE := H.finite_edgeSet_of_finite_vertexSet hV
    refine takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
    · have hadj := hH'
      rcases hH' with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
      · have hV' : V(H.induce (V(H) \ {v})).Finite := by
          simpa [induce_vertexSet] using hV.sdiff
        have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard :=
          fun e he ↦ hodd e (mem_induce_edgeSet_iff.mp he).1
        rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl]
        have hord : (H.induce (V(H) \ {v})).order = H.order - 1 := induce_sdiff_order hV hv
        have hsize : (H.induce (V(H) \ {v})).size = H.size - H.degree v := induce_sdiff_size hV v
        have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
        have hdeg : H.degree v ≤ H.size := by
          rw [degree_def, size_def]
          exact Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) hE
        rw [hord, hsize]
        omega
      · have hV' : V(H.spanningSub (E(H) \ {e})).Finite := by
          simpa [spanningSub_vertexSet] using hV
        have hodd' : ∀ e' ∈ E(H.spanningSub (E(H) \ {e})), Odd e'.ncard :=
          fun e' he' ↦ hodd e' (mem_spanningSub_edgeSet_iff.mp he').2
        rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl]
        have hsize : (H.spanningSub (E(H) \ {e})).size = H.size - 1 :=
          spanningSub_sdiff_size hV he
        have hord : (H.spanningSub (E(H) \ {e})).order = H.order := rfl
        have hpos : 0 < H.size := (Set.ncard_pos hE).mpr ⟨e, he⟩
        rw [hord, hsize]
        omega
    · have hsum := sum_degree_mod_two_eq_size_mod_two hV hodd
      have hcard : hV.toFinset.card = H.order := by
        rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]
      by_cases hS : H.size % 2 = 0 <;> by_cases hO : H.order % 2 = 0
      · exfalso
        omega
      · have hb0 : b = 0 := by omega
        subst hb0
        have hsum0 : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 0 := by omega
        have hord1 : hV.toFinset.card % 2 = 1 := by omega
        obtain ⟨v, hv, hdeg⟩ := exists_even_degree_of_even_sum_odd_card hV hsum0 hord1
        have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
        have hV' : V(H.induce (V(H) \ {v})).Finite := by
          simpa [induce_vertexSet] using hV.sdiff
        have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard :=
          fun e he ↦ hodd e (mem_induce_edgeSet_iff.mp he).1
        refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
        rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
          induce_sdiff_order hV hv, induce_sdiff_size hV v]
        have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
        have hle : H.degree v ≤ H.size := by
          rw [degree_def, size_def]
          exact Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) hE
        omega
      · have hb012 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases hb012 with rfl | rfl | rfl
        · have hpos : 0 < H.size := by omega
          obtain ⟨e, he⟩ := (Set.ncard_pos hE).mp hpos
          have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he
          have hV' : V(H.spanningSub (E(H) \ {e})).Finite := by
            simpa [spanningSub_vertexSet] using hV
          have hodd' : ∀ e' ∈ E(H.spanningSub (E(H) \ {e})), Odd e'.ncard :=
            fun e' he' ↦ hodd e' (mem_spanningSub_edgeSet_iff.mp he').2
          refine ⟨H.spanningSub (E(H) \ {e}), hadj, ?_⟩
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
            spanningSub_sdiff_size hV he]
          have hord : (H.spanningSub (E(H) \ {e})).order = H.order := rfl
          rw [hord]
          omega
        · have hsum1 : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1 := by omega
          obtain ⟨v, hv, hdeg⟩ := exists_odd_degree_of_odd_sum hV hsum1
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
          have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard :=
            fun e he ↦ hodd e (mem_induce_edgeSet_iff.mp he).1
          refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
            induce_sdiff_order hV hv, induce_sdiff_size hV v]
          have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
          have hle : H.degree v ≤ H.size := by
            rw [degree_def, size_def]
            exact Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) hE
          omega
        · have hsum1 : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1 := by omega
          have hord0 : hV.toFinset.card % 2 = 0 := by omega
          obtain ⟨v, hv, hdeg⟩ := exists_even_degree_of_odd_sum_even_card hV hsum1 hord0
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
          have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard :=
            fun e he ↦ hodd e (mem_induce_edgeSet_iff.mp he).1
          refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
            induce_sdiff_order hV hv, induce_sdiff_size hV v]
          have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
          have hle : H.degree v ≤ H.size := by
            rw [degree_def, size_def]
            exact Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) hE
          omega
      · have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with rfl | rfl
        · have hsum1 : (∑ v ∈ hV.toFinset, H.degree v) % 2 = 1 := by omega
          obtain ⟨v, hv, hdeg⟩ := exists_odd_degree_of_odd_sum hV hsum1
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hv
          have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hodd' : ∀ e ∈ E(H.induce (V(H) \ {v})), Odd e.ncard :=
            fun e he ↦ hodd e (mem_induce_edgeSet_iff.mp he).1
          refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
            induce_sdiff_order hV hv, induce_sdiff_size hV v]
          have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
          have hle : H.degree v ≤ H.size := by
            rw [degree_def, size_def]
            exact Set.ncard_le_ncard (H.incEdges_subset_edgeSet v) hE
          omega
        · have hpos : 0 < H.size := by omega
          obtain ⟨e, he⟩ := (Set.ncard_pos hE).mp hpos
          have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he
          have hV' : V(H.spanningSub (E(H) \ {e})).Finite := by
            simpa [spanningSub_vertexSet] using hV
          have hodd' : ∀ e' ∈ E(H.spanningSub (E(H) \ {e})), Odd e'.ncard :=
            fun e' he' ↦ hodd e' (mem_spanningSub_edgeSet_iff.mp he').2
          refine ⟨H.spanningSub (E(H) \ {e}), hadj, ?_⟩
          rw [ih _ (takeAwayMeasure_lt_of_adj hadj) hV' hodd' rfl,
            spanningSub_sdiff_size hV he]
          have hord : (H.spanningSub (E(H) \ {e})).order = H.order := rfl
          rw [hord]
          omega

/-- Uniform specialization of `Hypergraph.takeAwayGrundy_of_forall_odd_ncard` to `r`-uniform
hypergraphs with odd `r`. -/
theorem IsUniform.takeAwayGrundy_of_odd {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) (hr : Odd r) :
    H.takeAwayGrundy = 2 * (H.size % 2) + (H.order + H.size) % 2 :=
  takeAwayGrundy_of_forall_odd_ncard hV fun _ he ↦ hu.ncard_eq he ▸ hr

/-- Parity case `(even, even)` for hypergraphs with odd-sized hyperedges: `H.takeAwayGrundy = 0`. -/
theorem takeAwayGrundy_odd_even_even {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) (heV : Even H.order) (heE : Even H.size) :
    H.takeAwayGrundy = 0 := by
  rw [takeAwayGrundy_of_forall_odd_ncard hV hodd]
  obtain ⟨a, ha⟩ := heV
  obtain ⟨b, hb⟩ := heE
  omega

/-- Parity case `(odd, even)` for hypergraphs with odd-sized hyperedges: `H.takeAwayGrundy = 1`. -/
theorem takeAwayGrundy_odd_odd_even {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) (hoV : Odd H.order) (heE : Even H.size) :
    H.takeAwayGrundy = 1 := by
  rw [takeAwayGrundy_of_forall_odd_ncard hV hodd]
  obtain ⟨a, ha⟩ := hoV
  obtain ⟨b, hb⟩ := heE
  omega

/-- Parity case `(odd, odd)` for hypergraphs with odd-sized hyperedges: `H.takeAwayGrundy = 2`. -/
theorem takeAwayGrundy_odd_odd_odd {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) (hoV : Odd H.order) (hoE : Odd H.size) :
    H.takeAwayGrundy = 2 := by
  rw [takeAwayGrundy_of_forall_odd_ncard hV hodd]
  obtain ⟨a, ha⟩ := hoV
  obtain ⟨b, hb⟩ := hoE
  omega

/-- Parity case `(even, odd)` for hypergraphs with odd-sized hyperedges: `H.takeAwayGrundy = 3`. -/
theorem takeAwayGrundy_odd_even_odd {H : Hypergraph V} (hV : V(H).Finite)
    (hodd : ∀ e ∈ E(H), Odd e.ncard) (heV : Even H.order) (hoE : Odd H.size) :
    H.takeAwayGrundy = 3 := by
  rw [takeAwayGrundy_of_forall_odd_ncard hV hodd]
  obtain ⟨a, ha⟩ := heV
  obtain ⟨b, hb⟩ := hoE
  omega

end OddlyUniform

section SingleHyperedge

variable {V : Type*}

/-- Any finite hypergraph with a single nonempty hyperedge `e₀` has Take-Away Grundy value
`2 + (H.order + e₀.ncard) % 2`. In particular, when `e₀.ncard` is even, `takeAwayGrundy` equals `2`
for even `H.order` and `3` for odd `H.order`. -/
theorem takeAwayGrundy_of_edgeSet_eq_singleton {H : Hypergraph V} (hV : V(H).Finite)
    {e₀ : Set V} (hne : e₀.Nonempty) (hE : E(H) = {e₀}) :
    H.takeAwayGrundy = 2 + (H.order + e₀.ncard) % 2 := by
  suffices hmain : ∀ n : ℕ, ∀ {H : Hypergraph V}, V(H).Finite → E(H) = {e₀} → H.order = n →
      H.takeAwayGrundy = 2 + (H.order + e₀.ncard) % 2 from
    hmain H.order hV hE rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hV hE hn
    subst hn
    have he₀E : e₀ ∈ E(H) := by simp [hE]
    have he₀V : e₀ ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet he₀E
    have he₀fin : e₀.Finite := hV.subset he₀V
    have he₀pos : 0 < e₀.ncard := (Set.ncard_pos he₀fin).mpr hne
    have hle_ord : e₀.ncard ≤ H.order := Set.ncard_le_ncard he₀V hV
    refine takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_, fun b hb ↦ ?_⟩
    · have hadj := hH'
      rcases hH' with ⟨-, ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩
      · by_cases hve₀ : v ∈ e₀
        · have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hE' : E(H.induce (V(H) \ {v})) = ∅ := by
            ext e'
            simp only [mem_induce_edgeSet_iff, hE, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro rfl hsub
            exact (hsub hve₀).2 rfl
          rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE']
          omega
        · have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hE' : E(H.induce (V(H) \ {v})) = {e₀} := by
            ext e'
            simp only [mem_induce_edgeSet_iff, hE, Set.mem_singleton_iff, and_iff_left_iff_imp]
            rintro rfl x hx
            exact ⟨he₀V hx, fun hxv ↦ hve₀ (hxv ▸ hx)⟩
          have hord : (H.induce (V(H) \ {v})).order = H.order - 1 := induce_sdiff_order hV hv
          have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v, hv⟩
          rw [ih _ (by omega) hV' hE' rfl, hord]
          omega
      · rw [hE, Set.mem_singleton_iff] at he
        subst e
        have hV' : V(H.spanningSub (E(H) \ {e₀})).Finite := by
          simpa [spanningSub_vertexSet] using hV
        have hE' : E(H.spanningSub (E(H) \ {e₀})) = ∅ := by
          ext e'
          simp [hE]
        rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE']
        have hord : (H.spanningSub (E(H) \ {e₀})).order = H.order := rfl
        rw [hord]
        omega
    · have hlt23 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hlt23 with rfl | rfl | rfl
      · by_cases hO : H.order % 2 = 0
        · have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he₀E
          have hV' : V(H.spanningSub (E(H) \ {e₀})).Finite := by
            simpa [spanningSub_vertexSet] using hV
          have hE' : E(H.spanningSub (E(H) \ {e₀})) = ∅ := by
            ext e'
            simp [hE]
          refine ⟨H.spanningSub (E(H) \ {e₀}), hadj, ?_⟩
          rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE']
          have hord : (H.spanningSub (E(H) \ {e₀})).order = H.order := rfl
          rw [hord]
          omega
        · obtain ⟨v, hv⟩ := hne
          have hvV : v ∈ V(H) := he₀V hv
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hvV
          have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hE' : E(H.induce (V(H) \ {v})) = ∅ := by
            ext e'
            simp only [mem_induce_edgeSet_iff, hE, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro rfl hsub
            exact (hsub hv).2 rfl
          refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
          rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE', induce_sdiff_order hV hvV]
          omega
      · by_cases hO : H.order % 2 = 0
        · obtain ⟨v, hv⟩ := hne
          have hvV : v ∈ V(H) := he₀V hv
          have hadj := takeAwayAdj_induce_sdiff_singleton hV hvV
          have hV' : V(H.induce (V(H) \ {v})).Finite := by
            simpa [induce_vertexSet] using hV.sdiff
          have hE' : E(H.induce (V(H) \ {v})) = ∅ := by
            ext e'
            simp only [mem_induce_edgeSet_iff, hE, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro rfl hsub
            exact (hsub hv).2 rfl
          refine ⟨H.induce (V(H) \ {v}), hadj, ?_⟩
          rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE', induce_sdiff_order hV hvV]
          omega
        · have hadj := takeAwayAdj_spanningSub_sdiff_singleton hV he₀E
          have hV' : V(H.spanningSub (E(H) \ {e₀})).Finite := by
            simpa [spanningSub_vertexSet] using hV
          have hE' : E(H.spanningSub (E(H) \ {e₀})) = ∅ := by
            ext e'
            simp [hE]
          refine ⟨H.spanningSub (E(H) \ {e₀}), hadj, ?_⟩
          rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty hV' hE']
          have hord : (H.spanningSub (E(H) \ {e₀})).order = H.order := rfl
          rw [hord]
          omega
      · have hmod1 : (H.order + e₀.ncard) % 2 = 1 := by omega
        have hlt : e₀.ncard < H.order := by
          rcases eq_or_lt_of_le hle_ord with heq | hlt
          · exfalso
            omega
          · exact hlt
        have hdiff_ne : (V(H) \ e₀).Nonempty := by
          rw [← Set.ncard_pos hV.sdiff, Set.ncard_sdiff he₀V he₀fin, ← order_def]
          omega
        obtain ⟨w, hwV, hwe₀⟩ := hdiff_ne
        have hadj := takeAwayAdj_induce_sdiff_singleton hV hwV
        have hV' : V(H.induce (V(H) \ {w})).Finite := by
          simpa [induce_vertexSet] using hV.sdiff
        have hE' : E(H.induce (V(H) \ {w})) = {e₀} := by
          ext e'
          simp only [mem_induce_edgeSet_iff, hE, Set.mem_singleton_iff, and_iff_left_iff_imp]
          rintro rfl x hx
          exact ⟨he₀V hx, fun hxw ↦ hwe₀ (hxw ▸ hx)⟩
        have hord : (H.induce (V(H) \ {w})).order = H.order - 1 := induce_sdiff_order hV hwV
        refine ⟨H.induce (V(H) \ {w}), hadj, ?_⟩
        rw [ih _ (by omega) hV' hE' rfl, hord]
        omega

/-- A finite hypergraph with a single nonempty even-cardinality hyperedge and even vertex count
has Take-Away Grundy value `2`. -/
theorem takeAwayGrundy_singleton_even_even {H : Hypergraph V} (hV : V(H).Finite)
    {e₀ : Set V} (hne : e₀.Nonempty) (hE : E(H) = {e₀}) (he : Even e₀.ncard)
    (ho : Even H.order) : H.takeAwayGrundy = 2 := by
  rw [takeAwayGrundy_of_edgeSet_eq_singleton hV hne hE]
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := ho
  omega

/-- A finite hypergraph with a single nonempty even-cardinality hyperedge and odd vertex count
has Take-Away Grundy value `3`. -/
theorem takeAwayGrundy_singleton_even_odd {H : Hypergraph V} (hV : V(H).Finite)
    {e₀ : Set V} (hne : e₀.Nonempty) (hE : E(H) = {e₀}) (he : Even e₀.ncard)
    (ho : Odd H.order) : H.takeAwayGrundy = 3 := by
  rw [takeAwayGrundy_of_edgeSet_eq_singleton hV hne hE]
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := ho
  omega

end SingleHyperedge

section NonVacuityAndSharpness

private lemma pair_ncard_fin_three {a b : Fin 3} (hab : a ≠ b) :
    ({a, b} : Set (Fin 3)).ncard = 2 :=
  Set.ncard_pair hab

private lemma triple_ncard_fin {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin n)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by rintro (rfl | rfl) <;> contradiction), Set.ncard_pair hbc]

private lemma pair_graph_fin_three_grundy {a b : Fin 3} (hab : a ≠ b) :
    ({ vertexSet := Set.univ, edgeSet := {({a, b} : Set (Fin 3))},
       subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :
      Hypergraph (Fin 3)).takeAwayGrundy = 3 :=
  takeAwayGrundy_singleton_even_odd (Set.toFinite _) ⟨a, Or.inl rfl⟩ rfl
    ⟨1, by rw [pair_ncard_fin_three hab]⟩ ⟨1, by simp [order_def]⟩

private lemma two_edge_fin_three_grundy {u v w : Fin 3} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) :
    ({ vertexSet := Set.univ, edgeSet := {({u, v} : Set (Fin 3)), ({u, w} : Set (Fin 3))},
       subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } :
      Hypergraph (Fin 3)).takeAwayGrundy = 1 := by
  let K : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {({u, v} : Set (Fin 3)), ({u, w} : Set (Fin 3))}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine takeAwayGrundy_eq_iff.mpr ⟨fun K' hK' ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hK' with ⟨-, ⟨x, -, rfl⟩ | ⟨e, he, rfl⟩⟩
    · have hsub : x = u ∨ x = v ∨ x = w := by
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp_all
      rcases hsub with hxu | hxv | hxw
      · subst x
        have hE' : E(K.induce (V(K) \ {u})) = ∅ := by
          ext e'
          simp only [mem_induce_edgeSet_iff, K, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl) hs <;> exact (hs (Or.inl rfl)).2 rfl
        rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty (Set.toFinite _) hE',
          induce_sdiff_order (Set.toFinite _) (Set.mem_univ u)]
        simp [K, order_def]
      · subst x
        have hE' : E(K.induce (V(K) \ {v})) = {({u, w} : Set (Fin 3))} := by
          ext e'
          simp only [mem_induce_edgeSet_iff, K, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · exact absurd (hs (Or.inr rfl)).2 (fun h ↦ h rfl)
            · rfl
          · rintro rfl
            refine ⟨Or.inr rfl, fun z hz ↦ ⟨Set.mem_univ z, fun hz' ↦ ?_⟩⟩
            rcases hz with rfl | rfl
            · exact huv hz'
            · exact hvw hz'.symm
        rw [takeAwayGrundy_of_edgeSet_eq_singleton (Set.toFinite _) ⟨u, Or.inl rfl⟩ hE',
          induce_sdiff_order (Set.toFinite _) (Set.mem_univ v), pair_ncard_fin_three huw]
        simp [K, order_def]
      · subst x
        have hE' : E(K.induce (V(K) \ {w})) = {({u, v} : Set (Fin 3))} := by
          ext e'
          simp only [mem_induce_edgeSet_iff, K, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hs⟩
            · rfl
            · exact absurd (hs (Or.inr rfl)).2 (fun h ↦ h rfl)
          · rintro rfl
            refine ⟨Or.inl rfl, fun z hz ↦ ⟨Set.mem_univ z, fun hz' ↦ ?_⟩⟩
            rcases hz with rfl | rfl
            · exact huw hz'
            · exact hvw hz'
        rw [takeAwayGrundy_of_edgeSet_eq_singleton (Set.toFinite _) ⟨u, Or.inl rfl⟩ hE',
          induce_sdiff_order (Set.toFinite _) (Set.mem_univ w), pair_ncard_fin_three huv]
        simp [K, order_def]
    · have he12 : e = {u, v} ∨ e = {u, w} := by simpa [K] using he
      rcases he12 with rfl | rfl
      · have heq : K.spanningSub (E(K) \ {({u, v} : Set (Fin 3))}) =
            { vertexSet := Set.univ, edgeSet := {({u, w} : Set (Fin 3))},
              subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
          ext z
          · rfl
          · simp only [spanningSub_edgeSet, K, Set.mem_inter_iff, Set.mem_sdiff,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨(rfl | rfl), hne⟩, -⟩
              · exact absurd rfl hne
              · rfl
            · rintro rfl
              refine ⟨⟨Or.inr rfl, fun h ↦ ?_⟩, Or.inr rfl⟩
              have hw' : w ∈ ({u, v} : Set (Fin 3)) := h ▸ Or.inr rfl
              rcases hw' with rfl | rfl <;> contradiction
        rw [heq, pair_graph_fin_three_grundy huw]
        decide
      · have heq : K.spanningSub (E(K) \ {({u, w} : Set (Fin 3))}) =
            { vertexSet := Set.univ, edgeSet := {({u, v} : Set (Fin 3))},
              subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
          ext z
          · rfl
          · simp only [spanningSub_edgeSet, K, Set.mem_inter_iff, Set.mem_sdiff,
              Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨(rfl | rfl), hne⟩, -⟩
              · rfl
              · exact absurd rfl hne
            · rintro rfl
              refine ⟨⟨Or.inl rfl, fun h ↦ ?_⟩, Or.inl rfl⟩
              have hv' : v ∈ ({u, w} : Set (Fin 3)) := h ▸ Or.inr rfl
              rcases hv' with rfl | rfl <;> contradiction
        rw [heq, pair_graph_fin_three_grundy huv]
        decide
  · have hb0 : b = 0 := by omega
    subst hb0
    refine ⟨K.induce (V(K) \ {u}), takeAwayAdj_induce_sdiff_singleton (Set.toFinite _)
      (Set.mem_univ u), ?_⟩
    have hE' : E(K.induce (V(K) \ {u})) = ∅ := by
      ext e'
      simp only [mem_induce_edgeSet_iff, K, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) hs <;> exact (hs (Or.inl rfl)).2 rfl
    rw [takeAwayGrundy_eq_mod_two_of_edgeSet_eq_empty (Set.toFinite _) hE',
      induce_sdiff_order (Set.toFinite _) (Set.mem_univ u)]
    simp [K, order_def]

/-- Non-vacuity witnesses on `Fin 3` and `Fin 4` demonstrating all four parity classes `(0, 1, 2,
3)` of `takeAwayGrundy_of_forall_odd_ncard` on nonempty `3`-uniform hypergraphs. -/
theorem exists_takeAway_odd_uniform_parity_witness :
    (∃ H₀ : Hypergraph (Fin 4), H₀.IsUniform 3 ∧ H₀.order = 4 ∧ H₀.size = 2 ∧
      H₀.takeAwayGrundy = 0) ∧
    (∃ H₁ : Hypergraph (Fin 3), H₁.IsUniform 3 ∧ H₁.order = 3 ∧ H₁.size = 0 ∧
      H₁.takeAwayGrundy = 1) ∧
    (∃ H₂ : Hypergraph (Fin 3), H₂.IsUniform 3 ∧ H₂.order = 3 ∧ H₂.size = 1 ∧
      H₂.takeAwayGrundy = 2) ∧
    (∃ H₃ : Hypergraph (Fin 4), H₃.IsUniform 3 ∧ H₃.order = 4 ∧ H₃.size = 1 ∧
      H₃.takeAwayGrundy = 3) := by
  let e₀₁₂_3 : Set (Fin 3) := {0, 1, 2}
  let e₀₁₂_4 : Set (Fin 4) := {0, 1, 2}
  let e₀₁₃_4 : Set (Fin 4) := {0, 1, 3}
  let H₀ : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {e₀₁₂_4, e₀₁₃_4},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let H₁ : Hypergraph (Fin 3) := trivialOn Set.univ
  let H₂ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {e₀₁₂_3},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let H₃ : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {e₀₁₂_4},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hne : e₀₁₂_4 ≠ e₀₁₃_4 := by
    intro h
    have h2 : (2 : Fin 4) ∈ e₀₁₃_4 := h ▸ (by simp [e₀₁₂_4] : (2 : Fin 4) ∈ e₀₁₂_4)
    simp [e₀₁₃_4] at h2
  have hc0 : e₀₁₂_4.ncard = 3 := triple_ncard_fin (by decide) (by decide) (by decide)
  have hc1 : e₀₁₃_4.ncard = 3 := triple_ncard_fin (by decide) (by decide) (by decide)
  have hc3 : e₀₁₂_3.ncard = 3 := triple_ncard_fin (by decide) (by decide) (by decide)
  have hu₀ : H₀.IsUniform 3 := by
    rintro e (rfl | rfl)
    · exact ⟨Set.toFinite _, hc0⟩
    · exact ⟨Set.toFinite _, hc1⟩
  have hu₂ : H₂.IsUniform 3 := by rintro e rfl; exact ⟨Set.toFinite _, hc3⟩
  have hu₃ : H₃.IsUniform 3 := by rintro e rfl; exact ⟨Set.toFinite _, hc0⟩
  have ho₀ : H₀.order = 4 := by simp [H₀, order_def]
  have ho₁ : H₁.order = 3 := by simp [H₁, order_def]
  have ho₂ : H₂.order = 3 := by simp [H₂, order_def]
  have ho₃ : H₃.order = 4 := by simp [H₃, order_def]
  have hs₀ : H₀.size = 2 := by rw [size_def]; exact Set.ncard_pair hne
  have hs₁ : H₁.size = 0 := by simp [H₁]
  have hs₂ : H₂.size = 1 := by simp [H₂, size_def]
  have hs₃ : H₃.size = 1 := by simp [H₃, size_def]
  refine ⟨⟨H₀, hu₀, ho₀, hs₀, ?_⟩, ⟨H₁, trivialOn_isUniform _ _, ho₁, hs₁, ?_⟩,
    ⟨H₂, hu₂, ho₂, hs₂, ?_⟩, ⟨H₃, hu₃, ho₃, hs₃, ?_⟩⟩
  · rw [hu₀.takeAwayGrundy_of_odd (Set.toFinite _) (by decide), ho₀, hs₀]
  · rw [(trivialOn_isUniform (Set.univ : Set (Fin 3)) 3).takeAwayGrundy_of_odd
      (Set.toFinite _) (by decide), ho₁, hs₁]
  · rw [hu₂.takeAwayGrundy_of_odd (Set.toFinite _) (by decide), ho₂, hs₂]
  · rw [hu₃.takeAwayGrundy_of_odd (Set.toFinite _) (by decide), ho₃, hs₃]

/-- Non-vacuity witnesses on `Fin 2` and `Fin 3` for single-even-hyperedge Take-Away games,
realizing Grundy values `2` (even order) and `3` (odd order). -/
theorem exists_takeAway_singleton_even_witness :
    ∃ (H₂ : Hypergraph (Fin 2)) (H₃ : Hypergraph (Fin 3)),
      H₂.IsUniform 2 ∧ H₂.order = 2 ∧ H₂.size = 1 ∧ H₂.takeAwayGrundy = 2 ∧
      H₃.order = 3 ∧ H₃.size = 1 ∧ H₃.takeAwayGrundy = 3 := by
  let e₂ : Set (Fin 2) := {0, 1}
  let e₃ : Set (Fin 3) := {0, 1}
  let H₂ : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ, edgeSet := {e₂},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let H₃ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {e₃},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hc₂ : e₂.ncard = 2 := Set.ncard_pair (by decide)
  have hu₂ : H₂.IsUniform 2 := by rintro e rfl; exact ⟨Set.toFinite _, hc₂⟩
  have ho₂ : H₂.order = 2 := by simp [H₂, order_def]
  have ho₃ : H₃.order = 3 := by simp [H₃, order_def]
  have hs₂ : H₂.size = 1 := by simp [H₂, size_def]
  have hs₃ : H₃.size = 1 := by simp [H₃, size_def]
  refine ⟨H₂, H₃, hu₂, ho₂, hs₂, ?_, ho₃, hs₃, ?_⟩
  · exact takeAwayGrundy_singleton_even_even (Set.toFinite _) ⟨0, Or.inl rfl⟩ rfl
      ⟨1, by omega⟩ ⟨1, by omega⟩
  · exact pair_graph_fin_three_grundy (a := 0) (b := 1) (by decide)

/-- Sharpness witness showing that the odd-hyperedge hypothesis in
`Hypergraph.takeAwayGrundy_of_forall_odd_ncard` cannot be dropped: the `2`-uniform triangle `K₃` on
`Fin 3` has `order = 3` (odd) and `size = 3` (odd), yet `takeAwayGrundy = 0 ≠ 2`. -/
theorem exists_takeAway_even_edges_sharpness_witness :
    ∃ H : Hypergraph (Fin 3),
      H.IsUniform 2 ∧ H.order = 3 ∧ H.size = 3 ∧ H.takeAwayGrundy = 0 := by
  let e₀₁ : Set (Fin 3) := {0, 1}
  let e₀₂ : Set (Fin 3) := {0, 2}
  let e₁₂ : Set (Fin 3) := {1, 2}
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {e₀₁, e₀₂, e₁₂},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hu : H.IsUniform 2 := by
    rintro e (rfl | rfl | rfl) <;> refine ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  have ho : H.order = 3 := by simp [H, order_def]
  have hne01_02 : e₀₁ ≠ e₀₂ := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ e₀₂ := h ▸ (by simp [e₀₁] : (1 : Fin 3) ∈ e₀₁)
    simp [e₀₂] at h1
  have hne01_12 : e₀₁ ≠ e₁₂ := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ e₁₂ := h ▸ (by simp [e₀₁] : (0 : Fin 3) ∈ e₀₁)
    simp [e₁₂] at h0
  have hne02_12 : e₀₂ ≠ e₁₂ := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ e₁₂ := h ▸ (by simp [e₀₂] : (0 : Fin 3) ∈ e₀₂)
    simp [e₁₂] at h0
  have hs : H.size = 3 := by
    rw [size_def]
    change ({e₀₁, e₀₂, e₁₂} : Set (Set (Fin 3))).ncard = 3
    have hni : e₀₁ ∉ ({e₀₂, e₁₂} : Set (Set (Fin 3))) := by
      rintro (h | h)
      · exact hne01_02 h
      · exact hne01_12 h
    rw [Set.ncard_insert_of_notMem hni, Set.ncard_pair hne02_12]
  refine ⟨H, hu, ho, hs, takeAwayGrundy_eq_iff.mpr ⟨fun H' hH' ↦ ?_,
    fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩⟩
  rcases hH' with ⟨-, ⟨v, -, rfl⟩ | ⟨e, he, rfl⟩⟩
  · have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv3 with rfl | rfl | rfl
    · have hE' : E(H.induce (V(H) \ {0})) = {e₁₂} := by
        ext e'
        simp only [mem_induce_edgeSet_iff, H, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩
          · exact absurd (hs (Or.inl rfl)).2 (by simp)
          · exact absurd (hs (Or.inl rfl)).2 (by simp)
          · rfl
        · rintro rfl
          refine ⟨Or.inr (Or.inr rfl), fun z hz ↦ ⟨Set.mem_univ z, fun hz0 ↦ ?_⟩⟩
          rcases hz with rfl | rfl <;> simp at hz0
      rw [takeAwayGrundy_of_edgeSet_eq_singleton (Set.toFinite _) ⟨1, Or.inl rfl⟩ hE',
        induce_sdiff_order (Set.toFinite _) (Set.mem_univ 0), pair_ncard_fin_three (by decide)]
      simp [H, order_def]
    · have hE' : E(H.induce (V(H) \ {1})) = {e₀₂} := by
        ext e'
        simp only [mem_induce_edgeSet_iff, H, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩
          · exact absurd (hs (Or.inr rfl)).2 (by simp)
          · rfl
          · exact absurd (hs (Or.inl rfl)).2 (by simp)
        · rintro rfl
          refine ⟨Or.inr (Or.inl rfl), fun z hz ↦ ⟨Set.mem_univ z, fun hz1 ↦ ?_⟩⟩
          rcases hz with rfl | rfl <;> simp at hz1
      rw [takeAwayGrundy_of_edgeSet_eq_singleton (Set.toFinite _) ⟨0, Or.inl rfl⟩ hE',
        induce_sdiff_order (Set.toFinite _) (Set.mem_univ 1), pair_ncard_fin_three (by decide)]
      simp [H, order_def]
    · have hE' : E(H.induce (V(H) \ {2})) = {e₀₁} := by
        ext e'
        simp only [mem_induce_edgeSet_iff, H, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩
          · rfl
          · exact absurd (hs (Or.inr rfl)).2 (by simp)
          · exact absurd (hs (Or.inr rfl)).2 (by simp)
        · rintro rfl
          refine ⟨Or.inl rfl, fun z hz ↦ ⟨Set.mem_univ z, fun hz2 ↦ ?_⟩⟩
          rcases hz with rfl | rfl <;> simp at hz2
      rw [takeAwayGrundy_of_edgeSet_eq_singleton (Set.toFinite _) ⟨0, Or.inl rfl⟩ hE',
        induce_sdiff_order (Set.toFinite _) (Set.mem_univ 2), pair_ncard_fin_three (by decide)]
      simp [H, order_def]
  · have he3 : e = e₀₁ ∨ e = e₀₂ ∨ e = e₁₂ := by simpa [H] using he
    rcases he3 with rfl | rfl | rfl
    · have heq : H.spanningSub (E(H) \ {e₀₁}) =
          { vertexSet := Set.univ, edgeSet := {({2, 0} : Set (Fin 3)), ({2, 1} : Set (Fin 3))},
            subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
        ext z
        · rfl
        · simp only [spanningSub_edgeSet, H, Set.mem_inter_iff, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          have h20 : ({2, 0} : Set (Fin 3)) = e₀₂ := by ext x; simp [e₀₂]; tauto
          have h21 : ({2, 1} : Set (Fin 3)) = e₁₂ := by ext x; simp [e₁₂]; tauto
          rw [h20, h21]
          constructor
          · rintro ⟨⟨rfl | rfl | rfl, hne⟩, -⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨Or.inr (Or.inl rfl), hne01_02.symm⟩, Or.inr (Or.inl rfl)⟩
            · exact ⟨⟨Or.inr (Or.inr rfl), hne01_12.symm⟩, Or.inr (Or.inr rfl)⟩
      rw [heq, two_edge_fin_three_grundy (u := 2) (v := 0) (w := 1)
        (by decide) (by decide) (by decide)]
      decide
    · have heq : H.spanningSub (E(H) \ {e₀₂}) =
          { vertexSet := Set.univ, edgeSet := {({1, 0} : Set (Fin 3)), ({1, 2} : Set (Fin 3))},
            subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
        ext z
        · rfl
        · simp only [spanningSub_edgeSet, H, Set.mem_inter_iff, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          have h10 : ({1, 0} : Set (Fin 3)) = e₀₁ := by ext x; simp [e₀₁]; tauto
          have h12 : ({1, 2} : Set (Fin 3)) = e₁₂ := by ext x; simp [e₁₂]
          rw [h10, h12]
          constructor
          · rintro ⟨⟨rfl | rfl | rfl, hne⟩, -⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨Or.inl rfl, hne01_02⟩, Or.inl rfl⟩
            · exact ⟨⟨Or.inr (Or.inr rfl), hne02_12.symm⟩, Or.inr (Or.inr rfl)⟩
      rw [heq, two_edge_fin_three_grundy (u := 1) (v := 0) (w := 2)
        (by decide) (by decide) (by decide)]
      decide
    · have heq : H.spanningSub (E(H) \ {e₁₂}) =
          { vertexSet := Set.univ, edgeSet := {({0, 1} : Set (Fin 3)), ({0, 2} : Set (Fin 3))},
            subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
        ext z
        · rfl
        · simp only [spanningSub_edgeSet, H, Set.mem_inter_iff, Set.mem_sdiff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          have h01 : ({0, 1} : Set (Fin 3)) = e₀₁ := by ext x; simp [e₀₁]
          have h02 : ({0, 2} : Set (Fin 3)) = e₀₂ := by ext x; simp [e₀₂]
          rw [h01, h02]
          constructor
          · rintro ⟨⟨rfl | rfl | rfl, hne⟩, -⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨⟨Or.inl rfl, hne01_12⟩, Or.inl rfl⟩
            · exact ⟨⟨Or.inr (Or.inl rfl), hne02_12⟩, Or.inr (Or.inl rfl)⟩
      rw [heq, two_edge_fin_three_grundy (u := 0) (v := 1) (w := 2)
        (by decide) (by decide) (by decide)]
      decide

end NonVacuityAndSharpness

end Hypergraph

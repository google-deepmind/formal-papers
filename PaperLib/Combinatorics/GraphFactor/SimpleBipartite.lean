module

public import PaperLib.Combinatorics.GraphFactor.BipartiteFactor

/-!
# Bipartite `(g, f)`-Factor Criteria on `SimpleGraph (X ⊕ Y)`

This module specializes the multigraph Cymer–Kano and Heinrich–Hell–Kirkpatrick–Liu bipartite
`(g, f)`-factor criteria (`PaperLib.Combinatorics.GraphFactor.BipartiteFactor`) to simple
bipartite graphs on a disjoint sum of finite vertex parts `X ⊕ Y`:

1. the relation-induced bipartite simple-graph constructor `SimpleGraph.ofBipartiteRel` together
   with its adjacency, decidability, and `completeBipartiteGraph` characterizations;
2. the full-side and neighborhood-filtered Cymer–Kano `(g, f)`-factor characterizations
   (`SimpleGraph.hasGFFactor_sum_iff_cymerKano` and
   `SimpleGraph.hasGFFactor_sum_iff_cymerKano_neighbor`) on `SimpleGraph (X ⊕ Y)`;
3. the Heinrich–Hell–Kirkpatrick–Liu deleted-subgraph `(g, f)`-factor characterizations in
   full-vertex (`SimpleGraph.hasGFFactor_sum_iff_heinrich`), split-parts
   (`SimpleGraph.hasGFFactor_sum_iff_heinrich_parts`), and surviving-complement
   (`SimpleGraph.hasGFFactor_sum_iff_heinrich_compl`) forms;
4. sharpness of the hypothesis `∀ v, g v ≤ f v`
   (`SimpleGraph.completeBipartite_bool_cymerKano_heinrich_not_hasGFFactor`) together with
   existence and non-existence examples on `SimpleGraph (X ⊕ Y)`
   (`SimpleGraph.hasGFFactor_completeBipartiteGraph_of_nontrivial` and
   `SimpleGraph.exists_bipartite_not_hasGFFactor_of_nontrivial`).

## Main declarations

* `SimpleGraph.ofBipartiteRel`, `SimpleGraph.ofBipartiteRel_def`,
  `SimpleGraph.ofBipartiteRel_adj_inl_inr`, `SimpleGraph.ofBipartiteRel_adj_inr_inl`,
  `SimpleGraph.not_ofBipartiteRel_adj_inl_inl`, `SimpleGraph.not_ofBipartiteRel_adj_inr_inr`,
  `SimpleGraph.ofBipartiteRel_bipartite`, `SimpleGraph.instDecidableRelOfBipartiteRel`,
  `SimpleGraph.ofBipartiteRel_true`: bipartite simple-graph constructor on `X ⊕ Y`.
* `SimpleGraph.hasGFFactor_sum_iff_cymerKano`,
  `SimpleGraph.hasGFFactor_sum_iff_cymerKano_neighbor`: Cymer–Kano bipartite `(g, f)`-factor
  criteria on `SimpleGraph (X ⊕ Y)`.
* `SimpleGraph.hasGFFactor_sum_iff_heinrich`,
  `SimpleGraph.hasGFFactor_sum_iff_heinrich_parts`,
  `SimpleGraph.hasGFFactor_sum_iff_heinrich_compl`: Heinrich–Hell–Kirkpatrick–Liu deleted-subgraph
  `(g, f)`-factor criteria on `SimpleGraph (X ⊕ Y)`.
* `SimpleGraph.completeBipartite_bool_cymerKano_heinrich_not_hasGFFactor`,
  `SimpleGraph.hasGFFactor_completeBipartiteGraph_of_nontrivial`,
  `SimpleGraph.exists_bipartite_not_hasGFFactor_of_nontrivial`: sharpness of `g ≤ f` and
  existence/non-existence examples on `SimpleGraph (X ⊕ Y)`.

## References

* Amin Bahmanian, Anna Johnsen-Yu, *The Andersen-Hoffman Theorem for Equitable Rectangles*,
  arXiv:2606.28634 (2026) (source licensed under CC BY 4.0).
-/

open Finset
open scoped Graph Sym2

universe u v

namespace SimpleGraph

section BipartiteSum

variable {X : Type u} {Y : Type v}

/-- The bipartite simple graph on `X ⊕ Y` induced by a binary relation `r : X → Y → Prop`, placing
an edge between `Sum.inl x` and `Sum.inr y` precisely when `r x y` holds, and placing no edges
within `X` or within `Y`. -/
@[expose] public def ofBipartiteRel (r : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj u v := match u, v with
    | .inl x, .inr y => r x y | .inr y, .inl x => r x y | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Unfolding characterization of `SimpleGraph.ofBipartiteRel`. -/
public theorem ofBipartiteRel_def (r : X → Y → Prop) (u v : X ⊕ Y) :
    (ofBipartiteRel r).Adj u v = match u, v with
      | .inl x, .inr y => r x y | .inr y, .inl x => r x y
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

@[simp, grind =] public theorem ofBipartiteRel_adj_inl_inr (r : X → Y → Prop) (x : X) (y : Y) :
    (ofBipartiteRel r).Adj (.inl x) (.inr y) ↔ r x y := Iff.rfl

@[simp, grind =] public theorem ofBipartiteRel_adj_inr_inl (r : X → Y → Prop) (y : Y) (x : X) :
    (ofBipartiteRel r).Adj (.inr y) (.inl x) ↔ r x y := Iff.rfl

@[simp] public theorem not_ofBipartiteRel_adj_inl_inl (r : X → Y → Prop) (x₁ x₂ : X) :
    ¬ (ofBipartiteRel r).Adj (.inl x₁) (.inl x₂) := id

@[simp] public theorem not_ofBipartiteRel_adj_inr_inr (r : X → Y → Prop) (y₁ y₂ : Y) :
    ¬ (ofBipartiteRel r).Adj (.inr y₁) (.inr y₂) := id

/-- Every graph `SimpleGraph.ofBipartiteRel r` has no internal edges on `X` or on `Y`. -/
public theorem ofBipartiteRel_bipartite (r : X → Y → Prop) :
    (∀ x₁ x₂, ¬ (ofBipartiteRel r).Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ (ofBipartiteRel r).Adj (.inr y₁) (.inr y₂)) :=
  ⟨not_ofBipartiteRel_adj_inl_inl r, not_ofBipartiteRel_adj_inr_inr r⟩

/-- Decidability of adjacency in `SimpleGraph.ofBipartiteRel r` from `[DecidableRel r]`. -/
public instance instDecidableRelOfBipartiteRel (r : X → Y → Prop) [DecidableRel r] :
    DecidableRel (ofBipartiteRel r).Adj
  | .inl x, .inr y | .inr y, .inl x => inferInstanceAs (Decidable (r x y))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

/-- The all-true relation gives `completeBipartiteGraph X Y`. -/
@[simp] public theorem ofBipartiteRel_true :
    ofBipartiteRel (fun (_ : X) (_ : Y) ↦ True) = completeBipartiteGraph X Y := by
  ext u v; cases u <;> cases v <;> simp

private def sumLeftEmb (G : SimpleGraph (X ⊕ Y)) : X ↪ V(Graph.ofSimpleGraph G) :=
  ⟨fun x ↦ ⟨.inl x, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

private def sumRightEmb (G : SimpleGraph (X ⊕ Y)) : Y ↪ V(Graph.ofSimpleGraph G) :=
  ⟨fun y ↦ ⟨.inr y, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

private def sumLeftFinset [Fintype X] (G : SimpleGraph (X ⊕ Y)) :
    Finset V(Graph.ofSimpleGraph G) :=
  Finset.univ.map (sumLeftEmb G)

private def sumRightFinset [Fintype Y] (G : SimpleGraph (X ⊕ Y)) :
    Finset V(Graph.ofSimpleGraph G) :=
  Finset.univ.map (sumRightEmb G)

private theorem isBipartition_ofSimpleGraph_sum [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)}
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂))) :
    (Graph.ofSimpleGraph G).IsBipartition (sumLeftFinset G) (sumRightFinset G) where
  disjoint := Finset.disjoint_left.mpr fun v hvL hvR ↦ by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hvL
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp hvR
    exact Sum.inl_ne_inr (congrArg Subtype.val (hx.trans hy.symm))
  mem_or_mem v := by
    rcases hv : v.val with x | y
    · exact Or.inl (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, Subtype.ext hv.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, Subtype.ext hv.symm⟩)
  isLink {e u w} he := by
    have hadj : G.Adj u.val w.val := (Graph.ofSimpleGraph_adj_iff u.val w.val).mp ⟨e, he⟩
    rcases hu : u.val with x | y <;> rcases hw : w.val with x' | y'
    · rw [hu, hw] at hadj; exact absurd hadj (hbip.1 x x')
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨x, Finset.mem_univ x, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨y', Finset.mem_univ y', Subtype.ext hw.symm⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨y, Finset.mem_univ y, Subtype.ext hu.symm⟩,
        Finset.mem_map.mpr ⟨x', Finset.mem_univ x', Subtype.ext hw.symm⟩⟩
    · rw [hu, hw] at hadj; exact absurd hadj (hbip.2 y y')

private theorem edgeMultiplicity_ofSimpleGraph_eq_ite {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (u v : V) :
    (Graph.ofSimpleGraph H).edgeMultiplicity u v = if H.Adj u v then 1 else 0 := by
  by_cases h : H.Adj u v
  · have hset : (Graph.ofSimpleGraph H).linkEdgeSet u v = {s(u, v)} := by
      ext e; rw [Graph.mem_linkEdgeSet_iff, Graph.ofSimpleGraph_isLink, Set.mem_singleton_iff]
      exact ⟨fun he ↦ he.1, fun he ↦ ⟨he, he ▸ H.mem_edgeSet.mpr h⟩⟩
    rw [Graph.edgeMultiplicity_def, hset, Set.ncard_singleton]; simp [h]
  · have hset : (Graph.ofSimpleGraph H).linkEdgeSet u v = ∅ := by
      ext e; rw [Graph.mem_linkEdgeSet_iff, Graph.ofSimpleGraph_isLink, Set.mem_empty_iff_false]
      exact ⟨fun ⟨he, hmem⟩ ↦ h (H.mem_edgeSet.mp (he ▸ hmem)), False.elim⟩
    rw [Graph.edgeMultiplicity_def, hset, Set.ncard_empty]; simp [h]

private theorem coe_sumLeftEmb (G : SimpleGraph (X ⊕ Y)) (x : X) :
    (sumLeftEmb G x).val = .inl x := rfl

private theorem coe_sumRightEmb (G : SimpleGraph (X ⊕ Y)) (y : Y) :
    (sumRightEmb G y).val = .inr y := rfl

private theorem betweenEdgeCount_sumLeft_eq_card (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj]
    [Finite X] [Finite Y] (A : Finset X) (y : Y) :
    (Graph.ofSimpleGraph G).betweenEdgeCount {.inr y}
        (Subtype.val '' (A.map (sumLeftEmb G) : Set V(Graph.ofSimpleGraph G))) =
      (A.filter fun x ↦ G.Adj (.inl x) (.inr y)).card := by
  have hfinE : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [(Graph.ofSimpleGraph G).betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity
    (B := A.map (sumLeftEmb G))
    (fun a ha ↦ by obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha; exact Sum.inr_ne_inl),
    Finset.sum_map]
  simp only [coe_sumLeftEmb, edgeMultiplicity_ofSimpleGraph_eq_ite, G.adj_comm (u := .inr y),
    Finset.sum_boole, Nat.cast_id]

private theorem betweenEdgeCount_sumRight_eq_card (G : SimpleGraph (X ⊕ Y)) [DecidableRel G.Adj]
    [Finite X] [Finite Y] (B : Finset Y) (x : X) :
    (Graph.ofSimpleGraph G).betweenEdgeCount {.inl x}
        (Subtype.val '' (B.map (sumRightEmb G) : Set V(Graph.ofSimpleGraph G))) =
      (B.filter fun y ↦ G.Adj (.inl x) (.inr y)).card := by
  have hfinE : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [(Graph.ofSimpleGraph G).betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity
    (B := B.map (sumRightEmb G))
    (fun b hb ↦ by obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hb; exact Sum.inl_ne_inr),
    Finset.sum_map]
  simp only [coe_sumRightEmb, edgeMultiplicity_ofSimpleGraph_eq_ite, Finset.sum_boole, Nat.cast_id]

/-- **Cymer–Kano Bipartite `(g, f)`-Factor Theorem on `SimpleGraph (X ⊕ Y)` (full-side form)**:
for finite `X, Y`, a bipartite graph `G : SimpleGraph (X ⊕ Y)` with no edges inside `X` or `Y`,
and vertex functions `g, f : X ⊕ Y → ℕ` with `∀ v, g v ≤ f v`, `G.HasGFFactor g f` holds if and
only if the capacity-cut bounds hold for all `A : Finset X` and `B : Finset Y`. -/
public theorem hasGFFactor_sum_iff_cymerKano [Fintype X] [Fintype Y] {G : SimpleGraph (X ⊕ Y)}
    [DecidableRel G.Adj]
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂)))
    {g f : X ⊕ Y → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      (∀ A : Finset X,
        ∑ x ∈ A, g (.inl x) ≤
          ∑ y : Y, min (f (.inr y)) (A.filter fun x ↦ G.Adj (.inl x) (.inr y)).card) ∧
      (∀ B : Finset Y,
        ∑ y ∈ B, g (.inr y) ≤
          ∑ x : X, min (f (.inl x)) (B.filter fun y ↦ G.Adj (.inl x) (.inr y)).card) := by
  classical
  have hfinE : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  rw [G.hasGFFactor_iff_ofSimpleGraph g f,
    (isBipartition_ofSimpleGraph_sum hbip).hasGFFactor_iff_cymer_kano (fun v ↦ hgf v.val)]
  refine and_congr ⟨fun h A ↦ ?_, fun h A' hA' ↦ ?_⟩ ⟨fun h B ↦ ?_, fun h B' hB' ↦ ?_⟩
  · have h1 := h (A.map (sumLeftEmb G))
      (Finset.map_subset_map.mpr (Finset.subset_univ A))
    rw [sumRightFinset, Finset.sum_map, Finset.sum_map] at h1
    simpa only [coe_sumLeftEmb, coe_sumRightEmb, betweenEdgeCount_sumLeft_eq_card] using h1
  · let A : Finset X := Finset.univ.filter fun x ↦ sumLeftEmb G x ∈ A'
    have hEq : A.map (sumLeftEmb G) = A' := by
      ext v; simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx, hv⟩ ↦ hv ▸ hx, fun hv ↦ ?_⟩
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp (hA' hv)
      exact ⟨x, hx ▸ hv, hx⟩
    rw [← hEq, sumRightFinset, Finset.sum_map, Finset.sum_map]
    simpa only [coe_sumLeftEmb, coe_sumRightEmb, betweenEdgeCount_sumLeft_eq_card] using h A
  · have h1 := h (B.map (sumRightEmb G))
      (Finset.map_subset_map.mpr (Finset.subset_univ B))
    rw [sumLeftFinset, Finset.sum_map, Finset.sum_map] at h1
    simpa only [coe_sumLeftEmb, coe_sumRightEmb, betweenEdgeCount_sumRight_eq_card] using h1
  · let B : Finset Y := Finset.univ.filter fun y ↦ sumRightEmb G y ∈ B'
    have hEq : B.map (sumRightEmb G) = B' := by
      ext v; simp only [B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨y, hy, hv⟩ ↦ hv ▸ hy, fun hv ↦ ?_⟩
      obtain ⟨y, -, hy⟩ := Finset.mem_map.mp (hB' hv)
      exact ⟨y, hy ▸ hv, hy⟩
    rw [← hEq, sumLeftFinset, Finset.sum_map, Finset.sum_map]
    simpa only [coe_sumLeftEmb, coe_sumRightEmb, betweenEdgeCount_sumRight_eq_card] using h B

private theorem sum_filter_min_card_eq {α' β' : Type*} [Fintype β'] (r : α' → β' → Prop)
    [DecidableRel r] (S : Finset α') (φ : β' → ℕ) :
    (∑ b ∈ Finset.univ.filter (fun b : β' ↦ ∃ a ∈ S, r a b),
      min (φ b) (S.filter fun a ↦ r a b).card) =
    ∑ b : β', min (φ b) (S.filter fun a ↦ r a b).card :=
  Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hb
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hb), Nat.min_zero]

/-- **Cymer–Kano Bipartite `(g, f)`-Factor Theorem on `SimpleGraph (X ⊕ Y)` (neighborhood form)**:
equivalent to `SimpleGraph.hasGFFactor_sum_iff_cymerKano`, summing only over neighbors of `A` in
`Y` and neighbors of `B` in `X`. -/
public theorem hasGFFactor_sum_iff_cymerKano_neighbor [Fintype X] [Fintype Y]
    {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂)))
    {g f : X ⊕ Y → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      (∀ A : Finset X,
        ∑ x ∈ A, g (.inl x) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ∃ x ∈ A, G.Adj (.inl x) (.inr y)),
            min (f (.inr y)) (A.filter fun x ↦ G.Adj (.inl x) (.inr y)).card) ∧
      (∀ B : Finset Y,
        ∑ y ∈ B, g (.inr y) ≤
          ∑ x ∈ Finset.univ.filter (fun x : X ↦ ∃ y ∈ B, G.Adj (.inl x) (.inr y)),
            min (f (.inl x)) (B.filter fun y ↦ G.Adj (.inl x) (.inr y)).card) := by
  rw [hasGFFactor_sum_iff_cymerKano hbip hgf]
  simp_rw [sum_filter_min_card_eq (fun x y ↦ G.Adj (.inl x) (.inr y)),
    sum_filter_min_card_eq (fun y x ↦ G.Adj (.inl x) (.inr y))]

private theorem degree_deleteVerts_ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {a : V} (ha : a ∉ A) :
    ((Graph.ofSimpleGraph H).deleteVerts (A : Set V)).degree a =
      ((Finset.univ \ A).filter (H.Adj a)).card := by
  have hloop₀ : (Graph.ofSimpleGraph H).Loopless :=
    { not_isLoopAt e x hx := by
        rw [← Graph.isLink_self_iff, Graph.ofSimpleGraph_isLink] at hx
        exact H.loopless.irrefl x (H.mem_edgeSet.mp (hx.1 ▸ hx.2)) }
  have hloop : ((Graph.ofSimpleGraph H).deleteVerts (A : Set V)).Loopless :=
    hloop₀.anti Graph.deleteVerts_le
  rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
  have hset : ((Graph.ofSimpleGraph H).deleteVerts (A : Set V)).incidenceSet a =
      (fun b ↦ s(a, b)) '' (((Finset.univ \ A).filter (H.Adj a) : Finset V) : Set V) := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, Graph.deleteVerts_isLink,
      Graph.ofSimpleGraph_isLink, Finset.mem_coe, ha, not_false_eq_true, true_and,
      Set.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ]
    refine ⟨fun ⟨b, ⟨he, hmem⟩, hb⟩ ↦ ⟨b, ⟨hb, H.mem_edgeSet.mp (he ▸ hmem)⟩, he.symm⟩, ?_⟩
    rintro ⟨b, ⟨hb, hadj⟩, rfl⟩
    exact ⟨b, ⟨rfl, H.mem_edgeSet.mpr hadj⟩, hb⟩
  have hinj : Function.Injective (fun b : V ↦ s(a, b)) := fun b₁ b₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- **Heinrich–Hell–Kirkpatrick–Liu Theorem on `SimpleGraph (X ⊕ Y)` (`Finset (X ⊕ Y)` form)**:
characterizing `G.HasGFFactor g f` by quantifying over `A : Finset (X ⊕ Y)` with deleted-subgraph
degrees `((Finset.univ \ A).filter (G.Adj a)).card` on `Finset.univ \ A`. -/
public theorem hasGFFactor_sum_iff_heinrich [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂)))
    {g f : X ⊕ Y → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ A : Finset (X ⊕ Y),
        ∑ a ∈ Finset.univ \ A,
          max ((g a : ℤ) - (((Finset.univ \ A).filter (G.Adj a)).card : ℤ)) 0 ≤
        ∑ a ∈ A, (f a : ℤ) := by
  have hfinE : Finite E(Graph.ofSimpleGraph G) := Set.toFinite _
  let eV : (X ⊕ Y) ≃ V(Graph.ofSimpleGraph G) :=
    ⟨fun v ↦ ⟨v, Set.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heV : ∀ v : X ⊕ Y, (eV v).val = v := fun _ ↦ rfl
  let _ : Fintype V(Graph.ofSimpleGraph G) := Fintype.ofEquiv (X ⊕ Y) eV
  have huniv : sumLeftFinset G ∪ sumRightFinset G = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact (isBipartition_ofSimpleGraph_sum hbip).mem_or_mem v
  have himg_map : ∀ S : Finset (X ⊕ Y),
      Subtype.val '' (S.map eV.toEmbedding : Set V(Graph.ofSimpleGraph G)) = (S : Set (X ⊕ Y)) := by
    intro S; ext v; simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨u, ⟨a, ha, hu⟩, hv⟩ ↦ hv ▸ hu ▸ ha, fun hv ↦ ⟨eV v, ⟨v, hv, rfl⟩, rfl⟩⟩
  rw [G.hasGFFactor_iff_ofSimpleGraph g f,
    (isBipartition_ofSimpleGraph_sum hbip).hasGFFactor_iff_heinrich (fun v ↦ hgf v.val)]
  simp_rw [huniv]
  refine ⟨fun hH A ↦ ?_, fun hH A' ↦ ?_⟩
  · let A' : Finset V(Graph.ofSimpleGraph G) := A.map eV.toEmbedding
    have hH' := Int.ofNat_le.mpr (hH A')
    have hsdiff : Finset.univ \ A' = (Finset.univ \ A).map eV.toEmbedding := by
      ext v; simp [A']
    rw [himg_map A, hsdiff, Finset.sum_map, Finset.sum_map, Nat.cast_sum, Nat.cast_sum] at hH'
    simp only [Equiv.toEmbedding_apply, heV] at hH'
    refine (le_of_eq ?_).trans hH'
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [degree_deleteVerts_ofSimpleGraph G A (Finset.mem_sdiff.mp ha).2]; omega
  · let A : Finset (X ⊕ Y) := A'.map eV.symm.toEmbedding
    have hH' := hH A
    have hmap : A.map eV.toEmbedding = A' := by ext v; simp [A]
    have hsdiff : Finset.univ \ A' = (Finset.univ \ A).map eV.toEmbedding := by
      rw [← hmap]; ext v; simp
    rw [hsdiff, ← hmap, himg_map A, Finset.sum_map, Finset.sum_map, ← Int.ofNat_le, Nat.cast_sum,
      Nat.cast_sum]
    simp only [Equiv.toEmbedding_apply, heV]
    refine (le_of_eq ?_).trans hH'
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [degree_deleteVerts_ofSimpleGraph G A (Finset.mem_sdiff.mp ha).2]; omega

/-- **Heinrich–Hell–Kirkpatrick–Liu Theorem on `SimpleGraph (X ⊕ Y)` (deleted-parts form)**:
characterizing `G.HasGFFactor g f` by quantifying over deleted parts `(I : Finset X)` and
`(K : Finset Y)` with surviving neighborhoods in `Finset.univ \ K` and `Finset.univ \ I`. -/
public theorem hasGFFactor_sum_iff_heinrich_parts [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂)))
    {g f : X ⊕ Y → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ (I : Finset X) (K : Finset Y),
        (∑ x ∈ Finset.univ \ I,
          max ((g (.inl x) : ℤ) -
            (((Finset.univ \ K).filter fun y ↦ G.Adj (.inl x) (.inr y)).card : ℤ)) 0) +
        (∑ y ∈ Finset.univ \ K,
          max ((g (.inr y) : ℤ) -
            (((Finset.univ \ I).filter fun x ↦ G.Adj (.inl x) (.inr y)).card : ℤ)) 0) ≤
        (∑ x ∈ I, (f (.inl x) : ℤ)) + ∑ y ∈ K, (f (.inr y) : ℤ) := by
  rw [hasGFFactor_sum_iff_heinrich hbip hgf]
  have hdegL (A : Finset (X ⊕ Y)) (x : X) :
      ((Finset.univ \ A).filter (G.Adj (.inl x))).card =
        ((Finset.univ \ A.toRight).filter fun y ↦ G.Adj (.inl x) (.inr y)).card := by
    rw [show (Finset.univ \ A).filter (G.Adj (.inl x)) =
      ((Finset.univ \ A.toRight).filter fun y ↦ G.Adj (.inl x) (.inr y)).map
        Function.Embedding.inr by ext (x' | y) <;> simp [hbip.1 x], Finset.card_map]
  have hdegR (A : Finset (X ⊕ Y)) (y : Y) :
      ((Finset.univ \ A).filter (G.Adj (.inr y))).card =
        ((Finset.univ \ A.toLeft).filter fun x ↦ G.Adj (.inl x) (.inr y)).card := by
    have hbij : (Finset.univ \ A).filter (G.Adj (.inr y)) =
        ((Finset.univ \ A.toLeft).filter fun x ↦ G.Adj (.inl x) (.inr y)).map
          Function.Embedding.inl := by
      ext (x | y'); · simp [G.adj_comm (u := .inr y)]
      · simp [hbip.2 y y']
    rw [hbij, Finset.card_map]
  have hsplit (S : Finset (X ⊕ Y)) (φ : X ⊕ Y → ℤ) :
      ∑ a ∈ S, φ a = (∑ x ∈ S.toLeft, φ (.inl x)) + ∑ y ∈ S.toRight, φ (.inr y) := by
    have hds : S.toLeft.disjSum S.toRight = S := by ext (x | y) <;> simp
    conv_lhs => rw [← hds, Finset.sum_disjSum]
  have hsL (A : Finset (X ⊕ Y)) : (Finset.univ \ A).toLeft = Finset.univ \ A.toLeft := by
    ext x; simp
  have hsR (A : Finset (X ⊕ Y)) : (Finset.univ \ A).toRight = Finset.univ \ A.toRight := by
    ext y; simp
  refine ⟨fun hH I K ↦ ?_, fun hH A ↦ ?_⟩
  · have h1 := hH (I.disjSum K)
    rw [hsplit (Finset.univ \ I.disjSum K), hsplit (I.disjSum K), hsL, hsR] at h1
    simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum, hdegL, hdegR] using h1
  · rw [hsplit (Finset.univ \ A), hsplit A, hsL, hsR]; simp_rw [hdegL, hdegR]
    exact hH A.toLeft A.toRight

/-- **Heinrich–Hell–Kirkpatrick–Liu Theorem on `SimpleGraph (X ⊕ Y)` (`(I, K)` complement form)**:
characterizing `G.HasGFFactor g f` by quantifying over surviving vertex sets `I : Finset X` and
`K : Finset Y` with right-hand capacities summed over the complements `Iᶜ` and `Kᶜ`. -/
public theorem hasGFFactor_sum_iff_heinrich_compl [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph (X ⊕ Y)} [DecidableRel G.Adj]
    (hbip : (∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂)))
    {g f : X ⊕ Y → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      ∀ (I : Finset X) (K : Finset Y),
        (∑ x ∈ I,
          max ((g (.inl x) : ℤ) -
            ((K.filter fun y ↦ G.Adj (.inl x) (.inr y)).card : ℤ)) 0) +
        (∑ y ∈ K,
          max ((g (.inr y) : ℤ) -
            ((I.filter fun x ↦ G.Adj (.inl x) (.inr y)).card : ℤ)) 0) ≤
        (∑ x ∈ Iᶜ, (f (.inl x) : ℤ)) + ∑ y ∈ Kᶜ, (f (.inr y) : ℤ) := by
  rw [hasGFFactor_sum_iff_heinrich_parts hbip hgf]
  exact ⟨fun h I K ↦ by simpa only [← Finset.compl_eq_univ_sdiff, compl_compl] using h Iᶜ Kᶜ,
    fun h I K ↦ by simpa only [← Finset.compl_eq_univ_sdiff, compl_compl] using h Iᶜ Kᶜ⟩

end BipartiteSum

/-! ### Sharpness of `g ≤ f` and Examples -/

section Examples

/-- **Sharpness of `g ≤ f`**: on `ofBipartiteRel (fun (_ : Unit) (_ : Unit) ↦ True)` (`K_{1, 1}`),
setting `g = (1, 0)` and `f = (0, 1)` satisfies both Cymer–Kano inequalities and the
Heinrich–Hell–Kirkpatrick–Liu deleted-subgraph inequality for every `A : Finset (Unit ⊕ Unit)`, yet
admits no `(g, f)`-factor because `g (.inl ()) = 1 > 0 = f (.inl ())`. -/
public theorem completeBipartite_bool_cymerKano_heinrich_not_hasGFFactor :
    let K : SimpleGraph (Unit ⊕ Unit) := ofBipartiteRel fun _ _ ↦ True
    let g : Unit ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let f : Unit ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    (∀ A : Finset Unit,
      ∑ x ∈ A, g (.inl x) ≤
        ∑ y : Unit, min (f (.inr y)) (A.filter fun x ↦ K.Adj (.inl x) (.inr y)).card) ∧
    (∀ B : Finset Unit,
      ∑ y ∈ B, g (.inr y) ≤
        ∑ x : Unit, min (f (.inl x)) (B.filter fun y ↦ K.Adj (.inl x) (.inr y)).card) ∧
    (∀ A : Finset (Unit ⊕ Unit),
      ∑ a ∈ Finset.univ \ A,
        max ((g a : ℤ) - (((Finset.univ \ A).filter (K.Adj a)).card : ℤ)) 0 ≤
      ∑ a ∈ A, (f a : ℤ)) ∧
    ¬ K.HasGFFactor g f := by
  intro K g f
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨F, hF⟩
  have hdeg := (SimpleGraph.isGFFactor_iff.mp hF).2 (.inl ())
  simp only [g, f, Sum.elim_inl] at hdeg
  omega

/-- For any finite nonempty types `X` and `Y`, `completeBipartiteGraph X Y` has a
`(1, max |X| |Y|)`-factor. -/
public theorem hasGFFactor_completeBipartiteGraph_of_nontrivial {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    (completeBipartiteGraph X Y).HasGFFactor (fun _ ↦ 1)
      (fun _ ↦ max (Fintype.card X) (Fintype.card Y)) := by
  classical
  let K := completeBipartiteGraph X Y
  let m := max (Fintype.card X) (Fintype.card Y)
  have hcardX : 0 < Fintype.card X := Fintype.card_pos
  have hbip : (∀ x₁ x₂, ¬ K.Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ K.Adj (.inr y₁) (.inr y₂)) := by simp [K]
  rw [hasGFFactor_sum_iff_cymerKano hbip (fun _ ↦ by omega)]
  refine ⟨fun A ↦ ?_, fun B ↦ ?_⟩
  · obtain ⟨y₀⟩ : Nonempty Y := inferInstance
    have hmin : min m (A.filter fun x ↦ K.Adj (.inl x) (.inr y₀)).card = A.card := by
      simp [K, m, min_eq_right (A.card_le_univ.trans (le_max_left _ _))]
    calc ∑ _ ∈ A, 1 = A.card := by simp
      _ = min m (A.filter fun x ↦ K.Adj (.inl x) (.inr y₀)).card := hmin.symm
      _ ≤ ∑ y : Y, min m (A.filter fun x ↦ K.Adj (.inl x) (.inr y)).card :=
        Finset.single_le_sum
          (f := fun y : Y ↦ min m (A.filter fun x ↦ K.Adj (.inl x) (.inr y)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y₀)
  · obtain ⟨x₀⟩ : Nonempty X := inferInstance
    have hmin : min m (B.filter fun y ↦ K.Adj (.inl x₀) (.inr y)).card = B.card := by
      simp [K, m, min_eq_right (B.card_le_univ.trans (le_max_right _ _))]
    calc ∑ _ ∈ B, 1 = B.card := by simp
      _ = min m (B.filter fun y ↦ K.Adj (.inl x₀) (.inr y)).card := hmin.symm
      _ ≤ ∑ x : X, min m (B.filter fun y ↦ K.Adj (.inl x) (.inr y)).card :=
        Finset.single_le_sum
          (f := fun x : X ↦ min m (B.filter fun y ↦ K.Adj (.inl x) (.inr y)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)

/-- For any finite nontrivial type `X` and finite nonempty type `Y`, there exist a bipartite graph
`G : SimpleGraph (X ⊕ Y)` and functions `g, f` satisfying `g v ≤ f v` and
`g v ≤ (G.neighborSet v).ncard` everywhere such that `¬ G.HasGFFactor g f`. -/
public theorem exists_bipartite_not_hasGFFactor_of_nontrivial {X : Type u} {Y : Type v}
    [Finite X] [Finite Y] [Nontrivial X] [Nonempty Y] :
    ∃ (G : SimpleGraph (X ⊕ Y)) (g f : X ⊕ Y → ℕ),
      ((∀ x₁ x₂, ¬ G.Adj (.inl x₁) (.inl x₂)) ∧ (∀ y₁ y₂, ¬ G.Adj (.inr y₁) (.inr y₂))) ∧
      (∀ v, g v ≤ f v) ∧ (∀ v, g v ≤ (G.neighborSet v).ncard) ∧ ¬ G.HasGFFactor g f := by
  classical
  cases nonempty_fintype X; cases nonempty_fintype Y
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let G : SimpleGraph (X ⊕ Y) := ofBipartiteRel fun _ y ↦ y = y₀
  let g : X ⊕ Y → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let f : X ⊕ Y → ℕ := fun _ ↦ 1
  refine ⟨G, g, f, ofBipartiteRel_bipartite _, by rintro (x | y) <;> simp [g, f], ?_, ?_⟩
  · rintro (x | y)
    · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨.inr y₀, by simp [G]⟩
    · simp [g]
  · rw [hasGFFactor_sum_iff_cymerKano_neighbor (ofBipartiteRel_bipartite _)
      (by rintro (x | y) <;> simp [g, f])]
    rintro ⟨hL, -⟩
    have hcardX : 2 ≤ Fintype.card X := Fintype.one_lt_card
    have h1 := hL Finset.univ
    have hfilt : (Finset.univ.filter fun y : Y ↦
        ∃ x ∈ (Finset.univ : Finset X), G.Adj (.inl x) (.inr y)) = {y₀} := by
      obtain ⟨x₀⟩ : Nonempty X := inferInstance
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofBipartiteRel_adj_inl_inr,
        Finset.mem_singleton, G]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨x₀, hy⟩⟩
    rw [hfilt, Finset.sum_singleton] at h1
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, g, f, Sum.elim_inl] at h1
    have hmin : min 1 ((Finset.univ : Finset X).filter fun x ↦ G.Adj (.inl x) (.inr y₀)).card ≤ 1 :=
      min_le_left _ _
    omega

end Examples

end SimpleGraph

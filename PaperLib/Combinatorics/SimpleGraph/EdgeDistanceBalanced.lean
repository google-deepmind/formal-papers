module

public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.EdgeCloseness
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Edge-Distance-Balanced Graphs and Cartesian Product Closeness

This module builds on `PaperLib.Combinatorics.SimpleGraph.DistanceBalanced` and
`PaperLib.Combinatorics.SimpleGraph.EdgeCloseness` to develop classical edge-wise
distance-balanced (`DB`) and edge distance-balanced (`EDB`, `NEDB`, `SEDB`) graph predicates
(together with bridge theorems to `SimpleGraph.IsDistanceBalanced`), Cartesian product
edge-closeness decompositions (Tavakoli--Yousefi-Azari--Ashrafi), and concrete separation and
benchmark witnesses on `K_{2,3}` and `cycleGraph 4` under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsDistBalanced`, `SimpleGraph.IsEdgeDistBalanced`,
  `SimpleGraph.IsNicelyEdgeDistBalanced`, `SimpleGraph.IsStronglyEdgeDistBalanced`,
  `SimpleGraph.IsNicelyEdgeDistBalanced.isEdgeDistBalanced`,
  `SimpleGraph.IsStronglyEdgeDistBalanced.isEdgeDistBalanced`,
  `SimpleGraph.Iso.isDistBalanced_iff`, `SimpleGraph.Iso.isEdgeDistBalanced_iff`,
  `SimpleGraph.Iso.isNicelyEdgeDistBalanced_iff`,
  `SimpleGraph.Iso.isStronglyEdgeDistBalanced_iff`,
  `SimpleGraph.IsDistanceBalanced.isDistBalanced`,
  `SimpleGraph.isDistanceBalanced_iff_isDistBalanced`.
* `SimpleGraph.edgeEDist_boxProd_left`, `SimpleGraph.edgeEDist_boxProd_right`,
  `SimpleGraph.edgePairEDist_boxProd`, `SimpleGraph.edgePairDist_boxProd`,
  `SimpleGraph.closerVertexCard_boxProd_left`, `SimpleGraph.closerVertexCard_boxProd_right`,
  `SimpleGraph.closerEdgeCard_boxProd_left`, `SimpleGraph.closerEdgeCard_boxProd_right`,
  `SimpleGraph.IsDistBalanced.boxProd`, `SimpleGraph.isEdgeDistBalanced_boxProd`,
  `SimpleGraph.isEdgeDistBalanced_boxProd_of_isDistanceBalanced`.
* `SimpleGraph.not_isEdgeDistBalanced_completeBipartite_fin_two_three`,
  `SimpleGraph.isStronglyEdgeDistBalanced_cycleGraph_four`,
  `SimpleGraph.isEdgeDistBalanced_cycleGraph_four`,
  `SimpleGraph.szegedIndex_cycleGraph_four`,
  `SimpleGraph.edgeSzegedIndex_cycleGraph_four`.

## References

* Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza Gilani, *Generalized T-Edge Distance-Balanced
  Graphs*, arXiv:2312.14863 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Classical distance-balanced and edge-distance-balanced predicates -/

section DistanceBalancedPredicates

variable {V W : Type*}

/-- A simple graph `G` is *distance-balanced* (`DB`) if
`closerVertexCard a b = closerVertexCard b a` for every edge `a ~ b`. -/
def IsDistBalanced (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b → G.closerVertexCard a b = G.closerVertexCard b a

/-- Definitional expansion of `SimpleGraph.IsDistBalanced`. -/
theorem isDistBalanced_def (G : SimpleGraph V) :
    G.IsDistBalanced ↔ ∀ ⦃a b : V⦄, G.Adj a b → G.closerVertexCard a b = G.closerVertexCard b a :=
  by rfl

/-- A simple graph `G` is *edge distance-balanced* (`EDB`) if
`closerEdgeCard a b = closerEdgeCard b a` for every edge `a ~ b`. -/
def IsEdgeDistBalanced (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b → G.closerEdgeCard a b = G.closerEdgeCard b a

/-- Definitional expansion of `SimpleGraph.IsEdgeDistBalanced`. -/
theorem isEdgeDistBalanced_def (G : SimpleGraph V) :
    G.IsEdgeDistBalanced ↔ ∀ ⦃a b : V⦄, G.Adj a b → G.closerEdgeCard a b = G.closerEdgeCard b a :=
  by rfl

/-- A simple graph `G` is *nicely edge distance-balanced* (`NEDB`) if there exists `0 < γ` such
that `closerEdgeCard a b = γ` and `closerEdgeCard b a = γ` for every edge `a ~ b`. -/
def IsNicelyEdgeDistBalanced (G : SimpleGraph V) : Prop :=
  ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b → G.closerEdgeCard a b = γ ∧ G.closerEdgeCard b a = γ

/-- Definitional expansion of `SimpleGraph.IsNicelyEdgeDistBalanced`. -/
theorem isNicelyEdgeDistBalanced_def (G : SimpleGraph V) : G.IsNicelyEdgeDistBalanced ↔
    ∃ γ : ℕ, 0 < γ ∧ ∀ ⦃a b : V⦄, G.Adj a b →
      G.closerEdgeCard a b = γ ∧ G.closerEdgeCard b a = γ := by rfl

/-- A simple graph `G` is *strongly edge distance-balanced* (`SEDB`) if for every edge `a ~ b`
and `1 ≤ i`, `G.edgeDistShellCard a b (i - 1) i = G.edgeDistShellCard a b i (i - 1)`. -/
def IsStronglyEdgeDistBalanced (G : SimpleGraph V) : Prop := ∀ ⦃a b : V⦄, G.Adj a b →
  ∀ i : ℕ, 1 ≤ i → G.edgeDistShellCard a b (i - 1) i = G.edgeDistShellCard a b i (i - 1)

/-- Definitional expansion of `SimpleGraph.IsStronglyEdgeDistBalanced`. -/
theorem isStronglyEdgeDistBalanced_def (G : SimpleGraph V) : G.IsStronglyEdgeDistBalanced ↔
    ∀ ⦃a b : V⦄, G.Adj a b → ∀ i : ℕ, 1 ≤ i →
      G.edgeDistShellCard a b (i - 1) i = G.edgeDistShellCard a b i (i - 1) := by rfl

/-- Every nicely edge distance-balanced graph is edge distance-balanced. -/
theorem IsNicelyEdgeDistBalanced.isEdgeDistBalanced {G : SimpleGraph V}
    (h : G.IsNicelyEdgeDistBalanced) : G.IsEdgeDistBalanced := by
  obtain ⟨_, _, hγ⟩ := h; exact fun _ _ hab ↦ (hγ hab).1.trans (hγ hab).2.symm

/-- Every finite connected strongly edge distance-balanced graph is edge distance-balanced. -/
theorem IsStronglyEdgeDistBalanced.isEdgeDistBalanced [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (h : G.IsStronglyEdgeDistBalanced) : G.IsEdgeDistBalanced := by
  intro a b hadj
  rw [closerEdgeCard_eq_sum_edgeDistShell hconn hadj,
    closerEdgeCard_eq_sum_edgeDistShell hconn hadj.symm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [edgeDistShellCard_swap G a b i (i - 1)]; exact h hadj i (Finset.mem_Icc.mp hi).1

private lemma iso_forall_adj_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {P : V → V → Prop} {Q : W → W → Prop} (hPQ : ∀ a b, Q (f a) (f b) ↔ P a b) :
    (∀ ⦃x y : W⦄, H.Adj x y → Q x y) ↔ ∀ ⦃a b : V⦄, G.Adj a b → P a b :=
  ⟨fun h a b hab ↦ (hPQ a b).mp (h (f.map_rel_iff.mpr hab)), fun h x y hxy ↦ by
    rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, hPQ]; exact h (f.symm.map_rel_iff.mpr hxy)⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsDistBalanced`. -/
theorem Iso.isDistBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.IsDistBalanced ↔ G.IsDistBalanced :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.closerVertexCard_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsEdgeDistBalanced`. -/
theorem Iso.isEdgeDistBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.IsEdgeDistBalanced ↔ G.IsEdgeDistBalanced :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.closerEdgeCard_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsNicelyEdgeDistBalanced`. -/
theorem Iso.isNicelyEdgeDistBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.IsNicelyEdgeDistBalanced ↔ G.IsNicelyEdgeDistBalanced :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    iso_forall_adj_iff f fun a b ↦ by simp [f.closerEdgeCard_eq]

/-- Graph isomorphisms preserve `SimpleGraph.IsStronglyEdgeDistBalanced`. -/
theorem Iso.isStronglyEdgeDistBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.IsStronglyEdgeDistBalanced ↔ G.IsStronglyEdgeDistBalanced :=
  iso_forall_adj_iff f fun a b ↦ by simp [f.edgeDistShellCard_eq]

/-- Every distance-balanced graph in the sense of `SimpleGraph.IsDistanceBalanced` is
edge-wise distance-balanced (`SimpleGraph.IsDistBalanced`). -/
theorem IsDistanceBalanced.isDistBalanced {G : SimpleGraph V} (h : G.IsDistanceBalanced) :
    G.IsDistBalanced := by
  intro a b hab
  obtain ⟨e⟩ := h.areDistanceBalanced (edist_eq_one_iff_adj.mpr hab)
  simp only [closerVertexCard_eq_ncard_closerSet, Set.ncard_def]
  exact Nat.card_congr e

/-- On a finite vertex type `V`, `SimpleGraph.IsDistanceBalanced` is equivalent to connectedness,
`1 ≤ G.diam`, and `SimpleGraph.IsDistBalanced`. -/
theorem isDistanceBalanced_iff_isDistBalanced [Finite V] {G : SimpleGraph V} :
    G.IsDistanceBalanced ↔ G.Connected ∧ 1 ≤ G.diam ∧ G.IsDistBalanced :=
  isDistanceBalanced_iff_closerVertexCard

end DistanceBalancedPredicates

/-! ### 2. Cartesian product edge-closeness decomposition -/

section BoxProduct

variable {V W : Type*}

private lemma coe_min_enat (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- Extended vertex--edge distance in `G □ H` from `(a, b)` to a horizontal edge
`Sym2.map (·, b') e` splits additively as `G.edgeEDist a e + H.edist b b'`. -/
@[simp] theorem edgeEDist_boxProd_left (G : SimpleGraph V) (H : SimpleGraph W) (a : V)
    (b b' : W) (e : Sym2 V) :
    (G □ H).edgeEDist (a, b) (Sym2.map (·, b') e) = G.edgeEDist a e + H.edist b b' := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_mk, edgeEDist_mk, edist_boxProd]
    rcases le_total (G.edist a u) (G.edist a v) with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add_left h _)]
    · rw [min_eq_right h, min_eq_right (add_le_add_left h _)]

/-- Extended vertex--edge distance in `G □ H` from `(a, b)` to a vertical edge
`Sym2.map (a', ·) e` splits additively as `G.edist a a' + H.edgeEDist b e`. -/
@[simp] theorem edgeEDist_boxProd_right (G : SimpleGraph V) (H : SimpleGraph W) (a a' : V)
    (b : W) (e : Sym2 W) :
    (G □ H).edgeEDist (a, b) (Sym2.map (a', ·) e) = G.edist a a' + H.edgeEDist b e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.map_mk, edgeEDist_mk, edist_boxProd]
    rcases le_total (H.edist b u) (H.edist b v) with h | h
    · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
    · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]

/-- Extended edge-pair distance in `G □ H` reduces to the minimum of coordinatewise sums of
extended distances across the four endpoint pairs. -/
theorem edgePairEDist_boxProd (G : SimpleGraph V) (H : SimpleGraph W) (p₁ q₁ p₂ q₂ : V × W) :
    (G □ H).edgePairEDist s(p₁, q₁) s(p₂, q₂) =
      min (min (G.edist p₁.1 p₂.1 + H.edist p₁.2 p₂.2) (G.edist p₁.1 q₂.1 + H.edist p₁.2 q₂.2))
        (min (G.edist q₁.1 p₂.1 + H.edist q₁.2 p₂.2) (G.edist q₁.1 q₂.1 + H.edist q₁.2 q₂.2)) := by
  simp [edgePairEDist_mk, edist_boxProd]

/-- On connected factors `G` and `H`, natural-number edge-pair distance in `G □ H` reduces to the
minimum of coordinatewise sums of distances across the four endpoint pairs. -/
theorem edgePairDist_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (p₁ q₁ p₂ q₂ : V × W) :
    (G □ H).edgePairDist s(p₁, q₁) s(p₂, q₂) =
      min (min (G.dist p₁.1 p₂.1 + H.dist p₁.2 p₂.2) (G.dist p₁.1 q₂.1 + H.dist p₁.2 q₂.2))
        (min (G.dist q₁.1 p₂.1 + H.dist q₁.2 p₂.2) (G.dist q₁.1 q₂.1 + H.dist q₁.2 q₂.2)) := by
  rw [← Nat.cast_inj (R := ℕ∞), (hG.boxProd hH).coe_edgePairDist_eq_edgePairEDist,
    edgePairEDist_boxProd]
  simp only [coe_min_enat, Nat.cast_add, (hG _ _).coe_dist_eq_edist, (hH _ _).coe_dist_eq_edist]

/-- Vertex-closeness cardinality along a `G`-direction pair in `G □ H`. -/
theorem closerVertexCard_boxProd_left {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : H.Connected) (a₁ a₂ : V) (b : W) :
    (G □ H).closerVertexCard (a₁, b) (a₂, b) = G.closerVertexCard a₁ a₂ * Nat.card W := by
  have hset : (G □ H).closerSet (a₁, b) (a₂, b) = G.closerSet a₁ a₂ ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp only [mem_closerSet, edist_boxProd, Set.mem_prod, Set.mem_univ, and_true]
    exact WithTop.add_lt_add_iff_right (edist_ne_top_iff_reachable.mpr (hH y b))
  rw [closerVertexCard_eq_ncard_closerSet, hset, Set.ncard_prod, Set.ncard_univ,
    closerVertexCard_eq_ncard_closerSet]

/-- Vertex-closeness cardinality along an `H`-direction pair in `G □ H`. -/
theorem closerVertexCard_boxProd_right {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (a : V) (b₁ b₂ : W) :
    (G □ H).closerVertexCard (a, b₁) (a, b₂) = H.closerVertexCard b₁ b₂ * Nat.card V := by
  have hset : (G □ H).closerSet (a, b₁) (a, b₂) = Set.univ ×ˢ H.closerSet b₁ b₂ := by
    ext ⟨x, y⟩; simp only [mem_closerSet, edist_boxProd, Set.mem_prod, Set.mem_univ, true_and]
    exact WithTop.add_lt_add_iff_left (edist_ne_top_iff_reachable.mpr (hG x a))
  rw [closerVertexCard_eq_ncard_closerSet, hset, Set.ncard_prod, Set.ncard_univ, mul_comm,
    closerVertexCard_eq_ncard_closerSet]

private def boxProdEdgeMap (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.edgeSet × W) ⊕ (V × H.edgeSet) → (G □ H).edgeSet
  | .inl (e, b') => ⟨Sym2.map (·, b') e.val, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => rw [mem_edgeSet] at hs; exact boxProd_adj.mpr (Or.inl ⟨hs, rfl⟩)⟩
  | .inr (a', e') => ⟨Sym2.map (a', ·) e'.val, by
      rcases e' with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v => rw [mem_edgeSet] at hs; exact boxProd_adj.mpr (Or.inr ⟨hs, rfl⟩)⟩

private lemma sym2_map_const_eq_diag {α β : Type*} (b : β) (s : Sym2 α) :
    Sym2.map (fun _ ↦ b) s = s(b, b) := by
  induction s using Sym2.ind with | _ u v => simp

private lemma boxProdEdgeMap_injective (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Injective (boxProdEdgeMap G H) := by
  rintro (⟨⟨s₁, hs₁⟩, b₁⟩ | ⟨a₁, ⟨s₁, hs₁⟩⟩) (⟨⟨s₂, hs₂⟩, b₂⟩ | ⟨a₂, ⟨s₂, hs₂⟩⟩) h <;>
    have hval := congrArg Subtype.val h
  · have h1 := congrArg (Sym2.map Prod.fst) hval
    have h2 := congrArg (Sym2.map Prod.snd) hval
    simp only [boxProdEdgeMap, Sym2.map_map, Function.comp_def, Sym2.map_id',
      sym2_map_const_eq_diag, Sym2.eq_iff, and_self, or_self] at h1 h2
    subst h2; exact congrArg (Sum.inl ∘ (·, b₁)) (Subtype.ext h1)
  · have h1 := congrArg (Sym2.map Prod.fst) hval
    simp only [boxProdEdgeMap, Sym2.map_map, Function.comp_def, Sym2.map_id',
      sym2_map_const_eq_diag] at h1
    exact absurd (show (id s₁).IsDiag by rw [h1]; simp) (G.not_isDiag_of_mem_edgeSet hs₁)
  · have h1 := congrArg (Sym2.map Prod.fst) hval
    simp only [boxProdEdgeMap, Sym2.map_map, Function.comp_def, Sym2.map_id',
      sym2_map_const_eq_diag] at h1
    exact absurd (show (id s₂).IsDiag by rw [← h1]; simp) (G.not_isDiag_of_mem_edgeSet hs₂)
  · have h1 := congrArg (Sym2.map Prod.fst) hval
    have h2 := congrArg (Sym2.map Prod.snd) hval
    simp only [boxProdEdgeMap, Sym2.map_map, Function.comp_def, Sym2.map_id',
      sym2_map_const_eq_diag, Sym2.eq_iff, and_self, or_self] at h1 h2
    subst h1; exact congrArg (Sum.inr ∘ (a₁, ·)) (Subtype.ext h2)

private lemma boxProdEdgeMap_surjective (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Surjective (boxProdEdgeMap G H) := by
  rintro ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    rw [mem_edgeSet, boxProd_adj] at hs
    rcases hs with ⟨hadj, heq⟩ | ⟨hadj, heq⟩
    · refine ⟨.inl (⟨s(x1, y1), hadj⟩, x2), Subtype.ext ?_⟩; dsimp at heq; subst heq; rfl
    · refine ⟨.inr (x1, ⟨s(x2, y2), hadj⟩), Subtype.ext ?_⟩; dsimp at heq; subst heq; rfl

/-- Tavakoli--Yousefi-Azari--Ashrafi edge-closeness decomposition in the `G`-direction of a
Cartesian product `G □ H`. -/
theorem closerEdgeCard_boxProd_left [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : H.Connected) (a₁ a₂ : V) (b : W) :
    (G □ H).closerEdgeCard (a₁, b) (a₂, b) =
      G.closerEdgeCard a₁ a₂ * Nat.card W + G.closerVertexCard a₁ a₂ * Nat.card H.edgeSet := by
  let S : Set ((G.edgeSet × W) ⊕ (V × H.edgeSet)) :=
    Sum.inl '' (G.closerEdgeSet a₁ a₂ ×ˢ Set.univ) ∪
      Sum.inr '' (G.closerSet a₁ a₂ ×ˢ Set.univ)
  have himg : (G □ H).closerEdgeSet (a₁, b) (a₂, b) = boxProdEdgeMap G H '' S := by
    ext E; obtain ⟨x, rfl⟩ := boxProdEdgeMap_surjective G H E
    rw [(boxProdEdgeMap_injective G H).mem_set_image]
    rcases x with ⟨e, b'⟩ | ⟨a', e'⟩
    · have hinl : Sum.inl (e, b') ∈ S ↔ e ∈ G.closerEdgeSet a₁ a₂ := by simp [S]
      rw [hinl, mem_closerEdgeSet, boxProdEdgeMap, mem_closerEdgeSet, edgeEDist_boxProd_left,
        edgeEDist_boxProd_left]
      exact WithTop.add_lt_add_iff_right (edist_ne_top_iff_reachable.mpr (hH b b'))
    · have hinr : Sum.inr (a', e') ∈ S ↔ a' ∈ G.closerSet a₁ a₂ := by simp [S]
      have hfin : H.edgeEDist b e'.val ≠ ⊤ := by
        rw [← hH.coe_edgeDist_eq_edgeEDist b e'.val]; exact ENat.natCast_ne_top _
      rw [hinr, mem_closerSet, mem_closerEdgeSet, boxProdEdgeMap, edgeEDist_boxProd_right,
        edgeEDist_boxProd_right, edist_comm (u := a') (v := a₁), edist_comm (u := a') (v := a₂)]
      exact WithTop.add_lt_add_iff_right hfin
  rw [closerEdgeCard_def, himg, Set.ncard_image_of_injective _ (boxProdEdgeMap_injective G H)]
  dsimp only [S]
  rw [Set.ncard_union_eq Set.disjoint_image_inl_image_inr (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_prod, Set.ncard_univ, Set.ncard_univ,
    closerEdgeCard_def, closerVertexCard_eq_ncard_closerSet]

/-- Tavakoli--Yousefi-Azari--Ashrafi edge-closeness decomposition in the `H`-direction of a
Cartesian product `G □ H`. -/
theorem closerEdgeCard_boxProd_right [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (a : V) (b₁ b₂ : W) :
    (G □ H).closerEdgeCard (a, b₁) (a, b₂) =
      H.closerEdgeCard b₁ b₂ * Nat.card V + H.closerVertexCard b₁ b₂ * Nat.card G.edgeSet := by
  let φ := boxProdComm G H
  rw [← φ.closerEdgeCard_eq (a, b₁) (a, b₂)]
  simpa [φ] using closerEdgeCard_boxProd_left hG b₁ b₂ a

/-- The Cartesian product of connected distance-balanced graphs is distance-balanced. -/
theorem IsDistBalanced.boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hGconn : G.Connected) (hHconn : H.Connected) (hG : G.IsDistBalanced)
    (hH : H.IsDistBalanced) : (G □ H).IsDistBalanced := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
  rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
  · rw [closerVertexCard_boxProd_left hHconn, closerVertexCard_boxProd_left hHconn, hG hGa]
  · rw [closerVertexCard_boxProd_right hGconn, closerVertexCard_boxProd_right hGconn, hH hHb]

/-- The Cartesian product of finite connected graphs that are both distance-balanced and edge
distance-balanced is edge distance-balanced. -/
theorem isEdgeDistBalanced_boxProd [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hGconn : G.Connected) (hHconn : H.Connected) (hGv : G.IsDistBalanced)
    (hGe : G.IsEdgeDistBalanced) (hHv : H.IsDistBalanced) (hHe : H.IsEdgeDistBalanced) :
    (G □ H).IsEdgeDistBalanced := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hadj
  rcases boxProd_adj.mp hadj with ⟨hGa, rfl⟩ | ⟨hHb, rfl⟩
  · rw [closerEdgeCard_boxProd_left hHconn, closerEdgeCard_boxProd_left hHconn,
      hGe hGa, hGv hGa]
  · rw [closerEdgeCard_boxProd_right hGconn, closerEdgeCard_boxProd_right hGconn,
      hHe hHb, hHv hHb]

/-- The Cartesian product of finite `SimpleGraph.IsDistanceBalanced` and edge distance-balanced
graphs is edge distance-balanced. -/
theorem isEdgeDistBalanced_boxProd_of_isDistanceBalanced [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hGv : G.IsDistanceBalanced)
    (hGe : G.IsEdgeDistBalanced) (hHv : H.IsDistanceBalanced) (hHe : H.IsEdgeDistBalanced) :
    (G □ H).IsEdgeDistBalanced :=
  isEdgeDistBalanced_boxProd hGv.connected hHv.connected hGv.isDistBalanced hGe
    hHv.isDistBalanced hHe

end BoxProduct

/-! ### 3. Concrete separation and benchmark witnesses -/

section Witnesses

/-- Negative witness: `completeBipartiteGraph (Fin 2) (Fin 3)` is not edge distance-balanced
(`2` vs `1` closer edges). -/
theorem not_isEdgeDistBalanced_completeBipartite_fin_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsEdgeDistBalanced := by
  intro h
  have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inr 0) := by simp
  have heq := h hadj
  rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
    closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at heq
  omega

private def cycleGraphFourShift (a : Fin 4) : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addLeft (-a)
  map_rel_iff' {x y} := by
    have hsub : ∀ u v : Fin 4, (-a + u) - (-a + v) = u - v := fun u v ↦ by revert a u v; decide
    change (-a + x) - (-a + y) = 1 ∨ (-a + y) - (-a + x) = 1 ↔ x - y = 1 ∨ y - x = 1
    rw [hsub x y, hsub y x]

private def cycleGraphFourReflect : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.neg (Fin 4)
  map_rel_iff' {x y} := by simp [cycleGraph_adj, or_comm, sub_eq_add_neg, add_comm]

private lemma exists_iso_cycleGraph_four_pair {a b : Fin 4} (hadj : (cycleGraph 4).Adj a b) :
    ∃ f : cycleGraph 4 ≃g cycleGraph 4, f a = 0 ∧ f b = 1 := by
  rw [cycleGraph_adj] at hadj
  rcases hadj with h1 | h1
  · refine ⟨cycleGraphFourReflect.trans (cycleGraphFourShift (-a)), ?_, ?_⟩
    · simp [cycleGraphFourShift, cycleGraphFourReflect]
    · have hb : b = a - 1 := by revert a b h1; decide
      subst hb; simp [cycleGraphFourShift, cycleGraphFourReflect]
  · refine ⟨cycleGraphFourShift a, ?_, ?_⟩
    · simp [cycleGraphFourShift]
    · have hb : b = a + 1 := by revert a b h1; decide
      subst hb; simp [cycleGraphFourShift]

private lemma cycleGraph_four_edgeSet_eq :
    (Set.univ : Set (cycleGraph 4).edgeSet) =
      {⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩,
        ⟨s(2, 3), by decide⟩, ⟨s(3, 0), by decide⟩} := by
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at hs
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, true_iff]
    fin_cases u <;> fin_cases v <;> revert hs <;> decide

private lemma edist_cycleGraph_four (a b : Fin 4) :
    (cycleGraph 4).edist a b = if a = b then 0 else if (cycleGraph 4).Adj a b then 1 else 2 := by
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hadj : (cycleGraph 4).Adj a b
    · simp [hab, hadj, edist_eq_one_iff_adj.mpr hadj]
    · simp only [hab, hadj, ↓reduceIte]
      refine edist_eq_two_iff.mpr ⟨hab, hadj, ⟨a + 1, ?_⟩⟩
      rw [mem_commonNeighbors]
      fin_cases a <;> fin_cases b <;> revert hab hadj <;> decide

private lemma cycleGraph_four_closerEdgeSet_zero_one :
    (cycleGraph 4).closerEdgeSet 0 1 = {⟨s(3, 0), by decide⟩} := by
  ext e
  have huniv : e ∈ (Set.univ : Set (cycleGraph 4).edgeSet) := trivial
  rw [cycleGraph_four_edgeSet_eq] at huniv
  rcases huniv with rfl | rfl | rfl | rfl <;>
    · simp only [Set.mem_singleton_iff, mem_closerEdgeSet, edgeEDist_mk, edist_cycleGraph_four,
        Subtype.mk.injEq]
      decide

private lemma not_mem_edgeDistShell_of_le_one {V : Type*} {G : SimpleGraph V} {a b : V}
    {e : G.edgeSet} {i j : ℕ} (ha : G.edgeEDist a e.val ≤ 1) (hb : G.edgeEDist b e.val ≤ 1)
    (hij : 2 ≤ i ∨ 2 ≤ j) : e ∉ G.edgeDistShell a b i j := by
  intro hmem
  obtain ⟨h1, h2⟩ := (mem_edgeDistShell G a b i j e).mp hmem
  rw [h1] at ha; rw [h2] at hb
  rcases hij with hi | hj
  · exact absurd (Nat.cast_le.mp ha) (by omega)
  · exact absurd (Nat.cast_le.mp hb) (by omega)

private lemma cycleGraph_four_shell_zero_one {i : ℕ} (hi1 : 1 ≤ i) :
    (cycleGraph 4).edgeDistShell 0 1 (i - 1) i =
      (if i = 1 then {⟨s(3, 0), by decide⟩} else ∅) ∧
    (cycleGraph 4).edgeDistShell 0 1 i (i - 1) =
      (if i = 1 then {⟨s(1, 2), by decide⟩} else ∅) := by
  have h01 : (cycleGraph 4).edgeEDist 0 s(0, 1) = 0 ∧
      (cycleGraph 4).edgeEDist 1 s(0, 1) = 0 := by
    simp only [edgeEDist_mk, edist_cycleGraph_four]; decide
  have h12 : (cycleGraph 4).edgeEDist 0 s(1, 2) = 1 ∧
      (cycleGraph 4).edgeEDist 1 s(1, 2) = 0 := by
    simp only [edgeEDist_mk, edist_cycleGraph_four]; decide
  have h23 : (cycleGraph 4).edgeEDist 0 s(2, 3) = 1 ∧
      (cycleGraph 4).edgeEDist 1 s(2, 3) = 1 := by
    simp only [edgeEDist_mk, edist_cycleGraph_four]; decide
  have h30 : (cycleGraph 4).edgeEDist 0 s(3, 0) = 0 ∧
      (cycleGraph 4).edgeEDist 1 s(3, 0) = 1 := by
    simp only [edgeEDist_mk, edist_cycleGraph_four]; decide
  by_cases hi : i = 1
  · subst hi; simp only [↓reduceIte, Nat.sub_self]
    constructor <;>
    · ext e; have huniv : e ∈ (Set.univ : Set (cycleGraph 4).edgeSet) := trivial
      rw [cycleGraph_four_edgeSet_eq] at huniv
      rcases huniv with rfl | rfl | rfl | rfl <;> simp [h01, h12, h23, h30]
  · have hi2 : 2 ≤ i := by omega
    simp only [hi, ↓reduceIte, Set.eq_empty_iff_forall_notMem]
    constructor <;> intro e <;>
    · have huniv : e ∈ (Set.univ : Set (cycleGraph 4).edgeSet) := trivial
      rw [cycleGraph_four_edgeSet_eq] at huniv
      rcases huniv with rfl | rfl | rfl | rfl <;>
        refine not_mem_edgeDistShell_of_le_one ?_ ?_ (by omega) <;> simp [h01, h12, h23, h30]

/-- The `4`-cycle `cycleGraph 4` is strongly edge distance-balanced. -/
theorem isStronglyEdgeDistBalanced_cycleGraph_four :
    (cycleGraph 4).IsStronglyEdgeDistBalanced := by
  intro a b hadj i hi
  obtain ⟨f, ha, hb⟩ := exists_iso_cycleGraph_four_pair hadj
  rw [← f.edgeDistShellCard_eq a b (i - 1) i, ← f.edgeDistShellCard_eq a b i (i - 1), ha, hb]
  obtain ⟨h1, h2⟩ := cycleGraph_four_shell_zero_one hi
  rw [edgeDistShellCard_def, edgeDistShellCard_def, h1, h2]
  split_ifs <;> simp

/-- The `4`-cycle `cycleGraph 4` is edge distance-balanced. -/
theorem isEdgeDistBalanced_cycleGraph_four : (cycleGraph 4).IsEdgeDistBalanced :=
  isStronglyEdgeDistBalanced_cycleGraph_four.isEdgeDistBalanced connected_cycleGraph_add_one

private lemma finsum_cycleGraph_four_const (f : (cycleGraph 4).edgeSet → ℕ) (c : ℕ)
    (hf : ∀ e, f e = c) : (∑ᶠ e, f e) = 4 * c := by
  have hcard : Nat.card (cycleGraph 4).edgeSet = 4 := by
    rw [← Set.ncard_univ, cycleGraph_four_edgeSet_eq]; simp [Set.ncard_insert_of_notMem]
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun e _ ↦ hf e, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, smul_eq_mul]

/-- The Szeged index of `cycleGraph 4` equals `16`. -/
theorem szegedIndex_cycleGraph_four : (cycleGraph 4).szegedIndex = 16 := by
  have hcv : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).closerVertexCard a b = 2 := by
    intro a b hadj
    obtain ⟨f, ha, hb⟩ := exists_iso_cycleGraph_four_pair hadj
    rw [← f.closerVertexCard_eq a b, ha, hb]
    have hset : (cycleGraph 4).closerSet 0 1 = {0, 3} := by
      ext x; rw [mem_closerSet, edist_comm (u := x) (v := 0), edist_comm (u := x) (v := 1)]
      fin_cases x <;>
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, edist_cycleGraph_four]
          decide
    rw [closerVertexCard_eq_ncard_closerSet, hset, Set.ncard_pair (by decide)]
  rw [szegedIndex_def, finsum_cycleGraph_four_const _ 4 (fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs
      change (cycleGraph 4).closerVertexCard a b * (cycleGraph 4).closerVertexCard b a = 4
      rw [hcv a b hs, hcv b a hs.symm])]

/-- The edge-Szeged index of `cycleGraph 4` equals `4`. -/
theorem edgeSzegedIndex_cycleGraph_four : (cycleGraph 4).edgeSzegedIndex = 4 := by
  have hce : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).closerEdgeCard a b = 1 := by
    intro a b hadj
    obtain ⟨f, ha, hb⟩ := exists_iso_cycleGraph_four_pair hadj
    rw [← f.closerEdgeCard_eq a b, ha, hb, closerEdgeCard_def,
      cycleGraph_four_closerEdgeSet_zero_one, Set.ncard_singleton]
  rw [edgeSzegedIndex_def, finsum_cycleGraph_four_const _ 1 (fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at hs
      change (cycleGraph 4).closerEdgeCard a b * (cycleGraph 4).closerEdgeCard b a = 1
      rw [hce a b hs, hce b a hs.symm])]

end Witnesses

end SimpleGraph

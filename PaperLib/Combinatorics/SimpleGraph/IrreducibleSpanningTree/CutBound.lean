module

public import PaperLib.Combinatorics.CactusGraph.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Degree

/-!
# Cut-Vertex Counts, Minimum-Degree Bounds, and Connected Neighbor Selection

Cut-vertex counting invariants, component-increase characterizations, disjoint-union additivity,
root-order minimum-degree bounds on combined cut-vertex and component counts, and connected
deletion of prescribed neighbor subsets in finite simple graphs:

1. **Cut-vertex set and count (`SimpleGraph.cutVertexSet`, `SimpleGraph.cutVertexCount`)**:
   the set `{u : V | G.IsCutVertex u}` and its `Set.ncard` cardinality without decidability
   assumptions, together with empty-type vanishing and isomorphism invariance
   (`SimpleGraph.Iso.image_cutVertexSet`, `SimpleGraph.Iso.cutVertexCount_eq`).
2. **Component-count characterization and disjoint-union additivity
   (`SimpleGraph.isCutVertex_iff_card_connectedComponent_lt`,
   `SimpleGraph.connected_induce_compl_singleton_of_not_isCutVertex`,
   `SimpleGraph.natCard_connectedComponent_eq_add`, `SimpleGraph.cutVertexCount_eq_add`)**:
   in a finite simple graph, `u` is a cut vertex if and only if deleting `u` strictly increases
   `Nat.card` of connected components; deleting a non-cut vertex from a nontrivial connected graph
   preserves connectivity; and across any adjacency-closed vertex set `U` and its complement `Uᶜ`,
   both component count and cut-vertex count are additive.
3. **Combined cut-vertex and component bound
   (`SimpleGraph.cutVertexCount_add_card_connectedComponent_sub_one_le`,
   `SimpleGraph.cutVertexCount_le_two_mul_sqrt`)**:
   any finite simple graph `G` satisfying `2 * √|V| ≤ G.minDegree` obeys
   `G.cutVertexCount + Nat.card G.ConnectedComponent - 1 ≤ 2 * √|V|` (and
   `G.cutVertexCount ≤ 2 * √|V|` when `G` is connected), proved by strong induction on `|V|` via
   endblock deletion.
4. **Connected neighbor selection (`SimpleGraph.exists_subset_neighborSet_sdiff_ncard_connected`)**:
   if `G` is connected, `u ∉ Y`, and `2 * √|V| + m + Y.ncard ≤ G.minDegree`, there exists a subset
   `X ⊆ G.neighborSet u \ Y` of cardinality `m` whose deletion leaves `G.induce Xᶜ` connected.
5. **Sharpness and non-vacuity witnesses**: no nonempty graph of order `1 ≤ |V| ≤ 5` satisfies
   `2 * √|V| ≤ G.minDegree` (`SimpleGraph.not_two_mul_sqrt_le_minDegree_of_card_le_five`), whereas
   `⊤ : SimpleGraph (Fin 6)` satisfies the hypothesis at the minimal order `6`
   (`SimpleGraph.two_mul_sqrt_card_le_minDegree_top_fin_six`,
   `SimpleGraph.cutVertexCount_top_fin_six`), a `19`-vertex wedge of two `10`-cliques
   (`SimpleGraph.cliqueWedgeGraph`) satisfies `2 * √19 ≤ minDegree` with `cutVertexCount = 1`, and
   `⊤ : SimpleGraph (Fin 9)` witnesses connected neighbor selection with `m = 1` and `Y = {1}`.

## Main declarations

- `SimpleGraph.cutVertexSet`, `SimpleGraph.cutVertexSet_def`, `SimpleGraph.mem_cutVertexSet_iff`,
  `SimpleGraph.Iso.image_cutVertexSet`
- `SimpleGraph.cutVertexCount`, `SimpleGraph.cutVertexCount_def`,
  `SimpleGraph.cutVertexCount_eq_zero_of_isEmpty`, `SimpleGraph.Iso.cutVertexCount_eq`
- `SimpleGraph.connected_induce_compl_singleton_of_not_isCutVertex`,
  `SimpleGraph.isCutVertex_iff_card_connectedComponent_lt`,
  `SimpleGraph.isCutVertex_iff_fintypeCard_connectedComponent_lt`
- `SimpleGraph.isCutVertex_induce_iff_of_closed`,
  `SimpleGraph.natCard_connectedComponent_eq_add`, `SimpleGraph.cutVertexCount_eq_add`
- `SimpleGraph.cutVertexCount_add_card_connectedComponent_sub_one_le`,
  `SimpleGraph.cutVertexCount_add_fintypeCard_connectedComponent_sub_one_le`,
  `SimpleGraph.cutVertexCount_le_two_mul_sqrt`
- `SimpleGraph.exists_subset_neighborSet_sdiff_ncard_connected`
- `SimpleGraph.not_two_mul_sqrt_le_minDegree_of_card_le_five`,
  `SimpleGraph.two_mul_sqrt_card_le_minDegree_top_fin_six`,
  `SimpleGraph.cutVertexCount_top_fin_six`,
  `SimpleGraph.cliqueWedgeGraph`,
  `SimpleGraph.two_mul_sqrt_card_le_minDegree_cliqueWedgeGraph`,
  `SimpleGraph.cutVertexCount_cliqueWedgeGraph`,
  `SimpleGraph.exists_subset_neighborSet_sdiff_ncard_connected_top_fin_nine`

## References

* Michitaka Furuya, Shoichi Tsuchiya, *A new strategy for finding spanning trees without small
  degree stems*, arXiv:2303.03762 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### 1. Cut-Vertex Set and Cut-Vertex Count -/

section CutVertexCount

variable {V W : Type*}

/-- The set of cut vertices of a simple graph `G`. -/
def cutVertexSet (G : SimpleGraph V) : Set V :=
  {u : V | G.IsCutVertex u}

/-- Definitional expansion of `SimpleGraph.cutVertexSet`. -/
theorem cutVertexSet_def (G : SimpleGraph V) :
    G.cutVertexSet = {u : V | G.IsCutVertex u} := rfl

@[simp, grind =]
theorem mem_cutVertexSet_iff {G : SimpleGraph V} {u : V} :
    u ∈ G.cutVertexSet ↔ G.IsCutVertex u := Iff.rfl

/-- Graph isomorphisms map the cut-vertex set of the domain onto that of the codomain. -/
theorem Iso.image_cutVertexSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e '' G.cutVertexSet = H.cutVertexSet := by
  ext w
  simp only [Set.mem_image, mem_cutVertexSet_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (e.isCutVertex_iff (v := u)).mpr hu,
    fun hw ↦ ⟨e.symm w, (e.symm.isCutVertex_iff (v := w)).mpr hw, e.apply_symm_apply w⟩⟩

/-- Number of cut vertices of a simple graph `G`, defined as `G.cutVertexSet.ncard`. -/
noncomputable def cutVertexCount (G : SimpleGraph V) : ℕ :=
  G.cutVertexSet.ncard

/-- Definitional expansion of `SimpleGraph.cutVertexCount`. -/
theorem cutVertexCount_def (G : SimpleGraph V) :
    G.cutVertexCount = G.cutVertexSet.ncard := rfl

/-- On an empty vertex type, a simple graph has `0` cut vertices. -/
@[simp]
theorem cutVertexCount_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.cutVertexCount = 0 := by
  rw [cutVertexCount_def, Set.eq_empty_of_isEmpty G.cutVertexSet, Set.ncard_empty]

/-- Graph isomorphisms preserve `SimpleGraph.cutVertexCount`. -/
theorem Iso.cutVertexCount_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cutVertexCount = H.cutVertexCount := by
  rw [cutVertexCount_def, cutVertexCount_def, ← e.image_cutVertexSet,
    Set.ncard_image_of_injective _ e.injective]

end CutVertexCount

/-! ### 2. Component-Count Characterization and Disjoint-Union Additivity -/

section ComponentCharacterization

variable {V : Type*}

private lemma mem_support_map_induce {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : S} (q : (G.induce S).Walk a b) {z : V},
      z ∈ (q.map (Embedding.induce S).toHom).support ↔ ∃ w ∈ q.support, w.val = z
  | a, _, .nil, _ =>
    ⟨fun h ↦ ⟨a, List.mem_singleton.mpr rfl, (List.mem_singleton.mp h).symm⟩,
      fun ⟨_, hw, hwz⟩ ↦ List.mem_singleton.mpr
        (hwz.symm.trans (congrArg Subtype.val (List.mem_singleton.mp hw)))⟩
  | a, _, .cons _ q, z => by
    have ih := mem_support_map_induce q (z := z)
    change z ∈ a.val :: (q.map (Embedding.induce S).toHom).support ↔ _
    simp only [List.mem_cons, Walk.support_cons, ih]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨a, Or.inl rfl, h1.symm⟩)
      fun ⟨w, hw, hwz⟩ ↦ ⟨w, Or.inr hw, hwz⟩,
      fun ⟨w, hw, hwz⟩ ↦ hw.elim
        (fun hwa ↦ Or.inl (hwz ▸ congrArg Subtype.val hwa)) fun hwq ↦ Or.inr ⟨w, hwq, hwz⟩⟩

/-- Deleting a non-cut vertex `u` from a connected graph with at least one vertex other than `u`
leaves a connected induced subgraph. -/
theorem connected_induce_compl_singleton_of_not_isCutVertex {G : SimpleGraph V}
    (hconn : G.Connected) {u : V} (hnt : ({u}ᶜ : Set V).Nonempty) (hncut : ¬ G.IsCutVertex u) :
    (G.induce ({u}ᶜ : Set V)).Connected := by
  have : Nonempty ({u}ᶜ : Set V) := hnt.to_subtype
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨p, hp⟩ := (hconn x.val y.val).exists_walk_notMem_support_of_not_isCutVertex hncut
    (Set.mem_compl_singleton_iff.mp x.property) (Set.mem_compl_singleton_iff.mp y.property)
  exact (p.induce ({u}ᶜ : Set V) fun z hz hzu ↦
    hp (Set.mem_singleton_iff.mp hzu ▸ hz)).reachable

/-- In a finite simple graph, `u` is a cut vertex if and only if deleting `u` strictly increases
the number of connected components. -/
theorem isCutVertex_iff_card_connectedComponent_lt [Finite V] {G : SimpleGraph V} {u : V} :
    G.IsCutVertex u ↔
      Nat.card G.ConnectedComponent <
        Nat.card (G.induce ({u}ᶜ : Set V)).ConnectedComponent := by
  constructor
  · intro hu
    let c : G.CutVertex := ⟨u, hu⟩
    have hform : Nat.card (G.induce ({u}ᶜ : Set V)).ConnectedComponent + 1 =
        Nat.card G.ConnectedComponent + (G.blockCutGraph.neighborSet (.inr c)).ncard :=
      CutVertex.natCard_connectedComponent_induce_compl_singleton_add_one c
    obtain ⟨B, D, hB, hD, hBD, huB, huD⟩ := hu.exists_isBlock_ne
    let b₁ : G.BlockCutVertex := .inl ⟨B, hB⟩
    let b₂ : G.BlockCutVertex := .inl ⟨D, hD⟩
    have hne : b₁ ≠ b₂ := fun h ↦ hBD (congrArg Subtype.val (Sum.inl.inj h))
    have hsub : ({b₁, b₂} : Set G.BlockCutVertex) ⊆ G.blockCutGraph.neighborSet (.inr c) := by
      rintro x (rfl | rfl)
      · exact (G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).mpr huB
      · exact (G.blockCutGraph_adj_cutVertex_block c ⟨D, hD⟩).mpr huD
    have h2 : 2 ≤ (G.blockCutGraph.neighborSet (.inr c)).ncard := by
      calc 2 = ({b₁, b₂} : Set G.BlockCutVertex).ncard := (Set.ncard_pair hne).symm
        _ ≤ (G.blockCutGraph.neighborSet (.inr c)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro hlt
    by_contra hncut
    let f : (G.induce ({u}ᶜ : Set V)).ConnectedComponent → G.ConnectedComponent :=
      ConnectedComponent.map (Embedding.induce ({u}ᶜ : Set V)).toHom
    have hinj : Function.Injective f := by
      intro C₁ C₂ hEq
      obtain ⟨x, hx⟩ := C₁.exists_rep
      obtain ⟨y, hy⟩ := C₂.exists_rep
      rw [← hx, ← hy] at hEq ⊢
      obtain ⟨p, hp⟩ := (ConnectedComponent.exact
        (show G.connectedComponentMk x.val = G.connectedComponentMk y.val from hEq)
        ).exists_walk_notMem_support_of_not_isCutVertex
        hncut (Set.mem_compl_singleton_iff.mp x.property)
            (Set.mem_compl_singleton_iff.mp y.property)
      exact ConnectedComponent.sound
        (p.induce ({u}ᶜ : Set V) fun z hz hzu ↦
          hp (Set.mem_singleton_iff.mp hzu ▸ hz)).reachable
    exact hlt.not_ge (Nat.card_le_card_of_injective f hinj)

/-- `Fintype.card` version of `SimpleGraph.isCutVertex_iff_card_connectedComponent_lt`. -/
theorem isCutVertex_iff_fintypeCard_connectedComponent_lt [Finite V] {G : SimpleGraph V}
    {u : V} [Fintype G.ConnectedComponent]
    [Fintype (G.induce ({u}ᶜ : Set V)).ConnectedComponent] :
    G.IsCutVertex u ↔
      Fintype.card G.ConnectedComponent <
        Fintype.card (G.induce ({u}ᶜ : Set V)).ConnectedComponent := by
  have h := isCutVertex_iff_card_connectedComponent_lt (G := G) (u := u)
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h

private lemma walk_support_subset_of_closed {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) :
    ∀ {a b : V}, a ∈ U → ∀ (p : G.Walk a b), ∀ z ∈ p.support, z ∈ U
  | _, _, ha, .nil, _, hz => (List.mem_singleton.mp hz) ▸ ha
  | _, _, ha, .cons hadj q, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact ha
    · exact walk_support_subset_of_closed hU (hU ha hadj) q z hzq

private lemma compl_closed_of_closed {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) :
    ∀ ⦃x y : V⦄, x ∈ Uᶜ → G.Adj x y → y ∈ Uᶜ :=
  fun _ _ hx hadj hy ↦ hx (hU hy hadj.symm)

/-- On an adjacency-closed vertex set `U`, a vertex of `U` is a cut vertex of `G.induce U` if and
only if it is a cut vertex of `G`. -/
theorem isCutVertex_induce_iff_of_closed {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) (u : U) :
    (G.induce U).IsCutVertex u ↔ G.IsCutVertex u.val := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support,
    isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨a, b, hau, hbu, ⟨p⟩, hall⟩
    refine ⟨a.val, b.val, Subtype.val_injective.ne hau, Subtype.val_injective.ne hbu,
      (p.map (Embedding.induce U).toHom).reachable, fun q ↦ ?_⟩
    have hq := hall (q.induce U (walk_support_subset_of_closed hU a.property q))
    rw [Walk.support_induce, List.mem_attachWith] at hq
    exact hq
  · rintro ⟨a, b, hau, hbu, ⟨p⟩, hall⟩
    have hup : u.val ∈ p.support := hall p
    have haU : a ∈ U :=
        walk_support_subset_of_closed hU u.property (p.takeUntil u.val hup).reverse a
      (Walk.end_mem_support _)
    have hbU : b ∈ U := walk_support_subset_of_closed hU u.property (p.dropUntil u.val hup) b
      (Walk.end_mem_support _)
    refine ⟨⟨a, haU⟩, ⟨b, hbU⟩, fun h ↦ hau (congrArg Subtype.val h),
      fun h ↦ hbu (congrArg Subtype.val h),
      (p.induce U (walk_support_subset_of_closed hU haU p)).reachable, fun q ↦ ?_⟩
    obtain ⟨w, hw, hwu⟩ :=
      (mem_support_map_induce q).mp (hall (q.map (Embedding.induce U).toHom))
    exact Subtype.ext hwu ▸ hw

private noncomputable def connectedComponentSumEquiv {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) :
    (G.induce U).ConnectedComponent ⊕ (G.induce Uᶜ).ConnectedComponent ≃
      G.ConnectedComponent := by
  classical
  refine Equiv.ofBijective (Sum.elim (ConnectedComponent.map (Embedding.induce U).toHom)
    (ConnectedComponent.map (Embedding.induce Uᶜ).toHom)) ⟨?_, fun C ↦ ?_⟩
  · rintro (C₁ | D₁) (C₂ | D₂) hEq
    · obtain ⟨x, hx⟩ := C₁.exists_rep; obtain ⟨y, hy⟩ := C₂.exists_rep
      rw [← hx, ← hy] at hEq ⊢
      obtain ⟨p⟩ := ConnectedComponent.exact (hEq : G.connectedComponentMk x.val = _)
      exact congrArg Sum.inl (ConnectedComponent.sound
        (p.induce U (walk_support_subset_of_closed hU x.property p)).reachable)
    · obtain ⟨x, hx⟩ := C₁.exists_rep; obtain ⟨y, hy⟩ := D₂.exists_rep
      rw [← hx, ← hy] at hEq
      obtain ⟨p⟩ := ConnectedComponent.exact (hEq : G.connectedComponentMk x.val = _)
      exact (y.property (walk_support_subset_of_closed hU x.property p y.val
          p.end_mem_support)).elim
    · obtain ⟨x, hx⟩ := D₁.exists_rep; obtain ⟨y, hy⟩ := C₂.exists_rep
      rw [← hx, ← hy] at hEq
      obtain ⟨p⟩ := ConnectedComponent.exact (hEq : G.connectedComponentMk x.val = _)
      exact (x.property (walk_support_subset_of_closed hU y.property p.reverse x.val
        p.reverse.end_mem_support)).elim
    · obtain ⟨x, hx⟩ := D₁.exists_rep; obtain ⟨y, hy⟩ := D₂.exists_rep
      rw [← hx, ← hy] at hEq ⊢
      obtain ⟨p⟩ := ConnectedComponent.exact (hEq : G.connectedComponentMk x.val = _)
      exact congrArg Sum.inr (ConnectedComponent.sound
        (p.induce Uᶜ (walk_support_subset_of_closed
            (compl_closed_of_closed hU) x.property p)).reachable)
  · obtain ⟨x, hxC⟩ := C.exists_rep
    exact if hx : x ∈ U then ⟨.inl ((G.induce U).connectedComponentMk ⟨x, hx⟩), hxC⟩
      else ⟨.inr ((G.induce Uᶜ).connectedComponentMk ⟨x, hx⟩), hxC⟩

/-- Across an adjacency-closed vertex set `U` and its complement `Uᶜ` in a finite graph, the number
of connected components is additive. -/
theorem natCard_connectedComponent_eq_add [Finite V] {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) :
    Nat.card G.ConnectedComponent =
      Nat.card (G.induce U).ConnectedComponent +
        Nat.card (G.induce Uᶜ).ConnectedComponent := by
  rw [Nat.card_congr (connectedComponentSumEquiv hU).symm, Nat.card_sum]

/-- Across an adjacency-closed vertex set `U` and its complement `Uᶜ` in a finite graph, the
cut-vertex count is additive. -/
theorem cutVertexCount_eq_add [Finite V] {G : SimpleGraph V} {U : Set V}
    (hU : ∀ ⦃x y : V⦄, x ∈ U → G.Adj x y → y ∈ U) :
    G.cutVertexCount = (G.induce U).cutVertexCount + (G.induce Uᶜ).cutVertexCount := by
  have himg : ∀ (S : Set V), (∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) →
      (G.induce S).cutVertexCount = (G.cutVertexSet ∩ S).ncard := fun S hS ↦ by
    rw [cutVertexCount_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [Set.mem_image, mem_cutVertexSet_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨(isCutVertex_induce_iff_of_closed hS u).mp hu, u.property⟩,
      fun ⟨hx, hxS⟩ ↦ ⟨⟨x, hxS⟩, (isCutVertex_induce_iff_of_closed hS ⟨x, hxS⟩).mpr hx, rfl⟩⟩
  have hdisj : Disjoint (G.cutVertexSet ∩ U) (G.cutVertexSet ∩ Uᶜ) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  rw [himg U hU, himg Uᶜ (compl_closed_of_closed hU), cutVertexCount_def,
    ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.inter_union_compl]

end ComponentCharacterization

/-! ### 3. Combined Cut-Vertex and Component Bound -/

section CutCompoBound

/-- No nonempty finite simple graph of order `1 ≤ |V| ≤ 5` satisfies `2 * √|V| ≤ G.minDegree`. -/
theorem not_two_mul_sqrt_le_minDegree_of_card_le_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 1 ≤ Fintype.card V)
    (hle : Fintype.card V ≤ 5) :
    ¬ (2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hlt_card : G.minDegree < Fintype.card V := G.minDegree_lt_card
  set n := Fintype.card V
  have hmd : (G.minDegree : ℝ) ≤ (n : ℝ) - 1 := by
    exact_mod_cast Nat.le_sub_one_of_lt hlt_card
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hpos
  have hsq : (((n : ℝ) - 1) / 2) < Real.sqrt n := by
    rw [Real.lt_sqrt (by linarith)]
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with h | h | h | h | h <;>
      { rw [h]; norm_num }
  linarith

private lemma exists_adj_in_endblock_compl_component {U : Type*} {G₁ : SimpleGraph U}
    (hconn : G₁.Connected) {B : Set U} {u : U} (hB : G₁.IsBlock B) (huB : u ∈ B)
    (huniq : ∀ v ∈ B, G₁.IsCutVertex v → v = u)
    (D : (G₁.induce (Bᶜ : Set U)).ConnectedComponent) :
    ∃ w : (Bᶜ : Set U), (G₁.induce (Bᶜ : Set U)).connectedComponentMk w = D ∧
      G₁.Adj u w.val := by
  have hconn' := connected_induce_compl_endblock_noncut hconn hB huB huniq
  obtain ⟨z, rfl⟩ := D.exists_rep
  have hzS : z.val ∈ ((B \ {u})ᶜ : Set U) := fun h ↦ z.property h.1
  have huS : u ∈ ((B \ {u})ᶜ : Set U) := fun h ↦ h.2 rfl
  obtain ⟨p₀⟩ := hconn' ⟨z.val, hzS⟩ ⟨u, huS⟩
  let p : G₁.Walk z.val u := p₀.map (Embedding.induce ((B \ {u})ᶜ : Set U)).toHom
  have hp_mem : ∀ y ∈ p.support, y ∈ ((B \ {u})ᶜ : Set U) := fun y hy ↦ by
    obtain ⟨w, _, rfl⟩ := (mem_support_map_induce p₀).mp hy
    exact w.property
  let T : Set U := {y : U | ∃ hy : y ∉ B,
    (G₁.induce (Bᶜ : Set U)).connectedComponentMk ⟨y, hy⟩ =
      (G₁.induce (Bᶜ : Set U)).connectedComponentMk z}
  obtain ⟨d, hd, ⟨hfstB, hfstC⟩, hdsnd⟩ :=
    p.exists_boundary_dart T ⟨z.property, rfl⟩ (fun ⟨huB', _⟩ ↦ huB' huB)
  have hsnd_mem : d.snd ∈ ((B \ {u})ᶜ : Set U) :=
    hp_mem d.snd (p.dart_snd_mem_support_of_mem_darts hd)
  by_cases hsndB : d.snd ∈ B
  · have hsnd_eq : d.snd = u := by_contra fun hne ↦ hsnd_mem ⟨hsndB, hne⟩
    exact ⟨⟨d.fst, hfstB⟩, hfstC, hsnd_eq ▸ d.adj.symm⟩
  · have hadj' : (G₁.induce (Bᶜ : Set U)).Adj ⟨d.fst, hfstB⟩ ⟨d.snd, hsndB⟩ := d.adj
    exact (hdsnd ⟨hsndB, (ConnectedComponent.sound hadj'.symm.reachable).trans hfstC⟩).elim

private lemma not_isCutVertex_of_other_adj_in_component {U : Type*} {G₁ : SimpleGraph U}
    (hconn : G₁.Connected) {B : Set U} {u : U} (hB : G₁.IsBlock B) (huB : u ∈ B)
    (huniq : ∀ v ∈ B, G₁.IsCutVertex v → v = u)
    {v w : (Bᶜ : Set U)} (hncut_v : ¬ (G₁.induce (Bᶜ : Set U)).IsCutVertex v)
    (hcomp : (G₁.induce (Bᶜ : Set U)).connectedComponentMk w =
      (G₁.induce (Bᶜ : Set U)).connectedComponentMk v)
    (hwv : w ≠ v) (hadj_uw : G₁.Adj u w.val) : ¬ G₁.IsCutVertex v.val := by
  classical
  have huv : u ≠ v.val := fun h ↦ v.property (h ▸ huB)
  have hto_u : ∀ z : U, z ≠ v.val → ∃ p : G₁.Walk z u, v.val ∉ p.support := fun z hzv ↦ by
    by_cases hzB : z ∈ B
    · obtain ⟨q⟩ := hB.connected ⟨z, hzB⟩ ⟨u, huB⟩
      exact ⟨q.map (Embedding.induce B).toHom,
        fun hv ↦ let ⟨y, _, hy⟩ := (mem_support_map_induce q).mp hv; v.property (hy ▸ y.property)⟩
    · let z' : (Bᶜ : Set U) := ⟨z, hzB⟩
      have hz'v : z' ≠ v := fun h ↦ hzv (congrArg Subtype.val h)
      by_cases hzc : (G₁.induce (Bᶜ : Set U)).connectedComponentMk z' =
          (G₁.induce (Bᶜ : Set U)).connectedComponentMk v
      · obtain ⟨q, hq⟩ := (ConnectedComponent.exact (hzc.trans hcomp.symm)
          ).exists_walk_notMem_support_of_not_isCutVertex hncut_v hz'v hwv
        refine ⟨(q.map (Embedding.induce (Bᶜ : Set U)).toHom).append hadj_uw.symm.toWalk,
          fun hv ↦ (Walk.mem_support_append_iff _ _).mp hv |>.elim
            (fun hv ↦ let ⟨y, hy, hyv⟩ := (mem_support_map_induce q).mp hv
              hq (Subtype.ext hyv ▸ hy))
            (fun hv ↦ (List.mem_cons.mp hv).elim (fun hyv ↦ hwv (Subtype.ext hyv.symm))
              fun hv ↦ huv (List.mem_singleton.mp hv).symm)⟩
      · obtain ⟨w', hw'c, hadj'⟩ := exists_adj_in_endblock_compl_component hconn hB huB huniq
          ((G₁.induce (Bᶜ : Set U)).connectedComponentMk z')
        obtain ⟨q⟩ := ConnectedComponent.exact hw'c.symm
        refine ⟨(q.map (Embedding.induce (Bᶜ : Set U)).toHom).append hadj'.symm.toWalk,
          fun hv ↦ (Walk.mem_support_append_iff _ _).mp hv |>.elim
            (fun hv ↦ let ⟨y, hy, hyv⟩ := (mem_support_map_induce q).mp hv
              hzc (ConnectedComponent.sound (q.takeUntil v (Subtype.ext hyv ▸ hy)).reachable))
            (fun hv ↦ (List.mem_cons.mp hv).elim
              (fun hyv ↦ hzc (hw'c.symm.trans (by rw [Subtype.ext hyv.symm])))
              fun hv ↦ huv (List.mem_singleton.mp hv).symm)⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨a, b, hav, hbv, -, hall⟩
  obtain ⟨pa, hpa⟩ := hto_u a hav; obtain ⟨pb, hpb⟩ := hto_u b hbv
  have hmem := hall (pa.append pb.reverse)
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
  exact hmem.elim hpa hpb

private lemma cutVertexCount_le_endblock_compl {U : Type*} [Finite U] {G₁ : SimpleGraph U}
    (hconn : G₁.Connected) {B : Set U} {u : U} (hB : G₁.IsBlock B) (huB : u ∈ B)
    (huniq : ∀ v ∈ B, G₁.IsCutVertex v → v = u) :
    G₁.cutVertexCount ≤ 1 + Nat.card (G₁.induce (Bᶜ : Set U)).ConnectedComponent +
      (G₁.induce (Bᶜ : Set U)).cutVertexCount := by
  classical
  let X : Set (Bᶜ : Set U) :=
    {v : (Bᶜ : Set U) | G₁.IsCutVertex v.val ∧ ¬ (G₁.induce (Bᶜ : Set U)).IsCutVertex v}
  have hinj : Function.Injective
      (fun x : X ↦ (G₁.induce (Bᶜ : Set U)).connectedComponentMk x.val) := by
    intro x₁ x₂ hEq; by_contra hne
    have hv_ne : x₁.val ≠ x₂.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨w, hwC, hadj⟩ := exists_adj_in_endblock_compl_component hconn hB huB huniq
      ((G₁.induce (Bᶜ : Set U)).connectedComponentMk x₁.val)
    exact if hwx₁ : w = x₁.val then
      not_isCutVertex_of_other_adj_in_component hconn hB huB huniq x₂.property.2 (hwC.trans hEq)
        (fun h ↦ hv_ne (hwx₁.symm.trans h)) hadj x₂.property.1
    else not_isCutVertex_of_other_adj_in_component hconn hB huB huniq x₁.property.2 hwC hwx₁ hadj
        x₁.property.1
  have hX_le : X.ncard ≤ Nat.card (G₁.induce (Bᶜ : Set U)).ConnectedComponent := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective _ hinj
  have hsub : G₁.cutVertexSet ⊆ ({u} ∪ Subtype.val '' X) ∪
      Subtype.val '' (G₁.induce (Bᶜ : Set U)).cutVertexSet := fun v hv ↦ by
    rw [mem_cutVertexSet_iff] at hv
    exact if hvB : v ∈ B then Or.inl (Or.inl (Set.mem_singleton_iff.mpr (huniq v hvB hv)))
      else if hvR : (G₁.induce (Bᶜ : Set U)).IsCutVertex ⟨v, hvB⟩ then Or.inr ⟨⟨v, hvB⟩, hvR, rfl⟩
      else Or.inl (Or.inr ⟨⟨v, hvB⟩, ⟨hv, hvR⟩, rfl⟩)
  have hcard_le : G₁.cutVertexCount ≤ 1 + X.ncard + (G₁.induce (Bᶜ : Set U)).cutVertexCount := by
    calc G₁.cutVertexCount
        ≤ (({u} ∪ Subtype.val '' X) ∪
            Subtype.val '' (G₁.induce (Bᶜ : Set U)).cutVertexSet).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({u} : Set U).ncard + (Subtype.val '' X).ncard +
            (Subtype.val '' (G₁.induce (Bᶜ : Set U)).cutVertexSet).ncard :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
      _ = 1 + X.ncard + (G₁.induce (Bᶜ : Set U)).cutVertexCount := by
          rw [Set.ncard_singleton, Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_image_of_injective _ Subtype.val_injective, cutVertexCount_def]
  omega

private lemma ncard_neighborSet_le_induce_compl_add_one {W : Type*} [Finite W]
    (H : SimpleGraph W) {L : Set W} (x : (Lᶜ : Set W))
    (hinter : (H.neighborSet x.val ∩ L).Subsingleton) :
    (H.neighborSet x.val).ncard ≤ ((H.induce Lᶜ).neighborSet x).ncard + 1 := by
  classical
  have hsub : H.neighborSet x.val ⊆
      Subtype.val '' (H.induce Lᶜ).neighborSet x ∪ (H.neighborSet x.val ∩ L) := fun y hy ↦
    if hyL : y ∈ L then Or.inr ⟨hy, hyL⟩ else Or.inl ⟨⟨y, hyL⟩, hy, rfl⟩
  have hle1 : (H.neighborSet x.val ∩ L).ncard ≤ 1 := by
    rcases (H.neighborSet x.val ∩ L).eq_empty_or_nonempty with hemp | ⟨z, hz⟩
    · rw [hemp, Set.ncard_empty]; omega
    · rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hz, fun y hy ↦ hinter hy hz⟩, Set.ncard_singleton]
  calc (H.neighborSet x.val).ncard
      ≤ (Subtype.val '' (H.induce Lᶜ).neighborSet x).ncard + (H.neighborSet x.val ∩ L).ncard :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    _ ≤ ((H.induce Lᶜ).neighborSet x).ncard + 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; omega

private lemma two_mul_sqrt_lt_sub_two {n n' : ℕ} (hn6 : 6 ≤ n)
    (hn' : (n' : ℝ) ≤ (n : ℝ) - 2 * Real.sqrt n - 1) :
    2 * Real.sqrt n' < 2 * Real.sqrt n - 2 := by
  have hsqrt_gt : 2 < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]; have : (6 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn6; linarith
  have hsq_n : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsq_n' : Real.sqrt n' ^ 2 = n' := Real.sq_sqrt (Nat.cast_nonneg n')
  have hdiff : (2 * Real.sqrt n') ^ 2 < (2 * Real.sqrt n - 2) ^ 2 := by nlinarith
  have hpos1 : 0 ≤ 2 * Real.sqrt n' := by positivity
  nlinarith

private lemma card_connectedComponent_mul_minDegree_add_one_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    Nat.card H.ConnectedComponent * (H.minDegree + 1) ≤ Fintype.card W := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcomp : ∀ C : H.ConnectedComponent, H.minDegree + 1 ≤ C.supp.ncard := fun C ↦ by
    obtain ⟨v, hv⟩ := C.exists_rep
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr hv
    have hsub : insert v (H.neighborSet v) ⊆ C.supp := by
      rintro y (rfl | hy); exacts [hvC, C.mem_supp_of_adj_mem_supp hvC hy]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem H.notMem_neighborSet_self (Set.toFinite _),
      H.ncard_neighborSet v] at hle
    have := H.minDegree_le_degree v; omega
  calc Nat.card H.ConnectedComponent * (H.minDegree + 1)
      = ∑ _C : H.ConnectedComponent, (H.minDegree + 1) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    _ ≤ ∑ C : H.ConnectedComponent, C.supp.ncard := Finset.sum_le_sum fun C _ ↦ hcomp C
    _ = Fintype.card W := H.sum_connectedComponent_ncard_supp.trans Nat.card_eq_fintype_card

private lemma exists_endblock_deletion_step {W : Type u} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {n : ℕ} (hn : Fintype.card W = n) (hn6 : 6 ≤ n)
    (hdegH : 2 * Real.sqrt n ≤ (H.minDegree : ℝ)) {v₀ : W} (hv₀ : H.IsCutVertex v₀) :
    ∃ L : Set W, (Lᶜ : Set W).Nonempty ∧
      (Lᶜ.ncard : ℝ) ≤ (n : ℝ) - 2 * Real.sqrt n - 1 ∧
      (∀ x : (Lᶜ : Set W), (H.neighborSet x.val ∩ L).Subsingleton) ∧
      H.cutVertexCount + Nat.card H.ConnectedComponent ≤
        (H.induce Lᶜ).cutVertexCount + Nat.card (H.induce Lᶜ).ConnectedComponent + 2 := by
  let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀
  let U : Set W := C₀.supp
  have hU_closed : ∀ ⦃x y : W⦄, x ∈ U → H.Adj x y → y ∈ U :=
    fun _ _ hx hadj ↦ C₀.mem_supp_of_adj_mem_supp hx hadj
  let G₁ : SimpleGraph U := H.induce U
  have hG₁_conn : G₁.Connected := C₀.connected_toSimpleGraph
  have hv₀U : v₀ ∈ U := ConnectedComponent.connectedComponentMk_mem
  have hv₀_G₁ : G₁.IsCutVertex ⟨v₀, hv₀U⟩ :=
    (isCutVertex_induce_iff_of_closed hU_closed ⟨v₀, hv₀U⟩).mpr hv₀
  obtain ⟨B, -, -, hB, -, ⟨u, ⟨huB, hu_cut⟩, huniq'⟩, -⟩ :=
    exists_two_endblocks_of_exists_isCutVertex hG₁_conn ⟨⟨v₀, hv₀U⟩, hv₀_G₁⟩
  have huniq : ∀ v ∈ B, G₁.IsCutVertex v → v = u := fun v hvB hvc ↦ huniq' v ⟨hvB, hvc⟩
  let L : Set W := Subtype.val '' B
  have hLU : L ⊆ U := by rintro _ ⟨w, _, rfl⟩; exact w.property
  have hnoncut_nbr : ∀ w ∈ B, w ≠ u → H.neighborSet w.val ⊆ L := fun w hwB hwu y hy ↦ by
    have hyU : y ∈ U := hU_closed w.property hy
    exact ⟨⟨y, hyU⟩, forall_adj_mem_isBlock_of_not_isCutVertex hB hwB
      (fun hc ↦ hwu (huniq w hwB hc)) hy, rfl⟩
  obtain ⟨u', hu'B, hadj_uu'⟩ := hB.exists_adj_of_not_isIsolated_mem hu_cut.not_isIsolated huB
  have hL_card : 2 * Real.sqrt n + 1 ≤ (L.ncard : ℝ) := by
    have hsub : insert u'.val (H.neighborSet u'.val) ⊆ L :=
      Set.insert_subset ⟨u', hu'B, rfl⟩ (hnoncut_nbr u' hu'B hadj_uu'.ne')
    have hcard : (insert u'.val (H.neighborSet u'.val)).ncard = H.degree u'.val + 1 := by
      rw [Set.ncard_insert_of_notMem H.notMem_neighborSet_self (Set.toFinite _),
        H.ncard_neighborSet]
    have hle : H.degree u'.val + 1 ≤ L.ncard :=
      hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have hmin : (H.minDegree : ℝ) ≤ (H.degree u'.val : ℝ) :=
      Nat.cast_le.mpr (H.minDegree_le_degree u'.val)
    have hle_r : (H.degree u'.val : ℝ) + 1 ≤ (L.ncard : ℝ) := by exact_mod_cast hle
    linarith
  have hR_ne : (Bᶜ : Set U).Nonempty := by
    by_contra hemp
    have huniv : B = Set.univ := Set.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ hemp ⟨x, hx⟩
    subst huniv
    exact hB.not_isCutVertex ⟨u, Set.mem_univ u⟩
      (G₁.induceUnivIso.symm.isCutVertex_iff (v := u) |>.mpr hu_cut)
  obtain ⟨w₀, hw₀B⟩ := hR_ne
  have hw₀L : w₀.val ∈ Lᶜ := fun ⟨z, hzB, hzw⟩ ↦ hw₀B (Subtype.ext hzw ▸ hzB)
  have hn_sum : Lᶜ.ncard + L.ncard = n := by
    rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
      Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card, hn]
  have hn'_real : (Lᶜ.ncard : ℝ) ≤ (n : ℝ) - 2 * Real.sqrt n - 1 := by
    have : (Lᶜ.ncard : ℝ) + (L.ncard : ℝ) = (n : ℝ) := by exact_mod_cast hn_sum
    have : (6 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn6
    linarith
  have hinter : ∀ x : (Lᶜ : Set W), (H.neighborSet x.val ∩ L).Subsingleton := by
    rintro x _ ⟨hy₁x, w₁, hw₁B, rfl⟩ _ ⟨hy₂x, w₂, hw₂B, rfl⟩
    have hw₁u : w₁ = u := by_contra fun hne1 ↦ x.property (hnoncut_nbr w₁ hw₁B hne1 hy₁x.symm)
    have hw₂u : w₂ = u := by_contra fun hne2 ↦ x.property (hnoncut_nbr w₂ hw₂B hne2 hy₂x.symm)
    rw [hw₁u, hw₂u]
  let U' : Set (Lᶜ : Set W) := {x : (Lᶜ : Set W) | x.val ∈ U}
  have hU'_closed : ∀ ⦃x y : (Lᶜ : Set W)⦄, x ∈ U' → (H.induce Lᶜ).Adj x y → y ∈ U' :=
    fun _ _ hx hadj ↦ hU_closed hx hadj
  let iso₁ : (H.induce Lᶜ).induce U' ≃g G₁.induce (Bᶜ : Set U) :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, fun hB' ↦ x.val.property ⟨⟨x.val.val,
        x.property⟩, hB', rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.val.val, fun ⟨z, hzB, hzy⟩ ↦
        y.property ((Subtype.ext hzy : z = y.val) ▸ hzB)⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let iso₂ : (H.induce Lᶜ).induce U'ᶜ ≃g H.induce Uᶜ :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, fun hyL ↦ y.property (hLU hyL)⟩, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hcut_H := cutVertexCount_eq_add (G := H) hU_closed
  have hcomp_H := natCard_connectedComponent_eq_add (G := H) hU_closed
  have hcomp_G₁ : Nat.card G₁.ConnectedComponent = 1 :=
    card_connectedComponent_eq_one_iff.mpr hG₁_conn
  have hcut_HL := cutVertexCount_eq_add (G := H.induce Lᶜ) hU'_closed
  have hcomp_HL := natCard_connectedComponent_eq_add (G := H.induce Lᶜ) hU'_closed
  rw [iso₁.cutVertexCount_eq, iso₂.cutVertexCount_eq] at hcut_HL
  rw [Nat.card_congr iso₁.connectedComponentEquiv,
    Nat.card_congr iso₂.connectedComponentEquiv] at hcomp_HL
  have hG₁_bd := cutVertexCount_le_endblock_compl hG₁_conn hB huB huniq
  refine ⟨L, ⟨w₀.val, hw₀L⟩, hn'_real, hinter, ?_⟩
  have hG₁_eq : (H.induce U).cutVertexCount = G₁.cutVertexCount := rfl
  have hG₁_c : Nat.card (H.induce U).ConnectedComponent = Nat.card G₁.ConnectedComponent := rfl
  omega

/-- **Combined Cut-Vertex and Component Bound**: if a finite simple graph `G` has minimum degree at
least `2 * √|V|`, then `G.cutVertexCount + Nat.card G.ConnectedComponent - 1 ≤ 2 * √|V|`. -/
theorem cutVertexCount_add_card_connectedComponent_sub_one_le {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    (G.cutVertexCount : ℝ) + (Nat.card G.ConnectedComponent : ℝ) - 1 ≤
      2 * Real.sqrt (Fintype.card V) := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → 2 * Real.sqrt n ≤ (H.minDegree : ℝ) →
      (H.cutVertexCount : ℝ) + (Nat.card H.ConnectedComponent : ℝ) - 1 ≤ 2 * Real.sqrt n from
    hmain (Fintype.card V) G rfl hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn hdegH
    classical
    rcases eq_or_ne n 0 with rfl | hn0
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      simp
    · by_cases hn5 : n ≤ 5
      · exact (not_two_mul_sqrt_le_minDegree_of_card_le_five H (by omega)
          (hn ▸ hn5) (hn ▸ hdegH)).elim
      · have hn6 : 6 ≤ n := by omega
        by_cases hcut0 : H.cutVertexCount = 0
        · have hmul : (Nat.card H.ConnectedComponent : ℝ) * (2 * Real.sqrt n) ≤
              (2 * Real.sqrt n) * (2 * Real.sqrt n) := by
            have hnat := hn ▸ card_connectedComponent_mul_minDegree_add_one_le H
            have hreal : (Nat.card H.ConnectedComponent : ℝ) * ((H.minDegree : ℝ) + 1) ≤ n := by
              exact_mod_cast hnat
            have hsq : (2 * Real.sqrt n) * (2 * Real.sqrt n) = 4 * (n : ℝ) := by
              have := Real.sq_sqrt (Nat.cast_nonneg n); nlinarith
            have : (0 : ℝ) ≤ Nat.card H.ConnectedComponent := Nat.cast_nonneg _
            nlinarith
          have hpos_s : 0 < 2 * Real.sqrt n := by
            have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            positivity
          have hcomp_le := le_of_mul_le_mul_right hmul hpos_s
          rw [hcut0, Nat.cast_zero]; linarith
        · have hex_cut : ∃ v₀ : W, H.IsCutVertex v₀ := by
            by_contra hno
            push Not at hno
            have hemp : H.cutVertexSet = ∅ := Set.eq_empty_of_forall_notMem hno
            exact hcut0 (by rw [cutVertexCount_def, hemp, Set.ncard_empty])
          obtain ⟨v₀, hv₀⟩ := hex_cut
          obtain ⟨L, hLne, hn'_real, hinter, hnat_comb⟩ :=
            exists_endblock_deletion_step H hn hn6 hdegH hv₀
          have : Nonempty (Lᶜ : Set W) := hLne.to_subtype
          let n' : ℕ := Fintype.card (Lᶜ : Set W)
          have hn'_eq : n' = Lᶜ.ncard := by
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [← hn'_eq] at hn'_real
          have hn'_lt : n' < n := by
            have : (n' : ℝ) < (n : ℝ) := by
              have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n; linarith
            exact_mod_cast this
          have hsqrt_step : 2 * Real.sqrt n' < 2 * Real.sqrt n - 2 :=
            two_mul_sqrt_lt_sub_two hn6 hn'_real
          have hmd_pos : 1 ≤ H.minDegree := by
            have : (1 : ℝ) ≤ (H.minDegree : ℝ) := by
              have : 0 ≤ Real.sqrt n' := Real.sqrt_nonneg n'; linarith
            exact_mod_cast this
          have hdeg_compl : 2 * Real.sqrt n' ≤ ((H.induce Lᶜ).minDegree : ℝ) := by
            have hmin_le : H.minDegree - 1 ≤ (H.induce Lᶜ).minDegree := by
              refine (H.induce Lᶜ).le_minDegree_of_forall_le_degree (H.minDegree - 1) fun x ↦ ?_
              have hdx := ncard_neighborSet_le_induce_compl_add_one H x (hinter x)
              rw [H.ncard_neighborSet, (H.induce Lᶜ).ncard_neighborSet] at hdx
              have hmx := H.minDegree_le_degree x.val
              omega
            have hcast : ((H.minDegree - 1 : ℕ) : ℝ) ≤ ((H.induce Lᶜ).minDegree : ℝ) :=
              Nat.cast_le.mpr hmin_le
            rw [Nat.cast_sub hmd_pos, Nat.cast_one] at hcast
            linarith
          have hih := ih n' hn'_lt (H.induce Lᶜ) rfl hdeg_compl
          have hreal_comb : (H.cutVertexCount : ℝ) + (Nat.card H.ConnectedComponent : ℝ) ≤
              ((H.induce Lᶜ).cutVertexCount : ℝ) +
                (Nat.card (H.induce Lᶜ).ConnectedComponent : ℝ) + 2 := by
            exact_mod_cast hnat_comb
          linarith

/-- `Fintype.card` corollary of
`SimpleGraph.cutVertexCount_add_card_connectedComponent_sub_one_le`. -/
theorem cutVertexCount_add_fintypeCard_connectedComponent_sub_one_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hdeg : 2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    (G.cutVertexCount : ℝ) + (Fintype.card G.ConnectedComponent : ℝ) - 1 ≤
      2 * Real.sqrt (Fintype.card V) := by
  simpa only [Nat.card_eq_fintype_card] using
    cutVertexCount_add_card_connectedComponent_sub_one_le G hdeg

/-- Every finite connected simple graph `G` with minimum degree at least `2 * √|V|` has at most
`2 * √|V|` cut vertices. -/
theorem cutVertexCount_le_two_mul_sqrt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : 2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)) :
    (G.cutVertexCount : ℝ) ≤ 2 * Real.sqrt (Fintype.card V) := by
  have h := cutVertexCount_add_card_connectedComponent_sub_one_le G hdeg
  rw [card_connectedComponent_eq_one_iff.mpr hconn, Nat.cast_one] at h
  linarith

end CutCompoBound

/-! ### 4. Connected Deletion of Prescribed Neighbors -/

section ConnectedNeighborSelection

/-- **Connected Deletion of Prescribed Neighbors**: if `G` is a finite connected simple graph,
`u ∉ Y`, and `2 * √|V| + m + Y.ncard ≤ G.minDegree`, then `G.neighborSet u \ Y` contains an
`m`-element subset `X` whose deletion leaves `G.induce Xᶜ` connected. -/
theorem exists_subset_neighborSet_sdiff_ncard_connected {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (m : ℕ) (hconn : G.Connected) (u : V)
    (Y : Set V) (huY : u ∉ Y)
    (hdeg : 2 * Real.sqrt (Fintype.card V) + (m : ℝ) + (Y.ncard : ℝ) ≤ (G.minDegree : ℝ)) :
    ∃ X : Set V, X ⊆ G.neighborSet u \ Y ∧ X.ncard = m ∧ (G.induce Xᶜ).Connected := by
  induction m generalizing V with
  | zero =>
    refine ⟨∅, Set.empty_subset _, Set.ncard_empty V, ?_⟩
    rw [Set.compl_empty]
    exact G.induceUnivIso.connected_iff.mpr hconn
  | succ k ih =>
    classical
    have hdeg0 : 2 * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ) := by
      have : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Y.ncard := Nat.cast_nonneg _
      linarith
    have hcut_le : (G.cutVertexCount : ℝ) ≤ 2 * Real.sqrt (Fintype.card V) :=
      cutVertexCount_le_two_mul_sqrt hconn hdeg0
    have hsdiff_gt : G.cutVertexCount < (G.neighborSet u \ Y).ncard := by
      have hmin_u : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) :=
        Nat.cast_le.mpr (G.minDegree_le_degree u)
      have hcov : G.degree u ≤ (G.neighborSet u \ Y).ncard + Y.ncard := by
        rw [← G.ncard_neighborSet u]
        exact (Set.ncard_le_ncard (Set.subset_sdiff_union (G.neighborSet u) Y)
          (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have hcov_r : (G.degree u : ℝ) ≤ ((G.neighborSet u \ Y).ncard : ℝ) + (Y.ncard : ℝ) := by
        exact_mod_cast hcov
      have hlt_r : (G.cutVertexCount : ℝ) < ((G.neighborSet u \ Y).ncard : ℝ) := by
        push_cast at hdeg; linarith
      exact_mod_cast hlt_r
    have hnot_sub : ¬ (G.neighborSet u \ Y ⊆ G.cutVertexSet) := fun hsub ↦
      hsdiff_gt.not_ge (Set.ncard_le_ncard hsub (Set.toFinite _))
    obtain ⟨v, ⟨huv, hvY⟩, hncut_v⟩ := Set.not_subset.mp hnot_sub
    rw [mem_cutVertexSet_iff] at hncut_v
    have hu_ne_v : u ≠ v := huv.ne
    let S : Set V := {v}ᶜ
    let G' : SimpleGraph S := G.induce S
    let u' : S := ⟨u, hu_ne_v⟩
    let Y' : Set S := Subtype.val ⁻¹' Y
    have hconn' : G'.Connected :=
      connected_induce_compl_singleton_of_not_isCutVertex hconn ⟨u, hu_ne_v⟩ hncut_v
    have : Nonempty S := hconn'.nonempty
    have hsqrt_le : Real.sqrt (Fintype.card S) ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective))
    have hY'_le : (Y'.ncard : ℝ) ≤ (Y.ncard : ℝ) := by
      refine Nat.cast_le.mpr ?_
      rw [← Set.ncard_image_of_injective Y' Subtype.val_injective]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)
    have hmd_pos : 1 ≤ G.minDegree := by
      have : (1 : ℝ) ≤ (G.minDegree : ℝ) := by
        have : (0 : ℝ) ≤ Real.sqrt (Fintype.card V) := Real.sqrt_nonneg _
        have : (0 : ℝ) ≤ Y.ncard := Nat.cast_nonneg _
        push_cast at hdeg; linarith
      exact_mod_cast this
    have hmin_G' : ((G.minDegree : ℝ) - 1) ≤ (G'.minDegree : ℝ) := by
      have hle_nat : G.minDegree - 1 ≤ G'.minDegree := by
        refine G'.le_minDegree_of_forall_le_degree (G.minDegree - 1) fun x ↦ ?_
        have hinter : (G.neighborSet x.val ∩ {v}).Subsingleton :=
          Set.subsingleton_singleton.anti Set.inter_subset_right
        have hdx := ncard_neighborSet_le_induce_compl_add_one G x hinter
        rw [G.ncard_neighborSet, G'.ncard_neighborSet] at hdx
        have hmx := G.minDegree_le_degree x.val
        omega
      have hcast : ((G.minDegree - 1 : ℕ) : ℝ) ≤ (G'.minDegree : ℝ) := Nat.cast_le.mpr hle_nat
      rwa [Nat.cast_sub hmd_pos, Nat.cast_one] at hcast
    have hdeg' : 2 * Real.sqrt (Fintype.card S) + (k : ℝ) + (Y'.ncard : ℝ) ≤
        (G'.minDegree : ℝ) := by push_cast at hdeg; linarith
    obtain ⟨X', hX'_sub, hX'_card, hX'_conn⟩ := ih hconn' u' Y' huY hdeg'
    let X : Set V := insert v (Subtype.val '' X')
    have hv_notMem : v ∉ Subtype.val '' X' := fun ⟨w, _, hwv⟩ ↦ w.property hwv
    have himg_compl : Subtype.val '' (X'ᶜ : Set S) = Xᶜ := by
      ext z
      simp only [Set.mem_image, Set.mem_compl_iff, X, Set.mem_insert_iff, not_or]
      refine ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨hwz ▸ w.property, fun ⟨y, hyX', hyz⟩ ↦
        hw ((Subtype.ext (hyz.trans hwz.symm) : y = w) ▸ hyX')⟩,
        fun ⟨hzv, hzX'⟩ ↦ ⟨⟨z, hzv⟩, fun h ↦ hzX' ⟨⟨z, hzv⟩, h, rfl⟩, rfl⟩⟩
    refine ⟨X, ?_, ?_, ?_⟩
    · rintro z (rfl | ⟨w, hwX', rfl⟩)
      · exact ⟨huv, hvY⟩
      · exact ⟨(hX'_sub hwX').1, (hX'_sub hwX').2⟩
    · rw [Set.ncard_insert_of_notMem hv_notMem (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective, hX'_card]
    · rw [← himg_compl]
      exact (isoInduceImage G S X'ᶜ).connected_iff.mp hX'_conn

end ConnectedNeighborSelection

/-! ### 5. Non-Vacuity and Positive-Cut-Vertex Witnesses -/

section Witnesses

/-- At the minimal non-vacuous order `n = 6`, `⊤ : SimpleGraph (Fin 6)` satisfies
`2 * √|Fin 6| ≤ minDegree`. -/
theorem two_mul_sqrt_card_le_minDegree_top_fin_six :
    2 * Real.sqrt (Fintype.card (Fin 6)) ≤ ((⊤ : SimpleGraph (Fin 6)).minDegree : ℝ) := by
  rw [minDegree_top, Fintype.card_fin]; push_cast
  have h : Real.sqrt 6 ≤ (5 : ℝ) / 2 := by rw [Real.sqrt_le_left (by positivity)]; norm_num
  linarith

/-- `⊤ : SimpleGraph (Fin 6)` has `0` cut vertices. -/
theorem cutVertexCount_top_fin_six :
    (⊤ : SimpleGraph (Fin 6)).cutVertexCount = 0 := by
  have hemp : (⊤ : SimpleGraph (Fin 6)).cutVertexSet = ∅ :=
    Set.eq_empty_of_forall_notMem fun v ↦ not_isCutVertex_completeGraph v
  rw [cutVertexCount_def, hemp, Set.ncard_empty]

/-- Wedge of two `10`-cliques `{0, …, 9}` and `{9, …, 18}` in `Fin 19` meeting at the single shared
vertex `9`, providing a non-complete graph with a genuine cut vertex satisfying
`2 * √|V| ≤ minDegree`. -/
def cliqueWedgeGraph : SimpleGraph (Fin 19) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 9 ∧ v.val ≤ 9) ∨ (9 ≤ u.val ∧ 9 ≤ v.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `SimpleGraph.cliqueWedgeGraph`. -/
instance instDecidableRelCliqueWedgeGraphAdj : DecidableRel cliqueWedgeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 9 ∧ v.val ≤ 9) ∨ (9 ≤ u.val ∧ 9 ≤ v.val))))

/-- `SimpleGraph.cliqueWedgeGraph` on `Fin 19` satisfies `2 * √|Fin 19| ≤ minDegree` (`2√19 ≤ 9`
since `76 ≤ 81`). -/
theorem two_mul_sqrt_card_le_minDegree_cliqueWedgeGraph :
    2 * Real.sqrt (Fintype.card (Fin 19)) ≤ (cliqueWedgeGraph.minDegree : ℝ) := by
  have hmin : 9 ≤ cliqueWedgeGraph.minDegree :=
    cliqueWedgeGraph.le_minDegree_of_forall_le_degree 9 fun u ↦ by fin_cases u <;> decide
  have hmin_r : (9 : ℝ) ≤ (cliqueWedgeGraph.minDegree : ℝ) := Nat.cast_le.mpr hmin
  rw [Fintype.card_fin]; push_cast
  have hle : Real.sqrt 19 ≤ (9 : ℝ) / 2 := by rw [Real.sqrt_le_left (by positivity)]; norm_num
  linarith

private lemma walk_cliqueWedge_mem_nine :
    ∀ {a b : Fin 19}, a.val ≤ 9 → 9 ≤ b.val → ∀ (p : cliqueWedgeGraph.Walk a b),
      (⟨9, by omega⟩ : Fin 19) ∈ p.support
  | a, _, ha, hb, .nil => by
    have : a = ⟨9, by omega⟩ := Fin.ext (by dsimp; omega); simp [this]
  | a, _, ha, hb, .cons (v := w) hadj q => by
    by_cases ha9 : a = ⟨9, by omega⟩
    · simp [ha9]
    · have ha_ne : a.val ≠ 9 := fun h ↦ ha9 (Fin.ext h)
      have hw_le : w.val ≤ 9 := hadj.2.elim And.right fun ⟨hge, _⟩ ↦ by omega
      exact List.mem_cons_of_mem _ (walk_cliqueWedge_mem_nine hw_le hb q)

/-- `SimpleGraph.cliqueWedgeGraph` has `cutVertexCount = 1`, with unique cut vertex `9`. -/
theorem cutVertexCount_cliqueWedgeGraph :
    cliqueWedgeGraph.cutVertexCount = 1 := by
  let c₉ : Fin 19 := ⟨9, by omega⟩
  have hset : cliqueWedgeGraph.cutVertexSet = {c₉} := by
    ext v; simp only [mem_cutVertexSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ by_contra fun hne ↦ ?_, ?_⟩
    · have hto : ∀ z : Fin 19, z ≠ v → ∃ p : cliqueWedgeGraph.Walk z c₉, v ∉ p.support :=
        fun z hzv ↦ by
          by_cases hzc : z = c₉
          · subst hzc; exact ⟨.nil, fun hm ↦ hne (List.mem_singleton.mp hm)⟩
          · have hadj : cliqueWedgeGraph.Adj z c₉ :=
              ⟨hzc, if hz9 : z.val ≤ 9 then Or.inl ⟨hz9, le_rfl⟩ else Or.inr ⟨by omega, le_rfl⟩⟩
            exact ⟨hadj.toWalk, fun hm ↦
              (List.mem_cons.mp hm).elim (Ne.symm hzv) fun h2 ↦ hne (List.mem_singleton.mp h2)⟩
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
      obtain ⟨x, y, hxv, hyv, -, hall⟩ := hv
      obtain ⟨px, hpx⟩ := hto x hxv; obtain ⟨py, hpy⟩ := hto y hyv
      have hm := hall (px.append py.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
      exact hm.elim hpx hpy
    · rintro rfl; rw [isCutVertex_iff_exists_forall_walk_mem_support]
      have hx9 : cliqueWedgeGraph.Adj ⟨0, by omega⟩ c₉ := ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
      have h9y : cliqueWedgeGraph.Adj c₉ ⟨18, by omega⟩ :=
        ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
      exact ⟨⟨0, by omega⟩, ⟨18, by omega⟩, by decide, by decide, hx9.reachable.trans h9y.reachable,
        fun p ↦ walk_cliqueWedge_mem_nine (by decide) (by decide) p⟩
  rw [cutVertexCount_def, hset, Set.ncard_singleton]

/-- Joint non-vacuity witness for `SimpleGraph.exists_subset_neighborSet_sdiff_ncard_connected`:
`⊤ : SimpleGraph (Fin 9)` with `m = 1`, `u = 0`, and `Y = {1}` satisfies all hypotheses and yields
a `1`-element neighbor subset outside `{1}` whose deletion leaves the graph connected. -/
theorem exists_subset_neighborSet_sdiff_ncard_connected_top_fin_nine :
    ∃ X : Set (Fin 9), X ⊆ (⊤ : SimpleGraph (Fin 9)).neighborSet 0 \ {1} ∧
      X.ncard = 1 ∧ ((⊤ : SimpleGraph (Fin 9)).induce Xᶜ).Connected := by
  refine exists_subset_neighborSet_sdiff_ncard_connected 1 connected_top 0 {1} (by decide) ?_
  rw [minDegree_top, Fintype.card_fin, Set.ncard_singleton]
  have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast; linarith

end Witnesses

end SimpleGraph

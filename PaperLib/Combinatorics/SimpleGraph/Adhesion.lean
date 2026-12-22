module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Degree

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex Adhesion, Neighborhood Component Counts, and Deletion Connectivity

This module develops vertex adhesion `SimpleGraph.vertexAdhesion` and neighborhood component
counts `SimpleGraph.neighborComponentCount` for simple graphs, relating vertex deletion component
accounting to cut vertices, the block--cut incidence graph, local neighborhood independence, and
simultaneous deletion connectivity:

1. **Vertex adhesion (`SimpleGraph.vertexAdhesion`)**:
   Defined unconditionally on any `G : SimpleGraph V` and `v : V` as
   `Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent + 1 - Nat.card G.ConnectedComponent`.
   Adding `1` before subtracting `Nat.card G.ConnectedComponent` avoids `ℕ`-truncation artifacts on
   isolated vertices (where deleting `v` lowers the component count by `1`), yielding the exact
   integer formula `(G.vertexAdhesion v : ℤ) = c(G - v) - c(G) + 1` on finite graphs via the
   fiber decomposition `c(G - v) + 1 = c(G) + Nat.card {D // D.map ι = mk v}`. Includes
   isomorphism invariance, connected and subsingleton formulas, and evaluations on `⊥` and `⊤`.
2. **Isolated vertices, cut vertices, and block--cut degree**:
   On finite graphs, `G.vertexAdhesion v = 0 ↔ G.IsIsolated v`,
   `1 ≤ G.vertexAdhesion v ↔ ¬G.IsIsolated v`, `2 ≤ G.vertexAdhesion v ↔ G.IsCutVertex v`,
   `G.vertexAdhesion v = 1 ↔ ¬G.IsIsolated v ∧ ¬G.IsCutVertex v`, and for every cut vertex `v`,
   `G.vertexAdhesion v` equals the degree of `v` in `G.blockCutGraph`.
3. **Neighborhood component count and the inequality chain**:
   Defines `SimpleGraph.neighborComponentCount G v` as
   `Nat.card (G.induce (G.neighborSet v)).ConnectedComponent` and proves on finite graphs the full
   chain
   `G.vertexAdhesion v ≤ G.neighborComponentCount v`,
   `G.neighborComponentCount v ≤ (G.induce (G.neighborSet v)).indepNum`, and
   `(G.induce (G.neighborSet v)).indepNum ≤ (G.neighborSet v).ncard = G.degree v`.
4. **Single-vertex and simultaneous deletion connectivity**:
   Deleting a single non-cut vertex (or finite vertex with adhesion `≤ 1` or neighborhood
   component count `≤ 1`) preserves preconnectedness. Deleting an arbitrary set `V \ S`
   simultaneously preserves preconnectedness whenever every deleted vertex has a clique
   neighborhood (equivalently on finite graphs, `(G.induce (G.neighborSet v)).indepNum ≤ 1`,
   covering `G.degree v ≤ 1`), whereas `G.vertexAdhesion v ≤ 1` outside `S` is insufficient.
5. **Benchmarks and gap witnesses**:
   Exact computations on stars `starGraph 0 : SimpleGraph (Fin (n + 1))` (with equality at `n`),
   `pathGraph 3`, `⊤ : SimpleGraph (Fin 3)`, `⊥ : SimpleGraph (Fin 2)`, `cycleGraph 4`
   (witnessing `vertexAdhesion < neighborComponentCount` and simultaneous-deletion failure for
   non-cut vertices), and the 4-vertex diamond (witnessing `neighborComponentCount < indepNum <
   degree`).

## Main declarations

* `SimpleGraph.vertexAdhesion`, `SimpleGraph.vertexAdhesion_def`,
  `SimpleGraph.Iso.vertexAdhesion_eq`, `SimpleGraph.Connected.vertexAdhesion_eq`,
  `SimpleGraph.vertexAdhesion_of_subsingleton`,
  `SimpleGraph.natCard_connectedComponent_induce_compl_singleton_add_one`,
  `SimpleGraph.natCard_connectedComponent_le_natCard_induce_compl_add_one`,
  `SimpleGraph.vertexAdhesion_eq_natCard_fiber`, `SimpleGraph.intCast_vertexAdhesion`,
  `SimpleGraph.vertexAdhesion_top_of_nontrivial`, `SimpleGraph.vertexAdhesion_top`,
  `SimpleGraph.vertexAdhesion_bot`
* `SimpleGraph.vertexAdhesion_eq_zero_iff_isIsolated`,
  `SimpleGraph.vertexAdhesion_eq_zero_iff_neighborSet_eq_empty`,
  `SimpleGraph.one_le_vertexAdhesion_iff_not_isIsolated`,
  `SimpleGraph.vertexAdhesion_pos_iff_not_isIsolated`,
  `SimpleGraph.vertexAdhesion_eq_ncard_neighborSet_blockCutGraph_of_isCutVertex`,
  `SimpleGraph.vertexAdhesion_eq_degree_blockCutGraph_of_isCutVertex`,
  `SimpleGraph.two_le_vertexAdhesion_iff_isCutVertex`,
  `SimpleGraph.vertexAdhesion_le_one_iff_not_isCutVertex`, `SimpleGraph.vertexAdhesion_eq_one_iff`,
  `SimpleGraph.isCutVertex_iff_natCard_connectedComponent_lt`
* `SimpleGraph.neighborComponentCount`, `SimpleGraph.neighborComponentCount_def`,
  `SimpleGraph.Iso.neighborComponentCount_eq`, `SimpleGraph.neighborComponentCount_of_isIsolated`,
  `SimpleGraph.neighborComponentCount_eq_zero_iff`, `SimpleGraph.neighborComponentCount_bot`,
  `SimpleGraph.neighborComponentCount_top_of_nontrivial`, `SimpleGraph.neighborComponentCount_top`,
  `SimpleGraph.vertexAdhesion_le_neighborComponentCount`,
  `SimpleGraph.natCard_connectedComponent_le_indepNum`,
  `SimpleGraph.neighborComponentCount_le_indepNum_induce_neighborSet`,
  `SimpleGraph.indepNum_induce_neighborSet_le_ncard`,
  `SimpleGraph.indepNum_induce_neighborSet_le_degree`,
  `SimpleGraph.vertexAdhesion_le_indepNum_induce_neighborSet`,
  `SimpleGraph.vertexAdhesion_le_ncard_neighborSet`, `SimpleGraph.vertexAdhesion_le_degree`,
  `SimpleGraph.neighborComponentCount_le_ncard_neighborSet`,
  `SimpleGraph.neighborComponentCount_le_degree`
* `SimpleGraph.indepNum_le_one_iff_eq_top`,
  `SimpleGraph.indepNum_induce_neighborSet_le_one_iff_isClique`,
  `SimpleGraph.Preconnected.induce_compl_singleton_of_not_isCutVertex`,
  `SimpleGraph.Preconnected.induce_compl_singleton_of_vertexAdhesion_le_one`,
  `SimpleGraph.Preconnected.induce_compl_singleton_of_neighborComponentCount_le_one`,
  `SimpleGraph.Preconnected.induce_of_forall_isClique_neighborSet`,
  `SimpleGraph.Connected.induce_of_forall_isClique_neighborSet`,
  `SimpleGraph.Preconnected.induce_of_forall_indepNum_neighborSet_le_one`,
  `SimpleGraph.Connected.induce_of_forall_indepNum_neighborSet_le_one`,
  `SimpleGraph.Preconnected.induce_of_forall_ncard_neighborSet_le_one`,
  `SimpleGraph.Preconnected.induce_of_forall_degree_le_one`
* `SimpleGraph.starGraph_vertexAdhesion_center`,
  `SimpleGraph.starGraph_neighborComponentCount_center`,
  `SimpleGraph.starGraph_indepNum_neighborSet_center`,
  `SimpleGraph.isCutVertex_starGraph_center_iff`, `SimpleGraph.starGraph_four_witness`,
  `SimpleGraph.pathGraph_three_center_witness`, `SimpleGraph.pathGraph_three_endpoint_witness`,
  `SimpleGraph.top_fin_three_witness`, `SimpleGraph.bot_fin_two_witness`,
  `SimpleGraph.cycleGraph_four_adhesion_witness`, `SimpleGraph.diamond_fin_four_witness`

## References

* Jin Sun, *Some Ramsey-type results*, arXiv:2305.01909 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Set

/-! ### 1. Vertex Adhesion and Basic Properties -/

section VertexAdhesion

variable {V W : Type*}

/-- The *vertex adhesion* of `v` in `G`, defined as `c(G - v) + 1 - c(G)` where `c` is the
connected-component count `Nat.card ·.ConnectedComponent`. Adding `1` before subtracting ensures
that on finite graphs isolated vertices have adhesion `0` (matching the integer value
`c(G - v) - c(G) + 1`). -/
noncomputable def vertexAdhesion (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent + 1 - Nat.card G.ConnectedComponent

/-- Definitional unfolding of `SimpleGraph.vertexAdhesion`. -/
theorem vertexAdhesion_def (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v =
      Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent + 1 -
        Nat.card G.ConnectedComponent :=
  rfl

private def isoInduceComplSingleton {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) :=
  e.induce (s := ({v}ᶜ : Set V)) (t := ({e v}ᶜ : Set W))
    ⟨fun x hx hxv ↦ hx (e.injective (by simpa using hxv)), e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, fun h ↦ hy (by
        have h1 : e (e.symm y) = e v := congrArg e h
        simpa [e.apply_symm_apply] using h1), e.apply_symm_apply y⟩⟩

/-- Vertex adhesion is invariant under graph isomorphism. -/
theorem Iso.vertexAdhesion_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.vertexAdhesion (e v) = G.vertexAdhesion v := by
  rw [vertexAdhesion_def, vertexAdhesion_def,
    Nat.card_congr (isoInduceComplSingleton e v).symm.connectedComponentEquiv,
    Nat.card_congr e.symm.connectedComponentEquiv]

/-- In a connected graph, the vertex adhesion at `v` equals the number of connected components of
`G - v`. -/
theorem Connected.vertexAdhesion_eq {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    G.vertexAdhesion v = Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent := by
  rw [vertexAdhesion_def, card_connectedComponent_eq_one_iff.mpr hG, Nat.add_sub_cancel]

/-- On a subsingleton vertex type, every vertex has adhesion `0`. -/
@[simp]
theorem vertexAdhesion_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v = 0 := by
  have hempty : IsEmpty (G.induce ({v}ᶜ : Set V)).ConnectedComponent := by
    rw [isEmpty_connectedComponent_iff, isEmpty_subtype]
    exact fun x hx ↦ hx (Subsingleton.elim x v)
  have hconn : G.Connected := by
    have : Nonempty V := ⟨v⟩
    exact Connected.of_subsingleton
  rw [hconn.vertexAdhesion_eq, Nat.card_eq_zero.mpr (Or.inl hempty)]

/-- **Component-fiber decomposition identity.** In any finite simple graph `G`, deleting `v`
satisfies `c(G - v) + 1 = c(G) + |{D ∈ C(G - v) | D ↦ [v]_G}|`. -/
theorem natCard_connectedComponent_induce_compl_singleton_add_one [Finite V]
    (G : SimpleGraph V) (v : V) :
    Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent + 1 =
      Nat.card G.ConnectedComponent +
        Nat.card {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
          D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let f : (G.induce ({v}ᶜ : Set V)).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (Embedding.induce ({v}ᶜ : Set V)).toHom
  let C₀ : G.ConnectedComponent := G.connectedComponentMk v
  have htotal : Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent =
      ∑ C : G.ConnectedComponent, Nat.card {D // f D = C} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  have hfiber (C : G.ConnectedComponent) (hC : C ≠ C₀) :
      Nat.card {D // f D = C} = 1 :=
    ConnectedComponent.natCard_fiber_map_induce_compl_singleton_eq_one hC
  have hsum : ∑ C ∈ Finset.univ.erase C₀, Nat.card {D // f D = C} =
      Nat.card G.ConnectedComponent - 1 := by
    calc
      ∑ C ∈ Finset.univ.erase C₀, Nat.card {D // f D = C} =
          ∑ _C ∈ Finset.univ.erase C₀, 1 :=
        Finset.sum_congr rfl fun C hC ↦ hfiber C (Finset.ne_of_mem_erase hC)
      _ = (Finset.univ.erase C₀).card := by simp
      _ = Fintype.card G.ConnectedComponent - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ]
      _ = Nat.card G.ConnectedComponent - 1 := by rw [Nat.card_eq_fintype_card]
  have hsplit : ∑ C : G.ConnectedComponent, Nat.card {D // f D = C} =
      Nat.card {D // f D = C₀} +
        ∑ C ∈ Finset.univ.erase C₀, Nat.card {D // f D = C} :=
    (Finset.add_sum_erase (a := C₀) (Finset.univ : Finset G.ConnectedComponent)
      (fun C ↦ Nat.card {D // f D = C}) (Finset.mem_univ C₀)).symm
  have hpos : 0 < Nat.card G.ConnectedComponent :=
    Nat.card_pos_iff.mpr ⟨⟨C₀⟩, inferInstance⟩
  dsimp only [f, C₀] at hsplit
  rw [htotal, hsplit, hsum]
  omega

/-- Deleting one vertex from a finite simple graph decreases the number of connected components by
at most `1`. -/
theorem natCard_connectedComponent_le_natCard_induce_compl_add_one [Finite V]
    (G : SimpleGraph V) (v : V) :
    Nat.card G.ConnectedComponent ≤
      Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent + 1 := by
  have h := natCard_connectedComponent_induce_compl_singleton_add_one G v
  omega

/-- On a finite simple graph, `G.vertexAdhesion v` equals the number of connected components of
`G - v` mapping to the component of `v` in `G`. -/
theorem vertexAdhesion_eq_natCard_fiber [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v =
      Nat.card {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
        D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} := by
  have h := natCard_connectedComponent_induce_compl_singleton_add_one G v
  rw [vertexAdhesion_def]
  omega

/-- Exact integer identity for vertex adhesion on a finite graph:
`(G.vertexAdhesion v : ℤ) = c(G - v) - c(G) + 1`. -/
theorem intCast_vertexAdhesion [Finite V] (G : SimpleGraph V) (v : V) :
    (G.vertexAdhesion v : ℤ) =
      (Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent : ℤ) -
        (Nat.card G.ConnectedComponent : ℤ) + 1 := by
  have hle := natCard_connectedComponent_le_natCard_induce_compl_add_one G v
  rw [vertexAdhesion_def]
  omega

/-- On a nontrivial vertex type, every vertex of the complete graph `⊤` has adhesion `1`. -/
@[simp]
theorem vertexAdhesion_top_of_nontrivial [Nontrivial V] (v : V) :
    (⊤ : SimpleGraph V).vertexAdhesion v = 1 := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨w, hw⟩ := exists_ne v
  have : Nonempty ↑({v}ᶜ : Set V) := ⟨⟨w, Set.mem_compl_singleton_iff.mpr hw⟩⟩
  have hconn : ((⊤ : SimpleGraph V).induce ({v}ᶜ : Set V)).Connected := by
    rw [induce_top]
    exact connected_top
  rw [(connected_top : (⊤ : SimpleGraph V).Connected).vertexAdhesion_eq,
    card_connectedComponent_eq_one_iff.mpr hconn]

/-- Explicit formula for vertex adhesion on the complete graph `⊤` over a finite vertex type. -/
theorem vertexAdhesion_top [Finite V] (v : V) :
    (⊤ : SimpleGraph V).vertexAdhesion v = min 1 (Nat.card V - 1) := by
  classical
  by_cases h : Subsingleton V
  · have hcard : Nat.card V = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨v⟩⟩
    rw [vertexAdhesion_of_subsingleton, hcard]
    simp
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp h
    have hcard : 2 ≤ Nat.card V := by
      have : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    rw [vertexAdhesion_top_of_nontrivial]
    omega

/-- On any finite vertex type, every vertex of the empty graph `⊥` has adhesion `0`. -/
@[simp]
theorem vertexAdhesion_bot [Finite V] (v : V) :
    (⊥ : SimpleGraph V).vertexAdhesion v = 0 := by
  rw [vertexAdhesion_eq_natCard_fiber]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨D, hD⟩ ↦ ?_⟩)
  obtain ⟨x, hx⟩ := D.exists_rep
  change ((⊥ : SimpleGraph V).induce ({v}ᶜ : Set V)).connectedComponentMk x = D at hx
  have hx' : (⊥ : SimpleGraph V).Reachable x.val v := by
    apply ConnectedComponent.exact
    rw [← hD, ← hx, ConnectedComponent.map_mk]
    rfl
  rw [reachable_bot] at hx'
  exact x.property (Set.mem_singleton_iff.mpr hx')

end VertexAdhesion

/-! ### 2. Isolated Vertices, Cut Vertices, and the Block--Cut Graph -/

section CutAndBlockCut

variable {V : Type*}

/-- In a finite graph, a vertex has adhesion `0` if and only if it is isolated. -/
theorem vertexAdhesion_eq_zero_iff_isIsolated [Finite V] {G : SimpleGraph V} {v : V} :
    G.vertexAdhesion v = 0 ↔ G.IsIsolated v := by
  let f : (G.induce ({v}ᶜ : Set V)).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (Embedding.induce ({v}ᶜ : Set V)).toHom
  have hfin : Finite {D // f D = G.connectedComponentMk v} := Subtype.finite
  rw [G.vertexAdhesion_eq_natCard_fiber v, Nat.card_eq_zero,
    or_iff_left (fun hinf ↦ absurd hfin (not_finite_iff_infinite.mpr hinf)), isEmpty_subtype]
  constructor
  · intro h w hvw
    let w' : ↑({v}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hvw.ne'⟩
    refine h ((G.induce ({v}ᶜ : Set V)).connectedComponentMk w') ?_
    rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
    exact hvw.symm.reachable
  · intro hiso D hD
    obtain ⟨x, hx⟩ := D.exists_rep
    change (G.induce ({v}ᶜ : Set V)).connectedComponentMk x = D at hx
    have hreach : G.Reachable x.val v := by
      apply ConnectedComponent.exact
      rw [← hD, ← hx, ConnectedComponent.map_mk]
      rfl
    have hne : x.val ≠ v := Set.mem_compl_singleton_iff.mp x.property
    exact not_reachable_of_neighborSet_right_eq_empty hne hiso.neighborSet_eq_empty hreach

/-- In a finite graph, a vertex has adhesion `0` if and only if its neighbor set is empty. -/
theorem vertexAdhesion_eq_zero_iff_neighborSet_eq_empty [Finite V]
    {G : SimpleGraph V} {v : V} :
    G.vertexAdhesion v = 0 ↔ G.neighborSet v = ∅ :=
  vertexAdhesion_eq_zero_iff_isIsolated.trans G.neighborSet_eq_empty.symm

/-- In a finite graph, a vertex has adhesion at least `1` if and only if it is not isolated. -/
theorem one_le_vertexAdhesion_iff_not_isIsolated [Finite V] {G : SimpleGraph V} {v : V} :
    1 ≤ G.vertexAdhesion v ↔ ¬G.IsIsolated v := by
  rw [← vertexAdhesion_eq_zero_iff_isIsolated]
  omega

/-- In a finite graph, a vertex has strictly positive adhesion if and only if it is not isolated. -/
theorem vertexAdhesion_pos_iff_not_isIsolated [Finite V] {G : SimpleGraph V} {v : V} :
    0 < G.vertexAdhesion v ↔ ¬G.IsIsolated v := by
  rw [← one_le_vertexAdhesion_iff_not_isIsolated]
  omega

/-- For any cut vertex `v` of a finite graph `G`, `G.vertexAdhesion v` equals the number of
neighbors of `v` in `G.blockCutGraph` (i.e. the number of blocks containing `v`). -/
theorem vertexAdhesion_eq_ncard_neighborSet_blockCutGraph_of_isCutVertex [Finite V]
    {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v) :
    G.vertexAdhesion v = (G.blockCutGraph.neighborSet (.inr ⟨v, hv⟩)).ncard := by
  have hdeg := CutVertex.natCard_connectedComponent_induce_compl_singleton_add_one ⟨v, hv⟩
  have hle := G.natCard_connectedComponent_le_natCard_induce_compl_add_one v
  dsimp only at hdeg
  rw [vertexAdhesion_def]
  omega

/-- Degree formulation of `vertexAdhesion_eq_ncard_neighborSet_blockCutGraph_of_isCutVertex`. -/
theorem vertexAdhesion_eq_degree_blockCutGraph_of_isCutVertex [Finite V]
    {G : SimpleGraph V} {v : V} (hv : G.IsCutVertex v)
    [Fintype ↑(G.blockCutGraph.neighborSet (.inr ⟨v, hv⟩))] :
    G.vertexAdhesion v = G.blockCutGraph.degree (.inr ⟨v, hv⟩) := by
  rw [vertexAdhesion_eq_ncard_neighborSet_blockCutGraph_of_isCutVertex hv, ncard_neighborSet]

/-- In a finite graph, a vertex is a cut vertex if and only if its adhesion is at least `2`. -/
theorem two_le_vertexAdhesion_iff_isCutVertex [Finite V] {G : SimpleGraph V} {v : V} :
    2 ≤ G.vertexAdhesion v ↔ G.IsCutVertex v := by
  constructor
  · intro h
    classical
    let f : (G.induce ({v}ᶜ : Set V)).ConnectedComponent → G.ConnectedComponent :=
      ConnectedComponent.map (Embedding.induce ({v}ᶜ : Set V)).toHom
    let _ : Fintype {D // f D = G.connectedComponentMk v} := Fintype.ofFinite _
    rw [G.vertexAdhesion_eq_natCard_fiber v, Nat.card_eq_fintype_card] at h
    obtain ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩, hne⟩ :=
      Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide) h)
    obtain ⟨u, hu⟩ := D₁.exists_rep
    obtain ⟨w, hw⟩ := D₂.exists_rep
    change (G.induce ({v}ᶜ : Set V)).connectedComponentMk u = D₁ at hu
    change (G.induce ({v}ᶜ : Set V)).connectedComponentMk w = D₂ at hw
    have huv : u.val ≠ v := Set.mem_compl_singleton_iff.mp u.property
    have hwv : w.val ≠ v := Set.mem_compl_singleton_iff.mp w.property
    have hur : G.Reachable u.val v := by
      apply ConnectedComponent.exact
      rw [← hD₁, ← hu, ConnectedComponent.map_mk]
      rfl
    have hwr : G.Reachable w.val v := by
      apply ConnectedComponent.exact
      rw [← hD₂, ← hw, ConnectedComponent.map_mk]
      rfl
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨u.val, w.val, huv, hwv, hur.trans hwr.symm, fun p ↦ ?_⟩
    by_contra hvp
    have hD_eq : D₁ = D₂ := by
      rw [← hu, ← hw, ConnectedComponent.eq, reachable_induce_iff]
      exact ⟨p, fun z hz ↦ Set.mem_compl_singleton_iff.mpr fun hzv ↦ hvp (hzv ▸ hz)⟩
    exact hne (Subtype.ext hD_eq)
  · intro hv
    classical
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, ⟨p⟩, hall⟩ := hv
    have hvp : v ∈ p.support := hall p
    have hur : G.Reachable u v := (p.takeUntil v hvp).reachable
    have hwr : G.Reachable w v := (p.dropUntil v hvp).reverse.reachable
    let u' : ↑({v}ᶜ : Set V) := ⟨u, Set.mem_compl_singleton_iff.mpr huv⟩
    let w' : ↑({v}ᶜ : Set V) := ⟨w, Set.mem_compl_singleton_iff.mpr hwv⟩
    let D₁ : {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
        D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} :=
      ⟨(G.induce ({v}ᶜ : Set V)).connectedComponentMk u', by
        rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
        exact hur⟩
    let D₂ : {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
        D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} :=
      ⟨(G.induce ({v}ᶜ : Set V)).connectedComponentMk w', by
        rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
        exact hwr⟩
    have hne : D₁ ≠ D₂ := by
      intro heq
      have hreach : (G.induce ({v}ᶜ : Set V)).Reachable u' w' :=
        ConnectedComponent.exact (congrArg Subtype.val heq)
      obtain ⟨q, hq⟩ := reachable_induce_iff.mp hreach
      exact (hq v (hall q)) rfl
    let _ : Fintype {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent //
        D.map (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} :=
      Fintype.ofFinite _
    rw [G.vertexAdhesion_eq_natCard_fiber v, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨D₁, D₂, hne⟩

/-- In a finite graph, a vertex is not a cut vertex if and only if its adhesion is at most `1`. -/
theorem vertexAdhesion_le_one_iff_not_isCutVertex [Finite V] {G : SimpleGraph V} {v : V} :
    G.vertexAdhesion v ≤ 1 ↔ ¬G.IsCutVertex v := by
  rw [← two_le_vertexAdhesion_iff_isCutVertex]
  omega

/-- In a finite graph, a vertex has adhesion `1` if and only if it is neither isolated nor a cut
vertex. -/
theorem vertexAdhesion_eq_one_iff [Finite V] {G : SimpleGraph V} {v : V} :
    G.vertexAdhesion v = 1 ↔ ¬G.IsIsolated v ∧ ¬G.IsCutVertex v := by
  rw [← one_le_vertexAdhesion_iff_not_isIsolated, ← vertexAdhesion_le_one_iff_not_isCutVertex]
  omega

/-- In a finite graph, a vertex is a cut vertex if and only if deleting it strictly increases the
number of connected components. -/
theorem isCutVertex_iff_natCard_connectedComponent_lt [Finite V]
    {G : SimpleGraph V} {v : V} :
    G.IsCutVertex v ↔
      Nat.card G.ConnectedComponent <
        Nat.card (G.induce ({v}ᶜ : Set V)).ConnectedComponent := by
  have hle := natCard_connectedComponent_le_natCard_induce_compl_add_one G v
  rw [← two_le_vertexAdhesion_iff_isCutVertex, vertexAdhesion_def]
  omega

end CutAndBlockCut

/-! ### 3. Neighborhood Component Count and the Inequality Chain -/

section NeighborhoodChain

variable {V W : Type*}

/-- The *neighborhood component count* of `v` in `G`, namely the number of connected components of
the subgraph induced by the open neighborhood `G.neighborSet v`. -/
noncomputable def neighborComponentCount (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.induce (G.neighborSet v)).ConnectedComponent

/-- Definitional unfolding of `SimpleGraph.neighborComponentCount`. -/
theorem neighborComponentCount_def (G : SimpleGraph V) (v : V) :
    G.neighborComponentCount v =
      Nat.card (G.induce (G.neighborSet v)).ConnectedComponent :=
  rfl

private def isoInduceNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    G.induce (G.neighborSet v) ≃g H.induce (H.neighborSet (e v)) :=
  e.induce (s := G.neighborSet v) (t := H.neighborSet (e v))
    ⟨fun _ hx ↦ e.apply_mem_neighborSet_iff.mpr hx, e.injective.injOn,
      fun y hy ↦ ⟨e.symm y, by
        have h : H.Adj (e v) y := hy
        simpa using e.symm.map_adj_iff.mpr h, e.apply_symm_apply y⟩⟩

/-- Neighborhood component counts are invariant under graph isomorphism. -/
theorem Iso.neighborComponentCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.neighborComponentCount (e v) = G.neighborComponentCount v := by
  rw [neighborComponentCount_def, neighborComponentCount_def,
    Nat.card_congr (isoInduceNeighborSet e v).symm.connectedComponentEquiv]

/-- An isolated vertex has neighborhood component count `0`. -/
@[simp]
theorem neighborComponentCount_of_isIsolated {G : SimpleGraph V} {v : V}
    (hv : G.IsIsolated v) : G.neighborComponentCount v = 0 := by
  have hempty : IsEmpty (G.induce (G.neighborSet v)).ConnectedComponent := by
    rw [isEmpty_connectedComponent_iff, isEmpty_subtype]
    exact fun w hw ↦ hv w hw
  rw [neighborComponentCount_def, Nat.card_eq_zero.mpr (Or.inl hempty)]

/-- In a finite graph, a vertex has neighborhood component count `0` if and only if it is
isolated. -/
theorem neighborComponentCount_eq_zero_iff [Finite V] {G : SimpleGraph V} {v : V} :
    G.neighborComponentCount v = 0 ↔ G.IsIsolated v := by
  have hfin : Finite (G.induce (G.neighborSet v)).ConnectedComponent := Quot.finite _
  rw [neighborComponentCount_def, Nat.card_eq_zero,
    or_iff_left (fun hinf ↦ absurd hfin (not_finite_iff_infinite.mpr hinf)),
    isEmpty_connectedComponent_iff, isEmpty_subtype]
  simp [IsIsolated]

/-- Every vertex of the empty graph `⊥` has neighborhood component count `0`. -/
theorem neighborComponentCount_bot (v : V) :
    (⊥ : SimpleGraph V).neighborComponentCount v = 0 :=
  neighborComponentCount_of_isIsolated (IsIsolated.bot)

/-- On a nontrivial vertex type, every vertex of the complete graph `⊤` has neighborhood component
count `1`. -/
@[simp]
theorem neighborComponentCount_top_of_nontrivial [Nontrivial V] (v : V) :
    (⊤ : SimpleGraph V).neighborComponentCount v = 1 := by
  obtain ⟨w, hw⟩ := exists_ne v
  have : Nonempty ↑((⊤ : SimpleGraph V).neighborSet v) := ⟨⟨w, hw.symm⟩⟩
  have hconn : ((⊤ : SimpleGraph V).induce ((⊤ : SimpleGraph V).neighborSet v)).Connected := by
    rw [induce_top]
    exact connected_top
  rw [neighborComponentCount_def, card_connectedComponent_eq_one_iff.mpr hconn]

/-- Explicit formula for neighborhood component count on the complete graph `⊤` over a finite
vertex type. -/
theorem neighborComponentCount_top [Finite V] (v : V) :
    (⊤ : SimpleGraph V).neighborComponentCount v = min 1 (Nat.card V - 1) := by
  classical
  by_cases h : Subsingleton V
  · have hcard : Nat.card V = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨v⟩⟩
    rw [neighborComponentCount_of_isIsolated (IsIsolated.of_subsingleton ⊤ v), hcard]
    simp
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp h
    have hcard : 2 ≤ Nat.card V := by
      have : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    rw [neighborComponentCount_top_of_nontrivial]
    omega

/-- **Adhesion--neighborhood inequality.** In any finite simple graph, the vertex adhesion of `v`
is at most the number of connected components of `G.induce (G.neighborSet v)`. -/
theorem vertexAdhesion_le_neighborComponentCount [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v ≤ G.neighborComponentCount v := by
  let ιHom : G.induce (G.neighborSet v) →g G.induce ({v}ᶜ : Set V) :=
    induceHom Hom.id fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (G.ne_of_adj hx).symm
  let ψ : (G.induce (G.neighborSet v)).ConnectedComponent →
      {D : (G.induce ({v}ᶜ : Set V)).ConnectedComponent // D.map
        (Embedding.induce ({v}ᶜ : Set V)).toHom = G.connectedComponentMk v} :=
    fun C ↦ ⟨C.map ιHom, C.ind fun u ↦ by
      simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
      exact (u.property : G.Adj v u.val).symm.reachable⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨D, hD⟩
    obtain ⟨x, hx⟩ := D.exists_rep
    change (G.induce ({v}ᶜ : Set V)).connectedComponentMk x = D at hx
    have hreach : G.Reachable x.val v := by
      apply ConnectedComponent.exact
      rw [← hD, ← hx, ConnectedComponent.map_mk]
      rfl
    obtain ⟨p⟩ := hreach
    let S : Set V := {y : V | ∃ hy : y ∈ ({v}ᶜ : Set V),
      (G.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨y, hy⟩ = D}
    have hxS : x.val ∈ S := ⟨x.property, hx⟩
    have hvS : v ∉ S := fun ⟨hy, _⟩ ↦ hy rfl
    obtain ⟨d, -, hdS, hdnotS⟩ := p.exists_boundary_dart S hxS hvS
    have hdv : d.snd = v := by
      by_contra hne
      have hdsnd_mem : d.snd ∈ ({v}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hne
      obtain ⟨hdfst_mem, hdD⟩ := hdS
      apply hdnotS
      refine ⟨hdsnd_mem, ?_⟩
      rw [← hdD, ConnectedComponent.eq]
      exact Adj.reachable d.adj.symm
    have hvnbr : d.fst ∈ G.neighborSet v := hdv ▸ d.adj.symm
    obtain ⟨hdfst_mem, hdD⟩ := hdS
    refine ⟨(G.induce (G.neighborSet v)).connectedComponentMk ⟨d.fst, hvnbr⟩, Subtype.ext ?_⟩
    change ConnectedComponent.map ιHom
      ((G.induce (G.neighborSet v)).connectedComponentMk ⟨d.fst, hvnbr⟩) = D
    rw [ConnectedComponent.map_mk]
    exact hdD
  rw [G.vertexAdhesion_eq_natCard_fiber v, neighborComponentCount_def]
  exact Nat.card_le_card_of_surjective ψ hsurj

/-- In any finite graph, the number of connected components is at most the independence number. -/
theorem natCard_connectedComponent_le_indepNum [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent ≤ G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let outFn : G.ConnectedComponent → V := fun C ↦ Quot.out C
  let s : Finset V := Finset.univ.image outFn
  have hout_inj : Function.Injective outFn := by
    intro C D h
    have hC : G.connectedComponentMk (outFn C) = C := Quot.out_eq C
    have hD : G.connectedComponentMk (outFn D) = D := Quot.out_eq D
    rw [← hC, ← hD, h]
  have hs_indep : G.IsIndepSet (s : Set V) := by
    intro x hx y hy hxy hadj
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨C, rfl⟩ := hx
    obtain ⟨D, rfl⟩ := hy
    have hCD : C = D := by
      rw [← Quot.out_eq C, ← Quot.out_eq D]
      exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    exact hxy (congrArg outFn hCD)
  calc
    Nat.card G.ConnectedComponent = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
    _ = s.card := (Finset.card_image_of_injective Finset.univ hout_inj).symm
    _ ≤ G.indepNum := hs_indep.card_le_indepNum

/-- The neighborhood component count of `v` is at most the independence number of
`G.induce (G.neighborSet v)`. -/
theorem neighborComponentCount_le_indepNum_induce_neighborSet [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.neighborComponentCount v ≤ (G.induce (G.neighborSet v)).indepNum :=
  natCard_connectedComponent_le_indepNum (G.induce (G.neighborSet v))

private lemma indepNum_le_natCard [Finite V] (G : SimpleGraph V) : G.indepNum ≤ Nat.card V := by
  rw [← cliqueNum_compl]
  exact Gᶜ.cliqueNum_le_natCard

/-- The independence number of `G.induce (G.neighborSet v)` is at most `(G.neighborSet v).ncard`. -/
theorem indepNum_induce_neighborSet_le_ncard [Finite V] (G : SimpleGraph V) (v : V) :
    (G.induce (G.neighborSet v)).indepNum ≤ (G.neighborSet v).ncard := by
  simpa [Nat.card_coe_set_eq] using indepNum_le_natCard (G.induce (G.neighborSet v))

/-- The independence number of `G.induce (G.neighborSet v)` is at most `G.degree v`. -/
theorem indepNum_induce_neighborSet_le_degree (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    (G.induce (G.neighborSet v)).indepNum ≤ G.degree v := by
  rw [← ncard_neighborSet]
  simpa [Nat.card_coe_set_eq] using indepNum_le_natCard (G.induce (G.neighborSet v))

/-- Vertex adhesion is at most the local neighborhood independence number. -/
theorem vertexAdhesion_le_indepNum_induce_neighborSet [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v ≤ (G.induce (G.neighborSet v)).indepNum :=
  (G.vertexAdhesion_le_neighborComponentCount v).trans
    (G.neighborComponentCount_le_indepNum_induce_neighborSet v)

/-- Vertex adhesion is at most `(G.neighborSet v).ncard`. -/
theorem vertexAdhesion_le_ncard_neighborSet [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexAdhesion v ≤ (G.neighborSet v).ncard :=
  (G.vertexAdhesion_le_indepNum_induce_neighborSet v).trans
    (G.indepNum_induce_neighborSet_le_ncard v)

/-- Vertex adhesion is at most `G.degree v`. -/
theorem vertexAdhesion_le_degree [Finite V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.vertexAdhesion v ≤ G.degree v :=
  (G.vertexAdhesion_le_indepNum_induce_neighborSet v).trans
    (G.indepNum_induce_neighborSet_le_degree v)

/-- Neighborhood component count is at most `(G.neighborSet v).ncard`. -/
theorem neighborComponentCount_le_ncard_neighborSet [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.neighborComponentCount v ≤ (G.neighborSet v).ncard :=
  (G.neighborComponentCount_le_indepNum_induce_neighborSet v).trans
    (G.indepNum_induce_neighborSet_le_ncard v)

/-- Neighborhood component count is at most `G.degree v`. -/
theorem neighborComponentCount_le_degree [Finite V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.neighborComponentCount v ≤ G.degree v :=
  (G.neighborComponentCount_le_indepNum_induce_neighborSet v).trans
    (G.indepNum_induce_neighborSet_le_degree v)

end NeighborhoodChain

/-! ### 4. Single-Vertex and Simultaneous Deletion Connectivity -/

section DeletionConnectivity

variable {V : Type*}

/-- A finite simple graph has independence number at most `1` if and only if it is complete. -/
theorem indepNum_le_one_iff_eq_top [Finite V] {G : SimpleGraph V} :
    G.indepNum ≤ 1 ↔ G = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff_forall_ne_adj]
    intro u v huv
    by_contra hnadj
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnadj
      · exact fun hji ↦ hnadj hji.symm
      · exact (hxy rfl).elim
    have hcard := hind.card_le_indepNum
    rw [Finset.card_pair huv] at hcard
    omega
  · rintro rfl
    rw [← cliqueNum_compl]
    by_cases hV : Nonempty V
    · classical
      have hcompl : (⊤ : SimpleGraph V)ᶜ = ⊥ := by ext; simp
      rw [hcompl, cliqueNum_bot]
    · have : IsEmpty V := not_nonempty_iff.mp hV
      rw [cliqueNum_of_isEmpty]
      omega

/-- On a finite simple graph, `(G.induce (G.neighborSet v)).indepNum ≤ 1` if and only if
`G.neighborSet v` is a clique in `G`. -/
theorem indepNum_induce_neighborSet_le_one_iff_isClique [Finite V]
    {G : SimpleGraph V} {v : V} :
    (G.induce (G.neighborSet v)).indepNum ≤ 1 ↔ G.IsClique (G.neighborSet v) := by
  rw [indepNum_le_one_iff_eq_top, induce_eq_top]

/-- Deleting a single non-cut vertex from a preconnected graph preserves preconnectedness. -/
theorem Preconnected.induce_compl_singleton_of_not_isCutVertex {G : SimpleGraph V}
    (hG : G.Preconnected) {v : V} (hv : ¬G.IsCutVertex v) :
    (G.induce ({v}ᶜ : Set V)).Preconnected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have hax : a ≠ v := Set.mem_compl_singleton_iff.mp ha
  have hbx : b ≠ v := Set.mem_compl_singleton_iff.mp hb
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_notMem_support_of_not_isCutVertex hv hax hbx
  rw [reachable_induce_iff]
  exact ⟨p, fun y hy ↦ Set.mem_compl_singleton_iff.mpr fun hyv ↦ hp (hyv ▸ hy)⟩

/-- Deleting a vertex of adhesion at most `1` from a finite preconnected graph preserves
preconnectedness. -/
theorem Preconnected.induce_compl_singleton_of_vertexAdhesion_le_one [Finite V]
    {G : SimpleGraph V} (hG : G.Preconnected) {v : V} (hv : G.vertexAdhesion v ≤ 1) :
    (G.induce ({v}ᶜ : Set V)).Preconnected :=
  hG.induce_compl_singleton_of_not_isCutVertex (vertexAdhesion_le_one_iff_not_isCutVertex.mp hv)

/-- Deleting a vertex with neighborhood component count at most `1` from a finite preconnected
graph preserves preconnectedness. -/
theorem Preconnected.induce_compl_singleton_of_neighborComponentCount_le_one [Finite V]
    {G : SimpleGraph V} (hG : G.Preconnected) {v : V} (hv : G.neighborComponentCount v ≤ 1) :
    (G.induce ({v}ᶜ : Set V)).Preconnected :=
  hG.induce_compl_singleton_of_vertexAdhesion_le_one
    ((G.vertexAdhesion_le_neighborComponentCount v).trans hv)

private lemma reachable_induce_of_walk_of_forall_isClique_neighborSet {G : SimpleGraph V}
    {S : Set V} (hS : ∀ v ∉ S, G.IsClique (G.neighborSet v)) :
    ∀ n : ℕ, ∀ {u w : V} (p : G.Walk u w), p.length ≤ n → (hu : u ∈ S) → (hw : w ∈ S) →
      (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩
  | 0, _, _, p, hlen, _, _ => by
    cases p with
    | nil => exact .rfl
    | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  | n + 1, u, w, p, hlen, hu, hw => by
    cases p with
    | nil => exact .rfl
    | @cons _ v _ huv q =>
      by_cases hv : v ∈ S
      · have hq : (G.induce S).Reachable ⟨v, hv⟩ ⟨w, hw⟩ :=
          reachable_induce_of_walk_of_forall_isClique_neighborSet hS n q
            (by simp only [Walk.length_cons] at hlen; omega) hv hw
        exact (Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).trans hq
      · cases q with
        | nil => exact False.elim (hv hw)
        | @cons _ x _ hvx r =>
          have hcl : G.IsClique (G.neighborSet v) := hS v hv
          rcases eq_or_ne u x with rfl | hux
          · exact reachable_induce_of_walk_of_forall_isClique_neighborSet hS n r
              (by simp only [Walk.length_cons] at hlen; omega) hu hw
          · have hadj : G.Adj u x := hcl huv.symm hvx hux
            exact reachable_induce_of_walk_of_forall_isClique_neighborSet hS n (Walk.cons hadj r)
              (by simp only [Walk.length_cons] at hlen ⊢; omega) hu hw

/-- **Simultaneous deletion of clique-neighborhood vertices.** If every vertex outside `S` has a
clique neighborhood in `G`, then `G.induce S` stays preconnected whenever `G` is preconnected. -/
theorem Preconnected.induce_of_forall_isClique_neighborSet {G : SimpleGraph V}
    (hG : G.Preconnected) {S : Set V} (hS : ∀ v ∉ S, G.IsClique (G.neighborSet v)) :
    (G.induce S).Preconnected := by
  rintro ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨p⟩ := hG u w
  exact reachable_induce_of_walk_of_forall_isClique_neighborSet hS p.length p le_rfl hu hw

/-- Connectedness version of `Preconnected.induce_of_forall_isClique_neighborSet`. -/
theorem Connected.induce_of_forall_isClique_neighborSet {G : SimpleGraph V}
    (hG : G.Connected) {S : Set V} (hS_ne : S.Nonempty)
    (hS : ∀ v ∉ S, G.IsClique (G.neighborSet v)) :
    (G.induce S).Connected :=
  { preconnected := hG.preconnected.induce_of_forall_isClique_neighborSet hS
    nonempty := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩ }

/-- **Simultaneous deletion by neighborhood independence.** In a finite preconnected graph, if every
vertex outside `S` satisfies `(G.induce (G.neighborSet v)).indepNum ≤ 1`, then `G.induce S` is
preconnected. -/
theorem Preconnected.induce_of_forall_indepNum_neighborSet_le_one [Finite V]
    {G : SimpleGraph V} (hG : G.Preconnected) {S : Set V}
    (hS : ∀ v ∉ S, (G.induce (G.neighborSet v)).indepNum ≤ 1) :
    (G.induce S).Preconnected :=
  hG.induce_of_forall_isClique_neighborSet fun v hv ↦
    indepNum_induce_neighborSet_le_one_iff_isClique.mp (hS v hv)

/-- Connectedness version of `Preconnected.induce_of_forall_indepNum_neighborSet_le_one`. -/
theorem Connected.induce_of_forall_indepNum_neighborSet_le_one [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {S : Set V} (hS_ne : S.Nonempty)
    (hS : ∀ v ∉ S, (G.induce (G.neighborSet v)).indepNum ≤ 1) :
    (G.induce S).Connected :=
  { preconnected := hG.preconnected.induce_of_forall_indepNum_neighborSet_le_one hS
    nonempty := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩ }

/-- Simultaneous deletion of vertices with `ncard (G.neighborSet v) ≤ 1` preserves
preconnectedness. -/
theorem Preconnected.induce_of_forall_ncard_neighborSet_le_one [Finite V]
    {G : SimpleGraph V} (hG : G.Preconnected) {S : Set V}
    (hS : ∀ v ∉ S, (G.neighborSet v).ncard ≤ 1) :
    (G.induce S).Preconnected :=
  hG.induce_of_forall_indepNum_neighborSet_le_one fun v hv ↦
    (G.indepNum_induce_neighborSet_le_ncard v).trans (hS v hv)

/-- Simultaneous deletion of vertices of degree at most `1` preserves preconnectedness. -/
theorem Preconnected.induce_of_forall_degree_le_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {S : Set V}
    (hS : ∀ v ∉ S, G.degree v ≤ 1) :
    (G.induce S).Preconnected :=
  hG.induce_of_forall_indepNum_neighborSet_le_one fun v hv ↦
    (G.indepNum_induce_neighborSet_le_degree v).trans (hS v hv)

end DeletionConnectivity

/-! ### 5. Benchmarks, Equality Families, and Strict-Gap Witnesses -/

section Witnesses

private theorem starGraph_induce_compl_zero_eq_bot (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).induce ({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
  simp [starGraph_adj, hx0, hy0]

private theorem starGraph_induce_neighborSet_zero_eq_bot (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).induce
      ((starGraph (0 : Fin (n + 1))).neighborSet 0) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  have hx0 : x ≠ 0 := ((starGraph_adj.mp hx).1).symm
  have hy0 : y ≠ 0 := ((starGraph_adj.mp hy).1).symm
  simp [starGraph_adj, hx0, hy0]

private theorem card_compl_singleton_fin (n : ℕ) (v : Fin (n + 1)) :
    Nat.card ↑({v}ᶜ : Set (Fin (n + 1))) = n := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Set.toFinset_compl, Finset.card_compl,
    Set.toFinset_singleton, Finset.card_singleton, Fintype.card_fin, add_tsub_cancel_right]

/-- Exact vertex adhesion at the center of the `(n + 1)`-vertex star graph `K_{1, n}`. -/
theorem starGraph_vertexAdhesion_center (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).vertexAdhesion 0 = n := by
  rw [(connected_starGraph (0 : Fin (n + 1))).vertexAdhesion_eq,
    starGraph_induce_compl_zero_eq_bot]
  have heq : ((⊥ : SimpleGraph ↑({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1)))).ConnectedComponent) ≃
      ↑({(0 : Fin (n + 1))}ᶜ : Set (Fin (n + 1))) :=
    ⟨Quot.lift id fun _ _ h ↦ reachable_bot.mp h,
      (⊥ : SimpleGraph _).connectedComponentMk,
      fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, card_compl_singleton_fin]

/-- Exact neighborhood component count at the center of `K_{1, n}`. -/
theorem starGraph_neighborComponentCount_center (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).neighborComponentCount 0 = n := by
  rw [neighborComponentCount_def, starGraph_induce_neighborSet_zero_eq_bot]
  have heq : ((⊥ : SimpleGraph ↑((starGraph (0 : Fin (n + 1))).neighborSet 0)).ConnectedComponent)
      ≃ ↑((starGraph (0 : Fin (n + 1))).neighborSet 0) :=
    ⟨Quot.lift id fun _ _ h ↦ reachable_bot.mp h,
      (⊥ : SimpleGraph _).connectedComponentMk,
      fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Nat.card_coe_set_eq, ncard_neighborSet, degree_starGraph_center,
    Fintype.card_fin, add_tsub_cancel_right]

/-- Exact local neighborhood independence number at the center of `K_{1, n}`. -/
theorem starGraph_indepNum_neighborSet_center (n : ℕ) :
    ((starGraph (0 : Fin (n + 1))).induce
      ((starGraph (0 : Fin (n + 1))).neighborSet 0)).indepNum = n := by
  rw [starGraph_induce_neighborSet_zero_eq_bot, ← cliqueNum_compl]
  have hcompl : (⊥ : SimpleGraph ↑((starGraph (0 : Fin (n + 1))).neighborSet 0))ᶜ = ⊤ := by
    ext; simp
  rw [hcompl, cliqueNum_top, Nat.card_coe_set_eq, ncard_neighborSet, degree_starGraph_center,
    Fintype.card_fin, add_tsub_cancel_right]

/-- The center `0` of `starGraph (0 : Fin (n + 1))` is a cut vertex if and only if `2 ≤ n`. -/
theorem isCutVertex_starGraph_center_iff (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).IsCutVertex 0 ↔ 2 ≤ n := by
  rw [← two_le_vertexAdhesion_iff_isCutVertex, starGraph_vertexAdhesion_center]

/-- Concrete star witness on `Fin 4`: equality `3 = 3 = 3 = 3` at the center `0`, while leaf `1`
is non-cut of adhesion `1`. -/
theorem starGraph_four_witness :
    let G := starGraph (0 : Fin 4)
    G.IsCutVertex 0 ∧ G.vertexAdhesion 0 = 3 ∧ G.neighborComponentCount 0 = 3 ∧
      (G.induce (G.neighborSet 0)).indepNum = 3 ∧ G.degree 0 = 3 ∧
      ¬G.IsCutVertex 1 ∧ G.vertexAdhesion 1 = 1 ∧ G.degree 1 = 1 := by
  intro G
  have h0cut : G.IsCutVertex 0 := (isCutVertex_starGraph_center_iff 3).mpr (by decide)
  have h0adh : G.vertexAdhesion 0 = 3 := starGraph_vertexAdhesion_center 3
  have h0nbr : G.neighborComponentCount 0 = 3 := starGraph_neighborComponentCount_center 3
  have h0ind : (G.induce (G.neighborSet 0)).indepNum = 3 :=
    starGraph_indepNum_neighborSet_center 3
  have h0deg : G.degree 0 = 3 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have h1deg : G.degree 1 = 1 := degree_starGraph_of_ne_center (by decide)
  have h1le : G.vertexAdhesion 1 ≤ 1 := (G.vertexAdhesion_le_degree 1).trans h1deg.le
  have h1ncut : ¬G.IsCutVertex 1 := vertexAdhesion_le_one_iff_not_isCutVertex.mp h1le
  have h1niso : ¬G.IsIsolated 1 :=
    (G.degree_pos 1).mp (by rw [h1deg]; decide)
  have h1adh : G.vertexAdhesion 1 = 1 := vertexAdhesion_eq_one_iff.mpr ⟨h1niso, h1ncut⟩
  exact ⟨h0cut, h0adh, h0nbr, h0ind, h0deg, h1ncut, h1adh, h1deg⟩

private lemma pathGraph_three_induce_compl_one_eq_bot :
    (pathGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3)) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
  intro hadj
  rw [pathGraph_adj] at hadj
  have hx1 : x.val ≠ 1 := fun h ↦ hx (Fin.ext h)
  have hy1 : y.val ≠ 1 := fun h ↦ hy (Fin.ext h)
  omega

/-- Midpoint witness on `pathGraph 3`: `1` is a cut vertex with `vertexAdhesion = 2`,
`neighborComponentCount = 2`, `indepNum = 2`, `degree = 2`, and `blockCutGraph` degree `2`. -/
theorem pathGraph_three_center_witness :
    let G := pathGraph 3
    ∃ hcut : G.IsCutVertex 1,
      G.vertexAdhesion 1 = 2 ∧ G.neighborComponentCount 1 = 2 ∧
        (G.induce (G.neighborSet 1)).indepNum = 2 ∧ G.degree 1 = 2 ∧
        (G.blockCutGraph.neighborSet (.inr ⟨1, hcut⟩)).ncard = 2 := by
  intro G
  have hdeg : G.degree 1 = 2 := by decide
  have hadh_eq : G.vertexAdhesion 1 = 2 := by
    rw [(connected_pathGraph.mpr (by decide) : G.Connected).vertexAdhesion_eq,
      pathGraph_three_induce_compl_one_eq_bot]
    have heq : ((⊥ : SimpleGraph ↑({(1 : Fin 3)}ᶜ : Set (Fin 3))).ConnectedComponent) ≃
        ↑({(1 : Fin 3)}ᶜ : Set (Fin 3)) :=
      ⟨Quot.lift id fun _ _ h ↦ reachable_bot.mp h,
        (⊥ : SimpleGraph _).connectedComponentMk,
        fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, card_compl_singleton_fin 2 1]
  have hcut : G.IsCutVertex 1 := two_le_vertexAdhesion_iff_isCutVertex.mp (by omega)
  have hnbr_le : G.neighborComponentCount 1 ≤ 2 :=
    (G.neighborComponentCount_le_degree 1).trans hdeg.le
  have hadh_le_nbr : 2 ≤ G.neighborComponentCount 1 := by
    have hle := G.vertexAdhesion_le_neighborComponentCount 1
    omega
  have hnbr : G.neighborComponentCount 1 = 2 := by omega
  have hind_ge : 2 ≤ (G.induce (G.neighborSet 1)).indepNum := by
    have hle := G.neighborComponentCount_le_indepNum_induce_neighborSet 1
    omega
  have hind_le : (G.induce (G.neighborSet 1)).indepNum ≤ 2 :=
    (G.indepNum_induce_neighborSet_le_degree 1).trans hdeg.le
  have hind : (G.induce (G.neighborSet 1)).indepNum = 2 := by omega
  have hbc : (G.blockCutGraph.neighborSet (.inr ⟨1, hcut⟩)).ncard = 2 := by
    rw [← vertexAdhesion_eq_ncard_neighborSet_blockCutGraph_of_isCutVertex hcut, hadh_eq]
  exact ⟨hcut, hadh_eq, hnbr, hind, hdeg, hbc⟩

/-- Endpoint and simultaneous-pruning witness on `pathGraph 3`: vertex `0` is non-isolated and
non-cut with `vertexAdhesion = neighborComponentCount = indepNum = degree = 1`, and deleting
`{0, 2}` leaves `{1}` connected. -/
theorem pathGraph_three_endpoint_witness :
    let G := pathGraph 3
    ¬G.IsIsolated 0 ∧ ¬G.IsCutVertex 0 ∧ G.vertexAdhesion 0 = 1 ∧
      G.neighborComponentCount 0 = 1 ∧ (G.induce (G.neighborSet 0)).indepNum = 1 ∧
      G.degree 0 = 1 ∧ (G.induce ({(1 : Fin 3)} : Set (Fin 3))).Connected := by
  intro G
  have hdeg : G.degree 0 = 1 := by decide
  have hniso : ¬G.IsIsolated 0 := (G.degree_pos 0).mp (by rw [hdeg]; decide)
  have hncut : ¬G.IsCutVertex 0 :=
    vertexAdhesion_le_one_iff_not_isCutVertex.mp
      ((G.vertexAdhesion_le_degree 0).trans hdeg.le)
  have hadh : G.vertexAdhesion 0 = 1 := vertexAdhesion_eq_one_iff.mpr ⟨hniso, hncut⟩
  have hnbr_ge : 1 ≤ G.neighborComponentCount 0 := by
    have hle := G.vertexAdhesion_le_neighborComponentCount 0
    omega
  have hnbr_le : G.neighborComponentCount 0 ≤ 1 :=
    (G.neighborComponentCount_le_degree 0).trans hdeg.le
  have hnbr : G.neighborComponentCount 0 = 1 := by omega
  have hind_ge : 1 ≤ (G.induce (G.neighborSet 0)).indepNum := by
    have hle := G.neighborComponentCount_le_indepNum_induce_neighborSet 0
    omega
  have hind_le : (G.induce (G.neighborSet 0)).indepNum ≤ 1 :=
    (G.indepNum_induce_neighborSet_le_degree 0).trans hdeg.le
  have hind : (G.induce (G.neighborSet 0)).indepNum = 1 := by omega
  have hconn : (G.induce ({(1 : Fin 3)} : Set (Fin 3))).Connected := by
    refine (connected_pathGraph.mpr (by decide) : G.Connected)
      |>.induce_of_forall_indepNum_neighborSet_le_one (Set.singleton_nonempty 1) fun v hv ↦ ?_
    have hdv : G.degree v ≤ 1 := by
      fin_cases v
      · decide
      · exact False.elim (hv rfl)
      · decide
    exact (G.indepNum_induce_neighborSet_le_degree v).trans hdv
  exact ⟨hniso, hncut, hadh, hnbr, hind, hdeg, hconn⟩

/-- Triangle `⊤ : SimpleGraph (Fin 3)` witness: every vertex is non-cut with
`vertexAdhesion = neighborComponentCount = indepNum = 1 < 2 = degree`. -/
theorem top_fin_three_witness (v : Fin 3) :
    let G : SimpleGraph (Fin 3) := ⊤
    ¬G.IsCutVertex v ∧ G.vertexAdhesion v = 1 ∧ G.neighborComponentCount v = 1 ∧
      (G.induce (G.neighborSet v)).indepNum = 1 ∧ G.degree v = 2 := by
  intro G
  have hadh : G.vertexAdhesion v = 1 := vertexAdhesion_top_of_nontrivial v
  have hncut : ¬G.IsCutVertex v := vertexAdhesion_le_one_iff_not_isCutVertex.mp (by omega)
  have hnbr : G.neighborComponentCount v = 1 := neighborComponentCount_top_of_nontrivial v
  have hind_ge : 1 ≤ (G.induce (G.neighborSet v)).indepNum := by
    have hle := G.neighborComponentCount_le_indepNum_induce_neighborSet v
    omega
  have hind_le : (G.induce (G.neighborSet v)).indepNum ≤ 1 :=
    indepNum_induce_neighborSet_le_one_iff_isClique.mpr
      (by intro x _ y _ hxy; simp [G, hxy])
  have hind : (G.induce (G.neighborSet v)).indepNum = 1 := by omega
  have hdeg : G.degree v = 2 := by
    rw [complete_graph_degree, Fintype.card_fin]
  exact ⟨hncut, hadh, hnbr, hind, hdeg⟩

/-- Isolated-vertex witness on `⊥ : SimpleGraph (Fin 2)`: every vertex is isolated and non-cut
with adhesion `0`, neighborhood component count `0`, local independence number `0`, and degree
`0`. -/
theorem bot_fin_two_witness (v : Fin 2) :
    let G : SimpleGraph (Fin 2) := ⊥
    G.IsIsolated v ∧ ¬G.IsCutVertex v ∧ G.vertexAdhesion v = 0 ∧
      G.neighborComponentCount v = 0 ∧ (G.induce (G.neighborSet v)).indepNum = 0 ∧
      G.degree v = 0 := by
  intro G
  have hiso : G.IsIsolated v := IsIsolated.bot
  have hadh : G.vertexAdhesion v = 0 := vertexAdhesion_bot v
  have hncut : ¬G.IsCutVertex v := vertexAdhesion_le_one_iff_not_isCutVertex.mp (by omega)
  have hnbr : G.neighborComponentCount v = 0 := neighborComponentCount_bot v
  have hdeg : G.degree v = 0 := bot_degree v
  have hind : (G.induce (G.neighborSet v)).indepNum = 0 := by
    have := G.indepNum_induce_neighborSet_le_degree v
    omega
  exact ⟨hiso, hncut, hadh, hnbr, hind, hdeg⟩

private lemma cycleGraph_four_adj_decide (x y : Fin 4) :
    (cycleGraph 4).Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Four-cycle `cycleGraph 4` witness: every vertex is non-cut with adhesion `1`, while vertex `0`
has `neighborComponentCount = 2` (strict gap `1 < 2`), and deleting the two non-cut vertices
`{0, 2}` simultaneously disconnects the graph. -/
theorem cycleGraph_four_adhesion_witness :
    let G := cycleGraph 4
    (∀ v : Fin 4, ¬G.IsCutVertex v ∧ G.vertexAdhesion v = 1) ∧
      G.neighborComponentCount 0 = 2 ∧
      ¬(G.induce ({(0 : Fin 4), 2}ᶜ : Set (Fin 4))).Preconnected := by
  intro G
  have h01 : G.Adj 0 1 := (cycleGraph_four_adj_decide 0 1).mpr (by simp)
  have h12 : G.Adj 1 2 := (cycleGraph_four_adj_decide 1 2).mpr (by simp)
  have h23 : G.Adj 2 3 := (cycleGraph_four_adj_decide 2 3).mpr (by simp)
  have h30 : G.Adj 3 0 := (cycleGraph_four_adj_decide 3 0).mpr (by simp)
  have hconn_compl : ∀ v : Fin 4, (G.induce ({v}ᶜ : Set (Fin 4))).Preconnected := by
    intro v ⟨a, ha⟩ ⟨b, hb⟩
    rw [reachable_induce_iff]
    fin_cases v <;> fin_cases a <;> fin_cases b
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl hb
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h12 .nil, by simp⟩
    · exact ⟨.cons h12 (.cons h23 .nil), by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h12.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h23 .nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h23.symm (.cons h12.symm .nil), by simp⟩
    · exact ⟨.cons h23.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h30.symm (.cons h23.symm .nil), by simp⟩
    · exact ⟨.cons h30.symm .nil, by simp⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨.cons h23 (.cons h30 .nil), by simp⟩
    · exact absurd rfl hb
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h23 .nil, by simp⟩
    · exact ⟨.cons h30 .nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h23.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h01 .nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h30.symm .nil, by simp⟩
    · exact ⟨.cons h01.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h01.symm (.cons h30.symm .nil), by simp⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact ⟨.cons h30 .nil, by simp⟩
    · exact ⟨.cons h30 (.cons h01 .nil), by simp⟩
    · exact absurd rfl hb
    · exact ⟨.nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h01 .nil, by simp⟩
    · exact ⟨.cons h01 (.cons h12 .nil), by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h01.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h12 .nil, by simp⟩
    · exact absurd rfl hb
    · exact ⟨.cons h12.symm (.cons h01.symm .nil), by simp⟩
    · exact ⟨.cons h12.symm .nil, by simp⟩
    · exact ⟨.nil, by simp⟩
    · exact absurd rfl hb
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl ha
  have hconnG : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h30.symm.reachable
    · exact h01.symm.reachable
    · exact .rfl
    · exact h12.reachable
    · exact h12.reachable.trans h23.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact .rfl
    · exact h23.reachable
    · exact h30.reachable
    · exact h23.symm.reachable.trans h12.symm.reachable
    · exact h23.symm.reachable
    · exact .rfl
  have hall : ∀ v : Fin 4, ¬G.IsCutVertex v ∧ G.vertexAdhesion v = 1 := by
    intro v
    have hpre := hconn_compl v
    obtain ⟨w, hw⟩ := exists_ne v
    have : Nonempty ↑({v}ᶜ : Set (Fin 4)) := ⟨⟨w, Set.mem_compl_singleton_iff.mpr hw⟩⟩
    have hadh : G.vertexAdhesion v = 1 := by
      rw [hconnG.vertexAdhesion_eq, card_connectedComponent_eq_one_iff.mpr ⟨hpre⟩]
    exact ⟨vertexAdhesion_le_one_iff_not_isCutVertex.mp (by omega), hadh⟩
  have hnbr_bot : G.induce (G.neighborSet (0 : Fin 4)) = ⊥ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    change G.Adj 0 x at hx
    change G.Adj 0 y at hy
    rw [cycleGraph_four_adj_decide] at hx hy ⊢
    revert hx hy
    fin_cases x <;> fin_cases y <;> decide
  have hnbr : G.neighborComponentCount 0 = 2 := by
    rw [neighborComponentCount_def, hnbr_bot]
    have heq : ((⊥ : SimpleGraph ↑(G.neighborSet (0 : Fin 4))).ConnectedComponent) ≃
        ↑(G.neighborSet (0 : Fin 4)) :=
      ⟨Quot.lift id fun _ _ h ↦ reachable_bot.mp h,
        (⊥ : SimpleGraph _).connectedComponentMk,
        fun c ↦ c.ind fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    have hset : (G.neighborSet (0 : Fin 4)).toFinset = {1, 3} := by
      ext x
      rw [Set.mem_toFinset, mem_neighborSet, cycleGraph_four_adj_decide]
      fin_cases x <;> simp
    rw [hset]
    decide
  have hdisconn : ¬(G.induce ({(0 : Fin 4), 2}ᶜ : Set (Fin 4))).Preconnected := by
    intro hpre
    have h13 : (G.induce ({(0 : Fin 4), 2}ᶜ : Set (Fin 4))).Reachable
        ⟨1, by simp⟩ ⟨3, by simp⟩ := hpre ⟨1, by simp⟩ ⟨3, by simp⟩
    obtain ⟨p⟩ := h13
    cases p with
    | @cons _ b _ hadj _ =>
      have hGadj : G.Adj 1 b.val := hadj
      rcases b with ⟨b, hb⟩
      have hn13 : ¬G.Adj 1 3 := by
        rw [cycleGraph_four_adj_decide]
        simp
      fin_cases b
      · exact hb (by simp)
      · exact G.loopless.irrefl 1 hGadj
      · exact hb (by simp)
      · exact hn13 hGadj
  exact ⟨hall, hnbr, hdisconn⟩

/-- Four-vertex diamond witness `((⊤ : SimpleGraph (Fin 4)) \ edge 1 3)`: at vertex `0`,
`vertexAdhesion = 1 = neighborComponentCount < indepNum = 2 < degree = 3`. -/
theorem diamond_fin_four_witness :
    let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)) \ edge 1 3
    G.vertexAdhesion 0 = 1 ∧ G.neighborComponentCount 0 = 1 ∧
      (G.induce (G.neighborSet 0)).indepNum = 2 ∧ G.degree 0 = 3 := by
  intro G
  have h01 : G.Adj 0 1 := ⟨by decide, by simp [edge_adj]⟩
  have h02 : G.Adj 0 2 := ⟨by decide, by simp [edge_adj]⟩
  have h03 : G.Adj 0 3 := ⟨by decide, by simp [edge_adj]⟩
  have h12 : G.Adj 1 2 := ⟨by decide, by simp [edge_adj]⟩
  have h23 : G.Adj 2 3 := ⟨by decide, by simp [edge_adj]⟩
  have hn13 : ¬G.Adj 1 3 := by simp [G, edge_adj]
  have hdeg : G.degree 0 = 3 := by
    have hset : G.neighborFinset 0 = {1, 2, 3} := by
      ext x
      fin_cases x <;> simp [mem_neighborFinset, G, edge_adj]
    rw [← card_neighborFinset_eq_degree, hset]
    decide
  have hnbr_conn : (G.induce (G.neighborSet 0)).Connected := by
    have hpre : (G.induce (G.neighborSet 0)).Preconnected := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have hto2 : ∀ z (hz : z ∈ G.neighborSet 0),
          (G.induce (G.neighborSet 0)).Reachable ⟨z, hz⟩ ⟨2, h02⟩ := fun z hz ↦ by
        fin_cases z
        · exact (G.loopless.irrefl 0 hz).elim
        · exact Adj.reachable h12
        · exact .rfl
        · exact Adj.reachable h23.symm
      exact (hto2 a ha).trans (hto2 b hb).symm
    exact { preconnected := hpre, nonempty := ⟨⟨2, h02⟩⟩ }
  have hnbr : G.neighborComponentCount 0 = 1 := by
    rw [neighborComponentCount_def, card_connectedComponent_eq_one_iff.mpr hnbr_conn]
  have hniso : ¬G.IsIsolated 0 := (G.degree_pos 0).mp (by rw [hdeg]; decide)
  have hadh_ge : 1 ≤ G.vertexAdhesion 0 := one_le_vertexAdhesion_iff_not_isIsolated.mpr hniso
  have hadh_le : G.vertexAdhesion 0 ≤ 1 :=
    (G.vertexAdhesion_le_neighborComponentCount 0).trans hnbr.le
  have hadh : G.vertexAdhesion 0 = 1 := by omega
  have hind_ge : 2 ≤ (G.induce (G.neighborSet 0)).indepNum := by
    let p₁ : ↑(G.neighborSet 0) := ⟨1, h01⟩
    let p₃ : ↑(G.neighborSet 0) := ⟨3, h03⟩
    have hne : p₁ ≠ p₃ := fun h ↦ by
      have hval : (1 : Fin 4) = 3 := congrArg Subtype.val h
      revert hval
      decide
    have hindep : (G.induce (G.neighborSet 0)).IsIndepSet (({p₁, p₃} : Finset _) : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hn13
      · exact fun h ↦ hn13 h.symm
      · exact (hxy rfl).elim
    have hcard := hindep.card_le_indepNum
    rwa [Finset.card_pair hne] at hcard
  have hind_le : (G.induce (G.neighborSet 0)).indepNum ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := G.induce (G.neighborSet 0))
    have h3 : 3 ≤ s.card := by rw [hs.card_eq]; omega
    have hsub : s ⊆ (Finset.univ : Finset ↑(G.neighborSet 0)) := Finset.subset_univ s
    have hcard_univ : (Finset.univ : Finset ↑(G.neighborSet 0)).card = 3 := by
      rw [Finset.card_univ, card_neighborSet_eq_degree, hdeg]
    have hs_univ : s = Finset.univ := Finset.eq_of_subset_of_card_le hsub (by omega)
    have h1mem : (⟨1, h01⟩ : ↑(G.neighborSet 0)) ∈ s := hs_univ ▸ Finset.mem_univ _
    have h2mem : (⟨2, h02⟩ : ↑(G.neighborSet 0)) ∈ s := hs_univ ▸ Finset.mem_univ _
    have hne12 : (⟨1, h01⟩ : ↑(G.neighborSet 0)) ≠ ⟨2, h02⟩ := fun h ↦ by
      have hval : (1 : Fin 4) = 2 := congrArg Subtype.val h
      revert hval
      decide
    exact hs.isIndepSet h1mem h2mem hne12 h12
  have hind : (G.induce (G.neighborSet 0)).indepNum = 2 := by omega
  exact ⟨hadh, hnbr, hind, hdeg⟩

end Witnesses

end SimpleGraph

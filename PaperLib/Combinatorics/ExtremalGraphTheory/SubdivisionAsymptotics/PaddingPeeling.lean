module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Data.Nat.Choose.Basic

/-!
# Linear Hypergraph Padding, Peeling, and Heavy/Light Dichotomy

Reusable building blocks under standard Lean axioms for the Conlon–Janzer–Lee Turán theorem
(`SubdivisionAsymptotics`):
1. Padding vertices of degree `2 ≤ d_H(b) ≤ r` in a `C_4`-free bipartite graph `H` into a linear
   `r`-uniform hypergraph `padHypergraph` (`highDegPart`, `padEdge`).
2. Minimum-degree peeling + Max-Cut bipartite extraction (`exists_bipartite_peel_edges`) and greedy
   embedding of degree-`≤ 1` `B`-vertices (`embed_H_of_peel_and_b2`,
   `card_edgeFinset_le_of_highDegPart_empty`, `embed_H_of_heavy_clique`).
3. The `K_v^{(r)}`-free non-heavy subset bound (`card_nonHeavy_ge_of_cliqueFree`), high-degree
   pruning of `Y`, linear-size core `X'`, and `H_light` subset density (`light_density_and_xPrime`).

## Main declarations

* `SimpleGraph.highDegPart`, `SimpleGraph.PadVert`, `SimpleGraph.padNbrs`,
  `SimpleGraph.padDummies`, `SimpleGraph.padEdge`, `SimpleGraph.padHypergraph`,
  `SimpleGraph.padHypergraph_linear`, `SimpleGraph.padEdge_injective`,
  `SimpleGraph.card_le_card_padVert`, `SimpleGraph.le_card_padVert_of_nonempty`,
  `SimpleGraph.card_edges_padHypergraph`
* `SimpleGraph.commonNeighborsY`, `SimpleGraph.heavyEdges`
* `SimpleGraph.exists_bipartite_peel_edges`, `SimpleGraph.embed_H_of_peel_and_b2`,
  `SimpleGraph.card_edgeFinset_le_of_highDegPart_empty`, `SimpleGraph.embed_H_of_heavy_clique`
* `SimpleGraph.light_density_and_xPrime`

## References

* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset TauCeti

namespace SimpleGraph

/-! ### 1. Linear Hypergraph Padding -/

section Padding

/-- The subset of vertices in `B` having degree at least `2` in `H`. -/
def highDegPart {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (B : Finset W) : Finset W :=
  B.filter fun y ↦ 2 ≤ H.degree y

/-- Definitional unfolding of `highDegPart`. -/
lemma highDegPart_def {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (B : Finset W) : highDegPart H B = B.filter fun y ↦ 2 ≤ H.degree y := rfl

/-- Membership characterization for `highDegPart H B`. -/
@[simp, grind =] lemma mem_highDegPart {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {B : Finset W} {y : W} :
    y ∈ highDegPart H B ↔ y ∈ B ∧ 2 ≤ H.degree y := by
  rw [highDegPart_def, Finset.mem_filter]

/-- Padded vertex type `A ⊔ ⨆_{b ∈ highDegPart H B} Fin (r - H.degree b)` for `H`. -/
abbrev PadVert {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) (r : ℕ) : Type _ :=
  {a : W // a ∈ A} ⊕ Σ b : {b : W // b ∈ highDegPart H B}, Fin (r - H.degree b.val)

/-- Left-side vertices of `PadVert` corresponding to `H`-neighbors in `A` of
`b ∈ highDegPart H B`. -/
def padNbrs {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B : Finset W} (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) (r : ℕ) (b : {b : W // b ∈ highDegPart H B}) :
    Finset (PadVert H A B r) :=
  (H.neighborFinset b.val).attach.map
    ⟨fun a ↦ Sum.inl ⟨a.val, by
      have hadj := (H.mem_neighborFinset b.val a.val).mp a.property
      have hbB := (mem_highDegPart H).mp b.property |>.1
      rcases hbip b.val a.val hadj with ⟨hbA, _⟩ | ⟨_, haA⟩
      · exact absurd hbA (Finset.disjoint_right.mp hdisj hbB)
      · exact haA⟩, fun _ _ h ↦ by
        have h' := Sum.inl.inj h
        exact Subtype.ext (congrArg (Subtype.val : {a : W // a ∈ A} → W) h')⟩

/-- Private dummy vertices of `PadVert` attached to `b ∈ highDegPart H B`. -/
def padDummies {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) (r : ℕ) (b : {b : W // b ∈ highDegPart H B}) :
    Finset (PadVert H A B r) :=
  Finset.univ.map ⟨fun i ↦ Sum.inr ⟨b, i⟩, fun _ _ h ↦
    eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2⟩

/-- Padded `r`-element hyperedge in `Fin |PadVert|` associated with `b ∈ highDegPart H B`. -/
def padEdge {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B : Finset W} (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) (r : ℕ)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    (b : {b : W // b ∈ highDegPart H B}) :
    Finset (Fin (Fintype.card (PadVert H A B r))) :=
  (padNbrs H hbip hdisj r b ∪ padDummies H A B r b).map eV.symm.toEmbedding

/-- Definitional unfolding of `padEdge`. -/
lemma padEdge_def {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B : Finset W} (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) (r : ℕ)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    (b : {b : W // b ∈ highDegPart H B}) :
    padEdge H hbip hdisj r eV b =
      (padNbrs H hbip hdisj r b ∪ padDummies H A B r b).map eV.symm.toEmbedding := rfl

/-- Any `H`-neighbor `a ∈ A` of `b ∈ highDegPart H B` has its left vertex in `padEdge`. -/
lemma symm_inl_mem_padEdge {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) (r : ℕ)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    {a : {a : W // a ∈ A}} {b : {b : W // b ∈ highDegPart H B}} (hadj : H.Adj a.val b.val) :
    eV.symm (Sum.inl a) ∈ padEdge H hbip hdisj r eV b := by
  rw [padEdge_def, Finset.mem_map]
  refine ⟨Sum.inl a, Finset.mem_union_left _ (Finset.mem_map.mpr
    ⟨⟨a.val, (H.mem_neighborFinset b.val a.val).mpr hadj.symm⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩

/-- Every padded hyperedge `padEdge` has cardinality `r`. -/
lemma card_padEdge {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B : Finset W} (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    (b : {b : W // b ∈ highDegPart H B}) :
    #(padEdge H hbip hdisj r eV b) = r := by
  have hd : Disjoint (padNbrs H hbip hdisj r b) (padDummies H A B r b) := by
    rw [Finset.disjoint_left]; rintro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, hEq⟩; cases hEq
  rw [padEdge, Finset.card_map, Finset.card_union_of_disjoint hd, padNbrs, padDummies,
    Finset.card_map, Finset.card_map, Finset.card_attach, H.card_neighborFinset_eq_degree,
    Finset.card_univ, Fintype.card_fin]
  have hle := hdeg b.val ((mem_highDegPart H).mp b.property).1; omega

/-- Linear `r`-uniform hypergraph obtained by padding `H` on `highDegPart H B`. -/
def padHypergraph {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {A B : Finset W} (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r) :
    UniformHypergraph r (Fin (Fintype.card (PadVert H A B r))) where
  edges := Finset.univ.image (padEdge H hbip hdisj r eV)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩; exact card_padEdge H hbip hdisj hdeg eV b

/-- Edge membership characterization for `padHypergraph`. -/
@[simp, grind =] lemma mem_edges_padHypergraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    {e : Finset (Fin (Fintype.card (PadVert H A B r)))} :
    e ∈ (padHypergraph H hbip hdisj hdeg eV).edges ↔
      ∃ b : {b : W // b ∈ highDegPart H B}, padEdge H hbip hdisj r eV b = e := by
  simp [padHypergraph]

private lemma padEdge_inter_card_le_one {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hfree : (cycleGraph 4).Free H)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    {b₁ b₂ : {b : W // b ∈ highDegPart H B}} (hbne : b₁ ≠ b₂) :
    #(padEdge H hbip hdisj r eV b₁ ∩ padEdge H hbip hdisj r eV b₂) ≤ 1 := by
  classical
  have getInl : ∀ {x}, x ∈ padEdge H hbip hdisj r eV b₁ ∩ padEdge H hbip hdisj r eV b₂ →
      ∃ a : {a : W // a ∈ A}, eV x = Sum.inl a ∧ a.val ∈ H.neighborFinset b₁.val ∩
        H.neighborFinset b₂.val := fun {x} hx ↦ by
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rw [padEdge_def] at h1 h2
    rcases Finset.mem_map.mp h1 with ⟨y₁, hy₁, hy₁_eq⟩
    rcases Finset.mem_map.mp h2 with ⟨y₂, hy₂, hy₂_eq⟩
    have hy₁' : y₁ = eV x := eV.symm_apply_eq.mp hy₁_eq
    have hy₂' : y₂ = eV x := eV.symm_apply_eq.mp hy₂_eq
    rcases Finset.mem_union.mp hy₁ with h1a | h1d <;>
      rcases Finset.mem_union.mp hy₂ with h2a | h2d
    · rcases Finset.mem_map.mp h1a with ⟨a₁, _, ha₁⟩
      rcases Finset.mem_map.mp h2a with ⟨a₂, _, ha₂⟩
      have hEq12 : a₁.val = a₂.val :=
        congrArg Subtype.val (Sum.inl.inj ((ha₁.trans hy₁').trans (ha₂.trans hy₂').symm))
      exact ⟨_, (ha₁.trans hy₁').symm, Finset.mem_inter.mpr ⟨a₁.property, hEq12 ▸ a₂.property⟩⟩
    · rcases Finset.mem_map.mp h1a with ⟨_, _, ha₁⟩
      rcases Finset.mem_map.mp h2d with ⟨_, _, hd₂⟩
      exact absurd ((ha₁.trans hy₁').trans (hd₂.trans hy₂').symm) (by simp)
    · rcases Finset.mem_map.mp h1d with ⟨_, _, hd₁⟩
      rcases Finset.mem_map.mp h2a with ⟨_, _, ha₂⟩
      exact absurd ((hd₁.trans hy₁').trans (ha₂.trans hy₂').symm) (by simp)
    · rcases Finset.mem_map.mp h1d with ⟨_, _, hd₁⟩
      rcases Finset.mem_map.mp h2d with ⟨_, _, hd₂⟩
      exact absurd (Sigma.ext_iff.mp
        (Sum.inr.inj ((hd₁.trans hy₁').trans (hd₂.trans hy₂').symm))).1 hbne
  have hle : #(padEdge H hbip hdisj r eV b₁ ∩ padEdge H hbip hdisj r eV b₂) ≤
      #(H.neighborFinset b₁.val ∩ H.neighborFinset b₂.val) :=
    Finset.card_le_card_of_injOn (fun x ↦ match eV x with | .inl a => a.val | .inr _ => b₁.val)
      (fun x hx ↦ by obtain ⟨a, ha, hm⟩ := getInl hx; simpa [ha] using hm)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        obtain ⟨a₁, ha₁, _⟩ := getInl hx₁; obtain ⟨a₂, ha₂, _⟩ := getInl hx₂
        simp only [ha₁, ha₂] at hEq
        exact eV.injective (ha₁.trans ((congrArg Sum.inl (Subtype.ext hEq)).trans ha₂.symm)))
  exact hle.trans (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree
    (Subtype.coe_ne_coe.mpr hbne))

/-- When `H` is `C_4`-free, `padHypergraph` is linear: distinct hyperedges share at most `1`
vertex. -/
theorem padHypergraph_linear {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r) :
    ∀ e₁ ∈ (padHypergraph H hbip hdisj hdeg eV).edges,
      ∀ e₂ ∈ (padHypergraph H hbip hdisj hdeg eV).edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 := by
  intro e₁ he₁ e₂ he₂ hne
  rcases (mem_edges_padHypergraph H hbip hdisj hdeg eV).mp he₁ with ⟨b₁, rfl⟩
  rcases (mem_edges_padHypergraph H hbip hdisj hdeg eV).mp he₂ with ⟨b₂, rfl⟩
  exact padEdge_inter_card_le_one H hbip hdisj hfree eV (fun h ↦ hne (congrArg _ h))

/-- When `2 ≤ r` and `H` is `C_4`-free, `padEdge` is injective on `highDegPart H B`. -/
theorem padEdge_injective {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r) :
    Function.Injective (padEdge H hbip hdisj r eV) := by
  intro b₁ b₂ hEq; by_contra hbne
  have h1 := padEdge_inter_card_le_one H hbip hdisj hfree eV hbne
  rw [hEq, Finset.inter_self, card_padEdge H hbip hdisj hdeg eV b₂] at h1; omega

/-- The number of padded vertices `|PadVert H A B r|` is at least `#A`. -/
lemma card_le_card_padVert {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Finset W) (r : ℕ) :
    #A ≤ Fintype.card (PadVert H A B r) := by
  classical
  simpa only [Fintype.card_coe] using
    Fintype.card_le_of_injective (fun a : {a : W // a ∈ A} ↦ (Sum.inl a : PadVert H A B r))
      fun _ _ h ↦ Sum.inl.inj h

/-- If `highDegPart H B` is nonempty, then `r ≤ |PadVert H A B r|`. -/
lemma le_card_padVert_of_nonempty {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hne : (highDegPart H B).Nonempty) :
    r ≤ Fintype.card (PadVert H A B r) := by
  classical
  obtain ⟨b, hb⟩ := hne
  let eV := (Fintype.equivFin (PadVert H A B r)).symm
  calc r = #(padEdge H hbip hdisj r eV ⟨b, hb⟩) := (card_padEdge H hbip hdisj hdeg eV ⟨b, hb⟩).symm
    _ ≤ Fintype.card (Fin (Fintype.card (PadVert H A B r))) := Finset.card_le_univ _
    _ = Fintype.card (PadVert H A B r) := Fintype.card_fin _

/-- When `2 ≤ r` and `H` is `C_4`-free, `padHypergraph` has `#(highDegPart H B)` edges. -/
theorem card_edges_padHypergraph {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {A B : Finset W}
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hdisj : Disjoint A B) {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r) :
    #(padHypergraph H hbip hdisj hdeg eV).edges = #(highDegPart H B) := by
  classical
  dsimp only [padHypergraph]
  rw [Finset.card_image_of_injective _ (padEdge_injective H hbip hdisj hr hdeg hfree eV),
    Finset.card_univ, Fintype.card_coe]

end Padding

/-! ### 2. Peeling, Max-Cut Bipartite Extraction, and Greedy Embedding -/

section PeelingAndEmbed

private lemma card_edgeFinset_filter_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {x : V} (hx : x ∈ U) :
    #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U.erase x) +
        #(U.filter fun w ↦ G.Adj x w) =
      #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U) := by
  let E := G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U
  let E' := G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U.erase x
  have hsub : E' ⊆ E := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨heG, hz⟩
    exact Finset.mem_filter.mpr ⟨heG, fun z hze ↦ Finset.mem_of_mem_erase (hz z hze)⟩
  have hbij : #(E \ E') = #(U.filter fun w ↦ G.Adj x w) := by
    refine (Finset.card_bij (fun w _ ↦ s(x, w)) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun e he ↦ ?_)).symm
    · rcases Finset.mem_filter.mp hw with ⟨hwU, hxw⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxw, fun z hz ↦ ?_⟩,
        fun hE' ↦ Finset.notMem_erase x U ((Finset.mem_filter.mp hE').2 x (Sym2.mem_mk_left x w))⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hEq₁, hEq₂⟩
      · rfl
      · exact hEq₂.trans hEq₁
    · rcases Finset.mem_sdiff.mp he with ⟨heE, heE'⟩
      rcases Finset.mem_filter.mp heE with ⟨heG, heU⟩
      have hx_e : x ∈ e := by
        by_contra hxnot
        exact heE' (Finset.mem_filter.mpr ⟨heG, fun z hz ↦
          Finset.mem_erase.mpr ⟨fun hzx ↦ hxnot (hzx ▸ hz), heU z hz⟩⟩)
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases Sym2.mem_iff.mp hx_e with rfl | rfl
        · exact ⟨v, Finset.mem_filter.mpr
            ⟨heU v (Sym2.mem_mk_right x v), mem_edgeFinset.mp heG⟩, rfl⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨heU u (Sym2.mem_mk_left u x),
            (mem_edgeFinset.mp heG).symm⟩, Sym2.eq_swap⟩
  rw [← hbij, add_comm, Finset.card_sdiff_add_card_eq_card hsub]

private lemma exists_subset_peel_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    #G.edgeFinset ≤ D * Fintype.card V ∨
      ∃ T : Finset V, T.Nonempty ∧
        (∀ x ∈ T, D ≤ #(T.filter fun w ↦ G.Adj x w)) ∧
        #G.edgeFinset ≤ #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ T) +
          D * Fintype.card V := by
  classical
  by_cases hle : #G.edgeFinset ≤ D * Fintype.card V
  · exact Or.inl hle
  · right
    have hpeel : ∀ U : Finset V,
        #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U) + D * (Fintype.card V - #U) ≥
          #G.edgeFinset →
        ∃ T ⊆ U, T.Nonempty ∧ (∀ x ∈ T, D ≤ #(T.filter fun w ↦ G.Adj x w)) ∧
          #G.edgeFinset ≤ #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ T) +
            D * Fintype.card V := by
      intro U
      induction hn : U.card using Nat.strongRecOn generalizing U with
      | ind n ih =>
        intro hinv
        rw [← hn] at hinv
        by_cases hU : U.Nonempty
        · by_cases hall : ∀ x ∈ U, D ≤ #(U.filter fun w ↦ G.Adj x w)
          · exact ⟨U, Finset.Subset.rfl, hU, hall, hinv.trans
              (Nat.add_le_add_left (Nat.mul_le_mul_left D (Nat.sub_le _ _)) _)⟩
          · push Not at hall; obtain ⟨x, hxU, hxdeg⟩ := hall
            have hsplit := card_edgeFinset_filter_erase_add G U hxU
            have hcard_er : #(U.erase x) = #U - 1 := Finset.card_erase_of_mem hxU
            have hpos : 1 ≤ #U := Finset.card_pos.mpr hU
            have hU_le : #U ≤ Fintype.card V := Finset.card_le_univ U
            have hinv' : #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ U.erase x) +
                D * (Fintype.card V - #(U.erase x)) ≥ #G.edgeFinset := by
              rw [show Fintype.card V - #(U.erase x) = (Fintype.card V - #U) + 1 by omega,
                Nat.mul_add, mul_one]; omega
            obtain ⟨T, hTU, hTne, hTdeg, hTedge⟩ := ih #(U.erase x) (by omega) (U.erase x) rfl hinv'
            exact ⟨T, hTU.trans (Finset.erase_subset x U), hTne, hTdeg, hTedge⟩
        · exfalso; rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
          have hE0 : (G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ (∅ : Finset V)) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ h; induction e using Sym2.inductionOn with
              | _ u v => exact h u (Sym2.mem_mk_left u v)
          simp only [hE0, Finset.card_empty, zero_add, Nat.sub_zero] at hinv; omega
    obtain ⟨T, _, hTne, hTdeg, hTedge⟩ := hpeel Finset.univ (by simp)
    exact ⟨T, hTne, hTdeg, hTedge⟩

/-- **Peeling + Max-Cut Bipartite Extraction**: either `|E(G)| ≤ D * |V(G)|`, or `G` contains a
nonempty vertex core `T` of minimum internal degree `≥ D` and a bipartite subgraph `G₁ ≤ G` on
`T = X ⊔ Y` with `|E(G)| ≤ 2 * |E(G₁)| + D * |V(G)|`. -/
theorem exists_bipartite_peel_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    #G.edgeFinset ≤ D * Fintype.card V ∨
      ∃ (T X Y : Finset V) (G₁ : SimpleGraph V),
        T.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = T ∧ G₁ ≤ G ∧
        G₁.IsBipartiteWith (X : Set V) (Y : Set V) ∧
        (∀ x ∈ T, D ≤ #(T.filter fun w ↦ G.Adj x w)) ∧
        ∀ [DecidableRel G₁.Adj], #G.edgeFinset ≤ 2 * #G₁.edgeFinset + D * Fintype.card V := by
  classical
  rcases exists_subset_peel_edges G D with hle | ⟨T, hTne, hTdeg, hTedge⟩
  · exact Or.inl hle
  · right
    let G₀ : SimpleGraph T := G.induce (T : Set V)
    have hG₀_card : #G₀.edgeFinset =
        #(G.edgeFinset.filter fun e : Sym2 V ↦ ∀ z ∈ e, z ∈ T) := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
      · induction e using Sym2.inductionOn with
        | _ u v =>
          refine Finset.mem_filter.mpr ⟨?_, fun z hz ↦ ?_⟩
          · change s(u.val, v.val) ∈ G.edgeFinset
            exact (mem_edgeFinset (G := G)).mpr ((mem_edgeFinset (G := G₀)).mp he)
          · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Subtype.prop _
      · rcases Finset.mem_filter.mp he with ⟨heG, heT⟩
        induction e using Sym2.inductionOn with
        | _ u v =>
          exact ⟨s(⟨u, heT u (Sym2.mem_mk_left u v)⟩, ⟨v, heT v (Sym2.mem_mk_right u v)⟩),
            (mem_edgeFinset (G := G₀)).mpr ((mem_edgeFinset (G := G)).mp heG), rfl⟩
    obtain ⟨H₁, _, hH₁le, hH₁bip, hH₁card⟩ := exists_isBipartite_le_two_mul_card_edgeFinset_ge G₀
    obtain ⟨s, t, hst⟩ := hH₁bip.exists_isBipartiteWith
    let G₁ : SimpleGraph V :=
      { Adj := fun u v ↦ ∃ (hu : u ∈ T) (hv : v ∈ T), H₁.Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨fun u ⟨hu, _, h⟩ ↦ H₁.loopless.irrefl ⟨u, hu⟩ h⟩ }
    let X : Finset V := T.filter fun u ↦ ∃ hu : u ∈ T, (⟨u, hu⟩ : T) ∈ s
    let Y : Finset V := T \ X
    have hG₁_card : ∀ [DecidableRel G₁.Adj], #G₁.edgeFinset = #H₁.edgeFinset := by
      intro _
      refine (Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)).symm
      · induction e using Sym2.inductionOn with
        | _ u v => exact mem_edgeFinset.mpr ⟨u.property, v.property, mem_edgeFinset.mp he⟩
      · have he' : e ∈ G₁.edgeSet := mem_edgeFinset.mp he
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨hu, hv, hadj⟩ := he'
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr hadj, rfl⟩
    refine ⟨T, X, Y, G₁, hTne, Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ T),
      fun _ _ ⟨_, _, hadj⟩ ↦ hH₁le hadj, ⟨Finset.disjoint_coe.mpr Finset.disjoint_sdiff, ?_⟩,
      hTdeg, fun [DecidableRel G₁.Adj] ↦ hTedge.trans
        (Nat.add_le_add_right (by rw [hG₁_card, ← hG₀_card]; exact hH₁card) _)⟩
    intro u v ⟨hu, hv, hadj⟩
    rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hu, hu, hus⟩),
        Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hv, fun hvX ↦
          Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp hvX).2.choose_spec hvt⟩)⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hu, fun huX ↦
          Set.disjoint_left.mp hst.disjoint (Finset.mem_filter.mp huX).2.choose_spec hut⟩),
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hv, hv, hvs⟩)⟩

private lemma greedy_extend_deg_le_one {W V : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (hTne : T.Nonempty) (hdegT : ∀ x ∈ T, Fintype.card W ≤ #(T.filter fun w ↦ G.Adj x w))
    (U₀ : Finset W) (g₀ : W → V) (hg₀_inj : Set.InjOn g₀ (U₀ : Set W))
    (hg₀_T : ∀ w ∈ U₀, g₀ w ∈ T) (hg₀_adj : ∀ u ∈ U₀, ∀ v ∈ U₀, H.Adj u v → G.Adj (g₀ u) (g₀ v))
    (hlow : ∀ b ∈ Finset.univ \ U₀, H.degree b ≤ 1 ∧ ∀ u, H.Adj b u → u ∈ U₀) :
    H ⊑ G := by
  classical
  have hex : ∀ S : Finset W, S ⊆ Finset.univ \ U₀ →
      ∃ g : W → V, Set.InjOn g ((U₀ ∪ S : Finset W) : Set W) ∧ (∀ w ∈ U₀ ∪ S, g w ∈ T) ∧
        (∀ u ∈ U₀ ∪ S, ∀ v ∈ U₀ ∪ S, H.Adj u v → G.Adj (g u) (g v)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨g₀, by simpa using hg₀_inj, by simpa using hg₀_T, by simpa using hg₀_adj⟩
    | @insert b S hbS ih =>
      intro hSsub
      rcases Finset.mem_sdiff.mp (hSsub (Finset.mem_insert_self b S)) with ⟨_, hbU₀⟩
      obtain ⟨g, hginj, hgT, hgadj⟩ := ih ((Finset.subset_insert b S).trans hSsub)
      let U := U₀ ∪ S
      have hbU : b ∉ U := fun h ↦ (Finset.mem_union.mp h).elim hbU₀ hbS
      have hU_lt : #U < Fintype.card W := by
        have hle := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ U, hbU⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at hle
        have hposW := Fintype.card_pos_iff.mpr ⟨b⟩; omega
      let used := U.image g
      have hused_lt : #used < Fintype.card W := Finset.card_image_le.trans_lt hU_lt
      obtain ⟨hbdeg, hb_nbr⟩ := hlow b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbU₀⟩)
      have hex_y : ∃ y ∈ T, y ∉ used ∧ ∀ u ∈ U, H.Adj b u → G.Adj y (g u) := by
        by_cases h0 : H.degree b = 0
        · obtain ⟨x₀, hx₀⟩ := hTne
          have hTlt : #used < #T := hused_lt.trans_le
            ((hdegT x₀ hx₀).trans (Finset.card_le_card (Finset.filter_subset _ T)))
          obtain ⟨y, hy⟩ := Finset.nonempty_of_ne_empty (s := T \ used) fun hEmp ↦ by
            have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
            omega
          rcases Finset.mem_sdiff.mp hy with ⟨hyT, hyu⟩
          refine ⟨y, hyT, hyu, fun u _ hub ↦ ?_⟩
          have hpos : 0 < H.degree b := by
            rw [← H.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset b u).mpr hub⟩
          omega
        · have h1 : H.degree b = 1 := by omega
          rw [← H.card_neighborFinset_eq_degree] at h1
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
          have hab : H.Adj b a :=
            (H.mem_neighborFinset b a).mp (ha_eq ▸ Finset.mem_singleton_self a)
          let nbrs := T.filter fun w ↦ G.Adj (g a) w
          have hne : (nbrs \ used).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            have hle := (hused_lt.trans_le (hdegT (g a)
              (hgT a (Finset.mem_union_left S (hb_nbr a hab))))).trans_le
              (Finset.card_le_card hemp)
            omega
          obtain ⟨y, hy⟩ := hne
          rcases Finset.mem_sdiff.mp hy with ⟨hyn, hyu⟩
          rcases Finset.mem_filter.mp hyn with ⟨hyT, hadj⟩
          refine ⟨y, hyT, hyu, fun u _ hub ↦ ?_⟩
          have hu_mem : u ∈ H.neighborFinset b := (H.mem_neighborFinset b u).mpr hub
          rw [ha_eq, Finset.mem_singleton] at hu_mem; subst hu_mem; exact hadj.symm
      obtain ⟨y, hyT, hyused, hyadj⟩ := hex_y
      let g' := Function.update g b y
      have hg'_eq : ∀ w ∈ U, g' w = g w := fun w hw ↦
        Function.update_of_ne (by rintro rfl; exact hbU hw) y g
      have hunion : U₀ ∪ insert b S = insert b U := by
        ext x; simp only [U, Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨g', ?_, ?_, ?_⟩
      · rw [hunion, Finset.coe_insert]; intro u hu v hv hEq
        rcases Set.mem_insert_iff.mp hu with rfl | huU <;>
          rcases Set.mem_insert_iff.mp hv with rfl | hvU
        · rfl
        · rw [hg'_eq v (Finset.mem_coe.mp hvU)] at hEq
          simp only [g', Function.update_self] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_coe.mp hvU)) hyused
        · rw [hg'_eq u (Finset.mem_coe.mp huU)] at hEq
          simp only [g', Function.update_self] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_coe.mp huU)) hyused
        · rw [hg'_eq u (Finset.mem_coe.mp huU), hg'_eq v (Finset.mem_coe.mp hvU)] at hEq
          exact hginj huU hvU hEq
      · intro w hw; rw [hunion, Finset.mem_insert] at hw
        rcases hw with rfl | hwU
        · simpa [g'] using hyT
        · rw [hg'_eq w hwU]; exact hgT w hwU
      · intro u hu v hv huv; rw [hunion, Finset.mem_insert] at hu hv
        rcases hu with rfl | huU <;> rcases hv with rfl | hvU
        · exact absurd huv (H.loopless.irrefl _)
        · rw [hg'_eq v hvU]; simp only [g', Function.update_self]; exact hyadj v hvU huv
        · rw [hg'_eq u huU]; simp only [g', Function.update_self]
          exact (hyadj u huU huv.symm).symm
        · rw [hg'_eq u huU, hg'_eq v hvU]; exact hgadj u huU v hvU huv
  obtain ⟨g, hginj, _, hgadj⟩ := hex (Finset.univ \ U₀) Finset.Subset.rfl
  have hall : U₀ ∪ (Finset.univ \ U₀) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [hall, Finset.coe_univ, Set.injOn_univ] at hginj
  exact ⟨⟨⟨g, fun {u v} huv ↦ hgadj u (by rw [hall]; exact Finset.mem_univ u)
    v (by rw [hall]; exact Finset.mem_univ v) huv⟩, hginj⟩⟩

/-- Extend injective partial embeddings of `A` into `X` and `highDegPart H B` into `Y` (preserving
edges along `G₁ ≤ G`) to a full copy `H ⊑ G` inside a core `T = X ∪ Y` of minimum degree
`≥ #A + #B`. -/
theorem embed_H_of_peel_and_b2 {W V : Type*} [Fintype W] [DecidableEq W]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hdisjW : Disjoint A B) (hunivW : A ∪ B = Finset.univ)
    (hbipW : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {T X Y : Finset V} {G₁ G : SimpleGraph V} [DecidableRel G.Adj]
    (hTne : T.Nonempty) (hdisj : Disjoint X Y) (hXY : X ∪ Y = T) (hG₁G : G₁ ≤ G)
    (hdegT : ∀ x ∈ T, #A + #B ≤ #(T.filter fun w ↦ G.Adj x w))
    (fA : {a : W // a ∈ A} → V) (hfA_mem : ∀ a, fA a ∈ X) (hfA_inj : Function.Injective fA)
    (fB₂ : {b : W // b ∈ highDegPart H B} → V) (hfBMem : ∀ b, fB₂ b ∈ Y)
    (hfBInj : Function.Injective fB₂)
    (hadj₂ : ∀ (a : {a : W // a ∈ A}) (b : {b : W // b ∈ highDegPart H B}),
      H.Adj a.val b.val → G₁.Adj (fA a) (fB₂ b)) :
    H ⊑ G := by
  classical
  let B₂ := highDegPart H B
  have hB₂_sub : B₂ ⊆ B := Finset.filter_subset _ B
  have hdisjAB₂ : Disjoint A B₂ := hdisjW.mono_right hB₂_sub
  let g₀ : W → V := fun w ↦
    if ha : w ∈ A then fA ⟨w, ha⟩ else if hb : w ∈ B₂ then fB₂ ⟨w, hb⟩ else hTne.choose
  have hdegW : ∀ x ∈ T, Fintype.card W ≤ #(T.filter fun w ↦ G.Adj x w) := by
    simpa only [← Finset.card_univ, ← hunivW, Finset.card_union_of_disjoint hdisjW] using hdegT
  refine greedy_extend_deg_le_one H G T hTne hdegW (A ∪ B₂) g₀ ?_ ?_ ?_ ?_
  · intro u hu v hv hEq
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huA | huB <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvA | hvB
    · simp only [g₀, huA, hvA, ↓reduceDIte] at hEq; exact congrArg Subtype.val (hfA_inj hEq)
    · have hvA : v ∉ A := Finset.disjoint_right.mp hdisjAB₂ hvB
      simp only [g₀, huA, hvA, hvB, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ hfA_mem ⟨u, huA⟩) (Finset.disjoint_right.mp hdisj (hfBMem ⟨v, hvB⟩))
    · have huA : u ∉ A := Finset.disjoint_right.mp hdisjAB₂ huB
      simp only [g₀, huA, huB, hvA, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ hfBMem ⟨u, huB⟩) (Finset.disjoint_left.mp hdisj (hfA_mem ⟨v, hvA⟩))
    · have huA : u ∉ A := Finset.disjoint_right.mp hdisjAB₂ huB
      have hvA : v ∉ A := Finset.disjoint_right.mp hdisjAB₂ hvB
      simp only [g₀, huA, huB, hvA, hvB, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfBInj hEq)
  · intro w hw; rcases Finset.mem_union.mp hw with hwA | hwB
    · simp only [g₀, hwA, ↓reduceDIte]; rw [← hXY]; exact Finset.mem_union_left Y (hfA_mem ⟨w, hwA⟩)
    · have hwA : w ∉ A := Finset.disjoint_right.mp hdisjAB₂ hwB
      simp only [g₀, hwA, hwB, ↓reduceDIte]
      rw [← hXY]; exact Finset.mem_union_right X (hfBMem ⟨w, hwB⟩)
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with huA | huB <;>
      rcases Finset.mem_union.mp hv with hvA | hvB
    · exfalso; rcases hbipW u v huv with ⟨_, hvB⟩ | ⟨huB, _⟩
      · exact Finset.disjoint_left.mp hdisjW hvA hvB
      · exact Finset.disjoint_left.mp hdisjW huA huB
    · have hvA : v ∉ A := Finset.disjoint_right.mp hdisjAB₂ hvB
      simp only [g₀, huA, hvA, hvB, ↓reduceDIte]; exact hG₁G (hadj₂ ⟨u, huA⟩ ⟨v, hvB⟩ huv)
    · have huA : u ∉ A := Finset.disjoint_right.mp hdisjAB₂ huB
      simp only [g₀, huA, huB, hvA, ↓reduceDIte]; exact hG₁G (hadj₂ ⟨v, hvA⟩ ⟨u, huB⟩ huv.symm).symm
    · exfalso; rcases hbipW u v huv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact Finset.disjoint_left.mp hdisjW huA (hB₂_sub huB)
      · exact Finset.disjoint_left.mp hdisjW hvA (hB₂_sub hvB)
  · intro b hb; rcases Finset.mem_sdiff.mp hb with ⟨_, hbnot⟩
    have hbA : b ∉ A := fun h ↦ hbnot (Finset.mem_union_left B₂ h)
    have hbB : b ∈ B := ((Finset.mem_union.mp (hunivW ▸ Finset.mem_univ b)).resolve_left hbA)
    refine ⟨by
      by_contra! hge
      exact hbnot (Finset.mem_union_right A ((mem_highDegPart H).mpr ⟨hbB, hge⟩)),
      fun u hub ↦ ?_⟩
    rcases hbipW b u hub with ⟨hbA', _⟩ | ⟨_, huA⟩
    · exact absurd hbA' hbA
    · exact Finset.mem_union_left B₂ huA

/-- When `highDegPart H B = ∅` (all `y ∈ B` have `H.degree y ≤ 1`), every `H`-free graph `G`
satisfies `#G.edgeFinset ≤ (#A + #B) * |V(G)|`. -/
theorem card_edgeFinset_le_of_highDegPart_empty {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hdisjW : Disjoint A B) (hunivW : A ∪ B = Finset.univ)
    (hbipW : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hB₂ : highDegPart H B = ∅)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : H.Free G) :
    #G.edgeFinset ≤ (#A + #B) * Fintype.card V := by
  classical
  rcases exists_subset_peel_edges G (#A + #B) with hle | ⟨T, hTne, hTdeg, _⟩
  · exact hle
  · exfalso; have ⟨x₀, hx₀⟩ := hTne
    have hAT : #A ≤ #T := (Nat.le_add_right #A #B).trans
      ((hTdeg x₀ hx₀).trans (Finset.card_le_card (Finset.filter_subset _ T)))
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hAT
    let eA : {a : W // a ∈ A} ≃ S := (Fintype.equivFin {a : W // a ∈ A}).trans
      ((finCongr (by simp [hScard])).trans (Fintype.equivFin S).symm)
    have hB₂_isEmpty : IsEmpty {b : W // b ∈ highDegPart H B} :=
      ⟨fun ⟨b, hb⟩ ↦ by rw [hB₂] at hb; exact Finset.notMem_empty b hb⟩
    exact hfree <| embed_H_of_peel_and_b2 hdisjW hunivW hbipW hTne (Finset.disjoint_empty_right T)
      (Finset.union_empty T) bot_le hTdeg (fun a ↦ (eA a).val) (fun a ↦ hST (eA a).property)
      (fun _ _ h ↦ eA.injective (Subtype.ext h)) (fun b ↦ isEmptyElim b) (fun b ↦ isEmptyElim b)
      (fun b ↦ isEmptyElim b) (fun _ b ↦ isEmptyElim b)

end PeelingAndEmbed

/-! ### 3. Heavy/Light Dichotomy, High-Degree Removal, and Light Density -/

section HeavyLight

/-- Common neighbors of `e` inside `Y` in `G₁`. -/
def commonNeighborsY {V : Type*} (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (Y e : Finset V) : Finset V :=
  Y.filter fun y ↦ ∀ x ∈ e, G₁.Adj x y

/-- Definitional unfolding of `commonNeighborsY`. -/
lemma commonNeighborsY_def {V : Type*} (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (Y e : Finset V) : commonNeighborsY G₁ Y e = Y.filter fun y ↦ ∀ x ∈ e, G₁.Adj x y := rfl

/-- Membership characterization for `commonNeighborsY`. -/
@[simp, grind =] lemma mem_commonNeighborsY {V : Type*} (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    {Y e : Finset V} {y : V} : y ∈ commonNeighborsY G₁ Y e ↔ y ∈ Y ∧ ∀ x ∈ e, G₁.Adj x y := by
  rw [commonNeighborsY_def, Finset.mem_filter]

/-- `r`-subsets of `X` having at least `L` common neighbors in `Y`. -/
def heavyEdges {V : Type*} (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (X Y : Finset V) (r L : ℕ) : Finset (Finset V) :=
  (X.powersetCard r).filter fun e ↦ L ≤ #(commonNeighborsY G₁ Y e)

/-- Definitional unfolding of `heavyEdges`. -/
lemma heavyEdges_def {V : Type*} (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (X Y : Finset V) (r L : ℕ) :
    heavyEdges G₁ X Y r L = (X.powersetCard r).filter fun e ↦ L ≤ #(commonNeighborsY G₁ Y e) := rfl

/-- Membership characterization for `heavyEdges`. -/
@[simp, grind =] lemma mem_heavyEdges {V : Type*} (G₁ : SimpleGraph V)
    [DecidableRel G₁.Adj] {X Y e : Finset V} {r L : ℕ} :
    e ∈ heavyEdges G₁ X Y r L ↔ e ∈ X.powersetCard r ∧ L ≤ #(commonNeighborsY G₁ Y e) := by
  rw [heavyEdges_def, Finset.mem_filter]

/-- If `heavyEdges` contains a `v`-clique on `S ⊆ X` (`v = |PadVert|`) with `L ≥ #B`,
then `H ⊑ G`. -/
theorem embed_H_of_heavy_clique {W V : Type*} [Fintype W] [DecidableEq W]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hdisjW : Disjoint A B) (hunivW : A ∪ B = Finset.univ)
    (hbipW : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {r L : ℕ} (hdeg : ∀ y ∈ B, H.degree y ≤ r) (hBL : #B ≤ L)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    {T X Y : Finset V} {G₁ G : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G.Adj]
    (hTne : T.Nonempty) (hdisj : Disjoint X Y) (hXY : X ∪ Y = T) (hG₁G : G₁ ≤ G)
    (hdegT : ∀ x ∈ T, #A + #B ≤ #(T.filter fun w ↦ G.Adj x w))
    {S : Finset V} (hSX : S ⊆ X) (hScard : #S = Fintype.card (PadVert H A B r))
    (hheavy : ∀ e ∈ S.powersetCard r, e ∈ heavyEdges G₁ X Y r L) :
    H ⊑ G := by
  classical
  let v := Fintype.card (PadVert H A B r)
  let eS : Fin v ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let φ : Fin v → V := fun i ↦ (eS i).val
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ eS.injective (Subtype.ext h)
  have hex_B₂ : ∀ Q : Finset {b : W // b ∈ highDegPart H B},
      ∃ f : {b : W // b ∈ highDegPart H B} → V,
        (∀ b ∈ Q, f b ∈ commonNeighborsY G₁ Y ((padEdge H hbipW hdisjW r eV b).image φ)) ∧
        Set.InjOn f (Q : Set {b : W // b ∈ highDegPart H B}) := by
    intro Q; induction Q using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ hTne.choose, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
    | @insert b Q hbQ ih =>
      obtain ⟨f, hfCN, hfInj⟩ := ih
      let eb := (padEdge H hbipW hdisjW r eV b).image φ
      have heb_mem : eb ∈ S.powersetCard r := Finset.mem_powersetCard.mpr
        ⟨Finset.image_subset_iff.mpr fun i _ ↦ (eS i).property,
         by rw [Finset.card_image_of_injective _ hφ_inj, card_padEdge H hbipW hdisjW hdeg eV b]⟩
      have hCN_ge : L ≤ #(commonNeighborsY G₁ Y eb) :=
        ((mem_heavyEdges G₁).mp (hheavy eb heb_mem)).2
      let used := Q.image f
      have hused_lt : #used < L := by
        have hQb : #Q < #(highDegPart H B) := by
          have h1 := Finset.card_le_card (Finset.subset_erase.mpr
            ⟨Finset.subset_univ Q, fun h ↦ hbQ h⟩)
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
            Fintype.card_coe] at h1
          have hposB := Finset.card_pos.mpr ⟨b.val, b.property⟩; omega
        exact (Finset.card_image_le.trans_lt hQb).trans_le
          ((Finset.card_le_card (Finset.filter_subset _ B)).trans hBL)
      obtain ⟨y, hy⟩ := Finset.nonempty_of_ne_empty (s := commonNeighborsY G₁ Y eb \ used)
          fun hEmp ↦ by
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
        omega
      rcases Finset.mem_sdiff.mp hy with ⟨hyCN, hyu⟩
      refine ⟨Function.update f b y, fun b' hb' ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hb' with rfl | hb'Q
        · simpa only [eb, Function.update_self] using hyCN
        · rw [Function.update_of_ne (by rintro rfl; exact hbQ hb'Q)]
          exact hfCN b' hb'Q
      · rw [Finset.coe_insert]; intro x hx z hz hEq
        rcases Set.mem_insert_iff.mp hx with rfl | hxQ <;>
          rcases Set.mem_insert_iff.mp hz with rfl | hzQ
        · rfl
        · rw [Function.update_self,
            Function.update_of_ne (by rintro rfl; exact hbQ hzQ)] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f hzQ) hyu
        · rw [Function.update_self,
            Function.update_of_ne (by rintro rfl; exact hbQ hxQ)] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f hxQ) hyu
        · rw [Function.update_of_ne (by rintro rfl; exact hbQ hxQ),
            Function.update_of_ne (by rintro rfl; exact hbQ hzQ)] at hEq
          exact hfInj hxQ hzQ hEq
  obtain ⟨fB₂, hfB₂_CN, hfB₂_inj⟩ := hex_B₂ Finset.univ
  rw [Finset.coe_univ, Set.injOn_univ] at hfB₂_inj
  refine embed_H_of_peel_and_b2 hdisjW hunivW hbipW hTne hdisj hXY hG₁G hdegT
    (fun a ↦ φ (eV.symm (Sum.inl a))) (fun a ↦ hSX (eS _).property)
    (fun a₁ a₂ h ↦ Sum.inl.inj (eV.symm.injective (hφ_inj h)))
    fB₂ (fun b ↦ ((mem_commonNeighborsY G₁).mp (hfB₂_CN b (Finset.mem_univ b))).1) hfB₂_inj
    fun a b hadj ↦ ?_
  exact ((mem_commonNeighborsY G₁).mp (hfB₂_CN b (Finset.mem_univ b))).2 _
    (Finset.mem_image_of_mem φ (symm_inl_mem_padEdge H hbipW hdisjW r eV hadj))

private lemma card_nonHeavy_ge_of_cliqueFree {V : Type*} [DecidableEq V]
    (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] {X Y Z : Finset V} {r v L : ℕ}
    (hrv : r ≤ v) (hZ : Z ⊆ X) (hZv : v ≤ #Z) (hZ2r : 2 * r ≤ #Z)
    (hKfree : ¬ ∃ S ⊆ X, #S = v ∧ ∀ e ∈ S.powersetCard r, e ∈ heavyEdges G₁ X Y r L) :
    (((#Z : ℝ) / 2) ^ r / (r.factorial : ℝ)) ≤
      (v.choose r : ℝ) * (#((Z.powersetCard r).filter fun e ↦ e ∉ heavyEdges G₁ X Y r L) : ℝ) := by
  let NH := (Z.powersetCard r).filter fun e ↦ e ∉ heavyEdges G₁ X Y r L
  have hS_has : ∀ S ∈ Z.powersetCard v, ∃ e ∈ NH, e ⊆ S := by
    intro S hS; rcases Finset.mem_powersetCard.mp hS with ⟨hSZ, hSv⟩
    by_contra! hall; apply hKfree
    refine ⟨S, hSZ.trans hZ, hSv, fun e he ↦ ?_⟩
    rcases Finset.mem_powersetCard.mp he with ⟨heS, her⟩
    by_contra hnot
    exact hall e
      (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heS.trans hSZ, her⟩, hnot⟩) heS
  have hfib : ∀ e ∈ NH, #((Z.powersetCard v).filter fun S ↦ e ⊆ S) = (#Z - r).choose (v - r) := by
    intro e he; rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1 with ⟨heZ, her⟩
    have hZdiff : #(Z \ e) = #Z - r := by rw [Finset.card_sdiff_of_subset heZ, her]
    rw [← hZdiff, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ ↦ S \ e) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
      (fun T hT ↦ ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hSZ, heS⟩
      rcases Finset.mem_powersetCard.mp hSZ with ⟨hSZ', hSv⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSZ' Subset.rfl, by
        rw [Finset.card_sdiff_of_subset heS, hSv, her]⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, hEq]
    · rcases Finset.mem_powersetCard.mp hT with ⟨hTZ, hTv⟩
      have hdisjT : Disjoint T e :=
        Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hTZ hx)).2
      refine ⟨T ∪ e, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hTZ.trans Finset.sdiff_subset) heZ,
          by rw [Finset.card_union_of_disjoint hdisjT, hTv, her]; omega⟩,
        Finset.subset_union_right⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne,
        fun hx ↦ ⟨Or.inl hx, fun hxe ↦ Finset.disjoint_left.mp hdisjT hx hxe⟩⟩
  have hcount : (#Z).choose v ≤ #NH * (#Z - r).choose (v - r) := by
    calc (#Z).choose v = #(Z.powersetCard v) := (Finset.card_powersetCard v Z).symm
      _ ≤ ∑ S ∈ Z.powersetCard v, #(NH.filter fun e ↦ e ⊆ S) := by
          rw [Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun S hS ↦ Finset.card_pos.mpr ?_
          obtain ⟨e, heNH, heS⟩ := hS_has S hS; exact ⟨e, Finset.mem_filter.mpr ⟨heNH, heS⟩⟩
      _ = ∑ e ∈ NH, #((Z.powersetCard v).filter fun S ↦ e ⊆ S) := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = #NH * (#Z - r).choose (v - r) := by
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hmul : (#Z).choose r * (#Z - r).choose (v - r) ≤
      v.choose r * #NH * (#Z - r).choose (v - r) := by
    calc (#Z).choose r * (#Z - r).choose (v - r)
        = (#Z).choose v * v.choose r := (Nat.choose_mul (n := #Z) hrv).symm
      _ ≤ (#NH * (#Z - r).choose (v - r)) * v.choose r := Nat.mul_le_mul_right _ hcount
      _ = v.choose r * #NH * (#Z - r).choose (v - r) := by ring
  exact (choose_ge_pow_div_factorial hZ2r).trans (by
    exact_mod_cast Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos (by omega)))

private lemma sum_pow_r_ge_of_sum_ge {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (A B : ℝ) {r : ℕ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hf : ∀ x ∈ S, A ≤ f x)
    (hB : B ≤ ∑ x ∈ S, f x) :
    B * A ^ (r - 1) ≤ ∑ x ∈ S, (f x) ^ r := by
  by_cases hB0 : B ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hB0 (pow_nonneg hA _)).trans
      (Finset.sum_nonneg fun x hx ↦ pow_nonneg (hA.trans (hf x hx)) r)
  · have hterm : ∀ x ∈ S, f x * A ^ (r - 1) ≤ (f x) ^ r := fun x hx ↦ by
      calc f x * A ^ (r - 1) ≤ f x * (f x) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA (hf x hx) _) (hA.trans (hf x hx))
        _ = (f x) ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
    calc B * A ^ (r - 1) ≤ (∑ x ∈ S, f x) * A ^ (r - 1) :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hA _)
      _ = ∑ x ∈ S, f x * A ^ (r - 1) := Finset.sum_mul S f _
      _ ≤ ∑ x ∈ S, (f x) ^ r := Finset.sum_le_sum hterm

private lemma sum_choose_degree_le_of_nonHeavy {V : Type*} [DecidableEq V]
    (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] {X Y Z Y₀ : Finset V} {r v L : ℕ}
    (hrv : r ≤ v) (hZ : Z ⊆ X) (hY₀ : Y₀ ⊆ Y)
    (hKfree : ¬ ∃ S ⊆ X, #S = v ∧ ∀ e ∈ S.powersetCard r, e ∈ heavyEdges G₁ X Y r L)
    (hdegY₀ : ∀ y ∈ Y₀, max v (2 * r) ≤ #(Z.filter fun x ↦ G₁.Adj x y)) :
    (∑ y ∈ Y₀, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ r) ≤
      (2 : ℝ) ^ r * (r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) *
        (#((Z.powersetCard r).filter fun e ↦
          e ∉ heavyEdges G₁ X Y r L ∧ (commonNeighborsY G₁ Y₀ e).Nonempty) : ℝ) := by
  let NH₀ := (Z.powersetCard r).filter fun e ↦
    e ∉ heavyEdges G₁ X Y r L ∧ (commonNeighborsY G₁ Y₀ e).Nonempty
  have hpt : ∀ y ∈ Y₀,
      (((#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) / 2) ^ r / (r.factorial : ℝ)) ≤
        (v.choose r : ℝ) * (∑ e ∈ NH₀, if y ∈ commonNeighborsY G₁ Y₀ e then (1 : ℝ) else 0) := by
    intro y hy; let Zy := Z.filter fun x ↦ G₁.Adj x y
    have hc := card_nonHeavy_ge_of_cliqueFree G₁ hrv ((Finset.filter_subset _ Z).trans hZ)
      ((le_max_left v (2 * r)).trans (hdegY₀ y hy))
      ((le_max_right v (2 * r)).trans (hdegY₀ y hy)) hKfree
    refine hc.trans_eq ?_; congr 1
    have hfilt : (Zy.powersetCard r).filter (fun e ↦ e ∉ heavyEdges G₁ X Y r L) =
        NH₀.filter (fun e ↦ y ∈ commonNeighborsY G₁ Y₀ e) := by
      ext e; simp only [NH₀, Zy, Finset.mem_filter, Finset.mem_powersetCard, mem_commonNeighborsY]
      exact ⟨fun ⟨⟨heZy, her⟩, hnot⟩ ↦ ⟨⟨⟨fun x hx ↦ (Finset.mem_filter.mp (heZy hx)).1, her⟩,
          hnot, ⟨y, (mem_commonNeighborsY G₁).mpr
            ⟨hy, fun x hx ↦ (Finset.mem_filter.mp (heZy hx)).2⟩⟩⟩,
          hy, fun x hx ↦ (Finset.mem_filter.mp (heZy hx)).2⟩,
        fun ⟨⟨⟨heZ, her⟩, hnot, _⟩, _, hadj⟩ ↦
          ⟨⟨fun x hx ↦ Finset.mem_filter.mpr ⟨heZ hx, hadj x hx⟩, her⟩, hnot⟩⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]; simp
  have hsum_div : (∑ y ∈ Y₀, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ r) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (v.choose r : ℝ) * (L : ℝ) * (#NH₀ : ℝ) := by
    calc (∑ y ∈ Y₀, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ r) / ((2 : ℝ) ^ r * (r.factorial : ℝ))
        = ∑ y ∈ Y₀, (((#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) / 2) ^ r / (r.factorial : ℝ)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [div_pow, div_div]
      _ ≤ ∑ y ∈ Y₀, (v.choose r : ℝ) *
            (∑ e ∈ NH₀, if y ∈ commonNeighborsY G₁ Y₀ e then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = (v.choose r : ℝ) * ∑ e ∈ NH₀, (#(commonNeighborsY G₁ Y₀ e) : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]
          rw [Finset.inter_eq_right.mpr
            (by rw [commonNeighborsY_def]; exact Finset.filter_subset _ Y₀)]
      _ ≤ (v.choose r : ℝ) * ∑ _e ∈ NH₀, (L : ℝ) := by
          gcongr with e he; rcases Finset.mem_filter.mp he with ⟨heZ, hnot, _⟩
          have hlt : #(commonNeighborsY G₁ Y e) < L := by
            by_contra! hge
            exact hnot ((mem_heavyEdges G₁).mpr ⟨Finset.powersetCard_mono hZ heZ, hge⟩)
          exact_mod_cast (Finset.card_le_card (by
            rw [commonNeighborsY_def, commonNeighborsY_def]
            exact Finset.filter_subset_filter _ hY₀)).trans hlt.le
      _ = (v.choose r : ℝ) * (L : ℝ) * (#NH₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [div_le_iff₀ (by positivity)] at hsum_div; linarith

private lemma rpow_one_mul_add {n : ℝ} (hn : 0 < n) (a : ℝ) : n * n ^ a = n ^ (1 + a) := by
  conv_lhs => enter [1]; rw [← Real.rpow_one n]
  exact (Real.rpow_add hn 1 a).symm

private lemma rpow_two_sub_inv_mul {n : ℝ} (hn : 0 < n) {r : ℕ} (hr : 2 ≤ r) :
    n ^ (2 - 1 / (r : ℝ)) * (n ^ (1 - 1 / (r : ℝ))) ^ (r - 1) = n ^ r := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (n ^ (1 - 1 / (r : ℝ))) (r - 1), ← Real.rpow_mul hn.le,
    ← Real.rpow_add hn, ← Real.rpow_natCast n r, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  congr 1; field_simp [hr0]; ring

private lemma rpow_one_sub_inv_mul_neg {n : ℝ} (hn : 0 < n) {r : ℕ} (hr : 2 ≤ r) :
    n ^ (1 - 1 / (r : ℝ)) * (n ^ (-(1 : ℝ) / (r : ℝ))) ^ (r - 1) = 1 := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (n ^ (-(1 : ℝ) / (r : ℝ))) (r - 1), ← Real.rpow_mul hn.le,
    ← Real.rpow_add hn, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [show 1 - 1 / (r : ℝ) + -(1 : ℝ) / (r : ℝ) * ((r : ℝ) - 1) = 0 by field_simp [hr0]; ring,
    Real.rpow_zero]

private lemma sum_filter_ge_of_sum_sub_le {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {M_val B : ℝ} (hM : 0 ≤ M_val) (hS : (#S : ℝ) * M_val ≤ B) (hsum : 2 * B ≤ ∑ x ∈ S, f x) :
    B ≤ ∑ x ∈ S.filter (fun y ↦ M_val ≤ f y), f x := by
  classical
  let T := S.filter (fun y ↦ M_val ≤ f y)
  have hcomp : ∑ x ∈ S \ T, f x ≤ (#(S \ T) : ℝ) * M_val := by
    calc ∑ x ∈ S \ T, f x ≤ ∑ _x ∈ S \ T, M_val := Finset.sum_le_sum fun x hx ↦ by
            by_contra! hgt
            exact (Finset.mem_sdiff.mp hx).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hgt.le⟩)
      _ = (#(S \ T) : ℝ) * M_val := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (#(S \ T) : ℝ) ≤ (#S : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hsplit : ∑ x ∈ T, f x + ∑ x ∈ S \ T, f x = ∑ x ∈ S, f x := by
    rw [add_comm, ← Finset.sum_sdiff (Finset.filter_subset (fun y ↦ M_val ≤ f y) S)]
  linarith [(mul_le_mul_of_nonneg_right hcard hM).trans hS]

/-- High-degree pruning of `Y`, lower bound `#X' ≥ c₀ n`, and `H_light` subset density
`≥ η |Z|^r` on subsets `Z ⊆ X'` of size `≥ C₃ n^(1 - 1/r)`. -/
theorem light_density_and_xPrime {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ : SimpleGraph V} [DecidableRel G₁.Adj] {X Y : Finset V}
    (hbip : G₁.IsBipartiteWith (X : Set V) (Y : Set V))
    {r v L : ℕ} (hr : 2 ≤ r) (hrv : r ≤ v) (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hKfree : ¬ ∃ S ⊆ X, #S = v ∧ ∀ e ∈ S.powersetCard r, e ∈ heavyEdges G₁ X Y r L)
    (hn_large : 32 * (max v (2 * r) : ℝ) / ε ≤ (Fintype.card V : ℝ) ^ (1 - 1 / (r : ℝ)))
    (hGEdges : (ε / 4) * (Fintype.card V : ℝ) ^ (2 - 1 / (r : ℝ)) ≤ (#G₁.edgeFinset : ℝ)) :
    let n : ℕ := Fintype.card V
    let K : ℝ := 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε + 1
    let Y_high : Finset V := Y.filter fun y ↦ K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (G₁.degree y : ℝ)
    let Y_low : Finset V := Y \ Y_high
    let X' : Finset V := X.filter fun x ↦
      (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)
    let c₀ : ℝ := (ε / 64) / ((v.choose r : ℝ) * (L : ℝ))
    let C₃ : ℝ := 32 * (max v (2 * r) : ℝ) / ε
    let η : ℝ := (ε / 64) ^ r / ((r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ))
    (∀ y ∈ Y_low, (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) < K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ∧
    c₀ * (n : ℝ) ≤ (#X' : ℝ) ∧
    ∀ Z ⊆ X', C₃ * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (#Z : ℝ) →
      η * (#Z : ℝ) ^ r ≤ (#((Z.powersetCard r).filter fun e ↦
        (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) : ℝ) := by
  intro n K Y_high Y_low X' c₀ C₃ η
  have hn1 : 1 ≤ n := by
    by_contra! hn0; have hne0 : n = 0 := by omega
    have hr1 : (1 : ℝ) - 1 / (r : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) this]
    rw [show Fintype.card V = 0 from hne0, Nat.cast_zero, Real.zero_rpow hr1] at hn_large
    have : (1 : ℝ) ≤ (max v (2 * r) : ℝ) := by exact_mod_cast (by omega : 1 ≤ max v (2 * r))
    linarith [show (0 : ℝ) < 32 * (max v (2 * r) : ℝ) / ε by positivity]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hvr_ge1 : (1 : ℝ) ≤ (v.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrv
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2r_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ r from Nat.pow_le_pow_right (by norm_num) hr)
  have hdeg_eq_X : ∀ y ∈ Y, G₁.degree y = #(X.filter fun x ↦ G₁.Adj x y) := fun y hy ↦ by
    rw [← G₁.card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset' hbip hy]
  have heps32_ge : (max v (2 * r) : ℝ) ≤ (ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hn_large (by positivity : (0 : ℝ) ≤ ε / 32)
    rwa [show (ε / 32) * (32 * (max v (2 * r) : ℝ) / ε) = (max v (2 * r) : ℝ) by
      field_simp [hε.ne']] at hmul
  have hK_n_ge : (max v (2 * r) : ℝ) ≤ K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
    have h64 : (64 : ℝ) ≤ 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) := by
      calc (64 : ℝ) = 16 * 4 * 1 * 1 := by norm_num
        _ ≤ 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) := by gcongr
    have hleK : ε / 32 ≤ K := by
      linarith [show (0 : ℝ) ≤ 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε by positivity,
        show ε / 32 ≤ 1 by linarith]
    exact heps32_ge.trans (mul_le_mul_of_nonneg_right hleK (by positivity))
  have hYhigh_edges : ∑ y ∈ Y_high, (G₁.degree y : ℝ) < (ε / 8) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
    by_contra! hge
    have hdeg_yh : ∀ y ∈ Y_high, max v (2 * r) ≤ #(X.filter fun x ↦ G₁.Adj x y) := fun y hy ↦ by
      have h1 : (max v (2 * r) : ℝ) ≤ (G₁.degree y : ℝ) :=
        hK_n_ge.trans (Finset.mem_filter.mp hy).2
      rw [hdeg_eq_X y (Finset.mem_filter.mp hy).1] at h1
      exact_mod_cast Nat.ceil_le.mp (Nat.ceil_le.mpr h1)
    have hdc := sum_choose_degree_le_of_nonHeavy G₁ hrv Subset.rfl
      (Finset.filter_subset _ Y) hKfree hdeg_yh
    have hlow := sum_pow_r_ge_of_sum_ge Y_high (fun y ↦ (#(X.filter fun x ↦ G₁.Adj x y) : ℝ))
      (K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ((ε / 8) * (n : ℝ) ^ (2 - 1 / (r : ℝ)))
      (r := r) (by omega) (by positivity)
      (fun y hy ↦ by
        rw [← hdeg_eq_X y (Finset.mem_filter.mp hy).1]
        exact (Finset.mem_filter.mp hy).2)
      (hge.trans_eq (by
        exact_mod_cast Finset.sum_congr rfl fun y hy ↦
          hdeg_eq_X y (Finset.mem_filter.mp hy).1))
    have hsub_le : (#((X.powersetCard r).filter fun e ↦
        e ∉ heavyEdges G₁ X Y r L ∧ (commonNeighborsY G₁ Y_high e).Nonempty) : ℝ) ≤
        (#(X.powersetCard r) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hXr_le : (r.factorial : ℝ) * (#(X.powersetCard r) : ℝ) ≤ (n : ℝ) ^ r := by
      rw [Finset.card_powersetCard]
      exact_mod_cast (show r.factorial * (#X).choose r ≤ n ^ r by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Finset.card_le_univ X) r))
    have hupper : (ε / 8) * K ^ (r - 1) * (n : ℝ) ^ r ≤
        (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) * (n : ℝ) ^ r := by
      calc (ε / 8) * K ^ (r - 1) * (n : ℝ) ^ r
          = (ε / 8) * ((n : ℝ) ^ (2 - 1 / (r : ℝ)) *
              ((n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r - 1)) * K ^ (r - 1) := by
              rw [rpow_two_sub_inv_mul hn_pos hr]; ring
        _ = (ε / 8) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) *
              (K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r - 1) := by
              rw [mul_pow]; ring
        _ ≤ _ := hlow
        _ ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) *
              (#(X.powersetCard r) : ℝ) :=
            hdc.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
        _ = (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) *
              ((r.factorial : ℝ) * (#(X.powersetCard r) : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) * (n : ℝ) ^ r := by gcongr
    have hK_bound : (ε / 8) * K ^ (r - 1) ≤ (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) :=
      le_of_mul_le_mul_right hupper (pow_pos hn_pos r)
    have hK1 : 1 ≤ K := by
      linarith [show (0 : ℝ) ≤ 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε by positivity]
    have hK_strict : (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) < (ε / 8) * K := by
      have h1 : 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε < K := by dsimp [K]; linarith
      have hmul := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < ε / 8)
      rw [show (ε / 8) * (16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε) =
          2 * ((2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ)) by field_simp [hε.ne']; ring] at hmul
      linarith [show 0 < (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) by positivity]
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 (by omega : r - 1 ≠ 0))
      (by positivity : 0 ≤ ε / 8)]
  have hsum_Y : ∑ y ∈ Y, (G₁.degree y : ℝ) = (#G₁.edgeFinset : ℝ) := by
    exact_mod_cast isBipartiteWith_sum_degrees_eq_card_edges' hbip
  have hY_split :
      ∑ y ∈ Y_low, (G₁.degree y : ℝ) + ∑ y ∈ Y_high, (G₁.degree y : ℝ) = (#G₁.edgeFinset : ℝ) := by
    rw [← hsum_Y, ← Finset.sum_sdiff (Finset.filter_subset
      (fun y ↦ K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (G₁.degree y : ℝ)) Y)]
  have hdouble_low : ∀ Z ⊆ X,
      ∑ x ∈ Z, (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ) =
        ∑ y ∈ Y_low, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := fun Z _ ↦ by
    exact_mod_cast (by simp_rw [Finset.card_filter]; rw [Finset.sum_comm])
  have hYlow_sumX : ∑ y ∈ Y_low, (G₁.degree y : ℝ) =
      ∑ x ∈ X, (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ) := by
    rw [hdouble_low X Subset.rfl]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [hdeg_eq_X y (Finset.sdiff_subset hy)]
  have hX'_edges : (ε / 16) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤
      ∑ y ∈ Y_low, (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) := by
    rw [← hdouble_low X' (Finset.filter_subset
      (fun x ↦ (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)) X)]
    refine sum_filter_ge_of_sum_sub_le X (fun x ↦ (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ))
      (by positivity)
      (by
        have h1 : (#X : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ X
        calc (#X : ℝ) * ((ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)))
            ≤ (n : ℝ) * ((ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (ε / 16) * ((n : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by ring
          _ = (ε / 16) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
              rw [rpow_one_mul_add hn_pos]; congr 2; ring)
      (by rw [← hYlow_sumX]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hsub := Finset.card_le_card
      (Finset.filter_subset_filter (fun x ↦ G₁.Adj x y) (Finset.filter_subset
        (fun x ↦ (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
          (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)) X))
    have hlt : (G₁.degree y : ℝ) < K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
      by_contra! hge
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hy, hge⟩)
    rw [hdeg_eq_X y (Finset.sdiff_subset hy)] at hlt
    exact (Nat.cast_le.mpr hsub).trans_lt hlt
  · let Ystar := Y_low.filter fun y ↦
      (ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ)
    have hYstar_sum : (ε / 32) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤
        ∑ y ∈ Ystar, (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) :=
      sum_filter_ge_of_sum_sub_le Y_low (fun y ↦ (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ))
        (by positivity)
        (by
          have h1 : (#Y_low : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ Y_low
          calc (#Y_low : ℝ) * ((ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ)))
              ≤ (n : ℝ) * ((ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (ε / 32) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
                rw [mul_left_comm, rpow_one_mul_add hn_pos]; congr 2; ring)
        (by linarith)
    have hdeg_ys : ∀ y ∈ Ystar, max v (2 * r) ≤ #(X'.filter fun x ↦ G₁.Adj x y) := fun y hy ↦ by
      exact_mod_cast Nat.ceil_le.mp (Nat.ceil_le.mpr (heps32_ge.trans (Finset.mem_filter.mp hy).2))
    have hdc := sum_choose_degree_le_of_nonHeavy G₁ hrv
      (Finset.filter_subset (fun x ↦ (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)) X)
      ((Finset.filter_subset (fun y ↦ (ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ)) Y_low).trans Finset.sdiff_subset) hKfree hdeg_ys
    have hlow := sum_pow_r_ge_of_sum_ge Ystar (fun y ↦ (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ))
      ((ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ((ε / 32) * (n : ℝ) ^ (2 - 1 / (r : ℝ)))
      (r := r) (by omega) (by positivity) (fun y hy ↦ (Finset.mem_filter.mp hy).2) hYstar_sum
    have hsub_le : (#((X'.powersetCard r).filter fun e ↦
        e ∉ heavyEdges G₁ X Y r L ∧ (commonNeighborsY G₁ Ystar e).Nonempty) : ℝ) ≤
        (#(X'.powersetCard r) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hX'r_le : (r.factorial : ℝ) * (#(X'.powersetCard r) : ℝ) ≤ (#X' : ℝ) ^ r := by
      rw [Finset.card_powersetCard]
      exact_mod_cast (show r.factorial * (#X').choose r ≤ (#X') ^ r by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _)
    have hpow_n : (ε / 64) ^ r * (n : ℝ) ^ r ≤ (v.choose r : ℝ) * (L : ℝ) * (#X' : ℝ) ^ r := by
      have h1 : (ε / 64) ^ r * (n : ℝ) ^ r = ((ε / 32) ^ r * (n : ℝ) ^ r) / (2 : ℝ) ^ r := by
        rw [← div_mul_eq_mul_div, ← div_pow]; congr 1; ring_nf
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
      calc (ε / 32) ^ r * (n : ℝ) ^ r
          = (ε / 32) ^ r *
              ((n : ℝ) ^ (2 - 1 / (r : ℝ)) * ((n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r - 1)) := by
              rw [rpow_two_sub_inv_mul hn_pos hr]
        _ = (ε / 32) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) *
              ((ε / 32) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r - 1) := by
              rw [mul_pow, ← mul_assoc, ← mul_assoc]
              congr 1; rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
        _ ≤ _ := hlow
        _ ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) *
              (#(X'.powersetCard r) : ℝ) :=
            hdc.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
        _ = (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) *
              ((r.factorial : ℝ) * (#(X'.powersetCard r) : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) * (#X' : ℝ) ^ r := by gcongr
        _ = (v.choose r : ℝ) * (L : ℝ) * (#X' : ℝ) ^ r * (2 : ℝ) ^ r := by ring
    have hc₀_pow :
        (v.choose r : ℝ) * (L : ℝ) * (c₀ * (n : ℝ)) ^ r ≤ (ε / 64) ^ r * (n : ℝ) ^ r := by
      set M : ℝ := (v.choose r : ℝ) * (L : ℝ)
      have hM_pos : 0 < M := by positivity
      have hM_ge1 : 1 ≤ M := by dsimp only [M]; nlinarith
      rw [mul_pow]; dsimp only [c₀]
      rw [show (v.choose r : ℝ) * (L : ℝ) = M from rfl]
      rw [div_pow, ← mul_assoc, mul_div_assoc', show M * (ε / 64) ^ r / M ^ r =
          (ε / 64) ^ r / M ^ (r - 1) by
        nth_rw 2 [show r = 1 + (r - 1) by omega]
        rw [pow_add, pow_one]; field_simp [hM_pos.ne']]
      exact mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (one_le_pow₀ hM_ge1)) (by positivity)
    have hr_le : (c₀ * (n : ℝ)) ^ r ≤ (#X' : ℝ) ^ r :=
      le_of_mul_le_mul_left (hc₀_pow.trans hpow_n) (by positivity)
    by_contra! hlt
    linarith [pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by omega : r ≠ 0)]
  · intro Z hZX' hZC₃
    have hZ_sum : (#Z : ℝ) * ((ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ≤
        ∑ y ∈ Y_low, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := by
      rw [← hdouble_low Z (hZX'.trans (Finset.filter_subset
        (fun x ↦ (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
          (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)) X))]
      calc (#Z : ℝ) * ((ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)))
          = ∑ _x ∈ Z, ((ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Z, (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp (hZX' hx)).2
    let YZ := Y_low.filter fun y ↦
      (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) ≤ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ)
    have hYZ_sum : (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) :=
      sum_filter_ge_of_sum_sub_le Y_low (fun y ↦ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ))
        (by positivity)
        (by
          have h1 : (#Y_low : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ Y_low
          calc (#Y_low : ℝ) * ((ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))
              ≤ (n : ℝ) * ((ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (ε / 32) * (#Z : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) := by ring
            _ = (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
                rw [rpow_one_mul_add hn_pos]; congr 2; ring)
        (by linarith)
    have hdeg_yz : ∀ y ∈ YZ, max v (2 * r) ≤ #(Z.filter fun x ↦ G₁.Adj x y) := fun y hy ↦ by
      have hexp_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 / (r : ℝ)) :=
        Real.one_le_rpow hn_ge1 (by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith [(div_le_one (by positivity : (0 : ℝ) < (r : ℝ))).mpr this])
      have hn_comb : (n : ℝ) ^ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) =
          (n : ℝ) ^ (1 - 2 / (r : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have h1 : (max v (2 * r) : ℝ) ≤ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := calc
        (max v (2 * r) : ℝ) ≤ (max v (2 * r) : ℝ) * (n : ℝ) ^ (1 - 2 / (r : ℝ)) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = (ε / 32) * (C₃ * (n : ℝ) ^ (1 - 1 / (r : ℝ))) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := by
            rw [← hn_comb]; dsimp only [C₃]; field_simp [hε.ne']
        _ ≤ (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := by gcongr
        _ ≤ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := (Finset.mem_filter.mp hy).2
      exact_mod_cast Nat.ceil_le.mp (Nat.ceil_le.mpr h1)
    have hdc := sum_choose_degree_le_of_nonHeavy G₁ hrv
      (hZX'.trans (Finset.filter_subset
        (fun x ↦ (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
          (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)) X))
      ((Finset.filter_subset (fun y ↦ (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) ≤
        (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ)) Y_low).trans Finset.sdiff_subset) hKfree hdeg_yz
    have hlow := sum_pow_r_ge_of_sum_ge YZ (fun y ↦ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ))
      ((ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))
      ((ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) (r := r) (by omega) (by positivity)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2) hYZ_sum
    have hpow_id : (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) *
        ((ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) ^ (r - 1) =
        (ε / 32) ^ r * (#Z : ℝ) ^ r := by
      rw [mul_pow, mul_pow]
      calc _ = ((ε / 32) * (ε / 32) ^ (r - 1)) * ((#Z : ℝ) * (#Z : ℝ) ^ (r - 1)) *
            ((n : ℝ) ^ (1 - 1 / (r : ℝ)) * ((n : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) ^ (r - 1)) := by ring
        _ = (ε / 32) ^ r * (#Z : ℝ) ^ r * 1 := by
            rw [← pow_succ', ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r),
              rpow_one_sub_inv_mul_neg hn_pos hr]
        _ = _ := mul_one _
    rw [hpow_id] at hlow
    have hsub_nh : (#((Z.powersetCard r).filter fun e ↦
          e ∉ heavyEdges G₁ X Y r L ∧ (commonNeighborsY G₁ YZ e).Nonempty) : ℝ) ≤
        (#((Z.powersetCard r).filter fun e ↦
          (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun e he ↦ ?_)
      rcases Finset.mem_filter.mp he with ⟨heZ, hnot, y, hy⟩
      exact Finset.mem_filter.mpr ⟨heZ, ⟨y, (mem_commonNeighborsY G₁).mpr
        ⟨Finset.filter_subset (fun y ↦ (ε / 32) * (#Z : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) ≤
          (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ)) Y_low ((mem_commonNeighborsY G₁).mp hy).1,
         ((mem_commonNeighborsY G₁).mp hy).2⟩⟩, hnot⟩
    have h2r_mul : (2 : ℝ) ^ r * ((ε / 64) ^ r * (#Z : ℝ) ^ r) ≤
        (2 : ℝ) ^ r * ((r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) *
          (#((Z.powersetCard r).filter fun e ↦
            (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) : ℝ)) := by
      calc (2 : ℝ) ^ r * ((ε / 64) ^ r * (#Z : ℝ) ^ r)
          = (ε / 32) ^ r * (#Z : ℝ) ^ r := by
              rw [← mul_assoc, ← mul_pow]; congr 2; ring
        _ ≤ _ := hlow.trans (hdc.trans (mul_le_mul_of_nonneg_left hsub_nh (by positivity)))
        _ = (2 : ℝ) ^ r * ((r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) *
              (#((Z.powersetCard r).filter fun e ↦
                (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) : ℝ)) := by
              ring
    have hfin := le_of_mul_le_mul_left h2r_mul (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)
    dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

end HeavyLight

end SimpleGraph

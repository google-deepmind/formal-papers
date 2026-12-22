/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.NowhereZeroFlow.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
import PaperLib.Combinatorics.NowhereZeroFlow.Reduction
import Mathlib.Tactic.FinCases

/-!
# Locally Zero-Sum Vertex Functions and Flow Space Cardinality

Characterization of the image of the graph boundary operator `Graph.Orientation.boundary` via
locally zero-sum vertex functions (`Graph.IsLocallyZeroSum`, following Jaeger, Linial, Payan, and
Tarsi 1992, Proposition 2.1), together with the spanning-forest parameterization and exact
cardinality `|A| ^ G.cyclomaticNumber` of the `A`-flow space and each nonempty boundary fibre.

## Main declarations

* `Graph.IsLocallyZeroSum`, `Graph.isLocallyZeroSum_def`, `Graph.isLocallyZeroSum_zero`,
  `Graph.IsLocallyZeroSum.add`, `Graph.IsLocallyZeroSum.neg`, `Graph.IsLocallyZeroSum.sub`,
  `Graph.IsLocallyZeroSum.of_isSpanningSubgraph`, `Graph.IsSpanningForest.isLocallyZeroSum_iff`:
  locally zero-sum vertex functions on finite-vertex multigraphs and transfer along spanning
  subgraphs and spanning forests.
* `Graph.Orientation.isLocallyZeroSum_boundary`,
  `Graph.Orientation.exists_boundary_eq_of_isLocallyZeroSum`,
  `Graph.Orientation.exists_boundary_eq_iff`: exact characterization of boundary realizability
  for `o.boundary`.
* `Graph.Orientation.isFlowRestrictEquiv`, `Graph.Orientation.boundaryEqEquivIsFlow`,
  `Graph.Orientation.card_isFlow_eq`, `Graph.Orientation.card_boundary_eq`,
  `Graph.Orientation.card_boundary_eq_zero`: parameterization of `o.IsFlow` by co-forest edges
  and exact cardinalities of flow spaces and boundary fibres.
* `Graph.Orientation.card_isFlow_k4_zmod_three`,
  `Graph.Orientation.exists_boundary_eq_banana_nonzero`,
  `Graph.Orientation.not_exists_boundary_eq_disconnected`: non-vacuity and sharpness witnesses.

## References

* Houshan Fu, Xiangyu Ren, Suijie Wang, *Counting Flows of $b$-compatible Graphs*,
  arXiv:2409.09634 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

universe u v w w'

namespace Graph

/-! ### Locally Zero-Sum Vertex Functions -/

section LocallyZeroSum

variable {α : Type u} {β : Type v} {G H F : Graph α β} {A : Type w} {B : Type w'}

/-- A vertex function `b : V(G) → A` is locally zero-sum on `G` if its sum over the vertices of
every connected component of `G` vanishes. -/
def IsLocallyZeroSum (G : Graph α β) [Finite V(G)] [AddCommMonoid A] (b : V(G) → A) : Prop := by
  let _ := Fintype.ofFinite V(G); classical
  exact ∀ C : G.ConnectedComponent, (∑ v : V(G) with v.val ∈ V(C.val), b v) = 0

/-- Unfolded characterization of `Graph.IsLocallyZeroSum` with explicit `[Fintype V(G)]` and
decidable membership. -/
theorem isLocallyZeroSum_def (G : Graph α β) [Fintype V(G)] [AddCommMonoid A]
    (b : V(G) → A) [∀ C : G.ConnectedComponent, DecidablePred (fun v : V(G) ↦ v.val ∈ V(C.val))] :
    G.IsLocallyZeroSum b ↔
        ∀ C : G.ConnectedComponent, (∑ v : V(G) with v.val ∈ V(C.val), b v) = 0 := by
  classical simp only [IsLocallyZeroSum]
  convert Iff.rfl

/-- The zero vertex function is locally zero-sum. -/
@[simp] theorem isLocallyZeroSum_zero (G : Graph α β) [Finite V(G)] [AddCommMonoid A] :
    G.IsLocallyZeroSum (0 : V(G) → A) := by
  let _ := Fintype.ofFinite V(G); classical
  intro C; simp

/-- Locally zero-sum functions are closed under pointwise addition. -/
theorem IsLocallyZeroSum.add [Finite V(G)] [AddCommMonoid A] {b₁ b₂ : V(G) → A}
    (h₁ : G.IsLocallyZeroSum b₁) (h₂ : G.IsLocallyZeroSum b₂) :
    G.IsLocallyZeroSum (b₁ + b₂) := by
  let _ := Fintype.ofFinite V(G); classical
  rw [isLocallyZeroSum_def] at h₁ h₂ ⊢
  intro C
  simp only [Pi.add_apply, Finset.sum_add_distrib, h₁ C, h₂ C, add_zero]

/-- Locally zero-sum functions are closed under pointwise negation. -/
theorem IsLocallyZeroSum.neg [Finite V(G)] [AddCommGroup A] {b : V(G) → A}
    (h : G.IsLocallyZeroSum b) : G.IsLocallyZeroSum (-b) := by
  let _ := Fintype.ofFinite V(G); classical
  rw [isLocallyZeroSum_def] at h ⊢
  intro C
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, h C, neg_zero]

/-- Locally zero-sum functions are closed under pointwise subtraction. -/
theorem IsLocallyZeroSum.sub [Finite V(G)] [AddCommGroup A] {b₁ b₂ : V(G) → A}
    (h₁ : G.IsLocallyZeroSum b₁) (h₂ : G.IsLocallyZeroSum b₂) :
    G.IsLocallyZeroSum (b₁ - b₂) := by
  let _ := Fintype.ofFinite V(G); classical
  rw [isLocallyZeroSum_def] at h₁ h₂ ⊢
  intro C
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, h₁ C, h₂ C, sub_zero]

/-- An additive homomorphism preserves `Graph.IsLocallyZeroSum`. -/
theorem IsLocallyZeroSum.map [Finite V(G)] [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) {b : V(G) → A} (h : G.IsLocallyZeroSum b) :
    G.IsLocallyZeroSum (φ ∘ b) := by
  let _ := Fintype.ofFinite V(G); classical
  rw [isLocallyZeroSum_def] at h ⊢
  intro C
  simp only [Function.comp_apply, ← map_sum, h C, map_zero]

/-- In a connected multigraph, `G.IsLocallyZeroSum b` is equivalent to the global vertex sum
vanishing. -/
theorem Connected.isLocallyZeroSum_iff (hG : G.Connected) [Fintype V(G)] [AddCommMonoid A]
    (b : V(G) → A) : G.IsLocallyZeroSum b ↔ ∑ v : V(G), b v = 0 := by
  classical
  rw [isLocallyZeroSum_def]
  have hcomp : G.IsConnectedComponentOf G := connected_iff_isConnectedComponentOf_self.mp hG
  let C₀ : G.ConnectedComponent := ⟨G, hcomp⟩
  have huniq : ∀ C : G.ConnectedComponent, C = C₀ := fun C ↦ by
    obtain ⟨x, hx⟩ := C.property.nonempty
    exact ConnectedComponent.eq_of_mem_of_mem hx (C.property.le.vertexSet_mono hx)
  have hfilt : (Finset.univ.filter fun v : V(G) ↦ v.val ∈ V(C₀.val)) = Finset.univ := by
    ext v; simp [C₀]
  refine ⟨fun h ↦ by simpa [hfilt] using h C₀, fun h C ↦ ?_⟩
  rw [huniq C, hfilt]; exact h

/-- Partition of the vertices of a component `D` of `G` into the components of a spanning subgraph
`H ≤s G` mapping to `D`. -/
theorem IsLocallyZeroSum.of_isSpanningSubgraph [Finite V(G)] [Finite V(H)] [AddCommMonoid A]
    (hHG : H ≤s G) {b : V(G) → A}
    (hb : H.IsLocallyZeroSum (fun v : V(H) ↦ b ⟨v.val, hHG.le.vertexSet_mono v.property⟩)) :
    G.IsLocallyZeroSum b := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite V(H); classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [isLocallyZeroSum_def] at hb ⊢
  intro D
  let eV : V(H) ≃ V(G) :=
    ⟨fun v ↦ ⟨v.val, hHG.vertexSet_eq ▸ v.property⟩, fun v ↦ ⟨v.val, hHG.vertexSet_eq.symm ▸
        v.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let mapC : H.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.mapOfLE hHG.le
  have hmem_iff (v : V(H)) :
      v.val ∈ V(D.val) ↔ ∃ C : H.ConnectedComponent, mapC C = D ∧ v.val ∈ V(C.val) := by
    constructor
    · intro hvD
      refine ⟨H.connectedComponentOf v.val v.property, ?_,
          H.mem_vertexSet_connectedComponentOf_self v.property⟩
      dsimp only [mapC]
      rw [ConnectedComponent.mapOfLE_connectedComponentOf]
      exact (D.eq_connectedComponentOf hvD).symm
    · rintro ⟨C, rfl, hvC⟩
      exact C.mem_vertexSet_mapOfLE hHG.le hvC
  have hsum_eq : (∑ v : V(G) with v.val ∈ V(D.val), b v) =
      ∑ v : V(H) with v.val ∈ V(D.val), b ⟨v.val, hHG.le.vertexSet_mono v.property⟩ := by
    refine (Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)).symm
  rw [hsum_eq]
  have hfiber : (Finset.univ.filter fun v : V(H) ↦ v.val ∈ V(D.val)) =
      (Finset.univ.filter fun C : H.ConnectedComponent ↦ mapC C = D).biUnion
        (fun C ↦ Finset.univ.filter fun v : V(H) ↦ v.val ∈ V(C.val)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact hmem_iff v
  rw [hfiber, Finset.sum_biUnion]
  · exact Finset.sum_eq_zero fun C _ ↦ hb C
  · intro C₁ _ C₂ _ hne
    refine Finset.disjoint_filter.mpr fun v _ hv₁ hv₂ ↦
      hne (ConnectedComponent.eq_of_mem_of_mem hv₁ hv₂)

/-- A spanning forest `F` of `G` has the exact same locally zero-sum functions as `G`. -/
theorem IsSpanningForest.isLocallyZeroSum_iff [Finite V(G)] [AddCommMonoid A]
    (hF : F.IsSpanningForest G) (b : V(G) → A) :
    have : Finite V(F) := by rw [hF.vertexSet_eq]; infer_instance
    F.IsLocallyZeroSum (fun v : V(F) ↦ b ⟨v.val, hF.le.vertexSet_mono v.property⟩) ↔
      G.IsLocallyZeroSum b := by
  have : Finite V(F) := by rw [hF.vertexSet_eq]; infer_instance
  refine ⟨fun hb ↦ hb.of_isSpanningSubgraph hF.isSpanningSubgraph, fun hb ↦ ?_⟩
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite V(F); classical
  rw [isLocallyZeroSum_def] at hb ⊢
  intro C
  obtain ⟨x, hxC⟩ := C.property.nonempty
  have hxG : x ∈ V(G) := hF.le.vertexSet_mono (C.property.le.vertexSet_mono hxC)
  let D : G.ConnectedComponent := G.connectedComponentOf x hxG
  have hVD : V(D.val) = V(C.val) := Set.ext fun y ↦ by
    rw [mem_vertexSet_connectedComponentOf_iff hxG,
      show C = F.connectedComponentOf x (C.property.le.vertexSet_mono hxC) from
        C.eq_connectedComponentOf hxC,
      mem_vertexSet_connectedComponentOf_iff, hF.reachable_iff]
  let eV : V(F) ≃ V(G) :=
    ⟨fun v ↦ ⟨v.val, hF.vertexSet_eq ▸ v.property⟩, fun v ↦ ⟨v.val, hF.vertexSet_eq.symm ▸
        v.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : (∑ v : V(F) with v.val ∈ V(C.val), b ⟨v.val, hF.le.vertexSet_mono v.property⟩) =
      ∑ v : V(G) with v.val ∈ V(D.val), b v := by
    refine Finset.sum_equiv eV (fun v ↦ by simp [eV, hVD]) (fun _ _ ↦ rfl)
  rw [hsum]; exact hb D

end LocallyZeroSum

/-! ### Boundary Realizability (Jaeger--Linial--Payan--Tarsi, Proposition 2.1) -/

section BoundaryRealizability

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

namespace Orientation

/-- **Forward boundary condition**: the boundary `o.boundary f` of any edge assignment
`f : E(G) → A` is locally zero-sum on `G`. -/
theorem isLocallyZeroSum_boundary [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (f : E(G) → A) : G.IsLocallyZeroSum (o.boundary f) := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  rw [isLocallyZeroSum_def]
  intro C
  rw [o.sum_boundary_filter_mem (S := V(C.val)) f]
  have h1 : (∑ e : E(G) with (o.head e).val ∈ V(C.val) ∧ (o.tail e).val ∉ V(C.val), f e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨_, hhead, htail⟩ := Finset.mem_filter.mp he
      have hmem := C.property.isClosedSubgraph.mem_iff_of_isLink (o.isLink e)
      exact absurd (hmem.mpr hhead) htail
  have h2 : (∑ e : E(G) with (o.tail e).val ∈ V(C.val) ∧ (o.head e).val ∉ V(C.val), f e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨_, htail, hhead⟩ := Finset.mem_filter.mp he
      have hmem := C.property.isClosedSubgraph.mem_iff_of_isLink (o.isLink e)
      exact absurd (hmem.mp htail) hhead
  rw [h1, h2, sub_zero]

private theorem boundary_single_edge [Finite E(G)] [DecidableEq E(G)] [DecidableEq V(G)]
    [AddCommGroup A] (o : G.Orientation) (e₀ : E(G)) (c : A) (v : V(G)) :
    o.boundary (fun e ↦ if e = e₀ then c else 0) v =
      (if o.head e₀ = v then c else 0) - (if o.tail e₀ = v then c else 0) := by
  let _ := Fintype.ofFinite E(G)
  have hq (q : E(G) → V(G)) :
      (∑ e : E(G) with q e = v, if e = e₀ then c else 0) = if q e₀ = v then c else 0 := by
    rw [Finset.sum_filter, Finset.sum_eq_single e₀
      (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
  rw [o.boundary_eq_sum, hq o.head, hq o.tail]

private theorem boundary_restrictDeleteEdges_aux [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) {F : Set β} (f' : E(G.deleteEdges F) → A) (v : V(G)) :
    let f : E(G) → A := fun e ↦ by
      classical exact if h : e.val ∈ F then 0 else f' ⟨e.val, e.property, h⟩
    o.boundary f v = (o.restrictDeleteEdges F).boundary f' ⟨v.val, v.property⟩ := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.deleteEdges F); classical
  intro f
  have hsum_q (q : E(G) → V(G)) (q' : E(G.deleteEdges F) → V(G.deleteEdges F))
      (hq : ∀ e : E(G.deleteEdges F), (q' e).val = (q ⟨e.val, e.property.1⟩).val) :
      (∑ e : E(G) with q e = v, f e) =
        ∑ e : E(G.deleteEdges F) with q' e = ⟨v.val, v.property⟩, f' e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit : (∑ e : E(G), if q e = v then f e else 0) =
        ∑ e : E(G) with e.val ∉ F, if q e = v then f e else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.val ∈ F
      · simp [f, he]
      · simp [he]
    rw [hsplit]
    refine Finset.sum_bij (fun (e : E(G)) he ↦ ⟨e.val, e.property, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ ⟨⟨e.val, e.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property.2⟩,
        Subtype.ext rfl⟩)
      fun e he ↦ ?_
    have heF : e.val ∉ F := (Finset.mem_filter.mp he).2
    have hqe : q' ⟨e.val, e.property, heF⟩ = ⟨v.val, v.property⟩ ↔ q e = v := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hq ⟨e.val, e.property, heF⟩]
    simp [f, heF, hqe]
  rw [o.boundary_eq_sum, (o.restrictDeleteEdges F).boundary_eq_sum,
    hsum_q o.head (o.restrictDeleteEdges F).head (fun e ↦ o.restrictDeleteEdges_head F e),
    hsum_q o.tail (o.restrictDeleteEdges F).tail (fun e ↦ o.restrictDeleteEdges_tail F e)]

private theorem exists_boundary_eq_of_isForest_aux [AddCommGroup A] :
    ∀ (n : ℕ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard = n → G.IsForest → ∀ (o : G.Orientation) {b : V(G) → A},
        G.IsLocallyZeroSum b → ∃ f : E(G) → A, o.boundary f = b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G _ _ hn hF o b hb
    let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
    by_cases hE : E(G) = ∅
    · refine ⟨0, funext fun v ↦ ?_⟩
      rw [o.boundary_zero]
      let C := G.connectedComponentOf v.val v.property
      have hVC : V(C.val) = {v.val} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨G.mem_vertexSet_connectedComponentOf_self v.property, fun w hw ↦ by
          rw [mem_vertexSet_connectedComponentOf_iff] at hw
          obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hw
          cases p with
          | nil => rfl
          | cons e he _ =>
            have hem := he.edge_mem
            rw [hE] at hem
            exact absurd hem (Set.notMem_empty e)⟩
      have hC := (isLocallyZeroSum_def G b).mp hb C
      have hfilt : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(C.val)) = {v} := by
        ext w; simp [hVC, Subtype.ext_iff]
      rw [hfilt, Finset.sum_singleton] at hC
      exact hC.symm
    · obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hE
      have hbridge : G.IsBridge e := hF.isBridge he
      obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
      have hne_uv : u ≠ v := fun heq ↦
        (isLink_self_iff.mp (heq ▸ huv)).not_isBridge hbridge
      let e₀ : E(G) := ⟨e, he⟩
      have huV : u ∈ V(G) := huv.left_mem
      have hvV : v ∈ V(G) := huv.right_mem
      let G' := G.deleteEdges {e}
      have : Finite V(G') := by rw [vertexSet_deleteEdges]; infer_instance
      let _ := Fintype.ofFinite V(G')
      let o' := o.restrictDeleteEdges {e}
      have hF' : G'.IsForest := hF.anti deleteEdges_le
      have hn' : E(G').ncard < n := by
        rw [edgeSet_deleteEdges, ← hn]
        exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
      have huV' : u ∈ V(G') := by rw [vertexSet_deleteEdges]; exact huV
      have hvV' : v ∈ V(G') := by rw [vertexSet_deleteEdges]; exact hvV
      let Cu := G'.connectedComponentOf u huV'
      let Cv := G'.connectedComponentOf v hvV'
      let c : A := ∑ w : V(G) with w.val ∈ V(Cu.val), b w
      let hc_val : A := if (o.tail e₀).val = u then -c else c
      let f₀ : E(G) → A := fun e' ↦ if e' = e₀ then hc_val else 0
      have hb_f₀ : ∀ w : V(G), o.boundary f₀ w =
          (if w.val = u then c else 0) - (if w.val = v then c else 0) := fun w ↦ by
        rw [o.boundary_single_edge e₀ hc_val w]
        rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq huv with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hht : o.head e₀ = w ↔ w.val = v := by rw [Subtype.ext_iff, hh, eq_comm]
          have htt : o.tail e₀ = w ↔ w.val = u := by rw [Subtype.ext_iff, ht, eq_comm]
          have hcv : hc_val = -c := ite_eq_left_iff.mpr fun h ↦ absurd ht h
          rw [hcv]
          simp only [hht, htt]
          by_cases hwu : w.val = u <;> by_cases hwv : w.val = v
          · exact absurd (hwu.symm.trans hwv) hne_uv
          all_goals simp [hwu, hwv, hne_uv, hne_uv.symm]
        · have hne_t : (o.tail e₀).val ≠ u := fun h ↦ hne_uv (h.symm.trans ht)
          have hht : o.head e₀ = w ↔ w.val = u := by rw [Subtype.ext_iff, hh, eq_comm]
          have htt : o.tail e₀ = w ↔ w.val = v := by rw [Subtype.ext_iff, ht, eq_comm]
          have hcv : hc_val = c := ite_eq_right_iff.mpr fun h ↦ absurd h hne_t
          rw [hcv]
          simp only [hht, htt]
      have hb_f₀_u : o.boundary f₀ ⟨u, huV⟩ = c := by
        rw [hb_f₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne_uv), sub_zero]
      have hb_f₀_v : o.boundary f₀ ⟨v, hvV⟩ = -c := by
        rw [hb_f₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_uv.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_sub]
      have hb_f₀_other : ∀ w : V(G), w.val ≠ u → w.val ≠ v → o.boundary f₀ w = 0 := by
        intro w hwu hwv
        rw [hb_f₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hwu),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hwv), sub_zero]
      let b' : V(G') → A := fun w ↦ b ⟨w.val, w.property⟩ - o.boundary f₀ ⟨w.val, w.property⟩
      have hnot_reach : ¬ G'.Reachable u v := hbridge.not_reachable_deleteEdges huv
      have hCu_disj_v : v ∉ V(Cu.val) := fun hvCu ↦
        hnot_reach ((G'.mem_vertexSet_connectedComponentOf_iff huV').mp hvCu)
      have hCv_disj_u : u ∉ V(Cv.val) := fun huCv ↦
        hnot_reach ((G'.mem_vertexSet_connectedComponentOf_iff hvV').mp huCv).symm
      have hb' : G'.IsLocallyZeroSum b' := by
        rw [isLocallyZeroSum_def]
        have hsum_cast (P : α → Prop) [DecidablePred P] (g : V(G) → A) :
            (∑ w : V(G') with P w.val, g ⟨w.val, deleteEdges_le.vertexSet_mono w.property⟩) =
              ∑ w : V(G) with P w.val, g w := by
          let eV : V(G') ≃ V(G) :=
            ⟨fun w ↦ ⟨w.val, deleteEdges_le.vertexSet_mono w.property⟩,
             fun w ↦ ⟨w.val, by rw [vertexSet_deleteEdges]; exact w.property⟩,
             fun _ ↦ rfl, fun _ ↦ rfl⟩
          exact Finset.sum_equiv eV (fun w ↦ by simp [eV]) (fun _ _ ↦ rfl)
        intro D
        by_cases hDu : D = Cu
        · subst hDu
          have hsum_sub : (∑ w : V(G') with w.val ∈ V(Cu.val), b' w) =
              (∑ w : V(G) with w.val ∈ V(Cu.val), b w) -
                ∑ w : V(G) with w.val ∈ V(Cu.val), o.boundary f₀ w := by
            rw [show (∑ w : V(G') with w.val ∈ V(Cu.val), b' w) =
                ∑ w : V(G) with w.val ∈ V(Cu.val), (b w - o.boundary f₀ w) from
              hsum_cast (fun x ↦ x ∈ V(Cu.val)) (fun w ↦ b w - o.boundary f₀ w)]
            exact Finset.sum_sub_distrib (f := b) (g := o.boundary f₀)
          rw [hsum_sub]
          have hbf : (∑ w : V(G) with w.val ∈ V(Cu.val), o.boundary f₀ w) = c := by
            refine (Finset.sum_eq_single (⟨u, huV⟩ : V(G)) ?_ ?_).trans hb_f₀_u
            · intro w hw hwu
              exact hb_f₀_other w (fun h ↦ hwu (Subtype.ext h)) fun h ↦
                hCu_disj_v (h ▸ (Finset.mem_filter.mp hw).2)
            · intro h
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨u, huV⟩ : V(G)),
                G'.mem_vertexSet_connectedComponentOf_self huV'⟩) h
          rw [hbf, sub_self]
        · by_cases hDv : D = Cv
          · subst hDv
            let CG := G.connectedComponentOf u huV
            have hpart : (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(CG.val)) =
                (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(Cu.val)) ∪
                  (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(Cv.val)) := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              rw [G.mem_vertexSet_connectedComponentOf_iff huV,
                G'.mem_vertexSet_connectedComponentOf_iff huV',
                G'.mem_vertexSet_connectedComponentOf_iff hvV']
              exact huv.reachable_iff_reachable_deleteEdges_or
            have hdisj : Disjoint (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(Cu.val))
                (Finset.univ.filter fun w : V(G) ↦ w.val ∈ V(Cv.val)) :=
              Finset.disjoint_filter.mpr fun w _ hwu hwv ↦ hnot_reach <|
                ((G'.mem_vertexSet_connectedComponentOf_iff huV').mp hwu).trans
                  ((G'.mem_vertexSet_connectedComponentOf_iff hvV').mp hwv).symm
            have hsumCG := (isLocallyZeroSum_def G b).mp hb CG
            rw [hpart, Finset.sum_union hdisj] at hsumCG
            have hsumCv_b : (∑ w : V(G) with w.val ∈ V(Cv.val), b w) = -c :=
              eq_neg_of_add_eq_zero_right hsumCG
            have hsumCv_f₀ : (∑ w : V(G) with w.val ∈ V(Cv.val), o.boundary f₀ w) = -c := by
              refine (Finset.sum_eq_single (⟨v, hvV⟩ : V(G)) ?_ ?_).trans hb_f₀_v
              · intro w hw hwv
                exact hb_f₀_other w
                  (fun h ↦ hCv_disj_u (h ▸ (Finset.mem_filter.mp hw).2))
                  (fun h ↦ hwv (Subtype.ext h))
              · intro h
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨v, hvV⟩ : V(G)),
                  G'.mem_vertexSet_connectedComponentOf_self hvV'⟩) h
            have hsum_sub : (∑ w : V(G') with w.val ∈ V(Cv.val), b' w) =
                (∑ w : V(G) with w.val ∈ V(Cv.val), b w) -
                  ∑ w : V(G) with w.val ∈ V(Cv.val), o.boundary f₀ w := by
              rw [show (∑ w : V(G') with w.val ∈ V(Cv.val), b' w) =
                  ∑ w : V(G) with w.val ∈ V(Cv.val), (b w - o.boundary f₀ w) from
                hsum_cast (fun x ↦ x ∈ V(Cv.val)) (fun w ↦ b w - o.boundary f₀ w)]
              exact Finset.sum_sub_distrib (f := b) (g := o.boundary f₀)
            rw [hsum_sub, hsumCv_b, hsumCv_f₀, sub_self]
          · obtain ⟨z, hzD⟩ := D.property.nonempty
            have hzG' : z ∈ V(G') := D.property.le.vertexSet_mono hzD
            have hzG : z ∈ V(G) := deleteEdges_le.vertexSet_mono hzG'
            have hDz : D = G'.connectedComponentOf z hzG' := D.eq_connectedComponentOf hzD
            have hnzu : ¬ G'.Reachable u z := fun hrz ↦ hDu <| by
              rw [hDz]; exact (G'.connectedComponentOf_eq_connectedComponentOf_iff huV' hzG').mpr
                hrz |>.symm
            have hnzv : ¬ G'.Reachable v z := fun hrz ↦ hDv <| by
              rw [hDz]; exact (G'.connectedComponentOf_eq_connectedComponentOf_iff hvV' hzG').mpr
                hrz |>.symm
            have hGnz : ¬ G.Reachable u z := fun hrz ↦
              (huv.reachable_iff_reachable_deleteEdges_or.mp hrz).elim hnzu hnzv
            have hVD : V(D.val) = V((G.connectedComponentOf z hzG).val) := Set.ext fun w ↦ by
              rw [hDz, G'.mem_vertexSet_connectedComponentOf_iff hzG',
                G.mem_vertexSet_connectedComponentOf_iff hzG]
              refine ⟨Reachable.mono deleteEdges_le, fun hzw ↦ ?_⟩
              rcases huv.reachable_deleteEdges_or_reachable hzw with h | hzu
              · exact h
              · exact absurd hzu.symm hGnz
            have huD : u ∉ V(D.val) := fun hu ↦ hDu <|
              ConnectedComponent.eq_of_mem_of_mem hu
                (G'.mem_vertexSet_connectedComponentOf_self huV')
            have hvD : v ∉ V(D.val) := fun hv ↦ hDv <|
              ConnectedComponent.eq_of_mem_of_mem hv
                (G'.mem_vertexSet_connectedComponentOf_self hvV')
            have hsum_sub : (∑ w : V(G') with w.val ∈ V(D.val), b' w) =
                (∑ w : V(G) with w.val ∈ V((G.connectedComponentOf z hzG).val), b w) -
                  ∑ w : V(G) with w.val ∈ V(D.val), o.boundary f₀ w := by
              rw [show (∑ w : V(G') with w.val ∈ V(D.val), b' w) =
                  ∑ w : V(G) with w.val ∈ V(D.val), (b w - o.boundary f₀ w) from
                hsum_cast (fun x ↦ x ∈ V(D.val)) (fun w ↦ b w - o.boundary f₀ w),
                Finset.sum_sub_distrib, hVD]
            have hsum_f₀ : (∑ w : V(G) with w.val ∈ V(D.val), o.boundary f₀ w) = 0 :=
              Finset.sum_eq_zero fun w hw ↦ hb_f₀_other w
                (fun h ↦ huD (h ▸ (Finset.mem_filter.mp hw).2))
                (fun h ↦ hvD (h ▸ (Finset.mem_filter.mp hw).2))
            rw [hsum_sub, (isLocallyZeroSum_def G b).mp hb (G.connectedComponentOf z hzG),
              hsum_f₀, sub_zero]
      obtain ⟨f', hf'⟩ := ih E(G').ncard hn' G' rfl hF' o' hb'
      let f₁ : E(G) → A :=
          fun e' ↦ if h : e'.val ∈ ({e} : Set β) then 0 else f' ⟨e'.val, e'.property, h⟩
      have hf₁ : ∀ w : V(G), o.boundary f₁ w = o'.boundary f' ⟨w.val, w.property⟩ :=
        fun w ↦ o.boundary_restrictDeleteEdges_aux (F := {e}) f' w
      refine ⟨f₀ + f₁, funext fun w ↦ ?_⟩
      rw [o.boundary_add, hf₁ w, show (⟨w.val, w.property⟩ : V(G')) = w from rfl, hf']
      change o.boundary f₀ w + (b w - o.boundary f₀ w) = b w
      abel

/-- **Converse boundary condition (Jaeger--Linial--Payan--Tarsi 1992, Proposition 2.1)**:
every locally zero-sum vertex function on a finite multigraph is the boundary of some edge
assignment. -/
theorem exists_boundary_eq_of_isLocallyZeroSum [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) {b : V(G) → A} (hb : G.IsLocallyZeroSum b) :
    ∃ f : E(G) → A, o.boundary f = b := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have : Finite V(F) := by rw [hF.vertexSet_eq]; infer_instance
  have : Finite E(F) := hF.finite_edgeSet
  have hbF : F.IsLocallyZeroSum (fun v : V(F) ↦ b ⟨v.val, hF.le.vertexSet_mono v.property⟩) :=
    (hF.isLocallyZeroSum_iff b).mpr hb
  let oF : F.Orientation :=
    ⟨fun e ↦ ⟨(o.tail ⟨e.val, hF.le.edgeSet_mono e.property⟩).val,
        hF.vertexSet_eq.symm ▸ (o.tail ⟨e.val, hF.le.edgeSet_mono e.property⟩).property⟩,
     fun e ↦ ⟨(o.head ⟨e.val, hF.le.edgeSet_mono e.property⟩).val,
        hF.vertexSet_eq.symm ▸ (o.head ⟨e.val, hF.le.edgeSet_mono e.property⟩).property⟩,
     fun e ↦ (hF.le.isLink_iff e.property).mpr (o.isLink ⟨e.val, hF.le.edgeSet_mono e.property⟩)⟩
  obtain ⟨fF, hfF⟩ := exists_boundary_eq_of_isForest_aux E(F).ncard F rfl hF.isForest oF hbF
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(F); classical
  let f : E(G) → A := fun e ↦ if h : e.val ∈ E(F) then fF ⟨e.val, h⟩ else 0
  refine ⟨f, funext fun v ↦ ?_⟩
  have hsum_q (q : E(G) → V(G)) (qF : E(F) → V(F))
      (hq : ∀ e : E(F), (qF e).val = (q ⟨e.val, hF.le.edgeSet_mono e.property⟩).val) :
      (∑ e : E(G) with q e = v, f e) =
        ∑ e : E(F) with qF e = ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩, fF e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit : (∑ e : E(G), if q e = v then f e else 0) =
        ∑ e : E(G) with e.val ∈ E(F), if q e = v then f e else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.val ∈ E(F) <;> simp [f, he]
    rw [hsplit]
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ ⟨⟨e.val, hF.le.edgeSet_mono e.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, Subtype.ext rfl⟩)
      fun e he ↦ ?_
    have heF : e.val ∈ E(F) := (Finset.mem_filter.mp he).2
    have hqe : qF ⟨e.val, heF⟩ = ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩ ↔ q e = v := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hq ⟨e.val, heF⟩]
    simp [f, heF, hqe]
  rw [o.boundary_eq_sum, hsum_q o.head oF.head (fun _ ↦ rfl),
    hsum_q o.tail oF.tail (fun _ ↦ rfl), ← oF.boundary_eq_sum]
  exact congrFun hfF ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩

/-- **Boundary realizability characterization**: a vertex function `b : V(G) → A` lies in the
image of `o.boundary` if and only if `b` is locally zero-sum on `G`. -/
theorem exists_boundary_eq_iff [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (b : V(G) → A) :
    (∃ f : E(G) → A, o.boundary f = b) ↔ G.IsLocallyZeroSum b :=
  ⟨fun ⟨f, hf⟩ ↦ hf ▸ o.isLocallyZeroSum_boundary f, o.exists_boundary_eq_of_isLocallyZeroSum⟩

end Orientation

end BoundaryRealizability

/-! ### Flow Space Parameterization and Cardinalities -/

section FlowSpaceCard

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

namespace Orientation

/-- Restricting an `A`-flow of `G` to the co-forest edges `E(G) \ E(F)` outside any spanning
forest `F` of `G` is a bijection onto `(↥(E(G) \ E(F)) → A)`. -/
noncomputable def isFlowRestrictEquiv [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) {F : Graph α β} (hF : F.IsSpanningForest G) :
    {f : E(G) → A // o.IsFlow f} ≃ (↥(E(G) \ E(F)) → A) := by
  classical
  have : Finite V(F) := by rw [hF.vertexSet_eq]; infer_instance
  have : Finite E(F) := hF.finite_edgeSet
  let oF : F.Orientation :=
    ⟨fun e ↦ ⟨(o.tail ⟨e.val, hF.le.edgeSet_mono e.property⟩).val,
        hF.vertexSet_eq.symm ▸ (o.tail ⟨e.val, hF.le.edgeSet_mono e.property⟩).property⟩,
     fun e ↦ ⟨(o.head ⟨e.val, hF.le.edgeSet_mono e.property⟩).val,
        hF.vertexSet_eq.symm ▸ (o.head ⟨e.val, hF.le.edgeSet_mono e.property⟩).property⟩,
     fun e ↦ (hF.le.isLink_iff e.property).mpr (o.isLink ⟨e.val, hF.le.edgeSet_mono e.property⟩)⟩
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(F)
  have hbound_ext (h : E(F) → A) :
      let h₀ : E(G) → A := fun e ↦ if he : e.val ∈ E(F) then h ⟨e.val, he⟩ else 0
      ∀ v : V(G), o.boundary h₀ v = oF.boundary h ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩ := by
    intro h₀ v
    have hsum_q (q : E(G) → V(G)) (qF : E(F) → V(F))
        (hq : ∀ e : E(F), (qF e).val = (q ⟨e.val, hF.le.edgeSet_mono e.property⟩).val) :
        (∑ e : E(G) with q e = v, h₀ e) =
          ∑ e : E(F) with qF e = ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩, h e := by
      rw [Finset.sum_filter, Finset.sum_filter]
      have hsplit : (∑ e : E(G), if q e = v then h₀ e else 0) =
          ∑ e : E(G) with e.val ∈ E(F), if q e = v then h₀ e else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases he : e.val ∈ E(F) <;> simp [h₀, he]
      rw [hsplit]
      refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e _ ↦ ⟨⟨e.val, hF.le.edgeSet_mono e.property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, Subtype.ext rfl⟩)
        fun e he ↦ ?_
      have heF : e.val ∈ E(F) := (Finset.mem_filter.mp he).2
      have hqe : qF ⟨e.val, heF⟩ = ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩ ↔ q e = v := by
        rw [Subtype.ext_iff, Subtype.ext_iff, hq ⟨e.val, heF⟩]
      simp [h₀, heF, hqe]
    rw [o.boundary_eq_sum, oF.boundary_eq_sum,
      hsum_q o.head oF.head (fun _ ↦ rfl), hsum_q o.tail oF.tail (fun _ ↦ rfl)]
  have hforest_zero : ∀ f : E(G) → A, o.IsFlow f →
      (∀ e : ↥(E(G) \ E(F)), f ⟨e.val, e.property.1⟩ = 0) → f = 0 := by
    intro f hf hco
    let h : E(F) → A := fun e ↦ f ⟨e.val, hF.le.edgeSet_mono e.property⟩
    have hf_eq : f = fun e ↦ if he : e.val ∈ E(F) then h ⟨e.val, he⟩ else 0 := funext fun e ↦ by
      split_ifs with he
      · rfl
      · exact hco ⟨e.val, e.property, he⟩
    have hh_flow : oF.IsFlow h := (oF.isFlow_def h).mpr fun w ↦ by
      have hv := (o.isFlow_def f).mp hf ⟨w.val, hF.le.vertexSet_mono w.property⟩
      rw [hf_eq, hbound_ext h ⟨w.val, hF.le.vertexSet_mono w.property⟩] at hv
      exact hv
    funext e
    by_cases he : e.val ∈ E(F)
    · exact hF.isForest.isBridge he |>.flow_eq_zero hh_flow
    · exact hco ⟨e.val, e.property, he⟩
  let build : (↥(E(G) \ E(F)) → A) → {f : E(G) → A // o.IsFlow f} := fun g ↦ by
    let g₀ : E(G) → A := fun e ↦ if he : e.val ∈ E(F) then 0 else g ⟨e.val, e.property, he⟩
    have hbF : F.IsLocallyZeroSum
        (fun w : V(F) ↦ (-o.boundary g₀) ⟨w.val, hF.le.vertexSet_mono w.property⟩) :=
      (hF.isLocallyZeroSum_iff (-o.boundary g₀)).mpr (o.isLocallyZeroSum_boundary g₀).neg
    let h : E(F) → A := (oF.exists_boundary_eq_of_isLocallyZeroSum hbF).choose
    have hh : oF.boundary h =
        fun w : V(F) ↦ (-o.boundary g₀) ⟨w.val, hF.le.vertexSet_mono w.property⟩ :=
      (oF.exists_boundary_eq_of_isLocallyZeroSum hbF).choose_spec
    let h₀ : E(G) → A := fun e ↦ if he : e.val ∈ E(F) then h ⟨e.val, he⟩ else 0
    refine ⟨g₀ + h₀, (o.isFlow_def _).mpr fun v ↦ ?_⟩
    rw [o.boundary_add, hbound_ext h v, congrFun hh ⟨v.val, hF.vertexSet_eq.symm ▸ v.property⟩]
    change o.boundary g₀ v + -o.boundary g₀ v = 0
    exact add_neg_cancel _
  exact
    { toFun := fun f e ↦ f.val ⟨e.val, e.property.1⟩
      invFun := build
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
        have hdiff_flow : o.IsFlow ((build (fun e ↦ f ⟨e.val, e.property.1⟩)).val - f) :=
          (build fun e ↦ f ⟨e.val, e.property.1⟩).property.sub hf
        have hdiff_co : ∀ e : ↥(E(G) \ E(F)),
            ((build (fun e ↦ f ⟨e.val, e.property.1⟩)).val - f) ⟨e.val, e.property.1⟩ = 0 :=
                fun e ↦ by
          change (if he : e.val ∈ E(F) then _ else _) +
            (if he : e.val ∈ E(F) then _ else _) - f ⟨e.val, e.property.1⟩ = 0
          simp [e.property.2]
        exact eq_of_sub_eq_zero (hforest_zero _ hdiff_flow hdiff_co)
      right_inv := fun g ↦ funext fun e ↦ by
        change (if he : e.val ∈ E(F) then _ else _) + (if he : e.val ∈ E(F) then _ else _) = g e
        simp [e.property.2] }

/-- **Flow-space cardinality**: for any finite multigraph `G` and finite additive abelian group `A`,
the number of `A`-flows on `G` equals `(Fintype.card A) ^ G.cyclomaticNumber`. -/
theorem card_isFlow_eq [Finite V(G)] [Finite E(G)] [AddCommGroup A] [Fintype A]
    (o : G.Orientation) :
    Nat.card {f : E(G) → A // o.IsFlow f} = Fintype.card A ^ G.cyclomaticNumber := by
  obtain ⟨F, hF⟩ := G.exists_isSpanningForest
  have : Finite ↥(E(G) \ E(F)) := ((Set.toFinite E(G)).subset Set.sdiff_subset).to_subtype
  rw [Nat.card_congr (o.isFlowRestrictEquiv hF), Nat.card_fun,
    Nat.card_eq_fintype_card (α := A), Nat.card_coe_set_eq,
    hF.ncard_sdiff_edgeSet_eq_cyclomaticNumber]

/-- Shifting by a fixed solution identifies the `(A, b)`-flow fibre with the `A`-flow space. -/
noncomputable def boundaryEqEquivIsFlow [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) {b : V(G) → A} (hb : G.IsLocallyZeroSum b) :
    {f : E(G) → A // o.boundary f = b} ≃ {f : E(G) → A // o.IsFlow f} :=
  let f₀ := (o.exists_boundary_eq_of_isLocallyZeroSum hb).choose
  have hf₀ : o.boundary f₀ = b := (o.exists_boundary_eq_of_isLocallyZeroSum hb).choose_spec
  { toFun := fun ⟨f, hf⟩ ↦ ⟨f - f₀, (o.isFlow_def _).mpr fun v ↦ by
      rw [o.boundary_sub, hf, hf₀, sub_self]⟩
    invFun := fun ⟨g, hg⟩ ↦ ⟨g + f₀, funext fun v ↦ by
      rw [o.boundary_add, (o.isFlow_def g).mp hg v, zero_add, hf₀]⟩
    left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (sub_add_cancel f f₀)
    right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (add_sub_cancel_right g f₀) }

/-- When `b` is locally zero-sum on `G`, the number of `(A, b)`-flows on `G` equals
`(Fintype.card A) ^ G.cyclomaticNumber`. -/
theorem card_boundary_eq [Finite V(G)] [Finite E(G)] [AddCommGroup A] [Fintype A]
    (o : G.Orientation) {b : V(G) → A} (hb : G.IsLocallyZeroSum b) :
    Nat.card {f : E(G) → A // o.boundary f = b} = Fintype.card A ^ G.cyclomaticNumber := by
  rw [Nat.card_congr (o.boundaryEqEquivIsFlow hb), o.card_isFlow_eq]

/-- When `b` is not locally zero-sum on `G`, there are no `(A, b)`-flows on `G`. -/
theorem card_boundary_eq_zero [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) {b : V(G) → A} (hb : ¬ G.IsLocallyZeroSum b) :
    Nat.card {f : E(G) → A // o.boundary f = b} = 0 := by
  have : IsEmpty {f : E(G) → A // o.boundary f = b} :=
    ⟨fun ⟨f, hf⟩ ↦ hb ((o.exists_boundary_eq_iff b).mp ⟨f, hf⟩)⟩
  exact Nat.card_of_isEmpty

end Orientation

end FlowSpaceCard

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev k4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

/-- Positive witness on `K_4`: `K_4` has cyclomatic number `3` and `27` `ZMod 3`-flows. -/
theorem Orientation.card_isFlow_k4_zmod_three :
    let K₄ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    K₄.cyclomaticNumber = 3 ∧
      Nat.card {f : E(K₄) → ZMod 3 // (Orientation.ofEdgeEnds K₄).IsFlow f} = 27 := by
  dsimp only
  have hE : E(k4Graph) = (⊤ : SimpleGraph (Fin 4)).edgeSet := rfl
  have hconn : k4Graph.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [k4Graph]⟩, fun x y _ _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl (by simp [k4Graph])
    · exact IsLink.reachable (e := s(x, y)) (by simp [k4Graph, hxy])
  have hcomp : k4Graph.componentCount = 1 := componentCount_eq_one_iff.mpr hconn
  have hcardV : V(k4Graph).ncard = 4 := by simp
  have hcardE : E(k4Graph).ncard = 6 := by
    rw [hE, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hcyc : k4Graph.cyclomaticNumber = 3 := by
    rw [cyclomaticNumber_def, hcomp, hcardV, hcardE]
  refine ⟨hcyc, ?_⟩
  rw [(Orientation.ofEdgeEnds k4Graph).card_isFlow_eq, hcyc, ZMod.card 3]; decide

/-- Positive witness for nonzero locally zero-sum boundary: on the `2`-edge `Bool`-banana
multigraph, the nonzero balanced vertex demand `(1, -1)` over `ZMod 3` is realized by `3` flows. -/
theorem Orientation.exists_boundary_eq_banana_nonzero :
    let B₂ := Graph.banana false true (Set.univ : Set (Fin 2))
    let b : V(B₂) → ZMod 3 := fun v ↦ if v.val = false then 1 else -1
    B₂.IsLocallyZeroSum b ∧
      Nat.card {f : E(B₂) → ZMod 3 // (Orientation.ofEdgeEnds B₂).boundary f = b} = 3 := by
  dsimp only
  let B₂ := Graph.banana false true (Set.univ : Set (Fin 2))
  let b : V(B₂) → ZMod 3 := fun v ↦ if v.val = false then 1 else -1
  let _ : Fintype V(B₂) := Fintype.ofFinite V(B₂)
  have hconn : B₂.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)
  have hb : B₂.IsLocallyZeroSum b := (hconn.isLocallyZeroSum_iff b).mpr <| by
    have hsum : ∑ v : V(B₂), b v = b ⟨false, by simp [B₂]⟩ + b ⟨true, by simp [B₂]⟩ := by
      have huniv : (Finset.univ : Finset V(B₂)) =
          {⟨false, by simp [B₂]⟩, ⟨true, by simp [B₂]⟩} := by
        ext ⟨x, hx⟩; cases x <;> simp
      rw [huniv, Finset.sum_pair (by simp)]
    rw [hsum]; decide
  have hcardV : V(B₂).ncard = 2 := by
    rw [vertexSet_banana]; exact Set.ncard_pair (by decide)
  have hcardE : E(B₂).ncard = 2 := by
    rw [edgeSet_banana]; simp
  have hcyc : B₂.cyclomaticNumber = 1 := by
    rw [cyclomaticNumber_def, componentCount_banana Set.univ_nonempty, hcardV, hcardE]
  refine ⟨hb, ?_⟩
  rw [(Orientation.ofEdgeEnds B₂).card_boundary_eq hb, hcyc, ZMod.card 3, pow_one]

/-- Sharpness witness: on the edgeless two-vertex graph, a globally zero-sum function `b` taking
values `1` and `-1` over `ZMod 3` fails `IsLocallyZeroSum`, so it admits no realizing flow. -/
theorem Orientation.not_exists_boundary_eq_disconnected :
    let D₂ := Graph.noEdge ({false, true} : Set Bool) (Fin 0)
    let b : V(D₂) → ZMod 3 := fun v ↦ if v.val = false then 1 else -1
    (∑ x : Bool, b ⟨x, by cases x <;> simp [D₂]⟩ = 0) ∧ ¬ D₂.IsLocallyZeroSum b ∧
      ¬ ∃ f : E(D₂) → ZMod 3, (Orientation.ofEdgeEnds D₂).boundary f = b := by
  dsimp only
  let D₂ := Graph.noEdge ({false, true} : Set Bool) (Fin 0)
  let b : V(D₂) → ZMod 3 := fun v ↦ if v.val = false then 1 else -1
  have hglob : ∑ x : Bool, b ⟨x, by cases x <;> simp [D₂]⟩ = 0 := by decide
  have hnot : ¬ D₂.IsLocallyZeroSum b := fun h ↦ by
    let _ : Fintype V(D₂) := Fintype.ofFinite V(D₂)
    classical
    let C := D₂.connectedComponentOf false (by simp [D₂])
    have hVC : V(C.val) = {false} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨D₂.mem_vertexSet_connectedComponentOf_self (by simp [D₂]), fun w hw ↦ by
        rw [mem_vertexSet_connectedComponentOf_iff] at hw
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hw
        cases p with
        | nil => rfl
        | cons _ he _ => exact (by simpa [D₂] using he.edge_mem : False).elim⟩
    have hC := (isLocallyZeroSum_def D₂ b).mp h C
    have hfilt : (Finset.univ.filter fun w : V(D₂) ↦ w.val ∈ V(C.val)) =
        {⟨false, by simp [D₂]⟩} := by
      ext ⟨w, hw⟩; simp [hVC]
    rw [hfilt, Finset.sum_singleton] at hC
    exact absurd hC (by decide)
  exact ⟨hglob, hnot, fun hex ↦
    hnot (((Orientation.ofEdgeEnds D₂).exists_boundary_eq_iff b).mp hex)⟩

end Witnesses

end Graph

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.NowhereZeroFlow.Lifting

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Graph.Tree
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge

/-!
# Seymour's 6-Flow Theorem

This module proves **Seymour's 6-Flow Theorem** (1981) completely under standard Lean axioms
over `Graph α β`: every finite bridgeless multigraph admits a nowhere-zero `(ZMod 2 × ZMod 3)`-flow
and hence, via the Chinese Remainder Theorem (`ZMod 2 × ZMod 3 ≃+ ZMod 6`) and Tutte's lifting
theorem (`Graph.Orientation.exists_intLift`), a nowhere-zero integer `6`-flow.

The proof reduces by strong induction on `V(G).ncard + E(G).ncard` (eliminating empty edge sets,
loops, disconnected graphs, and $2$-edge cuts via edge contraction) to finite connected loopless
$3$-edge-connected multigraphs. In the $3$-edge-connected case, Seymour's greedy-extension and
leaf-bridge-component Menger step builds an even subgraph `F` together with a `ZMod 3`-flow `f₃`
nonzero on `E(G) \ F`; pairing the Eulerian `ZMod 2`-flow supported on `F` with `f₃` yields a
nowhere-zero `(ZMod 2 × ZMod 3)`-flow.

## Main declarations

* `Graph.Orientation.isIntKFlow_mono`: monotonicity of `IsIntKFlow` in the threshold `k`.
* `Graph.Orientation.exists_isNowhereZeroFlow_zmod2_prod_zmod3_of_forall_not_isBridge`: every
  finite bridgeless multigraph admits a nowhere-zero `(ZMod 2 × ZMod 3)`-flow under any
  orientation.
* `Graph.Orientation.exists_isIntKFlow_six_of_forall_not_isBridge`,
  `Graph.exists_isIntKFlow_six_of_forall_not_isBridge`: **Seymour's 6-Flow Theorem** in
  orientation-indexed and orientation-existential forms.
* `Graph.exists_isIntKFlow_six_banana_bool_fin_three`,
  `Graph.not_exists_isIntKFlow_six_banana_bool_fin_one`: positive bridgeless and negative
  bridge-obstruction non-vacuity witnesses.

## References

* P. D. Seymour, *Nowhere-zero 6-flows*, J. Combin. Theory Ser. B 30 (1981), 130–135.
* Shiva Kintali, *Three-Bit Flows and Cycle Covers. Part I*, arXiv:2607.14140 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Graph

/-! ### Monotonicity of Integer `k`-Flows -/

section Monotonicity

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Orientation

/-- Every nowhere-zero integer `k`-flow is also a nowhere-zero integer `l`-flow for `k ≤ l`. -/
theorem isIntKFlow_mono [Finite E(G)] (o : G.Orientation) {k l : ℕ} (hkl : k ≤ l)
    {F : E(G) → ℤ} (hF : o.IsIntKFlow k F) : o.IsIntKFlow l F :=
  (o.isIntKFlow_def l F).mpr
    ⟨((o.isIntKFlow_def k F).mp hF).1,
      fun e ↦ lt_of_lt_of_le (((o.isIntKFlow_def k F).mp hF).2 e) (Int.ofNat_le.mpr hkl)⟩

end Orientation

end Monotonicity

/-! ### Inductive Reductions to 3-Edge-Connected Loopless Multigraphs -/

section Reductions

variable {α : Type u} {β : Type v} {G : Graph α β}

private def restrictEdgesOrient (o : G.Orientation) (R : Set β) :
    (G.restrict R).Orientation where
  tail e := ⟨(o.tail ⟨e.val, restrict_le.edgeSet_mono e.property⟩).val,
    (o.tail ⟨e.val, restrict_le.edgeSet_mono e.property⟩).property⟩
  head e := ⟨(o.head ⟨e.val, restrict_le.edgeSet_mono e.property⟩).val,
    (o.head ⟨e.val, restrict_le.edgeSet_mono e.property⟩).property⟩
  isLink e := ⟨e.property.2, o.isLink ⟨e.val, restrict_le.edgeSet_mono e.property⟩⟩

private def restrictDeleteEdgesOrient (o : G.Orientation) (D : Set β) :
    (G.deleteEdges D).Orientation where
  tail e := ⟨(o.tail ⟨e.val, e.property.1⟩).val, (o.tail ⟨e.val, e.property.1⟩).property⟩
  head e := ⟨(o.head ⟨e.val, e.property.1⟩).val, (o.head ⟨e.val, e.property.1⟩).property⟩
  isLink e := (G.deleteEdges_isLink D e.val _ _).mpr ⟨o.isLink ⟨e.val, e.property.1⟩, e.property.2⟩

private lemma isClosedSubgraph_ends_mem {H : Graph α β} (hH : H ≤c G) {e : β} {x y : α}
    (he : e ∈ E(H)) (hxy : G.IsLink e x y) : x ∈ V(H) ∧ y ∈ V(H) := by
  obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet he
  rcases (huv.mono hH.le).eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨huv.left_mem, huv.right_mem⟩
  · exact ⟨huv.right_mem, huv.left_mem⟩

private def restrictClosedOrient {H : Graph α β} (o : G.Orientation) (hH : H ≤c G) :
    H.Orientation where
  tail e := ⟨(o.tail ⟨e.val, hH.le.edgeSet_mono e.property⟩).val,
    (isClosedSubgraph_ends_mem hH e.property (o.isLink ⟨e.val, hH.le.edgeSet_mono e.property⟩)).1⟩
  head e := ⟨(o.head ⟨e.val, hH.le.edgeSet_mono e.property⟩).val,
    (isClosedSubgraph_ends_mem hH e.property (o.isLink ⟨e.val, hH.le.edgeSet_mono e.property⟩)).2⟩
  isLink e := (hH.isLink_congr (isClosedSubgraph_ends_mem hH e.property
    (o.isLink ⟨e.val, hH.le.edgeSet_mono e.property⟩)).1).mpr
        (o.isLink ⟨e.val, hH.le.edgeSet_mono e.property⟩)

private lemma not_isBridge_deleteEdges_of_isLoopAt (hbr : ∀ e, ¬ G.IsBridge e)
    {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v) :
    ∀ e, ¬ (G.deleteEdges {ℓ}).IsBridge e := by
  intro e he
  obtain ⟨S, hS⟩ := isEdgeCut_iff.mp he.isEdgeCut_singleton
  exact hbr e (isEdgeCut_iff.mpr ⟨S, by
    rw [← hS, G.edgeCut_deleteEdges, sdiff_singleton_eq_self hl.notMem_edgeCut]⟩)

private lemma exists_nzf_of_deleteLoop {A : Type*} [AddCommGroup A] {ℓ : β} {v : α}
    [Finite E(G)] [Finite E(G.deleteEdges {ℓ})] (o : G.Orientation) (hl : G.IsLoopAt ℓ v)
    (a : A) (ha : a ≠ 0)
    (hg : ∃ g : E(G.deleteEdges {ℓ}) → A, (restrictDeleteEdgesOrient o {ℓ}).IsNowhereZeroFlow g) :
    ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  classical
  let G' := G.deleteEdges {ℓ}
  let o' := restrictDeleteEdgesOrient o {ℓ}
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G')
  obtain ⟨g, hg⟩ := hg
  obtain ⟨hg_flow, hg_nz⟩ := (o'.isNowhereZeroFlow_def g).mp hg
  let f : E(G) → A := fun e ↦ if h : e.val = ℓ then a else g ⟨e.val, e.property, h⟩
  let e₀ : E(G) := ⟨ℓ, hl.edge_mem⟩
  have hE' : E(G') = E(G) \ {ℓ} := edgeSet_deleteEdges G {ℓ}
  have hmemE (e : E(G')) : e.val ∈ E(G) ∧ e.val ≠ ℓ := by
    have hm : e.val ∈ E(G) \ {ℓ} := hE' ▸ e.property
    exact ⟨hm.1, fun h ↦ hm.2 (Set.mem_singleton_iff.mpr h)⟩
  have hhead_loop : o.head e₀ = o.tail e₀ :=
    ((o.tail_eq_head_iff_isLoopAt e₀).mpr (by
      rwa [(o.tail_inc e₀).eq_or_eq_of_isLink hl |>.elim id id])).symm
  refine ⟨f, (o.isNowhereZeroFlow_def f).mpr ⟨(o.isFlow_def f).mpr fun x ↦ ?_, fun e ↦ ?_⟩⟩
  · have hsplit (fn : E(G) → V(G)) (fn' : E(G') → V(G'))
        (hfn : ∀ e : E(G'), (fn' e).val = (fn ⟨e.val, (hmemE e).1⟩).val) :
        (∑ e : E(G) with fn e = x, f e) =
          (∑ e : E(G') with fn' e = ⟨x.val, x.property⟩, g e) + (if fn e₀ = x then a else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), add_comm]
      congr 1
      · refine (Finset.sum_bij (fun (e : E(G')) _ ↦ (⟨e.val, (hmemE e).1⟩ : E(G)))
          (fun e _ ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ (hmemE e).2 (congrArg (fun y : E(G) ↦ y.val) h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(G) ↦ y.val) h))
          (fun e he ↦ ⟨⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦
            (Finset.mem_erase.mp he).1 (Subtype.ext (Set.mem_singleton_iff.mp hm))⟩⟩,
            Finset.mem_univ _, rfl⟩) fun e _ ↦ ?_).symm
        have he_ne : e.val ≠ ℓ := (hmemE e).2
        have he_sub : (⟨e.val, (hmemE e).1, he_ne⟩ : E(G')) = e := Subtype.ext rfl
        simp [f, he_ne, he_sub, Subtype.ext_iff, hfn e]
      · simp [f, e₀]
    rw [o.boundary_eq_sum, hsplit o.head o'.head (fun _ ↦ rfl),
      hsplit o.tail o'.tail (fun _ ↦ rfl), hhead_loop]
    have hb0 := (o'.isFlow_def g).mp hg_flow ⟨x.val, x.property⟩
    rw [o'.boundary_eq_sum] at hb0
    rw [add_sub_add_right_eq_sub, hb0]
  · dsimp only [f]; split_ifs with h; exacts [ha, hg_nz ⟨e.val, e.property, h⟩]

private lemma exists_nzf_of_closed_split {A : Type*} [AddCommGroup A] [Finite E(G)]
    {H₁ H₂ : Graph α β} [Finite E(H₁)] [Finite E(H₂)]
    (o : G.Orientation) (h₁ : H₁ ≤c G) (h₂ : H₂ ≤c G)
    (hVcov : V(G) ⊆ V(H₁) ∪ V(H₂)) (hdisj : Disjoint E(H₁) E(H₂))
    (hEcov : E(G) ⊆ E(H₁) ∪ E(H₂))
    (hf₁ : ∃ f₁ : E(H₁) → A, (restrictClosedOrient o h₁).IsNowhereZeroFlow f₁)
    (hf₂ : ∃ f₂ : E(H₂) → A, (restrictClosedOrient o h₂).IsNowhereZeroFlow f₂) :
    ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  classical
  let o₁ := restrictClosedOrient o h₁
  let o₂ := restrictClosedOrient o h₂
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(H₁)
  let _ := Fintype.ofFinite E(H₂)
  obtain ⟨f₁, hf₁⟩ := hf₁
  obtain ⟨f₂, hf₂⟩ := hf₂
  obtain ⟨hf₁_flow, hf₁_nz⟩ := (o₁.isNowhereZeroFlow_def f₁).mp hf₁
  obtain ⟨hf₂_flow, hf₂_nz⟩ := (o₂.isNowhereZeroFlow_def f₂).mp hf₂
  let f : E(G) → A := fun e ↦
    if h : e.val ∈ E(H₁) then f₁ ⟨e.val, h⟩
    else f₂ ⟨e.val, (hEcov e.property).resolve_left h⟩
  refine ⟨f, (o.isNowhereZeroFlow_def f).mpr ⟨(o.isFlow_def f).mpr fun x ↦ ?_, fun e ↦ ?_⟩⟩
  · have hsum_closed (H : Graph α β) (hH : H ≤c G) (oH : H.Orientation) [Fintype E(H)]
        (hoH : ∀ e : E(H), (oH.tail e).val = (o.tail ⟨e.val, hH.le.edgeSet_mono e.property⟩).val ∧
          (oH.head e).val = (o.head ⟨e.val, hH.le.edgeSet_mono e.property⟩).val)
        (fH : E(H) → A) (hfH : ∀ (e : E(G)) (he : e.val ∈ E(H)), f e = fH ⟨e.val, he⟩)
        (hx : x.val ∈ V(H)) :
        o.boundary f x = oH.boundary fH ⟨x.val, hx⟩ := by
      have hside (fn : E(G) → V(G)) (fnH : E(H) → V(H))
          (hfn : ∀ e : E(H), (fnH e).val = (fn ⟨e.val, hH.le.edgeSet_mono e.property⟩).val)
          (hinc : ∀ e : E(G), fn e = x → G.Inc e.val x.val) :
          (∑ e : E(G) with fn e = x, f e) = ∑ e : E(H) with fnH e = ⟨x.val, hx⟩, fH e :=
        Finset.sum_bij (fun (e : E(G)) he ↦ ⟨e.val, hH.closed
            (hinc e (Finset.mem_filter.mp he).2) hx⟩)
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext
            ((hfn _).trans (congrArg (fun y : V(G) ↦ y.val) (Finset.mem_filter.mp he).2))⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(H) ↦ y.val) h))
          (fun e he ↦ ⟨⟨e.val, hH.le.edgeSet_mono e.property⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext
              ((hfn e).symm.trans (congrArg (fun y : V(H) ↦ y.val)
                (Finset.mem_filter.mp he).2))⟩, rfl⟩)
          (fun e he ↦ hfH e (hH.closed (hinc e (Finset.mem_filter.mp he).2) hx))
      rw [o.boundary_eq_sum, oH.boundary_eq_sum,
        hside o.head oH.head (fun e ↦ (hoH e).2) (fun e heq ↦ heq ▸ o.head_inc e),
        hside o.tail oH.tail (fun e ↦ (hoH e).1) (fun e heq ↦ heq ▸ o.tail_inc e)]
    rcases hVcov x.property with hx1 | hx2
    · rw [hsum_closed H₁ h₁ o₁ (fun _ ↦ ⟨rfl, rfl⟩) f₁
        (fun e he ↦ by simp [f, he]) hx1]
      exact (o₁.isFlow_def f₁).mp hf₁_flow ⟨x.val, hx1⟩
    · rw [hsum_closed H₂ h₂ o₂ (fun _ ↦ ⟨rfl, rfl⟩) f₂
        (fun e he ↦ by simp [f, hdisj.notMem_of_mem_right he]) hx2]
      exact (o₂.isFlow_def f₂).mp hf₂_flow ⟨x.val, hx2⟩
  · dsimp only [f]; split_ifs; exacts [hf₁_nz _, hf₂_nz _]

private lemma exists_two_edge_disconnect [Finite E(G)] (hconn : G.Connected)
    (hbr : ∀ e, ¬ G.IsBridge e) (hnot3 : ¬ G.IsEdgeConnected 3) :
    ∃ e₁ e₂ : β, e₁ ≠ e₂ ∧ e₁ ∈ E(G) ∧ e₂ ∈ E(G) ∧ ¬ (G.deleteEdges {e₁, e₂}).Connected := by
  rw [isEdgeConnected_iff_forall_connected hconn.nonempty] at hnot3
  push Not at hnot3
  obtain ⟨F, hF_lt, hF_nc⟩ := hnot3
  let F' := F ∩ E(G)
  have hdel : G.deleteEdges F' = G.deleteEdges F := by
    ext x y z
    · simp
    · simp only [deleteEdges_isLink, mem_inter_iff, F']
      exact ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun hmem ↦ hn ⟨hmem, h.edge_mem⟩⟩,
        fun ⟨h, hn⟩ ↦ ⟨h, fun hmem ↦ hn hmem.1⟩⟩
  have hF'_nc : ¬ (G.deleteEdges F').Connected := hdel ▸ hF_nc
  have hF'_enc : F'.encard < (3 : ℕ∞) :=
    (Set.encard_le_encard Set.inter_subset_left).trans_lt hF_lt
  have hF'_fin : F'.Finite := (Set.toFinite E(G)).subset Set.inter_subset_right
  have hF'_ncard : F'.ncard < 3 := by
    rw [← hF'_fin.cast_ncard_eq] at hF'_enc
    exact_mod_cast hF'_enc
  have hF'_ne0 : F'.ncard ≠ 0 := fun h0 ↦ by
    have heq : F' = ∅ := (Set.ncard_eq_zero hF'_fin).mp h0
    rw [heq, deleteEdges_empty] at hF'_nc
    exact hF'_nc hconn
  have hF'_ne1 : F'.ncard ≠ 1 := fun h1 ↦ by
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
    rw [he] at hF'_nc
    exact hbr e (hconn.isBridge_iff_not_connected_deleteEdges.mpr hF'_nc)
  obtain ⟨e₁, e₂, hne, heq⟩ := Set.ncard_eq_two.mp (show F'.ncard = 2 by omega)
  refine ⟨e₁, e₂, hne, ?_, ?_, heq ▸ hF'_nc⟩
  · exact Set.inter_subset_right (heq ▸ mem_insert e₁ {e₂})
  · exact Set.inter_subset_right (heq ▸ mem_insert_of_mem e₁ rfl)

private lemma not_isBridge_contractEdges (hbr : ∀ e, ¬ G.IsBridge e) (C : Set β) :
    ∀ e, ¬ (G.contractEdges C).IsBridge e := by
  intro e he
  obtain ⟨S', hS'⟩ := isEdgeCut_iff.mp he.isEdgeCut_singleton
  have hcut : G.edgeCut (G.contractProj C ⁻¹' S') = {e} := by
    rw [← hS']
    ext f
    simp only [mem_edgeCut_iff, Set.mem_preimage, contractEdges_isLink]
    constructor
    · rintro ⟨x, y, hxy, hxS, hyS⟩
      have hfC : f ∉ C := fun hfC ↦ by
        have heq : G.contractProj C x = G.contractProj C y :=
          (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr (IsLink.reachable ⟨hfC, hxy⟩)
        exact hyS (heq ▸ hxS)
      exact ⟨G.contractProj C x, G.contractProj C y, ⟨x, y, hxy, hfC, rfl, rfl⟩, hxS, hyS⟩
    · rintro ⟨u, v, ⟨x, y, hxy, _, rfl, rfl⟩, hxS, hyS⟩
      exact ⟨x, y, hxy, hxS, hyS⟩
  exact hbr e (isEdgeCut_iff.mpr ⟨G.contractProj C ⁻¹' S', hcut⟩)

private lemma contractProj_singleton_eq_iff {e₂ : β} {a b x y : α} (h₂ : G.IsLink e₂ a b)
    (hx : x ∈ V(G)) (heq : G.contractProj {e₂} x = G.contractProj {e₂} y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((G.contractProj_eq_iff_reachable_restrict hx).mp heq)
  cases p with
  | nil => exact .inl rfl
  | @cons _ z _ e he q =>
    have hlink_e : G.IsLink e₂ x z := (show e = e₂ from he.1) ▸ he.2
    have hend : z = a ∨ z = b := by
      rcases hlink_e.eq_and_eq_or_eq_and_eq h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hq_end : ∀ {u w}, (G.restrict {e₂}).Walk u w → u = a ∨ u = b → w = a ∨ w = b := by
      intro u w r hu
      induction r with
      | nil => exact hu
      | cons f hf _ ih =>
        have hf2 : f = e₂ := hf.1
        rcases (hf2 ▸ hf.2).eq_and_eq_or_eq_and_eq h₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ih]
    have hx_ab : x = a ∨ x = b := by
      rcases hlink_e.eq_and_eq_or_eq_and_eq h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hy_ab : y = a ∨ y = b := hq_end q hend
    rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl <;> simp

private lemma contract_singleton_flow_lift {A : Type*} [AddCommGroup A] {e₂ : β}
    [Finite V(G)] [Finite E(G)] [Finite E(G.contractEdges {e₂})]
    (o : G.Orientation) (hloop : G.Loopless) (he₂ : e₂ ∈ E(G))
    (hg : ∀ o' : (G.contractEdges {e₂}).Orientation,
      ∃ g : E(G.contractEdges {e₂}) → A, o'.IsNowhereZeroFlow g) :
    ∃ f : E(G) → A, o.IsFlow f ∧ ∀ e : E(G), e.val ≠ e₂ → f e ≠ 0 := by
  classical
  let G' := G.contractEdges {e₂}
  have hE' : E(G') = E(G) \ {e₂} := edgeSet_contractEdges G {e₂}
  let e₂' : E(G) := ⟨e₂, he₂⟩
  let a : V(G) := o.tail e₂'
  let b : V(G) := o.head e₂'
  have hlink2 : G.IsLink e₂ a.val b.val := o.isLink e₂'
  have hab : a ≠ b := fun h ↦ hloop.not_isLoopAt e₂ a.val ((o.tail_eq_head_iff_isLoopAt e₂').mp h)
  have hmemE (e : E(G')) : e.val ∈ E(G) ∧ e.val ≠ e₂ := by
    have hm : e.val ∈ E(G) \ {e₂} := hE' ▸ e.property
    exact ⟨hm.1, fun h ↦ hm.2 (Set.mem_singleton_iff.mpr h)⟩
  let o' : G'.Orientation :=
    { tail := fun e ↦ ⟨G.contractProj {e₂} (o.tail ⟨e.val, (hmemE e).1⟩).val,
        vertexSet_contractEdges G {e₂} ▸ mem_image_of_mem _ (o.tail ⟨e.val, (hmemE e).1⟩).property⟩
      head := fun e ↦ ⟨G.contractProj {e₂} (o.head ⟨e.val, (hmemE e).1⟩).val,
        vertexSet_contractEdges G {e₂} ▸ mem_image_of_mem _ (o.head ⟨e.val, (hmemE e).1⟩).property⟩
      isLink := fun e ↦ (G.contractEdges_isLink {e₂} e.val _ _).mpr
        ⟨(o.tail ⟨e.val, (hmemE e).1⟩).val, (o.head ⟨e.val, (hmemE e).1⟩).val,
          o.isLink ⟨e.val, (hmemE e).1⟩, (hmemE e).2, rfl, rfl⟩ }
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G')
  obtain ⟨g, hg⟩ := hg o'
  obtain ⟨hg_flow, hg_nz⟩ := (o'.isNowhereZeroFlow_def g).mp hg
  let g_ext : E(G) → A := fun e ↦
    if h : e.val =
        e₂ then 0 else g ⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦ h (Set.mem_singleton_iff.mp hm)⟩⟩
  have hfiber_sum (u : V(G')) :
      (∑ x : V(G) with G.contractProj {e₂} x.val = u.val, o.boundary g_ext x) =
          o'.boundary g u := by
    have hite_sum (P : Prop) [Decidable P] (fn : E(G) → V(G)) (x : V(G)) :
        (if P then ∑ e : E(G), if fn e = x then g_ext e else 0 else 0) =
          ∑ e : E(G), if P then (if fn e = x then g_ext e else 0) else 0 := by
      split_ifs <;> simp
    have hproj_end (fn : E(G) → V(G)) (e : E(G)) :
        (∑ x : V(G), if G.contractProj {e₂} x.val = u.val then
            (if fn e = x then g_ext e else 0) else 0) =
          if G.contractProj {e₂} (fn e).val = u.val then g_ext e else 0 := by
      rw [Finset.sum_eq_single (fn e)]
      · simp [eq_comm]
      · intro x _ hx; split_ifs with _ heq; exacts [absurd heq.symm hx, rfl, rfl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hbij_side (fn : E(G) → V(G)) (fn' : E(G') → V(G'))
        (hfn : ∀ (e : E(G)) (he : e.val ≠ e₂),
          (G.contractProj {e₂} (fn e).val = u.val) ↔
            (fn' ⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦ he (Set.mem_singleton_iff.mp hm)⟩⟩ = u)) :
        (∑ e : E(G), if G.contractProj {e₂} (fn e).val = u.val then g_ext e else 0) =
          ∑ e : E(G'), if fn' e = u then g e else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₂')]
      have he20 : (if G.contractProj {e₂} (fn e₂').val = u.val then g_ext e₂' else 0) = 0 := by
        simp [g_ext, e₂']
      rw [he20, zero_add]
      refine Finset.sum_bij (fun (e : E(G)) he ↦
          ⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦ (Finset.mem_erase.mp he).1
            (Subtype.ext (Set.mem_singleton_iff.mp hm))⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(G') ↦ y.val) h))
        (fun e _ ↦ ⟨⟨e.val, (hmemE e).1⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (hmemE e).2 (congrArg (fun y : E(G) ↦ y.val) h), Finset.mem_univ _⟩, rfl⟩)
        fun e he ↦ ?_
      have he_ne : e.val ≠ e₂ := fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)
      simp only [g_ext, he_ne, ↓reduceDIte]
      by_cases h1 : G.contractProj {e₂} (fn e).val = u.val <;>
        by_cases h2 : fn' ⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦ he_ne
            (Set.mem_singleton_iff.mp hm)⟩⟩ = u
      · simp [h1, h2]
      · exact absurd ((hfn e he_ne).mp h1) h2
      · exact absurd ((hfn e he_ne).mpr h2) h1
      · simp [h1, h2]
    simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter,
      hite_sum _ o.head, hite_sum _ o.tail]
    rw [Finset.sum_comm (f := fun x e ↦ if G.contractProj {e₂} x.val = u.val then
        (if o.head e = x then g_ext e else 0) else 0),
      Finset.sum_comm (f := fun x e ↦ if G.contractProj {e₂} x.val = u.val then
        (if o.tail e = x then g_ext e else 0) else 0)]
    simp_rw [hproj_end o.head, hproj_end o.tail]
    rw [o'.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter,
      hbij_side o.head o'.head (fun e he ↦ by simp [o', Subtype.ext_iff]),
      hbij_side o.tail o'.tail (fun e he ↦ by simp [o', Subtype.ext_iff])]
  have hbd_other (x : V(G)) (hxa : x ≠ a) (hxb : x ≠ b) : o.boundary g_ext x = 0 := by
    let ux : V(G') := ⟨G.contractProj {e₂} x.val,
      vertexSet_contractEdges G {e₂} ▸ mem_image_of_mem _ x.property⟩
    have hfilt : (Finset.univ.filter fun y : V(G) ↦ G.contractProj {e₂} y.val = ux.val) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ux]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ rfl⟩
      rcases contractProj_singleton_eq_iff hlink2 y.property hy with heq | ⟨_, hxb'⟩ | ⟨_, hxa'⟩
      exacts [Subtype.ext heq, absurd (Subtype.ext hxb') hxb, absurd (Subtype.ext hxa') hxa]
    have hs := hfiber_sum ux
    rw [hfilt, Finset.sum_singleton] at hs
    rw [hs]; exact (o'.isFlow_def g).mp hg_flow ux
  have hbd_ab : o.boundary g_ext a + o.boundary g_ext b = 0 := by
    let u0 : V(G') := ⟨G.contractProj {e₂} a.val,
      vertexSet_contractEdges G {e₂} ▸ mem_image_of_mem _ a.property⟩
    have hproj_ba : G.contractProj {e₂} b.val = G.contractProj {e₂} a.val :=
      (G.contractProj_eq_iff_reachable_restrict hlink2.right_mem).mpr
        (IsLink.reachable ⟨rfl, hlink2.symm⟩)
    have hfilt : (Finset.univ.filter fun y : V(G) ↦ G.contractProj {e₂} y.val = u0.val) =
        {a, b} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, u0]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ hproj_ba)⟩
      rcases contractProj_singleton_eq_iff hlink2 y.property hy with heq | ⟨hya, _⟩ | ⟨hyb, _⟩
      exacts [.inl (Subtype.ext heq), .inl (Subtype.ext hya), .inr (Subtype.ext hyb)]
    have hs := hfiber_sum u0
    rw [hfilt, Finset.sum_pair hab] at hs
    rw [hs]; exact (o'.isFlow_def g).mp hg_flow u0
  let c : A := o.boundary g_ext a
  let f : E(G) → A := fun e ↦ if e = e₂' then c else g_ext e
  refine ⟨f, (o.isFlow_def f).mpr fun v ↦ ?_, fun e hne2 ↦ ?_⟩
  · have hsplit : f = g_ext + (fun e ↦ if e = e₂' then c else 0) := funext fun e ↦ by
      by_cases he : e = e₂'
      · subst he; simp [f, g_ext, e₂']
      · simp [f, he]
    have hb_single : o.boundary (fun e ↦ if e = e₂' then c else 0) v =
        (if b = v then c else 0) - (if a = v then c else 0) := by
      rw [o.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_eq_single e₂' (fun _ _ hne' ↦ by simp [hne'])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single e₂' (fun _ _ hne' ↦ by simp [hne'])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, a, b]
    rw [hsplit, o.boundary_add, hb_single]
    by_cases hva : v = a
    · subst hva; simp [hab.symm, c]
    · by_cases hvb : v = b
      · subst hvb; simp only [↓reduceIte, hab, sub_zero, c]; rw [add_comm]; exact hbd_ab
      · simp [Ne.symm hva, Ne.symm hvb, hbd_other v hva hvb]
  · have hne' : e ≠ e₂' := fun h ↦ hne2 (congrArg Subtype.val h)
    have h1 : f e =
        g ⟨e.val, hE'.symm ▸ ⟨e.property, fun hm ↦ hne2 (Set.mem_singleton_iff.mp hm)⟩⟩ := by
      simp [f, g_ext, hne', hne2]
    rw [h1]; exact hg_nz _

private lemma contract_edge_pair_ne_zero {A : Type*} [AddCommGroup A] [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (hconn : G.Connected) (hbr : ∀ e, ¬ G.IsBridge e)
    {e₁ e₂ : β} (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G))
    (hnc : ¬ (G.deleteEdges {e₁, e₂}).Connected)
    {f : E(G) → A} (hf_flow : o.IsFlow f) (hf_e1 : f ⟨e₁, he₁⟩ ≠ 0) :
    f ⟨e₂, he₂⟩ ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  let e₁' : E(G) := ⟨e₁, he₁⟩
  let e₂' : E(G) := ⟨e₂, he₂⟩
  intro hc0
  have hfe2 : f e₂' = 0 := hc0
  let G_del := G.deleteEdges {e₁, e₂}
  let a := o.tail e₂'
  let S : Set α := {y | G_del.Reachable a.val y}
  have haS : a.val ∈ S := Reachable.refl (by simp [G_del])
  have hnot_sub : ¬ V(G) ⊆ S := fun hsub ↦ hnc <|
    connected_iff_forall_reachable.mpr ⟨by simpa [G_del] using hconn.nonempty, fun x y hx hy ↦
      (hsub (by simpa [G_del] using hx)).symm.trans (hsub (by simpa [G_del] using hy))⟩
  obtain ⟨w, hwV, hwS⟩ := Set.not_subset.mp hnot_sub
  have hcut_ne : (G.edgeCut S).Nonempty := (hconn.reachable a.property hwV).edgeCut_nonempty haS hwS
  have hcut_sub : G.edgeCut S ⊆ {e₁, e₂} :=
    G.edgeCut_setOf_reachable_deleteEdges_subset {e₁, e₂} a.val
  have hcut_eq : G.edgeCut S = {e₁, e₂} := by
    have hcut_fin : (G.edgeCut S).Finite :=
      (Set.finite_singleton e₂ |>.insert e₁).subset hcut_sub
    by_contra hneq
    have hcard_lt : (G.edgeCut S).ncard < ({e₁, e₂} : Set β).ncard :=
      Set.ncard_lt_ncard (ssubset_of_subset_of_ne hcut_sub hneq)
        (Set.finite_singleton e₂ |>.insert e₁)
    rw [Set.ncard_pair hne] at hcard_lt
    have hpos : 0 < (G.edgeCut S).ncard := (Set.ncard_pos hcut_fin).mpr hcut_ne
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (show (G.edgeCut S).ncard = 1 by omega)
    exact hbr e (isEdgeCut_iff.mpr ⟨S, he⟩)
  let S_fin : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ v.val ∈ S
  have hsum0 : ∑ v ∈ S_fin, o.boundary f v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ (o.isFlow_def f).mp hf_flow v
  have hsum_cut : ∑ v ∈ S_fin, o.boundary f v =
      ∑ e : E(G), ((if o.head e ∈ S_fin then f e else 0) -
        (if o.tail e ∈ S_fin then f e else 0)) := by
    have hsum_ind (u : V(G)) (e : E(G)) :
        (∑ v ∈ S_fin, if u = v then f e else 0) = if u ∈ S_fin then f e else 0 := by
      by_cases hu : u ∈ S_fin
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [Ne.symm hv]) (fun h ↦ absurd hu h)]
        simp
      · simp only [hu, ↓reduceIte]
        exact Finset.sum_eq_zero fun v hv ↦ by
          simp only [ite_eq_right_iff]; rintro rfl; exact absurd hv hu
    simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter]
    rw [Finset.sum_comm (f := fun v e ↦ if o.head e = v then f e else 0),
      Finset.sum_comm (f := fun v e ↦ if o.tail e = v then f e else 0)]
    have hch : (∑ e : E(G), ∑ v ∈ S_fin, if o.head e = v then f e else 0) =
        ∑ e : E(G), if o.head e ∈ S_fin then f e else 0 :=
      Finset.sum_congr rfl fun e _ ↦ hsum_ind (o.head e) e
    have hct : (∑ e : E(G), ∑ v ∈ S_fin, if o.tail e = v then f e else 0) =
        ∑ e : E(G), if o.tail e ∈ S_fin then f e else 0 :=
      Finset.sum_congr rfl fun e _ ↦ hsum_ind (o.tail e) e
    rw [hch, hct, ← Finset.sum_sub_distrib]
  have hterm_zero : ∀ e : E(G), e ≠ e₁' →
      ((if o.head e ∈ S_fin then f e else 0) - (if o.tail e ∈ S_fin then f e else 0)) = 0 := by
    intro e he_ne1
    by_cases he2 : e = e₂'
    · subst he2; simp [hfe2]
    · have he_not_cut : e.val ∉ G.edgeCut S := by
        rw [hcut_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h); exacts [he_ne1 (Subtype.ext h), he2 (Subtype.ext h)]
      have hiff : (o.tail e).val ∈ S ↔ (o.head e).val ∈ S := by
        by_contra hnot
        have hmem := (o.isLink e).mem_edgeCut_iff (S := S)
        rw [not_iff] at hnot
        exact he_not_cut (hmem.mpr (by tauto))
      have hsfin : o.head e ∈ S_fin ↔ o.tail e ∈ S_fin := by simpa [S_fin] using hiff.symm
      by_cases hh : o.head e ∈ S_fin
      · have ht : o.tail e ∈ S_fin := hsfin.mp hh; simp [hh, ht]
      · have ht : o.tail e ∉ S_fin := mt hsfin.mpr hh; simp [hh, ht]
  rw [hsum_cut, Finset.sum_eq_single e₁' (fun e _ he ↦ hterm_zero e he)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum0
  have he1_cut : e₁ ∈ G.edgeCut S := hcut_eq ▸ Set.mem_insert e₁ {e₂}
  rcases (o.isLink e₁').mem_edgeCut_iff (S := S) |>.mp he1_cut with ⟨htS, hhS⟩ | ⟨hhS, htS⟩
  · simp only [show o.head e₁' ∉ S_fin by simpa [S_fin] using hhS,
      show o.tail e₁' ∈ S_fin by simpa [S_fin] using htS, ↓reduceIte, zero_sub,
      neg_eq_zero] at hsum0
    exact hf_e1 hsum0
  · simp only [show o.head e₁' ∈ S_fin by simpa [S_fin] using hhS,
      show o.tail e₁' ∉ S_fin by simpa [S_fin] using htS, ↓reduceIte, sub_zero] at hsum0
    exact hf_e1 hsum0

private lemma exists_nzf_of_contract_edge_pair {A : Type*} [AddCommGroup A] {e₁ e₂ : β}
    [Finite V(G)] [Finite E(G)] [Finite E(G.contractEdges {e₂})] (o : G.Orientation)
    (hconn : G.Connected) (hloop : G.Loopless) (hbr : ∀ e, ¬ G.IsBridge e)
    (hne : e₁ ≠ e₂) (he₁ : e₁ ∈ E(G)) (he₂ : e₂ ∈ E(G))
    (hnc : ¬ (G.deleteEdges {e₁, e₂}).Connected)
    (hg : ∀ o' : (G.contractEdges {e₂}).Orientation,
      ∃ g : E(G.contractEdges {e₂}) → A, o'.IsNowhereZeroFlow g) :
    ∃ f : E(G) → A, o.IsNowhereZeroFlow f := by
  obtain ⟨f, hf_flow, hf_ne2⟩ := contract_singleton_flow_lift o hloop he₂ hg
  have hf_e1 : f ⟨e₁, he₁⟩ ≠ 0 := hf_ne2 ⟨e₁, he₁⟩ hne
  have hf_e2 : f ⟨e₂, he₂⟩ ≠ 0 :=
    contract_edge_pair_ne_zero o hconn hbr hne he₁ he₂ hnc hf_flow hf_e1
  refine ⟨f, (o.isNowhereZeroFlow_def f).mpr ⟨hf_flow, fun e ↦ ?_⟩⟩
  by_cases he : e.val = e₂
  · exact (show e = ⟨e₂, he₂⟩ from Subtype.ext he) ▸ hf_e2
  · exact hf_ne2 e he

end Reductions

/-! ### The 3-Edge-Connected Case: Seymour's Construction -/

section ThreeEdgeConnected

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma exists_zmod3_flow_step [Finite E(G)] (o : G.Orientation)
    (g : E(G) → ZMod 3) (hg : o.IsFlow g) (Q : G.DirectedCycle)
    (K : Finset β) (hK_card : K.card ≤ 2) (hKQ : ∀ e ∈ K, e ∈ Q.walk.edges) :
    ∃ f : E(G) → ZMod 3, o.IsFlow f ∧
      (∀ e : E(G), e.val ∉ Q.walk.edges → f e = g e) ∧
      (∀ e : E(G), e.val ∈ K → f e ≠ 0) := by
  classical
  let badVal (k : β) : ZMod 3 :=
    if hk : k ∈ E(G) then -(Q.indicator o ⟨k, hk⟩ : ℤ) • g ⟨k, hk⟩ else 0
  have hcard : (K.image badVal).card < (Finset.univ : Finset (ZMod 3)).card := by
    have h1 : (K.image badVal).card ≤ K.card := Finset.card_image_le
    have h2 : (Finset.univ : Finset (ZMod 3)).card = 3 := ZMod.card 3
    omega
  obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let f : E(G) → ZMod 3 := fun e ↦ g e + (Q.indicator o e : ℤ) • c
  have hf_flow : o.IsFlow f := by
    have hq : o.IsFlow (fun e ↦ (Q.indicator o e : ℤ) • c) := by
      have hcomp : (fun e ↦ (Q.indicator o e : ℤ) • c) =
          (zmultiplesHom (ZMod 3) c) ∘ Q.indicator o := funext fun _ ↦ rfl
      rw [hcomp]
      exact (Q.isFlow_indicator o).map (zmultiplesHom (ZMod 3) c)
    exact hg.add hq
  refine ⟨f, hf_flow, fun e he ↦ ?_, fun e heK h0 ↦ ?_⟩
  · simp [f, Q.indicator_eq_zero_of_notMem o he]
  · have heQ : e.val ∈ Q.walk.edges := hKQ e.val heK
    have hind := Q.indicator_eq_one_or_neg_one o heQ
    have hc_eq : c = badVal e.val := by
      dsimp only [f] at h0
      dsimp only [badVal]
      split_ifs with hk
      swap
      · exact absurd e.property hk
      have he_eq : (⟨e.val, hk⟩ : E(G)) = e := Subtype.ext rfl
      rw [he_eq]
      rcases hind with hs | hs
      · simp only [hs, one_zsmul, neg_zsmul] at h0 ⊢
        exact eq_neg_of_add_eq_zero_right h0
      · simp only [hs, neg_zsmul, one_zsmul, neg_neg] at h0 ⊢
        exact (sub_eq_zero.mp (by rwa [← sub_eq_add_neg] at h0)).symm
    exact hc_not (Finset.mem_image.mpr ⟨e.val, heK, hc_eq.symm⟩)

private lemma isFlow_zmod2_of_isEven_restrict [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    {F : Set β} (hF : (G.restrict F).IsEven) :
    ∃ f₂ : E(G) → ZMod 2, o.IsFlow f₂ ∧ ∀ e : E(G), e.val ∈ F → f₂ e = 1 := by
  classical
  let H := G.restrict F
  let _ : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
  let _ : Finite E(H) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(H)
  obtain ⟨oH, hoH⟩ := hF.exists_eulerian_orientation
  let o' := restrictEdgesOrient o F
  have ho'_z2 : o'.IsFlow (fun _ : E(H) ↦ (1 : ZMod 2)) := by
    have ht := (oH.isFlow_transportFlow_iff o' (fun _ : E(H) ↦ (1 : ZMod 2))).mpr
      (hoH.isFlow_const (1 : ZMod 2))
    have heq : oH.transportFlow o' (fun _ : E(H) ↦ (1 : ZMod 2)) = fun _ ↦ (1 : ZMod 2) :=
      funext fun e ↦ by
        rw [Orientation.transportFlow_def]
        rcases oH.relSign_eq_one_or_neg_one o' e with hs | hs <;> simp [hs]
    rwa [heq] at ht
  let f₂ : E(G) → ZMod 2 := fun e ↦ if e.val ∈ F then 1 else 0
  refine ⟨f₂, (o.isFlow_def f₂).mpr fun v ↦ ?_, fun e he ↦ by simp [f₂, he]⟩
  have hvH : v.val ∈ V(H) := by simp [H]
  have hb0 := (o'.isFlow_def _).mp ho'_z2 ⟨v.val, hvH⟩
  have hside (fn : E(G) → V(G)) (fn' : E(H) → V(H))
      (hfn : ∀ e : E(H), (fn' e).val = (fn ⟨e.val, restrict_le.edgeSet_mono e.property⟩).val) :
      (∑ e : E(G) with fn e = v, f₂ e) = ∑ e : E(H) with fn' e = ⟨v.val, hvH⟩, (1 : ZMod 2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hzero : (∑ e : E(G), if fn e = v then f₂ e else 0) =
        ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.val ∈ F), if fn e = v then f₂ e else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : E(G) ↦ e.val ∈ F)]
      have h0 : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ ¬ e.val ∈ F),
          if fn e = v then f₂ e else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [f₂, (Finset.mem_filter.mp he).2]
      rw [h0, add_zero]
    rw [hzero]
    refine Finset.sum_bij (fun (e : E(G)) he ↦ ⟨e.val, e.property, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(H) ↦ y.val) h))
      (fun e _ ↦ ⟨⟨e.val, e.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property.2⟩,
          rfl⟩)
      fun e he ↦ ?_
    have heF : e.val ∈ F := (Finset.mem_filter.mp he).2
    simp [f₂, heF, Subtype.ext_iff, hfn]
  rw [o.boundary_eq_sum]
  rw [o'.boundary_eq_sum] at hb0
  rw [hside o.head o'.head (fun _ ↦ rfl), hside o.tail o'.tail (fun _ ↦ rfl)]
  exact hb0

private lemma isEven_restrict_union_edges_of_paths [Finite V(G)] [Finite E(G)] [DecidableEq β]
    {b₁ b₂ : α} (hb₁ : b₁ ∈ V(G)) (P₁ P₂ : G.Walk b₁ b₂) (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hdisj : P₁.edges.Disjoint P₂.edges) :
    (G.restrict ((P₁.edges.toFinset ∪ P₂.edges.toFinset : Finset β) : Set β)).IsEven := by
  classical
  let FB : Finset β := P₁.edges.toFinset ∪ P₂.edges.toFinset
  let H := G.restrict (FB : Set β)
  let _ : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
  let _ : Finite E(H) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  let P' : G.Walk b₁ b₁ := P₁.append P₂.reverse
  have hP'_trail : P'.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_reverse]
    exact List.Nodup.append ((Walk.isTrail_def _).mp hP₁.isTrail)
      (List.nodup_reverse.mpr ((Walk.isTrail_def _).mp hP₂.isTrail))
      fun e he1 he2 ↦ hdisj he1 (List.mem_reverse.mp he2)
  have hP'_edges : ∀ e, e ∈ P'.edges → e ∈ E(H) := fun e he ↦ by
    rw [edgeSet_restrict, Set.mem_inter_iff]
    refine ⟨P'.edges_subset_edgeSet he, ?_⟩
    simp only [P', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset, FB]
    exact he
  let PH : H.Walk b₁ b₁ := P'.transfer restrict_le hP'_edges
  have hPH_eul : PH.IsEulerianTrail := (PH.isEulerianTrail_def).mpr
    ⟨(Walk.isTrail_transfer restrict_le P' hP'_edges).mpr hP'_trail, fun e heH ↦ by
      rw [Walk.edges_transfer]
      have heFB : e ∈ FB := (edgeSet_restrict G (FB : Set β) ▸ heH).2
      simp only [FB, Finset.mem_union, List.mem_toFinset] at heFB
      simp only [P', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
      exact heFB⟩
  exact (H.hasEulerianCircuit_iff.mp ((H.hasEulerianCircuit_def).mpr
    ⟨b₁, by simpa [H] using hb₁, PH, hPH_eul⟩)).2.2

private lemma isEven_restrict_union_of_disjoint [Finite V(G)] [Finite E(G)]
    {F₁ F₂ : Set β} (h₁ : (G.restrict F₁).IsEven) (h₂ : (G.restrict F₂).IsEven)
    (hdisj : Disjoint F₁ F₂) :
    (G.restrict (F₁ ∪ F₂)).IsEven := by
  let _ : Finite V(G.restrict F₁) := by rw [vertexSet_restrict]; infer_instance
  let _ : Finite E(G.restrict F₁) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  let _ : Finite V(G.restrict F₂) := by rw [vertexSet_restrict]; infer_instance
  let _ : Finite E(G.restrict F₂) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  let _ : Finite V(G.restrict (F₁ ∪ F₂)) := by rw [vertexSet_restrict]; infer_instance
  let _ : Finite E(G.restrict (F₁ ∪ F₂)) := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
  rw [isEven_iff_forall_even_ncard_edgeCut]
  intro S
  have hcut : (G.restrict (F₁ ∪ F₂)).edgeCut S =
      (G.restrict F₁).edgeCut S ∪ (G.restrict F₂).edgeCut S := by
    ext e
    simp only [mem_edgeCut_iff, restrict_isLink, Set.mem_union]
    exact ⟨fun ⟨u, v, ⟨h12, huv⟩, hu, hv⟩ ↦ h12.elim
        (fun hF1 ↦ .inl ⟨u, v, ⟨hF1, huv⟩, hu, hv⟩)
        (fun hF2 ↦ .inr ⟨u, v, ⟨hF2, huv⟩, hu, hv⟩),
      fun h ↦ h.elim
        (fun ⟨u, v, ⟨hF1, huv⟩, hu, hv⟩ ↦ ⟨u, v, ⟨.inl hF1, huv⟩, hu, hv⟩)
        (fun ⟨u, v, ⟨hF2, huv⟩, hu, hv⟩ ↦ ⟨u, v, ⟨.inr hF2, huv⟩, hu, hv⟩)⟩
  have hcut_disj : Disjoint ((G.restrict F₁).edgeCut S) ((G.restrict F₂).edgeCut S) :=
    Set.disjoint_left.mpr fun e he1 he2 ↦ by
      obtain ⟨_, _, ⟨hF1, _⟩, _, _⟩ := mem_edgeCut_iff.mp he1
      obtain ⟨_, _, ⟨hF2, _⟩, _, _⟩ := mem_edgeCut_iff.mp he2
      exact hdisj.notMem_of_mem_left hF1 hF2
  have hfin1 : ((G.restrict F₁).edgeCut S).Finite :=
    (Set.toFinite E(G.restrict F₁)).subset (G.restrict F₁).edgeCut_subset_edgeSet
  have hfin2 : ((G.restrict F₂).edgeCut S).Finite :=
    (Set.toFinite E(G.restrict F₂)).subset (G.restrict F₂).edgeCut_subset_edgeSet
  rw [hcut, Set.ncard_union_eq hcut_disj hfin1 hfin2]
  exact ((G.restrict F₁).isEven_iff_forall_even_ncard_edgeCut.mp h₁ S).add
    ((G.restrict F₂).isEven_iff_forall_even_ncard_edgeCut.mp h₂ S)

private lemma walk_support_subset_of_endpoints_mem {S : Set β} {X : Set α}
    (hSX : ∀ e ∈ S, ∀ a b, G.IsLink e a b → a ∈ X ∧ b ∈ X)
    {x y : α} (R : (G.restrict S).Walk x y) (hx : x ∈ X) :
    ∀ z ∈ R.support, z ∈ X := by
  induction R with
  | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | @cons u w _ e he p ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (hSX e he.1 u w he.2).2 z hz

private lemma walk_reachable_restrict {S : Set β} {u w : α} (p : G.Walk u w)
    (hu : u ∈ V(G)) (hp : ∀ e ∈ p.edges, e ∈ S) :
    ∀ z ∈ p.support, (G.restrict S).Reachable u z := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst z
    exact Reachable.refl (by simpa using hu)
  | @cons a b _ e he p ih =>
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    have hab : (G.restrict S).Reachable a b := IsLink.reachable ⟨hp e (by simp), he⟩
    rcases hz with rfl | hz
    · exact Reachable.refl (by simpa using hu)
    · exact hab.trans (ih he.right_mem (fun f hf ↦ hp f (by simp [hf])) z hz)

private lemma leaf_bridgeComponent_of_no_two_edges_to_set [Finite V(G)] [Finite E(G)]
    (h3 : G.IsEdgeConnected 3) (X : Finset α) (hXV : (X : Set α) ⊆ V(G))
    (hXne : X.Nonempty) (hWne : (V(G) \ (X : Set α)).Nonempty)
    (hno2 : ∀ v ∈ V(G) \ (X : Set α), ∀ e₁ e₂ x₁ x₂,
      x₁ ∈ X → x₂ ∈ X → G.IsLink e₁ v x₁ → G.IsLink e₂ v x₂ → e₁ = e₂) :
    ∃ (B : (G.induce (V(G) \ (X : Set α))).BridgeComponent)
      (b₁ b₂ x₁ x₂ : α) (e₁ e₂ : β),
      b₁ ∈ V(B.val) ∧ b₂ ∈ V(B.val) ∧ b₁ ≠ b₂ ∧
      x₁ ∈ X ∧ x₂ ∈ X ∧ e₁ ≠ e₂ ∧ G.IsLink e₁ b₁ x₁ ∧ G.IsLink e₂ b₂ x₂ := by
  classical
  let W : Set α := V(G) \ (X : Set α)
  let H := G.induce W
  have hHW : V(H) = W := rfl
  let _ : Finite V(H) := by rw [hHW]; exact (Set.toFinite V(G)).subset Set.sdiff_subset
  let _ : Finite E(H) := (Set.toFinite E(G)).subset (G.induce_le Set.sdiff_subset).edgeSet_mono
  let _ : Finite V(H.deleteEdges H.bridgeSet) := by rw [vertexSet_deleteEdges]; infer_instance
  obtain ⟨w₀, hw₀⟩ := hWne
  let C₀ : H.BridgeComponent := H.bridgeComponentOf w₀ hw₀
  let T : H.bridgeForest.ConnectedComponent := H.bridgeForest.connectedComponentOf C₀ (by simp)
  have hT_tree : T.val.IsTree :=
    (isTree_def T.val).mpr ⟨T.property.connected, H.isForest_bridgeForest.anti T.property.le⟩
  let _ : Finite V(T.val) := (Set.toFinite V(T.val)).to_subtype
  let _ : Finite E(H.bridgeForest) := by
    rw [edgeSet_bridgeForest]
    exact (Set.toFinite E(H)).subset H.bridgeSet_subset_edgeSet
  let _ : Finite E(T.val) := (Set.toFinite E(H.bridgeForest)).subset T.property.le.edgeSet_mono
  have hT_inc : ∃ B : H.BridgeComponent, (H.bridgeForest.incidenceSet B).ncard ≤ 1 := by
    have hVpos : 1 ≤ V(T.val).ncard :=
        (Set.ncard_pos (Set.toFinite V(T.val))).mpr T.property.nonempty
    by_cases h1 : V(T.val).ncard = 1
    · obtain ⟨B, hB⟩ := Set.ncard_eq_one.mp h1
      refine ⟨B, ?_⟩
      have hB_mem : B ∈ V(T.val) := hB ▸ Set.mem_singleton B
      have hinc_empty : T.val.incidenceSet B = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        obtain ⟨D, hBD⟩ := he
        have hDB : D = B := Set.mem_singleton_iff.mp (hB ▸ hBD.right_mem)
        exact hT_tree.loopless.not_isLoopAt e B (hDB ▸ hBD)
      have hcongr : H.bridgeForest.incidenceSet B = T.val.incidenceSet B := by
        ext e; exact (T.property.isClosedSubgraph.inc_congr hB_mem).symm
      rw [hcongr, hinc_empty, Set.ncard_empty]
      omega
    · have hge2 : 2 ≤ V(T.val).ncard := by omega
      obtain ⟨B, _, _, hB_leaf, _⟩ := hT_tree.exists_ne_isLeaf hge2
      refine ⟨B, ?_⟩
      have henc := hB_leaf.encard_incidenceSet
      have hnc : (T.val.incidenceSet B).ncard = 1 := by
        rw [← (T.val.finite_incidenceSet B).cast_ncard_eq] at henc
        exact_mod_cast henc
      have hcongr : H.bridgeForest.incidenceSet B = T.val.incidenceSet B := by
        ext e; exact (T.property.isClosedSubgraph.inc_congr hB_leaf.vertex_mem).symm
      rw [hcongr, hnc]
  obtain ⟨B, hB_inc⟩ := hT_inc
  have hH_cut_sub : H.edgeCut V(B.val) ⊆ H.bridgeForest.incidenceSet B := by
    intro e he
    obtain ⟨x, y, hxy, hxB, hyB⟩ := mem_edgeCut_iff.mp he
    have hbr_e : H.IsBridge e := by
      by_contra hnb
      have hr : (H.deleteEdges H.bridgeSet).Reachable x y := hxy.reachable_deleteEdges_bridgeSet hnb
      exact hyB (B.property.isClosedSubgraph.mem_vertexSet_of_reachable hxB hr)
    have hlink_bf : H.bridgeForest.IsLink e B (H.bridgeComponentOf y hxy.right_mem) := by
      rw [B.eq_bridgeComponentOf hxB]
      exact hbr_e.isLink_bridgeForest hxy
    exact hlink_bf.inc_left
  have hH_cut_le1 : (H.edgeCut V(B.val)).ncard ≤ 1 :=
    (Set.ncard_le_ncard hH_cut_sub (H.bridgeForest.finite_incidenceSet B)).trans hB_inc
  let E_X : Set β := {e | ∃ b ∈ V(B.val), ∃ x ∈ X, G.IsLink e b x}
  have hE_X_fin : E_X.Finite := (Set.toFinite E(G)).subset fun _ ⟨_, _, _, _, h⟩ ↦ h.edge_mem
  have hG_cut_sub : G.edgeCut V(B.val) ⊆ E_X ∪ H.edgeCut V(B.val) := by
    intro e he
    obtain ⟨u, v, huv, huB, hvB⟩ := mem_edgeCut_iff.mp he
    by_cases hvX : v ∈ X
    · exact .inl ⟨u, huB, v, hvX, huv⟩
    · exact .inr (mem_edgeCut_iff.mpr ⟨u, v, ⟨huv, B.mem_vertexSet huB, ⟨huv.right_mem, hvX⟩⟩,
        huB, hvB⟩)
  have hBV_sub : V(B.val) ⊆ W := fun _ hx ↦ B.mem_vertexSet hx
  have hG_cut_ge3 : 3 ≤ (G.edgeCut V(B.val)).ncard := by
    obtain ⟨b₀, hb₀⟩ := B.property.nonempty
    obtain ⟨x₀, hx₀⟩ := hXne
    have hreach : G.IsEdgeReachable 3 b₀ x₀ := h3.isEdgeReachable (hBV_sub hb₀).1 (hXV hx₀)
    have hnot : ¬ (G.deleteEdges (G.edgeCut V(B.val))).Reachable b₀ x₀ :=
      G.not_reachable_deleteEdges_edgeCut hb₀ (fun hx ↦ (hBV_sub hx).2 hx₀)
    have henc_ge : (3 : ℕ∞) ≤ (G.edgeCut V(B.val)).encard := by
      by_contra hlt; push Not at hlt
      exact hnot ((isEdgeReachable_def.mp hreach) hlt)
    have hfin_cut : (G.edgeCut V(B.val)).Finite :=
      (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
    rw [← hfin_cut.cast_ncard_eq] at henc_ge
    exact_mod_cast henc_ge
  have hG_cut_le : (G.edgeCut V(B.val)).ncard ≤ E_X.ncard + (H.edgeCut V(B.val)).ncard := by
    have hfin_union : (E_X ∪ H.edgeCut V(B.val)).Finite :=
      hE_X_fin.union ((Set.toFinite E(H)).subset H.edgeCut_subset_edgeSet)
    exact (Set.ncard_le_ncard hG_cut_sub hfin_union).trans (Set.ncard_union_le _ _)
  have hE_X_ge2 : 1 < E_X.ncard := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hE_X_fin).mp hE_X_ge2
  obtain ⟨b₁, hb₁, x₁, hx₁, h₁⟩ := he₁
  obtain ⟨b₂, hb₂, x₂, hx₂, h₂⟩ := he₂
  have hb12 : b₁ ≠ b₂ := fun h ↦
    hne (by subst h; exact hno2 b₁ (hBV_sub hb₁) e₁ e₂ x₁ x₂ hx₁ hx₂ h₁ h₂)
  exact ⟨B, b₁, b₂, x₁, x₂, e₁, e₂, hb₁, hb₂, hb12, hx₁, hx₂, hne, h₁, h₂⟩

private lemma zmod3_extend_step_post [Finite E(G)] (o : G.Orientation)
    {F_final S S' K : Finset β} {g : E(G) → ZMod 3} (Q : G.DirectedCycle)
    (hK_card : K.card ≤ 2) (hKQ : ∀ e ∈ K, e ∈ Q.walk.edges)
    (hQ_sub : ∀ e ∈ Q.walk.edges, e ∈ S')
    (hS'_sub : ∀ e ∈ S', e ∉ F_final → e ∉ S → e ∈ K)
    (hg_flow : o.IsFlow g) (hg_nz : ∀ e : E(G), e.val ∉ F_final → e.val ∉ S' → g e ≠ 0) :
    ∃ f₃ : E(G) → ZMod 3, o.IsFlow f₃ ∧ ∀ e : E(G), e.val ∉ F_final → e.val ∉ S → f₃ e ≠ 0 := by
  obtain ⟨f₃, hf₃_flow, hf₃_off, hf₃_K⟩ :=
    exists_zmod3_flow_step o g hg_flow Q K hK_card hKQ
  refine ⟨f₃, hf₃_flow, fun e heF heS ↦ ?_⟩
  by_cases heS' : e.val ∈ S'
  · exact hf₃_K e (hS'_sub e.val heS' heF heS)
  · rw [hf₃_off e (fun hm ↦ heS' (hQ_sub e.val hm))]
    exact hg_nz e heF heS'

private abbrev ThreeEdgeGoal [Finite E(G)] (o : G.Orientation) (F S : Finset β) : Prop :=
  ∃ (F_final : Finset β) (f₃ : E(G) → ZMod 3),
    F ⊆ F_final ∧ (F_final : Set β) ⊆ E(G) ∧ (G.restrict (F_final : Set β)).IsEven ∧
    o.IsFlow f₃ ∧ ∀ e : E(G), e.val ∉ F_final → e.val ∉ S → f₃ e ≠ 0

private abbrev ThreeEdgeIH [Finite E(G)] [DecidableEq α] [DecidableEq β] (o : G.Orientation)
    (V_fin : Finset α) (E_fin : Finset β) (X : Finset α) (S : Finset β) : Prop :=
  ∀ m₁ < (V_fin \ X).card + (E_fin \ S).card,
    ∀ (X' : Finset α) (F' S' : Finset β),
      (V_fin \ X').card + (E_fin \ S').card = m₁ →
      (X' : Set α) ⊆ V(G) → X'.Nonempty → F' ⊆ S' → (S' : Set β) ⊆ E(G) →
      (G.restrict (F' : Set β)).IsEven →
      (∀ e ∈ S', ∀ x y, G.IsLink e x y → x ∈ X' ∧ y ∈ X') →
      (∀ x ∈ X', ∀ y ∈ X', (G.restrict (S' : Set β)).Reachable x y) →
      ThreeEdgeGoal o F' S'

private lemma extend_step_two_edges [Finite E(G)] [DecidableEq α] [DecidableEq β]
    (o : G.Orientation) (V_fin : Finset α) (hV_fin : (V_fin : Set α) = V(G))
    (E_fin : Finset β) {X : Finset α} {F S : Finset β}
    (hXV : (X : Set α) ⊆ V(G)) (hFS : F ⊆ S) (hSE : (S : Set β) ⊆ E(G))
    (hFeven : (G.restrict (F : Set β)).IsEven)
    (hSX : ∀ e ∈ S, ∀ x y, G.IsLink e x y → x ∈ X ∧ y ∈ X)
    (hXconn : ∀ x ∈ X, ∀ y ∈ X, (G.restrict (S : Set β)).Reachable x y)
    {v x₁ x₂ : α} {e₁ e₂ : β} (hv_diff : v ∈ V_fin \ X) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hne12 : e₁ ≠ e₂) (h₁ : G.IsLink e₁ v x₁) (h₂ : G.IsLink e₂ v x₂)
    (ih : ThreeEdgeIH o V_fin E_fin X S) : ThreeEdgeGoal o F S := by
  have hvX : v ∉ X := (Finset.mem_sdiff.mp hv_diff).2
  have hvG : v ∈ V(G) := hV_fin ▸ (Finset.mem_sdiff.mp hv_diff).1
  have he₁S : e₁ ∉ S := fun h ↦ hvX (hSX e₁ h v x₁ h₁).1
  let X' : Finset α := insert v X
  let S' : Finset β := insert e₁ (insert e₂ S)
  have hX'V : (X' : Set α) ⊆ V(G) := fun a ha ↦
    (Finset.mem_insert.mp (Finset.mem_coe.mp ha)).elim (· ▸ hvG) (hXV ·)
  have hS'E : (S' : Set β) ⊆ E(G) := fun e he ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
    · exact h₁.edge_mem
    · exact (Finset.mem_insert.mp he').elim (· ▸ h₂.edge_mem) (hSE ·)
  have hS'X' : ∀ e ∈ S', ∀ a b, G.IsLink e a b → a ∈ X' ∧ b ∈ X' := fun e he a b hab ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases hab.eq_and_eq_or_eq_and_eq h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [X', hx₁]
    · rcases Finset.mem_insert.mp he' with rfl | heS
      · rcases hab.eq_and_eq_or_eq_and_eq h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [X', hx₂]
      · obtain ⟨ha, hb⟩ := hSX e heS a b hab
        exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
  have hS_sub_S' : S ⊆ S' := (Finset.subset_insert e₂ S).trans (Finset.subset_insert e₁ _)
  have hX'_conn : ∀ a ∈ X', ∀ b ∈ X', (G.restrict (S' : Set β)).Reachable a b := by
    have hS_le : G.restrict (S : Set β) ≤ G.restrict (S' : Set β) :=
      G.restrict_mono_right (by exact_mod_cast hS_sub_S')
    have hvx₁ : (G.restrict (S' : Set β)).Reachable v x₁ :=
      IsLink.reachable ⟨by simp [S'], h₁⟩
    have hax₁ : ∀ a ∈ X', (G.restrict (S' : Set β)).Reachable a x₁ := fun a ha ↦
      (Finset.mem_insert.mp ha).elim (· ▸ hvx₁) fun haX ↦ (hXconn a haX x₁ hx₁).mono hS_le
    intro a ha b hb; exact (hax₁ a ha).trans (hax₁ b hb).symm
  have hlt : (V_fin \ X').card + (E_fin \ S').card < (V_fin \ X).card + (E_fin \ S).card := by
    have h1 : (V_fin \ X').card < (V_fin \ X).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v X))).mpr
        ⟨v, hv_diff, by simp⟩)
    have h2 : (E_fin \ S').card ≤ (E_fin \ S).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hS_sub_S')
    omega
  obtain ⟨F_final, g, hF_sub, hF_E, hF_even, hg_flow, hg_nz⟩ :=
    ih _ hlt X' F S' rfl hX'V ⟨v, Finset.mem_insert_self v X⟩
      (hFS.trans hS_sub_S') hS'E hFeven hS'X' hX'_conn
  obtain ⟨R, hR_path⟩ := (hXconn x₂ hx₂ x₁ hx₁).exists_isPath
  let RG : G.Walk x₂ x₁ := R.mapLe restrict_le
  have hRG_edges : ∀ e ∈ RG.edges, e ∈ S := fun e he ↦
    (R.edges_subset_edgeSet (by simpa [RG, Walk.edges_mapLe_eq_edges] using he)).2
  have hv_not_RG : v ∉ RG.support := fun hmem ↦ hvX <|
    walk_support_subset_of_endpoints_mem hSX R hx₂ v
      (by simpa [RG, Walk.support_mapLe_eq_support] using hmem)
  let P2 : G.Walk v x₁ := .cons e₂ h₂ RG
  have he1_not_P2 : e₁ ∉ P2.edges := by
    simp only [P2, Walk.edges_cons, List.mem_cons]
    rintro (rfl | hmem); exacts [hne12 rfl, he₁S (hRG_edges e₁ hmem)]
  let Q : G.DirectedCycle :=
    { base := x₁, base_mem := hXV hx₁, walk := .cons e₁ h₁.symm P2,
      isCycle := (Walk.cons_isCycle_iff e₁ h₁.symm P2).mpr
        ⟨(Walk.isPath_cons e₂ h₂ RG).mpr ⟨hR_path.mapLe restrict_le, hv_not_RG⟩, he1_not_P2⟩,
      rev := false }
  obtain ⟨f₃, hf₃_flow, hf₃_nz⟩ := zmod3_extend_step_post (F_final := F_final)
    (S := S) (S' := S') (K := {e₁, e₂}) o Q Finset.card_le_two
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [Q, P2])
    (fun e he ↦ by
      simp only [Q, P2, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | hm'
      exacts [Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hS_sub_S' (hRG_edges e hm')])
    (fun e heS' _ heS ↦ by
      simp only [S', Finset.mem_insert, Finset.mem_singleton] at heS' ⊢
      rcases heS' with rfl | rfl | he_in_S
      exacts [.inl rfl, .inr rfl, absurd he_in_S heS])
    hg_flow hg_nz
  exact ⟨F_final, f₃, hF_sub, hF_E, hF_even, hf₃_flow, hf₃_nz⟩

private lemma leaf_bridge_paths [Finite V(G)] [Finite E(G)]
    {X : Finset α} {b₁ b₂ : α} (B : (G.induce (V(G) \ (X : Set α))).BridgeComponent)
    (hb₁ : b₁ ∈ V(B.val)) (hb₂ : b₂ ∈ V(B.val)) :
    ∃ (P₁ P₂ : G.Walk b₁ b₂), P₁.IsPath ∧ P₂.IsPath ∧ P₁.edges.Disjoint P₂.edges ∧
      (∀ z ∈ P₁.support, z ∈ V(G) \ (X : Set α)) ∧
      (∀ z ∈ P₂.support, z ∈ V(G) \ (X : Set α)) := by
  have hBV : V(B.val) ⊆ V(G) \ (X : Set α) := fun _ hx ↦ B.mem_vertexSet hx
  have hBG : B.val ≤ G := B.property.le.trans (deleteEdges_le.trans (G.induce_le Set.sdiff_subset))
  let _ : Finite V(B.val) := (Set.toFinite V(G)).subset (hBV.trans Set.sdiff_subset)
  let _ : Finite E(B.val) := (Set.toFinite E(G)).subset hBG.edgeSet_mono
  have hreach_B : B.val.IsEdgeReachable 2 b₁ b₂ :=
    (B.property.connected.reachable hb₁ hb₂).isEdgeReachable_two B.not_isBridge
  obtain ⟨P, hP_path, hP_disj⟩ := (B.val.isEdgeReachable_iff_exists_paths hb₁ 2).mp hreach_B
  refine ⟨(P 0).mapLe hBG, (P 1).mapLe hBG, (hP_path 0).mapLe hBG, (hP_path 1).mapLe hBG,
    by simpa [Walk.edges_mapLe_eq_edges] using hP_disj (show (0 : Fin 2) ≠ 1 by decide), ?_, ?_⟩
  · intro z hz
    exact hBV ((P 0).support_subset_vertexSet hb₁ z
      (by simpa [Walk.support_mapLe_eq_support] using hz))
  · intro z hz
    exact hBV ((P 1).support_subset_vertexSet hb₁ z
      (by simpa [Walk.support_mapLe_eq_support] using hz))

private lemma extend_step_leaf_bridge [Finite V(G)] [Finite E(G)] [DecidableEq α] [DecidableEq β]
    (h3 : G.IsEdgeConnected 3) (o : G.Orientation)
    (V_fin : Finset α) (hV_fin : (V_fin : Set α) = V(G)) (E_fin : Finset β)
    {X : Finset α} {F S : Finset β}
    (hXV : (X : Set α) ⊆ V(G)) (hXne : X.Nonempty)
    (hFS : F ⊆ S) (hSE : (S : Set β) ⊆ E(G))
    (hFeven : (G.restrict (F : Set β)).IsEven)
    (hSX : ∀ e ∈ S, ∀ x y, G.IsLink e x y → x ∈ X ∧ y ∈ X)
    (hXconn : ∀ x ∈ X, ∀ y ∈ X, (G.restrict (S : Set β)).Reachable x y)
    (hWne : (V(G) \ (X : Set α)).Nonempty)
    (hno2 : ∀ v ∈ V(G) \ (X : Set α), ∀ e₁ e₂ x₁ x₂,
      x₁ ∈ X → x₂ ∈ X → G.IsLink e₁ v x₁ → G.IsLink e₂ v x₂ → e₁ = e₂)
    (ih : ThreeEdgeIH o V_fin E_fin X S) : ThreeEdgeGoal o F S := by
  obtain ⟨B, b₁, b₂, x₁, x₂, e₁, e₂, hb₁, hb₂, -, hx₁, hx₂, hne12, h₁, h₂⟩ :=
    leaf_bridgeComponent_of_no_two_edges_to_set h3 X hXV hXne hWne hno2
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁₂_disj, hP₁_supp, hP₂_supp⟩ := leaf_bridge_paths B hb₁ hb₂
  have hb1_W : b₁ ∈ V(G) \ (X : Set α) := hP₁_supp b₁ P₁.start_mem_support
  let FB : Finset β := P₁.edges.toFinset ∪ P₂.edges.toFinset
  have hFB_end_W : ∀ e ∈ FB, ∀ a b, G.IsLink e a b →
      a ∈ V(G) \ (X : Set α) ∧ b ∈ V(G) \ (X : Set α) := by
    intro e he a b hab
    simp only [FB, Finset.mem_union, List.mem_toFinset] at he
    rcases he with h | h
    · exact ⟨hP₁_supp a (P₁.mem_support_of_isLink_of_mem_edges hab h),
        hP₁_supp b (P₁.mem_support_of_isLink_of_mem_edges hab.symm h)⟩
    · exact ⟨hP₂_supp a (P₂.mem_support_of_isLink_of_mem_edges hab h),
        hP₂_supp b (P₂.mem_support_of_isLink_of_mem_edges hab.symm h)⟩
  have hF_disj_FB : Disjoint (F : Set β) (FB : Set β) :=
    Set.disjoint_left.mpr fun e heF heFB ↦ by
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet (hSE (hFS heF))
      exact (hFB_end_W e heFB a b hab).1.2 (hSX e (hFS heF) a b hab).1
  have he1_not_S : e₁ ∉ S := fun h ↦ hb1_W.2 (hSX e₁ h b₁ x₁ h₁).1
  have he1_not_FB : e₁ ∉ FB := fun h ↦ (hFB_end_W e₁ h b₁ x₁ h₁).2.2 hx₁
  let X' : Finset α := X ∪ P₁.support.toFinset ∪ P₂.support.toFinset
  let F' : Finset β := F ∪ FB
  let S' : Finset β := S ∪ FB ∪ {e₁, e₂}
  have hX'V : (X' : Set α) ⊆ V(G) := fun a ha ↦ by
    simp only [X', Finset.mem_coe, Finset.mem_union, List.mem_toFinset] at ha
    rcases ha with (haX | ha1) | ha2
    · exact hXV haX
    · exact (hP₁_supp a ha1).1
    · exact (hP₂_supp a ha2).1
  have hF'S' : F' ⊆ S' := fun e he ↦ by
    simp only [F', S', Finset.mem_union] at he ⊢
    exact he.elim (.inl ∘ .inl ∘ (hFS ·)) (.inl ∘ .inr)
  have hS'E : (S' : Set β) ⊆ E(G) := fun e he ↦ by
    simp only [S', Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with (heS | heFB) | (rfl | rfl)
    · exact hSE heS
    · simp only [FB, Finset.mem_union, List.mem_toFinset] at heFB
      exact heFB.elim (P₁.edges_subset_edgeSet ·) (P₂.edges_subset_edgeSet ·)
    · exact h₁.edge_mem
    · exact h₂.edge_mem
  have hF'_even : (G.restrict (F' : Set β)).IsEven := by
    have hFB_even : (G.restrict (FB : Set β)).IsEven :=
      isEven_restrict_union_edges_of_paths hb1_W.1 P₁ P₂ hP₁ hP₂ hP₁₂_disj
    rw [show (F' : Set β) = (F : Set β) ∪ (FB : Set β) by simp [F']]
    exact isEven_restrict_union_of_disjoint hFeven hFB_even hF_disj_FB
  have hS'X' : ∀ e ∈ S', ∀ a b, G.IsLink e a b → a ∈ X' ∧ b ∈ X' := fun e he a b hab ↦ by
    simp only [S', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (heS | heFB) | (rfl | rfl)
    · obtain ⟨ha, hb⟩ := hSX e heS a b hab
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ha),
        Finset.mem_union_left _ (Finset.mem_union_left _ hb)⟩
    · simp only [FB, Finset.mem_union, List.mem_toFinset] at heFB
      rcases heFB with h | h
      · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (List.mem_toFinset.mpr (P₁.mem_support_of_isLink_of_mem_edges hab h))),
          Finset.mem_union_left _ (Finset.mem_union_right _
            (List.mem_toFinset.mpr (P₁.mem_support_of_isLink_of_mem_edges hab.symm h)))⟩
      · exact ⟨Finset.mem_union_right _
            (List.mem_toFinset.mpr (P₂.mem_support_of_isLink_of_mem_edges hab h)),
          Finset.mem_union_right _
            (List.mem_toFinset.mpr (P₂.mem_support_of_isLink_of_mem_edges hab.symm h))⟩
    · rcases hab.eq_and_eq_or_eq_and_eq h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [X', hx₁, P₁.start_mem_support]
    · rcases hab.eq_and_eq_or_eq_and_eq h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [X', hx₂, P₁.end_mem_support]
  have hS_sub_S' : S ⊆ S' := Finset.subset_union_left.trans Finset.subset_union_left
  have hX_sub_X' : X ⊆ X' := Finset.subset_union_left.trans Finset.subset_union_left
  have hX'_conn : ∀ a ∈ X', ∀ b ∈ X', (G.restrict (S' : Set β)).Reachable a b := by
    have hS_le : G.restrict (S : Set β) ≤ G.restrict (S' : Set β) :=
      G.restrict_mono_right (by exact_mod_cast hS_sub_S')
    have hx1_b1 : (G.restrict (S' : Set β)).Reachable x₁ b₁ :=
      IsLink.reachable ⟨by simp [S'], h₁.symm⟩
    have hb1_P1 : ∀ z ∈ P₁.support, (G.restrict (S' : Set β)).Reachable b₁ z :=
      walk_reachable_restrict P₁ hb1_W.1 (fun e he ↦ by simp [S', FB, he])
    have hb1_P2 : ∀ z ∈ P₂.support, (G.restrict (S' : Set β)).Reachable b₁ z :=
      walk_reachable_restrict P₂ hb1_W.1 (fun e he ↦ by simp [S', FB, he])
    have hx1_all : ∀ a ∈ X', (G.restrict (S' : Set β)).Reachable x₁ a := fun a ha ↦ by
      simp only [X', Finset.mem_union, List.mem_toFinset] at ha
      rcases ha with (haX | ha1) | ha2
      exacts [(hXconn x₁ hx₁ a haX).mono hS_le, hx1_b1.trans (hb1_P1 a ha1),
        hx1_b1.trans (hb1_P2 a ha2)]
    intro a ha b hb; exact (hx1_all a ha).symm.trans (hx1_all b hb)
  have hlt : (V_fin \ X').card + (E_fin \ S').card < (V_fin \ X).card + (E_fin \ S).card := by
    have h1 : (V_fin \ X').card < (V_fin \ X).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl hX_sub_X')).mpr
        ⟨b₁, Finset.mem_sdiff.mpr ⟨(Set.ext_iff.mp hV_fin b₁).mpr hb1_W.1, hb1_W.2⟩,
          by simp [X', P₁.start_mem_support]⟩)
    have h2 : (E_fin \ S').card ≤ (E_fin \ S).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hS_sub_S')
    omega
  obtain ⟨F_final, g, hF_sub, hF_E, hF_even, hg_flow, hg_nz⟩ :=
    ih _ hlt X' F' S' rfl hX'V ⟨x₁, hX_sub_X' hx₁⟩ hF'S' hS'E hF'_even hS'X' hX'_conn
  obtain ⟨R, hR_path⟩ := (hXconn x₂ hx₂ x₁ hx₁).exists_isPath
  let RG : G.Walk x₂ x₁ := R.mapLe restrict_le
  have hRG_supp : ∀ z ∈ RG.support, z ∈ X := fun z hz ↦
    walk_support_subset_of_endpoints_mem hSX R hx₂ z
      (by simpa [RG, Walk.support_mapLe_eq_support] using hz)
  have hRG_edges : ∀ e ∈ RG.edges, e ∈ S := fun e he ↦
    (R.edges_subset_edgeSet (by simpa [RG, Walk.edges_mapLe_eq_edges] using he)).2
  let tailWalk : G.Walk b₁ x₁ := P₁.append (.cons e₂ h₂ RG)
  have htail_path : tailWalk.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    exact List.Nodup.append hP₁.support_nodup (hR_path.mapLe restrict_le).support_nodup
      fun z hz1 hz2 ↦ (hP₁_supp z hz1).2 (hRG_supp z hz2)
  have he1_not_tail : e₁ ∉ tailWalk.edges := by
    simp only [tailWalk, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rintro (h1 | rfl | h3)
    exacts [he1_not_FB (Finset.mem_union_left _ (List.mem_toFinset.mpr h1)), hne12 rfl,
      he1_not_S (hRG_edges e₁ h3)]
  let Q : G.DirectedCycle :=
    { base := x₁, base_mem := hXV hx₁, walk := .cons e₁ h₁.symm tailWalk,
      isCycle := (Walk.cons_isCycle_iff e₁ h₁.symm tailWalk).mpr ⟨htail_path, he1_not_tail⟩,
      rev := false }
  obtain ⟨f₃, hf₃_flow, hf₃_nz⟩ := zmod3_extend_step_post (F_final := F_final)
    (S := S) (S' := S') (K := {e₁, e₂}) o Q Finset.card_le_two
    (fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [Q, tailWalk])
    (fun e he ↦ by
      simp only [Q, tailWalk, Walk.edges_append, Walk.edges_cons, List.mem_cons,
        List.mem_append] at he
      rcases he with rfl | h1 | rfl | h3
      exacts [Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (List.mem_toFinset.mpr h1))),
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        hS_sub_S' (hRG_edges e h3)])
    (fun e heS' heF heS ↦ by
      have he_not_FB : e ∉ FB := fun hm ↦ heF ((Finset.subset_union_right.trans hF_sub) hm)
      simp only [S', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at heS' ⊢
      rcases heS' with (h1 | h2) | (rfl | rfl)
      exacts [absurd h1 heS, absurd h2 he_not_FB, .inl rfl, .inr rfl])
    hg_flow hg_nz
  exact ⟨F_final, f₃, Finset.subset_union_left.trans hF_sub, hF_E, hF_even, hf₃_flow, hf₃_nz⟩

private lemma extend_step_remaining_edge [Finite E(G)] [DecidableEq α] [DecidableEq β]
    (o : G.Orientation) (V_fin : Finset α) (hV_fin : (V_fin : Set α) = V(G))
    (E_fin : Finset β) (hE_fin : (E_fin : Set β) = E(G))
    {X : Finset α} {F S : Finset β}
    (hXV : (X : Set α) ⊆ V(G)) (hXne : X.Nonempty)
    (hFS : F ⊆ S) (hSE : (S : Set β) ⊆ E(G))
    (hFeven : (G.restrict (F : Set β)).IsEven)
    (hSX : ∀ e ∈ S, ∀ x y, G.IsLink e x y → x ∈ X ∧ y ∈ X)
    (hXconn : ∀ x ∈ X, ∀ y ∈ X, (G.restrict (S : Set β)).Reachable x y)
    (hV_sub_X : V_fin ⊆ X) {e : β} (he_diff : e ∈ E_fin \ S)
    (ih : ThreeEdgeIH o V_fin E_fin X S) : ThreeEdgeGoal o F S := by
  have heE : e ∈ E(G) := hE_fin ▸ (Finset.mem_sdiff.mp he_diff).1
  have heS : e ∉ S := (Finset.mem_sdiff.mp he_diff).2
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
  have hxX : x ∈ X := hV_sub_X ((Set.ext_iff.mp hV_fin x).mpr hxy.left_mem)
  have hyX : y ∈ X := hV_sub_X ((Set.ext_iff.mp hV_fin y).mpr hxy.right_mem)
  obtain ⟨R, hR_path⟩ := (hXconn y hyX x hxX).exists_isPath
  let RG : G.Walk y x := R.mapLe restrict_le
  have hRG_edges : ∀ f ∈ RG.edges, f ∈ S := fun f hf ↦
    (R.edges_subset_edgeSet (by simpa [RG, Walk.edges_mapLe_eq_edges] using hf)).2
  let Q : G.DirectedCycle :=
    { base := x, base_mem := hxy.left_mem, walk := .cons e hxy RG,
      isCycle := (Walk.cons_isCycle_iff e hxy RG).mpr
        ⟨hR_path.mapLe restrict_le, fun hm ↦ heS (hRG_edges e hm)⟩, rev := false }
  let S' : Finset β := insert e S
  have hS'E : (S' : Set β) ⊆ E(G) := by simpa [S'] using Set.insert_subset heE hSE
  have hS'X : ∀ f ∈ S', ∀ a b, G.IsLink f a b → a ∈ X ∧ b ∈ X := fun f hf a b hab ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · exact ⟨hV_sub_X ((Set.ext_iff.mp hV_fin a).mpr hab.left_mem),
        hV_sub_X ((Set.ext_iff.mp hV_fin b).mpr hab.right_mem)⟩
    · exact hSX f hfS a b hab
  have hS_sub_S' : S ⊆ S' := Finset.subset_insert e S
  have hX_conn' : ∀ a ∈ X, ∀ b ∈ X, (G.restrict (S' : Set β)).Reachable a b := by
    have hle := G.restrict_mono_right (by exact_mod_cast hS_sub_S' : (S : Set β) ⊆ S')
    intro a ha b hb; exact (hXconn a ha b hb).mono hle
  have hlt : (V_fin \ X).card + (E_fin \ S').card < (V_fin \ X).card + (E_fin \ S).card := by
    have h2 : (E_fin \ S').card < (E_fin \ S).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff Finset.Subset.rfl hS_sub_S')).mpr ⟨e, he_diff, by simp [S']⟩)
    omega
  obtain ⟨F_final, g, hF_sub, hF_E, hF_even, hg_flow, hg_nz⟩ :=
    ih _ hlt X F S' rfl hXV hXne (hFS.trans hS_sub_S') hS'E hFeven hS'X hX_conn'
  obtain ⟨f₃, hf₃_flow, hf₃_nz⟩ := zmod3_extend_step_post (F_final := F_final)
    (S := S) (S' := S') (K := {e}) o Q (by simp)
    (fun f hf ↦ by simp only [Finset.mem_singleton] at hf; subst hf; simp [Q])
    (fun f hf ↦ by
      simp only [Q, Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hm'
      exacts [Finset.mem_insert_self _ _, hS_sub_S' (hRG_edges f hm')])
    (fun f hfS' _ hfS ↦
      Finset.mem_singleton.mpr ((Finset.mem_insert.mp hfS').resolve_right hfS))
    hg_flow hg_nz
  exact ⟨F_final, f₃, hF_sub, hF_E, hF_even, hf₃_flow, hf₃_nz⟩

private lemma threeEdgeConnected_extend_induction [Finite V(G)] [Finite E(G)]
    [DecidableEq α] [DecidableEq β]
    (h3 : G.IsEdgeConnected 3) (o : G.Orientation)
    (V_fin : Finset α) (hV_fin : (V_fin : Set α) = V(G))
    (E_fin : Finset β) (hE_fin : (E_fin : Set β) = E(G)) :
    ∀ (m : ℕ) (X : Finset α) (F S : Finset β),
      (V_fin \ X).card + (E_fin \ S).card = m →
      (X : Set α) ⊆ V(G) → X.Nonempty →
      F ⊆ S → (S : Set β) ⊆ E(G) →
      (G.restrict (F : Set β)).IsEven →
      (∀ e ∈ S, ∀ x y, G.IsLink e x y → x ∈ X ∧ y ∈ X) →
      (∀ x ∈ X, ∀ y ∈ X, (G.restrict (S : Set β)).Reachable x y) →
      ThreeEdgeGoal o F S := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro X F S hm hXV hXne hFS hSE hFeven hSX hXconn
    have ih' : ThreeEdgeIH o V_fin E_fin X S := fun m₁ hm₁ ↦ ih m₁ (hm ▸ hm₁)
    by_cases hVrem : (V_fin \ X).Nonempty
    · by_cases h2 : ∃ v ∈ V_fin \ X, ∃ e₁ e₂ x₁ x₂,
          x₁ ∈ X ∧ x₂ ∈ X ∧ e₁ ≠ e₂ ∧ G.IsLink e₁ v x₁ ∧ G.IsLink e₂ v x₂
      · obtain ⟨v, hv_diff, e₁, e₂, x₁, x₂, hx₁, hx₂, hne12, h₁, h₂⟩ := h2
        exact extend_step_two_edges o V_fin hV_fin E_fin hXV hFS hSE hFeven hSX hXconn
          hv_diff hx₁ hx₂ hne12 h₁ h₂ ih'
      · have hno2 : ∀ v ∈ V(G) \ (X : Set α), ∀ e₁ e₂ x₁ x₂,
            x₁ ∈ X → x₂ ∈ X → G.IsLink e₁ v x₁ → G.IsLink e₂ v x₂ → e₁ = e₂ := by
          intro v hv e₁ e₂ x₁ x₂ hx₁ hx₂ hl₁ hl₂
          by_contra hne12
          exact h2 ⟨v, Finset.mem_sdiff.mpr ⟨(Set.ext_iff.mp hV_fin v).mpr hv.1, hv.2⟩,
            e₁, e₂, x₁, x₂, hx₁, hx₂, hne12, hl₁, hl₂⟩
        have hWne : (V(G) \ (X : Set α)).Nonempty := by
          obtain ⟨v, hv⟩ := hVrem
          exact ⟨v, hV_fin ▸ (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
        exact extend_step_leaf_bridge h3 o V_fin hV_fin E_fin hXV hXne hFS hSE hFeven hSX
          hXconn hWne hno2 ih'
    · have hV_sub_X : V_fin ⊆ X :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hVrem)
      by_cases hErem : (E_fin \ S).Nonempty
      · obtain ⟨e, he_diff⟩ := hErem
        exact extend_step_remaining_edge o V_fin hV_fin E_fin hE_fin hXV hXne hFS hSE hFeven
          hSX hXconn hV_sub_X he_diff ih'
      · have hE_sub_S : E_fin ⊆ S :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hErem)
        refine ⟨F, 0, Finset.Subset.rfl, (Finset.coe_subset.mpr hFS).trans hSE,
          hFeven, o.isFlow_zero, fun e _ heS ↦ ?_⟩
        exact absurd (hE_sub_S ((Set.ext_iff.mp hE_fin e.val).mpr e.property)) heS

private lemma exists_nzf_zmod2_prod_zmod3_of_isEdgeConnected_three
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected)
    (h3 : G.IsEdgeConnected 3) (o : G.Orientation) :
    ∃ f : E(G) → ZMod 2 × ZMod 3, o.IsNowhereZeroFlow f := by
  classical
  let V_fin : Finset α := (Set.toFinite V(G)).toFinset
  let E_fin : Finset β := (Set.toFinite E(G)).toFinset
  have hV_fin : (V_fin : Set α) = V(G) := Set.Finite.coe_toFinset _
  have hE_fin : (E_fin : Set β) = E(G) := Set.Finite.coe_toFinset _
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  have hF0_even : (G.restrict ((∅ : Finset β) : Set β)).IsEven := by
    have heq : G.restrict ((∅ : Finset β) : Set β) = Graph.noEdge V(G) β := by ext <;> simp
    exact heq ▸ isEven_noEdge V(G)
  obtain ⟨F, f₃, -, _, hFeven, hf₃_flow, hf₃_nz⟩ :=
    threeEdgeConnected_extend_induction h3 o V_fin hV_fin E_fin hE_fin
      ((V_fin \ {v₀}).card + (E_fin \ ∅).card) {v₀} ∅ ∅ rfl
      (by simpa using hv₀) ⟨v₀, Finset.mem_singleton_self v₀⟩ (Finset.empty_subset _)
      (by simp) hF0_even (by simp) fun a ha b hb ↦ by
        simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb
        exact Reachable.refl (by simpa using hv₀)
  obtain ⟨f₂, hf₂_flow, hf₂_one⟩ := isFlow_zmod2_of_isEven_restrict o hFeven
  let f : E(G) → ZMod 2 × ZMod 3 := fun e ↦ (f₂ e, f₃ e)
  have hf_flow : o.IsFlow f := (o.isFlow_def f).mpr fun v ↦ by
    have h1 : (o.boundary f v).1 = o.boundary f₂ v :=
      o.map_boundary (AddMonoidHom.fst (ZMod 2) (ZMod 3)) f v
    have h2 : (o.boundary f v).2 = o.boundary f₃ v :=
      o.map_boundary (AddMonoidHom.snd (ZMod 2) (ZMod 3)) f v
    ext
    · simpa [h1] using (o.isFlow_def f₂).mp hf₂_flow v
    · simpa [h2] using (o.isFlow_def f₃).mp hf₃_flow v
  refine ⟨f, (o.isNowhereZeroFlow_def f).mpr ⟨hf_flow, fun e he0 ↦ ?_⟩⟩
  by_cases heF : e.val ∈ F
  · have h1 : (f e).1 = 1 := hf₂_one e heF
    have h01 : (f e).1 = 0 := congrArg Prod.fst he0
    rw [h01] at h1
    exact absurd h1 (by decide)
  · exact hf₃_nz e heF (Finset.notMem_empty e.val) (congrArg Prod.snd he0)

end ThreeEdgeConnected

/-! ### Seymour's 6-Flow Theorem -/

section MainTheorem

variable {α : Type u} {β : Type v}

private lemma exists_nzf_zmod2_prod_zmod3_aux :
    ∀ (n : ℕ) {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      V(G).ncard + E(G).ncard = n →
      (∀ e, ¬ G.IsBridge e) → ∀ o : G.Orientation,
      ∃ f : E(G) → ZMod 2 × ZMod 3, o.IsNowhereZeroFlow f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β G _ _ hn hbr o
    rcases E(G).eq_empty_or_nonempty with hemp | hneE
    · refine ⟨0, (o.isNowhereZeroFlow_def 0).mpr ⟨o.isFlow_zero, fun e ↦ ?_⟩⟩
      exact absurd (hemp ▸ e.property) (Set.notMem_empty e.val)
    by_cases hloop : ∃ (ℓ : β) (v : α), G.IsLoopAt ℓ v
    · obtain ⟨ℓ, v, hl⟩ := hloop
      let G' := G.deleteEdges {ℓ}
      let _ : Finite V(G') := by rw [vertexSet_deleteEdges]; infer_instance
      let _ : Finite E(G') := (Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono
      have hcard_E : E(G').ncard + 1 = E(G).ncard := by
        rw [edgeSet_deleteEdges]
        exact Set.ncard_sdiff_singleton_add_one hl.edge_mem (Set.toFinite E(G))
      have hlt : V(G').ncard + E(G').ncard < n := by rw [vertexSet_deleteEdges]; omega
      exact exists_nzf_of_deleteLoop o hl ((1 : ZMod 2), (1 : ZMod 3)) (by decide)
        (ih _ hlt G' rfl (not_isBridge_deleteEdges_of_isLoopAt hbr hl)
          (restrictDeleteEdgesOrient o {ℓ}))
    have hLoopless : G.Loopless := ⟨fun ℓ v hl ↦ hloop ⟨ℓ, v, hl⟩⟩
    by_cases hconn : G.Connected
    · by_cases h3 : G.IsEdgeConnected 3
      · exact exists_nzf_zmod2_prod_zmod3_of_isEdgeConnected_three hconn h3 o
      · obtain ⟨e₁, e₂, hne, he₁, he₂, hnc⟩ := exists_two_edge_disconnect hconn hbr h3
        let G' := G.contractEdges {e₂}
        let _ : Finite V(G') := by
          rw [vertexSet_contractEdges]; exact ((Set.toFinite V(G)).image _).to_subtype
        let _ : Finite E(G') := by
          rw [edgeSet_contractEdges]
          exact ((Set.toFinite E(G)).subset Set.sdiff_subset).to_subtype
        have hcard_V : V(G').ncard ≤ V(G).ncard := by
          rw [vertexSet_contractEdges]; exact Set.ncard_image_le (Set.toFinite V(G))
        have hcard_E : E(G').ncard + 1 = E(G).ncard := by
          rw [edgeSet_contractEdges]
          exact Set.ncard_sdiff_singleton_add_one he₂ (Set.toFinite E(G))
        have hlt : V(G').ncard + E(G').ncard < n := by omega
        exact exists_nzf_of_contract_edge_pair o hconn hLoopless hbr hne he₁ he₂ hnc
          fun o' ↦ ih _ hlt G' rfl (not_isBridge_contractEdges hbr {e₂}) o'
    · obtain ⟨e₀, he₀⟩ := hneE
      obtain ⟨v₀, _, hlink0⟩ := G.exists_isLink_of_mem_edgeSet he₀
      let C := G.connectedComponentOf v₀ hlink0.left_mem
      let H₁ := C.val
      let H₂ := G.deleteVerts V(H₁)
      have h₁ : H₁ ≤c G := C.property.isClosedSubgraph
      have h₂ : H₂ ≤c G := IsClosedSubgraph.mk' deleteVerts_le fun e x ⟨y, hxy⟩ hx₂ ↦ by
        have hx1 : x ∉ V(H₁) := (vertexSet_deleteVerts G V(H₁) ▸ hx₂).2
        have hy1 : y ∉ V(H₁) := fun hy ↦ hx1 ((h₁.mem_iff_of_isLink hxy).mpr hy)
        exact ((deleteVerts_isLink G V(H₁)).mpr ⟨hxy, hx1, hy1⟩).edge_mem
      have hH₂_ne : V(H₂).Nonempty := by
        by_contra hemp2
        rw [Set.not_nonempty_iff_eq_empty, vertexSet_deleteVerts, Set.sdiff_eq_empty] at hemp2
        have hVG : V(H₁) = V(G) := subset_antisymm h₁.le.vertexSet_mono hemp2
        exact hconn ((h₁.isInducedSubgraph.ext_of_vertexSet hVG) ▸ C.property.connected)
      have hV₁_ssub : V(H₁) ⊂ V(G) := by
        refine ssubset_of_subset_of_ne h₁.le.vertexSet_mono fun heq ↦ ?_
        obtain ⟨w, hw⟩ := hH₂_ne
        exact (vertexSet_deleteVerts G V(H₁) ▸ hw).2 (heq ▸ (vertexSet_deleteVerts G V(H₁) ▸ hw).1)
      have hV₂_ssub : V(H₂) ⊂ V(G) := by
        refine ssubset_of_subset_of_ne h₂.le.vertexSet_mono fun heq ↦ ?_
        obtain ⟨w, hw⟩ := C.property.nonempty
        exact (vertexSet_deleteVerts G V(H₁) ▸ heq ▸ h₁.le.vertexSet_mono hw).2 hw
      have hV₁_lt : V(H₁).ncard < V(G).ncard := Set.ncard_lt_ncard hV₁_ssub (Set.toFinite V(G))
      have hV₂_lt : V(H₂).ncard < V(G).ncard := Set.ncard_lt_ncard hV₂_ssub (Set.toFinite V(G))
      have hE₁_le : E(H₁).ncard ≤ E(G).ncard :=
        Set.ncard_le_ncard h₁.le.edgeSet_mono (Set.toFinite E(G))
      have hE₂_le : E(H₂).ncard ≤ E(G).ncard :=
        Set.ncard_le_ncard h₂.le.edgeSet_mono (Set.toFinite E(G))
      let _ : Finite V(H₁) := (Set.toFinite V(G)).subset h₁.le.vertexSet_mono
      let _ : Finite E(H₁) := (Set.toFinite E(G)).subset h₁.le.edgeSet_mono
      let _ : Finite V(H₂) := (Set.toFinite V(G)).subset h₂.le.vertexSet_mono
      let _ : Finite E(H₂) := (Set.toFinite E(G)).subset h₂.le.edgeSet_mono
      have hbr₁ : ∀ e, ¬ H₁.IsBridge e := fun e he ↦ hbr e (he.of_isClosedSubgraph h₁)
      have hbr₂ : ∀ e, ¬ H₂.IsBridge e := fun e he ↦ hbr e (he.of_isClosedSubgraph h₂)
      have hVcov : V(G) ⊆ V(H₁) ∪ V(H₂) := fun x hx ↦
        em (x ∈ V(H₁)) |>.elim .inl fun hnot ↦ .inr (vertexSet_deleteVerts G V(H₁) ▸ ⟨hx, hnot⟩)
      have hdisj : Disjoint E(H₁) E(H₂) := Set.disjoint_left.mpr fun e he1 he2 ↦ by
        obtain ⟨x, y, hxy⟩ := H₁.exists_isLink_of_mem_edgeSet he1
        obtain ⟨_, _, hxy2⟩ := H₂.exists_isLink_of_mem_edgeSet he2
        have hx2 : x ∈ V(H₂) := by
          rcases (hxy.mono h₁.le).eq_and_eq_or_eq_and_eq (hxy2.mono h₂.le) with ⟨rfl, _⟩ | ⟨rfl, _⟩
          exacts [hxy2.left_mem, hxy2.right_mem]
        exact (vertexSet_deleteVerts G V(H₁) ▸ hx2).2 hxy.left_mem
      have hEcov : E(G) ⊆ E(H₁) ∪ E(H₂) := fun e he ↦ by
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
        by_cases hx1 : x ∈ V(H₁)
        · exact .inl (h₁.closed hxy.inc_left hx1)
        · have hy1 : y ∉ V(H₁) := fun hy1 ↦ hx1 ((h₁.mem_iff_of_isLink hxy).mpr hy1)
          exact .inr ((deleteVerts_isLink G V(H₁)).mpr ⟨hxy, hx1, hy1⟩).edge_mem
      exact exists_nzf_of_closed_split o h₁ h₂ hVcov hdisj hEcov
        (ih _ (by omega) H₁ rfl hbr₁ (restrictClosedOrient o h₁))
        (ih _ (by omega) H₂ rfl hbr₂ (restrictClosedOrient o h₂))

namespace Orientation

/-- **Seymour's `(ZMod 2 × ZMod 3)`-Flow Theorem**: every finite bridgeless multigraph admits a
nowhere-zero `(ZMod 2 × ZMod 3)`-flow under every orientation. -/
theorem exists_isNowhereZeroFlow_zmod2_prod_zmod3_of_forall_not_isBridge {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (o : G.Orientation) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ f : E(G) → ZMod 2 × ZMod 3, o.IsNowhereZeroFlow f :=
  exists_nzf_zmod2_prod_zmod3_aux (V(G).ncard + E(G).ncard) G rfl hbr o

/-- **Seymour's 6-Flow Theorem (orientation-indexed)**: every finite bridgeless multigraph admits a
nowhere-zero integer `6`-flow under every orientation. -/
theorem exists_isIntKFlow_six_of_forall_not_isBridge {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (o : G.Orientation) (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ F : E(G) → ℤ, o.IsIntKFlow 6 F := by
  obtain ⟨f, hf⟩ := o.exists_isNowhereZeroFlow_zmod2_prod_zmod3_of_forall_not_isBridge hbr
  let φ : ZMod 2 × ZMod 3 ≃+ ZMod 6 :=
    (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv
  let f₆ : E(G) → ZMod 6 := φ ∘ f
  have hf₆ : o.IsNowhereZeroFlow f₆ := by
    obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
    refine (o.isNowhereZeroFlow_def f₆).mpr ⟨hflow.map φ.toAddMonoidHom, fun e he0 ↦ ?_⟩
    exact hnz e (φ.injective (he0.trans φ.map_zero.symm))
  obtain ⟨F, hF⟩ := o.exists_intLift (by omega : 2 ≤ 6) hf₆
  exact ⟨F, hF.isIntKFlow⟩

end Orientation

/-- **Seymour's 6-Flow Theorem**: every finite bridgeless multigraph admits an orientation and a
nowhere-zero integer `6`-flow. -/
theorem exists_isIntKFlow_six_of_forall_not_isBridge (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) :
    ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 6 F := by
  let o := Orientation.ofEdgeEnds G
  obtain ⟨F, hF⟩ := o.exists_isIntKFlow_six_of_forall_not_isBridge hbr
  exact ⟨o, F, hF⟩

end MainTheorem

/-! ### Non-Vacuity Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the 3-edge banana multigraph on `Bool` is bridgeless and admits a
nowhere-zero integer `6`-flow. -/
theorem exists_isIntKFlow_six_banana_bool_fin_three :
    let G := Graph.banana false true (Set.univ : Set (Fin 3))
    (∀ e, ¬ G.IsBridge e) ∧ ∃ (o : G.Orientation) (F : E(G) → ℤ), o.IsIntKFlow 6 F := by
  dsimp only
  set G := Graph.banana false true (Set.univ : Set (Fin 3))
  have hbr : ∀ e, ¬ G.IsBridge e := fun e ↦
    not_isBridge_banana (f := if e = 0 then 1 else 0) (Set.mem_univ _) (by fin_cases e <;> decide)
  exact ⟨hbr, G.exists_isIntKFlow_six_of_forall_not_isBridge hbr⟩

/-- Negative witness: the 1-edge banana multigraph on `Bool` has a bridge and admits no nowhere-zero
integer `6`-flow under any orientation. -/
theorem not_exists_isIntKFlow_six_banana_bool_fin_one :
    let G := Graph.banana false true (Set.univ : Set (Fin 1))
    G.IsBridge 0 ∧ ∀ (o : G.Orientation) (F : E(G) → ℤ), ¬ o.IsIntKFlow 6 F := by
  dsimp only
  set G := Graph.banana false true (Set.univ : Set (Fin 1))
  have huniv : (Set.univ : Set (Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  have hbr : G.IsBridge 0 := by
    rw [show G = Graph.banana false true {0} by simp [G, huniv]]
    exact isBridge_banana_singleton Bool.false_ne_true 0
  refine ⟨hbr, fun o F hF ↦ ?_⟩
  let o₀ : G.Orientation := ⟨fun _ ↦ ⟨false, by simp [G]⟩, fun _ ↦ ⟨true, by simp [G]⟩,
    fun _ ↦ by simp [G]⟩
  have hF₀ := (o.isIntKFlow_transportFlow_iff o₀ 6 F).mpr hF
  let _ : Fintype E(G) := Fintype.ofFinite _
  obtain ⟨hFnz, -⟩ := (o₀.isIntKFlow_def 6 _).mp hF₀
  obtain ⟨hFflow, hFne⟩ := (o₀.isNowhereZeroFlow_def _).mp hFnz
  have hbd := (o₀.isFlow_def _).mp hFflow ⟨true, by simp [G]⟩
  rw [o₀.boundary_eq_sum] at hbd
  have hfilt_head : (Finset.univ.filter fun e : E(G) ↦ o₀.head e = ⟨true, by simp [G]⟩) =
      {⟨0, Set.mem_univ _⟩} := by
    ext ⟨i, _⟩; fin_cases i; simp [o₀]
  have hfilt_tail : (Finset.univ.filter fun e : E(G) ↦ o₀.tail e = ⟨true, by simp [G]⟩) = ∅ := by
    ext ⟨i, _⟩; fin_cases i; simp [o₀]
  rw [hfilt_head, hfilt_tail, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hbd
  exact hFne ⟨0, Set.mem_univ _⟩ hbd

end Witnesses

end Graph

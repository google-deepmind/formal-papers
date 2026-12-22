/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Sphere Orientability of Closed Polygonal Surface Models

This module proves that every closed polygonal surface model of Euler characteristic `2` is
orientable, and consequently that every closed non-orientable surface model has genus at least `1`:

1. **Sphere orientability (`TauCeti.SurfaceModel.isOrientable_of_eulerChar_eq_two`)**:
   if `S : TauCeti.SurfaceModel` is closed and `S.eulerChar = 2`, then `S.IsOrientable`, proved
   combinatorially by pairing a spanning tree `F` of `S.graph` with a dual spanning tree `DT` on
   `S.Face` over the complementary geometric edges, transporting a face orientation along `DT`,
   and ruling out any inconsistent tree edge via leaf counting on `F`.
2. **Positive non-orientable genus (`TauCeti.SurfaceModel.one_le_genus_of_not_isOrientable`)**:
   every closed non-orientable surface model has genus at least `1`.

## Main declarations

* `TauCeti.SurfaceModel.isOrientable_of_eulerChar_eq_two`,
  `TauCeti.SurfaceModel.one_le_genus_of_not_isOrientable`.
-/

public section

universe u v w

namespace TauCeti.SurfaceModel

open PolygonalComplex

section SphereOrientability

variable (S : SurfaceModel.{u, v, w})

private lemma prevCorner_inj (c₁ c₂ : S.Corner) (h : S.prevCorner c₁ = S.prevCorner c₂) :
    c₁ = c₂ := by
  have h1 := congrArg S.nextCorner h
  rwa [S.nextCorner_prevCorner, S.nextCorner_prevCorner] at h1

private noncomputable def linkDartToCorner (hS : S.IsClosed) (v : S.graph.V)
    (d : (S.vertexLink v).V) :
    {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} ≃
      {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} := by
  classical
  let toC : {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} →
      {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} :=
    fun ⟨⟨c, b⟩, hx⟩ ↦
      match b, hx with
      | true, hx => ⟨c.val, by rw [(S.vertexLink_src_true c).symm.trans (congrArg Subtype.val hx)]⟩
      | false, hx => ⟨S.prevCorner c.val, by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev,
            (S.vertexLink_src_false c).symm.trans (congrArg Subtype.val hx)]⟩
  have htoC_inj : Function.Injective toC := by
    rintro ⟨⟨c₁, b₁⟩, h1⟩ ⟨⟨c₂, b₂⟩, h2⟩ heq
    have hval := congrArg Subtype.val heq
    cases b₁ <;> cases b₂
    · exact Subtype.ext (Prod.ext (Subtype.ext (prevCorner_inj S _ _ hval)) rfl)
    · have h1' := (S.vertexLink_src_false c₁).symm.trans (congrArg Subtype.val h1)
      have h2' := (S.vertexLink_src_true c₂).symm.trans (congrArg Subtype.val h2)
      have hpc : S.prevCorner c₁.val = c₂.val := hval
      exact (S.graph.rev_ne (S.incoming c₁.val)
        (h1'.trans ((S.incoming_eq_outgoing_prevCorner c₁.val).trans
          ((congrArg S.outgoing hpc).trans h2')).symm)).elim
    · have h1' := (S.vertexLink_src_true c₁).symm.trans (congrArg Subtype.val h1)
      have h2' := (S.vertexLink_src_false c₂).symm.trans (congrArg Subtype.val h2)
      have hpc : S.prevCorner c₂.val = c₁.val := hval.symm
      exact (S.graph.rev_ne (S.incoming c₂.val)
        (h2'.trans ((S.incoming_eq_outgoing_prevCorner c₂.val).trans
          ((congrArg S.outgoing hpc).trans h1')).symm)).elim
    · exact Subtype.ext (Prod.ext (Subtype.ext hval) rfl)
  have _ : Fintype {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} := Fintype.ofFinite _
  have _ : Fintype {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} :=
    Fintype.ofFinite _
  have hcard_dom : Nat.card {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} = 2 := by
    have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp hS d.val
    rw [S.linkDegree_def] at hdeg; rcases d with ⟨e, he⟩; subst he
    exact (Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans hdeg
  exact Equiv.ofBijective toC <| (Fintype.bijective_iff_injective_and_card toC).mpr
    ⟨htoC_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom,
        card_corners_on_geomEdge S hS _]⟩

private lemma linkDartToCorner_true (hS : S.IsClosed) (v : S.graph.V) (d : (S.vertexLink v).V)
    (c : {c : S.Corner // S.cornerVertex c = v}) (hx : (S.vertexLink v).src (c, true) = d) :
    (linkDartToCorner S hS v d ⟨(c, true), hx⟩).val = c.val := rfl

private lemma linkDartToCorner_false (hS : S.IsClosed) (v : S.graph.V) (d : (S.vertexLink v).V)
    (c : {c : S.Corner // S.cornerVertex c = v}) (hx : (S.vertexLink v).src (c, false) = d) :
    (linkDartToCorner S hS v d ⟨(c, false), hx⟩).val = S.prevCorner c.val := rfl

private lemma linkDartToCorner_face (hS : S.IsClosed) (v : S.graph.V) (d : (S.vertexLink v).V)
    (x : {x : (S.vertexLink v).E // (S.vertexLink v).src x = d}) :
    (linkDartToCorner S hS v d x).val.1 = x.val.1.val.1 := by
  rcases x with ⟨⟨c, false | true⟩, hx⟩
  · rw [linkDartToCorner_false]; exact S.prevCorner_fst c.val
  · rw [linkDartToCorner_true]

/-- The dual simple graph on `S.Face` whose edges cross geometric edges in `E_set`. -/
private def dualOn (E_set : Set S.graph.GeomEdge) : SimpleGraph S.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ c₁ c₂ : S.Corner,
    c₁.1 = f₁ ∧ c₂.1 = f₂ ∧
    S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) ∧
    S.graph.toGeomEdge (S.outgoing c₁) ∈ E_set
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨c₁, c₂, h1, h2, heq, hmem⟩ := h.2
    ⟨c₂, c₁, h2, h1, heq.symm, heq ▸ hmem⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma dualOn_univ_preconnected : (dualOn S Set.univ).Preconnected := by
  have hsame_edge : ∀ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
      (dualOn S Set.univ).Reachable c₁.1 c₂.1 := fun c₁ c₂ heq ↦ by
    by_cases hf : c₁.1 = c₂.1
    · rw [hf]
    · exact SimpleGraph.Adj.reachable ⟨hf, c₁, c₂, rfl, rfl, heq, trivial⟩
  have hlink_reach : ∀ (v : S.graph.V) (a b : (S.vertexLink v).V)
      (p : (S.vertexLink v).Path a b) (ca cb : S.Corner),
      S.graph.toGeomEdge (S.outgoing ca) = S.graph.toGeomEdge a.val →
      S.graph.toGeomEdge (S.outgoing cb) = S.graph.toGeomEdge b.val →
      (dualOn S Set.univ).Reachable ca.1 cb.1 := by
    intro v a b p
    induction p with
    | nil => intro ca cb ha hb; exact hsame_edge ca cb (ha.trans hb.symm)
    | @cons x y p d ih =>
      intro ca cb ha hb
      obtain ⟨⟨⟨c, hc⟩, b0⟩, hsrc, htgt⟩ := d
      have hsrc' : ((S.vertexLink v).src (⟨c, hc⟩, b0)).val = x.val := congrArg Subtype.val hsrc
      have htgt' : ((S.vertexLink v).src (⟨c, hc⟩, !b0)).val = y.val := congrArg Subtype.val htgt
      cases b0
      · simp only [vertexLink_src_false, Bool.not_false, vertexLink_src_true] at hsrc' htgt'
        have hx : S.graph.toGeomEdge (S.outgoing (S.prevCorner c)) = S.graph.toGeomEdge x.val := by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, hsrc']
        have hy : S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge y.val := by rw [htgt']
        exact (ih ca (S.prevCorner c) ha hx).trans
          ((S.prevCorner_fst c) ▸ hsame_edge c cb (hy.trans hb.symm))
      · simp only [vertexLink_src_true, Bool.not_true, vertexLink_src_false] at hsrc' htgt'
        have hx : S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge x.val := by rw [hsrc']
        have hy : S.graph.toGeomEdge (S.outgoing (S.prevCorner c)) = S.graph.toGeomEdge y.val := by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, htgt']
        exact (ih ca c ha hx).trans
          ((S.prevCorner_fst c).symm ▸ hsame_edge (S.prevCorner c) cb (hy.trans hb.symm))
  have hsame_src : ∀ (v : S.graph.V) (e₁ e₂ : S.graph.E),
      S.graph.src e₁ = v → S.graph.src e₂ = v →
      ∀ c₁ c₂ : S.Corner,
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e₁ →
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e₂ →
        (dualOn S Set.univ).Reachable c₁.1 c₂.1 := by
    intro v e₁ e₂ h1 h2 c₁ c₂ hc₁ hc₂
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre ⟨e₁, h1⟩ ⟨e₂, h2⟩
    exact hlink_reach v ⟨e₁, h1⟩ ⟨e₂, h2⟩ p c₁ c₂ hc₁ hc₂
  have hgraph_path : ∀ {u v : S.graph.V} (p : S.graph.Path u v) (eu ev : S.graph.E)
      (cu cv : S.Corner), S.graph.src eu = u → S.graph.src ev = v →
      S.graph.toGeomEdge (S.outgoing cu) = S.graph.toGeomEdge eu →
      S.graph.toGeomEdge (S.outgoing cv) = S.graph.toGeomEdge ev →
      (dualOn S Set.univ).Reachable cu.1 cv.1 := by
    intro u v p
    induction p with
    | nil => intro eu ev cu cv hu hv hcu hcv; exact hsame_src u eu ev hu hv cu cv hcu hcv
    | @cons x y p d ih =>
      intro eu ev cu cv hu hv hcu hcv
      obtain ⟨cd, hcd | hcd⟩ := S.exists_outgoing_eq d.val
      · exact (ih eu d.val cu cd hu d.property.1 hcu (by rw [hcd])).trans
          (hsame_src y (S.graph.rev d.val) ev (by simp [d.property.2]) hv cd cv
            (by rw [hcd, S.graph.toGeomEdge_rev]) hcv)
      · exact (ih eu d.val cu cd hu d.property.1 hcu (by rw [hcd, S.graph.toGeomEdge_rev])).trans
          (hsame_src y (S.graph.rev d.val) ev (by simp [d.property.2]) hv cd cv (by rw [hcd]) hcv)
  intro f₁ f₂
  let c₁ : S.Corner := ⟨f₁, ⟨0, S.sides_pos f₁⟩⟩
  let c₂ : S.Corner := ⟨f₂, ⟨0, S.sides_pos f₂⟩⟩
  obtain ⟨-, hpre⟩ := S.graph.connected_iff.mp S.connected
  obtain ⟨p⟩ := S.graph.preconnected_iff.mp hpre (S.graph.src (S.outgoing c₁))
    (S.graph.src (S.outgoing c₂))
  exact hgraph_path p (S.outgoing c₁) (S.outgoing c₂) c₁ c₂ rfl rfl rfl rfl

private lemma exists_leaf_of_isAcyclic {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hacyc : H.IsAcyclic) (hne : H.edgeSet.Nonempty) :
    ∃ v : V, H.degree v = 1 := by
  classical
  by_contra hno1; push Not at hno1
  let W : Set V := {v | 0 < H.degree v}
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u w =>
    have huW : u ∈ W :=
      Finset.card_pos.mpr ⟨w, (H.mem_neighborFinset u w).mpr (H.mem_edgeSet.mp he)⟩
    let H' : SimpleGraph W := H.induce W
    have hH'_acyc : H'.IsAcyclic := fun v p hp ↦
      hacyc (p.map (SimpleGraph.Embedding.induce (G := H) W).toHom)
        (hp.map (SimpleGraph.Embedding.induce (G := H) W).injective)
    have _ : Nonempty H'.ConnectedComponent := ⟨H'.connectedComponentMk ⟨u, huW⟩⟩
    have hcomp_pos : 0 < Nat.card H'.ConnectedComponent := Nat.card_pos
    have hfor := hH'_acyc.ncard_edgeSet_add_card_connectedComponent
    have hdeg2 : ∀ x : W, 2 ≤ H'.degree x := by
      intro ⟨x, hx⟩
      have hx2 : 2 ≤ H.degree x := by have : 0 < H.degree x := hx; have := hno1 x; omega
      have hcard_eq : H'.degree ⟨x, hx⟩ = H.degree x := by
        rw [SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_bij (fun y _ ↦ y.val)
          (fun y hy ↦ (H.mem_neighborFinset x y.val).mpr ((H'.mem_neighborFinset ⟨x, hx⟩ y).mp hy))
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ?_)
        have hxy : H.Adj x y := (H.mem_neighborFinset x y).mp hy
        have hyW : y ∈ W := Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset y x).mpr hxy.symm⟩
        exact ⟨⟨y, hyW⟩, (H'.mem_neighborFinset ⟨x, hx⟩ ⟨y, hyW⟩).mpr hxy, rfl⟩
      omega
    have hsum : 2 * Fintype.card W ≤ ∑ x : W, H'.degree x :=
      (by simp [mul_comm] : 2 * Fintype.card W = ∑ _x : W, 2).trans_le
        (Finset.sum_le_sum fun x _ ↦ hdeg2 x)
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
    have hE : H'.edgeFinset.card = H'.edgeSet.ncard := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hE, ← Nat.card_eq_fintype_card] at hsum; omega

/-- Given a nonempty predicate `P` on `S.graph.GeomEdge` supported inside a spanning forest `F`,
there is a vertex `v` and a unique germ `d₀` at `v` satisfying `P (toGeomEdge d₀.1)`. -/
private lemma exists_unique_leaf_germ_of_forest {O F : Set S.graph.E}
    (hF : S.graph.IsSpanningForest O F) (P : S.graph.GeomEdge → Prop)
    (hsub : ∀ x, P x → x ∈ S.graph.toGeomEdge '' F) (hne : ∃ x, P x) :
    ∃ (v : S.graph.V) (d₀ : (S.vertexLink v).V),
      P (S.graph.toGeomEdge d₀.val) ∧
      ∀ d : (S.vertexLink v).V, P (S.graph.toGeomEdge d.val) → d = d₀ := by
  classical
  let B : Set S.graph.E := {e ∈ F | P (S.graph.toGeomEdge e)}
  have hB_ne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, heF, heg⟩ := hsub x hx
    exact ⟨e, heF, heg.symm ▸ hx⟩
  let H : SimpleGraph S.graph.V := S.graph.supportGraph B
  have hH_le : H ≤ S.graph.supportGraph F := S.graph.supportGraph_mono fun _ h ↦ h.1
  have hH_acyc : H.IsAcyclic := fun v p hp ↦ hF.isAcyclic (p.mapLe hH_le) (hp.mapLe hH_le)
  have hH_ne : H.edgeSet.Nonempty := by
    obtain ⟨e, heB⟩ := hB_ne
    exact ⟨s(S.graph.src e, S.graph.tgt e), by
      rw [SimpleGraph.mem_edgeSet, SerreGraph.supportGraph_adj]
      exact ⟨hF.src_ne_tgt e heB.1, .inl ⟨e, heB, rfl, rfl⟩⟩⟩
  have _ : Fintype S.graph.V := Fintype.ofFinite S.graph.V
  obtain ⟨v, hv1⟩ := exists_leaf_of_isAcyclic hH_acyc hH_ne
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1
  have hw_adj : H.Adj v w :=
    (H.mem_neighborFinset v w).mp (by rw [hw]; exact Finset.mem_singleton_self w)
  rw [SerreGraph.supportGraph_adj] at hw_adj
  have hleaf_ge : ∀ (e₀ : S.graph.E) (he₀B : e₀ ∈ B) (d : (S.vertexLink v).V),
      P (S.graph.toGeomEdge d.val) → s(S.graph.src e₀, S.graph.tgt e₀) = s(v, w) →
      S.graph.toGeomEdge d.val = S.graph.toGeomEdge e₀ := by
    intro e₀ he₀B d hPd hend0
    obtain ⟨e', he'F, he'd⟩ := hsub _ hPd
    have he'B : e' ∈ B := ⟨he'F, he'd.symm ▸ hPd⟩
    have htgt_mem : S.graph.tgt d.val ∈ H.neighborFinset v := by
      rw [H.mem_neighborFinset, SerreGraph.supportGraph_adj]
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp he'd.symm with h | h
      · exact ⟨fun hEq ↦ hF.src_ne_tgt e' he'F
          ((congrArg S.graph.src h).trans (d.property.trans (hEq.trans
              (congrArg S.graph.tgt h).symm))),
          .inl ⟨e', he'B, (congrArg S.graph.src h).trans d.property, congrArg S.graph.tgt h⟩⟩
      · exact ⟨fun hEq ↦ hF.src_ne_tgt e' he'F
          (by rw [h, S.graph.src_rev, S.graph.tgt_rev, d.property]; exact hEq.symm),
          .inr ⟨e', he'B, by rw [h, S.graph.src_rev], by rw [h, S.graph.tgt_rev, d.property]⟩⟩
    have htgt_eq : S.graph.tgt d.val = w := Finset.mem_singleton.mp (hw ▸ htgt_mem)
    have he'_eq : e' = e₀ := hF.endpoints_injOn he'F he₀B.1 (by
      change s(S.graph.src e', S.graph.tgt e') = s(S.graph.src e₀, S.graph.tgt e₀)
      rw [hend0]
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp he'd.symm with rfl | rfl
      · rw [d.property, htgt_eq]
      · rw [S.graph.src_rev, S.graph.tgt_rev, d.property, htgt_eq, Sym2.eq_swap])
    exact (he'_eq ▸ he'd).symm
  obtain ⟨_, ⟨e₀, he₀B, hsrc₀, htgt₀⟩ | ⟨e₀, he₀B, hsrc₀, htgt₀⟩⟩ := hw_adj
  · refine ⟨v, ⟨e₀, hsrc₀⟩, he₀B.2, fun d hPd ↦ ?_⟩
    have hge := hleaf_ge e₀ he₀B d hPd (by rw [hsrc₀, htgt₀])
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hge with h | h
    · exact Subtype.ext h.symm
    · exfalso; exact hF.src_ne_tgt e₀ he₀B.1
        (hsrc₀.trans (d.property.symm.trans (by rw [← S.graph.tgt_rev, ← h])))
  · refine ⟨v, ⟨S.graph.rev e₀, by simp [htgt₀]⟩, by simpa using he₀B.2, fun d hPd ↦ ?_⟩
    have hne : s(S.graph.src e₀, S.graph.tgt e₀) = s(v, w) := by
      rw [hsrc₀, htgt₀, Sym2.eq_swap]
    have hge := hleaf_ge e₀ he₀B d hPd hne
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hge with h | h
    · exfalso; exact hF.src_ne_tgt e₀ he₀B.1
        ((congrArg S.graph.src h).trans (d.property.trans htgt₀.symm))
    · exact Subtype.ext (by rw [← S.graph.rev_rev d.val, ← h])

/-- At a vertex `v` of a closed surface model, the number of germs at `v` crossing a face cut
`A ⊆ S.Face` cannot equal `1`. -/
private lemma not_existsUnique_crossing_germ (hS : S.IsClosed) (A : Set S.Face) (v : S.graph.V)
    (d₀ : (S.vertexLink v).V)
    (hcross : ∃ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d₀.val ∧
      S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d₀.val ∧
      c₁.1 ∈ A ∧ c₂.1 ∉ A)
    (huniq : ∀ d : (S.vertexLink v).V,
      (∃ c₁ c₂ : S.Corner,
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d.val ∧
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d.val ∧
        c₁.1 ∈ A ∧ c₂.1 ∉ A) → d = d₀) : False := by
  classical
  have _ : Finite (S.vertexLink v).V :=
    inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = v})
  have _ : Fintype (S.vertexLink v).V := Fintype.ofFinite _
  have _ : Fintype (S.vertexLink v).E := Fintype.ofFinite _
  have _ : Fintype {c : S.Corner // S.cornerVertex c = v} := Fintype.ofFinite _
  let countA : (S.vertexLink v).V → ℕ := fun d ↦
    (Finset.univ.filter fun x : (S.vertexLink v).E ↦
      (S.vertexLink v).src x = d ∧ x.1.val.1 ∈ A).card
  have hsum_even : Even (∑ d : (S.vertexLink v).V, countA d) := by
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (f := (S.vertexLink v).src)
      (s := Finset.univ.filter fun x : (S.vertexLink v).E ↦ x.1.val.1 ∈ A)
      (t := (Finset.univ : Finset (S.vertexLink v).V))
      (fun _ _ ↦ Finset.mem_univ _)).symm
    have htot : ∑ d : (S.vertexLink v).V, countA d =
        (Finset.univ.filter fun x : (S.vertexLink v).E ↦ x.1.val.1 ∈ A).card := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun d _ ↦ by
        dsimp only [countA]; congr 1; ext x; simp [and_comm]
    rw [htot]
    let CA : Finset {c : S.Corner // S.cornerVertex c = v} :=
      Finset.univ.filter fun c ↦ c.val.1 ∈ A
    have hcard2 : (Finset.univ.filter fun x : (S.vertexLink v).E ↦ x.1.val.1 ∈ A).card =
        2 * CA.card := by
      have hbij : (Finset.univ.filter fun x : (S.vertexLink v).E ↦ x.1.val.1 ∈ A).card =
          (CA ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_bij (fun x _ ↦ x)
          (fun x hx ↦ Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ h)
          (fun x hx ↦ ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2⟩, rfl⟩)
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact ⟨CA.card, by omega⟩
  have hcount_face : ∀ d : (S.vertexLink v).V,
      let _ : Fintype {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} := Fintype.ofFinite _
      countA d = (Finset.univ.filter fun c : {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦ c.val.1 ∈ A).card := by
    intro d
    let _ : Fintype {c : S.Corner //
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} := Fintype.ofFinite _
    let eqv := linkDartToCorner S hS v d
    refine Finset.card_bij
      (fun x hx ↦ eqv ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [linkDartToCorner_face]; exact (Finset.mem_filter.mp hx).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (eqv.injective h))
      (fun c hc ↦ ⟨(eqv.symm c).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (eqv.symm c).property, by
        have hf := linkDartToCorner_face S hS v d (eqv.symm c)
        rw [eqv.apply_symm_apply] at hf
        rw [← hf]; exact (Finset.mem_filter.mp hc).2⟩, by simp⟩)
  have hcount_d0 : countA d₀ = 1 := by
    let _ : Fintype {c : S.Corner //
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val} := Fintype.ofFinite _
    rw [hcount_face d₀]
    obtain ⟨c₁, c₂, h1, h2, hA1, hA2⟩ := hcross
    have htot2 : Fintype.card {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val} = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact card_corners_on_geomEdge S hS _
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val})) (fun c ↦ c.val.1 ∈ A)
    have hpos1 : 0 < (Finset.univ.filter fun c : {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val} ↦ c.val.1 ∈ A).card :=
      Finset.card_pos.mpr ⟨⟨c₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩⟩
    have hpos2 : 0 < (Finset.univ.filter fun c : {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val} ↦ c.val.1 ∉ A).card :=
      Finset.card_pos.mpr ⟨⟨c₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩⟩
    rw [Finset.card_univ, htot2] at hsum; omega
  have hcount_other : ∀ d : (S.vertexLink v).V, d ≠ d₀ → Even (countA d) := by
    intro d hd
    let _ : Fintype {c : S.Corner //
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} := Fintype.ofFinite _
    rw [hcount_face d]
    have htot2 : Fintype.card {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact card_corners_on_geomEdge S hS _
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val})) (fun c ↦ c.val.1 ∈ A)
    rw [Finset.card_univ, htot2] at hsum
    have hne1 : (Finset.univ.filter fun c : {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦ c.val.1 ∈ A).card ≠ 1 := by
      intro h1
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun c : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦
          c.val.1 ∈ A).card)
      obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun c : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦
          c.val.1 ∉ A).card)
      exact hd (huniq d ⟨c₁.val, c₂.val, c₁.property, c₂.property,
        (Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2⟩)
    have h02 : (Finset.univ.filter fun c : {c : S.Corner //
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦ c.val.1 ∈ A).card = 0 ∨
        (Finset.univ.filter fun c : {c : S.Corner //
          S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val} ↦ c.val.1 ∈ A).card =
              2 := by
      omega
    rcases h02 with h0 | h2
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (S.vertexLink v).V))
    (f := countA) (Finset.mem_univ d₀)
  have herase_even : Even (∑ d ∈ Finset.univ.erase d₀, countA d) :=
    Finset.even_sum countA fun d hd ↦ hcount_other d (Finset.mem_erase.mp hd).1
  obtain ⟨k, hk⟩ := hsum_even; obtain ⟨m, hm⟩ := herase_even; omega

/-- If `F` is a spanning forest of `S.graph`, the dual graph on `S.Face` using geometric edges
outside `toGeomEdge '' F` is preconnected. -/
private lemma dualOn_compl_preconnected (hS : S.IsClosed) {O F : Set S.graph.E}
    (hF : S.graph.IsSpanningForest O F) :
    (dualOn S (S.graph.toGeomEdge '' F)ᶜ).Preconnected := by
  classical
  let T_geom : Set S.graph.GeomEdge := S.graph.toGeomEdge '' F
  by_contra hnot
  unfold SimpleGraph.Preconnected at hnot; push Not at hnot
  obtain ⟨f₀, f₁, hnotreach⟩ := hnot
  let A : Set S.Face := {f | (dualOn S T_geomᶜ).Reachable f₀ f}
  have hf₀A : f₀ ∈ A := SimpleGraph.Reachable.refl f₀
  let P : S.graph.GeomEdge → Prop := fun x ↦
    ∃ c₁ c₂ : S.Corner, S.graph.toGeomEdge (S.outgoing c₁) = x ∧
      S.graph.toGeomEdge (S.outgoing c₂) = x ∧ c₁.1 ∈ A ∧ c₂.1 ∉ A
  have hP_sub : ∀ x, P x → x ∈ T_geom := by
    rintro x ⟨c₁, c₂, h1, h2, hA1, hA2⟩
    by_contra hnotT
    exact hA2 (hA1.trans (SimpleGraph.Adj.reachable
      ⟨fun h ↦ hA2 (h ▸ hA1), c₁, c₂, rfl, rfl, h1.trans h2.symm, h1.symm ▸ hnotT⟩))
  have hP_ne : ∃ x, P x := by
    obtain ⟨p⟩ := dualOn_univ_preconnected S f₀ f₁
    have hex : ∀ {a b : S.Face} (q : (dualOn S Set.univ).Walk a b),
        a ∈ A → b ∉ A → ∃ x y : S.Face, (dualOn S Set.univ).Adj x y ∧ x ∈ A ∧ y ∉ A := by
      intro a b q; induction q with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a m b hadj q ih =>
        intro ha hnb; by_cases hm : m ∈ A
        · exact ih hm hnb
        · exact ⟨a, m, hadj, ha, hm⟩
    obtain ⟨_, _, ⟨_, c₁, c₂, rfl, rfl, heq, _⟩, hxA, hynA⟩ := hex p hf₀A hnotreach
    exact ⟨S.graph.toGeomEdge (S.outgoing c₁), c₁, c₂, rfl, heq.symm, hxA, hynA⟩
  obtain ⟨v, d₀, hd₀, huniq⟩ := exists_unique_leaf_germ_of_forest S hF P hP_sub hP_ne
  exact not_existsUnique_crossing_germ S hS A v d₀ hd₀ huniq

/-- At a vertex `v` of a closed surface model, if every germ `d ≠ d₀` at `v` is consistently
oriented by `σ : S.Face → Bool`, then `d₀` is also consistently oriented by `σ`. -/
private lemma consistent_at_leaf_of_forall_ne (hS : S.IsClosed) (σ : S.Face → Bool)
    (v : S.graph.V) (d₀ : (S.vertexLink v).V)
    (hother : ∀ d : (S.vertexLink v).V, d ≠ d₀ →
      ∀ c₁ c₂ : S.Corner, c₁ ≠ c₂ →
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d.val →
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d.val →
        S.orientedSide σ c₂ = S.graph.rev (S.orientedSide σ c₁)) :
    ∀ c₁ c₂ : S.Corner, c₁ ≠ c₂ →
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d₀.val →
      S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d₀.val →
      S.orientedSide σ c₂ = S.graph.rev (S.orientedSide σ c₁) := by
  classical
  have _ : Finite S.Corner := inferInstanceAs (Finite (Σ f : S.Face, Fin (S.sides f)))
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  have _ : Finite (S.vertexLink v).V :=
    inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = v})
  have _ : Fintype (S.vertexLink v).V := Fintype.ofFinite _
  have _ : Fintype (S.vertexLink v).E := Fintype.ofFinite _
  let Cv := {c : S.Corner // S.cornerVertex c = v}
  have _ : Fintype Cv := Fintype.ofFinite Cv
  let outGerm : Cv → (S.vertexLink v).V := fun c ↦
    cond (σ c.val.1) ⟨S.outgoing c.val, (S.src_outgoing c.val).trans c.property⟩
      ⟨S.graph.rev (S.incoming c.val), by rw [S.graph.src_rev, S.tgt_incoming, c.property]⟩
  let Nout : (S.vertexLink v).V → ℕ := fun d ↦
    (Finset.univ.filter fun c : Cv ↦ outGerm c = d).card
  have hsum_Nout : ∑ d : (S.vertexLink v).V, Nout d = Fintype.card Cv := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := outGerm) (s := Finset.univ)
      (t := (Finset.univ : Finset (S.vertexLink v).V)) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Nout, Finset.card_univ] using h1.symm
  have hcard_Cv : Fintype.card Cv = Fintype.card (S.vertexLink v).V := by
    have hE1 : Fintype.card (S.vertexLink v).E = 2 * Fintype.card Cv := by
      have heqv : (S.vertexLink v).E ≃ Cv × Bool := Equiv.refl _
      rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_bool, mul_comm]
    have hE2 : Fintype.card (S.vertexLink v).E = 2 * Fintype.card (S.vertexLink v).V := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := (S.vertexLink v).src) (s := (Finset.univ : Finset (S.vertexLink v).E))
        (t := (Finset.univ : Finset (S.vertexLink v).V)) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hfib; rw [hfib]
      have hdeg2 : ∀ d : (S.vertexLink v).V,
          (Finset.univ.filter fun e : (S.vertexLink v).E ↦
            (S.vertexLink v).src e = d).card = 2 := by
        intro d
        have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp hS d.val
        rw [S.linkDegree_def] at hdeg; rcases d with ⟨e, he⟩; subst he
        rw [← hdeg, Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Subtype.ext_iff
      simp [hdeg2, mul_comm]
    omega
  have hNout_eq_oriented : ∀ d : (S.vertexLink v).V,
      Nout d = (Finset.univ.filter fun c : S.Corner ↦
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val ∧
        S.orientedSide σ c = d.val).card := by
    intro d
    let eqv := linkDartToCorner S hS v d
    have _ : Fintype {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} := Fintype.ofFinite _
    have hbij1 : Nout d =
        (Finset.univ.filter fun x : {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} ↦
          S.orientedSide σ (eqv x).val = d.val).card := by
      let f_map : (c : Cv) → c ∈ (Finset.univ.filter fun c : Cv ↦ outGerm c = d) →
          {x : (S.vertexLink v).E // (S.vertexLink v).src x = d} := fun c hc ↦
        ⟨(c, σ c.val.1), by
          have hmem := (Finset.mem_filter.mp hc).2
          dsimp only [outGerm] at hmem
          cases hσ : σ c.val.1
          · rw [hσ] at hmem
            exact Subtype.ext ((S.vertexLink_src_false c).trans (congrArg Subtype.val hmem))
          · rw [hσ] at hmem
            exact Subtype.ext ((S.vertexLink_src_true c).trans (congrArg Subtype.val hmem))⟩
      refine Finset.card_bij f_map
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hmem := (Finset.mem_filter.mp hc).2
          dsimp only [outGerm] at hmem
          cases hσ : σ c.val.1
          · rw [hσ] at hmem
            have hx : (S.vertexLink v).src (c, false) = d :=
              Subtype.ext ((S.vertexLink_src_false c).trans (congrArg Subtype.val hmem))
            have hsub : f_map c hc = ⟨(c, false), hx⟩ := Subtype.ext (Prod.ext rfl hσ)
            rw [hsub]; change S.orientedSide σ
                (linkDartToCorner S hS v d ⟨(c, false), hx⟩).val = d.val
            rw [linkDartToCorner_false,
              S.orientedSide_of_eq_false (by rw [S.prevCorner_fst]; exact hσ),
              ← S.incoming_eq_outgoing_prevCorner]
            exact congrArg Subtype.val hmem
          · rw [hσ] at hmem
            have hx : (S.vertexLink v).src (c, true) = d :=
              Subtype.ext ((S.vertexLink_src_true c).trans (congrArg Subtype.val hmem))
            have hsub : f_map c hc = ⟨(c, true), hx⟩ := Subtype.ext (Prod.ext rfl hσ)
            rw [hsub]; change S.orientedSide σ (linkDartToCorner S hS v d ⟨(c, true), hx⟩).val =
                d.val
            rw [linkDartToCorner_true, S.orientedSide_of_eq_true hσ]
            exact congrArg Subtype.val hmem⟩)
        (fun _ _ _ _ h ↦ congrArg (fun z : (S.vertexLink v).E ↦ z.1) (congrArg Subtype.val h))
        (fun ⟨⟨c, b⟩, hx⟩ hmem ↦ by
          have hor := (Finset.mem_filter.mp hmem).2
          have hb_eq : b = σ c.val.1 := by
            cases b <;> cases hσ : σ c.val.1
            · rfl
            · exfalso
              rw [show eqv ⟨(c, false), hx⟩ = linkDartToCorner S hS v d ⟨(c, false), hx⟩ from rfl,
                linkDartToCorner_false,
                S.orientedSide_of_eq_true (by rw [S.prevCorner_fst]; exact hσ),
                ← S.incoming_eq_outgoing_prevCorner] at hor
              have hsrc : S.graph.rev (S.incoming c.val) = d.val :=
                (S.vertexLink_src_false c).symm.trans (congrArg Subtype.val hx)
              exact S.graph.rev_ne (S.incoming c.val) (hsrc.trans hor.symm)
            · exfalso
              rw [show eqv ⟨(c, true), hx⟩ = linkDartToCorner S hS v d ⟨(c, true), hx⟩ from rfl,
                linkDartToCorner_true, S.orientedSide_of_eq_false hσ] at hor
              have hsrc : S.outgoing c.val = d.val :=
                (S.vertexLink_src_true c).symm.trans (congrArg Subtype.val hx)
              exact S.graph.rev_ne (S.outgoing c.val) (hor.trans hsrc.symm)
            · rfl
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Subtype.ext (Prod.ext rfl hb_eq.symm)⟩
          dsimp only [outGerm]
          cases hσ : σ c.val.1
          · rw [hσ] at hb_eq; subst hb_eq; dsimp only [cond]
            exact Subtype.ext ((S.vertexLink_src_false c).symm.trans (congrArg Subtype.val hx))
          · rw [hσ] at hb_eq; subst hb_eq; dsimp only [cond]
            exact Subtype.ext ((S.vertexLink_src_true c).symm.trans (congrArg Subtype.val hx)))
    rw [hbij1]
    refine Finset.card_bij (fun x _ ↦ (eqv x).val)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv x).property,
          (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ eqv.injective (Subtype.ext h))
      (fun c hc ↦ ?_)
    obtain ⟨hcG, hcO⟩ := (Finset.mem_filter.mp hc).2
    refine ⟨eqv.symm ⟨c, hcG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [eqv.apply_symm_apply]; exact hcO
    · exact congrArg Subtype.val (eqv.apply_symm_apply ⟨c, hcG⟩)
  have hNout_other : ∀ d : (S.vertexLink v).V, d ≠ d₀ → Nout d = 1 := by
    intro d hd
    rw [hNout_eq_oriented d]
    obtain ⟨c₁, hc₁⟩ := S.exists_outgoing_eq d.val
    obtain ⟨c₂, ⟨hne, hgeom⟩, huniq⟩ := existsUnique_partner_corner S hS c₁
    have hc₁_g : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge d.val := by
      rcases hc₁ with h | h
      · rw [h]
      · rw [h, S.graph.toGeomEdge_rev]
    have hc₂_g : S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge d.val := hgeom.trans hc₁_g
    have hopp := hother d hd c₁ c₂ hne.symm hc₁_g hc₂_g
    have hor1 : S.orientedSide σ c₁ = d.val ∨ S.orientedSide σ c₁ = S.graph.rev d.val := by
      rcases hc₁ with h | h
      · cases hσ : σ c₁.1
        · exact .inr (by rw [S.orientedSide_of_eq_false hσ, h])
        · exact .inl (by rw [S.orientedSide_of_eq_true hσ, h])
      · cases hσ : σ c₁.1
        · exact .inl (by rw [S.orientedSide_of_eq_false hσ, h, S.graph.rev_rev])
        · exact .inr (by rw [S.orientedSide_of_eq_true hσ, h])
    have hall : ∀ c : S.Corner,
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val → c = c₁ ∨ c = c₂ := by
      intro c hc; by_cases hcc : c = c₁
      · exact .inl hcc
      · exact .inr (huniq c ⟨hcc, hc.trans hc₁_g.symm⟩)
    rcases hor1 with h1 | h1
    · have hfilt : (Finset.univ.filter fun c : S.Corner ↦
          S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val ∧
          S.orientedSide σ c = d.val) = {c₁} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hcG, hcO⟩ ↦ (hall c hcG).resolve_right fun hc2 ↦ ?_,
          fun hc1 ↦ hc1 ▸ ⟨hc₁_g, h1⟩⟩
        rw [hc2, hopp, h1] at hcO; exact S.graph.rev_ne d.val hcO
      rw [hfilt, Finset.card_singleton]
    · have h2 : S.orientedSide σ c₂ = d.val := by rw [hopp, h1, S.graph.rev_rev]
      have hfilt : (Finset.univ.filter fun c : S.Corner ↦
          S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d.val ∧
          S.orientedSide σ c = d.val) = {c₂} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hcG, hcO⟩ ↦ (hall c hcG).resolve_left fun hc1 ↦ ?_,
          fun hc2 ↦ hc2 ▸ ⟨hc₂_g, h2⟩⟩
        rw [hc1] at hcO; exact S.graph.rev_ne d.val (h1.symm.trans hcO)
      rw [hfilt, Finset.card_singleton]
  have hNout_d0 : Nout d₀ = 1 := by
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (S.vertexLink v).V))
      (f := Nout) (Finset.mem_univ d₀)
    have herase : ∑ d ∈ Finset.univ.erase d₀, Nout d = Fintype.card (S.vertexLink v).V - 1 := by
      calc ∑ d ∈ Finset.univ.erase d₀, Nout d
          = ∑ _d ∈ Finset.univ.erase d₀, 1 :=
            Finset.sum_congr rfl fun d hd ↦ hNout_other d (Finset.mem_erase.mp hd).1
        _ = (Finset.univ.erase d₀).card := by simp
        _ = Fintype.card (S.vertexLink v).V - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ d₀), Finset.card_univ]
    have hpos : 0 < Fintype.card (S.vertexLink v).V := Fintype.card_pos_iff.mpr ⟨d₀⟩
    omega
  intro c₁ c₂ hne h1 h2
  rw [hNout_eq_oriented d₀] at hNout_d0
  have hor_or : ∀ c : S.Corner,
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val →
      S.orientedSide σ c = d₀.val ∨ S.orientedSide σ c = S.graph.rev d₀.val := by
    intro c hc
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hc.symm with h | h
    · cases hσ : σ c.1
      · exact .inr (by rw [S.orientedSide_of_eq_false hσ, h])
      · exact .inl (by rw [S.orientedSide_of_eq_true hσ, h])
    · cases hσ : σ c.1
      · exact .inl (by rw [S.orientedSide_of_eq_false hσ, h, S.graph.rev_rev])
      · exact .inr (by rw [S.orientedSide_of_eq_true hσ, h])
  rcases hor_or c₁ h1 with ho1 | ho1 <;> rcases hor_or c₂ h2 with ho2 | ho2
  · exfalso
    have hsub : ({c₁, c₂} : Finset S.Corner) ⊆ Finset.univ.filter fun c : S.Corner ↦
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val ∧
        S.orientedSide σ c = d₀.val := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ho1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ho2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, hNout_d0] at hle; omega
  · rw [ho1, ho2]
  · rw [ho1, ho2, S.graph.rev_rev]
  · exfalso
    obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c : S.Corner ↦
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge d₀.val ∧
      S.orientedSide σ c = d₀.val).card)
    obtain ⟨hc₃G, hc₃O⟩ := (Finset.mem_filter.mp hc₃).2
    have h3ne1 : c₃ ≠ c₁ := fun h ↦ S.graph.rev_ne d₀.val ((h ▸ ho1).symm.trans hc₃O)
    have h3ne2 : c₃ ≠ c₂ := fun h ↦ S.graph.rev_ne d₀.val ((h ▸ ho2).symm.trans hc₃O)
    obtain ⟨c', -, huniq⟩ := existsUnique_partner_corner S hS c₁
    have h2' := huniq c₂ ⟨hne.symm, h2.trans h1.symm⟩
    have h3' := huniq c₃ ⟨h3ne1, hc₃G.trans h1.symm⟩
    exact h3ne2 (h3'.trans h2'.symm)

private def walkXor {α : Type*} {G : SimpleGraph α} (w : ∀ ⦃a b : α⦄, G.Adj a b → Bool) :
    ∀ {a b : α}, G.Walk a b → Bool
  | _, _, .nil => false
  | _, _, .cons h q => xor (w h) (walkXor w q)

private lemma walkXor_append {α : Type*} {G : SimpleGraph α} (w : ∀ ⦃a b : α⦄, G.Adj a b → Bool)
    {a b c : α} (p : G.Walk a b) (q : G.Walk b c) :
    walkXor w (p.append q) = xor (walkXor w p) (walkXor w q) := by
  induction p with
  | nil => simp [walkXor]
  | cons h p ih => simp [walkXor, ih]

/-- On any tree (acyclic connected simple graph) with a symmetric `Bool`-weight on edges, there
exists a `Bool`-coloring of vertices realizing the weight as `xor` on every edge. -/
private lemma exists_xor_coloring_of_tree {α : Type*} {G : SimpleGraph α}
    (hacyc : G.IsAcyclic) (hconn : G.Connected)
    (w : ∀ ⦃a b : α⦄, G.Adj a b → Bool) (wsym : ∀ ⦃a b : α⦄ (h : G.Adj a b), w h = w h.symm) :
    ∃ σ : α → Bool, ∀ ⦃a b : α⦄ (h : G.Adj a b), xor (σ a) (σ b) = w h := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  have hex : ∀ a : α, ∃ p : G.Walk r a, p.IsPath := fun a ↦
    let ⟨q⟩ := hconn r a; ⟨q.toPath, q.toPath.property⟩
  have huniq : ∀ {u v : α} {p q : G.Walk u v}, p.IsPath → q.IsPath → p = q := fun hp hq ↦
    congrArg Subtype.val ((hacyc.subsingleton_path _ _).elim ⟨_, hp⟩ ⟨_, hq⟩)
  refine ⟨fun a ↦ walkXor w (hex a).choose, fun {a b} hab ↦ ?_⟩
  let pa := (hex a).choose; have hpa : pa.IsPath := (hex a).choose_spec
  let pb := (hex b).choose; have hpb : pb.IsPath := (hex b).choose_spec
  by_cases hb : b ∈ pa.support
  · have hpb_eq : pb = pa.takeUntil b hb := huniq hpb (hpa.takeUntil hb)
    have ha_not : a ∉ pb.support := by
      rw [hpb_eq]
      intro ha
      have hdrop := pa.take_spec hb
      have hnodup : pa.support.Nodup := hpa.support_nodup
      rw [← hdrop, SimpleGraph.Walk.support_append] at hnodup
      cases hd : pa.dropUntil b hb with
      | nil => exact hab.ne.symm rfl
      | cons h' q =>
        rw [hd] at hnodup
        have ha_tail : a ∈ (SimpleGraph.Walk.cons h' q).support.tail := by
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact q.end_mem_support
        exact (List.nodup_append.mp hnodup).2.2 a ha a ha_tail rfl
    have hpa_eq : pa = pb.concat hab.symm := huniq hpa (hpb.concat ha_not hab.symm)
    change xor (walkXor w pa) (walkXor w pb) = w hab
    rw [hpa_eq, SimpleGraph.Walk.concat_eq_append, walkXor_append]
    change xor (xor (walkXor w pb) (xor (w hab.symm) false)) (walkXor w pb) = w hab
    rw [← wsym hab]
    cases walkXor w pb <;> cases w hab <;> rfl
  · have hpb_eq : pb = pa.concat hab := huniq hpb (hpa.concat hb hab)
    change xor (walkXor w pa) (walkXor w pb) = w hab
    rw [hpb_eq, SimpleGraph.Walk.concat_eq_append, walkXor_append]
    change xor (walkXor w pa) (xor (walkXor w pa) (xor (w hab) false)) = w hab
    cases walkXor w pa <;> cases w hab <;> rfl

/-- **Sphere orientability**: every closed polygonal surface model of Euler characteristic `2`
is orientable. -/
theorem isOrientable_of_eulerChar_eq_two (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    (hχ : S.eulerChar = 2) : S.IsOrientable := by
  classical
  let s : S.graph.GeomEdge → S.graph.E := Function.surjInv S.graph.toGeomEdge_surjective
  have hs : ∀ x : S.graph.GeomEdge, S.graph.toGeomEdge (s x) = x :=
    Function.surjInv_eq S.graph.toGeomEdge_surjective
  let O : Set S.graph.E := Set.range s
  obtain ⟨F, hF⟩ := S.graph.exists_spanningForest O
  have hO_conn : (S.graph.supportGraph O).Connected := by
    obtain ⟨⟨v₀⟩, hpre⟩ := S.graph.connected_iff.mp S.connected
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨v₀⟩⟩
    obtain ⟨p⟩ := S.graph.preconnected_iff.mp hpre a b
    induction p with
    | nil => rfl
    | @cons x y p d ih =>
      refine ih.trans ?_
      by_cases hxy : x = y
      · subst hxy; rfl
      · apply SimpleGraph.Adj.reachable; rw [SerreGraph.supportGraph_adj]; refine ⟨hxy, ?_⟩
        rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp (hs (S.graph.toGeomEdge d.val)) with hd | hd
        · exact .inl ⟨s (S.graph.toGeomEdge d.val), ⟨_, rfl⟩,
            by rw [← hd, d.property.1], by rw [← hd, d.property.2]⟩
        · exact .inr ⟨s (S.graph.toGeomEdge d.val), ⟨_, rfl⟩,
            by rw [← S.graph.tgt_rev, hd.symm, d.property.2], by rw [← S.graph.src_rev, hd.symm,
                d.property.1]⟩
  have hcomp_one : Nat.card (S.graph.supportGraph O).ConnectedComponent = 1 := by
    have _ := hO_conn.nonempty
    have _ : Subsingleton (S.graph.supportGraph O).ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun v₁ ↦ c₂.ind fun v₂ ↦
        SimpleGraph.ConnectedComponent.sound (hO_conn.preconnected v₁ v₂)⟩
    exact Nat.card_unique
  have hF_card : Nat.card F + 1 = Nat.card S.graph.V := by
    have h := hF.card_add_card_connectedComponent; rwa [hcomp_one] at h
  let T_geom : Set S.graph.GeomEdge := S.graph.toGeomEdge '' F
  have htoG_inj : Set.InjOn S.graph.toGeomEdge F := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, rfl⟩ := hF.subset he₁; obtain ⟨x₂, rfl⟩ := hF.subset he₂
    rw [hs, hs] at heq; rw [heq]
  have hT_card : T_geom.ncard = Nat.card F := by
    have hbij : Set.BijOn S.graph.toGeomEdge F T_geom :=
      ⟨Set.mapsTo_image _ _, htoG_inj, Set.surjOn_image _ _⟩
    rw [← hbij.ncard_eq, Nat.card_coe_set_eq]
  have hF_nonempty : Nonempty S.Face := by
    obtain ⟨e⟩ := (inferInstance : Nonempty S.graph.E)
    obtain ⟨c, -⟩ := S.exists_outgoing_eq e; exact ⟨c.1⟩
  have hT_compl : T_geomᶜ.ncard + 1 = Nat.card S.Face := by
    have hsum_T : T_geom.ncard + T_geomᶜ.ncard = Nat.card S.graph.GeomEdge :=
      Set.ncard_add_ncard_compl T_geom
    rw [S.eulerChar_def] at hχ; omega
  have hdual_pre : (dualOn S T_geomᶜ).Preconnected := dualOn_compl_preconnected S hS hF
  obtain ⟨DT, hDT_le, hDT_acyc, hDT_reach⟩ :=
    (dualOn S T_geomᶜ).exists_isAcyclic_reachable_eq_le
  have hDT_comp : Nat.card DT.ConnectedComponent = 1 := by
    rw [Nat.card_congr (DT.connectedComponentEquivOfReachableEq hDT_reach)]
    have _ : Subsingleton (dualOn S T_geomᶜ).ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun f₁ ↦ c₂.ind fun f₂ ↦
        SimpleGraph.ConnectedComponent.sound (hdual_pre f₁ f₂)⟩
    have _ : Nonempty (dualOn S T_geomᶜ).ConnectedComponent :=
      ⟨(dualOn S T_geomᶜ).connectedComponentMk (Classical.choice hF_nonempty)⟩
    exact Nat.card_unique
  have hDT_edges : DT.edgeSet.ncard + 1 = Nat.card S.Face := by
    have h := hDT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hDT_comp] at h
  have hex_ge : ∀ e : DT.edgeSet, ∃ x : (T_geomᶜ : Set S.graph.GeomEdge), ∃ c₁ c₂ : S.Corner,
      s(c₁.1, c₂.1) = e.val ∧
      S.graph.toGeomEdge (S.outgoing c₁) = x.val ∧ S.graph.toGeomEdge (S.outgoing c₂) = x.val := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ f₁ f₂ =>
      obtain ⟨_, c₁, c₂, h1, h2, heq, hmem⟩ := hDT_le (DT.mem_edgeSet.mp he)
      exact ⟨⟨S.graph.toGeomEdge (S.outgoing c₁), hmem⟩, c₁, c₂, by rw [h1, h2], rfl, heq.symm⟩
  let φ : DT.edgeSet → (T_geomᶜ : Set S.graph.GeomEdge) := fun e ↦ (hex_ge e).choose
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ hEq
    obtain ⟨c₁, c₂, hs1, hg1, hg2⟩ := (hex_ge e₁).choose_spec
    obtain ⟨d₁, d₂, hs2, hd1, hd2⟩ := (hex_ge e₂).choose_spec
    have hd1' : S.graph.toGeomEdge (S.outgoing d₁) = S.graph.toGeomEdge (S.outgoing c₁) :=
      hd1.trans ((congrArg Subtype.val hEq.symm).trans hg1.symm)
    have hd2' : S.graph.toGeomEdge (S.outgoing d₂) = S.graph.toGeomEdge (S.outgoing c₁) :=
      hd2.trans ((congrArg Subtype.val hEq.symm).trans hg1.symm)
    have hc12_ne : c₁ ≠ c₂ := fun h ↦
      DT.loopless.irrefl c₁.1 (DT.mem_edgeSet.mp (by rw [← h] at hs1; exact hs1 ▸ e₁.property))
    have hd12_ne : d₁ ≠ d₂ := fun h ↦
      DT.loopless.irrefl d₁.1 (DT.mem_edgeSet.mp (by rw [← h] at hs2; exact hs2 ▸ e₂.property))
    obtain ⟨c', -, huniq⟩ := existsUnique_partner_corner S hS c₁
    have hc2_eq : c₂ = c' := huniq c₂ ⟨hc12_ne.symm, hg2.trans hg1.symm⟩
    have hmem1 : d₁ = c₁ ∨ d₁ = c₂ := by
      by_cases h : d₁ = c₁
      · exact .inl h
      · exact .inr ((huniq d₁ ⟨h, hd1'⟩).trans hc2_eq.symm)
    have hmem2 : d₂ = c₁ ∨ d₂ = c₂ := by
      by_cases h : d₂ = c₁
      · exact .inl h
      · exact .inr ((huniq d₂ ⟨h, hd2'⟩).trans hc2_eq.symm)
    apply Subtype.ext; rw [← hs1, ← hs2]
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · exact (hd12_ne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hd12_ne rfl).elim
  have _ : Fintype DT.edgeSet := Fintype.ofFinite _
  have _ : Fintype (T_geomᶜ : Set S.graph.GeomEdge) := Fintype.ofFinite _
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq]; omega⟩
  let edgeFlipOf : DT.edgeSet → Bool := fun e ↦
    let c₁ := (hex_ge e).choose_spec.choose
    let c₂ := (hex_ge e).choose_spec.choose_spec.choose
    decide (S.outgoing c₁ = S.outgoing c₂)
  let edgeFlip : ∀ ⦃a b : S.Face⦄, DT.Adj a b → Bool := fun {a b} hab ↦
    edgeFlipOf ⟨s(a, b), hab⟩
  have hDT_conn : DT.Connected :=
    (SimpleGraph.connected_iff DT).mpr ⟨fun a b ↦ hDT_reach.symm ▸ hdual_pre a b, hF_nonempty⟩
  obtain ⟨σ, hσ_adj⟩ := exists_xor_coloring_of_tree hDT_acyc hDT_conn edgeFlip
    (fun {a b} hab ↦ congrArg edgeFlipOf (Subtype.ext Sym2.eq_swap))
  have hσ_compl : ∀ c₁ c₂ : S.Corner, c₁ ≠ c₂ →
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
      S.graph.toGeomEdge (S.outgoing c₁) ∈ T_geomᶜ →
      S.orientedSide σ c₂ = S.graph.rev (S.orientedSide σ c₁) := by
    intro c₁ c₂ hne hgeom hmem
    obtain ⟨⟨e, he⟩, hφe⟩ := hφ_bij.2 ⟨S.graph.toGeomEdge (S.outgoing c₁), hmem⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : DT.Adj a b := DT.mem_edgeSet.mp he
      have hxor := hσ_adj hab
      let d₁ := (hex_ge ⟨s(a, b), he⟩).choose_spec.choose
      let d₂ := (hex_ge ⟨s(a, b), he⟩).choose_spec.choose_spec.choose
      have hspec : s(d₁.1, d₂.1) = s(a, b) ∧
          S.graph.toGeomEdge (S.outgoing d₁) = (φ ⟨s(a, b), he⟩).val ∧
          S.graph.toGeomEdge (S.outgoing d₂) = (φ ⟨s(a, b), he⟩).val :=
        (hex_ge ⟨s(a, b), he⟩).choose_spec.choose_spec.choose_spec
      obtain ⟨hs, hg1, hg2⟩ := hspec
      have hφ_val : (φ ⟨s(a, b), he⟩).val = S.graph.toGeomEdge (S.outgoing c₁) :=
        congrArg Subtype.val hφe
      have hd1_g : S.graph.toGeomEdge (S.outgoing d₁) = S.graph.toGeomEdge (S.outgoing c₁) :=
        hg1.trans hφ_val
      have hd2_g : S.graph.toGeomEdge (S.outgoing d₂) = S.graph.toGeomEdge (S.outgoing c₁) :=
        hg2.trans hφ_val
      have hd12_ne : d₁ ≠ d₂ := fun h ↦
        DT.loopless.irrefl d₁.1 (DT.mem_edgeSet.mp (by rw [← h] at hs; exact hs ▸ he))
      obtain ⟨c', -, huniq⟩ := existsUnique_partner_corner S hS c₁
      have hc2_eq : c₂ = c' := huniq c₂ ⟨hne.symm, hgeom.symm⟩
      have hd1_or : d₁ = c₁ ∨ d₁ = c₂ := by
        by_cases h : d₁ = c₁
        · exact .inl h
        · exact .inr ((huniq d₁ ⟨h, hd1_g⟩).trans hc2_eq.symm)
      have hd2_or : d₂ = c₁ ∨ d₂ = c₂ := by
        by_cases h : d₂ = c₁
        · exact .inl h
        · exact .inr ((huniq d₂ ⟨h, hd2_g⟩).trans hc2_eq.symm)
      have hflip_eq : edgeFlip hab = decide (S.outgoing c₁ = S.outgoing c₂) := by
        change decide (S.outgoing d₁ = S.outgoing d₂) = decide (S.outgoing c₁ = S.outgoing c₂)
        rcases hd1_or with h1 | h1 <;> rcases hd2_or with h2 | h2
        · exact (hd12_ne (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; simp [eq_comm]
        · exact (hd12_ne (h1.trans h2.symm)).elim
      have hfaces_eq : xor (σ c₁.1) (σ c₂.1) = decide (S.outgoing c₁ = S.outgoing c₂) := by
        have hs_c : s(c₁.1, c₂.1) = s(a, b) := by
          rcases hd1_or with h1 | h1 <;> rcases hd2_or with h2 | h2
          · exact (hd12_ne (h1.trans h2.symm)).elim
          · rwa [h1, h2] at hs
          · rw [h1, h2] at hs; exact Sym2.eq_swap.trans hs
          · exact (hd12_ne (h1.trans h2.symm)).elim
        rcases Sym2.eq_iff.mp hs_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxor.trans hflip_eq
        · rw [Bool.xor_comm]; exact hxor.trans hflip_eq
      rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with hout | hout
      · have htrue : xor (σ c₁.1) (σ c₂.1) = true := by
          rw [hfaces_eq, decide_eq_true_eq]; exact hout.symm
        cases h1 : σ c₁.1 <;> cases h2 : σ c₂.1
        · rw [h1, h2] at htrue; exact Bool.noConfusion htrue
        · rw [S.orientedSide_of_eq_true h2, S.orientedSide_of_eq_false h1, hout, S.graph.rev_rev]
        · rw [S.orientedSide_of_eq_false h2, S.orientedSide_of_eq_true h1, hout]
        · rw [h1, h2] at htrue; exact Bool.noConfusion htrue
      · have hfalse : xor (σ c₁.1) (σ c₂.1) = false := by
          rw [hfaces_eq, decide_eq_false_iff_not]
          exact fun h ↦ S.graph.rev_ne _ (hout.symm.trans h.symm)
        cases h1 : σ c₁.1 <;> cases h2 : σ c₂.1
        · rw [S.orientedSide_of_eq_false h2, S.orientedSide_of_eq_false h1, hout, S.graph.rev_rev]
        · rw [h1, h2] at hfalse; exact Bool.noConfusion hfalse
        · rw [h1, h2] at hfalse; exact Bool.noConfusion hfalse
        · rw [S.orientedSide_of_eq_true h2, S.orientedSide_of_eq_true h1, hout]
  refine S.isOrientable_iff.mpr ⟨σ, ?_⟩
  by_contra hbad_ex; push Not at hbad_ex
  let PBad : S.graph.GeomEdge → Prop := fun x ↦
    ∃ c₁ c₂ : S.Corner, c₁ ≠ c₂ ∧
      S.graph.toGeomEdge (S.outgoing c₁) = x ∧
      S.graph.toGeomEdge (S.outgoing c₂) = x ∧
      S.orientedSide σ c₂ ≠ S.graph.rev (S.orientedSide σ c₁)
  have hPBad_sub : ∀ x, PBad x → x ∈ T_geom := by
    rintro x ⟨c₁, c₂, hne, h1, h2, hnot⟩
    by_contra hnotT; exact hnot (hσ_compl c₁ c₂ hne (h1.trans h2.symm) (h1.symm ▸ hnotT))
  have hPBad_ne : ∃ x, PBad x := by
    obtain ⟨c₁, c₂, hne, hgeom, hnot⟩ := hbad_ex
    exact ⟨S.graph.toGeomEdge (S.outgoing c₁), c₁, c₂, hne, rfl, hgeom.symm, hnot⟩
  obtain ⟨v, d₀, ⟨c₁, c₂, hne, h1, h2, hnot⟩, huniq⟩ :=
    exists_unique_leaf_germ_of_forest S hF PBad hPBad_sub hPBad_ne
  exact hnot (consistent_at_leaf_of_forall_ne S hS σ v d₀
    (fun d hd c₁' c₂' hne' h1' h2' ↦ by
      by_contra hnot'; exact hd (huniq d ⟨c₁', c₂', hne', h1', h2', hnot'⟩))
    c₁ c₂ hne h1 h2)

/-- Every closed non-orientable polygonal surface model has genus at least `1`. -/
theorem one_le_genus_of_not_isOrientable {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hno : ¬ S.IsOrientable) : 1 ≤ S.genus := by
  have hle := S.eulerChar_le_two hS
  have hne : S.eulerChar ≠ 2 := fun h ↦ hno (isOrientable_of_eulerChar_eq_two S hS h)
  have hgen := genus_of_not_isOrientable hS hno
  omega

end SphereOrientability

end TauCeti.SurfaceModel

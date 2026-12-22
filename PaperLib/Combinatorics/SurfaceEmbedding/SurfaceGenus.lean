/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Surface.PolygonalModel
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Forest
public import TauCeti.Combinatorics.PolygonalComplex.Examples

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Euler Bound, Orientable Parity, and Combinatorial Genus of Closed Surface Models

This module proves the global combinatorial Euler bound and orientable parity theorem for closed
polygonal surface models (`TauCeti.SurfaceModel`) and defines their combinatorial genus:

1. **Euler bound (`eulerChar_le_two`)**: every closed polygonal surface model `S` satisfies
   `S.eulerChar ≤ 2`, proved combinatorially by pairing a spanning tree `F` of `S.graph` with a
   dual spanning tree on the complementary geometric edges (a disconnected dual complement would
   yield a nonempty acyclic edge cut `B ⊆ F` of even degree at every vertex, contradicting the
   existence of a leaf).
2. **Orientable parity (`IsOrientable.even_eulerChar`)**: every closed orientable polygonal
   surface model `S` satisfies `Even S.eulerChar`, proved via the corner permutations
   `edgePerm` (`|GeomEdge|` orbits), `facePerm` (`|Face|` orbits), and `edgePerm * facePerm`
   (`|V|` orbits) using `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`.
3. **Combinatorial genus (`genus`)**: `S.genus` equals `(2 - χ(S)) / 2` in the orientable case
   and `2 - χ(S)` in the nonorientable case, recovering `χ = 2 - 2g` and `χ = 2 - g` without
   truncation artifacts, evaluated on `sphere`, `torus`, and `projectivePlane`.

## Main declarations

* `TauCeti.SurfaceModel.isClosed_iff_forall_sideCount_eq_two`
* `TauCeti.SurfaceModel.eulerChar_le_two`
* `TauCeti.SurfaceModel.IsOrientable.even_eulerChar`
* `TauCeti.SurfaceModel.genus`, `TauCeti.SurfaceModel.genus_def`
* `TauCeti.SurfaceModel.two_mul_genus_of_isOrientable`,
  `TauCeti.SurfaceModel.genus_of_not_isOrientable`,
  `TauCeti.SurfaceModel.eulerChar_eq_two_sub_two_mul_genus`,
  `TauCeti.SurfaceModel.eulerChar_eq_two_sub_genus`
* `TauCeti.SurfaceModel.genus_sphere`, `TauCeti.SurfaceModel.genus_torus`,
  `TauCeti.SurfaceModel.genus_projectivePlane`
-/

public section

universe u v w

namespace TauCeti.SurfaceModel

open PolygonalComplex

section ClosedCharacterization

variable {S : SurfaceModel.{u, v, w}}

/-- A polygonal surface model is closed if and only if every geometric edge lies on two face
sides, i.e. `S.sideCount (S.graph.rev e) + S.sideCount e = 2` for every dart `e`. -/
theorem isClosed_iff_forall_sideCount_eq_two :
    S.IsClosed ↔ ∀ e : S.graph.E, S.sideCount (S.graph.rev e) + S.sideCount e = 2 :=
  isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two

end ClosedCharacterization

/-! ### Corner Partners and Dual Connectivity -/

section CornerPartner

variable (S : SurfaceModel.{u, v, w})

/-- In a closed surface model, every geometric edge has exactly two incident corners. -/
theorem card_corners_on_geomEdge (hS : S.IsClosed) (x : S.graph.GeomEdge) :
    Nat.card {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = x} = 2 := by
  obtain ⟨e, rfl⟩ := S.graph.toGeomEdge_surjective x
  let eqv : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge e} ≃
      {c : S.Corner // S.outgoing c = S.graph.rev e} ⊕ {c : S.Corner // S.outgoing c = e} :=
    { toFun := fun ⟨c, hc⟩ ↦ by
        classical
        exact if h : S.outgoing c = e then .inr ⟨c, h⟩
          else .inl ⟨c, (S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hc.symm).resolve_left h⟩
      invFun := fun s ↦ match s with
        | .inl ⟨c, hc⟩ => ⟨c, by rw [hc, S.graph.toGeomEdge_rev]⟩
        | .inr ⟨c, hc⟩ => ⟨c, by rw [hc]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by classical by_cases h : S.outgoing c = e <;> simp [h]
      right_inv := fun s ↦ by
        classical
        rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
        · have hne : S.outgoing c ≠ e := hc.symm ▸ S.graph.rev_ne e
          simp [hne]
        · simp [hc] }
  rw [Nat.card_congr eqv, Nat.card_sum, ← S.sideCount_def, ← S.sideCount_def]
  exact isClosed_iff_forall_sideCount_eq_two.mp hS e

/-- In a closed surface model, every corner `c` has a unique partner corner `c' ≠ c` on the same
geometric edge. -/
theorem existsUnique_partner_corner (hS : S.IsClosed) (c : S.Corner) :
    ∃! c' : S.Corner, c' ≠ c ∧
      S.graph.toGeomEdge (S.outgoing c') = S.graph.toGeomEdge (S.outgoing c) := by
  classical
  have _ : Finite S.Corner := inferInstanceAs (Finite (Σ f : S.Face, Fin (S.sides f)))
  let P := {d : S.Corner // S.graph.toGeomEdge (S.outgoing d) = S.graph.toGeomEdge (S.outgoing c)}
  have hcard : Nat.card P = 2 := card_corners_on_geomEdge S hS _
  have _ : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hcard
  let c0 : P := ⟨c, rfl⟩
  have hfilt : (Finset.univ.filter (· ≠ c0)).card = 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P)) (· = c0)
    have h2 : (Finset.univ.filter (· = c0)).card = 1 := by
      have : (Finset.univ.filter (· = c0)) = {c0} := by ext x; simp
      rw [this, Finset.card_singleton]
    have h3 : (Finset.univ.filter (fun x : P ↦ ¬ x = c0)) = Finset.univ.filter (· ≠ c0) := rfl
    rw [Finset.card_univ, hcard, h2, h3] at h1; omega
  obtain ⟨⟨c', hc'⟩, huniq⟩ := Finset.card_eq_one.mp hfilt
  have hc'mem : (⟨c', hc'⟩ : P) ∈ Finset.univ.filter (· ≠ c0) :=
    huniq ▸ Finset.mem_singleton_self _
  refine ⟨c', ⟨fun h ↦ (Finset.mem_filter.mp hc'mem).2 (Subtype.ext h), hc'⟩,
    fun d ⟨hdne, hd⟩ ↦ ?_⟩
  have hdmem : (⟨d, hd⟩ : P) ∈ Finset.univ.filter (· ≠ c0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hdne (congrArg Subtype.val h)⟩
  rw [huniq, Finset.mem_singleton] at hdmem
  exact congrArg Subtype.val hdmem

private noncomputable def edgePartner (hS : S.IsClosed) (c : S.Corner) : S.Corner :=
  (existsUnique_partner_corner S hS c).choose

private lemma edgePartner_ne (hS : S.IsClosed) (c : S.Corner) :
    edgePartner S hS c ≠ c :=
  (existsUnique_partner_corner S hS c).choose_spec.1.1

private lemma toGeomEdge_edgePartner (hS : S.IsClosed) (c : S.Corner) :
    S.graph.toGeomEdge (S.outgoing (edgePartner S hS c)) = S.graph.toGeomEdge (S.outgoing c) :=
  (existsUnique_partner_corner S hS c).choose_spec.1.2

private lemma edgePartner_eq_iff (hS : S.IsClosed) {c c' : S.Corner} :
    edgePartner S hS c = c' ↔
      c' ≠ c ∧ S.graph.toGeomEdge (S.outgoing c') = S.graph.toGeomEdge (S.outgoing c) :=
  ⟨fun h ↦ h ▸ ⟨edgePartner_ne S hS c, toGeomEdge_edgePartner S hS c⟩,
    fun h ↦ ((existsUnique_partner_corner S hS c).choose_spec.2 c' h).symm⟩

private lemma edgePartner_edgePartner (hS : S.IsClosed) (c : S.Corner) :
    edgePartner S hS (edgePartner S hS c) = c :=
  (edgePartner_eq_iff S hS).mpr
    ⟨(edgePartner_ne S hS c).symm, (toGeomEdge_edgePartner S hS c).symm⟩

private def dualGraph (U : Set S.graph.GeomEdge) : SimpleGraph S.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ (c₁ c₂ : S.Corner), c₁.1 = f₁ ∧ c₂.1 = f₂ ∧
    S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) ∧
    S.graph.toGeomEdge (S.outgoing c₁) ∈ U
  symm := ⟨fun _ _ ⟨hne, c₁, c₂, h1, h2, heq, hU⟩ ↦
    ⟨hne.symm, c₂, c₁, h2, h1, heq.symm, heq ▸ hU⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- At every vertex `v`, the germs whose geometric edge separates `A` from `Aᶜ` have even count. -/
private lemma even_ncard_crossing_germs_at_vertex (hS : S.IsClosed) (A : Set S.Face)
    (v : S.graph.V) :
    Even ({e : {e : S.graph.E // S.graph.src e = v} |
      ∃ c₁ c₂ : S.Corner, S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e.val ∧
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e.val ∧
        c₁.1 ∈ A ∧ c₂.1 ∉ A}).ncard := by
  classical
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  have _ : Fintype {c : S.Corner // S.cornerVertex c = v} := Fintype.ofFinite _
  have _ : Fintype (S.vertexLink v).E := Fintype.ofFinite _
  have _ : Finite (S.vertexLink v).V :=
    inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = v})
  have _ : Fintype (S.vertexLink v).V := Fintype.ofFinite _
  let isA : (S.vertexLink v).E → Prop := fun d ↦ d.1.val.1 ∈ A
  let countAt (e : (S.vertexLink v).V) : ℕ :=
    (Finset.univ.filter fun d : (S.vertexLink v).E ↦ (S.vertexLink v).src d = e ∧ isA d).card
  have htotal : ∑ e : (S.vertexLink v).V, countAt e =
      2 * (Finset.univ.filter fun c : {c : S.Corner // S.cornerVertex c = v} ↦
        c.val.1 ∈ A).card := by
    have hfib : (∑ e : (S.vertexLink v).V, countAt e) =
        (Finset.univ.filter fun d : (S.vertexLink v).E ↦ isA d).card := by
      simp only [countAt, Finset.card_eq_sum_ones]
      rw [← Finset.sum_fiberwise_of_maps_to (g := (S.vertexLink v).src)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.filter_filter]
      exact Finset.sum_congr (by ext d; simp [and_comm]) fun _ _ ↦ rfl
    rw [hfib]
    have hprod : (Finset.univ.filter fun d : (S.vertexLink v).E ↦ isA d).card =
        ((Finset.univ.filter fun c : {c : S.Corner // S.cornerVertex c = v} ↦ c.val.1 ∈ A) ×ˢ
          (Finset.univ : Finset Bool)).card :=
      Finset.card_bij (fun d _ ↦ d)
        (fun d hd ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ h)
        (fun d hd ↦ ⟨d, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hd).1).2⟩, rfl⟩)
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hcount_iff : ∀ e : (S.vertexLink v).V,
      (countAt e = 1) ↔
        (∃ c₁ c₂ : S.Corner, S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e.val ∧
          S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e.val ∧
          c₁.1 ∈ A ∧ c₂.1 ∉ A) := by
    intro e
    let P := {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge e.val}
    let Q := {d : (S.vertexLink v).E // (S.vertexLink v).src d = e}
    have hPcard : Nat.card P = 2 := card_corners_on_geomEdge S hS (S.graph.toGeomEdge e.val)
    let toC : Q → P := fun ⟨⟨⟨c, hc⟩, b⟩, hsrc⟩ ↦
      match b with
      | true => ⟨c, by
          rw [(S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)]⟩
      | false => ⟨S.prevCorner c, by
          have h := (S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, h]⟩
    have htoC_face : ∀ q : Q, (toC q).val.1 = q.val.1.val.1 := by
      rintro ⟨⟨⟨c, hc⟩, _ | _⟩, _⟩
      · exact S.prevCorner_fst c
      · rfl
    have htoC_inj : Function.Injective toC := by
      rintro ⟨⟨⟨c₁, hc₁⟩, b₁⟩, h₁⟩ ⟨⟨⟨c₂, hc₂⟩, b₂⟩, h₂⟩ heq
      have hval := congrArg Subtype.val heq
      cases b₁ <;> cases b₂
      · change S.prevCorner c₁ = S.prevCorner c₂ at hval
        have hc : c₁ = c₂ := by
          have := congrArg S.nextCorner hval
          rwa [S.nextCorner_prevCorner, S.nextCorner_prevCorner] at this
        subst hc; rfl
      · exfalso
        have h1' := (S.vertexLink_src_false ⟨c₁, hc₁⟩).symm.trans (congrArg Subtype.val h₁)
        have h2' := (S.vertexLink_src_true ⟨c₂, hc₂⟩).symm.trans (congrArg Subtype.val h₂)
        change S.prevCorner c₁ = c₂ at hval
        have h3 : S.incoming c₁ = S.outgoing c₂ := by
          rw [S.incoming_eq_outgoing_prevCorner, hval]
        have h4 : S.incoming c₁ = S.graph.rev e.val := by rw [← h1', S.graph.rev_rev]
        exact S.graph.rev_ne e.val (h4.symm.trans (h3.trans h2'))
      · exfalso
        have h1' := (S.vertexLink_src_true ⟨c₁, hc₁⟩).symm.trans (congrArg Subtype.val h₁)
        have h2' := (S.vertexLink_src_false ⟨c₂, hc₂⟩).symm.trans (congrArg Subtype.val h₂)
        change c₁ = S.prevCorner c₂ at hval
        have h3 : S.outgoing c₁ = S.incoming c₂ := by
          rw [S.incoming_eq_outgoing_prevCorner, ← hval]
        have h4 : S.incoming c₂ = S.graph.rev e.val := by rw [← h2', S.graph.rev_rev]
        exact S.graph.rev_ne e.val (h4.symm.trans (h3.symm.trans h1'))
      · change c₁ = c₂ at hval; subst hval; rfl
    have hQcard : Nat.card Q = 2 := by
      have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp hS e.val
      rw [S.linkDegree_def] at hdeg
      have heqQ : Q ≃ {d : (S.vertexLink (S.graph.src e.val)).E //
          ((S.vertexLink (S.graph.src e.val)).src d).val = e.val} := by
        cases e with | mk e he =>
        subst he
        exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, congrArg Subtype.val hd⟩, fun ⟨d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heqQ, hdeg]
    have _ : Fintype P := Fintype.ofFinite P
    have _ : Fintype Q := Fintype.ofFinite Q
    let eqvPQ : Q ≃ P := Equiv.ofBijective toC <|
      (Fintype.bijective_iff_injective_and_card toC).mpr ⟨htoC_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQcard, hPcard]⟩
    have hcountP : countAt e = (Finset.univ.filter fun c : P ↦ c.val.1 ∈ A).card := by
      have hQ1 : countAt e = (Finset.univ.filter fun q : Q ↦ isA q.val).card :=
        Finset.card_bij (fun d hd ↦ ⟨d, (Finset.mem_filter.mp hd).2.1⟩)
          (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.2⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun q hq ↦ ⟨q.val, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, q.property, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      rw [hQ1]
      refine Finset.card_bij (fun q _ ↦ eqvPQ q)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (toC q).val.1 ∈ A; rw [htoC_face q]; exact (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h ↦ eqvPQ.injective h)
        (fun p hp ↦ ⟨eqvPQ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hface := htoC_face (eqvPQ.symm p)
          change (eqvPQ (eqvPQ.symm p)).val.1 = _ at hface
          rw [eqvPQ.apply_symm_apply] at hface
          change ((eqvPQ.symm p).val.1.val.1) ∈ A
          rw [← hface]; exact (Finset.mem_filter.mp hp).2⟩, eqvPQ.apply_symm_apply p⟩)
    rw [hcountP]
    have hsumP := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (fun c : P ↦ c.val.1 ∈ A)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hPcard] at hsumP
    constructor
    · intro h1
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∈ A).card)
      obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∉ A).card)
      exact ⟨c₁.val, c₂.val, c₁.property, c₂.property,
        (Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2⟩
    · rintro ⟨c₁, c₂, h1, h2, hA1, hA2⟩
      have hpos1 : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∈ A).card :=
        Finset.card_pos.mpr ⟨⟨c₁, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩⟩
      have hpos2 : 0 < (Finset.univ.filter fun c : P ↦ c.val.1 ∉ A).card :=
        Finset.card_pos.mpr ⟨⟨c₂, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩⟩
      omega
  have hle2 : ∀ e : (S.vertexLink v).V, countAt e ≤ 2 := by
    intro e
    have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp hS e.val
    rw [S.linkDegree_def] at hdeg
    have hle : countAt e ≤ (Finset.univ.filter fun d : (S.vertexLink v).E ↦
        (S.vertexLink v).src d = e).card :=
      Finset.card_le_card fun d hd ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.1⟩
    have heq : (Finset.univ.filter fun d : (S.vertexLink v).E ↦ (S.vertexLink v).src d = e).card =
        Nat.card {d : (S.vertexLink (S.graph.src e.val)).E //
          ((S.vertexLink (S.graph.src e.val)).src d).val = e.val} := by
      cases e with | mk e he =>
      subst he
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext_iff
    omega
  have hmod : (Finset.univ.filter fun e : (S.vertexLink v).V ↦ countAt e = 1).card % 2 =
      (∑ e : (S.vertexLink v).V, countAt e) % 2 := by
    have h1 : (Finset.univ.filter fun e : (S.vertexLink v).V ↦ countAt e = 1).card =
        ∑ e : (S.vertexLink v).V, countAt e % 2 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have := hle2 e
      have : countAt e = 0 ∨ countAt e = 1 ∨ countAt e = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    rw [h1, Finset.sum_nat_mod]; simp [Finset.sum_nat_mod]
  have hncard : ({e : {e : S.graph.E // S.graph.src e = v} |
      ∃ c₁ c₂ : S.Corner, S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e.val ∧
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e.val ∧
        c₁.1 ∈ A ∧ c₂.1 ∉ A}).ncard =
      (Finset.univ.filter fun e : (S.vertexLink v).V ↦ countAt e = 1).card := by
    rw [Set.ncard_eq_toFinset_card (hs := Set.toFinite _)]
    exact Finset.card_bij (fun e _ ↦ e)
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hcount_iff e).mpr ((Set.Finite.mem_toFinset _).mp he)⟩)
      (fun _ _ _ _ h ↦ h)
      (fun e he ↦ ⟨e, (Set.Finite.mem_toFinset _).mpr
        ((hcount_iff e).mp (Finset.mem_filter.mp he).2), rfl⟩)
  rw [hncard, Nat.even_iff, hmod, htotal]; omega

private lemma dualGraph_univ_preconnected : (dualGraph S Set.univ).Preconnected := by
  have hsame_edge : ∀ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
      (dualGraph S Set.univ).Reachable c₁.1 c₂.1 := fun c₁ c₂ heq ↦ by
    by_cases hf : c₁.1 = c₂.1
    · rw [hf]
    · exact SimpleGraph.Adj.reachable ⟨hf, c₁, c₂, rfl, rfl, heq, trivial⟩
  have hlink_reach : ∀ (v : S.graph.V) (a b : (S.vertexLink v).V)
      (p : (S.vertexLink v).Path a b) (ca cb : S.Corner),
      S.graph.toGeomEdge (S.outgoing ca) = S.graph.toGeomEdge a.val →
      S.graph.toGeomEdge (S.outgoing cb) = S.graph.toGeomEdge b.val →
      (dualGraph S Set.univ).Reachable ca.1 cb.1 := by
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
        have hy : S.graph.toGeomEdge (S.outgoing (S.prevCorner c)) = S.graph.toGeomEdge y.val := by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, htgt']
        exact (ih ca c ha (by rw [hsrc'])).trans
          ((S.prevCorner_fst c).symm ▸ hsame_edge (S.prevCorner c) cb (hy.trans hb.symm))
  have hsame_src : ∀ (v : S.graph.V) (e₁ e₂ : S.graph.E),
      S.graph.src e₁ = v → S.graph.src e₂ = v →
      ∀ c₁ c₂ : S.Corner,
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e₁ →
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e₂ →
        (dualGraph S Set.univ).Reachable c₁.1 c₂.1 := by
    intro v e₁ e₂ h1 h2 c₁ c₂ hc₁ hc₂
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre ⟨e₁, h1⟩ ⟨e₂, h2⟩
    exact hlink_reach v ⟨e₁, h1⟩ ⟨e₂, h2⟩ p c₁ c₂ hc₁ hc₂
  have hgraph_path : ∀ {u v : S.graph.V} (p : S.graph.Path u v) (eu ev : S.graph.E)
      (cu cv : S.Corner), S.graph.src eu = u → S.graph.src ev = v →
      S.graph.toGeomEdge (S.outgoing cu) = S.graph.toGeomEdge eu →
      S.graph.toGeomEdge (S.outgoing cv) = S.graph.toGeomEdge ev →
      (dualGraph S Set.univ).Reachable cu.1 cv.1 := by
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

private lemma exists_degree_eq_one_of_isAcyclic {V : Type*} [Fintype V]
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
      have hx2 : 2 ≤ H.degree x := by
        have : 0 < H.degree x := hx; have := hno1 x; omega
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

end CornerPartner

/-! ### Euler Bound `S.eulerChar ≤ 2` -/

section EulerBound

/-- **Combinatorial Euler bound for closed polygonal surface models**: every closed surface model
satisfies `S.eulerChar ≤ 2`. -/
theorem eulerChar_le_two (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed) : S.eulerChar ≤ 2 := by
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
            by rw [← S.graph.tgt_rev, hd.symm, d.property.2],
            by rw [← S.graph.src_rev, hd.symm, d.property.1]⟩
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
  have hdual_pre : (dualGraph S T_geomᶜ).Preconnected := by
    by_contra hnot
    unfold SimpleGraph.Preconnected at hnot; push Not at hnot
    obtain ⟨f₀, f₁, hnotreach⟩ := hnot
    let A : Set S.Face := {f | (dualGraph S T_geomᶜ).Reachable f₀ f}
    have hf₀A : f₀ ∈ A := SimpleGraph.Reachable.refl f₀
    have hno_cross_compl : ∀ (c₁ c₂ : S.Corner),
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
        c₁.1 ∈ A → c₂.1 ∉ A → S.graph.toGeomEdge (S.outgoing c₁) ∈ T_geom := by
      intro c₁ c₂ heq h1 h2; by_contra hnotT
      exact h2 (h1.trans (SimpleGraph.Adj.reachable
        ⟨fun h ↦ h2 (h ▸ h1), c₁, c₂, rfl, rfl, heq, hnotT⟩))
    let B : Set S.graph.E := {e ∈ F | ∃ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e ∧
      S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e ∧ c₁.1 ∈ A ∧ c₂.1 ∉ A}
    have hB_ne : B.Nonempty := by
      obtain ⟨p⟩ := dualGraph_univ_preconnected S f₀ f₁
      have hex : ∀ {a b : S.Face} (q : (dualGraph S Set.univ).Walk a b),
          a ∈ A → b ∉ A → ∃ x y : S.Face, (dualGraph S Set.univ).Adj x y ∧ x ∈ A ∧ y ∉ A := by
        intro a b q; induction q with
        | nil => intro ha hna; exact absurd ha hna
        | @cons a m b hadj q ih =>
          intro ha hnb; by_cases hm : m ∈ A
          · exact ih hm hnb
          · exact ⟨a, m, hadj, ha, hm⟩
      obtain ⟨_, _, ⟨_, c₁, c₂, rfl, rfl, heq, _⟩, hxA, hynA⟩ := hex p hf₀A hnotreach
      obtain ⟨e, heF, heq_e⟩ := hno_cross_compl c₁ c₂ heq hxA hynA
      exact ⟨e, heF, c₁, c₂, heq_e.symm, heq.symm.trans heq_e.symm, hxA, hynA⟩
    let H : SimpleGraph S.graph.V := S.graph.supportGraph B
    have hH_le : H ≤ S.graph.supportGraph F := S.graph.supportGraph_mono fun _ h ↦ h.1
    have hH_acyc : H.IsAcyclic := fun v p hp ↦ hF.isAcyclic (p.mapLe hH_le) (hp.mapLe hH_le)
    have hH_ne : H.edgeSet.Nonempty := by
      obtain ⟨e, heB⟩ := hB_ne
      exact ⟨s(S.graph.src e, S.graph.tgt e), by
        rw [SimpleGraph.mem_edgeSet, SerreGraph.supportGraph_adj]
        exact ⟨hF.src_ne_tgt e heB.1, .inl ⟨e, heB, rfl, rfl⟩⟩⟩
    have _ : Fintype S.graph.V := Fintype.ofFinite S.graph.V
    have _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
    obtain ⟨v, hv1⟩ := exists_degree_eq_one_of_isAcyclic hH_acyc hH_ne
    have heven := even_ncard_crossing_germs_at_vertex S hS A v
    have hdeg_eq : H.degree v = ({e : {e : S.graph.E // S.graph.src e = v} |
        ∃ c₁ c₂ : S.Corner, S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e.val ∧
          S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e.val ∧
          c₁.1 ∈ A ∧ c₂.1 ∉ A}).ncard := by
      rw [SimpleGraph.degree, Set.ncard_eq_toFinset_card']
      symm
      refine Finset.card_bij (fun e _ ↦ S.graph.tgt e.val) ?_ ?_ ?_
      · intro e he
        obtain ⟨c₁, c₂, h1, h2, hA1, hA2⟩ := Set.mem_toFinset.mp he
        obtain ⟨d, hdF, hde⟩ := h1 ▸ hno_cross_compl c₁ c₂ (h1.trans h2.symm) hA1 hA2
        have hdB : d ∈ B := ⟨hdF, c₁, c₂, h1.trans hde.symm, h2.trans hde.symm, hA1, hA2⟩
        rw [SimpleGraph.mem_neighborFinset, SerreGraph.supportGraph_adj]
        rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hde.symm with h | h
        · have hsrc_d : S.graph.src d = v := (congrArg S.graph.src h).trans e.property
          have htgt_d : S.graph.tgt d = S.graph.tgt e.val := congrArg S.graph.tgt h
          exact ⟨fun hEq ↦ hF.src_ne_tgt d hdF (hsrc_d.trans (hEq.trans htgt_d.symm)),
            .inl ⟨d, hdB, hsrc_d, htgt_d⟩⟩
        · have hsrc_d : S.graph.src d = S.graph.tgt e.val := by rw [h, S.graph.src_rev]
          have htgt_d : S.graph.tgt d = v := by rw [h, S.graph.tgt_rev, e.property]
          exact ⟨fun hEq ↦ hF.src_ne_tgt d hdF (hsrc_d.trans (hEq.symm.trans htgt_d.symm)),
            .inr ⟨d, hdB, hsrc_d, htgt_d⟩⟩
      · intro e₁ he₁ e₂ he₂ htgt
        obtain ⟨c₁, c₂, h1, h2, hA1, hA2⟩ := Set.mem_toFinset.mp he₁
        obtain ⟨d₁, hd₁F, hd₁e⟩ := h1 ▸ hno_cross_compl c₁ c₂ (h1.trans h2.symm) hA1 hA2
        obtain ⟨c₁', c₂', h1', h2', hA1', hA2'⟩ := Set.mem_toFinset.mp he₂
        obtain ⟨d₂, hd₂F, hd₂e⟩ := h1' ▸ hno_cross_compl c₁' c₂' (h1'.trans h2'.symm) hA1' hA2'
        have hend : ∀ (e : {e : S.graph.E // S.graph.src e = v}) (d : S.graph.E),
            S.graph.toGeomEdge d = S.graph.toGeomEdge e.val →
            s(S.graph.src d, S.graph.tgt d) = s(v, S.graph.tgt e.val) := by
          intro e d hd
          rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd.symm with rfl | rfl
          · rw [e.property]
          · rw [S.graph.src_rev, S.graph.tgt_rev, e.property, Sym2.eq_swap]
        have hd_eq : d₁ = d₂ := hF.endpoints_injOn hd₁F hd₂F
          ((hend e₁ d₁ hd₁e).trans (htgt ▸ (hend e₂ d₂ hd₂e).symm))
        subst hd_eq
        rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp (hd₁e.symm.trans hd₂e) with h | h
        · exact Subtype.ext h.symm
        · exfalso
          have hloop : S.graph.src e₁.val = S.graph.tgt e₁.val :=
            e₁.property.trans (e₂.property.symm.trans (by rw [h, S.graph.src_rev]))
          rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hd₁e.symm with hde | hde
          · exact hF.src_ne_tgt d₁ hd₁F (by rw [hde]; exact hloop)
          · exact hF.src_ne_tgt d₁ hd₁F
              (by rw [hde, S.graph.src_rev, S.graph.tgt_rev]; exact hloop.symm)
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset, SerreGraph.supportGraph_adj] at hw
        obtain ⟨_, ⟨d, hdB, hsrc, htgt⟩ | ⟨d, hdB, hsrc, htgt⟩⟩ := hw
        · exact ⟨⟨d, hsrc⟩, Set.mem_toFinset.mpr hdB.2, htgt⟩
        · refine ⟨⟨S.graph.rev d, by simp [htgt]⟩, Set.mem_toFinset.mpr ?_, by simp [hsrc]⟩
          obtain ⟨c₁, c₂, h1, h2, hA1, hA2⟩ := hdB.2
          exact ⟨c₁, c₂, by simpa using h1, by simpa using h2, hA1, hA2⟩
    rw [← hdeg_eq, hv1] at heven
    exact (by decide : ¬ Even 1) heven
  have hF_nonempty : Nonempty S.Face := by
    obtain ⟨e⟩ := (inferInstance : Nonempty S.graph.E)
    obtain ⟨c, -⟩ := S.exists_outgoing_eq e; exact ⟨c.1⟩
  obtain ⟨DT, hDT_le, hDT_acyc, hDT_reach⟩ :=
    (dualGraph S T_geomᶜ).exists_isAcyclic_reachable_eq_le
  have hDT_comp : Nat.card DT.ConnectedComponent = 1 := by
    rw [Nat.card_congr (DT.connectedComponentEquivOfReachableEq hDT_reach)]
    have _ : Subsingleton (dualGraph S T_geomᶜ).ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ c₁.ind fun f₁ ↦ c₂.ind fun f₂ ↦
        SimpleGraph.ConnectedComponent.sound (hdual_pre f₁ f₂)⟩
    have _ : Nonempty (dualGraph S T_geomᶜ).ConnectedComponent :=
      ⟨(dualGraph S T_geomᶜ).connectedComponentMk (Classical.choice hF_nonempty)⟩
    exact Nat.card_unique
  have hDT_edges : DT.edgeSet.ncard + 1 = Nat.card S.Face := by
    have h := hDT_acyc.ncard_edgeSet_add_card_connectedComponent; rwa [hDT_comp] at h
  have hDT_le_compl : DT.edgeSet.ncard ≤ T_geomᶜ.ncard := by
    have hex_ge : ∀ e : DT.edgeSet, ∃ x : (T_geomᶜ : Set S.graph.GeomEdge), ∃ c₁ c₂ : S.Corner,
        s(c₁.1, c₂.1) = e.val ∧
        S.graph.toGeomEdge (S.outgoing c₁) = x.val ∧
        S.graph.toGeomEdge (S.outgoing c₂) = x.val := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with
      | _ f₁ f₂ =>
        obtain ⟨_, c₁, c₂, rfl, rfl, heq, hcompl⟩ := hDT_le (DT.mem_edgeSet.mp he)
        exact ⟨⟨S.graph.toGeomEdge (S.outgoing c₁), hcompl⟩, c₁, c₂, rfl, rfl, heq.symm⟩
    choose φ c₁ c₂ hpair hc₁ hc₂ using hex_ge
    have hφ_inj : Function.Injective φ := by
      intro e₁ e₂ heq
      apply Subtype.ext; rw [← hpair e₁, ← hpair e₂]
      have hne₁ : c₁ e₁ ≠ c₂ e₁ := fun h ↦
        DT.loopless.irrefl _
          (DT.mem_edgeSet.mp (by have := e₁.property; rwa [← hpair e₁, h] at this))
      have hne₂ : c₁ e₂ ≠ c₂ e₂ := fun h ↦
        DT.loopless.irrefl _
          (DT.mem_edgeSet.mp (by have := e₂.property; rwa [← hpair e₂, h] at this))
      have hpart₁ : edgePartner S hS (c₁ e₁) = c₂ e₁ :=
        (edgePartner_eq_iff S hS).mpr ⟨hne₁.symm, (hc₂ e₁).trans (hc₁ e₁).symm⟩
      have hmem : ∀ d : S.Corner, S.graph.toGeomEdge (S.outgoing d) = (φ e₁).val →
          d = c₁ e₁ ∨ d = c₂ e₁ := fun d hd ↦ by
        by_cases h : d = c₁ e₁
        · exact .inl h
        · exact .inr (hpart₁ ▸ ((edgePartner_eq_iff S hS).mpr ⟨h, hd.trans (hc₁ e₁).symm⟩).symm)
      rcases hmem (c₁ e₂) ((hc₁ e₂).trans (congrArg Subtype.val heq).symm) with h1 | h1 <;>
        rcases hmem (c₂ e₂) ((hc₂ e₂).trans (congrArg Subtype.val heq).symm) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne₂
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hne₂
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have hpart : T_geom.ncard + T_geomᶜ.ncard = Nat.card S.graph.GeomEdge :=
    Set.ncard_add_ncard_compl T_geom
  rw [S.eulerChar_def]; omega

end EulerBound

/-! ### Orientable Parity `Even S.eulerChar` -/

section OrientableParity

variable (S : SurfaceModel.{u, v, w})

private lemma bijective_orientedSide (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
        S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) :
    Function.Bijective (S.orientedSide σ) := by
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  have _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
  refine (Fintype.bijective_iff_injective_and_card (S.orientedSide σ)).mpr ⟨?_, ?_⟩
  · intro c₁ c₂ heq; by_contra hne
    have hgeom : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) := by
      have h1 : S.graph.toGeomEdge (S.orientedSide σ c₁) = S.graph.toGeomEdge (S.outgoing c₁) := by
        cases h : σ c₁.1 <;> simp [h]
      have h2 : S.graph.toGeomEdge (S.orientedSide σ c₂) = S.graph.toGeomEdge (S.outgoing c₂) := by
        cases h : σ c₂.1 <;> simp [h]
      rw [← h1, ← h2, heq]
    have hrev := hσ c₁ c₂ hne hgeom; rw [heq] at hrev; exact S.graph.rev_ne _ hrev.symm
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hS.natCard_corner_eq_two_mul_geomEdge, S.natCard_dart_eq_two_mul_geomEdge]

private noncomputable def edgePerm (hS : S.IsClosed) : Equiv.Perm S.Corner where
  toFun := edgePartner S hS
  invFun := edgePartner S hS
  left_inv := edgePartner_edgePartner S hS
  right_inv := edgePartner_edgePartner S hS

private def facePerm (σ : S.Face → Bool) : Equiv.Perm S.Corner where
  toFun c := cond (σ c.1) (S.nextCorner c) (S.prevCorner c)
  invFun c := cond (σ c.1) (S.prevCorner c) (S.nextCorner c)
  left_inv c := by cases h : σ c.1 <;> simp [h]
  right_inv c := by cases h : σ c.1 <;> simp [h]

private lemma orientedSide_edgePerm (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
        S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) (c : S.Corner) :
    S.orientedSide σ (edgePerm S hS c) = S.graph.rev (S.orientedSide σ c) :=
  hσ c (edgePartner S hS c) (edgePartner_ne S hS c).symm (toGeomEdge_edgePartner S hS c).symm

private lemma orbitCount_edgePerm (hS : S.IsClosed) :
    orbitCount (edgePerm S hS) = Nat.card S.graph.GeomEdge := by
  rw [orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (edgePerm S hS)) → S.graph.GeomEdge :=
    Quotient.lift (fun c ↦ S.graph.toGeomEdge (S.outgoing c)) fun c₁ c₂ ⟨k, hk⟩ ↦ by
      have hstep : ∀ (n : ℤ) (c : S.Corner),
          S.graph.toGeomEdge (S.outgoing ((edgePerm S hS ^ n) c)) =
            S.graph.toGeomEdge (S.outgoing c) := by
        intro n; induction n using Int.induction_on with
        | zero => intro c; simp
        | succ m ih =>
          intro c; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
          exact toGeomEdge_edgePartner S hS c
        | pred m ih =>
          intro c; rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih]
          exact toGeomEdge_edgePartner S hS c
      rw [← hk, hstep k c₁]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    apply Quotient.sound
    change S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) at heq
    by_cases h : c₁ = c₂
    · subst h; exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp only [zpow_one]; exact (edgePartner_eq_iff S hS).mpr ⟨Ne.symm h, heq.symm⟩⟩
  · intro x
    obtain ⟨e, rfl⟩ := S.graph.toGeomEdge_surjective x
    obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq e
    · exact ⟨Quotient.mk _ c, by change S.graph.toGeomEdge (S.outgoing c) = _; rw [hc]⟩
    · exact ⟨Quotient.mk _ c, by
        change S.graph.toGeomEdge (S.outgoing c) = _; rw [hc, S.graph.toGeomEdge_rev]⟩

private lemma orbitCount_facePerm (σ : S.Face → Bool) :
    orbitCount (facePerm S σ) = Nat.card S.Face := by
  rw [orbitCount_def]
  have hfst : ∀ (n : ℤ) (c : S.Corner), ((facePerm S σ ^ n) c).1 = c.1 := by
    intro n; induction n using Int.induction_on with
    | zero => intro c; simp
    | succ m ih =>
      intro c; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      change (cond (σ c.1) (S.nextCorner c) (S.prevCorner c)).1 = c.1; cases σ c.1 <;> simp
    | pred m ih =>
      intro c; rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih]
      change (cond (σ c.1) (S.prevCorner c) (S.nextCorner c)).1 = c.1; cases σ c.1 <;> simp
  let f : Quotient (Equiv.Perm.SameCycle.setoid (facePerm S σ)) → S.Face :=
    Quotient.lift (fun c ↦ c.1) fun _ _ ⟨_, hk⟩ ↦ by rw [← hk, hfst]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    change c₁.1 = c₂.1 at heq; apply Quotient.sound
    rcases c₁ with ⟨fa, i₁⟩; rcases c₂ with ⟨fb, i₂⟩; dsimp only at heq; subst heq
    have hpow_nat : ∀ (k : ℕ) (i : Fin (S.sides fa)),
        ((facePerm S σ) ^ k) ⟨fa, i⟩ =
          ⟨fa, ((cond (σ fa) (finRotate (S.sides fa)) (finRotate (S.sides fa)).symm) ^ k) i⟩ := by
      intro k; induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        cases h : σ fa
        · simp only [Bool.cond_false]
          have hfp : facePerm S σ ⟨fa, ((finRotate (S.sides fa)).symm ^ k) i⟩ =
              S.prevCorner ⟨fa, ((finRotate (S.sides fa)).symm ^ k) i⟩ := by simp [facePerm, h]
          rw [hfp, S.prevCorner_def]
        · simp only [Bool.cond_true]
          have hfp : facePerm S σ ⟨fa, ((finRotate (S.sides fa)) ^ k) i⟩ =
              S.nextCorner ⟨fa, ((finRotate (S.sides fa)) ^ k) i⟩ := by simp [facePerm, h]
          rw [hfp, S.nextCorner_def]
    have hrot_trans : ∀ (n : ℕ) (hn : 0 < n) (a b : Fin n), ∃ k : ℕ, ((finRotate n) ^ k) a = b := by
      intro n hn a b
      have h1 : ∀ (k : ℕ) (x : Fin n), (((finRotate n) ^ k) x : ℕ) = (x.val + k) % n := by
        intro k; induction k with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
        | succ k ih =>
          intro x; rw [pow_succ', Equiv.Perm.mul_apply]
          have hfin : ∀ y : Fin n, (finRotate n y : ℕ) = (y.val + 1) % n := fun y ↦ by
            have _ : NeZero n := ⟨hn.ne'⟩; rw [finRotate_apply]; simp [Fin.val_add]
          rw [hfin, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      refine ⟨(n - a.val) + b.val, Fin.ext ?_⟩
      rw [h1, show a.val + (n - a.val + b.val) = n + b.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt b.isLt]
    cases h : σ fa
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₂ i₁
      refine ⟨k, ?_⟩; rw [zpow_natCast, hpow_nat]; simp only [h, Bool.cond_false]
      have hinv : ((finRotate (S.sides fa)).symm ^ k) i₁ = i₂ := by
        rw [← hk]
        change ((finRotate (S.sides fa))⁻¹ ^ k) (((finRotate (S.sides fa)) ^ k) i₂) = i₂
        rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      rw [hinv]
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₁ i₂
      exact ⟨k, by rw [zpow_natCast, hpow_nat]; simp [h, hk]⟩
  · exact fun fa ↦ ⟨Quotient.mk _ ⟨fa, ⟨0, S.sides_pos fa⟩⟩, rfl⟩

private lemma orbitCount_edgePerm_mul_facePerm (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
        S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) :
    orbitCount (edgePerm S hS * facePerm S σ) = Nat.card S.graph.V := by
  rw [orbitCount_mul_comm]
  let ψ := facePerm S σ * edgePerm S hS
  have hbij := bijective_orientedSide S hS hσ
  have hsrc_ψ : ∀ c : S.Corner,
      S.graph.src (S.orientedSide σ (ψ c)) = S.graph.src (S.orientedSide σ c) := by
    intro c; set c' := edgePerm S hS c
    have hc' : S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c) :=
      orientedSide_edgePerm S hS hσ c
    change S.graph.src (S.orientedSide σ (facePerm S σ c')) = _
    cases h : σ c'.1
    · have hout : S.outgoing c' = S.orientedSide σ c :=
        S.graph.rev_injective (by simpa [h] using hc')
      have hfp : facePerm S σ c' = S.prevCorner c' := by simp [facePerm, h]
      rw [hfp, S.orientedSide_of_eq_false (by simpa using h),
        ← S.incoming_eq_outgoing_prevCorner, S.graph.src_rev, S.tgt_incoming,
        ← S.src_outgoing, hout]
    · have hout : S.outgoing c' = S.graph.rev (S.orientedSide σ c) := by simpa [h] using hc'
      have hfp : facePerm S σ c' = S.nextCorner c' := by simp [facePerm, h]
      rw [hfp, S.orientedSide_of_eq_true (by simpa using h),
        S.src_outgoing, ← S.tgt_outgoing, hout, S.graph.tgt_rev]
  have hsame_corner : ∀ (k c₁ c₂ : S.Corner),
      S.orientedSide σ c₁ = S.outgoing k → S.orientedSide σ c₂ = S.graph.rev (S.incoming k) →
      ψ.SameCycle c₁ c₂ := by
    intro k c₁ c₂ h₁ h₂
    cases h : σ k.1
    · have hc2 : c₂ = S.prevCorner k := hbij.1 <| by
        rw [h₂, S.orientedSide_of_eq_false (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
      have hce1 : edgePerm S hS c₁ = k := hbij.1 <| by
        rw [orientedSide_edgePerm S hS hσ c₁, h₁, S.orientedSide_of_eq_false h]
      refine ⟨1, ?_⟩; simp only [zpow_one]; change facePerm S σ (edgePerm S hS c₁) = c₂
      rw [hce1, hc2]; simp [facePerm, h]
    · have hc1 : c₁ = k := hbij.1 <| by rw [h₁, S.orientedSide_of_eq_true h]
      have hce2 : edgePerm S hS c₂ = S.prevCorner k := hbij.1 <| by
        rw [orientedSide_edgePerm S hS hσ c₂, h₂, S.graph.rev_rev,
          S.orientedSide_of_eq_true (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
      refine ⟨-1, ?_⟩; rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq]; symm
      change facePerm S σ (edgePerm S hS c₂) = c₁; rw [hce2, hc1]; simp [facePerm, h]
  rw [orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid ψ) → S.graph.V :=
    Quotient.lift (fun c ↦ S.graph.src (S.orientedSide σ c)) fun c₁ c₂ ⟨k, hk⟩ ↦ by
      have hstep : ∀ (n : ℤ) (c : S.Corner),
          S.graph.src (S.orientedSide σ ((ψ ^ n) c)) = S.graph.src (S.orientedSide σ c) := by
        intro n; induction n using Int.induction_on with
        | zero => intro c; simp
        | succ m ih => intro c; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hsrc_ψ]
        | pred m ih =>
          intro c; rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ih]
          simpa using (hsrc_ψ (ψ⁻¹ c)).symm
      rw [← hk, hstep k c₁]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    change S.graph.src (S.orientedSide σ c₁) = S.graph.src (S.orientedSide σ c₂) at heq
    apply Quotient.sound
    set v := S.graph.src (S.orientedSide σ c₁)
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre
      ⟨S.orientedSide σ c₁, rfl⟩ ⟨S.orientedSide σ c₂, heq.symm⟩
    have hpath : ∀ (a b : (S.vertexLink v).V) (q : (S.vertexLink v).Path a b)
        (ca cb : S.Corner), S.orientedSide σ ca = a.val → S.orientedSide σ cb = b.val →
        ψ.SameCycle ca cb := by
      intro a b q; induction q with
      | nil => intro ca cb ha hb; rw [hbij.1 (ha.trans hb.symm)]
      | @cons x y q d ih =>
        intro ca cb ha hb
        obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc, htgt⟩ := d
        have hsrc' : ((S.vertexLink v).src (⟨k, hk⟩, b0)).val = x.val := congrArg Subtype.val hsrc
        have htgt' : ((S.vertexLink v).src (⟨k, hk⟩, !b0)).val = y.val := congrArg Subtype.val htgt
        obtain ⟨cx, hcx⟩ := hbij.2 x.val
        have h1 := ih ca cx ha hcx
        cases b0
        · simp only [vertexLink_src_false, Bool.not_false, vertexLink_src_true] at hsrc' htgt'
          exact h1.trans (hsame_corner k cb cx (hb.trans htgt'.symm) (hcx.trans hsrc'.symm)).symm
        · simp only [vertexLink_src_true, Bool.not_true, vertexLink_src_false] at hsrc' htgt'
          exact h1.trans (hsame_corner k cx cb (hcx.trans hsrc'.symm) (hb.trans htgt'.symm))
    exact hpath _ _ p c₁ c₂ rfl rfl
  · intro v
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨⟨⟨e, he⟩⟩, -⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨c, hc⟩ := hbij.2 e
    exact ⟨Quotient.mk _ c, by change S.graph.src (S.orientedSide σ c) = v; rw [hc, he]⟩

/-- **Orientable Euler-characteristic parity**: every closed orientable polygonal surface model
has even Euler characteristic. -/
theorem IsOrientable.even_eulerChar (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    (ho : S.IsOrientable) : Even S.eulerChar := by
  classical
  obtain ⟨σ, hσ⟩ := S.isOrientable_iff.mp ho
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  let α := edgePerm S hS; let φ := facePerm S σ; let ρ := α * φ
  have hsign : Equiv.Perm.sign ρ = Equiv.Perm.sign α * Equiv.Perm.sign φ :=
    Equiv.Perm.sign_mul α φ
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add] at hsign
  have hinv : (-1 : ℤˣ) ^ ((Fintype.card S.Corner - orbitCount ρ) +
      (Fintype.card S.Corner - orbitCount α + (Fintype.card S.Corner - orbitCount φ))) = 1 := by
    rw [pow_add, hsign, ← pow_two, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hinv
  have hC : Fintype.card S.Corner = 2 * Nat.card S.graph.GeomEdge := by
    rw [← Nat.card_eq_fintype_card, hS.natCard_corner_eq_two_mul_geomEdge]
  have hα : orbitCount α = Nat.card S.graph.GeomEdge := orbitCount_edgePerm S hS
  have hφ : orbitCount φ = Nat.card S.Face := orbitCount_facePerm S σ
  have hρ : orbitCount ρ = Nat.card S.graph.V := orbitCount_edgePerm_mul_facePerm S hS hσ
  have hα_le : orbitCount α ≤ Fintype.card S.Corner :=
    Nat.card_eq_fintype_card (α := S.Corner) ▸ α.orbitCount_le_card
  have hφ_le : orbitCount φ ≤ Fintype.card S.Corner :=
    Nat.card_eq_fintype_card (α := S.Corner) ▸ φ.orbitCount_le_card
  have hρ_le : orbitCount ρ ≤ Fintype.card S.Corner :=
    Nat.card_eq_fintype_card (α := S.Corner) ▸ ρ.orbitCount_le_card
  rw [S.eulerChar_def]
  exact ⟨2 * (Nat.card S.graph.GeomEdge : ℤ) - (k : ℤ), by omega⟩

end OrientableParity

/-! ### Combinatorial Genus -/

section Genus

variable (S : SurfaceModel.{u, v, w})

/-- The combinatorial genus of a polygonal surface model: `(2 - χ(S)) / 2` when `S` is orientable
and `2 - χ(S)` when `S` is nonorientable (truncated to `ℕ`). For closed surface models,
`eulerChar_le_two` and `IsOrientable.even_eulerChar` make this exact and junk-free. -/
noncomputable def genus : ℕ :=
  @ite _ S.IsOrientable (Classical.propDecidable _)
    ((2 - S.eulerChar).toNat / 2) (2 - S.eulerChar).toNat

/-- Definitional expansion of `SurfaceModel.genus`. -/
theorem genus_def :
    S.genus =
      @ite _ S.IsOrientable (Classical.propDecidable _)
        ((2 - S.eulerChar).toNat / 2) (2 - S.eulerChar).toNat :=
  (rfl)

variable {S}

/-- For a closed orientable surface model, `2 * S.genus = 2 - S.eulerChar` in `ℤ`. -/
theorem two_mul_genus_of_isOrientable (hS : S.IsClosed) (ho : S.IsOrientable) :
    2 * (S.genus : ℤ) = 2 - S.eulerChar := by
  have hle := S.eulerChar_le_two hS
  obtain ⟨k, hk⟩ := IsOrientable.even_eulerChar S hS ho
  rw [genus_def, ite_eq_left ho]; omega

/-- For a closed nonorientable surface model, `S.genus = 2 - S.eulerChar` in `ℤ`. -/
theorem genus_of_not_isOrientable (hS : S.IsClosed) (hno : ¬ S.IsOrientable) :
    (S.genus : ℤ) = 2 - S.eulerChar := by
  have hle := S.eulerChar_le_two hS
  rw [genus_def, ite_eq_right hno]; omega

/-- For a closed orientable surface model, `S.eulerChar = 2 - 2 * S.genus`. -/
theorem eulerChar_eq_two_sub_two_mul_genus (hS : S.IsClosed) (ho : S.IsOrientable) :
    S.eulerChar = 2 - 2 * (S.genus : ℤ) := by
  have h := two_mul_genus_of_isOrientable hS ho; omega

/-- For a closed nonorientable surface model, `S.eulerChar = 2 - S.genus`. -/
theorem eulerChar_eq_two_sub_genus (hS : S.IsClosed) (hno : ¬ S.IsOrientable) :
    S.eulerChar = 2 - (S.genus : ℤ) := by
  have h := genus_of_not_isOrientable hS hno; omega

/-- The sphere model has combinatorial genus `0`. -/
@[simp, grind =]
theorem genus_sphere : sphere.genus = 0 := by
  have h := two_mul_genus_of_isOrientable isClosed_sphere isOrientable_sphere
  rw [eulerChar_sphere] at h; omega

/-- The torus model has combinatorial genus `1`. -/
@[simp, grind =]
theorem genus_torus : torus.genus = 1 := by
  have h := two_mul_genus_of_isOrientable isClosed_torus isOrientable_torus
  rw [eulerChar_torus] at h; omega

/-- The projective plane model has nonorientable combinatorial genus `1`. -/
@[simp, grind =]
theorem genus_projectivePlane : projectivePlane.genus = 1 := by
  have h := genus_of_not_isOrientable isClosed_projectivePlane not_isOrientable_projectivePlane
  rw [eulerChar_projectivePlane] at h; omega

end Genus

end TauCeti.SurfaceModel

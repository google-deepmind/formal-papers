/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.SurfaceEmbedding.FacialDistance

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Planar Facial-Distance Menger Duality

This module proves the genus-zero surface-separation property and planar facial-distance Menger
duality:

1. **Genus-zero surface separation (`isSurfaceSeparating_singleton_of_genus_zero`,
   `exists_faceSumEdges_eq_of_isCycle_of_genus_zero`)**:
   In any closed 2-cell surface embedding `Φ` of genus `0`, every simple cycle `Q` is
   surface-separating (`∃ Ψ : Set Φ.Face, Φ.faceSumEdges Ψ = {e | e ∈ Q.edges}`).
2. **$\mathbb{F}_2$ linearity (`faceSumEdges_symmDiff`)**:
   `Φ.faceSumEdges (Ψ₁ ∆ Ψ₂) = Φ.faceSumEdges Ψ₁ ∆ Φ.faceSumEdges Ψ₂`, implying that the
   $\mathbb{F}_2$ edge boundary of any set of faces has even degree at every vertex of `G`, and
   every nonempty Eulerian edge set in a finite graph contains a simple cycle.
3. **Separating cycles and planar Menger duality (`IsSeparatingCycle`,
   `HasDisjointSeparatingCycles`, `succ_le_facialDist_of_separating_cycles`,
   `exists_separating_cycles_of_genus_zero`, `facialDist_eq_succ_max_separating_cycles`)**:
   For a planar (`Φ.genus = 0`) closed embedding `Φ`, distinct vertices `x ≠ y`, and an exterior
   face `f_ext` with `y ∈ Φ.faceVertices f_ext`, `Φ.facialDist x y = r + 1` where `r` is the
   maximum number of pairwise vertex-disjoint simple cycles in `G - x - y` separating `x` in their
   interior from `y` on `f_ext` in their exterior.
4. **Concrete witness**: on the tetrahedral sphere embedding of $K_4$, distinct vertices share a
   face and admit `0` disjoint separating cycles (`facialDist = 0 + 1 = 1`).

## Main declarations

* `SimpleGraph.SurfaceEmbedding.isSurfaceSeparating_singleton_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.exists_faceSumEdges_eq_of_isCycle_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.faceSumEdges_symmDiff`.
* `SimpleGraph.SurfaceEmbedding.IsSeparatingCycle`,
  `SimpleGraph.SurfaceEmbedding.HasDisjointSeparatingCycles`.
* `SimpleGraph.SurfaceEmbedding.succ_le_facialDist_of_separating_cycles`,
  `SimpleGraph.SurfaceEmbedding.exists_separating_cycles_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.facialDist_eq_succ_max_separating_cycles`.
* `SimpleGraph.witness_planar_facialDist_completeGraphFin4`.
-/

public section

universe u w

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section GenusZeroSeparation

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- In any closed 2-cell surface embedding of genus `0`, every simple cycle in a cycle family
forms a surface-separating singleton `{i}`. -/
theorem isSurfaceSeparating_singleton_of_genus_zero
    {ι : Type*} {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hg : Φ.genus = 0) (i : ι) (hcyc : (cyc i).IsCycle) :
    Φ.IsSurfaceSeparating base cyc {i} := by
  by_contra hnot
  have hhom : Φ.IsHomologicallyIndependent (fun _ : Unit ↦ base i) (fun _ ↦ cyc i) := by
    rw [Φ.isHomologicallyIndependent_iff]
    intro S hS
    obtain ⟨⟨⟨⟩, hmem⟩, Ψ, hΨ⟩ := (Φ.isSurfaceSeparating_iff _ _ S).mp hS
    refine hnot ((Φ.isSurfaceSeparating_iff _ _ {i}).mpr ⟨Set.singleton_nonempty i, Ψ,
      hΨ.trans ?_⟩)
    ext e; simp only [mem_cycleFamilyEdges_iff, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨⟨⟩, _, he⟩ ↦ he, fun he ↦ ⟨(), hmem, he⟩⟩
  have hle := Φ.card_le_genus_of_isHomologicallyIndependent
    (fun _ : Unit ↦ hcyc) (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) hhom
  rw [hg, Fintype.card_unit] at hle; omega

/-- Every simple cycle `Q` in a genus-`0` closed surface embedding is the $\mathbb{F}_2$ edge
boundary `Φ.faceSumEdges Ψ` of some set of faces `Ψ : Set Φ.Face`. -/
theorem exists_faceSumEdges_eq_of_isCycle_of_genus_zero
    (hg : Φ.genus = 0) {u : V} {Q : G.Walk u u} (hQ : Q.IsCycle) :
    ∃ Ψ : Set Φ.Face, Φ.faceSumEdges Ψ = {e | e ∈ Q.edges} := by
  obtain ⟨_, Ψ, hΨ⟩ := (Φ.isSurfaceSeparating_iff _ _ {()}).mp
    (Φ.isSurfaceSeparating_singleton_of_genus_zero
      (base := fun _ : Unit ↦ u) (cyc := fun _ ↦ Q) hg () hQ)
  exact ⟨Ψ, hΨ.trans (by ext e; simp [mem_cycleFamilyEdges_iff])⟩

end GenusZeroSeparation

/-! ### $\mathbb{F}_2$ Linearity of `faceSumEdges` and Eulerian Cycle Extraction -/

section SymmDiffAndEulerian

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- `Φ.faceSumEdges` is a homomorphism from `(Set Φ.Face, ∆)` to `(Set (Sym2 V), ∆)`. -/
theorem faceSumEdges_symmDiff (Ψ₁ Ψ₂ : Set Φ.Face) :
    Φ.faceSumEdges (symmDiff Ψ₁ Ψ₂) = symmDiff (Φ.faceSumEdges Ψ₁) (Φ.faceSumEdges Ψ₂) := by
  classical
  ext e
  by_cases he : e ∈ G.edgeSet
  · let P := {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e}
    obtain ⟨c₁, c₂, hne, huniv⟩ := Nat.card_eq_two_iff.mp (Φ.natCard_corners_edge_eq_two he)
    have hall : ∀ x : P, x = c₁ ∨ x = c₂ := fun x ↦ by
      have hx : x ∈ ({c₁, c₂} : Set P) := huniv.symm ▸ Set.mem_univ x
      simpa using hx
    let f₁ : Φ.Face := c₁.val.1
    let f₂ : Φ.Face := c₂.val.1
    have hmem : ∀ Ψ : Set Φ.Face, e ∈ Φ.faceSumEdges Ψ ↔ ¬ (f₁ ∈ Ψ ↔ f₂ ∈ Ψ) := fun Ψ ↦ by
      rw [Φ.mem_faceSumEdges_iff_exists_corners]; simp only [he, true_and]
      constructor
      · rintro ⟨a, b, ha, hb, haΨ, hbΨ⟩ hiff
        rcases hall ⟨a, ha⟩ with ha1 | ha2 <;> rcases hall ⟨b, hb⟩ with hb1 | hb2
        · have hab : a = b := (congrArg Subtype.val ha1).trans (congrArg Subtype.val hb1).symm
          exact hbΨ (hab ▸ haΨ)
        · have ha' : f₁ ∈ Ψ := by
            have hEq : (a.1 : Φ.Face) = f₁ := congrArg (fun x : P ↦ (x.val.1 : Φ.Face)) ha1
            exact hEq ▸ haΨ
          have hb' : f₂ ∉ Ψ := by
            have hEq : (b.1 : Φ.Face) = f₂ := congrArg (fun x : P ↦ (x.val.1 : Φ.Face)) hb2
            exact hEq ▸ hbΨ
          exact hb' (hiff.mp ha')
        · have ha' : f₂ ∈ Ψ := by
            have hEq : (a.1 : Φ.Face) = f₂ := congrArg (fun x : P ↦ (x.val.1 : Φ.Face)) ha2
            exact hEq ▸ haΨ
          have hb' : f₁ ∉ Ψ := by
            have hEq : (b.1 : Φ.Face) = f₁ := congrArg (fun x : P ↦ (x.val.1 : Φ.Face)) hb1
            exact hEq ▸ hbΨ
          exact hb' (hiff.mpr ha')
        · have hab : a = b := (congrArg Subtype.val ha2).trans (congrArg Subtype.val hb2).symm
          exact hbΨ (hab ▸ haΨ)
      · intro hdiff
        by_cases h1 : f₁ ∈ Ψ
        · exact ⟨c₁.val, c₂.val, c₁.property, c₂.property, h1, fun h2 ↦ hdiff ⟨fun _ ↦ h2, fun _ ↦
            h1⟩⟩
        · have h2 : f₂ ∈ Ψ := by
            by_contra h2; exact hdiff ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
          exact ⟨c₂.val, c₁.val, c₂.property, c₁.property, h2, h1⟩
    rw [Set.mem_symmDiff (a := e), hmem (symmDiff Ψ₁ Ψ₂), hmem Ψ₁, hmem Ψ₂,
      Set.mem_symmDiff, Set.mem_symmDiff]
    by_cases a1 : f₁ ∈ Ψ₁ <;> by_cases a2 : f₁ ∈ Ψ₂ <;>
      by_cases b1 : f₂ ∈ Ψ₁ <;> by_cases b2 : f₂ ∈ Ψ₂ <;> simp [a1, a2, b1, b2]
  · have hnot : ∀ Ψ : Set Φ.Face, e ∉ Φ.faceSumEdges Ψ :=
      fun Ψ h ↦ he (Φ.mem_faceSumEdges_iff.mp h).1
    simp [Set.mem_symmDiff, hnot]

/-- At every vertex `v` of `G`, the number of neighbors `w` with `s(v, w) ∈ Φ.faceSumEdges Ψ` is
even. -/
private lemma even_ncard_incident_faceSumEdges (Ψ : Set Φ.Face) (v : V) :
    Even {w : V | G.Adj v w ∧ s(v, w) ∈ Φ.faceSumEdges Ψ}.ncard := by
  classical
  let S := Φ.toSurfaceModel
  let _ : Finite V := Φ.finite_vertex
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite S.Corner := inferInstance
  let _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  let _ : Fintype {c : S.Corner // S.cornerVertex c = v} := Fintype.ofFinite _
  let _ : Finite (S.vertexLink v).E :=
    inferInstanceAs (Finite ({c : S.Corner // S.cornerVertex c = v} × Bool))
  let _ : Fintype (S.vertexLink v).E := Fintype.ofFinite _
  let _ : Finite (S.vertexLink v).V :=
    inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = v})
  let _ : Fintype (S.vertexLink v).V := Fintype.ofFinite _
  let isΨ : (S.vertexLink v).E → Prop := fun d ↦ (d.1.val.1 : Φ.Face) ∈ Ψ
  let countAt (e : (S.vertexLink v).V) : ℕ :=
    (Finset.univ.filter fun d : (S.vertexLink v).E ↦ (S.vertexLink v).src d = e ∧ isΨ d).card
  have htotal : ∑ e : (S.vertexLink v).V, countAt e =
      2 * (Finset.univ.filter fun c : {c : S.Corner // S.cornerVertex c = v} ↦
        (c.val.1 : Φ.Face) ∈ Ψ).card := by
    have hfib : (∑ e : (S.vertexLink v).V, countAt e) =
        (Finset.univ.filter fun d : (S.vertexLink v).E ↦ isΨ d).card := by
      simp only [countAt, Finset.card_eq_sum_ones]
      rw [← Finset.sum_fiberwise_of_maps_to (g := (S.vertexLink v).src)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.filter_filter]
      exact Finset.sum_congr (by ext d; simp [and_comm]) fun _ _ ↦ rfl
    rw [hfib]
    have hprod : (Finset.univ.filter fun d : (S.vertexLink v).E ↦ isΨ d).card =
        ((Finset.univ.filter fun c : {c : S.Corner // S.cornerVertex c = v} ↦
          (c.val.1 : Φ.Face) ∈ Ψ) ×ˢ (Finset.univ : Finset Bool)).card :=
      Finset.card_bij (fun d _ ↦ d)
        (fun d hd ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ h)
        (fun d hd ↦ ⟨d, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hd).1).2⟩, rfl⟩)
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hsrc_card2 : ∀ e : (S.vertexLink v).V,
      Fintype.card {d : (S.vertexLink v).E // (S.vertexLink v).src d = e} = 2 := fun e ↦ by
    have hdeg := isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed e.val
    rw [S.linkDegree_def] at hdeg
    have hv_eq : S.graph.src e.val = v := e.property
    rw [hv_eq] at hdeg
    let eqv : {d : (S.vertexLink v).E // (S.vertexLink v).src d = e} ≃
        {d : (S.vertexLink v).E // ((S.vertexLink v).src d).val = e.val} :=
      Equiv.subtypeEquivRight fun _ ↦ ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv, hdeg]
  have hle2 : ∀ e : (S.vertexLink v).V, countAt e ≤ 2 := fun e ↦ by
    have hcard_src : (Finset.univ.filter fun d : (S.vertexLink v).E ↦
        (S.vertexLink v).src d = e).card = 2 :=
      (Fintype.card_subtype _).symm.trans (hsrc_card2 e)
    exact (Finset.card_le_card fun d hd ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩).trans hcard_src.le
  have hcount1_iff : ∀ e : (S.vertexLink v).V,
      countAt e = 1 ↔ (e.val : G.Dart).edge ∈ Φ.faceSumEdges Ψ := by
    intro e
    let P := {c : S.Corner // (S.outgoing c : G.Dart).edge = (e.val : G.Dart).edge}
    let Q := {d : (S.vertexLink v).E // (S.vertexLink v).src d = e}
    have _ : Fintype P := Fintype.ofFinite P
    have hPcard : Fintype.card P = 2 :=
      (Nat.card_eq_fintype_card (α := P)).symm.trans
        (Φ.natCard_corners_edge_eq_two (e.val : G.Dart).edge_mem)
    let toC : Q → P := fun ⟨⟨⟨c, hc⟩, b⟩, hsrc⟩ ↦
      match b with
      | true => ⟨c, congrArg Dart.edge
          ((S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc))⟩
      | false => ⟨S.prevCorner c, by
          have h1 : (S.incoming c : G.Dart).symm = e.val :=
            (S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)
          let di : G.Dart := S.incoming c
          have hinc : (S.outgoing (S.prevCorner c) : G.Dart) = di :=
            (S.incoming_eq_outgoing_prevCorner c).symm
          rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h1⟩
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
        have h1' : (S.incoming c₁ : G.Dart).symm = e.val :=
          (S.vertexLink_src_false ⟨c₁, hc₁⟩).symm.trans (congrArg Subtype.val h₁)
        have h2' : (S.outgoing c₂ : G.Dart) = e.val :=
          (S.vertexLink_src_true ⟨c₂, hc₂⟩).symm.trans (congrArg Subtype.val h₂)
        change S.prevCorner c₁ = c₂ at hval
        have h3 : (S.incoming c₁ : G.Dart) = S.outgoing c₂ := by
          rw [S.incoming_eq_outgoing_prevCorner, hval]
        exact (e.val : G.Dart).symm_ne ((congrArg Dart.symm (h3.trans h2')).symm.trans h1')
      · exfalso
        have h1' : (S.outgoing c₁ : G.Dart) = e.val :=
          (S.vertexLink_src_true ⟨c₁, hc₁⟩).symm.trans (congrArg Subtype.val h₁)
        have h2' : (S.incoming c₂ : G.Dart).symm = e.val :=
          (S.vertexLink_src_false ⟨c₂, hc₂⟩).symm.trans (congrArg Subtype.val h₂)
        change c₁ = S.prevCorner c₂ at hval
        have h3 : (S.outgoing c₁ : G.Dart) = S.incoming c₂ := by
          rw [S.incoming_eq_outgoing_prevCorner, ← hval]
        exact (e.val : G.Dart).symm_ne ((congrArg Dart.symm (h3.symm.trans h1')).symm.trans h2')
      · change c₁ = c₂ at hval; subst hval; rfl
    let eqvQP : Q ≃ P := Equiv.ofBijective toC
      ((Fintype.bijective_iff_injective_and_card toC).mpr
        ⟨htoC_inj, (hsrc_card2 e).trans hPcard.symm⟩)
    have htoC_face : ∀ q : Q, ((eqvQP q).val.1 : Φ.Face) = q.val.1.val.1 := by
      rintro ⟨⟨⟨c, hc⟩, false | true⟩, _⟩
      · exact S.prevCorner_fst c
      · rfl
    rw [Φ.mem_faceSumEdges_iff]
    simp only [(e.val : G.Dart).edge_mem, true_and]
    have hcntQ : countAt e = (Finset.univ.filter fun q : Q ↦ (q.val.1.val.1 : Φ.Face) ∈ Ψ).card :=
      Finset.card_bij (fun d hd ↦ ⟨d, (Finset.mem_filter.mp hd).2.1⟩)
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun q hq ↦ ⟨q.val, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, q.property, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
    have hcntP : Nat.card {c : S.Corner //
        c.1 ∈ Ψ ∧ (S.outgoing c : G.Dart).edge = (e.val : G.Dart).edge} =
        (Finset.univ.filter fun p : P ↦ (p.val.1 : Φ.Face) ∈ Ψ).card := by
      rw [← Fintype.card_subtype]
      let eqv : {c : S.Corner //
          c.1 ∈ Ψ ∧ (S.outgoing c : G.Dart).edge = (e.val : G.Dart).edge} ≃
          {p : P // (p.val.1 : Φ.Face) ∈ Ψ} :=
        ⟨fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, h2⟩, h1⟩, fun ⟨⟨c, h2⟩, h1⟩ ↦ ⟨c, h1, h2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr eqv, Nat.card_eq_fintype_card]
    rw [hcntQ, hcntP]
    have hbij : (Finset.univ.filter fun q : Q ↦ (q.val.1.val.1 : Φ.Face) ∈ Ψ).card =
        (Finset.univ.filter fun p : P ↦ (p.val.1 : Φ.Face) ∈ Ψ).card :=
      Finset.card_bij (fun q _ ↦ eqvQP q)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [htoC_face]; exact (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h ↦ eqvQP.injective h)
        (fun p hp ↦ ⟨eqvQP.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := htoC_face (eqvQP.symm p)
          rw [eqvQP.apply_symm_apply] at this
          rw [← this]; exact (Finset.mem_filter.mp hp).2⟩, eqvQP.apply_symm_apply p⟩)
    rw [hbij]
  let S1 := Finset.univ.filter fun e : (S.vertexLink v).V ↦ countAt e = 1
  have hmod2 : Even S1.card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset _))
      (p := fun e : (S.vertexLink v).V ↦ countAt e = 1) countAt
    have hs1 : ∑ e ∈ S1, countAt e = S1.card := by
      calc ∑ e ∈ S1, countAt e = ∑ _e ∈ S1, 1 :=
            Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
        _ = S1.card := by simp
    have hs2 : Even (∑ e ∈ Finset.univ.filter (fun e ↦ ¬ countAt e = 1), countAt e) := by
      refine Finset.even_sum _ fun e he ↦ ?_
      have hne1 := (Finset.mem_filter.mp he).2
      have h2 := hle2 e
      rcases (by omega : countAt e = 0 ∨ countAt e = 2) with h0 | h2'
      · rw [h0]; exact Even.zero
      · rw [h2']; exact even_two
    rw [hs1, htotal] at hsplit
    obtain ⟨m, hm⟩ := hs2
    refine ⟨(Finset.univ.filter fun c : {c : S.Corner // S.cornerVertex c = v} ↦
      (c.val.1 : Φ.Face) ∈ Ψ).card - m, ?_⟩
    omega
  have hncard_eq : {w : V | G.Adj v w ∧ s(v, w) ∈ Φ.faceSumEdges Ψ}.ncard = S1.card := by
    have hset : {w : V | G.Adj v w ∧ s(v, w) ∈ Φ.faceSumEdges Ψ} =
        ↑(Finset.univ.filter fun w : V ↦ G.Adj v w ∧ s(v, w) ∈ Φ.faceSumEdges Ψ) := by
      ext w; simp
    rw [hset, Set.ncard_coe_finset]
    refine Finset.card_bij
      (fun w hw ↦ ⟨(⟨(v, w), (Finset.mem_filter.mp hw).2.1⟩ : G.Dart), rfl⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcount1_iff _).mpr (Finset.mem_filter.mp hw).2.2⟩)
      (fun w₁ _ w₂ _ h ↦ congrArg (fun x : (S.vertexLink v).V ↦ (x.val : G.Dart).snd) h)
      (fun e he ↦ ⟨(e.val : G.Dart).snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by
          have hf : (e.val : G.Dart).fst = v := e.property
          have hadj := (e.val : G.Dart).adj; rwa [hf] at hadj,
        by
          have hf : (e.val : G.Dart).fst = v := e.property
          have hm := (hcount1_iff e).mp (Finset.mem_filter.mp he).2
          change s((e.val : G.Dart).fst, (e.val : G.Dart).snd) ∈ Φ.faceSumEdges Ψ at hm
          rwa [hf] at hm⟩,
        Subtype.ext (Dart.ext _ _ (Prod.ext e.property.symm rfl))⟩)
  rwa [hncard_eq]

/-- Every finite simple graph with at least one edge and no degree-`1` vertices contains a simple
cycle. -/
private lemma exists_isCycle_of_nonempty_edgeSet_of_min_deg_two
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hne : H.edgeSet.Nonempty)
    (hdeg : ∀ u : W, (∃ w, H.Adj u w) → 2 ≤ {w : W | H.Adj u w}.ncard) :
    ∃ (u : W) (Q : H.Walk u u), Q.IsCycle := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : H.Adj u₀ v₀ := H.mem_edgeSet.mp he₀
    have hcard_ge2 : 2 ≤ Fintype.card W := by
      have hpair : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair huv₀.ne
      exact hpair ▸ Finset.card_le_univ _
    let S : Finset (Fin (Fintype.card W + 1)) :=
      Finset.univ.filter fun n ↦ ∃ (a b : W) (p : H.Walk a b), p.IsPath ∧ p.length = n.val
    have h1_mem : (⟨1, by omega⟩ : Fin (Fintype.card W + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, v₀, huv₀.toWalk,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [huv₀.ne]), rfl⟩
    obtain ⟨a, b, p, hp, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, h1_mem⟩)).2
    have hlen_pos : 1 ≤ p.length := by
      have hle := Finset.le_max' S ⟨1, by omega⟩ h1_mem
      change 1 ≤ (S.max' ⟨_, h1_mem⟩).val at hle; omega
    have hnot_ext : ∀ w : W, H.Adj b w → w ∈ p.support := fun w hbw ↦ by
      by_contra hnot
      have hp' : (p.append hbw.toWalk).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        have htail : (hbw.toWalk).support.tail = [w] := rfl
        rw [htail, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton w, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        exact hnot (hy ▸ hxy ▸ hx)
      have hlen_le : p.length + 1 ≤ Fintype.card W := by
        have hcard := List.Nodup.length_le_card hp'.support_nodup
        rw [Walk.length_support, Walk.length_append] at hcard
        change p.length + 1 + 1 ≤ Fintype.card W at hcard; omega
      let n' : Fin (Fintype.card W + 1) := ⟨p.length + 1, by omega⟩
      have hn'_mem : n' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, a, w, p.append hbw.toWalk, hp', Walk.length_append p hbw.toWalk⟩
      have hle := Finset.le_max' S n' hn'_mem
      change p.length + 1 ≤ (S.max' ⟨_, h1_mem⟩).val at hle; omega
    have hlen_darts : p.darts.length = p.length := Walk.length_darts p
    have hb_prev_adj : H.Adj (p.getVert (p.length - 1)) b := by
      have hadj := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rwa [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at hadj
    let prev := p.getVert (p.length - 1)
    have hdeg2 : 2 ≤ {w : W | H.Adj b w}.ncard := hdeg b ⟨prev, hb_prev_adj.symm⟩
    have hfin : {w : W | H.Adj b w} = ↑(Finset.univ.filter fun w : W ↦ H.Adj b w) := by
      ext w; simp
    rw [hfin, Set.ncard_coe_finset] at hdeg2
    have hprev_mem : prev ∈ Finset.univ.filter (fun w : W ↦ H.Adj b w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_prev_adj.symm⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < ((Finset.univ.filter fun w : W ↦ H.Adj b w).erase prev).card by
        rw [Finset.card_erase_of_mem hprev_mem]; omega)
    have hw_ne : w ≠ prev := (Finset.mem_erase.mp hw).1
    have hbw : H.Adj b w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
    have hw_supp : w ∈ p.support := hnot_ext w hbw
    let q : H.Walk w b := p.dropUntil w hw_supp
    have hq_path : q.IsPath := hp.dropUntil hw_supp
    have hp_decomp : (p.takeUntil w hw_supp).append q = p := Walk.take_spec p hw_supp
    have hq_len_ge2 : 2 ≤ q.length := by
      by_cases hq0 : q.length = 0
      · exact (hbw.ne (Walk.eq_of_length_eq_zero hq0).symm).elim
      · by_cases hq1 : q.length = 1
        · exfalso
          have hplen : (p.takeUntil w hw_supp).length + q.length = p.length := by
            rw [← Walk.length_append, hp_decomp]
          have hgv := Walk.getVert_append (p.takeUntil w hw_supp) q (p.length - 1)
          rw [hp_decomp] at hgv
          have hnot_lt : ¬ p.length - 1 < (p.takeUntil w hw_supp).length := by omega
          rw [ite_eq_right hnot_lt, show p.length - 1 - (p.takeUntil w hw_supp).length = 0 by omega,
            Walk.getVert_zero] at hgv
          exact hw_ne hgv.symm
        · omega
    refine ⟨w, q.concat hbw, ?_⟩
    rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨by
      rw [Walk.dropLast_concat, Walk.isPath_def, Walk.support_copy]
      exact hq_path.support_nodup, ?_⟩
    rw [Walk.length_concat]; omega

/-- Any nonempty edge set `Φ.faceSumEdges Ψ` contains the edge set of a simple cycle `Q` in `G`. -/
private lemma exists_cycle_subset_faceSumEdges {Ψ : Set Φ.Face}
    (hne : (Φ.faceSumEdges Ψ).Nonempty) :
    ∃ (u : V) (Q : G.Walk u u), Q.IsCycle ∧ {e | e ∈ Q.edges} ⊆ Φ.faceSumEdges Ψ := by
  let _ : Finite V := Φ.finite_vertex
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (Φ.faceSumEdges Ψ)
  have hH_le : H ≤ G := fun a b hab ↦
    G.mem_edgeSet.mp (Φ.mem_faceSumEdges_iff.mp ((SimpleGraph.fromEdgeSet_adj _).mp hab).1).1
  have hH_edge : H.edgeSet = Φ.faceSumEdges Ψ := by
    ext e; induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (G.mem_edgeSet.mp (Φ.mem_faceSumEdges_iff.mp h).1).ne⟩⟩
  have hdeg : ∀ u : V, (∃ w, H.Adj u w) → 2 ≤ {w : V | H.Adj u w}.ncard := by
    intro u ⟨w₀, hw₀⟩
    have hset_eq : {w : V | H.Adj u w} = {w : V | G.Adj u w ∧ s(u, w) ∈ Φ.faceSumEdges Ψ} := by
      ext w; simp only [Set.mem_ofPred_eq, H, SimpleGraph.fromEdgeSet_adj]
      exact ⟨fun ⟨hm, _⟩ ↦ ⟨G.mem_edgeSet.mp (Φ.mem_faceSumEdges_iff.mp hm).1, hm⟩,
        fun ⟨hadj, hm⟩ ↦ ⟨hm, hadj.ne⟩⟩
    rw [hset_eq]
    obtain ⟨k, hk⟩ := Φ.even_ncard_incident_faceSumEdges Ψ u
    have hpos : 0 < {w : V | G.Adj u w ∧ s(u, w) ∈ Φ.faceSumEdges Ψ}.ncard := by
      rw [← hset_eq]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hw₀⟩
    omega
  obtain ⟨u, Q_H, hQ_H⟩ :=
    exists_isCycle_of_nonempty_edgeSet_of_min_deg_two (hH_edge.symm ▸ hne) hdeg
  let hom : H →g G := ⟨id, fun hab ↦ hH_le hab⟩
  have hhom_coe : (hom : V → V) = id := rfl
  have hQ_G : (Q_H.map hom).IsCycle := by
    rw [Walk.isCycle_iff_isPath_dropLast_and_le_length] at hQ_H ⊢
    refine ⟨?_, by rw [Walk.length_map]; exact hQ_H.2⟩
    rw [Walk.isPath_def]
    have hne_nil : ¬ Q_H.Nil := fun h ↦ by have := Walk.length_eq_zero_iff.mpr h; omega
    have hne_map : ¬ (Q_H.map hom).Nil := fun h ↦ by
      have := Walk.length_eq_zero_iff.mpr h; rw [Walk.length_map] at this; omega
    rw [Walk.support_dropLast hne_map, Walk.support_map, hhom_coe, List.map_id,
      ← Walk.support_dropLast hne_nil]
    exact hQ_H.1.support_nodup
  refine ⟨u, Q_H.map hom, hQ_G, fun e he ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hmem : Sym2.map hom e' = e' := by induction e' using Sym2.ind with | _ a b => rfl
  rw [hmem, ← hH_edge]
  exact Walk.edges_subset_edgeSet Q_H he'

end SymmDiffAndEulerian

/-! ### Separating Cycles and Planar Facial-Distance Menger Duality -/

section PlanarFacialDistanceDuality

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- Given a set of faces `Ψ : Set Φ.Face`, `Φ.faceRegion Ψ` is the set of vertices incident to at
least one face in `Ψ`. -/
def faceRegion (Ψ : Set Φ.Face) : Set V :=
  {v : V | ∃ f ∈ Ψ, v ∈ Φ.faceVertices f}

theorem mem_faceRegion_iff {Ψ : Set Φ.Face} {v : V} :
    v ∈ Φ.faceRegion Ψ ↔ ∃ f ∈ Ψ, v ∈ Φ.faceVertices f := Iff.rfl

/-- If a vertex `v` is not incident to any edge in `Φ.faceSumEdges Ψ`, then either every face
containing `v` belongs to `Ψ`, or no face containing `v` belongs to `Ψ`. -/
private lemma mem_faceRegion_iff_of_mem_faceVertices_of_not_boundary
    {Ψ : Set Φ.Face} {v : V} {f₀ : Φ.Face}
    (hv_f₀ : v ∈ Φ.faceVertices f₀)
    (hnot_bdry : ∀ e ∈ Φ.faceSumEdges Ψ, v ∉ e) :
    v ∈ Φ.faceRegion Ψ ↔ f₀ ∈ Ψ := by
  classical
  let S := Φ.toSurfaceModel
  have hsame_edge : ∀ c₁ c₂ : S.Corner,
      (S.outgoing c₁ : G.Dart).edge = (S.outgoing c₂ : G.Dart).edge →
      (S.outgoing c₁ : G.Dart).edge ∉ Φ.faceSumEdges Ψ →
      ((c₁.1 : Φ.Face) ∈ Ψ ↔ (c₂.1 : Φ.Face) ∈ Ψ) := fun c₁ c₂ heq hnot ↦ by
    constructor <;> intro hm
    · by_contra hm2
      exact hnot ((Φ.mem_faceSumEdges_iff_exists_corners).mpr
        ⟨(S.outgoing c₁ : G.Dart).edge_mem, c₁, c₂, rfl, heq.symm, hm, hm2⟩)
    · by_contra hm1
      exact hnot ((Φ.mem_faceSumEdges_iff_exists_corners).mpr
        ⟨(S.outgoing c₁ : G.Dart).edge_mem, c₂, c₁, heq.symm, rfl, hm, hm1⟩)
  have hnot_inc : ∀ d : G.Dart, d.fst = v → d.edge ∉ Φ.faceSumEdges Ψ := fun d hd hmem ↦
    hnot_bdry d.edge hmem (hd ▸ Sym2.mem_mk_left d.fst d.snd)
  have hcorner_eq : ∀ c₁ c₂ : S.Corner,
      S.cornerVertex c₁ = v → S.cornerVertex c₂ = v →
      ((c₁.1 : Φ.Face) ∈ Ψ ↔ (c₂.1 : Φ.Face) ∈ Ψ) := by
    intro c₁ c₂ hc₁ hc₂
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    let x₁ : (S.vertexLink v).V := (S.vertexLink v).src (⟨c₁, hc₁⟩, true)
    let x₂ : (S.vertexLink v).V := (S.vertexLink v).src (⟨c₂, hc₂⟩, true)
    obtain ⟨p⟩ := ((S.vertexLink v).preconnected_iff.mp
      ((S.vertexLink v).connected_iff.mp hconn).2) x₁ x₂
    have hpath : ∀ {a b : (S.vertexLink v).V} (q : (S.vertexLink v).Path a b)
        (ca cb : S.Corner),
        (S.outgoing ca : G.Dart).edge = (a.val : G.Dart).edge →
        (S.outgoing cb : G.Dart).edge = (b.val : G.Dart).edge →
        ((ca.1 : Φ.Face) ∈ Ψ ↔ (cb.1 : Φ.Face) ∈ Ψ) := by
      intro a b q
      induction q with
      | nil =>
        intro ca cb ha hb
        exact hsame_edge ca cb (ha.trans hb.symm) (ha.symm ▸ hnot_inc a.val a.property)
      | @cons w r q' d ih =>
        intro ca cb ha hb
        rcases d with ⟨⟨⟨cd, hcd⟩, false | true⟩, hd_src, hd_tgt⟩
        · have hsrc_eq : (S.outgoing (S.prevCorner cd) : G.Dart).edge = (w.val : G.Dart).edge := by
            have h1 : (S.incoming cd : G.Dart).symm = w.val :=
              (S.vertexLink_src_false ⟨cd, hcd⟩).symm.trans (congrArg Subtype.val hd_src)
            let di : G.Dart := S.incoming cd
            have hinc : (S.outgoing (S.prevCorner cd) : G.Dart) = di :=
              (S.incoming_eq_outgoing_prevCorner cd).symm
            rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h1
          have htgt_eq : (S.outgoing cd : G.Dart).edge = (r.val : G.Dart).edge :=
            congrArg Dart.edge
              ((S.vertexLink_src_true ⟨cd, hcd⟩).symm.trans (congrArg Subtype.val hd_tgt))
          have h1 := ih ca (S.prevCorner cd) ha hsrc_eq
          rw [S.prevCorner_fst] at h1
          exact h1.trans
            (hsame_edge cd cb (htgt_eq.trans hb.symm) (htgt_eq.symm ▸ hnot_inc r.val r.property))
        · have hsrc_eq : (S.outgoing cd : G.Dart).edge = (w.val : G.Dart).edge :=
            congrArg Dart.edge
              ((S.vertexLink_src_true ⟨cd, hcd⟩).symm.trans (congrArg Subtype.val hd_src))
          have htgt_eq : (S.outgoing (S.prevCorner cd) : G.Dart).edge = (r.val : G.Dart).edge := by
            have h1 : (S.incoming cd : G.Dart).symm = r.val :=
              (S.vertexLink_src_false ⟨cd, hcd⟩).symm.trans (congrArg Subtype.val hd_tgt)
            let di : G.Dart := S.incoming cd
            have hinc : (S.outgoing (S.prevCorner cd) : G.Dart) = di :=
              (S.incoming_eq_outgoing_prevCorner cd).symm
            rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h1
          have h1 := ih ca cd ha hsrc_eq
          have h2 := hsame_edge (S.prevCorner cd) cb (htgt_eq.trans hb.symm)
            (htgt_eq.symm ▸ hnot_inc r.val r.property)
          rw [S.prevCorner_fst] at h2
          exact h1.trans h2
    exact hpath p c₁ c₂
      (congrArg Dart.edge (S.vertexLink_src_true ⟨c₁, hc₁⟩).symm)
      (congrArg Dart.edge (S.vertexLink_src_true ⟨c₂, hc₂⟩).symm)
  obtain ⟨i₀, hi₀⟩ := Φ.mem_faceVertices_iff.mp hv_f₀
  have hc₀ : S.cornerVertex ⟨f₀, i₀⟩ = v :=
    (S.src_outgoing ⟨f₀, i₀⟩).symm.trans ((congrArg (fun d : G.Dart ↦ d.fst)
      (S.outgoing_def ⟨f₀, i₀⟩)).trans hi₀)
  constructor
  · rintro ⟨f, hfΨ, hvf⟩
    obtain ⟨i, hi⟩ := Φ.mem_faceVertices_iff.mp hvf
    have hc : S.cornerVertex ⟨f, i⟩ = v :=
      (S.src_outgoing ⟨f, i⟩).symm.trans ((congrArg (fun d : G.Dart ↦ d.fst)
        (S.outgoing_def ⟨f, i⟩)).trans hi)
    exact (hcorner_eq ⟨f, i⟩ ⟨f₀, i₀⟩ hc hc₀).mp hfΨ
  · exact fun hf₀ ↦ ⟨f₀, hf₀, hv_f₀⟩

/-- A simple cycle `Q` in `G - x - y` *separates `x` in its interior from `y` on the exterior face
`f_ext`* if `Q` is a simple cycle avoiding `x` and `y`, and there exists an interior face region
`Ψ : Set Φ.Face` bounded by `Q` (`f_ext ∉ Ψ` and `Φ.faceSumEdges Ψ = {e | e ∈ Q.edges}`) such that
every face incident to `x` lies in `Ψ` and every face incident to `y` lies outside `Ψ`. -/
def IsSeparatingCycle (f_ext : Φ.Face) (x y : V) {u : V} (Q : G.Walk u u) : Prop :=
  Q.IsCycle ∧ x ∉ Q.support ∧ y ∉ Q.support ∧
    ∃ Ψ : Set Φ.Face, f_ext ∉ Ψ ∧ Φ.faceSumEdges Ψ = {e | e ∈ Q.edges} ∧
      (∀ f : Φ.Face, x ∈ Φ.faceVertices f → f ∈ Ψ) ∧
      (∀ f : Φ.Face, y ∈ Φ.faceVertices f → f ∉ Ψ)

theorem isSeparatingCycle_def (f_ext : Φ.Face) (x y : V) {u : V} (Q : G.Walk u u) :
    Φ.IsSeparatingCycle f_ext x y Q =
      (Q.IsCycle ∧ x ∉ Q.support ∧ y ∉ Q.support ∧
        ∃ Ψ : Set Φ.Face, f_ext ∉ Ψ ∧ Φ.faceSumEdges Ψ = {e | e ∈ Q.edges} ∧
          (∀ f : Φ.Face, x ∈ Φ.faceVertices f → f ∈ Ψ) ∧
          (∀ f : Φ.Face, y ∈ Φ.faceVertices f → f ∉ Ψ)) := (rfl)

@[simp, grind =]
theorem isSeparatingCycle_iff (f_ext : Φ.Face) (x y : V) {u : V} (Q : G.Walk u u) :
    Φ.IsSeparatingCycle f_ext x y Q ↔
      Q.IsCycle ∧ x ∉ Q.support ∧ y ∉ Q.support ∧
        ∃ Ψ : Set Φ.Face, f_ext ∉ Ψ ∧ Φ.faceSumEdges Ψ = {e | e ∈ Q.edges} ∧
          (∀ f : Φ.Face, x ∈ Φ.faceVertices f → f ∈ Ψ) ∧
          (∀ f : Φ.Face, y ∈ Φ.faceVertices f → f ∉ Ψ) := Iff.rfl

/-- In a connected closed surface embedding `Φ` with `f_ext ∉ Ψ` and
`Φ.faceSumEdges Ψ = {e | e ∈ Q.edges}`, the interior face set `Ψ` is uniquely determined by `Q`
and `f_ext`. -/
theorem eq_of_faceSumEdges_eq_of_notMem
    {f_ext : Φ.Face} {Ψ₁ Ψ₂ : Set Φ.Face}
    (hf₁ : f_ext ∉ Ψ₁) (hf₂ : f_ext ∉ Ψ₂)
    (hsum : Φ.faceSumEdges Ψ₁ = Φ.faceSumEdges Ψ₂) : Ψ₁ = Ψ₂ := by
  have hempty : Φ.faceSumEdges (symmDiff Ψ₁ Ψ₂) = ∅ := by
    rw [Φ.faceSumEdges_symmDiff, hsum, symmDiff_self, Set.bot_eq_empty]
  rcases (Φ.faceSumEdges_eq_empty_iff (symmDiff Ψ₁ Ψ₂)).mp hempty with h0 | huniv
  · exact symmDiff_eq_bot.mp h0
  · exfalso
    have hmem : f_ext ∈ symmDiff Ψ₁ Ψ₂ := huniv ▸ trivial
    rw [Set.mem_symmDiff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hf₁ h1
    · exact hf₂ h2

/-- When `y ∈ Φ.faceVertices f_ext`, a simple cycle `Q` avoiding `x` and `y` with
`Φ.faceSumEdges Ψ = {e | e ∈ Q.edges}` and `f_ext ∉ Ψ` automatically places every face containing
`y` outside `Ψ`, and places every face containing `x` inside `Ψ` as soon as at least one face
containing `x` lies in `Ψ`. -/
theorem isSeparatingCycle_of_face_witness {f_ext : Φ.Face} {x y u : V} {Q : G.Walk u u}
    (hQ : Q.IsCycle) (hx : x ∉ Q.support) (hy : y ∉ Q.support)
    (hy_ext : y ∈ Φ.faceVertices f_ext)
    {Ψ : Set Φ.Face} (hf_ext : f_ext ∉ Ψ) (hΨ : Φ.faceSumEdges Ψ = {e | e ∈ Q.edges})
    {f_x : Φ.Face} (hx_fx : x ∈ Φ.faceVertices f_x) (hfx_Ψ : f_x ∈ Ψ) :
    Φ.IsSeparatingCycle f_ext x y Q := by
  have hx_not_e : ∀ e ∈ Φ.faceSumEdges Ψ, x ∉ e := by
    rw [hΨ]; intro e he hxe; exact hx (Q.mem_support_of_mem_edges he hxe)
  have hy_not_e : ∀ e ∈ Φ.faceSumEdges Ψ, y ∉ e := by
    rw [hΨ]; intro e he hye; exact hy (Q.mem_support_of_mem_edges he hye)
  refine ⟨hQ, hx, hy, Ψ, hf_ext, hΨ, fun f hxf ↦ ?_, fun f hyf hfΨ ↦ ?_⟩
  · exact (Φ.mem_faceRegion_iff_of_mem_faceVertices_of_not_boundary hxf hx_not_e).mp
      ⟨f_x, hfx_Ψ, hx_fx⟩
  · exact hf_ext ((Φ.mem_faceRegion_iff_of_mem_faceVertices_of_not_boundary hy_ext hy_not_e).mp
      ⟨f, hfΨ, hyf⟩)

/-- Any face chain `L` from `x` to `y` must visit at least one vertex of `Q` for every separating
cycle `Q` between `x` and `y`. -/
theorem exists_mem_faceChain_and_support_of_isSeparatingCycle
    {f_ext : Φ.Face} {x y u : V} {Q : G.Walk u u}
    (hsep : Φ.IsSeparatingCycle f_ext x y Q)
    {L : List Φ.Face} (hL : Φ.IsFaceChain x y L) :
    ∃ (k : ℕ) (hk : k < L.length) (z : V), z ∈ Φ.faceVertices L[k] ∧ z ∈ Q.support := by
  obtain ⟨_, hxQ, _, Ψ, _, hΨ, hx_in, hy_out⟩ := hsep
  obtain ⟨hne, hx_head, hy_last, hadj⟩ := (Φ.isFaceChain_iff x y L).mp hL
  have h0_in : L[0]'(List.length_pos_of_ne_nil hne) ∈ Ψ := by
    rw [← List.head_eq_getElem_zero hne]; exact hx_in _ hx_head
  have hlast_out : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) ∉ Ψ := by
    rw [← List.getLast_eq_getElem hne]; exact hy_out _ hy_last
  by_contra hnone; push Not at hnone
  have hall_in : ∀ (k : ℕ) (hk : k < L.length), L[k]'hk ∈ Ψ := by
    intro k; induction k with
    | zero => intro _; exact h0_in
    | succ k ih =>
      intro hk
      obtain ⟨z, hz1, hz2⟩ := hadj k hk
      have hz_not_e : ∀ e ∈ Φ.faceSumEdges Ψ, z ∉ e := by
        rw [hΨ]; intro e he hze
        exact hnone k (by omega) z hz1 (Q.mem_support_of_mem_edges he hze)
      exact (Φ.mem_faceRegion_iff_of_mem_faceVertices_of_not_boundary hz2 hz_not_e).mp
        ⟨L[k]'(by omega), ih (by omega), hz1⟩
  exact hlast_out (hall_in (L.length - 1) (by have := List.length_pos_of_ne_nil hne; omega))

/-- Predicate asserting the existence of `k` pairwise vertex-disjoint simple cycles in `G - x - y`
that each separate `x` (in their interior) from `y` (in their exterior relative to `f_ext`). -/
def HasDisjointSeparatingCycles (f_ext : Φ.Face) (x y : V) (k : ℕ) : Prop :=
  ∃ (base : Fin k → V) (cyc : ∀ i, G.Walk (base i) (base i)),
    Pairwise (fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}) ∧
    ∀ i : Fin k, Φ.IsSeparatingCycle f_ext x y (cyc i)

theorem hasDisjointSeparatingCycles_def (f_ext : Φ.Face) (x y : V) (k : ℕ) :
    Φ.HasDisjointSeparatingCycles f_ext x y k =
      (∃ (base : Fin k → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        Pairwise (fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}) ∧
        ∀ i : Fin k, Φ.IsSeparatingCycle f_ext x y (cyc i)) := (rfl)

@[simp, grind =]
theorem hasDisjointSeparatingCycles_iff (f_ext : Φ.Face) (x y : V) (k : ℕ) :
    Φ.HasDisjointSeparatingCycles f_ext x y k ↔
      ∃ (base : Fin k → V) (cyc : ∀ i, G.Walk (base i) (base i)),
        Pairwise (fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support}) ∧
        ∀ i : Fin k, Φ.IsSeparatingCycle f_ext x y (cyc i) := Iff.rfl

theorem hasDisjointSeparatingCycles_zero (f_ext : Φ.Face) (x y : V) :
    Φ.HasDisjointSeparatingCycles f_ext x y 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- **Upper bound on separating cycles (`k + 1 ≤ Φ.facialDist x y`)**:
if `G - x - y` contains `k` pairwise vertex-disjoint cycles separating `x` from `y` relative to
`f_ext`, then `k + 1 ≤ Φ.facialDist x y`. -/
theorem succ_le_facialDist_of_separating_cycles
    {f_ext : Φ.Face} {x y : V} (hxy : x ≠ y) {k : ℕ}
    (hcyc : Φ.HasDisjointSeparatingCycles f_ext x y k) :
    k + 1 ≤ Φ.facialDist x y := by
  classical
  obtain ⟨base, cyc, hdisj, hsep⟩ := hcyc
  let Ψ : Fin k → Set Φ.Face := fun i ↦ (hsep i).2.2.2.choose
  have hΨ_spec : ∀ i : Fin k,
      f_ext ∉ Ψ i ∧ Φ.faceSumEdges (Ψ i) = {e | e ∈ (cyc i).edges} ∧
        (∀ f : Φ.Face, x ∈ Φ.faceVertices f → f ∈ Ψ i) ∧
        (∀ f : Φ.Face, y ∈ Φ.faceVertices f → f ∉ Ψ i) :=
    fun i ↦ (hsep i).2.2.2.choose_spec
  let φ : V → ℕ := fun v ↦
    if v = x then 0 else (Finset.univ.filter fun i : Fin k ↦ v ∉ Φ.faceRegion (Ψ i)).card + 1
  have hx_zero : φ x = 0 := by simp [φ]
  have hy_val : φ y = k + 1 := by
    simp only [φ, Ne.symm hxy, ↓reduceIte]
    have hy_none : ∀ i : Fin k, y ∉ Φ.faceRegion (Ψ i) :=
      fun i ⟨f, hfΨ, hyf⟩ ↦ (hΨ_spec i).2.2.2 f hyf hfΨ
    have hall : (Finset.univ.filter fun i : Fin k ↦ y ∉ Φ.faceRegion (Ψ i)) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ hy_none i
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hlip : ∀ (f : Φ.Face) ⦃u v : V⦄,
      u ∈ Φ.faceVertices f → v ∈ Φ.faceVertices f → φ v ≤ φ u + 1 := by
    intro f u v hu hv
    by_cases hvx : v = x
    · subst hvx; simp [φ]
    by_cases hux : u = x
    · subst hux; simp only [φ, ↓reduceIte, hvx, zero_add]
      have hv_all : ∀ i : Fin k, v ∈ Φ.faceRegion (Ψ i) := fun i ↦
        ⟨f, (hΨ_spec i).2.2.1 f hu, hv⟩
      rw [show (Finset.univ.filter fun i : Fin k ↦ v ∉ Φ.faceRegion (Ψ i)) = ∅ by
        ext i; simp [hv_all i]]
      simp
    · simp only [φ, hux, hvx, ↓reduceIte]
      set Su := Finset.univ.filter fun i : Fin k ↦ u ∉ Φ.faceRegion (Ψ i)
      set Sv := Finset.univ.filter fun i : Fin k ↦ v ∉ Φ.faceRegion (Ψ i)
      suffices hcard : Sv.card ≤ Su.card + 1 by omega
      have hdiff_sub : ∀ i ∈ Sv \ Su, u ∈ (cyc i).support := by
        intro i hi
        have hv_not : v ∉ Φ.faceRegion (Ψ i) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hu_in : u ∈ Φ.faceRegion (Ψ i) := by
          have h := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_filter] at h; push Not at h
          exact h (Finset.mem_univ i)
        have hf_not : f ∉ Ψ i := fun hfΨ ↦ hv_not ⟨f, hfΨ, hv⟩
        by_contra hu_not_cyc
        have hu_not_e : ∀ e ∈ Φ.faceSumEdges (Ψ i), u ∉ e := by
          rw [(hΨ_spec i).2.1]; intro e he hue
          exact hu_not_cyc ((cyc i).mem_support_of_mem_edges he hue)
        exact hf_not
          ((Φ.mem_faceRegion_iff_of_mem_faceVertices_of_not_boundary hu hu_not_e).mp hu_in)
      have hcard_le1 : (Sv \ Su).card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (hdiff_sub i₁ hi₁) (hdiff_sub i₂ hi₂)
      have hunion : Sv ⊆ (Sv \ Su) ∪ Su := fun i hi ↦ by
        by_cases hi' : i ∈ Su
        · exact Finset.mem_union_right _ hi'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)
      calc Sv.card ≤ ((Sv \ Su) ∪ Su).card := Finset.card_le_card hunion
        _ ≤ (Sv \ Su).card + Su.card := Finset.card_union_le _ _
        _ ≤ 1 + Su.card := Nat.add_le_add_right hcard_le1 _
        _ = Su.card + 1 := Nat.add_comm _ _
  have hle := Φ.le_facialDist_of_lipschitz hxy hx_zero hlip
  rwa [hy_val] at hle

/-- **Existence of `Φ.facialDist x y - 1` disjoint separating cycles in genus `0`**:
if `Φ.genus = 0`, `x ≠ y`, and `y ∈ Φ.faceVertices f_ext`, then there exist `Φ.facialDist x y - 1`
pairwise vertex-disjoint simple cycles in `G - x - y` that each separate `x` from `y` relative to
`f_ext`. -/
theorem exists_separating_cycles_of_genus_zero
    (hg : Φ.genus = 0) {f_ext : Φ.Face} {x y : V} (hxy : x ≠ y)
    (hy_ext : y ∈ Φ.faceVertices f_ext) :
    Φ.HasDisjointSeparatingCycles f_ext x y (Φ.facialDist x y - 1) := by
  classical
  let _ : Finite V := Φ.finite_vertex
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  set r := Φ.facialDist x y - 1
  have hq_pos : 1 ≤ Φ.facialDist x y := Φ.facialDist_pos hxy
  let Ω : Fin r → Set Φ.Face :=
    fun i ↦ {f : Φ.Face | ∀ w ∈ Φ.faceVertices f, Φ.facialLayer x w ≤ i.val + 1}
  have hf_ext_not_Ω : ∀ i : Fin r, f_ext ∉ Ω i := fun i hmem ↦ by
    have hy_layer : Φ.facialLayer x y ≤ i.val + 1 := hmem y hy_ext
    rw [Φ.facialLayer_of_ne (Ne.symm hxy)] at hy_layer; omega
  have hx_faces_in_Ω : ∀ (i : Fin r) (f : Φ.Face), x ∈ Φ.faceVertices f → f ∈ Ω i := by
    intro i f hxf w hwf
    have h1 := Φ.facialLayer_le_add_one_of_mem_faceVertices (x := x) hxf hwf
    rw [Φ.facialLayer_self, zero_add] at h1; omega
  have hbdry_layer : ∀ (i : Fin r) (e : Sym2 V), e ∈ Φ.faceSumEdges (Ω i) →
      ∀ v ∈ e, Φ.facialLayer x v = i.val + 1 := by
    intro i e he v hve
    obtain ⟨_, c₁, c₂, h1, h2, hΩ1, hΩ2⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
    have hmem_fv : ∀ c : Φ.toSurfaceModel.Corner, (Φ.toSurfaceModel.outgoing c).edge = e →
        v ∈ Φ.faceVertices c.1 := by
      rintro ⟨(f : Φ.Face), (k : Fin (Φ.sides f))⟩ hc
      have hout : (Φ.toSurfaceModel.outgoing ⟨f, k⟩ : G.Dart) = Φ.side f k :=
        Φ.toSurfaceModel.outgoing_def ⟨f, k⟩
      have hve' : v ∈ (Φ.side f k).edge := by
        rw [← congrArg Dart.edge hout, hc]; exact hve
      rcases Sym2.mem_iff.mp hve' with rfl | rfl
      · exact Φ.mem_faceVertices_iff.mpr ⟨k, rfl⟩
      · exact Φ.mem_faceVertices_iff.mpr
          ⟨finRotate (Φ.sides f) k, (Φ.tgt_side f k).symm⟩
    have hle : Φ.facialLayer x v ≤ i.val + 1 := hΩ1 v (hmem_fv c₁ h1)
    by_contra hne_eq
    apply hΩ2; intro w hwf2
    have hw_le := Φ.facialLayer_le_add_one_of_mem_faceVertices (x := x) (hmem_fv c₂ h2) hwf2
    omega
  have hex_cycle_at : ∀ i : Fin r,
      ∃ (u : V) (Q : G.Walk u u),
        (∀ v ∈ Q.support, Φ.facialLayer x v = i.val + 1) ∧
        Φ.IsSeparatingCycle f_ext x y Q := by
    intro i
    obtain ⟨L₀, hL₀⟩ := Φ.exists_isFaceChain hxy
    obtain ⟨hne₀, hx_fx, -, -⟩ := (Φ.isFaceChain_iff x y L₀).mp hL₀
    let f_x : Φ.Face := L₀.head hne₀
    suffices hind : ∀ (m : ℕ) (Ψ : Set Φ.Face),
        (Φ.faceSumEdges Ψ).ncard = m →
        f_ext ∉ Ψ → f_x ∈ Ψ →
        Φ.faceSumEdges Ψ ⊆ Φ.faceSumEdges (Ω i) →
        ∃ (u : V) (Q : G.Walk u u),
          (∀ v ∈ Q.support, Φ.facialLayer x v = i.val + 1) ∧
          Φ.IsSeparatingCycle f_ext x y Q by
      exact hind (Φ.faceSumEdges (Ω i)).ncard (Ω i) rfl (hf_ext_not_Ω i)
        (hx_faces_in_Ω i f_x hx_fx) subset_rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro Ψ hcard hf_ext hfx hsub
      have hne_bdry : (Φ.faceSumEdges Ψ).Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]; intro hemp
        rcases (Φ.faceSumEdges_eq_empty_iff Ψ).mp hemp with h0 | huniv
        · exact (h0 ▸ hfx : f_x ∈ (∅ : Set Φ.Face))
        · exact hf_ext (huniv ▸ trivial)
      obtain ⟨u, Q, hQ_cyc, hQ_sub⟩ := Φ.exists_cycle_subset_faceSumEdges hne_bdry
      have hQ_layer : ∀ v ∈ Q.support, Φ.facialLayer x v = i.val + 1 := by
        intro v hv
        have hlen_pos : 0 < Q.length := by have := hQ_cyc.three_le_length; omega
        obtain ⟨e, heQ, hve⟩ : ∃ e ∈ Q.edges, v ∈ e := by
          have hsupp : Q.support = Q.support.dropLast ++ [u] := by
            have hne_s : Q.support ≠ [] := Walk.support_ne_nil Q
            have hlast : Q.support.getLast hne_s = u := Walk.getLast_support Q
            conv_lhs => rw [← List.dropLast_append_getLast hne_s, hlast]
          rw [hsupp, List.mem_append, List.mem_singleton] at hv
          rcases hv with hdrop | rfl
          · obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hdrop
            have hk_p : k < Q.length := by
              rw [List.length_dropLast, Walk.length_support] at hk; omega
            let d := Q.darts[k]'(by rw [Walk.length_darts]; exact hk_p)
            have hfst : d.fst = v := by
              have h1 := congrArg (fun z : G.Dart ↦ z.fst)
                (Walk.darts_getElem_eq_getVert (p := Q) k (by rw [Walk.length_darts]; exact hk_p))
              rw [List.getElem_dropLast] at hvk
              exact h1.trans ((Walk.getVert_eq_support_getElem Q (by omega)).trans hvk)
            exact ⟨d.edge, by rw [Walk.edges, List.mem_map]; exact ⟨d, List.getElem_mem _, rfl⟩,
              hfst ▸ Sym2.mem_mk_left _ _⟩
          · let d := Q.darts[0]'(by rw [Walk.length_darts]; exact hlen_pos)
            have hfst : d.fst = v :=
              (congrArg (fun z : G.Dart ↦ z.fst)
                (Walk.darts_getElem_eq_getVert (p := Q) 0
                  (by rw [Walk.length_darts]; exact hlen_pos))).trans (Walk.getVert_zero Q)
            exact ⟨d.edge, by rw [Walk.edges, List.mem_map]; exact ⟨d, List.getElem_mem _, rfl⟩,
              hfst ▸ Sym2.mem_mk_left _ _⟩
        exact hbdry_layer i e (hsub (hQ_sub heQ)) v hve
      have hx_not_Q : x ∉ Q.support := fun hxQ ↦ by
        have hl := hQ_layer x hxQ; rw [Φ.facialLayer_self] at hl; omega
      have hy_not_Q : y ∉ Q.support := fun hyQ ↦ by
        have hl := hQ_layer y hyQ; rw [Φ.facialLayer_of_ne (Ne.symm hxy)] at hl; omega
      obtain ⟨Ψ_Q0, hΨ_Q0⟩ := Φ.exists_faceSumEdges_eq_of_isCycle_of_genus_zero hg hQ_cyc
      let Ψ_Q : Set Φ.Face := if f_ext ∈ Ψ_Q0 then Ψ_Q0ᶜ else Ψ_Q0
      have hf_ext_not_Q : f_ext ∉ Ψ_Q := by
        dsimp only [Ψ_Q]; split_ifs with h
        · exact fun hc ↦ hc h
        · exact h
      have hΨ_Q_edges : Φ.faceSumEdges Ψ_Q = {e | e ∈ Q.edges} := by
        dsimp only [Ψ_Q]; split_ifs
        · rw [Φ.faceSumEdges_compl, hΨ_Q0]
        · exact hΨ_Q0
      by_cases hfx_Q : f_x ∈ Ψ_Q
      · exact ⟨u, Q, hQ_layer,
          Φ.isSeparatingCycle_of_face_witness hQ_cyc hx_not_Q hy_not_Q hy_ext
            hf_ext_not_Q hΨ_Q_edges hx_fx hfx_Q⟩
      · let Ψ' : Set Φ.Face := symmDiff Ψ Ψ_Q
        have hf_ext_not_Ψ' : f_ext ∉ Ψ' := by rw [Set.mem_symmDiff]; tauto
        have hfx_Ψ' : f_x ∈ Ψ' := by rw [Set.mem_symmDiff]; exact .inl ⟨hfx, hfx_Q⟩
        have hsum_Ψ' : Φ.faceSumEdges Ψ' = Φ.faceSumEdges Ψ \ {e | e ∈ Q.edges} := by
          rw [Φ.faceSumEdges_symmDiff, hΨ_Q_edges]
          ext e; rw [Set.mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ (h2 (hQ_sub h1)).elim, Or.inl⟩
        have hpos_e : 0 < Q.edges.length := by
          rw [Walk.length_edges]; have := hQ_cyc.three_le_length; omega
        let e₀ : Sym2 V := Q.edges[0]'hpos_e
        have he₀ : e₀ ∈ ({e | e ∈ Q.edges} : Set (Sym2 V)) := List.getElem_mem _
        have hcard_lt : (Φ.faceSumEdges Ψ').ncard < m := by
          rw [← hcard, hsum_Ψ']
          exact Set.ncard_lt_ncard
            ⟨Set.sdiff_subset, fun hsub' ↦ (hsub' (hQ_sub he₀)).2 he₀⟩
            (Set.toFinite _)
        exact ih (Φ.faceSumEdges Ψ').ncard hcard_lt Ψ' rfl hf_ext_not_Ψ' hfx_Ψ'
          (by rw [hsum_Ψ']; exact Set.sdiff_subset.trans hsub)
  refine ⟨fun i ↦ (hex_cycle_at i).choose, fun i ↦ (hex_cycle_at i).choose_spec.choose, ?_,
    fun i ↦ (hex_cycle_at i).choose_spec.choose_spec.2⟩
  intro i j hij
  refine Set.disjoint_left.mpr fun v hvi hvj ↦ ?_
  have hli := (hex_cycle_at i).choose_spec.choose_spec.1 v hvi
  have hlj := (hex_cycle_at j).choose_spec.choose_spec.1 v hvj
  exact hij (Fin.ext (by omega))

/-- **Planar facial-distance Menger duality**:
for any genus-`0` closed surface embedding `Φ : G.SurfaceEmbedding`, distinct vertices `x ≠ y`,
and exterior face `f_ext` with `y ∈ Φ.faceVertices f_ext`:
1. `{k : ℕ | Φ.HasDisjointSeparatingCycles f_ext x y k}` is nonempty and bounded above,
2. its supremum `r = sSup {k : ℕ | Φ.HasDisjointSeparatingCycles f_ext x y k}` is attained
   (`Φ.HasDisjointSeparatingCycles f_ext x y r`), and
3. `Φ.facialDist x y = r + 1`. -/
theorem facialDist_eq_succ_max_separating_cycles
    (hg : Φ.genus = 0) {f_ext : Φ.Face} {x y : V} (hxy : x ≠ y)
    (hy_ext : y ∈ Φ.faceVertices f_ext) :
    let S := {k : ℕ | Φ.HasDisjointSeparatingCycles f_ext x y k}
    S.Nonempty ∧ BddAbove S ∧
      Φ.HasDisjointSeparatingCycles f_ext x y (sSup S) ∧
      Φ.facialDist x y = sSup S + 1 := by
  intro S
  have hpos : 1 ≤ Φ.facialDist x y := Φ.facialDist_pos hxy
  have hbdd : BddAbove S := ⟨Φ.facialDist x y - 1, fun k hk ↦ by
    have hle := Φ.succ_le_facialDist_of_separating_cycles hxy hk; omega⟩
  have hmem_max : Φ.facialDist x y - 1 ∈ S :=
    Φ.exists_separating_cycles_of_genus_zero hg hxy hy_ext
  have hne : S.Nonempty := ⟨_, hmem_max⟩
  have hsup_eq : sSup S = Φ.facialDist x y - 1 :=
    le_antisymm
      (csSup_le hne fun k hk ↦ by
        have hle := Φ.succ_le_facialDist_of_separating_cycles hxy hk; omega)
      (le_csSup hbdd hmem_max)
  exact ⟨hne, hbdd, hsup_eq ▸ hmem_max, by omega⟩

end PlanarFacialDistanceDuality

end SimpleGraph.SurfaceEmbedding

namespace SimpleGraph

/-- Concrete `[Nontrivial]` witness for planar facial-distance Menger duality on $K_4$:
distinct vertices `0 ≠ 1` lie on a common face of `completeGraphFin4SurfaceEmbedding`, so for any
exterior face containing `1` the maximum number of disjoint separating cycles in $K_4 - 0 - 1$ is
`0` and `facialDist 0 1 = 0 + 1 = 1`. -/
theorem witness_planar_facialDist_completeGraphFin4 :
    let Φ := completeGraphFin4SurfaceEmbedding
    ∃ f_ext : Φ.Face, (1 : Fin 4) ∈ Φ.faceVertices f_ext ∧
      sSup {k : ℕ | Φ.HasDisjointSeparatingCycles f_ext 0 1 k} = 0 ∧
      Φ.facialDist 0 1 = sSup {k : ℕ | Φ.HasDisjointSeparatingCycles f_ext 0 1 k} + 1 := by
  let Φ := completeGraphFin4SurfaceEmbedding
  obtain ⟨f_ext, _, _, hy_ext⟩ :=
    Φ.exists_face_of_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
  obtain ⟨_, _, _, heq⟩ := Φ.facialDist_eq_succ_max_separating_cycles
    genus_completeGraphFin4SurfaceEmbedding (by decide : (0 : Fin 4) ≠ 1) hy_ext
  have hd1 : Φ.facialDist 0 1 = 1 := facialDist_completeGraphFin4
  have h1 : sSup {k : ℕ | Φ.HasDisjointSeparatingCycles f_ext 0 1 k} + 1 = 0 + 1 :=
    heq.symm.trans hd1
  exact ⟨f_ext, hy_ext, Nat.add_right_cancel h1, heq⟩

end SimpleGraph

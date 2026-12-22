/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses for Simple-Graph Surface Embeddings

This module provides concrete `[Nontrivial]` closed 2-cell surface embedding witnesses on top of
`PaperLib.Combinatorics.SurfaceEmbedding.Basic`, starting with the tetrahedral genus-0
orientable strong embedding of $K_4$.

## Main declarations

* `SimpleGraph.completeGraphFin4SurfaceEmbedding`: tetrahedral closed 2-cell embedding of
  `(⊤ : SimpleGraph (Fin 4))` with 4 triangular faces.
* `SimpleGraph.isOrientable_completeGraphFin4SurfaceEmbedding`,
  `SimpleGraph.isStrong_completeGraphFin4SurfaceEmbedding`,
  `SimpleGraph.genus_completeGraphFin4SurfaceEmbedding`.
* `SimpleGraph.orientableGenus_completeGraph_fin4`,
  `SimpleGraph.strongGenus_completeGraph_fin4`.
-/

public section

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

private def k4MkD (a b : Fin 4) (h : a ≠ b) : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(a, b), h⟩

private def k4SideFn : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
  | 0, 0 => k4MkD 1 2 (by decide) | 0, 1 => k4MkD 2 3 (by decide) | 0, 2 => k4MkD 3 1 (by decide)
  | 1, 0 => k4MkD 0 3 (by decide) | 1, 1 => k4MkD 3 2 (by decide) | 1, 2 => k4MkD 2 0 (by decide)
  | 2, 0 => k4MkD 0 1 (by decide) | 2, 1 => k4MkD 1 3 (by decide) | 2, 2 => k4MkD 3 0 (by decide)
  | 3, 0 => k4MkD 0 2 (by decide) | 3, 1 => k4MkD 2 1 (by decide) | 3, 2 => k4MkD 1 0 (by decide)

private def k4Complex : PolygonalComplex.{0, 0, 0} where
  graph := (⊤ : SimpleGraph (Fin 4)).toSerreGraph
  Face := Fin 4
  sides := fun _ ↦ 3
  sides_pos := fun _ ↦ by decide
  side := k4SideFn
  tgt_side := fun f k ↦ by
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl

private lemma k4Complex_bijective_outgoing : Function.Bijective k4Complex.outgoing := by
  let mk (a : Fin 4) (b : Fin 3) : k4Complex.Corner := ⟨a, b⟩
  let inv : (⊤ : SimpleGraph (Fin 4)).Dart → k4Complex.Corner
    | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
    | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
    | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
    | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
    | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim
    | ⟨(2, 2), h⟩ => (h rfl).elim | ⟨(3, 3), h⟩ => (h rfl).elim
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Fin 4), (k : Fin 3)⟩
    rw [k4Complex.outgoing_def]
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
  · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩
    rw [k4Complex.outgoing_def]
    match u, w with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl

private lemma k4SideFn_injective {f₁ f₂ : Fin 4} {k₁ k₂ : Fin 3}
    (h : k4SideFn f₁ k₁ = k4SideFn f₂ k₂) : f₁ = f₂ ∧ k₁ = k₂ := by
  have hc : (⟨f₁, k₁⟩ : k4Complex.Corner) = ⟨f₂, k₂⟩ :=
    k4Complex_bijective_outgoing.1 (by rw [k4Complex.outgoing_def, k4Complex.outgoing_def]; exact h)
  have hf : f₁ = f₂ := congrArg Sigma.fst hc
  subst hf
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.mp hc).2⟩

/-- The tetrahedral closed 2-cell embedding of `⊤ : SimpleGraph (Fin 4)` ($K_4$) in the sphere:
four consistently oriented triangular faces on `Fin 4`. -/
def completeGraphFin4SurfaceEmbedding : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0} :=
  have hfinFace : Finite k4Complex.Face := inferInstanceAs (Finite (Fin 4))
  have hsc : ∀ d : k4Complex.graph.E, k4Complex.sideCount d = 1 := fun d ↦ by
    rw [k4Complex.sideCount_def]
    obtain ⟨c, hc⟩ := k4Complex_bijective_outgoing.2 d
    have _ : Unique {x : k4Complex.Corner // k4Complex.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (k4Complex_bijective_outgoing.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hlink : ∀ v : k4Complex.graph.V, k4Complex.HasSurfaceLink v := fun v ↦ by
    have _ : Finite k4Complex.Corner := inferInstance
    rw [k4Complex.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
      rw [k4Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
    have step {x : Fin 4} {a b : (k4Complex.vertexLink x).V} (f : Fin 4) (k : Fin 3)
        (hc : (k4Complex.side f k).fst = x) (ha : a.val = k4Complex.side f k)
        (hb : b.val = (k4Complex.side f ((finRotate 3).symm k)).symm) :
        Nonempty ((k4Complex.vertexLink x).Path a b) :=
      k4Complex.nonempty_vertexLink_path
        ⟨⟨f, k⟩, (k4Complex.src_outgoing ⟨f, k⟩).symm.trans
          ((congrArg k4Complex.graph.src (k4Complex.outgoing_def ⟨f, k⟩)).trans hc)⟩
        (ha.trans (k4Complex.outgoing_def ⟨f, k⟩).symm)
        (hb.trans (congrArg k4Complex.graph.rev (k4Complex.incoming_def ⟨f, k⟩).symm))
    have mkConn (x : Fin 4) (a : (k4Complex.vertexLink x).V)
        (h : ∀ b : (k4Complex.vertexLink x).V, Nonempty ((k4Complex.vertexLink x).Path a b)) :
        (k4Complex.vertexLink x).Connected :=
      ((k4Complex.vertexLink x).connected_iff).2
        ⟨⟨a⟩, (k4Complex.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
    have reflPath {x : Fin 4} (a : (k4Complex.vertexLink x).V) :
        Nonempty ((k4Complex.vertexLink x).Path a a) :=
      ⟨@Quiver.Path.nil _ (k4Complex.vertexLink x).toQuiver a⟩
    let vf : Fin 4 := v
    change (k4Complex.vertexLink vf).Connected
    match vf with
    | 0 =>
      refine mkConn 0 ⟨k4MkD 0 1 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu0 : u = 0 := hu; subst hu0
      match w with
      | 0 => exact (hne rfl).elim
      | 1 => exact reflPath _
      | 2 => exact ⟨(step (b := ⟨k4MkD 0 3 (by decide), rfl⟩) 2 0 rfl rfl rfl).some.comp
          (step 1 0 rfl rfl rfl).some⟩
      | 3 => exact step 2 0 rfl rfl rfl
    | 1 =>
      refine mkConn 1 ⟨k4MkD 1 2 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu1 : u = 1 := hu; subst hu1
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 1 3 (by decide), rfl⟩) 0 0 rfl rfl rfl).some.comp
          (step 2 1 rfl rfl rfl).some⟩
      | 1 => exact (hne rfl).elim
      | 2 => exact reflPath _
      | 3 => exact step 0 0 rfl rfl rfl
    | 2 =>
      refine mkConn 2 ⟨k4MkD 2 3 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu2 : u = 2 := hu; subst hu2
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 2 1 (by decide), rfl⟩) 0 1 rfl rfl rfl).some.comp
          (step 3 1 rfl rfl rfl).some⟩
      | 1 => exact step 0 1 rfl rfl rfl
      | 2 => exact (hne rfl).elim
      | 3 => exact reflPath _
    | 3 =>
      refine mkConn 3 ⟨k4MkD 3 1 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu3 : u = 3 := hu; subst hu3
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 3 2 (by decide), rfl⟩) 0 2 rfl rfl rfl).some.comp
          (step 1 1 rfl rfl rfl).some⟩
      | 1 => exact reflPath _
      | 2 => exact step 0 2 rfl rfl rfl
      | 3 => exact (hne rfl).elim
  { Face := Fin 4
    sides := fun _ ↦ 3
    sides_pos := fun _ ↦ by decide
    side := k4SideFn
    tgt_side := k4Complex.tgt_side
    connected := by
      let Γ := (⊤ : SimpleGraph (Fin 4)).toSerreGraph
      let _ : Quiver Γ.V := Γ.toQuiver
      refine Γ.connected_iff.mpr ⟨⟨(0 : Fin 4)⟩,
        Γ.preconnected_of_forall_nonempty_path (0 : Fin 4) fun v ↦ ?_⟩
      by_cases hv : (0 : Fin 4) = v
      · subst hv; exact ⟨.nil⟩
      · exact ⟨(Γ.dart (k4MkD 0 v hv)).toPath⟩
    hasSurfaceLink := hlink
    isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
      have _ : Finite k4Complex.Corner := inferInstance
      let e' : k4Complex.graph.E := e
      change k4Complex.linkDegree e' = 2
      rw [k4Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }

/-- The tetrahedral embedding of $K_4$ is orientable. -/
theorem isOrientable_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.IsOrientable := by
  rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true,
    fun ⟨(f₁ : Fin 4), (k₁ : Fin 3)⟩ ⟨(f₂ : Fin 4), (k₂ : Fin 3)⟩ hne hgeom ↦ ?_⟩
  rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]
  rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
  rcases hgeom with heq | hrev
  · rw [completeGraphFin4SurfaceEmbedding.toSurfaceModel.outgoing_def,
      completeGraphFin4SurfaceEmbedding.toSurfaceModel.outgoing_def] at heq
    obtain ⟨rfl, rfl⟩ := k4SideFn_injective (heq : k4SideFn f₂ k₂ = k4SideFn f₁ k₁)
    exact (hne rfl).elim
  · exact hrev

/-- The tetrahedral embedding of $K_4$ is strong (every face is a 3-cycle). -/
theorem isStrong_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.IsStrong := by
  rw [SurfaceEmbedding.isStrong_iff]
  rintro (f : Fin 4)
  refine ⟨le_rfl, fun (i : Fin 3) (j : Fin 3) hij ↦ ?_⟩
  have h : (k4SideFn f i).fst = (k4SideFn f j).fst := hij
  fin_cases f <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h

/-- The tetrahedral embedding of $K_4$ has Euler characteristic `2` and genus `0`. -/
@[simp, grind =]
theorem genus_completeGraphFin4SurfaceEmbedding :
    completeGraphFin4SurfaceEmbedding.genus = 0 := by
  have hχ : completeGraphFin4SurfaceEmbedding.eulerChar = 2 := by
    rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
    have hsum := completeGraphFin4SurfaceEmbedding.sum_sides_eq_two_mul_edgeCard
    have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
    have hF : Nat.card completeGraphFin4SurfaceEmbedding.Face = 4 := Nat.card_fin 4
    have hE : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge = 6 := by
      rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
      have h12 : (∑ᶠ f : completeGraphFin4SurfaceEmbedding.Face,
          completeGraphFin4SurfaceEmbedding.sides f) = 12 := by
        change (∑ᶠ _f : Fin 4, 3) = 12
        rw [finsum_eq_sum_of_fintype]; decide
      omega
    change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge +
      Nat.card completeGraphFin4SurfaceEmbedding.Face = 2
    rw [hV, hE, hF]; decide
  have h := completeGraphFin4SurfaceEmbedding.eulerChar_eq_two_sub_two_mul_genus
    isOrientable_completeGraphFin4SurfaceEmbedding
  omega

/-- The orientable genus of $K_4$ is `0`. -/
@[simp, grind =]
theorem orientableGenus_completeGraph_fin4 :
    orientableGenus (⊤ : SimpleGraph (Fin 4)) = 0 :=
  le_antisymm ((orientableGenus_le_iff _ 0).mpr ((hasOrientableEmbedding_iff _ 0).mpr
    ⟨completeGraphFin4SurfaceEmbedding, isOrientable_completeGraphFin4SurfaceEmbedding,
      genus_completeGraphFin4SurfaceEmbedding.le⟩)) zero_le

/-- The strong genus of $K_4$ is `0`. -/
@[simp, grind =]
theorem strongGenus_completeGraph_fin4 :
    strongGenus (⊤ : SimpleGraph (Fin 4)) = 0 :=
  le_antisymm ((strongGenus_le_iff _ 0).mpr ((hasStrongEmbedding_iff _ 0).mpr
    ⟨completeGraphFin4SurfaceEmbedding, isStrong_completeGraphFin4SurfaceEmbedding,
      genus_completeGraphFin4SurfaceEmbedding.le⟩)) zero_le

end SimpleGraph

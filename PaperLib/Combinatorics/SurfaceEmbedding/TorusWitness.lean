/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import Mathlib.Tactic.FinCases

/-!
# Concrete Toroidal Embedding of $K_{3,3}$

This module constructs a concrete orientable strong closed 2-cell embedding of the complete
bipartite graph $K_{3,3}$ (`SimpleGraph.k33Graph`, on `Fin 6` with bipartition `{0, 2, 4}` and
`{1, 3, 5}`) in the torus (`genus = 1`, `eulerChar = 0`) with three hexagonal faces.

It provides reusable `[Nontrivial]` positive-genus witnesses for
`PaperLib.Combinatorics.SurfaceEmbedding.Homology` and surface-genus bounds.

## Main declarations

* `SimpleGraph.k33Graph`: the complete bipartite graph $K_{3,3}$ on `Fin 6`.
* `SimpleGraph.k33TorusEmbedding`: orientable strong closed 2-cell embedding of `k33Graph` with
  3 hexagonal faces and `genus = 1`.
* `SimpleGraph.isOrientable_k33TorusEmbedding`, `SimpleGraph.isStrong_k33TorusEmbedding`,
  `SimpleGraph.eulerChar_k33TorusEmbedding`, `SimpleGraph.genus_k33TorusEmbedding`.
-/

public section

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-- The complete bipartite graph $K_{3,3}$ on `Fin 6`, with parts `{0, 2, 4}` and `{1, 3, 5}`. -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

instance : DecidableRel k33Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))

@[simp, grind =]
theorem k33Graph_adj_iff (u v : Fin 6) : k33Graph.Adj u v ↔ u.val % 2 ≠ v.val % 2 := Iff.rfl

private def k33MkD (a b : Fin 6) (h : k33Graph.Adj a b) : k33Graph.Dart := ⟨(a, b), h⟩

private def k33SideFn : Fin 3 → Fin 6 → k33Graph.Dart
  | 0, 0 => k33MkD 0 1 (by decide) | 0, 1 => k33MkD 1 2 (by decide) | 0, 2 => k33MkD 2 3 (by decide)
  | 0, 3 => k33MkD 3 4 (by decide) | 0, 4 => k33MkD 4 5 (by decide) | 0, 5 => k33MkD 5 0 (by decide)
  | 1, 0 => k33MkD 0 3 (by decide) | 1, 1 => k33MkD 3 2 (by decide) | 1, 2 => k33MkD 2 5 (by decide)
  | 1, 3 => k33MkD 5 4 (by decide) | 1, 4 => k33MkD 4 1 (by decide) | 1, 5 => k33MkD 1 0 (by decide)
  | 2, 0 => k33MkD 0 5 (by decide) | 2, 1 => k33MkD 5 2 (by decide) | 2, 2 => k33MkD 2 1 (by decide)
  | 2, 3 => k33MkD 1 4 (by decide) | 2, 4 => k33MkD 4 3 (by decide) | 2, 5 => k33MkD 3 0 (by decide)

private def k33Complex : PolygonalComplex.{0, 0, 0} where
  graph := k33Graph.toSerreGraph
  Face := Fin 3
  sides := fun _ ↦ 6
  sides_pos := fun _ ↦ by decide
  side := k33SideFn
  tgt_side := fun f k ↦ by
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 => rfl

private lemma k33Complex_bijective_outgoing : Function.Bijective k33Complex.outgoing := by
  let mk (a : Fin 3) (b : Fin 6) : k33Complex.Corner := ⟨a, b⟩
  let inv : k33Graph.Dart → k33Complex.Corner
    | ⟨(0, 1), _⟩ => mk 0 0 | ⟨(1, 2), _⟩ => mk 0 1 | ⟨(2, 3), _⟩ => mk 0 2
    | ⟨(3, 4), _⟩ => mk 0 3 | ⟨(4, 5), _⟩ => mk 0 4 | ⟨(5, 0), _⟩ => mk 0 5
    | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 5), _⟩ => mk 1 2
    | ⟨(5, 4), _⟩ => mk 1 3 | ⟨(4, 1), _⟩ => mk 1 4 | ⟨(1, 0), _⟩ => mk 1 5
    | ⟨(0, 5), _⟩ => mk 2 0 | ⟨(5, 2), _⟩ => mk 2 1 | ⟨(2, 1), _⟩ => mk 2 2
    | ⟨(1, 4), _⟩ => mk 2 3 | ⟨(4, 3), _⟩ => mk 2 4 | ⟨(3, 0), _⟩ => mk 2 5
    | ⟨(0, 0), h⟩ | ⟨(0, 2), h⟩ | ⟨(0, 4), h⟩
    | ⟨(1, 1), h⟩ | ⟨(1, 3), h⟩ | ⟨(1, 5), h⟩
    | ⟨(2, 0), h⟩ | ⟨(2, 2), h⟩ | ⟨(2, 4), h⟩
    | ⟨(3, 1), h⟩ | ⟨(3, 3), h⟩ | ⟨(3, 5), h⟩
    | ⟨(4, 0), h⟩ | ⟨(4, 2), h⟩ | ⟨(4, 4), h⟩
    | ⟨(5, 1), h⟩ | ⟨(5, 3), h⟩ | ⟨(5, 5), h⟩ => (h rfl).elim
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Fin 3), (k : Fin 6)⟩
    rw [k33Complex.outgoing_def]
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 => rfl
  · rintro ⟨⟨(u : Fin 6), (w : Fin 6)⟩, hadj⟩
    rw [k33Complex.outgoing_def]
    match u, w with
    | 0, 0 | 0, 2 | 0, 4 | 1, 1 | 1, 3 | 1, 5 | 2, 0 | 2, 2 | 2, 4
    | 3, 1 | 3, 3 | 3, 5 | 4, 0 | 4, 2 | 4, 4 | 5, 1 | 5, 3 | 5, 5 => exact (hadj rfl).elim
    | 0, 1 | 0, 3 | 0, 5 | 1, 0 | 1, 2 | 1, 4 | 2, 1 | 2, 3 | 2, 5
    | 3, 0 | 3, 2 | 3, 4 | 4, 1 | 4, 3 | 4, 5 | 5, 0 | 5, 2 | 5, 4 => rfl

private lemma k33SideFn_injective {f₁ f₂ : Fin 3} {k₁ k₂ : Fin 6}
    (h : k33SideFn f₁ k₁ = k33SideFn f₂ k₂) : f₁ = f₂ ∧ k₁ = k₂ := by
  have hc : (⟨f₁, k₁⟩ : k33Complex.Corner) = ⟨f₂, k₂⟩ :=
    k33Complex_bijective_outgoing.1
      (by rw [k33Complex.outgoing_def, k33Complex.outgoing_def]; exact h)
  have hf : f₁ = f₂ := congrArg Sigma.fst hc
  subst hf
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.mp hc).2⟩

/-- The orientable strong toroidal closed 2-cell embedding of `k33Graph` ($K_{3,3}$) with three
hexagonal faces. -/
def k33TorusEmbedding : k33Graph.SurfaceEmbedding.{0, 0} :=
  have hfinFace : Finite k33Complex.Face := inferInstanceAs (Finite (Fin 3))
  have hsc : ∀ d : k33Complex.graph.E, k33Complex.sideCount d = 1 := fun d ↦ by
    rw [k33Complex.sideCount_def]
    obtain ⟨c, hc⟩ := k33Complex_bijective_outgoing.2 d
    have _ : Unique {x : k33Complex.Corner // k33Complex.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (k33Complex_bijective_outgoing.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hlink : ∀ v : k33Complex.graph.V, k33Complex.HasSurfaceLink v := fun v ↦ by
    have _ : Finite k33Complex.Corner := inferInstance
    rw [k33Complex.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
      rw [k33Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
    have step {x : Fin 6} {a b : (k33Complex.vertexLink x).V} (f : Fin 3) (k : Fin 6)
        (hc : (k33Complex.side f k).fst = x) (ha : a.val = k33Complex.side f k)
        (hb : b.val = (k33Complex.side f ((finRotate 6).symm k)).symm) :
        Nonempty ((k33Complex.vertexLink x).Path a b) :=
      k33Complex.nonempty_vertexLink_path
        ⟨⟨f, k⟩, (k33Complex.src_outgoing ⟨f, k⟩).symm.trans
          ((congrArg k33Complex.graph.src (k33Complex.outgoing_def ⟨f, k⟩)).trans hc)⟩
        (ha.trans (k33Complex.outgoing_def ⟨f, k⟩).symm)
        (hb.trans (congrArg k33Complex.graph.rev (k33Complex.incoming_def ⟨f, k⟩).symm))
    have mkConn (x : Fin 6) (a : (k33Complex.vertexLink x).V)
        (h : ∀ b : (k33Complex.vertexLink x).V, Nonempty ((k33Complex.vertexLink x).Path a b)) :
        (k33Complex.vertexLink x).Connected :=
      ((k33Complex.vertexLink x).connected_iff).2
        ⟨⟨a⟩, (k33Complex.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
    have reflPath {x : Fin 6} (a : (k33Complex.vertexLink x).V) :
        Nonempty ((k33Complex.vertexLink x).Path a a) :=
      ⟨@Quiver.Path.nil _ (k33Complex.vertexLink x).toQuiver a⟩
    let vf : Fin 6 := v
    change (k33Complex.vertexLink vf).Connected
    match vf with
    | 0 =>
      refine mkConn 0 ⟨k33MkD 0 1 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu0 : u = 0 := hu; subst hu0
      match w with
      | 0 | 2 | 4 => exact (hadj rfl).elim
      | 1 => exact reflPath _
      | 3 => exact ⟨(step (b := ⟨k33MkD 0 5 (by decide), rfl⟩) 0 0 rfl rfl rfl).some.comp
          (step 2 0 rfl rfl rfl).some⟩
      | 5 => exact step 0 0 rfl rfl rfl
    | 1 =>
      refine mkConn 1 ⟨k33MkD 1 2 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu1 : u = 1 := hu; subst hu1
      match w with
      | 1 | 3 | 5 => exact (hadj rfl).elim
      | 2 => exact reflPath _
      | 0 => exact step 0 1 rfl rfl rfl
      | 4 => exact ⟨(step (b := ⟨k33MkD 1 0 (by decide), rfl⟩) 0 1 rfl rfl rfl).some.comp
          (step 1 5 rfl rfl rfl).some⟩
    | 2 =>
      refine mkConn 2 ⟨k33MkD 2 3 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu2 : u = 2 := hu; subst hu2
      match w with
      | 0 | 2 | 4 => exact (hadj rfl).elim
      | 3 => exact reflPath _
      | 1 => exact step 0 2 rfl rfl rfl
      | 5 => exact ⟨(step (b := ⟨k33MkD 2 1 (by decide), rfl⟩) 0 2 rfl rfl rfl).some.comp
          (step 2 2 rfl rfl rfl).some⟩
    | 3 =>
      refine mkConn 3 ⟨k33MkD 3 4 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu3 : u = 3 := hu; subst hu3
      match w with
      | 1 | 3 | 5 => exact (hadj rfl).elim
      | 4 => exact reflPath _
      | 2 => exact step 0 3 rfl rfl rfl
      | 0 => exact ⟨(step (b := ⟨k33MkD 3 2 (by decide), rfl⟩) 0 3 rfl rfl rfl).some.comp
          (step 1 1 rfl rfl rfl).some⟩
    | 4 =>
      refine mkConn 4 ⟨k33MkD 4 5 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu4 : u = 4 := hu; subst hu4
      match w with
      | 0 | 2 | 4 => exact (hadj rfl).elim
      | 5 => exact reflPath _
      | 3 => exact step 0 4 rfl rfl rfl
      | 1 => exact ⟨(step (b := ⟨k33MkD 4 3 (by decide), rfl⟩) 0 4 rfl rfl rfl).some.comp
          (step 2 4 rfl rfl rfl).some⟩
    | 5 =>
      refine mkConn 5 ⟨k33MkD 5 0 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hadj⟩, hu⟩; have hu5 : u = 5 := hu; subst hu5
      match w with
      | 1 | 3 | 5 => exact (hadj rfl).elim
      | 0 => exact reflPath _
      | 4 => exact step 0 5 rfl rfl rfl
      | 2 => exact ⟨(step (b := ⟨k33MkD 5 4 (by decide), rfl⟩) 0 5 rfl rfl rfl).some.comp
          (step 1 3 rfl rfl rfl).some⟩
  { Face := Fin 3
    sides := fun _ ↦ 6
    sides_pos := fun _ ↦ by decide
    side := k33SideFn
    tgt_side := k33Complex.tgt_side
    connected := by
      let Γ := k33Graph.toSerreGraph
      let _ : Quiver Γ.V := Γ.toQuiver
      refine Γ.connected_iff.mpr ⟨⟨(0 : Fin 6)⟩,
        Γ.preconnected_of_forall_nonempty_path (0 : Fin 6) fun (v : Fin 6) ↦ ?_⟩
      match v with
      | 0 => exact ⟨.nil⟩
      | 1 => exact ⟨(Γ.dart (k33MkD 0 1 (by decide))).toPath⟩
      | 2 => exact ⟨(Γ.dart (k33MkD 0 1 (by decide))).toPath.comp
          (Γ.dart (k33MkD 1 2 (by decide))).toPath⟩
      | 3 => exact ⟨(Γ.dart (k33MkD 0 3 (by decide))).toPath⟩
      | 4 => exact ⟨(Γ.dart (k33MkD 0 1 (by decide))).toPath.comp
          (Γ.dart (k33MkD 1 4 (by decide))).toPath⟩
      | 5 => exact ⟨(Γ.dart (k33MkD 0 5 (by decide))).toPath⟩
    hasSurfaceLink := hlink
    isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
      have _ : Finite k33Complex.Corner := inferInstance
      let e' : k33Complex.graph.E := e
      change k33Complex.linkDegree e' = 2
      rw [k33Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }

@[simp, grind =]
theorem sides_k33TorusEmbedding (f : k33TorusEmbedding.Face) :
    k33TorusEmbedding.sides f = 6 := (rfl)

/-- The toroidal embedding of $K_{3,3}$ is orientable. -/
theorem isOrientable_k33TorusEmbedding : k33TorusEmbedding.IsOrientable := by
  rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true,
    fun ⟨(f₁ : Fin 3), (k₁ : Fin 6)⟩ ⟨(f₂ : Fin 3), (k₂ : Fin 6)⟩ hne hgeom ↦ ?_⟩
  rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]
  rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
  rcases hgeom with heq | hrev
  · rw [k33TorusEmbedding.toSurfaceModel.outgoing_def,
      k33TorusEmbedding.toSurfaceModel.outgoing_def] at heq
    obtain ⟨rfl, rfl⟩ := k33SideFn_injective (heq : k33SideFn f₂ k₂ = k33SideFn f₁ k₁)
    exact (hne rfl).elim
  · exact hrev

/-- The toroidal embedding of $K_{3,3}$ is strong (every face is a 6-cycle). -/
theorem isStrong_k33TorusEmbedding : k33TorusEmbedding.IsStrong := by
  rw [SurfaceEmbedding.isStrong_iff]
  rintro (f : Fin 3)
  refine ⟨by change 3 ≤ 6; decide, fun (i : Fin 6) (j : Fin 6) hij ↦ ?_⟩
  have h : (k33SideFn f i).fst = (k33SideFn f j).fst := hij
  fin_cases f <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h

/-- The toroidal embedding of $K_{3,3}$ has Euler characteristic `0`. -/
@[simp, grind =]
theorem eulerChar_k33TorusEmbedding : k33TorusEmbedding.eulerChar = 0 := by
  rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
  have hsum := k33TorusEmbedding.sum_sides_eq_two_mul_edgeCard
  have hV : Nat.card k33Graph.toSerreGraph.V = 6 := Nat.card_fin 6
  have hF : Nat.card k33TorusEmbedding.Face = 3 := Nat.card_fin 3
  have hE : Nat.card k33Graph.toSerreGraph.GeomEdge = 9 := by
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
    have h18 : (∑ᶠ f : k33TorusEmbedding.Face, k33TorusEmbedding.sides f) = 18 := by
      change (∑ᶠ _f : Fin 3, 6) = 18
      rw [finsum_eq_sum_of_fintype]; decide
    omega
  change (Nat.card k33Graph.toSerreGraph.V : ℤ) -
    Nat.card k33Graph.toSerreGraph.GeomEdge + Nat.card k33TorusEmbedding.Face = 0
  rw [hV, hE, hF]; decide

/-- The toroidal embedding of $K_{3,3}$ has genus `1`. -/
@[simp, grind =]
theorem genus_k33TorusEmbedding : k33TorusEmbedding.genus = 1 := by
  have h := k33TorusEmbedding.eulerChar_eq_two_sub_two_mul_genus isOrientable_k33TorusEmbedding
  rw [eulerChar_k33TorusEmbedding] at h
  omega

end SimpleGraph
